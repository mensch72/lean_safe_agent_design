import Trial.Power.RandMetric
import Trial.Power.WholeLowCut

/-!
# Trial: a hierarchy of models whose plays are cut after some steps

The recursions for the count and for long-term power need plays that end: some rank falls at every
move (`Hierarchy.Lawful`, `Hierarchy.FlowLaw`). A model in which a situation can recur has no such
rank. Here a hierarchy gets a counter: each move and each hand-over takes one step from it, and at 0
the play is cut. So every play of the cut hierarchy ends, whatever the hierarchy is, and the metric
for plays that end applies to it.

* `WayModel.cut`, `Hierarchy.cut`: a model and a hierarchy with the counter. Nothing else changes:
  the waypoints, the laws, the numbers of humans and the hand-overs are those of the hierarchy.
* `cutStart n s`: the situation `s` with `n` steps to go; `cutLeft`, `cutErase`: the steps that are
  left in a situation, and the situation without the counters.
* `cutEdge b v`: what stands at the edge of the cut hierarchy: `b` where the play is cut, and `v` at
  the edge of the hierarchy itself.
* `cut_hand_none`, `cut_hand_some`: the hand-overs are those of the hierarchy, one step later.
* `cut_lawful`, `cut_flowLaw`, `cut_sound`, `cut_timeClass`: every play of the cut hierarchy ends,
  and its data are sound.

Where the counter is 0 in a finer model, the situation goes back through the parents, in any state
of theirs, and stops at the edge with the value `b`. For this step each model needs a state.

**Status**: `Hierarchy.cut` is a definition for review; every theorem is proved in Lean, with the
standard axioms only.
-/

namespace SafeAgents

variable {K D H A Ar : Type}

section Defs

variable [Semiring K]

/-- A waypoint of a model, with the counter `k` in its state.

* `A`: the players' actions (implicit)
* `X`: the states of the model (implicit)
* `k`: the counter

The result is an injective map of waypoints. -/
def cutWay {X : Type} (k : ℕ) : Option A × X ↪ Option A × (X × ℕ) :=
  ⟨fun y => (y.1, (y.2, k)), fun y z h => by
    rw [Prod.ext_iff] at h
    exact Prod.ext h.1 (congrArg Prod.fst h.2)⟩

/-- **A model with a counter**: the state carries the number of steps that are left; every move
lowers it by 1, and where it is 0 the model stops.

* `K`, `D`, `H`, `A`, `Ar`: the scalars, the durations of moves, the players, the players' actions,
  the robot's actions (implicit)
* `[Semiring K]`: `K` is a semiring
* `X`: the states of the model (implicit)
* `M`: the model

The result is a model with the states `X × ℕ`. -/
noncomputable def WayModel.cut {X : Type} (M : WayModel K D H A Ar X) :
    WayModel K D H A Ar (X × ℕ) where
  terminal p := M.terminal p.1 || p.2 == 0
  stateW p := M.stateW p.1
  actW := M.actW
  ways h p := (M.ways h p.1).map (cutWay (p.2 - 1))
  aimLaw h p y := M.aimLaw h p.1 (y.1, y.2.1)
  moveLaw p := Meas.map (fun m => (m.1, (m.2, p.2 - 1))) (M.moveLaw p.1)
  robotMenu p := M.robotMenu p.1
  moveLawOf p a := Meas.map (fun m => (m.1, (m.2, p.2 - 1))) (M.moveLawOf p.1 a)
  rank p := p.2

variable {ι : Type} {St : ι → Type}

/-- **The steps that are left**: the counter of the finest model. In the empty situation, where no
model is in use, it is set to 1, since nothing is cut there.

* `ι`, `St`: the names of the models; the states of each model, with at least one state in each
  (implicit)
* `s`: the situation of the cut hierarchy (it has no name in the definition)

The result is a number of steps. -/
def cutLeft : Sit ι (fun i => St i × ℕ) → ℕ
  | [] => 1
  | ix :: _ => ix.2.2

/-- The situation without the counters.

* `ι`, `St`: the names of the models, the states of each model (implicit)
* `s`: the situation of the cut hierarchy

The result is a situation of the hierarchy itself. -/
def cutErase (s : Sit ι fun i => St i × ℕ) : Sit ι St :=
  s.map fun ix => ⟨ix.1, ix.2.1⟩

/-- **The situation with `n` steps to go**: the counter `n` in every model that is in use.

* `ι`, `St`: the names of the models, the states of each model (implicit)
* `n`: the number of steps
* `s`: the situation

The result is a situation of the cut hierarchy. -/
def cutStart (n : ℕ) (s : Sit ι St) : Sit ι fun i => St i × ℕ :=
  s.map fun ix => ⟨ix.1, (ix.2, n)⟩

/-- **What stands at the edge of the cut hierarchy**: `b` where the play is cut, and `v` where it
ends by itself.

* `ι`, `St`: the names of the models, the states of each model (implicit)
* `V`: the type of the values (implicit)
* `b`: the value at the cut
* `v`: the values at the edge of the hierarchy itself
* `s`: the situation of the cut hierarchy

The result is a value. -/
def cutEdge {V : Type} (b : V) (v : Sit ι St → V) (s : Sit ι fun i => St i × ℕ) : V :=
  if cutLeft s = 0 then b else v (cutErase s)

/-- **The cut hierarchy**: every move and every hand-over lowers the counter by 1; where it is 0 the
finest model stops and hands back to its parent, in any state, until no parent is left. Every other
datum is that of the hierarchy.

* `K`, `D`, `H`, `A`, `Ar`, `ι`: the scalars, the durations of moves, the players, the players'
  actions, the robot's actions, the names of the models (implicit)
* `[Semiring K]`, `[∀ (i : ι), Nonempty (St i)]`: `K` is a semiring; each `St i` is not empty
* `St`: the states of each model, with at least one state in each
* `Hy`: the hierarchy

The result is a hierarchy with the states `St i × ℕ`; every play of it ends (`cut_lawful`,
`cut_flowLaw`). -/
noncomputable def Hierarchy.cut [∀ i, Nonempty (St i)] (Hy : Hierarchy K D H A Ar ι St) :
    Hierarchy K D H A Ar ι fun i => St i × ℕ where
  model i := (Hy.model i).cut
  humans := Hy.humans
  root := Hy.root
  parent := Hy.parent
  depth := Hy.depth
  enter i p := (Hy.enter i p.1).map fun cμ => ⟨cμ.1, Meas.map (fun z => (z, p.2 - 1)) cμ.2⟩
  exit c p := if p.2 = 0 then Meas.pure (Classical.arbitrary (St (Hy.parent c)), 0)
    else Meas.map (fun x' => (x', p.2 - 1)) (Hy.exit c p.1)
  rank s := 2 * cutLeft s + s.length

end Defs

section Hand

variable {ι : Type} {St : ι → Type}

/-- Without counters the empty situation stays empty.

* `ι`, `St`: the names of the models; the states of each model, with at least one state in each
  (implicit)

The result is the equation. -/
@[simp] theorem cutErase_nil : cutErase ([] : Sit ι fun i => St i × ℕ) = [] := rfl

/-- Forgetting the counters goes model by model.

* `ι`, `St`: the names of the models; the states of each model, with at least one state in each
  (implicit)
* `ix`: the finest model with its state and its counter
* `up`: the rest of the situation

The result is the equation. -/
@[simp] theorem cutErase_cons (ix : Σ i, St i × ℕ) (up : Sit ι fun i => St i × ℕ) :
    cutErase (ix :: up) = ⟨ix.1, ix.2.1⟩ :: cutErase up := rfl

/-- The situation with `n` steps to go is the situation, if the counters are forgotten.

* `ι`, `St`: the names of the models, the states of each model (implicit)
* `n`: the number of steps
* `s`: the situation

The result is the equation. -/
theorem cutErase_start (n : ℕ) (s : Sit ι St) : cutErase (cutStart n s) = s := by
  rw [cutErase, cutStart, List.map_map]
  exact List.map_id s

/-- In the situation with `n` steps to go there are `n` steps left.

* `ι`, `St`: the names of the models, the states of each model (implicit)
* `hs`: `s ≠ []`
* `n`: the number of steps
* `s`: the situation (implicit), with `hs`: it is not empty

The result is the equation. -/
theorem cutLeft_start (n : ℕ) {s : Sit ι St} (hs : s ≠ []) : cutLeft (cutStart n s) = n := by
  cases s with
  | nil => exact absurd rfl hs
  | cons ix up => rfl

variable [∀ i, Nonempty (St i)] (Hy : Hierarchy ℝ D H A Ar ι St)

/-- At the counter 0 a model hands back to any state of its parent.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the players, the players' actions, the
  robot's actions, the names of the models, the states of each model (implicit)
* `[∀ (i : ι), Nonempty (St i)]`: each `St i` is not empty
* `Hy`: the hierarchy
* `c`, `x`: the model and its state

The result is the equation. -/
theorem cut_exit_zero (c : ι) (x : St c) :
    Hy.cut.exit c (x, 0) = Meas.pure (Classical.arbitrary (St (Hy.parent c)), 0) := by
  simp [Hierarchy.cut]

/-- With steps left a model hands back as in the hierarchy, one step later.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the players, the players' actions, the
  robot's actions, the names of the models, the states of each model (implicit)
* `[∀ (i : ι), Nonempty (St i)]`: each `St i` is not empty
* `Hy`: the hierarchy
* `c`, `x`: the model and its state
* `k`: the steps that are left after the hand-over

The result is the equation. -/
theorem cut_exit_succ (c : ι) (x : St c) (k : ℕ) :
    Hy.cut.exit c (x, k + 1) = Meas.map (fun x' => (x', k)) (Hy.exit c x) := by
  simp [Hierarchy.cut]

/-- At the counter 0 one model without a parent in use has nobody to hand to.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the players, the players' actions, the
  robot's actions, the names of the models, the states of each model (implicit)
* `[∀ (i : ι), Nonempty (St i)]`: each `St i` is not empty
* `Hy`: the hierarchy
* `i`, `x`: the model and its state (implicit)

The result is the equation. -/
theorem cut_hand_zero_one {i : ι} {x : St i} :
    Hy.cut.hand [(⟨i, (x, 0)⟩ : Σ i, St i × ℕ)] = none := by
  have h : (Hy.cut.model i).terminal (x, 0) = true := by
    show ((Hy.model i).terminal x || 0 == 0) = true
    simp
  show (if (Hy.cut.model i).terminal (x, 0) then Hy.cut.exitStep i (x, 0) []
    else Hy.cut.enterStep i (x, 0) []) = none
  rw [ite_eq_left h]
  rfl

/-- At the counter 0 a finer model hands back to its parent, where the counter is 0 as well.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the players, the players' actions, the
  robot's actions, the names of the models, the states of each model (implicit)
* `[∀ (i : ι), Nonempty (St i)]`: each `St i` is not empty
* `Hy`: the hierarchy
* `i`, `x`: the model and its state (implicit)
* `jy`, `up`: the parent that is in use, and the rest of the situation

The result is a state `y` of the parent to which the finer model hands back for sure. -/
theorem cut_hand_zero {i : ι} {x : St i} (jy : Σ i, St i × ℕ) (up : Sit ι fun i => St i × ℕ) :
    ∃ y : St (Hy.parent i), Hy.cut.hand ((⟨i, (x, 0)⟩ : Σ i, St i × ℕ) :: jy :: up) =
      some (Meas.pure ((⟨Hy.parent i, (y, 0)⟩ : Σ i, St i × ℕ) :: up)) := by
  have h : (Hy.cut.model i).terminal (x, 0) = true := by
    show ((Hy.model i).terminal x || 0 == 0) = true
    simp
  refine ⟨Classical.arbitrary _, ?_⟩
  show (if (Hy.cut.model i).terminal (x, 0) then Hy.cut.exitStep i (x, 0) (jy :: up)
    else Hy.cut.enterStep i (x, 0) (jy :: up)) = _
  rw [ite_eq_left h]
  have he := cut_exit_zero Hy i x
  show some (Meas.map (fun x' => (⟨Hy.parent i, x'⟩ : Σ i, St i × ℕ) :: up)
    (Hy.cut.exit i (x, 0))) = _
  rw [he, Meas.map_eq_bind, Meas.bind_eq_expect, Meas.expect_pure]

/-- With steps left a model stops where it stops in the hierarchy.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the players, the players' actions, the
  robot's actions, the names of the models, the states of each model (implicit)
* `[∀ (i : ι), Nonempty (St i)]`: each `St i` is not empty
* `Hy`: the hierarchy
* `i`, `x`: the model and its state
* `k`: the steps that are left after the next one

The result is the equation. -/
theorem cut_terminal_succ (i : ι) (x : St i) (k : ℕ) :
    (Hy.cut.model i).terminal (x, k + 1) = (Hy.model i).terminal x := by
  show ((Hy.model i).terminal x || (k + 1) == 0) = _
  simp

/-- With steps left there is no hand-over where the hierarchy has none.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the players, the players' actions, the
  robot's actions, the names of the models, the states of each model (implicit)
* `[∀ (i : ι), Nonempty (St i)]`: each `St i` is not empty
* `Hy`: the hierarchy
* `s`: the situation of the cut hierarchy (implicit)
* `hk`: steps are left
* `h`: the hierarchy has no hand-over there

The result is the equation. -/
theorem cut_hand_none {s : Sit ι fun i => St i × ℕ} (hk : cutLeft s ≠ 0)
    (h : Hy.hand (cutErase s) = none) : Hy.cut.hand s = none := by
  rcases s with _ | ⟨⟨i, x, k⟩, up⟩
  · rfl
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, (Nat.succ_pred_eq_of_ne_zero hk).symm⟩
  have h' : (if (Hy.model i).terminal x then Hy.exitStep i x (cutErase up)
      else Hy.enterStep i x (cutErase up)) = none := h
  show (if (Hy.cut.model i).terminal (x, k + 1) then Hy.cut.exitStep i (x, k + 1) up
    else Hy.cut.enterStep i (x, k + 1) up) = none
  rw [cut_terminal_succ]
  by_cases ht : (Hy.model i).terminal x = true
  · rw [ite_eq_left ht] at h' ⊢
    rcases up with _ | ⟨jy, up⟩
    · rfl
    · exact absurd h' (Option.some_ne_none _)
  · rw [ite_eq_right ht] at h' ⊢
    show ((Hy.enter i x).map fun cμ : Σ c : ι, Meas ℝ (St c) =>
        (⟨cμ.1, Meas.map (fun z => (z, k + 1 - 1)) cμ.2⟩ : Σ c : ι, Meas ℝ (St c × ℕ))).map _ = none
    have h2 : (Hy.enter i x).map _ = none := h'
    rw [Option.map_eq_none_iff] at h2 ⊢
    rw [h2]
    rfl

/-- **With steps left a hand-over is that of the hierarchy, one step later.**

* `D`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the players, the players' actions, the
  robot's actions, the names of the models, the states of each model (implicit)
* `[∀ (i : ι), Nonempty (St i)]`, `[AddCommMonoid V]`, `[Module ℝ V]`: each `St i` is not empty; the
  elements of `V` can be added; vectors with scalars
* `hk`, `h`: `cutLeft s = k + 1`; `Hy.hand (cutErase s) = some μ`
* `Hy`: the hierarchy
* `V`: the type of the values (implicit)
* `s`, `k`: the situation of the cut hierarchy and the steps left after the hand-over (implicit),
  with `hk`: they fit
* `μ`: the law of the hand-over in the hierarchy (implicit), with `h`

The result is a law `μ'` of the cut hierarchy: it leads to situations with `k` steps left and at
most one model more, and a function there has the mean that the same function without counters has
under `μ`. -/
theorem cut_hand_some {V : Type} [AddCommMonoid V] [Module ℝ V] {s : Sit ι fun i => St i × ℕ}
    {k : ℕ} (hk : cutLeft s = k + 1) {μ : Meas ℝ (Sit ι St)}
    (h : Hy.hand (cutErase s) = some μ) :
    ∃ μ', Hy.cut.hand s = some μ' ∧
      (∀ t ∈ μ'.support, t ≠ [] ∧ cutLeft t = k ∧ t.length ≤ s.length + 1) ∧
      ∀ (f' : Sit ι (fun i => St i × ℕ) → V) (f : Sit ι St → V),
        (∀ t, t ≠ [] → cutLeft t = k → f' t = f (cutErase t)) →
          Meas.expect μ' f' = Meas.expect μ f := by
  rcases s with _ | ⟨⟨i, x, k'⟩, up⟩
  · exact absurd h (Option.some_ne_none _).symm
  obtain rfl : k' = k + 1 := hk
  have h' : (if (Hy.model i).terminal x then Hy.exitStep i x (cutErase up)
      else Hy.enterStep i x (cutErase up)) = some μ := h
  have hh : Hy.cut.hand ((⟨i, x, k + 1⟩ : Σ i, St i × ℕ) :: up) =
      if (Hy.model i).terminal x then Hy.cut.exitStep i (x, k + 1) up
        else Hy.cut.enterStep i (x, k + 1) up := by
    show (if (Hy.cut.model i).terminal (x, k + 1) then _ else _) = _
    rw [cut_terminal_succ]
  rw [hh]
  by_cases ht : (Hy.model i).terminal x = true
  · rw [ite_eq_left ht] at h' ⊢
    rcases up with _ | ⟨jy, up⟩
    · exact absurd h' (Option.some_ne_none _).symm
    · obtain rfl := Option.some.inj h'
      have he := cut_exit_succ Hy i x k
      refine ⟨_, rfl, fun t ht => ?_, fun f' f hf => ?_⟩
      · obtain ⟨p, hp, rfl⟩ := WholeLow.exists_of_mem_support_map ht
        rw [he] at hp
        obtain ⟨y, -, rfl⟩ := WholeLow.exists_of_mem_support_map hp
        exact ⟨List.cons_ne_nil _ _, rfl, by simp⟩
      · rw [he]
        refine (Meas.expect_map _ _ _).trans ((Meas.expect_map _ _ _).trans ?_)
        refine Eq.trans ?_ (Meas.expect_map _ _ _).symm
        exact Meas.expect_congr fun x' _ => hf _ (List.cons_ne_nil _ _) rfl
  · rw [ite_eq_right ht] at h' ⊢
    obtain ⟨cμ, hc, rfl⟩ := Option.map_eq_some_iff.1 h'
    have he : Hy.cut.enter i (x, k + 1) =
        some ⟨cμ.1, Meas.map (fun z => (z, k)) cμ.2⟩ := by
      show (Hy.enter i x).map _ = _
      rw [hc]
      rfl
    refine ⟨Meas.map (fun z => (⟨cμ.1, z⟩ : Σ i, St i × ℕ) :: ⟨i, (x, k + 1)⟩ :: up)
      (Meas.map (fun z => (z, k)) cμ.2), ?_, fun t ht => ?_, fun f' f hf => ?_⟩
    · show (Hy.cut.enter i (x, k + 1)).map _ = _
      rw [he]
      rfl
    · obtain ⟨p, hp, rfl⟩ := WholeLow.exists_of_mem_support_map ht
      obtain ⟨y, -, rfl⟩ := WholeLow.exists_of_mem_support_map hp
      exact ⟨List.cons_ne_nil _ _, rfl, by simp⟩
    · refine (Meas.expect_map _ _ _).trans ((Meas.expect_map _ _ _).trans ?_)
      refine Eq.trans ?_ (Meas.expect_map _ _ _).symm
      exact Meas.expect_congr fun x' _ => hf _ (List.cons_ne_nil _ _) rfl

end Hand

section Laws

variable {ι : Type} {St : ι → Type} [∀ i, Nonempty (St i)] {Hy : Hierarchy ℝ D H A Ar ι St}

/-- Where a model of the cut hierarchy goes on, steps are left and the model of the hierarchy goes
on.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the players, the players' actions, the
  robot's actions, the names of the models, the states of each model (implicit)
* `[∀ (i : ι), Nonempty (St i)]`: each `St i` is not empty
* `Hy`: the hierarchy (implicit)
* `i`, `p`: the model and its state with the counter (implicit)
* `h`: it goes on

The result is these two facts. -/
theorem cut_left_ne {i : ι} {p : St i × ℕ} (h : (Hy.cut.model i).terminal p = false) :
    p.2 ≠ 0 ∧ (Hy.model i).terminal p.1 = false := by
  have h' : ((Hy.model i).terminal p.1 || p.2 == 0) = false := h
  rw [Bool.or_eq_false_iff] at h'
  exact ⟨by simpa using h'.2, h'.1⟩

/-- Hand-overs of the cut hierarchy lower its rank, which is twice the counter plus the number of
models in use.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the players, the players' actions, the
  robot's actions, the names of the models, the states of each model (implicit)
* `[∀ (i : ι), Nonempty (St i)]`: each `St i` is not empty
* `Hy`: the hierarchy

The result is `Hierarchy.HandLaw`. -/
theorem cut_handLaw (Hy : Hierarchy ℝ D H A Ar ι St) : Hy.cut.HandLaw := by
  intro s μ hμ s' hs'
  rcases s with _ | ⟨⟨i, x, k⟩, up⟩
  · exact absurd hμ (Option.some_ne_none _).symm
  rcases k with _ | k
  · rcases up with _ | ⟨jy, up⟩
    · rw [cut_hand_zero_one] at hμ
      exact absurd hμ (Option.some_ne_none _).symm
    · obtain ⟨y, hy⟩ := cut_hand_zero Hy (x := x) jy up
      obtain rfl := Option.some.inj (hy.symm.trans hμ)
      obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hs')
      show 2 * 0 + (up.length + 1) < 2 * 0 + (up.length + 1 + 1)
      omega
  · cases h : Hy.hand (cutErase ((⟨i, x, k + 1⟩ : Σ i, St i × ℕ) :: up)) with
    | none =>
      exact absurd (hμ.symm.trans (cut_hand_none Hy (Nat.succ_ne_zero k) h))
        (Option.some_ne_none _)
    | some μ₀ =>
      obtain ⟨μ', hμ', hs, -⟩ := cut_hand_some (V := ℝ) Hy (k := k) rfl h
      obtain rfl := Option.some.inj (hμ'.symm.trans hμ)
      obtain ⟨-, h1, h2⟩ := hs s' hs'
      show 2 * cutLeft s' + s'.length < 2 * (k + 1) + (up.length + 1)
      have h3 : s'.length ≤ up.length + 1 + 1 := h2
      omega

/-- Moves that are aimed at a waypoint lower the rank of the cut hierarchy.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the players, the players' actions, the
  robot's actions, the names of the models, the states of each model (implicit)
* `[∀ (i : ι), Nonempty (St i)]`: each `St i` is not empty
* `Hy`: the hierarchy

The result is `Hierarchy.WayLaw`. -/
theorem cut_wayLaw (Hy : Hierarchy ℝ D H A Ar ι St) : Hy.cut.WayLaw := by
  intro i x up _ ht h y hy
  obtain ⟨y₀, -, rfl⟩ := Finset.mem_map.1 hy
  have hk := (cut_left_ne ht).1
  show 2 * (x.2 - 1) + (up.length + 1) < 2 * x.2 + (up.length + 1)
  omega

/-- Moves at which nobody aims lower the rank of the cut hierarchy.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the players, the players' actions, the
  robot's actions, the names of the models, the states of each model (implicit)
* `[∀ (i : ι), Nonempty (St i)]`: each `St i` is not empty
* `Hy`: the hierarchy

The result is `Hierarchy.FlowLaw`. -/
theorem cut_flowLaw (Hy : Hierarchy ℝ D H A Ar ι St) : Hy.cut.FlowLaw := by
  intro i x up _ ht m hm
  obtain ⟨m₀, -, rfl⟩ := WholeLow.exists_of_mem_support_map hm
  have hk := (cut_left_ne ht).1
  show 2 * (x.2 - 1) + (up.length + 1) < 2 * x.2 + (up.length + 1)
  omega

/-- **Every play of the cut hierarchy ends**, whatever the hierarchy is.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the players, the players' actions, the
  robot's actions, the names of the models, the states of each model (implicit)
* `[∀ (i : ι), Nonempty (St i)]`: each `St i` is not empty
* `Hy`: the hierarchy

The result is `Hierarchy.Lawful`. -/
theorem cut_lawful (Hy : Hierarchy ℝ D H A Ar ι St) : Hy.cut.Lawful where
  hand := cut_handLaw Hy
  way := cut_wayLaw Hy
  model_rank i x ht h y hy := by
    obtain ⟨y₀, -, rfl⟩ := Finset.mem_map.1 hy
    have hk := (cut_left_ne ht).1
    show x.2 - 1 < x.2
    omega

/-- The data of the cut hierarchy are sound if those of the hierarchy are.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the players, the players' actions, the
  robot's actions, the names of the models, the states of each model (implicit)
* `[∀ (i : ι), Nonempty (St i)]`: each `St i` is not empty
* `hs`: `Hy.Sound`
* `Hy`: the hierarchy (implicit), with `hs`: its data are sound

The result is `Hierarchy.Sound`. -/
theorem cut_sound (hs : Hy.Sound) : Hy.cut.Sound where
  model i :=
    { stateW_pos := fun x => (hs.model i).stateW_pos x.1
      actW_pos := (hs.model i).actW_pos
      aim_sub := fun h x y => (hs.model i).aim_sub h x.1 (y.1, y.2.1)
      move_prob := fun x hx => ((hs.model i).move_prob x.1 (cut_left_ne hx).2).map _
      menu_nonempty := fun x hx => (hs.model i).menu_nonempty x.1 (cut_left_ne hx).2
      moveOf_prob := fun x hx a ha =>
        ((hs.model i).moveOf_prob x.1 (cut_left_ne hx).2 a ha).map _ }
  humans_pos := hs.humans_pos
  enter_prob i x cμ hc := by
    obtain ⟨cμ₀, h₀, rfl⟩ := Option.map_eq_some_iff.1 hc
    exact (hs.enter_prob i x.1 cμ₀ h₀).map _
  exit_prob c e he := by
    obtain ⟨x, k⟩ := e
    rcases k with _ | k
    · rw [cut_exit_zero]
      exact Meas.isProb_pure _
    · rw [cut_exit_succ]
      exact (hs.exit_prob c x ((cut_terminal_succ Hy c x k).symm.trans he)).map _

end Laws

/-- **The metric for plays that end applies to every cut play**: the cut hierarchy, with the count 1
at the cut, is in its class.

* `[∀ (i : ι), Nonempty (St i)]`: each `St i` is not empty
* `hs`, `hV`: `Hy.Sound`; `∀ (h : H) (s : Sit ι St), 1 ≤ Vbar h s`
* `H`, `A`, `Ar`, `ι`, `St`: the players, the acts of a player and of the robot, the models and
  their states (implicit)
* `Hy`: the hierarchy (implicit), with `hs`: its data are sound
* `Vbar`: the counts at the edge (implicit), with `hV`: they are at least 1

The result is `TimeClass`. -/
theorem cut_timeClass {H A Ar ι : Type} {St : ι → Type} [∀ i, Nonempty (St i)]
    {Hy : Hierarchy ℝ RandTime H A Ar ι St} (hs : Hy.Sound) {Vbar : H → Sit ι St → ℝ}
    (hV : ∀ h s, 1 ≤ Vbar h s) :
    TimeClass ι (fun i => St i × ℕ) Hy.cut fun h => cutEdge 1 (Vbar h) where
  lawful := cut_lawful Hy
  sound := cut_sound hs
  flow := cut_flowLaw Hy
  one_le h s := by
    show 1 ≤ cutEdge 1 (Vbar h) s
    unfold cutEdge
    split_ifs
    exacts [le_rfl, hV h _]

end SafeAgents

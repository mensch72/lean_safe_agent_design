import Trial.Power.RefineRandom
import Trial.Power.StayCount
import Trial.Power.StayLength

/-!
# A finer model that records events on the way

The coarse model says: from this state one goes on after some time, and lands there. A finer model
records in addition what happens on the way, for example each stop of the train on which one sits.
Nobody can choose anything there, and the chances of the landings stay as they are. What does the
count do?

* **The refined hierarchy** `Hierarchy.ticks`: in the state `x` of the model `i`, `n i x` events are
  recorded, at the times `t i x 1, …, t i x (n i x)` after the arrival. A state is a state with the
  number of the events since the arrival. The hierarchy is lawful and sound if the coarse one is
  (`ticks_lawful`, `ticks_sound`), and no wait is negative if the events are in order and lie before
  the earliest end of the stay (`ticks_wait_nonneg`).
* **Its count** (`stayCount_ticks`) is the count of the coarse hierarchy with another value for each
  stay (`Hierarchy.stayCount`): each event brings what it is worth, discounted by its time. For the
  count of the note (`count_ticks`) the value of the stay in `x` rises from 1 to
  `1 + ∑ₖ e^(−ζ ω_H tₖ)`. So each recorded event adds a goal, whatever its volume may be measured
  by, and no yardstick of volume makes up for it.
* **A family that is closed** (`stayCount_ticks_family`): let a stay of the length `d` have the
  value `α + λ stayLen(d)`, `stayLen(d) = ∫₀^d e^(−ζ ω_H t) dt`. If the finer hierarchy uses the
  same `α` and `λ`, its count is the one of the coarse hierarchy plus `α` for each recorded event.
  For `α = 0` nothing changes at all (`stayCount_ticks_time`): this is a count of time and not of
  events. By `stay_cut_iff` and `stay_event_iff` (`StayLength.lean`) there are no other such values.

`RefineTimeRandom.lean` has events at random times.
-/

open Filter Topology

namespace SafeAgents

variable {H A Ar : Type}

/-! ### The model with events on the way -/

/-- **The model that records events on the way.** In the state `x`, `n x` events are recorded, at
the times `t x 1, …, t x (n x)` after the arrival (`t x 0 = 0`). A state is a state with the number
of events since the arrival. From `(x, k)` with `k < n x` one comes to the next event for sure;
after the last event the move of the coarse model takes place, and what is left of its wait. An
event has the volume `p₀`, that is, 1 after division by the yardstick. What the robot does takes
effect in the last one of these steps; in the steps before all its actions have the same effect.

* `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `M`: the model
* `N`: a bound on the numbers of events
* `p₀`: the yardstick
* `n`: the number of events in each state
* `t`: their times

The result is a model on the states with a label. Its laws are read at its waypoints only. -/
noncomputable def WayModel.ticks {X : Type} (M : WayModel ℝ ℝ H A Ar X) (N : ℕ) (p₀ : ℝ)
    (n : X → ℕ) (t : X → ℕ → ℝ) : WayModel ℝ ℝ H A Ar (X × Fin (N + 1)) where
  terminal z := M.terminal z.1
  stateW z := if z.2 = 0 then M.stateW z.1 else p₀
  actW := M.actW
  ways h z := if z.2.1 < n z.1 then {(none, (z.1, Fin.ofNat (N + 1) (z.2.1 + 1)))} else
    (M.ways h z.1).map ⟨fun y => (y.1, (y.2, 0)), fun a b hab => by
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext hab.1 hab.2.1⟩
  aimLaw h z y := if z.2.1 < n z.1 then Meas.pure (t z.1 (z.2.1 + 1) - t z.1 z.2.1) else
    Meas.map (fun d => d - t z.1 (n z.1)) (M.aimLaw h z.1 (y.1, y.2.1))
  moveLaw z := if z.2.1 < n z.1 then
      Meas.pure (t z.1 (z.2.1 + 1) - t z.1 z.2.1, (z.1, Fin.ofNat (N + 1) (z.2.1 + 1))) else
    Meas.map (fun dx => (dx.1 - t z.1 (n z.1), (dx.2, 0))) (M.moveLaw z.1)
  robotMenu z := M.robotMenu z.1
  moveLawOf z a := if z.2.1 < n z.1 then
      Meas.pure (t z.1 (z.2.1 + 1) - t z.1 z.2.1, (z.1, Fin.ofNat (N + 1) (z.2.1 + 1))) else
    Meas.map (fun dx => (dx.1 - t z.1 (n z.1), (dx.2, 0))) (M.moveLawOf z.1 a)
  rank z := M.rank z.1 * (N + 1) + (N - z.2.1)

/-- The label after the next event.

* `N`: the bound on the labels (implicit)
* `k`, `hk`: a number below `N` (implicit)

The result is `((k + 1 : Fin (N + 1)) : ℕ) = k + 1`. -/
theorem tick_next_val {N k : ℕ} (hk : k < N) : (Fin.ofNat (N + 1) (k + 1)).1 = k + 1 :=
  Nat.mod_eq_of_lt (by omega)

namespace Hierarchy

variable {ι : Type} {St : ι → Type} {Hy : Hierarchy ℝ ℝ H A Ar ι St}

/-- **The hierarchy that records events on the way** in every model. What a hand-over enters has the
label 0.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy
* `N`: a bound on the numbers of events
* `p₀`: the yardstick
* `n`: the number of events in each state of each model
* `t`: their times

The result is a hierarchy on the states with a label. -/
noncomputable def ticks (Hy : Hierarchy ℝ ℝ H A Ar ι St) (N : ℕ) (p₀ : ℝ)
    (n : (i : ι) → St i → ℕ) (t : (i : ι) → St i → ℕ → ℝ) :
    Hierarchy ℝ ℝ H A Ar ι fun i => St i × Fin (N + 1) where
  model i := (Hy.model i).ticks N p₀ (n i) (t i)
  humans := Hy.humans
  root := Hy.root
  parent := Hy.parent
  depth := Hy.depth
  enter i z := (Hy.enter i z.1).map fun cμ => ⟨cμ.1, Meas.map (fun x => (x, 0)) cμ.2⟩
  exit c z := Meas.map (fun x => (x, 0)) (Hy.exit c z.1)
  rank s := Hy.rank (forget s) * (N + 1) + s.head?.elim 0 fun iz => N - iz.2.2.1

variable {N : ℕ} {p₀ : ℝ} {n : (i : ι) → St i → ℕ} {t : (i : ι) → St i → ℕ → ℝ}

/-- The hand-overs are those of the hierarchy with micro-landings, which also only adds a label.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `N`, `p₀`, `n`, `t`: the refined hierarchy (implicit)
* `P`: any shares
* `s`: a situation with labels

The result is an equality. -/
theorem hand_ticks (P : (i : ι) → St i → St i → Fin (N + 1) → ℝ)
    (s : Sit ι fun i => St i × Fin (N + 1)) :
    (Hy.ticks N p₀ n t).hand s = (Hy.micro (N + 1) P).hand s := by
  cases s <;> rfl

/-- **The refined hierarchy is lawful** if the coarse one is.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `N`, `n`: the hierarchy, the bound and the numbers (implicit)
* `hl`: the coarse hierarchy is lawful
* `hn`: `N` is a bound on the numbers of events
* `p₀`, `t`: the yardstick and the times

The result is `(Hy.ticks N p₀ n t).Lawful`. -/
theorem ticks_lawful (hl : Hy.Lawful) (hn : ∀ i x, n i x ≤ N) (p₀ : ℝ)
    (t : (i : ι) → St i → ℕ → ℝ) : (Hy.ticks N p₀ n t).Lawful := by
  have key : ∀ {a b c d : ℕ}, a < b → c ≤ N → a * (N + 1) + c < b * (N + 1) + d :=
    fun {a b c d} hab hc => by
      have h1 : (a + 1) * (N + 1) ≤ b * (N + 1) := Nat.mul_le_mul_right _ hab
      have h2 : (a + 1) * (N + 1) = a * (N + 1) + (N + 1) := by ring
      omega
  have hhead : ∀ s : Sit ι fun i => St i × Fin (N + 1),
      (s.head?.elim 0 fun iz => N - iz.2.2.1) ≤ N := fun s => by
    cases s with
    | nil => exact Nat.zero_le _
    | cons iz up => exact Nat.sub_le _ _
  have hstep : ∀ (i : ι) (z : St i × Fin (N + 1)), (Hy.model i).terminal z.1 = false → ∀ h,
      ∀ y ∈ ((Hy.model i).ticks N p₀ (n i) (t i)).ways h z,
        (y.2.1 = z.1 ∧ N - y.2.2.1 < N - z.2.1) ∨ ∃ y₀ ∈ (Hy.model i).ways h z.1, y₀.2 = y.2.1 := by
    intro i z _ h y hy
    change y ∈ (if z.2.1 < n i z.1 then _ else _) at hy
    split_ifs at hy with hk
    · rw [Finset.mem_singleton.1 hy]
      refine Or.inl ⟨rfl, ?_⟩
      show N - (Fin.ofNat (N + 1) (z.2.1 + 1)).1 < _
      have := hn i z.1
      rw [tick_next_val (by omega)]
      omega
    · obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_map.1 hy
      exact Or.inr ⟨y₀, hy₀, rfl⟩
  refine ⟨fun s μ hμ s' hs' => ?_, fun i z up hh hterm h y hy => ?_, fun i z hterm h y hy => ?_⟩
  · rw [hand_ticks fun _ _ _ _ => 0] at hμ
    exact key ((micro_lawful hl fun _ _ _ _ => 0).hand s μ hμ s' hs') (hhead s')
  · have h1 := hand_micro (Hy := Hy) (P := fun _ _ _ (_ : Fin (N + 1)) => 0) (⟨i, z⟩ :: up)
    rw [← hand_ticks (p₀ := p₀) (n := n) (t := t), hh] at h1
    rcases hstep i z hterm h y hy with ⟨e, hlt⟩ | ⟨y₀, hy₀, e⟩
    · show Hy.rank (⟨i, y.2.1⟩ :: forget up) * (N + 1) + (N - y.2.2.1) <
        Hy.rank (⟨i, z.1⟩ :: forget up) * (N + 1) + (N - z.2.1)
      rw [e]
      omega
    · refine key ?_ (Nat.sub_le _ _)
      show Hy.rank (⟨i, y.2.1⟩ :: forget up) < Hy.rank (⟨i, z.1⟩ :: forget up)
      rw [← e]
      exact hl.way i z.1 (forget up) h1.symm hterm h y₀ hy₀
  · rcases hstep i z hterm h y hy with ⟨e, hlt⟩ | ⟨y₀, hy₀, e⟩
    · show (Hy.model i).rank y.2.1 * (N + 1) + (N - y.2.2.1) <
        (Hy.model i).rank z.1 * (N + 1) + (N - z.2.1)
      rw [e]
      omega
    · refine key ?_ (Nat.sub_le _ _)
      show (Hy.model i).rank y.2.1 < _
      rw [← e]
      exact hl.model_rank i z.1 hterm h y₀ hy₀

/-- **The refined hierarchy is sound** if the coarse one is.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`: the hierarchy (implicit)
* `hs`: the coarse hierarchy is sound
* `N`, `n`, `t`: the bound, the numbers and the times
* `p₀`, `hp`: the yardstick, a positive number (the first one implicit)

The result is `(Hy.ticks N p₀ n t).Sound`. -/
theorem ticks_sound (hs : Hy.Sound) (N : ℕ) {p₀ : ℝ} (hp : 0 < p₀) (n : (i : ι) → St i → ℕ)
    (t : (i : ι) → St i → ℕ → ℝ) : (Hy.ticks N p₀ n t).Sound where
  model i := by
    refine ⟨fun z => ?_, (hs.model i).actW_pos, fun h z y => ?_, fun z hz => ?_,
      fun z hz => (hs.model i).menu_nonempty z.1 hz, fun z hz a ha => ?_⟩
    · show 0 < if z.2 = 0 then _ else p₀
      split_ifs
      · exact (hs.model i).stateW_pos z.1
      · exact hp
    · show Meas.IsSubProb (if z.2.1 < n i z.1 then _ else _)
      split_ifs
      · exact ⟨(Meas.isProb_pure _).1, (Meas.isProb_pure _).2.le⟩
      · obtain ⟨h0, h1⟩ := (hs.model i).aim_sub h z.1 (y.1, y.2.1)
        refine ⟨?_, (Meas.mass_map _ _).trans_le h1⟩
        rw [Meas.map_eq_bind]
        exact Meas.NonNeg.bind h0 fun a _ => (Meas.isProb_pure _).1
    · show Meas.IsProb (if z.2.1 < n i z.1 then _ else _)
      split_ifs
      · exact Meas.isProb_pure _
      · exact ((hs.model i).move_prob z.1 hz).map _
    · show Meas.IsProb (if z.2.1 < n i z.1 then _ else _)
      split_ifs
      · exact Meas.isProb_pure _
      · exact ((hs.model i).moveOf_prob z.1 hz a ha).map _
  humans_pos := hs.humans_pos
  enter_prob i z cμ h := by
    obtain ⟨cμ₀, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (hs.enter_prob i z.1 cμ₀ h1).map _
  exit_prob c e he := (hs.exit_prob c e.1 he).map _

/-- **No wait of the refined hierarchy is negative** if the events are in order and lie before the
earliest end of the stay.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy
* `N`, `p₀`, `n`, `t`: the refinement
* `hord`: the times of the events are in order
* `hend`: they are at most as late as every wait of the coarse model that can occur
* `i`, `h`, `z`, `y`: a model, a human, a state with a label and a waypoint
* `hy`: `y` is a waypoint there
* `d`, `hd`: a wait that can occur

The result is `0 ≤ d`. -/
theorem ticks_wait_nonneg (Hy : Hierarchy ℝ ℝ H A Ar ι St) (N : ℕ) (p₀ : ℝ)
    (n : (i : ι) → St i → ℕ) (t : (i : ι) → St i → ℕ → ℝ)
    (hord : ∀ i x k, k < n i x → t i x k ≤ t i x (k + 1))
    (hend : ∀ i x h, ∀ y ∈ (Hy.model i).ways h x, ∀ d ∈ ((Hy.model i).aimLaw h x y).support,
      t i x (n i x) ≤ d)
    (i : ι) (h : H) (z : St i × Fin (N + 1)) (y : Option A × (St i × Fin (N + 1)))
    (hy : y ∈ ((Hy.ticks N p₀ n t).model i).ways h z) (d : ℝ)
    (hd : d ∈ (((Hy.ticks N p₀ n t).model i).aimLaw h z y).support) : 0 ≤ d := by
  classical
  change y ∈ (if z.2.1 < n i z.1 then _ else _) at hy
  change d ∈ (if z.2.1 < n i z.1 then _ else _ : Meas ℝ ℝ).support at hd
  split_ifs at hy hd with hk
  · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hd)]
    exact sub_nonneg.2 (hord i z.1 z.2.1 hk)
  · obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_map.1 hy
    obtain ⟨d₀, hd₀, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hd)
    exact sub_nonneg.2 (hend i z.1 h y₀ hy₀ d₀ hd₀)

/-! ### The count of the refined hierarchy -/

/-- After a hand-over the finest model has the label 0.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `N`, `p₀`, `n`, `t`: the refined hierarchy (implicit)
* `s`, `μ`, `hμ`: at the situation `s` there is a hand-over with the law `μ` (the first two
  implicit)
* `s'`, `hs'`: a situation that can follow (the first one implicit)

The result says that the first entry of `s'` has the label 0. -/
theorem ticks_hand_label {s : Sit ι fun i => St i × Fin (N + 1)}
    {μ : Meas ℝ (Sit ι fun i => St i × Fin (N + 1))} (hμ : (Hy.ticks N p₀ n t).hand s = some μ)
    {s' : Sit ι fun i => St i × Fin (N + 1)} (hs' : s' ∈ μ.support) :
    ∃ (i : ι) (x : St i) (up : Sit ι fun i => St i × Fin (N + 1)), s' = ⟨i, (x, 0)⟩ :: up := by
  classical
  cases s with
  | nil => exact absurd hμ (by simp [hand])
  | cons iz up =>
    obtain ⟨i, x, j⟩ := iz
    change (if (Hy.model i).terminal x then _ else _) = some μ at hμ
    split_ifs at hμ with ht
    · cases up with
      | nil => exact absurd hμ (by simp [exitStep])
      | cons kz up' =>
        have e : (Hy.ticks N p₀ n t).exitStep i (x, j) (kz :: up') = some (Meas.map
            (fun x' => (⟨Hy.parent i, (x', 0)⟩ : Σ i, St i × Fin (N + 1)) :: up') (Hy.exit i x)) :=
          congrArg some (Meas.map_map _ _ _)
        rw [e] at hμ
        rw [← Option.some.inj hμ] at hs'
        obtain ⟨x', _, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hs')
        exact ⟨_, _, _, rfl⟩
    · cases he : Hy.enter i x with
      | none =>
        have e : (Hy.ticks N p₀ n t).enterStep i (x, j) up = none := by
          show Option.map _ (Option.map _ (Hy.enter i x)) = none
          rw [he]
          rfl
        rw [e] at hμ
        exact absurd hμ (by simp)
      | some cμ =>
        have e : (Hy.ticks N p₀ n t).enterStep i (x, j) up = some (Meas.map
            (fun z => (⟨cμ.1, (z, 0)⟩ : Σ i, St i × Fin (N + 1)) :: ⟨i, (x, j)⟩ :: up) cμ.2) := by
          show Option.map _ (Option.map _ (Hy.enter i x)) = _
          rw [he]
          exact congrArg some (Meas.map_map _ _ _)
        rw [e] at hμ
        rw [← Option.some.inj hμ] at hs'
        obtain ⟨z, _, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hs')
        exact ⟨_, _, _, rfl⟩

/-- A power of a discount factor is the factor for another rate.

* `ω`, `d`: the rate and the wait
* `ζ`: the exponent

The result is an equality. -/
theorem expFactor_rpow (ω d ζ : ℝ) : expFactor ω d ^ ζ = expFactor (ζ * ω) d := by
  unfold expFactor
  rw [← Real.exp_mul]
  congr 1
  ring

/-- The term of the way to the next event is the discount of the wait.

* `H`, `A`, `Ar`, `ι`, `St`, `N`, `n`, `t`: the data of the refined hierarchy (implicit)
* `Hy`: the coarse hierarchy
* `p₀`, `hp`: the yardstick, positive (the first one implicit)
* `hn`: `N` is a bound on the numbers of events
* `ζ`, `ω`: the exponent and the rate
* `h`, `i`, `x`, `k`: the human, the model, its state and the label
* `hk`: another event comes

The result is an equality. -/
theorem tick_term (Hy : Hierarchy ℝ ℝ H A Ar ι St) (hp : 0 < p₀) (hn : ∀ i x, n i x ≤ N)
    (ζ ω : ℝ) (h : H) (i : ι) (x : St i) (k : Fin (N + 1)) (hk : k.1 < n i x) :
    ((Hy.ticks N p₀ n t).model i).wayTerm (termReal ζ) p₀ (expFactor ω) h (x, k)
        (none, (x, Fin.ofNat (N + 1) (k.1 + 1))) =
      expFactor (ζ * ω) (t i x (k.1 + 1) - t i x k.1) := by
  have hne : (Fin.ofNat (N + 1) (k.1 + 1)) ≠ 0 := fun h0 => by
    have h1 := congrArg Fin.val h0
    rw [tick_next_val (by have := hn i x; omega)] at h1
    exact absurd h1 (by simp)
  show termReal ζ (1 * (if Fin.ofNat (N + 1) (k.1 + 1) = 0 then (Hy.model i).stateW x else p₀) / p₀)
    (Meas.expect (if k.1 < n i x then Meas.pure (t i x (k.1 + 1) - t i x k.1) else _) _) = _
  rw [ite_eq_right hne, ite_eq_left hk, Meas.expect_pure, one_mul, div_self hp.ne', termReal,
    Real.one_rpow, one_mul, expFactor_rpow]

/-- The term of a landing after the last event: the discount of the time passed is taken back.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `N`, `n`, `t`: the refined hierarchy (implicit)
* `hs`: the coarse hierarchy is sound
* `p₀`: the yardstick (implicit)
* `ζ`, `ω`: the exponent and the rate
* `h`, `i`, `x`, `k`: the human, the model, its state and the label
* `hk`: no other event comes
* `y`: a waypoint of the coarse model

The result is an equality. -/
theorem tick_term_last (hs : Hy.Sound) (ζ ω : ℝ) (h : H) (i : ι) (x : St i) (k : Fin (N + 1))
    (hk : ¬ k.1 < n i x) (y : Option A × St i) :
    ((Hy.ticks N p₀ n t).model i).wayTerm (termReal ζ) p₀ (expFactor ω) h (x, k)
        (y.1, (y.2, 0)) =
      expFactor (ζ * ω) (-t i x (n i x)) *
        (Hy.model i).wayTerm (termReal ζ) p₀ (expFactor ω) h x y := by
  have hq := (way_nonneg hs (disc := expFactor ω) (fun d => (expFactor_pos _ _).le) h i x y).2
  have e : Meas.expect (Meas.map (fun d => d - t i x (n i x)) ((Hy.model i).aimLaw h x y))
      (expFactor ω) = expFactor ω (-t i x (n i x)) * (Hy.model i).aimQ (expFactor ω) h x y := by
    rw [Meas.expect_map, WayModel.aimQ, ← smul_eq_mul, ← Meas.expect_smul_fun]
    congr 1
    funext d
    rw [smul_eq_mul, ← expFactor_add]
    congr 1
    ring
  show termReal ζ (y.1.elim 1 ((Hy.model i).actW h) *
      (if (0 : Fin (N + 1)) = 0 then (Hy.model i).stateW y.2 else p₀) / p₀)
    (Meas.expect (if k.1 < n i x then _ else _) _) = _
  rw [ite_eq_left rfl, ite_eq_right hk, e]
  show termReal ζ _ _ = _ * termReal ζ _ _
  unfold termReal
  rw [Real.mul_rpow (expFactor_pos _ _).le hq, expFactor_rpow]
  show _ = _ * ((y.1.elim 1 ((Hy.model i).actW h) * (Hy.model i).stateW y.2 / p₀) ^ (1 - ζ) * _)
  ring

/-- The value of a situation of the refined hierarchy, from the values `S` of the coarse one: at the
label `k` what has been passed is taken away, and what is left is counted from the present moment.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: as in `Hierarchy.ticks` (implicit)
* `Hy`: the coarse hierarchy
* `n`, `t`: the numbers and the times of the events
* `ρ`: the rate at which later things count less
* `u`: the values of the parts of a stay, for each situation and each number of an event
* `S`: the values of the coarse situations
* the last argument: the situation with labels

The result is a real number. -/
noncomputable def tickValue (Hy : Hierarchy ℝ ℝ H A Ar ι St) (n : (i : ι) → St i → ℕ)
    (t : (i : ι) → St i → ℕ → ℝ) (ρ : ℝ) (u : Sit ι St → ℕ → ℝ) (S : Sit ι St → ℝ) :
    (Sit ι fun i => St i × Fin (N + 1)) → ℝ
  | [] => S []
  | iz :: up =>
    if (Hy.hand (⟨iz.1, iz.2.1⟩ :: forget up)).isSome ∨ (Hy.model iz.1).terminal iz.2.1 = true then
      S (⟨iz.1, iz.2.1⟩ :: forget up)
    else expFactor ρ (-t iz.1 iz.2.1 (min iz.2.2.1 (n iz.1 iz.2.1))) *
      (S (⟨iz.1, iz.2.1⟩ :: forget up) - ∑ k ∈ Finset.range (min iz.2.2.1 (n iz.1 iz.2.1)),
        expFactor ρ (t iz.1 iz.2.1 k) * u (⟨iz.1, iz.2.1⟩ :: forget up) k) +
      (u (⟨iz.1, iz.2.1⟩ :: forget up) iz.2.2.1 -
        u (⟨iz.1, iz.2.1⟩ :: forget up) (min iz.2.2.1 (n iz.1 iz.2.1)))

/-- At the label 0 it is the value of the coarse situation.

* `H`, `A`, `Ar`, `ι`, `St`, `N`, `n`, `t`: as in `tickValue` (implicit)
* `Hy`, `ρ`, `u`, `S`: as in `tickValue`
* `ht`: the times begin at 0
* `i`, `x`, `up`: the situation

The result is an equality. -/
theorem tickValue_zero (Hy : Hierarchy ℝ ℝ H A Ar ι St) (ht : ∀ i x, t i x 0 = 0) (ρ : ℝ)
    (u : Sit ι St → ℕ → ℝ) (S : Sit ι St → ℝ) (i : ι) (x : St i)
    (up : Sit ι fun i => St i × Fin (N + 1)) :
    Hy.tickValue n t ρ u S (⟨i, (x, 0)⟩ :: up) = S (⟨i, x⟩ :: forget up) := by
  show (if _ then _ else _) = _
  split_ifs
  · rfl
  · simp [ht, expFactor_zero]

/-- At a label up to the last event, in a state that one can stay in.

* `H`, `A`, `Ar`, `ι`, `St`, `N`, `n`, `t`: as in `tickValue` (implicit)
* `Hy`, `ρ`, `u`, `S`: as in `tickValue`
* `i`, `x`, `k`, `up`: the situation (implicit)
* `hh`, `hx`: it is settled, and the state is not terminal
* `hk`: the label is a number of an event of the state

The result is an equality. -/
theorem tickValue_stay (Hy : Hierarchy ℝ ℝ H A Ar ι St) (ρ : ℝ) (u : Sit ι St → ℕ → ℝ)
    (S : Sit ι St → ℝ) {i : ι} {x : St i} {k : Fin (N + 1)}
    {up : Sit ι fun i => St i × Fin (N + 1)} (hh : Hy.hand (⟨i, x⟩ :: forget up) = none)
    (hx : (Hy.model i).terminal x = false) (hk : k.1 ≤ n i x) :
    Hy.tickValue n t ρ u S (⟨i, (x, k)⟩ :: up) = expFactor ρ (-t i x k.1) *
      (S (⟨i, x⟩ :: forget up) -
        ∑ j ∈ Finset.range k.1, expFactor ρ (t i x j) * u (⟨i, x⟩ :: forget up) j) := by
  refine (ite_eq_right (by rw [hh, hx]; simp)).trans ?_
  simp only [min_eq_left hk, sub_self, add_zero]

/-- **How to solve an equation on the refined hierarchy.** Let `R s f` be the right side of a linear
equation at the situation `s`, for the values `f`. If a hand-over takes the mean, the edge has given
values, the step to the next event adds `u` and discounts by its length, and the last step adds `u`
and has the discount of the coarse move without the time passed, then `tickValue` solves it.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `N`, `p₀`, `n`, `t`: the refined hierarchy (implicit)
* `hn`: `N` is a bound on the numbers of events
* `ht`: the times begin at 0
* `ρ`: the rate
* `u`: the values of the parts of the stays
* `S`: the values of the coarse situations
* `R`: the right side of the equation
* `h1`, `h1'`: a hand-over takes the mean, in the refined and in the coarse hierarchy
* `h2`: the edge
* `h3`: the steps to the next event
* `h4`: the last step
* `s`: a situation with labels

The result is the equation. -/
theorem tickValue_solves (hn : ∀ i x, n i x ≤ N) (ht : ∀ i x, t i x 0 = 0) (ρ : ℝ)
    (u : Sit ι St → ℕ → ℝ) (S : Sit ι St → ℝ)
    (R : (Sit ι fun i => St i × Fin (N + 1)) → ((Sit ι fun i => St i × Fin (N + 1)) → ℝ) → ℝ)
    (h1 : ∀ s μ, (Hy.ticks N p₀ n t).hand s = some μ → ∀ f, R s f = Meas.expect μ f)
    (h1' : ∀ s μ, Hy.hand s = some μ → S s = Meas.expect μ S)
    (h2 : ∀ s, (Hy.ticks N p₀ n t).hand s = none → (Hy.ticks N p₀ n t).atEdge s = true →
      ∀ f, R s f = S (forget s))
    (h3 : ∀ i x (k : Fin (N + 1)) up, (Hy.ticks N p₀ n t).hand (⟨i, (x, k)⟩ :: up) = none →
      (Hy.model i).terminal x = false → k.1 < n i x → ∀ f, R (⟨i, (x, k)⟩ :: up) f =
        u (⟨i, x⟩ :: forget up) k.1 + expFactor ρ (t i x (k.1 + 1) - t i x k.1) *
          f (⟨i, (x, Fin.ofNat (N + 1) (k.1 + 1))⟩ :: up))
    (h4 : ∀ i x (k : Fin (N + 1)) up, (Hy.ticks N p₀ n t).hand (⟨i, (x, k)⟩ :: up) = none →
      Hy.hand (⟨i, x⟩ :: forget up) = none → (Hy.model i).terminal x = false → ¬ k.1 < n i x →
      ∀ f, (∀ y, f (⟨i, (y, 0)⟩ :: up) = S (⟨i, y⟩ :: forget up)) →
        R (⟨i, (x, k)⟩ :: up) f = u (⟨i, x⟩ :: forget up) k.1 + expFactor ρ (-t i x (n i x)) *
          (S (⟨i, x⟩ :: forget up) - ∑ j ∈ Finset.range (n i x + 1),
            expFactor ρ (t i x j) * u (⟨i, x⟩ :: forget up) j))
    (s : Sit ι fun i => St i × Fin (N + 1)) :
    Hy.tickValue n t ρ u S s = R s (Hy.tickValue n t ρ u S) := by
  have h0 := hand_micro (Hy := Hy) (P := fun _ _ _ (_ : Fin (N + 1)) => 0) s
  rw [← hand_ticks (p₀ := p₀) (n := n) (t := t)] at h0
  cases hμ : (Hy.ticks N p₀ n t).hand s with
  | some μ =>
    rw [hμ] at h0
    have hc : Hy.hand (forget s) = some (Meas.map forget μ) := h0.symm
    rw [h1 s μ hμ]
    have e1 : Hy.tickValue n t ρ u S s = S (forget s) := by
      cases s with
      | nil => rfl
      | cons iz up =>
        exact ite_eq_left (Or.inl (by
          show (Hy.hand (forget (iz :: up))).isSome = true
          rw [hc]; rfl))
    rw [e1, h1' _ _ hc, Meas.expect_map]
    refine Meas.expect_congr fun s' hs' => ?_
    obtain ⟨i, x, up, rfl⟩ := ticks_hand_label hμ hs'
    rw [tickValue_zero Hy ht]
    rfl
  | none =>
    rw [hμ] at h0
    have hc : Hy.hand (forget s) = none := h0.symm
    cases s with
    | nil => exact (h2 _ hμ rfl _).symm
    | cons iz up =>
      obtain ⟨i, x, k⟩ := iz
      change Hy.hand (⟨i, x⟩ :: forget up) = none at hc
      cases hterm : (Hy.model i).terminal x with
      | true => exact (ite_eq_left (Or.inr hterm)).trans (h2 _ hμ hterm _).symm
      | false =>
        by_cases hk : k.1 < n i x
        · rw [h3 i x k up hμ hterm hk, tickValue_stay Hy ρ u S hc hterm hk.le]
          have hv : (Fin.ofNat (N + 1) (k.1 + 1)).1 = k.1 + 1 :=
            tick_next_val (by have := hn i x; omega)
          rw [tickValue_stay Hy ρ u S hc hterm (hv.trans_le (Nat.succ_le_of_lt hk)), hv,
            Finset.sum_range_succ, ← mul_assoc, ← expFactor_add]
          have e3 : t i x (k.1 + 1) - t i x k.1 + -t i x (k.1 + 1) = -t i x k.1 := by ring
          have e4 : expFactor ρ (-t i x k.1) * expFactor ρ (t i x k.1) = 1 := by
            rw [← expFactor_add, neg_add_cancel, expFactor_zero]
          rw [e3]
          linear_combination (u (⟨i, x⟩ :: forget up) k.1) * e4
        · rw [h4 i x k up hμ hc hterm hk _ fun y => tickValue_zero Hy ht ρ u S i y up,
            Finset.sum_range_succ]
          refine (ite_eq_right (by rw [hc, hterm]; simp)).trans ?_
          simp only [min_eq_right (not_lt.1 hk)]
          have e4 : expFactor ρ (-t i x (n i x)) * expFactor ρ (t i x (n i x)) = 1 := by
            rw [← expFactor_add, neg_add_cancel, expFactor_zero]
          linear_combination (u (⟨i, x⟩ :: forget up) (n i x)) * e4

/-- **The count of a hierarchy that records events on the way, at every event**: what has been
passed is taken away from the count of the coarse hierarchy with another value for each stay, and
the rest is counted from the present moment (`tickValue_stay`).

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `N`, `p₀`, `n`, `t`: the refined hierarchy (implicit)
* `hl`, `hs`: the coarse hierarchy is lawful and sound
* `hn`: `N` is a bound on the numbers of events
* `hp`: the yardstick is positive
* `ht`: the times begin at 0
* `ζ`, `ω`: the exponent and the rate of the persons
* `u`: the value of the part of a stay that follows the `k`-th event
* `Vbar`, `h`: the values at the edge, which do not read the labels, and the human

The result is an equality of functions. -/
theorem stayCount_ticks_eq (hl : Hy.Lawful) (hs : Hy.Sound) (hn : ∀ i x, n i x ≤ N) (hp : 0 < p₀)
    (ht : ∀ i x, t i x 0 = 0) (ζ ω : ℝ) (u : (i : ι) → St i → ℕ → ℝ) (Vbar : H → Sit ι St → ℝ)
    (h : H) :
    (Hy.ticks N p₀ n t).stayCount (termReal ζ) p₀ (expFactor ω)
        (fun i z => u i z.1 z.2.1) (fun h s => Vbar h (forget s)) h =
      Hy.tickValue n t (ζ * ω) (fun s k => match s with | [] => 0 | ix :: _ => u ix.1 ix.2 k)
        (Hy.stayCount (termReal ζ) p₀ (expFactor ω)
          (fun i x => ∑ k ∈ Finset.range (n i x + 1), expFactor (ζ * ω) (t i x k) * u i x k)
          Vbar h) := by
  refine (stayCount_unique (ticks_lawful hl hn p₀ t) _ _ _ _ _ _ _ ?_).symm
  refine tickValue_solves (p₀ := p₀) hn ht (ζ * ω) _ _ (fun s f => stayConst _ _ _ s +
    Meas.expect (countKern _ (termReal ζ) p₀ (expFactor ω) h s) f)
    (fun s μ hμ f => stayConst_add_expect_hand _ _ _ _ _ _ _ _ hμ)
    (fun s μ hμ => stayCount_hand hl _ _ _ _ _ _ hμ) (fun s hh he f => ?_)
    (fun i x k up hh hx hk f => ?_) fun i x k up hh hc hx hk f hf => ?_
  · refine (stayConst_add_expect_edge _ _ _ _ _ _ _ _ hh he).trans ?_
    have h0 := hand_micro (Hy := Hy) (P := fun _ _ _ (_ : Fin (N + 1)) => 0) s
    rw [← hand_ticks (p₀ := p₀) (n := n) (t := t), hh] at h0
    exact (stayCount_edge hl _ _ _ _ _ _ h0.symm (by cases s <;> exact he)).symm
  · refine (stayConst_add_expect_move _ _ _ _ _ _ _ _ hh hx).trans ?_
    have hw : ((Hy.ticks N p₀ n t).model i).ways h (x, k) =
        {(none, (x, Fin.ofNat (N + 1) (k.1 + 1)))} := ite_eq_left hk
    rw [hw, Finset.sum_singleton, tick_term Hy hp hn ζ ω h i x k hk]
  · refine (stayConst_add_expect_move _ _ _ _ _ _ _ _ hh hx).trans ?_
    have hw : ((Hy.ticks N p₀ n t).model i).ways h (x, k) =
        ((Hy.model i).ways h x).map ⟨fun y => (y.1, (y.2, 0)), fun a b hab => by
          simp only [Prod.mk.injEq] at hab
          exact Prod.ext hab.1 hab.2.1⟩ := ite_eq_right hk
    rw [hw, Finset.sum_map, stayCount_move hl _ _ _ _ _ _ hc hx, add_sub_cancel_left,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    show ((Hy.ticks N p₀ n t).model i).wayTerm (termReal ζ) p₀ (expFactor ω) h (x, k)
      (y.1, (y.2, 0)) * f (⟨i, (y.2, 0)⟩ :: up) = _
    rw [tick_term_last hs ζ ω h i x k hk y, hf, mul_assoc]

/-- **The count of a hierarchy that records events on the way is the count of the coarse one with
another value for each stay**: the values of its parts, discounted by the times at which they begin.
What the refined hierarchy gives to a stay may depend on the number of the event (`u`).

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `N`, `p₀`, `n`, `t`: the refined hierarchy (implicit)
* `hl`, `hs`: the coarse hierarchy is lawful and sound
* `hn`: `N` is a bound on the numbers of events
* `hp`: the yardstick is positive
* `ht`: the times begin at 0
* `ζ`, `ω`: the exponent and the rate of the persons
* `u`: the value of the part of a stay that follows the `k`-th event
* `Vbar`, `h`: the values at the edge, which do not read the labels, and the human
* `s`: a situation of the coarse hierarchy

The result is an equality. -/
theorem stayCount_ticks (hl : Hy.Lawful) (hs : Hy.Sound) (hn : ∀ i x, n i x ≤ N) (hp : 0 < p₀)
    (ht : ∀ i x, t i x 0 = 0) (ζ ω : ℝ) (u : (i : ι) → St i → ℕ → ℝ) (Vbar : H → Sit ι St → ℝ)
    (h : H) (s : Sit ι St) :
    (Hy.ticks N p₀ n t).stayCount (termReal ζ) p₀ (expFactor ω)
        (fun i z => u i z.1 z.2.1) (fun h s => Vbar h (forget s)) h (label (N + 1) s) =
      Hy.stayCount (termReal ζ) p₀ (expFactor ω)
        (fun i x => ∑ k ∈ Finset.range (n i x + 1), expFactor (ζ * ω) (t i x k) * u i x k)
        Vbar h s := by
  rw [stayCount_ticks_eq hl hs hn hp ht]
  cases s with
  | nil => rfl
  | cons ix up =>
    refine (tickValue_zero Hy ht (ζ * ω) _ _ ix.1 ix.2 (label (N + 1) up)).trans ?_
    rw [forget_label]

/-- **The count of the hierarchy that records events on the way.** Each event at the time `tₖ` of a
stay adds `e^(−ζ ω tₖ)` to the 1 of the stay. So the count grows with every event that is recorded,
although the person can do nothing about them.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `N`, `p₀`, `n`, `t`: the refined hierarchy (implicit)
* `hl`, `hs`: the coarse hierarchy is lawful and sound
* `hn`: `N` is a bound on the numbers of events
* `hp`: the yardstick is positive
* `ht`: the times begin at 0
* `ζ`, `ω`: the exponent and the rate of the persons
* `Vbar`, `h`: the values at the edge, which do not read the labels, and the human
* `s`: a situation of the coarse hierarchy

The result is an equality. -/
theorem count_ticks (hl : Hy.Lawful) (hs : Hy.Sound) (hn : ∀ i x, n i x ≤ N) (hp : 0 < p₀)
    (ht : ∀ i x, t i x 0 = 0) (ζ ω : ℝ) (Vbar : H → Sit ι St → ℝ) (h : H) (s : Sit ι St) :
    (Hy.ticks N p₀ n t).count (termReal ζ) p₀ (expFactor ω)
        (fun h s => Vbar h (forget s)) h (label (N + 1) s) =
      Hy.stayCount (termReal ζ) p₀ (expFactor ω)
        (fun i x => 1 + ∑ k ∈ Finset.range (n i x), expFactor (ζ * ω) (t i x (k + 1)))
        Vbar h s := by
  rw [← stayCount_one]
  refine (stayCount_ticks hl hs hn hp ht ζ ω (fun _ _ _ => 1) Vbar h s).trans ?_
  congr 1
  funext i x
  rw [Finset.sum_range_succ', ht, expFactor_zero, add_comm]
  simp

/-- The length of the part of a stay that follows the `k`-th event: up to the next event, or up to
the time `ℓ` after the last one.

* `n`: the number of events
* `t`: their times
* `ℓ`: the length of the whole stay
* `k`: the number of the part

The result is a real number. -/
def partLen (n : ℕ) (t : ℕ → ℝ) (ℓ : ℝ) (k : ℕ) : ℝ := if k < n then t (k + 1) - t k else ℓ - t n

/-- **The discounted lengths of the parts of a stay add up to that of the stay.**

* `ρ`: the rate
* `n`, `t`: the number and the times of the events
* `ht`: the times begin at 0
* `ℓ`: the length of the stay

The result is an equality. -/
theorem sum_partLen (ρ : ℝ) (n : ℕ) {t : ℕ → ℝ} (ht : t 0 = 0) (ℓ : ℝ) :
    ∑ k ∈ Finset.range (n + 1), expFactor ρ (t k) * stayLen ρ (partLen n t ℓ k) =
      stayLen ρ ℓ := by
  have h1 : ∀ m ≤ n, ∑ k ∈ Finset.range m, expFactor ρ (t k) * stayLen ρ (partLen n t ℓ k) =
      stayLen ρ (t m) := fun m => by
    induction m with
    | zero => intro _; rw [ht, stayLen_zero, Finset.sum_range_zero]
    | succ m ih =>
      intro hm
      have e : partLen n t ℓ m = t (m + 1) - t m := ite_eq_left (by omega)
      rw [Finset.sum_range_succ, ih (by omega), e, ← stayLen_add, add_sub_cancel]
  have e : partLen n t ℓ n = ℓ - t n := ite_eq_right (lt_irrefl n)
  rw [Finset.sum_range_succ, h1 n le_rfl, e, ← stayLen_add, add_sub_cancel]

/-- **A family of values for the stays that is closed under recording more events.** Let a stay of
the length `d` have the value `α + λ stayLen(d)`, in the coarse hierarchy and in the one that
records events on the way. Then the count of the finer one is that of the coarse one, plus `α` for
each event, discounted by its time.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `N`, `p₀`, `n`, `t`: the refined hierarchy (implicit)
* `hl`, `hs`: the coarse hierarchy is lawful and sound
* `hn`: `N` is a bound on the numbers of events
* `hp`: the yardstick is positive
* `ht`: the times begin at 0
* `ζ`, `ω`: the exponent and the rate of the persons
* `α`, `lam`: the value of an event and that of time
* `ℓ`: the length of the stay in each state
* `Vbar`, `h`: the values at the edge, which do not read the labels, and the human
* `s`: a situation of the coarse hierarchy

The result is an equality. -/
theorem stayCount_ticks_family (hl : Hy.Lawful) (hs : Hy.Sound) (hn : ∀ i x, n i x ≤ N)
    (hp : 0 < p₀) (ht : ∀ i x, t i x 0 = 0) (ζ ω α lam : ℝ) (ℓ : (i : ι) → St i → ℝ)
    (Vbar : H → Sit ι St → ℝ) (h : H) (s : Sit ι St) :
    (Hy.ticks N p₀ n t).stayCount (termReal ζ) p₀ (expFactor ω)
        (fun i z => α + lam * stayLen (ζ * ω) (partLen (n i z.1) (t i z.1) (ℓ i z.1) z.2.1))
        (fun h s => Vbar h (forget s)) h (label (N + 1) s) =
      Hy.stayCount (termReal ζ) p₀ (expFactor ω)
        (fun i x => α * (1 + ∑ k ∈ Finset.range (n i x), expFactor (ζ * ω) (t i x (k + 1))) +
          lam * stayLen (ζ * ω) (ℓ i x)) Vbar h s := by
  refine (stayCount_ticks hl hs hn hp ht ζ ω
    (fun i x k => α + lam * stayLen (ζ * ω) (partLen (n i x) (t i x) (ℓ i x) k)) Vbar h s).trans ?_
  congr 1
  funext i x
  have e1 : ∑ k ∈ Finset.range (n i x + 1), expFactor (ζ * ω) (t i x k) =
      1 + ∑ k ∈ Finset.range (n i x), expFactor (ζ * ω) (t i x (k + 1)) := by
    rw [Finset.sum_range_succ', ht, expFactor_zero, add_comm]
  rw [← e1, ← sum_partLen (ζ * ω) (n i x) (ht i x) (ℓ i x), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **A count of time does not depend on which events are recorded.** Let a stay have its discounted
length as its value. Then the finer hierarchy has the count of the coarse one.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `N`, `p₀`, `n`, `t`: the refined hierarchy (implicit)
* `hl`, `hs`: the coarse hierarchy is lawful and sound
* `hn`: `N` is a bound on the numbers of events
* `hp`: the yardstick is positive
* `ht`: the times begin at 0
* `ζ`, `ω`: the exponent and the rate of the persons
* `ℓ`: the length of the stay in each state
* `Vbar`, `h`: the values at the edge, which do not read the labels, and the human
* `s`: a situation of the coarse hierarchy

The result is an equality. -/
theorem stayCount_ticks_time (hl : Hy.Lawful) (hs : Hy.Sound) (hn : ∀ i x, n i x ≤ N)
    (hp : 0 < p₀) (ht : ∀ i x, t i x 0 = 0) (ζ ω : ℝ) (ℓ : (i : ι) → St i → ℝ)
    (Vbar : H → Sit ι St → ℝ) (h : H) (s : Sit ι St) :
    (Hy.ticks N p₀ n t).stayCount (termReal ζ) p₀ (expFactor ω)
        (fun i z => stayLen (ζ * ω) (partLen (n i z.1) (t i z.1) (ℓ i z.1) z.2.1))
        (fun h s => Vbar h (forget s)) h (label (N + 1) s) =
      Hy.stayCount (termReal ζ) p₀ (expFactor ω)
        (fun i x => stayLen (ζ * ω) (ℓ i x)) Vbar h s := by
  simpa using stayCount_ticks_family hl hs hn hp ht ζ ω 0 1 ℓ Vbar h s

end Hierarchy

end SafeAgents

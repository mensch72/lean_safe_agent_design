import Trial.Rules.VersionsPlans

/-!
# On a hierarchy: the robot may repeat an action for a number of moves

Here a plan is an action with a number `n ≤ K`: the robot takes the action now and in `n` further
moves (`OpenHier.repeated`). A hand-over between models does not count as a move. Where the action
is not available, the plan ends.

* **`repeat_exactly_one`**: exactly one policy over such plans fits the note's rule.
* **`repeat_zero`**: if every plan lasts for one move, this is the former rule: the policy, the
  numbers of goals and long-term power are the same.

Definitions: `OpenHier.repeated`, `OpenHier.unbound`.
-/

namespace SafeAgents

open Hierarchy Constrained

variable {H A Ar Pl ι : Type} {St : ι → Type}

namespace OpenHier

/-- **Each action may be repeated in up to `K` further moves.** The plan `(a, n)` takes the action
`a` now and in `n` further moves. A hand-over between models does not count.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data of the hierarchy
* `K`: the greatest number of further moves

The result is the plans with their rules. -/
def repeated (N : OpenHier H A Ar ι St) (K : ℕ) : PlanBook Ar (Ar × ℕ) ι St where
  act π _ _ := π.1
  rest π _ _ := if π.2 = 0 then none else some (π.1, π.2 - 1)
  carry π _ _ := some π
  offer i x := (N.base.model i).robotMenu x ×ˢ Finset.range (K + 1)

variable {N : OpenHier H A Ar ι St} {B : PlanBook Ar Pl ι St}

/-- The plans that repeat an action obey the laws of plans.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`, `K`: the data of the hierarchy, and the greatest number of further moves

The result is `PlanBook.Ok`. -/
theorem repeated_ok (N : OpenHier H A Ar ι St) (K : ℕ) : (N.repeated K).Ok N where
  act_mem _ _ _ h := (Finset.mem_product.1 h).1
  some_plan _ _ h := h.product ⟨0, Finset.mem_range.2 K.succ_pos⟩

/-- **Exactly one policy fits the note's rule if each action may be repeated.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: there are finitely many players
* `N`, `hN`: the data and their laws (the first implicit)
* `K`: the greatest number of further moves

The result: a policy fits, and each other one that fits is the same wherever the robot chooses. -/
theorem repeat_exactly_one [Fintype H] (hN : N.Ok) (K : ℕ) :
    ∃ p, (N.withPlans (N.repeated K)).Consistent p ∧
      ∀ p', (N.withPlans (N.repeated K)).Consistent p' →
        ∀ s, (N.withPlans (N.repeated K)).Moves s → p' s = p s :=
  plans_exactly_one hN (repeated_ok N K)

/-! ### Plans of one move -/

/-- **The situation in which no plan is going on.**

* `ι`, `St`: the names of the models and the states of each model (implicit)
* `Pl`: the robot's plans
* `s`: the situation

The result is a situation with plans. -/
def unbound (Pl : Type) (s : Sit ι St) : Sit ι fun i => St i × Option Pl :=
  s.map fun ix => ⟨ix.1, ix.2, none⟩

/-- Without the plans this is the situation itself.

* `Pl`, `ι`, `St`: the robot's plans, the names of the models, the states of each model (implicit)
* `s`: the situation

The result is an equation. -/
theorem withoutPlans_unbound (s : Sit ι St) : withoutPlans (unbound Pl s) = s := by
  unfold withoutPlans unbound
  rw [List.map_map]
  exact List.map_id s

/-- If no plan is going on, the hand-overs are the former ones, and none begins a plan.

* `H`, `A`, `Ar`, `Pl`, `ι`, `St`: the players, the players' actions, the robot's actions, the
  robot's plans, the names of the models, the states of each model (implicit)
* `N`: the data of the hierarchy (implicit)
* `B`: the plans
* `s`: the situation

The result is an equation. -/
theorem hand_unbound (B : PlanBook Ar Pl ι St) (s : Sit ι St) :
    (N.withPlans B).base.hand (unbound Pl s) =
      (N.base.hand s).map (Meas.map (unbound Pl)) := by
  match s with
  | [] => rfl
  | ⟨i, x⟩ :: up =>
    cases h : (N.base.model i).terminal x with
    | true =>
      match up with
      | [] =>
        rw [hand_single h]
        exact hand_single (N := N.withPlans B) h
      | jy :: up =>
        rw [hand_exit h]
        refine (withPlans_exit (q := (x, none)) h).trans (congrArg some ?_)
        exact (Meas.map_map (fun x => (⟨N.base.parent i, x⟩ : Σ i, St i) :: up) (unbound Pl)
          (N.base.exit i x)).symm
    | false =>
      rw [hand_enter h, Option.map_map]
      refine (withPlans_enter (q := (x, none)) h).trans ?_
      exact congrArg (fun f => Option.map f (N.base.enter i x)) (funext fun cμ =>
        (Meas.map_map (fun z => (⟨cμ.1, z⟩ : Σ i, St i) :: ⟨i, x⟩ :: up) (unbound Pl) cμ.2).symm)

/-- Where the robot chooses, it chooses also with plans.

* `H`, `A`, `Ar`, `Pl`, `ι`, `St`: the players, the players' actions, the robot's actions, the
  robot's plans, the names of the models, the states of each model (implicit)
* `N`: the data of the hierarchy (implicit)
* `B`: the plans
* `s`, `h`: a situation where the robot chooses (the first implicit)

The result is a proposition. -/
theorem moves_unbound (B : PlanBook Ar Pl ι St) {s : Sit ι St} (h : N.Moves s) :
    (N.withPlans B).Moves (unbound Pl s) :=
  ⟨by rw [hand_unbound, h.1]; rfl, by
    rw [withPlans_atEdge, withoutPlans_unbound]; exact h.2⟩

/-- A sum over the plans of one move is a sum over the actions.

* `Ar`: the robot's actions (implicit)
* `m`, `f`: the menu and the numbers

The result is an equation. -/
theorem sum_repeat_zero (m : Finset Ar) (f : Ar × ℕ → ℝ) :
    ∑ π ∈ m ×ˢ Finset.range (0 + 1), f π = ∑ a ∈ m, f (a, 0) := by
  rw [Finset.sum_product]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_range_one _

/-- The plans of one move that the robot can choose are the actions on its menu.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data of the hierarchy (implicit)
* `i`, `x`: a model and a state

The result is an equation. -/
theorem openPlans_zero (i : ι) (x : St i) : (N.repeated 0).openPlans N i (x, none) =
    (N.base.model i).robotMenu x ×ˢ Finset.range (0 + 1) := PlanBook.openPlans_free N i x

/-- After a plan of one move no plan is going on.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data of the hierarchy (implicit)
* `i`, `x`, `a`: a model, a state and an action

The result is an equation. -/
theorem landed_zero (i : ι) (x : St i) (a : Ar) : (N.repeated 0).landed i (a, 0) x = (x, none) :=
  rfl

/-- Plans of one move: the number of goals of a person is the former one, if this holds later.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`, `hN`: the data and their laws (the first implicit)
* `h`: the person
* `p`, `p'`: a policy without plans and one with plans (implicit)
* `s`, `hs`: a situation where the robot chooses (the first implicit)
* `hp`, `hv`: the policies agree here, and the numbers of goals agree later

The result is an equation. -/
theorem V_unbound (hN : N.Ok) (h : H) {p : Sit ι St → Ar → ℝ}
    {p' : (Sit ι fun i => St i × Option (Ar × ℕ)) → Ar × ℕ → ℝ} {s : Sit ι St} (hs : N.Moves s)
    (hp : ∀ a, p' (unbound _ s) (a, 0) = p s a)
    (hv : ∀ s', N.base.rank s' < N.base.rank s →
      (N.withPlans (N.repeated 0)).V p' h (unbound _ s') = N.V p h s') :
    (N.withPlans (N.repeated 0)).V p' h (unbound _ s) = N.V p h s := by
  classical
  match s with
  | [] => exact absurd hs.2 (by simp [atEdge])
  | ⟨i, x⟩ :: up =>
    have hN' := withPlans_ok hN (repeated_ok N 0)
    have hm := hN.menu _ hs.1 hs.2
    have hs' := moves_unbound (N.repeated 0) hs
    have h1 : ((N.withPlans (N.repeated 0)).base.model i).ways h (x, none) =
        ((N.base.model i).ways h x).image fun y => (y.1, y.2, none) := by
      ext z
      constructor
      · intro hz
        obtain ⟨y, hy, π, h3, rfl⟩ := mem_withPlans_ways.1 hz
        rw [openPlans_zero] at h3
        have h4 : π.2 = 0 := by simpa using (Finset.mem_product.1 h3).2
        refine Finset.mem_image.2 ⟨y, hy, ?_⟩
        show _ = (y.1, y.2, if π.2 = 0 then none else some (π.1, π.2 - 1))
        rw [ite_eq_left h4]
      · intro hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
        obtain ⟨a, ha⟩ := hm
        refine mem_withPlans_ways.2 ⟨y, hy, (a, 0), ?_, rfl⟩
        rw [openPlans_zero]
        exact Finset.mem_product.2 ⟨ha, Finset.mem_range.2 zero_lt_one⟩
    refine (V_move hN' p' h (ix := ⟨i, x, none⟩) (up := unbound _ up) hs'.1 hs'.2).trans ?_
    rw [V_move hN p h hs.1 hs.2]
    refine congrArg (1 + ·) ((congrArg (fun F => Finset.sum F _) h1).trans ?_)
    rw [Finset.sum_image fun y _ y' _ hy => by
      obtain ⟨h2, h3⟩ := Prod.mk.inj hy
      exact Prod.ext h2 (Prod.mk.inj h3).1]
    refine Finset.sum_congr rfl fun y hy => ?_
    refine congrArg₂ (· * ·) (congrArg (termReal N.par.ζ _) ?_)
      (hv _ (hN.way i x up hs.1 hs.2 h y hy))
    refine (congrArg (fun F => Finset.sum F _) (openPlans_zero i x)).trans ?_
    rw [sum_repeat_zero]
    refine Finset.sum_congr rfl fun a _ => congrArg₂ (· * ·) (hp a) ?_
    exact congrArg (fun d => Meas.expect d _) (ite_eq_left rfl)

/-- Plans of one move: the value of an action is the former one, if long-term power is later.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: there are finitely many players
* `N`, `hN`: the data and their laws (the first implicit)
* `p`, `p'`: a policy without plans and one with plans (implicit)
* `s`, `hs`: a situation where the robot chooses (the first implicit)
* `hL`: long-term power agrees later
* `a`, `ha`: an action on the menu (the first implicit)

The result is an equation. -/
theorem Q_unbound [Fintype H] (hN : N.Ok) {p : Sit ι St → Ar → ℝ}
    {p' : (Sit ι fun i => St i × Option (Ar × ℕ)) → Ar × ℕ → ℝ} {s : Sit ι St} (hs : N.Moves s)
    (hL : ∀ s', N.base.rank s' < N.base.rank s →
      (N.withPlans (N.repeated 0)).VL p' (unbound _ s') = N.VL p s') {a : Ar}
    (ha : a ∈ N.base.menuAt s) :
    (N.withPlans (N.repeated 0)).Q p' (unbound _ s) (a, 0) = N.Q p s a := by
  match s with
  | [] => exact absurd hs.2 (by simp [atEdge])
  | ⟨i, x⟩ :: up =>
    refine (Q_eq (withPlans_ok hN (repeated_ok N 0)) p' ⟨i, x, none⟩ (unbound _ up)
      (a, 0)).trans ?_
    rw [Q_eq hN p ⟨i, x⟩ up a]
    refine congrArg (levelL N.par.η)
      ((Meas.expect_map _ _ _).trans (Meas.expect_congr fun m hm => ?_))
    exact hL _ (hN.act i x up hs.1 hs.2 a ha m hm)

/-- Plans of one move: long-term power is the former one, if this holds later.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: there are finitely many players
* `N`, `hN`: the data and their laws (the first implicit)
* `p`, `p'`: a policy without plans and one with plans (implicit)
* `s`, `hs`: a situation where the robot chooses (the first implicit)
* `hp`, `hv`, `hL`: the policies agree here, the numbers of goals agree here, and long-term power
  agrees later

The result is an equation. -/
theorem VL_unbound [Fintype H] (hN : N.Ok) {p : Sit ι St → Ar → ℝ}
    {p' : (Sit ι fun i => St i × Option (Ar × ℕ)) → Ar × ℕ → ℝ} {s : Sit ι St} (hs : N.Moves s)
    (hp : ∀ a, p' (unbound _ s) (a, 0) = p s a)
    (hv : ∀ h, (N.withPlans (N.repeated 0)).V p' h (unbound _ s) = N.V p h s)
    (hL : ∀ s', N.base.rank s' < N.base.rank s →
      (N.withPlans (N.repeated 0)).VL p' (unbound _ s') = N.VL p s') :
    (N.withPlans (N.repeated 0)).VL p' (unbound _ s) = N.VL p s := by
  match s with
  | [] => exact absurd hs.2 (by simp [atEdge])
  | ⟨i, x⟩ :: up =>
    have hs' := moves_unbound (N.repeated 0) hs
    have hP : (N.withPlans (N.repeated 0)).P p' (unbound _ (⟨i, x⟩ :: up)) =
        N.P p (⟨i, x⟩ :: up) := by
      rw [P_eq, P_eq]
      exact congrArg (levelP N.par.ξ N.base.humans) (funext fun h =>
        congrArg (levelI N.par.ζ) (hv h))
    refine (VL_move (withPlans_ok hN (repeated_ok N 0)) p' (ix := ⟨i, x, none⟩)
      (up := unbound _ up) hs'.1 hs'.2).trans ?_
    rw [VL_move hN p hs.1 hs.2]
    refine (congrArg (fun F => Finset.sum F _) (openPlans_zero i x)).trans ?_
    rw [sum_repeat_zero]
    refine Finset.sum_congr rfl fun a ha => congrArg₂ (· * ·) (hp a) ?_
    refine (Meas.expect_map _ _ _).trans (Meas.expect_congr fun m hm => ?_)
    refine congrArg₂ (· + ·) (congrArg (fun P : ℝ => (2 : ℝ) ^ (-(N.par.η * P)) *
      stayExp N.par.ωr m.1) hP) ?_
    exact congrArg (expFactor N.par.ωr m.1 * ·) (hL _ (hN.act i x up hs.1 hs.2 a ha m hm))

/-- **Plans of one move give back the former rule.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: there are finitely many players
* `N`, `hN`: the data and their laws (the first implicit)
* `p`, `hp`: the policy without plans that fits the rule (the first implicit)
* `p'`, `hp'`: the policy with plans of one move that fits the rule (the first implicit)
* `s`: a situation, in which no plan is going on

The result: the numbers of goals, long-term power, and (where the robot chooses) the policies are
the same. -/
theorem repeat_zero [Fintype H] (hN : N.Ok) {p : Sit ι St → Ar → ℝ} (hp : N.Consistent p)
    {p' : (Sit ι fun i => St i × Option (Ar × ℕ)) → Ar × ℕ → ℝ}
    (hp' : (N.withPlans (N.repeated 0)).Consistent p') (s : Sit ι St) :
    (∀ h, (N.withPlans (N.repeated 0)).V p' h (unbound _ s) = N.V p h s) ∧
      (N.withPlans (N.repeated 0)).VL p' (unbound _ s) = N.VL p s ∧
      (N.Moves s → ∀ a, p' (unbound _ s) (a, 0) = p s a) := by
  have hN' := withPlans_ok hN (repeated_ok N 0)
  induction s using hier_induction hN with
  | h1 s μ hμ ih =>
    have h1 := hand_unbound (N := N) (N.repeated 0) s
    rw [hμ] at h1
    refine ⟨fun h => ?_, ?_, fun hs => absurd (hμ.symm.trans hs.1) (by simp)⟩
    · rw [V_hand hN' p' h h1, V_hand hN p h hμ, Meas.expect_map]
      exact Meas.expect_congr fun s' hs' => (ih s' hs').1 h
    · rw [VL_hand hN' p' h1, VL_hand hN p hμ, Meas.expect_map]
      exact Meas.expect_congr fun s' hs' => (ih s' hs').2.1
  | h2 s hs he =>
    have h1 : (N.withPlans (N.repeated 0)).base.hand (unbound _ s) = none := by
      rw [hand_unbound, hs]; rfl
    have h2 : (N.withPlans (N.repeated 0)).base.atEdge (unbound _ s) = true := by
      rw [withPlans_atEdge, withoutPlans_unbound, he]
    refine ⟨fun h => ?_, ?_, fun hs => absurd (he.symm.trans hs.2) (by simp)⟩
    · rw [V_edge p' h h1 h2, V_edge p h hs he]
      exact congrArg (N.edgeV h) (withoutPlans_unbound s)
    · rw [VL_edge p' h1 h2, VL_edge p hs he]
      exact congrArg N.edgeVL (withoutPlans_unbound s)
  | h3 s hs ih =>
    have hs' := moves_unbound (N.repeated 0) hs
    have h1 := (consistent_iff hN p).1 hp s hs
    have h2 := (consistent_iff hN' p').1 hp' _ hs'
    have hM : (N.withPlans (N.repeated 0)).base.menuAt (unbound _ s) =
        N.base.menuAt s ×ˢ Finset.range (0 + 1) := by
      match s with
      | [] => exact absurd hs.2 (by simp [atEdge])
      | ⟨i, x⟩ :: up => exact openPlans_zero i x
    have hQ : ∀ a ∈ N.base.menuAt s,
        Real.exp ((N.withPlans (N.repeated 0)).noteRule.score p' (unbound _ s) (a, 0)) =
          Real.exp (N.noteRule.score p s a) := fun a ha =>
      congrArg (fun q => Real.exp (Real.log 2 * (N.par.β * q)))
        (Q_unbound hN hs (fun s' hs' => (ih s' hs').2.1) ha)
    have hp0 : ∀ a, p' (unbound _ s) (a, 0) = p s a := by
      intro a
      by_cases ha : a ∈ N.base.menuAt s
      · rw [h1.2 a (Finset.mem_toList.2 ha), h2.2 (a, 0) (Finset.mem_toList.2 (hM ▸
          Finset.mem_product.2 ⟨ha, Finset.mem_range.2 zero_lt_one⟩)), hQ a ha]
        refine congrArg (Real.exp (N.noteRule.score p s a) / ·) ?_
        refine (Finset.sum_map_toList _ _).trans (Eq.trans ?_ (Finset.sum_map_toList _ _).symm)
        rw [hM, sum_repeat_zero]
        exact Finset.sum_congr rfl hQ
      · rw [h1.1.2.1 a (mt Finset.mem_toList.1 ha)]
        exact h2.1.2.1 (a, 0) fun h => ha (Finset.mem_product.1 (hM ▸ Finset.mem_toList.1 h)).1
    have hv : ∀ h, (N.withPlans (N.repeated 0)).V p' h (unbound _ s) = N.V p h s := fun h =>
      V_unbound hN h hs hp0 fun s' hs' => (ih s' hs').1 h
    exact ⟨hv, VL_unbound hN hs hp0 hv fun s' hs' => (ih s' hs').2.1, fun _ => hp0⟩

end OpenHier

end SafeAgents

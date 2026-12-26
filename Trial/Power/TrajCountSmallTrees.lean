import SafeAgents.Power.Axioms.CountTreeGAC
import Trial.Power.TrajCountRoundPower

/-!
# Trial: the weighted trajectory count on two small trees (task 3.2 (b))

Devices for the counterexamples of `Trial/Power/TrajCountAxiomsNot.lean`: the count and the
capabilities of the trajectory goals on two trees of the Round domain, with `ζ = 2`, `p₀ = 1` and no
discount.

* The tree `0 → 1, 2` (`cherryTree`) with the aim probabilities `q`: `cherryTree_capability`,
  `cherryTree_trajPowerAt`.
* Two sure steps side by side, `0 → 1` and `2 → 3` (`twinTree`): `twinTree_capability`,
  `twinTree_count`.

**Status**: every theorem is proved in Lean, with the standard axioms only; the statements stay
in `Trial/` because the definitions they use are for review.
-/

namespace SafeAgents

variable {St : Type}

/-! ## Trees with masses -/

/-- the step capabilities of a tree model do not depend on the masses.

* `[DecidableEq St]`: equality in `St` can be decided
* `St`: the states (implicit), `[DecidableEq St]`: their equality is decidable
* `T`, `q`, `Ψ`: the tree, the aim probabilities and the masses
* `πr`, `h`, `a`: the robot's policy, the human and the discount of one round

The result is the equality of the step capabilities with those of the model with the counting
measure. -/
theorem FinTree.weightedModel_roundStep [DecidableEq St] (T : FinTree St) (q Ψ : St → ℝ)
    (πr : St → FinDist ℝ Unit) (h : Fin 1) (a : ℝ) :
    (T.weightedModel q Ψ).roundStep πr h a = (T.treeModel q).roundStep πr h a := rfl

/-- the masses of a tree model are positive if the given ones are.

* `[DecidableEq St]`: equality in `St` can be decided
* `hΨ`: `∀ (s : St), 0 < Ψ s`
* `St`: the states (implicit), `[DecidableEq St]`: their equality is decidable
* `T`, `q`, `Ψ`: the tree, the aim probabilities and the masses, `hΨ`: the masses are positive
* `s`: the state

The result is `0 < (T.weightedModel q Ψ).mass s`. -/
theorem FinTree.weightedModel_mass_pos [DecidableEq St] (T : FinTree St) (q : St → ℝ) {Ψ : St → ℝ}
    (hΨ : ∀ s, 0 < Ψ s) (s : St) : 0 < (T.weightedModel q Ψ).mass s := by
  rw [FinTree.weightedModel_mass]
  exact hΨ s

/-! ## The tree with two leaves -/

/-- the step capabilities in the tree `0 → 1, 2` with the aim probabilities `q 1` and `q 2`.

* `q`: the aim probabilities

The result is: from the root they are `q 1` and `q 2`, and 0 for the other states; from a leaf they
are 0. -/
theorem cherryTree_roundStep (q : Fin 3 → ℝ) :
    ((cherryTree.treeModel q).roundStep unitPolicy 0 1 (.round 0) (.round 1) = q 1 ∧
      (cherryTree.treeModel q).roundStep unitPolicy 0 1 (.round 0) (.round 2) = q 2) ∧
    (∀ y, y ≠ .round 1 → y ≠ .round 2 →
      (cherryTree.treeModel q).roundStep unitPolicy 0 1 (.round 0) y = 0) ∧
    ∀ c, c ≠ 0 → ∀ y, (cherryTree.treeModel q).roundStep unitPolicy 0 1 (.round c) y = 0 := by
  have hπ : IsPolicy (cherryTree.treeModel q).robotMenu (unitPolicy (K := ℝ)) :=
    unitPolicy_isPolicy _ fun _ => rfl
  refine ⟨⟨?_, ?_⟩, fun y h1 h2 => ?_, fun c hc y => ?_⟩
  · refine (ite_eq_left (FinTree.treeModel_isChild.2 (by decide))).trans ?_
    rw [one_mul, FinTree.treeModel_aimProb_of_sibling hπ 0 (by decide) ⟨2, by decide, by decide⟩]
  · refine (ite_eq_left (FinTree.treeModel_isChild.2 (by decide))).trans ?_
    rw [one_mul, FinTree.treeModel_aimProb_of_sibling hπ 0 (by decide) ⟨1, by decide, by decide⟩]
  · cases y with
    | round d =>
      refine ite_eq_right fun h => ?_
      have hd := FinTree.treeModel_isChild.1 h
      fin_cases d
      · exact absurd hd (by decide)
      · exact h1 rfl
      · exact h2 rfl
    | mid _ _ _ => rfl
  · cases y with
    | round d =>
      refine ite_eq_right fun h => ?_
      have hd := FinTree.treeModel_isChild.1 h
      clear h
      revert hd hc
      revert c d
      decide
    | mid _ _ _ => rfl

/-- the power at the root of the tree `0 → 1, 2` with masses, for `lam = 1`, `ζ = 2` and `p₀ = 1`.

* `hΨ`, `hq`: `∀ (s : Fin 3), 0 < Ψ s`; `∀ (v : Fin 3), 0 ≤ q v ∧ q v ≤ 1`
* `Ψ`: the masses, `hΨ`: they are positive
* `q`: the aim probabilities, `hq`: they are in `[0, 1]`

The result is `TrajPowerAt` with the value `ld (1 + q(1)²/Ψ(1) + q(2)²/Ψ(2))`; the goal set does not
depend on `q`. -/
theorem cherryTree_trajPowerAt {Ψ : Fin 3 → ℝ} (hΨ : ∀ s, 0 < Ψ s) {q : Fin 3 → ℝ}
    (hq : ∀ v, 0 ≤ q v ∧ q v ≤ 1) : TrajPowerAt
    (GoalSet.trajectory (cherryTree.weightedModel (fun _ => 1) Ψ).toWorld
      (fun s y => decide (y = s)) 1) 1 2
    (pathWeight ((cherryTree.treeModel q).roundStep unitPolicy 0 1) (.round 0))
    (1 * Real.logb 2 (1 + (Ψ 1)⁻¹ * q 1 ^ 2 + (Ψ 2)⁻¹ * q 2 ^ 2)) := by
  have hr : IsPolicy (cherryTree.weightedModel q Ψ).robotMenu (unitPolicy (K := ℝ)) :=
    unitPolicy_isPolicy _ fun _ => rfl
  have hD := FinTree.weightedModel_singletonDag (T := cherryTree) Ψ hq
  have h := (cherryTree.weightedModel q Ψ).trajPowerAt hD.1 hD.2.1
    (cherryTree.weightedModel_mass_pos _ hΨ) zero_le_one hr 0 one_pos two_pos 1 0
  rw [(cherryTree_weighted_val (fun p q x => (p / 1) ^ (1 - 2 : ℝ) * (1 * q) ^ (2 : ℝ) * x)
    fun x => n2WeightCount_eq 1 2 1 hD.1.form unitPolicy 0 x).1,
    FinTree.weightedModel_roundStep, GoalSet.trajectory_eq_of_importance
      (W := (cherryTree.weightedModel q Ψ).toWorld)
      (W' := (cherryTree.weightedModel (fun _ => 1) Ψ).toWorld) rfl] at h
  rw [show 1 + (Ψ 1)⁻¹ * q 1 ^ 2 + (Ψ 2)⁻¹ * q 2 ^ 2 =
      1 + (Ψ 1 / 1) ^ (1 - 2 : ℝ) * (1 * q 1) ^ (2 : ℝ) * 1 +
        (Ψ 2 / 1) ^ (1 - 2 : ℝ) * (1 * q 2) ^ (2 : ℝ) * 1 by
    rw [show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one]; simp]
  exact h

/-- the capabilities of the trajectory goals at the root of the tree `0 → 1, 2`.

* `q`: the aim probabilities

The result is: they are `q 1` and `q 2` for the goals `[1]` and `[2]`, 1 for the empty goal, and 0
for every other goal. -/
theorem cherryTree_capability (q : Fin 3 → ℝ) :
    pathWeight ((cherryTree.treeModel q).roundStep unitPolicy 0 1) (.round 0) [.round 1] = q 1 ∧
    pathWeight ((cherryTree.treeModel q).roundStep unitPolicy 0 1) (.round 0) [.round 2] = q 2 ∧
    ∀ l, l ≠ [.round 1] → l ≠ [.round 2] →
      pathWeight ((cherryTree.treeModel q).roundStep unitPolicy 0 1) (.round 0) l
        = if l = [] then 1 else 0 := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := cherryTree_roundStep q
  refine ⟨by simp only [pathWeight, a1, mul_one], by simp only [pathWeight, a2, mul_one],
    fun l h1 h2 => ?_⟩
  cases l with
  | nil => simp [pathWeight]
  | cons y l =>
    rw [ite_eq_right (List.cons_ne_nil y l)]
    by_cases hy : y = .round 1 ∨ y = .round 2
    · cases l with
      | nil => exact absurd hy fun h => h.elim (fun e => h1 (by rw [e])) fun e => h2 (by rw [e])
      | cons z l =>
        have hz : (cherryTree.treeModel q).roundStep unitPolicy 0 1 y z = 0 := by
          rcases hy with rfl | rfl
          exacts [a4 1 (by decide) z, a4 2 (by decide) z]
        simp only [pathWeight, hz, zero_mul, mul_zero]
    · simp only [pathWeight, a3 y (fun e => hy (Or.inl e)) fun e => hy (Or.inr e), zero_mul]

/-- the goals `[1]`, `[2]` (and `[0]`) of the tree `0 → 1, 2` are trajectory goals.

* `hΨ`: `∀ (s : Fin 3), 0 < Ψ s`
* `Ψ`: the masses (implicit), `hΨ`: they are positive
* `c`: a state

The result is that `[c]` is a trajectory goal of the image. -/
theorem cherryTree_carrier {Ψ : Fin 3 → ℝ} (hΨ : ∀ s, 0 < Ψ s) (c : Fin 3) :
    (GoalSet.trajectory (cherryTree.weightedModel (fun _ => 1) Ψ).toWorld
      (fun s y => decide (y = s)) (1 : ℝ)).carrier [.round c] :=
  ((cherryTree.weightedModel (fun _ => 1) Ψ).trajectory_carrier_iff
    (cherryTree.weightedModel_mass_pos _ hΨ) 1 _).2 fun _ hx => ⟨c, List.mem_singleton.1 hx⟩

/-! ## Two steps side by side -/

/-- two steps side by side: `0 → 1` and `2 → 3`, on `Fin 4`.

The result is a `FinTree (Fin 4)`, a forest with two roots. -/
def twinTree : FinTree (Fin 4) where
  all := [0, 1, 2, 3]
  all_nodup := by decide
  mem_all := by decide
  par v := if v = 1 then some 0 else if v = 3 then some 2 else none
  rank v := if v = 0 ∨ v = 2 then 1 else 0
  rank_lt := by decide

/-- the capabilities of the trajectory goals at the start of a sure last step from `x` to `c`.

* `[DecidableEq St]`: equality in `St` can be decided
* `hc`, `ho`, `hl`: `T.par c = some x`; `∀ (v : St), T.par v = some x → v = c`; `∀ (v : St), T.par v
  ≠ some c`
* `St`: the states (implicit), `[DecidableEq St]`: their equality is decidable
* `T`: the tree
* `x`, `c`: two states (implicit), `hc`: `c` is a child of `x`, `ho`: the only one, `hl`: `c` has
  no child
* `l`: a list of states of the image

The result is: 1 for the goals `[]` and `[c]`, and 0 for every other goal. -/
theorem FinTree.capability_of_only [DecidableEq St] (T : FinTree St) {x c : St}
    (hc : T.par c = some x) (ho : ∀ v, T.par v = some x → v = c) (hl : ∀ v, T.par v ≠ some c)
    (l : List (RoundState St Unit (TreeAct St))) :
    pathWeight ((T.treeModel fun _ => 1).roundStep unitPolicy 0 1) (.round x) l
      = if l = [] ∨ l = [.round c] then 1 else 0 := by
  have hπ : IsPolicy (T.treeModel fun _ => (1 : ℝ)).robotMenu (unitPolicy (K := ℝ)) :=
    unitPolicy_isPolicy _ fun _ => rfl
  have h1 : (T.treeModel fun _ => 1).roundStep unitPolicy 0 1 (.round x) (.round c) = 1 := by
    refine (ite_eq_left (FinTree.treeModel_isChild.2 hc)).trans ?_
    rw [one_mul, FinTree.treeModel_aimProb_of_only hπ 0 hc ho]
  have h0 : ∀ y, y ≠ .round c →
      (T.treeModel fun _ => 1).roundStep unitPolicy 0 1 (.round x) y = 0 := fun y hy => by
    cases y with
    | round d => exact ite_eq_right fun h => hy (by rw [ho d (FinTree.treeModel_isChild.1 h)])
    | mid _ _ _ => rfl
  have h2 : ∀ y, (T.treeModel fun _ => 1).roundStep unitPolicy 0 1 (.round c) y = 0 := fun y => by
    cases y with
    | round d => exact ite_eq_right fun h => hl d (FinTree.treeModel_isChild.1 h)
    | mid _ _ _ => rfl
  cases l with
  | nil => simp [pathWeight]
  | cons y l =>
    by_cases hy : y = .round c
    · subst hy
      cases l with
      | nil => simp [pathWeight, h1]
      | cons z l => simp [pathWeight, h2]
    · simp [pathWeight, h0 y hy, hy]

/-- the capabilities of the trajectory goals at the two roots of `0 → 1` and `2 → 3`.

It has no parameters; the result is: at `0` the goals `[]` and `[1]` have the capability 1, at `2`
the goals `[]` and `[3]`, and every other goal has 0. -/
theorem twinTree_capability :
    (∀ l, pathWeight ((twinTree.treeModel fun _ => 1).roundStep unitPolicy 0 1) (.round 0) l
      = if l = [] ∨ l = [.round 1] then 1 else 0) ∧
    ∀ l, pathWeight ((twinTree.treeModel fun _ => 1).roundStep unitPolicy 0 1) (.round 2) l
      = if l = [] ∨ l = [.round 3] then 1 else 0 :=
  ⟨twinTree.capability_of_only (by decide) (by decide) (by decide),
    twinTree.capability_of_only (by decide) (by decide) (by decide)⟩

/-- the counts at the two roots of `0 → 1` and `2 → 3` with masses, for `ζ = 2` and `p₀ = 1`.

* `Ψ`: the masses (implicit)
* `hM`: the laws of the model

The result is `1 + 1/Ψ(1)` at `0` and `1 + 1/Ψ(3)` at `2`. -/
theorem twinTree_count {Ψ : Fin 4 → ℝ} (hM : (twinTree.weightedModel (fun _ => 1) Ψ).WF) :
    (n2WeightCount 1 2 1).val (twinTree.weightedModel (fun _ => 1) Ψ) unitPolicy 0 0
        = 1 + (Ψ 1)⁻¹ ∧
      (n2WeightCount 1 2 1).val (twinTree.weightedModel (fun _ => 1) Ψ) unitPolicy 0 2
        = 1 + (Ψ 3)⁻¹ := by
  have hπ : IsPolicy (twinTree.treeModel fun _ => (1 : ℝ)).robotMenu (unitPolicy (K := ℝ)) :=
    unitPolicy_isPolicy _ fun _ => rfl
  have hV := fun x => FinTree.weightedModel_rec
    (fun p q x => (p / 1) ^ (1 - 2 : ℝ) * (1 * q) ^ (2 : ℝ) * x) x
    (n2WeightCount_eq 1 2 1 hM.form unitPolicy 0 x)
  have e1 := hV 1
  have e3 := hV 3
  rw [show twinTree.kids 1 = [] by decide] at e1
  rw [show twinTree.kids 3 = [] by decide] at e3
  simp only [List.map_nil, List.sum_nil, add_zero] at e1 e3
  constructor
  · rw [hV 0, show twinTree.kids 0 = [1] by decide]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [FinTree.treeModel_aimProb_of_only hπ 0 (show twinTree.par 1 = some 0 from rfl)
      (by decide), e1, show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    simp
  · rw [hV 2, show twinTree.kids 2 = [3] by decide]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [FinTree.treeModel_aimProb_of_only hπ 0 (show twinTree.par 3 = some 2 from rfl)
      (by decide), e3, show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    simp

end SafeAgents

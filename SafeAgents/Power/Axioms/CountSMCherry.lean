import SafeAgents.Power.Axioms.CountGraph
import SafeAgents.Power.Axioms.CountWeightedAx

/-!
# Step G3 on models: the cherry with the aim probabilities ½, and the exponent

Technical devices of the step G3 of `notes/phase-a-g-semimarkov.md`, Section 5.3, read on models
(the use is in `Trial/Power/CountSMUnique.lean`). Nothing here carries a meaning of its own.

* **The cherry** `cherryHalf`: the tree model of `cherryTree` (a root `0` and two leaves `1`,
  `2`) in which each leaf has the aim probability ½. It lies in the domain of acyclic graphs
  (`cherryHalf_singletonDag`, `cherryHalf_adm`); the pairs of the successors are `(½, value)`
  twice at the root and none at the leaves (`cherryHalf_pairs_root`, `cherryHalf_pairs_leaf`);
  N2 at the root is `1 + 2 (a/2)^ζ` (`cherryHalf_n2_root`).
* **The exponent** (`exponent_eq_of_half`): `a^ζ · 2 (½)^ζ' = 2 (a/2)^ζ` with `a > 0` gives
  `ζ' = ζ`.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-- the tree model of the cherry (a root `0`, two leaves `1` and `2`) in which each leaf has the
aim probability ½: one human, one action of the robot, the goals are the singletons of the three
states.

It has no parameters; the result is a model of the Round domain on `Fin 3` over ℝ. -/
noncomputable abbrev cherryHalf : RoundModel 1 (Fin 3) Unit (TreeAct (Fin 3)) (Fin 3) ℝ :=
  cherryTree.treeModel fun _ => (1 / 2 : ℝ)

/-- the cherry model meets the laws of the Round domain.

It has no parameters; the result is `cherryHalf.WF`. -/
theorem cherryHalf_wf : cherryHalf.WF :=
  FinTree.treeModel_wf (q := fun _ => (1 / 2 : ℝ)) fun _ => ⟨by norm_num, by norm_num⟩

/-- the cherry model lies in the domain of acyclic graphs with singleton goals.

It has no parameters; the result is `cherryHalf.SingletonDag`. -/
theorem cherryHalf_singletonDag : cherryHalf.SingletonDag :=
  singletonTreeDomain_sub_dag _
    (FinTree.treeModel_singletonTree (q := fun _ => (1 / 2 : ℝ))
      fun _ => ⟨by norm_num, by norm_num⟩)

/-- `unitPolicy` is a policy of the robot in the cherry model.

It has no parameters; the result is `IsPolicy` of `unitPolicy` on the robot's menus. -/
theorem cherryHalf_policy : IsPolicy cherryHalf.robotMenu (unitPolicy (K := ℝ)) :=
  unitPolicy_isPolicy _ fun _ => rfl

/-- the cherry model under `unitPolicy` is an admissible pair of the domain of acyclic graphs.

It has no parameters; the result is `Adm singletonDagDomain cherryHalf unitPolicy`. -/
theorem cherryHalf_adm : Adm singletonDagDomain cherryHalf unitPolicy :=
  ⟨cherryHalf_singletonDag, cherryHalf_policy⟩

/-- the successors of the root of the cherry model are the two leaves, each with the aim
probability ½.

* `g`: the value at each state

The result is that the multiset of the pairs `(q, g c)` of the successors of `0` is
`{(½, g 1), (½, g 2)}`. -/
theorem cherryHalf_pairs_root (g : Fin 3 → ℝ) :
    ((cherryHalf.children 0).val.map fun c => (cherryHalf.aimProb unitPolicy 0 0 c, g c)) =
      (1 / 2, g 1) ::ₘ (1 / 2, g 2) ::ₘ 0 := by
  rw [FinTree.treeModel_children_val,
    show (cherryTree.kids 0 : Multiset (Fin 3)) = 1 ::ₘ 2 ::ₘ 0 from rfl,
    Multiset.map_cons, Multiset.map_cons, Multiset.map_zero,
    FinTree.treeModel_aimProb_of_sibling cherryHalf_policy 0 (rfl : cherryTree.par 1 = some 0)
      ⟨2, rfl, by decide⟩,
    FinTree.treeModel_aimProb_of_sibling cherryHalf_policy 0 (rfl : cherryTree.par 2 = some 0)
      ⟨1, rfl, by decide⟩]

/-- the leaves of the cherry model have no successor.

* `g`: the value at each state

The result is that the multisets of the pairs of the successors of `1` and of `2` are empty. -/
theorem cherryHalf_pairs_leaf (g : Fin 3 → ℝ) :
    ((cherryHalf.children 1).val.map fun c => (cherryHalf.aimProb unitPolicy 0 1 c, g c)) =
        0 ∧
      ((cherryHalf.children 2).val.map fun c => (cherryHalf.aimProb unitPolicy 0 2 c, g c)) =
        0 := by
  constructor
  · rw [FinTree.treeModel_children_val]
    rfl
  · rw [FinTree.treeModel_children_val]
    rfl

/-- N2 at the root of the cherry model is `1 + 2 (a/2)^ζ`.

* `a`: the discount per step
* `ζ`: the exponent

The result is `(n2Count a ζ).val` of the cherry model at `0` being
`1 + ((a * (1 / 2)) ^ ζ + (a * (1 / 2)) ^ ζ)`. -/
theorem cherryHalf_n2_root (a ζ : ℝ) :
    (n2Count a ζ).val cherryHalf unitPolicy 0 0 =
      1 + ((a * (1 / 2)) ^ ζ + (a * (1 / 2)) ^ ζ) := by
  have h1 : (n2Count a ζ).val cherryHalf unitPolicy 0 1 = 1 := by
    rw [n2Count_val a ζ cherryHalf_wf.form, childPairs,
      (cherryHalf_pairs_leaf ((n2Count a ζ).val cherryHalf unitPolicy 0)).1]
    simp [n2Rule]
  have h2 : (n2Count a ζ).val cherryHalf unitPolicy 0 2 = 1 := by
    rw [n2Count_val a ζ cherryHalf_wf.form, childPairs,
      (cherryHalf_pairs_leaf ((n2Count a ζ).val cherryHalf unitPolicy 0)).2]
    simp [n2Rule]
  rw [n2Count_val a ζ cherryHalf_wf.form, childPairs,
    cherryHalf_pairs_root ((n2Count a ζ).val cherryHalf unitPolicy 0), h1, h2]
  simp only [n2Rule, Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero,
    mul_one, add_zero]

/-- **The exponent from the cherry**: if a rule with the discount `a^ζ` at the wait 1 and the
exponent `ζ'` of the probabilities agrees with N2 at two successors of probability ½ and count 1,
then `ζ' = ζ`.

* `a`, `ζ`: the discount per step and the exponent of N2 (implicit)
* `ζ'`: the exponent of the rule (implicit)
* `ha`: `0 < a`
* `h`: `a ^ ζ * ((1 / 2) ^ ζ' + (1 / 2) ^ ζ') = (a * (1 / 2)) ^ ζ + (a * (1 / 2)) ^ ζ`

The result is `ζ' = ζ`. -/
theorem exponent_eq_of_half {a ζ ζ' : ℝ} (ha : 0 < a)
    (h : a ^ ζ * ((1 / 2 : ℝ) ^ ζ' + (1 / 2) ^ ζ') = (a * (1 / 2)) ^ ζ + (a * (1 / 2)) ^ ζ) :
    ζ' = ζ := by
  rw [Real.mul_rpow ha.le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
  have hpos : 0 < a ^ ζ := Real.rpow_pos_of_pos ha ζ
  have h2 : a ^ ζ * ((1 / 2 : ℝ) ^ ζ' - (1 / 2) ^ ζ) = 0 := by
    linear_combination (1 / 2 : ℝ) * h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 hpos.ne'
  · exact half_rpow_injective (sub_eq_zero.1 h3)

end SafeAgents

import SafeAgents.Power.Axioms.CountDuration
import SafeAgents.Power.Axioms.CountGraph

/-!
# Step G3 on models: the chain of four states, and the equations of the split

Technical devices of the step G3 of `notes/phase-a-g-semimarkov.md`, Section 5.3, read on models
(the statements are in `SafeAgents/Power/CountSM.lean`). Nothing here carries a meaning of its own.

* **The chain** `0 → 1 → 2 → 3` (`chain4Tree`) and its tree model with the aim probabilities 1
  (`chain4Model`): it lies in the domain of acyclic graphs (`chain4_singletonDag`), its only
  terminal state is `3` (`chain4_terminal`), the pairs of the successors of each state are
  `(1, value of the next state)` (`chain4_pairs_zero` to `chain4_pairs_three`), and N2 is `1` at
  `3` and `1 + a^ζ` at `2` (`chain4_n2_three`, `chain4_n2_two`).
* **The equations of the split** (`durEquations_of_chain`): the two equations that the split of a
  wait gives before a successor of count 1 and before one of count `y ≠ 1` give
  `δ(d₁ + d₂) = δ(d₁) δ(d₂)` and `c(d₁ + d₂) = c(d₁) + δ(d₁) c(d₂)`.
* **D-t from the equations** (`dt_of_equations`): with `c(1) = 1`, `δ(1) = a^ζ` and `δ > 0`
  monotone or antitone, `δ(d) = a^(ζd)` and `c(d) = (1 − a^(ζd))/(1 − a^ζ)`, by Lemma D;
  `dt_cases_of_equations` adds the case `a = 1` (`c(d) = d` for `c` monotone).

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open Set

/-- the chain `0 → 1 → 2 → 3` on `Fin 4`: the parent of `i + 1` is `i`, and the rank of `i` is
`3 - i`.

It has no parameters; the result is a `FinTree (Fin 4)`. -/
def chain4Tree : FinTree (Fin 4) where
  all := [0, 1, 2, 3]
  all_nodup := by decide
  mem_all := by decide
  par v := if v = 0 then none else if v = 1 then some 0 else if v = 2 then some 1 else some 2
  rank v := if v = 0 then 3 else if v = 1 then 2 else if v = 2 then 1 else 0
  rank_lt := by decide

/-- the tree model of the chain `0 → 1 → 2 → 3` with the aim probabilities 1: one human, one
action of the robot, and the goals are the singletons of the four states.

It has no parameters; the result is a model of the Round domain on `Fin 4` over ℝ. -/
noncomputable abbrev chain4Model : RoundModel 1 (Fin 4) Unit (TreeAct (Fin 4)) (Fin 4) ℝ :=
  chain4Tree.treeModel fun _ => (1 : ℝ)

/-- the chain model meets the laws of the Round domain.

It has no parameters; the result is `chain4Model.WF`. -/
theorem chain4_wf : chain4Model.WF :=
  FinTree.treeModel_wf (q := fun _ => (1 : ℝ)) fun _ => ⟨zero_le_one, le_rfl⟩

/-- the chain model lies in the domain of acyclic graphs with singleton goals.

It has no parameters; the result is `chain4Model.SingletonDag`. -/
theorem chain4_singletonDag : chain4Model.SingletonDag :=
  singletonTreeDomain_sub_dag _
    (FinTree.treeModel_singletonTree (q := fun _ => (1 : ℝ)) fun _ => ⟨zero_le_one, le_rfl⟩)

/-- `unitPolicy` is a policy of the robot in the chain model.

It has no parameters; the result is `IsPolicy` of `unitPolicy` on the robot's menus. -/
theorem chain4_policy : IsPolicy chain4Model.robotMenu (unitPolicy (K := ℝ)) :=
  unitPolicy_isPolicy _ fun _ => rfl

/-- the chain model under `unitPolicy` is an admissible pair of the domain of acyclic graphs.

It has no parameters; the result is `Adm singletonDagDomain` of the chain model and
`unitPolicy`. -/
theorem chain4_adm : Adm singletonDagDomain chain4Model unitPolicy :=
  ⟨chain4_singletonDag, chain4_policy⟩

/-- the only terminal state of the chain model is `3`.

* `s`: the state (implicit)
* `hs`: `s` is terminal

The result is `s = 3`. -/
theorem chain4_terminal {s : Fin 4} (hs : chain4Model.terminal s = true) : s = 3 := by
  have key : ∀ t : Fin 4, (chain4Tree.kids t).isEmpty = true → t = 3 := by decide
  exact key s hs

/-- the state `3` of the chain model has no successor.

* `g`: the value at each state

The result is that the multiset of the pairs `(q, g c)` of the successors of `3` is empty. -/
theorem chain4_pairs_three (g : Fin 4 → ℝ) :
    ((chain4Model.children 3).val.map fun c => (chain4Model.aimProb unitPolicy 0 3 c, g c)) =
      0 := by
  rw [FinTree.treeModel_children_val]
  rfl

/-- the only successor of the state `2` of the chain model is `3`, reached surely.

* `g`: the value at each state

The result is that the multiset of the pairs of the successors of `2` is `{(1, g 3)}`. -/
theorem chain4_pairs_two (g : Fin 4 → ℝ) :
    ((chain4Model.children 2).val.map fun c => (chain4Model.aimProb unitPolicy 0 2 c, g c)) =
      (1, g 3) ::ₘ 0 := by
  rw [FinTree.treeModel_children_val,
    show (chain4Tree.kids 2 : Multiset (Fin 4)) = 3 ::ₘ 0 from rfl,
    Multiset.map_cons, Multiset.map_zero,
    FinTree.treeModel_aimProb_of_only chain4_policy 0 (rfl : chain4Tree.par 3 = some 2)
      (by decide)]

/-- the only successor of the state `1` of the chain model is `2`, reached surely.

* `g`: the value at each state

The result is that the multiset of the pairs of the successors of `1` is `{(1, g 2)}`. -/
theorem chain4_pairs_one (g : Fin 4 → ℝ) :
    ((chain4Model.children 1).val.map fun c => (chain4Model.aimProb unitPolicy 0 1 c, g c)) =
      (1, g 2) ::ₘ 0 := by
  rw [FinTree.treeModel_children_val,
    show (chain4Tree.kids 1 : Multiset (Fin 4)) = 2 ::ₘ 0 from rfl,
    Multiset.map_cons, Multiset.map_zero,
    FinTree.treeModel_aimProb_of_only chain4_policy 0 (rfl : chain4Tree.par 2 = some 1)
      (by decide)]

/-- the only successor of the state `0` of the chain model is `1`, reached surely.

* `g`: the value at each state

The result is that the multiset of the pairs of the successors of `0` is `{(1, g 1)}`. -/
theorem chain4_pairs_zero (g : Fin 4 → ℝ) :
    ((chain4Model.children 0).val.map fun c => (chain4Model.aimProb unitPolicy 0 0 c, g c)) =
      (1, g 1) ::ₘ 0 := by
  rw [FinTree.treeModel_children_val,
    show (chain4Tree.kids 0 : Multiset (Fin 4)) = 1 ::ₘ 0 from rfl,
    Multiset.map_cons, Multiset.map_zero,
    FinTree.treeModel_aimProb_of_only chain4_policy 0 (rfl : chain4Tree.par 1 = some 0)
      (by decide)]

/-- N2 at the last state of the chain model is 1.

* `a`: the discount per step
* `ζ`: the exponent

The result is `(n2Count a ζ).val` of the chain model at `3` being `1`. -/
theorem chain4_n2_three (a ζ : ℝ) : (n2Count a ζ).val chain4Model unitPolicy 0 3 = 1 := by
  rw [n2Count_val a ζ chain4_wf.form, childPairs,
    chain4_pairs_three ((n2Count a ζ).val chain4Model unitPolicy 0)]
  simp [n2Rule]

/-- N2 at the state `2` of the chain model is `1 + a^ζ`.

* `a`: the discount per step
* `ζ`: the exponent

The result is `(n2Count a ζ).val` of the chain model at `2` being `1 + a ^ ζ`. -/
theorem chain4_n2_two (a ζ : ℝ) : (n2Count a ζ).val chain4Model unitPolicy 0 2 = 1 + a ^ ζ := by
  rw [n2Count_val a ζ chain4_wf.form, childPairs,
    chain4_pairs_two ((n2Count a ζ).val chain4Model unitPolicy 0), chain4_n2_three]
  simp [n2Rule]

/-- **The equations of the split from two chains**: if the split of a wait holds before a
successor of count 1 and before a successor of count `y ≠ 1`, then `δ` is multiplicative and
`c(d₁ + d₂) = c(d₁) + δ(d₁) c(d₂)`.

* `c`, `δ`: the own term and the discount of a wait (implicit)
* `y`: the second count (implicit)
* `hy`: `y ≠ 1`
* `h1`: the split before a successor of count 1
* `h2`: the split before a successor of count `y`

The result is the two equations, for all `d₁, d₂ ≥ 0`. -/
theorem durEquations_of_chain {c δ : ℝ → ℝ} {y : ℝ} (hy : y ≠ 1)
    (h1 : ∀ d₁ d₂, 0 ≤ d₁ → 0 ≤ d₂ →
      c (d₁ + d₂) + δ (d₁ + d₂) * 1 = c d₁ + δ d₁ * (c d₂ + δ d₂ * 1))
    (h2 : ∀ d₁ d₂, 0 ≤ d₁ → 0 ≤ d₂ →
      c (d₁ + d₂) + δ (d₁ + d₂) * y = c d₁ + δ d₁ * (c d₂ + δ d₂ * y)) :
    (∀ d₁ d₂, 0 ≤ d₁ → 0 ≤ d₂ → δ (d₁ + d₂) = δ d₁ * δ d₂) ∧
      ∀ d₁ d₂, 0 ≤ d₁ → 0 ≤ d₂ → c (d₁ + d₂) = c d₁ + δ d₁ * c d₂ := by
  have hδ : ∀ d₁ d₂, 0 ≤ d₁ → 0 ≤ d₂ → δ (d₁ + d₂) = δ d₁ * δ d₂ := by
    intro d₁ d₂ h₁ h₂
    have e1 := h1 d₁ d₂ h₁ h₂
    have e2 := h2 d₁ d₂ h₁ h₂
    have hz : (δ (d₁ + d₂) - δ d₁ * δ d₂) * (y - 1) = 0 := by linear_combination e2 - e1
    rcases mul_eq_zero.1 hz with h | h
    · exact sub_eq_zero.1 h
    · exact absurd (sub_eq_zero.1 h) hy
  refine ⟨hδ, fun d₁ d₂ h₁ h₂ => ?_⟩
  have e1 := h1 d₁ d₂ h₁ h₂
  have e := hδ d₁ d₂ h₁ h₂
  linear_combination e1 - e

/-- **D-t from the equations** (the argument of `firstTheoremCountDuration`): with `c(1) = 1`,
`δ(1) = a^ζ`, `δ` multiplicative, positive and monotone or antitone on `[0, ∞)`, and
`c(d₁ + d₂) = c(d₁) + δ(d₁) c(d₂)`, the two functions are those of D-t, for `0 < a ≠ 1` and
`ζ > 0` (`lemmaD_mul`, `lemmaD`).

* `d`: a number
* `c`, `δ`: the own term and the discount of a wait (implicit)
* `a`, `ζ`: the discount per step and the exponent (implicit)
* `ha`: `0 < a`
* `ha1`: `a ≠ 1`
* `hζ`: `0 < ζ`
* `hpos`: `δ > 0` on `[0, ∞)`
* `hmono`: `δ` is monotone or antitone on `[0, ∞)`
* `hc1`: `c 1 = 1`
* `hδ1`: `δ 1 = a ^ ζ`
* `hc`: `c (d₁ + d₂) = c d₁ + δ d₁ * c d₂` for `d₁, d₂ ≥ 0`
* `hδ`: `δ (d₁ + d₂) = δ d₁ * δ d₂` for `d₁, d₂ ≥ 0`

The result is `δ d = a ^ (ζ * d) ∧ c d = (1 - a ^ (ζ * d)) / (1 - a ^ ζ)` for `d ≥ 0`. -/
theorem dt_of_equations {c δ : ℝ → ℝ} {a ζ : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hζ : 0 < ζ)
    (hpos : ∀ d, 0 ≤ d → 0 < δ d) (hmono : MonotoneOn δ (Ici 0) ∨ AntitoneOn δ (Ici 0))
    (hc1 : c 1 = 1) (hδ1 : δ 1 = a ^ ζ)
    (hc : ∀ d₁ d₂, 0 ≤ d₁ → 0 ≤ d₂ → c (d₁ + d₂) = c d₁ + δ d₁ * c d₂)
    (hδ : ∀ d₁ d₂, 0 ≤ d₁ → 0 ≤ d₂ → δ (d₁ + d₂) = δ d₁ * δ d₂) :
    ∀ d, 0 ≤ d → δ d = a ^ (ζ * d) ∧ c d = (1 - a ^ (ζ * d)) / (1 - a ^ ζ) := by
  have hδd : ∀ d, 0 ≤ d → δ d = a ^ (ζ * d) := by
    intro d hd
    rw [lemmaD_mul hpos hmono (fun d hd d' hd' => hδ d d' hd hd') d hd, hδ1,
      Real.rpow_mul ha.le]
  have hγ : a ^ ζ ≠ 1 := rpow_ne_one_of ha ha1 hζ.ne'
  have hw : ∀ d, 0 ≤ d → ∀ d', 0 ≤ d' → c (d + d') = c d + (a ^ ζ) ^ d * c d' := by
    intro d hd d' hd'
    rw [hc d d' hd hd', hδd d hd, Real.rpow_mul ha.le]
  intro d hd
  refine ⟨hδd d hd, ?_⟩
  rw [lemmaD hγ hw d hd, hc1, one_mul, Real.rpow_mul ha.le]

/-- **The functions of D-t from the equations, for every `a > 0`**: `δ(d) = a^(ζd)`; for
`a ≠ 1`, `c(d) = (1 − a^(ζd))/(1 − a^ζ)` (`dt_of_equations`); for `a = 1` and `c` monotone,
`c(d) = d` (`additive_monotoneOn_linear`).

* `c`, `δ`: the own term and the discount of a wait (implicit)
* `a`, `ζ`: the discount per step and the exponent (implicit)
* `ha`: `0 < a`
* `hζ`: `0 < ζ`
* `hpos`: `δ > 0` on `[0, ∞)`
* `hmono`: `δ` is monotone or antitone on `[0, ∞)`
* `hc1`: `c 1 = 1`
* `hδ1`: `δ 1 = a ^ ζ`
* `hc`: `c (d₁ + d₂) = c d₁ + δ d₁ * c d₂` for `d₁, d₂ ≥ 0`
* `hδ`: `δ (d₁ + d₂) = δ d₁ * δ d₂` for `d₁, d₂ ≥ 0`

The result is the three statements. -/
theorem dt_cases_of_equations {c δ : ℝ → ℝ} {a ζ : ℝ} (ha : 0 < a) (hζ : 0 < ζ)
    (hpos : ∀ d, 0 ≤ d → 0 < δ d) (hmono : MonotoneOn δ (Ici 0) ∨ AntitoneOn δ (Ici 0))
    (hc1 : c 1 = 1) (hδ1 : δ 1 = a ^ ζ)
    (hc : ∀ d₁ d₂, 0 ≤ d₁ → 0 ≤ d₂ → c (d₁ + d₂) = c d₁ + δ d₁ * c d₂)
    (hδ : ∀ d₁ d₂, 0 ≤ d₁ → 0 ≤ d₂ → δ (d₁ + d₂) = δ d₁ * δ d₂) :
    (∀ d, 0 ≤ d → δ d = a ^ (ζ * d)) ∧
      (a ≠ 1 → ∀ d, 0 ≤ d → c d = (1 - a ^ (ζ * d)) / (1 - a ^ ζ)) ∧
      (a = 1 → MonotoneOn c (Ici 0) → ∀ d, 0 ≤ d → c d = d) := by
  have hδd : ∀ d, 0 ≤ d → δ d = a ^ (ζ * d) := by
    intro d hd
    rw [lemmaD_mul hpos hmono (fun d hd d' hd' => hδ d d' hd hd') d hd, hδ1,
      Real.rpow_mul ha.le]
  refine ⟨hδd, fun ha1 d hd => (dt_of_equations ha ha1 hζ hpos hmono hc1 hδ1 hc hδ d hd).2,
    fun ha1 hcm d hd => ?_⟩
  have hadd : ∀ x, 0 ≤ x → ∀ y, 0 ≤ y → c (x + y) = c x + c y := fun x hx y hy => by
    rw [hc x y hx hy, hδd x hx, ha1, Real.one_rpow, one_mul]
  rw [additive_monotoneOn_linear hcm hadd d hd, hc1, one_mul]

end SafeAgents

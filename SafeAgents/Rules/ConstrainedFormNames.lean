import SafeAgents.Power.DecisionNames
import SafeAgents.Rules.ConstrainedFormIndep

/-!
# That names do not matter follows from the other axioms of the form

`SafeAgents/Rules/ConstrainedFormIndep.lean` shows for each axiom at a given reference but (D2) a
rule that breaks only this one. For (D2) there is none:

* **`names_of_rest`**: with at least three actions (D4) and (K8) at a given reference
  (`ParetoMono`) give (D2). By (K8), read in both directions, two actions with the same data have
  the same probability in one menu, and that is enough (`names_of_same`,
  `SafeAgents/Power/DecisionNames.lean`).
* **`shortfallForm_of_six`**: therefore the six other axioms are enough for the form.
-/

namespace SafeAgents.Constrained

variable {A : Type}

/-- **In the menus of a Pareto monotone rule with Luce's axiom the names do not matter.**

* `A`: the actions
* `R`: the rule
* `hA`: there are three different actions
* `hR`, `h4`, `h8`: `R` obeys the laws of a rule, (D4) and (K8) at a given reference

The result is (D2). -/
theorem names_of_rest {R : DataRule (ℝ × ℝ) A} (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z)
    (hR : R.IsRuleOn Set.univ) (h4 : AxiomD4 Set.univ R) (h8 : ParetoMono R) :
    AxiomD2 Set.univ R :=
  names_of_same hA hR h4 fun l x hm a ha b hb e =>
    le_antisymm (h8 l x hm b hb a ha (by rw [e]) (by rw [e]))
      (h8 l x hm a ha b hb (by rw [e]) (by rw [e]))

/-- **Six axioms are enough for the form**: (D2) can be left out of the list.

* `A`: the actions
* `t`: the reference
* `R`: the rule
* `hA`: there are three different actions
* `hR`: `R` obeys the laws of a rule on all pairs `(ℓ, q)`
* `h`: it meets all axioms of the list but (D2)

The result is that `R` is the exponential rule with separate terms for assistance, shortfall and
surplus, with some factors `α, b, c ≥ 0`. -/
theorem shortfallForm_of_six {t : ℝ} {R : DataRule (ℝ × ℝ) A}
    (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) (hR : R.IsRuleOn Set.univ)
    (h : ∀ X : FormAxiom, X ≠ .names → X.Holds t R) :
    ∃ α b c : ℝ, 0 ≤ α ∧ 0 ≤ b ∧ 0 ≤ c ∧ SameOn Set.univ R (kinkRule t α b c) := by
  refine (shortfallForm A t R hA hR).1 fun X => ?_
  by_cases hX : X = .names
  · subst hX
    exact names_of_rest hA hR (h .luce nofun) (h .pareto nofun)
  · exact h X hX

end SafeAgents.Constrained

import SafeAgents.Power.DecisionNames
import Trial.Power.CertEquivRule
import Trial.Power.DecisionFormsClosed
import Trial.Rules.RefAxiomsIndep

/-!
# The forms of a rule of choice, without the axiom on names

`SafeAgents/Power/DecisionFormsCost.lean`, `SafeAgents/Power/DecisionFormsLaw.lean` and
`Trial/Power/CertEquivRule.lean` characterise the power law, the exponential rule and the rules that
read a law through a certainty equivalent, for at least three actions. One of the axioms there is
(D2), that names and order of the actions do not matter. It follows from the others
(`SafeAgents/Power/DecisionNames.lean`), so the same theorems hold without it:

* **`powerForm_iff_four`**, `powerForm_strict_iff_four`: the power law on costs;
* **`expForm_iff_four`**, `expForm_strict_iff_four`: the exponential rule on costs;
* `powerForm_closed_iff_three`, `expForm_closed_iff_three`: the same without positive
  probabilities; then the only further rule takes a least cost, with equal chances;
* `lawForm_iff_four`: the power law for rules that read, for each action, the law of long-term
  power at its successors;
* **`certRule_iff_four`**: the rules that read each law through a certainty equivalent;
* **`certRule_independent`**: none of the four demands at sure values that are left in the last
  theorem follows from the others. The examples read each law through its mean.

New definition, for the examples: `viaMean`.
-/

namespace SafeAgents

open Set Constrained

variable {A : Type}

/-! ### Rules on costs -/

/-- A rule on costs with the strict (D6), whose probabilities at equal costs do not depend on the
cost, does not read the names of the actions.

* `A`: the actions (implicit)
* `hA`: there are three different actions
* `r`, `hr`: the rule, with its laws (`r` implicit)
* `h3`, `h4`, `h6`: (D3), (D4), and the strict (D6)
* `hi`: two actions with the same cost have the same probabilities as with another common cost

The result is (D2). -/
theorem names_of_strict_costs (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {r : DecisionRule ℝ A}
    (hr : r.IsRule) (h3 : AxiomD3 costs r) (h4 : AxiomD4 costs r) (h6 : AxiomD6Strict costs id r)
    (hi : ∀ a b, a ≠ b → ∀ t ∈ costs, ∀ u ∈ costs,
      actProb r [a, b] (fun _ => t) a = actProb r [a, b] (fun _ => u) a) : AxiomD2 costs r :=
  names_of_strict hA (hr.isRuleOn costs) h3 h4 h6
    ⟨1, mem_Ioi.2 one_pos, 2, mem_Ioi.2 two_pos, one_lt_two⟩
    (fun t ht u _ h => ⟨(t + u) / 2, lt_trans (show (0 : ℝ) < t from ht) (by
      show t < (t + u) / 2
      have : t < u := h
      linarith), by
        have : t < u := h
        constructor <;> show _ < _ <;> simp only [id] <;> linarith⟩) hi

/-- **The power law on costs, by four axioms**: positive probabilities (D3), Luce's axiom (D4), a
common factor changes nothing (D5), and a lower cost never has the lower probability (D6).

* `A`: the actions (implicit)
* `hA`: there are three different actions
* `r`, `hr`: the rule, with its laws (`r` implicit)

The result is the equivalence. -/
theorem powerForm_iff_four (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {r : DecisionRule ℝ A}
    (hr : r.IsRule) :
    (AxiomD3 costs r ∧ AxiomD4 costs r ∧ AxiomD5 r ∧ AxiomD6 costs id r) ↔
      ∃ β : ℝ, 0 ≤ β ∧ SameOn costs r (powerLaw β) :=
  ⟨fun h => (powerForm_iff hA hr).1 ⟨names_of_order hA (hr.isRuleOn _) h.2.1 h.2.2.2, h⟩,
    fun h => ((powerForm_iff hA hr).2 h).2⟩

/-- **The power law with a positive exponent, by four axioms**: as in `powerForm_iff_four`, and a
lower cost has the higher probability.

* `A`: the actions (implicit)
* `hA`: there are three different actions
* `r`, `hr`: the rule, with its laws (`r` implicit)

The result is the equivalence. -/
theorem powerForm_strict_iff_four (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {r : DecisionRule ℝ A}
    (hr : r.IsRule) :
    (AxiomD3 costs r ∧ AxiomD4 costs r ∧ AxiomD5 r ∧ AxiomD6Strict costs id r) ↔
      ∃ β : ℝ, 0 < β ∧ SameOn costs r (powerLaw β) := by
  refine ⟨fun h => (powerForm_strict_iff hA hr).1 ⟨names_of_strict_costs hA hr h.1 h.2.1 h.2.2.2
    fun a b hab t ht u hu => ?_, h⟩, fun h => ((powerForm_strict_iff hA hr).2 h).2⟩
  have ht' : (0 : ℝ) < t := ht
  have e := h.2.2.1 (u / t) (div_pos hu ht') [a, b] (fun _ => t) (isMenu_pair hab ht ht)
    (isMenu_pair hab (mul_pos (div_pos hu ht') ht') (mul_pos (div_pos hu ht') ht')) a (by simp)
  rw [← e]
  exact congrArg (fun c => actProb r [a, b] (fun _ => c) a) (div_mul_cancel₀ u ht'.ne')

/-- **The exponential rule on costs, by four axioms**: positive probabilities (D3), Luce's axiom
(D4), a common shift changes nothing (D5′), and a lower cost never has the lower probability (D6).

* `A`: the actions (implicit)
* `hA`: there are three different actions
* `r`, `hr`: the rule, with its laws (`r` implicit)

The result is the equivalence. -/
theorem expForm_iff_four (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {r : DecisionRule ℝ A}
    (hr : r.IsRule) :
    (AxiomD3 costs r ∧ AxiomD4 costs r ∧ AxiomD5Shift r ∧ AxiomD6 costs id r) ↔
      ∃ β : ℝ, 0 ≤ β ∧ SameOn costs r (expRule β) :=
  ⟨fun h => (expForm_iff hA hr).1 ⟨names_of_order hA (hr.isRuleOn _) h.2.1 h.2.2.2, h⟩,
    fun h => ((expForm_iff hA hr).2 h).2⟩

/-- **The exponential rule with a positive parameter, by four axioms**: as in `expForm_iff_four`,
and a lower cost has the higher probability.

* `A`: the actions (implicit)
* `hA`: there are three different actions
* `r`, `hr`: the rule, with its laws (`r` implicit)

The result is the equivalence. -/
theorem expForm_strict_iff_four (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {r : DecisionRule ℝ A}
    (hr : r.IsRule) :
    (AxiomD3 costs r ∧ AxiomD4 costs r ∧ AxiomD5Shift r ∧ AxiomD6Strict costs id r) ↔
      ∃ β : ℝ, 0 < β ∧ SameOn costs r (expRule β) := by
  refine ⟨fun h => (expForm_strict_iff hA hr).1 ⟨names_of_strict_costs hA hr h.1 h.2.1 h.2.2.2
    fun a b hab t ht u hu => ?_, h⟩, fun h => ((expForm_strict_iff hA hr).2 h).2⟩
  have hu' : t + (u - t) ∈ costs := by rwa [add_sub_cancel]
  have e := h.2.2.1 (u - t) [a, b] (fun _ => t) (isMenu_pair hab ht ht)
    (isMenu_pair hab hu' hu') a (by simp)
  rw [← e]
  exact congrArg (fun c => actProb r [a, b] (fun _ => c) a) (add_sub_cancel t u)

/-- **Without positive probabilities, on costs with a common factor**: Luce's axiom (D4), (D5) and
(D6) leave the power laws and the rule that takes a least cost, with equal chances.

* `A`: the actions (implicit)
* `hA`: there are three different actions
* `r`, `hr`: the rule, with its laws (`r` implicit)

The result is the equivalence. -/
theorem powerForm_closed_iff_three (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z)
    {r : DecisionRule ℝ A} (hr : r.IsRule) :
    (AxiomD4 costs r ∧ AxiomD5 r ∧ AxiomD6 costs id r) ↔
      (∃ β : ℝ, 0 ≤ β ∧ SameOn costs r (powerLaw β)) ∨ SameOn costs r (leastRule uniformTie) :=
  ⟨fun h => (powerForm_closed_iff hA hr).1 ⟨names_of_order hA (hr.isRuleOn _) h.1 h.2.2, h⟩,
    fun h => ((powerForm_closed_iff hA hr).2 h).2⟩

/-- **Without positive probabilities, on costs with a common shift**: Luce's axiom (D4), (D5′) and
(D6) leave the exponential rules and the rule that takes a least cost, with equal chances.

* `A`: the actions (implicit)
* `hA`: there are three different actions
* `r`, `hr`: the rule, with its laws (`r` implicit)

The result is the equivalence. -/
theorem expForm_closed_iff_three (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z)
    {r : DecisionRule ℝ A} (hr : r.IsRule) :
    (AxiomD4 costs r ∧ AxiomD5Shift r ∧ AxiomD6 costs id r) ↔
      (∃ β : ℝ, 0 ≤ β ∧ SameOn costs r (expRule β)) ∨ SameOn costs r (leastRule uniformTie) :=
  ⟨fun h => (expForm_closed_iff hA hr).1 ⟨names_of_order hA (hr.isRuleOn _) h.1 h.2.2, h⟩,
    fun h => ((expForm_closed_iff hA hr).2 h).2⟩

/-! ### Rules on laws -/

/-- **The power law on laws of long-term power, by four axioms**: positive probabilities, Luce's
axiom, a common shift changes nothing, and an action with a lower cost `E 2^(−κL)` never has the
lower probability.

* `A`: the actions (implicit)
* `hA`: there are three different actions
* `κ`, `hκ`: the exponent of the cost, positive (`κ` implicit)
* `R`, `hR`: the rule on laws, with its laws (`R` implicit)

The result is the equivalence. -/
theorem lawForm_iff_four (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {κ : ℝ} (hκ : 0 < κ)
    {R : DataRule (FinDist ℝ ℝ) A} (hR : R.IsRuleOn succLaws) :
    (AxiomD3 succLaws R ∧ AxiomD4 succLaws R ∧ AxiomD5Law R ∧ AxiomD6 succLaws (countCost κ) R) ↔
      ∃ β : ℝ, 0 ≤ β ∧ SameOn succLaws R (policyFormC κ β) :=
  ⟨fun h => (lawForm_iff hA hκ hR).1 ⟨names_of_order hA hR h.2.1 h.2.2.2, h⟩,
    fun h => ((lawForm_iff hA hκ hR).2 h).2⟩

/-- A rule on laws, read at sure values, is a rule on numbers.

* `A`: the actions (implicit)
* `R`, `hR`: the rule on laws, with its laws (`R` implicit)

The result is the laws of a rule for `onSure R`. -/
theorem onSure_isRuleOn {R : DataRule (FinDist ℝ ℝ) A} (hR : R.IsRuleOn succLaws) :
    (onSure R).IsRuleOn univ := by
  have hpure : ∀ (l : List A) (x : A → ℝ), IsMenu univ l x →
      IsMenu succLaws l fun a => FinDist.pure (x a) := fun l x hm =>
    ⟨hm.ne_nil, hm.nodup, fun _ _ => FinDist.isProb_pure _⟩
  exact ⟨fun l x a hm hc => hR.onList l _ a (hpure l x hm) hc,
    fun l x x' hm hx => hR.reads l _ _ (hpure l x hm) fun a ha => by rw [hx a ha],
    fun l x hm => hR.prob l _ (hpure l x hm)⟩

/-- **The rules that read each law through a certainty equivalent, by four axioms at sure values**:
positive probabilities, Luce's axiom, a common shift changes nothing, and a higher value never has
the lower probability.

* `A`: the actions (implicit)
* `hA`: there are three different actions
* `R`, `hR`: the rule on laws, with its laws (`R` implicit)

The result: these axioms hold, and the rule reads each law through some certainty equivalent,
exactly if it is `∝ 2^(β m_λ)` for a number `λ` and a number `β ≥ 0`. -/
theorem certRule_iff_four (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z)
    {R : DataRule (FinDist ℝ ℝ) A} (hR : R.IsRuleOn succLaws) :
    (AxiomD1Cert R ∧ AxiomD3 univ (onSure R) ∧ AxiomD4 univ (onSure R) ∧
      (∀ t : ℝ, InvariantUnder univ (fun x => x + t) (onSure R)) ∧
      AxiomD6 univ (fun x => -x) (onSure R)) ↔
      ∃ lam β : ℝ, 0 ≤ β ∧ SameOn succLaws R (certRule lam β) := by
  refine ⟨fun ⟨h1, h3, h4, h5, h6⟩ => (certRule_iff hA hR).1
    ⟨h1, names_of_order hA (onSure_isRuleOn hR) h4 h6, h3, h4, h5, h6⟩, fun h => ?_⟩
  obtain ⟨h1, -, h3, h4, h5, h6⟩ := (certRule_iff hA hR).2 h
  exact ⟨h1, h3, h4, h5, h6⟩

/-- **A rule on numbers, read as a rule on laws through the mean.**

* `A`: the actions (implicit)
* `K`: the rule on numbers

The result is a rule on laws. -/
noncomputable def viaMean (K : DataRule ℝ A) : DataRule (FinDist ℝ ℝ) A := fun l d =>
  K l fun a => certEquiv 0 (d a).toFinsupp

/-- What such a rule is at sure values, and that it reads each law through a certainty equivalent.

* `A`: the actions (implicit)
* `K`, `hK`: the rule on numbers, with its laws (`K` implicit)

The result is three facts: the laws of a rule, the certainty equivalent, and `K` at sure values. -/
theorem viaMean_facts {K : DataRule ℝ A} (hK : K.IsRuleOn univ) :
    (viaMean K).IsRuleOn succLaws ∧ AxiomD1Cert (viaMean K) ∧ onSure (viaMean K) = K := by
  have hu : ∀ {l : List A} {d : A → FinDist ℝ ℝ}, IsMenu succLaws l d →
      IsMenu univ l fun a => certEquiv 0 (d a).toFinsupp := fun hm =>
    ⟨hm.ne_nil, hm.nodup, fun _ _ => trivial⟩
  refine ⟨⟨fun l d a hm h => hK.onList l _ a (hu hm) h, fun l d d' hm h =>
      hK.reads l _ _ (hu hm) fun a ha => by rw [h a ha], fun l d hm => hK.prob l _ (hu hm)⟩,
    ⟨certEquiv 0, certEquiv_isCertEquiv 0, fun l d d' hm _ h a _ => ?_⟩, ?_⟩
  · exact congrArg (fun q => FinDist.toFinsupp q a) (hK.reads l _ _ (hu hm) h)
  · funext l x
    show K l (fun a => certEquiv 0 (FinDist.pure (x a) : FinDist ℝ ℝ).toFinsupp) = K l x
    simp only [certEquiv_toFinsupp_pure]

/-- **None of the four axioms at sure values follows from the others**, for rules that read each law
through a certainty equivalent.

* `A`: the actions (implicit)
* `hA`: there are three different actions

The result is, for each of the four, a rule on laws that reads each law through its mean, meets the
other three and that names do not matter, and does not meet this one. -/
theorem certRule_independent (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) :
    (∃ R : DataRule (FinDist ℝ ℝ) A, R.IsRuleOn succLaws ∧ AxiomD1Cert R ∧
      AxiomD2 univ (onSure R) ∧ ¬ AxiomD3 univ (onSure R) ∧ AxiomD4 univ (onSure R) ∧
      (∀ t : ℝ, InvariantUnder univ (fun x => x + t) (onSure R)) ∧
      AxiomD6 univ (fun x => -x) (onSure R)) ∧
    (∃ R : DataRule (FinDist ℝ ℝ) A, R.IsRuleOn succLaws ∧ AxiomD1Cert R ∧
      AxiomD2 univ (onSure R) ∧ AxiomD3 univ (onSure R) ∧ ¬ AxiomD4 univ (onSure R) ∧
      (∀ t : ℝ, InvariantUnder univ (fun x => x + t) (onSure R)) ∧
      AxiomD6 univ (fun x => -x) (onSure R)) ∧
    (∃ R : DataRule (FinDist ℝ ℝ) A, R.IsRuleOn succLaws ∧ AxiomD1Cert R ∧
      AxiomD2 univ (onSure R) ∧ AxiomD3 univ (onSure R) ∧ AxiomD4 univ (onSure R) ∧
      (¬ ∀ t : ℝ, InvariantUnder univ (fun x => x + t) (onSure R)) ∧
      AxiomD6 univ (fun x => -x) (onSure R)) ∧
    ∃ R : DataRule (FinDist ℝ ℝ) A, R.IsRuleOn succLaws ∧ AxiomD1Cert R ∧
      AxiomD2 univ (onSure R) ∧ AxiomD3 univ (onSure R) ∧ AxiomD4 univ (onSure R) ∧
      (∀ t : ℝ, InvariantUnder univ (fun x => x + t) (onSure R)) ∧
      ¬ AxiomD6 univ (fun x => -x) (onSure R) := by
  obtain ⟨⟨K1, r1, h1⟩, ⟨K2, r2, h2⟩, ⟨K3, r3, h3⟩, ⟨K4, r4, h4⟩⟩ := levels_independent hA
  obtain ⟨a1, b1, c1⟩ := viaMean_facts r1
  obtain ⟨a2, b2, c2⟩ := viaMean_facts r2
  obtain ⟨a3, b3, c3⟩ := viaMean_facts r3
  obtain ⟨a4, b4, c4⟩ := viaMean_facts r4
  exact ⟨⟨_, a1, b1, c1.symm ▸ h1⟩, ⟨_, a2, b2, c2.symm ▸ h2⟩, ⟨_, a3, b3, c3.symm ▸ h3⟩,
    ⟨_, a4, b4, c4.symm ▸ h4⟩⟩

end SafeAgents

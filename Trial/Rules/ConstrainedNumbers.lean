import Trial.Rules.ConstrainedFacts
import Trial.Rules.ConstrainedAxioms

/-!
# Weight, penalty and net score at high and at low references (trial)

Short facts that the verdicts on the axioms use (`Trial/Rules/ConstrainedVerdicts*.lean`).

* From `L_crit + h` on the weight of assistance is 1, and the net score is
  `β_A q a − B(r) max(0, r − ℓ a)` (`net_high`); at and below `L_crit` the weight is 0, and the net
  score does not read the assistance values (`net_low`, `law_low`).
* The penalty is positive (`penalty_pos`), it falls as the reference rises (`penalty_anti`,
  `penalty_lt`), and up to the height `M` above `L_crit` it is at least `β_L m₀ / max(M, m_min)`
  (`penalty_ge`).
* The choice points that the axioms compare meet `ChoicePoint.Ok` together (`Ok.withAssist`,
  `Ok.withData`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

variable {A : Type}

/-! ### Choice points that differ in their data -/

/-- A choice point meets `ChoicePoint.Ok` whatever its assistance values are.

* `A`: the actions
* `c`: the choice point
* `hc`: the choice point meets `ChoicePoint.Ok`
* `q`: other assistance values

The result is `ChoicePoint.Ok` for the choice point with the values `q`. -/
theorem ChoicePoint.Ok.withAssist {c : ChoicePoint A} (hc : c.Ok) (q : A → ℝ) :
    ({ c with assist := q } : ChoicePoint A).Ok := ⟨hc.ne_nil, hc.nodup, hc.cont⟩

/-- A choice point meets `ChoicePoint.Ok` whatever its levels and assistance values are.

* `A`: the actions
* `c`: the choice point
* `hc`: the choice point meets `ChoicePoint.Ok`
* `ℓ`, `q`: other levels after the actions and other assistance values

The result is `ChoicePoint.Ok` for the choice point with the data `ℓ` and `q`. -/
theorem ChoicePoint.Ok.withData {c : ChoicePoint A} (hc : c.Ok) (ℓ q : A → ℝ) :
    ({ c with after := ℓ, assist := q } : ChoicePoint A).Ok := ⟨hc.ne_nil, hc.nodup, hc.cont⟩

/-! ### The weight of assistance -/

/-- From `L_crit + h` on the weight of assistance is 1.

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `r`: the reference, at least `L_crit + h`
* `h`: the reference is at least `L_crit + h`

The result is `P.weight r = 1`. -/
theorem weight_high {P : Par} (hP : P.Ok) {r : ℝ} (h : P.crit + P.band ≤ r) : P.weight r = 1 :=
  min_eq_left (le_max_of_le_right ((one_le_div hP.band_pos).2 (by linarith)))

/-- At and below `L_crit` the weight of assistance is 0.

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `r`: the reference, at most `L_crit`
* `h`: the reference is at most `L_crit`

The result is `P.weight r = 0`. -/
theorem weight_low {P : Par} (hP : P.Ok) {r : ℝ} (h : r ≤ P.crit) : P.weight r = 0 := by
  have h1 : (r - P.crit) / P.band ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hP.band_pos.le
  rw [Par.weight, max_eq_left h1]
  exact min_eq_right zero_le_one

/-- Above `L_crit` the weight of assistance is positive.

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `r`: the reference, above `L_crit`
* `h`: `P.crit < r`

The result is `0 < P.weight r`. -/
theorem weight_pos {P : Par} (hP : P.Ok) {r : ℝ} (h : P.crit < r) : 0 < P.weight r :=
  lt_min one_pos (lt_max_of_lt_right (div_pos (by linarith) hP.band_pos))

/-- The weight of assistance lies between 0 and 1.

* `P`: the numbers of the rule
* `r`: the reference

The result is the two bounds. -/
theorem weight_mem (P : Par) (r : ℝ) : 0 ≤ P.weight r ∧ P.weight r ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

/-! ### The penalty -/

/-- The penalty is positive.

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `r`: the reference

The result is `0 < P.penalty r`. -/
theorem penalty_pos {P : Par} (hP : P.Ok) (r : ℝ) : 0 < P.penalty r :=
  div_pos (mul_pos hP.betaL_pos hP.scale_pos) (lt_max_of_lt_right hP.floor_pos)

/-- The penalty falls as the reference rises.

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `r`, `r'`: two references, `r ≤ r'`
* `h`: `r ≤ r'`

The result is `P.penalty r' ≤ P.penalty r`. -/
theorem penalty_anti {P : Par} (hP : P.Ok) {r r' : ℝ} (h : r ≤ r') :
    P.penalty r' ≤ P.penalty r :=
  div_le_div_of_nonneg_left (mul_pos hP.betaL_pos hP.scale_pos).le
    (lt_max_of_lt_right hP.floor_pos) (max_le_max_right _ (by linarith))

/-- From `L_crit + m_min` on the penalty is `β_L m₀ / (r − L_crit)`.

* `P`: the numbers of the rule
* `r`: the reference, at least `L_crit + m_min`
* `h`: the reference is at least `L_crit + m_min`

The result is that formula. -/
theorem penalty_high {P : Par} {r : ℝ} (h : P.crit + P.floor ≤ r) :
    P.penalty r = P.betaL * P.scale / (r - P.crit) := by
  rw [Par.penalty, max_eq_left (by linarith)]

/-- From `L_crit + m_min` on the penalty falls strictly.

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `r`, `r'`: two references, the first at least `L_crit + m_min`, the second higher
* `h`: the reference is at least `L_crit + m_min`
* `h'`: `r < r'`

The result is `P.penalty r' < P.penalty r`. -/
theorem penalty_lt {P : Par} (hP : P.Ok) {r r' : ℝ} (h : P.crit + P.floor ≤ r) (h' : r < r') :
    P.penalty r' < P.penalty r := by
  have hf := hP.floor_pos
  rw [penalty_high h, penalty_high (h.trans h'.le)]
  exact div_lt_div_of_pos_left (mul_pos hP.betaL_pos hP.scale_pos) (by linarith) (by linarith)

/-- **Up to the height `M` above `L_crit` the penalty has a positive lower bound.**

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `M`: the height
* `r`: the reference, at most `L_crit + M`
* `h`: `r ≤ P.crit + M`

The result is `β_L m₀ / max(M, m_min) ≤ P.penalty r`. -/
theorem penalty_ge {P : Par} (hP : P.Ok) {M r : ℝ} (h : r ≤ P.crit + M) :
    P.betaL * P.scale / max M P.floor ≤ P.penalty r :=
  div_le_div_of_nonneg_left (mul_pos hP.betaL_pos hP.scale_pos).le
    (lt_max_of_lt_right hP.floor_pos) (max_le_max_right _ (by linarith))

/-! ### The net score -/

/-- **From `L_crit + h` on the net score is `β_A q a − B(r) max(0, r − ℓ a)`.**

* `A`: the actions
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `c`: the choice point
* `r`: the reference, at least `L_crit + h`
* `h`: the reference is at least `L_crit + h`
* `a`: the action

The result is that formula. -/
theorem net_high {P : Par} (hP : P.Ok) (c : ChoicePoint A) {r : ℝ} (h : P.crit + P.band ≤ r)
    (a : A) : P.net c r a = P.betaA * c.assist a - P.penalty r * max 0 (r - c.after a) := by
  rw [Par.net_eq, weight_high hP h]
  ring

/-- **At and below `L_crit` the net score does not read the assistance values.**

* `A`: the actions
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `c`: the choice point
* `r`: the reference, at most `L_crit`
* `h`: the reference is at most `L_crit`
* `a`: the action

The result is `β_P ℓ a − B(r) max(0, r − ℓ a)`. -/
theorem net_low {P : Par} (hP : P.Ok) (c : ChoicePoint A) {r : ℝ} (h : r ≤ P.crit) (a : A) :
    P.net c r a = P.betaP * c.after a - P.penalty r * max 0 (r - c.after a) := by
  rw [Par.net_eq, weight_low hP h]
  ring

/-- **At a reference at or below `L_crit` the law does not depend on the assistance values.**

* `A`: the actions
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `c`: the choice point
* `r`: the reference, at most `L_crit`
* `h`: the reference is at most `L_crit`
* `q`: other assistance values

The result is that the law stays the same. -/
theorem law_low {P : Par} (hP : P.Ok) (c : ChoicePoint A) {r : ℝ} (h : r ≤ P.crit) (q : A → ℝ) :
    P.law { c with assist := q } r = P.law c r := by
  have hn : ∀ a ∈ ({ c with assist := q } : ChoicePoint A).menu,
      P.net { c with assist := q } r a = P.net c r a + 0 := fun a _ => by
    rw [net_low hP _ h, net_low hP c h, add_zero]
  exact law_congr (P := P) (P' := P) (c := { c with assist := q }) (c' := c) hP.beta_pos
    hP.beta_pos (Eq.refl c.menu) (r := r) (r' := r) 0 hn

/-- Two available actions have the same probability exactly if they have the same net score.

* `A`: the actions
* `P`: the numbers of the rule, with `0 < β`
* `hP`: `0 < P.beta`
* `c`: the choice point, its menu without repetitions
* `hn`: the menu has no repetitions
* `r`: the reference
* `a`, `b`: two actions of the menu
* `ha`: `a` is on the menu
* `hb`: `b` is on the menu

The result is `π(a) = π(b) ↔ net a = net b`. -/
theorem law_eq_iff {P : Par} (hP : 0 < P.beta) {c : ChoicePoint A} (hn : c.menu.Nodup) (r : ℝ)
    {a b : A} (ha : a ∈ c.menu) (hb : b ∈ c.menu) :
    P.law c r a = P.law c r b ↔ P.net c r a = P.net c r b := by
  rw [le_antisymm_iff, le_antisymm_iff, law_le_iff hP hn r ha hb, law_le_iff hP hn r hb ha]

end SafeAgents.Constrained

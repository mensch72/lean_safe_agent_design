import Trial.Power.Axioms.TwoRatesChoice
import Trial.Power.Axioms.TwoRatesSoftmaxHomotopy

/-!
# Homotopy facts for the constrained family `Par`

Continuity of the policy in the reference and the strengths, monotonicity of odds,
limits of the strengths, and the specialisation to the two-round stock choice.
-/

namespace SafeAgents.Constrained.ParHomotopy

open Filter Topology
open SafeAgents.Constrained

variable {A : Type}

/-! ### Boltzmann law in terms of one fixed action -/

/-- The law of the family at a choice point is the Boltzmann law of its net scores. -/
theorem law_eq_boltz {P : Par} (hP : 0 < P.beta) (c : ChoicePoint A) (r : ℝ) :
    P.law c r = fun a => (boltz c.menu (fun b => P.net c r b)).toFinsupp a := by
  funext a
  rw [Par.law, actProb, rule_eq_uncapped P hP r c.menu c.data]
  rfl

/-- A Boltzmann law normalised at a fixed available action. -/
theorem boltz_toFinsupp_eq_one_div {l : List A} (hn : l.Nodup) (s : A → ℝ) {a : A}
    (ha : a ∈ l) :
    (boltz l s).toFinsupp a = 1 / (l.map fun b => Real.exp (s b - s a)).sum := by
  rw [boltz_apply hn s ha]
  have hfac : ∀ b ∈ l, Real.exp (s b) = Real.exp (s a) * Real.exp (s b - s a) := by
    intro b _
    rw [← Real.exp_add]
    congr 1
    ring
  rw [List.map_congr_left hfac]
  rw [List.sum_map_mul_left]
  have he := Real.exp_ne_zero (s a)
  field_simp [he]

/-- The probability of an available action as `1 / Σ_b exp (net b - net a)`. -/
theorem law_eq_one_div {P : Par} (hP : 0 < P.beta) {c : ChoicePoint A} (hn : c.menu.Nodup)
    (r : ℝ) {a : A} (ha : a ∈ c.menu) :
    P.law c r a = 1 / (c.menu.map fun b => Real.exp (P.net c r b - P.net c r a)).sum := by
  have hb := law_eq_boltz hP c r
  rw [show P.law c r a = (boltz c.menu (fun b => P.net c r b)).toFinsupp a from
    congrFun hb a]
  exact boltz_toFinsupp_eq_one_div hn _ ha

/-- **Odds of two available actions** are the exponential of the difference of their net scores. -/
theorem law_odds {P : Par} (hP : 0 < P.beta) {c : ChoicePoint A} (hn : c.menu.Nodup)
    (r : ℝ) {a b : A} (ha : a ∈ c.menu) (hb : b ∈ c.menu) :
    P.law c r a / P.law c r b = Real.exp (P.net c r a - P.net c r b) := by
  rw [law_apply hP hn r ha, law_apply hP hn r hb]
  rw [div_div_div_cancel_right₀ (sum_exp_pos (List.ne_nil_of_mem ha) _).ne', ← Real.exp_sub]

/-! ### Monotonicity of the weight in the reference -/

/-- The weight of assistance is nondecreasing in the reference when the band is positive. -/
theorem weight_monotone (P : Par) (hband : 0 < P.band) : Monotone P.weight := by
  intro r r' h
  have h1 : (r - P.crit) / P.band ≤ (r' - P.crit) / P.band :=
    div_le_div_of_nonneg_right (by linarith) hband.le
  have h2 : max 0 ((r - P.crit) / P.band) ≤ max 0 ((r' - P.crit) / P.band) :=
    max_le_max (le_refl 0) h1
  exact min_le_min (le_refl 1) h2

/-- On the closed band `[crit, crit + band]` the weight is strictly increasing. -/
theorem weight_strictMonoOn (P : Par) (hband : 0 < P.band) :
    StrictMonoOn P.weight (Set.Icc P.crit (P.crit + P.band)) := by
  intro r hr r' hr' hlt
  obtain ⟨hrl, hru⟩ := hr
  obtain ⟨hr'l, hr'u⟩ := hr'
  have h0 : 0 ≤ (r - P.crit) / P.band := div_nonneg (by linarith) hband.le
  have h1 : (r' - P.crit) / P.band ≤ 1 := (div_le_one hband).2 (by linarith)
  have hlt' : (r - P.crit) / P.band < (r' - P.crit) / P.band :=
    div_lt_div_of_pos_right (by linarith) hband
  have hwr : P.weight r = (r - P.crit) / P.band := by
    rw [Par.weight, max_eq_right h0, min_eq_right (hlt'.le.trans h1)]
  have hwr' : P.weight r' = (r' - P.crit) / P.band := by
    rw [Par.weight, max_eq_right (h0.trans hlt'.le), min_eq_right h1]
  rw [hwr, hwr']
  exact hlt'

end SafeAgents.Constrained.ParHomotopy

import Trial.Power.Axioms.PlanSupportAndUseDynamics

/-!
# Discount statics of the canonical active support

Increasing the discount moves the canonical ban later.  Since the active
support is the interval from the ban to the terminal date, the active support
at the larger discount is contained in the active support at the smaller one,
with strict inclusion and strictly smaller cardinality whenever the ban moves
strictly.
-/

namespace SafeAgents.TwoRates

open Finset

/-- The active support at a larger discount is contained in that at a smaller
discount on the same finite horizon. -/
theorem roundUse_roundOptimalPlan_support_subset_of_discount_le
    {K : ℕ} {a g h θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hgh : g ≤ h) (hh1 : h < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) :
    (Finset.range K).filter
        (fun t => 0 < roundUse a (roundOptimalPlan K a h θ R) t) ⊆
      (Finset.range K).filter
        (fun t => 0 < roundUse a (roundOptimalPlan K a g θ R) t) := by
  have hh0 : 0 < h := hg0.trans_le hgh
  have hg1 : g < 1 := hgh.trans_lt hh1
  rw [roundUse_roundOptimalPlan_support_eq_Icc
      (K := K) (a := a) (g := h) (θ := θ) (R := R)
      ha0 ha1 hh0 hh1 hθ hR hK,
    roundUse_roundOptimalPlan_support_eq_Icc
      (K := K) (a := a) (g := g) (θ := θ) (R := R)
      ha0 ha1 hg0 hg1 hθ hR hK]
  exact Finset.Icc_subset_Icc
    (roundOptimalBan_mono_of_discount_le ha0 ha1 hg0 hgh hh1 hθ) le_rfl

/-- A strictly later ban at the larger discount gives a strict reverse
inclusion of active supports. -/
theorem roundUse_roundOptimalPlan_support_ssubset_of_optimalBan_lt
    {K : ℕ} {a g h θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hgh : g ≤ h) (hh1 : h < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    (hban : roundOptimalBan K a g θ < roundOptimalBan K a h θ) :
    (Finset.range K).filter
        (fun t => 0 < roundUse a (roundOptimalPlan K a h θ R) t) ⊂
      (Finset.range K).filter
        (fun t => 0 < roundUse a (roundOptimalPlan K a g θ R) t) := by
  have hh0 : 0 < h := hg0.trans_le hgh
  have hg1 : g < 1 := hgh.trans_lt hh1
  rw [roundUse_roundOptimalPlan_support_eq_Icc
      (K := K) (a := a) (g := h) (θ := θ) (R := R)
      ha0 ha1 hh0 hh1 hθ hR hK,
    roundUse_roundOptimalPlan_support_eq_Icc
      (K := K) (a := a) (g := g) (θ := θ) (R := R)
      ha0 ha1 hg0 hg1 hθ hR hK]
  exact Finset.Icc_ssubset_Icc_left (roundOptimalBan_le_pred K a g θ) hban le_rfl

/-- The number of active dates is antitone in the discount. -/
theorem roundUse_roundOptimalPlan_support_card_le_of_discount_le
    {K : ℕ} {a g h θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hgh : g ≤ h) (hh1 : h < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) :
    ((Finset.range K).filter
        (fun t => 0 < roundUse a (roundOptimalPlan K a h θ R) t)).card ≤
      ((Finset.range K).filter
        (fun t => 0 < roundUse a (roundOptimalPlan K a g θ R) t)).card :=
  Finset.card_le_card
    (roundUse_roundOptimalPlan_support_subset_of_discount_le
      ha0 ha1 hg0 hgh hh1 hθ hR hK)

/-- A strictly later ban at the larger discount strictly decreases the number
of active dates. -/
theorem roundUse_roundOptimalPlan_support_card_lt_of_optimalBan_lt
    {K : ℕ} {a g h θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hgh : g ≤ h) (hh1 : h < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    (hban : roundOptimalBan K a g θ < roundOptimalBan K a h θ) :
    ((Finset.range K).filter
        (fun t => 0 < roundUse a (roundOptimalPlan K a h θ R) t)).card <
      ((Finset.range K).filter
        (fun t => 0 < roundUse a (roundOptimalPlan K a g θ R) t)).card :=
  Finset.card_lt_card
    (roundUse_roundOptimalPlan_support_ssubset_of_optimalBan_lt
      ha0 ha1 hg0 hgh hh1 hθ hR hK hban)

/-- Exact strict cardinality statics across two discounts: the larger-discount
plan has fewer active dates exactly when its canonical ban is strictly later. -/
theorem roundUse_roundOptimalPlan_support_card_lt_iff_of_discount
    {K : ℕ} {a g h θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hh0 : 0 < h) (hh1 : h < 1) (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) :
    ((Finset.range K).filter
        (fun t => 0 < roundUse a (roundOptimalPlan K a h θ R) t)).card <
      ((Finset.range K).filter
        (fun t => 0 < roundUse a (roundOptimalPlan K a g θ R) t)).card ↔
      roundOptimalBan K a g θ < roundOptimalBan K a h θ := by
  rw [roundUse_roundOptimalPlan_support_card
      (K := K) (a := a) (g := h) (θ := θ) (R := R)
      ha0 ha1 hh0 hh1 hθ hR hK,
    roundUse_roundOptimalPlan_support_card
      (K := K) (a := a) (g := g) (θ := θ) (R := R)
      ha0 ha1 hg0 hg1 hθ hR hK]
  have hg := roundOptimalBan_le_pred K a g θ
  have hh := roundOptimalBan_le_pred K a h θ
  omega

/-- The merged rational discount example has strictly fewer active dates at
`9/10` than at `4/5` in five rounds. -/
theorem roundUse_roundOptimalPlan_support_card_discount_lt_example :
    ((Finset.range 5).filter
        (fun t => 0 < roundUse (4 / 5) (roundOptimalPlan 5 (4 / 5) (9 / 10) 1 1) t)).card <
      ((Finset.range 5).filter
        (fun t => 0 < roundUse (4 / 5) (roundOptimalPlan 5 (4 / 5) (4 / 5) 1 1) t)).card := by
  apply roundUse_roundOptimalPlan_support_card_lt_of_optimalBan_lt
    (K := 5) (a := 4 / 5) (g := 4 / 5) (h := 9 / 10) (θ := 1) (R := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact roundOptimalBan_discount_lt_example

end SafeAgents.TwoRates

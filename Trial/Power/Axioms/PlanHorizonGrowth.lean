import Trial.Power.Axioms.PlanSupportAndUseDynamics

/-!
# Exact one-step horizon growth of the canonical plan

The merged horizon results identify when the canonical ban and its active
support grow strictly.  This module gives the exact one-step laws: before the
first negative crossing the ban increases by one and the active support is the
new terminal singleton; afterwards the ban is fixed and the new terminal date
is inserted into the active support.
-/

namespace SafeAgents.TwoRates

/-- Before the first negative crossing, lengthening a positive horizon by one
lengthens the canonical ban by exactly one. -/
theorem roundOptimalBan_succ_eq_add_one_of_le {K : ℕ} (a g θ : ℝ)
    (hK : 0 < K) (hKs : K ≤ roundFirstBanCrossing a g θ) :
    roundOptimalBan (K + 1) a g θ = roundOptimalBan K a g θ + 1 := by
  have hcapK : K - 1 ≤ roundFirstBanCrossing a g θ := by omega
  have hcapSucc : K + 1 - 1 ≤ roundFirstBanCrossing a g θ := by omega
  rw [roundOptimalBan_eq_cap_of_le hcapK,
    roundOptimalBan_eq_cap_of_le hcapSucc]
  omega

/-- After the first negative crossing, lengthening the horizon by one leaves
the canonical ban unchanged. -/
theorem roundOptimalBan_succ_eq_of_crossing_lt {K : ℕ} (a g θ : ℝ)
    (hKs : roundFirstBanCrossing a g θ < K) :
    roundOptimalBan (K + 1) a g θ = roundOptimalBan K a g θ := by
  rw [roundOptimalBan_eq_firstBanCrossing_of_lt hKs,
    roundOptimalBan_eq_firstBanCrossing_of_lt (by omega :
      roundFirstBanCrossing a g θ < K + 1)]

/-- The exact one-step growth criterion for the canonical ban: on a positive
horizon it grows by one precisely before the first negative crossing. -/
theorem roundOptimalBan_succ_eq_add_one_iff {K : ℕ} (a g θ : ℝ) (hK : 0 < K) :
    roundOptimalBan (K + 1) a g θ = roundOptimalBan K a g θ + 1 ↔
      K ≤ roundFirstBanCrossing a g θ := by
  constructor
  · intro h
    by_cases hKs : K ≤ roundFirstBanCrossing a g θ
    · exact hKs
    · have hlt : roundFirstBanCrossing a g θ < K := by omega
      have heq := roundOptimalBan_succ_eq_of_crossing_lt (K := K) a g θ hlt
      omega
  · intro hKs
    exact roundOptimalBan_succ_eq_add_one_of_le a g θ hK hKs

/-- Throughout the pre-crossing regime, ban growth is additive in the horizon:
between positive horizons `K ≤ L ≤ s₀ + 1`, it increases by exactly `L - K`. -/
theorem roundOptimalBan_eq_add_sub_of_le_of_le_succ {K L : ℕ} (a g θ : ℝ)
    (hK : 0 < K) (hKL : K ≤ L)
    (hLs : L ≤ roundFirstBanCrossing a g θ + 1) :
    roundOptimalBan L a g θ = roundOptimalBan K a g θ + (L - K) := by
  have hcapK : K - 1 ≤ roundFirstBanCrossing a g θ := by omega
  have hcapL : L - 1 ≤ roundFirstBanCrossing a g θ := by omega
  rw [roundOptimalBan_eq_cap_of_le hcapK, roundOptimalBan_eq_cap_of_le hcapL]
  omega

/-- At a pre-crossing one-step horizon extension, the active support is the
singleton containing the new terminal date. -/
theorem roundUse_roundOptimalPlan_support_succ_eq_singleton_of_le
    {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    (hKs : K ≤ roundFirstBanCrossing a g θ) :
    (Finset.range (K + 1)).filter
        (fun t => 0 < roundUse a (roundOptimalPlan (K + 1) a g θ R) t) = {K} := by
  have hcap : K + 1 - 1 ≤ roundFirstBanCrossing a g θ := by omega
  simpa using
    (roundUse_roundOptimalPlan_support_eq_singleton_of_cap
      (K := K + 1) (a := a) (g := g) (θ := θ) (R := R)
      ha0 ha1 hg0 hg1 hθ hR (by omega) hcap)

/-- At a post-crossing one-step horizon extension, the old active dates remain
active and the new terminal date is added. -/
theorem roundUse_roundOptimalPlan_support_succ_eq_insert_of_crossing_lt
    {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    (hKs : roundFirstBanCrossing a g θ < K) :
    (Finset.range (K + 1)).filter
        (fun t => 0 < roundUse a (roundOptimalPlan (K + 1) a g θ R) t) =
      insert K ((Finset.range K).filter
        (fun t => 0 < roundUse a (roundOptimalPlan K a g θ R) t)) := by
  rw [roundUse_roundOptimalPlan_support_eq_Icc_of_stable
      (K := K + 1) (a := a) (g := g) (θ := θ) (R := R)
      ha0 ha1 hg0 hg1 hθ hR (by omega) (by omega),
    roundUse_roundOptimalPlan_support_eq_Icc_of_stable
      (K := K) (a := a) (g := g) (θ := θ) (R := R)
      ha0 ha1 hg0 hg1 hθ hR hK hKs]
  simp only [Nat.add_sub_cancel]
  ext t
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

/-- **Exact active-support recurrence.**  Before the crossing the singleton
active date moves to the new terminal date; afterwards the new terminal date
is inserted while all old active dates are retained. -/
theorem roundUse_roundOptimalPlan_support_succ_eq {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) :
    (Finset.range (K + 1)).filter
        (fun t => 0 < roundUse a (roundOptimalPlan (K + 1) a g θ R) t) =
      if K ≤ roundFirstBanCrossing a g θ then {K}
      else insert K ((Finset.range K).filter
        (fun t => 0 < roundUse a (roundOptimalPlan K a g θ R) t)) := by
  by_cases hKs : K ≤ roundFirstBanCrossing a g θ
  · rw [ite_eq_left hKs]
    exact roundUse_roundOptimalPlan_support_succ_eq_singleton_of_le
      ha0 ha1 hg0 hg1 hθ hR hK hKs
  · rw [ite_eq_right hKs]
    exact roundUse_roundOptimalPlan_support_succ_eq_insert_of_crossing_lt
      ha0 ha1 hg0 hg1 hθ hR hK (by omega)

/-- **Exact active-support cardinality recurrence.**  The number of active
dates stays unchanged through the crossing step and increases by exactly one
on every later one-step horizon extension. -/
theorem roundUse_roundOptimalPlan_support_card_succ_eq {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) :
    ((Finset.range (K + 1)).filter
        (fun t => 0 < roundUse a (roundOptimalPlan (K + 1) a g θ R) t)).card =
      if K ≤ roundFirstBanCrossing a g θ then
        ((Finset.range K).filter
          (fun t => 0 < roundUse a (roundOptimalPlan K a g θ R) t)).card
      else
        ((Finset.range K).filter
          (fun t => 0 < roundUse a (roundOptimalPlan K a g θ R) t)).card + 1 := by
  by_cases hKs : K ≤ roundFirstBanCrossing a g θ
  · rw [ite_eq_left hKs]
    rw [roundUse_roundOptimalPlan_support_card_eq_max
        (K := K + 1) (a := a) (g := g) (θ := θ) (R := R)
        ha0 ha1 hg0 hg1 hθ hR (by omega),
      roundUse_roundOptimalPlan_support_card_eq_max
        (K := K) (a := a) (g := g) (θ := θ) (R := R)
        ha0 ha1 hg0 hg1 hθ hR hK]
    omega
  · rw [ite_eq_right hKs]
    rw [roundUse_roundOptimalPlan_support_card_eq_max
        (K := K + 1) (a := a) (g := g) (θ := θ) (R := R)
        ha0 ha1 hg0 hg1 hθ hR (by omega),
      roundUse_roundOptimalPlan_support_card_eq_max
        (K := K) (a := a) (g := g) (θ := θ) (R := R)
        ha0 ha1 hg0 hg1 hθ hR hK]
    omega

end SafeAgents.TwoRates

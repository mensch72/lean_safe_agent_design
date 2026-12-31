import Trial.Power.Axioms.TwoRatesFixedStateExistence

/-!
# Sharp feasibility boundaries for fixed-state round plans

For `a < 1`, a positive-horizon plan with initial count `x` has total use
strictly above `x` as soon as it has a later positive count.  Conversely, any
stock bound strictly above `x` is feasible: put the same sufficiently small
positive count at every later date.  When `a = 1` (or the horizon is one), total
use is exactly `x`, so the stock boundary is non-strict.
-/

namespace SafeAgents.TwoRates

open Finset

/-- A plan with initial count `x`, a common later count `δ`, and zero terminal
count.  This is the explicit feasibility witness used below. -/
noncomputable def roundTwoLevelPlan (K : ℕ) (x δ : ℝ) : ℕ → ℝ :=
  fun t => if t = 0 then x else if t < K then δ else 0

@[simp] theorem roundTwoLevelPlan_zero (K : ℕ) (x δ : ℝ) :
    roundTwoLevelPlan K x δ 0 = x := by
  simp [roundTwoLevelPlan]

theorem roundTwoLevelPlan_of_ne_zero_of_lt {K t : ℕ} {x δ : ℝ}
    (ht0 : t ≠ 0) (ht : t < K) :
    roundTwoLevelPlan K x δ t = δ := by
  simp [roundTwoLevelPlan, ht0, ht]

theorem roundTwoLevelPlan_of_ne_zero_of_not_lt {K t : ℕ} {x δ : ℝ}
    (ht0 : t ≠ 0) (ht : ¬t < K) :
    roundTwoLevelPlan K x δ t = 0 := by
  simp [roundTwoLevelPlan, ht0, ht]

theorem roundTwoLevelPlan_terminal {K : ℕ} {x δ : ℝ} (hK : 0 < K) :
    roundTwoLevelPlan K x δ K = 0 := by
  exact roundTwoLevelPlan_of_ne_zero_of_not_lt (Nat.ne_of_gt hK) (lt_irrefl K)

theorem roundTotalUse_twoLevelPlan (a : ℝ) {K : ℕ} {x δ : ℝ} (hK : 0 < K) :
    roundTotalUse a K (roundTwoLevelPlan K x δ) =
      x + (1 - a) * ((K - 1 : ℕ) : ℝ) * δ := by
  rw [roundTotalUse_eq (roundTwoLevelPlan_terminal hK)]
  have hsum : (∑ t ∈ range (K - 1), roundTwoLevelPlan K x δ (t + 1)) =
      ((K - 1 : ℕ) : ℝ) * δ := by
    calc
      (∑ t ∈ range (K - 1), roundTwoLevelPlan K x δ (t + 1)) =
          ∑ _t ∈ range (K - 1), δ := by
        apply Finset.sum_congr rfl
        intro t ht
        apply roundTwoLevelPlan_of_ne_zero_of_lt (by omega)
        have := Finset.mem_range.mp ht
        omega
      _ = ((K - 1 : ℕ) : ℝ) * δ := by simp [nsmul_eq_mul]
  rw [hsum]
  simp only [roundTwoLevelPlan_zero]
  ring

/-- The two-level profile is feasible whenever its first step and its explicit
total-use formula fit the stock bound. -/
theorem roundPlanFrom_twoLevelPlan {K : ℕ} {a R x δ : ℝ}
    (hK : 0 < K) (ha1 : a ≤ 1)
    (hx : 0 < x) (hδ : 0 < δ) (hfirst : a * δ ≤ x)
    (hR : x + (1 - a) * ((K - 1 : ℕ) : ℝ) * δ ≤ R) :
    RoundPlanFrom K a R x (roundTwoLevelPlan K x δ) := by
  refine ⟨?_, roundTwoLevelPlan_zero K x δ⟩
  refine ⟨roundTwoLevelPlan_terminal hK, ?_, ?_, ?_⟩
  · intro t ht
    by_cases ht0 : t = 0
    · subst t
      simpa using hx
    · rw [roundTwoLevelPlan_of_ne_zero_of_lt ht0 ht]
      exact hδ
  · intro t ht
    by_cases ht0 : t = 0
    · subst t
      rw [roundTwoLevelPlan_zero]
      by_cases h1K : 1 < K
      · rw [roundTwoLevelPlan_of_ne_zero_of_lt (by omega) h1K]
        exact hfirst
      · have hK1 : K = 1 := by omega
        subst K
        simp [roundTwoLevelPlan, hx.le]
    · rw [roundTwoLevelPlan_of_ne_zero_of_lt ht0 ht]
      by_cases hnext : t + 1 < K
      · rw [roundTwoLevelPlan_of_ne_zero_of_lt (by omega) hnext]
        calc
          a * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right ha1 hδ.le
          _ = δ := one_mul δ
      · rw [roundTwoLevelPlan_of_ne_zero_of_not_lt (by omega) hnext, mul_zero]
        exact hδ.le
  · change roundTotalUse a K (roundTwoLevelPlan K x δ) ≤ R
    rw [roundTotalUse_twoLevelPlan a hK]
    exact hR

/-- At least two rounds and `a < 1` force total use to be strictly greater than
the fixed initial count. -/
theorem roundPlanFrom_totalUse_gt {K : ℕ} {a R x : ℝ} {V : ℕ → ℝ}
    (ha1 : a < 1) (hK : 2 ≤ K) (hV : RoundPlanFrom K a R x V) :
    x < roundTotalUse a K V := by
  rw [roundTotalUse_eq hV.1.1, hV.2]
  have hsum : 0 < ∑ t ∈ range (K - 1), V (t + 1) := by
    apply Finset.sum_pos
    · intro t ht
      apply hV.1.2.1 (t + 1)
      have := Finset.mem_range.mp ht
      omega
    · exact Finset.nonempty_range_iff.mpr (by omega)
  have hpos := mul_pos (sub_pos.mpr ha1) hsum
  linarith

/-- **Sharp feasibility for at least two rounds and `a < 1`.**  The stock
bound must be strictly larger than the fixed positive initial count, and every
such strict bound is feasible. -/
theorem exists_roundPlanFrom_ge_two_iff_of_lt_one {K : ℕ} {a R x : ℝ}
    (ha1 : a < 1) (hK : 2 ≤ K) :
    (∃ V : ℕ → ℝ, RoundPlanFrom K a R x V) ↔ 0 < x ∧ x < R := by
  constructor
  · rintro ⟨V, hV⟩
    have hx : 0 < x := by
      rw [← hV.2]
      exact hV.1.2.1 0 (by omega)
    have hbudget : roundTotalUse a K V ≤ R := hV.1.2.2.2
    exact ⟨hx, (roundPlanFrom_totalUse_gt ha1 hK hV).trans_le hbudget⟩
  · rintro ⟨hx, hxR⟩
    let c : ℝ := (1 - a) * ((K - 1 : ℕ) : ℝ)
    have hK0 : 0 < K := by omega
    have hKm1 : 0 < ((K - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < K - 1 by omega)
    have hc : 0 < c := mul_pos (sub_pos.mpr ha1) hKm1
    let δ : ℝ := min x ((R - x) / (2 * c))
    have hδx : δ ≤ x := min_le_left _ _
    have hδfrac : δ ≤ (R - x) / (2 * c) := min_le_right _ _
    have hδ : 0 < δ := lt_min hx (div_pos (sub_pos.mpr hxR) (by positivity))
    have hfirst : a * δ ≤ x := by
      calc
        a * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right ha1.le hδ.le
        _ = δ := one_mul δ
        _ ≤ x := hδx
    have hcdelta : c * δ ≤ (R - x) / 2 := by
      calc
        c * δ ≤ c * ((R - x) / (2 * c)) :=
          mul_le_mul_of_nonneg_left hδfrac hc.le
        _ = (R - x) / 2 := by field_simp [hc.ne']
    refine ⟨roundTwoLevelPlan K x δ, ?_⟩
    apply roundPlanFrom_twoLevelPlan hK0 ha1.le hx hδ hfirst
    change x + c * δ ≤ R
    linarith

/-- **One-round feasibility.**  The terminal count is zero, so total use is
exactly the fixed initial count. -/
theorem exists_roundPlanFrom_one_iff {a R x : ℝ} (ha1 : a ≤ 1) :
    (∃ V : ℕ → ℝ, RoundPlanFrom 1 a R x V) ↔ 0 < x ∧ x ≤ R := by
  constructor
  · rintro ⟨V, hV⟩
    have hx : 0 < x := by
      rw [← hV.2]
      exact hV.1.2.1 0 (by omega)
    have hbudget : roundTotalUse a 1 V ≤ R := hV.1.2.2.2
    have htotal : roundTotalUse a 1 V = x := by
      simp [roundTotalUse, hV.1.1, hV.2]
    exact ⟨hx, by rwa [htotal] at hbudget⟩
  · rintro ⟨hx, hxR⟩
    refine ⟨roundTwoLevelPlan 1 x x, ?_⟩
    apply roundPlanFrom_twoLevelPlan (by omega) ha1 hx hx
      (by
        calc
          a * x ≤ 1 * x := mul_le_mul_of_nonneg_right ha1 hx.le
          _ = x := one_mul x)
    simpa using hxR

/-- **Unit count-discount feasibility.**  Total use telescopes to `x` at every
positive horizon, independently of the later counts. -/
theorem exists_roundPlanFrom_iff_of_eq_one {K : ℕ} {R x : ℝ} (hK : 0 < K) :
    (∃ V : ℕ → ℝ, RoundPlanFrom K 1 R x V) ↔ 0 < x ∧ x ≤ R := by
  constructor
  · rintro ⟨V, hV⟩
    have hx : 0 < x := by
      rw [← hV.2]
      exact hV.1.2.1 0 hK
    have hbudget : roundTotalUse 1 K V ≤ R := hV.1.2.2.2
    have htotal : roundTotalUse 1 K V = x := by
      rw [roundTotalUse_eq hV.1.1, hV.2]
      ring
    exact ⟨hx, by rwa [htotal] at hbudget⟩
  · rintro ⟨hx, hxR⟩
    refine ⟨roundTwoLevelPlan K x x, ?_⟩
    apply roundPlanFrom_twoLevelPlan hK (by norm_num) hx hx (by simp)
    simpa using hxR

/-- The zero-horizon fixed-state problem is feasible exactly for zero initial
count and nonnegative stock. -/
theorem exists_roundPlanFrom_zero_iff (a R x : ℝ) :
    (∃ V : ℕ → ℝ, RoundPlanFrom 0 a R x V) ↔ x = 0 ∧ 0 ≤ R := by
  constructor
  · rintro ⟨V, hV⟩
    have hx : x = 0 := by rw [← hV.2]; exact hV.1.1
    refine ⟨hx, ?_⟩
    have hbudget : roundTotalUse a 0 V ≤ R := hV.1.2.2.2
    simpa [roundTotalUse] using hbudget
  · rintro ⟨rfl, hR⟩
    refine ⟨fun _ => 0, ?_⟩
    refine ⟨⟨rfl, ?_, ?_, ?_⟩, rfl⟩
    · intro t ht
      omega
    · intro t ht
      omega
    · simpa [roundTotalUse] using hR

/-- Enlarging the stock bound preserves a fixed-state feasible plan. -/
theorem roundPlanFrom_mono_stock {K : ℕ} {a R S x : ℝ} {V : ℕ → ℝ}
    (hRS : R ≤ S) (hV : RoundPlanFrom K a R x V) :
    RoundPlanFrom K a S x V := by
  refine ⟨⟨hV.1.1, hV.1.2.1, hV.1.2.2.1, ?_⟩, hV.2⟩
  exact hV.1.2.2.2.trans hRS

/-- **Monotonicity of the fixed-state optimal loss in the stock bound.**  If `V`
is optimal at `R` and `W` is optimal at a larger bound `S`, then `W` has no
larger loss: `V` remains feasible at `S`. -/
theorem roundLeastLossFrom_loss_le_of_stock_le {K : ℕ} {a R S x g θ : ℝ}
    {V W : ℕ → ℝ} (hRS : R ≤ S)
    (hV : RoundLeastLossFrom K a R x g θ V)
    (hW : RoundLeastLossFrom K a S x g θ W) :
    roundLoss g θ K W ≤ roundLoss g θ K V := by
  exact hW.2 V (roundPlanFrom_mono_stock hRS hV.1)

end SafeAgents.TwoRates

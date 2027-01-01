import Trial.Rules.RoughRootArithmetic
import Trial.Rules.RoughCapThreeExponentLimit

/-!
# Ultra-tight rational arithmetic for the exact two-action scalar root

The root equation and its monotonicity are imported from main.  This file only
adds finite Taylor certificates and their menu-bound consequences.  All decimal
endpoints below are exact Lean rationals, not floating-point approximations.
-/

namespace SafeAgents.Rough.Cap4.RootUltraM10

open Finset
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.ExactSupremum
open SafeAgents.Rough.MenuNormalize
open SafeAgents.Rough.Cap3.SharpBudget

/-- Order eighteen gives a rational lower bound for `exp 1`. -/
lemma exp_one_lower_certificate :
    (543656365691809 / 200000000000000 : ℝ) ≤ Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 18
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  apply le_trans ?_ h
  norm_num

/-- Order eighteen gives a rational upper bound for `exp 1`. -/
lemma exp_one_upper_certificate :
    Real.exp 1 ≤ (27182818284590453 / 10000000000000000 : ℝ) := by
  have h := Real.exp_bound' (x := (1 : ℝ)) (by norm_num) (by norm_num)
    (n := 18) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  exact h.trans (by norm_num)

/-- Taylor order twelve at the residual of the lower root endpoint. -/
lemma exp_lower_residual_upper_certificate :
    Real.exp (79871456103 / 200000000000 : ℝ) ≤
      (596346472360633 / 400000000000000 : ℝ) := by
  have h := Real.exp_bound' (x := (79871456103 / 200000000000 : ℝ))
    (by norm_num) (by norm_num) (n := 12) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  exact h.trans (by norm_num)

/-- Taylor order twelve at the residual of the upper root endpoint. -/
lemma exp_upper_residual_lower_certificate :
    (14908661809030361 / 10000000000000000 : ℝ) ≤
      Real.exp (99839320129 / 250000000000 : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg
    (show (0 : ℝ) ≤ 99839320129 / 250000000000 by norm_num) 12
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  apply le_trans ?_ h
  norm_num

/-- Upper exponential certificate at `y = 2.399357280515`. -/
lemma exp_lower_endpoint_upper_certificate :
    Real.exp (479871456103 / 200000000000 : ℝ) <
      (110160938466803 / 10000000000000 : ℝ) := by
  have hdecomp : Real.exp (479871456103 / 200000000000 : ℝ) =
      (Real.exp 1) ^ 2 * Real.exp (79871456103 / 200000000000 : ℝ) := by
    rw [show (479871456103 / 200000000000 : ℝ) =
      1 + 1 + 79871456103 / 200000000000 by norm_num,
      Real.exp_add, Real.exp_add]
    ring
  rw [hdecomp]
  calc
    (Real.exp 1) ^ 2 * Real.exp (79871456103 / 200000000000 : ℝ) ≤
        (27182818284590453 / 10000000000000000 : ℝ) ^ 2 *
          (596346472360633 / 400000000000000 : ℝ) := by
      gcongr
      · exact exp_one_upper_certificate
      · exact exp_lower_residual_upper_certificate
    _ < (110160938466803 / 10000000000000 : ℝ) := by norm_num

/-- Lower exponential certificate at `y = 2.399357280516`. -/
lemma exp_upper_endpoint_lower_certificate :
    (11016093846689 / 1000000000000 : ℝ) <
      Real.exp (599839320129 / 250000000000 : ℝ) := by
  have hdecomp : Real.exp (599839320129 / 250000000000 : ℝ) =
      (Real.exp 1) ^ 2 * Real.exp (99839320129 / 250000000000 : ℝ) := by
    rw [show (599839320129 / 250000000000 : ℝ) =
      1 + 1 + 99839320129 / 250000000000 by norm_num,
      Real.exp_add, Real.exp_add]
    ring
  rw [hdecomp]
  calc
    (11016093846689 / 1000000000000 : ℝ) <
        (543656365691809 / 200000000000000 : ℝ) ^ 2 *
          (14908661809030361 / 10000000000000000 : ℝ) := by norm_num
    _ ≤ (Real.exp 1) ^ 2 * Real.exp (99839320129 / 250000000000 : ℝ) := by
      gcongr
      · exact exp_one_lower_certificate
      · exact exp_upper_residual_lower_certificate

/-- **A width-`10⁻¹²` exact rational enclosure of the scalar root.** -/
lemma yStar_ultra_rational_enclosure :
    (479871456103 / 200000000000 : ℝ) < yStar ∧
      yStar < (599839320129 / 250000000000 : ℝ) := by
  constructor
  · apply SafeAgents.Rough.RootArithmetic.lt_yStar_of_exp_upper
      (E := (110160938466803 / 10000000000000 : ℝ)) (by norm_num)
      exp_lower_endpoint_upper_certificate
    norm_num
  · apply SafeAgents.Rough.RootArithmetic.yStar_lt_of_exp_lower
      (E := (11016093846689 / 1000000000000 : ℝ)) (by norm_num)
      exp_upper_endpoint_lower_certificate
    norm_num

/-- The exact scalar cap has a width-`5·10⁻¹³` rational enclosure. -/
lemma yStar_half_ultra_rational_enclosure :
    (479871456103 / 400000000000 : ℝ) < yStar / 2 ∧
      yStar / 2 < (599839320129 / 500000000000 : ℝ) := by
  have h := yStar_ultra_rational_enclosure
  constructor <;> linarith [h.1, h.2]

/-- The exact collapse threshold has a width-`2.5·10⁻¹³` rational enclosure. -/
lemma collapseThreshold_ultra_rational_enclosure :
    (79871456103 / 800000000000 : ℝ) < (yStar - 2) / 4 ∧
      (yStar - 2) / 4 < (99839320129 / 1000000000000 : ℝ) := by
  have h := yStar_ultra_rational_enclosure
  constructor <;> linarith [h.1, h.2]

/-- The exact scalar supremum inherits the ultra-tight cap bracket. -/
lemma sSup_pairValueSet_ultra_bracket :
    (479871456103 / 400000000000 : ℝ) < sSup PairValueSet ∧
      sSup PairValueSet < (599839320129 / 500000000000 : ℝ) := by
  rw [SafeAgents.Rough.ExactCap.sSup_pairValueSet_eq]
  exact yStar_half_ultra_rational_enclosure

/-- The two-coefficient supremum inherits the same ultra-tight bracket. -/
lemma sSup_twoCoeffValueSet_ultra_bracket :
    (479871456103 / 400000000000 : ℝ) < sSup TwoCoeffValueSet ∧
      sSup TwoCoeffValueSet < (599839320129 / 500000000000 : ℝ) := by
  rw [SafeAgents.Rough.ExactCap.sSup_twoCoeffValueSet_eq]
  exact yStar_half_ultra_rational_enclosure

/-- The exact scalar cap is a menu bound at every exponent `s ≥ 1`. -/
lemma menuMeanBound_two_yStar_half (Ar : Type) {s : ℝ} (hs : 1 ≤ s) :
    MenuMeanBound Ar 2 s (yStar / 2) := by
  exact menuMeanBound_mono_factor (min_le_right _ _)
    (SafeAgents.Rough.ExactCollapse.exact_menuMeanBound Ar hs
      SafeAgents.Rough.ExactCap.exactCap)

/-- The new rational upper endpoint is a menu bound at every exponent `s ≥ 1`. -/
lemma menuMeanBound_two_ultra (Ar : Type) {s : ℝ} (hs : 1 ≤ s) :
    MenuMeanBound Ar 2 s (599839320129 / 500000000000 : ℝ) := by
  apply menuMeanBound_mono_factor (c := yStar / 2)
  · linarith [yStar_ultra_rational_enclosure.2]
  · exact menuMeanBound_two_yStar_half Ar hs

/-- Universal two-action form of the new rational cap. -/
lemma universalMenuBound_two_ultra {s : ℝ} (hs : 1 ≤ s) :
    UniversalMenuBound 2 s (599839320129 / 500000000000 : ℝ) := by
  intro Ar
  exact menuMeanBound_two_ultra Ar hs

/-- Canonical `Fin 2` form of the new rational cap. -/
lemma menuMeanBound_fin_two_ultra {s : ℝ} (hs : 1 ≤ s) :
    MenuMeanBound (Fin 2) 2 s (599839320129 / 500000000000 : ℝ) :=
  universalMenuBound_two_ultra hs (Fin 2)

/-- The sharp two-action constant is at most the new rational endpoint. -/
lemma sharpMenuConstant_two_le_ultra {s : ℝ} (hs : 1 ≤ s) :
    sharpMenuConstant 2 s ≤ (599839320129 / 500000000000 : ℝ) :=
  sharpMenuConstant_le_of_bound (by norm_num) (universalMenuBound_two_ultra hs)

/-- In fact the sharp constant is strictly below the new rational endpoint. -/
lemma sharpMenuConstant_two_lt_ultra {s : ℝ} (hs : 1 ≤ s) :
    sharpMenuConstant 2 s < (599839320129 / 500000000000 : ℝ) := by
  apply (SafeAgents.Rough.Cap3.ExponentLimitM10.sharpMenuConstant_two_le_yStar_half_all hs).trans_lt
  linarith [yStar_ultra_rational_enclosure.2]

/-- A rational-pace sandwich for the exact least two-action bounds. -/
lemma leastInf_two_ultra_sandwich {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀)
    (hs : 1 ≤ m.β / m.η) (n : ℕ) :
    (1 + 2 * m.β) ^ n * ε₀ ≤ LeastInfimum.leastLevelBound m 2 ε₀ n ∧
      LeastInfimum.leastLevelBound m 2 ε₀ n ≤
        (meanPace m.β (599839320129 / 500000000000 : ℝ)) ^ n * ε₀ ∧
      (1 + 2 * m.β) ^ n * ε₀ ≤ LeastInfimum.leastPowerBound m 2 ε₀ n ∧
      LeastInfimum.leastPowerBound m 2 ε₀ n ≤
        pacedPower m.β (meanPace m.β (599839320129 / 500000000000 : ℝ)) ε₀ n := by
  have hleast := LeastInfimum.isLeastEvenBoundsAtMost_inf (m := m) (K := 2)
    (ε₀ := ε₀) hζ hξ hη hβ hp₀ hω h0 (by omega)
  have hlower := BudgetGap.evenBoundsAtMost_lower_of_two_le
    hζ hξ hη hβ hp₀ hω h0 (by omega) hleast.1 n
  have hvalid : EvenBoundsAtMost m 2 ε₀
      (fun k => (meanPace m.β (599839320129 / 500000000000 : ℝ)) ^ k * ε₀)
      (pacedPower m.β (meanPace m.β (599839320129 / 500000000000 : ℝ)) ε₀) :=
    evenBoundsAtMost_meanPace hξ hη hβ.le h0 (by norm_num)
      (fun Ar => menuMeanBound_two_ultra Ar hs)
  have hupper := hleast.2 _ _ hvalid n
  exact ⟨hlower.1, hupper.1, hlower.2, hupper.2⟩

/-- The concrete low-`β` example is strictly below the exact collapse threshold. -/
lemma lowBeta_example_below_collapseThreshold :
    (1 / 20 : ℝ) < (yStar - 2) / 4 := by
  linarith [collapseThreshold_ultra_rational_enclosure.1]

/-- **Explicit horizon-two brackets in the previously open low-`β` regime.**
Here `β = 1/20`, `η = 1/1000`, so the high-tilt hypothesis holds while `β` is
below the collapse threshold.  The upper level coefficient is the square of the
new rational cap; the upper power coefficient simplifies to `6099839320129 /
5000000000000`. -/
lemma leastInf_two_lowBeta_horizonTwo_ultra {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀)
    (hβeq : m.β = 1 / 20) (hηeq : m.η = 1 / 1000) :
    (121 / 100 : ℝ) * ε₀ ≤ LeastInfimum.leastLevelBound m 2 ε₀ 2 ∧
      LeastInfimum.leastLevelBound m 2 ε₀ 2 ≤
        (359807209972820944576641 / 250000000000000000000000 : ℝ) * ε₀ ∧
      (121 / 100 : ℝ) * ε₀ ≤ LeastInfimum.leastPowerBound m 2 ε₀ 2 ∧
      LeastInfimum.leastPowerBound m 2 ε₀ 2 ≤
        (6099839320129 / 5000000000000 : ℝ) * ε₀ := by
  have hregime : m.η * (1 + m.β) ≤ m.β := by
    rw [hβeq, hηeq]
    norm_num
  have hs : 1 ≤ m.β / m.η := (m10_one_lt_ratio_of_high hη hβ hregime).le
  have h := leastInf_two_ultra_sandwich hζ hξ hη hβ hp₀ hω h0 hs 2
  rw [hβeq] at h
  norm_num [meanPace, pacedPower] at h ⊢
  exact h

end SafeAgents.Rough.Cap4.RootUltraM10

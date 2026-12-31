import Trial.Power.OwnReference.StockOwnMiddleCubicRootRegimes
import Trial.Power.OwnReference.StockOwnMultiplicityTransitions
import Trial.Power.OwnReference.StockOwnComparativeStatics

/-!
# Comparative statics of the middle-cubic critical points

The critical points of the own-loss cubic depend only on the pure use loss `U`
and the use-tail loss `V`.  On the nonnegative critical-discriminant branch,
increasing `U` moves the lower critical point down and the upper one up, while
increasing `V²` moves them towards each other.  We also record the resulting
critical-interval nesting and a bridge from the algebraic middle regime at
strength `2 * log 2` to the general fold-threshold transition theorem.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicComparativeStatics

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Multiplicity
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicVieta
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicLocalisation
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicRootRegimes
open SafeAgents.StockChain.OwnFixedPoint.ComparativeStatics
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.MultiplicityTransitions

/-! ## Explicit formulas and location -/

/-- The lower critical point as a function of the pure use and use-tail losses. -/
theorem monicCubicLowerCriticalPoint_neg_eq (U V : ℝ) :
    monicCubicLowerCriticalPoint (-U) (V ^ 2) =
      (U - Real.sqrt (U ^ 2 - 3 * V ^ 2)) / 3 := by
  unfold monicCubicLowerCriticalPoint
  ring_nf

/-- The upper critical point as a function of the pure use and use-tail losses. -/
theorem monicCubicUpperCriticalPoint_neg_eq (U V : ℝ) :
    monicCubicUpperCriticalPoint (-U) (V ^ 2) =
      (U + Real.sqrt (U ^ 2 - 3 * V ^ 2)) / 3 := by
  unfold monicCubicUpperCriticalPoint
  ring_nf

/-- The two critical points are always ordered. -/
theorem monicCubicLowerCriticalPoint_neg_le_upper (U V : ℝ) :
    monicCubicLowerCriticalPoint (-U) (V ^ 2) ≤
      monicCubicUpperCriticalPoint (-U) (V ^ 2) := by
  rw [monicCubicLowerCriticalPoint_neg_eq, monicCubicUpperCriticalPoint_neg_eq]
  have h := Real.sqrt_nonneg (U ^ 2 - 3 * V ^ 2)
  linarith

/-- The two critical points are strictly ordered on the positive-discriminant
branch. -/
theorem monicCubicLowerCriticalPoint_neg_lt_upper {U V : ℝ}
    (hdisc : 0 < U ^ 2 - 3 * V ^ 2) :
    monicCubicLowerCriticalPoint (-U) (V ^ 2) <
      monicCubicUpperCriticalPoint (-U) (V ^ 2) := by
  rw [monicCubicLowerCriticalPoint_neg_eq, monicCubicUpperCriticalPoint_neg_eq]
  have h := Real.sqrt_pos.mpr hdisc
  linarith

/-- On the nondegenerate branch the critical points lie strictly on opposite
sides of `U / 3`, inside `(0, 2 * U / 3)`.  No hypothesis on the pure hold loss
is needed. -/
theorem monicCubicCriticalPoints_bounds {U V : ℝ}
    (hU : 0 < U) (hV : V ≠ 0) (hdisc : 0 < U ^ 2 - 3 * V ^ 2) :
    0 < monicCubicLowerCriticalPoint (-U) (V ^ 2) ∧
      monicCubicLowerCriticalPoint (-U) (V ^ 2) < U / 3 ∧
      U / 3 < monicCubicUpperCriticalPoint (-U) (V ^ 2) ∧
      monicCubicUpperCriticalPoint (-U) (V ^ 2) < 2 * U / 3 := by
  rw [monicCubicLowerCriticalPoint_neg_eq, monicCubicUpperCriticalPoint_neg_eq]
  have hspos : 0 < Real.sqrt (U ^ 2 - 3 * V ^ 2) := Real.sqrt_pos.mpr hdisc
  have hVsq : 0 < V ^ 2 := sq_pos_of_ne_zero hV
  have hδU : U ^ 2 - 3 * V ^ 2 < U ^ 2 := by linarith
  have hsU : Real.sqrt (U ^ 2 - 3 * V ^ 2) < U := by
    have h := Real.sqrt_lt_sqrt hdisc.le hδU
    rwa [Real.sqrt_sq hU.le] at h
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Increasing the pure use loss expands the critical interval: the lower
endpoint decreases and the upper endpoint increases.  The discriminant
 hypothesis is needed only at the smaller use loss. -/
theorem monicCubicCriticalPoints_le_of_useLoss_le {U₁ U₂ V : ℝ}
    (hU₁ : 0 < U₁) (hU : U₁ ≤ U₂) (hdisc : 0 ≤ U₁ ^ 2 - 3 * V ^ 2) :
    monicCubicLowerCriticalPoint (-U₂) (V ^ 2) ≤
        monicCubicLowerCriticalPoint (-U₁) (V ^ 2) ∧
      monicCubicUpperCriticalPoint (-U₁) (V ^ 2) ≤
        monicCubicUpperCriticalPoint (-U₂) (V ^ 2) := by
  have hU₂ : 0 < U₂ := hU₁.trans_le hU
  have hsq : U₁ ^ 2 ≤ U₂ ^ 2 := by
    simpa only [pow_two] using mul_self_le_mul_self hU₁.le hU
  have hδ : U₁ ^ 2 - 3 * V ^ 2 ≤ U₂ ^ 2 - 3 * V ^ 2 := by linarith
  have hdisc₂ : 0 ≤ U₂ ^ 2 - 3 * V ^ 2 := hdisc.trans hδ
  have hs : Real.sqrt (U₁ ^ 2 - 3 * V ^ 2) ≤
      Real.sqrt (U₂ ^ 2 - 3 * V ^ 2) := Real.sqrt_le_sqrt hδ
  have hs₁sq : Real.sqrt (U₁ ^ 2 - 3 * V ^ 2) ^ 2 =
      U₁ ^ 2 - 3 * V ^ 2 := Real.sq_sqrt hdisc
  have hs₂sq : Real.sqrt (U₂ ^ 2 - 3 * V ^ 2) ^ 2 =
      U₂ ^ 2 - 3 * V ^ 2 := Real.sq_sqrt hdisc₂
  have hs₁U : Real.sqrt (U₁ ^ 2 - 3 * V ^ 2) ≤ U₁ := by
    have h := Real.sqrt_le_sqrt
      (show U₁ ^ 2 - 3 * V ^ 2 ≤ U₁ ^ 2 by nlinarith [sq_nonneg V])
    rwa [Real.sqrt_sq hU₁.le] at h
  have hs₂U : Real.sqrt (U₂ ^ 2 - 3 * V ^ 2) ≤ U₂ := by
    have h := Real.sqrt_le_sqrt
      (show U₂ ^ 2 - 3 * V ^ 2 ≤ U₂ ^ 2 by nlinarith [sq_nonneg V])
    rwa [Real.sqrt_sq hU₂.le] at h
  have hsum : Real.sqrt (U₁ ^ 2 - 3 * V ^ 2) +
      Real.sqrt (U₂ ^ 2 - 3 * V ^ 2) ≤ U₁ + U₂ := add_le_add hs₁U hs₂U
  have hD : 0 ≤ Real.sqrt (U₂ ^ 2 - 3 * V ^ 2) -
      Real.sqrt (U₁ ^ 2 - 3 * V ^ 2) := sub_nonneg.mpr hs
  have hfactor : (Real.sqrt (U₂ ^ 2 - 3 * V ^ 2) -
        Real.sqrt (U₁ ^ 2 - 3 * V ^ 2)) *
      (Real.sqrt (U₁ ^ 2 - 3 * V ^ 2) +
        Real.sqrt (U₂ ^ 2 - 3 * V ^ 2)) =
      (U₂ - U₁) * (U₁ + U₂) := by
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hsum hD
  have hcancel : (U₂ - U₁) * (U₁ + U₂) ≤
      (Real.sqrt (U₂ ^ 2 - 3 * V ^ 2) -
        Real.sqrt (U₁ ^ 2 - 3 * V ^ 2)) * (U₁ + U₂) := by
    rw [← hfactor]
    exact hmul
  have hT : 0 < U₁ + U₂ := add_pos hU₁ hU₂
  have hdiff : U₂ - U₁ ≤ Real.sqrt (U₂ ^ 2 - 3 * V ^ 2) -
      Real.sqrt (U₁ ^ 2 - 3 * V ^ 2) :=
    le_of_mul_le_mul_right hcancel hT
  rw [monicCubicLowerCriticalPoint_neg_eq, monicCubicLowerCriticalPoint_neg_eq,
    monicCubicUpperCriticalPoint_neg_eq, monicCubicUpperCriticalPoint_neg_eq]
  constructor <;> linarith

/-- Strict expansion of the critical interval when the pure use loss strictly
increases.  Strict movement of the lower endpoint requires `V ≠ 0`; the upper
endpoint is strict even when `V = 0`. -/
theorem monicCubicCriticalPoints_lt_of_useLoss_lt {U₁ U₂ V : ℝ}
    (hU₁ : 0 < U₁) (hU : U₁ < U₂) (hV : V ≠ 0)
    (hdisc : 0 ≤ U₁ ^ 2 - 3 * V ^ 2) :
    monicCubicLowerCriticalPoint (-U₂) (V ^ 2) <
        monicCubicLowerCriticalPoint (-U₁) (V ^ 2) ∧
      monicCubicUpperCriticalPoint (-U₁) (V ^ 2) <
        monicCubicUpperCriticalPoint (-U₂) (V ^ 2) := by
  have hU₂ : 0 < U₂ := hU₁.trans hU
  have hsq : U₁ ^ 2 < U₂ ^ 2 := by
    simpa only [pow_two] using mul_self_lt_mul_self hU₁.le hU
  have hδ : U₁ ^ 2 - 3 * V ^ 2 < U₂ ^ 2 - 3 * V ^ 2 := by linarith
  have hdisc₂ : 0 ≤ U₂ ^ 2 - 3 * V ^ 2 := hdisc.trans hδ.le
  have hs : Real.sqrt (U₁ ^ 2 - 3 * V ^ 2) <
      Real.sqrt (U₂ ^ 2 - 3 * V ^ 2) := Real.sqrt_lt_sqrt hdisc hδ
  have hs₁sq : Real.sqrt (U₁ ^ 2 - 3 * V ^ 2) ^ 2 =
      U₁ ^ 2 - 3 * V ^ 2 := Real.sq_sqrt hdisc
  have hs₂sq : Real.sqrt (U₂ ^ 2 - 3 * V ^ 2) ^ 2 =
      U₂ ^ 2 - 3 * V ^ 2 := Real.sq_sqrt hdisc₂
  have hVsq : 0 < V ^ 2 := sq_pos_of_ne_zero hV
  have hs₁U : Real.sqrt (U₁ ^ 2 - 3 * V ^ 2) < U₁ := by
    have h := Real.sqrt_lt_sqrt hdisc
      (show U₁ ^ 2 - 3 * V ^ 2 < U₁ ^ 2 by linarith)
    rwa [Real.sqrt_sq hU₁.le] at h
  have hs₂U : Real.sqrt (U₂ ^ 2 - 3 * V ^ 2) < U₂ := by
    have h := Real.sqrt_lt_sqrt hdisc₂
      (show U₂ ^ 2 - 3 * V ^ 2 < U₂ ^ 2 by linarith)
    rwa [Real.sqrt_sq hU₂.le] at h
  have hsum : Real.sqrt (U₁ ^ 2 - 3 * V ^ 2) +
      Real.sqrt (U₂ ^ 2 - 3 * V ^ 2) < U₁ + U₂ := add_lt_add hs₁U hs₂U
  have hD : 0 < Real.sqrt (U₂ ^ 2 - 3 * V ^ 2) -
      Real.sqrt (U₁ ^ 2 - 3 * V ^ 2) := sub_pos.mpr hs
  have hfactor : (Real.sqrt (U₂ ^ 2 - 3 * V ^ 2) -
        Real.sqrt (U₁ ^ 2 - 3 * V ^ 2)) *
      (Real.sqrt (U₁ ^ 2 - 3 * V ^ 2) +
        Real.sqrt (U₂ ^ 2 - 3 * V ^ 2)) =
      (U₂ - U₁) * (U₁ + U₂) := by
    nlinarith
  have hmul := mul_lt_mul_of_pos_left hsum hD
  have hcancel : (U₂ - U₁) * (U₁ + U₂) <
      (Real.sqrt (U₂ ^ 2 - 3 * V ^ 2) -
        Real.sqrt (U₁ ^ 2 - 3 * V ^ 2)) * (U₁ + U₂) := by
    rw [← hfactor]
    exact hmul
  have hT : 0 < U₁ + U₂ := add_pos hU₁ hU₂
  have hdiff : U₂ - U₁ < Real.sqrt (U₂ ^ 2 - 3 * V ^ 2) -
      Real.sqrt (U₁ ^ 2 - 3 * V ^ 2) :=
    lt_of_mul_lt_mul_right hcancel hT.le
  rw [monicCubicLowerCriticalPoint_neg_eq, monicCubicLowerCriticalPoint_neg_eq,
    monicCubicUpperCriticalPoint_neg_eq, monicCubicUpperCriticalPoint_neg_eq]
  constructor <;> linarith

/-- The critical interval at the smaller pure use loss is contained in the one
at the larger pure use loss. -/
theorem monicCubicCriticalInterval_subset_of_useLoss_le {U₁ U₂ V : ℝ}
    (hU₁ : 0 < U₁) (hU : U₁ ≤ U₂) (hdisc : 0 ≤ U₁ ^ 2 - 3 * V ^ 2) :
    Set.Icc (monicCubicLowerCriticalPoint (-U₁) (V ^ 2))
        (monicCubicUpperCriticalPoint (-U₁) (V ^ 2)) ⊆
      Set.Icc (monicCubicLowerCriticalPoint (-U₂) (V ^ 2))
        (monicCubicUpperCriticalPoint (-U₂) (V ^ 2)) := by
  intro t ht
  obtain ⟨hlower, hupper⟩ :=
    monicCubicCriticalPoints_le_of_useLoss_le hU₁ hU hdisc
  exact ⟨hlower.trans ht.1, ht.2.trans hupper⟩

/-- A positive critical discriminant propagates to every larger positive pure
use loss with the same use-tail loss. -/
theorem criticalDiscriminant_pos_of_useLoss_le {U₁ U₂ V : ℝ}
    (hU₁ : 0 < U₁) (hU : U₁ ≤ U₂) (hdisc : 0 < U₁ ^ 2 - 3 * V ^ 2) :
    0 < U₂ ^ 2 - 3 * V ^ 2 := by
  have hsq : U₁ ^ 2 ≤ U₂ ^ 2 := by
    simpa only [pow_two] using mul_self_le_mul_self hU₁.le hU
  linarith

/-! ## Variation of the use-tail loss -/

/-- Increasing `V²` contracts the critical interval on the nonnegative-
discriminant branch. -/
theorem monicCubicCriticalPoints_le_of_useTail_sq_le {U V₁ V₂ : ℝ}
    (hV : V₁ ^ 2 ≤ V₂ ^ 2) (hdisc : 0 ≤ U ^ 2 - 3 * V₂ ^ 2) :
    monicCubicLowerCriticalPoint (-U) (V₁ ^ 2) ≤
        monicCubicLowerCriticalPoint (-U) (V₂ ^ 2) ∧
      monicCubicUpperCriticalPoint (-U) (V₂ ^ 2) ≤
        monicCubicUpperCriticalPoint (-U) (V₁ ^ 2) := by
  have hδ : U ^ 2 - 3 * V₂ ^ 2 ≤ U ^ 2 - 3 * V₁ ^ 2 := by linarith
  have hs : Real.sqrt (U ^ 2 - 3 * V₂ ^ 2) ≤
      Real.sqrt (U ^ 2 - 3 * V₁ ^ 2) := Real.sqrt_le_sqrt hδ
  rw [monicCubicLowerCriticalPoint_neg_eq, monicCubicLowerCriticalPoint_neg_eq,
    monicCubicUpperCriticalPoint_neg_eq, monicCubicUpperCriticalPoint_neg_eq]
  constructor <;> linarith

/-- Strict contraction of the critical interval when `V²` strictly increases. -/
theorem monicCubicCriticalPoints_lt_of_useTail_sq_lt {U V₁ V₂ : ℝ}
    (hV : V₁ ^ 2 < V₂ ^ 2) (hdisc : 0 ≤ U ^ 2 - 3 * V₂ ^ 2) :
    monicCubicLowerCriticalPoint (-U) (V₁ ^ 2) <
        monicCubicLowerCriticalPoint (-U) (V₂ ^ 2) ∧
      monicCubicUpperCriticalPoint (-U) (V₂ ^ 2) <
        monicCubicUpperCriticalPoint (-U) (V₁ ^ 2) := by
  have hδ : U ^ 2 - 3 * V₂ ^ 2 < U ^ 2 - 3 * V₁ ^ 2 := by linarith
  have hs : Real.sqrt (U ^ 2 - 3 * V₂ ^ 2) <
      Real.sqrt (U ^ 2 - 3 * V₁ ^ 2) := Real.sqrt_lt_sqrt hdisc hδ
  rw [monicCubicLowerCriticalPoint_neg_eq, monicCubicLowerCriticalPoint_neg_eq,
    monicCubicUpperCriticalPoint_neg_eq, monicCubicUpperCriticalPoint_neg_eq]
  constructor <;> linarith

/-- The critical interval at the larger squared use-tail loss is contained in
the one at the smaller squared use-tail loss. -/
theorem monicCubicCriticalInterval_subset_of_useTail_sq_le {U V₁ V₂ : ℝ}
    (hV : V₁ ^ 2 ≤ V₂ ^ 2) (hdisc : 0 ≤ U ^ 2 - 3 * V₂ ^ 2) :
    Set.Icc (monicCubicLowerCriticalPoint (-U) (V₂ ^ 2))
        (monicCubicUpperCriticalPoint (-U) (V₂ ^ 2)) ⊆
      Set.Icc (monicCubicLowerCriticalPoint (-U) (V₁ ^ 2))
        (monicCubicUpperCriticalPoint (-U) (V₁ ^ 2)) := by
  intro t ht
  obtain ⟨hlower, hupper⟩ :=
    monicCubicCriticalPoints_le_of_useTail_sq_le hV hdisc
  exact ⟨hlower.trans ht.1, ht.2.trans hupper⟩

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicComparativeStatics

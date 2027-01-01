import Trial.Rules.RoughCapThreeUpper

/-!
# Improved three-action coefficient cap at exponent three

The negative-coefficient argument of `RoughCapThreeUpper` bounds every
three-action menu coefficient sum by `371 / 243` at exponent three.  The
segment-derivative integration then turns it into a genuine menu-mean bound
and a universal sharp-constant upper bound.
-/

namespace SafeAgents.Rough.Cap3.UpperThree

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.MenuNormalize
open SafeAgents.Rough.Cap3.M9MinScale
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.UpperM7

lemma menuMeanBound_fin_three_three :
    MenuMeanBound (Fin 3) 3 3 (371 / 243) := by
  classical
  intro t ht hcard b q q' hq hq' hup
  have hinput : ∀ a ∈ t, |Real.log (q' a) - Real.log (q a)| ≤ Real.log 2 * b :=
    fun a ha => abs_log_sub_le_of_upto (hq a ha) (hq' a ha) (hup a ha)
  let x : Fin 3 → ℝ := fun a => Real.log (q a)
  let u : Fin 3 → ℝ := fun a => Real.log (q' a) - Real.log (q a)
  have hu : ∀ a ∈ t, |u a| ≤ Real.log 2 * b := by
    intro a ha
    exact hinput a ha
  have hcoeff (r : Fin 3 → ℝ) (hr : ∀ a ∈ t, 0 < r a) :
      (∑ a ∈ t, |menuCoeff t 3 r a|) ≤ 371 / 243 :=
    sum_abs_menuCoeff_three_le ht hcard hr
  have hM0 : 0 ≤ Real.log 2 * b := by
    obtain ⟨a, ha⟩ := ht
    exact (abs_nonneg (u a)).trans (hu a ha)
  have hpath (l : ℝ) :
      |menuPathDeriv t 3 x u l| ≤ (371 / 243) * (Real.log 2 * b) := by
    have hc := hcoeff (fun a => Real.exp (x a + l * u a))
      (fun a _ => Real.exp_pos _)
    unfold menuPathDeriv
    calc
      |∑ a ∈ t, u a * menuCoeff t 3 (fun b => Real.exp (x b + l * u b)) a| ≤
          ∑ a ∈ t, |u a * menuCoeff t 3 (fun b => Real.exp (x b + l * u b)) a| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a ∈ t, |u a| * |menuCoeff t 3 (fun b => Real.exp (x b + l * u b)) a| := by
        apply sum_congr rfl
        intro a ha
        rw [abs_mul]
      _ ≤ ∑ a ∈ t, (Real.log 2 * b) *
          |menuCoeff t 3 (fun b => Real.exp (x b + l * u b)) a| := by
        apply sum_le_sum
        intro a ha
        exact mul_le_mul_of_nonneg_right (hu a ha) (abs_nonneg _)
      _ = (Real.log 2 * b) *
          ∑ a ∈ t, |menuCoeff t 3 (fun b => Real.exp (x b + l * u b)) a| := by
        rw [Finset.mul_sum]
      _ ≤ (Real.log 2 * b) * (371 / 243) :=
        mul_le_mul_of_nonneg_left hc hM0
      _ = (371 / 243) * (Real.log 2 * b) := by ring
  let f : ℝ → ℝ := menuLogPath t 3 x u
  let f' : ℝ → ℝ := menuPathDeriv t 3 x u
  have hd (l : ℝ) : HasDerivAt f (f' l) l := by
    dsimp [f, f']
    rw [← menuPathDerivRaw_eq]
    exact hasDerivAt_menuLogPath_raw ht 3 x u l
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := f) (f' := f') (C := (371 / 243) * (Real.log 2 * b))
    (fun l _ => (hd l).hasDerivWithinAt)
    (fun l _ => by
      dsimp [f']
      exact hpath l)
  have hlip :
      |menuLogTilted t 3 (fun a => x a + u a) - menuLogTilted t 3 x| ≤
        (371 / 243) * (Real.log 2 * b) := by
    simpa [f, menuLogPath, Real.norm_eq_abs] using h
  have hadd : (fun a => x a + u a) = (fun a => Real.log (q' a)) := by
    funext a
    dsimp [x, u]
    ring
  rw [hadd, menuLogTilted_log ht hq', menuLogTilted_log ht hq] at hlip
  exact upto_of_abs_log_sub_le (tiltedMean_pos_of_positive ht hq)
    (tiltedMean_pos_of_positive ht hq') hlip

/-- The canonical finite bound is universal over action types after reindexing. -/
lemma universalMenuBound_three_three : UniversalMenuBound 3 3 (371 / 243) := by
  intro Ar
  exact menuMeanBound_of_fin menuMeanBound_fin_three_three Ar

/-- Consequently the sharp universal constant at budget three and exponent two
is at most `371 / 243`, rather than the old cardinality value `11/3`. -/
lemma sharpMenuConstant_three_three_le : sharpMenuConstant 3 3 ≤ 371 / 243 :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_three

end SafeAgents.Rough.Cap3.UpperThree

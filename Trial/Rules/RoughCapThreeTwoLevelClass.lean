import Trial.Rules.RoughCapThreeTwoLevelExact
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Classification of the exponent-three two-level coefficient sum

On the sign regime `r ≥ 2`, the absolute coefficient sum on `(1, r, r)` is a
rational function.  Its derivative has a unique positive zero after the shift
`r = x + 2`: dividing the shifted critical polynomial by `x` gives a strictly
increasing function.  This file formalizes that argument and certifies tight
rational bounds for the maximizing point and value.
-/

namespace SafeAgents.Rough.Cap3.TwoLevelClassM8

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget

/-- The numerator of the exponent-three two-level absolute coefficient sum. -/
noncomputable def twoLevelThreeNum (r : ℝ) : ℝ :=
  r ^ 5 + 10 * r ^ 3 - 10 * r ^ 2 - 4

/-- The denominator of the exponent-three two-level absolute coefficient sum. -/
noncomputable def twoLevelThreeDen (r : ℝ) : ℝ := (r ^ 2 + 2) * (r ^ 3 + 2)

/-- The exponent-three absolute coefficient sum on `(1, r, r)` for `r ≥ 2`. -/
noncomputable def twoLevelThreeF (r : ℝ) : ℝ :=
  twoLevelThreeNum r / twoLevelThreeDen r

/-- The polynomial controlling the sign of the derivative of `twoLevelThreeF`. -/
noncomputable def twoLevelThreeCritical (r : ℝ) : ℝ :=
  4 * r ^ 6 - 9 * r ^ 5 - 20 * r ^ 3 - 36 * r + 16

/-- After `r = x + 2`, division by `x` makes the critical polynomial strictly
monotone on `x > 0`. -/
noncomputable def twoLevelThreeCriticalRatio (x : ℝ) : ℝ :=
  4 * x ^ 5 + 39 * x ^ 4 + 150 * x ^ 3 + 260 * x ^ 2 + 120 * x - 228 - 248 / x

/-- A rational lower endpoint for the unique maximizer. -/
noncomputable def maximizerLower : ℝ := 733481 / 250000

/-- A rational upper endpoint for the unique maximizer. -/
noncomputable def maximizerUpper : ℝ := 117357 / 40000

/-- The exact coefficient sum at `maximizerUpper`, also a lower bound for the
true two-level maximum. -/
noncomputable def twoLevelThreeWitnessValue : ℝ :=
  38898009999856375455978557 / 29605737716230225055978557

/-- A rigorous rational upper bound for the true two-level maximum. -/
noncomputable def twoLevelThreeMaxUpperBound : ℝ :=
  379863378904847416562290595703125 / 289118098521056319511626026394624

lemma twoLevelThreeDen_pos {r : ℝ} (hr : 0 < r) : 0 < twoLevelThreeDen r := by
  unfold twoLevelThreeDen
  positivity

lemma hasDerivAt_twoLevelThreeNum (r : ℝ) :
    HasDerivAt twoLevelThreeNum (5 * r ^ 4 + 30 * r ^ 2 - 20 * r) r := by
  unfold twoLevelThreeNum
  convert (((hasDerivAt_pow 5 r).add ((hasDerivAt_pow 3 r).const_mul 10)).sub
    ((hasDerivAt_pow 2 r).const_mul 10) |>.sub_const 4) using 1 <;> norm_num <;> ring

lemma hasDerivAt_twoLevelThreeDen (r : ℝ) :
    HasDerivAt twoLevelThreeDen (5 * r ^ 4 + 6 * r ^ 2 + 4 * r) r := by
  unfold twoLevelThreeDen
  convert ((hasDerivAt_pow 2 r).add_const 2).mul
    ((hasDerivAt_pow 3 r).add_const 2) using 1 <;> norm_num <;> ring

/-- The exact derivative formula on the positive half-line. -/
lemma hasDerivAt_twoLevelThreeF {r : ℝ} (hr : 0 < r) :
    HasDerivAt twoLevelThreeF
      (-4 * r * twoLevelThreeCritical r / (twoLevelThreeDen r) ^ 2) r := by
  have hD := (twoLevelThreeDen_pos hr).ne'
  unfold twoLevelThreeF
  convert (hasDerivAt_twoLevelThreeNum r).div (hasDerivAt_twoLevelThreeDen r) hD using 1
  unfold twoLevelThreeCritical twoLevelThreeNum twoLevelThreeDen
  field_simp [hD]
  ring

lemma twoLevelThreeNum_mono {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    twoLevelThreeNum a ≤ twoLevelThreeNum b := by
  have ha0 : 0 ≤ a := by linarith
  have h2 : a ^ 2 ≤ b ^ 2 := by gcongr
  have h3 : a ^ 3 ≤ b ^ 3 := by gcongr
  have h5 : a ^ 5 ≤ b ^ 5 := by gcongr
  unfold twoLevelThreeNum
  nlinarith [sq_nonneg (b - a), sq_nonneg (a + b)]

lemma twoLevelThreeDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    twoLevelThreeDen a ≤ twoLevelThreeDen b := by
  unfold twoLevelThreeDen
  gcongr

/-- The shifted and divided critical polynomial is strictly increasing. -/
lemma strictMonoOn_twoLevelThreeCriticalRatio :
    StrictMonoOn twoLevelThreeCriticalRatio (Ioi 0) := by
  intro a ha b hb hab
  have h2 : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have h3 : a ^ 3 < b ^ 3 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have h4 : a ^ 4 < b ^ 4 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have h5 : a ^ 5 < b ^ 5 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have hinv : 248 / b < 248 / a :=
    (div_lt_div_iff_of_pos_left (by norm_num) hb ha).2 hab
  unfold twoLevelThreeCriticalRatio
  linarith

lemma twoLevelThreeCritical_add_two_eq_mul {x : ℝ} (hx : x ≠ 0) :
    twoLevelThreeCritical (x + 2) = x * twoLevelThreeCriticalRatio x := by
  unfold twoLevelThreeCritical twoLevelThreeCriticalRatio
  field_simp [hx]
  ring

lemma twoLevelThreeCritical_ratio_eq_zero_of_root {r : ℝ} (hr : 2 < r)
    (hroot : twoLevelThreeCritical r = 0) :
    twoLevelThreeCriticalRatio (r - 2) = 0 := by
  have hne : r - 2 ≠ 0 := by linarith
  have hmul : (r - 2) * twoLevelThreeCriticalRatio (r - 2) = 0 := by
    calc
      (r - 2) * twoLevelThreeCriticalRatio (r - 2) =
          twoLevelThreeCritical (r - 2 + 2) :=
        (twoLevelThreeCritical_add_two_eq_mul hne).symm
      _ = twoLevelThreeCritical r := by rw [show r - 2 + 2 = r by ring]
      _ = 0 := hroot
  exact (mul_eq_zero.mp hmul).resolve_left hne

lemma twoLevelThreeCritical_neg_of_lt_root {r r₀ : ℝ} (hr : 2 < r)
    (hr₀ : 2 < r₀) (h : r < r₀) (hroot : twoLevelThreeCritical r₀ = 0) :
    twoLevelThreeCritical r < 0 := by
  have hratio := twoLevelThreeCritical_ratio_eq_zero_of_root hr₀ hroot
  have hlt : twoLevelThreeCriticalRatio (r - 2) <
      twoLevelThreeCriticalRatio (r₀ - 2) :=
    strictMonoOn_twoLevelThreeCriticalRatio
      (show r - 2 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (show r₀ - 2 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (by linarith)
  rw [hratio] at hlt
  have hfactor : twoLevelThreeCritical r =
      (r - 2) * twoLevelThreeCriticalRatio (r - 2) := by
    calc
      twoLevelThreeCritical r = twoLevelThreeCritical (r - 2 + 2) := by
        rw [show r - 2 + 2 = r by ring]
      _ = (r - 2) * twoLevelThreeCriticalRatio (r - 2) :=
        twoLevelThreeCritical_add_two_eq_mul (by linarith)
  rw [hfactor]
  exact mul_neg_of_pos_of_neg (by linarith) hlt

lemma twoLevelThreeCritical_pos_of_root_lt {r r₀ : ℝ} (hr : 2 < r)
    (hr₀ : 2 < r₀) (h : r₀ < r) (hroot : twoLevelThreeCritical r₀ = 0) :
    0 < twoLevelThreeCritical r := by
  have hratio := twoLevelThreeCritical_ratio_eq_zero_of_root hr₀ hroot
  have hlt : twoLevelThreeCriticalRatio (r₀ - 2) <
      twoLevelThreeCriticalRatio (r - 2) :=
    strictMonoOn_twoLevelThreeCriticalRatio
      (show r₀ - 2 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (show r - 2 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (by linarith)
  rw [hratio] at hlt
  have hfactor : twoLevelThreeCritical r =
      (r - 2) * twoLevelThreeCriticalRatio (r - 2) := by
    calc
      twoLevelThreeCritical r = twoLevelThreeCritical (r - 2 + 2) := by
        rw [show r - 2 + 2 = r by ring]
      _ = (r - 2) * twoLevelThreeCriticalRatio (r - 2) :=
        twoLevelThreeCritical_add_two_eq_mul (by linarith)
  rw [hfactor]
  exact mul_pos (by linarith) hlt

/-- The critical polynomial has a root in an interval of width `10⁻⁶`. -/
lemma exists_twoLevelThreeCritical_root :
    ∃ r ∈ Ioo maximizerLower maximizerUpper, twoLevelThreeCritical r = 0 := by
  have hcont : ContinuousOn twoLevelThreeCritical (Icc maximizerLower maximizerUpper) := by
    unfold twoLevelThreeCritical
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (twoLevelThreeCritical maximizerLower)
      (twoLevelThreeCritical maximizerUpper) := by
    constructor <;>
      norm_num [twoLevelThreeCritical, maximizerLower, maximizerUpper]
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLower, maximizerUpper] : maximizerLower ≤ maximizerUpper)
    hcont hzero
  have hlowne : twoLevelThreeCritical maximizerLower ≠ 0 := by
    norm_num [twoLevelThreeCritical, maximizerLower]
  have hupne : twoLevelThreeCritical maximizerUpper ≠ 0 := by
    norm_num [twoLevelThreeCritical, maximizerUpper]
  have hrlow : r ≠ maximizerLower := by
    intro h
    subst r
    exact hlowne hreq
  have hrhigh : r ≠ maximizerUpper := by
    intro h
    subst r
    exact hupne hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma continuousOn_twoLevelThreeF_Ici :
    ContinuousOn twoLevelThreeF (Set.Ici 2) := by
  intro r hr
  change 2 ≤ r at hr
  exact (hasDerivAt_twoLevelThreeF (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_twoLevelThreeF_pos_of_lt_root {r r₀ : ℝ} (hr : 2 < r)
    (hr₀ : 2 < r₀) (h : r < r₀) (hroot : twoLevelThreeCritical r₀ = 0) :
    0 < deriv twoLevelThreeF r := by
  rw [(hasDerivAt_twoLevelThreeF (by linarith : 0 < r)).deriv]
  have hcrit := twoLevelThreeCritical_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r * twoLevelThreeCritical r := by
    have hpos : 0 < (4 * r) * (-twoLevelThreeCritical r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum (sq_pos_of_pos (twoLevelThreeDen_pos (by linarith)))

lemma deriv_twoLevelThreeF_neg_of_root_lt {r r₀ : ℝ} (hr : 2 < r)
    (hr₀ : 2 < r₀) (h : r₀ < r) (hroot : twoLevelThreeCritical r₀ = 0) :
    deriv twoLevelThreeF r < 0 := by
  rw [(hasDerivAt_twoLevelThreeF (by linarith : 0 < r)).deriv]
  have hcrit := twoLevelThreeCritical_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r * twoLevelThreeCritical r < 0 := by
    have hpos : 0 < (4 * r) * twoLevelThreeCritical r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (twoLevelThreeDen_pos (by linarith)))

/-- The exponent-three two-level sum has a unique global maximizer on `r ≥ 2`.
The maximizer lies in an interval of width `10⁻⁶`, and every other admissible
point has strictly smaller value. -/
theorem exists_twoLevelThree_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLower maximizerUpper,
      twoLevelThreeCritical r₀ = 0 ∧
      IsMaxOn twoLevelThreeF (Set.Ici 2) r₀ ∧
      ∀ r ∈ Set.Ici 2, r ≠ r₀ → twoLevelThreeF r < twoLevelThreeF r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_twoLevelThreeCritical_root
  have hr₀2 : 2 < r₀ := by
    have hlow : 2 < maximizerLower := by norm_num [maximizerLower]
    exact hlow.trans hr₀.1
  have hleft : StrictMonoOn twoLevelThreeF (Icc 2 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 2 r₀)
    · exact continuousOn_twoLevelThreeF_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_twoLevelThreeF_pos_of_lt_root hr.1 hr₀2 hr.2 hroot
  have hright : StrictAntiOn twoLevelThreeF (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_twoLevelThreeF_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 2 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_twoLevelThreeF_neg_of_root_lt (by linarith) hr₀2 hr hroot
  have hroot_left : r₀ ∈ Icc 2 r₀ := ⟨hr₀2.le, le_rfl⟩
  have hroot_right : r₀ ∈ Set.Ici r₀ := Set.mem_Ici.mpr le_rfl
  refine ⟨r₀, hr₀, hroot, ?_, ?_⟩
  · rw [isMaxOn_iff]
    intro r hr
    by_cases h : r ≤ r₀
    · exact hleft.monotoneOn ⟨hr, h⟩ hroot_left h
    · have hle : r₀ ≤ r := (not_le.mp h).le
      exact hright.antitoneOn hroot_right hle hle
  · intro r hr hne
    by_cases h : r < r₀
    · exact hleft ⟨hr, h.le⟩ hroot_left h
    · have hle : r₀ ≤ r := not_lt.mp h
      have hlt : r₀ < r := lt_of_le_of_ne hle (Ne.symm hne)
      exact hright hroot_right hlt.le hlt

lemma twoLevelThreeF_maximizerUpper :
    twoLevelThreeF maximizerUpper = twoLevelThreeWitnessValue := by
  norm_num [twoLevelThreeF, twoLevelThreeNum, twoLevelThreeDen,
    maximizerUpper, twoLevelThreeWitnessValue]

lemma twoLevelThreeF_eq_sum_abs {r : ℝ} (hr : 2 ≤ r) :
    twoLevelThreeF r =
      ∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 3
        (SafeAgents.Rough.Cap3.TwoLevelOptM9.twoLevelQ r) a| := by
  rw [SafeAgents.Rough.Cap3.TwoLevelOptM9.sum_abs_menuCoeff_twoLevel_three_of_two_le hr]
  rfl

/-- An exact rational evaluation of the actual three-action coefficient sum. -/
lemma sum_abs_menuCoeff_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 3
      (SafeAgents.Rough.Cap3.TwoLevelOptM9.twoLevelQ maximizerUpper) a|) =
        twoLevelThreeWitnessValue := by
  rw [← twoLevelThreeF_eq_sum_abs (by norm_num [maximizerUpper]),
    twoLevelThreeF_maximizerUpper]

/-- The new rational endpoint witness strictly improves the `311 / 106` witness. -/
lemma witness311_lt_twoLevelThreeWitnessValue :
    (5083713169247 / 3869274513759 : ℝ) < twoLevelThreeWitnessValue := by
  norm_num [twoLevelThreeWitnessValue]

/-- The new exact coefficient-sum witness gives a sharp-constant lower bound. -/
theorem twoLevelThreeWitnessValue_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    twoLevelThreeWitnessValue ≤ sharpMenuConstant K 3 := by
  have h := SafeAgents.Rough.Cap3.TwoLevelOptM9.twoLevel_three_le_sharpMenuConstant
    hK (r := maximizerUpper) (by norm_num [maximizerUpper])
  change twoLevelThreeF maximizerUpper ≤ sharpMenuConstant K 3 at h
  rwa [twoLevelThreeF_maximizerUpper] at h

/-- The improved rational lower bound is strict at every budget `K ≥ 3`. -/
theorem witness311_lt_sharpMenuConstant_of_twoLevelClass {K : ℕ} (hK : 3 ≤ K) :
    (5083713169247 / 3869274513759 : ℝ) < sharpMenuConstant K 3 :=
  witness311_lt_twoLevelThreeWitnessValue.trans_le
    (twoLevelThreeWitnessValue_le_sharpMenuConstant hK)

/-- Rational bounds for the value at the unique two-level maximizer. -/
theorem exists_twoLevelThree_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLower maximizerUpper,
      IsMaxOn twoLevelThreeF (Set.Ici 2) r₀ ∧
      twoLevelThreeWitnessValue < twoLevelThreeF r₀ ∧
      twoLevelThreeF r₀ ≤ twoLevelThreeMaxUpperBound := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelThree_unique_maximizer
  have hr₀2 : 2 < r₀ := by
    have hlow : 2 < maximizerLower := by norm_num [maximizerLower]
    exact hlow.trans hr₀.1
  refine ⟨r₀, hr₀, hmax, ?_, ?_⟩
  · have h := hunique maximizerUpper
      (by change 2 ≤ maximizerUpper; norm_num [maximizerUpper]) (ne_of_gt hr₀.2)
    rwa [twoLevelThreeF_maximizerUpper] at h
  · have hN : twoLevelThreeNum r₀ ≤ twoLevelThreeNum maximizerUpper :=
      twoLevelThreeNum_mono hr₀2.le hr₀.2.le
    have hD : twoLevelThreeDen maximizerLower ≤ twoLevelThreeDen r₀ :=
      twoLevelThreeDen_mono (by norm_num [maximizerLower]) hr₀.1.le
    have hDr : 0 < twoLevelThreeDen r₀ := twoLevelThreeDen_pos (by linarith)
    have hDl : 0 < twoLevelThreeDen maximizerLower :=
      twoLevelThreeDen_pos (by norm_num [maximizerLower])
    have hNu : 0 ≤ twoLevelThreeNum maximizerUpper := by
      norm_num [twoLevelThreeNum, maximizerUpper]
    calc
      twoLevelThreeF r₀ = twoLevelThreeNum r₀ / twoLevelThreeDen r₀ := rfl
      _ ≤ twoLevelThreeNum maximizerUpper / twoLevelThreeDen maximizerLower :=
        (div_le_div_iff₀ hDr hDl).2 (mul_le_mul hN hD hDl.le hNu)
      _ = twoLevelThreeMaxUpperBound := by
        norm_num [twoLevelThreeNum, twoLevelThreeDen, maximizerLower, maximizerUpper,
          twoLevelThreeMaxUpperBound]

end SafeAgents.Rough.Cap3.TwoLevelClassM8

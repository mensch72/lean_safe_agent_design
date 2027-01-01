import Trial.Rules.RoughCapFourFiveSixTwoOptimized
import Trial.Rules.RoughCapFourFiveTwoBelow17939

/-!
# A near-optimal symmetric six-entry exponent-two witness

For the menu `(1, r, r, r, r, r)`, the exponent-two absolute coefficient sum
in the one-positive/ five-negative sign regime is the rational function
`symValueSixTwo r`.  Its derivative has numerator
`-10 * (r^4 - 4*r^3 - 30*r^2 - 100*r + 25)`.  The rational ratio `4246 / 487`
is a continued-fraction approximation to the relevant root and strictly
improves the previous ratio `218 / 25` witness.
-/

namespace SafeAgents.Rough.Cap4.SixTwoWitness.M7

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget

/-- The symmetric six-entry menu `(1, r, r, r, r, r)`. -/
noncomputable def sixQOfTwo (r : ℝ) : Fin 6 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma sixQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < sixQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [sixQOfTwo, hr]

/-- Common denominator of the exponent-two symmetric coefficients. -/
noncomputable def symDenSixTwo (r : ℝ) : ℝ := (r ^ 2 + 5) * (r + 5)

/-- Distinguished exponent-two coefficient on `(1, r, r, r, r, r)`. -/
noncomputable def symZeroSixTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 10 * r ^ 2 - 5 * r) / symDenSixTwo r

/-- Common value of the other five exponent-two coefficients. -/
noncomputable def symOtherSixTwo (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 5) / symDenSixTwo r

/-- Absolute coefficient sum in the one-positive/five-negative sign regime. -/
noncomputable def symValueSixTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 15 * r ^ 2 - 15 * r - 25) / symDenSixTwo r

lemma symDenSixTwo_pos {r : ℝ} (hr : 0 < r) : 0 < symDenSixTwo r := by
  unfold symDenSixTwo
  positivity

/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_sixQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 6) :
    menuCoeff (Finset.univ : Finset (Fin 6)) 2 (sixQOfTwo r) a =
      if a = 0 then symZeroSixTwo r else symOtherSixTwo r := by
  fin_cases a <;>
    norm_num [sixQOfTwo, symZeroSixTwo, symOtherSixTwo, symDenSixTwo,
      menuCoeff, menuDenWeight, menuNumWeight, Fin.sum_univ_six,
      Real.rpow_neg, Real.rpow_neg_one, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- On `r ≥ 4`, the distinguished coefficient is nonnegative and all five
other coefficients are nonpositive; their absolute sum is `symValueSixTwo`. -/
lemma coeffSum_sixQOfTwo_of_four_le {r : ℝ} (hr : 4 ≤ r) :
    (∑ a : Fin 6, |menuCoeff (Finset.univ : Finset (Fin 6)) 2
      (sixQOfTwo r) a|) = symValueSixTwo r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenSixTwo_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 10 * r ^ 2 - 5 * r := by
    rw [show r ^ 3 + 10 * r ^ 2 - 5 * r = r * (r ^ 2 + 10 * r - 5) by ring]
    exact mul_nonneg hr0.le (by nlinarith)
  have hotherNum : -r ^ 2 + 2 * r + 5 ≤ 0 := by
    nlinarith [mul_nonneg (show 0 ≤ r - 4 by linarith) (show 0 ≤ r by linarith)]
  have hzero : 0 ≤ symZeroSixTwo r :=
    div_nonneg hzeroNum hD.le
  have hother : symOtherSixTwo r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0 : menuCoeff (Finset.univ : Finset (Fin 6)) 2 (sixQOfTwo r) 0 =
      symZeroSixTwo r := by
    simpa using menuCoeff_sixQOfTwo_apply hr0 0
  have h1 : menuCoeff (Finset.univ : Finset (Fin 6)) 2 (sixQOfTwo r) 1 =
      symOtherSixTwo r := by
    simpa using menuCoeff_sixQOfTwo_apply hr0 1
  have h2 : menuCoeff (Finset.univ : Finset (Fin 6)) 2 (sixQOfTwo r) 2 =
      symOtherSixTwo r := by
    simpa using menuCoeff_sixQOfTwo_apply hr0 2
  have h3 : menuCoeff (Finset.univ : Finset (Fin 6)) 2 (sixQOfTwo r) 3 =
      symOtherSixTwo r := by
    simpa using menuCoeff_sixQOfTwo_apply hr0 3
  have h4 : menuCoeff (Finset.univ : Finset (Fin 6)) 2 (sixQOfTwo r) 4 =
      symOtherSixTwo r := by
    simpa using menuCoeff_sixQOfTwo_apply hr0 4
  have h5 : menuCoeff (Finset.univ : Finset (Fin 6)) 2 (sixQOfTwo r) 5 =
      symOtherSixTwo r := by
    simpa using menuCoeff_sixQOfTwo_apply hr0 5
  rw [Fin.sum_univ_six, h0, h1, h2, h3, h4, h5,
    abs_of_nonneg hzero, abs_of_nonpos hother]
  unfold symValueSixTwo symZeroSixTwo symOtherSixTwo
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime gives a lower bound for the
sharp constant at every budget at least six. -/
theorem sixQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 6 ≤ K)
    {r : ℝ} (hr : 4 ≤ r) :
    symValueSixTwo r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h6 : MenuMeanBound (Fin 6) 6 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 6))) (by exact ⟨0, by simp⟩) (by simp)
    (q := sixQOfTwo r) (fun a _ => sixQOfTwo_pos (by linarith) a) h6
  rwa [coeffSum_sixQOfTwo_of_four_le hr] at hle

/-- The improved rational ratio. -/
noncomputable def witnessR : ℝ := 4246 / 487

/-- Its exact absolute-coefficient-sum value. -/
noncomputable def witnessValue : ℝ := 63418187377 / 42790381947

lemma symValue_witnessR : symValueSixTwo witnessR = witnessValue := by
  norm_num [symValueSixTwo, symDenSixTwo, witnessR, witnessValue]

/-- Exact rational absolute-coefficient-sum certificate at `4246 / 487`. -/
lemma coeffSum_witnessR :
    (∑ a : Fin 6, |menuCoeff (Finset.univ : Finset (Fin 6)) 2
      (sixQOfTwo witnessR) a|) = witnessValue := by
  rw [coeffSum_sixQOfTwo_of_four_le (by norm_num [witnessR])]
  exact symValue_witnessR

/-- The improved value lower-bounds every sharp constant with `K ≥ 6`. -/
theorem witnessValue_le_sharpMenuConstant {K : ℕ} (hK : 6 ≤ K) :
    witnessValue ≤ sharpMenuConstant K 2 := by
  have h := sixQOfTwo_le_sharpMenuConstant hK (r := witnessR)
    (by norm_num [witnessR])
  rwa [symValue_witnessR] at h

/-- Exact comparison with the previous `218 / 25` witness. -/
lemma oldValue_lt_witnessValue :
    (25747357 / 17372607 : ℝ) < witnessValue ∧
      witnessValue - 25747357 / 17372607 =
        1932405920 / 247793496315041943 := by
  norm_num [witnessValue]

/-- The previous witness is strictly below every budget-`K ≥ 6` sharp constant. -/
theorem oldValue_lt_sharpMenuConstant {K : ℕ} (hK : 6 ≤ K) :
    (25747357 / 17372607 : ℝ) < sharpMenuConstant K 2 :=
  oldValue_lt_witnessValue.1.trans_le (witnessValue_le_sharpMenuConstant hK)

lemma fiveCap_lt_witnessValue :
    (17939 / 12500 : ℝ) < witnessValue := by
  norm_num [witnessValue]

/-- Exact rational gap between the five-entry cap and the new witness. -/
lemma separation_gap_certificate :
    witnessValue - 17939 / 12500 = 25110680465267 / 534879774337500 ∧
      (0 : ℝ) < 25110680465267 / 534879774337500 := by
  norm_num [witnessValue]

/-- Unconditional strict separation of five entries from every budget `K ≥ 6`
at exponent two. -/
theorem sharpMenuConstant_five_two_lt_of_six_le {K : ℕ} (hK : 6 ≤ K) :
    sharpMenuConstant 5 2 < sharpMenuConstant K 2 :=
  (SafeAgents.Rough.Cap4.FiveTwoBelow.M10.sharpMenuConstant_five_two_le_17939_12500.trans_lt
    fiveCap_lt_witnessValue).trans_le (witnessValue_le_sharpMenuConstant hK)

/-- The explicit rational witness/cap gap lower-bounds the actual sharp
constant difference at every budget `K ≥ 6`. -/
theorem separation_gap_le_sharpConstant_sub {K : ℕ} (hK : 6 ≤ K) :
    (25110680465267 / 534879774337500 : ℝ) ≤
      sharpMenuConstant K 2 - sharpMenuConstant 5 2 := by
  have h5 := SafeAgents.Rough.Cap4.FiveTwoBelow.M10.sharpMenuConstant_five_two_le_17939_12500
  have h6 := witnessValue_le_sharpMenuConstant hK
  rw [← separation_gap_certificate.1]
  linarith

/-! ## Classification of the symmetric maximum -/

/-- The derivative polynomial of `symValueSixTwo`, up to a positive factor. -/
noncomputable def critSixTwo (r : ℝ) : ℝ :=
  r ^ 4 - 4 * r ^ 3 - 30 * r ^ 2 - 100 * r + 25

/-- After `r = x + 4`, division of `critSixTwo` by `x` gives this strictly
increasing ratio on `x > 0`. -/
noncomputable def critSixTwoRatio (x : ℝ) : ℝ :=
  x ^ 3 + 12 * x ^ 2 + 18 * x - 276 - 855 / x

/-- Reduced value at a critical point. -/
noncomputable def reducedValueSixTwo (r : ℝ) : ℝ :=
  3 * (r ^ 2 + 10 * r - 5) / (3 * r ^ 2 + 10 * r + 5)

/-- A rational lower endpoint for the unique maximizer. -/
noncomputable def maximizerLower : ℝ := 2319457411 / 266032918

/-- A rational upper endpoint for the unique maximizer. -/
noncomputable def maximizerUpper : ℝ := 171280334 / 19645201

/-- Exact value at `maximizerUpper`, and hence a lower bound for the maximum. -/
noncomputable def sharpWitnessValue : ℝ :=
  12488710994736226192642009 / 8426552943143123197273179

/-- Exact reduced value at `maximizerLower`, an upper bound for the maximum. -/
noncomputable def symmetricMaxUpper : ℝ :=
  3732178448798467427 / 2518226204875221707

lemma maximizer_interval_width :
    maximizerUpper - maximizerLower = 1 / 5226270146726518 := by
  norm_num [maximizerUpper, maximizerLower]

lemma hasDerivAt_symValueSixTwo {r : ℝ} (hr : 0 < r) :
    HasDerivAt symValueSixTwo
      (-10 * critSixTwo r / (symDenSixTwo r) ^ 2) r := by
  have hN : HasDerivAt (fun x : ℝ => x ^ 3 + 15 * x ^ 2 - 15 * x - 25)
      (3 * r ^ 2 + 30 * r - 15) r := by
    convert (((hasDerivAt_pow 3 r).add ((hasDerivAt_pow 2 r).const_mul 15)).sub
      ((hasDerivAt_id r).const_mul 15) |>.sub_const 25) using 1 <;> norm_num
    ring
  have hD : HasDerivAt (fun x : ℝ => (x ^ 2 + 5) * (x + 5))
      (3 * r ^ 2 + 10 * r + 5) r := by
    convert ((hasDerivAt_pow 2 r).add_const (5 : ℝ)).mul
      ((hasDerivAt_id r).add_const (5 : ℝ)) using 1
    · ext x
      simp only [Pi.mul_apply]
      simp
    · simp
      ring
  have hDne : (r ^ 2 + 5) * (r + 5) ≠ 0 := by positivity
  unfold symValueSixTwo symDenSixTwo critSixTwo
  convert hN.div hD hDne using 1
  field_simp [hDne]
  ring

lemma strictMonoOn_critSixTwoRatio : StrictMonoOn critSixTwoRatio (Ioi 0) := by
  intro a ha b hb hab
  have h2 : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have h3 : a ^ 3 < b ^ 3 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have hinv : 855 / b < 855 / a :=
    (div_lt_div_iff_of_pos_left (by norm_num) hb ha).2 hab
  unfold critSixTwoRatio
  linarith

lemma critSixTwo_add_four_eq_mul {x : ℝ} (hx : x ≠ 0) :
    critSixTwo (x + 4) = x * critSixTwoRatio x := by
  unfold critSixTwo critSixTwoRatio
  field_simp [hx]
  ring

lemma critSixTwo_ratio_eq_zero_of_root {r : ℝ} (hr : 4 < r)
    (hroot : critSixTwo r = 0) : critSixTwoRatio (r - 4) = 0 := by
  have hne : r - 4 ≠ 0 := by linarith
  have hmul : (r - 4) * critSixTwoRatio (r - 4) = 0 := by
    calc
      (r - 4) * critSixTwoRatio (r - 4) = critSixTwo (r - 4 + 4) :=
        (critSixTwo_add_four_eq_mul hne).symm
      _ = critSixTwo r := by rw [show r - 4 + 4 = r by ring]
      _ = 0 := hroot
  exact (mul_eq_zero.mp hmul).resolve_left hne

lemma critSixTwo_neg_of_lt_root {r r₀ : ℝ} (hr : 4 < r) (hr₀ : 4 < r₀)
    (h : r < r₀) (hroot : critSixTwo r₀ = 0) : critSixTwo r < 0 := by
  have hratio := critSixTwo_ratio_eq_zero_of_root hr₀ hroot
  have hlt : critSixTwoRatio (r - 4) < critSixTwoRatio (r₀ - 4) :=
    strictMonoOn_critSixTwoRatio
      (show r - 4 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (show r₀ - 4 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (by linarith)
  rw [hratio] at hlt
  have hfactor : critSixTwo r = (r - 4) * critSixTwoRatio (r - 4) := by
    calc
      critSixTwo r = critSixTwo (r - 4 + 4) := by rw [show r - 4 + 4 = r by ring]
      _ = (r - 4) * critSixTwoRatio (r - 4) :=
        critSixTwo_add_four_eq_mul (by linarith)
  rw [hfactor]
  exact mul_neg_of_pos_of_neg (by linarith) hlt

lemma critSixTwo_pos_of_root_lt {r r₀ : ℝ} (_hr : 4 < r) (hr₀ : 4 < r₀)
    (h : r₀ < r) (hroot : critSixTwo r₀ = 0) : 0 < critSixTwo r := by
  have hratio := critSixTwo_ratio_eq_zero_of_root hr₀ hroot
  have hlt : critSixTwoRatio (r₀ - 4) < critSixTwoRatio (r - 4) :=
    strictMonoOn_critSixTwoRatio
      (show r₀ - 4 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (show r - 4 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (by linarith)
  rw [hratio] at hlt
  have hfactor : critSixTwo r = (r - 4) * critSixTwoRatio (r - 4) := by
    calc
      critSixTwo r = critSixTwo (r - 4 + 4) := by rw [show r - 4 + 4 = r by ring]
      _ = (r - 4) * critSixTwoRatio (r - 4) :=
        critSixTwo_add_four_eq_mul (by linarith)
  rw [hfactor]
  exact mul_pos (by linarith) hlt

lemma four_lt_of_critSixTwo_eq_zero {r : ℝ} (hr : 4 ≤ r)
    (hroot : critSixTwo r = 0) : 4 < r := by
  by_contra! h
  have heq : r = 4 := le_antisymm h hr
  subst r
  norm_num [critSixTwo] at hroot

/-- `critSixTwo` has at most one root on the closed half-line `r ≥ 4`. -/
lemma critSixTwo_root_unique_on_Ici {r r₀ : ℝ} (hr : 4 ≤ r) (hr₀ : 4 ≤ r₀)
    (hroot : critSixTwo r = 0) (hroot₀ : critSixTwo r₀ = 0) : r = r₀ := by
  have hr4 : 4 < r := four_lt_of_critSixTwo_eq_zero hr hroot
  have hr₀4 : 4 < r₀ := four_lt_of_critSixTwo_eq_zero hr₀ hroot₀
  rcases lt_trichotomy r r₀ with h | h | h
  · have hneg := critSixTwo_neg_of_lt_root hr4 hr₀4 h hroot₀
    linarith
  · exact h
  · have hpos := critSixTwo_pos_of_root_lt hr4 hr₀4 h hroot₀
    linarith

lemma critSixTwo_maximizerLower_neg : critSixTwo maximizerLower < 0 := by
  norm_num [critSixTwo, maximizerLower]

lemma critSixTwo_maximizerUpper_pos : 0 < critSixTwo maximizerUpper := by
  norm_num [critSixTwo, maximizerUpper]

/-- The critical polynomial has a root in the exact rational interval. -/
lemma exists_critSixTwo_root :
    ∃ r ∈ Ioo maximizerLower maximizerUpper, critSixTwo r = 0 := by
  have hcont : ContinuousOn critSixTwo
      (Icc maximizerLower maximizerUpper) := by
    unfold critSixTwo
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critSixTwo maximizerLower)
      (critSixTwo maximizerUpper) := by
    exact ⟨critSixTwo_maximizerLower_neg.le, critSixTwo_maximizerUpper_pos.le⟩
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLower, maximizerUpper] :
      maximizerLower ≤ maximizerUpper) hcont hzero
  have hrlow : r ≠ maximizerLower := by
    intro h
    subst r
    exact (ne_of_lt critSixTwo_maximizerLower_neg) hreq
  have hrhigh : r ≠ maximizerUpper := by
    intro h
    subst r
    exact (ne_of_gt critSixTwo_maximizerUpper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- There is exactly one critical root on `r ≥ 4`. -/
theorem exists_unique_critSixTwo_root_on_Ici :
    ∃! r : ℝ, r ∈ Set.Ici 4 ∧ critSixTwo r = 0 := by
  obtain ⟨r, hr, hroot⟩ := exists_critSixTwo_root
  have hr4 : 4 ≤ r := by
    have hlow : 4 ≤ maximizerLower := by norm_num [maximizerLower]
    exact hlow.trans hr.1.le
  refine ⟨r, ⟨hr4, hroot⟩, ?_⟩
  intro y hy
  exact critSixTwo_root_unique_on_Ici hy.1 hr4 hy.2 hroot

lemma continuousOn_symValueSixTwo_Ici : ContinuousOn symValueSixTwo (Set.Ici 4) := by
  intro r hr
  change 4 ≤ r at hr
  exact (hasDerivAt_symValueSixTwo (r := r) (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_symValueSixTwo_pos_of_lt_root {r r₀ : ℝ} (hr : 4 < r) (hr₀ : 4 < r₀)
    (h : r < r₀) (hroot : critSixTwo r₀ = 0) : 0 < deriv symValueSixTwo r := by
  rw [(hasDerivAt_symValueSixTwo (r := r) (by linarith : 0 < r)).deriv]
  have hcrit := critSixTwo_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -10 * critSixTwo r := by nlinarith
  exact div_pos hnum (sq_pos_of_pos (symDenSixTwo_pos (by linarith)))

lemma deriv_symValueSixTwo_neg_of_root_lt {r r₀ : ℝ} (hr : 4 < r) (hr₀ : 4 < r₀)
    (h : r₀ < r) (hroot : critSixTwo r₀ = 0) : deriv symValueSixTwo r < 0 := by
  rw [(hasDerivAt_symValueSixTwo (r := r) (by linarith : 0 < r)).deriv]
  have hcrit := critSixTwo_pos_of_root_lt hr hr₀ h hroot
  have hnum : -10 * critSixTwo r < 0 := by nlinarith
  exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (symDenSixTwo_pos (by linarith)))

/-- The symmetric sum has a unique global maximizer on `r ≥ 4`; every other
admissible point has strictly smaller value. -/
theorem exists_symValueSixTwo_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLower maximizerUpper,
      critSixTwo r₀ = 0 ∧
      IsMaxOn symValueSixTwo (Set.Ici 4) r₀ ∧
      ∀ r ∈ Set.Ici 4, r ≠ r₀ → symValueSixTwo r < symValueSixTwo r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critSixTwo_root
  have hr₀4 : 4 < r₀ := by
    have hlow : 4 < maximizerLower := by norm_num [maximizerLower]
    exact hlow.trans hr₀.1
  have hleft : StrictMonoOn symValueSixTwo (Icc 4 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 4 r₀)
    · exact continuousOn_symValueSixTwo_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_symValueSixTwo_pos_of_lt_root hr.1 hr₀4 hr.2 hroot
  have hright : StrictAntiOn symValueSixTwo (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_symValueSixTwo_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 4 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_symValueSixTwo_neg_of_root_lt (by linarith) hr₀4 hr hroot
  have hroot_left : r₀ ∈ Icc 4 r₀ := ⟨hr₀4.le, le_rfl⟩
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

/-- At a critical point, the symmetric value reduces to `reducedValueSixTwo`. -/
lemma symValueSixTwo_eq_reduced_of_crit_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critSixTwo r = 0) :
    symValueSixTwo r = reducedValueSixTwo r := by
  have hD : symDenSixTwo r ≠ 0 := (symDenSixTwo_pos hr).ne'
  have hE : 3 * r ^ 2 + 10 * r + 5 ≠ 0 := by positivity
  unfold symValueSixTwo reducedValueSixTwo
  rw [div_eq_div_iff hD hE]
  unfold symDenSixTwo
  unfold critSixTwo at hroot
  linear_combination 10 * hroot

/-- The reduced critical-value function is strictly decreasing on `r ≥ 4`. -/
lemma strictAntiOn_reducedValueSixTwo :
    StrictAntiOn reducedValueSixTwo (Set.Ici 4) := by
  intro a ha b hb hab
  change 4 ≤ a at ha
  change 4 ≤ b at hb
  have haD : 0 < 3 * a ^ 2 + 10 * a + 5 := by positivity
  have hbD : 0 < 3 * b ^ 2 + 10 * b + 5 := by positivity
  have hprod : 0 < a * b - a - b - 5 := by
    have hnon : 0 ≤ (a - 4) * (b - 4) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hfactor : 0 < (b - a) * (a * b - a - b - 5) :=
    mul_pos (sub_pos.mpr hab) hprod
  unfold reducedValueSixTwo
  rw [div_lt_div_iff₀ hbD haD]
  nlinarith [hfactor]

lemma symValueSixTwo_maximizerUpper :
    symValueSixTwo maximizerUpper = sharpWitnessValue := by
  norm_num [symValueSixTwo, symDenSixTwo, maximizerUpper, sharpWitnessValue]

lemma reducedValueSixTwo_maximizerLower :
    reducedValueSixTwo maximizerLower = symmetricMaxUpper := by
  norm_num [reducedValueSixTwo, maximizerLower, symmetricMaxUpper]

/-- The high-precision endpoint value strictly improves the small-ratio witness. -/
lemma witnessValue_lt_sharpWitnessValue :
    witnessValue < sharpWitnessValue ∧
      sharpWitnessValue - witnessValue =
        1227430151652105560 / 40063935437079024033088350923211057 := by
  norm_num [witnessValue, sharpWitnessValue]

/-- The exact rational bracket has width below `10⁻¹⁹`. -/
lemma symmetric_max_bracket_certificates :
    sharpWitnessValue < symmetricMaxUpper ∧
      symmetricMaxUpper - sharpWitnessValue =
        1837610946250834695351070 /
          21219966438191437008797178934211245469696553 := by
  norm_num [sharpWitnessValue, symmetricMaxUpper]

/-- Strict rational bounds for the value at the unique symmetric maximizer. -/
theorem exists_symValueSixTwo_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLower maximizerUpper,
      critSixTwo r₀ = 0 ∧
      IsMaxOn symValueSixTwo (Set.Ici 4) r₀ ∧
      sharpWitnessValue < symValueSixTwo r₀ ∧
      symValueSixTwo r₀ < symmetricMaxUpper := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_symValueSixTwo_unique_maximizer
  have hr₀4 : 4 < r₀ := by
    have hlow : 4 < maximizerLower := by norm_num [maximizerLower]
    exact hlow.trans hr₀.1
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique maximizerUpper
      (by change 4 ≤ maximizerUpper; norm_num [maximizerUpper])
      (ne_of_gt hr₀.2)
    rwa [symValueSixTwo_maximizerUpper] at h
  · calc
      symValueSixTwo r₀ = reducedValueSixTwo r₀ :=
        symValueSixTwo_eq_reduced_of_crit_eq_zero (by linarith) hroot
      _ < reducedValueSixTwo maximizerLower :=
        strictAntiOn_reducedValueSixTwo
          (by change 4 ≤ maximizerLower; norm_num [maximizerLower]) hr₀4.le hr₀.1
      _ = symmetricMaxUpper := reducedValueSixTwo_maximizerLower

/-- The high-precision exact value lower-bounds every sharp constant with
budget at least six. -/
theorem sharpWitnessValue_le_sharpMenuConstant {K : ℕ} (hK : 6 ≤ K) :
    sharpWitnessValue ≤ sharpMenuConstant K 2 := by
  have h := sixQOfTwo_le_sharpMenuConstant hK (r := maximizerUpper)
    (by norm_num [maximizerUpper] : (4 : ℝ) ≤ maximizerUpper)
  rwa [symValueSixTwo_maximizerUpper] at h

/-- The strongest explicit witness/cap gap also lower-bounds the actual sharp
constant difference at every budget `K ≥ 6`. -/
theorem sharp_separation_gap_le_sharpConstant_sub {K : ℕ} (hK : 6 ≤ K) :
    (4944954187158340372141554419 / 105331911789289039965914737500 : ℝ) ≤
      sharpMenuConstant K 2 - sharpMenuConstant 5 2 := by
  have h5 := SafeAgents.Rough.Cap4.FiveTwoBelow.M10.sharpMenuConstant_five_two_le_17939_12500
  have h6 := sharpWitnessValue_le_sharpMenuConstant hK
  have hgap : sharpWitnessValue - 17939 / 12500 =
      4944954187158340372141554419 / 105331911789289039965914737500 := by
    norm_num [sharpWitnessValue]
  rw [← hgap]
  linarith

end SafeAgents.Rough.Cap4.SixTwoWitness.M7

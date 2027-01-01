import Trial.Rules.RoughCapSixFourCap
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Classification of the symmetric six-entry exponent-four maximum

For `(1,r,r,r,r,r)` on `r ≥ 2`, the absolute coefficient sum is
`symValueSixFour`. Its derivative is
`-10 * r^2 * critSixFour r / (symDenSixFour r)^2`.
The shifted critical ratio is strictly increasing, giving a unique global
maximizer on this sign regime. Exact rational endpoint evaluations bracket
both the maximizer and its value, and the upper root endpoint gives an
explicit rational lower bound for `sharpMenuConstant 6 4`.
-/

namespace SafeAgents.Rough.Cap4.SixFourSymmetricMax

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap4.SixFourFirstCapM5

set_option maxHeartbeats 4000000

/-! ## The critical polynomial and its shifted ratio -/

/-- The derivative polynomial of `symValueSixFour`, up to a positive factor. -/
noncomputable def critSixFour (r : ℝ) : ℝ :=
  9 * r ^ 8 - 16 * r ^ 7 - 70 * r ^ 4 - 400 * r + 225

/-- After `r = x + 2`, division of `critSixFour` by `x` gives this strictly
increasing ratio on `x > 0`. -/
noncomputable def critSixFourRatio (x : ℝ) : ℝ :=
  9 * x ^ 7 + 128 * x ^ 6 + 784 * x ^ 5 + 2688 * x ^ 4 +
    5530 * x ^ 3 + 6608 * x ^ 2 + 3696 * x - 592 - 1439 / x

/-- Reduced value at a critical point. -/
noncomputable def reducedValueSixFour (r : ℝ) : ℝ :=
  7 * (r ^ 4 + 20 * r - 15) / (7 * r ^ 4 + 20 * r + 15)

/-- A rational lower endpoint for the unique maximizer. -/
noncomputable def sixMaximizerLower : ℝ :=
  245745851726812177590 / 100000000000000000000

/-- A rational upper endpoint for the unique maximizer. -/
noncomputable def sixMaximizerUpper : ℝ :=
  245745851726812177591 / 100000000000000000000

/-- Exact symmetric value at `sixMaximizerUpper`, and hence a lower bound for
the maximum. -/
noncomputable def sixSymFourWitnessValue : ℝ :=
  42443459588879985198545716144243299951378914944539214547850965537549453058497062887372559085027463063756912592081089994155627165181770791876077 /
  27427160279939919851685802560436753217662102577529161062819997821543193336002213277372559085027463063756912592081089994155627165181770791876077

/-- Exact reduced value at `sixMaximizerLower`, an upper bound for the maximum. -/
noncomputable def sixSymFourMaxUpperBound : ℝ :=
  1647798313218488051367761293584038738033260397704007686297498266446517655211309 /
  1064814906311239341007761293584038738033260397704007686297498266446517655211309

lemma sixMaximizer_interval_width :
    sixMaximizerUpper - sixMaximizerLower = 1 / 100000000000000000000 := by
  norm_num [sixMaximizerUpper, sixMaximizerLower]

lemma sixMaximizerLower_gt_two : (2 : ℝ) < sixMaximizerLower := by
  norm_num [sixMaximizerLower]

lemma sixMaximizerUpper_gt_two : (2 : ℝ) < sixMaximizerUpper := by
  norm_num [sixMaximizerUpper]

lemma hasDerivAt_symValueSixFour {r : ℝ} (hr : 0 < r) :
    HasDerivAt symValueSixFour
      (-10 * r ^ 2 * critSixFour r / (symDenSixFour r) ^ 2) r := by
  have hN : HasDerivAt (fun x : ℝ => x ^ 7 + 35 * x ^ 4 - 35 * x ^ 3 - 25)
      (7 * r ^ 6 + 140 * r ^ 3 - 105 * r ^ 2) r := by
    convert (((hasDerivAt_pow 7 r).add ((hasDerivAt_pow 4 r).const_mul 35)).sub
      ((hasDerivAt_pow 3 r).const_mul 35) |>.sub_const 25) using 1
    norm_num
    ring
  have hD : HasDerivAt (fun x : ℝ => (x ^ 4 + 5) * (x ^ 3 + 5))
      (7 * r ^ 6 + 20 * r ^ 3 + 15 * r ^ 2) r := by
    convert ((hasDerivAt_pow 4 r).add_const (5 : ℝ)).mul
      ((hasDerivAt_pow 3 r).add_const (5 : ℝ)) using 1
    ring
  have hDne : (r ^ 4 + 5) * (r ^ 3 + 5) ≠ 0 := by positivity
  unfold symValueSixFour symDenSixFour critSixFour
  convert hN.div hD hDne using 1
  field_simp [hDne]
  ring

lemma strictMonoOn_critSixFourRatio : StrictMonoOn critSixFourRatio (Ioi 0) := by
  intro a ha b hb hab
  have h2 : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have h3 : a ^ 3 < b ^ 3 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have h4 : a ^ 4 < b ^ 4 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have h5 : a ^ 5 < b ^ 5 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have h6 : a ^ 6 < b ^ 6 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have h7 : a ^ 7 < b ^ 7 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have hinv : 1439 / b < 1439 / a :=
    (div_lt_div_iff_of_pos_left (by norm_num) hb ha).2 hab
  unfold critSixFourRatio
  linarith

lemma critSixFour_add_two_eq_mul {x : ℝ} (hx : x ≠ 0) :
    critSixFour (x + 2) = x * critSixFourRatio x := by
  unfold critSixFour critSixFourRatio
  field_simp [hx]
  ring

lemma critSixFour_ratio_eq_zero_of_root {r : ℝ} (hr : 2 < r)
    (hroot : critSixFour r = 0) : critSixFourRatio (r - 2) = 0 := by
  have hne : r - 2 ≠ 0 := by linarith
  have hmul : (r - 2) * critSixFourRatio (r - 2) = 0 := by
    calc
      (r - 2) * critSixFourRatio (r - 2) = critSixFour (r - 2 + 2) :=
        (critSixFour_add_two_eq_mul hne).symm
      _ = critSixFour r := by rw [show r - 2 + 2 = r by ring]
      _ = 0 := hroot
  exact (mul_eq_zero.mp hmul).resolve_left hne

lemma critSixFour_neg_of_lt_root {r r₀ : ℝ} (hr : 2 < r) (hr₀ : 2 < r₀)
    (h : r < r₀) (hroot : critSixFour r₀ = 0) : critSixFour r < 0 := by
  have hratio := critSixFour_ratio_eq_zero_of_root hr₀ hroot
  have hlt : critSixFourRatio (r - 2) < critSixFourRatio (r₀ - 2) :=
    strictMonoOn_critSixFourRatio
      (show r - 2 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (show r₀ - 2 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (by linarith)
  rw [hratio] at hlt
  have hfactor : critSixFour r = (r - 2) * critSixFourRatio (r - 2) := by
    calc
      critSixFour r = critSixFour (r - 2 + 2) := by rw [show r - 2 + 2 = r by ring]
      _ = (r - 2) * critSixFourRatio (r - 2) :=
        critSixFour_add_two_eq_mul (by linarith)
  rw [hfactor]
  exact mul_neg_of_pos_of_neg (by linarith) hlt

lemma critSixFour_pos_of_root_lt {r r₀ : ℝ} (_hr : 2 < r) (hr₀ : 2 < r₀)
    (h : r₀ < r) (hroot : critSixFour r₀ = 0) : 0 < critSixFour r := by
  have hratio := critSixFour_ratio_eq_zero_of_root hr₀ hroot
  have hlt : critSixFourRatio (r₀ - 2) < critSixFourRatio (r - 2) :=
    strictMonoOn_critSixFourRatio
      (show r₀ - 2 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (show r - 2 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (by linarith)
  rw [hratio] at hlt
  have hfactor : critSixFour r = (r - 2) * critSixFourRatio (r - 2) := by
    calc
      critSixFour r = critSixFour (r - 2 + 2) := by rw [show r - 2 + 2 = r by ring]
      _ = (r - 2) * critSixFourRatio (r - 2) :=
        critSixFour_add_two_eq_mul (by linarith)
  rw [hfactor]
  exact mul_pos (by linarith) hlt

lemma two_lt_of_critSixFour_eq_zero {r : ℝ} (hr : 2 ≤ r)
    (hroot : critSixFour r = 0) : 2 < r := by
  by_contra! h
  have heq : r = 2 := le_antisymm h hr
  subst r
  norm_num [critSixFour] at hroot

/-- `critSixFour` has at most one root on the closed half-line `r ≥ 2`. -/
lemma critSixFour_root_unique_on_Ici {r r₀ : ℝ} (hr : 2 ≤ r) (hr₀ : 2 ≤ r₀)
    (hroot : critSixFour r = 0) (hroot₀ : critSixFour r₀ = 0) : r = r₀ := by
  have hr2 : 2 < r := two_lt_of_critSixFour_eq_zero hr hroot
  have hr₀2 : 2 < r₀ := two_lt_of_critSixFour_eq_zero hr₀ hroot₀
  rcases lt_trichotomy r r₀ with h | h | h
  · have hneg := critSixFour_neg_of_lt_root hr2 hr₀2 h hroot₀
    linarith
  · exact h
  · have hpos := critSixFour_pos_of_root_lt hr2 hr₀2 h hroot₀
    linarith

lemma critSixFour_maximizerLower_neg : critSixFour sixMaximizerLower < 0 := by
  norm_num [critSixFour, sixMaximizerLower]

lemma critSixFour_maximizerUpper_pos : 0 < critSixFour sixMaximizerUpper := by
  norm_num [critSixFour, sixMaximizerUpper]

/-- The critical polynomial has a root in the exact rational interval. -/
lemma exists_critSixFour_root :
    ∃ r ∈ Ioo sixMaximizerLower sixMaximizerUpper, critSixFour r = 0 := by
  have hcont : ContinuousOn critSixFour
      (Icc sixMaximizerLower sixMaximizerUpper) := by
    unfold critSixFour
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critSixFour sixMaximizerLower)
      (critSixFour sixMaximizerUpper) := by
    exact ⟨critSixFour_maximizerLower_neg.le, critSixFour_maximizerUpper_pos.le⟩
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [sixMaximizerLower, sixMaximizerUpper] :
      sixMaximizerLower ≤ sixMaximizerUpper) hcont hzero
  have hrlow : r ≠ sixMaximizerLower := by
    intro h
    subst r
    exact (ne_of_lt critSixFour_maximizerLower_neg) hreq
  have hrhigh : r ≠ sixMaximizerUpper := by
    intro h
    subst r
    exact (ne_of_gt critSixFour_maximizerUpper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- There is exactly one critical root on `r ≥ 2`. -/
theorem exists_unique_critSixFour_root_on_Ici :
    ∃! r : ℝ, r ∈ Set.Ici 2 ∧ critSixFour r = 0 := by
  obtain ⟨r, hr, hroot⟩ := exists_critSixFour_root
  have hr2 : 2 ≤ r := by
    exact sixMaximizerLower_gt_two.le.trans hr.1.le
  refine ⟨r, ⟨hr2, hroot⟩, ?_⟩
  intro y hy
  exact critSixFour_root_unique_on_Ici hy.1 hr2 hy.2 hroot

lemma continuousOn_symValueSixFour_Ici : ContinuousOn symValueSixFour (Set.Ici 2) := by
  intro r hr
  change 2 ≤ r at hr
  exact (hasDerivAt_symValueSixFour (r := r) (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_symValueSixFour_pos_of_lt_root {r r₀ : ℝ} (hr : 2 < r) (hr₀ : 2 < r₀)
    (h : r < r₀) (hroot : critSixFour r₀ = 0) : 0 < deriv symValueSixFour r := by
  rw [(hasDerivAt_symValueSixFour (r := r) (by linarith : 0 < r)).deriv]
  have hcrit := critSixFour_neg_of_lt_root hr hr₀ h hroot
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos (by linarith)
  have hcoef : -10 * r ^ 2 < 0 := by nlinarith
  have hnum : 0 < -10 * r ^ 2 * critSixFour r :=
    mul_pos_of_neg_of_neg hcoef hcrit
  exact div_pos hnum (sq_pos_of_pos (symDenSixFour_pos (by linarith)))

lemma deriv_symValueSixFour_neg_of_root_lt {r r₀ : ℝ} (hr : 2 < r) (hr₀ : 2 < r₀)
    (h : r₀ < r) (hroot : critSixFour r₀ = 0) : deriv symValueSixFour r < 0 := by
  rw [(hasDerivAt_symValueSixFour (r := r) (by linarith : 0 < r)).deriv]
  have hcrit := critSixFour_pos_of_root_lt hr hr₀ h hroot
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos (by linarith)
  have hcoef : -10 * r ^ 2 < 0 := by nlinarith
  have hnum : -10 * r ^ 2 * critSixFour r < 0 :=
    mul_neg_of_neg_of_pos hcoef hcrit
  exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (symDenSixFour_pos (by linarith)))

/-- The symmetric sum has a unique global maximizer on `r ≥ 2`; every other
admissible point has strictly smaller value. -/
theorem exists_symValueSixFour_unique_maximizer :
    ∃ r₀ ∈ Ioo sixMaximizerLower sixMaximizerUpper,
      critSixFour r₀ = 0 ∧
      IsMaxOn symValueSixFour (Set.Ici 2) r₀ ∧
      ∀ r ∈ Set.Ici 2, r ≠ r₀ → symValueSixFour r < symValueSixFour r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critSixFour_root
  have hr₀2 : 2 < r₀ := sixMaximizerLower_gt_two.trans hr₀.1
  have hleft : StrictMonoOn symValueSixFour (Icc 2 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 2 r₀)
    · exact continuousOn_symValueSixFour_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_symValueSixFour_pos_of_lt_root hr.1 hr₀2 hr.2 hroot
  have hright : StrictAntiOn symValueSixFour (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_symValueSixFour_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 2 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_symValueSixFour_neg_of_root_lt (by linarith) hr₀2 hr hroot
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

/-- At a critical point, the symmetric value reduces to `reducedValueSixFour`. -/
lemma symValueSixFour_eq_reduced_of_crit_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critSixFour r = 0) :
    symValueSixFour r = reducedValueSixFour r := by
  have hD : symDenSixFour r ≠ 0 := (symDenSixFour_pos hr).ne'
  have hE : 7 * r ^ 4 + 20 * r + 15 ≠ 0 := by positivity
  unfold symValueSixFour reducedValueSixFour
  rw [div_eq_div_iff hD hE]
  unfold symDenSixFour
  unfold critSixFour at hroot
  linear_combination 10 * hroot

/-- The reduced critical-value function is strictly decreasing on `r ≥ 2`. -/
lemma strictAntiOn_reducedValueSixFour :
    StrictAntiOn reducedValueSixFour (Set.Ici 2) := by
  intro a ha b hb hab
  change 2 ≤ a at ha
  change 2 ≤ b at hb
  have haD : 0 < 7 * a ^ 4 + 20 * a + 15 := by positivity
  have hbD : 0 < 7 * b ^ 4 + 20 * b + 15 := by positivity
  let K : ℝ := a ^ 3 * b - a ^ 3 + a ^ 2 * b ^ 2 - a ^ 2 * b +
    a * b ^ 3 - a * b ^ 2 - b ^ 3 - 5
  have ha' : 0 ≤ a - 2 := by linarith
  have hb' : 0 ≤ b - 2 := by linarith
  have hK : 0 < K := by
    have hcert : K = (a - 2) ^ 3 * (b - 2) + (a - 2) ^ 3 +
        (a - 2) ^ 2 * (b - 2) ^ 2 + 9 * (a - 2) ^ 2 * (b - 2) +
        8 * (a - 2) ^ 2 + (a - 2) * (b - 2) ^ 3 +
        9 * (a - 2) * (b - 2) ^ 2 + 32 * (a - 2) * (b - 2) +
        24 * (a - 2) + (b - 2) ^ 3 + 8 * (b - 2) ^ 2 +
        24 * (b - 2) + 11 := by
      dsimp [K]
      ring
    rw [hcert]
    positivity
  have hfactor : 0 < (b - a) * K := mul_pos (sub_pos.mpr hab) hK
  have hcert : 7 * (a ^ 4 + 20 * a - 15) * (7 * b ^ 4 + 20 * b + 15) -
      7 * (b ^ 4 + 20 * b - 15) * (7 * a ^ 4 + 20 * a + 15) =
      840 * ((b - a) * K) := by
    dsimp [K]
    ring
  unfold reducedValueSixFour
  rw [div_lt_div_iff₀ hbD haD]
  nlinarith

lemma symValueSixFour_maximizerUpper :
    symValueSixFour sixMaximizerUpper = sixSymFourWitnessValue := by
  norm_num [symValueSixFour, symDenSixFour, sixMaximizerUpper, sixSymFourWitnessValue]

lemma reducedValueSixFour_maximizerLower :
    reducedValueSixFour sixMaximizerLower = sixSymFourMaxUpperBound := by
  norm_num [reducedValueSixFour, sixMaximizerLower, sixSymFourMaxUpperBound]

/-- Strict rational bounds for the value at the unique symmetric maximizer. -/
theorem exists_symValueSixFour_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo sixMaximizerLower sixMaximizerUpper,
      critSixFour r₀ = 0 ∧
      IsMaxOn symValueSixFour (Set.Ici 2) r₀ ∧
      sixSymFourWitnessValue < symValueSixFour r₀ ∧
      symValueSixFour r₀ < sixSymFourMaxUpperBound := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_symValueSixFour_unique_maximizer
  have hr₀2 : 2 < r₀ := sixMaximizerLower_gt_two.trans hr₀.1
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique sixMaximizerUpper
      (by change 2 ≤ sixMaximizerUpper; exact sixMaximizerUpper_gt_two.le)
      (ne_of_gt hr₀.2)
    rwa [symValueSixFour_maximizerUpper] at h
  · calc
      symValueSixFour r₀ = reducedValueSixFour r₀ :=
        symValueSixFour_eq_reduced_of_crit_eq_zero (by linarith) hroot
      _ < reducedValueSixFour sixMaximizerLower :=
        strictAntiOn_reducedValueSixFour
          (Set.mem_Ici.mpr sixMaximizerLower_gt_two.le)
          (Set.mem_Ici.mpr hr₀2.le) hr₀.1
      _ = sixSymFourMaxUpperBound := reducedValueSixFour_maximizerLower

/-- The symmetric maximum bracket has width below `10⁻²⁰`. -/
lemma sixSymFourMax_bracket_width_lt_1e_20 :
    0 < sixSymFourMaxUpperBound - sixSymFourWitnessValue ∧
      sixSymFourMaxUpperBound - sixSymFourWitnessValue < 1 / 100000000000000000000 := by
  constructor <;> norm_num [sixSymFourWitnessValue, sixSymFourMaxUpperBound]

/-- Exact rational absolute-coefficient-sum certificate at the upper root endpoint. -/
lemma coeffSum_sixFourQ_maximizerUpper :
    (∑ a : Fin 6, |menuCoeff (Finset.univ : Finset (Fin 6)) 4
      (sixFourQ sixMaximizerUpper) a|) = sixSymFourWitnessValue := by
  rw [coeffSum_sixFourQ_of_two_le
    (by norm_num [sixMaximizerUpper] : (2 : ℝ) ≤ sixMaximizerUpper),
    symValueSixFour_maximizerUpper]

/-- The high-precision exact value lower-bounds every sharp constant with
budget at least six. -/
theorem sixSymFourWitnessValue_le_sharpMenuConstant {K : ℕ} (hK : 6 ≤ K) :
    sixSymFourWitnessValue ≤ sharpMenuConstant K 4 := by
  have h := sixFourQ_le_sharpMenuConstant hK (r := sixMaximizerUpper)
    (by norm_num [sixMaximizerUpper] : (2 : ℝ) ≤ sixMaximizerUpper)
  rwa [symValueSixFour_maximizerUpper] at h

/-- The new exact witness strictly improves the earlier `27/11` witness. -/
lemma sixSymFourWitness_improves_old :
    sixFourWitnessValue < sixSymFourWitnessValue := by
  norm_num [sixFourWitnessValue, sixSymFourWitnessValue]

/-- The improved lower endpoint and the existing universal cap give a sharp
constant bracket. -/
theorem sharpMenuConstant_six_four_bracket_symmetricMax :
    sixSymFourWitnessValue ≤ sharpMenuConstant 6 4 ∧
      sharpMenuConstant 6 4 ≤ sixAbsCap :=
  ⟨sixSymFourWitnessValue_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_six_four_le_sixAbsCap⟩

/-- The new sharp-constant bracket is strictly narrower than the old one. -/
lemma sharpMenuConstant_six_four_bracket_improves_old :
    sixAbsCap - sixSymFourWitnessValue < sixAbsCap - sixFourWitnessValue := by
  have h := sixSymFourWitness_improves_old
  linarith

end SafeAgents.Rough.Cap4.SixFourSymmetricMax

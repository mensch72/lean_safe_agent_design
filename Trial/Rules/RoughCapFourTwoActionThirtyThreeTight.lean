import Trial.Rules.RoughCapFourTwoActionEighteenTight
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-thirty-three bracket

At exponent thirty-three the fixed-pair scalar value is `pairValue 32 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 33*w^32 - 32*w^33) / ((1 + w^32) * (1 + w^33))`.
The derivative numerator is `w^31 * Q w`, where
`Q w = 1024*w^66 - 1089*w^65 - 130*w^33 - 1089*w + 1024`.
With `y = w + 1/w - 2`, the identity `Q w = w^33 * pairThirtyThreeShift y`
reduces the sign classification to a strictly increasing degree-thirty-three
polynomial and a strictly decreasing change of variables.
The exact rational bracket has width below `10^-33`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionThirtyThreeM2

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-thirty-three two-action first coefficient. -/
noncomputable def pairThirtyThreeNum (w : ℝ) : ℝ := 1 + 33 * w ^ 32 - 32 * w ^ 33

/-- Denominator of the fixed exponent-thirty-three two-action first coefficient. -/
noncomputable def pairThirtyThreeDen (w : ℝ) : ℝ := (1 + w ^ 32) * (1 + w ^ 33)

/-- The first coefficient at `pairU 32 w`, as a rational function. -/
noncomputable def pairThirtyThreeU (w : ℝ) : ℝ := pairThirtyThreeNum w / pairThirtyThreeDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairThirtyThreeCritical (w : ℝ) : ℝ :=
  1024 * w ^ 66 - 1089 * w ^ 65 - 130 * w ^ 33 - 1089 * w + 1024

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairThirtyThreeY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-thirty-three polynomial after using the palindromic critical
polynomial. -/
noncomputable def pairThirtyThreeShift (y : ℝ) : ℝ :=
  1024 * y ^ 33 +
    66495 * y ^ 32 +
    2059200 * y ^ 31 +
    40474720 * y ^ 30 +
    566966400 * y ^ 29 +
    6024827952 * y ^ 28 +
    50477947520 * y ^ 27 +
    342146376000 * y ^ 26 +
    1910257240320 * y ^ 25 +
    8899057167000 * y ^ 24 +
    34915257336960 * y ^ 23 +
    116143727918400 * y ^ 22 +
    329056503776000 * y ^ 21 +
    796307003738400 * y ^ 20 +
    1648260405792000 * y ^ 19 +
    2918275571795584 * y ^ 18 +
    4414198343892480 * y ^ 17 +
    5690177552673900 * y ^ 16 +
    6227359011153280 * y ^ 15 +
    5756082904228800 * y ^ 14 +
    4463178128817408 * y ^ 13 +
    2878041452114400 * y ^ 12 +
    1526695062048000 * y ^ 11 +
    657142657142400 * y ^ 10 +
    225577425216000 * y ^ 9 +
    60398355601584 * y ^ 8 +
    12253258955520 * y ^ 7 +
    1811316707200 * y ^ 6 +
    184628421120 * y ^ 5 +
    11937182400 * y ^ 4 +
    424433152 * y ^ 3 +
    6040320 * y ^ 2 +
    (-260)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairThirtyThreeLower : ℝ :=
  92882753504007842292540601755335633 / 100000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairThirtyThreeUpper : ℝ :=
  92882753504007842292540601755335634 / 100000000000000000000000000000000000

lemma pairThirtyThreeDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairThirtyThreeDen w := by
  unfold pairThirtyThreeDen
  positivity

lemma pairThirtyThreeNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 32 w = pairThirtyThreeU w := by
  unfold pairU pairThirtyThreeU pairThirtyThreeNum pairThirtyThreeDen
  norm_num [Real.rpow_natCast]
  have h₃₂ : (1 + w ^ 32 : ℝ) ≠ 0 := by positivity
  have h₃₃ : (1 + w ^ 33 : ℝ) ≠ 0 := by positivity
  field_simp [h₃₂, h₃₃]
  ring

lemma hasDerivAt_pairThirtyThreeNum (w : ℝ) :
    HasDerivAt pairThirtyThreeNum (1056 * w ^ 31 - 1056 * w ^ 32) w := by
  unfold pairThirtyThreeNum
  convert (((hasDerivAt_pow 32 w).const_mul 33).sub
    ((hasDerivAt_pow 33 w).const_mul 32) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairThirtyThreeDen (w : ℝ) :
    HasDerivAt pairThirtyThreeDen (w ^ 31 * (32 + 33 * w + 65 * w ^ 33)) w := by
  unfold pairThirtyThreeDen
  convert ((hasDerivAt_pow 32 w).add_const 1).mul
    ((hasDerivAt_pow 33 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairThirtyThreeU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairThirtyThreeU (w ^ 31 * pairThirtyThreeCritical w / (pairThirtyThreeDen w) ^ 2) w := by
  have hD := (pairThirtyThreeDen_pos hw).ne'
  unfold pairThirtyThreeU
  convert (hasDerivAt_pairThirtyThreeNum w).div (hasDerivAt_pairThirtyThreeDen w) hD using 1
  unfold pairThirtyThreeCritical pairThirtyThreeNum pairThirtyThreeDen
  field_simp [hD]
  ring

lemma continuousOn_pairThirtyThreeU : ContinuousOn pairThirtyThreeU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairThirtyThreeU hw.1).continuousAt.continuousWithinAt

lemma pairThirtyThreeCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairThirtyThreeCritical w = w ^ 33 * pairThirtyThreeShift (pairThirtyThreeY w) := by
  unfold pairThirtyThreeCritical pairThirtyThreeShift pairThirtyThreeY
  field_simp [hw]
  ring

lemma pairThirtyThreeY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairThirtyThreeY w = (1 - w) ^ 2 / w := by
  unfold pairThirtyThreeY
  field_simp [hw]
  ring

lemma pairThirtyThreeY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairThirtyThreeY w := by
  rw [pairThirtyThreeY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairThirtyThreeShift : StrictMonoOn pairThirtyThreeShift (Ici 0) := by
  intro a ha b hb hab
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  have h2 : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h3 : a ^ 3 < b ^ 3 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h4 : a ^ 4 < b ^ 4 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h5 : a ^ 5 < b ^ 5 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h6 : a ^ 6 < b ^ 6 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h7 : a ^ 7 < b ^ 7 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h8 : a ^ 8 < b ^ 8 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h9 : a ^ 9 < b ^ 9 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h10 : a ^ 10 < b ^ 10 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h11 : a ^ 11 < b ^ 11 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h12 : a ^ 12 < b ^ 12 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h13 : a ^ 13 < b ^ 13 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h14 : a ^ 14 < b ^ 14 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h15 : a ^ 15 < b ^ 15 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h16 : a ^ 16 < b ^ 16 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h17 : a ^ 17 < b ^ 17 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h18 : a ^ 18 < b ^ 18 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h19 : a ^ 19 < b ^ 19 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h20 : a ^ 20 < b ^ 20 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h21 : a ^ 21 < b ^ 21 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h22 : a ^ 22 < b ^ 22 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h23 : a ^ 23 < b ^ 23 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h24 : a ^ 24 < b ^ 24 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h25 : a ^ 25 < b ^ 25 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h26 : a ^ 26 < b ^ 26 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h27 : a ^ 27 < b ^ 27 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h28 : a ^ 28 < b ^ 28 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h29 : a ^ 29 < b ^ 29 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h30 : a ^ 30 < b ^ 30 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h31 : a ^ 31 < b ^ 31 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h32 : a ^ 32 < b ^ 32 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h33 : a ^ 33 < b ^ 33 := pow_lt_pow_left₀ hab ha (by norm_num)
  unfold pairThirtyThreeShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33]

/-- The change of variables is strictly decreasing on `0 < w ≤ 1`. -/
lemma strictAntiOn_pairThirtyThreeY : StrictAntiOn pairThirtyThreeY (Ioc 0 1) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha.1
  have hb0 : 0 < b := hb.1
  have hprod : a * b < 1 := by
    calc
      a * b ≤ a * 1 := mul_le_mul_of_nonneg_left hb.2 ha0.le
      _ = a := mul_one a
      _ < 1 := hab.trans_le hb.2
  have hinv : 1 < 1 / (a * b) := by
    apply (lt_div_iff₀ (mul_pos ha0 hb0)).2
    simpa using hprod
  have hdiff : 0 < pairThirtyThreeY a - pairThirtyThreeY b := by
    rw [show pairThirtyThreeY a - pairThirtyThreeY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairThirtyThreeY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairThirtyThreeShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairThirtyThreeCritical r = 0) : pairThirtyThreeShift (pairThirtyThreeY r) = 0 := by
  have hmul : r ^ 33 * pairThirtyThreeShift (pairThirtyThreeY r) = 0 := by
    rw [← pairThirtyThreeCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 33 hr.ne')

lemma pairThirtyThreeCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairThirtyThreeCritical r₀ = 0) : 0 < pairThirtyThreeCritical w := by
  have hy : pairThirtyThreeY r₀ < pairThirtyThreeY w :=
    strictAntiOn_pairThirtyThreeY hw hr₀ h
  have hs : pairThirtyThreeShift (pairThirtyThreeY r₀) < pairThirtyThreeShift (pairThirtyThreeY w) :=
    strictMonoOn_pairThirtyThreeShift (pairThirtyThreeY_nonneg hr₀.1) (pairThirtyThreeY_nonneg hw.1) hy
  rw [pairThirtyThreeShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairThirtyThreeCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 33) hs

lemma pairThirtyThreeCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairThirtyThreeCritical r₀ = 0) : pairThirtyThreeCritical w < 0 := by
  have hy : pairThirtyThreeY w < pairThirtyThreeY r₀ :=
    strictAntiOn_pairThirtyThreeY hr₀ hw h
  have hs : pairThirtyThreeShift (pairThirtyThreeY w) < pairThirtyThreeShift (pairThirtyThreeY r₀) :=
    strictMonoOn_pairThirtyThreeShift (pairThirtyThreeY_nonneg hw.1) (pairThirtyThreeY_nonneg hr₀.1) hy
  rw [pairThirtyThreeShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairThirtyThreeCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 33) hs

lemma deriv_pairThirtyThreeU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairThirtyThreeCritical r₀ = 0) : 0 < deriv pairThirtyThreeU w := by
  rw [(hasDerivAt_pairThirtyThreeU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 31)
      (pairThirtyThreeCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairThirtyThreeDen_pos hw.1.le))

lemma deriv_pairThirtyThreeU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairThirtyThreeCritical r₀ = 0) : deriv pairThirtyThreeU w < 0 := by
  rw [(hasDerivAt_pairThirtyThreeU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 31)
      (pairThirtyThreeCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairThirtyThreeDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairThirtyThreeCritical_root :
    ∃ r ∈ Ioo pairThirtyThreeLower pairThirtyThreeUpper, pairThirtyThreeCritical r = 0 := by
  have hcont : ContinuousOn pairThirtyThreeCritical (Icc pairThirtyThreeLower pairThirtyThreeUpper) := by
    unfold pairThirtyThreeCritical
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (-pairThirtyThreeCritical pairThirtyThreeLower)
      (-pairThirtyThreeCritical pairThirtyThreeUpper) := by
    constructor <;> norm_num [pairThirtyThreeCritical, pairThirtyThreeLower, pairThirtyThreeUpper]
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairThirtyThreeLower, pairThirtyThreeUpper] : pairThirtyThreeLower ≤ pairThirtyThreeUpper)
    hcont.neg hzero
  have hroot : pairThirtyThreeCritical r = 0 := by
    dsimp at hreq
    linarith
  have hlowne : pairThirtyThreeCritical pairThirtyThreeLower ≠ 0 := by
    norm_num [pairThirtyThreeCritical, pairThirtyThreeLower]
  have hupne : pairThirtyThreeCritical pairThirtyThreeUpper ≠ 0 := by
    norm_num [pairThirtyThreeCritical, pairThirtyThreeUpper]
  have hrlow : r ≠ pairThirtyThreeLower := by
    intro h
    subst r
    exact hlowne hroot
  have hrhigh : r ≠ pairThirtyThreeUpper := by
    intro h
    subst r
    exact hupne hroot
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the exact rational interval. -/
theorem exists_pairThirtyThree_unique_maximizer :
    ∃ r₀ ∈ Ioo pairThirtyThreeLower pairThirtyThreeUpper,
      pairThirtyThreeCritical r₀ = 0 ∧
      IsMaxOn pairThirtyThreeU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairThirtyThreeU w < pairThirtyThreeU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairThirtyThreeCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairThirtyThreeLower] : (0 : ℝ) < pairThirtyThreeLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairThirtyThreeUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairThirtyThreeU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairThirtyThreeU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairThirtyThreeU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairThirtyThreeU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairThirtyThreeU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairThirtyThreeU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
  have hroot_left : r₀ ∈ Icc (0 : ℝ) r₀ := ⟨hr₀0.le, le_rfl⟩
  have hroot_right : r₀ ∈ Icc r₀ 1 := ⟨le_rfl, hr₀1.le⟩
  refine ⟨r₀, hr₀, hroot, ?_, ?_⟩
  · rw [isMaxOn_iff]
    intro w hw
    by_cases h : w ≤ r₀
    · exact hleft.monotoneOn ⟨hw.1, h⟩ hroot_left h
    · have hle : r₀ ≤ w := (not_le.mp h).le
      exact hright.antitoneOn hroot_right ⟨hle, hw.2⟩ hle
  · intro w hw hne
    by_cases h : w < r₀
    · exact hleft ⟨hw.1, h.le⟩ hroot_left h
    · have hle : r₀ ≤ w := not_lt.mp h
      have hlt : r₀ < w := lt_of_le_of_ne hle (Ne.symm hne)
      exact hright hroot_right ⟨hle, hw.2⟩ hlt

/-- Exact rational upper value for the first coefficient at the maximizer. -/
noncomputable def pairThirtyThreeCapU : ℝ :=
  pairThirtyThreeNum pairThirtyThreeUpper / pairThirtyThreeDen pairThirtyThreeLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairThirtyThreeWitnessValue : ℝ := 2 * pairThirtyThreeU pairThirtyThreeLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairThirtyThreeCap : ℝ := 2 * pairThirtyThreeCapU - 1

/-- The witness as an explicit rational fraction. -/
noncomputable def pairThirtyThreeWitnessValueFrac : ℝ :=
  14274230744050231243672999590444962605446997576436530064576772930578407013957845049400883873509060389166783580155740230467241740495603991784237094788186815243960043466476909554098184794001122299374130765497366679359901861748293627878373779656005905352290974457823267328638673660410673279804012697455818086187303584031721946123674332649006554113014423654531282923884944979270228685038520905730685927917437200300375094916858044425025902660210306791067461129190622206983954913002992624047078878427423693441478277589163629497883322376853530838968157726705080352544318320214844865357069102779640205408541133610291636572698594053648492390121955472998837935448992211695185667429286770847756461399904585942597273117121510782968588021569512891714140297611762541305800016592947843799486337208126779667804078172080273411823358084268835001879428123197766288755319975762768184116125513600465251226686146607153272201026455995618101650168639885359861588295099754474320554656317979262022048766551209331983818159080911688159648689387219529851611513337934298363010686945694821768446254172635393146233982658947523451490859794597897216877261730835849580367218554679892863459057518718800943921263829614696866063646469907930423213149141359446360399909750619558359997517679063283027418377946841135116757720996286236104158525510445532354653006473571149506491235677395406955258398789147393604800012520772483486047159636025083878264981612640080137609534006876846542898307136655634669592341732206908236344746899761835024085772216730930309019657375791582703542534527038254085704054559368416744138141305948723710735662455471162594431551897480390050554448527492587434187388579344150510750951939276811886925685900834420002502514924159441234268913408071685330701540205101235371199114758389384407207486113808775717155545065740754044849640061952117391127532099995391481607844901023856448535171109666051019192348278418052441843983327718461375116624556308093658757511456075709152958370818443186420678391317992918124573403279247560217447294447345590177601303576866929033559446062884436659503002280080143999295119909233475588344464969482219277345763215683524394686350791074620934224895739597185841631136372030114036563460608827363459462890251692882068629543475034277397606835467852874928837004977650665208132956207 / 11898791009583181026186025606642553534032615152518576268860203802913618523152508648193248907410314218212087091208917581154853887309377465413570529227219126774610573506194145510097641434146131021198971115637409056815358251593554619561884241307424146156917984248183908915507265580749982326958733680080428498217462608328014914799536216304247711744938557771543026537221677000115277013929101250560567792360121642368383657628149495697966347369509782053683340355413747470397224230744192565113559896097678046541156063601361742823604649796399310249841994264214688630663214962192986518180305065845565370189112954614832409772964468493237713944865001115400396599348617122075985691249694923563202316420400938361508660586523552671956364784334964953530433859936492588325137318097571953886850243572633859811844223703229184202739516610772993411238728551714744317168764898560626824031414838246492068109179041297032843613583085566956219615780953618539602506774981467906447628994818069990408979444706065370980147542229189480182020184044803897643798369682422698332306840091736319482714986323159006847267543743817472064876160491959020049499036547432315106043820540056666558420622481281199056078736170385303133936353530092069576786850858640553639600090249380441640002482320936716972581622053158864883242279003713763895841474489554467645346993526428850493508764322604593044741601210852606395199987479227516513952840363974916121735018387359919862390465993123153457101692863344365330407658267793091763655253100238164975914227783269069690980342624208417296457465472961745914295945440631583255861858694051276289264337544528837405568448102519609949445551472507412565812611420655849489249048060723188113074314099165579997497485075840558765731086591928314669298459794898764628800885241610615592792513886191224282844454934259245955150359938047882608872467900004608518392155098976143551464828890333948980807651721581947558156016672281538624883375443691906341242488543924290847041629181556813579321608682007081875426596720752439782552705552654409822398696423133070966440553937115563340496997719919856000704880090766524411655535030517780722654236784316475605313649208925379065775104260402814158368863627969885963436539391172636540537109748307117931370456524965722602393164532147125071162995022349334791867043793

/-- The cap as an explicit rational fraction. -/
noncomputable def pairThirtyThreeCapFrac : ℝ :=
  14274230744050231243672999590444964129476763784190362665158841157468933294400956939907845854259428108511908726070263587237023951329243467097693883289792222851475351801621641676082984867103964484533285912241301486206308168404780461922604926276156362596376627526632304034740470008196539234821083097959099505564743299560911841853501263526666189220659993490743759295573264120128309072320670318567783872328883041295296924534473715425304967374718812030268650214134619630399306784458679621130249050650571011116717080763084823462549549929991698349741128130274647661791627630283539464677770242490010916017775078309030726952248645083085409729362875194655910374737003492909386380272087017177201718846006253179643957714785983060617223702334529565910143888714201496192112536595204077649598292682819142062467681022515585364152623623929470147825797428601465838345669522376038131521840637490685439023930564424038270081597556868686733292731106055828759211003759777885058150108822351108587465389121388351671729636752014174733230022897676775437939453157122334405177600155816479405861046151708288436838934790192769711479220271681096116314815658840478448936879816390370146920817518718800943921263829614696866063646469907930423213149141359446360399909750619558359997517679063283027418377946841135116757720996286236104158525510445532354653006473571149506491235677395406955258398789147393604800012520772483486047159636025083878264981612640080137609534006876846542898307136655634669592341732206908236344746899761835024085772216730930309019657375791582703542534527038254085704054559368416744138141305948723710735662455471162594431551897480390050554448527492587434187388579344150510750951939276811886925685900834420002502514924159441234268913408071685330701540205101235371199114758389384407207486113808775717155545065740754044849640061952117391127532099995391481607844901023856448535171109666051019192348278418052441843983327718461375116624556308093658757511456075709152958370818443186420678391317992918124573403279247560217447294447345590177601303576866929033559446062884436659503002280080143999295119909233475588344464969482219277345763215683524394686350791074620934224895739597185841631136372030114036563460608827363459462890251692882068629543475034277397606835467852874928837004977650665208132956207 / 11898791009583181026186025606642553534032615152518576268860203802913618523152508648193248907410314218212087091208917581154853887309377465413570529227219126774610573506194145510097641434146131021198971115637409056815358251593554619561884241307424146156917984248183908915507265580749982326958733680080428498217462608328014914799536216304247711744938557771543026537221677000115277013929101250560567792360121642368383657628149495697966347369509782053683340355413747470397224230744192565113559896097678046541156063601361742823604649796399310249841994264214688630663214962192986518180305065845565370189112954614832409772964468493237713944865001115400396599348617122075985691249694923563202316420400938361508660586523552671956364784334964953530433859936492588325137318097571953886850243572633859811844223703229184202739516610772993411238728551714744317168764898560626824031414838246492068109179041297032843613583085566956219615780953618539602506774981467906447628994818069990408979444706065370980147542229189480182020184044803897643798369682422698332306840091736319482714986323159006847267543743817472064876160491959020049499036547432315106043820540056666558420622481281199056078736170385303133936353530092069576786850858640553639600090249380441640002482320936716972581622053158864883242279003713763895841474489554467645346993526428850493508764322604593044741601210852606395199987479227516513952840363974916121735018387359919862390465993123153457101692863344365330407658267793091763655253100238164975914227783269069690980342624208417296457465472961745914295945440631583255861858694051276289264337544528837405568448102519609949445551472507412565812611420655849489249048060723188113074314099165579997497485075840558765731086591928314669298459794898764628800885241610615592792513886191224282844454934259245955150359938047882608872467900004608518392155098976143551464828890333948980807651721581947558156016672281538624883375443691906341242488543924290847041629181556813579321608682007081875426596720752439782552705552654409822398696423133070966440553937115563340496997719919856000704880090766524411655535030517780722654236784316475605313649208925379065775104260402814158368863627969885963436539391172636540537109748307117931370456524965722602393164532147125071162995022349334791867043793

lemma pairThirtyThreeWitnessValue_eq_frac :
    pairThirtyThreeWitnessValue = pairThirtyThreeWitnessValueFrac := by
  norm_num [pairThirtyThreeWitnessValue, pairThirtyThreeWitnessValueFrac, pairThirtyThreeU,
    pairThirtyThreeNum, pairThirtyThreeDen, pairThirtyThreeLower]

lemma pairThirtyThreeCap_eq_frac :
    pairThirtyThreeCap = pairThirtyThreeCapFrac := by
  norm_num [pairThirtyThreeCap, pairThirtyThreeCapFrac, pairThirtyThreeCapU,
    pairThirtyThreeNum, pairThirtyThreeDen, pairThirtyThreeLower, pairThirtyThreeUpper]

lemma pairThirtyThree_root_interval_width :
    pairThirtyThreeUpper - pairThirtyThreeLower = 1 / 100000000000000000000000000000000000 := by
  norm_num [pairThirtyThreeLower, pairThirtyThreeUpper]

lemma monotoneOn_pairThirtyThreeNum : MonotoneOn pairThirtyThreeNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairThirtyThreeNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairThirtyThreeNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairThirtyThreeNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 31) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairThirtyThreeDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairThirtyThreeDen a ≤ pairThirtyThreeDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairThirtyThreeDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairThirtyThree_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairThirtyThreeLower pairThirtyThreeUpper,
      pairThirtyThreeCritical r₀ = 0 ∧
      IsMaxOn pairThirtyThreeU (Icc 0 1) r₀ ∧
      pairThirtyThreeWitnessValue < 2 * pairThirtyThreeU r₀ - 1 ∧
      2 * pairThirtyThreeU r₀ - 1 ≤ pairThirtyThreeCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairThirtyThree_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairThirtyThreeLower] : (0 : ℝ) ≤ pairThirtyThreeLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairThirtyThreeUpper] : pairThirtyThreeUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairThirtyThreeLower
      (by constructor <;> norm_num [pairThirtyThreeLower]) (ne_of_lt hr₀.1)
    dsimp [pairThirtyThreeWitnessValue]
    linarith
  · have hN : pairThirtyThreeNum r₀ ≤ pairThirtyThreeNum pairThirtyThreeUpper :=
      monotoneOn_pairThirtyThreeNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairThirtyThreeUpper]) hr₀.2.le
    have hD : pairThirtyThreeDen pairThirtyThreeLower ≤ pairThirtyThreeDen r₀ :=
      pairThirtyThreeDen_mono (by norm_num [pairThirtyThreeLower]) hr₀.1.le
    have hDr : 0 < pairThirtyThreeDen r₀ := pairThirtyThreeDen_pos hr₀0
    have hDl : 0 < pairThirtyThreeDen pairThirtyThreeLower :=
      pairThirtyThreeDen_pos (by norm_num [pairThirtyThreeLower])
    have hNu : 0 ≤ pairThirtyThreeNum pairThirtyThreeUpper := by
      norm_num [pairThirtyThreeNum, pairThirtyThreeUpper]
    have hvalue : pairThirtyThreeU r₀ ≤ pairThirtyThreeCapU := by
      unfold pairThirtyThreeU pairThirtyThreeCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairThirtyThreeCap]
    linarith

lemma pairThirtyThreeU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairThirtyThreeU w ≤ pairThirtyThreeCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairThirtyThree_maximizer_value_bounds
  have h := hmax hw
  change pairThirtyThreeU w ≤ pairThirtyThreeU r₀ at h
  dsimp [pairThirtyThreeCap] at hup
  dsimp [pairThirtyThreeCapU] at hup ⊢
  linarith

lemma one_le_pairThirtyThreeCap : (1 : ℝ) ≤ pairThirtyThreeCap := by
  rw [pairThirtyThreeCap_eq_frac]
  norm_num [pairThirtyThreeCapFrac]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_thirtyTwo_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairThirtyThreeU w) : pairValue 32 w = 2 * pairThirtyThreeU w - 1 := by
  have hlower := pairU_lower (s := 32) (w := w) (by norm_num) hw hw1
  rw [pairThirtyThreeNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairThirtyThreeNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairThirtyThreeU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairThirtyThreeU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_thirtyTwo_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairThirtyThreeU w ≤ 1) : pairValue 32 w = 1 := by
  have hlower := pairU_lower (s := 32) (w := w) (by norm_num) hw hw1
  rw [pairThirtyThreeNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairThirtyThreeNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairThirtyThreeU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-thirty-three two-action scalar value is at most the cap. -/
lemma pairValue_thirtyTwo_le_pairThirtyThreeCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 32 w ≤ pairThirtyThreeCap := by
  have huCap : pairThirtyThreeU w ≤ pairThirtyThreeCapU :=
    pairThirtyThreeU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairThirtyThreeU w
  · rw [pairValue_thirtyTwo_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairThirtyThreeCap]
    linarith
  · rw [pairValue_thirtyTwo_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairThirtyThreeCap

lemma one_le_pairThirtyThreeU_lower : 1 ≤ pairThirtyThreeU pairThirtyThreeLower := by
  norm_num [pairThirtyThreeU, pairThirtyThreeNum, pairThirtyThreeDen, pairThirtyThreeLower]

/-- Exact evaluation of the rational witness. -/
lemma pairValue_thirtyTwo_lower_eq_witness :
    pairValue 32 pairThirtyThreeLower = pairThirtyThreeWitnessValue := by
  rw [pairValue_thirtyTwo_eq_two_mul_sub_one
    (by norm_num [pairThirtyThreeLower]) (by norm_num [pairThirtyThreeLower])
    one_le_pairThirtyThreeU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairThirtyThreeWitnessValue_le_sharpMenuConstant :
    pairThirtyThreeWitnessValue ≤ sharpMenuConstant 2 33 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 33) (w := pairThirtyThreeLower)
    (by norm_num) (by norm_num [pairThirtyThreeLower]) (by norm_num [pairThirtyThreeLower])
  have hsub : (33 : ℝ) - 1 = 32 := by norm_num
  rw [hsub, pairValue_thirtyTwo_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_thirty_three_le_pairThirtyThreeCap :
    sharpMenuConstant 2 33 ≤ pairThirtyThreeCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 33)]
  apply csSup_le (fixedPairValueSet_nonempty 33)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (33 : ℝ) - 1 = 32 := by norm_num
  rw [hsub]
  exact pairValue_thirtyTwo_le_pairThirtyThreeCap hw hw1

/-- The cap is universally admissible for two-action exponent-thirty-three menus. -/
lemma universalMenuBound_two_thirty_three_pairThirtyThreeCap :
    UniversalMenuBound 2 33 pairThirtyThreeCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_thirty_three_le_pairThirtyThreeCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_thirty_three_pairThirtyThreeCap :
    MenuMeanBound (Fin 2) 2 33 pairThirtyThreeCap :=
  universalMenuBound_two_thirty_three_pairThirtyThreeCap (Fin 2)

/-- The explicit rational cap is universally admissible. -/
lemma universalMenuBound_two_thirty_three_pairThirtyThreeCapFrac :
    UniversalMenuBound 2 33 pairThirtyThreeCapFrac := by
  rw [← pairThirtyThreeCap_eq_frac]
  exact universalMenuBound_two_thirty_three_pairThirtyThreeCap

/-- The explicit rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_thirty_three_pairThirtyThreeCapFrac :
    MenuMeanBound (Fin 2) 2 33 pairThirtyThreeCapFrac :=
  universalMenuBound_two_thirty_three_pairThirtyThreeCapFrac (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-thirty-three sharp constant. -/
theorem sharpMenuConstant_two_thirty_three_bracket :
    pairThirtyThreeWitnessValue ≤ sharpMenuConstant 2 33 ∧
      sharpMenuConstant 2 33 ≤ pairThirtyThreeCap :=
  ⟨pairThirtyThreeWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_thirty_three_le_pairThirtyThreeCap⟩

/-- The same bracket using the explicit rational numerator/denominator constants. -/
theorem sharpMenuConstant_two_thirty_three_bracket_frac :
    pairThirtyThreeWitnessValueFrac ≤ sharpMenuConstant 2 33 ∧
      sharpMenuConstant 2 33 ≤ pairThirtyThreeCapFrac := by
  rw [← pairThirtyThreeWitnessValue_eq_frac, ← pairThirtyThreeCap_eq_frac]
  exact sharpMenuConstant_two_thirty_three_bracket

/-- The exact bracket has positive width below `10⁻³³`. -/
lemma pairThirtyThree_bracket_width_certificate_1e33 :
    0 < pairThirtyThreeCap - pairThirtyThreeWitnessValue ∧
      pairThirtyThreeCap - pairThirtyThreeWitnessValue < 1 / 1000000000000000000000000000000000 := by
  rw [pairThirtyThreeCap_eq_frac, pairThirtyThreeWitnessValue_eq_frac]
  constructor <;> norm_num [pairThirtyThreeCapFrac, pairThirtyThreeWitnessValueFrac]

/-- The exact bracket has positive width below `10⁻³⁰`. -/
lemma pairThirtyThree_bracket_width_certificate_1e30 :
    0 < pairThirtyThreeCap - pairThirtyThreeWitnessValue ∧
      pairThirtyThreeCap - pairThirtyThreeWitnessValue < 1 / 1000000000000000000000000000000 := by
  obtain ⟨hpos, hwidth⟩ := pairThirtyThree_bracket_width_certificate_1e33
  refine ⟨hpos, ?_⟩
  have h : (1 / 1000000000000000000000000000000000 : ℝ) ≤ 1 / 1000000000000000000000000000000 := by norm_num
  linarith

end SafeAgents.Rough.Cap4.TwoActionThirtyThreeM2

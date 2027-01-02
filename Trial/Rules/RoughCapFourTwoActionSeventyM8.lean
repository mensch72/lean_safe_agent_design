import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-seventy bracket

At exponent seventy the fixed-pair scalar value is `pairValue 69 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 70*w^69 - 69*w^70) / ((1 + w^69) * (1 + w^70))`.
The derivative numerator is `w^68 * Q w`, where
`Q w = 4761*w^140 - 4900*w^139 - 278*w^70 - 4900*w + 4761`.
With `y = w + 1/w - 2`, the identity `Q w = w^70 * pairSeventyShift y`
reduces the sign classification to a strictly increasing degree-seventy
polynomial and a strictly decreasing change of variables.
The compact rational bracket has width `10^-100`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionSeventyM8

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-seventy two-action first coefficient. -/
noncomputable def pairSeventyNum (w : ℝ) : ℝ := 1 + 70 * w ^69 - 69 * w ^70

/-- Denominator of the fixed exponent-seventy two-action first coefficient. -/
noncomputable def pairSeventyDen (w : ℝ) : ℝ := (1 + w ^69) * (1 + w ^70)

/-- The first coefficient at `pairU 69 w`, as a rational function. -/
noncomputable def pairSeventyU (w : ℝ) : ℝ := pairSeventyNum w / pairSeventyDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairSeventyCritical (w : ℝ) : ℝ :=
  4761 * w ^140 - 4900 * w ^139 - 278 * w ^70 - 4900 * w + 4761

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairSeventyY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-seventy polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-556`. -/
noncomputable def pairSeventyShift (y : ℝ) : ℝ :=
    4761 * y ^70 +
    661640 * y ^69 +
    44981790 * y ^68 +
    1993968900 * y ^67 +
    64811262425 * y ^66 +
    1646976955008 * y ^65 +
    34070481334890 * y ^64 +
    589890128563840 * y ^63 +
    8722250385030000 * y ^62 +
    111838388291280000 * y ^61 +
    1258482415883677600 * y ^60 +
    12547253901814054500 * y ^59 +
    111706501493363151375 * y ^58 +
    893786012848381730000 * y ^57 +
    6461799264930683056350 * y ^56 +
    42404562824314619695536 * y ^55 +
    253564697549375295260485 * y ^54 +
    1386165367567822705423560 * y ^53 +
    6947349788024680390262550 * y ^52 +
    32000348696818187280913500 * y ^51 +
    135745479171902750445635067 * y ^50 +
    531256705559850661426807200 * y ^49 +
    1921101507247484445525703950 * y ^48 +
    6427162782867592862507124000 * y ^47 +
    19914788651167945464568978500 * y ^46 +
    57200552560260691889998795104 * y ^45 +
    152404127098912294291666292760 * y ^44 +
    376875322050798619217376336360 * y ^43 +
    865303845466728367390144188350 * y ^42 +
    1845064121291851113217856191200 * y ^41 +
    3653988683877664592245619511132 * y ^40 +
    6720751174218514907282633196960 * y ^39 +
    11478562833844586354265258502635 * y ^38 +
    18198824760905143633390748727000 * y ^37 +
    26772889803488449321235518688250 * y ^36 +
    36525450792501729981360306374940 * y ^35 +
    46178307648144320243424544967175 * y ^34 +
    54057489269790566531205145732800 * y ^33 +
    58535577595667074672558724685750 * y ^32 +
    58564627510106611682321781124800 * y ^31 +
    54067771178901287509206130557288 * y ^30 +
    45993009725654345255938892748480 * y ^29 +
    35989796217576251544950710468080 * y ^28 +
    25858301761264590723869983619400 * y ^27 +
    17023937164321691813515801692750 * y ^26 +
    10246236904347489745122021240096 * y ^25 +
    5623494716767775509755589614300 * y ^24 +
    2806432145986186643809972888800 * y ^23 +
    1269518038066303835814388959750 * y ^22 +
    518718956488812624416547654000 * y ^21 +
    190690413689898555569220293748 * y ^20 +
    62794197584345992123835559720 * y ^19 +
    18431414071385179091068837170 * y ^18 +
    4795412173542642677076475200 * y ^17 +
    1098948623103522280163358900 * y ^16 +
    220233744266402848873141824 * y ^15 +
    38278270956064301400836520 * y ^14 +
    5715092888868295024989120 * y ^13 +
    724828192057051039958000 * y ^12 +
    77061857090811281598000 * y ^11 +
    6759983159991420018660 * y ^10 +
    479901658175094971200 * y ^9 +
    26915305608793816200 * y ^8 +
    1156404107789208000 * y ^7 +
    36539157572506225 * y ^6 +
    802190236934856 * y ^5 +
    11238655249710 * y ^4 +
    86976878660 * y ^3 +
    270226425 * y ^2 +
    (-556)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairSeventyLower : ℝ :=
  966065422447220268081355672771343711909894843751134067905821799849767572993495195282040754120831692362469 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairSeventyUpper : ℝ :=
  966065422447220268081355672771343711909894843751134067905821799849767572993495195282040754120831692362470 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSeventyDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairSeventyDen w := by
  unfold pairSeventyDen
  positivity

lemma pairSeventyNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 69 w = pairSeventyU w := by
  unfold pairU pairSeventyU pairSeventyNum pairSeventyDen
  norm_num [Real.rpow_natCast]
  have h69 : (1 + w ^ 69 : ℝ) ≠ 0 := by positivity
  have h70 : (1 + w ^ 70 : ℝ) ≠ 0 := by positivity
  field_simp [h69, h70]
  ring

lemma hasDerivAt_pairSeventyNum (w : ℝ) :
    HasDerivAt pairSeventyNum (4830 * w ^ 68 - 4830 * w ^ 69) w := by
  unfold pairSeventyNum
  convert (((hasDerivAt_pow 69 w).const_mul 70).sub
    ((hasDerivAt_pow 70 w).const_mul 69) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairSeventyDen (w : ℝ) :
    HasDerivAt pairSeventyDen (w ^ 68 * (69 + 70 * w + 139 * w ^ 70)) w := by
  unfold pairSeventyDen
  convert ((hasDerivAt_pow 69 w).add_const 1).mul
    ((hasDerivAt_pow 70 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Derivative of the rational first coefficient. -/
lemma hasDerivAt_pairSeventyU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairSeventyU
      (w ^ 68 * pairSeventyCritical w / (pairSeventyDen w) ^ 2) w := by
  have hD := (pairSeventyDen_pos hw).ne'
  unfold pairSeventyU
  convert (hasDerivAt_pairSeventyNum w).div (hasDerivAt_pairSeventyDen w) hD using 1
  unfold pairSeventyCritical pairSeventyNum pairSeventyDen
  field_simp [hD]
  ring

lemma continuousOn_pairSeventyU : ContinuousOn pairSeventyU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairSeventyU hw.1).continuousAt.continuousWithinAt

lemma pairSeventyCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairSeventyCritical w = w ^ 70 * pairSeventyShift (pairSeventyY w) := by
  unfold pairSeventyCritical pairSeventyShift pairSeventyY
  field_simp [hw]
  ring

lemma pairSeventyY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairSeventyY w = (1 - w) ^ 2 / w := by
  unfold pairSeventyY
  field_simp [hw]
  ring

lemma pairSeventyY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairSeventyY w := by
  rw [pairSeventyY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairSeventyShift : StrictMonoOn pairSeventyShift (Ici 0) := by
  intro a ha b hb hab
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  have h2 : a ^2 < b ^2 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h3 : a ^3 < b ^3 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h4 : a ^4 < b ^4 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h5 : a ^5 < b ^5 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h6 : a ^6 < b ^6 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h7 : a ^7 < b ^7 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h8 : a ^8 < b ^8 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h9 : a ^9 < b ^9 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h10 : a ^10 < b ^10 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h11 : a ^11 < b ^11 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h12 : a ^12 < b ^12 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h13 : a ^13 < b ^13 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h14 : a ^14 < b ^14 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h15 : a ^15 < b ^15 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h16 : a ^16 < b ^16 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h17 : a ^17 < b ^17 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h18 : a ^18 < b ^18 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h19 : a ^19 < b ^19 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h20 : a ^20 < b ^20 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h21 : a ^21 < b ^21 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h22 : a ^22 < b ^22 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h23 : a ^23 < b ^23 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h24 : a ^24 < b ^24 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h25 : a ^25 < b ^25 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h26 : a ^26 < b ^26 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h27 : a ^27 < b ^27 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h28 : a ^28 < b ^28 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h29 : a ^29 < b ^29 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h30 : a ^30 < b ^30 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h31 : a ^31 < b ^31 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h32 : a ^32 < b ^32 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h33 : a ^33 < b ^33 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h34 : a ^34 < b ^34 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h35 : a ^35 < b ^35 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h36 : a ^36 < b ^36 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h37 : a ^37 < b ^37 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h38 : a ^38 < b ^38 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h39 : a ^39 < b ^39 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h40 : a ^40 < b ^40 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h41 : a ^41 < b ^41 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h42 : a ^42 < b ^42 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h43 : a ^43 < b ^43 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h44 : a ^44 < b ^44 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h45 : a ^45 < b ^45 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h46 : a ^46 < b ^46 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h47 : a ^47 < b ^47 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h48 : a ^48 < b ^48 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h49 : a ^49 < b ^49 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h50 : a ^50 < b ^50 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h51 : a ^51 < b ^51 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h52 : a ^52 < b ^52 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h53 : a ^53 < b ^53 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h54 : a ^54 < b ^54 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h55 : a ^55 < b ^55 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h56 : a ^56 < b ^56 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h57 : a ^57 < b ^57 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h58 : a ^58 < b ^58 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h59 : a ^59 < b ^59 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h60 : a ^60 < b ^60 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h61 : a ^61 < b ^61 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h62 : a ^62 < b ^62 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h63 : a ^63 < b ^63 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h64 : a ^64 < b ^64 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h65 : a ^65 < b ^65 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h66 : a ^66 < b ^66 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h67 : a ^67 < b ^67 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h68 : a ^68 < b ^68 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h69 : a ^69 < b ^69 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h70 : a ^70 < b ^70 := pow_lt_pow_left₀ hab ha (by norm_num)
  unfold pairSeventyShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70]
lemma strictAntiOn_pairSeventyY : StrictAntiOn pairSeventyY (Ioc 0 1) := by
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
  have hdiff : 0 < pairSeventyY a - pairSeventyY b := by
    rw [show pairSeventyY a - pairSeventyY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairSeventyY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairSeventyShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairSeventyCritical r = 0) : pairSeventyShift (pairSeventyY r) = 0 := by
  have hmul : r ^ 70 * pairSeventyShift (pairSeventyY r) = 0 := by
    rw [← pairSeventyCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 70 hr.ne')

lemma pairSeventyCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSeventyCritical r₀ = 0) : 0 < pairSeventyCritical w := by
  have hy : pairSeventyY r₀ < pairSeventyY w :=
    strictAntiOn_pairSeventyY hw hr₀ h
  have hs : pairSeventyShift (pairSeventyY r₀) <
      pairSeventyShift (pairSeventyY w) :=
    strictMonoOn_pairSeventyShift (pairSeventyY_nonneg hr₀.1)
      (pairSeventyY_nonneg hw.1) hy
  rw [pairSeventyShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSeventyCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 70) hs

lemma pairSeventyCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSeventyCritical r₀ = 0) : pairSeventyCritical w < 0 := by
  have hy : pairSeventyY w < pairSeventyY r₀ :=
    strictAntiOn_pairSeventyY hr₀ hw h
  have hs : pairSeventyShift (pairSeventyY w) <
      pairSeventyShift (pairSeventyY r₀) :=
    strictMonoOn_pairSeventyShift (pairSeventyY_nonneg hw.1)
      (pairSeventyY_nonneg hr₀.1) hy
  rw [pairSeventyShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSeventyCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 70) hs

lemma deriv_pairSeventyU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSeventyCritical r₀ = 0) : 0 < deriv pairSeventyU w := by
  rw [(hasDerivAt_pairSeventyU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 68)
      (pairSeventyCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairSeventyDen_pos hw.1.le))

lemma deriv_pairSeventyU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSeventyCritical r₀ = 0) : deriv pairSeventyU w < 0 := by
  rw [(hasDerivAt_pairSeventyU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 68)
      (pairSeventyCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairSeventyDen_pos hw.1.le))

/-- The unique critical point lies between the two rational endpoints. -/
lemma exists_pairSeventyCritical_root :
    ∃ r ∈ Ioo pairSeventyLower pairSeventyUpper, pairSeventyCritical r = 0 := by
  have hcont : ContinuousOn pairSeventyCritical (Icc pairSeventyLower pairSeventyUpper) := by
    unfold pairSeventyCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairSeventyCritical pairSeventyLower := by
    norm_num [pairSeventyCritical, pairSeventyLower]
  have hupneg : pairSeventyCritical pairSeventyUpper < 0 := by
    norm_num [pairSeventyCritical, pairSeventyUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairSeventyCritical pairSeventyLower)
      (-pairSeventyCritical pairSeventyUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairSeventyLower, pairSeventyUpper] : pairSeventyLower ≤ pairSeventyUpper)
    hcont.neg hzero
  have hroot : pairSeventyCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairSeventyLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairSeventyUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the rational interval. -/
theorem exists_pairSeventy_unique_maximizer :
    ∃ r₀ ∈ Ioo pairSeventyLower pairSeventyUpper,
      pairSeventyCritical r₀ = 0 ∧
      IsMaxOn pairSeventyU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairSeventyU w < pairSeventyU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairSeventyCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairSeventyLower] : (0 : ℝ) < pairSeventyLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairSeventyUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairSeventyU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairSeventyU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSeventyU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairSeventyU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairSeventyU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSeventyU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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

/-- Rational upper value for the first coefficient at the maximizer. -/
noncomputable def pairSeventyCapU : ℝ :=
  pairSeventyNum pairSeventyUpper / pairSeventyDen pairSeventyLower

/-- Rational lower witness for the absolute coefficient sum. -/
noncomputable def pairSeventyWitnessValue : ℝ :=
  2 * pairSeventyU pairSeventyLower - 1

/-- Rational upper cap for the absolute coefficient sum. -/
noncomputable def pairSeventyCap : ℝ := 2 * pairSeventyCapU - 1

lemma monotoneOn_pairSeventyNum : MonotoneOn pairSeventyNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairSeventyNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairSeventyNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairSeventyNum w).deriv]
    have hw68 : w ^ 69 = w ^ 68 * w := by rw [pow_succ]
    rw [hw68]
    have hfac : (4830 : ℝ) * w ^ 68 - 4830 * (w ^ 68 * w) =
        4830 * (w ^ 68 * (1 - w)) := by ring
    rw [hfac]
    exact mul_nonneg (by norm_num)
      (mul_nonneg (pow_nonneg hw.1.le 68) (sub_nonneg.mpr hw.2.le))

lemma pairSeventyDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairSeventyDen a ≤ pairSeventyDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairSeventyDen
  gcongr

/-- Value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairSeventy_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairSeventyLower pairSeventyUpper,
      pairSeventyCritical r₀ = 0 ∧
      IsMaxOn pairSeventyU (Icc 0 1) r₀ ∧
      pairSeventyWitnessValue < 2 * pairSeventyU r₀ - 1 ∧
      2 * pairSeventyU r₀ - 1 ≤ pairSeventyCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairSeventy_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairSeventyLower] : (0 : ℝ) ≤ pairSeventyLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairSeventyUpper] : pairSeventyUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairSeventyLower
      (by constructor <;> norm_num [pairSeventyLower]) (ne_of_lt hr₀.1)
    dsimp [pairSeventyWitnessValue]
    linarith
  · have hN : pairSeventyNum r₀ ≤ pairSeventyNum pairSeventyUpper :=
      monotoneOn_pairSeventyNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairSeventyUpper]) hr₀.2.le
    have hD : pairSeventyDen pairSeventyLower ≤ pairSeventyDen r₀ :=
      pairSeventyDen_mono (by norm_num [pairSeventyLower]) hr₀.1.le
    have hDr : 0 < pairSeventyDen r₀ := pairSeventyDen_pos hr₀0
    have hDl : 0 < pairSeventyDen pairSeventyLower :=
      pairSeventyDen_pos (by norm_num [pairSeventyLower])
    have hU0 : (0 : ℝ) ≤ pairSeventyUpper := by norm_num [pairSeventyUpper]
    have hU1 : pairSeventyUpper ≤ 1 := by norm_num [pairSeventyUpper]
    have hNu : 0 ≤ pairSeventyNum pairSeventyUpper := by
      have hw69 : 0 ≤ pairSeventyUpper ^ 69 := pow_nonneg hU0 69
      have hlin : 0 ≤ 70 - 69 * pairSeventyUpper := by nlinarith
      have hprod : 0 ≤ pairSeventyUpper ^ 69 * (70 - 69 * pairSeventyUpper) :=
        mul_nonneg hw69 hlin
      have hid : pairSeventyNum pairSeventyUpper =
          1 + pairSeventyUpper ^ 69 * (70 - 69 * pairSeventyUpper) := by
        unfold pairSeventyNum
        ring
      linarith

    have hvalue : pairSeventyU r₀ ≤ pairSeventyCapU := by
      unfold pairSeventyU pairSeventyCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairSeventyCap]
    linarith

lemma pairSeventyU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairSeventyU w ≤ pairSeventyCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairSeventy_maximizer_value_bounds
  have h := hmax hw
  change pairSeventyU w ≤ pairSeventyU r₀ at h
  dsimp [pairSeventyCap] at hup
  dsimp [pairSeventyCapU] at hup ⊢
  linarith

lemma one_le_pairSeventyCap : (1 : ℝ) ≤ pairSeventyCap := by
  norm_num [pairSeventyCap, pairSeventyCapU, pairSeventyNum, pairSeventyDen,
    pairSeventyLower, pairSeventyUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_seventy_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairSeventyU w) : pairValue 69 w = 2 * pairSeventyU w - 1 := by
  have hlower := pairU_lower (s := 69) (w := w) (by norm_num) hw hw1
  rw [pairSeventyNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSeventyNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSeventyU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairSeventyU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_seventy_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairSeventyU w ≤ 1) : pairValue 69 w = 1 := by
  have hlower := pairU_lower (s := 69) (w := w) (by norm_num) hw hw1
  rw [pairSeventyNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSeventyNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSeventyU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-seventy two-action scalar value is at most the cap. -/
lemma pairValue_seventy_le_pairSeventyCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 69 w ≤ pairSeventyCap := by
  have huCap : pairSeventyU w ≤ pairSeventyCapU :=
    pairSeventyU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairSeventyU w
  · rw [pairValue_seventy_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairSeventyCap]
    linarith
  · rw [pairValue_seventy_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairSeventyCap

lemma one_le_pairSeventyU_lower : 1 ≤ pairSeventyU pairSeventyLower := by
  have hL0 : (0 : ℝ) ≤ pairSeventyLower := by norm_num [pairSeventyLower]
  have hLle : pairSeventyLower ≤ 29 / 30 := by norm_num [pairSeventyLower]
  have hL70 : pairSeventyLower ^ 70 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 69 - 70 * pairSeventyLower - pairSeventyLower ^ 70 := by
    nlinarith [hLle, hL70]
  have hnon : 0 ≤ pairSeventyLower ^ 69 *
      (69 - 70 * pairSeventyLower - pairSeventyLower ^ 70) :=
    mul_nonneg (pow_nonneg hL0 69) hpos
  have hden : 0 < pairSeventyDen pairSeventyLower := pairSeventyDen_pos hL0
  rw [pairSeventyU, le_div_iff₀ hden]
  unfold pairSeventyNum pairSeventyDen
  have hid : (1 + 70 * pairSeventyLower ^ 69 - 69 * pairSeventyLower ^ 70) -
      (1 + pairSeventyLower ^ 69) * (1 + pairSeventyLower ^ 70) =
      pairSeventyLower ^ 69 *
        (69 - 70 * pairSeventyLower - pairSeventyLower ^ 70) := by ring
  nlinarith

/-- Evaluation of the rational witness. -/
lemma pairValue_seventy_lower_eq_witness :
    pairValue 69 pairSeventyLower = pairSeventyWitnessValue := by
  rw [pairValue_seventy_eq_two_mul_sub_one
    (by norm_num [pairSeventyLower]) (by norm_num [pairSeventyLower])
    one_le_pairSeventyU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairSeventyWitnessValue_le_sharpMenuConstant :
    pairSeventyWitnessValue ≤ sharpMenuConstant 2 70 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 70) (w := pairSeventyLower)
    (by norm_num) (by norm_num [pairSeventyLower]) (by norm_num [pairSeventyLower])
  have hsub : (70 : ℝ) - 1 = 69 := by norm_num
  rw [hsub, pairValue_seventy_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_seventy_le_pairSeventyCap :
    sharpMenuConstant 2 70 ≤ pairSeventyCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 70)]
  apply csSup_le (fixedPairValueSet_nonempty 70)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (70 : ℝ) - 1 = 69 := by norm_num
  rw [hsub]
  exact pairValue_seventy_le_pairSeventyCap hw hw1

/-- The cap is universally admissible for two-action exponent-seventy menus. -/
lemma universalMenuBound_two_seventy_pairSeventyCap :
    UniversalMenuBound 2 70 pairSeventyCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_seventy_le_pairSeventyCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_seventy_pairSeventyCap :
    MenuMeanBound (Fin 2) 2 70 pairSeventyCap :=
  universalMenuBound_two_seventy_pairSeventyCap (Fin 2)

/-- Tight rational bracket for the two-action exponent-seventy sharp constant. -/
theorem sharpMenuConstant_two_seventy_bracket :
    pairSeventyWitnessValue ≤ sharpMenuConstant 2 70 ∧
      sharpMenuConstant 2 70 ≤ pairSeventyCap :=
  ⟨pairSeventyWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_seventy_le_pairSeventyCap⟩

/-- A compact rational lower endpoint for the sharp constant. -/
noncomputable def pairSeventyCompactWitness : ℝ :=
  11996695493559765101719107841604450051339308757629065752236501343021628621084018486849470470337034195 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- A compact rational upper cap for the sharp constant. -/
noncomputable def pairSeventyCompactCap : ℝ :=
  11996695493559765101719107841604450051339308757629065752236501343021628621084018486849470470337034196 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSeventyCompactWitness_le_witness :
    pairSeventyCompactWitness ≤ pairSeventyWitnessValue := by
  norm_num [pairSeventyCompactWitness, pairSeventyWitnessValue, pairSeventyU,
    pairSeventyNum, pairSeventyDen, pairSeventyLower]

lemma pairSeventyCap_le_compactCap :
    pairSeventyCap ≤ pairSeventyCompactCap := by
  norm_num [pairSeventyCompactCap, pairSeventyCap, pairSeventyCapU,
    pairSeventyNum, pairSeventyDen, pairSeventyLower, pairSeventyUpper]

/-- The sharp constant bracketed by compact rational endpoints. -/
theorem sharpMenuConstant_two_seventy_compact_bracket :
    pairSeventyCompactWitness ≤ sharpMenuConstant 2 70 ∧
      sharpMenuConstant 2 70 ≤ pairSeventyCompactCap := by
  constructor
  · exact pairSeventyCompactWitness_le_witness.trans
      pairSeventyWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_seventy_le_pairSeventyCap.trans
      pairSeventyCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_seventy_compactCap :
    UniversalMenuBound 2 70 pairSeventyCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_seventy_le_pairSeventyCap.trans
      pairSeventyCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_seventy_compactCap :
    MenuMeanBound (Fin 2) 2 70 pairSeventyCompactCap :=
  universalMenuBound_two_seventy_compactCap (Fin 2)

/-- The compact rational bracket has width `10⁻^100`. -/
lemma pairSeventy_compact_bracket_width :
    pairSeventyCompactCap - pairSeventyCompactWitness =
      1 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [pairSeventyCompactCap, pairSeventyCompactWitness]

/-- The compact rational bracket has positive width below `10⁻^99`. -/
lemma pairSeventy_compact_bracket_width_certificate :
    0 < pairSeventyCompactCap - pairSeventyCompactWitness ∧
      pairSeventyCompactCap - pairSeventyCompactWitness <
        1 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [pairSeventy_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionSeventyM8

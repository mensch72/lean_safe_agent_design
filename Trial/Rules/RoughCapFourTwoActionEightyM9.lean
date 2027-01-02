import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# An explicit rational two-action exponent-eighty bracket

At exponent eighty the fixed-pair scalar value is `pairValue 79 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 80*w^79 - 79*w^80) / ((1 + w^79) * (1 + w^80))`.
The derivative numerator is `w^78 * Q w`, where
`Q w = 6241*w^160 - 6400*w^159 - 318*w^80 - 6400*w + 6241`.
With `y = w + 1/w - 2`, the identity `Q w = w^80 * pairEightyShift y`
reduces the sign classification to a strictly increasing degree-eighty
polynomial and a strictly decreasing change of variables.
The explicit rational endpoints of the compact bracket differ by exactly `10^-100`.
This is a finite rational bracket, not a claim of optimality beyond these inequalities.
-/

namespace SafeAgents.Rough.Cap4.TwoActionEightyM9

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-eighty two-action first coefficient. -/
noncomputable def pairEightyNum (w : ℝ) : ℝ := 1 + 80 * w ^79 - 79 * w ^80

/-- Denominator of the fixed exponent-eighty two-action first coefficient. -/
noncomputable def pairEightyDen (w : ℝ) : ℝ := (1 + w ^79) * (1 + w ^80)

/-- The first coefficient at `pairU 79 w`, as a rational function. -/
noncomputable def pairEightyU (w : ℝ) : ℝ := pairEightyNum w / pairEightyDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairEightyCritical (w : ℝ) : ℝ :=
  6241 * w ^160 - 6400 * w ^159 - 318 * w ^80 - 6400 * w + 6241

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairEightyY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-eighty polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-636`. -/
noncomputable def pairEightyShift (y : ℝ) : ℝ :=
    6241 * y ^80 +
    992160 * y ^79 +
    77375760 * y ^78 +
    3945828800 * y ^77 +
    147981141000 * y ^76 +
    4352177886912 * y ^75 +
    104527996104800 * y ^74 +
    2108044056988800 * y ^73 +
    36430024153078500 * y ^72 +
    547852832709582400 * y ^71 +
    7256649566052510624 * y ^70 +
    85483915872288984960 * y ^69 +
    902716479952482674960 * y ^68 +
    8601951164204428905600 * y ^67 +
    74374968556122828609600 * y ^66 +
    586252743599989038093312 * y ^65 +
    4229826036254537386882410 * y ^64 +
    28031740947725129240751360 * y ^63 +
    171150099872435229149520000 * y ^62 +
    965258716844958257730240000 * y ^61 +
    5040166675694551284389774400 * y ^60 +
    24414661470080214032956608000 * y ^59 +
    109906199383268103971826528000 * y ^58 +
    460494498963950982585774720000 * y ^57 +
    1798197516870309251939193380000 * y ^56 +
    6551860746841307839814571578880 * y ^55 +
    22296719088293628799386103084800 * y ^54 +
    70931357922964980354364938572800 * y ^53 +
    211091596226263588407789667824000 * y ^52 +
    588030680495068278728934030720000 * y ^51 +
    1534039852467955953311671528885760 * y ^50 +
    3749258033105521051132047762336000 * y ^49 +
    8587090933332056401056423081487875 * y ^48 +
    18433864421067126694355871844820000 * y ^47 +
    37093084013317631561599265601195600 * y ^46 +
    69963672154724983630738342401337536 * y ^45 +
    123683930772418935862359403349001640 * y ^44 +
    204896473543460931182643099327560640 * y ^43 +
    317992926975034050439890859894898400 * y ^42 +
    462173584921813091446095283549558400 * y ^41 +
    628784249427398212090407720903941748 * y ^40 +
    800335089422859385715819835767538240 * y ^39 +
    952445559634806344989294365957275040 * y ^38 +
    1058983879348611055678510608673968000 * y ^37 +
    1099155039901415746031708392522986000 * y ^36 +
    1064004116820859192349090349694431360 * y ^35 +
    959597674332190812464757434068507200 * y ^34 +
    805365571383892666775248202931955200 * y ^33 +
    628199883506615320913336726421269250 * y ^32 +
    454767238667545569559382431192272000 * y ^31 +
    305063982890391822496232087390250816 * y ^30 +
    189304221972401506559903616696226560 * y ^29 +
    108463037008963895954542702022816160 * y ^28 +
    57261184312842508788153023865004800 * y ^27 +
    27791600444877774411832511582832000 * y ^26 +
    12369788707101962138211997882685952 * y ^25 +
    5035234581926112217465947762723600 * y ^24 +
    1868867970641755295144179113081600 * y ^23 +
    630370982058700632234996943152000 * y ^22 +
    192520080396297271378307379571200 * y ^21 +
    53020808000050960647773239434432 * y ^20 +
    13107924571159435253732744302080 * y ^19 +
    2894224708087174568919928078080 * y ^18 +
    567495040801406778219593740800 * y ^17 +
    98179908888647985993377494425 * y ^16 +
    14877496722810073425815893536 * y ^15 +
    1958112087871595336381996880 * y ^14 +
    221684131946926482449676480 * y ^13 +
    21345635954273383289097000 * y ^12 +
    1724899875092798649624000 * y ^11 +
    115122530989339595267040 * y ^10 +
    6223724822300333788800 * y ^9 +
    266028467619877773300 * y ^8 +
    8717084453024712000 * y ^7 +
    210189370753908000 * y ^6 +
    3523174214541696 * y ^5 +
    37700421604560 * y ^4 +
    222914540160 * y ^3 +
    529236800 * y ^2 +
    (-636)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairEightyLower : ℝ :=
  9702699059167792635788684217024778388732829015760783538466057992464102202636709359141590886773345803815856784 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairEightyUpper : ℝ :=
  9702699059167792635788684217024778388732829015760783538466057992464102202636709359141590886773345803815856785 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairEightyDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairEightyDen w := by
  unfold pairEightyDen
  positivity

lemma pairEightyNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 79 w = pairEightyU w := by
  unfold pairU pairEightyU pairEightyNum pairEightyDen
  norm_num [Real.rpow_natCast]
  have h79 : (1 + w ^ 79 : ℝ) ≠ 0 := by positivity
  have h80 : (1 + w ^ 80 : ℝ) ≠ 0 := by positivity
  field_simp [h79, h80]
  ring

lemma hasDerivAt_pairEightyNum (w : ℝ) :
    HasDerivAt pairEightyNum (6320 * w ^ 78 - 6320 * w ^ 79) w := by
  unfold pairEightyNum
  convert (((hasDerivAt_pow 79 w).const_mul 80).sub
    ((hasDerivAt_pow 80 w).const_mul 79) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairEightyDen (w : ℝ) :
    HasDerivAt pairEightyDen (w ^ 78 * (79 + 80 * w + 159 * w ^ 80)) w := by
  unfold pairEightyDen
  convert ((hasDerivAt_pow 79 w).add_const 1).mul
    ((hasDerivAt_pow 80 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Derivative of the rational first coefficient. -/
lemma hasDerivAt_pairEightyU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairEightyU
      (w ^ 78 * pairEightyCritical w / (pairEightyDen w) ^ 2) w := by
  have hD := (pairEightyDen_pos hw).ne'
  unfold pairEightyU
  convert (hasDerivAt_pairEightyNum w).div (hasDerivAt_pairEightyDen w) hD using 1
  unfold pairEightyCritical pairEightyNum pairEightyDen
  field_simp [hD]
  ring

lemma continuousOn_pairEightyU : ContinuousOn pairEightyU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairEightyU hw.1).continuousAt.continuousWithinAt

lemma pairEightyCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairEightyCritical w = w ^ 80 * pairEightyShift (pairEightyY w) := by
  unfold pairEightyCritical pairEightyShift pairEightyY
  field_simp [hw]
  ring

lemma pairEightyY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairEightyY w = (1 - w) ^ 2 / w := by
  unfold pairEightyY
  field_simp [hw]
  ring

lemma pairEightyY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairEightyY w := by
  rw [pairEightyY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairEightyShift : StrictMonoOn pairEightyShift (Ici 0) := by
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
  have h71 : a ^71 < b ^71 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h72 : a ^72 < b ^72 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h73 : a ^73 < b ^73 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h74 : a ^74 < b ^74 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h75 : a ^75 < b ^75 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h76 : a ^76 < b ^76 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h77 : a ^77 < b ^77 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h78 : a ^78 < b ^78 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h79 : a ^79 < b ^79 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h80 : a ^80 < b ^80 := pow_lt_pow_left₀ hab ha (by norm_num)
  unfold pairEightyShift
  linarith [h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,h43,h44,h45,h46,h47,h48,h49,h50,h51,h52,h53,h54,h55,h56,h57,h58,h59,h60,h61,h62,h63,h64,h65,h66,h67,h68,h69,h70,h71,h72,h73,h74,h75,h76,h77,h78,h79,h80]

lemma strictAntiOn_pairEightyY : StrictAntiOn pairEightyY (Ioc 0 1) := by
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
  have hdiff : 0 < pairEightyY a - pairEightyY b := by
    rw [show pairEightyY a - pairEightyY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairEightyY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairEightyShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairEightyCritical r = 0) : pairEightyShift (pairEightyY r) = 0 := by
  have hmul : r ^ 80 * pairEightyShift (pairEightyY r) = 0 := by
    rw [← pairEightyCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 80 hr.ne')

lemma pairEightyCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairEightyCritical r₀ = 0) : 0 < pairEightyCritical w := by
  have hy : pairEightyY r₀ < pairEightyY w :=
    strictAntiOn_pairEightyY hw hr₀ h
  have hs : pairEightyShift (pairEightyY r₀) <
      pairEightyShift (pairEightyY w) :=
    strictMonoOn_pairEightyShift (pairEightyY_nonneg hr₀.1)
      (pairEightyY_nonneg hw.1) hy
  rw [pairEightyShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairEightyCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 80) hs

lemma pairEightyCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairEightyCritical r₀ = 0) : pairEightyCritical w < 0 := by
  have hy : pairEightyY w < pairEightyY r₀ :=
    strictAntiOn_pairEightyY hr₀ hw h
  have hs : pairEightyShift (pairEightyY w) <
      pairEightyShift (pairEightyY r₀) :=
    strictMonoOn_pairEightyShift (pairEightyY_nonneg hw.1)
      (pairEightyY_nonneg hr₀.1) hy
  rw [pairEightyShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairEightyCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 80) hs

lemma deriv_pairEightyU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairEightyCritical r₀ = 0) : 0 < deriv pairEightyU w := by
  rw [(hasDerivAt_pairEightyU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 78)
      (pairEightyCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairEightyDen_pos hw.1.le))

lemma deriv_pairEightyU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairEightyCritical r₀ = 0) : deriv pairEightyU w < 0 := by
  rw [(hasDerivAt_pairEightyU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 78)
      (pairEightyCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairEightyDen_pos hw.1.le))

/-- The unique critical point lies between the two rational endpoints. -/
lemma exists_pairEightyCritical_root :
    ∃ r ∈ Ioo pairEightyLower pairEightyUpper, pairEightyCritical r = 0 := by
  have hcont : ContinuousOn pairEightyCritical (Icc pairEightyLower pairEightyUpper) := by
    unfold pairEightyCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairEightyCritical pairEightyLower := by
    norm_num [pairEightyCritical, pairEightyLower]
  have hupneg : pairEightyCritical pairEightyUpper < 0 := by
    norm_num [pairEightyCritical, pairEightyUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairEightyCritical pairEightyLower)
      (-pairEightyCritical pairEightyUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairEightyLower, pairEightyUpper] : pairEightyLower ≤ pairEightyUpper)
    hcont.neg hzero
  have hroot : pairEightyCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairEightyLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairEightyUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the rational interval. -/
theorem exists_pairEighty_unique_maximizer :
    ∃ r₀ ∈ Ioo pairEightyLower pairEightyUpper,
      pairEightyCritical r₀ = 0 ∧
      IsMaxOn pairEightyU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairEightyU w < pairEightyU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairEightyCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairEightyLower] : (0 : ℝ) < pairEightyLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairEightyUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairEightyU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairEightyU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairEightyU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairEightyU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairEightyU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairEightyU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairEightyCapU : ℝ :=
  pairEightyNum pairEightyUpper / pairEightyDen pairEightyLower

/-- Rational lower witness for the absolute coefficient sum. -/
noncomputable def pairEightyWitnessValue : ℝ :=
  2 * pairEightyU pairEightyLower - 1

/-- Rational upper cap for the absolute coefficient sum. -/
noncomputable def pairEightyCap : ℝ := 2 * pairEightyCapU - 1

lemma monotoneOn_pairEightyNum : MonotoneOn pairEightyNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairEightyNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairEightyNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairEightyNum w).deriv]
    have hw79 : w ^ 79 = w ^ 78 * w := by rw [pow_succ]
    rw [hw79]
    have hfac : (6320 : ℝ) * w ^ 78 - 6320 * (w ^ 78 * w) =
        6320 * (w ^ 78 * (1 - w)) := by ring
    rw [hfac]
    exact mul_nonneg (by norm_num)
      (mul_nonneg (pow_nonneg hw.1.le 78) (sub_nonneg.mpr hw.2.le))

lemma pairEightyDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairEightyDen a ≤ pairEightyDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairEightyDen
  gcongr

/-- Value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairEighty_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairEightyLower pairEightyUpper,
      pairEightyCritical r₀ = 0 ∧
      IsMaxOn pairEightyU (Icc 0 1) r₀ ∧
      pairEightyWitnessValue < 2 * pairEightyU r₀ - 1 ∧
      2 * pairEightyU r₀ - 1 ≤ pairEightyCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairEighty_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairEightyLower] : (0 : ℝ) ≤ pairEightyLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairEightyUpper] : pairEightyUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairEightyLower
      (by constructor <;> norm_num [pairEightyLower]) (ne_of_lt hr₀.1)
    dsimp [pairEightyWitnessValue]
    linarith
  · have hN : pairEightyNum r₀ ≤ pairEightyNum pairEightyUpper :=
      monotoneOn_pairEightyNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairEightyUpper]) hr₀.2.le
    have hD : pairEightyDen pairEightyLower ≤ pairEightyDen r₀ :=
      pairEightyDen_mono (by norm_num [pairEightyLower]) hr₀.1.le
    have hDr : 0 < pairEightyDen r₀ := pairEightyDen_pos hr₀0
    have hDl : 0 < pairEightyDen pairEightyLower :=
      pairEightyDen_pos (by norm_num [pairEightyLower])
    have hU0 : (0 : ℝ) ≤ pairEightyUpper := by norm_num [pairEightyUpper]
    have hU1 : pairEightyUpper ≤ 1 := by norm_num [pairEightyUpper]
    have hNu : 0 ≤ pairEightyNum pairEightyUpper := by
      have hw79 : 0 ≤ pairEightyUpper ^ 79 := pow_nonneg hU0 79
      have hlin : 0 ≤ 80 - 79 * pairEightyUpper := by nlinarith
      have hprod : 0 ≤ pairEightyUpper ^ 79 * (80 - 79 * pairEightyUpper) :=
        mul_nonneg hw79 hlin
      have hid : pairEightyNum pairEightyUpper =
          1 + pairEightyUpper ^ 79 * (80 - 79 * pairEightyUpper) := by
        unfold pairEightyNum
        ring
      linarith

    have hvalue : pairEightyU r₀ ≤ pairEightyCapU := by
      unfold pairEightyU pairEightyCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairEightyCap]
    linarith

lemma pairEightyU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairEightyU w ≤ pairEightyCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairEighty_maximizer_value_bounds
  have h := hmax hw
  change pairEightyU w ≤ pairEightyU r₀ at h
  dsimp [pairEightyCap] at hup
  dsimp [pairEightyCapU] at hup ⊢
  linarith

lemma one_le_pairEightyCap : (1 : ℝ) ≤ pairEightyCap := by
  norm_num [pairEightyCap, pairEightyCapU, pairEightyNum, pairEightyDen,
    pairEightyLower, pairEightyUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_eighty_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairEightyU w) : pairValue 79 w = 2 * pairEightyU w - 1 := by
  have hlower := pairU_lower (s := 79) (w := w) (by norm_num) hw hw1
  rw [pairEightyNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairEightyNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairEightyU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairEightyU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_eighty_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairEightyU w ≤ 1) : pairValue 79 w = 1 := by
  have hlower := pairU_lower (s := 79) (w := w) (by norm_num) hw hw1
  rw [pairEightyNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairEightyNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairEightyU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-eighty two-action scalar value is at most the cap. -/
lemma pairValue_eighty_le_pairEightyCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 79 w ≤ pairEightyCap := by
  have huCap : pairEightyU w ≤ pairEightyCapU :=
    pairEightyU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairEightyU w
  · rw [pairValue_eighty_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairEightyCap]
    linarith
  · rw [pairValue_eighty_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairEightyCap

lemma one_le_pairEightyU_lower : 1 ≤ pairEightyU pairEightyLower := by
  have hL0 : (0 : ℝ) ≤ pairEightyLower := by norm_num [pairEightyLower]
  have hLle : pairEightyLower ≤ 39 / 40 := by norm_num [pairEightyLower]
  have hL80 : pairEightyLower ^ 80 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 79 - 80 * pairEightyLower - pairEightyLower ^ 80 := by
    nlinarith [hLle, hL80]
  have hnon : 0 ≤ pairEightyLower ^ 79 *
      (79 - 80 * pairEightyLower - pairEightyLower ^ 80) :=
    mul_nonneg (pow_nonneg hL0 79) hpos
  have hden : 0 < pairEightyDen pairEightyLower := pairEightyDen_pos hL0
  rw [pairEightyU, le_div_iff₀ hden]
  unfold pairEightyNum pairEightyDen
  have hid : (1 + 80 * pairEightyLower ^ 79 - 79 * pairEightyLower ^ 80) -
      (1 + pairEightyLower ^ 79) * (1 + pairEightyLower ^ 80) =
      pairEightyLower ^ 79 *
        (79 - 80 * pairEightyLower - pairEightyLower ^ 80) := by ring
  nlinarith

/-- Evaluation of the rational witness. -/
lemma pairValue_eighty_lower_eq_witness :
    pairValue 79 pairEightyLower = pairEightyWitnessValue := by
  rw [pairValue_eighty_eq_two_mul_sub_one
    (by norm_num [pairEightyLower]) (by norm_num [pairEightyLower])
    one_le_pairEightyU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairEightyWitnessValue_le_sharpMenuConstant :
    pairEightyWitnessValue ≤ sharpMenuConstant 2 80 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 80) (w := pairEightyLower)
    (by norm_num) (by norm_num [pairEightyLower]) (by norm_num [pairEightyLower])
  have hsub : (80 : ℝ) - 1 = 79 := by norm_num
  rw [hsub, pairValue_eighty_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_eighty_le_pairEightyCap :
    sharpMenuConstant 2 80 ≤ pairEightyCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 80)]
  apply csSup_le (fixedPairValueSet_nonempty 80)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (80 : ℝ) - 1 = 79 := by norm_num
  rw [hsub]
  exact pairValue_eighty_le_pairEightyCap hw hw1

/-- The cap is universally admissible for two-action exponent-eighty menus. -/
lemma universalMenuBound_two_eighty_pairEightyCap :
    UniversalMenuBound 2 80 pairEightyCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_eighty_le_pairEightyCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_eighty_pairEightyCap :
    MenuMeanBound (Fin 2) 2 80 pairEightyCap :=
  universalMenuBound_two_eighty_pairEightyCap (Fin 2)

/-- Tight rational bracket for the two-action exponent-eighty sharp constant. -/
theorem sharpMenuConstant_two_eighty_bracket :
    pairEightyWitnessValue ≤ sharpMenuConstant 2 80 ∧
      sharpMenuConstant 2 80 ≤ pairEightyCap :=
  ⟨pairEightyWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_eighty_le_pairEightyCap⟩

/-- A compact rational lower endpoint for the sharp constant. -/
noncomputable def pairEightyCompactWitness : ℝ :=
  11996716925453065734353122198018968889493087094703436881489477621225744144481594984844134586437105055 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- A compact rational upper cap for the sharp constant. -/
noncomputable def pairEightyCompactCap : ℝ :=
  11996716925453065734353122198018968889493087094703436881489477621225744144481594984844134586437105056 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairEightyCompactWitness_le_witness :
    pairEightyCompactWitness ≤ pairEightyWitnessValue := by
  norm_num [pairEightyCompactWitness, pairEightyWitnessValue, pairEightyU,
    pairEightyNum, pairEightyDen, pairEightyLower]

lemma pairEightyCap_le_compactCap :
    pairEightyCap ≤ pairEightyCompactCap := by
  norm_num [pairEightyCompactCap, pairEightyCap, pairEightyCapU,
    pairEightyNum, pairEightyDen, pairEightyLower, pairEightyUpper]

/-- The sharp constant bracketed by compact rational endpoints. -/
theorem sharpMenuConstant_two_eighty_compact_bracket :
    pairEightyCompactWitness ≤ sharpMenuConstant 2 80 ∧
      sharpMenuConstant 2 80 ≤ pairEightyCompactCap := by
  constructor
  · exact pairEightyCompactWitness_le_witness.trans
      pairEightyWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_eighty_le_pairEightyCap.trans
      pairEightyCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_eighty_compactCap :
    UniversalMenuBound 2 80 pairEightyCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_eighty_le_pairEightyCap.trans
      pairEightyCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_eighty_compactCap :
    MenuMeanBound (Fin 2) 2 80 pairEightyCompactCap :=
  universalMenuBound_two_eighty_compactCap (Fin 2)

/-- The compact rational bracket has width `10⁻^100`. -/
lemma pairEighty_compact_bracket_width :
    pairEightyCompactCap - pairEightyCompactWitness =
      1 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [pairEightyCompactCap, pairEightyCompactWitness]

/-- The compact rational bracket has positive width below `10⁻^99`. -/
lemma pairEighty_compact_bracket_width_certificate :
    0 < pairEightyCompactCap - pairEightyCompactWitness ∧
      pairEightyCompactCap - pairEightyCompactWitness <
        1 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [pairEighty_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionEightyM9

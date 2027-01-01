import Trial.Rules.RoughCapFourTwoActionThirtyFiveTight
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-thirty-six bracket

At exponent thirty-six the fixed-pair scalar value is `pairValue 35 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 36*w^35 - 35*w^36) / ((1 + w^35) * (1 + w^36))`.
The derivative numerator is `w^34 * Q w`, where
`Q w = 1225*w^72 - 1296*w^71 - 142*w^36 - 1296*w + 1225`.
With `y = w + 1/w - 2`, the identity `Q w = w^36 * pairThirtySixShift y`
reduces the sign classification to a strictly increasing degree-thirty-six
polynomial and a strictly decreasing change of variables.
The exact rational bracket has width below `10^-36`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionThirtySixM2

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-thirty-six two-action first coefficient. -/
noncomputable def pairThirtySixNum (w : ℝ) : ℝ := 1 + 36 * w ^ 35 - 35 * w ^ 36

/-- Denominator of the fixed exponent-thirty-six two-action first coefficient. -/
noncomputable def pairThirtySixDen (w : ℝ) : ℝ := (1 + w ^ 35) * (1 + w ^ 36)

/-- The first coefficient at `pairU 35 w`, as a rational function. -/
noncomputable def pairThirtySixU (w : ℝ) : ℝ := pairThirtySixNum w / pairThirtySixDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairThirtySixCritical (w : ℝ) : ℝ :=
  1225 * w ^ 72 - 1296 * w ^ 71 - 142 * w ^ 36 - 1296 * w + 1225

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairThirtySixY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-thirty-six polynomial after using the palindromic critical
polynomial. -/
noncomputable def pairThirtySixShift (y : ℝ) : ℝ :=
    1225 * y ^36 +
    86904 * y ^35 +
    2952180 * y ^34 +
    63934080 * y ^33 +
    991440450 * y ^32 +
    11722838400 * y ^31 +
    109892091456 * y ^30 +
    838400870160 * y ^29 +
    5303099381535 * y ^28 +
    28187455095800 * y ^27 +
    127163455996500 * y ^26 +
    490527251349408 * y ^25 +
    1626719080363650 * y ^24 +
    4655594590970400 * y ^23 +
    11527608616398000 * y ^22 +
    24728158165788000 * y ^21 +
    45969084026605215 * y ^20 +
    74005955708466600 * y ^19 +
    103010153351023100 * y ^18 +
    123641622502776000 * y ^17 +
    127505423205987750 * y ^16 +
    112431448729190976 * y ^15 +
    84256538903203680 * y ^14 +
    53259150009048480 * y ^13 +
    28132603617368250 * y ^12 +
    12276045214851600 * y ^11 +
    4362717607124184 * y ^10 +
    1240428500342080 * y ^9 +
    275851105453980 * y ^8 +
    46589912251200 * y ^7 +
    5744826578400 * y ^6 +
    489236844096 * y ^5 +
    26461127385 * y ^4 +
    787784760 * y ^3 +
    9393300 * y ^2 +
    (-284)
/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairThirtySixLower : ℝ :=
  93464173081530575550463129808540631248 / 100000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairThirtySixUpper : ℝ :=
  93464173081530575550463129808540631249 / 100000000000000000000000000000000000000

lemma pairThirtySixDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairThirtySixDen w := by
  unfold pairThirtySixDen
  positivity

lemma pairThirtySixNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 35 w = pairThirtySixU w := by
  unfold pairU pairThirtySixU pairThirtySixNum pairThirtySixDen
  norm_num [Real.rpow_natCast]
  have h₄₃ : (1 + w ^ 35 : ℝ) ≠ 0 := by positivity
  have h₄₄ : (1 + w ^ 36 : ℝ) ≠ 0 := by positivity
  field_simp [h₄₃, h₄₄]
  ring

lemma hasDerivAt_pairThirtySixNum (w : ℝ) :
    HasDerivAt pairThirtySixNum (1260 * w ^ 34 - 1260 * w ^ 35) w := by
  unfold pairThirtySixNum
  convert (((hasDerivAt_pow 35 w).const_mul 36).sub
    ((hasDerivAt_pow 36 w).const_mul 35) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairThirtySixDen (w : ℝ) :
    HasDerivAt pairThirtySixDen (w ^ 34 * (35 + 36 * w + 71 * w ^ 36)) w := by
  unfold pairThirtySixDen
  convert ((hasDerivAt_pow 35 w).add_const 1).mul
    ((hasDerivAt_pow 36 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairThirtySixU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairThirtySixU (w ^ 34 * pairThirtySixCritical w / (pairThirtySixDen w) ^ 2) w := by
  have hD := (pairThirtySixDen_pos hw).ne'
  unfold pairThirtySixU
  convert (hasDerivAt_pairThirtySixNum w).div (hasDerivAt_pairThirtySixDen w) hD using 1
  unfold pairThirtySixCritical pairThirtySixNum pairThirtySixDen
  field_simp [hD]
  ring

lemma continuousOn_pairThirtySixU : ContinuousOn pairThirtySixU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairThirtySixU hw.1).continuousAt.continuousWithinAt

lemma pairThirtySixCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairThirtySixCritical w = w ^ 36 * pairThirtySixShift (pairThirtySixY w) := by
  unfold pairThirtySixCritical pairThirtySixShift pairThirtySixY
  field_simp [hw]
  ring

lemma pairThirtySixY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairThirtySixY w = (1 - w) ^ 2 / w := by
  unfold pairThirtySixY
  field_simp [hw]
  ring

lemma pairThirtySixY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairThirtySixY w := by
  rw [pairThirtySixY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairThirtySixShift : StrictMonoOn pairThirtySixShift (Ici 0) := by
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
  unfold pairThirtySixShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36]
/-- The change of variables is strictly decreasing on `0 < w ≤ 1`. -/
lemma strictAntiOn_pairThirtySixY : StrictAntiOn pairThirtySixY (Ioc 0 1) := by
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
  have hdiff : 0 < pairThirtySixY a - pairThirtySixY b := by
    rw [show pairThirtySixY a - pairThirtySixY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairThirtySixY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairThirtySixShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairThirtySixCritical r = 0) : pairThirtySixShift (pairThirtySixY r) = 0 := by
  have hmul : r ^ 36 * pairThirtySixShift (pairThirtySixY r) = 0 := by
    rw [← pairThirtySixCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 36 hr.ne')

lemma pairThirtySixCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairThirtySixCritical r₀ = 0) : 0 < pairThirtySixCritical w := by
  have hy : pairThirtySixY r₀ < pairThirtySixY w :=
    strictAntiOn_pairThirtySixY hw hr₀ h
  have hs : pairThirtySixShift (pairThirtySixY r₀) < pairThirtySixShift (pairThirtySixY w) :=
    strictMonoOn_pairThirtySixShift (pairThirtySixY_nonneg hr₀.1) (pairThirtySixY_nonneg hw.1) hy
  rw [pairThirtySixShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairThirtySixCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 36) hs

lemma pairThirtySixCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairThirtySixCritical r₀ = 0) : pairThirtySixCritical w < 0 := by
  have hy : pairThirtySixY w < pairThirtySixY r₀ :=
    strictAntiOn_pairThirtySixY hr₀ hw h
  have hs : pairThirtySixShift (pairThirtySixY w) < pairThirtySixShift (pairThirtySixY r₀) :=
    strictMonoOn_pairThirtySixShift (pairThirtySixY_nonneg hw.1) (pairThirtySixY_nonneg hr₀.1) hy
  rw [pairThirtySixShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairThirtySixCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 36) hs

lemma deriv_pairThirtySixU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairThirtySixCritical r₀ = 0) : 0 < deriv pairThirtySixU w := by
  rw [(hasDerivAt_pairThirtySixU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 34)
      (pairThirtySixCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairThirtySixDen_pos hw.1.le))

lemma deriv_pairThirtySixU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairThirtySixCritical r₀ = 0) : deriv pairThirtySixU w < 0 := by
  rw [(hasDerivAt_pairThirtySixU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 34)
      (pairThirtySixCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairThirtySixDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairThirtySixCritical_root :
    ∃ r ∈ Ioo pairThirtySixLower pairThirtySixUpper, pairThirtySixCritical r = 0 := by
  have hcont : ContinuousOn pairThirtySixCritical (Icc pairThirtySixLower pairThirtySixUpper) := by
    unfold pairThirtySixCritical
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (-pairThirtySixCritical pairThirtySixLower)
      (-pairThirtySixCritical pairThirtySixUpper) := by
    constructor <;> norm_num [pairThirtySixCritical, pairThirtySixLower, pairThirtySixUpper]
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairThirtySixLower, pairThirtySixUpper] : pairThirtySixLower ≤ pairThirtySixUpper)
    hcont.neg hzero
  have hroot : pairThirtySixCritical r = 0 := by
    dsimp at hreq
    linarith
  have hlowne : pairThirtySixCritical pairThirtySixLower ≠ 0 := by
    norm_num [pairThirtySixCritical, pairThirtySixLower]
  have hupne : pairThirtySixCritical pairThirtySixUpper ≠ 0 := by
    norm_num [pairThirtySixCritical, pairThirtySixUpper]
  have hrlow : r ≠ pairThirtySixLower := by
    intro h
    subst r
    exact hlowne hroot
  have hrhigh : r ≠ pairThirtySixUpper := by
    intro h
    subst r
    exact hupne hroot
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the exact rational interval. -/
theorem exists_pairThirtySix_unique_maximizer :
    ∃ r₀ ∈ Ioo pairThirtySixLower pairThirtySixUpper,
      pairThirtySixCritical r₀ = 0 ∧
      IsMaxOn pairThirtySixU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairThirtySixU w < pairThirtySixU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairThirtySixCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairThirtySixLower] : (0 : ℝ) < pairThirtySixLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairThirtySixUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairThirtySixU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairThirtySixU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairThirtySixU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairThirtySixU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairThirtySixU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairThirtySixU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairThirtySixCapU : ℝ :=
  pairThirtySixNum pairThirtySixUpper / pairThirtySixDen pairThirtySixLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairThirtySixWitnessValue : ℝ := 2 * pairThirtySixU pairThirtySixLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairThirtySixCap : ℝ := 2 * pairThirtySixCapU - 1

/-- The witness as an explicit rational fraction. -/
noncomputable def pairThirtySixWitnessValueFrac : ℝ :=
  459231094659774889388444389472302962222296903902199279912586091122769174484218232472624208811069200503366181863570971236605722648975597823204235230149223524589780214657122926621353807456935045827334593528042512768162846570522790337120153670490952829010334505255964680787072735044049752103450611768527186161992577295410950924847657350466693265658589550206272152371876432896216244675564987797113586462714754450903826740551497006194457997067812725021707364964891979767824613247996543070913359574995822913839055548482565899277409601750617535153164385095742667128136421721860724140116766983502875933773146558775985518847318117355365001639240663516489808839871603426014934268612118627483120028640579219225882973751941030874074696994034089958637578310026507936917209132412322848731373622103928156157035108802968045420098244615320086854578027230332371168404491349276880202237497213571492468193554141049150659449985365754382079580029201502521415115652496405825637100477890703419502698164946823656210022743442308178556198637286591362885335277727682203951721957294427873409505013199233956674338597082900460765881655224861001761145781146799708364343994777564101510805126962910464902044915071621636963149607739162602699307903968025862649357996945877475380828803843319749937598742923425831495294746978783259485081911793245878022498570015154353162353310390951562715710167191601999259505593694187410805398739203035051629366094868925010519548523941400854450349143819936290357844406833307480987139089747561941213540922289759874688584477141085137416782623167369198549875360977712050786599246400566434050304510486653949727556129482895331578028429812252589601962018050860985324038184992147109341771091507879282516490025073881093419497783712725940575368934084755489285649545479277766647820556800090616187157744138083282691877956901545708204198474637108751333235247479086022533420179764354825111256398857542578060559720593184732198680944594688342566983686034439715822156523778506091634740155170048534970727344870729910270794997692987322429239989553279236824029793512444547598375554186098007654002183694245186868678997207002123639963259112931064970048751573489148897449982772796334635520242819401848606779403192870518846399633770922169769119993444150851557954350623247678579405484673313861989174906591711618352069318596567847381423712257628747992334518881819445970135275125584893100147477502861665653431244667642181712710409674156433843632961767834175783304520051318548719356644221752183357598224303469492460727586583080851615116743777292760843343246128773886862904126967207276974134164582313000222029870748666304808980543012051933973403 / 382806209660179184405292826645869164642474657087123079488616916878334476653003046183268452688227065407741971486351938564912429462669344203253430942331306753378350052086817449211575769884562959622085585874888801995478988657322481737363939863825561317101055120034175674235060952400189629381367899606470574508352324194184660866824733017784631891127277258199104664164163636436828995816016995586223400311666363017692035119401198260120516078151727907278236234129388625937581138459655743593398357194254530846030231958178455421809253918333974033382110023010577419885766467643887834236892527463603952604831453332181888399186805759621621422928999203080433042951104174774304472397991252008938609562377236177107635130955968629778992831237601576037959882552501088975845265090413578568863225284231916398160116100860876295712442361394021802382697368522841728280513549288859669336505298853538425751669340008204088708376883393479171446926547431390854167634051782736816994019328606975941087025165765919820633756606667328163483165464747318586836130134110437247897939195616282405447108192439955395560604630375309856174503332870610952730779297183252265354024671765344830605848804992789291033054362287759636438835357717225364231184656606083886075611828115022599647858343059595082475255759444900693937595501249897158382475623847132772227861974864147879395710973523630266038260001086440783817544334335165467128578600150042644075630490977022255105451476058599145549650856180063709642155593166692519012860910252438058786459077710240125311415522858914862583217376832630801450124639022287949213400753599433565949695489513346050272443870517104668421971570187747410398037981949139014675961815007852890658228908492120717483509974926118906580502216287274059424631065915244510714350454520722233352179443199909383812842255861916717308122043098454291795801525362891248666764752520913977466579820235645174888743601142457421939440279406815267801319055405311657433016313965560284177843476221493908365259844829951465029272655129270089729205002307012677570760010446720763175970206487555452401624445813901992345997816305754813131321002792997876360036740887068935029951248426510851102550017227203665364479757180598151393220596807129481153600366229077830230880006555849148442045649376752321420594515326686138010825093408288381647930681403432152618576287742371252007665481118180554029864724874415106899852522497138334346568755332357818287289590325843566156367038232165824216695479948681451280643355778247816642401775696530507539272413416919148384883256222707239156656753871226113137095873032792723025865835417686999777970129251333695191019456987948066026597

/-- The cap as an explicit rational fraction. -/
noncomputable def pairThirtySixCapFrac : ℝ :=
  459231094659774889388444389472302962275522192466484290766068160053802202767080897259446409155783545517383138893152867464964889733091743700664022316827579124415967653000336936368080587517490813807424514351376509493152080137612219121718167436441562594673401441584248234763011086832721641280094496672296448341500233917542958848014939793097271648457833397370978623918030433634748742480820424913922391049256930045457029756408762980337493762523270986630605707356710110818703628065556977948892247531427998394150135980111666270349942598012367732254846171254503809273970747393445399984186302280802693323959853510507497495585708647181852450024685105374568182351221170301779040950417153059982959087104761032703344983227172380144522229059158421290722705776049054057298530882175009063471350403684302538711471415970826763037181511807782395136301440333652206808849508222220246990483855450408912588603423171214378346428194452878461335668206828385109466052956121400403311265828026869724428075228513613846685909611232939141264273396557498008241360175916505218375279966798216637544860858987459952105643666020989954099445824999522912817606178862586141319039773233466404264094099923980257500543048863954540970875080135299246925680021838538094964510854656718944701001942050673097085945203970432337602428381501862625266902264648413355331389617208752986249340342580692733090843782302526381705020631233283353457630028147330423872119069294421560639170305644098597536821679769276559261361367285012291639367781943318007298847139699672064538526004408886094662796005640762192692944151413503066411599246400566434050304510486653949727556129482895331578028429812252589601962018050860985324038184992147109341771091507879282516490025073881093419497783712725940575368934084755489285649545479277766647820556800090616187157744138083282691877956901545708204198474637108751333235247479086022533420179764354825111256398857542578060559720593184732198680944594688342566983686034439715822156523778506091634740155170048534970727344870729910270794997692987322429239989553279236824029793512444547598375554186098007654002183694245186868678997207002123639963259112931064970048751573489148897449982772796334635520242819401848606779403192870518846399633770922169769119993444150851557954350623247678579405484673313861989174906591711618352069318596567847381423712257628747992334518881819445970135275125584893100147477502861665653431244667642181712710409674156433843632961767834175783304520051318548719356644221752183357598224303469492460727586583080851615116743777292760843343246128773886862904126967207276974134164582313000222029870748666304808980543012051933973403 / 382806209660179184405292826645869164642474657087123079488616916878334476653003046183268452688227065407741971486351938564912429462669344203253430942331306753378350052086817449211575769884562959622085585874888801995478988657322481737363939863825561317101055120034175674235060952400189629381367899606470574508352324194184660866824733017784631891127277258199104664164163636436828995816016995586223400311666363017692035119401198260120516078151727907278236234129388625937581138459655743593398357194254530846030231958178455421809253918333974033382110023010577419885766467643887834236892527463603952604831453332181888399186805759621621422928999203080433042951104174774304472397991252008938609562377236177107635130955968629778992831237601576037959882552501088975845265090413578568863225284231916398160116100860876295712442361394021802382697368522841728280513549288859669336505298853538425751669340008204088708376883393479171446926547431390854167634051782736816994019328606975941087025165765919820633756606667328163483165464747318586836130134110437247897939195616282405447108192439955395560604630375309856174503332870610952730779297183252265354024671765344830605848804992789291033054362287759636438835357717225364231184656606083886075611828115022599647858343059595082475255759444900693937595501249897158382475623847132772227861974864147879395710973523630266038260001086440783817544334335165467128578600150042644075630490977022255105451476058599145549650856180063709642155593166692519012860910252438058786459077710240125311415522858914862583217376832630801450124639022287949213400753599433565949695489513346050272443870517104668421971570187747410398037981949139014675961815007852890658228908492120717483509974926118906580502216287274059424631065915244510714350454520722233352179443199909383812842255861916717308122043098454291795801525362891248666764752520913977466579820235645174888743601142457421939440279406815267801319055405311657433016313965560284177843476221493908365259844829951465029272655129270089729205002307012677570760010446720763175970206487555452401624445813901992345997816305754813131321002792997876360036740887068935029951248426510851102550017227203665364479757180598151393220596807129481153600366229077830230880006555849148442045649376752321420594515326686138010825093408288381647930681403432152618576287742371252007665481118180554029864724874415106899852522497138334346568755332357818287289590325843566156367038232165824216695479948681451280643355778247816642401775696530507539272413416919148384883256222707239156656753871226113137095873032792723025865835417686999777970129251333695191019456987948066026597

lemma pairThirtySixWitnessValue_eq_frac :
    pairThirtySixWitnessValue = pairThirtySixWitnessValueFrac := by
  norm_num [pairThirtySixWitnessValue, pairThirtySixWitnessValueFrac, pairThirtySixU,
    pairThirtySixNum, pairThirtySixDen, pairThirtySixLower]

lemma pairThirtySixCap_eq_frac :
    pairThirtySixCap = pairThirtySixCapFrac := by
  norm_num [pairThirtySixCap, pairThirtySixCapFrac, pairThirtySixCapU,
    pairThirtySixNum, pairThirtySixDen, pairThirtySixLower, pairThirtySixUpper]

lemma pairThirtySix_root_interval_width :
    pairThirtySixUpper - pairThirtySixLower = 1 / 100000000000000000000000000000000000000 := by
  norm_num [pairThirtySixLower, pairThirtySixUpper]

lemma monotoneOn_pairThirtySixNum : MonotoneOn pairThirtySixNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairThirtySixNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairThirtySixNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairThirtySixNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 34) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairThirtySixDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairThirtySixDen a ≤ pairThirtySixDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairThirtySixDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairThirtySix_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairThirtySixLower pairThirtySixUpper,
      pairThirtySixCritical r₀ = 0 ∧
      IsMaxOn pairThirtySixU (Icc 0 1) r₀ ∧
      pairThirtySixWitnessValue < 2 * pairThirtySixU r₀ - 1 ∧
      2 * pairThirtySixU r₀ - 1 ≤ pairThirtySixCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairThirtySix_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairThirtySixLower] : (0 : ℝ) ≤ pairThirtySixLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairThirtySixUpper] : pairThirtySixUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairThirtySixLower
      (by constructor <;> norm_num [pairThirtySixLower]) (ne_of_lt hr₀.1)
    dsimp [pairThirtySixWitnessValue]
    linarith
  · have hN : pairThirtySixNum r₀ ≤ pairThirtySixNum pairThirtySixUpper :=
      monotoneOn_pairThirtySixNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairThirtySixUpper]) hr₀.2.le
    have hD : pairThirtySixDen pairThirtySixLower ≤ pairThirtySixDen r₀ :=
      pairThirtySixDen_mono (by norm_num [pairThirtySixLower]) hr₀.1.le
    have hDr : 0 < pairThirtySixDen r₀ := pairThirtySixDen_pos hr₀0
    have hDl : 0 < pairThirtySixDen pairThirtySixLower :=
      pairThirtySixDen_pos (by norm_num [pairThirtySixLower])
    have hNu : 0 ≤ pairThirtySixNum pairThirtySixUpper := by
      norm_num [pairThirtySixNum, pairThirtySixUpper]
    have hvalue : pairThirtySixU r₀ ≤ pairThirtySixCapU := by
      unfold pairThirtySixU pairThirtySixCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairThirtySixCap]
    linarith

lemma pairThirtySixU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairThirtySixU w ≤ pairThirtySixCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairThirtySix_maximizer_value_bounds
  have h := hmax hw
  change pairThirtySixU w ≤ pairThirtySixU r₀ at h
  dsimp [pairThirtySixCap] at hup
  dsimp [pairThirtySixCapU] at hup ⊢
  linarith

lemma one_le_pairThirtySixCap : (1 : ℝ) ≤ pairThirtySixCap := by
  rw [pairThirtySixCap_eq_frac]
  norm_num [pairThirtySixCapFrac]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_thirtyFive_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairThirtySixU w) : pairValue 35 w = 2 * pairThirtySixU w - 1 := by
  have hlower := pairU_lower (s := 35) (w := w) (by norm_num) hw hw1
  rw [pairThirtySixNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairThirtySixNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairThirtySixU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairThirtySixU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_thirtyFive_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairThirtySixU w ≤ 1) : pairValue 35 w = 1 := by
  have hlower := pairU_lower (s := 35) (w := w) (by norm_num) hw hw1
  rw [pairThirtySixNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairThirtySixNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairThirtySixU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-thirty-six two-action scalar value is at most the cap. -/
lemma pairValue_thirtyFive_le_pairThirtySixCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 35 w ≤ pairThirtySixCap := by
  have huCap : pairThirtySixU w ≤ pairThirtySixCapU :=
    pairThirtySixU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairThirtySixU w
  · rw [pairValue_thirtyFive_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairThirtySixCap]
    linarith
  · rw [pairValue_thirtyFive_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairThirtySixCap

lemma one_le_pairThirtySixU_lower : 1 ≤ pairThirtySixU pairThirtySixLower := by
  norm_num [pairThirtySixU, pairThirtySixNum, pairThirtySixDen, pairThirtySixLower]

/-- Exact evaluation of the rational witness. -/
lemma pairValue_thirtyFive_lower_eq_witness :
    pairValue 35 pairThirtySixLower = pairThirtySixWitnessValue := by
  rw [pairValue_thirtyFive_eq_two_mul_sub_one
    (by norm_num [pairThirtySixLower]) (by norm_num [pairThirtySixLower])
    one_le_pairThirtySixU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairThirtySixWitnessValue_le_sharpMenuConstant :
    pairThirtySixWitnessValue ≤ sharpMenuConstant 2 36 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 36) (w := pairThirtySixLower)
    (by norm_num) (by norm_num [pairThirtySixLower]) (by norm_num [pairThirtySixLower])
  have hsub : (36 : ℝ) - 1 = 35 := by norm_num
  rw [hsub, pairValue_thirtyFive_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_thirty_six_le_pairThirtySixCap :
    sharpMenuConstant 2 36 ≤ pairThirtySixCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 36)]
  apply csSup_le (fixedPairValueSet_nonempty 36)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (36 : ℝ) - 1 = 35 := by norm_num
  rw [hsub]
  exact pairValue_thirtyFive_le_pairThirtySixCap hw hw1

/-- The cap is universally admissible for two-action exponent-thirty-six menus. -/
lemma universalMenuBound_two_thirty_six_pairThirtySixCap :
    UniversalMenuBound 2 36 pairThirtySixCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_thirty_six_le_pairThirtySixCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_thirty_six_pairThirtySixCap :
    MenuMeanBound (Fin 2) 2 36 pairThirtySixCap :=
  universalMenuBound_two_thirty_six_pairThirtySixCap (Fin 2)

/-- The explicit rational cap is universally admissible. -/
lemma universalMenuBound_two_thirty_six_pairThirtySixCapFrac :
    UniversalMenuBound 2 36 pairThirtySixCapFrac := by
  rw [← pairThirtySixCap_eq_frac]
  exact universalMenuBound_two_thirty_six_pairThirtySixCap

/-- The explicit rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_thirty_six_pairThirtySixCapFrac :
    MenuMeanBound (Fin 2) 2 36 pairThirtySixCapFrac :=
  universalMenuBound_two_thirty_six_pairThirtySixCapFrac (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-thirty-six sharp constant. -/
theorem sharpMenuConstant_two_thirty_six_bracket :
    pairThirtySixWitnessValue ≤ sharpMenuConstant 2 36 ∧
      sharpMenuConstant 2 36 ≤ pairThirtySixCap :=
  ⟨pairThirtySixWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_thirty_six_le_pairThirtySixCap⟩

/-- The same bracket using the explicit rational numerator/denominator constants. -/
theorem sharpMenuConstant_two_thirty_six_bracket_frac :
    pairThirtySixWitnessValueFrac ≤ sharpMenuConstant 2 36 ∧
      sharpMenuConstant 2 36 ≤ pairThirtySixCapFrac := by
  rw [← pairThirtySixWitnessValue_eq_frac, ← pairThirtySixCap_eq_frac]
  exact sharpMenuConstant_two_thirty_six_bracket

/-- The exact bracket has positive width below `10⁻³⁶`. -/
lemma pairThirtySix_bracket_width_certificate_1e36 :
    0 < pairThirtySixCap - pairThirtySixWitnessValue ∧
      pairThirtySixCap - pairThirtySixWitnessValue < 1 / 1000000000000000000000000000000000000 := by
  rw [pairThirtySixCap_eq_frac, pairThirtySixWitnessValue_eq_frac]
  constructor <;> norm_num [pairThirtySixCapFrac, pairThirtySixWitnessValueFrac]

/-- A compact exact rational lower endpoint for the sharp constant. -/
noncomputable def pairThirtySixCompactWitness : ℝ :=
  11996437964458278321028190162936036528198 / 10000000000000000000000000000000000000000

/-- A compact exact rational upper cap for the sharp constant. -/
noncomputable def pairThirtySixCompactCap : ℝ :=
  11996437964458278321028190162936036529589 / 10000000000000000000000000000000000000000

lemma pairThirtySixCompactWitness_le_witness :
    pairThirtySixCompactWitness ≤ pairThirtySixWitnessValue := by
  rw [pairThirtySixWitnessValue_eq_frac]
  norm_num [pairThirtySixCompactWitness, pairThirtySixWitnessValueFrac]

lemma pairThirtySixCap_le_compactCap :
    pairThirtySixCap ≤ pairThirtySixCompactCap := by
  rw [pairThirtySixCap_eq_frac]
  norm_num [pairThirtySixCompactCap, pairThirtySixCapFrac]

/-- The sharp constant bracketed by compact exact rational endpoints. -/
theorem sharpMenuConstant_two_thirty_six_compact_bracket :
    pairThirtySixCompactWitness ≤ sharpMenuConstant 2 36 ∧
      sharpMenuConstant 2 36 ≤ pairThirtySixCompactCap := by
  constructor
  · exact pairThirtySixCompactWitness_le_witness.trans
      pairThirtySixWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_thirty_six_le_pairThirtySixCap.trans
      pairThirtySixCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_thirty_six_compactCap :
    UniversalMenuBound 2 36 pairThirtySixCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_thirty_six_le_pairThirtySixCap.trans
      pairThirtySixCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_thirty_six_compactCap :
    MenuMeanBound (Fin 2) 2 36 pairThirtySixCompactCap :=
  universalMenuBound_two_thirty_six_compactCap (Fin 2)

/-- The compact exact rational bracket has positive width below `10⁻³⁶`. -/
lemma pairThirtySix_compact_bracket_width_certificate_1e36 :
    0 < pairThirtySixCompactCap - pairThirtySixCompactWitness ∧
      pairThirtySixCompactCap - pairThirtySixCompactWitness <
        1 / 1000000000000000000000000000000000000 := by
  constructor <;> norm_num [pairThirtySixCompactCap, pairThirtySixCompactWitness]

end SafeAgents.Rough.Cap4.TwoActionThirtySixM2

import Trial.Rules.RoughCapFourTwoActionEighteenTight
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A tight fixed-exponent two-action exponent-twenty-three bracket

At exponent twenty-three the fixed-pair scalar value is `pairValue 22 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 23*w^22 - 22*w^23) / ((1 + w^22) * (1 + w^23))`.
The derivative numerator is `w^21 * Q w`, where
`Q w = 484*w^46 - 529*w^45 - 90*w^23 - 529*w + 484`.
With `y = w + 1/w - 2`, the identity `Q w = w^23 * pairTwentyThreeShift y`
reduces the sign classification to a strictly increasing degree-twenty-three
polynomial and a strictly decreasing change of variables.
The exact rational bracket has width below `10^-23`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionTwentyThreeM8

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-twenty-three two-action first coefficient. -/
noncomputable def pairTwentyThreeNum (w : ℝ) : ℝ := 1 + 23 * w ^ 22 - 22 * w ^ 23

/-- Denominator of the fixed exponent-twenty-three two-action first coefficient. -/
noncomputable def pairTwentyThreeDen (w : ℝ) : ℝ := (1 + w ^ 22) * (1 + w ^ 23)

/-- The first coefficient at `pairU 22 w`, as a rational function. -/
noncomputable def pairTwentyThreeU (w : ℝ) : ℝ := pairTwentyThreeNum w / pairTwentyThreeDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairTwentyThreeCritical (w : ℝ) : ℝ :=
  484 * w ^ 46 - 529 * w ^ 45 - 90 * w ^ 23 - 529 * w + 484

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairTwentyThreeY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-twenty-three polynomial after using the palindromic critical
polynomial. -/
noncomputable def pairTwentyThreeShift (y : ℝ) : ℝ :=
  484 * y ^23 +
    21735 * y ^22 +
    455400 * y ^21 +
    5912610 * y ^20 +
    53281800 * y ^19 +
    353761551 * y ^18 +
    1792818720 * y ^17 +
    7089553350 * y ^16 +
    22175611920 * y ^15 +
    55292365700 * y ^14 +
    110244470688 * y ^13 +
    175634573400 * y ^12 +
    222567228000 * y ^11 +
    222460224525 * y ^10 +
    173138526000 * y ^9 +
    103017422970 * y ^8 +
    45672749100 * y ^7 +
    14552591625 * y ^6 +
    3162044600 * y ^5 +
    432060750 * y ^4 +
    32260536 * y ^3 +
    960135 * y ^2 - 180

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairTwentyThreeLower : ℝ :=
  224708781170942310316173 / 250000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairTwentyThreeUpper : ℝ :=
  898835124683769241264693 / 1000000000000000000000000

lemma pairTwentyThreeDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairTwentyThreeDen w := by
  unfold pairTwentyThreeDen
  positivity

lemma pairTwentyThreeNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 22 w = pairTwentyThreeU w := by
  unfold pairU pairTwentyThreeU pairTwentyThreeNum pairTwentyThreeDen
  norm_num [Real.rpow_natCast]
  have h₂₂ : (1 + w ^ 22 : ℝ) ≠ 0 := by positivity
  have h₂₃ : (1 + w ^ 23 : ℝ) ≠ 0 := by positivity
  field_simp [h₂₂, h₂₃]
  ring

lemma hasDerivAt_pairTwentyThreeNum (w : ℝ) :
    HasDerivAt pairTwentyThreeNum (506 * w ^ 21 - 506 * w ^ 22) w := by
  unfold pairTwentyThreeNum
  convert (((hasDerivAt_pow 22 w).const_mul 23).sub
    ((hasDerivAt_pow 23 w).const_mul 22) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairTwentyThreeDen (w : ℝ) :
    HasDerivAt pairTwentyThreeDen (w ^ 21 * (22 + 23 * w + 45 * w ^ 23)) w := by
  unfold pairTwentyThreeDen
  convert ((hasDerivAt_pow 22 w).add_const 1).mul
    ((hasDerivAt_pow 23 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairTwentyThreeU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairTwentyThreeU (w ^ 21 * pairTwentyThreeCritical w / (pairTwentyThreeDen w) ^ 2) w := by
  have hD := (pairTwentyThreeDen_pos hw).ne'
  unfold pairTwentyThreeU
  convert (hasDerivAt_pairTwentyThreeNum w).div (hasDerivAt_pairTwentyThreeDen w) hD using 1
  unfold pairTwentyThreeCritical pairTwentyThreeNum pairTwentyThreeDen
  field_simp [hD]
  ring

lemma continuousOn_pairTwentyThreeU : ContinuousOn pairTwentyThreeU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairTwentyThreeU hw.1).continuousAt.continuousWithinAt

lemma pairTwentyThreeCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairTwentyThreeCritical w = w ^ 23 * pairTwentyThreeShift (pairTwentyThreeY w) := by
  unfold pairTwentyThreeCritical pairTwentyThreeShift pairTwentyThreeY
  field_simp [hw]
  ring

lemma pairTwentyThreeY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairTwentyThreeY w = (1 - w) ^ 2 / w := by
  unfold pairTwentyThreeY
  field_simp [hw]
  ring

lemma pairTwentyThreeY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairTwentyThreeY w := by
  rw [pairTwentyThreeY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairTwentyThreeShift : StrictMonoOn pairTwentyThreeShift (Ici 0) := by
  intro a ha b hb hab
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  have h₂ : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₃ : a ^ 3 < b ^ 3 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₄ : a ^ 4 < b ^ 4 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₅ : a ^ 5 < b ^ 5 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₆ : a ^ 6 < b ^ 6 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₇ : a ^ 7 < b ^ 7 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₈ : a ^ 8 < b ^ 8 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₉ : a ^ 9 < b ^ 9 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₁₀ : a ^ 10 < b ^ 10 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₁₁ : a ^ 11 < b ^ 11 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₁₂ : a ^ 12 < b ^ 12 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₁₃ : a ^ 13 < b ^ 13 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₁₄ : a ^ 14 < b ^ 14 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₁₅ : a ^ 15 < b ^ 15 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₁₆ : a ^ 16 < b ^ 16 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₁₇ : a ^ 17 < b ^ 17 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₁₈ : a ^ 18 < b ^ 18 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₁₉ : a ^ 19 < b ^ 19 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₂₀ : a ^ 20 < b ^ 20 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₂₁ : a ^ 21 < b ^ 21 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₂₂ : a ^ 22 < b ^ 22 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₂₃ : a ^ 23 < b ^ 23 := pow_lt_pow_left₀ hab ha (by norm_num)
  unfold pairTwentyThreeShift
  linarith [h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉,
    h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, h₁₇,
    h₁₈, h₁₉, h₂₀, h₂₁, h₂₂, h₂₃]

/-- The change of variables is strictly decreasing on `0 < w ≤ 1`. -/
lemma strictAntiOn_pairTwentyThreeY : StrictAntiOn pairTwentyThreeY (Ioc 0 1) := by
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
  have hdiff : 0 < pairTwentyThreeY a - pairTwentyThreeY b := by
    rw [show pairTwentyThreeY a - pairTwentyThreeY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairTwentyThreeY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairTwentyThreeShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairTwentyThreeCritical r = 0) : pairTwentyThreeShift (pairTwentyThreeY r) = 0 := by
  have hmul : r ^ 23 * pairTwentyThreeShift (pairTwentyThreeY r) = 0 := by
    rw [← pairTwentyThreeCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 23 hr.ne')

lemma pairTwentyThreeCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairTwentyThreeCritical r₀ = 0) : 0 < pairTwentyThreeCritical w := by
  have hy : pairTwentyThreeY r₀ < pairTwentyThreeY w :=
    strictAntiOn_pairTwentyThreeY hw hr₀ h
  have hs : pairTwentyThreeShift (pairTwentyThreeY r₀) < pairTwentyThreeShift (pairTwentyThreeY w) :=
    strictMonoOn_pairTwentyThreeShift (pairTwentyThreeY_nonneg hr₀.1) (pairTwentyThreeY_nonneg hw.1) hy
  rw [pairTwentyThreeShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairTwentyThreeCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 23) hs

lemma pairTwentyThreeCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairTwentyThreeCritical r₀ = 0) : pairTwentyThreeCritical w < 0 := by
  have hy : pairTwentyThreeY w < pairTwentyThreeY r₀ :=
    strictAntiOn_pairTwentyThreeY hr₀ hw h
  have hs : pairTwentyThreeShift (pairTwentyThreeY w) < pairTwentyThreeShift (pairTwentyThreeY r₀) :=
    strictMonoOn_pairTwentyThreeShift (pairTwentyThreeY_nonneg hw.1) (pairTwentyThreeY_nonneg hr₀.1) hy
  rw [pairTwentyThreeShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairTwentyThreeCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 23) hs

lemma deriv_pairTwentyThreeU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairTwentyThreeCritical r₀ = 0) : 0 < deriv pairTwentyThreeU w := by
  rw [(hasDerivAt_pairTwentyThreeU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 21)
      (pairTwentyThreeCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairTwentyThreeDen_pos hw.1.le))

lemma deriv_pairTwentyThreeU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairTwentyThreeCritical r₀ = 0) : deriv pairTwentyThreeU w < 0 := by
  rw [(hasDerivAt_pairTwentyThreeU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 21)
      (pairTwentyThreeCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairTwentyThreeDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairTwentyThreeCritical_root :
    ∃ r ∈ Ioo pairTwentyThreeLower pairTwentyThreeUpper, pairTwentyThreeCritical r = 0 := by
  have hcont : ContinuousOn pairTwentyThreeCritical (Icc pairTwentyThreeLower pairTwentyThreeUpper) := by
    unfold pairTwentyThreeCritical
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (-pairTwentyThreeCritical pairTwentyThreeLower)
      (-pairTwentyThreeCritical pairTwentyThreeUpper) := by
    constructor <;> norm_num [pairTwentyThreeCritical, pairTwentyThreeLower, pairTwentyThreeUpper]
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairTwentyThreeLower, pairTwentyThreeUpper] : pairTwentyThreeLower ≤ pairTwentyThreeUpper)
    hcont.neg hzero
  have hroot : pairTwentyThreeCritical r = 0 := by
    dsimp at hreq
    linarith
  have hlowne : pairTwentyThreeCritical pairTwentyThreeLower ≠ 0 := by
    norm_num [pairTwentyThreeCritical, pairTwentyThreeLower]
  have hupne : pairTwentyThreeCritical pairTwentyThreeUpper ≠ 0 := by
    norm_num [pairTwentyThreeCritical, pairTwentyThreeUpper]
  have hrlow : r ≠ pairTwentyThreeLower := by
    intro h
    subst r
    exact hlowne hroot
  have hrhigh : r ≠ pairTwentyThreeUpper := by
    intro h
    subst r
    exact hupne hroot
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the exact rational interval. -/
theorem exists_pairTwentyThree_unique_maximizer :
    ∃ r₀ ∈ Ioo pairTwentyThreeLower pairTwentyThreeUpper,
      pairTwentyThreeCritical r₀ = 0 ∧
      IsMaxOn pairTwentyThreeU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairTwentyThreeU w < pairTwentyThreeU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairTwentyThreeCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairTwentyThreeLower] : (0 : ℝ) < pairTwentyThreeLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairTwentyThreeUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairTwentyThreeU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairTwentyThreeU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairTwentyThreeU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairTwentyThreeU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairTwentyThreeU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairTwentyThreeU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairTwentyThreeCapU : ℝ :=
  pairTwentyThreeNum pairTwentyThreeUpper / pairTwentyThreeDen pairTwentyThreeLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairTwentyThreeWitnessValue : ℝ := 2 * pairTwentyThreeU pairTwentyThreeLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairTwentyThreeCap : ℝ := 2 * pairTwentyThreeCapU - 1

/-- The witness as an explicit rational fraction. -/
noncomputable def pairTwentyThreeWitnessValueFrac : ℝ :=
  1153110542466093210337582120018420901810891982368671395524000839512849265816859712895210676549210755146507263592709169622934412153077592575976180157983633458713774340803130709659626239230687601655545575791044741910623795504431054137411218230162155006918965713370771944066944959643137269592386311120931756834408747902131369604566234586192706769233311865507799866575732362444317187399289488475793481068587744933559718191162779506318613380044977737890775159168557482184882878417997275771078914911386865747343489108165540168072577436741317471198632806472286296775908984340050729282168177858546794946612864193540852342921991788392145162901756406725982873477868095432289215904016236831710303791148939661413278404833368234160450433593642146057161137452841239427089262282526750276756951062230038991322557946834580563059758860745895145968264442791260193665763006954706129244949563918384091431404574067199266473320801448235223751306563579397878740095890583242087838985764182595874854074449224929978687521521357826922808669837140836932824943775158233609414636264707 / 961252359289096195166346623320629609402973293476167687306564979119297382754595196033645314046529717767948199133278886482908900787600167751217851727013537146402661693271003035105741846433150217826677778444919043623438560850629850391395144868873137678391586650664410819710587353543692264223513222975682296640988712401652403140351196292965705055402122574676506586067100887916277938447031549406898159568202558579253637775855973458817346799346772903308416730148956387227616146787114507992584227397560560728817877143465584871887667658829197113352714263901308464118866406284949270717831822141453205053387135806459147657078008211607854837098243593274017126522131904567710784095983763168289696208851060338586721595166631765839549566406357853942838862547158760572910737717473249723243048937769961008677442053165419436940241139254104854031735557208739806334236993045293870755050436081615908568595425932800733526679198551764776248693436420602121259904109416757912161014235817404125145925550775070021312478478642173077191330162859163067175056224841766390585363735293

/-- The cap as an explicit rational fraction. -/
noncomputable def pairTwentyThreeCapFrac : ℝ :=
  1153110542466093210337590926276271251691087098491588608932402865939965806237666512189795810754595577588806031906573229063683681371519773118124393402709025488940419567974345925049317108513949107341517455407066942504509137646609402330288842317752239200384568264762743545793416364956858636944287730000400608646347420279101394201342107797902421738212323222408182759984541608213098427855839936159674770117952888725080666056806015864735705213480167053165859900819273541648874751462877369597410053370716507109346086145798838272887961559955920160318090981134707227698276850847221602079551332165318552493425160107237141405421991788392145162901756406725982873477868095432289215904016236831710303791148939661413278404833368234160450433593642146057161137452841239427089262282526750276756951062230038991322557946834580563059758860745895145968264442791260193665763006954706129244949563918384091431404574067199266473320801448235223751306563579397878740095890583242087838985764182595874854074449224929978687521521357826922808669837140836932824943775158233609414636264707 / 961252359289096195166346623320629609402973293476167687306564979119297382754595196033645314046529717767948199133278886482908900787600167751217851727013537146402661693271003035105741846433150217826677778444919043623438560850629850391395144868873137678391586650664410819710587353543692264223513222975682296640988712401652403140351196292965705055402122574676506586067100887916277938447031549406898159568202558579253637775855973458817346799346772903308416730148956387227616146787114507992584227397560560728817877143465584871887667658829197113352714263901308464118866406284949270717831822141453205053387135806459147657078008211607854837098243593274017126522131904567710784095983763168289696208851060338586721595166631765839549566406357853942838862547158760572910737717473249723243048937769961008677442053165419436940241139254104854031735557208739806334236993045293870755050436081615908568595425932800733526679198551764776248693436420602121259904109416757912161014235817404125145925550775070021312478478642173077191330162859163067175056224841766390585363735293

lemma pairTwentyThreeWitnessValue_eq_frac :
    pairTwentyThreeWitnessValue = pairTwentyThreeWitnessValueFrac := by
  norm_num [pairTwentyThreeWitnessValue, pairTwentyThreeWitnessValueFrac, pairTwentyThreeU,
    pairTwentyThreeNum, pairTwentyThreeDen, pairTwentyThreeLower]

lemma pairTwentyThreeCap_eq_frac :
    pairTwentyThreeCap = pairTwentyThreeCapFrac := by
  norm_num [pairTwentyThreeCap, pairTwentyThreeCapFrac, pairTwentyThreeCapU,
    pairTwentyThreeNum, pairTwentyThreeDen, pairTwentyThreeLower, pairTwentyThreeUpper]

lemma pairTwentyThree_root_interval_width :
    pairTwentyThreeUpper - pairTwentyThreeLower < 1 / 100000000000000000000000 := by
  norm_num [pairTwentyThreeLower, pairTwentyThreeUpper]

lemma monotoneOn_pairTwentyThreeNum : MonotoneOn pairTwentyThreeNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairTwentyThreeNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairTwentyThreeNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairTwentyThreeNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 21) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairTwentyThreeDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairTwentyThreeDen a ≤ pairTwentyThreeDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairTwentyThreeDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairTwentyThree_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairTwentyThreeLower pairTwentyThreeUpper,
      pairTwentyThreeCritical r₀ = 0 ∧
      IsMaxOn pairTwentyThreeU (Icc 0 1) r₀ ∧
      pairTwentyThreeWitnessValue < 2 * pairTwentyThreeU r₀ - 1 ∧
      2 * pairTwentyThreeU r₀ - 1 ≤ pairTwentyThreeCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairTwentyThree_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairTwentyThreeLower] : (0 : ℝ) ≤ pairTwentyThreeLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairTwentyThreeUpper] : pairTwentyThreeUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairTwentyThreeLower
      (by constructor <;> norm_num [pairTwentyThreeLower]) (ne_of_lt hr₀.1)
    dsimp [pairTwentyThreeWitnessValue]
    linarith
  · have hN : pairTwentyThreeNum r₀ ≤ pairTwentyThreeNum pairTwentyThreeUpper :=
      monotoneOn_pairTwentyThreeNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairTwentyThreeUpper]) hr₀.2.le
    have hD : pairTwentyThreeDen pairTwentyThreeLower ≤ pairTwentyThreeDen r₀ :=
      pairTwentyThreeDen_mono (by norm_num [pairTwentyThreeLower]) hr₀.1.le
    have hDr : 0 < pairTwentyThreeDen r₀ := pairTwentyThreeDen_pos hr₀0
    have hDl : 0 < pairTwentyThreeDen pairTwentyThreeLower :=
      pairTwentyThreeDen_pos (by norm_num [pairTwentyThreeLower])
    have hNu : 0 ≤ pairTwentyThreeNum pairTwentyThreeUpper := by
      norm_num [pairTwentyThreeNum, pairTwentyThreeUpper]
    have hvalue : pairTwentyThreeU r₀ ≤ pairTwentyThreeCapU := by
      unfold pairTwentyThreeU pairTwentyThreeCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairTwentyThreeCap]
    linarith

lemma pairTwentyThreeU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairTwentyThreeU w ≤ pairTwentyThreeCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairTwentyThree_maximizer_value_bounds
  have h := hmax hw
  change pairTwentyThreeU w ≤ pairTwentyThreeU r₀ at h
  dsimp [pairTwentyThreeCap] at hup
  dsimp [pairTwentyThreeCapU] at hup ⊢
  linarith

lemma one_le_pairTwentyThreeCap : (1 : ℝ) ≤ pairTwentyThreeCap := by
  rw [pairTwentyThreeCap_eq_frac]
  norm_num [pairTwentyThreeCapFrac]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_twentyTwo_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairTwentyThreeU w) : pairValue 22 w = 2 * pairTwentyThreeU w - 1 := by
  have hlower := pairU_lower (s := 22) (w := w) (by norm_num) hw hw1
  rw [pairTwentyThreeNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairTwentyThreeNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairTwentyThreeU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairTwentyThreeU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_twentyTwo_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairTwentyThreeU w ≤ 1) : pairValue 22 w = 1 := by
  have hlower := pairU_lower (s := 22) (w := w) (by norm_num) hw hw1
  rw [pairTwentyThreeNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairTwentyThreeNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairTwentyThreeU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-twenty-three two-action scalar value is at most the cap. -/
lemma pairValue_twentyTwo_le_pairTwentyThreeCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 22 w ≤ pairTwentyThreeCap := by
  have huCap : pairTwentyThreeU w ≤ pairTwentyThreeCapU :=
    pairTwentyThreeU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairTwentyThreeU w
  · rw [pairValue_twentyTwo_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairTwentyThreeCap]
    linarith
  · rw [pairValue_twentyTwo_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairTwentyThreeCap

lemma one_le_pairTwentyThreeU_lower : 1 ≤ pairTwentyThreeU pairTwentyThreeLower := by
  norm_num [pairTwentyThreeU, pairTwentyThreeNum, pairTwentyThreeDen, pairTwentyThreeLower]

/-- Exact evaluation of the rational witness. -/
lemma pairValue_twentyTwo_lower_eq_witness :
    pairValue 22 pairTwentyThreeLower = pairTwentyThreeWitnessValue := by
  rw [pairValue_twentyTwo_eq_two_mul_sub_one
    (by norm_num [pairTwentyThreeLower]) (by norm_num [pairTwentyThreeLower])
    one_le_pairTwentyThreeU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairTwentyThreeWitnessValue_le_sharpMenuConstant :
    pairTwentyThreeWitnessValue ≤ sharpMenuConstant 2 23 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 23) (w := pairTwentyThreeLower)
    (by norm_num) (by norm_num [pairTwentyThreeLower]) (by norm_num [pairTwentyThreeLower])
  have hsub : (23 : ℝ) - 1 = 22 := by norm_num
  rw [hsub, pairValue_twentyTwo_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_twenty_three_le_pairTwentyThreeCap :
    sharpMenuConstant 2 23 ≤ pairTwentyThreeCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 23)]
  apply csSup_le (fixedPairValueSet_nonempty 23)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (23 : ℝ) - 1 = 22 := by norm_num
  rw [hsub]
  exact pairValue_twentyTwo_le_pairTwentyThreeCap hw hw1

/-- The cap is universally admissible for two-action exponent-twenty-three menus. -/
lemma universalMenuBound_two_twenty_three_pairTwentyThreeCap :
    UniversalMenuBound 2 23 pairTwentyThreeCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_twenty_three_le_pairTwentyThreeCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_twenty_three_pairTwentyThreeCap :
    MenuMeanBound (Fin 2) 2 23 pairTwentyThreeCap :=
  universalMenuBound_two_twenty_three_pairTwentyThreeCap (Fin 2)

/-- The explicit rational cap is universally admissible. -/
lemma universalMenuBound_two_twenty_three_pairTwentyThreeCapFrac :
    UniversalMenuBound 2 23 pairTwentyThreeCapFrac := by
  rw [← pairTwentyThreeCap_eq_frac]
  exact universalMenuBound_two_twenty_three_pairTwentyThreeCap

/-- The explicit rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_twenty_three_pairTwentyThreeCapFrac :
    MenuMeanBound (Fin 2) 2 23 pairTwentyThreeCapFrac :=
  universalMenuBound_two_twenty_three_pairTwentyThreeCapFrac (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-twenty-three sharp constant. -/
theorem sharpMenuConstant_two_twenty_three_bracket :
    pairTwentyThreeWitnessValue ≤ sharpMenuConstant 2 23 ∧
      sharpMenuConstant 2 23 ≤ pairTwentyThreeCap :=
  ⟨pairTwentyThreeWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_twenty_three_le_pairTwentyThreeCap⟩

/-- The same bracket using the explicit rational numerator/denominator constants. -/
theorem sharpMenuConstant_two_twenty_three_bracket_frac :
    pairTwentyThreeWitnessValueFrac ≤ sharpMenuConstant 2 23 ∧
      sharpMenuConstant 2 23 ≤ pairTwentyThreeCapFrac := by
  rw [← pairTwentyThreeWitnessValue_eq_frac, ← pairTwentyThreeCap_eq_frac]
  exact sharpMenuConstant_two_twenty_three_bracket

/-- The exact bracket has positive width below `10⁻¹²`. -/
lemma pairTwentyThree_bracket_width_certificate :
    0 < pairTwentyThreeCap - pairTwentyThreeWitnessValue ∧
      pairTwentyThreeCap - pairTwentyThreeWitnessValue < 1 / 1000000000000 := by
  rw [pairTwentyThreeCap_eq_frac, pairTwentyThreeWitnessValue_eq_frac]
  constructor <;> norm_num [pairTwentyThreeCapFrac, pairTwentyThreeWitnessValueFrac]

/-- The exact bracket width is in fact below `10⁻²¹`. -/
lemma pairTwentyThree_bracket_width_certificate_1e21 :
    0 < pairTwentyThreeCap - pairTwentyThreeWitnessValue ∧
      pairTwentyThreeCap - pairTwentyThreeWitnessValue < 1 / 1000000000000000000000 := by
  rw [pairTwentyThreeCap_eq_frac, pairTwentyThreeWitnessValue_eq_frac]
  constructor <;> norm_num [pairTwentyThreeCapFrac, pairTwentyThreeWitnessValueFrac]

/-- The exact bracket width is in fact below `10⁻²³`. -/
lemma pairTwentyThree_bracket_width_certificate_1e23 :
    0 < pairTwentyThreeCap - pairTwentyThreeWitnessValue ∧
      pairTwentyThreeCap - pairTwentyThreeWitnessValue < 1 / 100000000000000000000000 := by
  rw [pairTwentyThreeCap_eq_frac, pairTwentyThreeWitnessValue_eq_frac]
  constructor <;> norm_num [pairTwentyThreeCapFrac, pairTwentyThreeWitnessValueFrac]

end SafeAgents.Rough.Cap4.TwoActionTwentyThreeM8

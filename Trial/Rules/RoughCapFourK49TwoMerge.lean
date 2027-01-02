import Trial.Rules.RoughCapFourK48TwoMerge

/-!
# Forty-nine-entry exponent-two cap by merging negative coefficients

For at most forty-nine entries there are at most forty-eight negative coefficients.
Cauchy--Schwarz and the general normalized merge reduce the absolute
coefficient sum to `96 / (48 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻⁵⁰`.

The maximizing critical point satisfies
`X⁴ - 192X³ - 288X² - 192X + 2304 = 0`.  The rational center used below is a
70-decimal truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.FortyNineTwoMerge

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 49` -/

/-- Positive scalar cap for the forty-three-entry envelope. -/
noncomputable def FortyNinePosCap : ℝ := (15164500787965058609162811111306477931216645324898692479764958124811349 / 10000000000000000000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for fortynine entries at exponent two. -/
noncomputable def FortyNineCap : ℝ := (10164500787965058609162811111306477931216645324898692479764958124811349 / 5000000000000000000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterFortyNine : ℝ := (8861703943692393078800621864412762798668744283035203231677584780360487 / 5000000000000000000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearFortyNine : ℝ := (197294568406749008735004790112893055757228747667468757535795986059132130204274688417451100859799713352859624633266776308931159913207088766963 / 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffFortyNine : ℝ := (1152792903944935817439455217085628033295748213912361096642004656620586821810149896209868330939492728867343236101106328445113065138294428572943 / 250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantFortyNine : ℝ := (2727374782081718940805007402153516901945322136414772670045942956667451786169553814411316501626556432363539265599496885002936495824531205219716446402503862965871697294584853408309299737004771249611786573161832253 / 625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 48` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_fortynine_le_fortyThreePosCap {X : ℝ} (hX : 0 ≤ X) :
    96 / (48 + X ^ 2) - 1 / (1 + X) ≤ FortyNinePosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 48 + X ^ 2 := by positivity
  have hden : 0 < (48 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 96 / (48 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 96 * X + 48) / ((48 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ FortyNinePosCap * X + scalarSquareLinearFortyNine := by
    have hmul : 0 ≤ FortyNinePosCap * X :=
      mul_nonneg (by norm_num [FortyNinePosCap]) hX
    have hq : 0 ≤ scalarSquareLinearFortyNine := by
      norm_num [scalarSquareLinearFortyNine]
    linarith
  have hprod : 0 ≤ (FortyNinePosCap * X + scalarSquareLinearFortyNine) *
      (X - scalarCenterFortyNine) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffFortyNine * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffFortyNine]) hX
  have hconst : 0 ≤ scalarConstantFortyNine := by
    norm_num [scalarConstantFortyNine]
  have hid : FortyNinePosCap * ((48 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 96 * X + 48) =
      (FortyNinePosCap * X + scalarSquareLinearFortyNine) *
          (X - scalarCenterFortyNine) ^ 2 +
        scalarLinearCoeffFortyNine * X + scalarConstantFortyNine := by
    simp only [FortyNinePosCap, scalarSquareLinearFortyNine, scalarCenterFortyNine,
      scalarLinearCoeffFortyNine, scalarConstantFortyNine]
    ring_nf
  have hP : 0 ≤ FortyNinePosCap * ((48 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 96 * X + 48) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the forty-three-entry scalar envelope. -/
lemma normalized_fortynine_le_fortyThreePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 48 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ FortyNinePosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 48 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 96 / (48 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_fortynine_le_fortyThreePosCap hX)

/-- FortyNine-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_fortyThreeCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 49) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ FortyNineCap := by
  classical
  let Z1 : ℝ := ∑ b ∈ t, q b ^ (-1 : ℝ)
  let p : A → ℝ := fun a => q a ^ (-1 : ℝ) / Z1
  have hZ1 : 0 < Z1 := by
    dsimp [Z1]
    exact sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hp : ∀ a ∈ t, 0 < p a := by
    intro a ha
    dsimp [p]
    exact div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ1
  have hpsum : (∑ a ∈ t, p a) = 1 := by
    dsimp [p, Z1]
    rw [← Finset.sum_div]
    exact div_self hZ1.ne'
  have hbound := SafeAgents.Rough.Cap4.TenTwoMergeM7.sum_abs_normalized_two_le_of_scalar_of_card_le
    (A := A) (t := t) 49 (by norm_num) ht hcard hp hpsum
    (c := FortyNinePosCap)
    (fun hX hXY => normalized_fortynine_le_fortyThreePosCap_of_sq_sum_le hX hXY)
  have hsumEq : (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) =
      ∑ a ∈ t, |2 * ((p a) ^ 2 / (∑ b ∈ t, (p b) ^ 2)) - p a| := by
    apply sum_congr rfl
    intro a ha
    rw [SafeAgents.Rough.Cap4.FiveTwoMergedPositive.M10.menuCoeff_two_eq_normalized_p
      ht hq ha]
    dsimp [p, Z1]
    ring_nf
  rw [hsumEq]
  calc
    (∑ a ∈ t, |2 * ((p a) ^ 2 / (∑ b ∈ t, (p b) ^ 2)) - p a|) ≤
        2 * FortyNinePosCap - 1 := hbound
    _ = FortyNineCap := by norm_num [FortyNinePosCap, FortyNineCap]

/-- The forty-three-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_fortynine_two_fortyThreeCap :
    MenuMeanBound (Fin 49) 49 2 FortyNineCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyThreeCap ht hcard hq

/-- The forty-three-entry cap uniformly over all action types. -/
lemma universalMenuBound_fortynine_two_fortyThreeCap :
    UniversalMenuBound 49 2 FortyNineCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyThreeCap ht hcard hq

/-- Upper bound for the sharp forty-three-entry exponent-two constant. -/
lemma sharpMenuConstant_fortynine_two_le_fortyThreeCap :
    sharpMenuConstant 49 2 ≤ FortyNineCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_fortynine_two_fortyThreeCap


/-! ## A matching symmetric forty-three-entry witness -/

/-- Expansion of a finite sum over `Fin 49`. -/
lemma sum_univ_fortynine {M : Type} [AddCommMonoid M] (f : Fin 49 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.FortyEightTwoMerge.sum_univ_fortyeight
      (fun i : Fin 48 => f i.castSucc)]
  rfl

/-- The symmetric forty-three-entry menu `(1, r, ..., r)`. -/
noncomputable def FortyNineQOfTwo (r : ℝ) : Fin 49 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma FortyNineQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < FortyNineQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [FortyNineQOfTwo, hr]

noncomputable def symDenFortyNine (r : ℝ) : ℝ := (r ^ 2 + 48) * (r + 48)
noncomputable def symZeroFortyNine (r : ℝ) : ℝ :=
  (r ^ 3 + 96 * r ^ 2 - 48 * r) / symDenFortyNine r
noncomputable def symOtherFortyNine (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 48) / symDenFortyNine r
noncomputable def symValueFortyNine (r : ℝ) : ℝ :=
  (r ^ 3 + 144 * r ^ 2 - 144 * r - 2304) / symDenFortyNine r

lemma symDenFortyNine_pos {r : ℝ} (hr : 0 < r) : 0 < symDenFortyNine r := by
  unfold symDenFortyNine
  positivity

set_option maxHeartbeats 8000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_FortyNineQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 49) :
    menuCoeff (Finset.univ : Finset (Fin 49)) 2 (FortyNineQOfTwo r) a =
      if a = 0 then symZeroFortyNine r else symOtherFortyNine r := by
  fin_cases a <;>
    norm_num [FortyNineQOfTwo, symZeroFortyNine, symOtherFortyNine,
      symDenFortyNine, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_fortynine, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/48-negative sign regime, the absolute sum is
`symValueFortyNine`. -/
lemma coeffSum_FortyNineQOfTwo_of_eight_le {r : ℝ} (hr : 8 ≤ r) :
    (∑ a : Fin 49, |menuCoeff (Finset.univ : Finset (Fin 49)) 2
      (FortyNineQOfTwo r) a|) = symValueFortyNine r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenFortyNine_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 96 * r ^ 2 - 48 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 96 * r - 48) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 48 ≤ 0 := by
    have hnon : 0 ≤ (r - 8) * (r + 6) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroFortyNine r := div_nonneg hzeroNum hD.le
  have hother : symOtherFortyNine r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 49)) 2
      (FortyNineQOfTwo r) 0| = symZeroFortyNine r := by
    rw [menuCoeff_FortyNineQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 49)),
      |menuCoeff (Finset.univ : Finset (Fin 49)) 2 (FortyNineQOfTwo r) a| =
        -symOtherFortyNine r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_FortyNineQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 49, |menuCoeff (Finset.univ : Finset (Fin 49)) 2
      (FortyNineQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 49)) 2 (FortyNineQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 49)),
          |menuCoeff (Finset.univ : Finset (Fin 49)) 2 (FortyNineQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 49))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 49)).card : ℝ) = 48 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueFortyNine symZeroFortyNine symOtherFortyNine
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 49. -/
theorem FortyNineQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 49 ≤ K)
    {r : ℝ} (hr : 8 ≤ r) :
    symValueFortyNine r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h42 : MenuMeanBound (Fin 49) 49 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 49))) (by exact ⟨0, by simp⟩) (by simp)
    (q := FortyNineQOfTwo r) (fun a _ => FortyNineQOfTwo_pos (by linarith) a) h42
  rwa [coeffSum_FortyNineQOfTwo_of_eight_le hr] at hle

/-- The rational symmetric ratio `48 / scalarCenterFortyNine`. -/
noncomputable def witnessRFortyNine : ℝ := (80000000000000000000000000000000000000000000000000000000000000000000000 / 2953901314564131026266873954804254266222914761011734410559194926786829)

/-- Exact absolute-coefficient-sum value at `witnessRFortyNine`. -/
noncomputable def witnessValueFortyNine : ℝ := (245090336296836933539419602487278633433419270067175940014190296804264726411603955791196089889954004359105225383646178469821125858141779980139574238050585382941801969853921381155816819647177337856950086630489651 / 120561915144434860040294161170484492842591172433922696283875810795100900555527983230051359657509981080672082750419060162230359624218378463590425761949414617058198030146078618844183180352822662143049913369510349)

lemma witnessRFortyNine_eq_41_div_scalarCenterFortyNine :
    witnessRFortyNine = 48 / scalarCenterFortyNine := by
  norm_num [witnessRFortyNine, scalarCenterFortyNine]

lemma witnessRFortyNine_eight_le : 8 ≤ witnessRFortyNine := by
  norm_num [witnessRFortyNine]

lemma symValueFortyNine_witnessRFortyNine :
    symValueFortyNine witnessRFortyNine = witnessValueFortyNine := by
  norm_num [symValueFortyNine, symDenFortyNine, witnessRFortyNine,
    witnessValueFortyNine]

lemma coeffSum_witnessRFortyNine :
    (∑ a : Fin 49, |menuCoeff (Finset.univ : Finset (Fin 49)) 2
      (FortyNineQOfTwo witnessRFortyNine) a|) = witnessValueFortyNine := by
  rw [coeffSum_FortyNineQOfTwo_of_eight_le witnessRFortyNine_eight_le]
  exact symValueFortyNine_witnessRFortyNine

theorem witnessValueFortyNine_le_sharpMenuConstant {K : ℕ} (hK : 49 ≤ K) :
    witnessValueFortyNine ≤ sharpMenuConstant K 2 := by
  have h := FortyNineQOfTwo_le_sharpMenuConstant hK
    (r := witnessRFortyNine) witnessRFortyNine_eight_le
  rwa [symValueFortyNine_witnessRFortyNine] at h

/-- Near-optimal exact rational bracket for the forty-three-entry sharp constant. -/
theorem sharpMenuConstant_fortynine_two_bracket :
    witnessValueFortyNine ≤ sharpMenuConstant 49 2 ∧
      sharpMenuConstant 49 2 ≤ FortyNineCap :=
  ⟨witnessValueFortyNine_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_fortynine_two_le_fortyThreeCap⟩

lemma fortynine_two_bracket_width_lt_1e50 :
    0 < FortyNineCap - witnessValueFortyNine ∧
      FortyNineCap - witnessValueFortyNine < 1 / 10 ^ 50 := by
  constructor <;> norm_num [FortyNineCap, witnessValueFortyNine]

end SafeAgents.Rough.Cap4.FortyNineTwoMerge

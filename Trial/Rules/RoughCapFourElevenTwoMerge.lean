import Trial.Rules.RoughCapFourTenTwoMerge
namespace SafeAgents.Rough.Cap4.ElevenTwoMergeM2

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]


/-! ## Exponent-two upper bound for `K = 11` -/

/-- Positive scalar cap for the eleven-entry envelope. -/
noncomputable def ElevenPosCap : ℝ := (1324707072502842008874359349816785406900389 / 1000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for eleven entries at exponent two. -/
noncomputable def ElevenCap : ℝ := (824707072502842008874359349816785406900389 / 500000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterEleven : ℝ := (33752653430127247830398819886992352216796696883 / 40000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearEleven : ℝ := (91206520164683715293958381383397456128362278203360407406755013379490656270169450607787487 / 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffEleven : ℝ := (10158599443578689064404392129859733883002743443829994950244957132291785326046287703815257909063 / 1600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantEleven : ℝ := (118847889949596462390008370488313186492073094651138128165726077272290583535216329623462777421864340540222930951712019001720320760800136816457 / 32000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 10` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_eleven_le_elevenPosCap {X : ℝ} (hX : 0 ≤ X) :
    20 / (10 + X ^ 2) - 1 / (1 + X) ≤ ElevenPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 10 + X ^ 2 := by positivity
  have hden : 0 < (10 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 20 / (10 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 20 * X + 10) / ((10 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ ElevenPosCap * X + scalarSquareLinearEleven := by
    have hmul : 0 ≤ ElevenPosCap * X :=
      mul_nonneg (by norm_num [ElevenPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearEleven := by norm_num [scalarSquareLinearEleven]
    linarith
  have hprod : 0 ≤ (ElevenPosCap * X + scalarSquareLinearEleven) *
      (X - scalarCenterEleven) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffEleven * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffEleven]) hX
  have hconst : 0 ≤ scalarConstantEleven := by norm_num [scalarConstantEleven]
  have hid : ElevenPosCap * ((10 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 20 * X + 10) =
      (ElevenPosCap * X + scalarSquareLinearEleven) * (X - scalarCenterEleven) ^ 2 +
        scalarLinearCoeffEleven * X + scalarConstantEleven := by
    simp only [ElevenPosCap, scalarSquareLinearEleven, scalarCenterEleven,
      scalarLinearCoeffEleven, scalarConstantEleven]
    ring
  have hP : 0 ≤ ElevenPosCap * ((10 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 20 * X + 10) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the eleven-entry scalar envelope. -/
lemma normalized_eleven_le_elevenPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 10 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ ElevenPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 10 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 20 / (10 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_eleven_le_elevenPosCap hX)

/-- Eleven-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_elevenCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 11) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ ElevenCap := by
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
    (A := A) (t := t) 11 (by norm_num) ht hcard hp hpsum
    (c := ElevenPosCap)
    (fun hX hXY => normalized_eleven_le_elevenPosCap_of_sq_sum_le hX hXY)
  have hsumEq : (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) =
      ∑ a ∈ t, |2 * ((p a) ^ 2 / (∑ b ∈ t, (p b) ^ 2)) - p a| := by
    apply sum_congr rfl
    intro a ha
    rw [SafeAgents.Rough.Cap4.FiveTwoMergedPositive.M10.menuCoeff_two_eq_normalized_p
      ht hq ha]
    dsimp [p, Z1]
    ring
  rw [hsumEq]
  calc
    (∑ a ∈ t, |2 * ((p a) ^ 2 / (∑ b ∈ t, (p b) ^ 2)) - p a|) ≤
        2 * ElevenPosCap - 1 := hbound
    _ = ElevenCap := by norm_num [ElevenPosCap, ElevenCap]

/-- The eleven-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_eleven_two_elevenCap :
    MenuMeanBound (Fin 11) 11 2 ElevenCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_elevenCap ht hcard hq

/-- The eleven-entry cap uniformly over all action types. -/
lemma universalMenuBound_eleven_two_elevenCap :
    UniversalMenuBound 11 2 ElevenCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_elevenCap ht hcard hq

/-- Upper bound for the sharp eleven-entry exponent-two constant. -/
lemma sharpMenuConstant_eleven_two_le_elevenCap :
    sharpMenuConstant 11 2 ≤ ElevenCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_eleven_two_elevenCap

lemma ElevenPosCap_eq_explicit : ElevenPosCap = (1324707072502842008874359349816785406900389 / 1000000000000000000000000000000000000000000) := by rfl
lemma ElevenCap_eq_explicit : ElevenCap = (824707072502842008874359349816785406900389 / 500000000000000000000000000000000000000000) := by rfl

/-! ## A matching symmetric eleven-entry witness -/

/-- Expansion of a finite sum over `Fin 11`. -/
lemma sum_univ_eleven {M : Type} [AddCommMonoid M] (f : Fin 11 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  rw [Fin.sum_univ_castSucc, SafeAgents.Rough.Cap4.TenTwoMergeM7.sum_univ_ten]
  rfl

/-- The symmetric eleven-entry menu `(1, r, ..., r)`. -/
noncomputable def ElevenQOfTwo (r : ℝ) : Fin 11 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma ElevenQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < ElevenQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [ElevenQOfTwo, hr]

noncomputable def symDenElevenTwo (r : ℝ) : ℝ := (r ^ 2 + 10) * (r + 10)
noncomputable def symZeroElevenTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 20 * r ^ 2 - 10 * r) / symDenElevenTwo r
noncomputable def symOtherElevenTwo (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 10) / symDenElevenTwo r
noncomputable def symValueElevenTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 30 * r ^ 2 - 30 * r - 100) / symDenElevenTwo r

lemma symDenElevenTwo_pos {r : ℝ} (hr : 0 < r) : 0 < symDenElevenTwo r := by
  unfold symDenElevenTwo
  positivity

/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_ElevenQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 11) :
    menuCoeff (Finset.univ : Finset (Fin 11)) 2 (ElevenQOfTwo r) a =
      if a = 0 then symZeroElevenTwo r else symOtherElevenTwo r := by
  fin_cases a <;>
    norm_num [ElevenQOfTwo, symZeroElevenTwo, symOtherElevenTwo, symDenElevenTwo,
      menuCoeff, menuDenWeight, menuNumWeight, sum_univ_eleven,
      Real.rpow_neg, Real.rpow_neg_one, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/10-negative sign regime, the absolute sum is
`symValueElevenTwo`. -/
lemma coeffSum_ElevenQOfTwo_of_five_le {r : ℝ} (hr : 5 ≤ r) :
    (∑ a : Fin 11, |menuCoeff (Finset.univ : Finset (Fin 11)) 2
      (ElevenQOfTwo r) a|) = symValueElevenTwo r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenElevenTwo_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 20 * r ^ 2 - 10 * r := by
    rw [show r ^ 3 + 20 * r ^ 2 - 10 * r = r * (r ^ 2 + 20 * r - 10) by ring]
    exact mul_nonneg hr0.le (by nlinarith)
  have hotherNum : -r ^ 2 + 2 * r + 10 ≤ 0 := by
    have hnon : 0 ≤ (r - 5) * (r + 3) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hzero : 0 ≤ symZeroElevenTwo r := div_nonneg hzeroNum hD.le
  have hother : symOtherElevenTwo r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0 : menuCoeff (Finset.univ : Finset (Fin 11)) 2 (ElevenQOfTwo r) 0 =
      symZeroElevenTwo r := by
    simpa using menuCoeff_ElevenQOfTwo_apply hr0 0
  have h1 : menuCoeff (Finset.univ : Finset (Fin 11)) 2 (ElevenQOfTwo r) 1 =
      symOtherElevenTwo r := by
    simpa using menuCoeff_ElevenQOfTwo_apply hr0 1
  have h2 : menuCoeff (Finset.univ : Finset (Fin 11)) 2 (ElevenQOfTwo r) 2 =
      symOtherElevenTwo r := by
    simpa using menuCoeff_ElevenQOfTwo_apply hr0 2
  have h3 : menuCoeff (Finset.univ : Finset (Fin 11)) 2 (ElevenQOfTwo r) 3 =
      symOtherElevenTwo r := by
    simpa using menuCoeff_ElevenQOfTwo_apply hr0 3
  have h4 : menuCoeff (Finset.univ : Finset (Fin 11)) 2 (ElevenQOfTwo r) 4 =
      symOtherElevenTwo r := by
    simpa using menuCoeff_ElevenQOfTwo_apply hr0 4
  have h5 : menuCoeff (Finset.univ : Finset (Fin 11)) 2 (ElevenQOfTwo r) 5 =
      symOtherElevenTwo r := by
    simpa using menuCoeff_ElevenQOfTwo_apply hr0 5
  have h6 : menuCoeff (Finset.univ : Finset (Fin 11)) 2 (ElevenQOfTwo r) 6 =
      symOtherElevenTwo r := by
    simpa using menuCoeff_ElevenQOfTwo_apply hr0 6
  have h7 : menuCoeff (Finset.univ : Finset (Fin 11)) 2 (ElevenQOfTwo r) 7 =
      symOtherElevenTwo r := by
    simpa using menuCoeff_ElevenQOfTwo_apply hr0 7
  have h8 : menuCoeff (Finset.univ : Finset (Fin 11)) 2 (ElevenQOfTwo r) 8 =
      symOtherElevenTwo r := by
    simpa using menuCoeff_ElevenQOfTwo_apply hr0 8
  have h9 : menuCoeff (Finset.univ : Finset (Fin 11)) 2 (ElevenQOfTwo r) 9 =
      symOtherElevenTwo r := by
    simpa using menuCoeff_ElevenQOfTwo_apply hr0 9
  have h10 : menuCoeff (Finset.univ : Finset (Fin 11)) 2 (ElevenQOfTwo r) 10 =
      symOtherElevenTwo r := by
    simpa using menuCoeff_ElevenQOfTwo_apply hr0 10
  rw [sum_univ_eleven, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  simp only [abs_of_nonneg hzero, abs_of_nonpos hother]
  unfold symValueElevenTwo symZeroElevenTwo symOtherElevenTwo
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 11. -/
theorem ElevenQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 11 ≤ K)
    {r : ℝ} (hr : 5 ≤ r) :
    symValueElevenTwo r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h10 : MenuMeanBound (Fin 11) 11 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 11))) (by exact ⟨0, by simp⟩) (by simp)
    (q := ElevenQOfTwo r) (fun a _ => ElevenQOfTwo_pos (by linarith) a) h10
  rwa [coeffSum_ElevenQOfTwo_of_five_le hr] at hle

/-- The rational symmetric ratio `10 / scalarCenterEleven`. -/
noncomputable def witnessREleven : ℝ := (400000000000000000000000000000000000000000000000 / 33752653430127247830398819886992352216796696883)

/-- Exact absolute-coefficient-sum value at `witnessREleven`. -/
noncomputable def witnessValueEleven : ℝ := (2084965943661042570613438619867465646415244964937513106591082411394619895970559154846188301999431515765459406107619715614984369380480004902613 / 1264064546781158837033017231726954458203857029917211113534358132399436860096058012243461144745448484234540593892380284385015630619519995097387)

lemma witnessREleven_eq_10_div_scalarCenterEleven : witnessREleven = 10 / scalarCenterEleven := by
  norm_num [witnessREleven, scalarCenterEleven]

lemma witnessREleven_five_le : 5 ≤ witnessREleven := by
  norm_num [witnessREleven]

lemma symValueElevenTwo_witnessREleven : symValueElevenTwo witnessREleven = witnessValueEleven := by
  norm_num [symValueElevenTwo, symDenElevenTwo, witnessREleven, witnessValueEleven]

lemma coeffSum_witnessREleven :
    (∑ a : Fin 11, |menuCoeff (Finset.univ : Finset (Fin 11)) 2
      (ElevenQOfTwo witnessREleven) a|) = witnessValueEleven := by
  rw [coeffSum_ElevenQOfTwo_of_five_le witnessREleven_five_le]
  exact symValueElevenTwo_witnessREleven

theorem witnessValueEleven_le_sharpMenuConstant {K : ℕ} (hK : 11 ≤ K) :
    witnessValueEleven ≤ sharpMenuConstant K 2 := by
  have h := ElevenQOfTwo_le_sharpMenuConstant hK (r := witnessREleven) witnessREleven_five_le
  rwa [symValueElevenTwo_witnessREleven] at h

/-- Near-optimal exact rational bracket for the eleven-entry sharp constant. -/
theorem sharpMenuConstant_eleven_two_bracket :
    witnessValueEleven ≤ sharpMenuConstant 11 2 ∧
      sharpMenuConstant 11 2 ≤ ElevenCap :=
  ⟨witnessValueEleven_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_eleven_two_le_elevenCap⟩

lemma eleven_two_bracket_width_lt :
    0 < ElevenCap - witnessValueEleven ∧ ElevenCap - witnessValueEleven < 1 / 10 ^ 40 := by
  constructor <;> norm_num [ElevenCap, witnessValueEleven]

end SafeAgents.Rough.Cap4.ElevenTwoMergeM2

import Trial.Rules.RoughCapFourTenTwoMerge

/-!
# Ninety-entry exponent-two cap by merging negative coefficients

For at most ninety entries there are at most eighty-nine negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `178 / (89 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives an explicit rational bracket of width
strictly below `10⁻⁶²`.

All constants are exact rational numbers; the certificate itself needs no
numerical approximation.  The scalar center is the least multiple of `10⁻⁷⁰`
above the maximizing critical point, the root near `2.2968911113313988` of
`X⁴ - 356X³ - 534X² - 356X + 7921 = 0`, and `NinetyPosCap` is the least
multiple of `10⁻⁶³` above the envelope value at that center.  The residual
coefficients in the certificate are positive.  The matching symmetric witness
is taken at `r = 89 / scalarCenterNinety` and lies in the sign regime
`r ≥ 11`.  This is an explicit rational upper bound and an explicit rational
lower bound, not a claim that either bound is optimal.
-/

namespace SafeAgents.Rough.Cap4.NinetyTwoMergeM6

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 90` -/

/-- Positive scalar cap for the ninety-entry envelope. -/
noncomputable def NinetyPosCap : ℝ := (792381547859317000640415561832381807572885573303999756228687839 / 500000000000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for ninety entries at exponent two. -/
noncomputable def NinetyCap : ℝ := (542381547859317000640415561832381807572885573303999756228687839 / 250000000000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterNinety : ℝ := (22968911113313988322701306757986929649638335594118506164727733015213147 / 10000000000000000000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearNinety : ℝ := (24662049079907391172953359095786881930089518213426849556177608276187436562445896404573881415560183515165499364005935262610180711819333 / 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffNinety : ℝ := (1102087312734048309555843720267962361122322274114807057042795572015306136379024122040265665686677593211871564002711591832185940582683451112853 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantNinety : ℝ := (2995857213911867633472075866575469644373341138670669973398778324182926348243485619006765920587951916970502176021755921475152455095557005037298168846324866406381831531970243912050754115850079509256383834617907203 / 250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 89` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_ninety_le_ninetyPosCap {X : ℝ} (hX : 0 ≤ X) :
    178 / (89 + X ^ 2) - 1 / (1 + X) ≤ NinetyPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 89 + X ^ 2 := by positivity
  have hden : 0 < (89 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 178 / (89 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 178 * X + 89) / ((89 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ NinetyPosCap * X + scalarSquareLinearNinety := by
    have hmul : 0 ≤ NinetyPosCap * X :=
      mul_nonneg (by norm_num [NinetyPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearNinety := by
      norm_num [scalarSquareLinearNinety]
    linarith
  have hprod : 0 ≤ (NinetyPosCap * X + scalarSquareLinearNinety) *
      (X - scalarCenterNinety) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffNinety * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffNinety]) hX
  have hconst : 0 ≤ scalarConstantNinety := by
    norm_num [scalarConstantNinety]
  have hid : NinetyPosCap * ((89 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 178 * X + 89) =
      (NinetyPosCap * X + scalarSquareLinearNinety) *
          (X - scalarCenterNinety) ^ 2 +
        scalarLinearCoeffNinety * X + scalarConstantNinety := by
    simp only [NinetyPosCap, scalarSquareLinearNinety, scalarCenterNinety,
      scalarLinearCoeffNinety, scalarConstantNinety]
    ring_nf
  have hP : 0 ≤ NinetyPosCap * ((89 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 178 * X + 89) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the ninety-entry scalar envelope. -/
lemma normalized_ninety_le_ninetyPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 89 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ NinetyPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 89 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 178 / (89 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_ninety_le_ninetyPosCap hX)

/-- Ninety-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_NinetyCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 90) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ NinetyCap := by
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
    (A := A) (t := t) 90 (by norm_num) ht hcard hp hpsum
    (c := NinetyPosCap)
    (fun hX hXY => normalized_ninety_le_ninetyPosCap_of_sq_sum_le hX hXY)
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
        2 * NinetyPosCap - 1 := hbound
    _ = NinetyCap := by norm_num [NinetyPosCap, NinetyCap]

/-- The ninety-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_ninety_two_NinetyCap :
    MenuMeanBound (Fin 90) 90 2 NinetyCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_NinetyCap ht hcard hq

/-- The ninety-entry cap uniformly over all action types. -/
lemma universalMenuBound_ninety_two_NinetyCap :
    UniversalMenuBound 90 2 NinetyCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_NinetyCap ht hcard hq

/-- Upper bound for the ninety-entry exponent-two menu constant. -/
lemma sharpMenuConstant_ninety_two_le_NinetyCap :
    sharpMenuConstant 90 2 ≤ NinetyCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_ninety_two_NinetyCap


/-! ## A matching symmetric ninety-entry witness -/

/-- The symmetric ninety-entry menu `(1, r, ..., r)`. -/
noncomputable def NinetyQOfTwo (r : ℝ) : Fin 90 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma NinetyQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < NinetyQOfTwo r i := by
  intro i
  by_cases h : i = 0
  · simp [NinetyQOfTwo, h]
  · simp [NinetyQOfTwo, h, hr]

lemma sum_univ_Ninety_rpow_neg_two (r : ℝ) :
    (∑ b : Fin 90, (NinetyQOfTwo r b) ^ (-2 : ℝ)) =
      1 + 89 * r ^ (-2 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [NinetyQOfTwo, Finset.sum_const, nsmul_eq_mul]

lemma sum_univ_Ninety_rpow_neg_one (r : ℝ) :
    (∑ b : Fin 90, (NinetyQOfTwo r b) ^ (-1 : ℝ)) =
      1 + 89 * r ^ (-1 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [NinetyQOfTwo, Finset.sum_const, nsmul_eq_mul]

noncomputable def symDenNinety (r : ℝ) : ℝ := (r ^ 2 + 89) * (r + 89)
noncomputable def symZeroNinety (r : ℝ) : ℝ :=
  (r ^ 3 + 178 * r ^ 2 - 89 * r) / symDenNinety r
noncomputable def symOtherNinety (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 89) / symDenNinety r
noncomputable def symValueNinety (r : ℝ) : ℝ :=
  (r ^ 3 + 267 * r ^ 2 - 267 * r - 7921) / symDenNinety r

lemma symDenNinety_pos {r : ℝ} (hr : 0 < r) : 0 < symDenNinety r := by
  unfold symDenNinety
  positivity

lemma menuCoeff_NinetyQOfTwo_zero {r : ℝ} (hr : 0 < r) :
    menuCoeff (Finset.univ : Finset (Fin 90)) 2 (NinetyQOfTwo r) 0 =
      symZeroNinety r := by
  unfold menuCoeff menuDenWeight menuNumWeight symZeroNinety symDenNinety
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_Ninety_rpow_neg_two, sum_univ_Ninety_rpow_neg_one]
  simp [NinetyQOfTwo]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

lemma menuCoeff_NinetyQOfTwo_succ {r : ℝ} (hr : 0 < r) (j : Fin 89) :
    menuCoeff (Finset.univ : Finset (Fin 90)) 2 (NinetyQOfTwo r) j.succ =
      symOtherNinety r := by
  unfold menuCoeff menuDenWeight menuNumWeight symOtherNinety symDenNinety
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_Ninety_rpow_neg_two, sum_univ_Ninety_rpow_neg_one]
  simp [NinetyQOfTwo, Fin.succ_ne_zero]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

/-- In the one-positive/eighty-nine-negative sign regime, the absolute sum is
`symValueNinety`. -/
lemma coeffSum_NinetyQOfTwo_of_eleven_le {r : ℝ} (hr : 11 ≤ r) :
    (∑ a : Fin 90, |menuCoeff (Finset.univ : Finset (Fin 90)) 2
      (NinetyQOfTwo r) a|) = symValueNinety r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenNinety_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 178 * r ^ 2 - 89 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 178 * r - 89) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 89 ≤ 0 := by
    have hnon : 0 ≤ (r - 11) * (r + 9) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroNinety r := div_nonneg hzeroNum hD.le
  have hother : symOtherNinety r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  rw [Fin.sum_univ_succ]
  have h0 : |menuCoeff (Finset.univ : Finset (Fin 90)) 2
      (NinetyQOfTwo r) 0| = symZeroNinety r := by
    rw [menuCoeff_NinetyQOfTwo_zero hr0]
    exact abs_of_nonneg hzero
  have hsucc : ∀ j : Fin 89,
      |menuCoeff (Finset.univ : Finset (Fin 90)) 2
        (NinetyQOfTwo r) j.succ| = -symOtherNinety r := by
    intro j
    rw [menuCoeff_NinetyQOfTwo_succ hr0 j]
    exact abs_of_nonpos hother
  rw [h0, Finset.sum_congr rfl (fun j _ => hsucc j)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold symValueNinety symZeroNinety symOtherNinety
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds `sharpMenuConstant K 2`
for budget at least 90. -/
theorem NinetyQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 90 ≤ K)
    {r : ℝ} (hr : 11 ≤ r) :
    symValueNinety r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h90 : MenuMeanBound (Fin 90) 90 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 90))) (by exact ⟨0, by simp⟩) (by simp)
    (q := NinetyQOfTwo r) (fun a _ => NinetyQOfTwo_pos (by linarith) a) h90
  rwa [coeffSum_NinetyQOfTwo_of_eleven_le hr] at hle

/-- The rational symmetric ratio `89 / scalarCenterNinety`. -/
noncomputable def witnessRNinety : ℝ := (890000000000000000000000000000000000000000000000000000000000000000000000 / 22968911113313988322701306757986929649638335594118506164727733015213147)

/-- Exact absolute-coefficient-sum value at `witnessRNinety`. -/
noncomputable def witnessValueNinety : ℝ := (74925007977440024274152990734496001372724940205933970517416344714327987443395411705369964039761381732234696210322992843742883535737428313677877318489033513133862864585452930034631417087564179452884238025339408053 / 34535194031376821005602420133512100886232384345994373549537772542660494874715990865089375121871216210045418738462926359083544387722700927114102681510966486866137135414547069965368582912435820547115761974660591947)

lemma witnessRNinety_eq_89_div_scalarCenterNinety :
    witnessRNinety = 89 / scalarCenterNinety := by
  norm_num [witnessRNinety, scalarCenterNinety]

lemma witnessRNinety_eleven_le : 11 ≤ witnessRNinety := by
  norm_num [witnessRNinety]

lemma symValueNinety_witnessRNinety :
    symValueNinety witnessRNinety = witnessValueNinety := by
  norm_num [symValueNinety, symDenNinety, witnessRNinety,
    witnessValueNinety]

lemma coeffSum_witnessRNinety :
    (∑ a : Fin 90, |menuCoeff (Finset.univ : Finset (Fin 90)) 2
      (NinetyQOfTwo witnessRNinety) a|) = witnessValueNinety := by
  rw [coeffSum_NinetyQOfTwo_of_eleven_le witnessRNinety_eleven_le]
  exact symValueNinety_witnessRNinety

theorem witnessValueNinety_le_sharpMenuConstant {K : ℕ} (hK : 90 ≤ K) :
    witnessValueNinety ≤ sharpMenuConstant K 2 := by
  have h := NinetyQOfTwo_le_sharpMenuConstant hK
    (r := witnessRNinety) witnessRNinety_eleven_le
  rwa [symValueNinety_witnessRNinety] at h

/-- Explicit rational bracket for the ninety-entry exponent-two constant. -/
theorem sharpMenuConstant_ninety_two_bracket :
    witnessValueNinety ≤ sharpMenuConstant 90 2 ∧
      sharpMenuConstant 90 2 ≤ NinetyCap :=
  ⟨witnessValueNinety_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_ninety_two_le_NinetyCap⟩

lemma ninety_two_bracket_width_lt_1e62 :
    0 < NinetyCap - witnessValueNinety ∧
      NinetyCap - witnessValueNinety < 1 / 10 ^ 62 := by
  constructor <;> norm_num [NinetyCap, witnessValueNinety]

end SafeAgents.Rough.Cap4.NinetyTwoMergeM6

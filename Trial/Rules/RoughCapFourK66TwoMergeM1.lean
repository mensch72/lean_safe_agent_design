import Trial.Rules.RoughCapFourK65TwoMergeM3

/-!
# Sixty-six-entry exponent-two cap by merging negative coefficients

For at most sixty-six entries there are at most sixty-five negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `130 / (65 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a bracket of width below `10⁻⁵⁰`.

All constants are exact rational numbers; the certificate itself needs no
numerical approximation.  The maximizing critical point is a root of
`X⁴ - 260X³ - 390X² - 260X + 4225 = 0`; `scalarCenterSixtySix` is a
truncation of its positive root near `2`, and the cap is rounded upward.
-/

namespace SafeAgents.Rough.Cap4.SixtySixTwoMergeM1

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 66` -/

/-- Positive scalar cap for the sixty-six-entry envelope. -/
noncomputable def SixtySixPosCap : ℝ := (77537005177982447739415426666517560945795067953483083 / 50000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for sixty-six entries at exponent two. -/
noncomputable def SixtySixCap : ℝ := (52537005177982447739415426666517560945795067953483083 / 25000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterSixtySix : ℝ := (25204974030193868639128462713322216473872905787444372867 / 12500000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearSixtySix : ℝ := (2751424484252445415115096477153850819018468931460156305315598586174493462757089195665410074898250421228708961 / 312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffSixtySix : ℝ := (4332767017212286925175330652287792668740758227678263974703023756412947872392327695792007587585683049112124483561 / 7812500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantSixtySix : ℝ := (14862618734209280372322873627511287164177084105388461438489132104935012519388568900595083729819134930332391863985584698067183382751395055692681947131653390424034686871 / 48828125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 65` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_sixtysix_le_sixtysixPosCap {X : ℝ} (hX : 0 ≤ X) :
    130 / (65 + X ^ 2) - 1 / (1 + X) ≤ SixtySixPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 65 + X ^ 2 := by positivity
  have hden : 0 < (65 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 130 / (65 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 130 * X + 65) / ((65 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ SixtySixPosCap * X + scalarSquareLinearSixtySix := by
    have hmul : 0 ≤ SixtySixPosCap * X :=
      mul_nonneg (by norm_num [SixtySixPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearSixtySix := by
      norm_num [scalarSquareLinearSixtySix]
    linarith
  have hprod : 0 ≤ (SixtySixPosCap * X + scalarSquareLinearSixtySix) *
      (X - scalarCenterSixtySix) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffSixtySix * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffSixtySix]) hX
  have hconst : 0 ≤ scalarConstantSixtySix := by
    norm_num [scalarConstantSixtySix]
  have hid : SixtySixPosCap * ((65 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 130 * X + 65) =
      (SixtySixPosCap * X + scalarSquareLinearSixtySix) *
          (X - scalarCenterSixtySix) ^ 2 +
        scalarLinearCoeffSixtySix * X + scalarConstantSixtySix := by
    simp only [SixtySixPosCap, scalarSquareLinearSixtySix, scalarCenterSixtySix,
      scalarLinearCoeffSixtySix, scalarConstantSixtySix]
    ring_nf
  have hP : 0 ≤ SixtySixPosCap * ((65 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 130 * X + 65) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the sixty-six-entry scalar envelope. -/
lemma normalized_sixtysix_le_sixtysixPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 65 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ SixtySixPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 65 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 130 / (65 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_sixtysix_le_sixtysixPosCap hX)

/-- Sixty-six-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_sixtysixCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 66) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ SixtySixCap := by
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
    (A := A) (t := t) 66 (by norm_num) ht hcard hp hpsum
    (c := SixtySixPosCap)
    (fun hX hXY => normalized_sixtysix_le_sixtysixPosCap_of_sq_sum_le hX hXY)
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
        2 * SixtySixPosCap - 1 := hbound
    _ = SixtySixCap := by norm_num [SixtySixPosCap, SixtySixCap]

/-- The sixty-six-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_sixtysix_two_sixtysixCap :
    MenuMeanBound (Fin 66) 66 2 SixtySixCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_sixtysixCap ht hcard hq

/-- The sixty-six-entry cap uniformly over all action types. -/
lemma universalMenuBound_sixtysix_two_sixtysixCap :
    UniversalMenuBound 66 2 SixtySixCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_sixtysixCap ht hcard hq

/-- Upper bound for the sharp sixty-six-entry exponent-two constant. -/
lemma sharpMenuConstant_sixtysix_two_le_sixtysixCap :
    sharpMenuConstant 66 2 ≤ SixtySixCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_sixtysix_two_sixtysixCap


/-! ## A matching symmetric sixty-six-entry witness -/

/-- Expansion of a finite sum over `Fin 66`. -/
lemma sum_univ_sixtysix {M : Type} [AddCommMonoid M] (f : Fin 66 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 + f 49 + f 50 + f 51 + f 52 + f 53 + f 54 + f 55 + f 56 + f 57 + f 58 + f 59 + f 60 + f 61 + f 62 + f 63 + f 64 + f 65 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.SixtyFiveTwoMergeM3.sum_univ_sixtyfive
      (fun i : Fin 65 => f i.castSucc)]
  rfl

/-- The symmetric sixty-six-entry menu `(1, r, ..., r)`. -/
noncomputable def SixtySixQOfTwo (r : ℝ) : Fin 66 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma SixtySixQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < SixtySixQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [SixtySixQOfTwo, hr]

noncomputable def symDenSixtySix (r : ℝ) : ℝ := (r ^ 2 + 65) * (r + 65)
noncomputable def symZeroSixtySix (r : ℝ) : ℝ :=
  (r ^ 3 + 130 * r ^ 2 - 65 * r) / symDenSixtySix r
noncomputable def symOtherSixtySix (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 65) / symDenSixtySix r
noncomputable def symValueSixtySix (r : ℝ) : ℝ :=
  (r ^ 3 + 195 * r ^ 2 - 195 * r - 4225) / symDenSixtySix r

lemma symDenSixtySix_pos {r : ℝ} (hr : 0 < r) : 0 < symDenSixtySix r := by
  unfold symDenSixtySix
  positivity

set_option maxHeartbeats 64000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_SixtySixQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 66) :
    menuCoeff (Finset.univ : Finset (Fin 66)) 2 (SixtySixQOfTwo r) a =
      if a = 0 then symZeroSixtySix r else symOtherSixtySix r := by
  fin_cases a <;>
    norm_num [SixtySixQOfTwo, symZeroSixtySix, symOtherSixtySix,
      symDenSixtySix, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_sixtysix, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/65-negative sign regime, the absolute sum is
`symValueSixtySix`. -/
lemma coeffSum_SixtySixQOfTwo_of_ten_le {r : ℝ} (hr : 10 ≤ r) :
    (∑ a : Fin 66, |menuCoeff (Finset.univ : Finset (Fin 66)) 2
      (SixtySixQOfTwo r) a|) = symValueSixtySix r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenSixtySix_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 130 * r ^ 2 - 65 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 130 * r - 65) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 65 ≤ 0 := by
    have hnon : 0 ≤ (r - 10) * (r + 8) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroSixtySix r := div_nonneg hzeroNum hD.le
  have hother : symOtherSixtySix r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 66)) 2
      (SixtySixQOfTwo r) 0| = symZeroSixtySix r := by
    rw [menuCoeff_SixtySixQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 66)),
      |menuCoeff (Finset.univ : Finset (Fin 66)) 2 (SixtySixQOfTwo r) a| =
        -symOtherSixtySix r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_SixtySixQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 66, |menuCoeff (Finset.univ : Finset (Fin 66)) 2
      (SixtySixQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 66)) 2 (SixtySixQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 66)),
          |menuCoeff (Finset.univ : Finset (Fin 66)) 2 (SixtySixQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 66))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 66)).card : ℝ) = 65 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueSixtySix symZeroSixtySix symOtherSixtySix
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 66. -/
theorem SixtySixQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 66 ≤ K)
    {r : ℝ} (hr : 10 ≤ r) :
    symValueSixtySix r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h66 : MenuMeanBound (Fin 66) 66 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 66))) (by exact ⟨0, by simp⟩) (by simp)
    (q := SixtySixQOfTwo r) (fun a _ => SixtySixQOfTwo_pos (by linarith) a) h66
  rwa [coeffSum_SixtySixQOfTwo_of_ten_le hr] at hle

/-- The rational symmetric ratio `65 / scalarCenterSixtySix`. -/
noncomputable def witnessRSixtySix : ℝ := (812500000000000000000000000000000000000000000000000000000 / 25204974030193868639128462713322216473872905787444372867)

/-- Exact absolute-coefficient-sum value at `witnessRSixtySix`. -/
noncomputable def witnessValueSixtySix : ℝ := (855081289642672590592867912056188923855893853588775771909656520231261706134300239577994728497698744389181799264102256466835462446173235874410659736651841030460931361637 / 406894762437384639148501728820139692280297592000962761288552598434308300466847210225166342581161814863245055743672743533164537553826764125589340263348158969539068638363)

lemma witnessRSixtySix_eq_65_div_scalarCenterSixtySix :
    witnessRSixtySix = 65 / scalarCenterSixtySix := by
  norm_num [witnessRSixtySix, scalarCenterSixtySix]

lemma witnessRSixtySix_ten_le : 10 ≤ witnessRSixtySix := by
  norm_num [witnessRSixtySix]

lemma symValueSixtySix_witnessRSixtySix :
    symValueSixtySix witnessRSixtySix = witnessValueSixtySix := by
  norm_num [symValueSixtySix, symDenSixtySix, witnessRSixtySix,
    witnessValueSixtySix]

lemma coeffSum_witnessRSixtySix :
    (∑ a : Fin 66, |menuCoeff (Finset.univ : Finset (Fin 66)) 2
      (SixtySixQOfTwo witnessRSixtySix) a|) = witnessValueSixtySix := by
  rw [coeffSum_SixtySixQOfTwo_of_ten_le witnessRSixtySix_ten_le]
  exact symValueSixtySix_witnessRSixtySix

theorem witnessValueSixtySix_le_sharpMenuConstant {K : ℕ} (hK : 66 ≤ K) :
    witnessValueSixtySix ≤ sharpMenuConstant K 2 := by
  have h := SixtySixQOfTwo_le_sharpMenuConstant hK
    (r := witnessRSixtySix) witnessRSixtySix_ten_le
  rwa [symValueSixtySix_witnessRSixtySix] at h

/-- Rational bracket for the sixty-six-entry sharp constant. -/
theorem sharpMenuConstant_sixtysix_two_bracket :
    witnessValueSixtySix ≤ sharpMenuConstant 66 2 ∧
      sharpMenuConstant 66 2 ≤ SixtySixCap :=
  ⟨witnessValueSixtySix_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_sixtysix_two_le_sixtysixCap⟩

lemma sixtysix_two_bracket_width_lt_1e50 :
    0 < SixtySixCap - witnessValueSixtySix ∧
      SixtySixCap - witnessValueSixtySix < 1 / 10 ^ 50 := by
  constructor <;> norm_num [SixtySixCap, witnessValueSixtySix]

end SafeAgents.Rough.Cap4.SixtySixTwoMergeM1

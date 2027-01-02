import Trial.Rules.RoughCapFourK74TwoMergeM8

/-!
# Seventy-six-entry exponent-two cap by merging negative coefficients

For at most seventy-six entries there are at most seventy-five negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `150 / (75 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a bracket of width below `10⁻⁶⁰`.

All constants are exact rational numbers; the certificate itself needs no
numerical approximation.  The maximizing critical point is a root of
`X⁴ - 300X³ - 450X² - 300X + 5625 = 0`; `scalarCenterSeventySix` is the
sixty-decimal rounding of its positive root near `2.14048`, and the cap is
rounded upward.
-/

namespace SafeAgents.Rough.Cap4.SeventySixTwoMergeM6

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 76` -/

/-- Positive scalar cap for the seventy-six-entry envelope. -/
noncomputable def SeventySixPosCap : ℝ := (48951057841430374140095550420939680654823089241893248361517 / 31250000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for seventy-six entries at exponent two. -/
noncomputable def SeventySixCap : ℝ := (33326057841430374140095550420939680654823089241893248361517 / 15625000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterSeventySix : ℝ := (267560414860568085706480138464166716830987489297965175114481 / 125000000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearSeventySix : ℝ := (18109931459006173780761752227849939452274542769531480161252058259858486870684531750725582691208517219672057136149827677 / 1953125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffSeventySix : ℝ := (16457402345906368825576345073229628388667470112244235976965901344104264804654441458638265046104303276168002150691871911 / 488281250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantSeventySix : ℝ := (203101809011876618403616024999877684526962904783618781280432850109814589611770998122789713878991909990932860180521922831275620627557082976090768382969546126069827249314795585603 / 30517578125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 75` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_seventySix_le_seventySixPosCap {X : ℝ} (hX : 0 ≤ X) :
    150 / (75 + X ^ 2) - 1 / (1 + X) ≤ SeventySixPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 75 + X ^ 2 := by positivity
  have hden : 0 < (75 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 150 / (75 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 150 * X + 75) / ((75 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ SeventySixPosCap * X + scalarSquareLinearSeventySix := by
    have hmul : 0 ≤ SeventySixPosCap * X :=
      mul_nonneg (by norm_num [SeventySixPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearSeventySix := by
      norm_num [scalarSquareLinearSeventySix]
    linarith
  have hprod : 0 ≤ (SeventySixPosCap * X + scalarSquareLinearSeventySix) *
      (X - scalarCenterSeventySix) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffSeventySix * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffSeventySix]) hX
  have hconst : 0 ≤ scalarConstantSeventySix := by
    norm_num [scalarConstantSeventySix]
  have hid : SeventySixPosCap * ((75 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 150 * X + 75) =
      (SeventySixPosCap * X + scalarSquareLinearSeventySix) *
          (X - scalarCenterSeventySix) ^ 2 +
        scalarLinearCoeffSeventySix * X + scalarConstantSeventySix := by
    simp only [SeventySixPosCap, scalarSquareLinearSeventySix, scalarCenterSeventySix,
      scalarLinearCoeffSeventySix, scalarConstantSeventySix]
    ring_nf
  have hP : 0 ≤ SeventySixPosCap * ((75 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 150 * X + 75) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the seventy-six-entry scalar envelope. -/
lemma normalized_seventySix_le_seventySixPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 75 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ SeventySixPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 75 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 150 / (75 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_seventySix_le_seventySixPosCap hX)

/-- Seventy-six-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_seventySixCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 76) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ SeventySixCap := by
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
    (A := A) (t := t) 76 (by norm_num) ht hcard hp hpsum
    (c := SeventySixPosCap)
    (fun hX hXY => normalized_seventySix_le_seventySixPosCap_of_sq_sum_le hX hXY)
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
        2 * SeventySixPosCap - 1 := hbound
    _ = SeventySixCap := by norm_num [SeventySixPosCap, SeventySixCap]

/-- The seventy-six-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_seventySix_two_seventySixCap :
    MenuMeanBound (Fin 76) 76 2 SeventySixCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_seventySixCap ht hcard hq

/-- The seventy-six-entry cap uniformly over all action types. -/
lemma universalMenuBound_seventySix_two_seventySixCap :
    UniversalMenuBound 76 2 SeventySixCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_seventySixCap ht hcard hq

/-- Upper bound for the sharp seventy-six-entry exponent-two constant. -/
lemma sharpMenuConstant_seventySix_two_le_seventySixCap :
    sharpMenuConstant 76 2 ≤ SeventySixCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_seventySix_two_seventySixCap


/-! ## A matching symmetric seventy-six-entry witness -/

/-- The symmetric seventy-six-entry menu `(1, r, ..., r)`. -/
noncomputable def SeventySixQOfTwo (r : ℝ) : Fin 76 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma SeventySixQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < SeventySixQOfTwo r i := by
  intro i
  by_cases h : i = 0
  · simp [SeventySixQOfTwo, h]
  · simp [SeventySixQOfTwo, h, hr]

lemma sum_univ_seventySix_rpow_neg_two (r : ℝ) :
    (∑ b : Fin 76, (SeventySixQOfTwo r b) ^ (-2 : ℝ)) =
      1 + 75 * r ^ (-2 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [SeventySixQOfTwo, Finset.sum_const, nsmul_eq_mul]

lemma sum_univ_seventySix_rpow_neg_one (r : ℝ) :
    (∑ b : Fin 76, (SeventySixQOfTwo r b) ^ (-1 : ℝ)) =
      1 + 75 * r ^ (-1 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [SeventySixQOfTwo, Finset.sum_const, nsmul_eq_mul]

noncomputable def symDenSeventySix (r : ℝ) : ℝ := (r ^ 2 + 75) * (r + 75)
noncomputable def symZeroSeventySix (r : ℝ) : ℝ :=
  (r ^ 3 + 150 * r ^ 2 - 75 * r) / symDenSeventySix r
noncomputable def symOtherSeventySix (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 75) / symDenSeventySix r
noncomputable def symValueSeventySix (r : ℝ) : ℝ :=
  (r ^ 3 + 225 * r ^ 2 - 225 * r - 5625) / symDenSeventySix r

lemma symDenSeventySix_pos {r : ℝ} (hr : 0 < r) : 0 < symDenSeventySix r := by
  unfold symDenSeventySix
  positivity

lemma menuCoeff_SeventySixQOfTwo_zero {r : ℝ} (hr : 0 < r) :
    menuCoeff (Finset.univ : Finset (Fin 76)) 2 (SeventySixQOfTwo r) 0 =
      symZeroSeventySix r := by
  unfold menuCoeff menuDenWeight menuNumWeight symZeroSeventySix symDenSeventySix
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_seventySix_rpow_neg_two, sum_univ_seventySix_rpow_neg_one]
  simp [SeventySixQOfTwo]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

lemma menuCoeff_SeventySixQOfTwo_succ {r : ℝ} (hr : 0 < r) (j : Fin 75) :
    menuCoeff (Finset.univ : Finset (Fin 76)) 2 (SeventySixQOfTwo r) j.succ =
      symOtherSeventySix r := by
  unfold menuCoeff menuDenWeight menuNumWeight symOtherSeventySix symDenSeventySix
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_seventySix_rpow_neg_two, sum_univ_seventySix_rpow_neg_one]
  simp [SeventySixQOfTwo, Fin.succ_ne_zero]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

/-- In the one-positive/seventy-four-negative sign regime, the absolute sum is
`symValueSeventySix`. -/
lemma coeffSum_SeventySixQOfTwo_of_ten_le {r : ℝ} (hr : 10 ≤ r) :
    (∑ a : Fin 76, |menuCoeff (Finset.univ : Finset (Fin 76)) 2
      (SeventySixQOfTwo r) a|) = symValueSeventySix r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenSeventySix_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 150 * r ^ 2 - 75 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 150 * r - 75) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 75 ≤ 0 := by
    have hnon : 0 ≤ (r - 10) * (r + 8) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroSeventySix r := div_nonneg hzeroNum hD.le
  have hother : symOtherSeventySix r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  rw [Fin.sum_univ_succ]
  have h0 : |menuCoeff (Finset.univ : Finset (Fin 76)) 2
      (SeventySixQOfTwo r) 0| = symZeroSeventySix r := by
    rw [menuCoeff_SeventySixQOfTwo_zero hr0]
    exact abs_of_nonneg hzero
  have hsucc : ∀ j : Fin 75,
      |menuCoeff (Finset.univ : Finset (Fin 76)) 2 (SeventySixQOfTwo r) j.succ| =
        -symOtherSeventySix r := by
    intro j
    rw [menuCoeff_SeventySixQOfTwo_succ hr0 j]
    exact abs_of_nonpos hother
  rw [h0, Finset.sum_congr rfl (fun j _ => hsucc j)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold symValueSeventySix symZeroSeventySix symOtherSeventySix
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 76. -/
theorem SeventySixQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 76 ≤ K)
    {r : ℝ} (hr : 10 ≤ r) :
    symValueSeventySix r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h76 : MenuMeanBound (Fin 76) 76 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 76))) (by exact ⟨0, by simp⟩) (by simp)
    (q := SeventySixQOfTwo r) (fun a _ => SeventySixQOfTwo_pos (by linarith) a) h76
  rwa [coeffSum_SeventySixQOfTwo_of_ten_le hr] at hle

/-- The rational symmetric ratio `75 / scalarCenterSeventySix`. -/
noncomputable def witnessRSeventySix : ℝ := (3125000000000000000000000000000000000000000000000000000000000 / 89186804953522695235493379488055572276995829765988391704827)

/-- Exact absolute-coefficient-sum value at `witnessRSeventySix`. -/
noncomputable def witnessValueSeventySix : ℝ := (347042157885713553454220958210029186550235095532041552573053217766803812771823590753881586275232996560068482978692889210944832951962906970613584301027981258067373476575454670084453 / 162711525700560805185970587573813367911762912110772634842521802479459255184384834716368503218664424020146406403685785842305167048037093029386415698972018741932626523424545329915547)

lemma witnessRSeventySix_eq_75_div_scalarCenterSeventySix :
    witnessRSeventySix = 75 / scalarCenterSeventySix := by
  norm_num [witnessRSeventySix, scalarCenterSeventySix]

lemma witnessRSeventySix_ten_le : 10 ≤ witnessRSeventySix := by
  norm_num [witnessRSeventySix]

lemma symValueSeventySix_witnessRSeventySix :
    symValueSeventySix witnessRSeventySix = witnessValueSeventySix := by
  norm_num [symValueSeventySix, symDenSeventySix, witnessRSeventySix,
    witnessValueSeventySix]

lemma coeffSum_witnessRSeventySix :
    (∑ a : Fin 76, |menuCoeff (Finset.univ : Finset (Fin 76)) 2
      (SeventySixQOfTwo witnessRSeventySix) a|) = witnessValueSeventySix := by
  rw [coeffSum_SeventySixQOfTwo_of_ten_le witnessRSeventySix_ten_le]
  exact symValueSeventySix_witnessRSeventySix

theorem witnessValueSeventySix_le_sharpMenuConstant {K : ℕ} (hK : 76 ≤ K) :
    witnessValueSeventySix ≤ sharpMenuConstant K 2 := by
  have h := SeventySixQOfTwo_le_sharpMenuConstant hK
    (r := witnessRSeventySix) witnessRSeventySix_ten_le
  rwa [symValueSeventySix_witnessRSeventySix] at h

/-- Rational bracket for the seventy-six-entry sharp constant. -/
theorem sharpMenuConstant_seventySix_two_bracket :
    witnessValueSeventySix ≤ sharpMenuConstant 76 2 ∧
      sharpMenuConstant 76 2 ≤ SeventySixCap :=
  ⟨witnessValueSeventySix_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_seventySix_two_le_seventySixCap⟩

lemma seventySix_two_bracket_width_lt_1e60 :
    0 < SeventySixCap - witnessValueSeventySix ∧
      SeventySixCap - witnessValueSeventySix < 1 / 10 ^ 60 := by
  constructor <;> norm_num [SeventySixCap, witnessValueSeventySix]

lemma seventySix_two_bracket_width_lt_1e59 :
    0 < SeventySixCap - witnessValueSeventySix ∧
      SeventySixCap - witnessValueSeventySix < 1 / 10 ^ 59 := by
  rcases seventySix_two_bracket_width_lt_1e60 with ⟨hpos, hlt⟩
  refine ⟨hpos, ?_⟩
  have hle : (1 : ℝ) / 10 ^ 60 ≤ 1 / 10 ^ 59 := by norm_num
  linarith

lemma seventySix_two_bracket_width_lt_1e50 :
    0 < SeventySixCap - witnessValueSeventySix ∧
      SeventySixCap - witnessValueSeventySix < 1 / 10 ^ 50 := by
  rcases seventySix_two_bracket_width_lt_1e59 with ⟨hpos, hlt⟩
  refine ⟨hpos, ?_⟩
  have hle : (1 : ℝ) / 10 ^ 59 ≤ 1 / 10 ^ 50 := by norm_num
  linarith

end SafeAgents.Rough.Cap4.SeventySixTwoMergeM6

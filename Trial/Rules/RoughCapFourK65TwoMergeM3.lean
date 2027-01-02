import Trial.Rules.RoughCapFourK64TwoMergeM9

/-!
# Sixty-five-entry exponent-two cap by merging negative coefficients

For at most sixty-five entries there are at most sixty-four negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `128 / (64 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a bracket of width below `10⁻⁵⁰`.

All constants are exact rational numbers; the certificate itself needs no
numerical approximation.  The maximizing critical point is a root of
`X⁴ - 256X³ - 384X² - 256X + 4096 = 0`; `scalarCenterSixtyFive` is a
truncation of its positive root near `2`, and the cap is rounded upward.
-/

namespace SafeAgents.Rough.Cap4.SixtyFiveTwoMergeM3

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 65` -/

/-- Positive scalar cap for the sixty-five-entry envelope. -/
noncomputable def SixtyFivePosCap : ℝ := (1239216194623017406968679914555283542306825201144039 / 800000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for sixty-five entries at exponent two. -/
noncomputable def SixtyFiveCap : ℝ := (839216194623017406968679914555283542306825201144039 / 400000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterSixtyFive : ℝ := (200330696530178079280660356596529390134276801811181454459 / 100000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearSixtyFive : ℝ := (350213853151456666985305250305150821944831792687420305570685155776833530150048283293609223845935786777819901 / 40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffSixtyFive : ℝ := (470015796151895531261796396804343587090142159173493279295996565011157758372796707536775323944301448123006165677 / 8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantSixtyFive : ℝ := (12902913968527233920994983343433018647853169882977922843292640602715610682657575188759092333803772034789583183139583903809775909592443622998731048818787903235471865419 / 400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 64` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_sixtyfive_le_sixtyfivePosCap {X : ℝ} (hX : 0 ≤ X) :
    128 / (64 + X ^ 2) - 1 / (1 + X) ≤ SixtyFivePosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 64 + X ^ 2 := by positivity
  have hden : 0 < (64 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 128 / (64 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 128 * X + 64) / ((64 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ SixtyFivePosCap * X + scalarSquareLinearSixtyFive := by
    have hmul : 0 ≤ SixtyFivePosCap * X :=
      mul_nonneg (by norm_num [SixtyFivePosCap]) hX
    have hq : 0 ≤ scalarSquareLinearSixtyFive := by
      norm_num [scalarSquareLinearSixtyFive]
    linarith
  have hprod : 0 ≤ (SixtyFivePosCap * X + scalarSquareLinearSixtyFive) *
      (X - scalarCenterSixtyFive) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffSixtyFive * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffSixtyFive]) hX
  have hconst : 0 ≤ scalarConstantSixtyFive := by
    norm_num [scalarConstantSixtyFive]
  have hid : SixtyFivePosCap * ((64 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 128 * X + 64) =
      (SixtyFivePosCap * X + scalarSquareLinearSixtyFive) *
          (X - scalarCenterSixtyFive) ^ 2 +
        scalarLinearCoeffSixtyFive * X + scalarConstantSixtyFive := by
    simp only [SixtyFivePosCap, scalarSquareLinearSixtyFive, scalarCenterSixtyFive,
      scalarLinearCoeffSixtyFive, scalarConstantSixtyFive]
    ring_nf
  have hP : 0 ≤ SixtyFivePosCap * ((64 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 128 * X + 64) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the sixty-five-entry scalar envelope. -/
lemma normalized_sixtyfive_le_sixtyfivePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 64 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ SixtyFivePosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 64 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 128 / (64 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_sixtyfive_le_sixtyfivePosCap hX)

/-- Sixty-five-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_sixtyfiveCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 65) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ SixtyFiveCap := by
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
    (A := A) (t := t) 65 (by norm_num) ht hcard hp hpsum
    (c := SixtyFivePosCap)
    (fun hX hXY => normalized_sixtyfive_le_sixtyfivePosCap_of_sq_sum_le hX hXY)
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
        2 * SixtyFivePosCap - 1 := hbound
    _ = SixtyFiveCap := by norm_num [SixtyFivePosCap, SixtyFiveCap]

/-- The sixty-five-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_sixtyfive_two_sixtyfiveCap :
    MenuMeanBound (Fin 65) 65 2 SixtyFiveCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_sixtyfiveCap ht hcard hq

/-- The sixty-five-entry cap uniformly over all action types. -/
lemma universalMenuBound_sixtyfive_two_sixtyfiveCap :
    UniversalMenuBound 65 2 SixtyFiveCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_sixtyfiveCap ht hcard hq

/-- Upper bound for the sharp sixty-five-entry exponent-two constant. -/
lemma sharpMenuConstant_sixtyfive_two_le_sixtyfiveCap :
    sharpMenuConstant 65 2 ≤ SixtyFiveCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_sixtyfive_two_sixtyfiveCap


/-! ## A matching symmetric sixty-five-entry witness -/

/-- Expansion of a finite sum over `Fin 65`. -/
lemma sum_univ_sixtyfive {M : Type} [AddCommMonoid M] (f : Fin 65 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 + f 49 + f 50 + f 51 + f 52 + f 53 + f 54 + f 55 + f 56 + f 57 + f 58 + f 59 + f 60 + f 61 + f 62 + f 63 + f 64 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.SixtyFourTwoMergeM9.sum_univ_sixtyfour
      (fun i : Fin 64 => f i.castSucc)]
  rfl

/-- The symmetric sixty-five-entry menu `(1, r, ..., r)`. -/
noncomputable def SixtyFiveQOfTwo (r : ℝ) : Fin 65 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma SixtyFiveQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < SixtyFiveQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [SixtyFiveQOfTwo, hr]

noncomputable def symDenSixtyFive (r : ℝ) : ℝ := (r ^ 2 + 64) * (r + 64)
noncomputable def symZeroSixtyFive (r : ℝ) : ℝ :=
  (r ^ 3 + 128 * r ^ 2 - 64 * r) / symDenSixtyFive r
noncomputable def symOtherSixtyFive (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 64) / symDenSixtyFive r
noncomputable def symValueSixtyFive (r : ℝ) : ℝ :=
  (r ^ 3 + 192 * r ^ 2 - 192 * r - 4096) / symDenSixtyFive r

lemma symDenSixtyFive_pos {r : ℝ} (hr : 0 < r) : 0 < symDenSixtyFive r := by
  unfold symDenSixtyFive
  positivity

set_option maxHeartbeats 64000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_SixtyFiveQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 65) :
    menuCoeff (Finset.univ : Finset (Fin 65)) 2 (SixtyFiveQOfTwo r) a =
      if a = 0 then symZeroSixtyFive r else symOtherSixtyFive r := by
  fin_cases a <;>
    norm_num [SixtyFiveQOfTwo, symZeroSixtyFive, symOtherSixtyFive,
      symDenSixtyFive, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_sixtyfive, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/64-negative sign regime, the absolute sum is
`symValueSixtyFive`. -/
lemma coeffSum_SixtyFiveQOfTwo_of_ten_le {r : ℝ} (hr : 10 ≤ r) :
    (∑ a : Fin 65, |menuCoeff (Finset.univ : Finset (Fin 65)) 2
      (SixtyFiveQOfTwo r) a|) = symValueSixtyFive r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenSixtyFive_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 128 * r ^ 2 - 64 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 128 * r - 64) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 64 ≤ 0 := by
    have hnon : 0 ≤ (r - 10) * (r + 8) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroSixtyFive r := div_nonneg hzeroNum hD.le
  have hother : symOtherSixtyFive r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 65)) 2
      (SixtyFiveQOfTwo r) 0| = symZeroSixtyFive r := by
    rw [menuCoeff_SixtyFiveQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 65)),
      |menuCoeff (Finset.univ : Finset (Fin 65)) 2 (SixtyFiveQOfTwo r) a| =
        -symOtherSixtyFive r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_SixtyFiveQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 65, |menuCoeff (Finset.univ : Finset (Fin 65)) 2
      (SixtyFiveQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 65)) 2 (SixtyFiveQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 65)),
          |menuCoeff (Finset.univ : Finset (Fin 65)) 2 (SixtyFiveQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 65))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 65)).card : ℝ) = 64 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueSixtyFive symZeroSixtyFive symOtherSixtyFive
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 65. -/
theorem SixtyFiveQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 65 ≤ K)
    {r : ℝ} (hr : 10 ≤ r) :
    symValueSixtyFive r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h65 : MenuMeanBound (Fin 65) 65 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 65))) (by exact ⟨0, by simp⟩) (by simp)
    (q := SixtyFiveQOfTwo r) (fun a _ => SixtyFiveQOfTwo_pos (by linarith) a) h65
  rwa [coeffSum_SixtyFiveQOfTwo_of_ten_le hr] at hle

/-- The rational symmetric ratio `64 / scalarCenterSixtyFive`. -/
noncomputable def witnessRSixtyFive : ℝ := (6400000000000000000000000000000000000000000000000000000000 / 200330696530178079280660356596529390134276801811181454459)

/-- Exact absolute-coefficient-sum value at `witnessRSixtyFive`. -/
noncomputable def witnessValueSixtyFive : ℝ := (428555471710358571502489858153884870625850790259847031595319601104674672147531819688524632809769586133233935636675725984005248251911686608489091849607369753526758440775421 / 204264633812444050749287748152647962853400521107031096871699459153184389958607850165851486560514661191522326166788074015994751748088313391510908150392630246473241559224579)

lemma witnessRSixtyFive_eq_64_div_scalarCenterSixtyFive :
    witnessRSixtyFive = 64 / scalarCenterSixtyFive := by
  norm_num [witnessRSixtyFive, scalarCenterSixtyFive]

lemma witnessRSixtyFive_ten_le : 10 ≤ witnessRSixtyFive := by
  norm_num [witnessRSixtyFive]

lemma symValueSixtyFive_witnessRSixtyFive :
    symValueSixtyFive witnessRSixtyFive = witnessValueSixtyFive := by
  norm_num [symValueSixtyFive, symDenSixtyFive, witnessRSixtyFive,
    witnessValueSixtyFive]

lemma coeffSum_witnessRSixtyFive :
    (∑ a : Fin 65, |menuCoeff (Finset.univ : Finset (Fin 65)) 2
      (SixtyFiveQOfTwo witnessRSixtyFive) a|) = witnessValueSixtyFive := by
  rw [coeffSum_SixtyFiveQOfTwo_of_ten_le witnessRSixtyFive_ten_le]
  exact symValueSixtyFive_witnessRSixtyFive

theorem witnessValueSixtyFive_le_sharpMenuConstant {K : ℕ} (hK : 65 ≤ K) :
    witnessValueSixtyFive ≤ sharpMenuConstant K 2 := by
  have h := SixtyFiveQOfTwo_le_sharpMenuConstant hK
    (r := witnessRSixtyFive) witnessRSixtyFive_ten_le
  rwa [symValueSixtyFive_witnessRSixtyFive] at h

/-- Rational bracket for the sixty-five-entry sharp constant. -/
theorem sharpMenuConstant_sixtyfive_two_bracket :
    witnessValueSixtyFive ≤ sharpMenuConstant 65 2 ∧
      sharpMenuConstant 65 2 ≤ SixtyFiveCap :=
  ⟨witnessValueSixtyFive_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_sixtyfive_two_le_sixtyfiveCap⟩

lemma sixtyfive_two_bracket_width_lt_1e50 :
    0 < SixtyFiveCap - witnessValueSixtyFive ∧
      SixtyFiveCap - witnessValueSixtyFive < 1 / 10 ^ 50 := by
  constructor <;> norm_num [SixtyFiveCap, witnessValueSixtyFive]

end SafeAgents.Rough.Cap4.SixtyFiveTwoMergeM3

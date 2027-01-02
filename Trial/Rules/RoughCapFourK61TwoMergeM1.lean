import Trial.Rules.RoughCapFourK60TwoMergeM5

/-!
# Sixty-one-entry exponent-two cap by merging negative coefficients

For at most sixty-one entries there are at most sixty negative coefficients.
Cauchy--Schwarz and the general normalized merge reduce the absolute
coefficient sum to `120 / (60 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻⁵⁰`.

The maximizing critical point satisfies
`X⁴ - 240X³ - 360X² - 240X + 3600 = 0`.  The rational center used below is a
65-decimal truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.SixtyOneTwoMergeM1

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 61` -/

/-- Positive scalar cap for the sixty-one-entry envelope. -/
noncomputable def SixtyOnePosCap : ℝ := (7709105029997474642935480498569351635832572295055154959953888613 / 5000000000000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for sixty-one entries at exponent two. -/
noncomputable def SixtyOneCap : ℝ := (5209105029997474642935480498569351635832572295055154959953888613 / 2500000000000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterSixtyOne : ℝ := (24369223056382335109568847746755658904360084998999824702061840899 / 12500000000000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearSixtyOne : ℝ := (267296806478571708725067271765381319336134615567787743051227354497821715499465662696886837577286329478912750427541775796373783087 / 31250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffSixtyOne : ℝ := (4421198779268601128377219908823635672014886577018063285177174175484777671162092273004653248186040060035890630870629832280393225639 / 781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantSixtyOne : ℝ := (15223036084244392262574248995885636380455467600207022409736409841794003427473151484841177302293495582140794058394106536665490377170839971412459539906022965812576636253265365828743109424991463513 / 4882812500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 60` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_sixtyone_le_sixtyonePosCap {X : ℝ} (hX : 0 ≤ X) :
    120 / (60 + X ^ 2) - 1 / (1 + X) ≤ SixtyOnePosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 60 + X ^ 2 := by positivity
  have hden : 0 < (60 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 120 / (60 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 120 * X + 60) / ((60 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ SixtyOnePosCap * X + scalarSquareLinearSixtyOne := by
    have hmul : 0 ≤ SixtyOnePosCap * X :=
      mul_nonneg (by norm_num [SixtyOnePosCap]) hX
    have hq : 0 ≤ scalarSquareLinearSixtyOne := by
      norm_num [scalarSquareLinearSixtyOne]
    linarith
  have hprod : 0 ≤ (SixtyOnePosCap * X + scalarSquareLinearSixtyOne) *
      (X - scalarCenterSixtyOne) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffSixtyOne * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffSixtyOne]) hX
  have hconst : 0 ≤ scalarConstantSixtyOne := by
    norm_num [scalarConstantSixtyOne]
  have hid : SixtyOnePosCap * ((60 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 120 * X + 60) =
      (SixtyOnePosCap * X + scalarSquareLinearSixtyOne) *
          (X - scalarCenterSixtyOne) ^ 2 +
        scalarLinearCoeffSixtyOne * X + scalarConstantSixtyOne := by
    simp only [SixtyOnePosCap, scalarSquareLinearSixtyOne, scalarCenterSixtyOne,
      scalarLinearCoeffSixtyOne, scalarConstantSixtyOne]
    ring_nf
  have hP : 0 ≤ SixtyOnePosCap * ((60 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 120 * X + 60) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the sixty-one-entry scalar envelope. -/
lemma normalized_sixtyone_le_sixtyonePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 60 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ SixtyOnePosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 60 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 120 / (60 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_sixtyone_le_sixtyonePosCap hX)

/-- Sixty-one-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_sixtyoneCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 61) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ SixtyOneCap := by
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
    (A := A) (t := t) 61 (by norm_num) ht hcard hp hpsum
    (c := SixtyOnePosCap)
    (fun hX hXY => normalized_sixtyone_le_sixtyonePosCap_of_sq_sum_le hX hXY)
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
        2 * SixtyOnePosCap - 1 := hbound
    _ = SixtyOneCap := by norm_num [SixtyOnePosCap, SixtyOneCap]

/-- The sixty-one-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_sixtyone_two_sixtyoneCap :
    MenuMeanBound (Fin 61) 61 2 SixtyOneCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_sixtyoneCap ht hcard hq

/-- The sixty-one-entry cap uniformly over all action types. -/
lemma universalMenuBound_sixtyone_two_sixtyoneCap :
    UniversalMenuBound 61 2 SixtyOneCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_sixtyoneCap ht hcard hq

/-- Upper bound for the sharp sixty-one-entry exponent-two constant. -/
lemma sharpMenuConstant_sixtyone_two_le_sixtyoneCap :
    sharpMenuConstant 61 2 ≤ SixtyOneCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_sixtyone_two_sixtyoneCap


/-! ## A matching symmetric sixty-one-entry witness -/

/-- Expansion of a finite sum over `Fin 61`. -/
lemma sum_univ_sixtyone {M : Type} [AddCommMonoid M] (f : Fin 61 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 + f 49 + f 50 + f 51 + f 52 + f 53 + f 54 + f 55 + f 56 + f 57 + f 58 + f 59 + f 60 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.SixtyTwoMergeM5.sum_univ_sixty
      (fun i : Fin 60 => f i.castSucc)]
  rfl

/-- The symmetric sixty-one-entry menu `(1, r, ..., r)`. -/
noncomputable def SixtyOneQOfTwo (r : ℝ) : Fin 61 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma SixtyOneQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < SixtyOneQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [SixtyOneQOfTwo, hr]

noncomputable def symDenSixtyOne (r : ℝ) : ℝ := (r ^ 2 + 60) * (r + 60)
noncomputable def symZeroSixtyOne (r : ℝ) : ℝ :=
  (r ^ 3 + 120 * r ^ 2 - 60 * r) / symDenSixtyOne r
noncomputable def symOtherSixtyOne (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 60) / symDenSixtyOne r
noncomputable def symValueSixtyOne (r : ℝ) : ℝ :=
  (r ^ 3 + 180 * r ^ 2 - 180 * r - 3600) / symDenSixtyOne r

lemma symDenSixtyOne_pos {r : ℝ} (hr : 0 < r) : 0 < symDenSixtyOne r := by
  unfold symDenSixtyOne
  positivity

set_option maxHeartbeats 32000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_SixtyOneQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 61) :
    menuCoeff (Finset.univ : Finset (Fin 61)) 2 (SixtyOneQOfTwo r) a =
      if a = 0 then symZeroSixtyOne r else symOtherSixtyOne r := by
  fin_cases a <;>
    norm_num [SixtyOneQOfTwo, symZeroSixtyOne, symOtherSixtyOne,
      symDenSixtyOne, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_sixtyone, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/60-negative sign regime, the absolute sum is
`symValueSixtyOne`. -/
lemma coeffSum_SixtyOneQOfTwo_of_nine_le {r : ℝ} (hr : 9 ≤ r) :
    (∑ a : Fin 61, |menuCoeff (Finset.univ : Finset (Fin 61)) 2
      (SixtyOneQOfTwo r) a|) = symValueSixtyOne r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenSixtyOne_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 120 * r ^ 2 - 60 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 120 * r - 60) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 60 ≤ 0 := by
    have hnon : 0 ≤ (r - 9) * (r + 7) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroSixtyOne r := div_nonneg hzeroNum hD.le
  have hother : symOtherSixtyOne r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 61)) 2
      (SixtyOneQOfTwo r) 0| = symZeroSixtyOne r := by
    rw [menuCoeff_SixtyOneQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 61)),
      |menuCoeff (Finset.univ : Finset (Fin 61)) 2 (SixtyOneQOfTwo r) a| =
        -symOtherSixtyOne r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_SixtyOneQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 61, |menuCoeff (Finset.univ : Finset (Fin 61)) 2
      (SixtyOneQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 61)) 2 (SixtyOneQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 61)),
          |menuCoeff (Finset.univ : Finset (Fin 61)) 2 (SixtyOneQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 61))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 61)).card : ℝ) = 60 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueSixtyOne symZeroSixtyOne symOtherSixtyOne
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 61. -/
theorem SixtyOneQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 61 ≤ K)
    {r : ℝ} (hr : 9 ≤ r) :
    symValueSixtyOne r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h61 : MenuMeanBound (Fin 61) 61 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 61))) (by exact ⟨0, by simp⟩) (by simp)
    (q := SixtyOneQOfTwo r) (fun a _ => SixtyOneQOfTwo_pos (by linarith) a) h61
  rwa [coeffSum_SixtyOneQOfTwo_of_nine_le hr] at hle

/-- The rational symmetric ratio `60 / scalarCenterSixtyOne`. -/
noncomputable def witnessRSixtyOne : ℝ := (750000000000000000000000000000000000000000000000000000000000000000 / 24369223056382335109568847746755658904360084998999824702061840899)

/-- Exact absolute-coefficient-sum value at `witnessRSixtyOne`. -/
noncomputable def witnessValueSixtyOne : ℝ := (12554595106932788118823562242242205293588121176555347448785721397812735656170449338611828420384624579878124817746752724380641783003584186485376529219437751910457642413060507284243191052338096841 / 6025312906264665268915240437486604554521336400365195528821507695051135591051863200754719700298733757835465954661103013941985623471415813514623470780562248089542357586939492715756808947661903159)

lemma witnessRSixtyOne_eq_60_div_scalarCenterSixtyOne :
    witnessRSixtyOne = 60 / scalarCenterSixtyOne := by
  norm_num [witnessRSixtyOne, scalarCenterSixtyOne]

lemma witnessRSixtyOne_nine_le : 9 ≤ witnessRSixtyOne := by
  norm_num [witnessRSixtyOne]

lemma symValueSixtyOne_witnessRSixtyOne :
    symValueSixtyOne witnessRSixtyOne = witnessValueSixtyOne := by
  norm_num [symValueSixtyOne, symDenSixtyOne, witnessRSixtyOne,
    witnessValueSixtyOne]

lemma coeffSum_witnessRSixtyOne :
    (∑ a : Fin 61, |menuCoeff (Finset.univ : Finset (Fin 61)) 2
      (SixtyOneQOfTwo witnessRSixtyOne) a|) = witnessValueSixtyOne := by
  rw [coeffSum_SixtyOneQOfTwo_of_nine_le witnessRSixtyOne_nine_le]
  exact symValueSixtyOne_witnessRSixtyOne

theorem witnessValueSixtyOne_le_sharpMenuConstant {K : ℕ} (hK : 61 ≤ K) :
    witnessValueSixtyOne ≤ sharpMenuConstant K 2 := by
  have h := SixtyOneQOfTwo_le_sharpMenuConstant hK
    (r := witnessRSixtyOne) witnessRSixtyOne_nine_le
  rwa [symValueSixtyOne_witnessRSixtyOne] at h

/-- Rational bracket for the sixty-one-entry sharp constant. -/
theorem sharpMenuConstant_sixtyone_two_bracket :
    witnessValueSixtyOne ≤ sharpMenuConstant 61 2 ∧
      sharpMenuConstant 61 2 ≤ SixtyOneCap :=
  ⟨witnessValueSixtyOne_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_sixtyone_two_le_sixtyoneCap⟩

lemma sixtyone_two_bracket_width_lt_1e50 :
    0 < SixtyOneCap - witnessValueSixtyOne ∧
      SixtyOneCap - witnessValueSixtyOne < 1 / 10 ^ 50 := by
  constructor <;> norm_num [SixtyOneCap, witnessValueSixtyOne]

end SafeAgents.Rough.Cap4.SixtyOneTwoMergeM1

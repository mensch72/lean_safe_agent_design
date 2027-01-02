import Trial.Rules.RoughCapFourK63TwoMergeM9

/-!
# Sixty-four-entry exponent-two cap by merging negative coefficients

For at most sixty-four entries there are at most sixty-three negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `126 / (63 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a bracket of width below `10⁻⁵⁰`.

The maximizing critical point satisfies
`X⁴ - 252X³ - 378X² - 252X + 3969 = 0`.  The rational center used below is a
65-decimal truncation of its relevant positive root; the cap is
rounded upward at 64 decimal places.  All subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.SixtyFourTwoMergeM9

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 64` -/

/-- Positive scalar cap for the sixty-four-entry envelope. -/
noncomputable def SixtyFourPosCap : ℝ := (154726945972994439474464635200258029855427325790713794638859629 / 100000000000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for sixty-four entries at exponent two. -/
noncomputable def SixtyFourCap : ℝ := (104726945972994439474464635200258029855427325790713794638859629 / 50000000000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterSixtyFour : ℝ := (199007918031325112115918275759337563367668630329941721989862146263 / 100000000000000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearSixtyFour : ℝ := (43528234680080668529071133558458285065695377454608875275300664760385044883684555547197343686824011084538679785664124344723916427 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffSixtyFour : ℝ := (4508589945376642213553855016808029628491354240506475743063598478234554728682689760975881088366089112251322625480425784851787086903 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantSixtyFour : ℝ := (152231009107584226878862662938682255520814037689532023284448428618142884034664096394019926043839132779800448829903985376644925329733765767473547256575561560071591377467428947723793581362640768837 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 63` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_sixtyfour_le_sixtyfourPosCap {X : ℝ} (hX : 0 ≤ X) :
    126 / (63 + X ^ 2) - 1 / (1 + X) ≤ SixtyFourPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 63 + X ^ 2 := by positivity
  have hden : 0 < (63 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 126 / (63 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 126 * X + 63) / ((63 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ SixtyFourPosCap * X + scalarSquareLinearSixtyFour := by
    have hmul : 0 ≤ SixtyFourPosCap * X :=
      mul_nonneg (by norm_num [SixtyFourPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearSixtyFour := by
      norm_num [scalarSquareLinearSixtyFour]
    linarith
  have hprod : 0 ≤ (SixtyFourPosCap * X + scalarSquareLinearSixtyFour) *
      (X - scalarCenterSixtyFour) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffSixtyFour * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffSixtyFour]) hX
  have hconst : 0 ≤ scalarConstantSixtyFour := by
    norm_num [scalarConstantSixtyFour]
  have hid : SixtyFourPosCap * ((63 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 126 * X + 63) =
      (SixtyFourPosCap * X + scalarSquareLinearSixtyFour) *
          (X - scalarCenterSixtyFour) ^ 2 +
        scalarLinearCoeffSixtyFour * X + scalarConstantSixtyFour := by
    simp only [SixtyFourPosCap, scalarSquareLinearSixtyFour, scalarCenterSixtyFour,
      scalarLinearCoeffSixtyFour, scalarConstantSixtyFour]
    ring_nf
  have hP : 0 ≤ SixtyFourPosCap * ((63 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 126 * X + 63) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the sixty-four-entry scalar envelope. -/
lemma normalized_sixtyfour_le_sixtyfourPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 63 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ SixtyFourPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 63 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 126 / (63 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_sixtyfour_le_sixtyfourPosCap hX)

/-- Sixty-four-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_sixtyfourCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 64) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ SixtyFourCap := by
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
    (A := A) (t := t) 64 (by norm_num) ht hcard hp hpsum
    (c := SixtyFourPosCap)
    (fun hX hXY => normalized_sixtyfour_le_sixtyfourPosCap_of_sq_sum_le hX hXY)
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
        2 * SixtyFourPosCap - 1 := hbound
    _ = SixtyFourCap := by norm_num [SixtyFourPosCap, SixtyFourCap]

/-- The sixty-four-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_sixtyfour_two_sixtyfourCap :
    MenuMeanBound (Fin 64) 64 2 SixtyFourCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_sixtyfourCap ht hcard hq

/-- The sixty-four-entry cap uniformly over all action types. -/
lemma universalMenuBound_sixtyfour_two_sixtyfourCap :
    UniversalMenuBound 64 2 SixtyFourCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_sixtyfourCap ht hcard hq

/-- Upper bound for the sharp sixty-four-entry exponent-two constant. -/
lemma sharpMenuConstant_sixtyfour_two_le_sixtyfourCap :
    sharpMenuConstant 64 2 ≤ SixtyFourCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_sixtyfour_two_sixtyfourCap


/-! ## A matching symmetric sixty-four-entry witness -/

/-- Expansion of a finite sum over `Fin 64`. -/
lemma sum_univ_sixtyfour {M : Type} [AddCommMonoid M] (f : Fin 64 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 + f 49 + f 50 + f 51 + f 52 + f 53 + f 54 + f 55 + f 56 + f 57 + f 58 + f 59 + f 60 + f 61 + f 62 + f 63 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.SixtyThreeTwoMergeM9.sum_univ_sixtythree
      (fun i : Fin 63 => f i.castSucc)]
  rfl

/-- The symmetric sixty-four-entry menu `(1, r, ..., r)`. -/
noncomputable def SixtyFourQOfTwo (r : ℝ) : Fin 64 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma SixtyFourQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < SixtyFourQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [SixtyFourQOfTwo, hr]

noncomputable def symDenSixtyFour (r : ℝ) : ℝ := (r ^ 2 + 63) * (r + 63)
noncomputable def symZeroSixtyFour (r : ℝ) : ℝ :=
  (r ^ 3 + 126 * r ^ 2 - 63 * r) / symDenSixtyFour r
noncomputable def symOtherSixtyFour (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 63) / symDenSixtyFour r
noncomputable def symValueSixtyFour (r : ℝ) : ℝ :=
  (r ^ 3 + 189 * r ^ 2 - 189 * r - 3969) / symDenSixtyFour r

lemma symDenSixtyFour_pos {r : ℝ} (hr : 0 < r) : 0 < symDenSixtyFour r := by
  unfold symDenSixtyFour
  positivity

set_option maxHeartbeats 64000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_SixtyFourQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 64) :
    menuCoeff (Finset.univ : Finset (Fin 64)) 2 (SixtyFourQOfTwo r) a =
      if a = 0 then symZeroSixtyFour r else symOtherSixtyFour r := by
  fin_cases a <;>
    norm_num [SixtyFourQOfTwo, symZeroSixtyFour, symOtherSixtyFour,
      symDenSixtyFour, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_sixtyfour, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/63-negative sign regime, the absolute sum is
`symValueSixtyFour`. -/
lemma coeffSum_SixtyFourQOfTwo_of_nine_le {r : ℝ} (hr : 9 ≤ r) :
    (∑ a : Fin 64, |menuCoeff (Finset.univ : Finset (Fin 64)) 2
      (SixtyFourQOfTwo r) a|) = symValueSixtyFour r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenSixtyFour_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 126 * r ^ 2 - 63 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 126 * r - 63) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 63 ≤ 0 := by
    have hnon : 0 ≤ (r - 9) * (r + 7) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroSixtyFour r := div_nonneg hzeroNum hD.le
  have hother : symOtherSixtyFour r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 64)) 2
      (SixtyFourQOfTwo r) 0| = symZeroSixtyFour r := by
    rw [menuCoeff_SixtyFourQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 64)),
      |menuCoeff (Finset.univ : Finset (Fin 64)) 2 (SixtyFourQOfTwo r) a| =
        -symOtherSixtyFour r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_SixtyFourQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 64, |menuCoeff (Finset.univ : Finset (Fin 64)) 2
      (SixtyFourQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 64)) 2 (SixtyFourQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 64)),
          |menuCoeff (Finset.univ : Finset (Fin 64)) 2 (SixtyFourQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 64))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 64)).card : ℝ) = 63 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueSixtyFour symZeroSixtyFour symOtherSixtyFour
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 64. -/
theorem SixtyFourQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 64 ≤ K)
    {r : ℝ} (hr : 9 ≤ r) :
    symValueSixtyFour r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h64 : MenuMeanBound (Fin 64) 64 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 64))) (by exact ⟨0, by simp⟩) (by simp)
    (q := SixtyFourQOfTwo r) (fun a _ => SixtyFourQOfTwo_pos (by linarith) a) h64
  rwa [coeffSum_SixtyFourQOfTwo_of_nine_le hr] at hle

/-- The rational symmetric ratio `63 / scalarCenterSixtyFour`. -/
noncomputable def witnessRSixtyFour : ℝ := (6300000000000000000000000000000000000000000000000000000000000000000 / 199007918031325112115918275759337563367668630329941721989862146263)

/-- Exact absolute-coefficient-sum value at `witnessRSixtyFour`. -/
noncomputable def witnessValueSixtyFour : ℝ := (419362179924150617396306359953565019937558184688603417840876001600428111906732534985597024158942186979836217298403970624338779634805366279359642158631933884252861784922950918568895658702265327786553 / 200216943226956142198289254143344414739878979670177087391540842902471881450179789850099871788025718528485954393323440205582659392160833720640357841368066115747138215077049081431104341297734672213447)

lemma witnessRSixtyFour_eq_63_div_scalarCenterSixtyFour :
    witnessRSixtyFour = 63 / scalarCenterSixtyFour := by
  norm_num [witnessRSixtyFour, scalarCenterSixtyFour]

lemma witnessRSixtyFour_nine_le : 9 ≤ witnessRSixtyFour := by
  norm_num [witnessRSixtyFour]

lemma symValueSixtyFour_witnessRSixtyFour :
    symValueSixtyFour witnessRSixtyFour = witnessValueSixtyFour := by
  norm_num [symValueSixtyFour, symDenSixtyFour, witnessRSixtyFour,
    witnessValueSixtyFour]

lemma coeffSum_witnessRSixtyFour :
    (∑ a : Fin 64, |menuCoeff (Finset.univ : Finset (Fin 64)) 2
      (SixtyFourQOfTwo witnessRSixtyFour) a|) = witnessValueSixtyFour := by
  rw [coeffSum_SixtyFourQOfTwo_of_nine_le witnessRSixtyFour_nine_le]
  exact symValueSixtyFour_witnessRSixtyFour

theorem witnessValueSixtyFour_le_sharpMenuConstant {K : ℕ} (hK : 64 ≤ K) :
    witnessValueSixtyFour ≤ sharpMenuConstant K 2 := by
  have h := SixtyFourQOfTwo_le_sharpMenuConstant hK
    (r := witnessRSixtyFour) witnessRSixtyFour_nine_le
  rwa [symValueSixtyFour_witnessRSixtyFour] at h

/-- Rational bracket for the sixty-four-entry sharp constant. -/
theorem sharpMenuConstant_sixtyfour_two_bracket :
    witnessValueSixtyFour ≤ sharpMenuConstant 64 2 ∧
      sharpMenuConstant 64 2 ≤ SixtyFourCap :=
  ⟨witnessValueSixtyFour_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_sixtyfour_two_le_sixtyfourCap⟩

lemma sixtyfour_two_bracket_width_lt_1e50 :
    0 < SixtyFourCap - witnessValueSixtyFour ∧
      SixtyFourCap - witnessValueSixtyFour < 1 / 10 ^ 50 := by
  constructor <;> norm_num [SixtyFourCap, witnessValueSixtyFour]

end SafeAgents.Rough.Cap4.SixtyFourTwoMergeM9

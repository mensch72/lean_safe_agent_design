import Trial.Rules.RoughCapFourK27TwoMerge

/-!
# Twenty-eight-entry exponent-two cap by merging negative coefficients

For at most twenty-eight entries there are at most twenty-seven negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `54 / (27 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻³⁴`.

The maximizing critical point satisfies
`X⁴ - 108X³ - 162X² - 108X + 729 = 0`.  The rational center used below is a
40-digit truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.TwentyEightTwoMergeM6

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 28` -/

/-- Positive scalar cap for the twenty-eight-entry envelope. -/
noncomputable def TwentyEightPosCap : ℝ := (28961332398252468569095453049340786899 / 20000000000000000000000000000000000000)

/-- Absolute-coefficient cap for twenty-eight entries at exponent two. -/
noncomputable def TwentyEightCap : ℝ := (18961332398252468569095453049340786899 / 10000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterTwentyEight : ℝ := (13724313198119854817212331708228760128011 / 10000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearTwentyEight : ℝ := (642281058459734844565212296374410109686697734889979009877373932202178711727889 / 100000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffTwentyEight : ℝ := (395029525360881887959310375425916467624666822262839373650460419497148863916396337 / 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantTwentyEight : ℝ := (1118042302703862760492607049454632009651360930391540725530987952322831570910663831247583394130170044400269453048689501431 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 27` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_twentyeight_le_twentyEightPosCap {X : ℝ} (hX : 0 ≤ X) :
    54 / (27 + X ^ 2) - 1 / (1 + X) ≤ TwentyEightPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 27 + X ^ 2 := by positivity
  have hden : 0 < (27 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 54 / (27 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 54 * X + 27) / ((27 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ TwentyEightPosCap * X + scalarSquareLinearTwentyEight := by
    have hmul : 0 ≤ TwentyEightPosCap * X :=
      mul_nonneg (by norm_num [TwentyEightPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearTwentyEight := by
      norm_num [scalarSquareLinearTwentyEight]
    linarith
  have hprod : 0 ≤ (TwentyEightPosCap * X + scalarSquareLinearTwentyEight) *
      (X - scalarCenterTwentyEight) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffTwentyEight * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffTwentyEight]) hX
  have hconst : 0 ≤ scalarConstantTwentyEight := by
    norm_num [scalarConstantTwentyEight]
  have hid : TwentyEightPosCap * ((27 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 54 * X + 27) =
      (TwentyEightPosCap * X + scalarSquareLinearTwentyEight) *
          (X - scalarCenterTwentyEight) ^ 2 +
        scalarLinearCoeffTwentyEight * X + scalarConstantTwentyEight := by
    simp only [TwentyEightPosCap, scalarSquareLinearTwentyEight, scalarCenterTwentyEight,
      scalarLinearCoeffTwentyEight, scalarConstantTwentyEight]
    ring
  have hP : 0 ≤ TwentyEightPosCap * ((27 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 54 * X + 27) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the twenty-eight-entry scalar envelope. -/
lemma normalized_twentyeight_le_twentyEightPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 27 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ TwentyEightPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 27 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 54 / (27 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_twentyeight_le_twentyEightPosCap hX)

/-- Twenty-eight-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_twentyEightCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 28) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ TwentyEightCap := by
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
    (A := A) (t := t) 28 (by norm_num) ht hcard hp hpsum
    (c := TwentyEightPosCap)
    (fun hX hXY => normalized_twentyeight_le_twentyEightPosCap_of_sq_sum_le hX hXY)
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
        2 * TwentyEightPosCap - 1 := hbound
    _ = TwentyEightCap := by norm_num [TwentyEightPosCap, TwentyEightCap]

/-- The twenty-eight-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_twentyeight_two_twentyEightCap :
    MenuMeanBound (Fin 28) 28 2 TwentyEightCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_twentyEightCap ht hcard hq

/-- The twenty-eight-entry cap uniformly over all action types. -/
lemma universalMenuBound_twentyeight_two_twentyEightCap :
    UniversalMenuBound 28 2 TwentyEightCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_twentyEightCap ht hcard hq

/-- Upper bound for the sharp twenty-eight-entry exponent-two constant. -/
lemma sharpMenuConstant_twentyeight_two_le_twentyEightCap :
    sharpMenuConstant 28 2 ≤ TwentyEightCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_twentyeight_two_twentyEightCap


/-! ## A matching symmetric twenty-eight-entry witness -/

/-- Expansion of a finite sum over `Fin 26`. -/
lemma sum_univ_twentysix {M : Type} [AddCommMonoid M] (f : Fin 26 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.TwentyFiveTwoMergeM6.sum_univ_twentyfive]
  rfl

/-- Expansion of a finite sum over `Fin 27`. -/
lemma sum_univ_twentyseven {M : Type} [AddCommMonoid M] (f : Fin 27 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 := by
  rw [Fin.sum_univ_castSucc, sum_univ_twentysix]
  rfl

/-- Expansion of a finite sum over `Fin 28`. -/
lemma sum_univ_twentyeight {M : Type} [AddCommMonoid M] (f : Fin 28 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 := by
  rw [Fin.sum_univ_castSucc, sum_univ_twentyseven]
  rfl

/-- The symmetric twenty-eight-entry menu `(1, r, ..., r)`. -/
noncomputable def TwentyEightQOfTwo (r : ℝ) : Fin 28 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma TwentyEightQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < TwentyEightQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [TwentyEightQOfTwo, hr]

noncomputable def symDenTwentyEightTwo (r : ℝ) : ℝ := (r ^ 2 + 27) * (r + 27)
noncomputable def symZeroTwentyEightTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 54 * r ^ 2 - 27 * r) / symDenTwentyEightTwo r
noncomputable def symOtherTwentyEightTwo (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 27) / symDenTwentyEightTwo r
noncomputable def symValueTwentyEightTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 81 * r ^ 2 - 81 * r - 729) / symDenTwentyEightTwo r

lemma symDenTwentyEightTwo_pos {r : ℝ} (hr : 0 < r) : 0 < symDenTwentyEightTwo r := by
  unfold symDenTwentyEightTwo
  positivity

set_option maxHeartbeats 2000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_TwentyEightQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 28) :
    menuCoeff (Finset.univ : Finset (Fin 28)) 2 (TwentyEightQOfTwo r) a =
      if a = 0 then symZeroTwentyEightTwo r else symOtherTwentyEightTwo r := by
  fin_cases a <;>
    norm_num [TwentyEightQOfTwo, symZeroTwentyEightTwo, symOtherTwentyEightTwo,
      symDenTwentyEightTwo, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_twentyeight, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/27-negative sign regime, the absolute sum is
`symValueTwentyEightTwo`. -/
lemma coeffSum_TwentyEightQOfTwo_of_seven_le {r : ℝ} (hr : 7 ≤ r) :
    (∑ a : Fin 28, |menuCoeff (Finset.univ : Finset (Fin 28)) 2
      (TwentyEightQOfTwo r) a|) = symValueTwentyEightTwo r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenTwentyEightTwo_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 54 * r ^ 2 - 27 * r := by
    rw [show r ^ 3 + 54 * r ^ 2 - 27 * r =
      r * ((r - 7) * (r + 61) + 400) by ring]
    have hfac : 0 ≤ (r - 7) * (r + 61) :=
      mul_nonneg (by linarith) (by linarith)
    exact mul_nonneg hr0.le (by linarith)
  have hotherNum : -r ^ 2 + 2 * r + 27 ≤ 0 := by
    have hnon : 0 ≤ (r - 7) * (r + 5) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroTwentyEightTwo r := div_nonneg hzeroNum hD.le
  have hother : symOtherTwentyEightTwo r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 28)) 2
      (TwentyEightQOfTwo r) 0| = symZeroTwentyEightTwo r := by
    rw [menuCoeff_TwentyEightQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 28)),
      |menuCoeff (Finset.univ : Finset (Fin 28)) 2 (TwentyEightQOfTwo r) a| =
        -symOtherTwentyEightTwo r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_TwentyEightQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 28, |menuCoeff (Finset.univ : Finset (Fin 28)) 2
      (TwentyEightQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 28)) 2 (TwentyEightQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 28)),
          |menuCoeff (Finset.univ : Finset (Fin 28)) 2 (TwentyEightQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 28))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 28)).card : ℝ) = 27 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueTwentyEightTwo symZeroTwentyEightTwo symOtherTwentyEightTwo
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 28. -/
theorem TwentyEightQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 28 ≤ K)
    {r : ℝ} (hr : 7 ≤ r) :
    symValueTwentyEightTwo r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h28 : MenuMeanBound (Fin 28) 28 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 28))) (by exact ⟨0, by simp⟩) (by simp)
    (q := TwentyEightQOfTwo r) (fun a _ => TwentyEightQOfTwo_pos (by linarith) a) h28
  rwa [coeffSum_TwentyEightQOfTwo_of_seven_le hr] at hle

/-- The rational symmetric ratio `27 / scalarCenterTwentyEight`. -/
noncomputable def witnessRTwentyEight : ℝ := (270000000000000000000000000000000000000000 / 13724313198119854817212331708228760128011)

/-- Exact absolute-coefficient-sum value at `witnessRTwentyEight`. -/
noncomputable def witnessValueTwentyEight : ℝ := (129931166379621696764917293397305148918051611809850380168870356555454141820512983639224999359430059293746518930787401534669 / 68524280704870998514907158482757366122443462805924926765541001849710985997350693940775000640569940706253481069212598465331)

lemma witnessRTwentyEight_eq_27_div_scalarCenterTwentyEight :
    witnessRTwentyEight = 27 / scalarCenterTwentyEight := by
  norm_num [witnessRTwentyEight, scalarCenterTwentyEight]

lemma witnessRTwentyEight_seven_le : 7 ≤ witnessRTwentyEight := by
  norm_num [witnessRTwentyEight]

lemma symValueTwentyEightTwo_witnessRTwentyEight :
    symValueTwentyEightTwo witnessRTwentyEight = witnessValueTwentyEight := by
  norm_num [symValueTwentyEightTwo, symDenTwentyEightTwo, witnessRTwentyEight,
    witnessValueTwentyEight]

lemma coeffSum_witnessRTwentyEight :
    (∑ a : Fin 28, |menuCoeff (Finset.univ : Finset (Fin 28)) 2
      (TwentyEightQOfTwo witnessRTwentyEight) a|) = witnessValueTwentyEight := by
  rw [coeffSum_TwentyEightQOfTwo_of_seven_le witnessRTwentyEight_seven_le]
  exact symValueTwentyEightTwo_witnessRTwentyEight

theorem witnessValueTwentyEight_le_sharpMenuConstant {K : ℕ} (hK : 28 ≤ K) :
    witnessValueTwentyEight ≤ sharpMenuConstant K 2 := by
  have h := TwentyEightQOfTwo_le_sharpMenuConstant hK
    (r := witnessRTwentyEight) witnessRTwentyEight_seven_le
  rwa [symValueTwentyEightTwo_witnessRTwentyEight] at h

/-- Near-optimal exact rational bracket for the twenty-eight-entry sharp constant. -/
theorem sharpMenuConstant_twentyeight_two_bracket :
    witnessValueTwentyEight ≤ sharpMenuConstant 28 2 ∧
      sharpMenuConstant 28 2 ≤ TwentyEightCap :=
  ⟨witnessValueTwentyEight_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_twentyeight_two_le_twentyEightCap⟩

lemma twentyeight_two_bracket_width_lt_1e34 :
    0 < TwentyEightCap - witnessValueTwentyEight ∧
      TwentyEightCap - witnessValueTwentyEight < 1 / 10 ^ 34 := by
  constructor <;> norm_num [TwentyEightCap, witnessValueTwentyEight]

lemma twentyeight_two_bracket_width_lt_1e30 :
    0 < TwentyEightCap - witnessValueTwentyEight ∧
      TwentyEightCap - witnessValueTwentyEight < 1 / 10 ^ 30 := by
  have h := twentyeight_two_bracket_width_lt_1e34
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma twentyeight_two_bracket_width_lt_1e20 :
    0 < TwentyEightCap - witnessValueTwentyEight ∧
      TwentyEightCap - witnessValueTwentyEight < 1 / 10 ^ 20 := by
  have h := twentyeight_two_bracket_width_lt_1e30
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

end SafeAgents.Rough.Cap4.TwentyEightTwoMergeM6

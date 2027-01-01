import Trial.Rules.RoughCapFourTwentyOneTwoMerge

/-!
# Twenty-three-entry exponent-two cap by merging negative coefficients

For at most twenty-three entries there are at most twenty-two negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `44 / (22 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻³⁰`.

The maximizing critical point satisfies
`X⁴ - 88X³ - 132X² - 88X + 484 = 0`.  The rational center used below is a
40-digit truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.TwentyThreeTwoMergeM6

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 23` -/

/-- Positive scalar cap for the twenty-three-entry envelope. -/
noncomputable def TwentyThreePosCap : ℝ := (142293017470015861142460545541227361 / 100000000000000000000000000000000000)

/-- Absolute-coefficient cap for twenty-three entries at exponent two. -/
noncomputable def TwentyThreeCap : ℝ := (92293017470015861142460545541227361 / 50000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterTwentyThree : ℝ := (12479512355535014722376794587000681300347 / 10000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearTwentyThree : ℝ := (2987212556973501946123480438923343305197054019373501959147205954503855194267 / 500000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffTwentyThree : ℝ := (2444662081224608476909907581312759634247511746964737824233539568926457075578531947 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantTwentyThree : ℝ := (6937914658873484579904130365116197368861711195500520463765811683304524649270152661139165597841495903113585617319586104797 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 22` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_twentythree_le_twentyThreePosCap {X : ℝ} (hX : 0 ≤ X) :
    44 / (22 + X ^ 2) - 1 / (1 + X) ≤ TwentyThreePosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 22 + X ^ 2 := by positivity
  have hden : 0 < (22 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 44 / (22 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 44 * X + 22) / ((22 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ TwentyThreePosCap * X + scalarSquareLinearTwentyThree := by
    have hmul : 0 ≤ TwentyThreePosCap * X :=
      mul_nonneg (by norm_num [TwentyThreePosCap]) hX
    have hq : 0 ≤ scalarSquareLinearTwentyThree := by
      norm_num [scalarSquareLinearTwentyThree]
    linarith
  have hprod : 0 ≤ (TwentyThreePosCap * X + scalarSquareLinearTwentyThree) *
      (X - scalarCenterTwentyThree) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffTwentyThree * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffTwentyThree]) hX
  have hconst : 0 ≤ scalarConstantTwentyThree := by
    norm_num [scalarConstantTwentyThree]
  have hid : TwentyThreePosCap * ((22 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 44 * X + 22) =
      (TwentyThreePosCap * X + scalarSquareLinearTwentyThree) *
          (X - scalarCenterTwentyThree) ^ 2 +
        scalarLinearCoeffTwentyThree * X + scalarConstantTwentyThree := by
    simp only [TwentyThreePosCap, scalarSquareLinearTwentyThree, scalarCenterTwentyThree,
      scalarLinearCoeffTwentyThree, scalarConstantTwentyThree]
    ring
  have hP : 0 ≤ TwentyThreePosCap * ((22 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 44 * X + 22) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the twenty-three-entry scalar envelope. -/
lemma normalized_twentythree_le_twentyThreePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 22 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ TwentyThreePosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 22 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 44 / (22 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_twentythree_le_twentyThreePosCap hX)

/-- Twenty-three-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_twentyThreeCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 23) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ TwentyThreeCap := by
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
    (A := A) (t := t) 23 (by norm_num) ht hcard hp hpsum
    (c := TwentyThreePosCap)
    (fun hX hXY => normalized_twentythree_le_twentyThreePosCap_of_sq_sum_le hX hXY)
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
        2 * TwentyThreePosCap - 1 := hbound
    _ = TwentyThreeCap := by norm_num [TwentyThreePosCap, TwentyThreeCap]

/-- The twenty-three-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_twentythree_two_twentyThreeCap :
    MenuMeanBound (Fin 23) 23 2 TwentyThreeCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_twentyThreeCap ht hcard hq

/-- The twenty-three-entry cap uniformly over all action types. -/
lemma universalMenuBound_twentythree_two_twentyThreeCap :
    UniversalMenuBound 23 2 TwentyThreeCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_twentyThreeCap ht hcard hq

/-- Upper bound for the sharp twenty-three-entry exponent-two constant. -/
lemma sharpMenuConstant_twentythree_two_le_twentyThreeCap :
    sharpMenuConstant 23 2 ≤ TwentyThreeCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_twentythree_two_twentyThreeCap


/-! ## A matching symmetric twenty-three-entry witness -/

/-- Expansion of a finite sum over `Fin 22`. -/
lemma sum_univ_twentytwo {M : Type} [AddCommMonoid M] (f : Fin 22 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.TwentyOneTwoMergeM4.sum_univ_twentyone]
  rfl

/-- Expansion of a finite sum over `Fin 23`. -/
lemma sum_univ_twentythree {M : Type} [AddCommMonoid M] (f : Fin 23 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 := by
  rw [Fin.sum_univ_castSucc, sum_univ_twentytwo]
  rfl

/-- The symmetric twenty-three-entry menu `(1, r, ..., r)`. -/
noncomputable def TwentyThreeQOfTwo (r : ℝ) : Fin 23 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma TwentyThreeQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < TwentyThreeQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [TwentyThreeQOfTwo, hr]

noncomputable def symDenTwentyThreeTwo (r : ℝ) : ℝ := (r ^ 2 + 22) * (r + 22)
noncomputable def symZeroTwentyThreeTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 44 * r ^ 2 - 22 * r) / symDenTwentyThreeTwo r
noncomputable def symOtherTwentyThreeTwo (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 22) / symDenTwentyThreeTwo r
noncomputable def symValueTwentyThreeTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 66 * r ^ 2 - 66 * r - 484) / symDenTwentyThreeTwo r

lemma symDenTwentyThreeTwo_pos {r : ℝ} (hr : 0 < r) : 0 < symDenTwentyThreeTwo r := by
  unfold symDenTwentyThreeTwo
  positivity

set_option maxHeartbeats 1000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_TwentyThreeQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 23) :
    menuCoeff (Finset.univ : Finset (Fin 23)) 2 (TwentyThreeQOfTwo r) a =
      if a = 0 then symZeroTwentyThreeTwo r else symOtherTwentyThreeTwo r := by
  fin_cases a <;>
    norm_num [TwentyThreeQOfTwo, symZeroTwentyThreeTwo, symOtherTwentyThreeTwo,
      symDenTwentyThreeTwo, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_twentythree, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/22-negative sign regime, the absolute sum is
`symValueTwentyThreeTwo`. -/
lemma coeffSum_TwentyThreeQOfTwo_of_six_le {r : ℝ} (hr : 6 ≤ r) :
    (∑ a : Fin 23, |menuCoeff (Finset.univ : Finset (Fin 23)) 2
      (TwentyThreeQOfTwo r) a|) = symValueTwentyThreeTwo r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenTwentyThreeTwo_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 44 * r ^ 2 - 22 * r := by
    rw [show r ^ 3 + 44 * r ^ 2 - 22 * r =
      r * (r ^ 2 + 44 * r - 22) by ring]
    exact mul_nonneg hr0.le (by nlinarith [sq_nonneg (r - 6), hr])
  have hotherNum : -r ^ 2 + 2 * r + 22 ≤ 0 := by
    have hnon : 0 ≤ (r - 6) * (r + 4) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hzero : 0 ≤ symZeroTwentyThreeTwo r := div_nonneg hzeroNum hD.le
  have hother : symOtherTwentyThreeTwo r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 23)) 2
      (TwentyThreeQOfTwo r) 0| = symZeroTwentyThreeTwo r := by
    rw [menuCoeff_TwentyThreeQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 23)),
      |menuCoeff (Finset.univ : Finset (Fin 23)) 2 (TwentyThreeQOfTwo r) a| =
        -symOtherTwentyThreeTwo r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_TwentyThreeQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 23, |menuCoeff (Finset.univ : Finset (Fin 23)) 2
      (TwentyThreeQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 23)) 2 (TwentyThreeQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 23)),
          |menuCoeff (Finset.univ : Finset (Fin 23)) 2 (TwentyThreeQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 23))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 23)).card : ℝ) = 22 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueTwentyThreeTwo symZeroTwentyThreeTwo symOtherTwentyThreeTwo
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 23. -/
theorem TwentyThreeQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 23 ≤ K)
    {r : ℝ} (hr : 6 ≤ r) :
    symValueTwentyThreeTwo r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h23 : MenuMeanBound (Fin 23) 23 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 23))) (by exact ⟨0, by simp⟩) (by simp)
    (q := TwentyThreeQOfTwo r) (fun a _ => TwentyThreeQOfTwo_pos (by linarith) a) h23
  rwa [coeffSum_TwentyThreeQOfTwo_of_six_le hr] at hle

/-- The rational symmetric ratio `22 / scalarCenterTwentyThree`. -/
noncomputable def witnessRTwentyThree : ℝ := (220000000000000000000000000000000000000000 / 12479512355535014722376794587000681300347)

/-- Exact absolute-coefficient-sum value at `witnessRTwentyThree`. -/
noncomputable def witnessValueTwentyThree : ℝ := (97749097539130993774850651941410081377597207346419223663466683646624717822852736705624568561364093948034523857606003118077 / 52955846616938113948039091488581830706481028106088886108400641511224318920700855114375431438635906051965476142393996881923)

lemma witnessRTwentyThree_eq_22_div_scalarCenterTwentyThree :
    witnessRTwentyThree = 22 / scalarCenterTwentyThree := by
  norm_num [witnessRTwentyThree, scalarCenterTwentyThree]

lemma witnessRTwentyThree_six_le : 6 ≤ witnessRTwentyThree := by
  norm_num [witnessRTwentyThree]

lemma symValueTwentyThreeTwo_witnessRTwentyThree :
    symValueTwentyThreeTwo witnessRTwentyThree = witnessValueTwentyThree := by
  norm_num [symValueTwentyThreeTwo, symDenTwentyThreeTwo, witnessRTwentyThree,
    witnessValueTwentyThree]

lemma coeffSum_witnessRTwentyThree :
    (∑ a : Fin 23, |menuCoeff (Finset.univ : Finset (Fin 23)) 2
      (TwentyThreeQOfTwo witnessRTwentyThree) a|) = witnessValueTwentyThree := by
  rw [coeffSum_TwentyThreeQOfTwo_of_six_le witnessRTwentyThree_six_le]
  exact symValueTwentyThreeTwo_witnessRTwentyThree

theorem witnessValueTwentyThree_le_sharpMenuConstant {K : ℕ} (hK : 23 ≤ K) :
    witnessValueTwentyThree ≤ sharpMenuConstant K 2 := by
  have h := TwentyThreeQOfTwo_le_sharpMenuConstant hK
    (r := witnessRTwentyThree) witnessRTwentyThree_six_le
  rwa [symValueTwentyThreeTwo_witnessRTwentyThree] at h

/-- Near-optimal exact rational bracket for the twenty-three-entry sharp constant. -/
theorem sharpMenuConstant_twentythree_two_bracket :
    witnessValueTwentyThree ≤ sharpMenuConstant 23 2 ∧
      sharpMenuConstant 23 2 ≤ TwentyThreeCap :=
  ⟨witnessValueTwentyThree_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_twentythree_two_le_twentyThreeCap⟩

lemma twentythree_two_bracket_width_lt_1e34 :
    0 < TwentyThreeCap - witnessValueTwentyThree ∧
      TwentyThreeCap - witnessValueTwentyThree < 1 / 10 ^ 34 := by
  constructor <;> norm_num [TwentyThreeCap, witnessValueTwentyThree]

lemma twentythree_two_bracket_width_lt_1e30 :
    0 < TwentyThreeCap - witnessValueTwentyThree ∧
      TwentyThreeCap - witnessValueTwentyThree < 1 / 10 ^ 30 := by
  have h := twentythree_two_bracket_width_lt_1e34
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma twentythree_two_bracket_width_lt_1e20 :
    0 < TwentyThreeCap - witnessValueTwentyThree ∧
      TwentyThreeCap - witnessValueTwentyThree < 1 / 10 ^ 20 := by
  have h := twentythree_two_bracket_width_lt_1e30
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

end SafeAgents.Rough.Cap4.TwentyThreeTwoMergeM6

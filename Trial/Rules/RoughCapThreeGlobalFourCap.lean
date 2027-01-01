import Trial.Rules.RoughCapThreeExponentFourTight

/-!
# A joint positive-coefficient cap at exponent four

For two nonnegative reciprocal ratios, the power-mean inequality reduces the
positive part of an exponent-four menu coefficient to a one-variable rational
function.  An exact rational square certificate bounds that function by
`1161 / 1000`.  In the two-negative sign case this gives the global
absolute-coefficient cap `661 / 500`.
-/

namespace SafeAgents.Rough.Cap3.GlobalFourCap.M8

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

/-- An exact rational certificate for the scalar positive-coefficient bound.
Every summand on the right is nonnegative for `t ≥ 0`. -/
lemma keyPoly_four_pos_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 4644 * t ^ 7 + 8322 * t ^ 4 - 5678 * t ^ 3 + 161 := by
  have hcert : 4644 * t ^ 7 + 8322 * t ^ 4 - 5678 * t ^ 3 + 161 =
      (8955947099 / 15088640 : ℝ) * (t - 15 / 32) ^ 2 +
      (94497089537 / 772538368 : ℝ) * (t - 1 / 2) ^ 2 +
      (524382550289 / 169747200 : ℝ) * t * (t - 15 / 32) ^ 2 +
      (25264859503409 / 2546208000 : ℝ) * t ^ 2 * (t - 15 / 32) ^ 2 +
      (96903004879 / 39784500 : ℝ) * t ^ 3 * (t - 15 / 32) ^ 2 +
      (35487015619 / 9946125 : ℝ) * t ^ 4 * (t - 7 / 16) ^ 2 +
      (32675208596 / 9946125 : ℝ) * t ^ 5 * (t - 3 / 8) ^ 2 +
      (13514595904 / 9946125 : ℝ) * t ^ 5 * (t - 13 / 32) ^ 2 := by
    ring
  rw [hcert]
  positivity

/-- The scalar positive-coefficient bound after the two-ratio power-mean
reduction. -/
lemma normalized_pos_four_le_1161_1000 {t : ℝ} (ht : 0 ≤ t) :
    4 / (1 + 2 * t ^ 4) - 3 / (1 + 2 * t ^ 3) ≤ 1161 / 1000 := by
  have h₃ : 0 < 1 + 2 * t ^ 3 := by positivity
  have h₄ : 0 < 1 + 2 * t ^ 4 := by positivity
  have hg : 4 / (1 + 2 * t ^ 4) - 3 / (1 + 2 * t ^ 3) =
      (4 * (1 + 2 * t ^ 3) - 3 * (1 + 2 * t ^ 4)) /
        ((1 + 2 * t ^ 4) * (1 + 2 * t ^ 3)) := by
    field_simp [h₃.ne', h₄.ne']
  rw [hg, div_le_iff₀ (mul_pos h₄ h₃)]
  have h := keyPoly_four_pos_nonneg ht
  have hid : (1161 / 1000 : ℝ) * ((1 + 2 * t ^ 4) * (1 + 2 * t ^ 3)) -
      (4 * (1 + 2 * t ^ 3) - 3 * (1 + 2 * t ^ 4)) =
      (4644 * t ^ 7 + 8322 * t ^ 4 - 5678 * t ^ 3 + 161) / 1000 := by
    ring
  have hnonneg : 0 ≤ (1161 / 1000 : ℝ) *
      ((1 + 2 * t ^ 4) * (1 + 2 * t ^ 3)) -
      (4 * (1 + 2 * t ^ 3) - 3 * (1 + 2 * t ^ 4)) := by
    rw [hid]
    exact div_nonneg h (by norm_num)
  linarith

/-- The two-term power-mean inequality needed at exponent four, with an
explicit square factor and a nonnegative cofactor. -/
lemma power_mean_four_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 3 + v ^ 3) ^ 4 ≤ 2 * (u ^ 4 + v ^ 4) ^ 3 := by
  have hfactor : 2 * (u ^ 4 + v ^ 4) ^ 3 - (u ^ 3 + v ^ 3) ^ 4 =
      (u - v) ^ 2 * (u ^ 10 + 2 * u ^ 9 * v + 3 * u ^ 8 * v ^ 2 +
        3 * u ^ 6 * v ^ 4 + 6 * u ^ 5 * v ^ 5 + 3 * u ^ 4 * v ^ 6 +
        3 * u ^ 2 * v ^ 8 + 2 * u * v ^ 9 + v ^ 10) := by
    ring
  have hnonneg : 0 ≤ (u - v) ^ 2 * (u ^ 10 + 2 * u ^ 9 * v +
      3 * u ^ 8 * v ^ 2 + 3 * u ^ 6 * v ^ 4 + 6 * u ^ 5 * v ^ 5 +
      3 * u ^ 4 * v ^ 6 + 3 * u ^ 2 * v ^ 8 + 2 * u * v ^ 9 + v ^ 10) := by
    positivity
  nlinarith

/-- The positive-coefficient estimate from the aggregate power-mean
inequality.  The real cube root supplies the scalar parameter `t`. -/
lemma ratio_pos_four_le_of_power_mean {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 4 ≤ 2 * Y ^ 3) :
    4 / (1 + Y) - 3 / (1 + X) ≤ 1161 / 1000 := by
  let t : ℝ := (X / 2) ^ ((3 : ℝ)⁻¹)
  have ht : 0 ≤ t := Real.rpow_nonneg (by linarith) _
  have ht3 : t ^ 3 = X / 2 := by
    dsimp [t]
    exact Real.rpow_inv_natCast_pow (by linarith) (by norm_num)
  have htX : 2 * t ^ 3 = X := by rw [ht3]; ring
  have hpow' : (2 * t ^ 3) ^ 4 ≤ 2 * Y ^ 3 := by rwa [htX]
  have hcube : (2 * t ^ 4) ^ 3 ≤ Y ^ 3 := by
    nlinarith
  have htY : 2 * t ^ 4 ≤ Y :=
    (pow_le_pow_iff_left₀ (by positivity : 0 ≤ 2 * t ^ 4) hY
      (by norm_num : 3 ≠ 0)).mp hcube
  have hcompare : 4 / (1 + Y) ≤ 4 / (1 + 2 * t ^ 4) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  calc
    4 / (1 + Y) - 3 / (1 + X) ≤ 4 / (1 + 2 * t ^ 4) - 3 / (1 + X) :=
      sub_le_sub_right hcompare _
    _ = 4 / (1 + 2 * t ^ 4) - 3 / (1 + 2 * t ^ 3) := by rw [htX]
    _ ≤ 1161 / 1000 := normalized_pos_four_le_1161_1000 ht

/-- The joint positive-coefficient bound for two nonnegative ratios. -/
lemma two_ratio_pos_four_le_1161_1000 {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    4 / (1 + (u ^ 4 + v ^ 4)) - 3 / (1 + (u ^ 3 + v ^ 3)) ≤
      1161 / 1000 := by
  exact ratio_pos_four_le_of_power_mean (by positivity) (by positivity)
    (power_mean_four_two hu hv)

/-- The same joint bound for a sum of at most two nonnegative ratios. -/
lemma normalized_pos_four_sum_le_1161_1000 {A : Type} [DecidableEq A]
    {s : Finset A} (hcard : s.card ≤ 2) {f : A → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) :
    4 / (1 + ∑ a ∈ s, f a ^ 4) - 3 / (1 + ∑ a ∈ s, f a ^ 3) ≤
      1161 / 1000 := by
  have hc : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases hc with h | h | h
  · have hs : s = ∅ := Finset.card_eq_zero.mp h
    subst s
    norm_num
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h
    simpa using two_ratio_pos_four_le_1161_1000
      (hf x (by simp)) (show 0 ≤ (0 : ℝ) by norm_num)
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h
    simpa only [Finset.sum_pair hxy] using
      (two_ratio_pos_four_le_1161_1000
        (hf x (by simp)) (hf y (by simp)))

variable {A : Type} [DecidableEq A]

/-- Every exponent-four coefficient on a menu of cardinality at most three
has positive part at most `1161 / 1000`. -/
lemma menuCoeff_four_le_1161_1000 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a)
    {a : A} (ha : a ∈ t) : menuCoeff t 4 q a ≤ 1161 / 1000 := by
  classical
  rw [SafeAgents.Rough.Cap3.ExponentFourSharpM8.menuCoeff_four_eq_normalized_erase
    ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  exact normalized_pos_four_sum_le_1161_1000 hcardErase
    (f := fun b => q a / q b) (fun b hb =>
      (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le)

/-- Exact sign-case arithmetic for three coefficients summing to one.  Two
negative coefficients give `2 * P - 1`; one negative coefficient gives the
smaller bound `1 + 2 * (3 / 28)`. -/
lemma abs_sum_three_le_661_500 {x y z : ℝ} (hsum : x + y + z = 1)
    (hx : x ≤ 1161 / 1000) (hy : y ≤ 1161 / 1000) (hz : z ≤ 1161 / 1000)
    (hxneg : -x ≤ 3 / 28) (hyneg : -y ≤ 3 / 28) (hzneg : -z ≤ 3 / 28) :
    |x| + |y| + |z| ≤ 661 / 500 := by
  rcases abs_cases x with ⟨hxabs, hxsign⟩ | ⟨hxabs, hxsign⟩ <;>
    rcases abs_cases y with ⟨hyabs, hysign⟩ | ⟨hyabs, hysign⟩ <;>
    rcases abs_cases z with ⟨hzabs, hzsign⟩ | ⟨hzabs, hzsign⟩ <;>
    rw [hxabs, hyabs, hzabs] <;> nlinarith

/-- The joint positive-coefficient argument gives the global exponent-four
absolute-coefficient cap `661 / 500`. -/
lemma sum_abs_menuCoeff_four_le_661_500 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 4 q a|) ≤ 661 / 500 := by
  classical
  have hneg (a : A) (ha : a ∈ t) : -menuCoeff t 4 q a ≤ 3 / 28 :=
    SafeAgents.Rough.Cap3.ExponentFourTight.neg_menuCoeff_four_le_three_twentyEighth
      ht hcard hq ha
  have hpos (a : A) (ha : a ∈ t) : menuCoeff t 4 q a ≤ 1161 / 1000 :=
    menuCoeff_four_le_1161_1000 ht hcard hq ha
  have hcardpos : 0 < t.card := Finset.card_pos.2 ht
  have hcases : t.card = 1 ∨ t.card = 2 ∨ t.card = 3 := by omega
  rcases hcases with hc | hc | hc
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
    have hsum : menuCoeff ({a} : Finset A) 4 q a + 0 + 0 = 1 := by
      simpa using sum_menuCoeff (t := ({a} : Finset A)) (by simp) hq
    have h := abs_sum_three_le_661_500 hsum
      (hpos a (by simp)) (by norm_num : (0 : ℝ) ≤ 1161 / 1000)
      (by norm_num : (0 : ℝ) ≤ 1161 / 1000)
      (hneg a (by simp)) (by norm_num : -(0 : ℝ) ≤ 3 / 28)
      (by norm_num : -(0 : ℝ) ≤ 3 / 28)
    simpa using h
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
    have hsum : menuCoeff ({a, b} : Finset A) 4 q a +
        menuCoeff ({a, b} : Finset A) 4 q b + 0 = 1 := by
      simpa [hab, hab.symm] using
        (sum_menuCoeff (t := ({a, b} : Finset A)) (by simp) hq)
    have h := abs_sum_three_le_661_500 hsum
      (hpos a (by simp)) (hpos b (by simp))
      (by norm_num : (0 : ℝ) ≤ 1161 / 1000)
      (hneg a (by simp)) (hneg b (by simp))
      (by norm_num : -(0 : ℝ) ≤ 3 / 28)
    simpa [hab, hab.symm, add_assoc] using h
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hc
    have hsum : menuCoeff ({a, b, c} : Finset A) 4 q a +
        menuCoeff ({a, b, c} : Finset A) 4 q b +
        menuCoeff ({a, b, c} : Finset A) 4 q c = 1 := by
      simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using
        (sum_menuCoeff (t := ({a, b, c} : Finset A)) (by simp) hq)
    have h := abs_sum_three_le_661_500 hsum
      (hpos a (by simp)) (hpos b (by simp)) (hpos c (by simp))
      (hneg a (by simp)) (hneg b (by simp)) (hneg c (by simp))
    simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using h

/-- The new cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_three_four_661_500 :
    MenuMeanBound (Fin 3) 3 4 (661 / 500) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_661_500 ht hcard hq

/-- The same cap uniformly over all action types. -/
lemma universalMenuBound_three_four_661_500 :
    UniversalMenuBound 3 4 (661 / 500) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_661_500 ht hcard hq

/-- The sharp universal exponent-four constant is below `4 / 3`, and in
particular strictly below the previous `10 / 7` cap. -/
lemma sharpMenuConstant_three_four_le_661_500 :
    sharpMenuConstant 3 4 ≤ 661 / 500 :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_four_661_500

lemma sharpMenuConstant_three_four_lt_four_thirds :
    sharpMenuConstant 3 4 < 4 / 3 :=
  sharpMenuConstant_three_four_le_661_500.trans_lt (by norm_num)

lemma sharpMenuConstant_three_four_lt_ten_sevenths :
    sharpMenuConstant 3 4 < 10 / 7 :=
  sharpMenuConstant_three_four_le_661_500.trans_lt (by norm_num)

/-- An exact rational evaluation showing that the scalar certificate is
nonvacuous. -/
lemma normalized_pos_four_certificate_half :
    4 / (1 + 2 * (1 / 2 : ℝ) ^ 4) - 3 / (1 + 2 * (1 / 2 : ℝ) ^ 3) =
      52 / 45 := by
  norm_num

end SafeAgents.Rough.Cap3.GlobalFourCap.M8

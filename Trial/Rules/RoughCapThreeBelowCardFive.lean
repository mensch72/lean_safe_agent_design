import Trial.Rules.RoughCapThreeGlobalFourCap
import Trial.Rules.RoughCapThreeHigherExponentWitness

/-!
# A tight exponent-five cap for three-action menus

The positive coefficient bound `581 / 500` comes from an exact rational
square certificate and the two-term power-mean inequality.  The negative-part
bound `3 / 20` has a separate exact certificate.  Sign-case arithmetic gives
the absolute-coefficient cap `2 * (581 / 500) - 1 = 331 / 250`, which is
packaged as a `MenuMeanBound` and bracketed by the existing exact lower
witness at exponent five.
-/

namespace SafeAgents.Rough.Cap3.BelowCardFive.M8

open scoped Real

lemma keyPoly_five_pos_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 2324 * t ^ 9 + 5162 * t ^ 5 - 3838 * t ^ 4 + 81 := by
  have hcert : 2324 * t ^ 9 + 5162 * t ^ 5 - 3838 * t ^ 4 + 81 =
      2324 * t ^ 7 * (t - 1 / 2) ^ 2 +
      (4849800046066 / 17290109375 : ℝ) * t ^ 2 * (t - 11 / 20) ^ 2 +
      (1628804878171066 / 266267684375 : ℝ) * t ^ 3 * (t - 11 / 20) ^ 2 +
      (144379661077227 / 106507073750 : ℝ) * t ^ 4 * (t - 11 / 20) ^ 2 +
      (567333119884 / 255616977 : ℝ) * t ^ 6 * (t - 13 / 25) ^ 2 +
      (2349184798931 / 1278084885 : ℝ) * t ^ 5 * (t - 27 / 50) ^ 2 +
      (50625 / 196 : ℝ) * (t - 14 / 25) ^ 2 +
      (1265625 / 1372 : ℝ) * t * (t - 14 / 25) ^ 2 +
      (30988480209341 / 14083580000 : ℝ) * t ^ 2 * (t - 14 / 25) ^ 2 +
      (26720734664 / 255616977 : ℝ) * t ^ 6 * (t - 53 / 100) ^ 2 := by
    ring
  rw [hcert]
  positivity

lemma neg_bracket_five_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 3 * t ^ 5 - 77 * t + 103 := by
  have hcert : 3 * t ^ 5 - 77 * t + 103 =
      3 * (t - 38 / 25) ^ 2 *
        (t ^ 3 + 2 * (38 / 25) * t ^ 2 + 3 * (38 / 25) ^ 2 * t +
          4 * (38 / 25) ^ 3) +
      (1198915 / 390625 : ℝ) * t + (55037359 / 9765625 : ℝ) := by
    ring
  rw [hcert]
  positivity

lemma keyPoly_five_neg_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 3 * t ^ 9 - 77 * t ^ 5 + 103 * t ^ 4 := by
  have hfactor : 3 * t ^ 9 - 77 * t ^ 5 + 103 * t ^ 4 =
      t ^ 4 * (3 * t ^ 5 - 77 * t + 103) := by ring
  rw [hfactor]
  exact mul_nonneg (by positivity) (neg_bracket_five_nonneg ht)


open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.FiniteMenuCap

/-- The one-variable positive-coefficient inequality at exponent five. -/
lemma normalized_pos_five_le_581_500 {t : ℝ} (ht : 0 ≤ t) :
    5 / (1 + 2 * t ^ 5) - 4 / (1 + 2 * t ^ 4) ≤ 581 / 500 := by
  have h₅ : 0 < 1 + 2 * t ^ 5 := by positivity
  have h₄ : 0 < 1 + 2 * t ^ 4 := by positivity
  have hg : 5 / (1 + 2 * t ^ 5) - 4 / (1 + 2 * t ^ 4) =
      (1 + 10 * t ^ 4 - 8 * t ^ 5) /
        ((1 + 2 * t ^ 5) * (1 + 2 * t ^ 4)) := by
    field_simp [h₅.ne', h₄.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₅ h₄)]
  have h := keyPoly_five_pos_nonneg ht
  have hid : (581 / 500 : ℝ) *
      ((1 + 2 * t ^ 5) * (1 + 2 * t ^ 4)) -
      (1 + 10 * t ^ 4 - 8 * t ^ 5) =
      (2324 * t ^ 9 + 5162 * t ^ 5 - 3838 * t ^ 4 + 81) / 500 := by
    ring
  have hnonneg : 0 ≤ (581 / 500 : ℝ) *
      ((1 + 2 * t ^ 5) * (1 + 2 * t ^ 4)) -
      (1 + 10 * t ^ 4 - 8 * t ^ 5) := by
    rw [hid]
    exact div_nonneg h (by norm_num)
  linarith

/-- The two-term power-mean inequality needed at exponent five. -/
lemma power_mean_five_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 4 + v ^ 4) ^ 5 ≤ 2 * (u ^ 5 + v ^ 5) ^ 4 := by
  have hfactor : 2 * (u ^ 5 + v ^ 5) ^ 4 - (u ^ 4 + v ^ 4) ^ 5 =
      (u - v) ^ 2 * (u ^ 18 + 2 * u ^ 17 * v + 3 * u ^ 16 * v ^ 2 +
        4 * u ^ 15 * v ^ 3 + 4 * u ^ 13 * v ^ 5 + 8 * u ^ 12 * v ^ 6 +
        12 * u ^ 11 * v ^ 7 + 6 * u ^ 10 * v ^ 8 + 6 * u ^ 8 * v ^ 10 +
        12 * u ^ 7 * v ^ 11 + 8 * u ^ 6 * v ^ 12 + 4 * u ^ 5 * v ^ 13 +
        4 * u ^ 3 * v ^ 15 + 3 * u ^ 2 * v ^ 16 + 2 * u * v ^ 17 + v ^ 18) := by
    ring
  have hnonneg : 0 ≤ 2 * (u ^ 5 + v ^ 5) ^ 4 - (u ^ 4 + v ^ 4) ^ 5 := by
    rw [hfactor]
    positivity
  linarith

/-- Reduce the positive coefficient to the scalar certificate using the
power-mean inequality and a real fourth root. -/
lemma ratio_pos_five_le_of_power_mean {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 5 ≤ 2 * Y ^ 4) :
    5 / (1 + Y) - 4 / (1 + X) ≤ 581 / 500 := by
  let t : ℝ := (X / 2) ^ ((4 : ℝ)⁻¹)
  have ht : 0 ≤ t := Real.rpow_nonneg (by linarith) _
  have ht4 : t ^ 4 = X / 2 := by
    dsimp [t]
    exact Real.rpow_inv_natCast_pow (by linarith) (by norm_num)
  have htX : 2 * t ^ 4 = X := by rw [ht4]; ring
  have hpow' : (2 * t ^ 4) ^ 5 ≤ 2 * Y ^ 4 := by rwa [htX]
  have hfour : (2 * t ^ 5) ^ 4 ≤ Y ^ 4 := by
    have hid : (2 * t ^ 5) ^ 4 = (2 * t ^ 4) ^ 5 / 2 := by ring
    rw [hid]
    linarith
  have htY : 2 * t ^ 5 ≤ Y :=
    (pow_le_pow_iff_left₀ (by positivity : 0 ≤ 2 * t ^ 5) hY
      (by norm_num : 4 ≠ 0)).mp hfour
  have hcompare : 5 / (1 + Y) ≤ 5 / (1 + 2 * t ^ 5) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  calc
    5 / (1 + Y) - 4 / (1 + X) ≤ 5 / (1 + 2 * t ^ 5) - 4 / (1 + X) :=
      sub_le_sub_right hcompare _
    _ = 5 / (1 + 2 * t ^ 5) - 4 / (1 + 2 * t ^ 4) := by rw [htX]
    _ ≤ 581 / 500 := normalized_pos_five_le_581_500 ht

/-- The joint positive-coefficient bound for two nonnegative ratios. -/
lemma two_ratio_pos_five_le_581_500 {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    5 / (1 + (u ^ 5 + v ^ 5)) - 4 / (1 + (u ^ 4 + v ^ 4)) ≤
      581 / 500 := by
  exact ratio_pos_five_le_of_power_mean (by positivity) (by positivity)
    (power_mean_five_two hu hv)

/-- The same joint bound for a sum of at most two nonnegative ratios. -/
lemma normalized_pos_five_sum_le_581_500 {A : Type} [DecidableEq A]
    {s : Finset A} (hcard : s.card ≤ 2) {f : A → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) :
    5 / (1 + ∑ a ∈ s, f a ^ 5) - 4 / (1 + ∑ a ∈ s, f a ^ 4) ≤
      581 / 500 := by
  have hc : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases hc with h | h | h
  · have hs : s = ∅ := Finset.card_eq_zero.mp h
    subst s
    norm_num
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h
    simpa using two_ratio_pos_five_le_581_500
      (hf x (by simp)) (show 0 ≤ (0 : ℝ) by norm_num)
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h
    simpa only [Finset.sum_pair hxy] using
      (two_ratio_pos_five_le_581_500
        (hf x (by simp)) (hf y (by simp)))


variable {A : Type} [DecidableEq A]

omit [DecidableEq A] in
/-- Scale the selected entry to one in the exponent-five coefficient formula. -/
lemma menuCoeff_five_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 5 q a =
      5 / (∑ b ∈ t, (q a / q b) ^ 5) -
        4 / (∑ b ∈ t, (q a / q b) ^ 4) := by
  have hZ₄pos : 0 < ∑ b ∈ t, q b ^ (-4 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₅pos : 0 < ∑ b ∈ t, q b ^ (-5 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₄pos : 0 < ∑ b ∈ t, (q a / q b) ^ 4 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₅pos : 0 < ∑ b ∈ t, (q a / q b) ^ 5 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₄ (b : A) (hb : b ∈ t) : q b ^ (-4 : ℝ) = ((q b) ^ 4)⁻¹ := by
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₅ (b : A) (hb : b ∈ t) : q b ^ (-5 : ℝ) = ((q b) ^ 5)⁻¹ := by
    rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₄ : (∑ b ∈ t, (q a / q b) ^ 4) =
      q a ^ 4 * ∑ b ∈ t, q b ^ (-4 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 4) = ∑ b ∈ t, q a ^ 4 * ((q b) ^ 4)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 4 * ∑ b ∈ t, ((q b) ^ 4)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 4 * ∑ b ∈ t, q b ^ (-4 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₄ b hb).symm)
  have hN₅ : (∑ b ∈ t, (q a / q b) ^ 5) =
      q a ^ 5 * ∑ b ∈ t, q b ^ (-5 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 5) = ∑ b ∈ t, q a ^ 5 * ((q b) ^ 5)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 5 * ∑ b ∈ t, ((q b) ^ 5)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 5 * ∑ b ∈ t, q b ^ (-5 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₅ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₄, hN₅]
  field_simp [hZ₄pos.ne', hZ₅pos.ne', hN₄pos.ne', hN₅pos.ne']
  rw [hpow₄ a ha, hpow₅ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-five coefficient using only the other entries' ratios. -/
lemma menuCoeff_five_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 5 q a =
      5 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 5) -
        4 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 4) := by
  classical
  have hsum₄ : (∑ b ∈ t, (q a / q b) ^ 4) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 4 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 4) =
          (q a / q a) ^ 4 + ∑ b ∈ t.erase a, (q a / q b) ^ 4 :=
        (Finset.add_sum_erase t (fun b => (q a / q b) ^ 4) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 4 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₅ : (∑ b ∈ t, (q a / q b) ^ 5) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 5 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 5) =
          (q a / q a) ^ 5 + ∑ b ∈ t.erase a, (q a / q b) ^ 5 :=
        (Finset.add_sum_erase t (fun b => (q a / q b) ^ 5) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 5 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_five_eq_normalized ht hq ha
  rwa [hsum₄, hsum₅] at hcoeff

/-- Every exponent-five coefficient on a menu of cardinality at most three
has positive part at most `581 / 500`. -/
lemma menuCoeff_five_le_581_500 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a)
    {a : A} (ha : a ∈ t) : menuCoeff t 5 q a ≤ 581 / 500 := by
  classical
  rw [menuCoeff_five_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  exact normalized_pos_five_sum_le_581_500 hcardErase
    (f := fun b => q a / q b) (fun b hb =>
      (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le)


/-- The one-ratio negative-part inequality at exponent five. -/
lemma normalized_neg_five_le_three_twentieth {t : ℝ} (ht : 0 ≤ t) :
    4 / (1 + t ^ 4) - 5 / (1 + t ^ 5) ≤ 3 / 20 := by
  have h₄ : 0 < 1 + t ^ 4 := by positivity
  have h₅ : 0 < 1 + t ^ 5 := by positivity
  have hg : 4 / (1 + t ^ 4) - 5 / (1 + t ^ 5) =
      (4 * (1 + t ^ 5) - 5 * (1 + t ^ 4)) /
        ((1 + t ^ 4) * (1 + t ^ 5)) := by
    field_simp [h₄.ne', h₅.ne']
  rw [hg, div_le_iff₀ (mul_pos h₄ h₅)]
  have h := keyPoly_five_neg_nonneg ht
  nlinarith

/-- The same negative-part bound for two nonnegative reciprocal ratios. -/
lemma normalized_neg_five_two_le_three_twentieth {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    4 / (1 + (u ^ 4 + v ^ 4)) - 5 / (1 + (u ^ 5 + v ^ 5)) ≤ 3 / 20 := by
  have h₄ : 0 < 1 + (u ^ 4 + v ^ 4) := by positivity
  have h₅ : 0 < 1 + (u ^ 5 + v ^ 5) := by positivity
  have hg : 4 / (1 + (u ^ 4 + v ^ 4)) - 5 / (1 + (u ^ 5 + v ^ 5)) =
      (4 * (1 + (u ^ 5 + v ^ 5)) - 5 * (1 + (u ^ 4 + v ^ 4))) /
        ((1 + (u ^ 4 + v ^ 4)) * (1 + (u ^ 5 + v ^ 5))) := by
    field_simp [h₄.ne', h₅.ne']
  rw [hg, div_le_iff₀ (mul_pos h₄ h₅)]
  have hu' := keyPoly_five_neg_nonneg hu
  have hv' := keyPoly_five_neg_nonneg hv
  have hcross₁ : 0 ≤ u ^ 4 * v ^ 5 := by positivity
  have hcross₂ : 0 ≤ u ^ 5 * v ^ 4 := by positivity
  nlinarith

/-- The negative-part bound for a sum of at most two nonnegative ratios. -/
lemma normalized_neg_five_sum_le_three_twentieth {s : Finset A}
    (hcard : s.card ≤ 2) {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    4 / (1 + ∑ a ∈ s, f a ^ 4) - 5 / (1 + ∑ a ∈ s, f a ^ 5) ≤ 3 / 20 := by
  have hc : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases hc with h | h | h
  · have hs : s = ∅ := Finset.card_eq_zero.mp h
    subst s
    norm_num
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h
    simpa using normalized_neg_five_le_three_twentieth (hf x (by simp))
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h
    simpa only [Finset.sum_pair hxy] using
      (normalized_neg_five_two_le_three_twentieth
        (hf x (by simp)) (hf y (by simp)))

/-- Every exponent-five coefficient on a menu of cardinality at most three
has negative part at most `3 / 20`. -/
lemma neg_menuCoeff_five_le_three_twentieth {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a)
    {a : A} (ha : a ∈ t) : -menuCoeff t 5 q a ≤ 3 / 20 := by
  classical
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have h := normalized_neg_five_sum_le_three_twentieth hcardErase
    (f := fun b => q a / q b) (fun b hb =>
      (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le)
  rw [menuCoeff_five_eq_normalized_erase ht hq ha]
  linarith


/-- Exact sign-case arithmetic for three coefficients summing to one. -/
lemma abs_sum_three_le_331_250 {x y z : ℝ} (hsum : x + y + z = 1)
    (hx : x ≤ 581 / 500) (hy : y ≤ 581 / 500) (hz : z ≤ 581 / 500)
    (hxneg : -x ≤ 3 / 20) (hyneg : -y ≤ 3 / 20) (hzneg : -z ≤ 3 / 20) :
    |x| + |y| + |z| ≤ 331 / 250 := by
  rcases abs_cases x with ⟨hxabs, hxsign⟩ | ⟨hxabs, hxsign⟩ <;>
    rcases abs_cases y with ⟨hyabs, hysign⟩ | ⟨hyabs, hysign⟩ <;>
    rcases abs_cases z with ⟨hzabs, hzsign⟩ | ⟨hzabs, hzsign⟩ <;>
    rw [hxabs, hyabs, hzabs] <;> nlinarith

/-- The joint exponent-five absolute-coefficient cap `331 / 250`. -/
lemma sum_abs_menuCoeff_five_le_331_250 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ 331 / 250 := by
  classical
  have hneg (a : A) (ha : a ∈ t) : -menuCoeff t 5 q a ≤ 3 / 20 :=
    neg_menuCoeff_five_le_three_twentieth ht hcard hq ha
  have hpos (a : A) (ha : a ∈ t) : menuCoeff t 5 q a ≤ 581 / 500 :=
    menuCoeff_five_le_581_500 ht hcard hq ha
  have hcardpos : 0 < t.card := Finset.card_pos.2 ht
  have hcases : t.card = 1 ∨ t.card = 2 ∨ t.card = 3 := by omega
  rcases hcases with hc | hc | hc
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
    have hsum : menuCoeff ({a} : Finset A) 5 q a + 0 + 0 = 1 := by
      simpa using sum_menuCoeff (t := ({a} : Finset A)) (by simp) hq
    have h := abs_sum_three_le_331_250 hsum
      (hpos a (by simp)) (by norm_num : (0 : ℝ) ≤ 581 / 500)
      (by norm_num : (0 : ℝ) ≤ 581 / 500)
      (hneg a (by simp)) (by norm_num : -(0 : ℝ) ≤ 3 / 20)
      (by norm_num : -(0 : ℝ) ≤ 3 / 20)
    simpa using h
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
    have hsum : menuCoeff ({a, b} : Finset A) 5 q a +
        menuCoeff ({a, b} : Finset A) 5 q b + 0 = 1 := by
      simpa [hab, hab.symm] using
        (sum_menuCoeff (t := ({a, b} : Finset A)) (by simp) hq)
    have h := abs_sum_three_le_331_250 hsum
      (hpos a (by simp)) (hpos b (by simp))
      (by norm_num : (0 : ℝ) ≤ 581 / 500)
      (hneg a (by simp)) (hneg b (by simp))
      (by norm_num : -(0 : ℝ) ≤ 3 / 20)
    simpa [hab, hab.symm, add_assoc] using h
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hc
    have hsum : menuCoeff ({a, b, c} : Finset A) 5 q a +
        menuCoeff ({a, b, c} : Finset A) 5 q b +
        menuCoeff ({a, b, c} : Finset A) 5 q c = 1 := by
      simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using
        (sum_menuCoeff (t := ({a, b, c} : Finset A)) (by simp) hq)
    have h := abs_sum_three_le_331_250 hsum
      (hpos a (by simp)) (hpos b (by simp)) (hpos c (by simp))
      (hneg a (by simp)) (hneg b (by simp)) (hneg c (by simp))
    simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using h


/-- The exponent-five cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_three_five_331_250 :
    MenuMeanBound (Fin 3) 3 5 (331 / 250) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_331_250 ht hcard hq

/-- The same cap uniformly over all action types. -/
lemma universalMenuBound_three_five_331_250 :
    UniversalMenuBound 3 5 (331 / 250) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_331_250 ht hcard hq

/-- The sharp universal exponent-five constant is at most `331 / 250`. -/
lemma sharpMenuConstant_three_five_le_331_250 :
    sharpMenuConstant 3 5 ≤ 331 / 250 :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_five_331_250

/-- The new cap is strictly below the generic cardinality bound. -/
lemma cap_331_250_lt_cardFactor_three_five :
    (331 / 250 : ℝ) < cardFactor 3 5 := by
  norm_num [cardFactor]

lemma sharpMenuConstant_three_five_lt_cardFactor :
    sharpMenuConstant 3 5 < cardFactor 3 5 :=
  sharpMenuConstant_three_five_le_331_250.trans_lt cap_331_250_lt_cardFactor_three_five

/-- The exact rational lower witness is strictly below the new cap. -/
lemma lower_witness_five_lt_331_250 :
    (646771187982277 / 488804488366149 : ℝ) < 331 / 250 := by
  norm_num

/-- A tight exact-rational bracket for the exponent-five sharp constant. -/
lemma sharpMenuConstant_three_five_bracket :
    (646771187982277 / 488804488366149 : ℝ) ≤ sharpMenuConstant 3 5 ∧
      sharpMenuConstant 3 5 ≤ 331 / 250 := by
  constructor
  · exact SafeAgents.Rough.Cap3.HigherExponentWitnessM7.lowerBound_five_47_26
      (by norm_num)
  · exact sharpMenuConstant_three_five_le_331_250

/-- An exact rational evaluation showing that the scalar certificate is nonvacuous. -/
lemma normalized_pos_five_certificate_half :
    5 / (1 + 2 * (1 / 2 : ℝ) ^ 5) - 4 / (1 + 2 * (1 / 2 : ℝ) ^ 4) =
      176 / 153 := by
  norm_num

end SafeAgents.Rough.Cap3.BelowCardFive.M8

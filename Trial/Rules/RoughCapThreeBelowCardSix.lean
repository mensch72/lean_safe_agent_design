import Trial.Rules.RoughCapThreeGlobalFourCap
import Trial.Rules.RoughCapThreeHigherExponentWitness

/-!
# An exponent-six three-action cap below the cardinality factor

The negative-part estimate uses the minimum-scaled coefficient formula.  Its
scalar maximum is `(5 / 6) ^ 11`, certified by an exact square factorization.
The positive-part estimate uses the two-term power-mean reduction and a
four-square rational certificate.  The sign-case argument gives cap `7 / 5`.
-/

namespace SafeAgents.Rough.Cap3.BelowCardSix.M9

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.MenuNormalize
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.UpperM7

variable {A : Type} [DecidableEq A]

/-- The minimum entry is at most the ratio of the exponent-five and
exponent-six negative-power normalizers. -/
lemma min_le_sum_neg_five_div_sum_neg_six {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A}
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) :
    q a₀ ≤ (∑ a ∈ t, q a ^ (-5 : ℝ)) / (∑ a ∈ t, q a ^ (-6 : ℝ)) := by
  have hZ₆ : 0 < ∑ a ∈ t, q a ^ (-6 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-6 : ℝ) ≤ q a ^ (-5 : ℝ) := by
    intro a ha
    rw [show (-5 : ℝ) = 1 + (-6) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₆).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

/-- The exponent-six coefficient as a negative-power weight times a bracket. -/
lemma menuCoeff_six_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 6 q a =
      (q a ^ (-6 : ℝ) / (∑ b ∈ t, q b ^ (-6 : ℝ))) *
        (6 - 5 * q a / ((∑ b ∈ t, q b ^ (-5 : ℝ)) /
          (∑ b ∈ t, q b ^ (-6 : ℝ)))) := by
  have hZ₅ : 0 < ∑ b ∈ t, q b ^ (-5 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₆ : 0 < ∑ b ∈ t, q b ^ (-6 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-5 : ℝ) = q a * q a ^ (-6 : ℝ) := by
    rw [show (-5 : ℝ) = 1 + (-6) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₅.ne', hZ₆.ne']
  rw [hpow]
  ring

/-- The exact scalar maximum behind the exponent-six negative-part bound.
The maximum occurs at `x = 36 / 25`. -/
lemma rpow_neg_six_mul_le {x : ℝ} (hx : 6 / 5 ≤ x) :
    x ^ (-6 : ℝ) * (5 * x - 6) ≤ (5 / 6) ^ 11 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-6 : ℝ) = (x ^ (6 : ℕ))⁻¹ := by
    rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (6 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have hfactor : (5 / 6 : ℝ) ^ 11 * x ^ 6 - (5 * x - 6) =
      ((25 * x - 36) ^ 2 * (78125 * x ^ 4 + 225000 * x ^ 3 +
        486000 * x ^ 2 + 933120 * x + 1679616)) / 362797056 := by
    ring
  have hnonneg : 0 ≤ (5 / 6 : ℝ) ^ 11 * x ^ 6 - (5 * x - 6) := by
    rw [hfactor]
    positivity
  linarith

/-- Every exponent-six menu coefficient has negative part at most
`(5 / 6) ^ 11`, on any nonempty finite menu. -/
lemma neg_menuCoeff_six_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 6 q a ≤ (5 / 6) ^ 11 := by
  let Z₅ : ℝ := ∑ b ∈ t, q b ^ (-5 : ℝ)
  let Z₆ : ℝ := ∑ b ∈ t, q b ^ (-6 : ℝ)
  let μ : ℝ := Z₅ / Z₆
  let x : ℝ := q a / q a₀
  have hZ₅ : 0 < Z₅ := by
    dsimp [Z₅]
    exact sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₆ : 0 < Z₆ := by
    dsimp [Z₆]
    exact sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hμ : 0 < μ := div_pos hZ₅ hZ₆
  have hm : 0 < q a₀ := hq a₀ ha₀
  have hmμ : q a₀ ≤ μ := by
    dsimp [μ, Z₅, Z₆]
    exact min_le_sum_neg_five_div_sum_neg_six ht hq hmin
  have hZ₆min : q a₀ ^ (-6 : ℝ) ≤ Z₆ := by
    dsimp [Z₆]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 6 q a =
      (q a ^ (-6 : ℝ) / Z₆) * (6 - 5 * q a / μ) := by
    dsimp [μ, Z₅, Z₆]
    exact menuCoeff_six_eq_ratio ht hq ha
  have hM : 0 ≤ (5 / 6 : ℝ) ^ 11 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 6 q a
  · linarith
  have hcneg : menuCoeff t 6 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-6 : ℝ) / Z₆ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₆
  have hbracket : 6 - 5 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-6 : ℝ) / Z₆) * (6 - 5 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (6 : ℝ) / 5 < q a / μ := by
    have h1 : 6 < (5 * q a) / μ := by linarith [hbracket]
    have h2 : 6 * μ < 5 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 6 / 5 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-6 : ℝ) = q a₀ ^ (-6 : ℝ) * x ^ (-6 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-6 : ℝ) / Z₆ ≤ x ^ (-6 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₆).2
    have hmul := mul_le_mul_of_nonneg_right hZ₆min
      (Real.rpow_nonneg hx0.le (-6 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 5 * q a / q a₀ - 6 = 5 * x - 6 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-6 : ℝ) / Z₆) * (6 - 5 * q a / μ)) =
        (q a ^ (-6 : ℝ) / Z₆) * (5 * q a / μ - 6) := by ring
    _ ≤ (q a ^ (-6 : ℝ) / Z₆) * (5 * q a / q a₀ - 6) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 5 * q a / μ = 5 * (q a / μ) := by ring
      have h2q0 : 5 * q a / q a₀ = 5 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-6 : ℝ) / Z₆) * (5 * x - 6) := by rw [hfactor]
    _ ≤ x ^ (-6 : ℝ) * (5 * x - 6) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (5 / 6) ^ 11 := rpow_neg_six_mul_le hx

/-- The sharp negative-part constant is below one fifth. -/
lemma neg_six_constant_lt_one_fifth : (5 / 6 : ℝ) ^ 11 < 1 / 5 := by
  norm_num

/-- An exact four-square certificate for the scalar positive-coefficient
bound at `6 / 5`.  The final `24 * t ^ 11` term is nonnegative for `t ≥ 0`. -/
lemma keyPoly_six_pos_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 24 * t ^ 11 + 62 * t ^ 6 - 48 * t ^ 5 + 1 := by
  have hcert : 24 * t ^ 11 + 62 * t ^ 6 - 48 * t ^ 5 + 1 =
      24 * t ^ 11 + (1 - 9 / 4 * t ^ 2) ^ 2 +
        (9 / 2 : ℝ) * (t - 7 / 3 * t ^ 3) ^ 2 +
        (255 / 16 : ℝ) * (t ^ 2 - 128 / 85 * t ^ 3) ^ 2 +
        (231 / 170 : ℝ) * t ^ 6 := by
    ring
  rw [hcert]
  positivity

/-- The scalar positive-coefficient bound after the two-ratio power-mean
reduction. -/
lemma normalized_pos_six_le_six_fifths {t : ℝ} (ht : 0 ≤ t) :
    6 / (1 + 2 * t ^ 6) - 5 / (1 + 2 * t ^ 5) ≤ 6 / 5 := by
  have h₅ : 0 < 1 + 2 * t ^ 5 := by positivity
  have h₆ : 0 < 1 + 2 * t ^ 6 := by positivity
  have hg : 6 / (1 + 2 * t ^ 6) - 5 / (1 + 2 * t ^ 5) =
      (1 + 12 * t ^ 5 - 10 * t ^ 6) /
        ((1 + 2 * t ^ 6) * (1 + 2 * t ^ 5)) := by
    field_simp [h₅.ne', h₆.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₆ h₅)]
  nlinarith [keyPoly_six_pos_nonneg ht]

/-- The two-term power-mean inequality at exponents five and six, with an
explicit square factor and a nonnegative cofactor. -/
lemma power_mean_six_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 5 + v ^ 5) ^ 6 ≤ 2 * (u ^ 6 + v ^ 6) ^ 5 := by
  have hfactor : 2 * (u ^ 6 + v ^ 6) ^ 5 - (u ^ 5 + v ^ 5) ^ 6 =
      (u - v) ^ 2 * (u ^ 28 + 2 * u ^ 27 * v + 3 * u ^ 26 * v ^ 2 +
        4 * u ^ 25 * v ^ 3 + 5 * u ^ 24 * v ^ 4 + 5 * u ^ 22 * v ^ 6 +
        10 * u ^ 21 * v ^ 7 + 15 * u ^ 20 * v ^ 8 + 20 * u ^ 19 * v ^ 9 +
        10 * u ^ 18 * v ^ 10 + 10 * u ^ 16 * v ^ 12 + 20 * u ^ 15 * v ^ 13 +
        30 * u ^ 14 * v ^ 14 + 20 * u ^ 13 * v ^ 15 + 10 * u ^ 12 * v ^ 16 +
        10 * u ^ 10 * v ^ 18 + 20 * u ^ 9 * v ^ 19 + 15 * u ^ 8 * v ^ 20 +
        10 * u ^ 7 * v ^ 21 + 5 * u ^ 6 * v ^ 22 + 5 * u ^ 4 * v ^ 24 +
        4 * u ^ 3 * v ^ 25 + 3 * u ^ 2 * v ^ 26 + 2 * u * v ^ 27 + v ^ 28) := by
    ring
  have hnonneg : 0 ≤ (u - v) ^ 2 * (u ^ 28 + 2 * u ^ 27 * v +
      3 * u ^ 26 * v ^ 2 + 4 * u ^ 25 * v ^ 3 + 5 * u ^ 24 * v ^ 4 +
      5 * u ^ 22 * v ^ 6 + 10 * u ^ 21 * v ^ 7 + 15 * u ^ 20 * v ^ 8 +
      20 * u ^ 19 * v ^ 9 + 10 * u ^ 18 * v ^ 10 + 10 * u ^ 16 * v ^ 12 +
      20 * u ^ 15 * v ^ 13 + 30 * u ^ 14 * v ^ 14 + 20 * u ^ 13 * v ^ 15 +
      10 * u ^ 12 * v ^ 16 + 10 * u ^ 10 * v ^ 18 + 20 * u ^ 9 * v ^ 19 +
      15 * u ^ 8 * v ^ 20 + 10 * u ^ 7 * v ^ 21 + 5 * u ^ 6 * v ^ 22 +
      5 * u ^ 4 * v ^ 24 + 4 * u ^ 3 * v ^ 25 + 3 * u ^ 2 * v ^ 26 +
      2 * u * v ^ 27 + v ^ 28) := by
    positivity
  nlinarith

/-- The positive-coefficient estimate from the aggregate power-mean
inequality.  The real fifth root supplies the scalar parameter `t`. -/
lemma ratio_pos_six_le_of_power_mean {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 6 ≤ 2 * Y ^ 5) :
    6 / (1 + Y) - 5 / (1 + X) ≤ 6 / 5 := by
  let t : ℝ := (X / 2) ^ ((5 : ℝ)⁻¹)
  have ht : 0 ≤ t := Real.rpow_nonneg (by linarith) _
  have ht5 : t ^ 5 = X / 2 := by
    dsimp [t]
    exact Real.rpow_inv_natCast_pow (by linarith) (by norm_num)
  have htX : 2 * t ^ 5 = X := by rw [ht5]; ring
  have hpow' : (2 * t ^ 5) ^ 6 ≤ 2 * Y ^ 5 := by rwa [htX]
  have hfifth : (2 * t ^ 6) ^ 5 ≤ Y ^ 5 := by
    calc
      (2 * t ^ 6) ^ 5 = (2 * t ^ 5) ^ 6 / 2 := by ring
      _ ≤ Y ^ 5 := by linarith
  have htY : 2 * t ^ 6 ≤ Y :=
    (pow_le_pow_iff_left₀ (by positivity : 0 ≤ 2 * t ^ 6) hY
      (by norm_num : 5 ≠ 0)).mp hfifth
  have hcompare : 6 / (1 + Y) ≤ 6 / (1 + 2 * t ^ 6) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  calc
    6 / (1 + Y) - 5 / (1 + X) ≤ 6 / (1 + 2 * t ^ 6) - 5 / (1 + X) :=
      sub_le_sub_right hcompare _
    _ = 6 / (1 + 2 * t ^ 6) - 5 / (1 + 2 * t ^ 5) := by rw [htX]
    _ ≤ 6 / 5 := normalized_pos_six_le_six_fifths ht

/-- The joint positive-coefficient bound for two nonnegative ratios. -/
lemma two_ratio_pos_six_le_six_fifths {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    6 / (1 + (u ^ 6 + v ^ 6)) - 5 / (1 + (u ^ 5 + v ^ 5)) ≤ 6 / 5 := by
  exact ratio_pos_six_le_of_power_mean (by positivity) (by positivity)
    (power_mean_six_two hu hv)

/-- The same joint bound for a sum of at most two nonnegative ratios. -/
lemma normalized_pos_six_sum_le_six_fifths {s : Finset A} (hcard : s.card ≤ 2)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    6 / (1 + ∑ a ∈ s, f a ^ 6) - 5 / (1 + ∑ a ∈ s, f a ^ 5) ≤ 6 / 5 := by
  have hc : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases hc with h | h | h
  · have hs : s = ∅ := Finset.card_eq_zero.mp h
    subst s
    norm_num
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h
    simpa using two_ratio_pos_six_le_six_fifths
      (hf x (by simp)) (show 0 ≤ (0 : ℝ) by norm_num)
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h
    simpa only [Finset.sum_pair hxy] using
      (two_ratio_pos_six_le_six_fifths
        (hf x (by simp)) (hf y (by simp)))

/-- Scale the selected entry to one in the exponent-six coefficient formula. -/
lemma menuCoeff_six_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 6 q a =
      6 / (∑ b ∈ t, (q a / q b) ^ 6) -
        5 / (∑ b ∈ t, (q a / q b) ^ 5) := by
  have hZ₅pos : 0 < ∑ b ∈ t, q b ^ (-5 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₆pos : 0 < ∑ b ∈ t, q b ^ (-6 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₅pos : 0 < ∑ b ∈ t, (q a / q b) ^ 5 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₆pos : 0 < ∑ b ∈ t, (q a / q b) ^ 6 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₅ (b : A) (hb : b ∈ t) : q b ^ (-5 : ℝ) = ((q b) ^ 5)⁻¹ := by
    rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₆ (b : A) (hb : b ∈ t) : q b ^ (-6 : ℝ) = ((q b) ^ 6)⁻¹ := by
    rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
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
  have hN₆ : (∑ b ∈ t, (q a / q b) ^ 6) =
      q a ^ 6 * ∑ b ∈ t, q b ^ (-6 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 6) = ∑ b ∈ t, q a ^ 6 * ((q b) ^ 6)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 6 * ∑ b ∈ t, ((q b) ^ 6)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 6 * ∑ b ∈ t, q b ^ (-6 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₆ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₅, hN₆]
  field_simp [hZ₅pos.ne', hZ₆pos.ne', hN₅pos.ne', hN₆pos.ne']
  rw [hpow₅ a ha, hpow₆ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-six coefficient using only the other entries' ratios. -/
lemma menuCoeff_six_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 6 q a =
      6 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 6) -
        5 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 5) := by
  classical
  have hsum₅ : (∑ b ∈ t, (q a / q b) ^ 5) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 5 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 5) =
          (q a / q a) ^ 5 + ∑ b ∈ t.erase a, (q a / q b) ^ 5 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 5) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 5 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₆ : (∑ b ∈ t, (q a / q b) ^ 6) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 6 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 6) =
          (q a / q a) ^ 6 + ∑ b ∈ t.erase a, (q a / q b) ^ 6 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 6) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 6 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_six_eq_normalized ht hq ha
  rwa [hsum₅, hsum₆] at hcoeff

/-- Every exponent-six coefficient on a menu of cardinality at most three
has positive part at most `6 / 5`. -/
lemma menuCoeff_six_le_six_fifths {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a)
    {a : A} (ha : a ∈ t) : menuCoeff t 6 q a ≤ 6 / 5 := by
  classical
  rw [menuCoeff_six_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  exact normalized_pos_six_sum_le_six_fifths hcardErase
    (f := fun b => q a / q b) (fun b hb =>
      (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le)

/-- Exact sign-case arithmetic for three coefficients summing to one.  The
positive bound `6 / 5` and negative-part bound `1 / 5` both give `7 / 5`. -/
lemma abs_sum_three_le_seven_fifths {x y z : ℝ} (hsum : x + y + z = 1)
    (hx : x ≤ 6 / 5) (hy : y ≤ 6 / 5) (hz : z ≤ 6 / 5)
    (hxneg : -x ≤ 1 / 5) (hyneg : -y ≤ 1 / 5) (hzneg : -z ≤ 1 / 5) :
    |x| + |y| + |z| ≤ 7 / 5 := by
  rcases abs_cases x with ⟨hxabs, hxsign⟩ | ⟨hxabs, hxsign⟩ <;>
    rcases abs_cases y with ⟨hyabs, hysign⟩ | ⟨hyabs, hysign⟩ <;>
    rcases abs_cases z with ⟨hzabs, hzsign⟩ | ⟨hzabs, hzsign⟩ <;>
    rw [hxabs, hyabs, hzabs] <;> nlinarith

/-- The joint exponent-six absolute-coefficient cap `7 / 5`. -/
lemma sum_abs_menuCoeff_six_le_seven_fifths {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 6 q a|) ≤ 7 / 5 := by
  classical
  obtain ⟨a₀, ha₀, hmin⟩ := exists_min_image t q ht
  have hupper (a : A) (ha : a ∈ t) : menuCoeff t 6 q a ≤ 6 / 5 :=
    menuCoeff_six_le_six_fifths ht hcard hq ha
  have hneg (a : A) (ha : a ∈ t) : -menuCoeff t 6 q a ≤ 1 / 5 :=
    (neg_menuCoeff_six_le ht hq ha₀ hmin ha).trans neg_six_constant_lt_one_fifth.le
  have hcardpos : 0 < t.card := Finset.card_pos.2 ht
  have hcases : t.card = 1 ∨ t.card = 2 ∨ t.card = 3 := by omega
  rcases hcases with hc | hc | hc
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
    have hsum : menuCoeff ({a} : Finset A) 6 q a + 0 + 0 = 1 := by
      simpa using sum_menuCoeff (t := ({a} : Finset A)) (by simp) hq
    have h := abs_sum_three_le_seven_fifths hsum
      (hupper a (by simp)) (by norm_num : (0 : ℝ) ≤ 6 / 5)
      (by norm_num : (0 : ℝ) ≤ 6 / 5)
      (hneg a (by simp)) (by norm_num : -(0 : ℝ) ≤ 1 / 5)
      (by norm_num : -(0 : ℝ) ≤ 1 / 5)
    simpa using h
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
    have hsum : menuCoeff ({a, b} : Finset A) 6 q a +
        menuCoeff ({a, b} : Finset A) 6 q b + 0 = 1 := by
      simpa [hab, hab.symm] using
        (sum_menuCoeff (t := ({a, b} : Finset A)) (by simp) hq)
    have h := abs_sum_three_le_seven_fifths hsum
      (hupper a (by simp)) (hupper b (by simp))
      (by norm_num : (0 : ℝ) ≤ 6 / 5)
      (hneg a (by simp)) (hneg b (by simp))
      (by norm_num : -(0 : ℝ) ≤ 1 / 5)
    simpa [hab, hab.symm, add_assoc] using h
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hc
    have hsum : menuCoeff ({a, b, c} : Finset A) 6 q a +
        menuCoeff ({a, b, c} : Finset A) 6 q b +
        menuCoeff ({a, b, c} : Finset A) 6 q c = 1 := by
      simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using
        (sum_menuCoeff (t := ({a, b, c} : Finset A)) (by simp) hq)
    have h := abs_sum_three_le_seven_fifths hsum
      (hupper a (by simp)) (hupper b (by simp)) (hupper c (by simp))
      (hneg a (by simp)) (hneg b (by simp)) (hneg c (by simp))
    simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using h

/-- The exponent-six cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_three_six_seven_fifths :
    MenuMeanBound (Fin 3) 3 6 (7 / 5) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_seven_fifths ht hcard hq

/-- The same exponent-six cap uniformly over all action types. -/
lemma universalMenuBound_three_six_seven_fifths :
    UniversalMenuBound 3 6 (7 / 5) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_seven_fifths ht hcard hq

/-- The sharp universal exponent-six constant is at most `7 / 5`. -/
lemma sharpMenuConstant_three_six_le_seven_fifths :
    sharpMenuConstant 3 6 ≤ 7 / 5 :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_six_seven_fifths

/-- The new cap is strictly below the generic cardinality factor. -/
lemma seven_fifths_lt_cardFactor_three_six :
    (7 / 5 : ℝ) < cardFactor 3 6 := by
  norm_num [cardFactor]

lemma sharpMenuConstant_three_six_lt_cardFactor :
    sharpMenuConstant 3 6 < cardFactor 3 6 :=
  sharpMenuConstant_three_six_le_seven_fifths.trans_lt seven_fifths_lt_cardFactor_three_six

/-- The best existing exact rational lower witness is strictly below the new
cap, so the bracket is nonvacuous. -/
lemma lowerWitness_six_86_53_lt_seven_fifths :
    (274531713646811042593 / 207265033075978544319 : ℝ) < 7 / 5 := by
  norm_num

/-- A rational lower/upper bracket for the exponent-six sharp constant. -/
lemma sharpMenuConstant_three_six_bracket :
    (274531713646811042593 / 207265033075978544319 : ℝ) ≤
        sharpMenuConstant 3 6 ∧ sharpMenuConstant 3 6 ≤ 7 / 5 :=
  ⟨SafeAgents.Rough.Cap3.HigherExponentWitnessM7.lowerBound_six_86_53 (by norm_num),
    sharpMenuConstant_three_six_le_seven_fifths⟩

end SafeAgents.Rough.Cap3.BelowCardSix.M9

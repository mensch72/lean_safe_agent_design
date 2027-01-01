import Trial.Rules.RoughCapFourThreeBelow27
import Trial.Rules.RoughCapFourThreeSign
import Trial.Rules.RoughCapFourFiveThreeSharp
import Trial.Rules.RoughCapFourSixThreeWitness
import Trial.Rules.RoughFiniteMenuCap
import Trial.Rules.RoughCapThreeSharpBudget

/-!
# Five-entry exponent-three cap
-/

namespace SafeAgents.Rough.Cap4.FiveThreeBelow

open scoped Real
open Finset
open SafeAgents SafeAgents.Rough

variable {A : Type} [DecidableEq A]

/-- The sign threshold representation of an exponent-three coefficient. -/
lemma menuCoeff_three_eq_threshold {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    SafeAgents.Rough.menuCoeff t 3 q a =
      2 * (q a) ^ (-2 : ℝ) / (∑ b ∈ t, q b ^ (-2 : ℝ)) *
        (3 * (∑ b ∈ t, q b ^ (-2 : ℝ)) /
          (2 * (∑ b ∈ t, q b ^ (-3 : ℝ)) * q a) - 1) := by
  have hZ2pos : 0 < ∑ b ∈ t, q b ^ (-2 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ3pos : 0 < ∑ b ∈ t, q b ^ (-3 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hqa : 0 < q a := hq a ha
  have hpow2 : q a ^ (-2 : ℝ) = ((q a) ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hqa.le,
      Real.rpow_natCast]
  have hpow3 : q a ^ (-3 : ℝ) = ((q a) ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hqa.le,
      Real.rpow_natCast]
  have hpow1 : q a ^ (-1 : ℝ) = (q a)⁻¹ := by
    rw [show (-1 : ℝ) = -((1 : ℕ) : ℝ) by norm_num, Real.rpow_neg hqa.le,
      Real.rpow_natCast]
    norm_num
  have hlink : q a ^ (-3 : ℝ) = q a ^ (-2 : ℝ) * q a ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hqa, show (-2 : ℝ) + (-1 : ℝ) = -3 by norm_num]
  have hcoeff : SafeAgents.Rough.menuCoeff t 3 q a =
      3 * (q a ^ (-3 : ℝ) / ∑ b ∈ t, q b ^ (-3 : ℝ)) -
        2 * (q a ^ (-2 : ℝ) / ∑ b ∈ t, q b ^ (-2 : ℝ)) := by
    simp only [SafeAgents.Rough.menuCoeff, SafeAgents.Rough.menuDenWeight,
      SafeAgents.Rough.menuNumWeight]
    norm_num only [show (1 : ℝ) - 3 = -2 by norm_num,
      show (3 : ℝ) - 1 = 2 by norm_num]
  rw [hcoeff, hlink, hpow1]
  field_simp [hZ2pos.ne', hZ3pos.ne', hqa.ne']

/-- Negative exponent-three coefficients are exactly those above the threshold. -/
lemma menuCoeff_three_neg_iff {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    SafeAgents.Rough.menuCoeff t 3 q a < 0 ↔
      3 * (∑ b ∈ t, q b ^ (-2 : ℝ)) <
        2 * q a * (∑ b ∈ t, q b ^ (-3 : ℝ)) := by
  have hZ2pos : 0 < ∑ b ∈ t, q b ^ (-2 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ3pos : 0 < ∑ b ∈ t, q b ^ (-3 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hqa : 0 < q a := hq a ha
  have hfac : 0 < 2 * (q a) ^ (-2 : ℝ) / (∑ b ∈ t, q b ^ (-2 : ℝ)) :=
    div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hqa _)) hZ2pos
  rw [menuCoeff_three_eq_threshold ht hq ha]
  have hden : 0 < 2 * (∑ b ∈ t, q b ^ (-3 : ℝ)) * q a :=
    mul_pos (mul_pos (by norm_num) hZ3pos) hqa
  have hiff : 3 * (∑ b ∈ t, q b ^ (-2 : ℝ)) /
      (2 * (∑ b ∈ t, q b ^ (-3 : ℝ)) * q a) - 1 < 0 ↔
      3 * (∑ b ∈ t, q b ^ (-2 : ℝ)) <
        2 * q a * (∑ b ∈ t, q b ^ (-3 : ℝ)) := by
    rw [sub_lt_zero, div_lt_iff₀ hden]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    have h' : 3 * (∑ b ∈ t, q b ^ (-2 : ℝ)) /
        (2 * (∑ b ∈ t, q b ^ (-3 : ℝ)) * q a) - 1 < 0 := by
      by_contra hge
      have hnonneg : 0 ≤ 2 * (q a) ^ (-2 : ℝ) /
          (∑ b ∈ t, q b ^ (-2 : ℝ)) *
            (3 * (∑ b ∈ t, q b ^ (-2 : ℝ)) /
              (2 * (∑ b ∈ t, q b ^ (-3 : ℝ)) * q a) - 1) :=
        mul_nonneg hfac.le (le_of_not_gt hge)
      linarith
    exact hiff.1 h'
  · intro h
    exact mul_neg_of_pos_of_neg hfac (hiff.2 h)

/-- Negative entries lie above every nonnegative entry at exponent three. -/
lemma le_of_menuCoeff_three_neg_of_nonneg {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a b : A} (ha : a ∈ t) (hb : b ∈ t)
    (ha_neg : SafeAgents.Rough.menuCoeff t 3 q a < 0)
    (hb_nonneg : 0 ≤ SafeAgents.Rough.menuCoeff t 3 q b) :
    q b ≤ q a := by
  have hZ3pos : 0 < ∑ d ∈ t, q d ^ (-3 : ℝ) :=
    sum_pos (fun d hd => Real.rpow_pos_of_pos (hq d hd) _) ht
  have h1 := (menuCoeff_three_neg_iff ht hq ha).1 ha_neg
  have h2 : ¬ (3 * (∑ d ∈ t, q d ^ (-2 : ℝ)) <
      2 * q b * (∑ d ∈ t, q d ^ (-3 : ℝ))) := by
    intro h
    exact (not_lt_of_ge hb_nonneg) ((menuCoeff_three_neg_iff ht hq hb).2 h)
  have h2' : 2 * q b * (∑ d ∈ t, q d ^ (-3 : ℝ)) ≤
      3 * (∑ d ∈ t, q d ^ (-2 : ℝ)) := le_of_not_gt h2
  nlinarith [h1, h2', hZ3pos]

/-- Exact sum-of-squares certificate for the four-ratio positive scalar bound `5 / 4`. -/
lemma positive_keyPoly_four_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 80 * t ^ 5 + 52 * t ^ 3 - 28 * t ^ 2 + 1 := by
  have hcert : 80 * t ^ 5 + 52 * t ^ 3 - 28 * t ^ 2 + 1 =
      (80 * t ^ 3 + 48 * t ^ 2 + (368 / 5) * t + 13604 / 1225) *
          (t - 3 / 10) ^ 2 +
        (-6 / 7 * t - 4 / 175) ^ 2 := by
    ring
  rw [hcert]
  have hQ : 0 ≤ 80 * t ^ 3 + 48 * t ^ 2 + (368 / 5) * t + 13604 / 1225 := by
    positivity
  have hprod : 0 ≤ (80 * t ^ 3 + 48 * t ^ 2 + (368 / 5) * t +
      13604 / 1225) * (t - 3 / 10) ^ 2 := mul_nonneg hQ (sq_nonneg _)
  positivity

/-- Scalar positive-coefficient bound with four ratios. -/
lemma normalized_four_le_five_quarters {t : ℝ} (ht : 0 ≤ t) :
    3 / (1 + 4 * t ^ 3) - 2 / (1 + 4 * t ^ 2) ≤ 5 / 4 := by
  have h₃ : 0 < 1 + 4 * t ^ 3 := by positivity
  have h₂ : 0 < 1 + 4 * t ^ 2 := by positivity
  have hg : 3 / (1 + 4 * t ^ 3) - 2 / (1 + 4 * t ^ 2) =
      (1 + 12 * t ^ 2 - 8 * t ^ 3) / ((1 + 4 * t ^ 3) * (1 + 4 * t ^ 2)) := by
    field_simp [h₃.ne', h₂.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₃ h₂)]
  nlinarith [positive_keyPoly_four_nonneg ht]

/-- Power-mean relaxation for the four-ratio positive bound. -/
lemma ratio_le_of_power_mean_four_five_quarters {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 3 ≤ 4 * Y ^ 2) :
    3 / (1 + Y) - 2 / (1 + X) ≤ 5 / 4 := by
  let t : ℝ := Real.sqrt (X / 4)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have htsq : t ^ 2 = X / 4 := by
    dsimp [t]
    exact Real.sq_sqrt (by linarith)
  have htX : 4 * t ^ 2 = X := by rw [htsq]; ring
  have ht3 : 0 ≤ 4 * t ^ 3 := by positivity
  have hsq : (4 * t ^ 3) ^ 2 ≤ Y ^ 2 := by
    calc
      (4 * t ^ 3) ^ 2 = X ^ 3 / 4 := by rw [← htX]; ring
      _ ≤ Y ^ 2 := by linarith
  have htY : 4 * t ^ 3 ≤ Y := (sq_le_sq₀ ht3 hY).mp hsq
  have hdent : 0 < 1 + 4 * t ^ 3 := by positivity
  have hfrac : 3 / (1 + Y) ≤ 3 / (1 + 4 * t ^ 3) :=
    div_le_div_of_nonneg_left (by norm_num) hdent (by linarith)
  calc
    3 / (1 + Y) - 2 / (1 + X) ≤ 3 / (1 + 4 * t ^ 3) - 2 / (1 + X) := by
      linarith
    _ = 3 / (1 + 4 * t ^ 3) - 2 / (1 + 4 * t ^ 2) := by rw [htX]
    _ ≤ 5 / 4 := normalized_four_le_five_quarters ht

/-- Positive coefficient bound for at most four normalized ratios. -/
lemma normalized_pos_sum_le_five_quarters {s : Finset A} (hcard : s.card ≤ 4)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    3 / (1 + ∑ a ∈ s, f a ^ 3) - 2 / (1 + ∑ a ∈ s, f a ^ 2) ≤ 5 / 4 := by
  have hX : 0 ≤ ∑ a ∈ s, f a ^ 2 :=
    Finset.sum_nonneg fun a _ => sq_nonneg (f a)
  have hY : 0 ≤ ∑ a ∈ s, f a ^ 3 :=
    Finset.sum_nonneg fun a ha => pow_nonneg (hf a ha) 3
  have hpow : (∑ a ∈ s, f a ^ 2) ^ 3 ≤
      4 * (∑ a ∈ s, f a ^ 3) ^ 2 := by
    have h := SafeAgents.Rough.Cap4.ThreeSign.M10.PowerTest.sum_sq_cubed_le_card_mul_sum_cube_sq
      (s := s) (f := f) hf
    have hcardR : (s.card : ℝ) ≤ 4 := by exact_mod_cast hcard
    have hYsq : 0 ≤ (∑ a ∈ s, f a ^ 3) ^ 2 := sq_nonneg _
    exact h.trans (mul_le_mul_of_nonneg_right hcardR hYsq)
  exact ratio_le_of_power_mean_four_five_quarters hX hY hpow

/-- Every exponent-three coefficient on a menu of cardinality at most five is
at most `5 / 4`. -/
lemma menuCoeff_three_le_five_quarters {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : SafeAgents.Rough.menuCoeff t 3 q a ≤ 5 / 4 := by
  classical
  have hsum2 : (∑ b ∈ t, (q a / q b) ^ 2) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 2 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 2) =
          (q a / q a) ^ 2 + ∑ b ∈ t.erase a, (q a / q b) ^ 2 :=
        (Finset.add_sum_erase t (fun b => (q a / q b) ^ 2) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 2 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum3 : (∑ b ∈ t, (q a / q b) ^ 3) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 3 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 3) =
          (q a / q a) ^ 3 + ∑ b ∈ t.erase a, (q a / q b) ^ 3 :=
        (Finset.add_sum_erase t (fun b => (q a / q b) ^ 3) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 3 := by
        rw [div_self (hq a ha).ne']
        norm_num
  rw [SafeAgents.Rough.Cap3.NegativeMassThreeM10.menuCoeff_three_eq_normalized ht hq ha,
    hsum2, hsum3]
  have hcardErase : (t.erase a).card ≤ 4 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  exact normalized_pos_sum_le_five_quarters hcardErase hratio


/-- A sum of cubes of nonnegative terms is at most `sqrt R * R`, where
`R` is the sum of their squares. -/
lemma sum_cubes_le_sqrt_mul_sum_sq {s : Finset A} {f : A → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) :
    (∑ a ∈ s, f a ^ 3) ≤
      Real.sqrt (∑ a ∈ s, f a ^ 2) * (∑ a ∈ s, f a ^ 2) := by
  let R : ℝ := ∑ a ∈ s, f a ^ 2
  have hR : 0 ≤ R := by
    dsimp [R]
    exact sum_nonneg fun a _ => sq_nonneg (f a)
  have hroot : (Real.sqrt R) ^ 2 = R := Real.sq_sqrt hR
  calc
    (∑ a ∈ s, f a ^ 3) = ∑ a ∈ s, f a * f a ^ 2 := by
      apply sum_congr rfl
      intro a ha
      ring
    _ ≤ ∑ a ∈ s, Real.sqrt R * f a ^ 2 := by
      apply sum_le_sum
      intro a ha
      have hfa : 0 ≤ f a := hf a ha
      have hsq : (f a) ^ 2 ≤ R := by
        dsimp [R]
        exact Finset.single_le_sum (fun b _ => sq_nonneg (f b)) ha
      have hle : f a ≤ Real.sqrt R := by
        have hsq' : (f a) ^ 2 ≤ (Real.sqrt R) ^ 2 := by rw [hroot]; exact hsq
        exact (sq_le_sq₀ hfa (Real.sqrt_nonneg R)).mp hsq'
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg (f a))
    _ = Real.sqrt R * R := by
      dsimp [R]
      rw [Finset.mul_sum]

set_option maxHeartbeats 800000 in
/-- The elementary two-variable inequality `u^3 + v^3 ≤ 1 + (u^2+v^2-1)^{3/2}`
for `u, v ≥ 1`. -/
lemma cube_add_le_one_add_sqrt_cube {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    u ^ 3 + v ^ 3 ≤
      1 + (Real.sqrt (u ^ 2 + v ^ 2 - 1)) ^ 3 := by
  let a : ℝ := u - 1
  let b : ℝ := v - 1
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  let H : ℝ := 3 * u ^ 3 * v + 3 * u ^ 3 - 2 * u ^ 2 * v ^ 2 +
    u ^ 2 * v + u ^ 2 + 3 * u * v ^ 3 + u * v ^ 2 - 2 * u * v -
    2 * u + 3 * v ^ 3 + v ^ 2 - 2 * v - 2
  have hH_nonneg : 0 ≤ H := by
    have hform : H = a * b * (a - b) ^ 2 + 2 * a ^ 3 * b + 2 * a * b ^ 3 +
        6 * a ^ 3 + 6 * a ^ 2 * b + 18 * a ^ 2 + 6 * a * b ^ 2 +
        12 * a * b + 18 * a + 6 * b ^ 3 + 18 * b ^ 2 + 18 * b + 6 := by
      dsimp [H, a, b]
      ring
    rw [hform]
    positivity
  have hfactor : (u ^ 2 + v ^ 2 - 1) ^ 3 - (u ^ 3 + v ^ 3 - 1) ^ 2 =
      (u - 1) * (v - 1) * H := by
    dsimp [H]
    ring
  have hsq : (u ^ 3 + v ^ 3 - 1) ^ 2 ≤ (u ^ 2 + v ^ 2 - 1) ^ 3 := by
    have hmul : 0 ≤ (u - 1) * (v - 1) * H :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) hH_nonneg
    linarith
  let z : ℝ := Real.sqrt (u ^ 2 + v ^ 2 - 1)
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hzsq : z ^ 2 = u ^ 2 + v ^ 2 - 1 := by
    dsimp [z]
    apply Real.sq_sqrt
    nlinarith [sq_nonneg (u - 1), sq_nonneg (v - 1), hu, hv]
  have hzs : (z ^ 3) ^ 2 = (u ^ 2 + v ^ 2 - 1) ^ 3 := by
    calc
      (z ^ 3) ^ 2 = (z ^ 2) ^ 3 := by ring
      _ = (u ^ 2 + v ^ 2 - 1) ^ 3 := by rw [hzsq]
  have hA : 0 ≤ u ^ 3 + v ^ 3 - 1 := by
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hu 3,
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hv 3]
  have hB : 0 ≤ z ^ 3 := pow_nonneg hz0 3
  have hle : u ^ 3 + v ^ 3 - 1 ≤ z ^ 3 := by
    have hsquares : (u ^ 3 + v ^ 3 - 1) ^ 2 ≤ (z ^ 3) ^ 2 := by
      rw [hzs]
      exact hsq
    exact (sq_le_sq₀ hA hB).mp hsquares
  dsimp [z] at hle ⊢
  linarith

/-- Sum-of-cubes bound when at least two terms are at least one. -/
lemma sum_cubes_le_one_add_sqrt_of_two_ge_one {s : Finset A} {f : A → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) {b c : A} (hb : b ∈ s) (hc : c ∈ s) (hbc : b ≠ c)
    (hfb : 1 ≤ f b) (hfc : 1 ≤ f c) :
    (∑ a ∈ s, f a ^ 3) ≤
      1 + (Real.sqrt ((∑ a ∈ s, f a ^ 2) - 1)) ^ 3 := by
  have hs : s.Nonempty := ⟨b, hb⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s f hs
  let M : ℝ := f m
  have hM1 : 1 ≤ M := by
    dsimp [M]
    exact hfb.trans (hmax b hb)
  let u : Finset A := s.erase m
  let R : ℝ := ∑ a ∈ u, f a ^ 2
  have hR0 : 0 ≤ R := by
    dsimp [R]
    exact sum_nonneg fun a _ => sq_nonneg (f a)
  have hR1 : 1 ≤ R := by
    have hd : ∃ d ∈ u, 1 ≤ f d := by
      by_cases hmb : m = b
      · refine ⟨c, ?_, hfc⟩
        exact Finset.mem_erase.2 ⟨by rw [hmb]; exact Ne.symm hbc, hc⟩
      · refine ⟨b, ?_, hfb⟩
        exact Finset.mem_erase.2 ⟨Ne.symm hmb, hb⟩
    obtain ⟨d, hd_mem, hd1⟩ := hd
    have hd2 : (f d) ^ 2 ≤ R := by
      dsimp [R]
      exact Finset.single_le_sum (fun a _ => sq_nonneg (f a)) hd_mem
    have hd0 : 0 ≤ f d := hf d (Finset.mem_erase.1 hd_mem).2
    nlinarith [sq_nonneg (f d - 1)]
  have hRroot1 : 1 ≤ Real.sqrt R := by
    have hsq : (1 : ℝ) ^ 2 ≤ R := by simpa using hR1
    exact Real.le_sqrt_of_sq_le hsq
  have hsumY : (∑ a ∈ s, f a ^ 3) = M ^ 3 + ∑ a ∈ u, f a ^ 3 := by
    dsimp [M, u]
    exact (Finset.add_sum_erase s (fun a => f a ^ 3) hm).symm
  have hsumX : (∑ a ∈ s, f a ^ 2) = M ^ 2 + R := by
    dsimp [M, R, u]
    exact (Finset.add_sum_erase s (fun a => f a ^ 2) hm).symm
  have hu_nonneg : ∀ a ∈ u, 0 ≤ f a := fun a ha =>
    hf a (Finset.mem_erase.1 ha).2
  have hT : (∑ a ∈ u, f a ^ 3) ≤ Real.sqrt R * R := by
    dsimp [R]
    exact sum_cubes_le_sqrt_mul_sum_sq hu_nonneg
  have hRroot_cube : Real.sqrt R * R = (Real.sqrt R) ^ 3 := by
    calc
      Real.sqrt R * R = Real.sqrt R * (Real.sqrt R) ^ 2 := by
        nth_rewrite 2 [← Real.sq_sqrt hR0]; ring
      _ = (Real.sqrt R) ^ 3 := by ring
  have hmain : M ^ 3 + (Real.sqrt R) ^ 3 ≤
      1 + (Real.sqrt (M ^ 2 + R - 1)) ^ 3 := by
    have hraw := cube_add_le_one_add_sqrt_cube (u := M) (v := Real.sqrt R) hM1 hRroot1
    rw [Real.sq_sqrt hR0] at hraw
    exact hraw
  rw [hsumY, hsumX]
  calc
    M ^ 3 + ∑ a ∈ u, f a ^ 3 ≤ M ^ 3 + Real.sqrt R * R := by linarith
    _ = M ^ 3 + (Real.sqrt R) ^ 3 := by rw [hRroot_cube]
    _ ≤ 1 + (Real.sqrt (M ^ 2 + R - 1)) ^ 3 := hmain

/-- Exact polynomial certificate for the two-large-ratio negative bound `2 / 25`. -/
lemma negative_two_large_poly_nonneg {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ 2 * z ^ 5 - 46 * z ^ 3 + 79 * z ^ 2 + 58 := by
  have hcert : 2 * z ^ 5 - 46 * z ^ 3 + 79 * z ^ 2 + 58 =
      (2 * z ^ 3 + (289 / 25) * z ^ 2 + (20563 / 5000) * z +
          777569 / 125000) * (z - 289 / 100) ^ 2 +
        (16059441 / 10000000) * z + 7556659551 / 1250000000 := by
    ring
  rw [hcert]
  have hQ : 0 ≤ 2 * z ^ 3 + (289 / 25) * z ^ 2 + (20563 / 5000) * z +
      777569 / 125000 := by positivity
  have hprod : 0 ≤ (2 * z ^ 3 + (289 / 25) * z ^ 2 + (20563 / 5000) * z +
      777569 / 125000) * (z - 289 / 100) ^ 2 := mul_nonneg hQ (sq_nonneg _)
  have hlin : 0 ≤ (16059441 / 10000000 : ℝ) * z :=
    mul_nonneg (by norm_num) hz
  have hc : (0 : ℝ) ≤ 7556659551 / 1250000000 := by norm_num
  linarith

/-- Scalar inequality `2/(z^2+2) - 3/(z^3+2) ≤ 2/25` for `z ≥ 1`. -/
lemma scalar_two_large_le_two_25 {z : ℝ} (hz : 1 ≤ z) :
    2 / (z ^ 2 + 2) - 3 / (z ^ 3 + 2) ≤ 2 / 25 := by
  have hz0 : 0 ≤ z := by linarith
  have hden1 : 0 < z ^ 2 + 2 := by positivity
  have hden2 : 0 < z ^ 3 + 2 := by positivity
  have hg : 2 / (z ^ 2 + 2) - 3 / (z ^ 3 + 2) =
      (2 * z ^ 3 - 3 * z ^ 2 - 2) /
        ((z ^ 2 + 2) * (z ^ 3 + 2)) := by
    field_simp [hden1.ne', hden2.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hden1 hden2)]
  nlinarith [negative_two_large_poly_nonneg hz0]

/-- Negative coefficient bound for a menu when two erased ratios are at least one. -/
lemma normalized_neg_le_two_25 {s : Finset A} {f : A → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) {b c : A} (hb : b ∈ s) (hc : c ∈ s) (hbc : b ≠ c)
    (hfb : 1 ≤ f b) (hfc : 1 ≤ f c) :
    2 / (1 + ∑ a ∈ s, f a ^ 2) - 3 / (1 + ∑ a ∈ s, f a ^ 3) ≤ 2 / 25 := by
  let X : ℝ := ∑ a ∈ s, f a ^ 2
  let Y : ℝ := ∑ a ∈ s, f a ^ 3
  have hX2 : 2 ≤ X := by
    have hb2 : (f b) ^ 2 ≤ X := by
      dsimp [X]
      exact Finset.single_le_sum (fun a _ => sq_nonneg (f a)) hb
    have hc2 : (f c) ^ 2 ≤ X := by
      dsimp [X]
      exact Finset.single_le_sum (fun a _ => sq_nonneg (f a)) hc
    have hpair : (f b) ^ 2 + (f c) ^ 2 ≤ X := by
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg (s := ({b, c} : Finset A))
        (t := s) (f := fun a => f a ^ 2)
        (by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption)
        (fun x hx _ => sq_nonneg (f x))
      simpa [Finset.sum_pair hbc] using hsum
    nlinarith [sq_nonneg (f b - 1), sq_nonneg (f c - 1), hfb, hfc]
  have hYle : Y ≤ 1 + (Real.sqrt (X - 1)) ^ 3 := by
    dsimp [X, Y]
    exact sum_cubes_le_one_add_sqrt_of_two_ge_one hf hb hc hbc hfb hfc
  let z : ℝ := Real.sqrt (X - 1)
  have hz_sq : z ^ 2 = X - 1 := by
    dsimp [z]
    apply Real.sq_sqrt
    linarith
  have hz1 : 1 ≤ z := by
    have hsq : (1 : ℝ) ^ 2 ≤ X - 1 := by norm_num; linarith
    dsimp [z]
    exact Real.le_sqrt_of_sq_le hsq
  have hz0 : 0 ≤ z := by linarith
  have hYden : 0 < 1 + Y := by
    have hY0 : 0 ≤ Y := by
      dsimp [Y]
      exact sum_nonneg fun a ha => pow_nonneg (hf a ha) 3
    linarith
  have hXden : 0 < 1 + X := by linarith
  have h1X : 1 + X = z ^ 2 + 2 := by linarith
  have hdenz : 0 < z ^ 3 + 2 := by positivity
  have hYZ : 1 + Y ≤ z ^ 3 + 2 := by
    have : (Real.sqrt (X - 1)) ^ 3 = z ^ 3 := by rfl
    linarith
  have hfrac : 3 / (z ^ 3 + 2) ≤ 3 / (1 + Y) :=
    div_le_div_of_nonneg_left (by norm_num) hYden hYZ
  have hZ : 2 / (1 + X) - 3 / (1 + Y) ≤
      2 / (z ^ 2 + 2) - 3 / (z ^ 3 + 2) := by
    rw [h1X]
    linarith
  exact hZ.trans (scalar_two_large_le_two_25 hz1)


/-- Exponent-three negative coefficient bound when two smaller entries are available. -/
lemma neg_menuCoeff_three_le_two_25_of_two_smaller {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a b c : A} (ha : a ∈ t) (hb : b ∈ t)
    (hc : c ∈ t) (hba : b ≠ a) (hca : c ≠ a) (hbc : b ≠ c)
    (hbq : q b ≤ q a) (hcq : q c ≤ q a) :
    -SafeAgents.Rough.menuCoeff t 3 q a ≤ 2 / 25 := by
  classical
  have hsum2 : (∑ d ∈ t, (q a / q d) ^ 2) =
      1 + ∑ d ∈ t.erase a, (q a / q d) ^ 2 := by
    calc
      (∑ d ∈ t, (q a / q d) ^ 2) =
          (q a / q a) ^ 2 + ∑ d ∈ t.erase a, (q a / q d) ^ 2 :=
        (Finset.add_sum_erase t (fun d => (q a / q d) ^ 2) ha).symm
      _ = 1 + ∑ d ∈ t.erase a, (q a / q d) ^ 2 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum3 : (∑ d ∈ t, (q a / q d) ^ 3) =
      1 + ∑ d ∈ t.erase a, (q a / q d) ^ 3 := by
    calc
      (∑ d ∈ t, (q a / q d) ^ 3) =
          (q a / q a) ^ 3 + ∑ d ∈ t.erase a, (q a / q d) ^ 3 :=
        (Finset.add_sum_erase t (fun d => (q a / q d) ^ 3) ha).symm
      _ = 1 + ∑ d ∈ t.erase a, (q a / q d) ^ 3 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hb' : b ∈ t.erase a := Finset.mem_erase.2 ⟨hba, hb⟩
  have hc' : c ∈ t.erase a := Finset.mem_erase.2 ⟨hca, hc⟩
  have hf : ∀ d ∈ t.erase a, 0 ≤ q a / q d := fun d hd =>
    (div_pos (hq a ha) (hq d (Finset.mem_erase.1 hd).2)).le
  have hfb : 1 ≤ q a / q b := by
    rw [le_div_iff₀ (hq b hb)]
    simpa using hbq
  have hfc : 1 ≤ q a / q c := by
    rw [le_div_iff₀ (hq c hc)]
    simpa using hcq
  have h := normalized_neg_le_two_25 hf hb' hc' hbc hfb hfc
  rw [SafeAgents.Rough.Cap3.NegativeMassThreeM10.menuCoeff_three_eq_normalized ht hq ha,
    hsum2, hsum3]
  linarith

/-- Five-entry exponent-three absolute-coefficient cap `3 / 2`. -/
lemma sum_abs_menuCoeff_three_le_three_halves {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 3 q a|) ≤ 3 / 2 := by
  classical
  let f : A → ℝ := fun a => SafeAgents.Rough.menuCoeff t 3 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ 3 / 2
  have hsum : (∑ a ∈ t, f a) = 1 := by
    dsimp [f]
    exact SafeAgents.Rough.sum_menuCoeff ht hq
  have hpoint (b : A) : |f b| = f b + 2 * (if f b < 0 then -f b else 0) := by
    split_ifs with h
    · rw [abs_of_neg h]
      ring
    · rw [abs_of_nonneg (le_of_not_gt h)]
      ring
  have habs : (∑ b ∈ t, |f b|) = 1 + 2 * ∑ b ∈ n, -f b := by
    calc
      (∑ b ∈ t, |f b|) = ∑ b ∈ t, (f b + 2 * (if f b < 0 then -f b else 0)) := by
        apply sum_congr rfl
        intro b hb
        exact hpoint b
      _ = (∑ b ∈ t, f b) + 2 * ∑ b ∈ t, (if f b < 0 then -f b else 0) := by
        rw [sum_add_distrib, Finset.mul_sum]
      _ = 1 + 2 * ∑ b ∈ n, -f b := by
        rw [hsum, Finset.sum_filter]
  have hcards : n.card + p.card = t.card := by
    dsimp [n, p]
    exact Finset.card_filter_add_card_filter_not (s := t) (fun a => f a < 0)
  have hex : ∃ a ∈ t, 0 ≤ f a := by
    by_contra! h
    have hlt : (∑ a ∈ t, f a) < ∑ _a ∈ t, (0 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty ht (fun a ha => by simpa using h a ha)
    simp only [sum_const_zero] at hlt
    linarith
  obtain ⟨a₀, ha₀, ha₀0⟩ := hex
  have hpnonempty : p.Nonempty := by
    refine ⟨a₀, ?_⟩
    exact Finset.mem_filter.2 ⟨ha₀, not_lt_of_ge ha₀0⟩
  have hp_pos : 0 < p.card := Finset.card_pos.2 hpnonempty
  by_cases hn2 : n.card ≤ 2
  · have hneg_sum : (∑ b ∈ n, -f b) ≤ (n.card : ℝ) * (1 / 10) := by
      calc
        (∑ b ∈ n, -f b) ≤ ∑ _b ∈ n, (1 / 10 : ℝ) := by
          apply sum_le_sum
          intro b hb
          have hb' := Finset.mem_filter.1 hb
          dsimp [f]
          exact SafeAgents.Rough.Cap4.ThreeBelow27.M10.neg_menuCoeff_three_le_one_tenth
            ht hq hb'.1
        _ = (n.card : ℝ) * (1 / 10) := by simp [nsmul_eq_mul]
    have hncardR : (n.card : ℝ) ≤ 2 := by exact_mod_cast hn2
    have hmul : (n.card : ℝ) * (1 / 10) ≤ 2 * (1 / 10) :=
      mul_le_mul_of_nonneg_right hncardR (by norm_num)
    rw [habs]
    have hcap : 1 + 2 * (2 * (1 / 10 : ℝ)) = 7 / 5 := by norm_num
    linarith
  · have hn3 : 3 ≤ n.card := by omega
    have hp_le2 : p.card ≤ 2 := by omega
    have hp_cases : p.card = 1 ∨ p.card = 2 := by omega
    rcases hp_cases with hp1 | hp2
    · obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.1 hp1
      have hap : a ∈ p := by rw [ha_eq]; simp
      have hat : a ∈ t := (Finset.mem_filter.1 hap).1
      have hsum_p : (∑ b ∈ p, f b) = f a := by rw [ha_eq]; simp
      have hsum_split : (∑ b ∈ n, f b) + (∑ b ∈ p, f b) = 1 := by
        calc
          (∑ b ∈ n, f b) + (∑ b ∈ p, f b) = ∑ b ∈ t, f b := by
            simpa only [n, p] using
              (Finset.sum_filter_add_sum_filter_not t (fun a => f a < 0) f)
          _ = 1 := hsum
      rw [hsum_p] at hsum_split
      have hneg_sum : (∑ b ∈ n, -f b) = f a - 1 := by
        rw [Finset.sum_neg_distrib]
        linarith
      rw [habs, hneg_sum]
      have hfa : f a ≤ 5 / 4 := by
        dsimp [f]
        exact menuCoeff_three_le_five_quarters ht hcard hq hat
      linarith
    · have hp2' : 2 ≤ p.card := by omega
      have hpcR : p.card = 2 := by omega
      have hncardR : n.card = 3 := by omega
      obtain ⟨b, hbp, c, hcp, hbc⟩ := Finset.one_lt_card.1 hp2'
      have hb_t : b ∈ t := (Finset.mem_filter.1 hbp).1
      have hc_t : c ∈ t := (Finset.mem_filter.1 hcp).1
      have hb_nonneg : 0 ≤ f b := le_of_not_gt (Finset.mem_filter.1 hbp).2
      have hc_nonneg : 0 ≤ f c := le_of_not_gt (Finset.mem_filter.1 hcp).2
      have hneg_sum : (∑ x ∈ n, -f x) ≤ (n.card : ℝ) * (2 / 25) := by
        calc
          (∑ x ∈ n, -f x) ≤ ∑ _x ∈ n, (2 / 25 : ℝ) := by
            apply sum_le_sum
            intro x hx
            have hx' := Finset.mem_filter.1 hx
            have hx_t : x ∈ t := hx'.1
            have hx_neg : f x < 0 := hx'.2
            have hbx : b ≠ x := by
              intro h
              subst b
              exact (not_lt_of_ge hb_nonneg) hx_neg
            have hcx : c ≠ x := by
              intro h
              subst c
              exact (not_lt_of_ge hc_nonneg) hx_neg
            have hbq : q b ≤ q x :=
              le_of_menuCoeff_three_neg_of_nonneg ht hq hx_t hb_t hx_neg hb_nonneg
            have hcq : q c ≤ q x :=
              le_of_menuCoeff_three_neg_of_nonneg ht hq hx_t hc_t hx_neg hc_nonneg
            dsimp [f]
            exact neg_menuCoeff_three_le_two_25_of_two_smaller ht hq hx_t hb_t hc_t
              hbx hcx hbc hbq hcq
          _ = (n.card : ℝ) * (2 / 25) := by simp [nsmul_eq_mul]
      have hncardR' : (n.card : ℝ) = 3 := by exact_mod_cast hncardR
      have hmul : (n.card : ℝ) * (2 / 25) = 6 / 25 := by rw [hncardR']; norm_num
      rw [habs]
      have hcap : 1 + 2 * (6 / 25 : ℝ) = 37 / 25 := by norm_num
      linarith


/-- The five-entry exponent-three cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_five_three_three_halves :
    SafeAgents.Rough.MenuMeanBound (Fin 5) 5 3 (3 / 2) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_three_le_three_halves ht hcard hq

/-- The cap uniformly over all action types. -/
lemma universalMenuBound_five_three_three_halves :
    SafeAgents.Rough.Cap3.SharpBudget.UniversalMenuBound 5 3 (3 / 2) := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_three_le_three_halves ht hcard hq

/-- The sharp budget-five exponent-three constant is at most `3 / 2`. -/
lemma sharpMenuConstant_five_three_le_three_halves :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 3 ≤ 3 / 2 :=
  SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant_le_of_bound (by norm_num)
    universalMenuBound_five_three_three_halves

/-- The refined five-entry symmetric witness is a lower bound for the budget-five
sharp exponent-three constant. -/
lemma fiveWitness_le_sharpMenuConstant_five_three :
    (621373400129631 / 421517125610081 : ℝ) ≤
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 3 :=
  SafeAgents.Rough.Cap4.FiveThreeWitness.M1352_401.witnessQ_coeffSum_le_sharpMenuConstant
    (by norm_num)

/-- Exact five-entry exponent-three bracket. -/
lemma sharpMenuConstant_five_three_bracket :
    (621373400129631 / 421517125610081 : ℝ) ≤
        SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 3 ∧
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 3 ≤ 3 / 2 :=
  ⟨fiveWitness_le_sharpMenuConstant_five_three,
    sharpMenuConstant_five_three_le_three_halves⟩

/-- Exact width of the five-entry exponent-three bracket. -/
lemma five_three_bracket_width_eq :
    (3 / 2 : ℝ) - 621373400129631 / 421517125610081 =
      21804576570981 / 843034251220162 := by
  norm_num

/-- The cap lies strictly below the six-entry symmetric witness. -/
lemma three_halves_lt_sixWitness :
    (3 / 2 : ℝ) < 379597425899 / 247608909589 := by
  norm_num

/-- **Unconditional five-versus-six separation at exponent three.** -/
theorem sharpMenuConstant_five_three_lt_six :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 3 <
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 6 3 := by
  calc
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 3 ≤ (3 / 2 : ℝ) :=
      sharpMenuConstant_five_three_le_three_halves
    _ < (379597425899 / 247608909589 : ℝ) := three_halves_lt_sixWitness
    _ ≤ SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 6 3 :=
      SafeAgents.Rough.Cap4.SixThreeWitness.M6.sixWitness174_49_le_sharpMenuConstant
        (by norm_num)

/-- Uniform five-versus-`K` separation at exponent three for every `K ≥ 6`. -/
theorem sharpMenuConstant_five_three_lt_of_six_le {K : ℕ} (hK : 6 ≤ K) :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 3 <
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 3 := by
  calc
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 3 ≤ (3 / 2 : ℝ) :=
      sharpMenuConstant_five_three_le_three_halves
    _ < (379597425899 / 247608909589 : ℝ) := three_halves_lt_sixWitness
    _ ≤ SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 3 :=
      SafeAgents.Rough.Cap4.SixThreeWitness.M6.sixWitness174_49_le_sharpMenuConstant hK

/-- Exact rational separation gap certificate. -/
lemma separation_gap_certificate :
    (379597425899 / 247608909589 : ℝ) - 3 / 2 =
        16368123031 / 495217819178 ∧
      (0 : ℝ) < 16368123031 / 495217819178 := by
  constructor <;> norm_num

/-- The explicit rational gap lower-bounds the true difference of sharp constants. -/
theorem separation_gap_le_sharpConstant_sub_of_six_le {K : ℕ} (hK : 6 ≤ K) :
    (16368123031 / 495217819178 : ℝ) ≤
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 3 -
        SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 3 := by
  have h5 := sharpMenuConstant_five_three_le_three_halves
  have h6 := SafeAgents.Rough.Cap4.SixThreeWitness.M6.sixWitness174_49_le_sharpMenuConstant hK
  rw [← separation_gap_certificate.1]
  linarith

end SafeAgents.Rough.Cap4.FiveThreeBelow

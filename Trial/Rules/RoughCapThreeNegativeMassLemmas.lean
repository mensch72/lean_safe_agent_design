import Trial.Rules.RoughCapThreeUpperThree
import Trial.Rules.RoughCapThreeBridge

/-!
# A joint negative-mass bound at exponent three

The pointwise estimate `menuCoeff ... ≤ 29 / 25` is reduced by the
power-mean inequality to a one-variable rational inequality.  In the
two-negative sign case this bounds the total negative mass by `4 / 25`;
the one-negative case uses the older `32 / 243` estimate.  The resulting
absolute-coefficient cap is `33 / 25`.
-/

namespace SafeAgents.Rough.Cap3.NegativeMassThreeM10

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.M9MinScale
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

lemma keyPoly_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 116 * t ^ 5 + 158 * t ^ 3 - 92 * t ^ 2 + 4 := by
  have hcert : 686 * (116 * t ^ 5 + 158 * t ^ 3 - 92 * t ^ 2 + 4) =
      7752 * t ^ 5 + 5187 * t ^ 2 * (t - 1 / 4) ^ 2 +
        71824 * t ^ 3 * (t - 1 / 4) ^ 2 + 22400 * (t - 7 / 20) ^ 2 +
        128000 * t * (t - 7 / 20) ^ 2 +
        30725 * t ^ 2 * (t - 7 / 20) ^ 2 := by
    ring
  have hRHS : 0 ≤
      7752 * t ^ 5 + 5187 * t ^ 2 * (t - 1 / 4) ^ 2 +
        71824 * t ^ 3 * (t - 1 / 4) ^ 2 + 22400 * (t - 7 / 20) ^ 2 +
        128000 * t * (t - 7 / 20) ^ 2 +
        30725 * t ^ 2 * (t - 7 / 20) ^ 2 := by
    positivity
  nlinarith

lemma normalized_le_29_25 {t : ℝ} (ht : 0 ≤ t) :
    3 / (1 + 2 * t ^ 3) - 2 / (1 + 2 * t ^ 2) ≤ 29 / 25 := by
  have h₃ : 0 < 1 + 2 * t ^ 3 := by positivity
  have h₂ : 0 < 1 + 2 * t ^ 2 := by positivity
  have hg : 3 / (1 + 2 * t ^ 3) - 2 / (1 + 2 * t ^ 2) =
      (1 + 6 * t ^ 2 - 4 * t ^ 3) / ((1 + 2 * t ^ 3) * (1 + 2 * t ^ 2)) := by
    field_simp [h₃.ne', h₂.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₃ h₂)]
  nlinarith [keyPoly_nonneg ht]

lemma ratio_le_of_power_mean {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 3 ≤ 2 * Y ^ 2) :
    3 / (1 + Y) - 2 / (1 + X) ≤ 29 / 25 := by
  let t : ℝ := Real.sqrt (X / 2)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have htsq : t ^ 2 = X / 2 := by
    dsimp [t]
    exact Real.sq_sqrt (by linarith)
  have htX : 2 * t ^ 2 = X := by rw [htsq]; ring
  have ht3 : 0 ≤ 2 * t ^ 3 := by positivity
  have hsq : (2 * t ^ 3) ^ 2 ≤ Y ^ 2 := by
    calc
      (2 * t ^ 3) ^ 2 = X ^ 3 / 2 := by rw [← htX]; ring
      _ ≤ Y ^ 2 := by linarith
  have htY : 2 * t ^ 3 ≤ Y := (sq_le_sq₀ ht3 hY).mp hsq
  have hdent : 0 < 1 + 2 * t ^ 3 := by positivity
  have hfrac : 3 / (1 + Y) ≤ 3 / (1 + 2 * t ^ 3) :=
    div_le_div_of_nonneg_left (by norm_num) hdent (by linarith)
  calc
    3 / (1 + Y) - 2 / (1 + X) ≤ 3 / (1 + 2 * t ^ 3) - 2 / (1 + X) := by
      linarith
    _ = 3 / (1 + 2 * t ^ 3) - 2 / (1 + 2 * t ^ 2) := by rw [htX]
    _ ≤ 29 / 25 := normalized_le_29_25 ht

lemma two_ratio_le_29_25 {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    3 / (1 + (u ^ 3 + v ^ 3)) - 2 / (1 + (u ^ 2 + v ^ 2)) ≤ 29 / 25 := by
  apply ratio_le_of_power_mean (by positivity) (by positivity)
  have hfactor : 2 * (u ^ 3 + v ^ 3) ^ 2 - (u ^ 2 + v ^ 2) ^ 3 =
      (u - v) ^ 2 * (u ^ 4 + 2 * u ^ 3 * v + 2 * u * v ^ 3 + v ^ 4) := by
    ring
  have hnonneg : 0 ≤ (u - v) ^ 2 *
      (u ^ 4 + 2 * u ^ 3 * v + 2 * u * v ^ 3 + v ^ 4) := by
    positivity
  nlinarith

lemma one_ratio_le_29_25 {u : ℝ} (hu : 0 ≤ u) :
    3 / (1 + u ^ 3) - 2 / (1 + u ^ 2) ≤ 29 / 25 := by
  have h := two_ratio_le_29_25 hu (show 0 ≤ (0 : ℝ) by norm_num)
  norm_num at h ⊢
  exact h

/-- The two-term power-mean inequality, with an explicit square factor. -/
lemma power_mean_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 2 + v ^ 2) ^ 3 ≤ 2 * (u ^ 3 + v ^ 3) ^ 2 := by
  have hfactor : 2 * (u ^ 3 + v ^ 3) ^ 2 - (u ^ 2 + v ^ 2) ^ 3 =
      (u - v) ^ 2 * (u ^ 4 + 2 * u ^ 3 * v + 2 * u * v ^ 3 + v ^ 4) := by
    ring
  have hnonneg : 0 ≤ (u - v) ^ 2 *
      (u ^ 4 + 2 * u ^ 3 * v + 2 * u * v ^ 3 + v ^ 4) := by
    positivity
  nlinarith

variable {A : Type} [DecidableEq A]

/-- The same power-mean inequality for a finite sum with at most two terms. -/
lemma sum_sq_cubed_le_two_mul_sum_cube_sq {s : Finset A} (hcard : s.card ≤ 2)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    (∑ a ∈ s, f a ^ 2) ^ 3 ≤ 2 * (∑ a ∈ s, f a ^ 3) ^ 2 := by
  have hc : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases hc with h | h | h
  · have hs : s = ∅ := Finset.card_eq_zero.mp h
    subst s
    norm_num
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h
    have hx : 0 ≤ f x := hf x (by simp)
    simpa [Finset.sum_singleton] using
      (power_mean_two (u := f x) (v := 0) hx (by norm_num))
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h
    have hx : 0 ≤ f x := hf x (by simp)
    have hy : 0 ≤ f y := hf y (by simp)
    simpa only [Finset.sum_pair hxy] using
      (power_mean_two (u := f x) (v := f y) hx hy)

/-- Scale the selected entry to one in the exponent-three coefficient formula. -/
lemma menuCoeff_three_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 3 q a =
      3 / (∑ b ∈ t, (q a / q b) ^ 3) - 2 / (∑ b ∈ t, (q a / q b) ^ 2) := by
  have hZ2pos : 0 < ∑ b ∈ t, q b ^ (-2 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ3pos : 0 < ∑ b ∈ t, q b ^ (-3 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN2pos : 0 < ∑ b ∈ t, (q a / q b) ^ 2 :=
    sum_pos (fun b hb => sq_pos_of_pos (div_pos (hq a ha) (hq b hb))) ht
  have hN3pos : 0 < ∑ b ∈ t, (q a / q b) ^ 3 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow2 (b : A) (hb : b ∈ t) : q b ^ (-2 : ℝ) = ((q b) ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow3 (b : A) (hb : b ∈ t) : q b ^ (-3 : ℝ) = ((q b) ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN2 : (∑ b ∈ t, (q a / q b) ^ 2) =
      q a ^ 2 * ∑ b ∈ t, q b ^ (-2 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 2) = ∑ b ∈ t, q a ^ 2 * ((q b) ^ 2)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 2 * ∑ b ∈ t, ((q b) ^ 2)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 2 * ∑ b ∈ t, q b ^ (-2 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow2 b hb).symm)
  have hN3 : (∑ b ∈ t, (q a / q b) ^ 3) =
      q a ^ 3 * ∑ b ∈ t, q b ^ (-3 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 3) = ∑ b ∈ t, q a ^ 3 * ((q b) ^ 3)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 3 * ∑ b ∈ t, ((q b) ^ 3)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 3 * ∑ b ∈ t, q b ^ (-3 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow3 b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN2, hN3]
  field_simp [hZ2pos.ne', hZ3pos.ne', hN2pos.ne', hN3pos.ne']
  rw [hpow2 a ha, hpow3 a ha]
  field_simp [(hq a ha).ne']

end SafeAgents.Rough.Cap3.NegativeMassThreeM10

import Trial.Rules.RoughCapThreeBelow33_25

/-!
# A sharper exponent-three cap below `657 / 500`

The pointwise exponent-three certificate `1157 / 1000` is improved to
`578467 / 500000 = 1.156934` using the exact degree-five polynomial
identity

`2313868 t^5 + 3156934 t^3 - 1843066 t^2 + 78467
 = (t - 852101 / 2500000)^2 * Q(t)
   + (1008691551613299272321267 / 1953125000000000000000000) * t
   + 392606557870453128943276068033 / 6103515625000000000000000000000`

with `Q(t)` having strictly positive rational coefficients.  Hence the
right-hand side is nonnegative for `t ≥ 0`, and the resulting polynomial
certificate gives

`3 / (1 + 2 t^3) - 2 / (1 + 2 t^2) ≤ 578467 / 500000`.

In the two-negative sign case the total negative mass is at most
`78467 / 500000`, and the absolute coefficient sum is at most
`2 * 578467 / 500000 - 1 = 328467 / 250000 = 1.313868`, strictly below
`657 / 500 = 1.314`.
-/

namespace SafeAgents.Rough.Cap3.Below657_500.M4

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.MenuNormalize
open SafeAgents.Rough.Cap3.M9MinScale
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.NegativeMassThreeM10

variable {A : Type} [DecidableEq A]

/-- Exact rational polynomial certificate for the improved exponent-three
pointwise bound `578467 / 500000`. -/
lemma keyPoly_578467_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 2313868 * t ^ 5 + 3156934 * t ^ 3 - 1843066 * t ^ 2 + 78467 := by
  have hcert : 2313868 * t ^ 5 + 3156934 * t ^ 3 - 1843066 * t ^ 2 + 78467 =
      (t - 852101 / 2500000) ^ 2 *
        (2313868 * t ^ 3 + (492912309167 / 312500 : ℝ) * t ^ 2 +
          (6192742589660529601 / 1562500000000 : ℝ) * t +
          (659606009030254811180567 / 976562500000000000 : ℝ)) +
        (1008691551613299272321267 / 1953125000000000000000000 : ℝ) * t +
        (392606557870453128943276068033 /
          6103515625000000000000000000000 : ℝ) := by
    ring
  rw [hcert]
  positivity

/-- Improved one-variable rational inequality: for every `t ≥ 0`,
`3 / (1 + 2 t^3) - 2 / (1 + 2 t^2) ≤ 578467 / 500000`. -/
lemma normalized_le_578467_500000 {t : ℝ} (ht : 0 ≤ t) :
    3 / (1 + 2 * t ^ 3) - 2 / (1 + 2 * t ^ 2) ≤ 578467 / 500000 := by
  have h₃ : 0 < 1 + 2 * t ^ 3 := by positivity
  have h₂ : 0 < 1 + 2 * t ^ 2 := by positivity
  have hg : 3 / (1 + 2 * t ^ 3) - 2 / (1 + 2 * t ^ 2) =
      (1 + 6 * t ^ 2 - 4 * t ^ 3) / ((1 + 2 * t ^ 3) * (1 + 2 * t ^ 2)) := by
    field_simp [h₃.ne', h₂.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₃ h₂)]
  nlinarith [keyPoly_578467_nonneg ht]

/-- Power-mean reduction with the improved constant. -/
lemma ratio_le_of_power_mean_578467 {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 3 ≤ 2 * Y ^ 2) :
    3 / (1 + Y) - 2 / (1 + X) ≤ 578467 / 500000 := by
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
    _ ≤ 578467 / 500000 := normalized_le_578467_500000 ht

/-- Improved two-ratio exponent-three bound. -/
lemma two_ratio_le_578467_500000 {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    3 / (1 + (u ^ 3 + v ^ 3)) - 2 / (1 + (u ^ 2 + v ^ 2)) ≤
      578467 / 500000 := by
  apply ratio_le_of_power_mean_578467 (by positivity) (by positivity)
  exact SafeAgents.Rough.Cap3.NegativeMassThreeM10.power_mean_two hu hv

/-- Improved one-ratio exponent-three bound. -/
lemma one_ratio_le_578467_500000 {u : ℝ} (hu : 0 ≤ u) :
    3 / (1 + u ^ 3) - 2 / (1 + u ^ 2) ≤ 578467 / 500000 := by
  have h := two_ratio_le_578467_500000 hu (show 0 ≤ (0 : ℝ) by norm_num)
  norm_num at h ⊢
  exact h

/-- Every exponent-three coefficient on a menu with at most three entries is
at most `578467 / 500000`, improving `1157 / 1000`. -/
lemma menuCoeff_three_le_578467_500000 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 3 q a ≤ 578467 / 500000 := by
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
  rw [menuCoeff_three_eq_normalized ht hq ha, hsum2, hsum3]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  have hcases : (t.erase a).card = 0 ∨ (t.erase a).card = 1 ∨
      (t.erase a).card = 2 := by omega
  rcases hcases with hc | hc | hc
  · have he : t.erase a = ∅ := Finset.card_eq_zero.1 hc
    rw [he]
    norm_num
  · obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hc
    rw [hu]
    simpa only [Finset.sum_singleton] using
      (one_ratio_le_578467_500000 (u := q a / q u) (hratio u (by rw [hu]; simp)))
  · obtain ⟨u, v, huv, he⟩ := Finset.card_eq_two.1 hc
    rw [he]
    simpa only [Finset.sum_pair huv] using
      (two_ratio_le_578467_500000 (u := q a / q u) (v := q a / q v)
        (hratio u (by rw [he]; simp))
        (hratio v (by rw [he]; simp)))

/-- In the two-negative sign case, the total negative mass is at most
`78467 / 500000`. -/
lemma two_negative_mass_le_78467_500000 {x y z : ℝ}
    (hsum : x + y + z = 1) (_hx : x < 0) (_hy : y < 0) (_hz : 0 ≤ z)
    (hz_le : z ≤ 578467 / 500000) : -x + -y ≤ 78467 / 500000 := by
  nlinarith

/-- In the two-negative sign case, the absolute sum is at most
`328467 / 250000`. -/
lemma abs_sum_three_of_two_negative_328467_250000 {x y z : ℝ}
    (hsum : x + y + z = 1) (hx : x < 0) (hy : y < 0) (hz : 0 ≤ z)
    (hz_le : z ≤ 578467 / 500000) : |x| + |y| + |z| ≤ 328467 / 250000 := by
  rw [abs_of_neg hx, abs_of_neg hy, abs_of_nonneg hz]
  nlinarith

/-- In the one-negative sign case, the older pointwise negative bound gives
the stronger absolute-sum cap `307 / 243`, which is below `328467 / 250000`. -/
lemma abs_sum_three_of_one_negative_328467_250000 {x y z : ℝ}
    (hsum : x + y + z = 1) (hx : x < 0) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hx_le : -x ≤ 32 / 243) : |x| + |y| + |z| ≤ 328467 / 250000 := by
  rw [abs_of_neg hx, abs_of_nonneg hy, abs_of_nonneg hz]
  nlinarith

/-- All eight sign cases for three numbers summing to one with the improved
pointwise upper bound `578467 / 500000` give absolute sum at most
`328467 / 250000`. -/
lemma abs_sum_three_le_328467_250000 {x y z : ℝ} (hsum : x + y + z = 1)
    (hx : x ≤ 578467 / 500000) (hy : y ≤ 578467 / 500000)
    (hz : z ≤ 578467 / 500000)
    (hxneg : -x ≤ 32 / 243) (hyneg : -y ≤ 32 / 243)
    (hzneg : -z ≤ 32 / 243) : |x| + |y| + |z| ≤ 328467 / 250000 := by
  rcases abs_cases x with ⟨hxabs, hxsign⟩ | ⟨hxabs, hxsign⟩ <;>
    rcases abs_cases y with ⟨hyabs, hysign⟩ | ⟨hyabs, hysign⟩ <;>
    rcases abs_cases z with ⟨hzabs, hzsign⟩ | ⟨hzabs, hzsign⟩ <;>
    rw [hxabs, hyabs, hzabs] <;> nlinarith

/-- The improved joint exponent-three coefficient cap `328467 / 250000`. -/
lemma sum_abs_menuCoeff_three_le_328467_250000 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 3 q a|) ≤ 328467 / 250000 := by
  classical
  obtain ⟨a₀, ha₀, hmin⟩ := exists_min_image t q ht
  have hupper (a : A) (ha : a ∈ t) : menuCoeff t 3 q a ≤ 578467 / 500000 :=
    menuCoeff_three_le_578467_500000 ht hcard hq ha
  have hneg (a : A) (ha : a ∈ t) : -menuCoeff t 3 q a ≤ 32 / 243 :=
    neg_menuCoeff_three_le ht hq ha₀ hmin ha
  have hcardpos : 0 < t.card := Finset.card_pos.2 ht
  have hcases : t.card = 1 ∨ t.card = 2 ∨ t.card = 3 := by omega
  rcases hcases with hc | hc | hc
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
    have hsum : menuCoeff ({a} : Finset A) 3 q a + 0 + 0 = 1 := by
      simpa using sum_menuCoeff (t := ({a} : Finset A)) (by simp) hq
    have h := abs_sum_three_le_328467_250000 hsum
      (hupper a (by simp)) (by norm_num : (0 : ℝ) ≤ 578467 / 500000)
      (by norm_num : (0 : ℝ) ≤ 578467 / 500000)
      (hneg a (by simp)) (by norm_num : -(0 : ℝ) ≤ 32 / 243)
      (by norm_num : -(0 : ℝ) ≤ 32 / 243)
    simpa using h
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
    have hsum : menuCoeff ({a, b} : Finset A) 3 q a +
        menuCoeff ({a, b} : Finset A) 3 q b + 0 = 1 := by
      simpa [hab, hab.symm] using
        (sum_menuCoeff (t := ({a, b} : Finset A)) (by simp) hq)
    have h := abs_sum_three_le_328467_250000 hsum
      (hupper a (by simp)) (hupper b (by simp))
      (by norm_num : (0 : ℝ) ≤ 578467 / 500000)
      (hneg a (by simp)) (hneg b (by simp))
      (by norm_num : -(0 : ℝ) ≤ 32 / 243)
    simpa [hab, hab.symm, add_assoc] using h
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hc
    have hsum : menuCoeff ({a, b, c} : Finset A) 3 q a +
        menuCoeff ({a, b, c} : Finset A) 3 q b +
        menuCoeff ({a, b, c} : Finset A) 3 q c = 1 := by
      simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using
        (sum_menuCoeff (t := ({a, b, c} : Finset A)) (by simp) hq)
    have h := abs_sum_three_le_328467_250000 hsum
      (hupper a (by simp)) (hupper b (by simp)) (hupper c (by simp))
      (hneg a (by simp)) (hneg b (by simp)) (hneg c (by simp))
    simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using h

/-- The improved cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_three_three_328467_250000 :
    MenuMeanBound (Fin 3) 3 3 (328467 / 250000) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_three_le_328467_250000 ht hcard hq

/-- The same improved cap is universal over action types. -/
lemma universalMenuBound_three_three_328467_250000 :
    UniversalMenuBound 3 3 (328467 / 250000) := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_three_le_328467_250000 ht hcard hq

/-- Consequently the sharp universal constant at exponent three is at most
`328467 / 250000 = 1.313868`. -/
lemma sharpMenuConstant_three_three_le_328467_250000 :
    sharpMenuConstant 3 3 ≤ 328467 / 250000 :=
  sharpMenuConstant_le_of_bound (by norm_num)
    universalMenuBound_three_three_328467_250000

/-- The improved bound is strictly below the previous `657 / 500` cap. -/
lemma sharpMenuConstant_three_three_lt_657_500 :
    sharpMenuConstant 3 3 < 657 / 500 :=
  sharpMenuConstant_three_three_le_328467_250000.trans_lt (by norm_num)

/-- The improved bound is also strictly below `13139 / 10000`. -/
lemma sharpMenuConstant_three_three_lt_13139_10000 :
    sharpMenuConstant 3 3 < 13139 / 10000 :=
  sharpMenuConstant_three_three_le_328467_250000.trans_lt (by norm_num)

/-- The new rational cap is strictly below `657 / 500`. -/
lemma cap_328467_250000_lt_657_500 : (328467 / 250000 : ℝ) < 657 / 500 := by
  norm_num

/-- The new rational cap is strictly below `13139 / 10000`. -/
lemma cap_328467_250000_lt_13139_10000 :
    (328467 / 250000 : ℝ) < 13139 / 10000 := by
  norm_num

end SafeAgents.Rough.Cap3.Below657_500.M4

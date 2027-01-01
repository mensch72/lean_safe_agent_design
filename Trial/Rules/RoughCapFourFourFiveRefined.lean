import Trial.Rules.RoughCapThreeBelowCardFive
import Trial.Rules.RoughCapFiveFourCap
import Trial.Rules.RoughCapThreeBridge
import Trial.Rules.RoughCapFourFourFiveSymmetric

/-!
# Scalar certificates for the four-action exponent-five cap

The positive coefficient on a four-entry menu is reduced to three equal
reciprocal ratios by the power-mean inequality. The resulting scalar envelope
is bounded by `2417 / 2000`. A largest-ratio estimate gives the universal
negative-part bound `1 / 10`. All polynomial certificates below are exact.
The resulting absolute-coefficient cap is `1417 / 1000`, strictly below `71 / 50`.
-/

namespace SafeAgents.Rough.Cap4.FourFourFiveRefined.M8

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

/-- The refined rational positive-coefficient cap. -/
noncomputable def positiveCap : ℝ := 2417 / 2000

/-- The resulting refined absolute-coefficient cap. -/
noncomputable def absCap : ℝ := 1417 / 1000

/-- The positive scalar obtained by equalizing three reciprocal ratios. -/
noncomputable def orderedNormFive (t : ℝ) : ℝ :=
  5 / (1 + 3 * t ^ 5) - 4 / (1 + 3 * t ^ 4)

set_option maxHeartbeats 1000000 in
/-- Exact square-plus-linear certificate for the refined positive scalar cap. -/
lemma positive_keyPoly_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 21753 * t ^ 9 + 31251 * t ^ 5 - 22749 * t ^ 4 + 417 := by
  have hcert :
      21753 * t ^ 9 + 31251 * t ^ 5 - 22749 * t ^ 4 + 417 =
        (21753 * t ^ 7 + (1152909 / 50) * t ^ 6 +
          (183312531 / 10000) * t ^ 5 +
          (3238521381 / 250000) * t ^ 4 +
          (796661633193 / 20000000) * t ^ 3 +
          (79176319677687 / 5000000000) * t ^ 2 +
          (5596267133473959 / 1000000000000) * t +
          18548969024874261 / 12500000000000) *
          (t - 53 / 100) ^ 2 +
        (9611355165022497 / 10000000000000000) * t +
        20946009128200851 / 125000000000000000 := by
    ring
  rw [hcert]
  positivity

/-- The equalized three-ratio positive scalar is at most `2417 / 2000`. -/
lemma orderedNormFive_le_positiveCap {t : ℝ} (ht : 0 ≤ t) :
    orderedNormFive t ≤ positiveCap := by
  have h₅ : 0 < 1 + 3 * t ^ 5 := by positivity
  have h₄ : 0 < 1 + 3 * t ^ 4 := by positivity
  have hg : orderedNormFive t =
      (1 + 15 * t ^ 4 - 12 * t ^ 5) / ((1 + 3 * t ^ 5) * (1 + 3 * t ^ 4)) := by
    unfold orderedNormFive
    field_simp [h₅.ne', h₄.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₅ h₄)]
  have hpoly := positive_keyPoly_nonneg ht
  have hid : positiveCap * ((1 + 3 * t ^ 5) * (1 + 3 * t ^ 4)) -
      (1 + 15 * t ^ 4 - 12 * t ^ 5) =
      (21753 * t ^ 9 + 31251 * t ^ 5 - 22749 * t ^ 4 + 417) / 2000 := by
    dsimp [positiveCap]
    ring
  have hnonneg : 0 ≤ positiveCap * ((1 + 3 * t ^ 5) * (1 + 3 * t ^ 4)) -
      (1 + 15 * t ^ 4 - 12 * t ^ 5) := by
    rw [hid]
    exact div_nonneg hpoly (by norm_num)
  linarith

variable {A : Type} [DecidableEq A]

/-- The power-mean inequality between the fourth and fifth power sums. -/
lemma sum_fourth_fifth_le_card_mul {s : Finset A} {f : A → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) :
    (∑ a ∈ s, f a ^ 4) ^ 5 ≤ (s.card : ℝ) * (∑ a ∈ s, f a ^ 5) ^ 4 := by
  classical
  let X : ℝ := ∑ a ∈ s, f a ^ 4
  let Y : ℝ := ∑ a ∈ s, f a ^ 5
  let Z : ℝ := ∑ a ∈ s, f a ^ 3
  have hX : 0 ≤ X := by
    dsimp [X]
    exact sum_nonneg fun a ha => pow_nonneg (hf a ha) 4
  have hY : 0 ≤ Y := by
    dsimp [Y]
    exact sum_nonneg fun a ha => pow_nonneg (hf a ha) 5
  have hZ : 0 ≤ Z := by
    dsimp [Z]
    exact sum_nonneg fun a ha => pow_nonneg (hf a ha) 3
  have hXY : X ^ 2 ≤ Z * Y := by
    dsimp [X, Y, Z]
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (r := fun a => f a ^ 4) (f := fun a => f a ^ 3) (g := fun a => f a ^ 5)
      (fun a ha => pow_nonneg (hf a ha) 3) (fun a ha => pow_nonneg (hf a ha) 5)
      (fun a _ => le_of_eq (by ring))
  have hZX : Z ^ 4 ≤ (s.card : ℝ) * X ^ 3 := by
    dsimp [Z, X]
    exact SafeAgents.Rough.Cap4.FiveFourMaxRatioM10.sum_cube_fourth_le_card_mul hf
  have hXY4 : (X ^ 2) ^ 4 ≤ (Z * Y) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hXY 4
  have hZ4Y : Z ^ 4 * Y ^ 4 ≤ ((s.card : ℝ) * X ^ 3) * Y ^ 4 :=
    mul_le_mul_of_nonneg_right hZX (by positivity)
  have hX8 : X ^ 8 ≤ (s.card : ℝ) * X ^ 3 * Y ^ 4 := by
    calc
      X ^ 8 = (X ^ 2) ^ 4 := by ring
      _ ≤ (Z * Y) ^ 4 := hXY4
      _ = Z ^ 4 * Y ^ 4 := by ring
      _ ≤ ((s.card : ℝ) * X ^ 3) * Y ^ 4 := hZ4Y
      _ = (s.card : ℝ) * X ^ 3 * Y ^ 4 := by ring
  change X ^ 5 ≤ (s.card : ℝ) * Y ^ 4
  by_cases hX0 : X = 0
  · rw [hX0]
    norm_num
    positivity
  · have hXpos : 0 < X := lt_of_le_of_ne hX (Ne.symm hX0)
    have hX3pos : 0 < X ^ 3 := pow_pos hXpos 3
    refine le_of_mul_le_mul_left (a := X ^ 3) ?_ hX3pos
    calc
      X ^ 3 * X ^ 5 = X ^ 8 := by ring
      _ ≤ (s.card : ℝ) * X ^ 3 * Y ^ 4 := hX8
      _ = X ^ 3 * ((s.card : ℝ) * Y ^ 4) := by ring

/-- Propagate the equal-ratio scalar bound through the three-term power mean. -/
lemma ratio_pos_le_of_power_mean_three {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 5 ≤ 3 * Y ^ 4) :
    5 / (1 + Y) - 4 / (1 + X) ≤ positiveCap := by
  let t : ℝ := (X / 3) ^ ((4 : ℝ)⁻¹)
  have ht : 0 ≤ t := Real.rpow_nonneg (by linarith) _
  have htn : t ^ 4 = X / 3 := by
    dsimp [t]
    exact Real.rpow_inv_natCast_pow (by linarith) (by norm_num)
  have htX : 3 * t ^ 4 = X := by rw [htn]; ring
  have hpow' : (3 * t ^ 4) ^ 5 ≤ 3 * Y ^ 4 := by rwa [htX]
  have hfour : (3 * t ^ 5) ^ 4 ≤ Y ^ 4 := by
    have hid : (3 * t ^ 5) ^ 4 = (3 * t ^ 4) ^ 5 / 3 := by ring
    rw [hid]
    linarith
  have htY : 3 * t ^ 5 ≤ Y :=
    (pow_le_pow_iff_left₀ (by positivity : 0 ≤ 3 * t ^ 5) hY
      (by norm_num : 4 ≠ 0)).mp hfour
  have hcompare : 5 / (1 + Y) ≤ 5 / (1 + 3 * t ^ 5) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  calc
    5 / (1 + Y) - 4 / (1 + X) ≤ 5 / (1 + 3 * t ^ 5) - 4 / (1 + X) := by
      linarith
    _ = 5 / (1 + 3 * t ^ 5) - 4 / (1 + 3 * t ^ 4) := by rw [htX]
    _ = orderedNormFive t := rfl
    _ ≤ positiveCap := orderedNormFive_le_positiveCap ht

/-- The normalized positive coefficient for at most three nonnegative ratios. -/
lemma normalized_pos_sum_le_positiveCap {s : Finset A} (hcard : s.card ≤ 3)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    5 / (1 + ∑ a ∈ s, f a ^ 5) - 4 / (1 + ∑ a ∈ s, f a ^ 4) ≤ positiveCap := by
  have hX : 0 ≤ ∑ a ∈ s, f a ^ 4 :=
    sum_nonneg fun a ha => pow_nonneg (hf a ha) 4
  have hY : 0 ≤ ∑ a ∈ s, f a ^ 5 :=
    sum_nonneg fun a ha => pow_nonneg (hf a ha) 5
  have hpow : (∑ a ∈ s, f a ^ 4) ^ 5 ≤ 3 * (∑ a ∈ s, f a ^ 5) ^ 4 := by
    have h := sum_fourth_fifth_le_card_mul (s := s) (f := f) hf
    have hcardR : (s.card : ℝ) ≤ 3 := by exact_mod_cast hcard
    have hY4 : 0 ≤ (∑ a ∈ s, f a ^ 5) ^ 4 := by positivity
    exact h.trans (mul_le_mul_of_nonneg_right hcardR hY4)
  exact ratio_pos_le_of_power_mean_three hX hY hpow

/-- Every exponent-five coefficient on at most four actions is at most
`2417 / 2000`. -/
lemma menuCoeff_five_le_positiveCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 5 q a ≤ positiveCap := by
  classical
  rw [SafeAgents.Rough.Cap3.BelowCardFive.M8.menuCoeff_five_eq_normalized_erase
    ht hq ha]
  have hcardErase : (t.erase a).card ≤ 3 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  exact normalized_pos_sum_le_positiveCap hcardErase hratio

/-! ## Universal negative-part estimate -/

set_option maxHeartbeats 1000000 in
/-- Exact certificate at the boundary `X = u ^ 4`. -/
lemma negative_boundary_poly_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ u ^ 9 - 39 * u ^ 5 + 51 * u ^ 4 + 11 := by
  have hcert :
      u ^ 9 - 39 * u ^ 5 + 51 * u ^ 4 + 11 =
        (u ^ 7 + (1699 / 500) * u ^ 6 + (8659803 / 1000000) * u ^ 5 +
          (4904335099 / 250000000) * u ^ 4 +
          (532465333201 / 200000000000) * u ^ 3 +
          (1709575803325497 / 500000000000000) * u ^ 2 +
          (3933202342983378607 / 1000000000000000000) * u +
          436911889318394321899 / 125000000000000000000) *
          (u - 1699 / 1000) ^ 2 +
        (523426982773067576157609 / 1000000000000000000000000) * u +
        113809703381633632012024701 / 125000000000000000000000000 := by
    ring
  rw [hcert]
  positivity

/-- Exact certificate for the derivative in the aggregate variable. -/
lemma negative_deriv_poly_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ 2 * u ^ 5 - 39 * u + 51 := by
  have hcert : 2 * u ^ 5 - 39 * u + 51 =
      (2 * u ^ 3 + (17 / 3) * u ^ 2 + (289 / 24) * u + 4913 / 216) *
        (u - 17 / 12) ^ 2 + (13253 / 10368) * u + 166447 / 31104 := by
    ring
  rw [hcert]
  positivity

/-- The cleared negative scalar polynomial is nonnegative above the boundary
`X = u ^ 4`. -/
lemma negative_cleared_poly_nonneg {u X : ℝ} (hu : 0 ≤ u) (hX : u ^ 4 ≤ X) :
    0 ≤ u * X ^ 2 + (51 - 39 * u) * X + 11 := by
  let v : ℝ := X - u ^ 4
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hB := negative_boundary_poly_nonneg hu
  have hD := negative_deriv_poly_nonneg hu
  have hprod : 0 ≤ (2 * u ^ 5 - 39 * u + 51) * v := mul_nonneg hD hv
  have hsq : 0 ≤ u * v ^ 2 := mul_nonneg hu (sq_nonneg v)
  have hid : u * X ^ 2 + (51 - 39 * u) * X + 11 =
      (u ^ 9 - 39 * u ^ 5 + 51 * u ^ 4 + 11) +
        (2 * u ^ 5 - 39 * u + 51) * v + u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

/-- The universal negative scalar estimate, using only a largest-ratio bound. -/
lemma normalized_neg_five_max_le_one_tenth {u X Y : ℝ}
    (hu : 0 ≤ u) (hY0 : 0 ≤ Y) (hX : u ^ 4 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ 1 / 10 := by
  have hX0 : 0 ≤ X := by nlinarith [pow_nonneg hu 4]
  have huX : 0 ≤ u * X := mul_nonneg hu hX0
  have hdenX : 0 < 1 + X := by linarith
  have hdenY : 0 < 1 + Y := by linarith
  have hdenu : 0 < 1 + u * X := by linarith
  have hcompare : 5 / (1 + u * X) ≤ 5 / (1 + Y) :=
    div_le_div_of_nonneg_left (by norm_num) hdenY (by linarith)
  have hle : 4 / (1 + X) - 5 / (1 + Y) ≤
      4 / (1 + X) - 5 / (1 + u * X) := by linarith
  refine hle.trans ?_
  have hg : 4 / (1 + X) - 5 / (1 + u * X) =
      ((4 * u - 5) * X - 1) / ((1 + X) * (1 + u * X)) := by
    field_simp [hdenX.ne', hdenu.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hdenX hdenu)]
  have hpoly := negative_cleared_poly_nonneg hu hX
  nlinarith

/-- The exponent-five negative part is at most `1 / 10` on every nonempty
menu, without any cardinality restriction. -/
lemma neg_menuCoeff_five_le_one_tenth_any {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    -menuCoeff t 5 q a ≤ 1 / 10 := by
  classical
  rw [SafeAgents.Rough.Cap3.BelowCardFive.M8.menuCoeff_five_eq_normalized_erase
    ht hq ha]
  let s : Finset A := t.erase a
  let f : A → ℝ := fun b => q a / q b
  have hf : ∀ b ∈ s, 0 ≤ f b := by
    intro b hb
    exact (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  by_cases hs : s.Nonempty
  · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s f hs
    let u : ℝ := f m
    let X : ℝ := ∑ b ∈ s, f b ^ 4
    let Y : ℝ := ∑ b ∈ s, f b ^ 5
    have hu : 0 ≤ u := hf m hm
    have hY0 : 0 ≤ Y := by
      dsimp [Y]
      exact sum_nonneg fun b hb => pow_nonneg (hf b hb) 5
    have hX : u ^ 4 ≤ X := by
      dsimp [u, X]
      exact Finset.single_le_sum (fun b hb => pow_nonneg (hf b hb) 4) hm
    have hY : Y ≤ u * X := by
      calc
        Y = ∑ b ∈ s, f b * f b ^ 4 := by
          dsimp [Y]
          apply sum_congr rfl
          intro b _
          ring
        _ ≤ ∑ b ∈ s, u * f b ^ 4 := by
          apply sum_le_sum
          intro b hb
          exact mul_le_mul_of_nonneg_right (hmax b hb) (pow_nonneg (hf b hb) 4)
        _ = u * X := by dsimp [X]; rw [Finset.mul_sum]
    have h : 4 / (1 + X) - 5 / (1 + Y) ≤ 1 / 10 :=
      normalized_neg_five_max_le_one_tenth hu hY0 hX hY
    dsimp [X, Y, s, f] at h
    linarith
  · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    dsimp [s] at hs0 ⊢
    rw [hs0]
    norm_num

/-! ## Ordered sign-count cases and the menu bound -/

/-- The ordered sign-case estimate for the absolute coefficient sum on at most
four actions.  If there are at least two nonnegative coefficients, there are
at most two negative ones, so the universal negative bound suffices. -/
lemma sum_abs_menuCoeff_five_le_absCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ absCap := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ absCap
  have hsum : (∑ a ∈ t, f a) = 1 := by
    dsimp [f]
    exact sum_menuCoeff ht hq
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
  have hpnonempty : p.Nonempty :=
    ⟨a₀, Finset.mem_filter.2 ⟨ha₀, not_lt_of_ge ha₀0⟩⟩
  have hp_pos : 0 < p.card := Finset.card_pos.2 hpnonempty
  by_cases hp1 : p.card = 1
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
    have hfa : f a ≤ positiveCap := by
      dsimp [f]
      exact menuCoeff_five_le_positiveCap ht hcard hq hat
    have hcap : 2 * positiveCap - 1 = absCap := by
      norm_num [positiveCap, absCap]
    linarith
  · have hp2 : 2 ≤ p.card := by omega
    have hn_le : n.card ≤ 2 := by omega
    have hneg_sum : (∑ b ∈ n, -f b) ≤ (n.card : ℝ) * (1 / 10) := by
      calc
        (∑ b ∈ n, -f b) ≤ ∑ _b ∈ n, (1 / 10 : ℝ) := by
          apply sum_le_sum
          intro b hb
          have hb' := Finset.mem_filter.1 hb
          dsimp [f]
          exact neg_menuCoeff_five_le_one_tenth_any ht hq hb'.1
        _ = (n.card : ℝ) * (1 / 10) := by simp [nsmul_eq_mul]
    have hncardR : (n.card : ℝ) ≤ 2 := by exact_mod_cast hn_le
    have hmul : (n.card : ℝ) * (1 / 10 : ℝ) ≤ 2 * (1 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_right hncardR (by norm_num)
    rw [habs]
    have hcap : 1 + 2 * (2 * (1 / 10 : ℝ)) ≤ absCap := by
      norm_num [absCap]
    linarith

/-- The explicit `1417 / 1000` cap as a canonical four-action menu bound. -/
lemma menuMeanBound_fin_four_five_absCap :
    MenuMeanBound (Fin 4) 4 5 absCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_absCap ht hcard hq

/-- Explicit-fraction form of the refined canonical finite menu cap. -/
lemma menuMeanBound_fin_four_five_1417_1000 :
    MenuMeanBound (Fin 4) 4 5 (1417 / 1000) := by
  change MenuMeanBound (Fin 4) 4 5 absCap
  exact menuMeanBound_fin_four_five_absCap

/-- The same cap uniformly over all action types. -/
lemma universalMenuBound_four_five_absCap :
    UniversalMenuBound 4 5 absCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_absCap ht hcard hq

/-- Upper bound for the four-action exponent-five sharp constant. -/
lemma sharpMenuConstant_four_five_le_absCap :
    sharpMenuConstant 4 5 ≤ absCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_four_five_absCap

/-- The new cap is strictly below the generic cardinality factor `7`. -/
lemma absCap_lt_cardFactor_four_five : absCap < cardFactor 4 5 := by
  norm_num [absCap, cardFactor]

/-- The refined cap strictly improves the previous `71 / 50` certificate. -/
lemma absCap_lt_71_50 : absCap < (71 / 50 : ℝ) := by
  norm_num [absCap]

/-- Explicit-fraction upper bound for the sharp constant. -/
lemma sharpMenuConstant_four_five_le_1417_1000 :
    sharpMenuConstant 4 5 ≤ (1417 / 1000 : ℝ) := by
  change sharpMenuConstant 4 5 ≤ absCap
  exact sharpMenuConstant_four_five_le_absCap

end SafeAgents.Rough.Cap4.FourFourFiveRefined.M8

/-! ## Exact bracket against the audited symmetric witness -/

namespace SafeAgents.Rough.Cap4.FourFourFiveRefinedBracket.M8

open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FourFourFiveRefined.M8
open SafeAgents.Rough.Cap4.FourFourFiveSymmetricM3

/-- Exact rational bracket using the refined four-action exponent-five cap. -/
theorem sharpMenuConstant_four_five_refined_bracket :
    witnessValue ≤ sharpMenuConstant 4 5 ∧
      sharpMenuConstant 4 5 ≤ (1417 / 1000 : ℝ) := by
  constructor
  · exact witnessValue_le_sharpMenuConstant (by norm_num)
  · exact sharpMenuConstant_four_five_le_1417_1000

/-- Exact width of the refined bracket. -/
lemma refined_bracket_width :
    (1417 / 1000 : ℝ) - witnessValue =
      22817911522109866851348617351 / 46907293665085520064391723303000 := by
  norm_num [witnessValue]

/-- The refined bracket has positive width below `1 / 1000`. -/
lemma refined_bracket_width_lt :
    0 < (1417 / 1000 : ℝ) - witnessValue ∧
      (1417 / 1000 : ℝ) - witnessValue < 1 / 1000 := by
  constructor <;> norm_num [witnessValue]

end SafeAgents.Rough.Cap4.FourFourFiveRefinedBracket.M8

import Trial.Rules.RoughCapSixFourOrdered
import Trial.Rules.RoughCapSixFourSymmetricMax

/-!
# Six-action exponent-four cap: `8219 / 5000`

In the four-negative/two-nonnegative sign case, order the four negative
entries by their `q`-values.  The five-, four-, three- and two-smaller-entry
bounds are respectively `719 / 10000`, `77 / 1000`, `83 / 1000` and `9 / 100`.
Their sum is `3219 / 10000`, so the absolute-coefficient cap is
`1 + 2 * (3219 / 10000) = 8219 / 5000`, strictly below the audited `411 / 250`.
The strengthened five-smaller-entry scalar certificate is proved below; the
other scalar estimates are reused from the audited development.
-/

namespace SafeAgents.Rough.Cap4.SixFourCap8219_5000M7

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FiveFourMaxRatioM9
open SafeAgents.Rough.Cap4.SixFourFirstCapM5
open SafeAgents.Rough.Cap4.SixFourSymmetricMax

variable {A : Type} [DecidableEq A]

/-! ## A tighter scalar certificate for the five-smaller-entry bound -/

lemma five_large_deriv_poly_nonneg_719_10000 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ 1438 * u ^ 4 - 23529 * u + 40719 := by
  have hcert : 1438 * u ^ 4 - 23529 * u + 40719 =
      (1438 * u ^ 2 + (23008 / 5) * u + 276096 / 25) * (u - 8 / 5) ^ 2 +
        ((3899 / 125) * u + 7779231 / 625) := by
    ring
  rw [hcert]
  positivity

lemma five_large_boundary_poly_nonneg_719_10000 {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ 719 * u ^ 7 - 23529 * u ^ 4 + 40719 * u ^ 3 - 105620 * u + 173595 := by
  have hu0 : 0 ≤ u := by linarith
  have hcert : 719 * u ^ 7 - 23529 * u ^ 4 + 40719 * u ^ 3 - 105620 * u + 173595 =
      (619839748181421969399 / 16000000000000000 +
          (41577872454839679 / 3200000000000) * u +
          (7245226414677 / 2000000000) * u ^ 2 +
          (38540260053 / 4000000) * u ^ 3 +
          (3039213 / 1000) * u ^ 4 + 719 * u ^ 5) *
          (u - 4227 / 2000) ^ 2 +
        ((6101253025736884182337 / 64000000000000000000) * u +
          35075324015745700526254929 / 64000000000000000000000) := by
    ring
  rw [hcert]
  positivity

lemma five_large_cleared_poly_nonneg_719_10000 {u X : ℝ} (hu : 1 ≤ u)
    (hX : u ^ 3 + 4 ≤ X) :
    0 ≤ 719 * u * X ^ 2 + (40719 - 29281 * u) * X + 10719 := by
  let v : ℝ := X - (u ^ 3 + 4)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hu0 : 0 ≤ u := by linarith
  have hK := five_large_boundary_poly_nonneg_719_10000 hu
  have hD := five_large_deriv_poly_nonneg_719_10000 hu0
  have hprod : 0 ≤ (1438 * u ^ 4 - 23529 * u + 40719) * v := mul_nonneg hD hv
  have hsq : 0 ≤ 719 * u * v ^ 2 := by positivity
  have hid : 719 * u * X ^ 2 + (40719 - 29281 * u) * X + 10719 =
      (719 * u ^ 7 - 23529 * u ^ 4 + 40719 * u ^ 3 - 105620 * u + 173595) +
        (1438 * u ^ 4 - 23529 * u + 40719) * v + 719 * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma normalized_neg_four_five_max_le_719_10000 {u X Y : ℝ}
    (hu : 1 ≤ u) (hY0 : 0 ≤ Y) (hX : u ^ 3 + 4 ≤ X) (hY : Y ≤ u * X) :
    3 / (1 + X) - 4 / (1 + Y) ≤ 719 / 10000 := by
  have hu0 : 0 ≤ u := by linarith
  have huX : 0 ≤ u * X := mul_nonneg hu0 (by nlinarith [pow_nonneg hu0 3])
  have hX0 : 0 ≤ X := by nlinarith [pow_nonneg hu0 3]
  have hdenX : 0 < 1 + X := by linarith
  have hdenY : 0 < 1 + Y := by linarith
  have hdenu : 0 < 1 + u * X := by linarith
  have hcompare : 4 / (1 + u * X) ≤ 4 / (1 + Y) :=
    div_le_div_of_nonneg_left (by norm_num) hdenY (by linarith)
  have hle : 3 / (1 + X) - 4 / (1 + Y) ≤
      3 / (1 + X) - 4 / (1 + u * X) := by linarith
  refine hle.trans ?_
  have hg : 3 / (1 + X) - 4 / (1 + u * X) =
      ((3 * u - 4) * X - 1) / ((1 + X) * (1 + u * X)) := by
    field_simp [hdenX.ne', hdenu.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hdenX hdenu)]
  have hpoly := five_large_cleared_poly_nonneg_719_10000 hu hX
  nlinarith [hpoly]


/-! ## Scalar certificates for the four- and three-smaller-entry bounds -/

lemma three_large_deriv_poly_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ 166 * u ^ 4 - 2585 * u + 4083 := by
  have hcert : 166 * u ^ 4 - 2585 * u + 4083 =
      (166 * u ^ 2 + (2656 / 5) * u + 31872 / 25) * (u - 8 / 5) ^ 2 +
        ((16843 / 125) * u + 512067 / 625) := by
    ring
  rw [hcert]
  positivity

lemma three_large_boundary_poly_nonneg {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ 83 * u ^ 7 - 2585 * u ^ 4 + 4083 * u ^ 3 - 5502 * u + 9249 := by
  have hu0 : 0 ≤ u := by linarith
  have hcert : 83 * u ^ 7 - 2585 * u ^ 4 + 4083 * u ^ 3 - 5502 * u + 9249 =
      (3488054049 / 1600000 + (26042163 / 32000) * u + (550443 / 2000) * u ^ 2 +
          (418569 / 400) * u ^ 3 + (3403 / 10) * u ^ 4 + 83 * u ^ 5) *
          (u - 41 / 20) ^ 2 +
        (55941143631 / 640000000 + (1028484021 / 64000000) * u) := by
    ring
  rw [hcert]
  positivity

lemma three_large_cleared_poly_nonneg {u X : ℝ} (hu : 1 ≤ u)
    (hX : u ^ 3 + 2 ≤ X) :
    0 ≤ 83 * u * X ^ 2 + (4083 - 2917 * u) * X + 1083 := by
  let v : ℝ := X - (u ^ 3 + 2)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hu0 : 0 ≤ u := by linarith
  have hK := three_large_boundary_poly_nonneg hu
  have hD := three_large_deriv_poly_nonneg hu0
  have hprod : 0 ≤ (166 * u ^ 4 - 2585 * u + 4083) * v := mul_nonneg hD hv
  have hsq : 0 ≤ 83 * u * v ^ 2 := by positivity
  have hid : 83 * u * X ^ 2 + (4083 - 2917 * u) * X + 1083 =
      (83 * u ^ 7 - 2585 * u ^ 4 + 4083 * u ^ 3 - 5502 * u + 9249) +
        (166 * u ^ 4 - 2585 * u + 4083) * v + 83 * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

/-- The negative scalar estimate when three reciprocal ratios are at least one. -/
lemma normalized_neg_four_three_max_le_eightyThree_thousandth {u X Y : ℝ}
    (hu : 1 ≤ u) (hY0 : 0 ≤ Y) (hX : u ^ 3 + 2 ≤ X) (hY : Y ≤ u * X) :
    3 / (1 + X) - 4 / (1 + Y) ≤ 83 / 1000 := by
  have hu0 : 0 ≤ u := by linarith
  have huX : 0 ≤ u * X := mul_nonneg hu0 (by nlinarith [pow_nonneg hu0 3])
  have hX0 : 0 ≤ X := by nlinarith [pow_nonneg hu0 3]
  have hdenX : 0 < 1 + X := by linarith
  have hdenY : 0 < 1 + Y := by linarith
  have hdenu : 0 < 1 + u * X := by linarith
  have hcompare : 4 / (1 + u * X) ≤ 4 / (1 + Y) :=
    div_le_div_of_nonneg_left (by norm_num) hdenY (by linarith)
  have hle : 3 / (1 + X) - 4 / (1 + Y) ≤
      3 / (1 + X) - 4 / (1 + u * X) := by linarith
  refine hle.trans ?_
  have hg : 3 / (1 + X) - 4 / (1 + u * X) =
      ((3 * u - 4) * X - 1) / ((1 + X) * (1 + u * X)) := by
    field_simp [hdenX.ne', hdenu.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hdenX hdenu)]
  have hpoly := three_large_cleared_poly_nonneg hu hX
  nlinarith [hpoly]

lemma four_large_deriv_poly_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ 154 * u ^ 4 - 2461 * u + 4077 := by
  have hcert : 154 * u ^ 4 - 2461 * u + 4077 =
      (154 * u ^ 2 + (2464 / 5) * u + 29568 / 25) * (u - 8 / 5) ^ 2 +
        ((7767 / 125) * u + 655773 / 625) := by
    ring
  rw [hcert]
  positivity

lemma four_large_boundary_poly_nonneg {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ 77 * u ^ 7 - 2461 * u ^ 4 + 4077 * u ^ 3 - 8076 * u + 13308 := by
  have hu0 : 0 ≤ u := by linarith
  have hcert : 77 * u ^ 7 - 2461 * u ^ 4 + 4077 * u ^ 3 - 8076 * u + 13308 =
      (2572908219045 / 844596301 + (14720719328 / 13845841) * u +
          (72301723 / 226981) * u ^ 2 + (3725799 / 3721) * u ^ 3 +
          (19558 / 61) * u ^ 4 + 77 * u ^ 5) * (u - 127 / 61) ^ 2 +
        (325184996790663 / 3142742836021 + (9662256682 / 51520374361) * u) := by
    ring_nf
  rw [hcert]
  positivity

lemma four_large_cleared_poly_nonneg {u X : ℝ} (hu : 1 ≤ u)
    (hX : u ^ 3 + 3 ≤ X) :
    0 ≤ 77 * u * X ^ 2 + (4077 - 2923 * u) * X + 1077 := by
  let v : ℝ := X - (u ^ 3 + 3)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hu0 : 0 ≤ u := by linarith
  have hK := four_large_boundary_poly_nonneg hu
  have hD := four_large_deriv_poly_nonneg hu0
  have hprod : 0 ≤ (154 * u ^ 4 - 2461 * u + 4077) * v := mul_nonneg hD hv
  have hsq : 0 ≤ 77 * u * v ^ 2 := by positivity
  have hid : 77 * u * X ^ 2 + (4077 - 2923 * u) * X + 1077 =
      (77 * u ^ 7 - 2461 * u ^ 4 + 4077 * u ^ 3 - 8076 * u + 13308) +
        (154 * u ^ 4 - 2461 * u + 4077) * v + 77 * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

/-- The negative scalar estimate when four reciprocal ratios are at least one. -/
lemma normalized_neg_four_four_max_le_seventySeven_thousandth {u X Y : ℝ}
    (hu : 1 ≤ u) (hY0 : 0 ≤ Y) (hX : u ^ 3 + 3 ≤ X) (hY : Y ≤ u * X) :
    3 / (1 + X) - 4 / (1 + Y) ≤ 77 / 1000 := by
  have hu0 : 0 ≤ u := by linarith
  have huX : 0 ≤ u * X := mul_nonneg hu0 (by nlinarith [pow_nonneg hu0 3])
  have hX0 : 0 ≤ X := by nlinarith [pow_nonneg hu0 3]
  have hdenX : 0 < 1 + X := by linarith
  have hdenY : 0 < 1 + Y := by linarith
  have hdenu : 0 < 1 + u * X := by linarith
  have hcompare : 4 / (1 + u * X) ≤ 4 / (1 + Y) :=
    div_le_div_of_nonneg_left (by norm_num) hdenY (by linarith)
  have hle : 3 / (1 + X) - 4 / (1 + Y) ≤
      3 / (1 + X) - 4 / (1 + u * X) := by linarith
  refine hle.trans ?_
  have hg : 3 / (1 + X) - 4 / (1 + u * X) =
      ((3 * u - 4) * X - 1) / ((1 + X) * (1 + u * X)) := by
    field_simp [hdenX.ne', hdenu.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hdenX hdenu)]
  have hpoly := four_large_cleared_poly_nonneg hu hX
  nlinarith [hpoly]

/-! ## Menu-level ordered negative bounds -/

/-- If a selected entry has at least `k` distinct smaller entries (in the
`q`-order), its negative part is bounded by the scalar estimate based on
`k` reciprocal ratios at least one. -/
lemma neg_menuCoeff_four_le_of_smaller_card {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t)
    (k : ℕ) (hk : 1 ≤ k) (r : Finset A) (hr : r ⊆ t.erase a)
    (hrcard : r.card = k) (hrq : ∀ d ∈ r, q d ≤ q a) {B : ℝ}
    (hscalar : ∀ u X Y : ℝ, 1 ≤ u → 0 ≤ Y →
      u ^ 3 + ((k : ℝ) - 1) ≤ X → Y ≤ u * X →
      3 / (1 + X) - 4 / (1 + Y) ≤ B) :
    -menuCoeff t 4 q a ≤ B := by
  classical
  rw [SafeAgents.Rough.Cap3.ExponentFourSharpM8.menuCoeff_four_eq_normalized_erase
    ht hq ha]
  let s : Finset A := t.erase a
  let f : A → ℝ := fun d => q a / q d
  have hf : ∀ d ∈ s, 0 ≤ f d := by
    intro d hd
    exact (div_pos (hq a ha) (hq d (Finset.mem_erase.1 hd).2)).le
  have hr' : r ⊆ s := by simpa [s] using hr
  have hrf1 : ∀ d ∈ r, 1 ≤ f d := by
    intro d hd
    dsimp [f]
    rw [le_div_iff₀ (hq d (Finset.mem_erase.1 (hr' hd)).2)]
    simpa using hrq d hd
  have hrne : r.Nonempty := by
    apply Finset.card_pos.1
    omega
  obtain ⟨d0, hd0r⟩ := hrne
  have hs : s.Nonempty := ⟨d0, hr' hd0r⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s f hs
  let u : ℝ := f m
  let X : ℝ := ∑ d ∈ s, f d ^ 3
  let Y : ℝ := ∑ d ∈ s, f d ^ 4
  have hu : 1 ≤ u := by
    have h1 := hrf1 d0 hd0r
    exact h1.trans (hmax d0 (hr' hd0r))
  have hY0 : 0 ≤ Y := by
    dsimp [Y]
    exact sum_nonneg fun d hd => pow_nonneg (hf d hd) 4
  have hY : Y ≤ u * X := by
    calc
      Y = ∑ d ∈ s, f d * f d ^ 3 := by
        dsimp [Y]
        apply sum_congr rfl
        intro d _
        ring
      _ ≤ ∑ d ∈ s, u * f d ^ 3 := by
        apply sum_le_sum
        intro d hd
        exact mul_le_mul_of_nonneg_right (hmax d hd) (pow_nonneg (hf d hd) 3)
      _ = u * X := by dsimp [X]; rw [Finset.mul_sum]
  have hpow1 : ∀ d ∈ r, (1 : ℝ) ≤ f d ^ 3 := by
    intro d hd
    have h1 := hrf1 d hd
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h1 3
    norm_num at h
    exact h
  have hlow : ((k : ℝ) - 1) ≤ ∑ d ∈ s.erase m, f d ^ 3 := by
    by_cases hmr : m ∈ r
    · have hsub : r.erase m ⊆ s.erase m := by
        intro d hd
        have hd' := Finset.mem_erase.1 hd
        exact Finset.mem_erase.2 ⟨hd'.1, hr' hd'.2⟩
      calc
        ((k : ℝ) - 1) = ((r.erase m).card : ℝ) := by
          rw [Finset.card_erase_of_mem hmr, hrcard, Nat.cast_sub hk, Nat.cast_one]
        _ = ∑ _d ∈ r.erase m, (1 : ℝ) := by simp [nsmul_eq_mul]
        _ ≤ ∑ d ∈ r.erase m, f d ^ 3 := by
          apply Finset.sum_le_sum
          intro d hd
          exact hpow1 d (Finset.mem_erase.1 hd).2
        _ ≤ ∑ d ∈ s.erase m, f d ^ 3 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro d hd _
          exact pow_nonneg (hf d (Finset.mem_erase.1 hd).2) 3
    · have hsub : r ⊆ s.erase m := by
        intro d hd
        apply Finset.mem_erase.2
        refine ⟨?_, hr' hd⟩
        intro hdm
        apply hmr
        rw [← hdm]
        exact hd
      have hk1 : ((k : ℝ) - 1) ≤ (k : ℝ) := by
        have h : (k - 1 : ℕ) ≤ k := Nat.sub_le _ _
        have hcast : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
        rwa [Nat.cast_sub hk, Nat.cast_one] at hcast
      have hlow' : ((k : ℝ) - 1) ≤ ∑ d ∈ r, f d ^ 3 := by
        calc
          ((k : ℝ) - 1) ≤ (k : ℝ) := hk1
          _ = ∑ _d ∈ r, (1 : ℝ) := by
            rw [← hrcard]
            simp [nsmul_eq_mul]
          _ ≤ ∑ d ∈ r, f d ^ 3 := by
            apply Finset.sum_le_sum
            intro d hd
            exact hpow1 d hd
      exact hlow'.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun d hd _ => pow_nonneg (hf d (Finset.mem_erase.1 hd).2) 3))
  have hX : u ^ 3 + ((k : ℝ) - 1) ≤ X := by
    have hsum : X = u ^ 3 + ∑ d ∈ s.erase m, f d ^ 3 := by
      dsimp [X, u]
      exact (Finset.add_sum_erase s (fun d => f d ^ 3) hm).symm
    rw [hsum]
    linarith
  have h : 3 / (1 + X) - 4 / (1 + Y) ≤ B :=
    hscalar u X Y hu hY0 hX hY
  dsimp [X, Y, s, f] at h
  linarith

/-- In a six-entry menu with four negative and two nonnegative exponent-four
coefficients, ordering the four negative entries gives total negative mass at
most `3219 / 10000`. -/
lemma sum_neg_menuCoeff_four_le_3219_10000_of_four_neg_two_pos
    {t : Finset A} (ht : t.Nonempty) (hcard : t.card ≤ 6) {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 4 q a)
    (hn4 : (t.filter fun a => f a < 0).card = 4)
    (hp2 : (t.filter fun a => ¬ f a < 0).card = 2) :
    (∑ x ∈ (t.filter fun a => f a < 0), -f x) ≤ 3219 / 10000 := by
  classical
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ x ∈ n, -f x) ≤ 3219 / 10000
  have hn4' : n.card = 4 := hn4
  have hp2' : p.card = 2 := hp2
  have hcards : n.card + p.card = t.card := by
    dsimp [n, p]
    exact Finset.card_filter_add_card_filter_not (s := t) (fun a => f a < 0)
  have htcard : t.card = 6 := by
    have hle : t.card ≤ 6 := hcard
    omega
  have hqle_of_pos : ∀ {x b : A}, x ∈ n → b ∈ p → q b ≤ q x := by
    intro x b hxn hbp
    have hx' := Finset.mem_filter.1 hxn
    have hb' := Finset.mem_filter.1 hbp
    have hxneg : menuCoeff t 4 q x < 0 := by
      rw [← hf x hx'.1]
      exact hx'.2
    have hbnonneg : 0 ≤ menuCoeff t 4 q b := by
      rw [← hf b hb'.1]
      exact le_of_not_gt hb'.2
    exact SafeAgents.Rough.Cap4.FiveFourMaxRatioM9.le_of_menuCoeff_four_neg_of_nonneg
      ht hq hx'.1 hb'.1 hxneg hbnonneg
  -- Largest-`q` negative entry a3.
  have hnne : n.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨a3, ha3n, hmax3⟩ := Finset.exists_max_image n q hnne
  have ha3' := Finset.mem_filter.1 ha3n
  have ha3t : a3 ∈ t := ha3'.1
  have hn3card : (n.erase a3).card = 3 := by
    rw [Finset.card_erase_of_mem ha3n, hn4']
  have hn3ne : (n.erase a3).Nonempty := Finset.card_pos.1 (by omega)
  -- Second largest negative entry a2.
  obtain ⟨a2, ha2n3, hmax2⟩ := Finset.exists_max_image (n.erase a3) q hn3ne
  have ha2n : a2 ∈ n := (Finset.mem_erase.1 ha2n3).2
  have ha2neo3 : a2 ≠ a3 := (Finset.mem_erase.1 ha2n3).1
  have ha2' := Finset.mem_filter.1 ha2n
  have ha2t : a2 ∈ t := ha2'.1
  have hn2card : ((n.erase a3).erase a2).card = 2 := by
    rw [Finset.card_erase_of_mem ha2n3, hn3card]
  have hn2ne : ((n.erase a3).erase a2).Nonempty := Finset.card_pos.1 (by omega)
  -- Third largest negative entry a1.
  obtain ⟨a1, ha1n2, hmax1⟩ :=
    Finset.exists_max_image ((n.erase a3).erase a2) q hn2ne
  have ha1n3 : a1 ∈ n.erase a3 := (Finset.mem_erase.1 ha1n2).2
  have ha1n : a1 ∈ n := (Finset.mem_erase.1 ha1n3).2
  have ha1' := Finset.mem_filter.1 ha1n
  have ha1t : a1 ∈ t := ha1'.1
  have hn1card : (((n.erase a3).erase a2).erase a1).card = 1 := by
    rw [Finset.card_erase_of_mem ha1n2, hn2card]
  -- Smallest negative entry a0.
  obtain ⟨a0, ha0eq⟩ := Finset.card_eq_one.1 hn1card
  have ha0n1 : a0 ∈ (((n.erase a3).erase a2).erase a1) := by
    rw [ha0eq]
    simp
  have ha0n2 : a0 ∈ (n.erase a3).erase a2 := (Finset.mem_erase.1 ha0n1).2
  have ha0n3 : a0 ∈ n.erase a3 := (Finset.mem_erase.1 ha0n2).2
  have ha0n : a0 ∈ n := (Finset.mem_erase.1 ha0n3).2
  have ha0' := Finset.mem_filter.1 ha0n
  have ha0t : a0 ∈ t := ha0'.1
  -- Bound for a3 (five smaller entries).
  have hsmall3 : ∀ d ∈ t.erase a3, q d ≤ q a3 := by
    intro d hd
    have hdt : d ∈ t := (Finset.mem_erase.1 hd).2
    by_cases hdn : d ∈ n
    · exact hmax3 d hdn
    · have hdp : d ∈ p := Finset.mem_filter.2 ⟨hdt, by
        intro hfd
        exact hdn (Finset.mem_filter.2 ⟨hdt, hfd⟩)⟩
      exact hqle_of_pos ha3n hdp
  have ha3card : (t.erase a3).card = 5 := by
    rw [Finset.card_erase_of_mem ha3t, htcard]
  have hbound3 : -f a3 ≤ 719 / 10000 := by
    rw [hf a3 ha3t]
    exact neg_menuCoeff_four_le_of_smaller_card ht hq ha3t 5 (by norm_num)
      (t.erase a3) (by intro d hd; exact hd) ha3card hsmall3
      (fun u X Y hu hY0 hX hY =>
        normalized_neg_four_five_max_le_719_10000 hu hY0
          (by norm_num at hX ⊢; exact hX) hY)
  -- Bound for a2 (four smaller entries).
  have hr2 : ((t.erase a3).erase a2) ⊆ t.erase a2 := by
    intro d hd
    have hd1 := Finset.mem_erase.1 hd
    have hd2 := Finset.mem_erase.1 hd1.2
    exact Finset.mem_erase.2 ⟨hd1.1, hd2.2⟩
  have hr2card : ((t.erase a3).erase a2).card = 4 := by
    have hmem : a2 ∈ t.erase a3 := Finset.mem_erase.2 ⟨ha2neo3, ha2t⟩
    rw [Finset.card_erase_of_mem hmem]
    have h3card : (t.erase a3).card = 5 := by
      rw [Finset.card_erase_of_mem ha3t, htcard]
    rw [h3card]
  have hr2q : ∀ d ∈ (t.erase a3).erase a2, q d ≤ q a2 := by
    intro d hd
    have hd1 := Finset.mem_erase.1 hd
    have hdt : d ∈ t := (Finset.mem_erase.1 hd1.2).2
    by_cases hdn : d ∈ n
    · have hdn3 : d ∈ n.erase a3 := by
        apply Finset.mem_erase.2
        refine ⟨?_, hdn⟩
        intro h
        exact (Finset.mem_erase.1 hd1.2).1 h
      exact hmax2 d hdn3
    · have hdp : d ∈ p := Finset.mem_filter.2 ⟨hdt, by
        intro hfd
        exact hdn (Finset.mem_filter.2 ⟨hdt, hfd⟩)⟩
      exact hqle_of_pos ha2n hdp
  have hbound2 : -f a2 ≤ 77 / 1000 := by
    rw [hf a2 ha2t]
    exact neg_menuCoeff_four_le_of_smaller_card ht hq ha2t 4 (by norm_num)
      ((t.erase a3).erase a2) hr2 hr2card hr2q
      (fun u X Y hu hY0 hX hY =>
        normalized_neg_four_four_max_le_seventySeven_thousandth hu hY0
          (by norm_num at hX ⊢; exact hX) hY)
  -- Bound for a1 (three smaller entries).
  have hr1 : (((t.erase a3).erase a2).erase a1) ⊆ t.erase a1 := by
    intro d hd
    have hd1 := Finset.mem_erase.1 hd
    have hd2 := Finset.mem_erase.1 hd1.2
    have hd3 := Finset.mem_erase.1 hd2.2
    exact Finset.mem_erase.2 ⟨hd1.1, hd3.2⟩
  have hr1card : (((t.erase a3).erase a2).erase a1).card = 3 := by
    have hmem2 : a1 ∈ (t.erase a3).erase a2 := by
      apply Finset.mem_erase.2
      refine ⟨?_, ?_⟩
      · exact (Finset.mem_erase.1 ha1n2).1
      · exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 ha1n3).1, ha1t⟩
    rw [Finset.card_erase_of_mem hmem2]
    have h2card : ((t.erase a3).erase a2).card = 4 := by
      have hmem : a2 ∈ t.erase a3 := Finset.mem_erase.2 ⟨ha2neo3, ha2t⟩
      rw [Finset.card_erase_of_mem hmem]
      have h3card : (t.erase a3).card = 5 := by
        rw [Finset.card_erase_of_mem ha3t, htcard]
      rw [h3card]
    rw [h2card]
  have hr1q : ∀ d ∈ ((t.erase a3).erase a2).erase a1, q d ≤ q a1 := by
    intro d hd
    have hd1 := Finset.mem_erase.1 hd
    have hd2 := Finset.mem_erase.1 hd1.2
    have hd3 := Finset.mem_erase.1 hd2.2
    have hdt : d ∈ t := hd3.2
    by_cases hdn : d ∈ n
    · have hdn2 : d ∈ (n.erase a3).erase a2 := by
        apply Finset.mem_erase.2
        refine ⟨hd2.1, ?_⟩
        exact Finset.mem_erase.2 ⟨hd3.1, hdn⟩
      exact hmax1 d hdn2
    · have hdp : d ∈ p := Finset.mem_filter.2 ⟨hdt, by
        intro hfd
        exact hdn (Finset.mem_filter.2 ⟨hdt, hfd⟩)⟩
      exact hqle_of_pos ha1n hdp
  have hbound1 : -f a1 ≤ 83 / 1000 := by
    rw [hf a1 ha1t]
    exact neg_menuCoeff_four_le_of_smaller_card ht hq ha1t 3 (by norm_num)
      (((t.erase a3).erase a2).erase a1) hr1 hr1card hr1q
      (fun u X Y hu hY0 hX hY =>
        normalized_neg_four_three_max_le_eightyThree_thousandth hu hY0
          (by norm_num at hX ⊢; exact hX) hY)
  -- Bound for a0 (two smaller entries: the two nonnegative entries).
  have hr0 : p ⊆ t.erase a0 := by
    intro d hd
    have hd' := Finset.mem_filter.1 hd
    apply Finset.mem_erase.2
    refine ⟨?_, hd'.1⟩
    intro hda
    exact hd'.2 (hda ▸ ha0'.2)
  have hr0q : ∀ d ∈ p, q d ≤ q a0 := fun d hd => hqle_of_pos ha0n hd
  have hbound0 : -f a0 ≤ 9 / 100 := by
    rw [hf a0 ha0t]
    exact neg_menuCoeff_four_le_of_smaller_card ht hq ha0t 2 (by norm_num)
      p hr0 hp2' hr0q
      (fun u X Y hu hY0 hX hY =>
        normalized_neg_four_two_max_le_nine_hundredth hu hY0
          (by norm_num at hX ⊢; exact hX) hY)
  -- Split the negative sum along a3, a2, a1, a0.
  have hsplit3 : (∑ x ∈ n, -f x) = -f a3 + ∑ x ∈ n.erase a3, -f x :=
    (Finset.add_sum_erase n (fun x => -f x) ha3n).symm
  have hsplit2 : (∑ x ∈ n.erase a3, -f x) =
      -f a2 + ∑ x ∈ (n.erase a3).erase a2, -f x :=
    (Finset.add_sum_erase (n.erase a3) (fun x => -f x) ha2n3).symm
  have hsplit1 : (∑ x ∈ (n.erase a3).erase a2, -f x) =
      -f a1 + ∑ x ∈ ((n.erase a3).erase a2).erase a1, -f x :=
    (Finset.add_sum_erase ((n.erase a3).erase a2) (fun x => -f x) ha1n2).symm
  have hsplit0 : (∑ x ∈ ((n.erase a3).erase a2).erase a1, -f x) = -f a0 := by
    have hlast : (((n.erase a3).erase a2).erase a1) = {a0} := ha0eq
    rw [hlast]
    simp
  have htotal : (∑ x ∈ n, -f x) = -f a3 + -f a2 + -f a1 + -f a0 := by
    rw [hsplit3, hsplit2, hsplit1, hsplit0]
    ring
  rw [htotal]
  linarith [hbound0, hbound1, hbound2, hbound3]

/-! ## Assembly of the `8219 / 5000` six-action cap -/

/-- The improved six-action absolute-coefficient cap. -/
noncomputable def sixAbsCap8219_5000 : ℝ := 8219 / 5000

/-- Ordered sign-case estimate for the absolute coefficient sum on at most six
actions, with the four-negative/two-nonnegative case bounded by `3219 / 10000`. -/
lemma sum_abs_menuCoeff_four_le_sixAbsCap8219_5000 {t : Finset A}
    (ht : t.Nonempty) (hcard : t.card ≤ 6) {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 4 q a|) ≤ sixAbsCap8219_5000 := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 4 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ sixAbsCap8219_5000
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
  by_cases hn2 : n.card ≤ 2
  · have hneg_sum : (∑ b ∈ n, -f b) ≤ (n.card : ℝ) * (3 / 28) := by
      calc
        (∑ b ∈ n, -f b) ≤ ∑ _b ∈ n, (3 / 28 : ℝ) := by
          apply sum_le_sum
          intro b hb
          have hb' := Finset.mem_filter.1 hb
          dsimp [f]
          exact SafeAgents.Rough.Cap4.FiveFourMaxRatioM9.neg_menuCoeff_four_le_three_twentyEighth_any
            ht hq hb'.1
        _ = (n.card : ℝ) * (3 / 28) := by simp [nsmul_eq_mul]
    have hncardR : (n.card : ℝ) ≤ 2 := by exact_mod_cast hn2
    have hmul : (n.card : ℝ) * (3 / 28 : ℝ) ≤ 2 * (3 / 28 : ℝ) :=
      mul_le_mul_of_nonneg_right hncardR (by norm_num : (0 : ℝ) ≤ 3 / 28)
    rw [habs]
    have hcap : 1 + 2 * (2 * (3 / 28 : ℝ)) ≤ sixAbsCap8219_5000 := by
      norm_num [sixAbsCap8219_5000]
    linarith
  · have hn3 : 3 ≤ n.card := by omega
    have hp_cases : p.card = 1 ∨ 2 ≤ p.card := by omega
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
      have hfa : f a ≤ sixPositiveCap := by
        dsimp [f]
        exact menuCoeff_four_le_sixPositiveCap ht hcard hq hat
      have hcap : 2 * sixPositiveCap - 1 ≤ sixAbsCap8219_5000 := by
        norm_num [sixPositiveCap, sixAbsCap8219_5000]
      linarith
    · have hn_le : n.card ≤ 4 := by omega
      by_cases hn4 : n.card = 4
      · have hp_eq : p.card = 2 := by omega
        have hneg_sum : (∑ b ∈ n, -f b) ≤ 3219 / 10000 := by
          exact sum_neg_menuCoeff_four_le_3219_10000_of_four_neg_two_pos
            ht hcard hq (f := f) (fun a _ => rfl) hn4 hp_eq
        rw [habs]
        have hcap : 1 + 2 * (3219 / 10000 : ℝ) ≤ sixAbsCap8219_5000 := by
          norm_num [sixAbsCap8219_5000]
        linarith
      · have hn3card : n.card = 3 := by omega
        obtain ⟨b, hbp, c, hcp, hbc⟩ := Finset.one_lt_card.1 hp2
        have hb_t : b ∈ t := (Finset.mem_filter.1 hbp).1
        have hc_t : c ∈ t := (Finset.mem_filter.1 hcp).1
        have hb_nonneg : 0 ≤ f b := le_of_not_gt (Finset.mem_filter.1 hbp).2
        have hc_nonneg : 0 ≤ f c := le_of_not_gt (Finset.mem_filter.1 hcp).2
        have hneg_sum : (∑ x ∈ n, -f x) ≤ (n.card : ℝ) * (9 / 100) := by
          calc
            (∑ x ∈ n, -f x) ≤ ∑ _x ∈ n, (9 / 100 : ℝ) := by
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
                SafeAgents.Rough.Cap4.FiveFourMaxRatioM9.le_of_menuCoeff_four_neg_of_nonneg
                  ht hq hx_t hb_t (by simpa only [f] using hx_neg)
                  (by simpa only [f] using hb_nonneg)
              have hcq : q c ≤ q x :=
                SafeAgents.Rough.Cap4.FiveFourMaxRatioM9.le_of_menuCoeff_four_neg_of_nonneg
                  ht hq hx_t hc_t (by simpa only [f] using hx_neg)
                  (by simpa only [f] using hc_nonneg)
              dsimp [f]
              exact SafeAgents.Rough.Cap4.FiveFourMaxRatioM9.neg_menuCoeff_four_le_nine_hundredth_of_two_smaller
                ht hq hx_t hb_t hc_t hbx hcx hbc hbq hcq
            _ = (n.card : ℝ) * (9 / 100) := by simp [nsmul_eq_mul]
        have hncardR : (n.card : ℝ) = 3 := by exact_mod_cast hn3card
        have hmul : (n.card : ℝ) * (9 / 100 : ℝ) = 27 / 100 := by
          rw [hncardR]
          norm_num
        rw [habs]
        have hcap : 1 + 2 * (27 / 100 : ℝ) ≤ sixAbsCap8219_5000 := by
          norm_num [sixAbsCap8219_5000]
        linarith

/-! ## Explicit `8219 / 5000` cap and exact symmetric bracket -/

/-- The improved cap as a canonical six-action menu bound. -/
lemma menuMeanBound_fin_six_four_sixAbsCap8219_5000 :
    MenuMeanBound (Fin 6) 6 4 sixAbsCap8219_5000 := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_sixAbsCap8219_5000 ht hcard hq

/-- The improved cap uniformly over all action types. -/
lemma universalMenuBound_six_four_sixAbsCap8219_5000 :
    UniversalMenuBound 6 4 sixAbsCap8219_5000 := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_sixAbsCap8219_5000 ht hcard hq

/-- Upper bound for the six-action exponent-four sharp constant. -/
lemma sharpMenuConstant_six_four_le_sixAbsCap8219_5000 :
    sharpMenuConstant 6 4 ≤ sixAbsCap8219_5000 :=
  sharpMenuConstant_le_of_bound (by norm_num)
    universalMenuBound_six_four_sixAbsCap8219_5000

/-- Explicit-fraction form of the canonical finite menu cap. -/
lemma menuMeanBound_fin_six_four_8219_5000 :
    MenuMeanBound (Fin 6) 6 4 (8219 / 5000) := by
  change MenuMeanBound (Fin 6) 6 4 sixAbsCap8219_5000
  exact menuMeanBound_fin_six_four_sixAbsCap8219_5000

/-- Explicit-fraction form of the universal cap. -/
lemma universalMenuBound_six_four_8219_5000 :
    UniversalMenuBound 6 4 (8219 / 5000) := by
  change UniversalMenuBound 6 4 sixAbsCap8219_5000
  exact universalMenuBound_six_four_sixAbsCap8219_5000

/-- Explicit-fraction upper bound for the sharp constant. -/
lemma sharpMenuConstant_six_four_le_8219_5000 :
    sharpMenuConstant 6 4 ≤ 8219 / 5000 := by
  change sharpMenuConstant 6 4 ≤ sixAbsCap8219_5000
  exact sharpMenuConstant_six_four_le_sixAbsCap8219_5000

/-- The new cap strictly improves the audited `33 / 20` cap. -/
lemma sixAbsCap8219_5000_lt_33_20 : sixAbsCap8219_5000 < 33 / 20 := by
  norm_num [sixAbsCap8219_5000]

/-- The sharp constant is strictly below the previous `33 / 20` cap. -/
lemma sharpMenuConstant_six_four_lt_33_20 : sharpMenuConstant 6 4 < 33 / 20 :=
  sharpMenuConstant_six_four_le_sixAbsCap8219_5000.trans_lt sixAbsCap8219_5000_lt_33_20

/-- Exact rational bracket using the high-precision symmetric witness. -/
lemma sixAbsCap8219_5000_lt_411_250 : sixAbsCap8219_5000 < 411 / 250 := by
  norm_num [sixAbsCap8219_5000]

/-- The strengthened cap is strictly below the audited `411 / 250` cap. -/
lemma sharpMenuConstant_six_four_lt_411_250 : sharpMenuConstant 6 4 < 411 / 250 :=
  sharpMenuConstant_six_four_le_sixAbsCap8219_5000.trans_lt sixAbsCap8219_5000_lt_411_250

theorem sharpMenuConstant_six_four_bracket_8219_5000 :
    sixSymFourWitnessValue ≤ sharpMenuConstant 6 4 ∧
      sharpMenuConstant 6 4 ≤ sixAbsCap8219_5000 :=
  ⟨sixSymFourWitnessValue_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_six_four_le_sixAbsCap8219_5000⟩

/-- The exact bracket has width below `1 / 10`. -/
lemma sharpMenuConstant_six_four_bracket_8219_5000_width_lt_one_tenth :
    0 < sixAbsCap8219_5000 - sixSymFourWitnessValue ∧
      sixAbsCap8219_5000 - sixSymFourWitnessValue < 1 / 10 := by
  constructor <;> norm_num [sixAbsCap8219_5000, sixSymFourWitnessValue]

end SafeAgents.Rough.Cap4.SixFourCap8219_5000M7

import Trial.Rules.RoughCapFiveFiveRefined

/-!
# Sharper five-action exponent-five cap: `1507 / 1000`

We lower the five-action exponent-five absolute-coefficient cap from `151 / 100`
to `1507 / 1000` by sharpening all three ordered negative scalar bounds:

* one smaller entry: `91 / 1000` becomes `227 / 2500 = 0.0908`;
* two smaller entries: `17 / 200` becomes `421 / 5000 = 0.0842`;
* three smaller entries: `79 / 1000` becomes `157 / 2000 = 0.0785`.

Their sum drops from `255 / 1000` to `507 / 2000`, giving
`1 + 2 * (507 / 2000) = 1507 / 1000` for the two-positive/three-negative case.
The one-positive case still uses the positive coefficient bound `5 / 4`, which
gives `2 * (5 / 4) - 1 = 3 / 2 ≤ 1507 / 1000`, and the at-most-two-negative
case keeps the uniform `1 / 10` bound.  Every polynomial certificate below is an
exact rational square-plus-linear identity.
-/

namespace SafeAgents.Rough.Cap4.FiveFiveShrink.M3

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FiveFiveRefined.M1

set_option maxHeartbeats 1000000 in
lemma shrink_negative_boundary_poly_nonneg_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (227 / 2500 : ℝ) * u ^ 9 - (9319 / 2500 : ℝ) * u ^ 5 + (12727 / 2500 : ℝ) * u ^ 4 - (4773 / 1250 : ℝ) * u + (7727 / 1250 : ℝ) := by
  have hcert :
      (227 / 2500 : ℝ) * u ^ 9 - (9319 / 2500 : ℝ) * u ^ 5 + (12727 / 2500 : ℝ) * u ^ 4 - (4773 / 1250 : ℝ) * u + (7727 / 1250 : ℝ) =
        ((227 / 2500 : ℝ) * u ^ 7 + (3921879 / 12500000 : ℝ) * u ^ 6 + (203274910449 / 250000000000 : ℝ) * u ^ 5 + (1170660209275791 / 625000000000000 : ℝ) * u ^ 4 + (1587496435657841107 / 5000000000000000000 : ℝ) * u ^ 3 + (74614075756581562416917 / 125000000000000000000000 : ℝ) * u ^ 2 + (2787132955635072525713175021 / 2500000000000000000000000000 : ℝ) * u + (6470346937990216146678074976831 / 3125000000000000000000000000000 : ℝ)) *
          (u - (17277 / 10000 : ℝ)) ^ 2 +
        (((2066448483251433400413912372382683 / 250000000000000000000000000000000000 : ℝ)) * u +
          (385544208630626645903759549149376201 / 312500000000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma shrink_negative_deriv_poly_nonneg_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (227 / 1250 : ℝ) * u ^ 5 - (9319 / 2500 : ℝ) * u + (12727 / 2500 : ℝ) := by
  have hcert :
      (227 / 1250 : ℝ) * u ^ 5 - (9319 / 2500 : ℝ) * u + (12727 / 2500 : ℝ) =
        ((227 / 1250 : ℝ) * u ^ 3 + (12939 / 25000 : ℝ) * u ^ 2 + (2212569 / 2000000 : ℝ) * u + (42038811 / 20000000 : ℝ)) *
          (u - (57 / 40 : ℝ)) ^ 2 +
        (((10548227 / 640000000 : ℝ)) * u +
          (26321503061 / 32000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma shrink_negative_cleared_poly_nonneg_k1 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 1 ≤ X) :
    0 ≤ (227 / 2500 : ℝ) * u * X ^ 2 +
      (((227 / 2500 : ℝ) - 4) * u + ((227 / 2500 : ℝ) + 5)) * X +
      ((227 / 2500 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := shrink_negative_boundary_poly_nonneg_k1 hu
  have hD := shrink_negative_deriv_poly_nonneg_k1 hu
  have hprod : 0 ≤ ((227 / 1250 : ℝ) * u ^ 5 - (9319 / 2500 : ℝ) * u + (12727 / 2500 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (227 / 2500 : ℝ) * u * v ^ 2 := by positivity
  have hid : (227 / 2500 : ℝ) * u * X ^ 2 +
      (((227 / 2500 : ℝ) - 4) * u + ((227 / 2500 : ℝ) + 5)) * X +
      ((227 / 2500 : ℝ) + 1) =
      ((227 / 2500 : ℝ) * u ^ 9 - (9319 / 2500 : ℝ) * u ^ 5 + (12727 / 2500 : ℝ) * u ^ 4 - (4773 / 1250 : ℝ) * u + (7727 / 1250 : ℝ)) +
        ((227 / 1250 : ℝ) * u ^ 5 - (9319 / 2500 : ℝ) * u + (12727 / 2500 : ℝ)) * v +
        (227 / 2500 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma shrink_normalized_neg_five_k1_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 1 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (227 / 2500 : ℝ) := by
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
  have hpoly := shrink_negative_cleared_poly_nonneg_k1 hu hX
  have hdiff : (227 / 2500 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (227 / 2500 : ℝ) * u * X ^ 2 +
        (((227 / 2500 : ℝ) - 4) * u + ((227 / 2500 : ℝ) + 5)) * X +
        ((227 / 2500 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (227 / 2500 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith

set_option maxHeartbeats 1000000 in
lemma shrink_negative_boundary_poly_nonneg_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (421 / 5000 : ℝ) * u ^ 9 - (3579 / 1000 : ℝ) * u ^ 5 + (25421 / 5000 : ℝ) * u ^ 4 - (18737 / 2500 : ℝ) * u + (56263 / 5000 : ℝ) := by
  have hcert :
      (421 / 5000 : ℝ) * u ^ 9 - (3579 / 1000 : ℝ) * u ^ 5 + (25421 / 5000 : ℝ) * u ^ 4 - (18737 / 2500 : ℝ) * u + (56263 / 5000 : ℝ) =
        ((421 / 5000 : ℝ) * u ^ 7 + (735487 / 2500000 : ℝ) * u ^ 6 + (3854687367 / 5000000000 : ℝ) * u ^ 5 + (2244712943383 / 1250000000000 : ℝ) * u ^ 4 + (342513512090101 / 1000000000000000 : ℝ) * u ^ 3 + (2000587316864219341 / 2500000000000000000 : ℝ) * u ^ 2 + (8753332562644179440363 / 5000000000000000000000 : ℝ) * u + (2296565372645983068902023 / 625000000000000000000000 : ℝ)) *
          (u - (1747 / 1000 : ℝ)) ^ 2 +
        (((4345535017419292346507629 / 5000000000000000000000000000 : ℝ)) * u +
          (23736813596105859863405685793 / 625000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma shrink_negative_deriv_poly_nonneg_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (421 / 2500 : ℝ) * u ^ 5 - (3579 / 1000 : ℝ) * u + (25421 / 5000 : ℝ) := by
  have hcert :
      (421 / 2500 : ℝ) * u ^ 5 - (3579 / 1000 : ℝ) * u + (25421 / 5000 : ℝ) =
        ((421 / 2500 : ℝ) * u ^ 3 + (604977 / 1250000 : ℝ) * u ^ 2 + (2608055847 / 2500000000 : ℝ) * u + (1249258750713 / 625000000000 : ℝ)) *
          (u - (1437 / 1000 : ℝ)) ^ 2 +
        (((5684824774581 / 500000000000000 : ℝ)) * u +
          (597944406798927103 / 625000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma shrink_negative_cleared_poly_nonneg_k2 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 2 ≤ X) :
    0 ≤ (421 / 5000 : ℝ) * u * X ^ 2 +
      (((421 / 5000 : ℝ) - 4) * u + ((421 / 5000 : ℝ) + 5)) * X +
      ((421 / 5000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 2)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := shrink_negative_boundary_poly_nonneg_k2 hu
  have hD := shrink_negative_deriv_poly_nonneg_k2 hu
  have hprod : 0 ≤ ((421 / 2500 : ℝ) * u ^ 5 - (3579 / 1000 : ℝ) * u + (25421 / 5000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (421 / 5000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (421 / 5000 : ℝ) * u * X ^ 2 +
      (((421 / 5000 : ℝ) - 4) * u + ((421 / 5000 : ℝ) + 5)) * X +
      ((421 / 5000 : ℝ) + 1) =
      ((421 / 5000 : ℝ) * u ^ 9 - (3579 / 1000 : ℝ) * u ^ 5 + (25421 / 5000 : ℝ) * u ^ 4 - (18737 / 2500 : ℝ) * u + (56263 / 5000 : ℝ)) +
        ((421 / 2500 : ℝ) * u ^ 5 - (3579 / 1000 : ℝ) * u + (25421 / 5000 : ℝ)) * v +
        (421 / 5000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma shrink_normalized_neg_five_k2_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 2 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (421 / 5000 : ℝ) := by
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
  have hpoly := shrink_negative_cleared_poly_nonneg_k2 hu hX
  have hdiff : (421 / 5000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (421 / 5000 : ℝ) * u * X ^ 2 +
        (((421 / 5000 : ℝ) - 4) * u + ((421 / 5000 : ℝ) + 5)) * X +
        ((421 / 5000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (421 / 5000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith

set_option maxHeartbeats 1000000 in
lemma shrink_negative_boundary_poly_nonneg_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (157 / 2000 : ℝ) * u ^ 9 - (6901 / 2000 : ℝ) * u ^ 5 + (10157 / 2000 : ℝ) * u ^ 4 - (5529 / 500 : ℝ) * u + (8157 / 500 : ℝ) := by
  have hcert :
      (157 / 2000 : ℝ) * u ^ 9 - (6901 / 2000 : ℝ) * u ^ 5 + (10157 / 2000 : ℝ) * u ^ 4 - (5529 / 500 : ℝ) * u + (8157 / 500 : ℝ) =
        ((157 / 2000 : ℝ) * u ^ 7 + (2774661 / 10000000 : ℝ) * u ^ 6 + (147109751559 / 200000000000 : ℝ) * u ^ 5 + (866623546434069 / 500000000000000 : ℝ) * u ^ 4 + (1513837936129301437 / 4000000000000000000 : ℝ) * u ^ 3 + (100266681535639432888303 / 100000000000000000000000 : ℝ) * u ^ 2 + (4723929929625163294014950811 / 2000000000000000000000000000 : ℝ) * u + (13042306696941489413589460811829 / 2500000000000000000000000000000 : ℝ)) *
          (u - (17673 / 10000 : ℝ)) ^ 2 +
        (((898660910300704452298868347085253 / 200000000000000000000000000000000000 : ℝ)) * u +
          (4932063814555386852284122189106924859 / 250000000000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma shrink_negative_deriv_poly_nonneg_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (157 / 1000 : ℝ) * u ^ 5 - (6901 / 2000 : ℝ) * u + (10157 / 2000 : ℝ) := by
  have hcert :
      (157 / 1000 : ℝ) * u ^ 5 - (6901 / 2000 : ℝ) * u + (10157 / 2000 : ℝ) =
        ((157 / 1000 : ℝ) * u ^ 3 + (227493 / 500000 : ℝ) * u ^ 2 + (988912071 / 1000000000 : ℝ) * u + (477644530293 / 250000000000 : ℝ)) *
          (u - (1449 / 1000 : ℝ)) ^ 2 +
        (((2006924394557 / 200000000000000 : ℝ)) * u +
          (266762066552286907 / 250000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma shrink_negative_cleared_poly_nonneg_k3 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 3 ≤ X) :
    0 ≤ (157 / 2000 : ℝ) * u * X ^ 2 +
      (((157 / 2000 : ℝ) - 4) * u + ((157 / 2000 : ℝ) + 5)) * X +
      ((157 / 2000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 3)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := shrink_negative_boundary_poly_nonneg_k3 hu
  have hD := shrink_negative_deriv_poly_nonneg_k3 hu
  have hprod : 0 ≤ ((157 / 1000 : ℝ) * u ^ 5 - (6901 / 2000 : ℝ) * u + (10157 / 2000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (157 / 2000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (157 / 2000 : ℝ) * u * X ^ 2 +
      (((157 / 2000 : ℝ) - 4) * u + ((157 / 2000 : ℝ) + 5)) * X +
      ((157 / 2000 : ℝ) + 1) =
      ((157 / 2000 : ℝ) * u ^ 9 - (6901 / 2000 : ℝ) * u ^ 5 + (10157 / 2000 : ℝ) * u ^ 4 - (5529 / 500 : ℝ) * u + (8157 / 500 : ℝ)) +
        ((157 / 1000 : ℝ) * u ^ 5 - (6901 / 2000 : ℝ) * u + (10157 / 2000 : ℝ)) * v +
        (157 / 2000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma shrink_normalized_neg_five_k3_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 3 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (157 / 2000 : ℝ) := by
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
  have hpoly := shrink_negative_cleared_poly_nonneg_k3 hu hX
  have hdiff : (157 / 2000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (157 / 2000 : ℝ) * u * X ^ 2 +
        (((157 / 2000 : ℝ) - 4) * u + ((157 / 2000 : ℝ) + 5)) * X +
        ((157 / 2000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (157 / 2000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith

variable {A : Type} [DecidableEq A]

/-- Ordered sum of three negative exponent-five coefficients with two
positive entries: `91/1000 + 17/200 + 79/1000 = 255/1000`. -/
lemma sum_neg_menuCoeff_five_le_507_2000_of_ordered_three {t : Finset A}
    (ht : t.Nonempty) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 5 q a) {n p : Finset A}
    (hn_card : n.card = 3) (hn_mem : ∀ a ∈ n, a ∈ t ∧ f a < 0)
    (hp_mem : ∀ a ∈ p, a ∈ t ∧ 0 ≤ f a) {x y z b c : A}
    (hx : x ∈ n) (hy : y ∈ n) (hz : z ∈ n) (hb : b ∈ p) (hc : c ∈ p)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hbc : b ≠ c)
    (hxyq : q x ≤ q y) (hyzq : q y ≤ q z) :
    (∑ a ∈ n, -f a) ≤ (507 / 2000 : ℝ) := by
  classical
  have hx' := hn_mem x hx
  have hy' := hn_mem y hy
  have hz' := hn_mem z hz
  have hb' := hp_mem b hb
  have hc' := hp_mem c hc
  have hx_t : x ∈ t := hx'.1
  have hy_t : y ∈ t := hy'.1
  have hz_t : z ∈ t := hz'.1
  have hb_t : b ∈ t := hb'.1
  have hc_t : c ∈ t := hc'.1
  have hx_neg : f x < 0 := hx'.2
  have hy_neg : f y < 0 := hy'.2
  have hz_neg : f z < 0 := hz'.2
  have hb0 : 0 ≤ f b := hb'.2
  have hc0 : 0 ≤ f c := hc'.2
  have hne_of_neg_nonneg {u v : A} (hu : f u < 0) (hv : 0 ≤ f v) : v ≠ u := by
    intro h
    subst v
    exact (not_lt_of_ge hv) hu
  have hbx : b ≠ x := hne_of_neg_nonneg hx_neg hb0
  have hcx : c ≠ x := hne_of_neg_nonneg hx_neg hc0
  have hby : b ≠ y := hne_of_neg_nonneg hy_neg hb0
  have hcy : c ≠ y := hne_of_neg_nonneg hy_neg hc0
  have hbz : b ≠ z := hne_of_neg_nonneg hz_neg hb0
  have hcz : c ≠ z := hne_of_neg_nonneg hz_neg hc0
  have hbq : ∀ u ∈ n, q b ≤ q u := by
    intro u hu
    have hu' := hn_mem u hu
    exact le_of_menuCoeff_five_neg_of_nonneg ht hq hu'.1 hb_t
      (by rw [← hf u hu'.1]; exact hu'.2)
      (by rw [← hf b hb_t]; exact hb0)
  have hcq : ∀ u ∈ n, q c ≤ q u := by
    intro u hu
    have hu' := hn_mem u hu
    exact le_of_menuCoeff_five_neg_of_nonneg ht hq hu'.1 hc_t
      (by rw [← hf u hu'.1]; exact hu'.2)
      (by rw [← hf c hc_t]; exact hc0)
  have hx_bound_menu : -menuCoeff t 5 q x ≤ 227 / 2500 := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hx_t
      (r := ({b, c} : Finset A)) (k := 1) (C := (227 / 2500 : ℝ)) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact Finset.mem_erase.2 ⟨hbx, hb_t⟩
      · exact Finset.mem_erase.2 ⟨hcx, hc_t⟩
    · rw [Finset.card_pair hbc]
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact hbq x hx
      · exact hcq x hx
    · intro u X Y hu hY0 hX hY
      exact shrink_normalized_neg_five_k1_le hu hY0 hX hY
  have hcard_bcx : ({b, c, x} : Finset A).card = 3 :=
    Finset.card_triple_eq_three_iff.2 ⟨hbc, hbx, hcx⟩
  have hy_bound_menu : -menuCoeff t 5 q y ≤ 421 / 5000 := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hy_t
      (r := ({b, c, x} : Finset A)) (k := 2) (C := (421 / 5000 : ℝ)) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · exact Finset.mem_erase.2 ⟨hby, hb_t⟩
      · exact Finset.mem_erase.2 ⟨hcy, hc_t⟩
      · exact Finset.mem_erase.2 ⟨hxy, hx_t⟩
    · rw [hcard_bcx]
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · exact hbq y hy
      · exact hcq y hy
      · exact hxyq
    · intro u X Y hu hY0 hX hY
      exact shrink_normalized_neg_five_k2_le hu hY0 hX hY
  have hcard_bcxy : ({b, c, x, y} : Finset A).card = 4 := by
    simp [hbc, hbx, hby, hcx, hcy, hxy]
  have hxzq : q x ≤ q z := hxyq.trans hyzq
  have hz_bound_menu : -menuCoeff t 5 q z ≤ 157 / 2000 := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hz_t
      (r := ({b, c, x, y} : Finset A)) (k := 3) (C := (157 / 2000 : ℝ)) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact Finset.mem_erase.2 ⟨hbz, hb_t⟩
      · exact Finset.mem_erase.2 ⟨hcz, hc_t⟩
      · exact Finset.mem_erase.2 ⟨hxz, hx_t⟩
      · exact Finset.mem_erase.2 ⟨hyz, hy_t⟩
    · rw [hcard_bcxy]
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact hbq z hz
      · exact hcq z hz
      · exact hxzq
      · exact hyzq
    · intro u X Y hu hY0 hX hY
      exact shrink_normalized_neg_five_k3_le hu hY0 hX hY
  have hx_bound : -f x ≤ 227 / 2500 := by rw [hf x hx_t]; exact hx_bound_menu
  have hy_bound : -f y ≤ 421 / 5000 := by rw [hf y hy_t]; exact hy_bound_menu
  have hz_bound : -f z ≤ 157 / 2000 := by rw [hf z hz_t]; exact hz_bound_menu
  have hsub : ({x, y, z} : Finset A) ⊆ n := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> assumption
  have hcard_xyz : ({x, y, z} : Finset A).card = 3 :=
    Finset.card_triple_eq_three_iff.2 ⟨hxy, hxz, hyz⟩
  have hn_eq : n = {x, y, z} :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hsum : (∑ a ∈ ({x, y, z} : Finset A), -f a) = -f x + -f y + -f z := by
    rw [Finset.sum_insert (by simp [hxy, hxz]),
      Finset.sum_insert (by simp [hyz]), Finset.sum_singleton]
    ring
  rw [hn_eq, hsum]
  have hconst : (227 / 2500 : ℝ) + 421 / 5000 + 157 / 2000 = 507 / 2000 := by norm_num
  linarith

/-- The five-action exponent-five absolute-coefficient cap `1507 / 1000`. -/
lemma sum_abs_menuCoeff_five_le_1507_1000 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ (1507 / 1000 : ℝ) := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ (1507 / 1000 : ℝ)
  have hf : ∀ a ∈ t, f a = menuCoeff t 5 q a := by
    intro a _
    rfl
  have hn_mem : ∀ a ∈ n, a ∈ t ∧ f a < 0 := by
    intro a ha
    exact Finset.mem_filter.1 ha
  have hp_mem : ∀ a ∈ p, a ∈ t ∧ 0 ≤ f a := by
    intro a ha
    have ha' := Finset.mem_filter.1 ha
    exact ⟨ha'.1, le_of_not_gt ha'.2⟩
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
    have hfa : f a ≤ 5 / 4 := by
      dsimp [f]
      exact menuCoeff_five_le_five_quarters ht hcard hq hat
    have hcap : 2 * (5 / 4 : ℝ) - 1 ≤ 1507 / 1000 := by norm_num
    linarith
  · have hp2 : 2 ≤ p.card := by omega
    by_cases hn2 : n.card ≤ 2
    · have hneg_sum : (∑ b ∈ n, -f b) ≤ (n.card : ℝ) * (1 / 10) := by
        calc
          (∑ b ∈ n, -f b) ≤ ∑ _b ∈ n, (1 / 10 : ℝ) := by
            apply sum_le_sum
            intro b hb
            have hb' := Finset.mem_filter.1 hb
            dsimp [f]
            exact SafeAgents.Rough.Cap4.FourFourFiveScalar.M10.neg_menuCoeff_five_le_one_tenth_any
              ht hq hb'.1
          _ = (n.card : ℝ) * (1 / 10) := by simp [nsmul_eq_mul]
      have hncardR : (n.card : ℝ) ≤ 2 := by exact_mod_cast hn2
      have hmul : (n.card : ℝ) * (1 / 10 : ℝ) ≤ 2 * (1 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_right hncardR (by norm_num)
      rw [habs]
      have hcap : 1 + 2 * (2 * (1 / 10 : ℝ)) ≤ 1507 / 1000 := by norm_num
      linarith
    · have hn3 : 3 ≤ n.card := by omega
      have hn3card : n.card = 3 := by
        have hle : n.card + p.card ≤ 5 := by omega
        omega
      have hp2card : p.card = 2 := by
        have hle : n.card + p.card ≤ 5 := by omega
        omega
      obtain ⟨x, y, z, hxy, hxz, hyz, hnxyz⟩ := Finset.card_eq_three.1 hn3card
      obtain ⟨b, c, hbc, hpbc⟩ := Finset.card_eq_two.1 hp2card
      have hx : x ∈ n := by rw [hnxyz]; simp
      have hy : y ∈ n := by rw [hnxyz]; simp
      have hz : z ∈ n := by rw [hnxyz]; simp
      have hb : b ∈ p := by rw [hpbc]; simp
      have hc : c ∈ p := by rw [hpbc]; simp
      have hordered (u v w : A) (hu : u ∈ n) (hv : v ∈ n) (hw : w ∈ n)
          (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
          (huvq : q u ≤ q v) (hvwq : q v ≤ q w) :
          (∑ a ∈ n, -f a) ≤ 507 / 2000 := by
        exact sum_neg_menuCoeff_five_le_507_2000_of_ordered_three
          ht hq hf hn3card hn_mem hp_mem hu hv hw hb hc huv huw hvw hbc huvq hvwq
      have hneg_sum : (∑ a ∈ n, -f a) ≤ 507 / 2000 := by
        rcases le_total (q x) (q y) with hxyq | hyxq
        · rcases le_total (q y) (q z) with hyzq | hzyq
          · exact hordered x y z hx hy hz hxy hxz hyz hxyq hyzq
          · rcases le_total (q x) (q z) with hxzq | hzxq
            · exact hordered x z y hx hz hy hxz hxy (Ne.symm hyz) hxzq hzyq
            · exact hordered z x y hz hx hy (Ne.symm hxz) (Ne.symm hyz) hxy hzxq hxyq
        · rcases le_total (q x) (q z) with hxzq | hzxq
          · exact hordered y x z hy hx hz (Ne.symm hxy) hyz hxz hyxq hxzq
          · rcases le_total (q y) (q z) with hyzq | hzyq
            · exact hordered y z x hy hz hx hyz (Ne.symm hxy) (Ne.symm hxz) hyzq hzxq
            · exact hordered z y x hz hy hx (Ne.symm hyz) (Ne.symm hxz) (Ne.symm hxy) hzyq hyxq
      rw [habs]
      have hcap : 1 + 2 * (507 / 2000 : ℝ) = 1507 / 1000 := by norm_num
      linarith
/-! ## Packaging the improved cap `1507 / 1000` -/

/-- The canonical finite five-action menu bound with cap `1507 / 1000`. -/
lemma menuMeanBound_fin_five_five_1507_1000 :
    MenuMeanBound (Fin 5) 5 5 (1507 / 1000 : ℝ) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_1507_1000 ht hcard hq

/-- The same cap uniformly over all action types. -/
lemma universalMenuBound_five_five_1507_1000 :
    UniversalMenuBound 5 5 (1507 / 1000 : ℝ) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_1507_1000 ht hcard hq

/-- Upper bound for the five-action exponent-five sharp constant. -/
lemma sharpMenuConstant_five_five_le_1507_1000 :
    sharpMenuConstant 5 5 ≤ (1507 / 1000 : ℝ) :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_five_five_1507_1000

/-- The new cap strictly improves the previous `151 / 100` cap. -/
lemma sharpMenuConstant_five_five_lt_151_100 :
    sharpMenuConstant 5 5 < 151 / 100 := by
  apply lt_of_le_of_lt sharpMenuConstant_five_five_le_1507_1000
  norm_num

/-- Exact rational bracket using the audited exponent-five lower witness. -/
theorem sharpMenuConstant_five_five_bracket_1507_1000 :
    (646771187982277 / 488804488366149 : ℝ) ≤ sharpMenuConstant 5 5 ∧
      sharpMenuConstant 5 5 ≤ (1507 / 1000 : ℝ) :=
  ⟨SafeAgents.Rough.Cap3.HigherExponentWitnessM7.lowerBound_five_47_26 (by norm_num),
    sharpMenuConstant_five_five_le_1507_1000⟩

/-- The exact bracket has width below `1 / 5`. -/
lemma sharpMenuConstant_five_five_bracket_1507_1000_width :
    0 < (1507 / 1000 : ℝ) - 646771187982277 / 488804488366149 ∧
      (1507 / 1000 : ℝ) - 646771187982277 / 488804488366149 < 1 / 5 := by
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.FiveFiveShrink.M3

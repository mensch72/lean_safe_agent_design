import Trial.Rules.RoughCapFiveFourM4Tight

/-!
# A sharper five-action exponent-four cap `93599 / 62500`

The first ordered negative scalar bound is sharpened from `257 / 2870` to
`44773 / 500000`; the other two ordered bounds (`1651 / 20000` and
`9587 / 125000`) are reused.  The ordered negative mass becomes
`31099 / 125000`, giving aggregate cap `93599 / 62500`, which is strictly
below `107451801 / 71750000` by `149 / 71750000`.  All sign-case splits are
unchanged.
-/

namespace SafeAgents.Rough.Cap4.FiveFourM3Tight

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FiveFourMaxRatioM9
open SafeAgents.Rough.Cap4.FiveFourThreeHalvesM7
open SafeAgents.Rough.Cap4.FiveFourSharperCap
open SafeAgents.Rough.Cap4.FiveFourTighterM2
open SafeAgents.Rough.Cap4.FiveFourTighterM9
open SafeAgents.Rough.Cap4.FiveFourM4

variable {A : Type} [DecidableEq A]

set_option maxHeartbeats 4000000

lemma two_boundary_poly_nonneg_m3 {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ 44773 * u ^ 7 - 1365681 * u ^ 4 + 2044773 * u ^ 3 - 1410454 * u + 2589546 := by
  by_cases h1 : u ≤ 3 / 2
  · have ha : 0 ≤ u - 1 := by linarith
    have hb : 0 ≤ 3 / 2 - u := by linarith
    have hid : 44773 * u ^ 7 - 1365681 * u ^ 4 + 2044773 * u ^ 3 - 1410454 * u + 2589546 =
        243578496 * (3 / 2 - u) ^ 7 +
          1677820800 * (u - 1) * (3 / 2 - u) ^ 6 +
          4915951296 * (u - 1) ^ 2 * (3 / 2 - u) ^ 5 +
          7908077504 * (u - 1) ^ 3 * (3 / 2 - u) ^ 4 +
          7505576688 * (u - 1) ^ 4 * (3 / 2 - u) ^ 3 +
          4179375348 * (u - 1) ^ 5 * (3 / 2 - u) ^ 2 +
          1257076318 * (u - 1) ^ 6 * (3 / 2 - u) +
          156953919 * (u - 1) ^ 7 := by
      ring
    rw [hid]
    positivity
  · push_neg at h1
    by_cases h2 : u ≤ 2
    · have ha : 0 ≤ u - 3 / 2 := by linarith
      have hb : 0 ≤ 2 - u := by linarith
      have hid : 44773 * u ^ 7 - 1365681 * u ^ 4 + 2044773 * u ^ 3 - 1410454 * u + 2589546 =
          156953919 * (2 - u) ^ 7 +
            940278548 * (u - 3 / 2) * (2 - u) ^ 6 +
            2278588728 * (u - 3 / 2) ^ 2 * (2 - u) ^ 5 +
            2810695032 * (u - 3 / 2) ^ 3 * (2 - u) ^ 4 +
            1800461680 * (u - 3 / 2) ^ 4 * (2 - u) ^ 3 +
            523418304 * (u - 3 / 2) ^ 5 * (2 - u) ^ 2 +
            39222144 * (u - 3 / 2) ^ 6 * (2 - u) +
            879360 * (u - 3 / 2) ^ 7 := by
        ring
      rw [hid]
      positivity
    · push_neg at h2
      by_cases h3 : u ≤ 81 / 40
      · have ha : 0 ≤ u - 2 := by linarith
        have hb : 0 ≤ 81 / 40 - u := by linarith
        have hid : 44773 * u ^ 7 - 1365681 * u ^ 4 + 2044773 * u ^ 3 - 1410454 * u + 2589546 =
            1125580800000000 * (81 / 40 - u) ^ 7 +
              5762801664000000 * (u - 2) * (81 / 40 - u) ^ 6 +
              11920579584000000 * (u - 2) ^ 2 * (81 / 40 - u) ^ 5 +
              12597653004800000 * (u - 2) ^ 3 * (81 / 40 - u) ^ 4 +
              7046236387776000 * (u - 2) ^ 4 * (81 / 40 - u) ^ 3 +
              1953764832019200 * (u - 2) ^ 5 * (81 / 40 - u) ^ 2 +
              254279008983280 * (u - 2) ^ 6 * (81 / 40 - u) +
              32456279984853 * (u - 2) ^ 7 := by
          ring
        rw [hid]
        positivity
      · push_neg at h3
        by_cases h4 : u ≤ 41 / 20
        · have ha : 0 ≤ u - 81 / 40 := by linarith
          have hb : 0 ≤ 41 / 20 - u := by linarith
          have hid : 44773 * u ^ 7 - 1365681 * u ^ 4 + 2044773 * u ^ 3 - 1410454 * u + 2589546 =
              32456279984853 * (41 / 20 - u) ^ 7 +
                200108910804662 * (u - 81 / 40) * (41 / 20 - u) ^ 6 +
                1628744242947492 * (u - 81 / 40) ^ 2 * (41 / 20 - u) ^ 5 +
                6322429789178040 * (u - 81 / 40) ^ 3 * (41 / 20 - u) ^ 4 +
                11869230537552880 * (u - 81 / 40) ^ 4 * (41 / 20 - u) ^ 3 +
                11640509693546016 * (u - 81 / 40) ^ 5 * (41 / 20 - u) ^ 2 +
                5792785246728384 * (u - 81 / 40) ^ 6 * (41 / 20 - u) +
                1160167913729664 * (u - 81 / 40) ^ 7 := by
            ring
          rw [hid]
          positivity
        · push_neg at h4
          have ht : 0 ≤ u - 41 / 20 := by linarith
          have hid : 44773 * u ^ 7 - 1365681 * u ^ 4 + 2044773 * u ^ 3 - 1410454 * u + 2589546 =
              9063811826013 / 1280000000 +
                (36381096084051 / 64000000) * (u - 41 / 20) +
                (38978887546833 / 3200000) * (u - 41 / 20) ^ 2 +
                (592702622371 / 32000) * (u - 41 / 20) ^ 3 +
                (19415509931 / 1600) * (u - 41 / 20) ^ 4 +
                (1580531673 / 400) * (u - 41 / 20) ^ 5 +
                (12849851 / 20) * (u - 41 / 20) ^ 6 +
                44773 * (u - 41 / 20) ^ 7 := by
            ring
          rw [hid]
          positivity

lemma two_deriv_poly_nonneg_m3 {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ 89546 * u ^ 4 - 1365681 * u + 2044773 := by
  have hu0 : 0 ≤ u := by linarith
  have hid : 89546 * u ^ 4 - 1365681 * u + 2044773 =
      (89546 / 625) * (5 * u - 8) ^ 2 * (25 * u ^ 2 + 80 * u + 192) +
        (12680083 / 125) * u + 177641877 / 625 := by
    ring
  rw [hid]
  positivity

lemma two_cleared_poly_nonneg_m3 {u X : ℝ} (hu : 1 ≤ u)
    (hX : u ^ 3 + 1 ≤ X) :
    0 ≤ 44773 * u * X ^ 2 + (2044773 - 1455227 * u) * X + 544773 := by
  let v : ℝ := X - (u ^ 3 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hu0 : 0 ≤ u := by linarith
  have hK := two_boundary_poly_nonneg_m3 hu
  have hD := two_deriv_poly_nonneg_m3 hu
  have hprod : 0 ≤ (89546 * u ^ 4 - 1365681 * u + 2044773) * v := mul_nonneg hD hv
  have hsq : 0 ≤ 44773 * u * v ^ 2 := by positivity
  have hid : 44773 * u * X ^ 2 + (2044773 - 1455227 * u) * X + 544773 =
      (44773 * u ^ 7 - 1365681 * u ^ 4 + 2044773 * u ^ 3 - 1410454 * u + 2589546) +
        (89546 * u ^ 4 - 1365681 * u + 2044773) * v + 44773 * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma normalized_neg_four_two_max_le_44773_500000 {u X Y : ℝ}
    (hu : 1 ≤ u) (hY0 : 0 ≤ Y) (hX : u ^ 3 + 1 ≤ X) (hY : Y ≤ u * X) :
    3 / (1 + X) - 4 / (1 + Y) ≤ 44773 / 500000 := by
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
  have hpoly := two_cleared_poly_nonneg_m3 hu hX
  nlinarith [hpoly]

/-- Order three negative entries by `q`.  Together with two nonnegative
entries `b`, `c`, the ordered negative-mass bounds are `44773/500000`,
`1651/20000`, and `9587/125000`, summing to `31099/125000`. -/
lemma sum_neg_menuCoeff_four_le_31099_125000_of_ordered_three {t : Finset A}
    (ht : t.Nonempty) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 4 q a) {n p : Finset A}
    (hn_card : n.card = 3) (hn_mem : ∀ a ∈ n, a ∈ t ∧ f a < 0)
    (hp_mem : ∀ a ∈ p, a ∈ t ∧ 0 ≤ f a) {x y z b c : A}
    (hx : x ∈ n) (hy : y ∈ n) (hz : z ∈ n) (hb : b ∈ p) (hc : c ∈ p)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hbc : b ≠ c)
    (hxyq : q x ≤ q y) (hyzq : q y ≤ q z) :
    (∑ a ∈ n, -f a) ≤ 31099 / 125000 := by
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
    apply SafeAgents.Rough.Cap4.FiveFourMaxRatioM9.le_of_menuCoeff_four_neg_of_nonneg
      ht hq hu'.1 hb_t
    · rw [← hf u hu'.1]
      exact hu'.2
    · rw [← hf b hb_t]
      exact hb0
  have hcq : ∀ u ∈ n, q c ≤ q u := by
    intro u hu
    have hu' := hn_mem u hu
    apply SafeAgents.Rough.Cap4.FiveFourMaxRatioM9.le_of_menuCoeff_four_neg_of_nonneg
      ht hq hu'.1 hc_t
    · rw [← hf u hu'.1]
      exact hu'.2
    · rw [← hf c hc_t]
      exact hc0
  have hx_bound_menu : -menuCoeff t 4 q x ≤ 44773 / 500000 := by
    refine neg_menuCoeff_four_le_of_smaller_card ht hq hx_t
      (r := ({b, c} : Finset A)) (k := 1) (C := 44773 / 500000) ?_ ?_ ?_ ?_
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
      exact normalized_neg_four_two_max_le_44773_500000 hu hY0 hX hY
  have hcard_bcx : ({b, c, x} : Finset A).card = 3 :=
    Finset.card_triple_eq_three_iff.2 ⟨hbc, hbx, hcx⟩
  have hy_bound_menu : -menuCoeff t 4 q y ≤ 1651 / 20000 := by
    refine neg_menuCoeff_four_le_of_smaller_card ht hq hy_t
      (r := ({b, c, x} : Finset A)) (k := 2) (C := 1651 / 20000) ?_ ?_ ?_ ?_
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
      exact normalized_neg_four_three_max_le_1651_20000 hu hY0 hX hY
  have hcard_bcxy : ({b, c, x, y} : Finset A).card = 4 := by
    simp [hbc, hbx, hby, hcx, hcy, hxy]
  have hxzq : q x ≤ q z := hxyq.trans hyzq
  have hz_bound_menu : -menuCoeff t 4 q z ≤ 9587 / 125000 := by
    refine neg_menuCoeff_four_le_of_smaller_card ht hq hz_t
      (r := ({b, c, x, y} : Finset A)) (k := 3) (C := 9587 / 125000) ?_ ?_ ?_ ?_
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
      exact normalized_neg_four_four_max_le_9587_125000 hu hY0 hX hY
  have hx_bound : -f x ≤ 44773 / 500000 := by rwa [hf x hx_t]
  have hy_bound : -f y ≤ 1651 / 20000 := by rwa [hf y hy_t]
  have hz_bound : -f z ≤ 9587 / 125000 := by rwa [hf z hz_t]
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
  have hconst : (44773 / 500000 : ℝ) + 1651 / 20000 + 9587 / 125000 = 31099 / 125000 := by norm_num
  linarith

/-- The five-action exponent-four absolute-coefficient cap `93599 / 62500`. -/
lemma sum_abs_menuCoeff_four_le_93599_62500 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 4 q a|) ≤ 93599 / 62500 := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 4 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ 93599 / 62500
  have hf : ∀ a ∈ t, f a = menuCoeff t 4 q a := by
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
  by_cases hn2 : n.card ≤ 2
  · have hneg_sum : (∑ b ∈ n, -f b) ≤ (n.card : ℝ) * (3 / 28) := by
      calc
        (∑ b ∈ n, -f b) ≤ ∑ _b ∈ n, (3 / 28 : ℝ) := by
          apply sum_le_sum
          intro b hb
          have hb' := hn_mem b hb
          dsimp [f]
          exact SafeAgents.Rough.Cap4.FiveFourMaxRatioM9.neg_menuCoeff_four_le_three_twentyEighth_any
            ht hq hb'.1
        _ = (n.card : ℝ) * (3 / 28) := by simp [nsmul_eq_mul]
    have hncardR : (n.card : ℝ) ≤ 2 := by exact_mod_cast hn2
    have hmul : (n.card : ℝ) * (3 / 28 : ℝ) ≤ 2 * (3 / 28 : ℝ) :=
      mul_le_mul_of_nonneg_right hncardR (by norm_num)
    rw [habs]
    have hcap : 1 + 2 * (2 * (3 / 28 : ℝ)) ≤ 93599 / 62500 := by norm_num
    linarith
  · have hn3 : 3 ≤ n.card := by omega
    have hp_cases : p.card = 1 ∨ 2 ≤ p.card := by omega
    rcases hp_cases with hp1 | hp2
    · obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.1 hp1
      have hap : a ∈ p := by rw [ha_eq]; simp
      have hat : a ∈ t := (hp_mem a hap).1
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
      have hfa : f a ≤ 311 / 250 := by
        dsimp [f]
        exact menuCoeff_four_le_311_250 ht hcard hq hat
      linarith
    · have hn3card : n.card = 3 := by omega
      have hp2card : p.card = 2 := by omega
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
          (∑ a ∈ n, -f a) ≤ 31099 / 125000 := by
        exact sum_neg_menuCoeff_four_le_31099_125000_of_ordered_three
          ht hq hf hn3card hn_mem hp_mem hu hv hw hb hc huv huw hvw hbc huvq hvwq
      have hneg_sum : (∑ a ∈ n, -f a) ≤ 31099 / 125000 := by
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
      have hcap : 1 + 2 * (31099 / 125000 : ℝ) = 93599 / 62500 := by norm_num
      linarith

/-- The canonical finite five-action menu bound with cap `93599 / 62500`. -/
lemma menuMeanBound_fin_five_four_93599_62500 :
    MenuMeanBound (Fin 5) 5 4 (93599 / 62500) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_93599_62500 ht hcard hq

/-- The `93599 / 62500` cap uniformly over all action types. -/
lemma universalMenuBound_five_four_93599_62500 :
    UniversalMenuBound 5 4 (93599 / 62500) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_93599_62500 ht hcard hq

/-- Upper bound for the five-action exponent-four sharp constant. -/
lemma sharpMenuConstant_five_four_le_93599_62500 :
    sharpMenuConstant 5 4 ≤ 93599 / 62500 :=
  sharpMenuConstant_le_of_bound (by norm_num)
    universalMenuBound_five_four_93599_62500

lemma cap_93599_62500_lt_107451801_71750000 :
    (93599 / 62500 : ℝ) < 107451801 / 71750000 := by
  norm_num

/-- The new cap improves the previous cap by exactly `149 / 71750000`. -/
lemma cap_93599_62500_improvement :
    (107451801 / 71750000 : ℝ) - 93599 / 62500 = 149 / 71750000 := by
  norm_num

/-- The five-action exponent-four sharp constant is strictly below the previous cap. -/
lemma sharpMenuConstant_five_four_lt_107451801_71750000_m3 :
    sharpMenuConstant 5 4 < 107451801 / 71750000 := by
  apply lt_of_le_of_lt sharpMenuConstant_five_four_le_93599_62500
  norm_num

/-- Exact bracket using the high-precision audited symmetric witness. -/
theorem sharpMenuConstant_five_four_bracket_93599_62500 :
    SafeAgents.Rough.Cap4.FiveFourSymmetricTight.tightWitnessValue ≤
      sharpMenuConstant 5 4 ∧
        sharpMenuConstant 5 4 ≤ (93599 / 62500 : ℝ) :=
  ⟨SafeAgents.Rough.Cap4.FiveFourSymmetricTight.tightWitnessValue_le_sharpMenuConstant
      (by norm_num),
    sharpMenuConstant_five_four_le_93599_62500⟩

/-- The exact symmetric-witness bracket still has width below `11426 / 1000000`. -/
lemma sharpMenuConstant_five_four_bracket_93599_62500_width :
    0 < (93599 / 62500 : ℝ) -
      SafeAgents.Rough.Cap4.FiveFourSymmetricTight.tightWitnessValue ∧
    (93599 / 62500 : ℝ) -
      SafeAgents.Rough.Cap4.FiveFourSymmetricTight.tightWitnessValue <
        11426 / 1000000 := by
  constructor <;>
    norm_num [SafeAgents.Rough.Cap4.FiveFourSymmetricTight.tightWitnessValue]

end SafeAgents.Rough.Cap4.FiveFourM3Tight

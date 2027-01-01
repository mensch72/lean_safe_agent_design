import Trial.Rules.RoughCapFiveFourTighter

/-!
# Sharpened five-action exponent-four cap: `3 / 2`

We improve the five-action exponent-four absolute-coefficient cap from
`77 / 50` to `3 / 2`.  In the `p = 2`, `n = 3` sign case, order the three
negative coefficients by their `q`-values: the smallest has only the two
positive entries smaller than it (giving the old `9 / 100` bound), the middle
one has a third smaller entry (`83 / 1000`), and the largest one has two
additional smaller entries (`77 / 1000`).  The three bounds sum to
`9/100 + 83/1000 + 77/1000 = 1/4`, giving cap `1 + 2 * (1/4) = 3/2`.
-/

namespace SafeAgents.Rough.Cap4.FiveFourThreeHalvesM7

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FiveFourMaxRatioM9

variable {A : Type} [DecidableEq A]

/-! ## Scalar certificates for the three- and four-smaller-entry bounds -/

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

/-- A menu-level negative bound from a finset of smaller entries.  Removing
the largest reciprocal ratio leaves at least `k` entries of `r`, so the
remaining cube sum is at least `k`. -/
lemma neg_menuCoeff_four_le_of_smaller_card {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t)
    {r : Finset A} {k : ℕ} {C : ℝ} (hr : r ⊆ t.erase a)
    (hcard : k + 1 ≤ r.card) (hsmall : ∀ b ∈ r, q b ≤ q a)
    (hscalar : ∀ {u X Y : ℝ}, 1 ≤ u → 0 ≤ Y →
      u ^ 3 + (k : ℝ) ≤ X → Y ≤ u * X →
      3 / (1 + X) - 4 / (1 + Y) ≤ C) :
    -menuCoeff t 4 q a ≤ C := by
  classical
  rw [SafeAgents.Rough.Cap3.ExponentFourSharpM8.menuCoeff_four_eq_normalized_erase
    ht hq ha]
  let s : Finset A := t.erase a
  let f : A → ℝ := fun b => q a / q b
  have hr_s : r ⊆ s := by simpa [s] using hr
  have hf : ∀ b ∈ s, 0 ≤ f b := by
    intro b hb
    exact (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  have hf1 : ∀ b ∈ r, 1 ≤ f b := by
    intro b hb
    have hb' : b ∈ t.erase a := hr hb
    have hb_t : b ∈ t := (Finset.mem_erase.1 hb').2
    dsimp [f]
    rw [le_div_iff₀ (hq b hb_t)]
    simpa using hsmall b hb
  have hr_nonempty : r.Nonempty := Finset.card_pos.1 (by omega)
  have hs : s.Nonempty := by
    obtain ⟨b, hb⟩ := hr_nonempty
    exact ⟨b, hr_s hb⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s f hs
  let u : ℝ := f m
  let X : ℝ := ∑ b ∈ s, f b ^ 3
  let Y : ℝ := ∑ b ∈ s, f b ^ 4
  have hu : 1 ≤ u := by
    obtain ⟨b, hb⟩ := hr_nonempty
    dsimp [u]
    exact (hf1 b hb).trans (hmax b (hr_s hb))
  have hY0 : 0 ≤ Y := by
    dsimp [Y]
    exact sum_nonneg fun b hb => pow_nonneg (hf b hb) 4
  have hY : Y ≤ u * X := by
    calc
      Y = ∑ b ∈ s, f b * f b ^ 3 := by
        dsimp [Y]
        apply sum_congr rfl
        intro b _
        ring
      _ ≤ ∑ b ∈ s, u * f b ^ 3 := by
        apply sum_le_sum
        intro b hb
        exact mul_le_mul_of_nonneg_right (hmax b hb) (pow_nonneg (hf b hb) 3)
      _ = u * X := by dsimp [X]; rw [Finset.mul_sum]
  have hremcard : k ≤ (r.erase m).card := by
    by_cases hm_r : m ∈ r
    · rw [Finset.card_erase_of_mem hm_r]
      omega
    · rw [Finset.erase_eq_of_notMem hm_r]
      omega
  have hR : (k : ℝ) ≤ ∑ b ∈ s.erase m, f b ^ 3 := by
    calc
      (k : ℝ) ≤ ((r.erase m).card : ℝ) := by exact_mod_cast hremcard
      _ = ∑ _b ∈ r.erase m, (1 : ℝ) := by simp
      _ ≤ ∑ b ∈ r.erase m, f b ^ 3 := by
        apply sum_le_sum
        intro b hb
        have hbr : b ∈ r := (Finset.mem_erase.1 hb).2
        have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (hf1 b hbr) 3
        norm_num at hpow
        exact hpow
      _ ≤ ∑ b ∈ s.erase m, f b ^ 3 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase m hr_s)
        intro b hb _
        exact pow_nonneg (hf b (Finset.mem_erase.1 hb).2) 3
  have hX : u ^ 3 + (k : ℝ) ≤ X := by
    have hsum : X = u ^ 3 + ∑ b ∈ s.erase m, f b ^ 3 := by
      dsimp [X, u]
      exact (Finset.add_sum_erase s (fun b => f b ^ 3) hm).symm
    rw [hsum]
    linarith
  have h : 3 / (1 + X) - 4 / (1 + Y) ≤ C := hscalar hu hY0 hX hY
  dsimp [X, Y, s, f] at h
  linarith

/-- Order three negative entries by `q`.  Together with two nonnegative
entries `b`, `c`, this gives negative-mass bounds `9/100`, `83/1000`, and
`77/1000`, whose sum is `1/4`. -/
lemma sum_neg_menuCoeff_four_le_quarter_of_ordered_three {t : Finset A}
    (ht : t.Nonempty) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 4 q a) {n p : Finset A}
    (hn_card : n.card = 3) (hn_mem : ∀ a ∈ n, a ∈ t ∧ f a < 0)
    (hp_mem : ∀ a ∈ p, a ∈ t ∧ 0 ≤ f a) {x y z b c : A}
    (hx : x ∈ n) (hy : y ∈ n) (hz : z ∈ n) (hb : b ∈ p) (hc : c ∈ p)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hbc : b ≠ c)
    (hxyq : q x ≤ q y) (hyzq : q y ≤ q z) :
    (∑ a ∈ n, -f a) ≤ 1 / 4 := by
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
  have hx_bound_menu : -menuCoeff t 4 q x ≤ 9 / 100 := by
    refine neg_menuCoeff_four_le_of_smaller_card ht hq hx_t
      (r := ({b, c} : Finset A)) (k := 1) (C := 9 / 100) ?_ ?_ ?_ ?_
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
      exact SafeAgents.Rough.Cap4.FiveFourMaxRatioM9.normalized_neg_four_two_max_le_nine_hundredth
        hu hY0 hX hY
  have hcard_bcx : ({b, c, x} : Finset A).card = 3 :=
    Finset.card_triple_eq_three_iff.2 ⟨hbc, hbx, hcx⟩
  have hy_bound_menu : -menuCoeff t 4 q y ≤ 83 / 1000 := by
    refine neg_menuCoeff_four_le_of_smaller_card ht hq hy_t
      (r := ({b, c, x} : Finset A)) (k := 2) (C := 83 / 1000) ?_ ?_ ?_ ?_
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
      exact normalized_neg_four_three_max_le_eightyThree_thousandth hu hY0 hX hY
  have hcard_bcxy : ({b, c, x, y} : Finset A).card = 4 := by
    simp [hbc, hbx, hby, hcx, hcy, hxy]
  have hxzq : q x ≤ q z := hxyq.trans hyzq
  have hz_bound_menu : -menuCoeff t 4 q z ≤ 77 / 1000 := by
    refine neg_menuCoeff_four_le_of_smaller_card ht hq hz_t
      (r := ({b, c, x, y} : Finset A)) (k := 3) (C := 77 / 1000) ?_ ?_ ?_ ?_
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
      exact normalized_neg_four_four_max_le_seventySeven_thousandth hu hY0 hX hY
  have hx_bound : -f x ≤ 9 / 100 := by rwa [hf x hx_t]
  have hy_bound : -f y ≤ 83 / 1000 := by rwa [hf y hy_t]
  have hz_bound : -f z ≤ 77 / 1000 := by rwa [hf z hz_t]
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
  have hconst : (9 / 100 : ℝ) + 83 / 1000 + 77 / 1000 = 1 / 4 := by norm_num
  linarith

/-- The five-action exponent-four absolute-coefficient cap `3 / 2`. -/
lemma sum_abs_menuCoeff_four_le_three_halves {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 4 q a|) ≤ 3 / 2 := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 4 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ 3 / 2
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
    have hcap : 1 + 2 * (2 * (3 / 28 : ℝ)) ≤ 3 / 2 := by norm_num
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
      have hfa : f a ≤ 5 / 4 := by
        dsimp [f]
        exact SafeAgents.Rough.Cap4.FiveFourMaxRatioM9.menuCoeff_four_le_five_quarters
          ht hcard hq hat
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
          (∑ a ∈ n, -f a) ≤ 1 / 4 := by
        exact sum_neg_menuCoeff_four_le_quarter_of_ordered_three
          ht hq hf hn3card hn_mem hp_mem hu hv hw hb hc huv huw hvw hbc huvq hvwq
      have hneg_sum : (∑ a ∈ n, -f a) ≤ 1 / 4 := by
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
      have hcap : 1 + 2 * (1 / 4 : ℝ) = 3 / 2 := by norm_num
      linarith

/-- The canonical finite five-action menu bound with cap `3 / 2`. -/
lemma menuMeanBound_fin_five_four_three_halves :
    MenuMeanBound (Fin 5) 5 4 (3 / 2) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_three_halves ht hcard hq

/-- The `3 / 2` cap uniformly over all action types. -/
lemma universalMenuBound_five_four_three_halves :
    UniversalMenuBound 5 4 (3 / 2) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_three_halves ht hcard hq

/-- Upper bound for the five-action exponent-four sharp constant. -/
lemma sharpMenuConstant_five_four_le_three_halves :
    sharpMenuConstant 5 4 ≤ 3 / 2 :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_five_four_three_halves

/-- The new cap strictly improves the previous `77 / 50` cap. -/
lemma sharpMenuConstant_five_four_lt_seventySeven_fiftieths :
    sharpMenuConstant 5 4 < 77 / 50 := by
  apply lt_of_le_of_lt sharpMenuConstant_five_four_le_three_halves
  norm_num

/-- Exact rational bracket using the audited symmetric witness. -/
theorem sharpMenuConstant_five_four_bracket_three_halves :
    SafeAgents.Rough.Cap4.FiveFourSymmetricMax.fiveSymFourWitnessValue ≤
      sharpMenuConstant 5 4 ∧ sharpMenuConstant 5 4 ≤ (3 / 2 : ℝ) :=
  ⟨SafeAgents.Rough.Cap4.FiveFourSymmetricMax.fiveSymFourWitnessValue_le_sharpMenuConstant
      (by norm_num), sharpMenuConstant_five_four_le_three_halves⟩

/-- The exact symmetric-witness bracket has width below `1 / 50`. -/
lemma sharpMenuConstant_five_four_bracket_three_halves_width :
    0 < (3 / 2 : ℝ) -
      SafeAgents.Rough.Cap4.FiveFourSymmetricMax.fiveSymFourWitnessValue ∧
    (3 / 2 : ℝ) - SafeAgents.Rough.Cap4.FiveFourSymmetricMax.fiveSymFourWitnessValue < 1 / 50 := by
  constructor <;>
    norm_num [SafeAgents.Rough.Cap4.FiveFourSymmetricMax.fiveSymFourWitnessValue]

end SafeAgents.Rough.Cap4.FiveFourThreeHalvesM7

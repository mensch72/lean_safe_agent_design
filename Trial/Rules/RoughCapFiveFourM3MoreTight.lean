import Trial.Rules.RoughCapFiveFourM4TightenM3
import Trial.Rules.RoughCapFiveFourSymmetricTight

/-!
# A further sharpened five-action exponent-four cap `7487907 / 5000000`

The first ordered negative scalar bound is sharpened from `44773 / 500000` to
`895447 / 10000000`; the other two ordered bounds (`1651 / 20000` and
`9587 / 125000`) are reused.  The ordered negative mass becomes
`2487907 / 10000000`, giving aggregate cap `7487907 / 5000000`, which is
strictly below `93599 / 62500` by `13 / 5000000`.  All sign-case splits are
unchanged.
-/

namespace SafeAgents.Rough.Cap4.FiveFourM3MoreTight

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

lemma two_boundary_poly_nonneg_m3_more {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ 895447 * u ^ 7 - 27313659 * u ^ 4 + 40895447 * u ^ 3 - 28209106 * u + 51790894 := by
  by_cases h1 : u ≤ 3 / 2
  · have ha : 0 ≤ u - 1 := by linarith
    have hb : 0 ≤ 3 / 2 - u := by linarith
    have hid : 895447 * u ^ 7 - 27313659 * u ^ 4 + 40895447 * u ^ 3 - 28209106 * u + 51790894 =
        4871554944 * (3 / 2 - u) ^ 7 +
          33556291200 * (u - 1) * (3 / 2 - u) ^ 6 +
          98318574144 * (u - 1) ^ 2 * (3 / 2 - u) ^ 5 +
          158160629056 * (u - 1) ^ 3 * (3 / 2 - u) ^ 4 +
          150110391632 * (u - 1) ^ 4 * (3 / 2 - u) ^ 3 +
          83586645372 * (u - 1) ^ 5 * (3 / 2 - u) ^ 2 +
          25141160202 * (u - 1) ^ 6 * (3 / 2 - u) +
          3139010741 * (u - 1) ^ 7 := by
      ring
    rw [hid]
    positivity
  · push_neg at h1
    by_cases h2 : u ≤ 2
    · have ha : 0 ≤ u - 3 / 2 := by linarith
      have hb : 0 ≤ 2 - u := by linarith
      have hid : 895447 * u ^ 7 - 27313659 * u ^ 4 + 40895447 * u ^ 3 - 28209106 * u + 51790894 =
          3139010741 * (2 - u) ^ 7 +
            18804990172 * (u - 3 / 2) * (2 - u) ^ 6 +
            45569625192 * (u - 3 / 2) ^ 2 * (2 - u) ^ 5 +
            56209457448 * (u - 3 / 2) ^ 3 * (2 - u) ^ 4 +
            36003693520 * (u - 3 / 2) ^ 4 * (2 - u) ^ 3 +
            10464200256 * (u - 3 / 2) ^ 5 * (2 - u) ^ 2 +
            782694016 * (u - 3 / 2) ^ 6 * (2 - u) +
            17271040 * (u - 3 / 2) ^ 7 := by
        ring
      rw [hid]
      positivity
    · push_neg at h2
      by_cases h3 : u ≤ 81 / 40
      · have ha : 0 ≤ u - 2 := by linarith
        have hb : 0 ≤ 81 / 40 - u := by linarith
        have hid : 895447 * u ^ 7 - 27313659 * u ^ 4 + 40895447 * u ^ 3 - 28209106 * u + 51790894 =
            22106931200000000 * (81 / 40 - u) ^ 7 +
              112393527296000000 * (u - 2) * (81 / 40 - u) ^ 6 +
              229733938176000000 * (u - 2) ^ 2 * (81 / 40 - u) ^ 5 +
              237338394867200000 * (u - 2) ^ 3 * (81 / 40 - u) ^ 4 +
              126156449964864000 * (u - 2) ^ 4 * (81 / 40 - u) ^ 3 +
              30121128559468800 * (u - 2) ^ 5 * (81 / 40 - u) ^ 2 +
              2069441690595920 * (u - 2) ^ 6 * (81 / 40 - u) +
              213710309686567 * (u - 2) ^ 7 := by
          ring
        rw [hid]
        positivity
      · push_neg at h3
        by_cases h4 : u ≤ 41 / 20
        · have ha : 0 ≤ u - 81 / 40 := by linarith
          have hb : 0 ≤ 41 / 20 - u := by linarith
          have hid : 895447 * u ^ 7 - 27313659 * u ^ 4 + 40895447 * u ^ 3 - 28209106 * u + 51790894 =
              213710309686567 * (41 / 20 - u) ^ 7 +
                922502645016018 * (u - 81 / 40) * (41 / 20 - u) ^ 6 +
                23239494285989388 * (u - 81 / 40) ^ 2 * (41 / 20 - u) ^ 5 +
                110727220906307560 * (u - 81 / 40) ^ 3 * (41 / 20 - u) ^ 4 +
                221499040456170320 * (u - 81 / 40) ^ 4 * (41 / 20 - u) ^ 3 +
                223179238994320224 * (u - 81 / 40) ^ 5 * (41 / 20 - u) ^ 2 +
                112611813025421376 * (u - 81 / 40) ^ 6 * (41 / 20 - u) +
                22735095532519296 * (u - 81 / 40) ^ 7 := by
            ring
          rw [hid]
          positivity
        · push_neg at h4
          have ht : 0 ≤ u - 41 / 20 := by linarith
          have hid : 895447 * u ^ 7 - 27313659 * u ^ 4 + 40895447 * u ^ 3 - 28209106 * u + 51790894 =
              177617933847807 / 1280000000 +
                (727091495347089 / 64000000) * (u - 41 / 20) +
                (779542719521787 / 3200000) * (u - 41 / 20) ^ 2 +
                (11853784653569 / 32000) * (u - 41 / 20) ^ 3 +
                (388303864409 / 1600) * (u - 41 / 20) ^ 4 +
                (31610174547 / 400) * (u - 41 / 20) ^ 5 +
                (256993289 / 20) * (u - 41 / 20) ^ 6 +
                895447 * (u - 41 / 20) ^ 7 := by
            ring
          rw [hid]
          positivity

lemma two_deriv_poly_nonneg_m3_more {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ 1790894 * u ^ 4 - 27313659 * u + 40895447 := by
  have hu0 : 0 ≤ u := by linarith
  have hid : 1790894 * u ^ 4 - 27313659 * u + 40895447 =
      (1790894 * u ^ 2 + (28654304 / 5) * u + (343851648 / 25)) * (u - 8 / 5) ^ 2 +
        (253543537 / 125) * u + 3553148903 / 625 := by
    ring
  rw [hid]
  positivity

lemma two_cleared_poly_nonneg_m3_more {u X : ℝ} (hu : 1 ≤ u)
    (hX : u ^ 3 + 1 ≤ X) :
    0 ≤ 895447 * u * X ^ 2 + (40895447 - 29104553 * u) * X + 10895447 := by
  let v : ℝ := X - (u ^ 3 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hu0 : 0 ≤ u := by linarith
  have hK := two_boundary_poly_nonneg_m3_more hu
  have hD := two_deriv_poly_nonneg_m3_more hu
  have hprod : 0 ≤ (1790894 * u ^ 4 - 27313659 * u + 40895447) * v := mul_nonneg hD hv
  have hsq : 0 ≤ 895447 * u * v ^ 2 := by positivity
  have hid : 895447 * u * X ^ 2 + (40895447 - 29104553 * u) * X + 10895447 =
      (895447 * u ^ 7 - 27313659 * u ^ 4 + 40895447 * u ^ 3 - 28209106 * u + 51790894) +
        (1790894 * u ^ 4 - 27313659 * u + 40895447) * v + 895447 * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma normalized_neg_four_two_max_le_895447_10000000 {u X Y : ℝ}
    (hu : 1 ≤ u) (hY0 : 0 ≤ Y) (hX : u ^ 3 + 1 ≤ X) (hY : Y ≤ u * X) :
    3 / (1 + X) - 4 / (1 + Y) ≤ 895447 / 10000000 := by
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
  have hpoly := two_cleared_poly_nonneg_m3_more hu hX
  nlinarith [hpoly]

/-- Order three negative entries by `q`.  Together with two nonnegative
entries `b`, `c`, the ordered negative-mass bounds are `895447/10000000`,
`1651/20000`, and `9587/125000`, summing to `2487907/10000000`. -/
lemma sum_neg_menuCoeff_four_le_2487907_10000000_of_ordered_three {t : Finset A}
    (ht : t.Nonempty) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 4 q a) {n p : Finset A}
    (hn_card : n.card = 3) (hn_mem : ∀ a ∈ n, a ∈ t ∧ f a < 0)
    (hp_mem : ∀ a ∈ p, a ∈ t ∧ 0 ≤ f a) {x y z b c : A}
    (hx : x ∈ n) (hy : y ∈ n) (hz : z ∈ n) (hb : b ∈ p) (hc : c ∈ p)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hbc : b ≠ c)
    (hxyq : q x ≤ q y) (hyzq : q y ≤ q z) :
    (∑ a ∈ n, -f a) ≤ 2487907 / 10000000 := by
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
  have hx_bound_menu : -menuCoeff t 4 q x ≤ 895447 / 10000000 := by
    refine neg_menuCoeff_four_le_of_smaller_card ht hq hx_t
      (r := ({b, c} : Finset A)) (k := 1) (C := 895447 / 10000000) ?_ ?_ ?_ ?_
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
      exact normalized_neg_four_two_max_le_895447_10000000 hu hY0 hX hY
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
  have hx_bound : -f x ≤ 895447 / 10000000 := by rwa [hf x hx_t]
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
  have hconst : (895447 / 10000000 : ℝ) + 1651 / 20000 + 9587 / 125000 = 2487907 / 10000000 := by
    norm_num
  linarith

/-- The five-action exponent-four absolute-coefficient cap `7487907 / 5000000`. -/
lemma sum_abs_menuCoeff_four_le_7487907_5000000 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 4 q a|) ≤ 7487907 / 5000000 := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 4 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ 7487907 / 5000000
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
    have hcap : 1 + 2 * (2 * (3 / 28 : ℝ)) ≤ 7487907 / 5000000 := by norm_num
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
          (∑ a ∈ n, -f a) ≤ 2487907 / 10000000 := by
        exact sum_neg_menuCoeff_four_le_2487907_10000000_of_ordered_three
          ht hq hf hn3card hn_mem hp_mem hu hv hw hb hc huv huw hvw hbc huvq hvwq
      have hneg_sum : (∑ a ∈ n, -f a) ≤ 2487907 / 10000000 := by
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
      have hcap : 1 + 2 * (2487907 / 10000000 : ℝ) = 7487907 / 5000000 := by norm_num
      linarith

/-- The finite five-action menu bound with cap `7487907 / 5000000`. -/
lemma menuMeanBound_fin_five_four_7487907_5000000 :
    MenuMeanBound (Fin 5) 5 4 (7487907 / 5000000) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_7487907_5000000 ht hcard hq

/-- The `7487907 / 5000000` cap uniformly over all action types. -/
lemma universalMenuBound_five_four_7487907_5000000 :
    UniversalMenuBound 5 4 (7487907 / 5000000) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_7487907_5000000 ht hcard hq

/-- Upper bound for the five-action exponent-four sharp constant. -/
lemma sharpMenuConstant_five_four_le_7487907_5000000 :
    sharpMenuConstant 5 4 ≤ 7487907 / 5000000 :=
  sharpMenuConstant_le_of_bound (by norm_num)
    universalMenuBound_five_four_7487907_5000000

/-- The new cap improves the previous cap by exactly `13 / 5000000`. -/
lemma cap_7487907_5000000_improvement :
    (93599 / 62500 : ℝ) - 7487907 / 5000000 = 13 / 5000000 := by
  norm_num

/-- The five-action exponent-four sharp constant is strictly below the previous cap. -/
lemma sharpMenuConstant_five_four_lt_93599_62500_m3_more :
    sharpMenuConstant 5 4 < 93599 / 62500 := by
  apply lt_of_le_of_lt sharpMenuConstant_five_four_le_7487907_5000000
  norm_num

/-- Exact bracket using the audited symmetric witness. -/
theorem sharpMenuConstant_five_four_bracket_7487907_5000000 :
    SafeAgents.Rough.Cap4.FiveFourSymmetricTight.tightWitnessValue ≤
      sharpMenuConstant 5 4 ∧
        sharpMenuConstant 5 4 ≤ (7487907 / 5000000 : ℝ) :=
  ⟨SafeAgents.Rough.Cap4.FiveFourSymmetricTight.tightWitnessValue_le_sharpMenuConstant
      (by norm_num),
    sharpMenuConstant_five_four_le_7487907_5000000⟩

end SafeAgents.Rough.Cap4.FiveFourM3MoreTight

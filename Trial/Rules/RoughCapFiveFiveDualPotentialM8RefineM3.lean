import Trial.Rules.RoughCapFiveFiveScalarDualTightenM2Next
/-!
# A further variational tightening of the five-action exponent-five cap

The middle ordered negative scalar envelope is lowered by `5/10^15`
to `16809205624887/200000000000000`.  Its boundary maximum is re-certified at
`u = 4980818/2848607`; the derivative certificate uses `u = 29/20`.
All coefficients in both new square-plus-linear identities are positive.
The other two ordered envelopes are reused unchanged.  The resulting explicit
cap is `753182341304842/500000000000000`, strictly below the preceding cap
`753182341304847/500000000000000` by `5/500000000000000`.
-/

namespace SafeAgents.Rough.Cap4.FiveFiveDualPotentialM8RefineM3

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FiveFiveRefined.M1
open SafeAgents.Rough.Cap4.FiveFiveScalarDualTightenM2Next

variable {A : Type} [DecidableEq A]

set_option maxHeartbeats 4000000 in
lemma variational_boundary_poly_nonneg_middle {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (16809205624887/200000000000000 : ℝ) * u ^ 9 + (-143190794375113/40000000000000 : ℝ) * u ^ 5 + (1016809205624887/200000000000000 : ℝ) * u ^ 4 + (-749572383125339/100000000000000 : ℝ) * u + (2250427616874661/200000000000000 : ℝ) := by
  have hcert :
      (16809205624887/200000000000000 : ℝ) * u ^ 9 + (-143190794375113/40000000000000 : ℝ) * u ^ 5 + (1016809205624887/200000000000000 : ℝ) * u ^ 4 + (-749572383125339/100000000000000 : ℝ) * u + (2250427616874661/200000000000000 : ℝ) =
        ((16809205624887/200000000000000 : ℝ) * u ^ 7 + (41861796971069208783/142430350000000000000 : ℝ) * u ^ 6 + (312758987798770491528186741/405728092022450000000000000 : ℝ) * u ^ 5 + (259632599348316073678740004489023/144469985378974403393750000000000 : ℝ) * u ^ 4 + (916904443285676257674946654374283170599/2633844554498842485300864040000000000000 : ℝ) * u ^ 3 + (6055298162704502168097743307476106649483161873/7502788034857284195525438410392280000000000000 : ℝ) * u ^ 2 + (4696701040289184933176664257937478140484924630412369/2671561814451337970045391566739040194245000000000000 : ℝ) * u + (11203572724888022890015967151160359089603683331291766922811/3044091874231513000334837093901518828243066686000000000000 : ℝ)) * (u - (4980818/2848607 : ℝ)) ^ 2 + ((289114056121524488621638288077561054880988908721034541/433571071078950377667240964477376192238249873160320100000000000000 : ℝ) * u + (31247728667633642401198021098690793121093041474642341275017227/2470147176145991196951092564194010325686448512867199918201400000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity


set_option maxHeartbeats 4000000 in
lemma variational_deriv_poly_nonneg_middle {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (16809205624887/100000000000000 : ℝ) * u ^ 5 + (-143190794375113/40000000000000 : ℝ) * u + (1016809205624887/200000000000000 : ℝ) := by
  have hcert :
      (16809205624887/100000000000000 : ℝ) * u ^ 5 + (-143190794375113/40000000000000 : ℝ) * u + (1016809205624887/200000000000000 : ℝ) =
        ((16809205624887/100000000000000 : ℝ) * u ^ 3 + (487466963121723/1000000000000000 : ℝ) * u ^ 2 + (42409625791589901/40000000000000000 : ℝ) * u + (409959715985369043/200000000000000000 : ℝ)) * (u - (29/20 : ℝ)) ^ 2 + ((433568213566662247/3200000000000000000 : ℝ) * u + (61947561106259434837/80000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity


lemma variational_cleared_poly_nonneg_middle {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 2 ≤ X) :
    0 ≤ (16809205624887/200000000000000 : ℝ) * u * X ^ 2 +
      (((16809205624887/200000000000000 : ℝ) - 4) * u + ((16809205624887/200000000000000 : ℝ) + 5)) * X +
      ((16809205624887/200000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 2)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := variational_boundary_poly_nonneg_middle hu
  have hD := variational_deriv_poly_nonneg_middle hu
  have hprod : 0 ≤ ((16809205624887/100000000000000 : ℝ) * u ^ 5 + (-143190794375113/40000000000000 : ℝ) * u + (1016809205624887/200000000000000 : ℝ)) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (16809205624887/200000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (16809205624887/200000000000000 : ℝ) * u * X ^ 2 +
      (((16809205624887/200000000000000 : ℝ) - 4) * u + ((16809205624887/200000000000000 : ℝ) + 5)) * X +
      ((16809205624887/200000000000000 : ℝ) + 1) =
      ((16809205624887/200000000000000 : ℝ) * u ^ 9 + (-143190794375113/40000000000000 : ℝ) * u ^ 5 + (1016809205624887/200000000000000 : ℝ) * u ^ 4 + (-749572383125339/100000000000000 : ℝ) * u + (2250427616874661/200000000000000 : ℝ)) +
        ((16809205624887/100000000000000 : ℝ) * u ^ 5 + (-143190794375113/40000000000000 : ℝ) * u + (1016809205624887/200000000000000 : ℝ)) * v +
        (16809205624887/200000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma variational_negative_five_middle_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 2 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (16809205624887/200000000000000 : ℝ) := by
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
  have hpoly := variational_cleared_poly_nonneg_middle hu hX
  have hdiff : (16809205624887/200000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (16809205624887/200000000000000 : ℝ) * u * X ^ 2 +
      (((16809205624887/200000000000000 : ℝ) - 4) * u + ((16809205624887/200000000000000 : ℝ) + 5)) * X +
      ((16809205624887/200000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (16809205624887/200000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith

lemma sum_neg_menuCoeff_five_le_variational_of_ordered_three {t : Finset A}
    (ht : t.Nonempty) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 5 q a) {n p : Finset A}
    (hn_card : n.card = 3) (hn_mem : ∀ a ∈ n, a ∈ t ∧ f a < 0)
    (hp_mem : ∀ a ∈ p, a ∈ t ∧ 0 ≤ f a) {x y z b c : A}
    (hx : x ∈ n) (hy : y ∈ n) (hz : z ∈ n) (hb : b ∈ p) (hc : c ∈ p)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hbc : b ≠ c)
    (hxyq : q x ≤ q y) (hyzq : q y ≤ q z) :
    (∑ a ∈ n, -f a) ≤ (253182341304842/1000000000000000 : ℝ) := by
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
  have hx_bound_menu : -menuCoeff t 5 q x ≤ (45360809206377/500000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hx_t
      (r := ({b, c} : Finset A)) (k := 1) (C := (45360809206377/500000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
      exact tighten_negative_five_k1_le_next hu hY0 hX hY
  have hcard_bcx : ({b, c, x} : Finset A).card = 3 :=
    Finset.card_triple_eq_three_iff.2 ⟨hbc, hbx, hcx⟩
  have hy_bound_menu : -menuCoeff t 5 q y ≤ (16809205624887/200000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hy_t
      (r := ({b, c, x} : Finset A)) (k := 2) (C := (16809205624887/200000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
      exact variational_negative_five_middle_le hu hY0 hX hY
  have hcard_bcxy : ({b, c, x, y} : Finset A).card = 4 := by
    simp [hbc, hbx, hby, hcx, hcy, hxy]
  have hxzq : q x ≤ q z := hxyq.trans hyzq
  have hz_bound_menu : -menuCoeff t 5 q z ≤ (78414694767653/1000000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hz_t
      (r := ({b, c, x, y} : Finset A)) (k := 3) (C := (78414694767653/1000000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
      exact tighten_negative_five_k3_le_next hu hY0 hX hY
  have hx_bound : -f x ≤ (45360809206377/500000000000000 : ℝ) := by rw [hf x hx_t]; exact hx_bound_menu
  have hy_bound : -f y ≤ (16809205624887/200000000000000 : ℝ) := by rw [hf y hy_t]; exact hy_bound_menu
  have hz_bound : -f z ≤ (78414694767653/1000000000000000 : ℝ) := by rw [hf z hz_t]; exact hz_bound_menu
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
  have hconst : (45360809206377/500000000000000 : ℝ) + (16809205624887/200000000000000 : ℝ) + (78414694767653/1000000000000000 : ℝ) = (253182341304842/1000000000000000 : ℝ) := by norm_num
  linarith

lemma sum_abs_menuCoeff_five_le_variational_m8refine_m3 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ (753182341304842/500000000000000 : ℝ) := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ (753182341304842/500000000000000 : ℝ)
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
    have hcap : 2 * (5 / 4 : ℝ) - 1 ≤ (753182341304842/500000000000000 : ℝ) := by norm_num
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
      have hcap : 1 + 2 * (2 * (1 / 10 : ℝ)) ≤ (753182341304842/500000000000000 : ℝ) := by norm_num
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
          (∑ a ∈ n, -f a) ≤ (253182341304842/1000000000000000 : ℝ) := by
        exact sum_neg_menuCoeff_five_le_variational_of_ordered_three
          ht hq hf hn3card hn_mem hp_mem hu hv hw hb hc huv huw hvw hbc huvq hvwq
      have hneg_sum : (∑ a ∈ n, -f a) ≤ (253182341304842/1000000000000000 : ℝ) := by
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
      have hcap : 1 + 2 * ((253182341304842/1000000000000000 : ℝ) : ℝ) = (753182341304842/500000000000000 : ℝ) := by norm_num
      linarith


/-! ## Packaging the tightened cap `753182341304842/500000000000000` -/

lemma menuMeanBound_fin_five_five_dual_potential_m8refine_m3 :
    MenuMeanBound (Fin 5) 5 5 (753182341304842/500000000000000 : ℝ) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_variational_m8refine_m3 ht hcard hq

lemma universalMenuBound_five_five_dual_potential_m8refine_m3 :
    UniversalMenuBound 5 5 (753182341304842/500000000000000 : ℝ) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_variational_m8refine_m3 ht hcard hq

lemma sharpMenuConstant_five_five_le_dual_potential_m8refine_m3 :
    sharpMenuConstant 5 5 ≤ (753182341304842/500000000000000 : ℝ) :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_five_five_dual_potential_m8refine_m3

theorem sharpMenuConstant_five_five_bracket_dual_potential_m8refine_m3 :
    (646771187982277 / 488804488366149 : ℝ) ≤ sharpMenuConstant 5 5 ∧
      sharpMenuConstant 5 5 ≤ (753182341304842/500000000000000 : ℝ) :=
  ⟨SafeAgents.Rough.Cap3.HigherExponentWitnessM7.lowerBound_five_47_26 (by norm_num),
    sharpMenuConstant_five_five_le_dual_potential_m8refine_m3⟩

lemma sharpMenuConstant_five_five_bracket_dual_potential_m8refine_m3_width :
    0 < (753182341304842/500000000000000 : ℝ) - 646771187982277 / 488804488366149 ∧
      (753182341304842/500000000000000 : ℝ) - 646771187982277 / 488804488366149 < 1 / 5 := by
  constructor <;> norm_num

lemma cap_dual_potential_m8refine_m3_lt_previous :
    (753182341304842/500000000000000 : ℝ) < 753182341304847/500000000000000 := by
  norm_num

lemma cap_dual_potential_m8refine_m3_improvement_over_previous :
    (753182341304847/500000000000000 : ℝ) - 753182341304842/500000000000000 = 5/500000000000000 := by
  norm_num

lemma sharpMenuConstant_five_five_lt_previous_dual_potential_m8refine_m3 :
    sharpMenuConstant 5 5 < (753182341304847/500000000000000 : ℝ) := by
  apply lt_of_le_of_lt sharpMenuConstant_five_five_le_dual_potential_m8refine_m3
  norm_num

end SafeAgents.Rough.Cap4.FiveFiveDualPotentialM8RefineM3

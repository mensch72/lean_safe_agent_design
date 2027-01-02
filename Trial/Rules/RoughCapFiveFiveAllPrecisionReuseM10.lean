import Trial.Rules.RoughCapFiveFiveDualPotentialCertificateM9Tighten
import Trial.Rules.RoughCapSixFiveAllPrecM11

/-!
# Five-action exponent-five: high-precision cross-reused scalar certificates (m10)

This file strictly improves `RoughCapFiveFiveCrossReusePrecisionM10.lean`
by replacing its three ordered negative scalar envelopes with the smaller exact
bounds proved in `RoughCapSixFiveAllPrecM11.lean`.  The new envelopes for
`k = 1`, `k = 2`, and `k = 3` are respectively
`453608092063516952871134912249289533855102880828318637349280608544808813713624860616120657993274401/(5*10^99)`,
`840460281243813069107760558846346596565850905590490024039113461755603869785982822166669499988286499/10^100`, and
`196036736919025279600140820858930724828583644607963439097239415756773672801007500559645251987096697/(25*10^98)`.
Their sum is
`2531823413046948093250593666780648563590391245678981055126632341872316188417262545637491823923222089/10^100`,
giving the strictly smaller cap
`7531823413046948093250593666780648563590391245678981055126632341872316188417262545637491823923222089/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`.

The three scalar inequalities are imported directly, not reproved by numerical
approximation.  The ordered-three combinatorial argument is adapted from the
preceding five-action certificate.  The improvement over the preceding cap is
exactly `814515977656219571937658127683811582737454362508176076777911/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`.
This file packages `MenuMeanBound (Fin 5) 5 5`, the universal bound, and a
`sharpMenuConstant` bracket.  It is an upper bound, not a claim of optimality.
No repository source file is changed.
-/

namespace SafeAgents.Rough.Cap4.FiveFiveAllPrecisionReuseM10

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FiveFiveRefined.M1
open SafeAgents.Rough.Cap4.FiveFiveScalarDualTightenM2Next

variable {A : Type} [DecidableEq A]


lemma sum_neg_menuCoeff_five_le_allPrecisionReuseM10_of_ordered_three {t : Finset A}
    (ht : t.Nonempty) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 5 q a) {n p : Finset A}
    (hn_card : n.card = 3) (hn_mem : ∀ a ∈ n, a ∈ t ∧ f a < 0)
    (hp_mem : ∀ a ∈ p, a ∈ t ∧ 0 ≤ f a) {x y z b c : A}
    (hx : x ∈ n) (hy : y ∈ n) (hz : z ∈ n) (hb : b ∈ p) (hc : c ∈ p)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hbc : b ≠ c)
    (hxyq : q x ≤ q y) (hyzq : q y ≤ q z) :
    (∑ a ∈ n, -f a) ≤ (2531823413046948093250593666780648563590391245678981055126632341872316188417262545637491823923222089 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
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
  have hx_bound_menu : -menuCoeff t 5 q x ≤ (453608092063516952871134912249289533855102880828318637349280608544808813713624860616120657993274401 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hx_t
      (r := ({b, c} : Finset A)) (k := 1) (C := (453608092063516952871134912249289533855102880828318637349280608544808813713624860616120657993274401 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
      exact SafeAgents.Rough.Cap4.SixFiveAllPrecM11.allPrecM11_negative_five_k1_le hu hY0 hX hY
  have hcard_bcx : ({b, c, x} : Finset A).card = 3 :=
    Finset.card_triple_eq_three_iff.2 ⟨hbc, hbx, hcx⟩
  have hy_bound_menu : -menuCoeff t 5 q y ≤ (840460281243813069107760558846346596565850905590490024039113461755603869785982822166669499988286499 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hy_t
      (r := ({b, c, x} : Finset A)) (k := 2) (C := (840460281243813069107760558846346596565850905590490024039113461755603869785982822166669499988286499 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
      exact SafeAgents.Rough.Cap4.SixFiveAllPrecM11.allPrecM11_negative_five_k2_le hu hY0 hX hY
  have hcard_bcxy : ({b, c, x, y} : Finset A).card = 4 := by
    simp [hbc, hbx, hby, hcx, hcy, hxy]
  have hxzq : q x ≤ q z := hxyq.trans hyzq
  have hz_bound_menu : -menuCoeff t 5 q z ≤ (196036736919025279600140820858930724828583644607963439097239415756773672801007500559645251987096697 / 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hz_t
      (r := ({b, c, x, y} : Finset A)) (k := 3) (C := (196036736919025279600140820858930724828583644607963439097239415756773672801007500559645251987096697 / 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
      exact SafeAgents.Rough.Cap4.SixFiveAllPrecM11.allPrecM11_negative_five_k3_le hu hY0 hX hY
  have hx_bound : -f x ≤ (453608092063516952871134912249289533855102880828318637349280608544808813713624860616120657993274401 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by rw [hf x hx_t]; exact hx_bound_menu
  have hy_bound : -f y ≤ (840460281243813069107760558846346596565850905590490024039113461755603869785982822166669499988286499 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by rw [hf y hy_t]; exact hy_bound_menu
  have hz_bound : -f z ≤ (196036736919025279600140820858930724828583644607963439097239415756773672801007500559645251987096697 / 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by rw [hf z hz_t]; exact hz_bound_menu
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
  have hconst : (453608092063516952871134912249289533855102880828318637349280608544808813713624860616120657993274401 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) + (840460281243813069107760558846346596565850905590490024039113461755603869785982822166669499988286499 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) + (196036736919025279600140820858930724828583644607963439097239415756773672801007500559645251987096697 / 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) = (2531823413046948093250593666780648563590391245678981055126632341872316188417262545637491823923222089 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  linarith

lemma sum_abs_menuCoeff_five_le_allPrecisionReuseM10 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ (7531823413046948093250593666780648563590391245678981055126632341872316188417262545637491823923222089 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ (7531823413046948093250593666780648563590391245678981055126632341872316188417262545637491823923222089 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)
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
    have hcap : 2 * (5 / 4 : ℝ) - 1 ≤ (7531823413046948093250593666780648563590391245678981055126632341872316188417262545637491823923222089 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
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
      have hcap : 1 + 2 * (2 * (1 / 10 : ℝ)) ≤ (7531823413046948093250593666780648563590391245678981055126632341872316188417262545637491823923222089 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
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
          (∑ a ∈ n, -f a) ≤ (2531823413046948093250593666780648563590391245678981055126632341872316188417262545637491823923222089 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
        exact sum_neg_menuCoeff_five_le_allPrecisionReuseM10_of_ordered_three
          ht hq hf hn3card hn_mem hp_mem hu hv hw hb hc huv huw hvw hbc huvq hvwq
      have hneg_sum : (∑ a ∈ n, -f a) ≤ (2531823413046948093250593666780648563590391245678981055126632341872316188417262545637491823923222089 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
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
      have hcap : 1 + 2 * ((2531823413046948093250593666780648563590391245678981055126632341872316188417262545637491823923222089 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) : ℝ) = (7531823413046948093250593666780648563590391245678981055126632341872316188417262545637491823923222089 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
      linarith



/-! ## Packaging the high-precision cross-reused cap -/

lemma menuMeanBound_fin_five_five_allPrecisionReuseM10 :
    MenuMeanBound (Fin 5) 5 5 (7531823413046948093250593666780648563590391245678981055126632341872316188417262545637491823923222089 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_allPrecisionReuseM10 ht hcard hq

lemma universalMenuBound_five_five_allPrecisionReuseM10 :
    UniversalMenuBound 5 5 (7531823413046948093250593666780648563590391245678981055126632341872316188417262545637491823923222089 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_allPrecisionReuseM10 ht hcard hq

lemma sharpMenuConstant_five_five_le_allPrecisionReuseM10 :
    sharpMenuConstant 5 5 ≤ (7531823413046948093250593666780648563590391245678981055126632341872316188417262545637491823923222089 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_five_five_allPrecisionReuseM10

theorem sharpMenuConstant_five_five_bracket_allPrecisionReuseM10 :
    (646771187982277 / 488804488366149 : ℝ) ≤ sharpMenuConstant 5 5 ∧
      sharpMenuConstant 5 5 ≤ (7531823413046948093250593666780648563590391245678981055126632341872316188417262545637491823923222089 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) :=
  ⟨SafeAgents.Rough.Cap3.HigherExponentWitnessM7.lowerBound_five_47_26 (by norm_num),
    sharpMenuConstant_five_five_le_allPrecisionReuseM10⟩

lemma sharpMenuConstant_five_five_bracket_allPrecisionReuseM10_width :
    0 < (7531823413046948093250593666780648563590391245678981055126632341872316188417262545637491823923222089 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - 646771187982277 / 488804488366149 ∧
      (7531823413046948093250593666780648563590391245678981055126632341872316188417262545637491823923222089 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - 646771187982277 / 488804488366149 < 1 / 5 := by
  constructor <;> norm_num

lemma cap_allPrecisionReuseM10_lt_crossReusePrecisionM10 :
    (7531823413046948093250593666780648563590391245678981055126632341872316188417262545637491823923222089 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) < (753182341304694809325059366678064856359120576165663727469857 / 500000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  norm_num

lemma cap_allPrecisionReuseM10_improvement_over_crossReusePrecisionM10 :
    (753182341304694809325059366678064856359120576165663727469857 / 500000000000000000000000000000000000000000000000000000000000 : ℝ) - (7531823413046948093250593666780648563590391245678981055126632341872316188417262545637491823923222089 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) = (814515977656219571937658127683811582737454362508176076777911 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  norm_num

lemma sharpMenuConstant_five_five_lt_crossReusePrecisionM10 :
    sharpMenuConstant 5 5 < (753182341304694809325059366678064856359120576165663727469857 / 500000000000000000000000000000000000000000000000000000000000 : ℝ) :=
  sharpMenuConstant_five_five_le_allPrecisionReuseM10.trans_lt
    cap_allPrecisionReuseM10_lt_crossReusePrecisionM10

end SafeAgents.Rough.Cap4.FiveFiveAllPrecisionReuseM10

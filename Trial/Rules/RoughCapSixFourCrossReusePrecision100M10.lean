import Trial.Rules.RoughCapSixFourCrossReuseM17M10
import Trial.Rules.RoughCapFiveFourTightenM3Precision100

/-!
# Six-action exponent-four cap by hundred-digit ordered-scalar reuse

This file strictly tightens the audited precision-60 cap in
`RoughCapSixFourCrossReusePrecision60M10.lean`.  The largest negative entry
in the four-negative/two-nonnegative case keeps the exact five-smaller-entry
bound `71724112079433403189 / 10^21`.  For the other three negative entries,
the combinatorial argument now applies
`FiveFourTightenM3Precision100.sum_neg_menuCoeff_four_le_ordered_three_p100`.
That theorem has the same arbitrary-negative-subset hypotheses as the
precision-60 theorem used previously.

The resulting four-negative sum is
`1602562406703119256978253771743230274777445683841897446421221514712279510654784492131023773183319959 / (5*10^99)`,
and the absolute-coefficient cap is
`4102562406703119256978253771743230274777445683841897446421221514712279510654784492131023773183319959 / (25*10^98)`.
It is strictly below the precision-60 cap by exactly
`8485287720489345215507868976226816680041 / (25*10^98)`.

All scalar estimates are reused from compiled theorems; every new combinatorial
step and rational identity is checked by Lean using exact arithmetic.  The
rational bracket retains lower endpoint `154749741 / 10^8`.  These are explicit
upper and lower bounds, not claims of optimality or exactness of the sharp
constant.  No repository source file is changed.
-/

namespace SafeAgents.Rough.Cap4.SixFourCrossReusePrecision100M10

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FiveFourMaxRatioM9
open SafeAgents.Rough.Cap4.SixFourFirstCapM5
open SafeAgents.Rough.Cap4.SixFourSymmetricMax
open SafeAgents.Rough.Cap4.SixFourCap8219_5000M7
open SafeAgents.Rough.Cap4.SixFourSymOrderedM7
open SafeAgents.Rough.Cap4.SixFourSymOrderedM8

variable {A : Type} [DecidableEq A]

set_option maxHeartbeats 64000000

/-- Four negative entries: reuse the ordered-three hundred-digit bound for the
three smaller entries and the M17 five-smaller bound for the largest entry. -/
lemma sum_neg_menuCoeff_four_le_precision100_of_four_neg_two_pos_m10
    {t : Finset A} (ht : t.Nonempty) (hcard : t.card ≤ 6) {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 4 q a)
    (hn4 : (t.filter fun a => f a < 0).card = 4)
    (hp2 : (t.filter fun a => ¬ f a < 0).card = 2) :
    (∑ x ∈ (t.filter fun a => f a < 0), -f x) ≤ 1602562406703119256978253771743230274777445683841897446421221514712279510654784492131023773183319959 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  classical
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ x ∈ n, -f x) ≤ 1602562406703119256978253771743230274777445683841897446421221514712279510654784492131023773183319959 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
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
  -- Largest-`q` negative entry a3; every other menu entry is smaller.
  have hnne : n.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨a3, ha3n, hmax3⟩ := Finset.exists_max_image n q hnne
  have ha3' := Finset.mem_filter.1 ha3n
  have ha3t : a3 ∈ t := ha3'.1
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
  have hbound3 : -f a3 ≤ 71724112079433403189 / 1000000000000000000000 := by
    rw [hf a3 ha3t]
    exact neg_menuCoeff_four_le_of_smaller_card ht hq ha3t 5 (by norm_num)
      (t.erase a3) (by intro d hd; exact hd) ha3card hsmall3
      (fun u X Y hu hY0 hX hY =>
        SafeAgents.Rough.Cap4.SixFourCrossReuseM17M10.normalized_neg_four_five_max_le_m17m10 hu hY0
          (by norm_num at hX ⊢; exact hX) hY)
  -- The remaining three negative entries satisfy the ordered-three theorem.
  let n3 : Finset A := n.erase a3
  have hn3card : n3.card = 3 := by
    dsimp [n3]
    rw [Finset.card_erase_of_mem ha3n, hn4']
  have hn3mem : ∀ a ∈ n3, a ∈ t ∧ f a < 0 := by
    intro a ha
    have ha' : a ∈ n.erase a3 := by simpa [n3] using ha
    exact Finset.mem_filter.1 (Finset.mem_erase.1 ha').2
  have hpmem : ∀ a ∈ p, a ∈ t ∧ 0 ≤ f a := by
    intro a ha
    have ha' : a ∈ t.filter (fun a => ¬ f a < 0) := by simpa [p] using ha
    have ha'' := Finset.mem_filter.1 ha'
    exact ⟨ha''.1, le_of_not_gt ha''.2⟩
  obtain ⟨x, y, z, hxy, hxz, hyz, hn3eq⟩ := Finset.card_eq_three.1 hn3card
  obtain ⟨b, c, hbc, hpeq⟩ := Finset.card_eq_two.1 hp2'
  have hx : x ∈ n3 := by rw [hn3eq]; simp
  have hy : y ∈ n3 := by rw [hn3eq]; simp
  have hz : z ∈ n3 := by rw [hn3eq]; simp
  have hb : b ∈ p := by rw [hpeq]; simp
  have hc : c ∈ p := by rw [hpeq]; simp
  have hordered (u v w : A) (hu : u ∈ n3) (hv : v ∈ n3) (hw : w ∈ n3)
      (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
      (huvq : q u ≤ q v) (hvwq : q v ≤ q w) :
      (∑ a ∈ n3, -f a) ≤
        (1243941846305952241033253771743230274777445683841897446421221514712279510654784492131023773183319959 /
          5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    exact SafeAgents.Rough.Cap4.FiveFourTightenM3Precision100.sum_neg_menuCoeff_four_le_ordered_three_p100
      ht hq hf hn3card hn3mem hpmem hu hv hw hb hc huv huw hvw hbc huvq hvwq
  have hrest : (∑ a ∈ n3, -f a) ≤
      (1243941846305952241033253771743230274777445683841897446421221514712279510654784492131023773183319959 /
        5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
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
  have hsplit : (∑ x ∈ n, -f x) = -f a3 + ∑ x ∈ n3, -f x := by
    dsimp [n3]
    exact (Finset.add_sum_erase n (fun x => -f x) ha3n).symm
  rw [hsplit]
  have hconst :
      (71724112079433403189 / 1000000000000000000000 : ℝ) +
      (1243941846305952241033253771743230274777445683841897446421221514712279510654784492131023773183319959 /
        5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) =
      (1602562406703119256978253771743230274777445683841897446421221514712279510654784492131023773183319959 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    norm_num
  linarith

/-- The strictly improved six-action absolute-coefficient cap. -/
noncomputable def sixAbsCapCrossReusePrecision100M10 : ℝ := 4102562406703119256978253771743230274777445683841897446421221514712279510654784492131023773183319959 / 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma sum_abs_menuCoeff_four_le_sixAbsCapCrossReusePrecision100M10 {t : Finset A}
    (ht : t.Nonempty) (hcard : t.card ≤ 6) {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 4 q a|) ≤ sixAbsCapCrossReusePrecision100M10 := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 4 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ sixAbsCapCrossReusePrecision100M10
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
    have hcap : 1 + 2 * (2 * (3 / 28 : ℝ)) ≤ sixAbsCapCrossReusePrecision100M10 := by
      norm_num [sixAbsCapCrossReusePrecision100M10]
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
      have hcap : 2 * sixPositiveCap - 1 ≤ sixAbsCapCrossReusePrecision100M10 := by
        norm_num [sixPositiveCap, sixAbsCapCrossReusePrecision100M10]
      linarith
    · have hn_le : n.card ≤ 4 := by omega
      by_cases hn4 : n.card = 4
      · have hp_eq : p.card = 2 := by omega
        have hneg_sum : (∑ b ∈ n, -f b) ≤ 1602562406703119256978253771743230274777445683841897446421221514712279510654784492131023773183319959 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
          exact sum_neg_menuCoeff_four_le_precision100_of_four_neg_two_pos_m10
            ht hcard hq (f := f) (fun a _ => rfl) hn4 hp_eq
        rw [habs]
        have hcap : 1 + 2 * (1602562406703119256978253771743230274777445683841897446421221514712279510654784492131023773183319959 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ sixAbsCapCrossReusePrecision100M10 := by
          norm_num [sixAbsCapCrossReusePrecision100M10]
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
        have hcap : 1 + 2 * (27 / 100 : ℝ) ≤ sixAbsCapCrossReusePrecision100M10 := by
          norm_num [sixAbsCapCrossReusePrecision100M10]
        linarith





/-- Packaged finite and universal menu bounds at the tightened cap. -/
lemma menuMeanBound_fin_six_four_precision100_m10 :
    MenuMeanBound (Fin 6) 6 4 sixAbsCapCrossReusePrecision100M10 := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_sixAbsCapCrossReusePrecision100M10 ht hcard hq

lemma universalMenuBound_six_four_precision100_m10 :
    UniversalMenuBound 6 4 sixAbsCapCrossReusePrecision100M10 := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_sixAbsCapCrossReusePrecision100M10 ht hcard hq

lemma sharpMenuConstant_six_four_le_precision100_m10 :
    sharpMenuConstant 6 4 ≤ sixAbsCapCrossReusePrecision100M10 :=
  sharpMenuConstant_le_of_bound (by norm_num)
    universalMenuBound_six_four_precision100_m10

lemma menuMeanBound_fin_six_four_explicit_precision100_m10 :
    MenuMeanBound (Fin 6) 6 4 (4102562406703119256978253771743230274777445683841897446421221514712279510654784492131023773183319959 / 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  change MenuMeanBound (Fin 6) 6 4 sixAbsCapCrossReusePrecision100M10
  exact menuMeanBound_fin_six_four_precision100_m10

lemma universalMenuBound_six_four_explicit_precision100_m10 :
    UniversalMenuBound 6 4 (4102562406703119256978253771743230274777445683841897446421221514712279510654784492131023773183319959 / 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  change UniversalMenuBound 6 4 sixAbsCapCrossReusePrecision100M10
  exact universalMenuBound_six_four_precision100_m10

lemma sharpMenuConstant_six_four_le_explicit_precision100_m10 :
    sharpMenuConstant 6 4 ≤ (4102562406703119256978253771743230274777445683841897446421221514712279510654784492131023773183319959 / 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  change sharpMenuConstant 6 4 ≤ sixAbsCapCrossReusePrecision100M10
  exact sharpMenuConstant_six_four_le_precision100_m10

/-- Strict improvement over the audited M17 cap. -/
lemma sixAbsCapCrossReusePrecision100M10_lt_M17M10 :
    sixAbsCapCrossReusePrecision100M10 < (820512481340623851409 / 500000000000000000000 : ℝ) := by
  norm_num [sixAbsCapCrossReusePrecision100M10]

lemma sharpMenuConstant_six_four_lt_M17M10 :
    sharpMenuConstant 6 4 < (820512481340623851409 / 500000000000000000000 : ℝ) :=
  sharpMenuConstant_six_four_le_precision100_m10.trans_lt
    sixAbsCapCrossReusePrecision100M10_lt_M17M10

/-- The hundred-digit cap strictly improves the latest audited precision-60 cap. -/
lemma sixAbsCapCrossReusePrecision100M10_lt_precision60 :
    sixAbsCapCrossReusePrecision100M10 <
      (410256240670311925697825377174323027477744568384189744642123 /
        250000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  norm_num [sixAbsCapCrossReusePrecision100M10]

/-- The sharp constant is strictly below the audited precision-60 cap. -/
lemma sharpMenuConstant_six_four_lt_precision60 :
    sharpMenuConstant 6 4 <
      (410256240670311925697825377174323027477744568384189744642123 /
        250000000000000000000000000000000000000000000000000000000000 : ℝ) :=
  sharpMenuConstant_six_four_le_precision100_m10.trans_lt
    sixAbsCapCrossReusePrecision100M10_lt_precision60

/-- Exact decrease from the audited precision-60 cap. -/
lemma cap_improvement_over_precision60 :
    (410256240670311925697825377174323027477744568384189744642123 /
        250000000000000000000000000000000000000000000000000000000000 : ℝ) -
      sixAbsCapCrossReusePrecision100M10 =
    (8485287720489345215507868976226816680041 /
      2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  norm_num [sixAbsCapCrossReusePrecision100M10]

lemma cap_improvement_over_m17m10 :
    (820512481340623851409 / 500000000000000000000 : ℝ) - (4102562406703119256978253771743230274777445683841897446421221514712279510654784492131023773183319959 / 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) =
      (66746228256769725222554316158102553578778485287720489345215507868976226816680041 /
        2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  norm_num [sixAbsCapCrossReusePrecision100M10]

theorem sharpMenuConstant_six_four_bracket_explicit_precision100_m10 :
    (154749741 / 100000000 : ℝ) ≤ sharpMenuConstant 6 4 ∧
      sharpMenuConstant 6 4 ≤ (4102562406703119256978253771743230274777445683841897446421221514712279510654784492131023773183319959 / 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  constructor
  · apply le_trans ?_ (sixSymFourWitnessValue_le_sharpMenuConstant (K := 6) (by norm_num))
    norm_num [sixSymFourWitnessValue]
  · exact sharpMenuConstant_six_four_le_explicit_precision100_m10

lemma sharpMenuConstant_six_four_bracket_explicit_width_precision100_m10 :
    (4102562406703119256978253771743230274777445683841897446421221514712279510654784492131023773183319959 / 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - 154749741 / 100000000 =
      (233818881703119256978253771743230274777445683841897446421221514712279510654784492131023773183319959 /
        2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  norm_num

end SafeAgents.Rough.Cap4.SixFourCrossReusePrecision100M10

import Trial.Rules.RoughCapSixFourCap

/-!
# An ordered negative-mass estimate for six actions at exponent four

In the four-negative/two-positive sign case, a largest-`q` negative entry has
all five other entries below it.  The scalar estimate below uses five
reciprocal ratios at least one, rather than only two, and bounds its negative
part by `3 / 40`.  The other three negative entries retain the existing
`9 / 100` bound.
-/

namespace SafeAgents.Rough.Cap4.SixFourOrderedM9

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.SixFourFirstCapM5

variable {A : Type} [DecidableEq A]

/-- Derivative certificate for the five-large-ratio scalar estimate. -/
lemma five_large_deriv_poly_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ 6 * u ^ 4 - 93 * u + 163 := by
  have hcert : 6 * u ^ 4 - 93 * u + 163 =
      (6 * u ^ 2 + (96 / 5) * u + 1152 / 25) * (u - 8 / 5) ^ 2 +
        (663 / 125) * u + 28147 / 625 := by
    ring
  rw [hcert]
  positivity

/-- Boundary certificate for the five-large-ratio scalar estimate. -/
lemma five_large_boundary_poly_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ 3 * u ^ 7 - 93 * u ^ 4 + 163 * u ^ 3 - 420 * u + 695 := by
  have hcert : 3 * u ^ 7 - 93 * u ^ 4 + 163 * u ^ 3 - 420 * u + 695 =
      (3 * u ^ 5 + (309 / 25) * u ^ 4 + (95481 / 2500) * u ^ 3 +
        (371931 / 31250) * u ^ 2 + (62452643 / 1250000) * u +
        24271479187 / 156250000) * (u - 103 / 50) ^ 2 +
        (124548977109 / 15625000000) * u +
        13988252305117 / 390625000000 := by
    ring
  rw [hcert]
  positivity

/-- The cleared quadratic is nonnegative above the five-ratio boundary. -/
lemma five_large_cleared_poly_nonneg {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 3 + 4 ≤ X) :
    0 ≤ 3 * u * X ^ 2 + (163 - 117 * u) * X + 43 := by
  let v : ℝ := X - (u ^ 3 + 4)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := five_large_boundary_poly_nonneg hu
  have hD := five_large_deriv_poly_nonneg hu
  have hprod : 0 ≤ (6 * u ^ 4 - 93 * u + 163) * v := mul_nonneg hD hv
  have hsq : 0 ≤ 3 * u * v ^ 2 := by positivity
  have hid : 3 * u * X ^ 2 + (163 - 117 * u) * X + 43 =
      (3 * u ^ 7 - 93 * u ^ 4 + 163 * u ^ 3 - 420 * u + 695) +
        (6 * u ^ 4 - 93 * u + 163) * v + 3 * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

/-- The negative scalar estimate when all five reciprocal ratios are at least
one. -/
lemma normalized_neg_four_five_max_le_three_fortieth {u X Y : ℝ}
    (hu : 1 ≤ u) (hY0 : 0 ≤ Y) (hX : u ^ 3 + 4 ≤ X) (hY : Y ≤ u * X) :
    3 / (1 + X) - 4 / (1 + Y) ≤ 3 / 40 := by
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
  have hpoly := five_large_cleared_poly_nonneg (X := X) hu0 hX
  nlinarith

/-- A largest negative entry with five smaller menu entries has negative part
at most `3 / 40`. -/
lemma neg_menuCoeff_four_le_three_fortieth_of_five_smaller {t : Finset A}
    (ht : t.Nonempty) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t)
    (hcard : (t.erase a).card = 5)
    (hsmall : ∀ b ∈ t.erase a, q b ≤ q a) :
    -menuCoeff t 4 q a ≤ 3 / 40 := by
  classical
  rw [SafeAgents.Rough.Cap3.ExponentFourSharpM8.menuCoeff_four_eq_normalized_erase
    ht hq ha]
  let s : Finset A := t.erase a
  let f : A → ℝ := fun b => q a / q b
  have hf : ∀ b ∈ s, 0 ≤ f b := by
    intro b hb
    exact (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  have hf1 : ∀ b ∈ s, 1 ≤ f b := by
    intro b hb
    have hb' : b ∈ t.erase a := by simpa [s] using hb
    have hb_t : b ∈ t := (Finset.mem_erase.1 hb').2
    dsimp [f]
    rw [le_div_iff₀ (hq b hb_t)]
    simpa using hsmall b hb'
  have hs : s.Nonempty := by
    apply Finset.card_pos.1
    dsimp [s]
    omega
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s f hs
  let u : ℝ := f m
  let X : ℝ := ∑ b ∈ s, f b ^ 3
  let Y : ℝ := ∑ b ∈ s, f b ^ 4
  have hu : 1 ≤ u := hf1 m hm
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
  have hcardErase : (s.erase m).card = 4 := by
    rw [Finset.card_erase_of_mem hm]
    dsimp [s] at hcard ⊢
    omega
  have hR : (4 : ℝ) ≤ ∑ b ∈ s.erase m, f b ^ 3 := by
    calc
      (4 : ℝ) = ∑ _b ∈ s.erase m, (1 : ℝ) := by simp [hcardErase]
      _ ≤ ∑ b ∈ s.erase m, f b ^ 3 := by
        apply sum_le_sum
        intro b hb
        have h1 := hf1 b (Finset.mem_erase.1 hb).2
        have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h1 3
        norm_num at hpow
        exact hpow
  have hX : u ^ 3 + 4 ≤ X := by
    have hsum : X = u ^ 3 + ∑ b ∈ s.erase m, f b ^ 3 := by
      dsimp [X, u]
      exact (Finset.add_sum_erase s (fun b => f b ^ 3) hm).symm
    rw [hsum]
    linarith
  have h : 3 / (1 + X) - 4 / (1 + Y) ≤ 3 / 40 :=
    normalized_neg_four_five_max_le_three_fortieth hu hY0 hX hY
  dsimp [X, Y, s, f] at h
  linarith

/-- In the four-negative/two-positive case, the total negative mass is at most
`69 / 200`: the largest-`q` negative entry contributes at most `3 / 40`, and
the other three contribute at most `9 / 100` each. -/
lemma sum_neg_menuCoeff_four_le_69_200_of_four_neg_two_pos {t : Finset A}
    (ht : t.Nonempty) (hcard : t.card ≤ 6) {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 4 q a)
    (hn4 : (t.filter fun a => f a < 0).card = 4)
    (hp2 : (t.filter fun a => ¬ f a < 0).card = 2) :
    (∑ x ∈ (t.filter fun a => f a < 0), -f x) ≤ 69 / 200 := by
  classical
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ x ∈ n, -f x) ≤ 69 / 200
  have hn4' : n.card = 4 := by exact hn4
  have hp2' : p.card = 2 := by exact hp2
  have hcards : n.card + p.card = t.card := by
    dsimp [n, p]
    exact Finset.card_filter_add_card_filter_not (s := t) (fun a => f a < 0)
  have htcard : t.card = 6 := by omega
  have hn_nonempty : n.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨a₀, ha₀n, hmax⟩ := Finset.exists_max_image n q hn_nonempty
  have ha₀' := Finset.mem_filter.1 ha₀n
  have ha₀t : a₀ ∈ t := ha₀'.1
  have ha₀neg : f a₀ < 0 := ha₀'.2
  have hsmall : ∀ d ∈ t.erase a₀, q d ≤ q a₀ := by
    intro d hd
    have hd_t : d ∈ t := (Finset.mem_erase.1 hd).2
    by_cases hdn : d ∈ n
    · exact hmax d hdn
    · have hdp : d ∈ p := by
        apply Finset.mem_filter.2
        refine ⟨hd_t, ?_⟩
        intro hfd
        apply hdn
        apply Finset.mem_filter.2
        exact ⟨hd_t, hfd⟩
      have hd_nonneg : 0 ≤ f d := le_of_not_gt (Finset.mem_filter.1 hdp).2
      exact SafeAgents.Rough.Cap4.FiveFourMaxRatioM9.le_of_menuCoeff_four_neg_of_nonneg
        ht hq ha₀t hd_t
        (by simpa only [hf a₀ ha₀t] using ha₀neg)
        (by simpa only [hf d hd_t] using hd_nonneg)
  have hcardErase : (t.erase a₀).card = 5 := by
    rw [Finset.card_erase_of_mem ha₀t, htcard]
  have hlargest : -f a₀ ≤ 3 / 40 := by
    rw [hf a₀ ha₀t]
    exact neg_menuCoeff_four_le_three_fortieth_of_five_smaller
      ht hq ha₀t hcardErase hsmall
  obtain ⟨b, hbp, c, hcp, hbc⟩ :=
    Finset.one_lt_card.1 (show 1 < p.card by omega)
  have hb_t : b ∈ t := (Finset.mem_filter.1 hbp).1
  have hc_t : c ∈ t := (Finset.mem_filter.1 hcp).1
  have hb_nonneg : 0 ≤ f b := le_of_not_gt (Finset.mem_filter.1 hbp).2
  have hc_nonneg : 0 ≤ f c := le_of_not_gt (Finset.mem_filter.1 hcp).2
  have hcardNErase : (n.erase a₀).card = 3 := by
    rw [Finset.card_erase_of_mem ha₀n, hn4']
  have hother : (∑ x ∈ n.erase a₀, -f x) ≤ 27 / 100 := by
    calc
      (∑ x ∈ n.erase a₀, -f x) ≤ ∑ _x ∈ n.erase a₀, (9 / 100 : ℝ) := by
        apply sum_le_sum
        intro x hx
        have hx_n : x ∈ n := (Finset.mem_erase.1 hx).2
        have hx' := Finset.mem_filter.1 hx_n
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
            ht hq hx_t hb_t
            (by simpa only [hf x hx_t] using hx_neg)
            (by simpa only [hf b hb_t] using hb_nonneg)
        have hcq : q c ≤ q x :=
          SafeAgents.Rough.Cap4.FiveFourMaxRatioM9.le_of_menuCoeff_four_neg_of_nonneg
            ht hq hx_t hc_t
            (by simpa only [hf x hx_t] using hx_neg)
            (by simpa only [hf c hc_t] using hc_nonneg)
        rw [hf x hx_t]
        exact SafeAgents.Rough.Cap4.FiveFourMaxRatioM9.neg_menuCoeff_four_le_nine_hundredth_of_two_smaller
          ht hq hx_t hb_t hc_t hbx hcx hbc hbq hcq
      _ = ((n.erase a₀).card : ℝ) * (9 / 100 : ℝ) := by simp [nsmul_eq_mul]
      _ = 27 / 100 := by rw [hcardNErase]; norm_num
  have hsplit : (∑ x ∈ n, -f x) = -f a₀ + ∑ x ∈ n.erase a₀, -f x :=
    (Finset.add_sum_erase n (fun x => -f x) ha₀n).symm
  rw [hsplit]
  linarith

/-- The improved six-action absolute-coefficient cap. -/
noncomputable def sixAbsCapOrdered : ℝ := 169 / 100

/-- Ordered sign-case estimate for the absolute coefficient sum on at most six
actions.  The only case needing the new five-smaller-entry estimate is four
negative and two nonnegative coefficients. -/
lemma sum_abs_menuCoeff_four_le_sixAbsCapOrdered {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 6) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 4 q a|) ≤ sixAbsCapOrdered := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 4 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ sixAbsCapOrdered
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
    have hcap : 1 + 2 * (2 * (3 / 28 : ℝ)) ≤ sixAbsCapOrdered := by
      norm_num [sixAbsCapOrdered]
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
      have hcap : 2 * sixPositiveCap - 1 ≤ sixAbsCapOrdered := by
        norm_num [sixPositiveCap, sixAbsCapOrdered]
      linarith
    · have hn_le : n.card ≤ 4 := by omega
      by_cases hn4 : n.card = 4
      · have hp_eq : p.card = 2 := by omega
        have hneg_sum : (∑ b ∈ n, -f b) ≤ 69 / 200 := by
          exact sum_neg_menuCoeff_four_le_69_200_of_four_neg_two_pos
            ht hcard hq (f := f) (fun a _ => rfl) hn4 hp_eq
        rw [habs]
        have hcap : 1 + 2 * (69 / 200 : ℝ) ≤ sixAbsCapOrdered := by
          norm_num [sixAbsCapOrdered]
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
        have hcap : 1 + 2 * (27 / 100 : ℝ) ≤ sixAbsCapOrdered := by
          norm_num [sixAbsCapOrdered]
        linarith

/-- The explicit `169 / 100` cap as a canonical six-action menu bound. -/
lemma menuMeanBound_fin_six_four_sixAbsCapOrdered :
    MenuMeanBound (Fin 6) 6 4 sixAbsCapOrdered := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_sixAbsCapOrdered ht hcard hq

/-- The improved cap uniformly over all action types. -/
lemma universalMenuBound_six_four_sixAbsCapOrdered :
    UniversalMenuBound 6 4 sixAbsCapOrdered := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_sixAbsCapOrdered ht hcard hq

/-- Upper bound for the six-action exponent-four sharp constant. -/
lemma sharpMenuConstant_six_four_le_sixAbsCapOrdered :
    sharpMenuConstant 6 4 ≤ sixAbsCapOrdered :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_six_four_sixAbsCapOrdered

/-- Explicit-fraction form of the improved canonical finite menu cap. -/
lemma menuMeanBound_fin_six_four_169_100 :
    MenuMeanBound (Fin 6) 6 4 (169 / 100) := by
  change MenuMeanBound (Fin 6) 6 4 sixAbsCapOrdered
  exact menuMeanBound_fin_six_four_sixAbsCapOrdered

/-- Explicit-fraction form of the improved universal cap. -/
lemma universalMenuBound_six_four_169_100 :
    UniversalMenuBound 6 4 (169 / 100) := by
  change UniversalMenuBound 6 4 sixAbsCapOrdered
  exact universalMenuBound_six_four_sixAbsCapOrdered

/-- Explicit-fraction upper bound for the six-action sharp constant. -/
lemma sharpMenuConstant_six_four_le_169_100 :
    sharpMenuConstant 6 4 ≤ 169 / 100 := by
  change sharpMenuConstant 6 4 ≤ sixAbsCapOrdered
  exact sharpMenuConstant_six_four_le_sixAbsCapOrdered

/-- The new upper cap is strictly smaller than the previous `43 / 25` cap. -/
lemma sixAbsCapOrdered_lt_43_25 : sixAbsCapOrdered < 43 / 25 := by
  norm_num [sixAbsCapOrdered]

/-- The sharp constant is strictly below the previous upper cap. -/
lemma sharpMenuConstant_six_four_lt_43_25 : sharpMenuConstant 6 4 < 43 / 25 :=
  sharpMenuConstant_six_four_le_sixAbsCapOrdered.trans_lt sixAbsCapOrdered_lt_43_25

/-- Exact rational bracket using the existing symmetric witness and the new cap. -/
theorem sharpMenuConstant_six_four_bracket_ordered :
    sixFourWitnessValue ≤ sharpMenuConstant 6 4 ∧
      sharpMenuConstant 6 4 ≤ sixAbsCapOrdered :=
  ⟨sixFourWitnessValue_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_six_four_le_sixAbsCapOrdered⟩

end SafeAgents.Rough.Cap4.SixFourOrderedM9

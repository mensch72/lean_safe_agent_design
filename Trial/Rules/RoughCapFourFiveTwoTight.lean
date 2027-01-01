import Trial.Rules.RoughCapFourFiveTwoSeparation

/-!
# A tighter five-entry exponent-two cap

The positive scalar envelope is bounded by `28 / 23`, and the negative
two-smaller envelope by `3627 / 50000`.  The two sign cases therefore give
the common absolute-coefficient cap `35881 / 25000 = 1.43524`, strictly
below the previous cap `29 / 20`.
-/

namespace SafeAgents.Rough.Cap4.FiveTwoTight

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.NegativeBoundM9

/-- An exact square-plus-constant certificate for the five-entry positive
scalar envelope. -/
lemma normalized_five_le_28_23 {X : ℝ} (hX : 0 ≤ X) :
    8 / (4 + X ^ 2) - 1 / (1 + X) ≤ 28 / 23 := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 4 + X ^ 2 := by positivity
  have hden : 0 < (4 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 8 / (4 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 8 * X + 4) / ((4 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hcert : 112 * X ^ 3 + 204 * X ^ 2 - 288 * X + 80 =
      (28 * X + 79) * (2 * X - 1) ^ 2 + 1 := by
    ring
  have hfac : 0 ≤ 28 * X + 79 := by linarith
  have hprod : 0 ≤ (28 * X + 79) * (2 * X - 1) ^ 2 :=
    mul_nonneg hfac (sq_nonneg _)
  have hP : 0 ≤ 112 * X ^ 3 + 204 * X ^ 2 - 288 * X + 80 := by
    rw [hcert]
    linarith
  nlinarith

/-- Cauchy's inequality reduces the positive part to the scalar certificate. -/
lemma normalized_five_le_28_23_of_sq_sum_le {X Y : ℝ} (hX : 0 ≤ X)
    (hXY : X ^ 2 ≤ 4 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ 28 / 23 := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 4 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 8 / (4 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_five_le_28_23 hX)

/-- An exact square-plus-nonnegative-linear certificate for the negative
scalar envelope on `X ≥ 2`. -/
lemma normalized_neg_two_smaller_le_3627_50000 {X : ℝ} (hX : 2 ≤ X) :
    1 / (1 + X) - 2 / ((X - 1) ^ 2 + 2) ≤ 3627 / 50000 := by
  have hXden : 0 < 1 + X := by linarith
  have hYden : 0 < (X - 1) ^ 2 + 2 := by positivity
  have hden : 0 < (1 + X) * ((X - 1) ^ 2 + 2) := mul_pos hXden hYden
  have hg : 1 / (1 + X) - 2 / ((X - 1) ^ 2 + 2) =
      (X ^ 2 - 4 * X + 1) / ((1 + X) * ((X - 1) ^ 2 + 2)) := by
    field_simp [hXden.ne', hYden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hcert : 3627 * X ^ 3 - 53627 * X ^ 2 + 203627 * X - 39119 =
      (3627 * X - 37267 / 50) * (X - 729 / 100) ^ 2 +
        (62921 / 10000 : ℝ) * (X - 2) + 252003847 / 500000 := by
    ring
  have hfac : 0 ≤ 3627 * X - 37267 / 50 := by linarith
  have hprod : 0 ≤ (3627 * X - 37267 / 50) * (X - 729 / 100) ^ 2 :=
    mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ (62921 / 10000 : ℝ) * (X - 2) :=
    mul_nonneg (by norm_num) (by linarith)
  have hconst : (0 : ℝ) ≤ 252003847 / 500000 := by norm_num
  have hP : 0 ≤ 3627 * X ^ 3 - 53627 * X ^ 2 + 203627 * X - 39119 := by
    rw [hcert]
    linarith
  nlinarith

variable {A : Type} [DecidableEq A]

/-- Every exponent-two coefficient on a menu of cardinality at most five is
at most `28 / 23`. -/
lemma menuCoeff_two_le_28_23 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 2 q a ≤ 28 / 23 := by
  classical
  let X : ℝ := ∑ b ∈ t.erase a, q a / q b
  let Y : ℝ := ∑ b ∈ t.erase a, (q a / q b) ^ 2
  have hX : 0 ≤ X := by
    dsimp [X]
    exact sum_nonneg fun b hb =>
      (div_pos (hq a ha) (hq b (mem_erase.1 hb).2)).le
  have hcheb : X ^ 2 ≤ ((t.erase a).card : ℝ) * Y := by
    dsimp [X, Y]
    exact sq_sum_le_card_mul_sum_sq
  have hcardErase : (t.erase a).card ≤ 4 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hcardEraseR : ((t.erase a).card : ℝ) ≤ 4 := by exact_mod_cast hcardErase
  have hY : 0 ≤ Y := by
    dsimp [Y]
    exact sum_nonneg fun b _ => sq_nonneg _
  have hXY : X ^ 2 ≤ 4 * Y :=
    hcheb.trans (mul_le_mul_of_nonneg_right hcardEraseR hY)
  have hneg := neg_menuCoeff_two_eq_sub ht hq ha
  have hcoeff : menuCoeff t 2 q a = 2 / (1 + Y) - 1 / (1 + X) := by
    dsimp [X, Y]
    linarith
  rw [hcoeff]
  exact normalized_five_le_28_23_of_sq_sum_le hX hXY

/-- If two other menu entries are no larger than the selected entry, the
negative part of its exponent-two coefficient is at most `3627 / 50000`. -/
lemma neg_menuCoeff_two_le_3627_50000_of_two_smaller {t : Finset A}
    (ht : t.Nonempty) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a b c : A}
    (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ t)
    (hba : b ≠ a) (hca : c ≠ a) (hbc : b ≠ c)
    (hbq : q b ≤ q a) (hcq : q c ≤ q a) :
    -menuCoeff t 2 q a ≤ 3627 / 50000 := by
  classical
  let u : Finset A := ((t.erase a).erase b).erase c
  let r : ℝ := q a / q b
  let s : ℝ := q a / q c
  let R : ℝ := ∑ d ∈ u, q a / q d
  let Z : ℝ := ∑ d ∈ u, (q a / q d) ^ 2
  let X : ℝ := ∑ d ∈ t.erase a, q a / q d
  let Y : ℝ := ∑ d ∈ t.erase a, (q a / q d) ^ 2
  have hb' : b ∈ t.erase a := mem_erase.2 ⟨hba, hb⟩
  have hc' : c ∈ (t.erase a).erase b :=
    mem_erase.2 ⟨Ne.symm hbc, mem_erase.2 ⟨hca, hc⟩⟩
  have hXeq : X = r + s + R := by
    calc
      X = q a / q b + ∑ d ∈ (t.erase a).erase b, q a / q d := by
        dsimp [X]
        exact (Finset.add_sum_erase _ _ hb').symm
      _ = q a / q b + (q a / q c + ∑ d ∈ u, q a / q d) := by
        congr 1
        exact (Finset.add_sum_erase _ _ hc').symm
      _ = r + s + R := by
        dsimp [r, s, R]
        ring
  have hYeq : Y = r ^ 2 + s ^ 2 + Z := by
    calc
      Y = (q a / q b) ^ 2 + ∑ d ∈ (t.erase a).erase b, (q a / q d) ^ 2 := by
        dsimp [Y]
        exact (Finset.add_sum_erase _ _ hb').symm
      _ = (q a / q b) ^ 2 +
          ((q a / q c) ^ 2 + ∑ d ∈ u, (q a / q d) ^ 2) := by
        congr 1
        exact (Finset.add_sum_erase _ _ hc').symm
      _ = r ^ 2 + s ^ 2 + Z := by
        dsimp [r, s, Z]
        ring
  have hu_subset : u ⊆ t.erase a := by
    intro d hd
    change d ∈ ((t.erase a).erase b).erase c at hd
    exact (mem_erase.1 (mem_erase.1 hd).2).2
  have hratio (d : A) (hd : d ∈ t.erase a) : 0 ≤ q a / q d :=
    (div_pos (hq a ha) (hq d (mem_erase.1 hd).2)).le
  have hR : 0 ≤ R := by
    dsimp [R]
    exact sum_nonneg fun d hd => hratio d (hu_subset hd)
  have hZ : 0 ≤ Z := by
    dsimp [Z]
    exact sum_nonneg fun d _ => sq_nonneg _
  have hZR : Z ≤ R ^ 2 := by
    dsimp [Z, R]
    exact sum_sq_le_sq_sum_of_nonneg (fun d hd => hratio d (hu_subset hd))
  have hr : 1 ≤ r := by
    dsimp [r]
    apply (le_div_iff₀ (hq b hb)).2
    simpa using hbq
  have hs : 1 ≤ s := by
    dsimp [s]
    apply (le_div_iff₀ (hq c hc)).2
    simpa using hcq
  have hX2 : 2 ≤ X := by
    rw [hXeq]
    linarith
  have hY : 0 ≤ Y := by
    rw [hYeq]
    nlinarith [sq_nonneg r, sq_nonneg s]
  have hYbound : Y ≤ (X - 1) ^ 2 + 1 := by
    rw [hXeq, hYeq]
    have hrs : 0 ≤ (r - 1) * (s - 1) :=
      mul_nonneg (by linarith) (by linarith)
    have hrR : 0 ≤ (r + s - 1) * R := mul_nonneg (by linarith) hR
    have hRZ : 0 ≤ R ^ 2 - Z := sub_nonneg.2 hZR
    have hid : (r + s + R - 1) ^ 2 + 1 - (r ^ 2 + s ^ 2 + Z) =
        2 * ((r - 1) * (s - 1) + (r + s - 1) * R) + (R ^ 2 - Z) := by
      ring
    nlinarith
  have hsub := neg_menuCoeff_two_eq_sub ht hq ha
  change -menuCoeff t 2 q a = 1 / (1 + X) - 2 / (1 + Y) at hsub
  rw [hsub]
  exact (SafeAgents.Rough.Cap4.FiveCap.M8TwoSmaller.ratioBound_two_smaller_of_sum_sq_le
    (by linarith) hY hYbound).trans (normalized_neg_two_smaller_le_3627_50000 hX2)

/-- The sharpened joint exponent-two absolute-coefficient cap for menus of
cardinality at most five. -/
lemma sum_abs_menuCoeff_two_le_35881_25000 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 2 q a|) ≤ 35881 / 25000 := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 2 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬f a < 0
  change (∑ a ∈ t, |f a|) ≤ 35881 / 25000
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
  have hpnonempty : p.Nonempty := by
    refine ⟨a₀, ?_⟩
    exact Finset.mem_filter.2 ⟨ha₀, not_lt_of_ge ha₀0⟩
  have hsum_split : (∑ b ∈ n, f b) + (∑ b ∈ p, f b) = 1 := by
    calc
      (∑ b ∈ n, f b) + (∑ b ∈ p, f b) = ∑ b ∈ t, f b := by
        simpa only [n, p] using
          (Finset.sum_filter_add_sum_filter_not t (fun a => f a < 0) f)
      _ = 1 := hsum
  by_cases hp1 : p.card = 1
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hp1
    have hap : a ∈ p := by rw [ha]; simp
    have hat : a ∈ t := (Finset.mem_filter.1 hap).1
    have hsum_p : (∑ b ∈ p, f b) = f a := by rw [ha]; simp
    have hneg_sum : (∑ b ∈ n, -f b) = f a - 1 := by
      rw [Finset.sum_neg_distrib]
      linarith
    rw [habs, hneg_sum]
    have hfa : f a ≤ 28 / 23 := by
      dsimp [f]
      exact menuCoeff_two_le_28_23 ht hcard hq hat
    have hcap : 2 * (28 / 23 : ℝ) - 1 ≤ 35881 / 25000 := by norm_num
    linarith
  · have hp2 : 2 ≤ p.card := by
      have hp_pos : 0 < p.card := Finset.card_pos.2 hpnonempty
      omega
    have hncard : n.card ≤ 3 := by omega
    have hneg_sum : (∑ b ∈ n, -f b) ≤ (n.card : ℝ) * (3627 / 50000) := by
      calc
        (∑ b ∈ n, -f b) ≤ ∑ _b ∈ n, (3627 / 50000 : ℝ) := by
          apply sum_le_sum
          intro a ha
          have ha' := Finset.mem_filter.1 ha
          have hat : a ∈ t := ha'.1
          have hana : f a < 0 := ha'.2
          obtain ⟨b, hbp, c, hcp, hbc⟩ := Finset.one_lt_card.1 hp2
          have hb_t : b ∈ t := (Finset.mem_filter.1 hbp).1
          have hc_t : c ∈ t := (Finset.mem_filter.1 hcp).1
          have hb_nonneg : 0 ≤ f b := le_of_not_gt (Finset.mem_filter.1 hbp).2
          have hc_nonneg : 0 ≤ f c := le_of_not_gt (Finset.mem_filter.1 hcp).2
          have hba : b ≠ a := by
            intro h
            subst b
            exact (not_lt_of_ge hb_nonneg) hana
          have hca : c ≠ a := by
            intro h
            subst c
            exact (not_lt_of_ge hc_nonneg) hana
          have hbq : q b ≤ q a := by
            apply SafeAgents.Rough.Cap3.SignUpperM7.le_of_menuCoeff_two_neg_of_nonneg
              ht hq hat hb_t hana hb_nonneg
          have hcq : q c ≤ q a := by
            apply SafeAgents.Rough.Cap3.SignUpperM7.le_of_menuCoeff_two_neg_of_nonneg
              ht hq hat hc_t hana hc_nonneg
          exact neg_menuCoeff_two_le_3627_50000_of_two_smaller ht hq hat hb_t hc_t
            hba hca hbc hbq hcq
        _ = (n.card : ℝ) * (3627 / 50000) := by simp [nsmul_eq_mul]
    have hncardR : (n.card : ℝ) ≤ 3 := by exact_mod_cast hncard
    have hmul : (n.card : ℝ) * (3627 / 50000) ≤ 3 * (3627 / 50000) :=
      mul_le_mul_of_nonneg_right hncardR (by norm_num)
    rw [habs]
    have hcap : 1 + 2 * (3 * (3627 / 50000 : ℝ)) = 35881 / 25000 := by norm_num
    linarith

/-- The sharpened cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_five_two_35881_25000 :
    MenuMeanBound (Fin 5) 5 2 (35881 / 25000) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_35881_25000 ht hcard hq

/-- The sharpened cap uniformly over all action types. -/
lemma universalMenuBound_five_two_35881_25000 :
    UniversalMenuBound 5 2 (35881 / 25000) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_35881_25000 ht hcard hq

/-- The sharp budget-five exponent-two constant is at most `35881 / 25000`. -/
lemma sharpMenuConstant_five_two_le_35881_25000 :
    sharpMenuConstant 5 2 ≤ 35881 / 25000 :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_five_two_35881_25000

/-- Exact rational certificates for the improvement and the bracket against
the optimized five-entry witness. -/
lemma cap_35881_25000_certificates :
    (35881 / 25000 : ℝ) < 29 / 20 ∧
      29 / 20 - 35881 / 25000 = 369 / 25000 ∧
      (35881 / 25000 : ℝ) - 145071799 / 101351399 =
        9794572519 / 2533784975000 := by
  norm_num

/-- An exact rational bracket using the optimized five-entry lower witness. -/
lemma sharpMenuConstant_five_two_bracket_35881_25000 :
    (145071799 / 101351399 : ℝ) ≤ sharpMenuConstant 5 2 ∧
      sharpMenuConstant 5 2 ≤ 35881 / 25000 ∧
      (35881 / 25000 : ℝ) - 145071799 / 101351399 =
        9794572519 / 2533784975000 := by
  refine ⟨SafeAgents.Rough.Cap4.FiveTwoSeparationM7.witnessValue_le_sharpMenuConstant
    (by norm_num), sharpMenuConstant_five_two_le_35881_25000, ?_⟩
  norm_num

end SafeAgents.Rough.Cap4.FiveTwoTight

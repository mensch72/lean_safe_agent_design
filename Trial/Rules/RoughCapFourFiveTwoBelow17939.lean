import Trial.Rules.RoughCapFourFiveTwoTight

/-!
# A five-entry exponent-two cap below `35881 / 25000`

The negative two-smaller scalar envelope is sharpened from `3627 / 50000`
to `1813 / 25000` by an exact square-plus-linear certificate.  The existing
sign decomposition then gives the cap `17939 / 12500 = 1.43512`, exactly
`3 / 25000` below the previous cap.  The optimized five-entry witness gives
a matching exact rational lower bracket.
-/

namespace SafeAgents.Rough.Cap4.FiveTwoBelow.M10

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.NegativeBoundM9
open SafeAgents.Rough.Cap4.FiveTwoTight

/-- An exact square-plus-nonnegative-linear certificate for the negative
scalar envelope on `X ≥ 2`, improving `3627 / 50000` to `1813 / 25000`. -/
lemma normalized_neg_two_smaller_le_1813_25000 {X : ℝ} (hX : 2 ≤ X) :
    1 / (1 + X) - 2 / ((X - 1) ^ 2 + 2) ≤ 1813 / 25000 := by
  have hXden : 0 < 1 + X := by linarith
  have hYden : 0 < (X - 1) ^ 2 + 2 := by positivity
  have hden : 0 < (1 + X) * ((X - 1) ^ 2 + 2) := mul_pos hXden hYden
  have hg : 1 / (1 + X) - 2 / ((X - 1) ^ 2 + 2) =
      (X ^ 2 - 4 * X + 1) / ((1 + X) * ((X - 1) ^ 2 + 2)) := by
    field_simp [hXden.ne', hYden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hcert : 1813 * X ^ 3 - 26813 * X ^ 2 + 101813 * X - 19561 =
      (1813 * X - 230817 / 625) * (X - 4558 / 625) ^ 2 +
        (840421 / 390625 : ℝ) * (X - 2) + 20722953013 / 244140625 := by
    ring
  have hfac : 0 ≤ 1813 * X - 230817 / 625 := by linarith
  have hprod : 0 ≤ (1813 * X - 230817 / 625) * (X - 4558 / 625) ^ 2 :=
    mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ (840421 / 390625 : ℝ) * (X - 2) :=
    mul_nonneg (by norm_num) (by linarith)
  have hconst : (0 : ℝ) ≤ 20722953013 / 244140625 := by norm_num
  have hP : 0 ≤ 1813 * X ^ 3 - 26813 * X ^ 2 + 101813 * X - 19561 := by
    rw [hcert]
    linarith
  nlinarith

variable {A : Type} [DecidableEq A]

/-- If two other menu entries are no larger than the selected entry, the
negative part of its exponent-two coefficient is at most `1813 / 25000`. -/
lemma neg_menuCoeff_two_le_1813_25000_of_two_smaller {t : Finset A}
    (ht : t.Nonempty) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a b c : A}
    (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ t)
    (hba : b ≠ a) (hca : c ≠ a) (hbc : b ≠ c)
    (hbq : q b ≤ q a) (hcq : q c ≤ q a) :
    -menuCoeff t 2 q a ≤ 1813 / 25000 := by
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
    (by linarith) hY hYbound).trans (normalized_neg_two_smaller_le_1813_25000 hX2)


/-- The sharpened joint exponent-two absolute-coefficient cap for menus of
cardinality at most five. -/
lemma sum_abs_menuCoeff_two_le_17939_12500 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 2 q a|) ≤ 17939 / 12500 := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 2 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬f a < 0
  change (∑ a ∈ t, |f a|) ≤ 17939 / 12500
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
    have hcap : 2 * (28 / 23 : ℝ) - 1 ≤ 17939 / 12500 := by norm_num
    linarith
  · have hp2 : 2 ≤ p.card := by
      have hp_pos : 0 < p.card := Finset.card_pos.2 hpnonempty
      omega
    have hncard : n.card ≤ 3 := by omega
    have hneg_sum : (∑ b ∈ n, -f b) ≤ (n.card : ℝ) * (1813 / 25000) := by
      calc
        (∑ b ∈ n, -f b) ≤ ∑ _b ∈ n, (1813 / 25000 : ℝ) := by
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
          exact neg_menuCoeff_two_le_1813_25000_of_two_smaller ht hq hat hb_t hc_t
            hba hca hbc hbq hcq
        _ = (n.card : ℝ) * (1813 / 25000) := by simp [nsmul_eq_mul]
    have hncardR : (n.card : ℝ) ≤ 3 := by exact_mod_cast hncard
    have hmul : (n.card : ℝ) * (1813 / 25000) ≤ 3 * (1813 / 25000) :=
      mul_le_mul_of_nonneg_right hncardR (by norm_num)
    rw [habs]
    have hcap : 1 + 2 * (3 * (1813 / 25000 : ℝ)) = 17939 / 12500 := by norm_num
    linarith


/-- The improved cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_five_two_17939_12500 :
    MenuMeanBound (Fin 5) 5 2 (17939 / 12500) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_17939_12500 ht hcard hq

/-- The improved cap uniformly over all action types. -/
lemma universalMenuBound_five_two_17939_12500 :
    UniversalMenuBound 5 2 (17939 / 12500) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_17939_12500 ht hcard hq

/-- The sharp budget-five exponent-two constant is at most `17939 / 12500`. -/
lemma sharpMenuConstant_five_two_le_17939_12500 :
    sharpMenuConstant 5 2 ≤ 17939 / 12500 :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_five_two_17939_12500

/-- The new sharp-constant cap is strictly below the previous cap. -/
lemma sharpMenuConstant_five_two_lt_35881_25000 :
    sharpMenuConstant 5 2 < 35881 / 25000 :=
  sharpMenuConstant_five_two_le_17939_12500.trans_lt (by norm_num)

/-- Exact rational certificates for the cap improvement and the witness bracket. -/
lemma cap_17939_12500_certificates :
    (17939 / 12500 : ℝ) < 35881 / 25000 ∧
      (35881 / 25000 : ℝ) - 17939 / 12500 = 3 / 25000 ∧
      (17939 / 12500 : ℝ) - 145071799 / 101351399 =
        4745259161 / 1266892487500 := by
  norm_num

/-- An exact rational bracket using the optimized five-entry lower witness. -/
lemma sharpMenuConstant_five_two_bracket_17939_12500 :
    (145071799 / 101351399 : ℝ) ≤ sharpMenuConstant 5 2 ∧
      sharpMenuConstant 5 2 ≤ 17939 / 12500 ∧
      (17939 / 12500 : ℝ) - 145071799 / 101351399 =
        4745259161 / 1266892487500 := by
  refine ⟨SafeAgents.Rough.Cap4.FiveTwoSeparationM7.witnessValue_le_sharpMenuConstant
    (by norm_num), sharpMenuConstant_five_two_le_17939_12500, ?_⟩
  norm_num

end SafeAgents.Rough.Cap4.FiveTwoBelow.M10

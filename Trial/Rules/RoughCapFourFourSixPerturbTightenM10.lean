import Trial.Rules.RoughCapFourFourSixSharpScalarM2

/-!
# Four-action exponent six: a tightened rational perturbation of the sharp scalar cap

This file keeps the proved tangent majorant in
`RoughCapFourFourSixSharpScalarM2` and perturbs its two constants by
`113 / 20000000` in opposite directions.  The additional sixth-power term is
nonnegative on `z ≥ 6 / 5`, and the denominator comparison retains positive
rational slack.  The resulting two-negative cap is
`12799661 / 60000000`, so the absolute-coefficient cap is
`42799661 / 30000000 = 107 / 75 - 113 / 10000000`.
This strictly improves the preceding `2139997 / 1500000` cap by
`93 / 10000000`.  This is an explicit upper bound, not a claim of optimality.
-/

namespace SafeAgents.Rough.Cap4.FourFourSixPerturbTightenM10

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FourFourSixGlobalMajorant.M8
open SafeAgents.Rough.Cap4.FourFourSixTightenM6

set_option maxHeartbeats 4000000

/-- The perturbed two-negative scalar cap. -/
noncomputable def newTwoNegCapPerturbTightenM10 : ℝ := 12799661 / 60000000

/-- The resulting four-action absolute-coefficient cap. -/
noncomputable def newAbsCapPerturbTightenM10 : ℝ := 42799661 / 30000000

/-- The perturbed one-variable polynomial certificate. -/
lemma fourth_ratio_keyPoly_perturbTightenM10 {z : ℝ} (hz : 6 / 5 ≤ z) :
    0 ≤ (37254765368869678441 / 329625531068640000000 : ℝ) * z ^ 6 -
      5 * z + 6 + 12799661 / 60000000 := by
  have hold :=
    SafeAgents.Rough.Cap4.FourFourSixSharpScalarM2.fourth_ratio_keyPoly_sharpM2 hz
  have hz6 : (6 / 5 : ℝ) ^ 6 ≤ z ^ 6 := by gcongr
  have hδ : 0 ≤ (113 / 20000000 : ℝ) * z ^ 6 - 113 / 20000000 := by
    have hmul := mul_le_mul_of_nonneg_left hz6
      (by norm_num : (0 : ℝ) ≤ 113 / 20000000)
    norm_num at hmul
    linarith
  have hid :
      (37254765368869678441 / 329625531068640000000 : ℝ) * z ^ 6 -
          5 * z + 6 + 12799661 / 60000000 =
        ((476837158203125 / 4219206797678592 : ℝ) * z ^ 6 -
          5 * z + 6 + 16 / 75) +
        ((113 / 20000000 : ℝ) * z ^ 6 - 113 / 20000000) := by
    ring
  rw [hid]
  exact add_nonneg hold hδ

lemma two_neg_ratio_with_fourth_entry_le_perturbTightenM10 {x y r : ℝ}
    (hx : 6 / 5 ≤ x) (hy : 6 / 5 ≤ y) (hr0 : 0 < r) (hr : r ≤ 8 / 5) :
    ((5 * x - 6) / x ^ 6 + (5 * y - 6) / y ^ 6) /
        (1 + 1 / x ^ 6 + 1 / y ^ 6 + 1 / r ^ 6) ≤ newTwoNegCapPerturbTightenM10 := by
  let C : ℝ := 12799661 / 60000000
  let m : ℝ := 37254765368869678441 / 329625531068640000000
  let E : ℝ := 1 + 1 / x ^ 6 + 1 / y ^ 6 + 1 / r ^ 6
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hx6 : 0 < x ^ 6 := by positivity
  have hy6 : 0 < y ^ 6 := by positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hxpoly := fourth_ratio_keyPoly_perturbTightenM10 hx
  have hypoly := fourth_ratio_keyPoly_perturbTightenM10 hy
  have hboundx : (5 * x - 6) / x ^ 6 ≤ m + C / x ^ 6 := by
    have hEq : m + C / x ^ 6 - (5 * x - 6) / x ^ 6 =
        (m * x ^ 6 - 5 * x + 6 + C) / x ^ 6 := by
      dsimp [C, m]
      field_simp [hx6.ne']
      ring
    have hnonneg : 0 ≤ m + C / x ^ 6 - (5 * x - 6) / x ^ 6 := by
      rw [hEq]
      exact div_nonneg hxpoly hx6.le
    linarith
  have hboundy : (5 * y - 6) / y ^ 6 ≤ m + C / y ^ 6 := by
    have hEq : m + C / y ^ 6 - (5 * y - 6) / y ^ 6 =
        (m * y ^ 6 - 5 * y + 6 + C) / y ^ 6 := by
      dsimp [C, m]
      field_simp [hy6.ne']
      ring
    have hnonneg : 0 ≤ m + C / y ^ 6 - (5 * y - 6) / y ^ 6 := by
      rw [hEq]
      exact div_nonneg hypoly hy6.le
    linarith
  have hsum : (5 * x - 6) / x ^ 6 + (5 * y - 6) / y ^ 6 ≤
      2 * m + C * (1 / x ^ 6 + 1 / y ^ 6) := by
    calc
      (5 * x - 6) / x ^ 6 + (5 * y - 6) / y ^ 6
          ≤ (m + C / x ^ 6) + (m + C / y ^ 6) := add_le_add hboundx hboundy
      _ = 2 * m + C * (1 / x ^ 6 + 1 / y ^ 6) := by ring
  have h2m : 2 * m ≤ C * (1 + (5 / 8 : ℝ) ^ 6) := by
    dsimp [C, m]
    norm_num
  have hr6 : r ^ 6 ≤ (8 / 5 : ℝ) ^ 6 := by gcongr
  have hrinv : (5 / 8 : ℝ) ^ 6 ≤ 1 / r ^ 6 := by
    have hbase : (5 / 8 : ℝ) ^ 6 = 1 / (8 / 5 : ℝ) ^ 6 := by norm_num
    rw [hbase]
    exact one_div_le_one_div_of_le (pow_pos hr0 6) hr6
  have hCnonneg : 0 ≤ C := by norm_num [C]
  have hCE : 2 * m + C * (1 / x ^ 6 + 1 / y ^ 6) ≤ C * E := by
    have h1 : 2 * m + C * (1 / x ^ 6 + 1 / y ^ 6) ≤
        C * (1 + (5 / 8 : ℝ) ^ 6) + C * (1 / x ^ 6 + 1 / y ^ 6) := by
      linarith
    have h2 : C * (1 + (5 / 8 : ℝ) ^ 6) + C * (1 / x ^ 6 + 1 / y ^ 6) ≤
        C * (1 + 1 / r ^ 6) + C * (1 / x ^ 6 + 1 / y ^ 6) := by
      have hmul := mul_le_mul_of_nonneg_left hrinv hCnonneg
      linarith
    have h3 : C * (1 + 1 / r ^ 6) + C * (1 / x ^ 6 + 1 / y ^ 6) = C * E := by
      dsimp [E]
      ring
    linarith
  have hgoal : ((5 * x - 6) / x ^ 6 + (5 * y - 6) / y ^ 6) / E ≤ C := by
    rw [div_le_iff₀ hE]
    exact hsum.trans hCE
  simpa [C, E, newTwoNegCapPerturbTightenM10] using hgoal

variable {A : Type} [DecidableEq A]

lemma neg_sum_two_menuCoeff_six_le_perturbTightenM10 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a)
    {a₀ : A} (ha₀ : a₀ ∈ t) (hmin : ∀ b ∈ t, q a₀ ≤ q b)
    {a b c : A} (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ t)
    (hab : a ≠ b) (hc0 : c ≠ a₀)
    (hfa : menuCoeff t 6 q a < 0) (hfb : menuCoeff t 6 q b < 0)
    (hfc : 0 ≤ menuCoeff t 6 q c) :
    -menuCoeff t 6 q a - menuCoeff t 6 q b ≤ newTwoNegCapPerturbTightenM10 := by
  classical
  let x : ℝ := q a / q a₀
  let y : ℝ := q b / q a₀
  let r : ℝ := q c / q a₀
  obtain ⟨hxa, hbounda⟩ :=
    neg_menuCoeff_six_le_ratio_bound_m6 ht hq ha₀ hmin ha hfa
  obtain ⟨hyb, hboundb⟩ :=
    neg_menuCoeff_six_le_ratio_bound_m6 ht hq ha₀ hmin hb hfb
  have hq0 : 0 < q a₀ := hq a₀ ha₀
  have hxpos : 0 < x := by dsimp [x]; exact div_pos (hq a ha) hq0
  have hypos : 0 < y := by dsimp [y]; exact div_pos (hq b hb) hq0
  have hrpos : 0 < r := by dsimp [r]; exact div_pos (hq c hc) hq0
  have ha_ne : a ≠ a₀ := by
    intro h
    subst a
    rw [div_self hq0.ne'] at hxa
    norm_num at hxa
  have hb_ne : b ≠ a₀ := by
    intro h
    subst b
    rw [div_self hq0.ne'] at hyb
    norm_num at hyb
  have ha0_ne : a₀ ≠ a := Ne.symm ha_ne
  have hb0_ne : a₀ ≠ b := Ne.symm hb_ne
  have hc0_ne : a₀ ≠ c := Ne.symm hc0
  have hne_of_neg_nonneg {u v : A} (hu : menuCoeff t 6 q u < 0)
      (hv : 0 ≤ menuCoeff t 6 q v) : v ≠ u := by
    intro h
    subst v
    exact (not_lt_of_ge hv) hu
  have hca : c ≠ a := hne_of_neg_nonneg hfa hfc
  have hcb : c ≠ b := hne_of_neg_nonneg hfb hfc
  have hr85 : r ≤ 8 / 5 := SafeAgents.Rough.Cap4.FourFourSixFourthRatioPrecisionTightenM9.fourth_ratio_le_eight_fifths ht hcard hq ha₀ hmin
    ha hb hc ha_ne hb_ne hc0 hab (Ne.symm hca) (Ne.symm hcb) hfa hfb hfc
  let Z₆ : ℝ := ∑ d ∈ t, q d ^ (-6 : ℝ)
  have hZ₆pos : 0 < Z₆ := by
    dsimp [Z₆]
    exact sum_pos (fun d hd => Real.rpow_pos_of_pos (hq d hd) _) ht
  let M : ℝ := q a₀ ^ (-6 : ℝ) + q a ^ (-6 : ℝ) +
    q b ^ (-6 : ℝ) + q c ^ (-6 : ℝ)
  have hMpos : 0 < M := by
    dsimp [M]
    have h1 : 0 < q a₀ ^ (-6 : ℝ) := Real.rpow_pos_of_pos hq0 _
    have h2 : 0 < q a ^ (-6 : ℝ) := Real.rpow_pos_of_pos (hq a ha) _
    have h3 : 0 < q b ^ (-6 : ℝ) := Real.rpow_pos_of_pos (hq b hb) _
    have h4 : 0 < q c ^ (-6 : ℝ) := Real.rpow_pos_of_pos (hq c hc) _
    positivity
  have hMle : M ≤ Z₆ := by
    have hsubset : ({a₀, a, b, c} : Finset A) ⊆ t := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact ha₀
      · exact ha
      · exact hb
      · exact hc
    have h := Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun d hd _ => (Real.rpow_pos_of_pos (hq d hd) (-6 : ℝ)).le)
    have hval : (∑ d ∈ ({a₀, a, b, c} : Finset A), q d ^ (-6 : ℝ)) =
        q a₀ ^ (-6 : ℝ) + q a ^ (-6 : ℝ) + q b ^ (-6 : ℝ) + q c ^ (-6 : ℝ) := by
      rw [Finset.sum_insert (by simp [ha0_ne, hb0_ne, hc0_ne]),
        Finset.sum_insert (by simp [hab, Ne.symm hca]),
        Finset.sum_insert (by simp [Ne.symm hcb]), Finset.sum_singleton]
      ring
    rw [hval] at h
    exact h
  have hwa : q a ^ (-6 : ℝ) / Z₆ ≤ q a ^ (-6 : ℝ) / M :=
    div_le_div_of_nonneg_left (Real.rpow_nonneg (hq a ha).le (-6 : ℝ)) hMpos hMle
  have hwb : q b ^ (-6 : ℝ) / Z₆ ≤ q b ^ (-6 : ℝ) / M :=
    div_le_div_of_nonneg_left (Real.rpow_nonneg (hq b hb).le (-6 : ℝ)) hMpos hMle
  have hstep1 : -menuCoeff t 6 q a - menuCoeff t 6 q b ≤
      (q a ^ (-6 : ℝ) / Z₆) * (5 * x - 6) +
        (q b ^ (-6 : ℝ) / Z₆) * (5 * y - 6) := by
    have hadd := add_le_add hbounda hboundb
    dsimp [x, y]
    linarith
  have hstep2 : (q a ^ (-6 : ℝ) / Z₆) * (5 * x - 6) +
        (q b ^ (-6 : ℝ) / Z₆) * (5 * y - 6) ≤
      (q a ^ (-6 : ℝ) / M) * (5 * x - 6) +
        (q b ^ (-6 : ℝ) / M) * (5 * y - 6) := by
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right hwa (by linarith)
    · exact mul_le_mul_of_nonneg_right hwb (by linarith)
  have hqd_a : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hq0.ne']
  have hqd_b : q b = q a₀ * y := by
    dsimp [y]
    field_simp [hq0.ne']
  have hqd_c : q c = q a₀ * r := by
    dsimp [r]
    field_simp [hq0.ne']
  have hqa : q a ^ (-6 : ℝ) = q a₀ ^ (-6 : ℝ) * x ^ (-6 : ℝ) := by
    rw [hqd_a, Real.mul_rpow hq0.le hxpos.le]
  have hqb : q b ^ (-6 : ℝ) = q a₀ ^ (-6 : ℝ) * y ^ (-6 : ℝ) := by
    rw [hqd_b, Real.mul_rpow hq0.le hypos.le]
  have hqc : q c ^ (-6 : ℝ) = q a₀ ^ (-6 : ℝ) * r ^ (-6 : ℝ) := by
    rw [hqd_c, Real.mul_rpow hq0.le hrpos.le]
  have hMform : M = q a₀ ^ (-6 : ℝ) *
      (1 + x ^ (-6 : ℝ) + y ^ (-6 : ℝ) + r ^ (-6 : ℝ)) := by
    dsimp [M]
    rw [hqa, hqb, hqc]
    ring
  have hxneg : x ^ (-6 : ℝ) = (x ^ (6 : ℕ))⁻¹ := by
    rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hxpos.le,
      Real.rpow_natCast]
  have hyneg : y ^ (-6 : ℝ) = (y ^ (6 : ℕ))⁻¹ := by
    rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hypos.le,
      Real.rpow_natCast]
  have hrneg : r ^ (-6 : ℝ) = (r ^ (6 : ℕ))⁻¹ := by
    rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hrpos.le,
      Real.rpow_natCast]
  have hfinal : (q a ^ (-6 : ℝ) / M) * (5 * x - 6) +
        (q b ^ (-6 : ℝ) / M) * (5 * y - 6) ≤ newTwoNegCapPerturbTightenM10 := by
    have hExpr : (q a ^ (-6 : ℝ) / M) * (5 * x - 6) +
          (q b ^ (-6 : ℝ) / M) * (5 * y - 6) =
        ((5 * x - 6) / x ^ 6 + (5 * y - 6) / y ^ 6) /
          (1 + 1 / x ^ 6 + 1 / y ^ 6 + 1 / r ^ 6) := by
      rw [hMform, hqa, hqb, hxneg, hyneg, hrneg]
      have hq0pow : q a₀ ^ (-6 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hq0 _).ne'
      have hx6 : (x ^ (6 : ℕ)) ≠ 0 := pow_ne_zero 6 hxpos.ne'
      have hy6 : (y ^ (6 : ℕ)) ≠ 0 := pow_ne_zero 6 hypos.ne'
      have hr6 : (r ^ (6 : ℕ)) ≠ 0 := pow_ne_zero 6 hrpos.ne'
      field_simp [hq0pow, hx6, hy6, hr6]
    rw [hExpr]
    exact two_neg_ratio_with_fourth_entry_le_perturbTightenM10 hxa hyb hrpos hr85
  linarith

lemma sum_abs_menuCoeff_six_le_newAbsCap_perturbTightenM10 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 6 q a|) ≤ newAbsCapPerturbTightenM10 := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 6 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  have hf : ∀ a ∈ t, f a = menuCoeff t 6 q a := by
    intro a _
    rfl
  have hp_mem : ∀ a ∈ p, a ∈ t ∧ 0 ≤ f a := by
    intro a ha
    have ha' := Finset.mem_filter.1 ha
    exact ⟨ha'.1, le_of_not_gt ha'.2⟩
  change (∑ a ∈ t, |f a|) ≤ newAbsCapPerturbTightenM10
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
    have hfa : f a ≤ positiveCapTightM6 := by
      dsimp [f]
      exact menuCoeff_six_le_positiveCap_m6 ht hcard hq hat
    have hcap : 2 * positiveCapTightM6 - 1 ≤ newAbsCapPerturbTightenM10 := by
      norm_num [positiveCapTightM6, newAbsCapPerturbTightenM10]
    linarith
  · have hp2 : 2 ≤ p.card := by omega
    have hn_le : n.card ≤ 2 := by omega
    obtain ⟨am, ham, hmin⟩ := Finset.exists_min_image t q ht
    by_cases hn2 : n.card = 2
    · obtain ⟨a, b, hab, hn_eq⟩ := Finset.card_eq_two.mp hn2
      have ha_n : a ∈ n := by rw [hn_eq]; simp
      have hb_n : b ∈ n := by rw [hn_eq]; simp
      have ha_f : f a < 0 := (Finset.mem_filter.1 ha_n).2
      have hb_f : f b < 0 := (Finset.mem_filter.1 hb_n).2
      have ha_t : a ∈ t := (Finset.mem_filter.1 ha_n).1
      have hb_t : b ∈ t := (Finset.mem_filter.1 hb_n).1
      have hsum_n : (∑ c ∈ n, -f c) = -f a - f b := by
        rw [hn_eq, Finset.sum_pair hab]
        ring
      have hp2card : p.card = 2 := by omega
      have hamp : am ∈ p := by
        by_contra hnot
        have hamneg : f am < 0 := by
          by_contra! hnonneg
          exact hnot (Finset.mem_filter.2 ⟨ham, not_lt_of_ge hnonneg⟩)
        have hamneg' : menuCoeff t 6 q am < 0 := by
          simpa only [hf am ham] using hamneg
        obtain ⟨hamratio, _⟩ :=
          neg_menuCoeff_six_le_ratio_bound_m6 ht hq ham hmin ham hamneg'
        rw [div_self (hq am ham).ne'] at hamratio
        norm_num at hamratio
      obtain ⟨c, d, hcd, hp_eq⟩ := Finset.card_eq_two.1 hp2card
      have hamcd : am = c ∨ am = d := by
        rw [hp_eq] at hamp
        simpa using hamp
      have hneg_two : (∑ c ∈ n, -f c) ≤ newTwoNegCapPerturbTightenM10 := by
        rw [hsum_n, hf a ha_t, hf b hb_t]
        have ha_f' : menuCoeff t 6 q a < 0 := by
          simpa only [hf a ha_t] using ha_f
        have hb_f' : menuCoeff t 6 q b < 0 := by
          simpa only [hf b hb_t] using hb_f
        rcases hamcd with hamc | hamd
        · subst c
          have hd_p : d ∈ p := by rw [hp_eq]; simp
          have hd_t : d ∈ t := (hp_mem d hd_p).1
          have hd_f : 0 ≤ menuCoeff t 6 q d := by
            simpa only [hf d hd_t] using (hp_mem d hd_p).2
          exact neg_sum_two_menuCoeff_six_le_perturbTightenM10 ht hcard hq ham hmin
            ha_t hb_t hd_t hab (Ne.symm hcd) ha_f' hb_f' hd_f
        · subst d
          have hc_p : c ∈ p := by rw [hp_eq]; simp
          have hc_t : c ∈ t := (hp_mem c hc_p).1
          have hc_f : 0 ≤ menuCoeff t 6 q c := by
            simpa only [hf c hc_t] using (hp_mem c hc_p).2
          exact neg_sum_two_menuCoeff_six_le_perturbTightenM10 ht hcard hq ham hmin
            ha_t hb_t hc_t hab hcd ha_f' hb_f' hc_f
      rw [habs]
      have hcap : 1 + 2 * newTwoNegCapPerturbTightenM10 ≤ newAbsCapPerturbTightenM10 := by
        norm_num [newTwoNegCapPerturbTightenM10, newAbsCapPerturbTightenM10]
      linarith
    · have hn_le1 : n.card ≤ 1 := by omega
      have hneg_sum : (∑ b ∈ n, -f b) ≤ (n.card : ℝ) * negativeCapTightM6 := by
        calc
          (∑ b ∈ n, -f b) ≤ ∑ _b ∈ n, negativeCapTightM6 := by
            apply sum_le_sum
            intro b hb
            have hb' := Finset.mem_filter.1 hb
            dsimp [f]
            exact neg_menuCoeff_six_le_negativeCap_m6 ht hq ham hmin hb'.1
          _ = (n.card : ℝ) * negativeCapTightM6 := by simp [nsmul_eq_mul]
      have hncardR : (n.card : ℝ) ≤ 1 := by exact_mod_cast hn_le1
      have hB : 0 ≤ negativeCapTightM6 := by norm_num [negativeCapTightM6]
      have hmul : (n.card : ℝ) * negativeCapTightM6 ≤ 1 * negativeCapTightM6 :=
        mul_le_mul_of_nonneg_right hncardR hB
      rw [habs]
      have hcap : 1 + 2 * (1 * negativeCapTightM6) ≤ newAbsCapPerturbTightenM10 := by
        norm_num [negativeCapTightM6, newAbsCapPerturbTightenM10]
      linarith





/-! The tightened cap as a canonical four-action menu bound. -/
lemma menuMeanBound_fin_four_six_newAbsCap_perturbTightenM10 :
    MenuMeanBound (Fin 4) 4 6 newAbsCapPerturbTightenM10 := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_newAbsCap_perturbTightenM10 ht hcard hq

/-- Explicit-fraction form of the tightened finite menu cap. -/
lemma menuMeanBound_fin_four_six_42799661_30000000 :
    MenuMeanBound (Fin 4) 4 6 (42799661 / 30000000) := by
  change MenuMeanBound (Fin 4) 4 6 newAbsCapPerturbTightenM10
  exact menuMeanBound_fin_four_six_newAbsCap_perturbTightenM10

/-- The tightened cap uniformly over all action types. -/
lemma universalMenuBound_four_six_newAbsCap_perturbTightenM10 :
    UniversalMenuBound 4 6 newAbsCapPerturbTightenM10 := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_newAbsCap_perturbTightenM10 ht hcard hq

/-- Upper bound for the four-action exponent-six sharp constant. -/
lemma sharpMenuConstant_four_six_le_newAbsCap_perturbTightenM10 :
    sharpMenuConstant 4 6 ≤ newAbsCapPerturbTightenM10 :=
  sharpMenuConstant_le_of_bound (by norm_num)
    universalMenuBound_four_six_newAbsCap_perturbTightenM10

/-- Explicit rational upper bound for the sharp constant. -/
lemma sharpMenuConstant_four_six_le_42799661_30000000 :
    sharpMenuConstant 4 6 ≤ (42799661 / 30000000 : ℝ) := by
  change sharpMenuConstant 4 6 ≤ newAbsCapPerturbTightenM10
  exact sharpMenuConstant_four_six_le_newAbsCap_perturbTightenM10

/-- The tightened cap strictly improves the preceding perturbation cap. -/
lemma newAbsCapPerturbTightenM10_lt_perturbM9 :
    newAbsCapPerturbTightenM10 < (2139997 / 1500000 : ℝ) := by
  norm_num [newAbsCapPerturbTightenM10]

/-- Exact decrease from the preceding perturbation cap. -/
lemma perturbM9_cap_sub_newAbsCapPerturbTightenM10 :
    (2139997 / 1500000 : ℝ) - newAbsCapPerturbTightenM10 = 93 / 10000000 := by
  norm_num [newAbsCapPerturbTightenM10]

/-- The sharp constant is strictly below the preceding perturbation cap. -/
lemma sharpMenuConstant_four_six_lt_perturbM9 :
    sharpMenuConstant 4 6 < (2139997 / 1500000 : ℝ) :=
  sharpMenuConstant_four_six_le_42799661_30000000.trans_lt
    newAbsCapPerturbTightenM10_lt_perturbM9

/-- The tightened cap also remains strictly below `107 / 75`. -/
lemma newAbsCapPerturbTightenM10_lt_107_75 :
    newAbsCapPerturbTightenM10 < (107 / 75 : ℝ) := by
  norm_num [newAbsCapPerturbTightenM10]

/-- Exact decrease from `107 / 75`. -/
lemma cap_107_75_sub_newAbsCapPerturbTightenM10 :
    (107 / 75 : ℝ) - newAbsCapPerturbTightenM10 = 113 / 10000000 := by
  norm_num [newAbsCapPerturbTightenM10]

/-- Rational bracket with the tightened upper endpoint. -/
theorem sharpMenuConstant_four_six_bracket_rational_perturbTightenM10 :
    (7092442201565119 / 5000000000000000 : ℝ) ≤ sharpMenuConstant 4 6 ∧
      sharpMenuConstant 4 6 ≤ (42799661 / 30000000 : ℝ) := by
  constructor
  · exact SafeAgents.Rough.Cap4.FourFourSixTighterM2.shortWitnessLower_le_sharpMenuConstant_tighterM2
  · exact sharpMenuConstant_four_six_le_42799661_30000000

/-- Width of the tightened rational bracket. -/
lemma sharpMenuConstant_four_six_bracket_width_perturbTightenM10 :
    (42799661 / 30000000 : ℝ) - 7092442201565119 / 5000000000000000 =
      122503895304643 / 15000000000000000 := by
  norm_num

end SafeAgents.Rough.Cap4.FourFourSixPerturbTightenM10

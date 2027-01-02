import Trial.Rules.RoughCapFourFourSixCF18M9

/-!
# Four-action exponent six: rebalance the fourth-entry denominator certificate

The CF18 two-negative estimate keeps only the minimum and the two negative
entries.  In the two-positive/two-negative case there is a fourth entry.  Its
nonnegative sign bounds its minimum-scaled ratio by `5`, so its contribution
to the sixth-power normalizer is at least `1 / 5 ^ 6`.  Retaining that term
and rebalancing the resulting rational denominator inequality lowers the
two-negative cap to `22407737 / 100000000` and the absolute cap to
`72407737 / 50000000`, strictly below the preceding fourth-entry cap.
-/

namespace SafeAgents.Rough.Cap4.FourFourSixDenominatorRebalanceM9

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FourFourSixGlobalMajorant.M8
open SafeAgents.Rough.Cap4.FourFourSixTightenM6

/-- The preceding CF18 two-negative scalar cap. -/
noncomputable def cf18TwoNegCap : ℝ :=
  650009193404267298255061659653402894527303832155431405 /
    2900713697064167089819566031070341800331656953632357024

/-- A short rational cap after retaining the fourth normalizer term. -/
noncomputable def fourthEntryTwoNegCap : ℝ := 22407737 / 100000000

/-- The resulting four-action absolute-coefficient cap. -/
noncomputable def fourthEntryAbsCap : ℝ := 72407737 / 50000000

/-- Upper bound for `1 + x⁻⁶ + y⁻⁶` when `x,y ≥ 6/5`. -/
noncomputable def denominatorMax : ℝ := 38953 / 23328

/-- The guaranteed fourth-entry contribution `1 / 5 ^ 6`. -/
noncomputable def extraDenominator : ℝ := 1 / 15625

lemma two_neg_ratio_with_fourth_entry_le {x y r : ℝ}
    (hx : 6 / 5 ≤ x) (hy : 6 / 5 ≤ y) (hr0 : 0 < r) (hr : r < 5) :
    ((5 * x - 6) / x ^ 6 + (5 * y - 6) / y ^ 6) /
        (1 + 1 / x ^ 6 + 1 / y ^ 6 + 1 / r ^ 6) ≤ fourthEntryTwoNegCap := by
  let N : ℝ := (5 * x - 6) / x ^ 6 + (5 * y - 6) / y ^ 6
  let D : ℝ := 1 + 1 / x ^ 6 + 1 / y ^ 6
  let E : ℝ := D + 1 / r ^ 6
  change N / E ≤ fourthEntryTwoNegCap
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hD : 0 < D := by dsimp [D]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hCold : N / D ≤ cf18TwoNegCap := by
    dsimp [N, D, cf18TwoNegCap]
    exact SafeAgents.Rough.Cap4.FourFourSixCF18M9.two_neg_ratio_le_cf18M9 hx hy
  have hNcap : N ≤ cf18TwoNegCap * D := (div_le_iff₀ hD).1 hCold
  have hx6 : (6 / 5 : ℝ) ^ 6 ≤ x ^ 6 := by gcongr
  have hy6 : (6 / 5 : ℝ) ^ 6 ≤ y ^ 6 := by gcongr
  have hxinv : 1 / x ^ 6 ≤ (5 / 6 : ℝ) ^ 6 := by
    have h := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (6 / 5) ^ 6) hx6
    convert h using 1 <;> norm_num
  have hyinv : 1 / y ^ 6 ≤ (5 / 6 : ℝ) ^ 6 := by
    have h := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (6 / 5) ^ 6) hy6
    convert h using 1 <;> norm_num
  have hDmax : D ≤ denominatorMax := by
    have hnorm : 1 + 2 * (5 / 6 : ℝ) ^ 6 = denominatorMax := by
      norm_num [denominatorMax]
    dsimp [D]
    linarith
  have hr6 : r ^ 6 ≤ (5 : ℝ) ^ 6 := by gcongr
  have hrinv : 1 / (5 : ℝ) ^ 6 ≤ 1 / r ^ 6 :=
    one_div_le_one_div_of_le (pow_pos hr0 _) hr6
  have hextra : extraDenominator ≤ 1 / r ^ 6 := by
    simpa only [extraDenominator, one_div, show (5 : ℝ) ^ 6 = 15625 by norm_num] using hrinv
  have hDE : D + extraDenominator ≤ E := by dsimp [E]; linarith
  have hdiff : 0 ≤ cf18TwoNegCap - fourthEntryTwoNegCap := by
    norm_num [cf18TwoNegCap, fourthEntryTwoNegCap]
  have hprod : (cf18TwoNegCap - fourthEntryTwoNegCap) * D ≤
      (cf18TwoNegCap - fourthEntryTwoNegCap) * denominatorMax :=
    mul_le_mul_of_nonneg_left hDmax hdiff
  have hkey : (cf18TwoNegCap - fourthEntryTwoNegCap) * denominatorMax ≤
      fourthEntryTwoNegCap * extraDenominator := by
    norm_num [cf18TwoNegCap, fourthEntryTwoNegCap, denominatorMax, extraDenominator]
  have hmiddle : cf18TwoNegCap * D ≤
      fourthEntryTwoNegCap * (D + extraDenominator) := by
    nlinarith [hprod, hkey]
  have hEl : fourthEntryTwoNegCap * (D + extraDenominator) ≤
      fourthEntryTwoNegCap * E :=
    mul_le_mul_of_nonneg_left hDE (by norm_num [fourthEntryTwoNegCap])
  apply (div_le_iff₀ hE).2
  exact hNcap.trans (hmiddle.trans hEl)

variable {A : Type} [DecidableEq A]

/-- A nonnegative fourth coefficient on at most four actions has
minimum-scaled ratio below `5`. -/
lemma ratio_lt_five_of_nonneg_of_card_le_four {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a)
    {a₀ : A} (ha₀ : a₀ ∈ t) (hmin : ∀ b ∈ t, q a₀ ≤ q b)
    {c : A} (hc : c ∈ t) (hfc : 0 ≤ menuCoeff t 6 q c) :
    q c / q a₀ < 5 := by
  let Z₅ : ℝ := ∑ b ∈ t, q b ^ (-5 : ℝ)
  let Z₆ : ℝ := ∑ b ∈ t, q b ^ (-6 : ℝ)
  let μ : ℝ := Z₅ / Z₆
  have hZ₅ : 0 < Z₅ := by
    dsimp [Z₅]
    exact sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₆ : 0 < Z₆ := by
    dsimp [Z₆]
    exact sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hμ : 0 < μ := div_pos hZ₅ hZ₆
  have hm : 0 < q a₀ := hq a₀ ha₀
  have hcoeff : menuCoeff t 6 q c =
      (q c ^ (-6 : ℝ) / Z₆) * (6 - 5 * q c / μ) := by
    dsimp [μ, Z₅, Z₆]
    exact SafeAgents.Rough.Cap3.BelowCardSix.M9.menuCoeff_six_eq_ratio ht hq hc
  have hweight : 0 < q c ^ (-6 : ℝ) / Z₆ :=
    div_pos (Real.rpow_pos_of_pos (hq c hc) _) hZ₆
  have hbracket : 0 ≤ 6 - 5 * q c / μ := by
    by_contra! h
    have hneg : menuCoeff t 6 q c < 0 := by
      rw [hcoeff]
      exact mul_neg_of_pos_of_neg hweight h
    linarith
  have hqμ : q c ≤ (6 / 5 : ℝ) * μ := by
    have hdiv : 5 * q c / μ ≤ 6 := by linarith
    have hmul := (div_le_iff₀ hμ).1 hdiv
    linarith
  have hZ₅upper : Z₅ ≤ 4 * q a₀ ^ (-5 : ℝ) := by
    calc
      Z₅ ≤ t.card • q a₀ ^ (-5 : ℝ) := by
        dsimp [Z₅]
        apply Finset.sum_le_card_nsmul
        intro b hb
        exact Real.rpow_le_rpow_of_nonpos (hq a₀ ha₀) (hmin b hb) (by norm_num)
      _ ≤ 4 * q a₀ ^ (-5 : ℝ) := by
        rw [nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hm.le _)
        exact_mod_cast hcard
  have hZ₆lower : q a₀ ^ (-6 : ℝ) ≤ Z₆ := by
    dsimp [Z₆]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hμupper : μ ≤ 4 * q a₀ := by
    have hdiv : Z₅ / Z₆ ≤ (4 * q a₀ ^ (-5 : ℝ)) / (q a₀ ^ (-6 : ℝ)) :=
      div_le_div₀ (by positivity) hZ₅upper (Real.rpow_pos_of_pos hm _) hZ₆lower
    have hratio : (4 * q a₀ ^ (-5 : ℝ)) / (q a₀ ^ (-6 : ℝ)) = 4 * q a₀ := by
      rw [show (-5 : ℝ) = 1 + (-6) by norm_num, Real.rpow_add hm, Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos hm (-6 : ℝ)).ne'] <;> ring
    dsimp [μ]
    rwa [hratio] at hdiv
  have hqc : q c ≤ (24 / 5 : ℝ) * q a₀ := by linarith
  apply (div_lt_iff₀ hm).2
  linarith

/-- The two-negative estimate with the fourth, nonnegative entry retained. -/
lemma neg_sum_two_menuCoeff_six_le_fourthEntry {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a)
    {a₀ : A} (ha₀ : a₀ ∈ t) (hmin : ∀ b ∈ t, q a₀ ≤ q b)
    {a b c : A} (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ t)
    (hab : a ≠ b) (hc0 : c ≠ a₀)
    (hfa : menuCoeff t 6 q a < 0) (hfb : menuCoeff t 6 q b < 0)
    (hfc : 0 ≤ menuCoeff t 6 q c) :
    -menuCoeff t 6 q a - menuCoeff t 6 q b ≤ fourthEntryTwoNegCap := by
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
  have hr5 : r < 5 := ratio_lt_five_of_nonneg_of_card_le_four
    ht hcard hq ha₀ hmin hc hfc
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
        (q b ^ (-6 : ℝ) / M) * (5 * y - 6) ≤ fourthEntryTwoNegCap := by
    have hExpr : (q a ^ (-6 : ℝ) / M) * (5 * x - 6) +
          (q b ^ (-6 : ℝ) / M) * (5 * y - 6) =
        ((5 * x - 6) / x ^ 6 + (5 * y - 6) / y ^ 6) /
          (1 + 1 / x ^ 6 + 1 / y ^ 6 + 1 / r ^ 6) := by
      rw [hMform, hqa, hqb, hxneg, hyneg, hrneg]
      have hq0pow : q a₀ ^ (-6 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hq0 _).ne'
      have hx6 : (x ^ (6 : ℕ)) ≠ 0 := pow_ne_zero 6 hxpos.ne'
      have hy6 : (y ^ (6 : ℕ)) ≠ 0 := pow_ne_zero 6 hypos.ne'
      have hr6 : (r ^ (6 : ℕ)) ≠ 0 := pow_ne_zero 6 hrpos.ne'
      field_simp [hq0pow, hx6, hy6, hr6] <;> ring
    rw [hExpr]
    exact two_neg_ratio_with_fourth_entry_le hxa hyb hrpos hr5
  linarith

/-- The sharpened ordered sign-case estimate for the absolute coefficient sum
on at most four actions. -/
lemma sum_abs_menuCoeff_six_le_fourthEntryAbsCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 6 q a|) ≤ fourthEntryAbsCap := by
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
  change (∑ a ∈ t, |f a|) ≤ fourthEntryAbsCap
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
    have hcap : 2 * positiveCapTightM6 - 1 ≤ fourthEntryAbsCap := by
      norm_num [positiveCapTightM6, fourthEntryAbsCap]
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
      have hneg_two : (∑ c ∈ n, -f c) ≤ fourthEntryTwoNegCap := by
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
          exact neg_sum_two_menuCoeff_six_le_fourthEntry ht hcard hq ham hmin
            ha_t hb_t hd_t hab (Ne.symm hcd) ha_f' hb_f' hd_f
        · subst d
          have hc_p : c ∈ p := by rw [hp_eq]; simp
          have hc_t : c ∈ t := (hp_mem c hc_p).1
          have hc_f : 0 ≤ menuCoeff t 6 q c := by
            simpa only [hf c hc_t] using (hp_mem c hc_p).2
          exact neg_sum_two_menuCoeff_six_le_fourthEntry ht hcard hq ham hmin
            ha_t hb_t hc_t hab hcd ha_f' hb_f' hc_f
      rw [habs]
      have hcap : 1 + 2 * fourthEntryTwoNegCap ≤ fourthEntryAbsCap := by
        norm_num [fourthEntryTwoNegCap, fourthEntryAbsCap]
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
      have hcap : 1 + 2 * (1 * negativeCapTightM6) ≤ fourthEntryAbsCap := by
        norm_num [negativeCapTightM6, fourthEntryAbsCap]
      linarith




/-- The improved cap as a canonical four-action menu bound. -/
lemma menuMeanBound_fin_four_six_fourthEntryAbsCap :
    MenuMeanBound (Fin 4) 4 6 fourthEntryAbsCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_fourthEntryAbsCap ht hcard hq

/-- Explicit-fraction form of the improved finite menu cap. -/
lemma menuMeanBound_fin_four_six_72407737_50000000 :
    MenuMeanBound (Fin 4) 4 6 (72407737 / 50000000) := by
  change MenuMeanBound (Fin 4) 4 6 fourthEntryAbsCap
  exact menuMeanBound_fin_four_six_fourthEntryAbsCap

/-- The improved cap uniformly over all action types. -/
lemma universalMenuBound_four_six_fourthEntryAbsCap :
    UniversalMenuBound 4 6 fourthEntryAbsCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_fourthEntryAbsCap ht hcard hq

/-- Upper bound for the four-action exponent-six sharp constant. -/
lemma sharpMenuConstant_four_six_le_fourthEntryAbsCap :
    sharpMenuConstant 4 6 ≤ fourthEntryAbsCap :=
  sharpMenuConstant_le_of_bound (by norm_num)
    universalMenuBound_four_six_fourthEntryAbsCap

/-- Retaining the fourth entry strictly improves the committed CF18 cap. -/
lemma fourthEntryAbsCap_lt_absCapCF18M9 :
    fourthEntryAbsCap < SafeAgents.Rough.Cap4.FourFourSixCF18M9.absCapCF18M9 := by
  norm_num [fourthEntryAbsCap,
    SafeAgents.Rough.Cap4.FourFourSixCF18M9.absCapCF18M9]

/-- Exact decrease from the committed CF18 cap. -/
lemma previous_sub_fourthEntryAbsCap :
    SafeAgents.Rough.Cap4.FourFourSixCF18M9.absCapCF18M9 - fourthEntryAbsCap =
      77803259850048524186027718195059087253169510252800503291 /
        4532365151662761077843071923547409063018213990050557850000000 := by
  norm_num [fourthEntryAbsCap,
    SafeAgents.Rough.Cap4.FourFourSixCF18M9.absCapCF18M9]

/-- The sharp constant is strictly below the committed CF18 cap. -/
lemma sharpMenuConstant_four_six_lt_absCapCF18M9_fourthEntry :
    sharpMenuConstant 4 6 < SafeAgents.Rough.Cap4.FourFourSixCF18M9.absCapCF18M9 :=
  sharpMenuConstant_four_six_le_fourthEntryAbsCap.trans_lt
    fourthEntryAbsCap_lt_absCapCF18M9

/-- The rebalanced cap is strictly below the preceding fourth-entry cap. -/
lemma fourthEntryAbsCap_lt_previousM9 :
    fourthEntryAbsCap < (3620387 / 2500000 : ℝ) := by
  norm_num [fourthEntryAbsCap]

/-- Exact decrease from the preceding fourth-entry cap. -/
lemma previousM9_sub_fourthEntryAbsCap :
    (3620387 / 2500000 : ℝ) - fourthEntryAbsCap = 3 / 50000000 := by
  norm_num [fourthEntryAbsCap]

/-- The sharp constant is strictly below the preceding fourth-entry cap. -/
lemma sharpMenuConstant_four_six_lt_previousM9 :
    sharpMenuConstant 4 6 < (3620387 / 2500000 : ℝ) :=
  sharpMenuConstant_four_six_le_fourthEntryAbsCap.trans_lt
    fourthEntryAbsCap_lt_previousM9

/-- Rational bracket with the improved upper endpoint. -/
theorem sharpMenuConstant_four_six_bracket_rational_denominatorRebalanceM9 :
    (7092442201565119 / 5000000000000000 : ℝ) ≤ sharpMenuConstant 4 6 ∧
      sharpMenuConstant 4 6 ≤ (72407737 / 50000000 : ℝ) := by
  constructor
  · exact SafeAgents.Rough.Cap4.FourFourSixTighterM2.shortWitnessLower_le_sharpMenuConstant_tighterM2
  · change sharpMenuConstant 4 6 ≤ fourthEntryAbsCap
    exact sharpMenuConstant_four_six_le_fourthEntryAbsCap

/-- Exact width of the improved rational bracket. -/
lemma sharpMenuConstant_four_six_bracket_width_denominatorRebalanceM9 :
    (72407737 / 50000000 : ℝ) - 7092442201565119 / 5000000000000000 =
      148331498434881 / 5000000000000000 := by
  norm_num

end SafeAgents.Rough.Cap4.FourFourSixDenominatorRebalanceM9

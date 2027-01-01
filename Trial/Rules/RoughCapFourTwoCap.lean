import Trial.Rules.RoughCapFourAsymmetricTwo
import Trial.Rules.RoughCapThreeSingleNegativeSharp
import Trial.Rules.RoughCapThreeSignUpper

/-!
# A sharp sign-case cap for four-entry exponent-two menus

For a coefficient at `a`, put `X = ∑ b ≠ a, q a / q b` and
`Y = ∑ b ≠ a, (q a / q b)^2`.  On a menu with at most four entries,
Cauchy's inequality gives `X^2 ≤ 3Y`.  The normalized coefficient formula
therefore reduces the positive part to a one-variable rational inequality.
Together with the sharp universal negative-part bound `4499/50000`, the
four-entry sign cases give the exact cap `137/100`.
-/

namespace SafeAgents.Rough.Cap4.TwoCap.M7Exact

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.NegativeBoundM9

/-- The one-variable rational certificate for the positive coefficient bound.
The numerator left after clearing denominators is a positive linear factor
times a square, plus a nonnegative linear polynomial. -/
lemma normalized_le_237_200 {X : ℝ} (hX : 0 ≤ X) :
    6 / (3 + X ^ 2) - 1 / (1 + X) ≤ 237 / 200 := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 3 + X ^ 2 := by positivity
  have hden : 0 < (1 + X) * (3 + X ^ 2) := mul_pos hXden hXsqden
  have hg : 6 / (3 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 6 * X + 3) / ((1 + X) * (3 + X ^ 2)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ 237 / 200 * X + 158783 / 50000 := by
    have h := mul_nonneg (by norm_num : (0 : ℝ) ≤ 237 / 200) hX
    linarith
  have hprod : 0 ≤ (237 / 200 * X + 158783 / 50000) * (X - 209 / 500) ^ 2 :=
    mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ (140191 / 50000000 : ℝ) * X + 1699777 / 12500000000 := by
    have h := mul_nonneg (by norm_num : (0 : ℝ) ≤ 140191 / 50000000) hX
    linarith
  have hid : 237 / 200 * ((1 + X) * (3 + X ^ 2)) - (-X ^ 2 + 6 * X + 3) =
      (237 / 200 * X + 158783 / 50000) * (X - 209 / 500) ^ 2 +
        (140191 / 50000000 : ℝ) * X + 1699777 / 12500000000 := by
    ring
  nlinarith

/-- Cauchy's inequality in the form needed for the normalized coefficient. -/
lemma normalized_le_237_200_of_sq_sum_le {X Y : ℝ} (hX : 0 ≤ X)
    (hXY : X ^ 2 ≤ 3 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ 237 / 200 := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 3 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 6 / (3 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans (normalized_le_237_200 hX)

variable {A : Type} [DecidableEq A]

/-- Every exponent-two coefficient on a menu of cardinality at most four is
at most `237 / 200`. -/
lemma menuCoeff_two_le_237_200 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 2 q a ≤ 237 / 200 := by
  classical
  let X : ℝ := ∑ b ∈ t.erase a, q a / q b
  let Y : ℝ := ∑ b ∈ t.erase a, (q a / q b) ^ 2
  have hX : 0 ≤ X := by
    dsimp [X]
    exact sum_nonneg fun b hb =>
      (div_pos (hq a ha) (hq b (mem_erase.1 hb).2)).le
  have hY : 0 ≤ Y := by
    dsimp [Y]
    exact sum_nonneg fun b _ => sq_nonneg _
  have hcheb : X ^ 2 ≤ ((t.erase a).card : ℝ) * Y := by
    dsimp [X, Y]
    exact sq_sum_le_card_mul_sum_sq
  have hcardErase : (t.erase a).card ≤ 3 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hcardEraseR : ((t.erase a).card : ℝ) ≤ 3 := by exact_mod_cast hcardErase
  have hXY : X ^ 2 ≤ 3 * Y :=
    hcheb.trans (mul_le_mul_of_nonneg_right hcardEraseR hY)
  have hneg := neg_menuCoeff_two_eq_sub ht hq ha
  have hcoeff : menuCoeff t 2 q a = 2 / (1 + Y) - 1 / (1 + X) := by
    dsimp [X, Y]
    linarith
  rw [hcoeff]
  exact normalized_le_237_200_of_sq_sum_le hX hXY

/-- The sharp negative-part bound used in the four-entry sign argument. -/
lemma neg_menuCoeff_two_le_cap4 {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    -menuCoeff t 2 q a ≤ 4499 / 50000 :=
  SafeAgents.Rough.Cap3.NegativeSharpM6.neg_menuCoeff_two_le_4499_50000 ht hq ha

omit [DecidableEq A] in
/-- Four numbers summing to one have absolute sum at most `2U - 1` when
`U` bounds every number, `B` bounds every negative part, and the one/two
negative cases are already dominated by `2U - 1`.  The three-negative case
is exactly twice the remaining positive number minus one. -/
lemma sum_abs_le_two_mul_sub_one_of_card_le_four {t : Finset A} (f : A → ℝ)
    (ht : t.Nonempty) (hcard : t.card ≤ 4) {U B : ℝ}
    (hsum : ∑ a ∈ t, f a = 1) (hB : 0 ≤ B)
    (hpos : ∀ a ∈ t, f a ≤ U) (hneg : ∀ a ∈ t, -f a ≤ B)
    (hcap : 1 + 4 * B ≤ 2 * U - 1) :
    (∑ a ∈ t, |f a|) ≤ 2 * U - 1 := by
  classical
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  have hex : ∃ a ∈ t, 0 ≤ f a := by
    by_contra! h
    have hlt : (∑ a ∈ t, f a) < ∑ _a ∈ t, (0 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty ht (fun a ha => by simpa using h a ha)
    simp only [sum_const_zero] at hlt
    linarith
  obtain ⟨a₀, ha₀, ha₀0⟩ := hex
  have hnsub : n ⊂ t :=
    (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).2
      ⟨a₀, ha₀, by simp [not_lt_of_ge ha₀0]⟩
  have hncard : n.card ≤ 3 := by
    have := Finset.card_lt_card hnsub
    omega
  have hpoint (b : A) : |f b| = f b + 2 * (if f b < 0 then -f b else 0) := by
    split_ifs with h
    · rw [abs_of_neg h]
      ring
    · rw [abs_of_nonneg (le_of_not_gt h)]
      ring
  have hidentity : (∑ b ∈ t, |f b|) = 1 + 2 * ∑ b ∈ n, -f b := by
    calc
      (∑ b ∈ t, |f b|) = ∑ b ∈ t, (f b + 2 * (if f b < 0 then -f b else 0)) := by
        apply sum_congr rfl
        intro b hb
        exact hpoint b
      _ = (∑ b ∈ t, f b) + 2 * ∑ b ∈ t, (if f b < 0 then -f b else 0) := by
        rw [sum_add_distrib, Finset.mul_sum]
      _ = 1 + 2 * ∑ b ∈ n, -f b := by
        rw [hsum, Finset.sum_filter]
  have hnegSum : (∑ b ∈ n, -f b) ≤ (n.card : ℝ) * B := by
    calc
      (∑ b ∈ n, -f b) ≤ ∑ _b ∈ n, B := by
        apply sum_le_sum
        intro b hb
        exact hneg b (Finset.mem_filter.1 hb).1
      _ = (n.card : ℝ) * B := by simp [nsmul_eq_mul]
  by_cases hn : n.card ≤ 2
  · have hncardR : (n.card : ℝ) ≤ 2 := by exact_mod_cast hn
    have hmul : (n.card : ℝ) * B ≤ 2 * B :=
      mul_le_mul_of_nonneg_right hncardR hB
    rw [hidentity]
    linarith
  · have hncard3 : n.card = 3 := by omega
    have hpnonempty : p.Nonempty := by
      refine ⟨a₀, ?_⟩
      change a₀ ∈ t.filter (fun a => ¬ f a < 0)
      exact Finset.mem_filter.2 ⟨ha₀, not_lt_of_ge ha₀0⟩
    have hcards := Finset.card_filter_add_card_filter_not (s := t) (fun a => f a < 0)
    change n.card + p.card = t.card at hcards
    have hpcard : p.card = 1 := by
      have := Finset.card_pos.2 hpnonempty
      omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hpcard
    have hap : a ∈ p := by rw [ha]; simp
    have hat : a ∈ t := (Finset.mem_filter.1 hap).1
    have hsum_split : (∑ b ∈ n, f b) + (∑ b ∈ p, f b) = 1 := by
      calc
        (∑ b ∈ n, f b) + (∑ b ∈ p, f b) = ∑ b ∈ t, f b := by
          simpa only [n, p] using
            (Finset.sum_filter_add_sum_filter_not t (fun a => f a < 0) f)
        _ = 1 := hsum
    have hsum_p : (∑ b ∈ p, f b) = f a := by rw [ha]; simp
    rw [hsum_p] at hsum_split
    have hneg_sum : (∑ b ∈ n, -f b) = -(∑ b ∈ n, f b) := by
      rw [Finset.sum_neg_distrib]
    rw [hidentity, hneg_sum]
    have hfa := hpos a hat
    linarith

/-- The exact four-entry exponent-two coefficient cap `137 / 100`. -/
lemma sum_abs_menuCoeff_two_le_137_100 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 2 q a|) ≤ 137 / 100 := by
  have h := sum_abs_le_two_mul_sub_one_of_card_le_four
    (fun a => menuCoeff t 2 q a) ht hcard (sum_menuCoeff ht hq)
    (by norm_num : (0 : ℝ) ≤ 4499 / 50000)
    (fun a ha => menuCoeff_two_le_237_200 ht hcard hq ha)
    (fun a ha => neg_menuCoeff_two_le_cap4 ht hq ha)
    (by norm_num : 1 + 4 * (4499 / 50000 : ℝ) ≤ 2 * (237 / 200) - 1)
  norm_num at h ⊢
  exact h

/-- Exact arithmetic certificate for the two competing sign-case bounds. -/
lemma sign_case_cap_certificate :
    (1 + 4 * (4499 / 50000 : ℝ) = 16999 / 12500) ∧
      (2 * (237 / 200 : ℝ) - 1 = 137 / 100) ∧
      (16999 / 12500 : ℝ) < 137 / 100 := by
  norm_num

/-- The cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_four_two_137_100 :
    MenuMeanBound (Fin 4) 4 2 (137 / 100) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_137_100 ht hcard hq

/-- The same coefficient cap uniformly over all action types. -/
lemma universalMenuBound_four_two_137_100 :
    UniversalMenuBound 4 2 (137 / 100) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_137_100 ht hcard hq

/-- The sharp budget-four exponent-two constant is at most `137 / 100`. -/
lemma sharpMenuConstant_four_two_le_137_100 :
    sharpMenuConstant 4 2 ≤ 137 / 100 :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_four_two_137_100

/-- A tight exact rational bracket against the asymmetric four-entry witness. -/
lemma sharpMenuConstant_four_two_bracket_137_100 :
    (837149 / 611375 : ℝ) ≤ sharpMenuConstant 4 2 ∧
      sharpMenuConstant 4 2 ≤ 137 / 100 :=
  ⟨SafeAgents.Rough.Cap4.AsymmetricTwoM10.asymmetricWitness_le_sharpMenuConstant
      (by norm_num), sharpMenuConstant_four_two_le_137_100⟩

/-- The new upper cap is strictly below the requested `1 + 6/11` threshold
and strictly below the old generic cap `5/2`. -/
lemma cap_137_100_lt_thresholds :
    (137 / 100 : ℝ) < 1 + 6 / 11 ∧ (137 / 100 : ℝ) < 5 / 2 := by
  norm_num

/-- The exact gap between the upper cap and the asymmetric lower witness. -/
lemma bracket_gap_certificate :
    (0 : ℝ) < 137 / 100 - 837149 / 611375 := by
  norm_num

end SafeAgents.Rough.Cap4.TwoCap.M7Exact

import Trial.Rules.RoughCapThreeNegativeBound

/-!
# Sharp pointwise bound for one negative exponent-two menu coefficient

For a positive finite menu `q` on `t`, `a ∈ t`, put
`r_b = q a / q b` for `b ∈ t.erase a`, `X = ∑ r_b` and `Y = ∑ r_b ^ 2`.
At exponent `s = 2` the negative coefficient magnitude is

`-menuCoeff t 2 q a = 1 / (1 + X) - 2 / (1 + Y)`,

and `Y ≤ X^2`.  This file

* gives the exact sign criterion in terms of `X` and `Y`,
* reduces the magnitude to the one-variable ratio bound
  `1 / (1 + X) - 2 / (1 + X ^ 2)`,
* improves the universal pointwise constant from `1 / 11` to `4499 / 50000`
  with an explicit rational square-factor certificate, and
* records an exact two-action witness `1028 / 11425` (ratio `21 / 4`) close to
  that bound.

The statements here are pointwise only; no global coefficient-sum or
`MenuMeanBound` claim is made.
-/

namespace SafeAgents.Rough.Cap3.NegativeSharpM6

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.NegativeBoundM9

variable {A : Type} [DecidableEq A]

/-- Exact sign criterion for one exponent-two coefficient in terms of the
reciprocal-ratio sums. -/
lemma menuCoeff_two_neg_iff {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 2 q a < 0 ↔
      2 + 2 * (∑ b ∈ t.erase a, q a / q b) <
        1 + ∑ b ∈ t.erase a, (q a / q b) ^ 2 := by
  classical
  let X : ℝ := ∑ b ∈ t.erase a, q a / q b
  let Y : ℝ := ∑ b ∈ t.erase a, (q a / q b) ^ 2
  have hX : 0 ≤ X := by
    dsimp [X]
    exact sum_nonneg (fun b hb =>
      (div_pos (hq a ha) (hq b (mem_erase.1 hb).2)).le)
  have hY : 0 ≤ Y := by
    dsimp [Y]
    exact sum_nonneg (fun b _ => sq_nonneg (q a / q b))
  have hXden : 0 < 1 + X := by linarith
  have hYden : 0 < 1 + Y := by linarith
  have hsub := neg_menuCoeff_two_eq_sub ht hq ha
  change menuCoeff t 2 q a < 0 ↔ 2 + 2 * X < 1 + Y
  have hneg : -menuCoeff t 2 q a = 1 / (1 + X) - 2 / (1 + Y) := by
    simpa only [X, Y] using hsub
  have hiff : menuCoeff t 2 q a < 0 ↔
      0 < 1 / (1 + X) - 2 / (1 + Y) := by
    rw [← hneg]
    constructor <;> intro h <;> linarith
  rw [hiff]
  have hsubzero : 0 < 1 / (1 + X) - 2 / (1 + Y) ↔
      2 / (1 + Y) < 1 / (1 + X) := by
    constructor <;> intro h <;> linarith
  rw [hsubzero, div_lt_div_iff₀ hYden hXden]
  norm_num
  ring_nf

/-- Exact positivity criterion for one exponent-two coefficient. -/
lemma menuCoeff_two_pos_iff {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    0 < menuCoeff t 2 q a ↔
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 2 <
        2 + 2 * (∑ b ∈ t.erase a, q a / q b) := by
  classical
  let X : ℝ := ∑ b ∈ t.erase a, q a / q b
  let Y : ℝ := ∑ b ∈ t.erase a, (q a / q b) ^ 2
  have hX : 0 ≤ X := by
    dsimp [X]
    exact sum_nonneg (fun b hb =>
      (div_pos (hq a ha) (hq b (mem_erase.1 hb).2)).le)
  have hY : 0 ≤ Y := by
    dsimp [Y]
    exact sum_nonneg (fun b _ => sq_nonneg (q a / q b))
  have hXden : 0 < 1 + X := by linarith
  have hYden : 0 < 1 + Y := by linarith
  have hsub := neg_menuCoeff_two_eq_sub ht hq ha
  change 0 < menuCoeff t 2 q a ↔ 1 + Y < 2 + 2 * X
  have hneg : -menuCoeff t 2 q a = 1 / (1 + X) - 2 / (1 + Y) := by
    simpa only [X, Y] using hsub
  have hiff : 0 < menuCoeff t 2 q a ↔
      1 / (1 + X) - 2 / (1 + Y) < 0 := by
    constructor <;> intro h <;> linarith
  rw [hiff]
  have hsubzero : 1 / (1 + X) - 2 / (1 + Y) < 0 ↔
      1 / (1 + X) < 2 / (1 + Y) := by constructor <;> intro h <;> linarith
  rw [hsubzero]
  rw [div_lt_div_iff₀ hXden hYden]
  norm_num
  constructor <;> intro h <;> linarith

/-- Exact zero criterion for one exponent-two coefficient. -/
lemma menuCoeff_two_eq_zero_iff {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 2 q a = 0 ↔
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 2 =
        2 + 2 * (∑ b ∈ t.erase a, q a / q b) := by
  classical
  let X : ℝ := ∑ b ∈ t.erase a, q a / q b
  let Y : ℝ := ∑ b ∈ t.erase a, (q a / q b) ^ 2
  have hX : 0 ≤ X := by
    dsimp [X]
    exact sum_nonneg (fun b hb =>
      (div_pos (hq a ha) (hq b (mem_erase.1 hb).2)).le)
  have hY : 0 ≤ Y := by
    dsimp [Y]
    exact sum_nonneg (fun b _ => sq_nonneg (q a / q b))
  have hXden : 0 < 1 + X := by linarith
  have hYden : 0 < 1 + Y := by linarith
  have hsub := neg_menuCoeff_two_eq_sub ht hq ha
  change menuCoeff t 2 q a = 0 ↔ 1 + Y = 2 + 2 * X
  have hneg : -menuCoeff t 2 q a = 1 / (1 + X) - 2 / (1 + Y) := by
    simpa only [X, Y] using hsub
  have hiff : menuCoeff t 2 q a = 0 ↔
      1 / (1 + X) = 2 / (1 + Y) := by
    rw [← neg_eq_zero, hneg]
    constructor <;> intro h <;> linarith
  rw [hiff, div_eq_div_iff hXden.ne' hYden.ne']
  norm_num
  constructor <;> intro h <;> linarith

/-- Squaring the nonnegative sum of ratios cannot decrease its value. -/
lemma ratioBound_of_sum_sq_le {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hYX : Y ≤ X ^ 2) :
    1 / (1 + X) - 2 / (1 + Y) ≤
      1 / (1 + X) - 2 / (1 + X ^ 2) := by
  have hXden : 0 < 1 + X := by linarith
  have hYden : 0 < 1 + Y := by linarith
  have hXXden : 0 < 1 + X ^ 2 := by positivity
  have hfrac : 2 / (1 + X ^ 2) ≤ 2 / (1 + Y) := by
    apply (div_le_div_iff₀ hXXden hYden).2
    nlinarith
  linarith

/-- The one-variable rational function is strictly below `4499 / 50000` on
`[0, ∞)`, certified by the rational square-factor decomposition
`4499 X^3 - 45501 X^2 + 104499 X + 54499 =
 (4499 X + 1958951/1000) (X - 10549/2000)^2
 + (873297/4000000) X + 1188229649/4000000000`. -/
lemma ratioBound_le_4499_50000 (X : ℝ) (hX : 0 ≤ X) :
    1 / (1 + X) - 2 / (1 + X ^ 2) ≤ 4499 / 50000 := by
  have hXden : 0 < 1 + X := by linarith
  have hXXden : 0 < 1 + X ^ 2 := by positivity
  have hden : 0 < (1 + X) * (1 + X ^ 2) := mul_pos hXden hXXden
  have hg : 1 / (1 + X) - 2 / (1 + X ^ 2) =
      (X ^ 2 - 2 * X - 1) / ((1 + X) * (1 + X ^ 2)) := by
    field_simp [hXden.ne', hXXden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hB : 0 ≤ 4499 * X + 1958951 / 1000 := by
    have h1 : 0 ≤ 4499 * X := mul_nonneg (by norm_num) hX
    linarith
  have hsq : 0 ≤ (X - 10549 / 2000) ^ 2 := sq_nonneg _
  have hprod : 0 ≤ (4499 * X + 1958951 / 1000) * (X - 10549 / 2000) ^ 2 :=
    mul_nonneg hB hsq
  have hlin : 0 ≤ (873297 / 4000000 : ℝ) * X + 1188229649 / 4000000000 := by
    have h1 : 0 ≤ (873297 / 4000000 : ℝ) * X :=
      mul_nonneg (by norm_num) hX
    linarith
  have hid : 4499 * X ^ 3 - 45501 * X ^ 2 + 104499 * X + 54499 =
      (4499 * X + 1958951 / 1000) * (X - 10549 / 2000) ^ 2 +
        (873297 / 4000000 : ℝ) * X + 1188229649 / 4000000000 := by
    ring
  have hQ : 0 ≤ 4499 * X ^ 3 - 45501 * X ^ 2 + 104499 * X + 54499 := by
    rw [hid]
    linarith
  have hdiff : 4499 / 50000 * ((1 + X) * (1 + X ^ 2)) -
      (X ^ 2 - 2 * X - 1) =
        (4499 * X ^ 3 - 45501 * X ^ 2 + 104499 * X + 54499) / 50000 := by
    ring
  have hnonneg : 0 ≤ 4499 / 50000 * ((1 + X) * (1 + X ^ 2)) -
      (X ^ 2 - 2 * X - 1) := by
    rw [hdiff]
    exact div_nonneg hQ (by norm_num)
  linarith

/-- Ratio-dependent pointwise bound: for any positive finite menu, the
negative part of an exponent-two coefficient is dominated by the
one-variable function of `X = ∑ q a / q b`. -/
lemma neg_menuCoeff_two_le_ratioBound {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    -menuCoeff t 2 q a ≤
      1 / (1 + ∑ b ∈ t.erase a, q a / q b) -
        2 / (1 + (∑ b ∈ t.erase a, q a / q b) ^ 2) := by
  classical
  let X : ℝ := ∑ b ∈ t.erase a, q a / q b
  let Y : ℝ := ∑ b ∈ t.erase a, (q a / q b) ^ 2
  have hX : 0 ≤ X := by
    dsimp [X]
    exact sum_nonneg (fun b hb =>
      (div_pos (hq a ha) (hq b (mem_erase.1 hb).2)).le)
  have hY : 0 ≤ Y := by
    dsimp [Y]
    exact sum_nonneg (fun b _ => sq_nonneg (q a / q b))
  have hYX : Y ≤ X ^ 2 := by
    dsimp [X, Y]
    exact sum_sq_le_sq_sum_of_nonneg (fun b hb =>
      (div_pos (hq a ha) (hq b (mem_erase.1 hb).2)).le)
  have hsub := neg_menuCoeff_two_eq_sub ht hq ha
  change -menuCoeff t 2 q a ≤ 1 / (1 + X) - 2 / (1 + X ^ 2)
  rw [hsub]
  exact ratioBound_of_sum_sq_le hX hY hYX

/-- The sharpened pointwise universal bound `4499 / 50000` for a single
negative exponent-two coefficient, on any nonempty finite menu. -/
lemma neg_menuCoeff_two_le_4499_50000 {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    -menuCoeff t 2 q a ≤ 4499 / 50000 := by
  have h := neg_menuCoeff_two_le_ratioBound ht hq ha
  set X : ℝ := ∑ b ∈ t.erase a, q a / q b with hXdef
  have hX : 0 ≤ X := by
    rw [hXdef]
    exact sum_nonneg (fun b hb =>
      (div_pos (hq a ha) (hq b (mem_erase.1 hb).2)).le)
  exact h.trans (ratioBound_le_4499_50000 X hX)

/-- The new pointwise constant strictly improves the previous `1 / 11`. -/
lemma bound_4499_50000_lt_one_eleventh : (4499 / 50000 : ℝ) < 1 / 11 := by
  norm_num

/-- Exact two-action formula: when the only other action has ratio `r > 0`,
the negative part equals `1/(1+r) - 2/(1+r^2)`. -/
lemma two_action_neg_menuCoeff_two_eq_ratio (r : ℝ) (hr : 0 < r) :
    -menuCoeff (Finset.univ : Finset (Fin 2)) 2
      (fun i : Fin 2 => if i = 0 then r else 1) 0 =
        1 / (1 + r) - 2 / (1 + r ^ 2) := by
  have hq : ∀ a ∈ (Finset.univ : Finset (Fin 2)),
      0 < (fun i : Fin 2 => if i = 0 then r else 1) a := by
    intro a _
    fin_cases a <;> simp [hr]
  have h := neg_menuCoeff_two_eq_sub (Finset.univ_nonempty : (Finset.univ : Finset (Fin 2)).Nonempty)
    hq (by simp : (0 : Fin 2) ∈ (Finset.univ : Finset (Fin 2)))
  rw [h]
  simp [Fin.sum_univ_two, div_eq_mul_inv]

/-- Exact rational witness with ratio `21 / 4`, attaining
`1028 / 11425 ≈ 0.0899781`, only slightly below the universal bound
`4499 / 50000 = 0.08998`. -/
lemma witness_neg_menuCoeff_two_21_4 :
    -menuCoeff (Finset.univ : Finset (Fin 2)) 2
      (fun i : Fin 2 => if i = 0 then (21 : ℝ) else 4) 0 =
        1028 / 11425 := by
  norm_num [menuCoeff, menuDenWeight, menuNumWeight, Fin.sum_univ_two,
    Real.rpow_neg, Real.rpow_natCast]

/-- The witness is indeed below the new universal bound. -/
lemma witness_neg_menuCoeff_two_21_4_le_bound :
    -menuCoeff (Finset.univ : Finset (Fin 2)) 2
      (fun i : Fin 2 => if i = 0 then (21 : ℝ) else 4) 0 ≤
        4499 / 50000 := by
  rw [witness_neg_menuCoeff_two_21_4]
  norm_num

/-- The witness improves on the previously recorded two-action witness
`7 / 78`. -/
lemma witness_neg_menuCoeff_two_21_4_gt_seven_over_78 :
    (7 / 78 : ℝ) < 1028 / 11425 := by
  norm_num

/-- Combined rational bracket: there is an exact two-action menu with
negative magnitude `1028/11425`, while every positive finite menu has
negative magnitude at most `4499/50000`. -/
theorem single_negative_exponent_two_bracket :
    (∃ (q : Fin 2 → ℝ) (a : Fin 2),
      (∀ b ∈ (Finset.univ : Finset (Fin 2)), 0 < q b) ∧
        a ∈ (Finset.univ : Finset (Fin 2)) ∧
        -menuCoeff (Finset.univ : Finset (Fin 2)) 2 q a = 1028 / 11425) ∧
    (∀ (B : Type) [DecidableEq B] (t : Finset B) (ht : t.Nonempty)
      (q : B → ℝ) (hq : ∀ a ∈ t, 0 < q a) (a : B) (ha : a ∈ t),
        -menuCoeff t 2 q a ≤ 4499 / 50000) := by
  constructor
  · refine ⟨fun i : Fin 2 => if i = 0 then (21 : ℝ) else 4, 0, ?_, by simp, ?_⟩
    · intro b _
      fin_cases b <;> norm_num
    · exact witness_neg_menuCoeff_two_21_4
  · intro B _ t ht q hq a ha
    exact neg_menuCoeff_two_le_4499_50000 ht hq ha

end SafeAgents.Rough.Cap3.NegativeSharpM6

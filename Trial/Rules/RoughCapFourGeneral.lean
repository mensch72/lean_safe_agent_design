import Trial.Rules.RoughCapThreeBridge

/-!
# General-budget caps on a fixed four-action type

The universal cardinality factor grows with the budget.  On the fixed type
`Fin 4`, however, every menu has at most four entries.  The cap can therefore
use `min K 4`; in particular it is independent of `K` once `K ≥ 4`.  This file
proves that saturation, the limit of the unrestricted cardinality factor, and
exact rational certificates at exponents two and three.
-/

namespace SafeAgents.Rough.Cap4.GeneralM9

open scoped Real
open Finset Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.Bridge

/-- Every menu on `Fin 4` has cardinality at most four. -/
lemma card_fin_four_le (t : Finset (Fin 4)) : t.card ≤ 4 := by
  simpa using (Finset.card_le_univ t)

/-- The finite-action improvement of the generic cardinality cap.  The minimum
also handles budget zero, where the menu bound is vacuous. -/
theorem menuMeanBound_fin_four_min (K : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    MenuMeanBound (Fin 4) K s (cardFactor (min K 4) s) := by
  classical
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  by_cases hK : K = 0
  · subst K
    have hzero : t.card = 0 := Nat.le_zero.mp hcard
    have hempty : t = ∅ := Finset.card_eq_zero.mp hzero
    rw [hempty] at ht
    exact (Finset.not_nonempty_empty ht).elim
  · have hpos : 0 < t.card := Finset.card_pos.mpr ht
    have hcardmin : t.card ≤ min K 4 :=
      Nat.le_min.mpr ⟨hcard, card_fin_four_le t⟩
    calc
      (∑ a ∈ t, |menuCoeff t s q a|) ≤
          2 * s - 1 - 2 * (s - 1) / (t.card : ℝ) :=
        sum_abs_menuCoeff_le ht hs hq
      _ = cardFactor t.card s := rfl
      _ ≤ cardFactor (min K 4) s := cardFactor_mono hpos hcardmin hs

/-- Once the budget is at least four, the fixed-`Fin 4` cap has saturated. -/
theorem menuMeanBound_fin_four_of_four_le {K : ℕ} (hK : 4 ≤ K) {s : ℝ}
    (hs : 1 ≤ s) : MenuMeanBound (Fin 4) K s (cardFactor 4 s) := by
  have h : MenuMeanBound (Fin 4) K s (cardFactor (min K 4) s) :=
    menuMeanBound_fin_four_min K (s := s) hs
  rwa [Nat.min_eq_right hK] at h

/-- Exact value of the saturated cap at exponent two. -/
lemma cardFactor_four_two : cardFactor 4 2 = (5 / 2 : ℝ) := by
  norm_num [cardFactor]

/-- Exact value of the saturated cap at exponent three. -/
lemma cardFactor_four_three : cardFactor 4 3 = (4 : ℝ) := by
  norm_num [cardFactor]

/-- Explicit rational menu bound at budget four and exponent two. -/
theorem menuMeanBound_fin_four_budget_four_two :
    MenuMeanBound (Fin 4) 4 2 (5 / 2 : ℝ) := by
  have h : MenuMeanBound (Fin 4) 4 2 (cardFactor 4 2) :=
    menuMeanBound_fin_four_of_four_le (K := 4) (s := 2) (by norm_num)
      (by norm_num : (1 : ℝ) ≤ 2)
  rwa [cardFactor_four_two] at h

/-- Explicit rational menu bound at budget four and exponent three. -/
theorem menuMeanBound_fin_four_budget_four_three :
    MenuMeanBound (Fin 4) 4 3 (4 : ℝ) := by
  have h : MenuMeanBound (Fin 4) 4 3 (cardFactor 4 3) :=
    menuMeanBound_fin_four_of_four_le (K := 4) (s := 3) (by norm_num)
      (by norm_num : (1 : ℝ) ≤ 3)
  rwa [cardFactor_four_three] at h

/-- The exponent-two rational cap remains valid at every larger budget on `Fin 4`. -/
theorem menuMeanBound_fin_four_two_of_four_le {K : ℕ} (hK : 4 ≤ K) :
    MenuMeanBound (Fin 4) K 2 (5 / 2 : ℝ) := by
  have h : MenuMeanBound (Fin 4) K 2 (cardFactor 4 2) :=
    menuMeanBound_fin_four_of_four_le (s := 2) hK (by norm_num : (1 : ℝ) ≤ 2)
  rwa [cardFactor_four_two] at h

/-- The exponent-three rational cap remains valid at every larger budget on `Fin 4`. -/
theorem menuMeanBound_fin_four_three_of_four_le {K : ℕ} (hK : 4 ≤ K) :
    MenuMeanBound (Fin 4) K 3 (4 : ℝ) := by
  have h : MenuMeanBound (Fin 4) K 3 (cardFactor 4 3) :=
    menuMeanBound_fin_four_of_four_le (s := 3) hK (by norm_num : (1 : ℝ) ≤ 3)
  rwa [cardFactor_four_three] at h

/-- The exact gap between the asymptotic value and the cardinality factor. -/
lemma limit_sub_cardFactor (K : ℕ) (s : ℝ) :
    (2 * s - 1) - cardFactor K s = 2 * (s - 1) / (K : ℝ) := by
  unfold cardFactor
  ring

/-- For positive budgets and exponents at least one, the cardinality factor is
below its asymptotic value. -/
lemma cardFactor_le_limit {K : ℕ} (hK : 0 < K) {s : ℝ} (hs : 1 ≤ s) :
    cardFactor K s ≤ 2 * s - 1 := by
  have hKreal : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hdiv : 0 ≤ 2 * (s - 1) / (K : ℝ) :=
    div_nonneg (by linarith) hKreal.le
  unfold cardFactor
  exact sub_le_self _ hdiv

/-- The unrestricted cardinality factor tends to `2*s - 1` as the budget grows. -/
theorem tendsto_cardFactor (s : ℝ) :
    Tendsto (fun K : ℕ => cardFactor K s) atTop (nhds (2 * s - 1)) := by
  simpa [cardFactor] using
    (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (2 * (s - 1))).const_sub
      (2 * s - 1)

/-- In contrast, the fixed-`Fin 4` cap is eventually constant and hence tends to
`cardFactor 4 s`, not to the unrestricted asymptotic value. -/
theorem tendsto_cardFactor_min_four (s : ℝ) :
    Tendsto (fun K : ℕ => cardFactor (min K 4) s) atTop
      (nhds (cardFactor 4 s)) := by
  have hev : (fun _ : ℕ => cardFactor 4 s) =ᶠ[atTop]
      (fun K : ℕ => cardFactor (min K 4) s) := by
    filter_upwards [eventually_ge_atTop 4] with K hK
    rw [Nat.min_eq_right hK]
  exact Tendsto.congr' hev tendsto_const_nhds

/-- Exact rational comparison showing that the unrestricted cap still increases
from budget four to budget five at exponent two. -/
lemma cardFactor_four_two_lt_cardFactor_five_two :
    cardFactor 4 2 < cardFactor 5 2 := by
  norm_num [cardFactor]

/-- Exact rational comparison showing that the unrestricted cap still increases
from budget four to budget five at exponent three. -/
lemma cardFactor_four_three_lt_cardFactor_five_three :
    cardFactor 4 3 < cardFactor 5 3 := by
  norm_num [cardFactor]

end SafeAgents.Rough.Cap4.GeneralM9

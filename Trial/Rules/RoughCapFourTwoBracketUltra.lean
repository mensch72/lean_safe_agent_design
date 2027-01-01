import Trial.Rules.RoughCapFourTwoCapFromSymmetric
import Trial.Rules.RoughCapFourFiveTwoSeparation

/-!
# An ultra-sharp four-entry exponent-two bracket

The previous high-precision cap `6847094873185809 / 5000000000000000` came from
a general one-variable certificate.  Here the exact symmetric critical-point
analysis is localized to the width-`10^-16` interval

`71806310407100799 / 10^16 < r₀ < 718063104071008 / 10^14`,

whose right endpoint is the previous rational upper endpoint.  Evaluating the
strictly decreasing reduced critical-value function `gTwo` at the new left
endpoint gives the cap `ultraCap`, strictly below the previous high-precision
cap.  Evaluation of `fTwo` at the right endpoint recovers the lower witness
`twoWitnessValue`.  The resulting rational bracket has width about
`2.6 * 10^-18`, and rounding the cap upward slightly gives the clean decimal
upper bound `13694189746371617 / 10^16`, which is exactly
`6847094873185809 / 5000000000000000 - 1 / 10^16`.

The same cap is packaged as `MenuMeanBound (Fin 4) 4 2`, yielding an improved
universal bound, an improved sharp-constant cap, and a sharper certified
four/five separation against the optimized five-entry witness
`145071799 / 101351399`.
-/

namespace SafeAgents.Rough.Cap4.TwoBracketUltra

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.NegativeBoundM9
open SafeAgents.Rough.Cap4.TwoCap.M7Exact
open SafeAgents.Rough.Cap4.Symmetric
open SafeAgents.Rough.Cap4.SymmetricMax.M7
open SafeAgents.Rough.Cap4.SymmetricTwoMax.M9
open SafeAgents.Rough.Cap4.TwoCapSharp
open SafeAgents.Rough.Cap4.FiveTwoSeparationM7

/-- The new left endpoint of the width-`10^-16` critical-root interval. -/
noncomputable def ultraLower : ℝ := 71806310407100799 / 10000000000000000

/-- The previous rational upper endpoint, retained as the right endpoint. -/
noncomputable def ultraUpper : ℝ := 718063104071008 / 100000000000000

/-- The reduced critical-value cap at the new left endpoint. -/
noncomputable def ultraCap : ℝ := gTwo ultraLower

/-- The exact rational value of `ultraCap`. -/
noncomputable def ultraCapFrac : ℝ :=
  9164524838706960454214440546438401 / 6692272422422928494214440546438401

/-- The clean decimal upper bound `hp - 10^-16`. -/
noncomputable def cleanCap : ℝ := 13694189746371617 / 10000000000000000

lemma ultraCap_eq_ultraCapFrac : ultraCap = ultraCapFrac := by
  norm_num [ultraCap, ultraCapFrac, gTwo, ultraLower]

lemma ultraLower_lt_ultraUpper : ultraLower < ultraUpper := by
  norm_num [ultraLower, ultraUpper]

lemma ultraUpper_eq_twoUpper : ultraUpper = twoUpper := by
  norm_num [ultraUpper, twoUpper]

lemma critTwo_ultraLower_neg : critTwo ultraLower < 0 := by
  norm_num [critTwo, ultraLower]

lemma ultraCap_lt_cleanCap : ultraCap < cleanCap := by
  rw [ultraCap_eq_ultraCapFrac]
  norm_num [ultraCapFrac, cleanCap]

lemma one_lt_ultraCap : (1 : ℝ) < ultraCap := by
  rw [ultraCap_eq_ultraCapFrac]
  norm_num [ultraCapFrac]

lemma sign_threshold_lt_ultraCap :
    (1 : ℝ) + 4 * (4499 / 50000) ≤ ultraCap := by
  rw [ultraCap_eq_ultraCapFrac]
  norm_num [ultraCapFrac]

/-- The unique exponent-two symmetric maximizer lies in the new
width-`10^-16` interval. -/
theorem exists_fTwo_unique_maximizer_ultraInterval :
    ∃ r₀ ∈ Ioo ultraLower ultraUpper,
      critTwo r₀ = 0 ∧
      IsMaxOn fTwo (Set.Ici 3) r₀ ∧
      ∀ r ∈ Set.Ici 3, r ≠ r₀ → fTwo r < fTwo r₀ := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ :=
    exists_fTwo_unique_maximizer_sharpInterval
  have hultra3 : (3 : ℝ) < ultraLower := by norm_num [ultraLower]
  have hr₀3 : (3 : ℝ) < r₀ :=
    (by norm_num [twoLower] : (3 : ℝ) < twoLower).trans hr₀.1
  have hlow : ultraLower < r₀ := by
    by_contra! h
    rcases eq_or_lt_of_le h with heq | hlt
    · rw [heq] at hroot
      linarith [critTwo_ultraLower_neg]
    · have hpos := critTwo_pos_of_root_lt hultra3 hr₀3 hlt hroot
      linarith [critTwo_ultraLower_neg]
  have hhigh : r₀ < ultraUpper := by
    rw [ultraUpper_eq_twoUpper]
    exact hr₀.2
  exact ⟨r₀, ⟨hlow, hhigh⟩, hroot, hmax, hunique⟩

/-- Every admissible value of the symmetric exponent-two family is at most
`ultraCap`. -/
lemma fTwo_le_ultraCap {r : ℝ} (hr : r ∈ Set.Ici (3 : ℝ)) :
    fTwo r ≤ ultraCap := by
  obtain ⟨r₀, hr₀, hroot, _hmax, hunique⟩ :=
    exists_fTwo_unique_maximizer_ultraInterval
  have hr₀3 : (3 : ℝ) < r₀ := by linarith [hr₀.1, (by norm_num [ultraLower] : (3 : ℝ) < ultraLower)]
  have hultra3 : (3 : ℝ) ≤ ultraLower := by norm_num [ultraLower]
  have hcap : fTwo r₀ ≤ ultraCap := by
    calc
      fTwo r₀ = gTwo r₀ := fTwo_eq_gTwo_of_critTwo_eq_zero (by linarith) hroot
      _ ≤ gTwo ultraLower :=
        le_of_lt (strictAntiOn_gTwo hultra3 hr₀3.le hr₀.1)
      _ = ultraCap := rfl
  by_cases h : r = r₀
  · subst r
    exact hcap
  · exact (hunique r hr h).le.trans hcap


/-- The normalized positive-coefficient expression is bounded by half the new
ultra cap plus one half. -/
lemma capNorm_le_ultraCap_half {X : ℝ} (hX : 0 ≤ X) :
    capNorm X ≤ (ultraCap + 1) / 2 := by
  by_cases hX0 : X = 0
  · subst X
    have h0 : capNorm 0 = 1 := by norm_num [capNorm]
    have h1 : (1 : ℝ) ≤ (ultraCap + 1) / 2 := by linarith [one_lt_ultraCap]
    rw [h0]
    exact h1
  · have hXpos : 0 < X := lt_of_le_of_ne hX (Ne.symm hX0)
    by_cases hXle : X ≤ 1
    · have hmem : (3 / X) ∈ Set.Ici (3 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ hXpos]
        nlinarith
      have hle : fTwo (3 / X) ≤ ultraCap := fTwo_le_ultraCap hmem
      have hrel : fTwo (3 / X) = 2 * capNorm X - 1 :=
        fTwo_div_three_eq_capNorm hXpos
      rw [hrel] at hle
      linarith
    · have hXge : (1 : ℝ) ≤ X := le_of_not_ge hXle
      have hle1 : capNorm X ≤ 1 := capNorm_le_one_of_one_le hXge
      have hhalf : (1 : ℝ) ≤ (ultraCap + 1) / 2 := by
        linarith [one_lt_ultraCap]
      linarith

/-- Cauchy's inequality in the form needed for the normalized coefficient. -/
lemma normalized_le_ultraCap_half {X Y : ℝ} (hX : 0 ≤ X)
    (hXY : X ^ 2 ≤ 3 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ (ultraCap + 1) / 2 := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 3 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 6 / (3 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  have h1 : 2 / (1 + Y) - 1 / (1 + X) ≤ capNorm X := by
    dsimp [capNorm]
    exact sub_le_sub_right hcompare (1 / (1 + X))
  exact h1.trans (capNorm_le_ultraCap_half hX)

variable {A : Type} [DecidableEq A]

/-- Every exponent-two coefficient on a menu of cardinality at most four is
at most `(ultraCap + 1) / 2`. -/
lemma menuCoeff_two_le_ultraCap_half {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) :
    menuCoeff t 2 q a ≤ (ultraCap + 1) / 2 := by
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
  exact normalized_le_ultraCap_half hX hXY

/-- The new ultra-sharp exact four-entry exponent-two absolute-coefficient
cap. -/
lemma sum_abs_menuCoeff_two_le_ultraCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 2 q a|) ≤ ultraCap := by
  have h := sum_abs_le_two_mul_sub_one_of_card_le_four
    (fun a => menuCoeff t 2 q a) ht hcard (sum_menuCoeff ht hq)
    (by norm_num : (0 : ℝ) ≤ 4499 / 50000)
    (fun a ha => menuCoeff_two_le_ultraCap_half ht hcard hq ha)
    (fun a ha => neg_menuCoeff_two_le_cap4 ht hq ha)
    (by
      have h2 : (1 : ℝ) + 4 * (4499 / 50000) ≤ ultraCap :=
        sign_threshold_lt_ultraCap
      nlinarith)
  have heq : 2 * ((ultraCap + 1) / 2) - 1 = ultraCap := by ring
  linarith

/-- The clean decimal cap `13694189746371617 / 10^16` bounds every
four-entry exponent-two absolute coefficient sum. -/
lemma sum_abs_menuCoeff_two_le_cleanCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 2 q a|) ≤ cleanCap := by
  exact (sum_abs_menuCoeff_two_le_ultraCap ht hcard hq).trans
    (le_of_lt ultraCap_lt_cleanCap)

/-- The ultra cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_four_two_ultraCap :
    MenuMeanBound (Fin 4) 4 2 ultraCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_ultraCap ht hcard hq

/-- The clean decimal cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_four_two_cleanCap :
    MenuMeanBound (Fin 4) 4 2 cleanCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_cleanCap ht hcard hq

/-- The ultra cap uniformly over all action types. -/
lemma universalMenuBound_four_two_ultraCap :
    UniversalMenuBound 4 2 ultraCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_ultraCap ht hcard hq

/-- The clean decimal cap uniformly over all action types. -/
lemma universalMenuBound_four_two_cleanCap :
    UniversalMenuBound 4 2 cleanCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_cleanCap ht hcard hq

/-- The sharp budget-four exponent-two constant is at most `ultraCap`. -/
lemma sharpMenuConstant_four_two_le_ultraCap :
    sharpMenuConstant 4 2 ≤ ultraCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_four_two_ultraCap

/-- The sharp budget-four exponent-two constant is at most the clean decimal
cap `13694189746371617 / 10^16`. -/
lemma sharpMenuConstant_four_two_le_cleanCap :
    sharpMenuConstant 4 2 ≤ cleanCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_four_two_cleanCap

end SafeAgents.Rough.Cap4.TwoBracketUltra

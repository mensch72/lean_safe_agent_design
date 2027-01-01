import Trial.Rules.RoughCapFourTwoCap
import Trial.Rules.RoughCapFourSymmetricTwoSharp

/-!
# A near-sharp four-entry exponent-two cap from the sharpened symmetric maximum

The previous general four-entry exponent-two cap `54776759 / 40000000` came
from the one-variable positive-coefficient bound `94776759 / 80000000`, which
is about `1.8 * 10^-10` above the true maximum of
`6 / (3 + X^2) - 1 / (1 + X)`.  The sharp symmetric analysis in
`RoughCapFourSymmetricTwoSharp` localizes the unique maximizer of the
symmetric four-entry family to an interval of width `10^-14` and gives the
rational upper bound `twoMaxUpper` on the symmetric maximum.  Since the
symmetric family realizes equality in Cauchy's inequality, half of that
upper bound plus one half bounds the normalized positive coefficient for
every positive four-entry menu.  The sign-case argument then applies
verbatim and yields the general cap `twoMaxUpper`, which is strictly below
`54776759 / 40000000` by about `3.6 * 10^-10` and within `3.1 * 10^-16` of
the best symmetric rational witness.
-/

namespace SafeAgents.Rough.Cap4.TwoCapSharp

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.NegativeBoundM9
open SafeAgents.Rough.Cap4.Symmetric
open SafeAgents.Rough.Cap4.SymmetricTwoMax.M9
open SafeAgents.Rough.Cap4.TwoCap.M7Exact

/-- The one-variable normalized expression appearing in the positive-coefficient
estimate. -/
noncomputable def capNorm (X : ℝ) : ℝ :=
  6 / (3 + X ^ 2) - 1 / (1 + X)

/-- Exact rational value of the sharpened cap. -/
lemma twoMaxUpper_eq_fraction :
    twoMaxUpper = 916452483870694029656497994049 /
      669227242242291229656497994049 := by
  norm_num [twoMaxUpper]

/-- The sharpened symmetric upper bound is strictly larger than one. -/
lemma one_lt_twoMaxUpper : (1 : ℝ) < twoMaxUpper := by
  norm_num [twoMaxUpper]

/-- The sign-case threshold `1 + 4 * (4499 / 50000)` is below the new cap. -/
lemma sign_threshold_lt_twoMaxUpper :
    (1 : ℝ) + 4 * (4499 / 50000) ≤ twoMaxUpper := by
  norm_num [twoMaxUpper]

/-- The new cap is strictly below the previous `54776759 / 40000000` cap. -/
lemma twoMaxUpper_lt_previous_cap :
    twoMaxUpper < 54776759 / 40000000 := by
  norm_num [twoMaxUpper]

/-- Exact rational gap between the new cap and the previous cap. -/
lemma twoMaxUpper_gap_above_previous :
    (54776759 / 40000000 : ℝ) - twoMaxUpper =
      9712845108447723642045507191 /
        26769089689691649186259919761960000000 := by
  norm_num [twoMaxUpper]

/-- The symmetric family value `fTwo` at `r = 3 / X` is `2 * capNorm X - 1`. -/
lemma fTwo_div_three_eq_capNorm {X : ℝ} (hX : 0 < X) :
    fTwo (3 / X) = 2 * capNorm X - 1 := by
  unfold fTwo capNorm
  field_simp [hX.ne']
  ring

/-- For `X ≥ 1`, the normalized expression is at most one.  The exact identity
`1 - capNorm X = X (X - 1) (X + 3) / ((3 + X^2) (1 + X))` is an explicit
rational certificate. -/
lemma capNorm_le_one_of_one_le {X : ℝ} (hX : 1 ≤ X) : capNorm X ≤ 1 := by
  have hXpos : 0 < X := by linarith
  have hD : 0 < (3 + X ^ 2) * (1 + X) := by positivity
  have hnonneg : 0 ≤ X * (X - 1) * (X + 3) := by
    exact mul_nonneg (mul_nonneg hXpos.le (sub_nonneg.2 hX)) (by linarith)
  have hid : 1 - capNorm X =
      (X * (X - 1) * (X + 3)) / ((3 + X ^ 2) * (1 + X)) := by
    unfold capNorm
    field_simp [show (3 + X ^ 2) ≠ 0 by positivity,
      show (1 + X) ≠ 0 by linarith]
    ring
  have hquot : 0 ≤ (X * (X - 1) * (X + 3)) / ((3 + X ^ 2) * (1 + X)) :=
    div_nonneg hnonneg hD.le
  linarith

/-- The normalized positive-coefficient expression is bounded by half the
sharpened symmetric cap plus one half.  For `X ≤ 1` this follows from the
maximality of the sharp exponent-two symmetric maximizer `r₀`; for `X ≥ 1`
it follows from the elementary bound `capNorm X ≤ 1`. -/
lemma capNorm_le_twoMaxUpper_half {X : ℝ} (hX : 0 ≤ X) :
    capNorm X ≤ (twoMaxUpper + 1) / 2 := by
  by_cases hX0 : X = 0
  · subst X
    have h0 : capNorm 0 = 1 := by norm_num [capNorm]
    have h1 : (1 : ℝ) ≤ (twoMaxUpper + 1) / 2 := by linarith [one_lt_twoMaxUpper]
    rw [h0]
    exact h1
  · have hXpos : 0 < X := lt_of_le_of_ne hX (Ne.symm hX0)
    by_cases hXle : X ≤ 1
    · obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
        exists_fTwo_sharp_maximizer_value_bounds
      have hmem : (3 / X) ∈ Set.Ici (3 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ hXpos]
        nlinarith
      have hle : fTwo (3 / X) ≤ fTwo r₀ := hmax hmem
      have hrel : fTwo (3 / X) = 2 * capNorm X - 1 :=
        fTwo_div_three_eq_capNorm hXpos
      rw [hrel] at hle
      have hup' : fTwo r₀ ≤ twoMaxUpper := le_of_lt hup
      linarith
    · have hXge : (1 : ℝ) ≤ X := le_of_not_ge hXle
      have hle1 : capNorm X ≤ 1 := capNorm_le_one_of_one_le hXge
      have hhalf : (1 : ℝ) ≤ (twoMaxUpper + 1) / 2 := by
        linarith [one_lt_twoMaxUpper]
      linarith

/-- Cauchy's inequality in the form needed for the normalized coefficient. -/
lemma normalized_le_twoMaxUpper_half {X Y : ℝ} (hX : 0 ≤ X)
    (hXY : X ^ 2 ≤ 3 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ (twoMaxUpper + 1) / 2 := by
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
  exact h1.trans (capNorm_le_twoMaxUpper_half hX)

variable {A : Type} [DecidableEq A]

/-- Every exponent-two coefficient on a menu of cardinality at most four is
at most `(twoMaxUpper + 1) / 2`. -/
lemma menuCoeff_two_le_twoMaxUpper_half {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 2 q a ≤ (twoMaxUpper + 1) / 2 := by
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
  exact normalized_le_twoMaxUpper_half hX hXY

/-- The sharpened four-entry exponent-two absolute-coefficient cap
`twoMaxUpper`. -/
lemma sum_abs_menuCoeff_two_le_twoMaxUpper {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 2 q a|) ≤ twoMaxUpper := by
  have h := sum_abs_le_two_mul_sub_one_of_card_le_four
    (fun a => menuCoeff t 2 q a) ht hcard (sum_menuCoeff ht hq)
    (by norm_num : (0 : ℝ) ≤ 4499 / 50000)
    (fun a ha => menuCoeff_two_le_twoMaxUpper_half ht hcard hq ha)
    (fun a ha => neg_menuCoeff_two_le_cap4 ht hq ha)
    (by
      have h2 : (1 : ℝ) + 4 * (4499 / 50000) ≤ twoMaxUpper :=
        sign_threshold_lt_twoMaxUpper
      nlinarith)
  have heq : 2 * ((twoMaxUpper + 1) / 2) - 1 = twoMaxUpper := by ring
  linarith

/-- The sharpened cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_four_two_twoMaxUpper :
    MenuMeanBound (Fin 4) 4 2 twoMaxUpper := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_twoMaxUpper ht hcard hq

/-- The explicit rational form of the sharpened finite menu-mean bound. -/
lemma menuMeanBound_fin_four_two_explicit :
    MenuMeanBound (Fin 4) 4 2
      (916452483870694029656497994049 /
        669227242242291229656497994049) := by
  rw [← twoMaxUpper_eq_fraction]
  exact menuMeanBound_fin_four_two_twoMaxUpper

/-- The sharpened coefficient cap uniformly over all action types. -/
lemma universalMenuBound_four_two_twoMaxUpper :
    UniversalMenuBound 4 2 twoMaxUpper := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_twoMaxUpper ht hcard hq

/-- The exact rational absolute-coefficient cap for arbitrary menus of size
at most four. -/
lemma sum_abs_menuCoeff_two_le_explicit {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 2 q a|) ≤
      916452483870694029656497994049 /
        669227242242291229656497994049 := by
  rw [← twoMaxUpper_eq_fraction]
  exact sum_abs_menuCoeff_two_le_twoMaxUpper ht hcard hq

/-- The sharp budget-four exponent-two constant is at most `twoMaxUpper`. -/
lemma sharpMenuConstant_four_two_le_twoMaxUpper :
    sharpMenuConstant 4 2 ≤ twoMaxUpper :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_four_two_twoMaxUpper

/-- The sharp budget-four exponent-two constant is at most the explicit
rational fraction. -/
lemma sharpMenuConstant_four_two_le_explicit :
    sharpMenuConstant 4 2 ≤
      916452483870694029656497994049 /
        669227242242291229656497994049 := by
  rw [← twoMaxUpper_eq_fraction]
  exact sharpMenuConstant_four_two_le_twoMaxUpper

/-- A near-sharp exact rational bracket for the budget-four exponent-two
constant: the sharpened symmetric upper bound is only about `3.1 * 10^-16`
above the rational symmetric witness value. -/
theorem sharpMenuConstant_four_two_bracket_sharpTwoCap :
    twoWitnessValue ≤ sharpMenuConstant 4 2 ∧
      sharpMenuConstant 4 2 ≤ twoMaxUpper :=
  ⟨twoWitnessValue_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_four_two_le_twoMaxUpper⟩

/-- Strict bracket against the previous cap: the new constant is strictly
below `54776759 / 40000000`. -/
theorem sharpMenuConstant_four_two_lt_previous_cap :
    sharpMenuConstant 4 2 < 54776759 / 40000000 :=
  (sharpMenuConstant_four_two_le_twoMaxUpper).trans_lt
    twoMaxUpper_lt_previous_cap

/-- Exact rational certificates for the improved bound and its relations to
the symmetric witness and the previous cap. -/
lemma twoMaxUpper_certificates :
    twoMaxUpper =
        916452483870694029656497994049 /
          669227242242291229656497994049 ∧
      (1 : ℝ) + 4 * (4499 / 50000) < twoMaxUpper ∧
      twoMaxUpper < 54776759 / 40000000 ∧
      twoWitnessValue < twoMaxUpper ∧
      twoMaxUpper - twoWitnessValue =
        3460262557501594560083948169752763274308531250000000000 /
          11344474282475785045900789573912825973776978407308852250886314376449491 := by
  norm_num [twoMaxUpper, twoWitnessValue]

end SafeAgents.Rough.Cap4.TwoCapSharp

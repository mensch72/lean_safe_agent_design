import Trial.Rules.RoughCapFourFiveTwoMerged

/-!
# Near-optimal five-entry exponent-two cap

The scalar envelope is bounded by
`c = 18995112598799 / 15625000000000 = 1.215687206323136`.
The proof is an exact rational decomposition
`P X = (c * X + q₀) * (X - a)² + b * X + c₀`, where `a` approximates
the scalar maximizer and `q₀`, `b`, and `c₀` are all positive.

The resulting absolute-coefficient cap is
`2 * c - 1 = 11182612598799 / 7812500000000 = 1.431374412646272`.
Against the optimized five-entry witness its exact bracket width is
`1675804369801 / 791807804687500000000 ≈ 2.1164282e-9`.
This is essentially the floor for this scalar envelope and witness: even
the true scalar maximum leaves width approximately `2.1164268e-9`.
-/

namespace SafeAgents.Rough.Cap4.FiveTwoNearOptimal.M9

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FiveTwoMergedPositive.M10

/-- A square-plus-nonnegative-linear certificate for the positive scalar
envelope at `18995112598799 / 15625000000000`. -/
lemma normalized_five_le_nearOptimal {X : ℝ} (hX : 0 ≤ X) :
    8 / (4 + X ^ 2) - 1 / (1 + X) ≤ 18995112598799 / 15625000000000 := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 4 + X ^ 2 := by positivity
  have hden : 0 < (4 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 8 / (4 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 8 * X + 4) / ((4 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hcert :
      (18995112598799 / 15625000000000 : ℝ) * X ^ 3 +
          (18995112598799 / 15625000000000 + 1) * X ^ 2 +
          (4 * (18995112598799 / 15625000000000) - 8) * X +
          (4 * (18995112598799 / 15625000000000) - 4) =
        ((18995112598799 / 15625000000000 : ℝ) * X +
            2683063970595269590743837899897 / 781250000000000000000000000000) *
          (X - 50121226484096503 / 100000000000000000) ^ 2 +
        (614043134629123158029583005280573 /
          156250000000000000000000000000000000000000000000 : ℝ) * X +
        18627817052925054937741044278715084617648692287927 /
          7812500000000000000000000000000000000000000000000000000000000000 := by
    ring
  have hfac : 0 ≤ (18995112598799 / 15625000000000 : ℝ) * X +
      2683063970595269590743837899897 / 781250000000000000000000000000 := by
    positivity
  have hprod : 0 ≤ ((18995112598799 / 15625000000000 : ℝ) * X +
      2683063970595269590743837899897 / 781250000000000000000000000000) *
      (X - 50121226484096503 / 100000000000000000) ^ 2 :=
    mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ (614043134629123158029583005280573 /
      156250000000000000000000000000000000000000000000 : ℝ) * X :=
    mul_nonneg (by norm_num) hX
  have hconst : (0 : ℝ) ≤
      18627817052925054937741044278715084617648692287927 /
        7812500000000000000000000000000000000000000000000000000000000000 := by
    norm_num
  have hP : 0 ≤ (18995112598799 / 15625000000000 : ℝ) * X ^ 3 +
      (18995112598799 / 15625000000000 + 1) * X ^ 2 +
      (4 * (18995112598799 / 15625000000000) - 8) * X +
      (4 * (18995112598799 / 15625000000000) - 4) := by
    rw [hcert]
    linarith
  nlinarith

/-- Cauchy reduction for the near-optimal positive scalar envelope. -/
lemma normalized_five_le_nearOptimal_of_sq_sum_le {X Y : ℝ} (hX : 0 ≤ X)
    (hXY : X ^ 2 ≤ 4 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ 18995112598799 / 15625000000000 := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 4 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 8 / (4 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_five_le_nearOptimal hX)

variable {A : Type} [DecidableEq A]

/-- Near-optimal five-entry exponent-two absolute-coefficient cap
`11182612598799 / 7812500000000`. -/
lemma sum_abs_menuCoeff_two_le_nearOptimal {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤
      11182612598799 / 7812500000000 := by
  classical
  let Z1 : ℝ := ∑ b ∈ t, q b ^ (-1 : ℝ)
  let p : A → ℝ := fun a => q a ^ (-1 : ℝ) / Z1
  have hZ1 : 0 < Z1 := by
    dsimp [Z1]
    exact sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hp : ∀ a ∈ t, 0 < p a := by
    intro a ha
    dsimp [p]
    exact div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ1
  have hpsum : (∑ a ∈ t, p a) = 1 := by
    dsimp [p, Z1]
    rw [← Finset.sum_div]
    exact div_self hZ1.ne'
  have hbound := sum_abs_normalized_two_le_of_scalar (t := t) ht hcard hp hpsum
    (c := 18995112598799 / 15625000000000)
    (fun hX hXY => normalized_five_le_nearOptimal_of_sq_sum_le hX hXY)
  have hsumEq : (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) =
      ∑ a ∈ t, |2 * ((p a) ^ 2 / (∑ b ∈ t, (p b) ^ 2)) - p a| := by
    apply sum_congr rfl
    intro a ha
    rw [menuCoeff_two_eq_normalized_p ht hq ha]
    dsimp [p, Z1]
    ring
  rw [hsumEq]
  have hcap : 2 * (18995112598799 / 15625000000000 : ℝ) - 1 =
      11182612598799 / 7812500000000 := by norm_num
  linarith

/-- The near-optimal cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_five_two_nearOptimal :
    SafeAgents.Rough.MenuMeanBound (Fin 5) 5 2
      (11182612598799 / 7812500000000) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_nearOptimal ht hcard hq

/-- The near-optimal cap uniformly over all action types. -/
lemma universalMenuBound_five_two_nearOptimal :
    SafeAgents.Rough.Cap3.SharpBudget.UniversalMenuBound 5 2
      (11182612598799 / 7812500000000) := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_nearOptimal ht hcard hq

/-- The sharp budget-five exponent-two constant is at most the near-optimal cap. -/
lemma sharpMenuConstant_five_two_le_nearOptimal :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 2 ≤
      11182612598799 / 7812500000000 :=
  SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant_le_of_bound (by norm_num)
    universalMenuBound_five_two_nearOptimal

/-- Exact near-optimal bracket against the optimized five-entry witness. -/
lemma sharpMenuConstant_five_two_bracket_nearOptimal :
    (145071799 / 101351399 : ℝ) ≤
        SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 2 ∧
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 2 ≤
        11182612598799 / 7812500000000 :=
  ⟨SafeAgents.Rough.Cap4.FiveTwoSeparationM7.witnessValue_le_sharpMenuConstant
      (by norm_num), sharpMenuConstant_five_two_le_nearOptimal⟩

/-- Exact width of the near-optimal bracket. -/
lemma five_two_bracket_width_nearOptimal :
    (11182612598799 / 7812500000000 : ℝ) - 145071799 / 101351399 =
      1675804369801 / 791807804687500000000 := by
  norm_num

/-- The near-optimal bracket width is below `3 × 10⁻⁹` (and hence below `10⁻⁸`). -/
lemma five_two_bracket_width_nearOptimal_lt_three_e_nine :
    (11182612598799 / 7812500000000 : ℝ) - 145071799 / 101351399 <
      3 / 1000000000 := by
  norm_num

/-- The near-optimal cap lies below the high-precision six-entry witness. -/
lemma nearOptimalCap_lt_sharpSixWitness :
    (11182612598799 / 7812500000000 : ℝ) <
      SafeAgents.Rough.Cap4.SixTwoWitness.M7.sharpWitnessValue := by
  norm_num [SafeAgents.Rough.Cap4.SixTwoWitness.M7.sharpWitnessValue]

/-- **Improved unconditional five-versus-`K` separation at exponent two for
every `K ≥ 6`.** -/
theorem sharpMenuConstant_five_two_lt_of_six_le_nearOptimal {K : ℕ} (hK : 6 ≤ K) :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 2 <
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 2 := by
  calc
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 2 ≤
        (11182612598799 / 7812500000000 : ℝ) :=
      sharpMenuConstant_five_two_le_nearOptimal
    _ < SafeAgents.Rough.Cap4.SixTwoWitness.M7.sharpWitnessValue :=
      nearOptimalCap_lt_sharpSixWitness
    _ ≤ SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 2 :=
      SafeAgents.Rough.Cap4.SixTwoWitness.M7.sharpWitnessValue_le_sharpMenuConstant hK

/-- Exact improved separation gap certificate. -/
lemma separation_gap_nearOptimal_certificate :
    SafeAgents.Rough.Cap4.SixTwoWitness.M7.sharpWitnessValue -
        11182612598799 / 7812500000000 =
      3337177539937684145551249144969687979 /
        65832444868305649978696710937500000000 ∧
      (0 : ℝ) < 3337177539937684145551249144969687979 /
        65832444868305649978696710937500000000 := by
  constructor
  · norm_num [SafeAgents.Rough.Cap4.SixTwoWitness.M7.sharpWitnessValue]
  · norm_num

/-- The explicit gap lower-bounds the actual difference of sharp constants. -/
theorem separation_gap_nearOptimal_le_sharpConstant_sub_of_six_le {K : ℕ}
    (hK : 6 ≤ K) :
    (3337177539937684145551249144969687979 /
        65832444868305649978696710937500000000 : ℝ) ≤
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 2 -
        SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 2 := by
  have h5 := sharpMenuConstant_five_two_le_nearOptimal
  have h6 := SafeAgents.Rough.Cap4.SixTwoWitness.M7.sharpWitnessValue_le_sharpMenuConstant hK
  rw [← separation_gap_nearOptimal_certificate.1]
  linarith

end SafeAgents.Rough.Cap4.FiveTwoNearOptimal.M9

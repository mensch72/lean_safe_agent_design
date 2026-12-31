import Trial.Power.Axioms.TwoRatesOptimalHorizonStatics

/-!
# The canonical optimal plan in the general-horizon two-rates choice rule

The reduced `roundPlanChoice` and `roundPlanChoiceAt` objects compare two
continuation plans; they are not a full `Proposal` instance on a stock chain.
This file connects those choice points to the explicit canonical optimum
`roundOptimalPlan` already defined in `TwoRatesOptimalHorizonStatics`.

For a two-action Boltzmann law, preferring `true` to `false` is equivalent to
giving `true` probability at least `1 / 2`. Consequently the canonical
least-loss plan has probability at least `1 / 2` against every feasible
alternative, at every reference above both powers and at every residual date.
The probability is strictly above `1 / 2` exactly when the alternative differs
from the canonical plan at some date in the horizon. The same statements are
specialised to the soft-maximum reference used by `roundSoftPolicy`.
-/

namespace SafeAgents.Constrained

/-- The two probabilities of a Boolean choice point with menu `[true, false]`
add to one. -/
theorem law_bool_add {P : Par} (hP : 0 < P.beta) {c : ChoicePoint Bool}
    (hm : c.menu = [true, false]) (r : ℝ) :
    P.law c r false + P.law c r true = 1 := by
  have h := (law_mem hP (c := c) (by simp [hm]) (by simp [hm]) r).2.2
  rw [hm] at h
  simpa [add_comm] using h

/-- At a Boolean choice point, `true` has probability at least one half
exactly when it has at least the probability of `false`. -/
theorem half_le_law_true_iff {P : Par} (hP : 0 < P.beta) {c : ChoicePoint Bool}
    (hm : c.menu = [true, false]) (r : ℝ) :
    1 / 2 ≤ P.law c r true ↔ P.law c r false ≤ P.law c r true := by
  have h := law_bool_add hP hm r
  constructor <;> intro hle <;> linarith

/-- At a Boolean choice point, `true` has probability strictly above one half
exactly when it has strictly greater probability than `false`. -/
theorem half_lt_law_true_iff {P : Par} (hP : 0 < P.beta) {c : ChoicePoint Bool}
    (hm : c.menu = [true, false]) (r : ℝ) :
    1 / 2 < P.law c r true ↔ P.law c r false < P.law c r true := by
  have h := law_bool_add hP hm r
  constructor <;> intro hlt <;> linarith

end SafeAgents.Constrained

namespace SafeAgents.TwoRates

open SafeAgents.Constrained

/-- **Canonical general-horizon policy bound.** Against every feasible plan,
the explicit canonical least-loss plan receives probability at least one half
at any reference above both long-term powers. -/
theorem roundOptimalPlan_choice_half_le {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    {W : ℕ → ℝ} (hW : RoundPlan K a R W)
    {P : Par} (hP : P.Ok) {r : ℝ}
    (hrV : roundOptimalL K a g θ R ≤ r) (hrW : roundL g θ K W ≤ r) :
    1 / 2 ≤ P.law
      (roundPlanChoice g θ K (roundOptimalPlan K a g θ R) W) r true := by
  have hV := roundOptimalPlan_leastLoss (K := K) (a := a) (g := g) (θ := θ)
    (R := R) ha0 ha1 hg0 hg1 hθ hR hK
  have hVpos : 0 < roundLoss g θ K (roundOptimalPlan K a g θ R) :=
    roundLoss_pos hg0 (by omega) hV.1.2.1
  have hWpos : 0 < roundLoss g θ K W := roundLoss_pos hg0 (by omega) hW.2.1
  apply (half_le_law_true_iff hP.beta_pos
    (c := roundPlanChoice g θ K (roundOptimalPlan K a g θ R) W)
    (by simp [roundPlanChoice, twoRoundChoice]) r).2
  exact (roundPlanChoice_law_false_le_true_iff hP hVpos hWpos hrV hrW).2
    (hV.2 W hW)

/-- **Strict canonical general-horizon policy characterisation.** The
canonical plan receives probability strictly above one half exactly when the
feasible alternative differs from it at some date in the horizon. -/
theorem roundOptimalPlan_choice_half_lt_iff {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    {W : ℕ → ℝ} (hW : RoundPlan K a R W)
    {P : Par} (hP : P.Ok) {r : ℝ}
    (hrV : roundOptimalL K a g θ R ≤ r) (hrW : roundL g θ K W ≤ r) :
    1 / 2 < P.law
      (roundPlanChoice g θ K (roundOptimalPlan K a g θ R) W) r true ↔
        ∃ t < K, roundOptimalPlan K a g θ R t ≠ W t := by
  have hV := roundOptimalPlan_leastLoss (K := K) (a := a) (g := g) (θ := θ)
    (R := R) ha0 ha1 hg0 hg1 hθ hR hK
  have hVpos : 0 < roundLoss g θ K (roundOptimalPlan K a g θ R) :=
    roundLoss_pos hg0 (by omega) hV.1.2.1
  have hWpos : 0 < roundLoss g θ K W := roundLoss_pos hg0 (by omega) hW.2.1
  calc
    1 / 2 < P.law
        (roundPlanChoice g θ K (roundOptimalPlan K a g θ R) W) r true ↔
        P.law (roundPlanChoice g θ K (roundOptimalPlan K a g θ R) W) r false <
          P.law (roundPlanChoice g θ K (roundOptimalPlan K a g θ R) W) r true :=
      half_lt_law_true_iff hP.beta_pos
        (by simp [roundPlanChoice, twoRoundChoice]) r
    _ ↔ roundLoss g θ K (roundOptimalPlan K a g θ R) < roundLoss g θ K W :=
      roundPlanChoice_law_false_lt_true_iff hP hVpos hWpos hrV hrW
    _ ↔ ∃ t < K, roundOptimalPlan K a g θ R t ≠ W t := by
      simpa only [roundOptimalPlan] using
        (roundLoss_optimalBan_lt_iff (K := K) (a := a) (g := g) (θ := θ)
          (R := R) ha0 ha1 hg0 hg1 hθ hR hK hW)

/-- The first plan's power is below the soft-maximum reference of their choice
point. -/
theorem roundPlanChoice_true_le_softMax {P : Par} (hP : 0 < P.beta)
    (g θ : ℝ) (K : ℕ) (V W : ℕ → ℝ) :
    roundL g θ K V ≤ softMax P.beta (roundPlanChoice g θ K V W).menu
      (roundPlanChoice g θ K V W).after := by
  have ht : true ∈ (roundPlanChoice g θ K V W).menu := by simp
  have h := le_softMax hP (roundPlanChoice g θ K V W).after ht
  simpa only [roundPlanChoice_after_true] using h

/-- The second plan's power is below the soft-maximum reference of their choice
point. -/
theorem roundPlanChoice_false_le_softMax {P : Par} (hP : 0 < P.beta)
    (g θ : ℝ) (K : ℕ) (V W : ℕ → ℝ) :
    roundL g θ K W ≤ softMax P.beta (roundPlanChoice g θ K V W).menu
      (roundPlanChoice g θ K V W).after := by
  have hf : false ∈ (roundPlanChoice g θ K V W).menu := by simp
  have h := le_softMax hP (roundPlanChoice g θ K V W).after hf
  simpa only [roundPlanChoice_after_false] using h

/-- At the soft-maximum reference, the canonical optimal plan has probability
at least one half against every feasible alternative. -/
theorem roundOptimalPlan_softPolicy_half_le {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    {W : ℕ → ℝ} (hW : RoundPlan K a R W) {P : Par} (hP : P.Ok) :
    1 / 2 ≤ roundSoftPolicy P
      (roundPlanChoice g θ K (roundOptimalPlan K a g θ R) W) true := by
  simpa only [roundSoftPolicy] using
    (roundOptimalPlan_choice_half_le (K := K) (a := a) (g := g) (θ := θ)
      (R := R) ha0 ha1 hg0 hg1 hθ hR hK hW hP
      (r := softMax P.beta
        (roundPlanChoice g θ K (roundOptimalPlan K a g θ R) W).menu
        (roundPlanChoice g θ K (roundOptimalPlan K a g θ R) W).after)
      (roundPlanChoice_true_le_softMax hP.beta_pos g θ K
        (roundOptimalPlan K a g θ R) W)
      (roundPlanChoice_false_le_softMax hP.beta_pos g θ K
        (roundOptimalPlan K a g θ R) W))

/-- At the soft-maximum reference, the canonical optimal plan has probability
strictly above one half exactly when the feasible alternative differs from it
at some date in the horizon. -/
theorem roundOptimalPlan_softPolicy_half_lt_iff {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    {W : ℕ → ℝ} (hW : RoundPlan K a R W) {P : Par} (hP : P.Ok) :
    1 / 2 < roundSoftPolicy P
      (roundPlanChoice g θ K (roundOptimalPlan K a g θ R) W) true ↔
        ∃ t < K, roundOptimalPlan K a g θ R t ≠ W t := by
  simpa only [roundSoftPolicy] using
    (roundOptimalPlan_choice_half_lt_iff (K := K) (a := a) (g := g) (θ := θ)
      (R := R) ha0 ha1 hg0 hg1 hθ hR hK hW hP
      (r := softMax P.beta
        (roundPlanChoice g θ K (roundOptimalPlan K a g θ R) W).menu
        (roundPlanChoice g θ K (roundOptimalPlan K a g θ R) W).after)
      (roundPlanChoice_true_le_softMax hP.beta_pos g θ K
        (roundOptimalPlan K a g θ R) W)
      (roundPlanChoice_false_le_softMax hP.beta_pos g θ K
        (roundOptimalPlan K a g θ R) W))

/-- **Residual-date canonical policy bound.**  On the fresh `K - t` round
problem at date `t`, the canonical optimum has probability at least one half
against every feasible residual plan, at any reference above both powers. -/
theorem roundOptimalPlan_choiceAt_half_le {t K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (ht : t < K)
    {W : ℕ → ℝ} (hW : RoundPlan (K - t) a R W)
    {P : Par} (hP : P.Ok) {r : ℝ}
    (hrV : roundOptimalL (K - t) a g θ R ≤ r)
    (hrW : roundL g θ (K - t) W ≤ r) :
    1 / 2 ≤ P.law
      (roundPlanChoiceAt g θ t K (roundOptimalPlan (K - t) a g θ R) W) r true := by
  simpa only [roundPlanChoiceAt] using
    (roundOptimalPlan_choice_half_le (K := K - t) (a := a) (g := g) (θ := θ)
      (R := R) ha0 ha1 hg0 hg1 hθ hR (by omega) hW hP hrV hrW)

/-- **Strict residual-date canonical policy characterisation.**  At date `t`,
the fresh residual canonical optimum has probability strictly above one half
exactly when the residual alternative differs within the remaining horizon. -/
theorem roundOptimalPlan_choiceAt_half_lt_iff {t K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (ht : t < K)
    {W : ℕ → ℝ} (hW : RoundPlan (K - t) a R W)
    {P : Par} (hP : P.Ok) {r : ℝ}
    (hrV : roundOptimalL (K - t) a g θ R ≤ r)
    (hrW : roundL g θ (K - t) W ≤ r) :
    1 / 2 < P.law
      (roundPlanChoiceAt g θ t K (roundOptimalPlan (K - t) a g θ R) W) r true ↔
        ∃ j < K - t, roundOptimalPlan (K - t) a g θ R j ≠ W j := by
  simpa only [roundPlanChoiceAt] using
    (roundOptimalPlan_choice_half_lt_iff (K := K - t) (a := a) (g := g) (θ := θ)
      (R := R) ha0 ha1 hg0 hg1 hθ hR (by omega) hW hP hrV hrW)

/-- At the soft-maximum reference, the canonical optimum of every fresh
residual problem has probability at least one half. -/
theorem roundOptimalPlan_softPolicyAt_half_le {t K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (ht : t < K)
    {W : ℕ → ℝ} (hW : RoundPlan (K - t) a R W) {P : Par} (hP : P.Ok) :
    1 / 2 ≤ roundSoftPolicy P
      (roundPlanChoiceAt g θ t K (roundOptimalPlan (K - t) a g θ R) W) true := by
  simpa only [roundPlanChoiceAt] using
    (roundOptimalPlan_softPolicy_half_le (K := K - t) (a := a) (g := g) (θ := θ)
      (R := R) ha0 ha1 hg0 hg1 hθ hR (by omega) hW hP)

/-- At the soft-maximum reference, strict residual-date preference above one
half is equivalent to a difference within the remaining horizon. -/
theorem roundOptimalPlan_softPolicyAt_half_lt_iff {t K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (ht : t < K)
    {W : ℕ → ℝ} (hW : RoundPlan (K - t) a R W) {P : Par} (hP : P.Ok) :
    1 / 2 < roundSoftPolicy P
      (roundPlanChoiceAt g θ t K (roundOptimalPlan (K - t) a g θ R) W) true ↔
        ∃ j < K - t, roundOptimalPlan (K - t) a g θ R j ≠ W j := by
  simpa only [roundPlanChoiceAt] using
    (roundOptimalPlan_softPolicy_half_lt_iff (K := K - t) (a := a) (g := g)
      (θ := θ) (R := R) ha0 ha1 hg0 hg1 hθ hR (by omega) hW hP)

end SafeAgents.TwoRates

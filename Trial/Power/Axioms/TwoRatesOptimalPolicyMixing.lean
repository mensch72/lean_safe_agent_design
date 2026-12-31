import Trial.Power.Axioms.TwoRatesOptimalPolicy
import SafeAgents.Rules.ConstrainedDoor

/-!
# Exact finite-horizon stock-choice probabilities

The general-horizon choice files compare the two probabilities and identify the
soft-maximum formula.  This module makes the policy at an **arbitrary** reference
explicit: on the Boolean menu it is the sigmoid of the net-score gap, and hence,
when the reference dominates both continuation powers, the sigmoid of the
positive power coefficient times the power gap.

For the canonical least-loss plan this gives a complete general-`K` policy
characterisation.  Its probability is strictly between zero and one; it equals
one half exactly when the alternative agrees throughout the horizon, and lies
strictly between one half and one otherwise.  The same statements hold for the
fresh residual problem at every date and for `roundSoftPolicy`.
-/

namespace SafeAgents.TwoRates

open SafeAgents.Constrained

/-- At an arbitrary reference, the first plan's probability in a general-horizon
stock choice is the sigmoid of its net-score advantage. -/
theorem roundPlanChoice_law_true_eq_sigmoid {P : Par} (hP : 0 < P.beta)
    {g θ : ℝ} {K : ℕ} {V W : ℕ → ℝ} (r : ℝ) :
    P.law (roundPlanChoice g θ K V W) r true =
      Real.sigmoid (P.net (roundPlanChoice g θ K V W) r true -
        P.net (roundPlanChoice g θ K V W) r false) := by
  exact law_two hP (a := true) (b := false) (by decide)
    (roundPlanChoice_menu g θ K V W) r

/-- At a reference above both continuation powers, the general-horizon stock
choice is the sigmoid of the positive power coefficient times the power gap. -/
theorem roundPlanChoice_law_true_eq_sigmoid_power {P : Par} (hP : P.Ok)
    {g θ : ℝ} {K : ℕ} {V W : ℕ → ℝ} {r : ℝ}
    (hrV : roundL g θ K V ≤ r) (hrW : roundL g θ K W ≤ r) :
    P.law (roundPlanChoice g θ K V W) r true =
      Real.sigmoid ((P.penalty r + (1 - P.weight r) * P.betaP) *
        (roundL g θ K V - roundL g θ K W)) := by
  rw [roundPlanChoice_law_true_eq_sigmoid hP.beta_pos,
    roundPlanChoice_net_sub hrV hrW]

/-- The arbitrary-date stock choice has the same sigmoid power-gap formula on
its fresh remaining horizon. -/
theorem roundPlanChoiceAt_law_true_eq_sigmoid_power {P : Par} (hP : P.Ok)
    {g θ : ℝ} {t K : ℕ} {V W : ℕ → ℝ} {r : ℝ}
    (hrV : roundL g θ (K - t) V ≤ r) (hrW : roundL g θ (K - t) W ≤ r) :
    P.law (roundPlanChoiceAt g θ t K V W) r true =
      Real.sigmoid ((P.penalty r + (1 - P.weight r) * P.betaP) *
        (roundL g θ (K - t) V - roundL g θ (K - t) W)) := by
  simpa only [roundPlanChoiceAt] using
    (roundPlanChoice_law_true_eq_sigmoid_power (P := P) hP
      (g := g) (θ := θ) (K := K - t) (V := V) (W := W) hrV hrW)

/-- Every action in a general-horizon Boolean stock choice has strictly positive
probability at every reference. -/
theorem roundPlanChoice_law_pos {P : Par} (hP : 0 < P.beta)
    {g θ : ℝ} {K : ℕ} {V W : ℕ → ℝ} (r : ℝ) (b : Bool) :
    0 < P.law (roundPlanChoice g θ K V W) r b := by
  apply law_pos hP (c := roundPlanChoice g θ K V W)
    (by rw [roundPlanChoice_menu]; decide) r
  rw [roundPlanChoice_menu]
  cases b <;> simp

/-- The two probabilities in a general-horizon Boolean stock choice sum to one,
with the alternative written as the complement of the first plan. -/
theorem roundPlanChoice_law_false_eq_one_sub_true {P : Par} (hP : 0 < P.beta)
    {g θ : ℝ} {K : ℕ} {V W : ℕ → ℝ} (r : ℝ) :
    P.law (roundPlanChoice g θ K V W) r false =
      1 - P.law (roundPlanChoice g θ K V W) r true := by
  have h := law_bool_add hP (c := roundPlanChoice g θ K V W)
    (roundPlanChoice_menu g θ K V W) r
  linarith

/-- Neither action in a general-horizon Boolean stock choice is certain: both
probabilities are strictly below one. -/
theorem roundPlanChoice_law_lt_one {P : Par} (hP : 0 < P.beta)
    {g θ : ℝ} {K : ℕ} {V W : ℕ → ℝ} (r : ℝ) (b : Bool) :
    P.law (roundPlanChoice g θ K V W) r b < 1 := by
  have hadd := law_bool_add hP (c := roundPlanChoice g θ K V W)
    (roundPlanChoice_menu g θ K V W) r
  cases b
  · have hpos := roundPlanChoice_law_pos hP (g := g) (θ := θ) (K := K)
      (V := V) (W := W) r true
    linarith
  · have hpos := roundPlanChoice_law_pos hP (g := g) (θ := θ) (K := K)
      (V := V) (W := W) r false
    linarith

/-- **Exact canonical finite-horizon policy formula.**  Against any alternative
profile, the canonical optimum's probability is the sigmoid of the positive
power coefficient times its power advantage. -/
theorem roundOptimalPlan_choice_law_true_eq_sigmoid {K : ℕ} {a g θ R : ℝ}
    {W : ℕ → ℝ} {P : Par} (hP : P.Ok) {r : ℝ}
    (hrV : roundOptimalL K a g θ R ≤ r) (hrW : roundL g θ K W ≤ r) :
    P.law (roundPlanChoice g θ K (roundOptimalPlan K a g θ R) W) r true =
      Real.sigmoid ((P.penalty r + (1 - P.weight r) * P.betaP) *
        (roundOptimalL K a g θ R - roundL g θ K W)) := by
  exact roundPlanChoice_law_true_eq_sigmoid_power hP hrV hrW

/-- **Canonical finite-horizon uniform-probability criterion.**  The canonical
optimum has probability exactly one half precisely when the feasible alternative
agrees with it at every date in the horizon. -/
theorem roundOptimalPlan_choice_eq_half_iff {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    {W : ℕ → ℝ} (hW : RoundPlan K a R W)
    {P : Par} (hP : P.Ok) {r : ℝ}
    (hrV : roundOptimalL K a g θ R ≤ r) (hrW : roundL g θ K W ≤ r) :
    P.law (roundPlanChoice g θ K (roundOptimalPlan K a g θ R) W) r true = 1 / 2 ↔
      ∀ t < K, roundOptimalPlan K a g θ R t = W t := by
  constructor
  · intro hp t ht
    by_contra hne
    have hlt := (roundOptimalPlan_choice_half_lt_iff
      (K := K) (a := a) (g := g) (θ := θ) (R := R)
      ha0 ha1 hg0 hg1 hθ hR hK hW hP hrV hrW).2 ⟨t, ht, hne⟩
    linarith
  · intro heq
    have hle := roundOptimalPlan_choice_half_le
      (K := K) (a := a) (g := g) (θ := θ) (R := R)
      ha0 ha1 hg0 hg1 hθ hR hK hW hP hrV hrW
    have hnlt : ¬1 / 2 < P.law
        (roundPlanChoice g θ K (roundOptimalPlan K a g θ R) W) r true := by
      intro hlt
      obtain ⟨t, ht, hne⟩ := (roundOptimalPlan_choice_half_lt_iff
        (K := K) (a := a) (g := g) (θ := θ) (R := R)
        ha0 ha1 hg0 hg1 hθ hR hK hW hP hrV hrW).1 hlt
      exact hne (heq t ht)
    linarith

/-- **Strict canonical finite-horizon policy bounds.**  If the feasible
alternative differs anywhere in the horizon, the canonical optimum's probability
lies strictly between one half and one. -/
theorem roundOptimalPlan_choice_strict_bounds_of_ne {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    {W : ℕ → ℝ} (hW : RoundPlan K a R W)
    {P : Par} (hP : P.Ok) {r : ℝ}
    (hrV : roundOptimalL K a g θ R ≤ r) (hrW : roundL g θ K W ≤ r)
    (hne : ∃ t < K, roundOptimalPlan K a g θ R t ≠ W t) :
    1 / 2 < P.law (roundPlanChoice g θ K (roundOptimalPlan K a g θ R) W) r true ∧
      P.law (roundPlanChoice g θ K (roundOptimalPlan K a g θ R) W) r true < 1 := by
  refine ⟨(roundOptimalPlan_choice_half_lt_iff
    (K := K) (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hg1 hθ hR hK hW hP hrV hrW).2 hne, ?_⟩
  exact roundPlanChoice_law_lt_one hP.beta_pos r true

/-- At the soft-maximum reference, the canonical optimum has probability one
half exactly when the feasible alternative agrees throughout the horizon. -/
theorem roundOptimalPlan_softPolicy_eq_half_iff {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    {W : ℕ → ℝ} (hW : RoundPlan K a R W) {P : Par} (hP : P.Ok) :
    roundSoftPolicy P
      (roundPlanChoice g θ K (roundOptimalPlan K a g θ R) W) true = 1 / 2 ↔
        ∀ t < K, roundOptimalPlan K a g θ R t = W t := by
  simpa only [roundSoftPolicy] using
    (roundOptimalPlan_choice_eq_half_iff (K := K) (a := a) (g := g) (θ := θ)
      (R := R) ha0 ha1 hg0 hg1 hθ hR hK hW hP
      (r := softMax P.beta
        (roundPlanChoice g θ K (roundOptimalPlan K a g θ R) W).menu
        (roundPlanChoice g θ K (roundOptimalPlan K a g θ R) W).after)
      (roundPlanChoice_true_le_softMax hP.beta_pos g θ K
        (roundOptimalPlan K a g θ R) W)
      (roundPlanChoice_false_le_softMax hP.beta_pos g θ K
        (roundOptimalPlan K a g θ R) W))

/-- At the soft-maximum reference, a differing feasible alternative gives the
canonical optimum a probability strictly between one half and one. -/
theorem roundOptimalPlan_softPolicy_strict_bounds_of_ne {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    {W : ℕ → ℝ} (hW : RoundPlan K a R W) {P : Par} (hP : P.Ok)
    (hne : ∃ t < K, roundOptimalPlan K a g θ R t ≠ W t) :
    1 / 2 < roundSoftPolicy P
        (roundPlanChoice g θ K (roundOptimalPlan K a g θ R) W) true ∧
      roundSoftPolicy P
        (roundPlanChoice g θ K (roundOptimalPlan K a g θ R) W) true < 1 := by
  simpa only [roundSoftPolicy] using
    (roundOptimalPlan_choice_strict_bounds_of_ne (K := K) (a := a) (g := g)
      (θ := θ) (R := R) ha0 ha1 hg0 hg1 hθ hR hK hW hP
      (r := softMax P.beta
        (roundPlanChoice g θ K (roundOptimalPlan K a g θ R) W).menu
        (roundPlanChoice g θ K (roundOptimalPlan K a g θ R) W).after)
      (roundPlanChoice_true_le_softMax hP.beta_pos g θ K
        (roundOptimalPlan K a g θ R) W)
      (roundPlanChoice_false_le_softMax hP.beta_pos g θ K
        (roundOptimalPlan K a g θ R) W) hne)

/-- **Exact residual-date canonical policy formula.**  On the fresh `K - t`
round problem, the canonical optimum's probability is the sigmoid of its power
advantage multiplied by the positive power coefficient. -/
theorem roundOptimalPlan_choiceAt_law_true_eq_sigmoid {t K : ℕ} {a g θ R : ℝ}
    {W : ℕ → ℝ} {P : Par} (hP : P.Ok) {r : ℝ}
    (hrV : roundOptimalL (K - t) a g θ R ≤ r)
    (hrW : roundL g θ (K - t) W ≤ r) :
    P.law (roundPlanChoiceAt g θ t K (roundOptimalPlan (K - t) a g θ R) W) r true =
      Real.sigmoid ((P.penalty r + (1 - P.weight r) * P.betaP) *
        (roundOptimalL (K - t) a g θ R - roundL g θ (K - t) W)) := by
  simpa only [roundPlanChoiceAt] using
    (roundOptimalPlan_choice_law_true_eq_sigmoid (K := K - t) (a := a) (g := g)
      (θ := θ) (R := R) (W := W) hP hrV hrW)

/-- At a residual date, the fresh canonical optimum has probability one half
exactly when the feasible residual alternative agrees throughout the remaining
horizon. -/
theorem roundOptimalPlan_choiceAt_eq_half_iff {t K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (ht : t < K)
    {W : ℕ → ℝ} (hW : RoundPlan (K - t) a R W)
    {P : Par} (hP : P.Ok) {r : ℝ}
    (hrV : roundOptimalL (K - t) a g θ R ≤ r)
    (hrW : roundL g θ (K - t) W ≤ r) :
    P.law (roundPlanChoiceAt g θ t K (roundOptimalPlan (K - t) a g θ R) W) r true =
        1 / 2 ↔
      ∀ j < K - t, roundOptimalPlan (K - t) a g θ R j = W j := by
  simpa only [roundPlanChoiceAt] using
    (roundOptimalPlan_choice_eq_half_iff (K := K - t) (a := a) (g := g)
      (θ := θ) (R := R) ha0 ha1 hg0 hg1 hθ hR (by omega) hW hP hrV hrW)

/-- If a feasible residual alternative differs within the remaining horizon,
the fresh canonical optimum's residual-date probability lies strictly between
one half and one. -/
theorem roundOptimalPlan_choiceAt_strict_bounds_of_ne {t K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R)
    {W : ℕ → ℝ} (hW : RoundPlan (K - t) a R W)
    {P : Par} (hP : P.Ok) {r : ℝ}
    (hrV : roundOptimalL (K - t) a g θ R ≤ r)
    (hrW : roundL g θ (K - t) W ≤ r)
    (hne : ∃ j < K - t, roundOptimalPlan (K - t) a g θ R j ≠ W j) :
    1 / 2 < P.law
        (roundPlanChoiceAt g θ t K (roundOptimalPlan (K - t) a g θ R) W) r true ∧
      P.law (roundPlanChoiceAt g θ t K (roundOptimalPlan (K - t) a g θ R) W) r true < 1 := by
  simpa only [roundPlanChoiceAt] using
    (roundOptimalPlan_choice_strict_bounds_of_ne (K := K - t) (a := a) (g := g)
      (θ := θ) (R := R) ha0 ha1 hg0 hg1 hθ hR (by omega) hW hP hrV hrW hne)

/-- At the soft-maximum reference and a residual date, probability one half is
exactly agreement with the fresh canonical optimum throughout the tail. -/
theorem roundOptimalPlan_softPolicyAt_eq_half_iff {t K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (ht : t < K)
    {W : ℕ → ℝ} (hW : RoundPlan (K - t) a R W) {P : Par} (hP : P.Ok) :
    roundSoftPolicy P
      (roundPlanChoiceAt g θ t K (roundOptimalPlan (K - t) a g θ R) W) true = 1 / 2 ↔
        ∀ j < K - t, roundOptimalPlan (K - t) a g θ R j = W j := by
  simpa only [roundPlanChoiceAt] using
    (roundOptimalPlan_softPolicy_eq_half_iff (K := K - t) (a := a) (g := g)
      (θ := θ) (R := R) ha0 ha1 hg0 hg1 hθ hR (by omega) hW hP)

/-- At the soft-maximum reference and a residual date, a differing feasible
tail gives the fresh canonical optimum a probability strictly between one half
and one. -/
theorem roundOptimalPlan_softPolicyAt_strict_bounds_of_ne {t K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R)
    {W : ℕ → ℝ} (hW : RoundPlan (K - t) a R W) {P : Par} (hP : P.Ok)
    (hne : ∃ j < K - t, roundOptimalPlan (K - t) a g θ R j ≠ W j) :
    1 / 2 < roundSoftPolicy P
        (roundPlanChoiceAt g θ t K (roundOptimalPlan (K - t) a g θ R) W) true ∧
      roundSoftPolicy P
        (roundPlanChoiceAt g θ t K (roundOptimalPlan (K - t) a g θ R) W) true < 1 := by
  simpa only [roundPlanChoiceAt] using
    (roundOptimalPlan_softPolicy_strict_bounds_of_ne (K := K - t) (a := a) (g := g)
      (θ := θ) (R := R) ha0 ha1 hg0 hg1 hθ hR (by omega) hW hP hne)

end SafeAgents.TwoRates

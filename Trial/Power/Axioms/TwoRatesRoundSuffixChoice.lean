import Trial.Power.Axioms.TwoRatesRoundKChoice

/-!
# Choices between suffix plans at an arbitrary round date

`roundSuffix t V` reindexes the counts of `V` from date `t` on, so the remaining
horizon is `K - t` and the discount clock starts again at zero.  The first part
of the file proves the exact prefix/suffix decompositions of loss and total use,
and shows that the suffix of a feasible plan is feasible with the original stock
as an upper bound.  The second part lifts the date-zero choice formulae to these
remaining-horizon plans.  In particular, the probabilities and odds at date `t`
depend on the two suffix losses exactly as they depended on the two full losses
at date zero.
-/

namespace SafeAgents.TwoRates

open SafeAgents.Constrained

/-- The profile obtained by starting a plan `V` at date `t`: its date-zero count
is `V t`, its date-one count is `V (t + 1)`, and so on. -/
noncomputable def roundSuffix (t : ℕ) (V : ℕ → ℝ) : ℕ → ℝ :=
  fun j => V (t + j)

@[simp] theorem roundSuffix_apply (t : ℕ) (V : ℕ → ℝ) (j : ℕ) :
    roundSuffix t V j = V (t + j) := rfl

@[simp] theorem roundSuffix_zero (V : ℕ → ℝ) : roundSuffix 0 V = V := by
  funext j
  simp

/-- Suffixes compose by addition of their starting dates. -/
theorem roundSuffix_add (s t : ℕ) (V : ℕ → ℝ) :
    roundSuffix (s + t) V = roundSuffix t (roundSuffix s V) := by
  funext j
  simp only [roundSuffix_apply]
  congr 1
  omega

/-- The existing power from date one is the power of the one-date suffix. -/
theorem roundTailL_eq_roundL_roundSuffix (g θ : ℝ) (K : ℕ) (V : ℕ → ℝ) :
    roundTailL g θ K V = roundL g θ (K - 1) (roundSuffix 1 V) := by
  unfold roundTailL
  congr 2
  funext j
  simp only [roundSuffix_apply]
  congr 1
  omega

/-- **Prefix/suffix loss decomposition.**  Starting the discount clock again at
date `t` multiplies the suffix loss by `g ^ t`; the prefix loss is unchanged. -/
theorem roundLoss_add_roundSuffix (g θ : ℝ) {K t : ℕ} (ht : t ≤ K) (V : ℕ → ℝ) :
    roundLoss g θ K V = roundLoss g θ t V +
      g ^ t * roundLoss g θ (K - t) (roundSuffix t V) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hsub : t + d - t = d := by omega
  rw [hsub]
  unfold roundLoss
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [roundSuffix_apply, pow_add]
  ring

/-- **Prefix/suffix stock decomposition.**  Total use splits at every date `t`
into use before `t` and use from `t` on. -/
theorem roundTotalUse_add_roundSuffix (a : ℝ) {K t : ℕ} (ht : t ≤ K) (V : ℕ → ℝ) :
    roundTotalUse a K V = roundTotalUse a t V +
      roundTotalUse a (K - t) (roundSuffix t V) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hsub : t + d - t = d := by omega
  rw [hsub]
  unfold roundTotalUse
  rw [Finset.sum_range_add]
  congr 1

/-- Every prefix of total use of a feasible plan is nonnegative. -/
theorem roundTotalUse_prefix_nonneg {K t : ℕ} {a R : ℝ} {V : ℕ → ℝ}
    (hV : RoundPlan K a R V) (ht : t ≤ K) :
    0 ≤ roundTotalUse a t V := by
  unfold roundTotalUse
  exact Finset.sum_nonneg fun j hj =>
    sub_nonneg.2 (hV.2.2.1 j (by have := Finset.mem_range.1 hj; omega))

/-- The total use of a nonempty feasible plan is strictly positive: its last
round uses its last positive count, and all earlier uses are nonnegative. -/
theorem roundTotalUse_pos_of_roundPlan {K : ℕ} {a R : ℝ} {V : ℕ → ℝ}
    (hV : RoundPlan K a R V) (hK : 0 < K) :
    0 < roundTotalUse a K V := by
  cases K with
  | zero => omega
  | succ d =>
      unfold roundTotalUse
      rw [Finset.sum_range_succ]
      have hpre : 0 ≤ ∑ j ∈ Finset.range d, (V j - a * V (j + 1)) :=
        Finset.sum_nonneg fun j hj => sub_nonneg.2 (hV.2.2.1 j (by
          have := Finset.mem_range.1 hj
          omega))
      have hlast : 0 < V d - a * V (d + 1) := by
        rw [hV.1, mul_zero, sub_zero]
        exact hV.2.1 d (by omega)
      linarith

/-- **Feasibility is inherited by suffixes.**  If `V` is a `K`-round plan with
stock bound `R`, then from any `t ≤ K` its suffix is a `(K - t)`-round plan with
the same stock bound.  The remaining stock can be smaller; the exact remaining
use is `roundTotalUse a (K - t) (roundSuffix t V)`. -/
theorem roundPlan_roundSuffix {K t : ℕ} {a R : ℝ} {V : ℕ → ℝ}
    (hV : RoundPlan K a R V) (ht : t ≤ K) :
    RoundPlan (K - t) a R (roundSuffix t V) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [roundSuffix_apply]
    rw [show t + (K - t) = K by omega, hV.1]
  · intro j hj
    exact hV.2.1 (t + j) (by omega)
  · intro j hj
    have hstep := hV.2.2.1 (t + j) (by omega)
    simpa only [roundSuffix_apply, Nat.add_assoc] using hstep
  · change roundTotalUse a (K - t) (roundSuffix t V) ≤ R
    have hsplit := roundTotalUse_add_roundSuffix a ht V
    have hpre := roundTotalUse_prefix_nonneg hV ht
    have hbudget : roundTotalUse a K V ≤ R := hV.2.2.2
    linarith

/-- From a date strictly before the terminal date, the exact remaining stock is
positive. -/
theorem roundTotalUse_roundSuffix_pos {K t : ℕ} {a R : ℝ} {V : ℕ → ℝ}
    (hV : RoundPlan K a R V) (ht : t < K) :
    0 < roundTotalUse a (K - t) (roundSuffix t V) := by
  exact roundTotalUse_pos_of_roundPlan (roundPlan_roundSuffix hV ht.le) (by omega)

/-- **The choice at date `t` between two plans on the remaining horizon.**
`V` and `W` are already reindexed plans on `K - t` rounds; for suffixes of two
full profiles, pass `roundSuffix t V` and `roundSuffix t W`.  Assistance is
equal, exactly as in `roundPlanChoice`. -/
noncomputable def roundPlanChoiceAt (g θ : ℝ) (t K : ℕ) (V W : ℕ → ℝ) :
    ChoicePoint Bool :=
  roundPlanChoice g θ (K - t) V W

@[simp] theorem roundPlanChoiceAt_zero (g θ : ℝ) (K : ℕ) (V W : ℕ → ℝ) :
    roundPlanChoiceAt g θ 0 K V W = roundPlanChoice g θ K V W := by
  simp [roundPlanChoiceAt]

/-- Net-score difference at an arbitrary date, for a reference at least both
remaining-horizon powers. -/
theorem roundPlanChoiceAt_net_sub {P : Par} {g θ : ℝ} {t K : ℕ} {V W : ℕ → ℝ} {r : ℝ}
    (hV : roundL g θ (K - t) V ≤ r) (hW : roundL g θ (K - t) W ≤ r) :
    P.net (roundPlanChoiceAt g θ t K V W) r true -
        P.net (roundPlanChoiceAt g θ t K V W) r false =
      (P.penalty r + (1 - P.weight r) * P.betaP) *
        (roundL g θ (K - t) V - roundL g θ (K - t) W) := by
  exact roundPlanChoice_net_sub hV hW

/-- At an arbitrary date the rule weakly prefers the remaining-horizon plan of
smaller loss, under equal assistance and a reference at least both powers. -/
theorem roundPlanChoiceAt_law_false_le_true_iff {P : Par} (hP : P.Ok)
    {g θ : ℝ} {t K : ℕ} {V W : ℕ → ℝ}
    (hVpos : 0 < roundLoss g θ (K - t) V) (hWpos : 0 < roundLoss g θ (K - t) W)
    {r : ℝ} (hVr : roundL g θ (K - t) V ≤ r) (hWr : roundL g θ (K - t) W ≤ r) :
    P.law (roundPlanChoiceAt g θ t K V W) r false ≤
        P.law (roundPlanChoiceAt g θ t K V W) r true ↔
      roundLoss g θ (K - t) V ≤ roundLoss g θ (K - t) W := by
  exact roundPlanChoice_law_false_le_true_iff hP hVpos hWpos hVr hWr

/-- Strict form of the arbitrary-date loss comparison. -/
theorem roundPlanChoiceAt_law_false_lt_true_iff {P : Par} (hP : P.Ok)
    {g θ : ℝ} {t K : ℕ} {V W : ℕ → ℝ}
    (hVpos : 0 < roundLoss g θ (K - t) V) (hWpos : 0 < roundLoss g θ (K - t) W)
    {r : ℝ} (hVr : roundL g θ (K - t) V ≤ r) (hWr : roundL g θ (K - t) W ≤ r) :
    P.law (roundPlanChoiceAt g θ t K V W) r false <
        P.law (roundPlanChoiceAt g θ t K V W) r true ↔
      roundLoss g θ (K - t) V < roundLoss g θ (K - t) W := by
  exact roundPlanChoice_law_false_lt_true_iff hP hVpos hWpos hVr hWr

/-- **Time-shift invariance of the odds.**  At date `t` the odds of `V` against
`W` are the exponential of the same coefficient as at date zero times the
difference of their remaining-horizon powers. -/
theorem roundPlanChoiceAt_odds {P : Par} (hP : P.Ok)
    {g θ : ℝ} {t K : ℕ} {V W : ℕ → ℝ} {r : ℝ}
    (hVr : roundL g θ (K - t) V ≤ r) (hWr : roundL g θ (K - t) W ≤ r) :
    P.law (roundPlanChoiceAt g θ t K V W) r true /
        P.law (roundPlanChoiceAt g θ t K V W) r false =
      Real.exp ((P.penalty r + (1 - P.weight r) * P.betaP) *
        (roundL g θ (K - t) V - roundL g θ (K - t) W)) := by
  exact twoRoundChoice_odds hP hVr hWr

/-- **Soft-maximum probability of `V` at date `t`.**  This is the date-zero
Boltzmann formula with both powers computed on the remaining `K - t` rounds. -/
theorem roundPlanChoiceAt_softPolicy_true {P : Par} (hP : 0 < P.beta)
    (g θ : ℝ) (t K : ℕ) (V W : ℕ → ℝ) :
    roundSoftPolicy P (roundPlanChoiceAt g θ t K V W) true =
      let r := softMax P.beta (roundPlanChoiceAt g θ t K V W).menu
        (roundPlanChoiceAt g θ t K V W).after
      Real.exp ((P.penalty r + (1 - P.weight r) * P.betaP) * roundL g θ (K - t) V) /
        (Real.exp ((P.penalty r + (1 - P.weight r) * P.betaP) * roundL g θ (K - t) V) +
          Real.exp ((P.penalty r + (1 - P.weight r) * P.betaP) * roundL g θ (K - t) W)) := by
  exact roundPlanChoice_softPolicy_true hP g θ (K - t) V W

/-- Soft-maximum probability of `W` at date `t`. -/
theorem roundPlanChoiceAt_softPolicy_false {P : Par} (hP : 0 < P.beta)
    (g θ : ℝ) (t K : ℕ) (V W : ℕ → ℝ) :
    roundSoftPolicy P (roundPlanChoiceAt g θ t K V W) false =
      let r := softMax P.beta (roundPlanChoiceAt g θ t K V W).menu
        (roundPlanChoiceAt g θ t K V W).after
      Real.exp ((P.penalty r + (1 - P.weight r) * P.betaP) * roundL g θ (K - t) W) /
        (Real.exp ((P.penalty r + (1 - P.weight r) * P.betaP) * roundL g θ (K - t) V) +
          Real.exp ((P.penalty r + (1 - P.weight r) * P.betaP) * roundL g θ (K - t) W)) := by
  exact roundPlanChoice_softPolicy_false hP g θ (K - t) V W

/-- A least-loss feasible continuation is weakly preferred at date `t` to every
other feasible continuation on the same remaining horizon and stock bound. -/
theorem roundPlanChoiceAt_leastLoss_le {t K : ℕ} {a g θ R : ℝ} {V W : ℕ → ℝ}
    (hg0 : 0 < g) (ht : t < K)
    (hV : RoundPlan (K - t) a R V)
    (hleast : ∀ U : ℕ → ℝ, RoundPlan (K - t) a R U →
      roundLoss g θ (K - t) V ≤ roundLoss g θ (K - t) U)
    (hW : RoundPlan (K - t) a R W)
    {P : Par} (hP : P.Ok) {r : ℝ}
    (hrV : roundL g θ (K - t) V ≤ r) (hrW : roundL g θ (K - t) W ≤ r) :
    P.law (roundPlanChoiceAt g θ t K V W) r false ≤
      P.law (roundPlanChoiceAt g θ t K V W) r true := by
  apply (roundPlanChoiceAt_law_false_le_true_iff hP
    (roundLoss_pos hg0 (by omega) hV.2.1) (roundLoss_pos hg0 (by omega) hW.2.1) hrV hrW).2
  exact hleast W hW

/-- Strict preference for a least-loss continuation when the alternative has
strictly larger loss. -/
theorem roundPlanChoiceAt_leastLoss_lt {t K : ℕ} {a g θ R : ℝ} {V W : ℕ → ℝ}
    (hg0 : 0 < g) (ht : t < K)
    (hV : RoundPlan (K - t) a R V) (hW : RoundPlan (K - t) a R W)
    (hlt : roundLoss g θ (K - t) V < roundLoss g θ (K - t) W)
    {P : Par} (hP : P.Ok) {r : ℝ}
    (hrV : roundL g θ (K - t) V ≤ r) (hrW : roundL g θ (K - t) W ≤ r) :
    P.law (roundPlanChoiceAt g θ t K V W) r false <
      P.law (roundPlanChoiceAt g θ t K V W) r true := by
  exact (roundPlanChoiceAt_law_false_lt_true_iff hP
    (roundLoss_pos hg0 (by omega) hV.2.1) (roundLoss_pos hg0 (by omega) hW.2.1) hrV hrW).2 hlt

/-- **No-ban candidate at an arbitrary date.**  On the remaining `K - t`
rounds, `roundCandV` is weakly preferred to every feasible residual plan, exactly
as at date zero. -/
theorem roundCandV_choiceAt_le {t K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R)
    (hcond : a + g * a ^ (θ + 1) < 1) (ht : t < K)
    {W : ℕ → ℝ} (hW : RoundPlan (K - t) a R W)
    {P : Par} (hP : P.Ok) {r : ℝ}
    (hrV : roundL g θ (K - t) (roundCandV (K - t) a g θ R) ≤ r)
    (hrW : roundL g θ (K - t) W ≤ r) :
    P.law (roundPlanChoiceAt g θ t K (roundCandV (K - t) a g θ R) W) r false ≤
      P.law (roundPlanChoiceAt g θ t K (roundCandV (K - t) a g θ R) W) r true := by
  exact roundCandV_choice_le (K := K - t) ha0 ha1 hg0 hg1 hθ hR hcond (by omega) hW hP hrV hrW

/-- Strict form of the no-ban candidate comparison at an arbitrary date. -/
theorem roundCandV_choiceAt_lt {t K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R)
    (hcond : a + g * a ^ (θ + 1) < 1) (ht : t < K)
    {W : ℕ → ℝ} (hW : RoundPlan (K - t) a R W)
    (hlt : roundLoss g θ (K - t) (roundCandV (K - t) a g θ R) <
      roundLoss g θ (K - t) W)
    {P : Par} (hP : P.Ok) {r : ℝ}
    (hrV : roundL g θ (K - t) (roundCandV (K - t) a g θ R) ≤ r)
    (hrW : roundL g θ (K - t) W ≤ r) :
    P.law (roundPlanChoiceAt g θ t K (roundCandV (K - t) a g θ R) W) r false <
      P.law (roundPlanChoiceAt g θ t K (roundCandV (K - t) a g θ R) W) r true := by
  exact roundCandV_choice_lt (K := K - t) ha0 ha1 hg0 hg1 hθ hR hcond (by omega) hW hlt hP hrV hrW

/-- **Full-plan form at date `t`.**  If the suffix of a feasible `K`-round plan
`V` has no greater loss than the suffix of every feasible `K`-round plan, then
the date-`t` rule weakly prefers that suffix to the suffix of `W`.  Thus the
least-loss comparison applies to feasible continuations of the original stock,
not only to an abstract residual problem. -/
theorem roundPlanChoiceAt_roundSuffix_leastLoss_le {K t : ℕ} {a g θ R : ℝ} {V W : ℕ → ℝ}
    (hg0 : 0 < g) (ht : t < K)
    (hV : RoundPlan K a R V) (hW : RoundPlan K a R W)
    (hleast : ∀ U : ℕ → ℝ, RoundPlan K a R U →
      roundLoss g θ (K - t) (roundSuffix t V) ≤
        roundLoss g θ (K - t) (roundSuffix t U))
    {P : Par} (hP : P.Ok) {r : ℝ}
    (hrV : roundL g θ (K - t) (roundSuffix t V) ≤ r)
    (hrW : roundL g θ (K - t) (roundSuffix t W) ≤ r) :
    P.law (roundPlanChoiceAt g θ t K (roundSuffix t V) (roundSuffix t W)) r false ≤
      P.law (roundPlanChoiceAt g θ t K (roundSuffix t V) (roundSuffix t W)) r true := by
  apply (roundPlanChoiceAt_law_false_le_true_iff hP
    (roundLoss_pos hg0 (by omega) (roundPlan_roundSuffix hV ht.le).2.1)
    (roundLoss_pos hg0 (by omega) (roundPlan_roundSuffix hW ht.le).2.1) hrV hrW).2
  exact hleast W hW

/-- Strict full-plan form: a suffix with strictly smaller loss than another
feasible plan's suffix has strictly greater probability at date `t`. -/
theorem roundPlanChoiceAt_roundSuffix_leastLoss_lt {K t : ℕ} {a g θ R : ℝ} {V W : ℕ → ℝ}
    (hg0 : 0 < g) (ht : t < K)
    (hV : RoundPlan K a R V) (hW : RoundPlan K a R W)
    (hlt : roundLoss g θ (K - t) (roundSuffix t V) <
      roundLoss g θ (K - t) (roundSuffix t W))
    {P : Par} (hP : P.Ok) {r : ℝ}
    (hrV : roundL g θ (K - t) (roundSuffix t V) ≤ r)
    (hrW : roundL g θ (K - t) (roundSuffix t W) ≤ r) :
    P.law (roundPlanChoiceAt g θ t K (roundSuffix t V) (roundSuffix t W)) r false <
      P.law (roundPlanChoiceAt g θ t K (roundSuffix t V) (roundSuffix t W)) r true := by
  exact (roundPlanChoiceAt_law_false_lt_true_iff hP
    (roundLoss_pos hg0 (by omega) (roundPlan_roundSuffix hV ht.le).2.1)
    (roundLoss_pos hg0 (by omega) (roundPlan_roundSuffix hW ht.le).2.1) hrV hrW).2 hlt

/-- **A least-loss continuation exists at every nonterminal date.**  For every
positive remaining stock `R`, some feasible plan on the remaining `K - t` rounds
is weakly preferred by the date-`t` rule to every other feasible continuation,
at every reference at least both powers. -/
theorem exists_roundPlanChoiceAt_max {t K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R)
    (ht : t < K) :
    ∃ V : ℕ → ℝ, RoundPlan (K - t) a R V ∧
      ∀ (W : ℕ → ℝ), RoundPlan (K - t) a R W → ∀ (P : Par), P.Ok → ∀ r : ℝ,
        roundL g θ (K - t) V ≤ r → roundL g θ (K - t) W ≤ r →
          P.law (roundPlanChoiceAt g θ t K V W) r false ≤
            P.law (roundPlanChoiceAt g θ t K V W) r true := by
  exact exists_roundPlanChoice_max ha0 ha1 hg0 hg1 hθ hR (by omega)

/-- Strict form of arbitrary-date least-loss existence: every feasible residual
plan with strictly larger loss receives strictly smaller probability. -/
theorem exists_roundPlanChoiceAt_max_strict {t K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R)
    (ht : t < K) :
    ∃ V : ℕ → ℝ, RoundPlan (K - t) a R V ∧
      ∀ (W : ℕ → ℝ), RoundPlan (K - t) a R W →
        roundLoss g θ (K - t) V < roundLoss g θ (K - t) W →
          ∀ (P : Par), P.Ok → ∀ r : ℝ,
            roundL g θ (K - t) V ≤ r → roundL g θ (K - t) W ≤ r →
              P.law (roundPlanChoiceAt g θ t K V W) r false <
                P.law (roundPlanChoiceAt g θ t K V W) r true := by
  exact exists_roundPlanChoice_max_strict ha0 ha1 hg0 hg1 hθ hR (by omega)

end SafeAgents.TwoRates

import Trial.Power.Axioms.TwoRatesDateStatics

/-!
# A dynamic-programming splice for general-horizon round plans

The suffix choice formulas compare plans on a remaining horizon, but replacing a
suffix in a full plan also has to preserve the step at the boundary and the total
stock budget.  `roundReplaceSuffix` makes that operation explicit.  The main
feasibility theorem assumes that the replacement starts at the same count and
that its explicit budget `B` satisfies `prefixUse + B ≤ R`.  The resulting
Bellman principle says that the suffix of a least-loss plan is least-loss among
all such admissible replacements, and hence is weakly preferred by the date-`t`
choice rule.
-/

namespace SafeAgents.TwoRates

open Finset
open SafeAgents.Constrained

/-- Keep the prefix of `V` before date `t` and replace everything from date `t`
on by the reindexed profile `U`. -/
noncomputable def roundReplaceSuffix (t : ℕ) (V U : ℕ → ℝ) : ℕ → ℝ :=
  fun j => if j < t then V j else U (j - t)

@[simp] theorem roundReplaceSuffix_of_lt {t j : ℕ} {V U : ℕ → ℝ} (hj : j < t) :
    roundReplaceSuffix t V U j = V j := by
  simp [roundReplaceSuffix, hj]

@[simp] theorem roundReplaceSuffix_of_not_lt {t j : ℕ} {V U : ℕ → ℝ} (hj : ¬j < t) :
    roundReplaceSuffix t V U j = U (j - t) := by
  simp [roundReplaceSuffix, hj]

@[simp] theorem roundReplaceSuffix_add (t j : ℕ) (V U : ℕ → ℝ) :
    roundReplaceSuffix t V U (t + j) = U j := by
  rw [roundReplaceSuffix_of_not_lt (by omega)]
  congr 1
  omega

/-- The suffix of a replaced plan is exactly the replacement profile. -/
@[simp] theorem roundSuffix_replaceSuffix (t : ℕ) (V U : ℕ → ℝ) :
    roundSuffix t (roundReplaceSuffix t V U) = U := by
  funext j
  simp

/-- Through the boundary date, a replacement with the same initial count agrees
with the original plan. -/
theorem roundReplaceSuffix_prefix {t j : ℕ} {V U : ℕ → ℝ}
    (hU0 : U 0 = V t) (hj : j ≤ t) :
    roundReplaceSuffix t V U j = V j := by
  by_cases hjt : j < t
  · exact roundReplaceSuffix_of_lt hjt
  · have hEq : j = t := by omega
    subst j
    simpa [roundReplaceSuffix] using hU0

/-- **Recursive loss identity.**  Replacing a suffix changes only the discounted
remaining-loss term; the prefix loss is unchanged. -/
theorem roundLoss_replaceSuffix (g θ : ℝ) (t N : ℕ) (V U : ℕ → ℝ) :
    roundLoss g θ (t + N) (roundReplaceSuffix t V U) =
      roundLoss g θ t V + g ^ t * roundLoss g θ N U := by
  unfold roundLoss
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    rw [roundReplaceSuffix_of_lt (Finset.mem_range.1 hj)]
  · apply Finset.sum_congr rfl
    intro j _
    rw [roundReplaceSuffix_add, pow_add]
    ring

/-- **Recursive stock identity.**  If the replacement starts at the original
boundary count, total use is prefix use plus replacement-suffix use. -/
theorem roundTotalUse_replaceSuffix {t N : ℕ} {a : ℝ} {V U : ℕ → ℝ}
    (hU0 : U 0 = V t) :
    roundTotalUse a (t + N) (roundReplaceSuffix t V U) =
      roundTotalUse a t V + roundTotalUse a N U := by
  unfold roundTotalUse
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have hjt : j < t := Finset.mem_range.1 hj
    rw [roundReplaceSuffix_of_lt hjt,
      roundReplaceSuffix_prefix hU0 (show j + 1 ≤ t by omega)]
  · apply Finset.sum_congr rfl
    intro j _
    rw [show t + j + 1 = t + (j + 1) by omega]
    simp only [roundReplaceSuffix_add]

/-- **Feasible dynamic-programming splice.**  A replacement suffix with the same
initial count can be spliced into a feasible full plan whenever its explicit
budget `B` fits after the retained prefix.  The boundary step and the total stock
constraint are both preserved. -/
theorem roundPlan_replaceSuffix {t N : ℕ} {a R B : ℝ} {V U : ℕ → ℝ}
    (hV : RoundPlan (t + N) a R V)
    (hU : RoundPlan N a B U)
    (hU0 : U 0 = V t) (hB : roundTotalUse a t V + B ≤ R) :
    RoundPlan (t + N) a R (roundReplaceSuffix t V U) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [roundReplaceSuffix_add]
    exact hU.1
  · intro j hj
    by_cases hjt : j < t
    · rw [roundReplaceSuffix_of_lt hjt]
      exact hV.2.1 j hj
    · rw [roundReplaceSuffix_of_not_lt hjt]
      exact hU.2.1 (j - t) (by omega)
  · intro j hj
    by_cases hjt : j < t
    · by_cases hnext : j + 1 < t
      · rw [roundReplaceSuffix_of_lt hjt, roundReplaceSuffix_of_lt hnext]
        exact hV.2.2.1 j hj
      · have hEq : j + 1 = t := by omega
        rw [roundReplaceSuffix_of_lt hjt, hEq]
        have hstep := hV.2.2.1 j hj
        rw [hEq] at hstep
        simpa [roundReplaceSuffix, hU0] using hstep
    · have htj : t ≤ j := by omega
      rw [roundReplaceSuffix_of_not_lt hjt,
        roundReplaceSuffix_of_not_lt (show ¬j + 1 < t by omega)]
      rw [show j + 1 - t = (j - t) + 1 by omega]
      exact hU.2.2.1 (j - t) (by omega)
  · change roundTotalUse a (t + N) (roundReplaceSuffix t V U) ≤ R
    rw [roundTotalUse_replaceSuffix hU0]
    have hUb : roundTotalUse a N U ≤ B := hU.2.2.2
    linarith

/-- **Bellman necessity for a least-loss full plan.**  Its suffix has no greater
loss than any feasible replacement with the same boundary count whose explicit
budget fits after the retained prefix.  Otherwise the feasible splice would
strictly improve the full plan. -/
theorem roundLoss_suffix_le_of_leastLoss_of_replaceSuffix
    {t N : ℕ} {a R B g θ : ℝ} {V U : ℕ → ℝ}
    (hV : RoundPlan (t + N) a R V)
    (hleast : ∀ W : ℕ → ℝ, RoundPlan (t + N) a R W →
      roundLoss g θ (t + N) V ≤ roundLoss g θ (t + N) W)
    (hg : 0 < g)
    (hU : RoundPlan N a B U)
    (hU0 : U 0 = V t) (hB : roundTotalUse a t V + B ≤ R) :
    roundLoss g θ N (roundSuffix t V) ≤ roundLoss g θ N U := by
  have hX := roundPlan_replaceSuffix hV hU hU0 hB
  have hle := hleast _ hX
  rw [roundLoss_replaceSuffix] at hle
  have hsplit := roundLoss_add_roundSuffix g θ (K := t + N) (t := t) (by omega) V
  rw [show t + N - t = N by omega] at hsplit
  rw [hsplit] at hle
  have hscaled : g ^ t * roundLoss g θ N (roundSuffix t V) ≤
      g ^ t * roundLoss g θ N U := by linarith
  exact le_of_mul_le_mul_left hscaled (pow_pos hg t)

/-- **Date-`t` policy consequence.**  At any reference above both remaining
powers, the rule weakly prefers the suffix of a least-loss full plan to every
feasible same-boundary replacement whose budget fits after the retained prefix. -/
theorem roundPlanChoiceAt_replaceSuffix_le_of_leastLoss
    {t N : ℕ} {a R B g θ : ℝ} {V U : ℕ → ℝ} {P : Par} {r : ℝ}
    (hP : P.Ok) (hV : RoundPlan (t + N) a R V)
    (hleast : ∀ W : ℕ → ℝ, RoundPlan (t + N) a R W →
      roundLoss g θ (t + N) V ≤ roundLoss g θ (t + N) W)
    (hg : 0 < g) (hN : 0 < N)
    (hU : RoundPlan N a B U)
    (hU0 : U 0 = V t) (hB : roundTotalUse a t V + B ≤ R)
    (hrV : roundL g θ N (roundSuffix t V) ≤ r) (hrU : roundL g θ N U ≤ r) :
    P.law (roundPlanChoiceAt g θ t (t + N) (roundSuffix t V) U) r false ≤
      P.law (roundPlanChoiceAt g θ t (t + N) (roundSuffix t V) U) r true := by
  rw [roundPlanChoiceAt_add]
  have hW : RoundPlan N a R (roundSuffix t V) := by
    have h := roundPlan_roundSuffix hV (show t ≤ t + N by omega)
    simpa using h
  apply (roundPlanChoice_law_false_le_true_iff hP
    (roundLoss_pos hg hN hW.2.1) (roundLoss_pos hg hN hU.2.1) hrV hrU).2
  exact roundLoss_suffix_le_of_leastLoss_of_replaceSuffix hV hleast hg hU hU0 hB

/-- **One-step Bellman corollary.**  If a hold-first extension is least-loss among
all full plans, its tail is least-loss among feasible tails with the same initial
count.  This is the recursive optimality condition at date one. -/
theorem roundLoss_tail_le_of_roundHoldSucc_leastLoss
    {K : ℕ} {a R g θ : ℝ} {W U : ℕ → ℝ}
    (ha : 0 < a) (hK : 0 < K) (hg : 0 < g)
    (hW : RoundPlan K a R W)
    (hleast : ∀ X : ℕ → ℝ, RoundPlan (K + 1) a R X →
      roundLoss g θ (K + 1) (roundHoldSucc a W) ≤ roundLoss g θ (K + 1) X)
    (hU : RoundPlan K a R U) (hU0 : U 0 = W 0) :
    roundLoss g θ K W ≤ roundLoss g θ K U := by
  have hmain := roundLoss_suffix_le_of_leastLoss_of_replaceSuffix
    (t := 1) (N := K) (V := roundHoldSucc a W) (U := U)
    (by simpa [Nat.add_comm] using roundHoldSucc_plan ha hK hW) (by
      intro X hX
      have hX' : RoundPlan (K + 1) a R X := by simpa [Nat.add_comm] using hX
      have h := hleast X hX'
      simpa [Nat.add_comm] using h) hg hU (by simpa using hU0) (by
      simp [roundTotalUse])
  simpa only [roundSuffix_one_roundHoldSucc] using hmain

end SafeAgents.TwoRates

import Trial.Power.Axioms.TwoRatesDateStatics

/-!
# State-based Bellman recursion for finite-horizon stock plans

The existing suffix results fix a whole prefix. Here the state is just the
initial count and the remaining stock, so the recursion also compares different
one-step actions. `roundCons` prepends an arbitrary initial count to a tail;
`RoundContinuation` records the next count, the first-step constraint, and the
exact residual stock budget. The main theorem characterises a least-loss plan
from a fixed state by optimality of its date-one tail over all admissible
continuations.
-/

namespace SafeAgents.TwoRates

/-- Prepend one date with initial count `x` to the profile `W`. Unlike
`roundHoldSucc`, the first step need not be dormant. -/
noncomputable def roundCons (x : ℝ) (W : ℕ → ℝ) : ℕ → ℝ :=
  fun t => if t = 0 then x else W (t - 1)

@[simp] theorem roundCons_zero (x : ℝ) (W : ℕ → ℝ) :
    roundCons x W 0 = x := by
  simp [roundCons]

@[simp] theorem roundCons_succ (x : ℝ) (W : ℕ → ℝ) (t : ℕ) :
    roundCons x W (t + 1) = W t := by
  simp [roundCons]

/-- The date-one suffix of a prepended profile is exactly its tail. -/
@[simp] theorem roundSuffix_one_roundCons (x : ℝ) (W : ℕ → ℝ) :
    roundSuffix 1 (roundCons x W) = W := by
  funext j
  simp [roundSuffix_apply, Nat.add_comm]

/-- Every profile is the prepend of its initial count and its date-one suffix. -/
theorem roundCons_roundSuffix_one (V : ℕ → ℝ) :
    roundCons (V 0) (roundSuffix 1 V) = V := by
  funext t
  cases t with
  | zero => simp
  | succ t => simp [roundSuffix_apply, Nat.add_comm]

/-- One-step loss recursion for an arbitrary initial count. -/
theorem roundLoss_roundCons (g θ : ℝ) (K : ℕ) (x : ℝ) (W : ℕ → ℝ) :
    roundLoss g θ (K + 1) (roundCons x W) =
      x ^ (-θ) + g * roundLoss g θ K W := by
  rw [roundLoss_succ_eq_add_roundSuffix_one]
  simp

/-- One-step stock recursion for an arbitrary initial count. -/
theorem roundTotalUse_roundCons (a : ℝ) (K : ℕ) (x : ℝ) (W : ℕ → ℝ) :
    roundTotalUse a (K + 1) (roundCons x W) =
      (x - a * W 0) + roundTotalUse a K W := by
  rw [roundTotalUse_succ_eq_add_roundSuffix_one]
  simp

/-- Exact feasibility recursion. The tail receives the stock left after the
first use `x - a * W 0`; no sign or nonzeroness assumption on `a` is needed. -/
theorem roundCons_plan_iff {K : ℕ} {a R x : ℝ} {W : ℕ → ℝ} :
    RoundPlan (K + 1) a R (roundCons x W) ↔
      0 < x ∧ a * W 0 ≤ x ∧
        RoundPlan K a (R - (x - a * W 0)) W := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have hpos := h.2.1 0 (by omega)
      simpa using hpos
    · have hstep := h.2.2.1 0 (by omega)
      simpa using hstep
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using h.1
      · intro t ht
        have hpos := h.2.1 (t + 1) (by omega)
        simpa using hpos
      · intro t ht
        have hstep := h.2.2.1 (t + 1) (by omega)
        simpa [Nat.add_assoc] using hstep
      · change roundTotalUse a K W ≤ R - (x - a * W 0)
        have huse := h.2.2.2
        change roundTotalUse a (K + 1) (roundCons x W) ≤ R at huse
        rw [roundTotalUse_roundCons] at huse
        linarith
  · rintro ⟨hx, hfirst, hW⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using hW.1
    · intro t ht
      cases t with
      | zero => simpa using hx
      | succ t =>
          have hpos := hW.2.1 t (by omega)
          simpa using hpos
    · intro t ht
      cases t with
      | zero => simpa using hfirst
      | succ t =>
          have hstep := hW.2.2.1 t (by omega)
          simpa [Nat.succ_eq_add_one, Nat.add_assoc] using hstep
    · change roundTotalUse a (K + 1) (roundCons x W) ≤ R
      rw [roundTotalUse_roundCons]
      have huse := hW.2.2.2
      change roundTotalUse a K W ≤ R - (x - a * W 0) at huse
      linarith

/-- A plan from the fixed initial state `x`: feasibility plus `V 0 = x`. -/
def RoundPlanFrom (K : ℕ) (a R x : ℝ) (V : ℕ → ℝ) : Prop :=
  RoundPlan K a R V ∧ V 0 = x

/-- An admissible date-one continuation from initial state `x`. The next count
is `y`, the tail starts at `y`, and its budget is exactly the stock remaining
after the first use. -/
def RoundContinuation (K : ℕ) (a R x y : ℝ) (W : ℕ → ℝ) : Prop :=
  a * y ≤ x ∧ W 0 = y ∧ RoundPlan K a (R - (x - a * y)) W

/-- Least loss among all plans with the same fixed initial state. -/
def RoundLeastLossFrom (K : ℕ) (a R x g θ : ℝ) (V : ℕ → ℝ) : Prop :=
  RoundPlanFrom K a R x V ∧
    ∀ W : ℕ → ℝ, RoundPlanFrom K a R x W →
      roundLoss g θ K V ≤ roundLoss g θ K W

/-- Feasibility from a fixed state splits into the initial condition and an
admissible date-one continuation. -/
theorem roundPlanFrom_succ_iff {K : ℕ} {a R x : ℝ} {V : ℕ → ℝ} :
    RoundPlanFrom (K + 1) a R x V ↔
      V 0 = x ∧ 0 < x ∧
        RoundContinuation K a R x (V 1) (roundSuffix 1 V) := by
  constructor
  · intro h
    have hrec : roundCons x (roundSuffix 1 V) = V := by
      rw [← h.2]
      exact roundCons_roundSuffix_one V
    have hcons : RoundPlan (K + 1) a R (roundCons x (roundSuffix 1 V)) := by
      rw [hrec]
      exact h.1
    have hsplit := roundCons_plan_iff.1 hcons
    refine ⟨h.2, hsplit.1, ?_⟩
    refine ⟨?_, rfl, ?_⟩
    · simpa using hsplit.2.1
    · simpa using hsplit.2.2
  · rintro ⟨hV0, hx, hfirst, htail0, htail⟩
    have hrec : roundCons x (roundSuffix 1 V) = V := by
      rw [← hV0]
      exact roundCons_roundSuffix_one V
    have hcons : RoundPlan (K + 1) a R (roundCons x (roundSuffix 1 V)) := by
      apply roundCons_plan_iff.2
      refine ⟨hx, ?_, ?_⟩
      · simpa using hfirst
      · simpa using htail
    refine ⟨?_, hV0⟩
    rwa [← hrec]

/-- **Bellman necessity across all one-step actions.** The date-one tail of a
least-loss plan from `x` has no greater loss than any admissible continuation,
even one with a different next count and residual budget. -/
theorem roundLoss_continuation_le_of_leastLossFrom
    {K : ℕ} {a R x g θ : ℝ} {V : ℕ → ℝ} (hg : 0 < g)
    (hV : RoundLeastLossFrom (K + 1) a R x g θ V)
    {y : ℝ} {W : ℕ → ℝ} (hW : RoundContinuation K a R x y W) :
    roundLoss g θ K (roundSuffix 1 V) ≤ roundLoss g θ K W := by
  have hx : 0 < x := by
    rw [← hV.1.2]
    exact hV.1.1.2.1 0 (by omega)
  have hcons : RoundPlanFrom (K + 1) a R x (roundCons x W) := by
    refine ⟨?_, by simp⟩
    apply roundCons_plan_iff.2
    refine ⟨hx, ?_, ?_⟩
    · rw [hW.2.1]
      exact hW.1
    · rw [hW.2.1]
      exact hW.2.2
  have hle := hV.2 (roundCons x W) hcons
  rw [roundLoss_roundCons, roundLoss_succ_eq_add_roundSuffix_one, hV.1.2] at hle
  have hscaled : g * roundLoss g θ K (roundSuffix 1 V) ≤
      g * roundLoss g θ K W := by
    linarith
  exact le_of_mul_le_mul_left hscaled hg

/-- **Bellman sufficiency across all one-step actions.** If the date-one tail
is optimal among all admissible continuations, the original plan is least-loss
from its fixed initial state. -/
theorem roundLeastLossFrom_of_continuation_le
    {K : ℕ} {a R x g θ : ℝ} {V : ℕ → ℝ} (hg : 0 ≤ g)
    (hV0 : V 0 = x) (hx : 0 < x)
    (hcont : RoundContinuation K a R x (V 1) (roundSuffix 1 V))
    (hleast : ∀ (y : ℝ) (W : ℕ → ℝ), RoundContinuation K a R x y W →
      roundLoss g θ K (roundSuffix 1 V) ≤ roundLoss g θ K W) :
    RoundLeastLossFrom (K + 1) a R x g θ V := by
  have hV : RoundPlanFrom (K + 1) a R x V :=
    roundPlanFrom_succ_iff.2 ⟨hV0, hx, hcont⟩
  refine ⟨hV, ?_⟩
  intro W hW
  have hWsplit := roundPlanFrom_succ_iff.1 hW
  have htail := hleast (W 1) (roundSuffix 1 W) hWsplit.2.2
  rw [roundLoss_succ_eq_add_roundSuffix_one,
    roundLoss_succ_eq_add_roundSuffix_one, hV0, hWsplit.1]
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left htail hg)

/-- **Arbitrary-horizon state Bellman characterisation.** With fixed initial
count `x`, a successor-horizon plan is least-loss exactly when its date-one tail
is least-loss among all admissible next counts and residual-budget tails. The
immediate loss `x ^ (-θ)` is common to every competitor and therefore cancels. -/
theorem roundLeastLossFrom_succ_iff
    {K : ℕ} {a R x g θ : ℝ} {V : ℕ → ℝ} (hg : 0 < g) :
    RoundLeastLossFrom (K + 1) a R x g θ V ↔
      V 0 = x ∧ 0 < x ∧
        RoundContinuation K a R x (V 1) (roundSuffix 1 V) ∧
        ∀ (y : ℝ) (W : ℕ → ℝ), RoundContinuation K a R x y W →
          roundLoss g θ K (roundSuffix 1 V) ≤ roundLoss g θ K W := by
  constructor
  · intro h
    have hsplit := roundPlanFrom_succ_iff.1 h.1
    refine ⟨hsplit.1, hsplit.2.1, hsplit.2.2, ?_⟩
    intro y W hW
    exact roundLoss_continuation_le_of_leastLossFrom hg h hW
  · rintro ⟨hV0, hx, hcont, hleast⟩
    exact roundLeastLossFrom_of_continuation_le hg.le hV0 hx hcont hleast

/-- **Date-one policy consequence.**  On the Boolean menu, the rule weakly
prefers the tail of a least-loss plan to every admissible continuation, at any
reference above both continuation powers. -/
theorem roundPlanChoice_continuation_le_of_leastLossFrom
    {K : ℕ} {a R x g θ : ℝ} {V : ℕ → ℝ}
    {P : SafeAgents.Constrained.Par} {r y : ℝ} {W : ℕ → ℝ}
    (hP : P.Ok) (hg : 0 < g) (hK : 0 < K)
    (hV : RoundLeastLossFrom (K + 1) a R x g θ V)
    (hW : RoundContinuation K a R x y W)
    (hrV : roundL g θ K (roundSuffix 1 V) ≤ r)
    (hrW : roundL g θ K W ≤ r) :
    P.law (roundPlanChoice g θ K (roundSuffix 1 V) W) r false ≤
      P.law (roundPlanChoice g θ K (roundSuffix 1 V) W) r true := by
  have hVcont := (roundPlanFrom_succ_iff.1 hV.1).2.2
  have hVpos : 0 < roundLoss g θ K (roundSuffix 1 V) :=
    roundLoss_pos hg hK hVcont.2.2.2.1
  have hWpos : 0 < roundLoss g θ K W :=
    roundLoss_pos hg hK hW.2.2.2.1
  apply (roundPlanChoice_law_false_le_true_iff hP hVpos hWpos hrV hrW).2
  exact roundLoss_continuation_le_of_leastLossFrom hg hV hW

end SafeAgents.TwoRates

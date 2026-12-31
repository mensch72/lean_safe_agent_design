import Trial.Power.Axioms.TwoRatesGeneralHorizonBellman

/-!
# Recursive finite-horizon Bellman certificates for fixed-state stock plans

`Trial.Power.Axioms.TwoRatesGeneralHorizonBellman` characterises a least-loss
plan on a successor horizon by optimality of its date-one continuation.  This
module iterates that characterisation through the whole finite horizon.  The
inductive predicate `RoundBellmanFrom` records both the optimal first
continuation and a Bellman certificate for its tail.  No existence of a
minimiser is assumed: the main equivalence applies precisely when a fixed-state
least-loss plan is given.
-/

namespace SafeAgents.TwoRates

/-- A finite-horizon Bellman certificate from the fixed initial count `x` and
stock budget `R`.  At zero horizon it is just feasibility.  At a successor
horizon it contains the optimal date-one continuation, a recursive certificate
for that continuation from its own count and exact residual budget, and the
comparison with every other admissible date-one continuation. -/
inductive RoundBellmanFrom : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → (ℕ → ℝ) → Prop where
  | base {a R x g θ : ℝ} {V : ℕ → ℝ} :
      RoundPlanFrom 0 a R x V → RoundBellmanFrom 0 a R x g θ V
  | step {K : ℕ} {a R x g θ : ℝ} {V : ℕ → ℝ}
      (hV0 : V 0 = x) (hx : 0 < x)
      (hcont : RoundContinuation K a R x (V 1) (roundSuffix 1 V))
      (htail : RoundBellmanFrom K a (R - (x - a * V 1)) (V 1) g θ
        (roundSuffix 1 V))
      (hleast : ∀ (y : ℝ) (W : ℕ → ℝ), RoundContinuation K a R x y W →
        roundLoss g θ K (roundSuffix 1 V) ≤ roundLoss g θ K W) :
      RoundBellmanFrom (K + 1) a R x g θ V

/-- The zero-horizon Bellman certificate is feasibility; every feasible
zero-horizon plan has loss zero and is therefore least-loss. -/
theorem roundBellmanFrom_zero_iff {a R x g θ : ℝ} {V : ℕ → ℝ} :
    RoundBellmanFrom 0 a R x g θ V ↔ RoundLeastLossFrom 0 a R x g θ V := by
  constructor
  · intro h
    cases h with
    | base hV =>
        refine ⟨hV, ?_⟩
        intro W _hW
        simp [roundLoss]
  · intro h
    exact RoundBellmanFrom.base h.1

/-- One-step unfolding of a recursive Bellman certificate. -/
theorem roundBellmanFrom_succ_iff {K : ℕ} {a R x g θ : ℝ} {V : ℕ → ℝ} :
    RoundBellmanFrom (K + 1) a R x g θ V ↔
      V 0 = x ∧ 0 < x ∧
        RoundContinuation K a R x (V 1) (roundSuffix 1 V) ∧
        RoundBellmanFrom K a (R - (x - a * V 1)) (V 1) g θ
          (roundSuffix 1 V) ∧
        ∀ (y : ℝ) (W : ℕ → ℝ), RoundContinuation K a R x y W →
          roundLoss g θ K (roundSuffix 1 V) ≤ roundLoss g θ K W := by
  constructor
  · intro h
    cases h with
    | step hV0 hx hcont htail hleast =>
        exact ⟨hV0, hx, hcont, htail, hleast⟩
  · rintro ⟨hV0, hx, hcont, htail, hleast⟩
    exact RoundBellmanFrom.step hV0 hx hcont htail hleast

/-- The date-one tail of a fixed-state least-loss plan is itself least-loss
from its own initial count and the exact residual stock budget. -/
theorem roundLeastLossFrom_tail_of_leastLossFrom
    {K : ℕ} {a R x g θ : ℝ} {V : ℕ → ℝ} (hg : 0 < g)
    (hV : RoundLeastLossFrom (K + 1) a R x g θ V) :
    RoundLeastLossFrom K a (R - (x - a * V 1)) (V 1) g θ
      (roundSuffix 1 V) := by
  have hsplit := (roundLeastLossFrom_succ_iff hg).1 hV
  have hcont := hsplit.2.2.1
  refine ⟨⟨hcont.2.2, hcont.2.1⟩, ?_⟩
  intro W hW
  apply hsplit.2.2.2 (V 1) W
  exact ⟨hcont.1, hW.2, hW.1⟩

/-- **Arbitrary-finite-horizon Bellman recursion.**  A recursive Bellman
certificate is exactly a least-loss plan from the same fixed initial state.
The proof inducts on the whole horizon, not merely on a single prepend. -/
theorem roundBellmanFrom_iff_leastLossFrom
    {a R x g θ : ℝ} {V : ℕ → ℝ} (hg : 0 < g) (K : ℕ) :
    RoundBellmanFrom K a R x g θ V ↔ RoundLeastLossFrom K a R x g θ V := by
  induction K generalizing a R x V with
  | zero => exact roundBellmanFrom_zero_iff
  | succ K ih =>
      constructor
      · intro h
        rcases roundBellmanFrom_succ_iff.1 h with
          ⟨hV0, hx, hcont, _htail, hleast⟩
        exact roundLeastLossFrom_of_continuation_le hg.le hV0 hx hcont hleast
      · intro hV
        have hsplit := (roundLeastLossFrom_succ_iff hg).1 hV
        have htailLeast := roundLeastLossFrom_tail_of_leastLossFrom hg hV
        have htail : RoundBellmanFrom K a (R - (x - a * V 1)) (V 1) g θ
            (roundSuffix 1 V) :=
          (ih (a := a) (R := R - (x - a * V 1)) (x := V 1)
            (V := roundSuffix 1 V)).2 htailLeast
        exact roundBellmanFrom_succ_iff.2
          ⟨hsplit.1, hsplit.2.1, hsplit.2.2.1, htail, hsplit.2.2.2⟩

/-- **Optimal-policy prepend.**  If `W` is a recursively certified optimal
continuation from `y` and has least loss among all admissible first
continuations from `x`, then prepending `x` gives a recursively certified
optimal plan.  This is the constructor used by backward induction. -/
theorem roundBellmanFrom_roundCons
    {K : ℕ} {a R x y g θ : ℝ} {W : ℕ → ℝ} (hx : 0 < x)
    (hcont : RoundContinuation K a R x y W)
    (htail : RoundBellmanFrom K a (R - (x - a * y)) y g θ W)
    (hleast : ∀ (z : ℝ) (Z : ℕ → ℝ), RoundContinuation K a R x z Z →
      roundLoss g θ K W ≤ roundLoss g θ K Z) :
    RoundBellmanFrom (K + 1) a R x g θ (roundCons x W) := by
  apply roundBellmanFrom_succ_iff.2
  refine ⟨by simp, hx, ?_, ?_, ?_⟩
  · simpa [hcont.2.1] using hcont
  · simpa [hcont.2.1] using htail
  · intro z Z hZ
    simpa using hleast z Z hZ

/-- **Least-loss prepend recursion.**  This is the arbitrary-`K` Bellman
equivalence specialised to a plan built by `roundCons`.  The next count is
`W 0`, and the tail budget is exactly what remains after the first use. -/
theorem roundLeastLossFrom_roundCons_iff
    {K : ℕ} {a R x g θ : ℝ} {W : ℕ → ℝ} (hg : 0 < g) :
    RoundLeastLossFrom (K + 1) a R x g θ (roundCons x W) ↔
      0 < x ∧ RoundContinuation K a R x (W 0) W ∧
        RoundLeastLossFrom K a (R - (x - a * W 0)) (W 0) g θ W ∧
        ∀ (z : ℝ) (Z : ℕ → ℝ), RoundContinuation K a R x z Z →
          roundLoss g θ K W ≤ roundLoss g θ K Z := by
  constructor
  · intro h
    have hB : RoundBellmanFrom (K + 1) a R x g θ (roundCons x W) :=
      (roundBellmanFrom_iff_leastLossFrom hg (K + 1)).2 h
    rcases roundBellmanFrom_succ_iff.1 hB with
      ⟨_hV0, hx, hcont, htail, hleast⟩
    have htailLeast := (roundBellmanFrom_iff_leastLossFrom hg K).1 htail
    refine ⟨hx, ?_, ?_, ?_⟩
    · simpa using hcont
    · simpa using htailLeast
    · intro z Z hZ
      simpa using hleast z Z hZ
  · rintro ⟨hx, hcont, htailLeast, hleast⟩
    apply (roundBellmanFrom_iff_leastLossFrom hg (K + 1)).1
    apply roundBellmanFrom_roundCons hx hcont _ hleast
    exact (roundBellmanFrom_iff_leastLossFrom hg K).2 htailLeast

/-- **Optimal-policy extraction.**  Every recursive certificate splits into
its certified optimal tail and the first-continuation comparison. -/
theorem roundBellmanFrom_tail_and_least
    {K : ℕ} {a R x g θ : ℝ} {V : ℕ → ℝ}
    (hV : RoundBellmanFrom (K + 1) a R x g θ V) :
    RoundBellmanFrom K a (R - (x - a * V 1)) (V 1) g θ
        (roundSuffix 1 V) ∧
      ∀ (y : ℝ) (W : ℕ → ℝ), RoundContinuation K a R x y W →
        roundLoss g θ K (roundSuffix 1 V) ≤ roundLoss g θ K W := by
  exact (roundBellmanFrom_succ_iff.1 hV).2.2.2

end SafeAgents.TwoRates

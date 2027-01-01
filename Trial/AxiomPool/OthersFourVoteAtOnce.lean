import Trial.AxiomPool.OthersManyVotePlay

/-!
# A correlated four-sided whole-play vote

The three-voter coalition forcing theorems in `FourVotePlay.lean` let the other three voters
determine the result against any one voter.  This file proves the complementary phenomenon: in
every positive number of rounds, one correlated plan of all four voters gives each terminal result
probability `1/2`.  The construction uses one initial common coin and then repeats the announced
unanimous vote.
-/

namespace SafeAgents.VoteManyPlay

open Finset
open SafeAgents
open SafeAgents.Others

/-- A history-dependent correlated behavioural plan of all `k` voters. -/
def JointPlanK (k : ℕ) {Ω : Type} : VoteContestK k Ω → Type
  | .done _ => Unit
  | .vote next => (Profile k → ℝ) × ((a : Profile k) → JointPlanK k (next a))

/-- All local lots of a correlated plan are laws. -/
def JointOkK {k : ℕ} {Ω : Type} : (T : VoteContestK k Ω) → JointPlanK k T → Prop
  | .done _, _ => True
  | .vote next, σ => IsLaw σ.1 ∧ ∀ a, JointOkK (next a) (σ.2 a)

/-- The mean terminal value under a correlated plan of all voters. -/
noncomputable def jointReachK {k : ℕ} {Ω : Type} (u : Ω → ℝ) :
    (T : VoteContestK k Ω) → JointPlanK k T → ℝ
  | .done ω, _ => u ω
  | .vote next, σ => ∑ a : Profile k, σ.1 a * jointReachK u (next a) (σ.2 a)

/-- The correlated plan in which every voter always votes `b`. -/
noncomputable def unanimousJointPlan {k : ℕ} (b : Bool) {Ω : Type} :
    (T : VoteContestK k Ω) → JointPlanK k T
  | .done _ => ()
  | .vote next =>
      (Pi.single (allProfileK (k := k) b) (1 : ℝ),
        fun a => unanimousJointPlan b (next a))

theorem unanimousJointPlan_ok {k : ℕ} (b : Bool) {Ω : Type} :
    ∀ T : VoteContestK k Ω, JointOkK T (unanimousJointPlan b T)
  | .done _ => trivial
  | .vote next => ⟨point_law _, fun a => unanimousJointPlan_ok b (next a)⟩

/-- Evaluating a unanimous correlated plan selects its unanimous continuation. -/
theorem jointReachK_unanimous_vote {k : ℕ} {Ω : Type} (u : Ω → ℝ) (b : Bool)
    (next : Profile k → VoteContestK k Ω) :
    jointReachK u (.vote next) (unanimousJointPlan b (.vote next)) =
      jointReachK u (next (allProfileK b))
        (unanimousJointPlan b (next (allProfileK b))) := by
  simp only [jointReachK, unanimousJointPlan]
  rw [pure_sum]

@[simp] theorem marginK_allProfileK_true {k : ℕ} :
    marginK (allProfileK (k := k) true) = (k : ℤ) := by
  simp [marginK, allProfileK]

@[simp] theorem marginK_allProfileK_false {k : ℕ} :
    marginK (allProfileK (k := k) false) = -(k : ℤ) := by
  simp [marginK, allProfileK]

/-- Exact terminal value under permanent unanimous `true` voting. -/
theorem jointReachK_unanimous_true {k : ℕ} (g : Bool) :
    ∀ (r : ℕ) (d : ℤ),
      jointReachK (payoffK g) (tallyK k r d)
        (unanimousJointPlan (k := k) true (tallyK k r d)) =
        payoffK g (decide (0 < d + (k : ℤ) * (r : ℤ))) := by
  intro r
  induction r with
  | zero =>
      intro d
      simp [tallyK, jointReachK]
  | succ r ih =>
      intro d
      simp only [tallyK]
      rw [jointReachK_unanimous_vote, marginK_allProfileK_true, ih]
      have harith : d + (k : ℤ) + (k : ℤ) * (r : ℤ) =
          d + (k : ℤ) * ((r + 1 : ℕ) : ℤ) := by
        push_cast
        ring
      rw [harith]

/-- Exact terminal value under permanent unanimous `false` voting. -/
theorem jointReachK_unanimous_false {k : ℕ} (g : Bool) :
    ∀ (r : ℕ) (d : ℤ),
      jointReachK (payoffK g) (tallyK k r d)
        (unanimousJointPlan (k := k) false (tallyK k r d)) =
        payoffK g (decide (0 < d - (k : ℤ) * (r : ℤ))) := by
  intro r
  induction r with
  | zero =>
      intro d
      simp [tallyK, jointReachK]
  | succ r ih =>
      intro d
      simp only [tallyK]
      rw [jointReachK_unanimous_vote, marginK_allProfileK_false, ih]
      have harith : d + -(k : ℤ) - (k : ℤ) * (r : ℤ) =
          d - (k : ℤ) * ((r + 1 : ℕ) : ℤ) := by
        push_cast
        ring
      rw [harith]

/-- One initial fair common coin between unanimous `true` and unanimous `false`; after the first
round the publicly observed unanimous vote is repeated forever. -/
noncomputable def commonJointPlan {k : ℕ} :
    ∀ (r : ℕ) (d : ℤ), JointPlanK (k + 1) (tallyK (k + 1) r d)
  | 0, _ => ()
  | r + 1, d =>
      (fun a => (1 / 2 : ℝ) *
          ((Pi.single (allProfileK (k := k + 1) true) (1 : ℝ) : Profile (k + 1) → ℝ) a) +
          (1 / 2 : ℝ) *
          ((Pi.single (allProfileK (k := k + 1) false) (1 : ℝ) : Profile (k + 1) → ℝ) a),
        fun a => unanimousJointPlan (a 0) (tallyK (k + 1) r (d + marginK a)))

theorem commonJointPlan_ok {k : ℕ} :
    ∀ (r : ℕ) (d : ℤ), JointOkK (tallyK (k + 1) r d) (commonJointPlan r d)
  | 0, _ => trivial
  | r + 1, d => by
      simp only [commonJointPlan, tallyK, JointOkK]
      refine ⟨SafeAgents.VoteWholePlay.half_point_law _ _, ?_⟩
      intro a
      exact unanimousJointPlan_ok _ _

/-- The initial common coin gives either terminal result probability one half in every positive
number of rounds, for any positive number of voters. -/
theorem jointReachK_common_votePlay {k : ℕ} (r : ℕ) (g : Bool) :
    jointReachK (payoffK g) (votePlayK (k + 1) (r + 1))
      (commonJointPlan (k := k) (r + 1) 0) = 1 / 2 := by
  simp only [votePlayK, commonJointPlan, tallyK, jointReachK]
  rw [SafeAgents.VoteWholePlay.sum_half_point]
  simp only [allProfileK, marginK_allProfileK_true, marginK_allProfileK_false, zero_add,
    jointReachK_unanimous_true, jointReachK_unanimous_false]
  have hk : (0 : ℤ) < ((k + 1 : ℕ) : ℤ) := by positivity
  have hprod : 0 ≤ ((k + 1 : ℕ) : ℤ) * (r : ℤ) := by positivity
  have htrue : 0 < ((k + 1 : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ) * (r : ℤ) := by omega
  have hfalse : ¬ 0 < -((k + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) * (r : ℤ) := by omega
  rw [decide_eq_true htrue, decide_eq_false hfalse]
  cases g <;> norm_num [payoffK]

/-- **The four-sided whole-play `vote_atOnce` phenomenon.**  In every positive number of rounds
there is a valid correlated plan of all four voters under which both terminal results have
probability exactly `1/2`. -/
theorem four_vote_atOnce {r : ℕ} (hr : 0 < r) :
    ∃ σ : JointPlanK 4 (votePlayK 4 r), JointOkK (votePlayK 4 r) σ ∧
      ∀ g : Bool, jointReachK (payoffK g) (votePlayK 4 r) σ = 1 / 2 := by
  cases r with
  | zero => omega
  | succ r =>
      refine ⟨commonJointPlan (k := 3) (r + 1) 0, ?_, ?_⟩
      · simpa only [votePlayK] using commonJointPlan_ok (k := 3) (r + 1) 0
      · intro g
        simpa only [votePlayK] using jointReachK_common_votePlay (k := 3) r g

end SafeAgents.VoteManyPlay

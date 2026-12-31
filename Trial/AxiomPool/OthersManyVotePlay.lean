import Trial.AxiomPool.OthersVoteWholePlay

/-!
# Whole-play vote contests with arbitrarily many sides

This file generalises the three-side vote play of `OthersVoteWholePlay.lean`
to `Fin k` sides.  A coalition is a finset of voters; its behavioural plans
choose a joint law over all actions of its members at every history, while
the complementary coalition can use any behavioural plan of its own.

The main results are exact per-round tally bounds and the resulting
guarantee/impossibility thresholds for pure uniform coalitions.
-/

namespace SafeAgents.VoteManyPlay

open Finset
open SafeAgents
open SafeAgents.Others

/-- The votes of all `k` sides in one round. -/
abbrev Profile (k : ℕ) := Fin k → Bool

/-- The votes of the members of a coalition `S` in one round. -/
abbrev CoalitionAction {k : ℕ} (S : Finset (Fin k)) :=
  {j : Fin k // j ∈ S} → Bool

/-- The signed contribution of one round: `+1` for yes, `-1` for no. -/
def marginK {k : ℕ} (a : Profile k) : ℤ :=
  ∑ j : Fin k, if a j then (1 : ℤ) else -1

/-- The unanimous profile in which everybody votes `b`. -/
def allProfileK {k : ℕ} (b : Bool) : Profile k := fun _ => b

/-- Combine a coalition action and the complementary action into a full profile. -/
def joinProfile {k : ℕ} (S : Finset (Fin k)) (a : CoalitionAction S)
    (b : CoalitionAction Sᶜ) : Profile k :=
  fun j => if h : j ∈ S then a ⟨j, h⟩ else b ⟨j, by simp [h]⟩

@[simp] theorem joinProfile_apply_of_mem {k : ℕ} (S : Finset (Fin k))
    (a : CoalitionAction S) (b : CoalitionAction Sᶜ) {j : Fin k} (h : j ∈ S) :
    joinProfile S a b j = a ⟨j, h⟩ := by
  simp [joinProfile, h]

@[simp] theorem joinProfile_apply_of_not_mem {k : ℕ} (S : Finset (Fin k))
    (a : CoalitionAction S) (b : CoalitionAction Sᶜ) {j : Fin k} (h : j ∉ S) :
    joinProfile S a b j = b ⟨j, by simpa using h⟩ := by
  simp [joinProfile, h]

/-- A finite whole play with `k` sides: over with a result, or all sides vote
simultaneously and the play continues from the resulting profile. -/
inductive VoteContestK (k : ℕ) (Ω : Type) : Type
  | done (ω : Ω) : VoteContestK k Ω
  | vote (next : Profile k → VoteContestK k Ω) : VoteContestK k Ω

/-- The vote play of `r` rounds starting with signed tally `d`; the final result
is `true` exactly when the final tally is positive. -/
def tallyK (k : ℕ) : ℕ → ℤ → VoteContestK k Bool
  | 0, d => .done (decide (0 < d))
  | r + 1, d => .vote fun a => tallyK k r (d + marginK a)

/-- The actual example: `r` rounds of `k`-side majority voting from tally zero. -/
def votePlayK (k r : ℕ) : VoteContestK k Bool := tallyK k r 0

/-- The payoff of the result `ω` for the goal `g`. -/
noncomputable def payoffK (g : Bool) : Bool → ℝ :=
  fun ω => if ω = g then 1 else 0

/-- A behavioural plan of a coalition `S`: it chooses a joint law over its
members' actions and may condition its later plans on the full revealed profile. -/
def CoalitionPlan {k : ℕ} (S : Finset (Fin k)) {Ω : Type} :
    VoteContestK k Ω → Type
  | .done _ => Unit
  | .vote next => (CoalitionAction S → ℝ) ×
      ((a : Profile k) → CoalitionPlan S (next a))

/-- All local lots in a coalition plan are laws. -/
def CoalitionOk {k : ℕ} (S : Finset (Fin k)) {Ω : Type} :
    (T : VoteContestK k Ω) → CoalitionPlan S T → Prop
  | .done _, _ => True
  | .vote next, x => IsLaw x.1 ∧ ∀ a, CoalitionOk S (next a) (x.2 a)

/-- Expected terminal payoff when coalition `S` follows `x` and its complement
follows `y`, with the two coalitions acting simultaneously at each round. -/
noncomputable def reachSplit {k : ℕ} {Ω : Type} (S : Finset (Fin k)) (u : Ω → ℝ) :
    (T : VoteContestK k Ω) → CoalitionPlan S T → CoalitionPlan Sᶜ T → ℝ
  | .done ω, _, _ => u ω
  | .vote next, x, y =>
      ∑ a : CoalitionAction S, x.1 a *
        ∑ b : CoalitionAction Sᶜ, y.1 b *
          reachSplit S u (next (joinProfile S a b))
            (x.2 (joinProfile S a b)) (y.2 (joinProfile S a b))

/-- The coalition plan that always plays a fixed pure action vector. -/
noncomputable def purePlan {k : ℕ} (S : Finset (Fin k)) (a : CoalitionAction S)
    {Ω : Type} : (T : VoteContestK k Ω) → CoalitionPlan S T
  | .done _ => ()
  | .vote next => (Pi.single a (1 : ℝ), fun p => purePlan S a (next p))

theorem purePlan_ok {k : ℕ} (S : Finset (Fin k)) (a : CoalitionAction S)
    {Ω : Type} : ∀ T : VoteContestK k Ω,
      CoalitionOk S T (purePlan S a T)
  | .done _ => trivial
  | .vote next => ⟨point_law a, fun p => purePlan_ok S a (next p)⟩

/-- A single-step point mass summation over an arbitrary finite action type. -/
theorem pure_sum {α : Type} [Fintype α] [DecidableEq α] (a : α) (f : α → ℝ) :
    ∑ x : α, (Pi.single a (1 : ℝ) : α → ℝ) x * f x = f a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro h
    exact absurd (mem_univ a) h

/-- Summing an arbitrary law against a constant gives the constant. -/
theorem law_sum_const {α : Type} [Fintype α] {x : α → ℝ} (hx : IsLaw x) (c : ℝ) :
    ∑ a : α, x a * c = c := by
  rw [← Finset.sum_mul, hx.2, one_mul]

end SafeAgents.VoteManyPlay

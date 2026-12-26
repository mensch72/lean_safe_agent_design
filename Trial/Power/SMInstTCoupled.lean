import Trial.Power.SMSplitGoalUnit

/-!
# Trial: Splitting a wait while the humans' goals stay coupled: the possible definitions compared

`notes/phase-a-g-semimarkov.md`, Section 3.6 (ruling 112). The path of P along a play asks that
all admissible splits of the waits agree on P at every age before the end. With `SplitOf`, which
leaves the humans of the split free, no play of a positive duration has a path
(`TimedSit.not_instPath_of_pos`). This file states the variants of the coupling side by side, as
split conditions of `Trial/Power/SMSplitGoalUnit.lean`, for review; the examples are in
`Trial/Power/SMInstTCoupledEx.lean`:

* `goalUnit` (there): the split carries the counted humans and their goals. The goals at the new
  states are free, and two goals may be merged into one. **Not enough**: a goal that holds nowhere
  may hold in the middle of a wait (`not_instPathBy_goalUnit`, proved: a play of a positive
  duration has no path, in every situation with one human who has a goal that always holds and a
  goal that never holds).
* `goalStrictUnit` (there): as `goalUnit`, and no goal holds at a new state. By hand: a goal that
  holds at a start state then does not hold during the wait after it, so the capability for it
  drops below 1 as soon as the wait begins ((C3-t)); and the power there depends on the law from
  the new states, which is free.
* `heldUnit` (new): as `goalUnit`, no two goals are merged, and at a new state exactly the goals
  hold that hold at the start state whose wait it splits (`TimedSit.HeldSplitOf`). **Non-empty**:
  `instPathBy_heldUnit` and `exists_instPathBy_heldUnit` (proved: a play of the duration 1 with
  a constant path, for a human whose two goals always hold).
* `quietUnit` (new): as `heldUnit`, the law of the start states under every pursued goal is kept,
  and a new state brings no news: from it the later start states have the law that they have from
  the state whose wait it splits, given that the event is still pending
  (`TimedSit.QuietSplitOf`; `TimedSit.quietSplitOf_refl`: every situation is one of itself).

**Open**: whether `quietUnit` gives every play of an admissible situation a path. By hand, two
quiet splits agree at every age before the end of the play under (C1c), (I1a) and (P1a), since
they fix the law of the hitting time of every goal (the event is then pending with a positive
probability under every goal, as chance draws its time before the actions); `heldUnit` does not
fix this law for a goal that does not hold yet. The
existence of a quiet split at every age needs a construction whose new states do not reveal the
outcome of the event (the states `cutMid` of `SafeAgents/Power/Axioms/SMSplitExposure*.lean`
reveal it), and weak coverage at the new states. The first theorem of the level T in these
readings is open too, and is not stated here.
-/

namespace SafeAgents

namespace TimedSit

/-! ### The variants -/

/-- **the new start state `z` lies in the wait of `w`**: some history of the split from an old
start state passes `z`, and `w` is the last old state that it passes before `z`.

* `σ`: the timed situation whose waits are split
* `σ'`: the timed situation with the split waits
* `ι`: the map of the states of `σ` to those of `σ'`
* `new`: the states of `σ'` that are not images
* `w`: the start state of `σ`
* `z`: the state of `σ'`

The result is that proposition. -/
def InWaitOf (σ σ' : TimedSit ℝ) (ι : σ.X → σ'.X) (new : σ'.X → Bool) (w : σ.X) (z : σ'.X) :
    Prop :=
  new z = true ∧ ∃ (x : σ.X) (hist : List (Move σ'.S σ'.X)) (a a' b : List σ'.X),
    σ.start x = true ∧ σ'.W.IsHistory (ι x) hist ∧ σ'.W.startSeq (ι x) hist = a ++ z :: b ∧
    a.filter (fun y => !new y) = a' ++ [ι w]

/-- **a goal-coupled split that holds the goals during the waits** (a meaning for review):
`GoalSplitOf`, no two goals of a counted human are merged by `γ`, and at a new state in the wait
of `w` exactly the goals hold that hold at `w`.

Why this form: P at the age `u` is meant as the power while the state `w` lasts, so what holds at
`w` holds during its wait. `GoalSplitOf` leaves the goals at the new states free, and allows two
goals with one set of states to become one goal, which changes the number of goals and so P.

* `σ`: the timed situation whose waits are split
* `σ'`: the timed situation with the split waits
* `ι`: the map of the states of `σ` to those of `σ'`
* `new`: the states of `σ'` that are not images
* `μ`: the map of the movers
* `γ`: the map of the goal labels

The result is that proposition. -/
def HeldSplitOf (σ σ' : TimedSit ℝ) (ι : σ.X → σ'.X) (new : σ'.X → Bool) (μ : σ.S.M → σ'.S.M)
    (γ : σ.Γ → σ'.Γ) : Prop :=
  σ.GoalSplitOf σ' ι new μ γ ∧
  (∀ h g₁ g₂, σ.IsGoal h g₁ → σ.IsGoal h g₂ → γ g₁ = γ g₂ → g₁ = g₂) ∧
  ∀ w z, σ.InWaitOf σ' ι new w z → ∀ h g, σ'.target (μ h) (γ g) z = σ.target h g w

/-- **the event pending at the start of a history is later than `s`**: the first move of the
history, if any, has an event time after `s` (the event time is fixed by the first draw of an
event, `EventTimes.keep`).

* `σ`: the timed situation
* `s`: the time
* `hist`: the history

The result is that proposition. -/
def Pending (σ : TimedSit ℝ) (s : ℝ) (hist : List (Move σ.S σ.X)) : Prop :=
  ∀ m ∈ hist.head?, s < σ.τ m.y

open Classical in
/-- **a split that brings no news** (a meaning for review): `HeldSplitOf`; under every goal that a
counted human pursues, the law of the start states with their times from an old start state, the
new states left out, is that of `σ`; and a new state `z` in the wait of `w` lies after `w` in
time, and the later old start states with their times have, from `z`, the law that they have from
`w` given that the event of `w` is still pending at the time of `z`.

Why this form: P at `z` reads the law of the hitting times of the goals from `z`. `SplitOf` fixes
a law from the old start states only, and only under the plain behaviour. The last clause fixes it
from `z`, without knowledge of the outcome of the pending event. The laws are compared by the
expectations of all functions `F` of the list of start states with their times; the clause is
multiplied by the probability that the event is pending.

* `σ`: the timed situation whose waits are split
* `σ'`: the timed situation with the split waits
* `ι`: the map of the states of `σ` to those of `σ'`
* `new`: the states of `σ'` that are not images
* `μ`: the map of the movers
* `γ`: the map of the goal labels

The result is that proposition. -/
def QuietSplitOf (σ σ' : TimedSit ℝ) (ι : σ.X → σ'.X) (new : σ'.X → Bool) (μ : σ.S.M → σ'.S.M)
    (γ : σ.Γ → σ'.Γ) : Prop :=
  σ.HeldSplitOf σ' ι new μ γ ∧
  (∀ h g x, σ.IsGoal h g → σ.start x = true → ∀ F : List (σ'.X × ℝ) → ℝ,
    (σ'.law (μ h) (γ g) (ι x)).expect
        (fun l => F (((σ'.W.startSeq (ι x) l).filter fun y => !new y).map fun y => (y, σ'.t y)))
      = (σ.law h g x).expect
        fun l => F ((σ.W.startSeq x l).map fun y => (ι y, σ.t y))) ∧
  ∀ w z, σ.InWaitOf σ' ι new w z → σ.t w < σ'.t z ∧
    ∀ h g, σ.IsGoal h g → ∀ F : List (σ'.X × ℝ) → ℝ,
      (σ'.law (μ h) (γ g) z).expect
          (fun l => F (((σ'.W.startSeq z l).filter fun y => !new y).map fun y => (y, σ'.t y)))
        * (σ.law h g w).expect (fun l => if σ.Pending (σ'.t z) l then 1 else 0)
      = (σ.law h g w).expect fun l => if σ.Pending (σ'.t z) l then
          F ((σ.W.startSeq w l).tail.map fun y => (ι y, σ.t y)) else 0

/-- **Every situation is a quiet split of itself**, with no new state.

* `σ`: the timed situation

The result is `σ.QuietSplitOf σ id (fun _ => false) id id`. -/
theorem quietSplitOf_refl (σ : TimedSit ℝ) : σ.QuietSplitOf σ id (fun _ => false) id id := by
  have hS : σ.SplitOf σ id fun _ => false := by
    refine ⟨fun _ => rfl, fun _ => rfl, fun _ hx => hx, fun x _ => ?_⟩
    have e : (fun l : List (σ.X × ℝ) => l.filter fun p => !(fun _ : σ.X => false) p.1)
        = fun l => l.map fun p => (id p.1, p.2) := by
      funext l
      simp
    exact congrArg (fun f => ((σ.startTimesLaw x).map f).toFinsupp) e
  refine ⟨⟨⟨hS, (List.map_id _).symm, fun _ => (List.map_id _).symm, fun _ => rfl,
    fun _ _ => Iff.rfl, fun _ g _ => ⟨g, rfl⟩, fun _ _ => rfl, fun _ _ _ => rfl⟩,
    fun _ _ _ _ _ e => e, fun _ _ h => absurd h.1 Bool.false_ne_true⟩, fun h g x _ _ F => ?_,
    fun _ _ h => absurd h.1 Bool.false_ne_true⟩
  simp

end TimedSit

/-- Unit weights and a goal-coupled split that holds the goals during the waits
(`TimedSit.HeldSplitOf`).

* `σ`, `σ'`, `ι`, `new`: the situation, its split, the embedding and the new states

The result is that proposition. -/
def heldUnit : SplitCond := fun σ σ' ι new =>
  σ'.Unit ∧ ∃ (μ : σ.S.M → σ'.S.M) (γ : σ.Γ → σ'.Γ), σ.HeldSplitOf σ' ι new μ γ

/-- Unit weights and a split that brings no news (`TimedSit.QuietSplitOf`).

* `σ`, `σ'`, `ι`, `new`: the situation, its split, the embedding and the new states

The result is that proposition. -/
def quietUnit : SplitCond := fun σ σ' ι new =>
  σ'.Unit ∧ ∃ (μ : σ.S.M → σ'.S.M) (γ : σ.Γ → σ'.Γ), σ.QuietSplitOf σ' ι new μ γ

/-- **The conditions grow stronger**: `quietUnit` implies `heldUnit`, which implies `goalUnit`.

* `σ`, `σ'`: the situation and its split (implicit)
* `ι`, `new`: the embedding and the new states (implicit)

The result is the two implications. -/
theorem splitCond_chain {σ σ' : TimedSit ℝ} {ι : σ.X → σ'.X} {new : σ'.X → Bool} :
    (quietUnit σ σ' ι new → heldUnit σ σ' ι new) ∧
      (heldUnit σ σ' ι new → goalUnit σ σ' ι new) :=
  ⟨fun ⟨hU, μ, γ, h⟩ => ⟨hU, μ, γ, h.1⟩, fun ⟨hU, μ, γ, h⟩ => ⟨hU, μ, γ, h.1⟩⟩

end SafeAgents

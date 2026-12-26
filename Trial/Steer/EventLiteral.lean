import Trial.Steer.EventProp3
import Trial.Steer.EventEx

/-!
# Trial: A greedy recursion that promises more than the overseer can do, with a counterexample

In Section 4 of the steerability note the overseer's action in a step has no effect on the robot's
action in this step.  So the greedy overseer of the note prevents the next action until the next
step begins, and in this step already prepares the action after it.  For goals read event by event
the same recursion, with the state at the next waypoint in place of the next state, is
`literalCap`: the overseer prepares the event in which the first cell is tested, and when this event
starts, the recursion goes on with the remaining goal, as if the overseer were free again.

* `literalCap_single`: for goals of one cell this is the optimum.
* `LiteralBound` states part (a) of Proposition 3 for `literalCap`; `not_literalBound` refutes it.
  In the example the overseer's one move in the tested event can either keep the robot from the
  first cell or prepare the second, but not both; `literalCap` counts both.

The repaired statement is `eventProp3a`, in which each plan lasts until its event ends.  On the
note's own model the goals have the note's capabilities, also under the note's greedy overseer:
`Trial/Steer/EventImage.lean`.
-/

namespace SafeAgents

namespace Steerability

open EventGameForm LayeredModel

variable {S : GameSig} {X K D C : Type} [DecidableEq C]

/-- **the greedy recursion of the steerability note with the state at the next waypoint** in place
of the next state: `Ĉ^(c, g)(x) = ∑_{x'} σ(x, c)(x') P(the next event avoids c | x') Ĉ^g(x')`, where
`x'` is the state in which the event in progress ends.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Semiring K]`: the arithmetic of the scalars
* `G`: the game form
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `ρ`: the greedy plans

The two unnamed arguments are the goal and the state.  The result is a scalar. -/
def literalCap [Semiring K] (G : EventGameForm S X K D) (r : S.M) (cellOf : EventBehaviour S → C)
    (ρ : C → Option (EventBehaviour S) → StatePolicy S X K) : List C → X → K
  | [], _ => 1
  | c :: g, x => (eventRest G r (fun _ => ρ c none) (G.rank x) [] x).expect fun p =>
      eventValue G r cellOf (fun q => ρ c q.1) p.2 (some [], [c]) * literalCap G r cellOf ρ g p.2

/-- for goals of one cell the literal recursion gives the optimum.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Semiring K]`, `[LinearOrder K]`, `[WaitWF D]`: the arithmetic and the order of the scalars, and
  the well-formedness of laws of waiting times
* `G`: the game form
* `hG`: the well-formedness of `G`
* `h`: the overseer
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `σ`: the state policy of the other movers
* `ρ`: the plans
* `hρ`: the hypothesis that they are greedy
* `c`: the cell
* `x`: the state

The result is the equation. -/
theorem literalCap_single [Semiring K] [LinearOrder K] [WaitWF D] (G : EventGameForm S X K D)
    (hG : G.WF) (h r : S.M) (cellOf : EventBehaviour S → C) (σ : StatePolicy S X K)
    (ρ : C → Option (EventBehaviour S) → StatePolicy S X K) (hρ : IsEventGreedy G h r cellOf σ ρ)
    (c : C) (x : X) :
    literalCap G r cellOf ρ [c] x = eventOptValue G h r cellOf (fun _ => σ) x (none, [c]) := by
  rw [← hρ.best c none x, eventValue_none_eq G hG.rank_lt r cellOf (fun q => ρ c q.1)
    (fun q => (hρ.policy c q.1).onMenu) c [] _ [] x le_rfl]
  simp only [literalCap, mul_one]

/-- **part (a) of Proposition 3 for the literal recursion**: for greedy plans it is at most the
optimal capability.  It has no parameters; the leading ∀ binds the signature `S`, the states `X`,
the cells `C` (compared), the form `G`, the overseer `h`, the robot `r`, the cell map, the state
policy `σ`, the plans `ρ`, the goal `g` and the state `x`.  It is false: `not_literalBound`. -/
def LiteralBound : Prop :=
  ∀ (S : GameSig) (X C : Type) [DecidableEq C] (G : EventGameForm S X ℚ), G.WF → ∀ (h r : S.M)
    (cellOf : EventBehaviour S → C) (σ : StatePolicy S X ℚ), σ.IsPolicyAtDraws G → ∀ ρ,
      IsEventGreedy G h r cellOf σ ρ → ∀ (g : List C) (x : X),
        literalCap G r cellOf ρ g x ≤ eventCapOpt G h r cellOf (fun _ => σ) g x

namespace EventEx

/-- the script of the refutation: the robot ends the event in progress; then the overseer and the
robot move in the first counted event, and the robot alone in the second.  It has no parameters. -/
def tension : EventGameForm sig (ℕ × Bool) ℚ :=
  form [(.robot, true), (.overseer, false), (.robot, true), (.robot, true)]

/-- the robot's policy in the refutation: it copies the overseer's action in the first counted event
and plays the opposite action in the second; the overseer's part is not read.  It has no
parameters. -/
def tensionPolicy : StatePolicy sig (ℕ × Bool) ℚ := fun _ x =>
  FinDist.pure (if x.1 = 2 then x.2 else if x.1 = 3 then !x.2 else false)

/-- `tensionPolicy` is a policy at the draws.  It has no parameters. -/
theorem tensionPolicy_policy : tensionPolicy.IsPolicyAtDraws tension :=
  policy_form _ _ fun _ _ => FinDist.isProb_pure _

/-- the optimal values: the overseer can avoid the robot's action `true` in the first counted event,
and it can avoid it in the event after the one that has just started, but it cannot avoid it in
both.  It has no parameters. -/
theorem tension_values :
    eventOptValue tension .overseer .robot oneCell (fun _ => tensionPolicy) (1, false)
        (some [], [some true]) = 1 ∧
      eventOptValue tension .overseer .robot oneCell (fun _ => tensionPolicy) (1, false)
        (none, [some true]) = 1 ∧
      eventCapOpt tension .overseer .robot oneCell (fun _ => tensionPolicy)
        [some true, some true] (0, false) = 0 := by
  decide +kernel

/-- **the literal recursion is not a lower bound**: in the example it gives 1 for the goal "not
`true`, then not `true`", which no overseer can reach.  It has no parameters. -/
theorem not_literalBound : ¬ LiteralBound := by
  intro hall
  have hwf := form_wf [(.robot, true), (.overseer, false), (.robot, true), (.robot, true)]
  obtain ⟨ρ, hρ⟩ := exists_isEventGreedy tension hwf .overseer .robot oneCell tensionPolicy
    tensionPolicy_policy
  have hle := hall sig (ℕ × Bool) (Option Bool) tension hwf .overseer .robot oneCell tensionPolicy
    tensionPolicy_policy ρ hρ [some true, some true] (0, false)
  rw [tension_values.2.2] at hle
  have hro : ρ (some true) none .robot = tensionPolicy .robot :=
    hρ.others (some true) none .robot (by decide)
  have hrest : eventRest tension .robot (fun _ => ρ (some true) none) 4 [] (0, false)
      = FinDist.pure ([(.robot, false)], (1, false)) := by
    simp [eventRest, moveLaw, tension, form, hro, tensionPolicy, FinDist.bind, FinDist.pure,
      FinDist.map, robotPart]
  have h1 : literalCap tension .robot oneCell ρ [some true, some true] (0, false) = 1 := by
    rw [literalCap, show tension.rank (0, false) = 4 from rfl, hrest, FinDist.expect_pure,
      literalCap_single tension hwf .overseer .robot oneCell tensionPolicy ρ hρ, tension_values.2.1,
      hρ.best (some true) (some []) (1, false), tension_values.1, mul_one]
  rw [h1] at hle
  exact absurd hle (by norm_num)

end EventEx

end Steerability

end SafeAgents

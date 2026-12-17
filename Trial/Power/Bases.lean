import SafeAgents.Power.Axioms.Bases
import SafeAgents.Power.Axioms.C
import SafeAgents.Power.Axioms.I
import SafeAgents.Power.Axioms.T
import Trial.Power.Operations

/-!
# Trial: robot-policy bases of C and of L (rulings 63 and 69)

Phase A, step 1 (`notes/phase-a-move.md`) moved the definitions and the proved theorems of this
file, unchanged, to `SafeAgents/Power/Axioms/Bases.lean`. What stays here: the theorems whose proofs
are left as `sorry`.

The specification is `notes/robot-policy-bases.md`.  A *basis* fixes the behaviour of the AI
players under which a value is computed: the planned policy itself (the EMPO paper's basis), a
reference policy (passive), the worst case (adversarial), or the planned policy left for a fixed
alternative at most once and for good, with a probability per unit of time (switching).

* **Bases that are maps** are operations on objects (`RoundGACObject.planned`, `.passive`,
  `.switching`; `RoundLBasis.planned`, `.passive`, `.switching`), so every reading of part (e)
  applies to the candidate they give.
* **Bases that are worst cases** are named properties relating two objects: `B` is adversarial
  for `C` if it takes the least value wherever one exists (`RoundGACObject.IsAdversarialOf`,
  `.IsSwitchEvilOf`, `RoundLPObject.IsAdversarialOf`, `GACObject.IsAdversarialOf`).  Over a
  generic ordered field a least value over randomised policies need not exist; the forms over a
  finite list of policies (`adversarialOver`) and over the real numbers (`adversarialInf`) are
  defined beside it.
* **The switch flag** is a component of the state of the computation (`RoundModel.withSwitch`).
  On the general layer the probability of staying unswitched during a move is the discount
  weight of its wait at the switch rate (`switchStay`); an event with no wait, or of duration 0,
  carries no switch (`switchStay_none`, `switchStay_fixed_zero`).
* **The minimiser reads the AI players' information states** (ruling 65): on the general layer the
  minimum ranges over the profiles that are policies, which are laws per event type and information
  state. On the Round domain the robot's policy reads the state, the special case.  The state-wise
  minimum of the library is a lower bound (`gacMinOver_le_profile`, stated).
* By ruling 74 (c) the switching basis is the only model of the hedge against a robot that turns
  adversarial or stops acting; no other form of it is defined here.
* *14 December 2026, ruling 57* (`notes/model-design.md`, Section 8.1a): on the general layer the
  rule is a part of the object.  `GACObject.passive` keeps the rule of `C`;
  `GACObject.IsAdversarialOf` compares the values of `B` and `C` without a rule argument and asks
  that `B` has the rule of `C` (before, both were evaluated at one rule given as an input), a
  change of scope.  The bases on the Round domain are unchanged.

The readings of level C and L in `Trial/Power/Axioms/` are those for the planned basis
(`forBasisC_planned`, `lpAtB_planned`, `axiomL1aB_planned`, `axiomL1bB_planned`).
-/

namespace SafeAgents

variable {K : Type} {n : ℕ}

/-! ### The general layer -/

/-- **the state-wise minimum is a lower bound of the adversarial capability** (ruling 65): the
capability with the action stage of the modeller's own movers replaced by the minimum over their
menus at each state is at most the capability under every profile that is a policy.

Status: stated; the proof compares the two staged recursions state by state (every profile that is a
policy gives, at each state, a mixture of the actions of the menu).

In a formula: `C_min(x) ≤ C_σ(x)`, where `C_min` is `gacMinOver` with the own movers' action
stage replaced by the minimum over their menus (the believed players following `π_H(a)` of `h`)
and `C_σ` is `gac` under the closed policy in which the own movers follow `σ`; both with the
weight `w`, the reach goal `tg` and continuation 0 at terminal states.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `S`: the signature of the game (movers, event types, information states, actions)
* `Γ`, `A`, `X`: the goal labels, the aims and the states
* `W`: the world model, whose event game form is evaluated
* `H`: the modeller's record of the other players, with goal sets as goal families
* `w`: the weight of every move (the metric's discounting)
* `π`: the profile given to `H.aimed` on the left; the minimum replaces the action stage of the
  own movers there, so `π` is read only at the other movers' events and at own movers' events
  with an empty menu, which well-formedness excludes at charged draws (`withChoice`)
* `σ`: the profile of the own movers on the right, any profile that is a policy
* `h`: the human whose aim is conditioned on
* `a`: the aim of `h`
* `tg`: the reach goal, the indicator of its set of states
* `x`: the state at which the two capabilities are compared
* `hW`: the world model satisfies its laws (`WorldModel.WF`)
* `hw`: no move has a negative weight
* `hσ`: `σ` is a policy (only menu actions, a probability where the menu is not empty)

The result: the minimum-based capability at `x` is at most the capability under `σ`. -/
theorem gacMinOver_le_profile [Field K] [LinearOrder K] [IsStrictOrderedRing K] {S : GameSig}
    {Γ A X : Type} (W : WorldModel S X K) (H : HumanModel S (GoalSet Γ A X K) A X K)
    (w : Move S X → K) (π σ : Profile S K) (h : S.M) (a : A) (tg : X → Bool) (x : X)
    (hW : W.WF) (hw : ∀ m, 0 ≤ w m) (hσ : σ.IsPolicy) :
    W.toEventGameForm.gacMinOver H.own w (H.aimed W.toEventGameForm π h a) tg (fun _ => 0) x
      ≤ W.toEventGameForm.gac w (H.aimed W.toEventGameForm σ h a) tg (fun _ => 0) x := by
  sorry

end SafeAgents

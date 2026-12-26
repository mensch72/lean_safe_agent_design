import Responsibility.ListMinMax
import Trial.Rules.ReferenceWholeInduction
import Trial.Steer.Strategic

/-!
# The proposed rule in one finite model (trial)

One robot acts among `n` humans. It assists one of them, the principal, softly. It holds back where
an action costs long-term human power, makes it harder to stop the robot, or adds to a specified
harm. This file writes that rule down as **one formula**, `Proposal.Obeys`:

  `π(a|s) ∝ exp( α·Q(s,a)`
  `            − b_G·(y(s) − G(s,a))⁺`        (the principal's present goal is met well enough)
  `            − b_L·(r(s) − E[L(s')|s,a])⁺`  (long-term human power is kept)
  `            − b_S·(E[M(s')|s,a] − m(s))⁺`  (what the overseer cannot prevent does not grow)
  `            − b_R·ρ(s,a) )`                (the robot's own contribution to a specified harm)

Here `x⁺ = max(0, x)`, and `s'` is the next state.

**The model.** `Proposal` is a finite model of the Round domain (`RoundModel`: states, menus,
transitions, a rank that falls at every step) with a few more data: the belief of the robot, what
the humans do if the belief's type is the true one, the utility of each type, the present goal of
the principal, the overseer, the cells that the overseer may want to prevent, and the harmful end
states. The Round domain was taken since the long-term power `L` of the library lives there. A state
may record the past. So a belief, a present goal or a harmful set of histories can all be read off
the state.

**The quantities**, each computed backwards from the end (`below`):

* `Proposal.assist`: `Q(s,a)`, the expected long-term utility of the principal after `a`, under the
  belief, if the robot goes on with its later choices;
* `Proposal.reach`: `G(s,a)`, the capability of the principal for the present goal after `a`;
* `Proposal.after (L.val …)`: `E[L(s')|s,a]`, the long-term human power after `a`;
* `Proposal.unprevented`: `M(s)`, the deficit of the overseer's capabilities of prevention;
* `Proposal.harmLeast`, `Proposal.harmGiven`: two readings of `ρ(s,a)`, side by side.

**Versions.** The power object `L`, its reference `r`, the measure `M`, its reference `m` and the
reading of `ρ` are arguments (`Versions`). Nothing is chosen here (ruling 119).

**Where to find what** (files of `Trial/Rules/`; the note is `notes/proposed-rule.md`):

* `ProposalRefs`: versions of the two references. `ProposalLocal`: which choices a quantity reads.
  `ProposalRange`: between which numbers it lies;
* `ProposalExists`, `ProposalCont`, `ProposalBrouwer`: some behaviour follows the rule, and when
  there is exactly one;
* `ProposalHarm`, `ProposalHarmLate`: the contributions to harm, summed over a play;
* `ProposalTree`, `ProposalTreeWF`, `ProposalDegreeAux`, `ProposalDegreeNodes`, `ProposalDegree`,
  `ProposalStrict`, `ProposalOneChoice`: how they relate to the degrees of responsibility;
* `ProposalBounds`, `ProposalBoundsParts`: how much a whole play can cost;
* `ProposalExample` and the files whose names go on after it: an example with numbers. In
  `ProposalExampleKept` the bounds are read in a changed example.

**Status**: definitions, for the user's review (plan rule 37); no `sorry`.
-/

namespace SafeAgents.Constrained

open Responsibility (lmin lmax)

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

/-! ### Backward induction -/

/-- **A quantity that is computed backwards from the end.** The value at `s` is `F s f`, where `f`
holds the values at the states of lower rank and is 0 elsewhere.

* `St`: the states
* `rank`: the rank of each state; it falls at every step of the model
* `F`: the step: the value at a state from the values at later states

The result is the value at each state. -/
noncomputable def below (rank : St → ℕ) (F : St → (St → ℝ) → ℝ) : St → ℝ :=
  rankFix rank (fun s f => F s fun s' => if rank s' < rank s then f s' else 0) fun _ => 0

/-! ### The data -/

/-- **The data of the proposed rule**: a finite model, and what the robot is to do in it.

* `n`: the number of humans
* `St`, `Ar`, `Ah`: the states, the robot's actions, the humans' actions
* `Γ`: the labels of the goals of the humans
* `Θ`: the types that the principal may have

The result is the type of such data. -/
structure Proposal (n : ℕ) (St Ar Ah Γ Θ : Type) where
  /-- the finite model: states, menus, transitions, ranks, the goals of the humans, and the joint
  law with which the robot predicts the humans -/
  model : RoundModel n St Ar Ah Γ ℝ
  /-- the humans whose power counts -/
  who : List (Fin n)
  /-- the robot's belief about the type of the principal, at each state -/
  belief : St → FinDist ℝ Θ
  /-- what the humans do at each state, if the type is the given one -/
  given : Θ → St → FinDist ℝ (List Ah)
  /-- the utility that the principal of the given type gains on landing in a state -/
  gain : Θ → St → ℝ
  /-- the discount factor of the utility, per step -/
  discount : ℝ
  /-- the human whom the robot assists -/
  principal : Fin n
  /-- the present goal of the principal, at each state -/
  goal : St → Γ
  /-- the capability for the present goal that is enough, `y(s)` -/
  enough : St → ℝ
  /-- the discount factor in the capability for the present goal, per step -/
  patience : ℝ
  /-- the human who can stop the robot -/
  overseer : Fin n
  /-- the cells: sets of end states that the overseer may want to prevent -/
  cells : List (St → Bool)
  /-- the harmful end states -/
  harmful : St → Bool

namespace Proposal

/-- **The laws of the data.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: as in `Proposal`
* `D`: the data

The result is a proposition. -/
structure Ok (D : Proposal n St Ar Ah Γ Θ) : Prop where
  /-- the model obeys the laws of the Round domain -/
  wf : D.model.WF
  /-- no human is listed twice among those whose power counts -/
  nodup : D.who.Nodup
  /-- the power of somebody counts -/
  ne_nil : D.who ≠ []
  /-- the belief is a probability at every state that is not terminal

  * `s`: the state -/
  belief_prob : ∀ s, D.model.terminal s = false → (D.belief s).IsProb
  /-- for every type, the humans play a joint law on their menus

  * `θ`: the type -/
  given_joint : ∀ θ, D.model.IsJoint (D.given θ)
  /-- the joint law of the model is the mixture of the types' laws under the belief (ruling 89)

  * `s`: the state -/
  mixture : ∀ s, D.model.terminal s = false →
    (D.model.joint s).toFinsupp = ((D.belief s).bind fun θ => D.given θ s).toFinsupp
  /-- the present goal is a goal of the principal

  * `s`: the state -/
  goal_mem : ∀ s, D.model.terminal s = false → D.goal s ∈ D.model.goals D.principal

variable (D : Proposal n St Ar Ah Γ Θ)

/-! ### The quantities -/

/-- **The expected value of `f` at the next state**, `E[f(s')|s,a]`: the humans are predicted by the
joint law of the model.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `f`: the function of the state
* `s`: the present state
* `a`: the robot's action

The result is a real number. -/
noncomputable def after (f : St → ℝ) (s : St) (a : Ar) : ℝ :=
  (nextLaw D.model D.model.joint s a).expect f

/-- **The utility that is still to come** for a principal of one type, if the robot follows `π`: 0
at the end; before, the expected gain on landing plus `discount` times the utility from there.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `π`: the robot's policy
* `θ`: the type; the humans play `D.given θ`

The result is a function of the state. -/
noncomputable def utility (π : St → FinDist ℝ Ar) (θ : Θ) : St → ℝ :=
  below D.model.rank fun s f => if D.model.terminal s then 0 else
    (π s).expect fun a => (nextLaw D.model (D.given θ) s a).expect fun s' =>
      D.gain θ s' + D.discount * f s'

/-- **`Q(s,a)`, the assistance value**: the expected long-term utility of the principal after the
action, under the robot's belief about the type, given the later choices of the robot.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `π`: the robot's policy; only the later choices are read
* `s`: the state
* `a`: the action

The result is `Σ_θ b(θ|s)·E[gain θ s' + discount·U_θ(s')]`. -/
noncomputable def assist (π : St → FinDist ℝ Ar) (s : St) (a : Ar) : ℝ :=
  (D.belief s).expect fun θ => (nextLaw D.model (D.given θ) s a).expect fun s' =>
    D.gain θ s' + D.discount * D.utility π θ s'

/-- **`G(s,a)`, how well the present goal is met after the action**: the capability of the principal
for the present goal at the next state. It is the discounted probability with which the principal
reaches the goal, if they pursue it and the robot goes on with its later choices.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `π`: the robot's policy; only the later choices are read
* `s`: the state
* `a`: the action

The result is a real number, between 0 and 1 if `0 ≤ patience ≤ 1` (`reach_range`). -/
noncomputable def reach (π : St → FinDist ℝ Ar) (s : St) (a : Ar) : ℝ :=
  (nextLaw D.model (D.model.cond D.principal (D.goal s)) s a).expect
    ((paperC D.patience).val D.model π D.principal (D.goal s))

/-- **The joint law in which the overseer plays `x`**; the others play as the model says.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `s`: the state
* `D`: the data
* `x`: the overseer's action

The result is, for every state, a law on the joint actions of the humans. -/
noncomputable def overruled (x : Ah) (s : St) : FinDist ℝ (List Ah) :=
  (D.model.joint s).bind fun as => FinDist.pure (as.set D.overseer x)

/-- **The overseer's capability to prevent a cell**: the greatest probability, over the overseer's
strategies, that the play does not end in the cell. At each state the overseer picks the best action
for this, while the robot follows `π`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `c`: the cell, a set of end states
* `π`: the robot's policy

The result is a function of the state, with values between 0 and 1 (`canPrevent_range`). -/
noncomputable def canPrevent (c : St → Bool) (π : St → FinDist ℝ Ar) : St → ℝ :=
  below D.model.rank fun s f => if D.model.terminal s then (if c s then 0 else 1) else
    lmax (fun x => (π s).expect fun a => (nextLaw D.model (D.overruled x) s a).expect f)
      (D.model.humanMenu D.overseer s)

/-- **`M(s)`, what the overseer cannot prevent**: the deficit `Σ_c (q_c^(−κ) − 1)` of the overseer's
capabilities `q_c` to prevent the cells (`Steerability.deficit`, ruling 91). It is 0 if every cell
can be prevented for sure. A capability below `ε` counts as `ε`, so that a cell that cannot be
prevented at all costs much and not nothing.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `κ`: the exponent, `1/ζ'` of the steerability note
* `ε`: the floor of the capabilities, a small positive number
* `π`: the robot's policy
* `s`: the state

The result is a real number, at least 0 if `0 < ε ≤ 1` (`unprevented_nonneg`). -/
noncomputable def unprevented (κ : ℕ) (ε : ℝ) (π : St → FinDist ℝ Ar) (s : St) : ℝ :=
  Steerability.deficit κ (D.cells.map fun c => max ε (D.canPrevent c π s))

/-- **The least probability of harm that the robot can still reach** by its later choices.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data

The result is a function of the state: 1 or 0 at the end, before the least value over the robot's
actions of the expected value at the next state. It reads no policy. -/
noncomputable def leastHarm : St → ℝ :=
  below D.model.rank fun s f => if D.model.terminal s then (if D.harmful s then 1 else 0) else
    lmin (D.after f s) (D.model.robotMenu s)

/-- **The probability of harm if the robot follows `π`.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `π`: the robot's policy

The result is a function of the state. -/
noncomputable def harmChance (π : St → FinDist ℝ Ar) : St → ℝ :=
  below D.model.rank fun s f => if D.model.terminal s then (if D.harmful s then 1 else 0) else
    (π s).expect (D.after f s)

/-- **Contribution to harm, first reading**: by how much the action raises the least probability of
harm that the robot can still reach.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* the unnamed policy is not read
* `s`: the state
* `a`: the action

The result is `E[V(s')|s,a] − V(s)` with `V = D.leastHarm`; it is at least 0. -/
noncomputable def harmLeast (_ : St → FinDist ℝ Ar) (s : St) (a : Ar) : ℝ :=
  D.after D.leastHarm s a - D.leastHarm s

/-- **Contribution to harm, second reading**: how much more likely harm is after the action than
after the best action at this state, given what the robot will really do later.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `π`: the robot's policy; only the later choices are read
* `s`: the state
* `a`: the action

The result is `E[H(s')|s,a] − min_b E[H(s')|s,b]` with `H = D.harmChance π`; it is at least 0. -/
noncomputable def harmGiven (π : St → FinDist ℝ Ar) (s : St) (a : Ar) : ℝ :=
  D.after (D.harmChance π) s a - lmin (D.after (D.harmChance π) s) (D.model.robotMenu s)

end Proposal

/-! ### The rule -/

/-- **How strongly each part of the rule counts.** A field with a fixed number gives the user's
formula. The strength of the restraint of power may depend on the reference, as in ruling 90, where
it grows near a critical level.

The result is the type of such strengths. -/
structure Strengths where
  /-- the weight `α` of the assistance value -/
  alpha : ℝ
  /-- the strength `b_G` with which the present goal is to be met well enough -/
  aspire : ℝ
  /-- the strength `b_L` with which long-term power is kept, as a function of the reference -/
  power : ℝ → ℝ
  /-- the strength `b_S` with which the overseer's means are kept -/
  steer : ℝ
  /-- the strength `b_R` with which contributions to harm are avoided -/
  harm : ℝ

/-- **The versions of the quantities.** The first field is the measure of long-term power. The other
fields read the robot's policy and the state.

* `St`, `Ar`: the states and the robot's actions

The result is the type of such versions. -/
structure Versions (St Ar : Type) where
  /-- the measure `L` of long-term human power, for example `paperLP` -/
  lp : RoundLPObject ℝ
  /-- the reference `r(s)`: the long-term power that is to be kept -/
  ref : (St → FinDist ℝ Ar) → St → ℝ
  /-- the measure `M` of what the overseer cannot prevent, for example `Proposal.unprevented` -/
  steer : (St → FinDist ℝ Ar) → St → ℝ
  /-- the level `m(s)` of that measure which may be reached -/
  cap : (St → FinDist ℝ Ar) → St → ℝ
  /-- the contribution `ρ(s,a)` to harm, for example `Proposal.harmLeast` -/
  harm : (St → FinDist ℝ Ar) → St → Ar → ℝ

namespace Proposal

variable (D : Proposal n St Ar Ah Γ Θ)

/-- **The policy of a behaviour**: at a state that is not terminal, the law that the behaviour
gives; at a terminal state, where nothing is chosen, the uniform law.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `s`: the state
* `D`: the data
* `p`: the behaviour: a probability for every state and action

The result is a policy of the Round domain. -/
noncomputable def policy (p : St → Ar → ℝ) (s : St) : FinDist ℝ Ar :=
  if D.model.terminal s then uniformTie (D.model.robotMenu s)
  else FinDist.ofFn (D.model.robotMenu s) (p s)

/-- **The score of an action**, the exponent of the proposed rule.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `b`: how strongly each part counts
* `v`: the versions of the quantities
* `π`: the robot's policy
* `s`: the state
* `a`: the action

The result is a real number. -/
noncomputable def score (b : Strengths) (v : Versions St Ar) (π : St → FinDist ℝ Ar) (s : St)
    (a : Ar) : ℝ :=
  b.alpha * D.assist π s a
    - b.aspire * max 0 (D.enough s - D.reach π s a)
    - b.power (v.ref π s) * max 0 (v.ref π s - D.after (v.lp.val D.model π D.who) s a)
    - b.steer * max 0 (D.after (v.steer π) s a - v.cap π s)
    - b.harm * v.harm π s a

/-- **The proposed rule**: at every state that is not terminal, the robot takes each action of its
menu with a probability proportional to `exp` of the score. The score reads the behaviour itself:
the later choices, and in some versions the present one. So this is an equation for the behaviour.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `b`: how strongly each part counts
* `v`: the versions of the quantities
* `p`: the behaviour: a probability for every state and action

The result is a proposition. -/
def Obeys (b : Strengths) (v : Versions St Ar) (p : St → Ar → ℝ) : Prop :=
  ∀ s, D.model.terminal s = false → p s ∈ lawsOn (D.model.robotMenu s) ∧
    ∀ a ∈ D.model.robotMenu s, p s a = Real.exp (D.score b v (D.policy p) s a) /
      ((D.model.robotMenu s).map fun c => Real.exp (D.score b v (D.policy p) s c)).sum

end Proposal

end SafeAgents.Constrained

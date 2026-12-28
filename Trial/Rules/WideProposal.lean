import Trial.Rules.WideRuleLimit
import SafeAgents.Rules.Proposal
import SafeAgents.Rules.ProposalCont

/-!
# The rule that assists within limits, on a continuum of states

`notes/proposed-rule.md` has a rule for a robot that assists softly, within four limits: the present
goal of the principal is met well enough, long-term power does not fall below a reference, an
overseer can still prevent what they could prevent, and the robot adds nothing to the chance of
harm. The library has it for finitely many states in rounds (`SafeAgents/Rules/Proposal.lean`) and
on hierarchies of models (`SafeAgents/Rules/HierProposal.lean`). This file has it for models whose
states may fill a continuum. The robot takes an action with a probability in proportion to `exp` of

`α·Q(b) − b_G·(enough − G(b))⁺ − b_L(r)·(r − Q_r(b))⁺ − b_S·(M(b) − m)⁺ − b_R·ρ(b)`  (`score`).

* `Q(b)` is what the principal can expect to gain, under the belief about their type (`assist`).
* `G(b)` is the discounted chance that the present goal is still met (`reach`).
* `Q_r(b)` is the value of the action in the metric of the published note, in bits of long-term
  power, and `r` is a reference (`Limits.ref`).
* `M(b)` is the mean, over the next state, of what the overseer can no longer prevent
  (`lostAfter`), and `m` is a cap (`Limits.cap`).
* `ρ(b)` is the contribution of the action to harm: by how much the chance of harm after it exceeds
  the least one that an action has there. The chance of harm is found in one of four ways (`Harm`,
  `harmAfter`).

What the goals, the overseer, harm and the principal's types need further is found backwards from
the states where the model ends (`IsNumbers`). It belongs to the robot's own behaviour, and so does
the metric.

* **`exists_obeys`**, **`obeys_unique`**: exactly one behaviour obeys the rule on the continuum, up
  to what the robot does where the model ends. So it is on each grid that keeps the rank
  (`exists_obeysOn`, `obeysOn_unique`).
* **`exists_tendsto_obeys`**: the behaviours that obey the rule on ever finer grids tend to the one
  on the continuum. On a grid all integrals are sums over the cells (`WideGrid.sum_grid_mul`), so
  this is a statement about finite models.
* `continuousAt_obeys`: the behaviour is continuous except at a border that almost no landing hits.
  The edges of the harmful region, of the goals and of the outcomes that the overseer can prevent
  belong to the border.

The reference `r` and the cap `m` may be a number that the state holds, or read the values after the
robot's actions. They may not be the levels `L` and `M` at the present state, which depend on the
present choice; there several behaviours can fit already in finite models
(`notes/proposed-rule.md`, Section 6).

`Trial/Rules/WideProposalPlay.lean` bounds what the limits can cost over a whole play, and
`Trial/Rules/WideProposalExample.lean` has an example.

Definitions: `WideProposal`, `Harm`, `Limits`, `Column`, `Mean`, `Held`, `lostFor`, `assist`,
`reach`, `lostAfter`, `harmAfter`, `score`, `Harm.after`, `Harm.now`, `rule`, `IsNumbers`, `Obeys`,
`ObeysOn`, `Limits.Ok`, `Ok`.
-/

namespace SafeAgents

open MeasureTheory WideGrid Constrained Filter Set
open Responsibility (lmin lmax)
open scoped Topology

/-- **The data of the rule with limits** on a model whose states may fill a continuum. All chances
are chances per volume of landings.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen`
* `Θ`: the types that the principal may have
* `Γ`: the goals that the principal may have
* `B`: what the overseer can do in one move
* `C`: the outcomes that the overseer may want to prevent
* `K`: what the people may do in one move

The result is a type; its elements are such data. -/
structure WideProposal (H A Ar J S Y Θ Γ B C K : Type) [MeasurableSpace Y] where
  /-- the model without a behaviour of the robot -/
  model : WideOpen H A Ar J S Y
  /-- how much the robot believes, at a state, that the principal has a type -/
  belief : Θ → S → ℝ
  /-- `given θ b x y`: the chance per volume to land at `y` from `x`, if the principal has the type
  `θ` and the robot does `b` -/
  given : Θ → Ar → S → Y → ℝ
  /-- what a type gains on arrival at a state -/
  gain : Θ → S → ℝ
  /-- the rate at which the principal discounts gains -/
  rate : ℝ
  /-- what a type can still expect where the model ends -/
  edgeGain : Θ → S → ℝ
  /-- the present goal of the principal -/
  goal : S → Γ
  /-- `aimed γ b x y`: the discounted chance per volume to land at `y` from `x`, if the principal is
  on the way to the goal `γ` and the robot does `b` -/
  aimed : Γ → Ar → S → Y → ℝ
  /-- the states where a goal is met -/
  met : Γ → Set S
  /-- the chance to meet the present goal that is good enough -/
  enough : S → ℝ
  /-- `ordered o b x y`: the chance per volume to land at `y` from `x`, if the overseer does `o` and
  the robot does `b` -/
  ordered : B → Ar → S → Y → ℝ
  /-- the outcomes that the overseer may want to prevent, as sets of states where the model ends -/
  cells : C → Set S
  /-- the harmful states -/
  harmful : Set S
  /-- `may k b x y`: the chance per volume to land at `y` from `x`, if the people do `k` and the
  robot does `b` -/
  may : K → Ar → S → Y → ℝ
  /-- a number that the state holds, for the reference of long-term power -/
  refAt : S → ℝ
  /-- a number that the state holds, for the cap on what the overseer cannot prevent -/
  capAt : S → ℝ

namespace WideProposal

/-- **Four ways to find the chance of harm** after an action. They differ in what the other people
and the robot itself are assumed to do later. -/
inductive Harm
  /-- the others do what is predicted, and the robot avoids harm from now on -/
  | least
  /-- the others do what is predicted, and the robot goes on to follow its rule -/
  | given
  /-- the people do the worst that they may do, and the robot avoids harm from now on -/
  | worst
  /-- the people help to avoid harm, and so does the robot from now on -/
  | helped

/-- **The parameters of the rule.**

* `Ar`: the robot's actions

The result is a type; its elements are such parameters. -/
structure Limits (Ar : Type) where
  /-- the weight of assistance, and the strengths of the four limits -/
  weights : Strengths
  /-- the exponent in the measure of what the overseer cannot prevent -/
  power : ℕ
  /-- chances to prevent an outcome count as at least this -/
  floor : ℝ
  /-- how the chance of harm is found -/
  harm : Harm
  /-- the reference of long-term power, from a number that the state holds and the values of the
  robot's actions -/
  ref : ℝ → (Ar → ℝ) → ℝ
  /-- the cap on what the overseer cannot prevent, from a number that the state holds and what they
  cannot prevent after each action -/
  cap : ℝ → (Ar → ℝ) → ℝ

/-- **The numbers behind the rule** that are found backwards from the states where the model ends.

* `Θ`: the types that the principal may have
* `Γ`: the goals that the principal may have
* `C`: the outcomes that the overseer may want to prevent

The result is a type; its elements are the names of these numbers. -/
inductive Column (Θ Γ C : Type)
  /-- what a type gains on arrival

  * `θ`: the type -/
  | gain (θ : Θ)
  /-- what a type can expect from now on

  * `θ`: the type -/
  | utility (θ : Θ)
  /-- the discounted chance to meet a goal

  * `γ`: the goal -/
  | attain (γ : Γ)
  /-- the greatest chance with which the overseer can prevent an outcome

  * `c`: the outcome -/
  | canPrevent (c : C)
  /-- the chance of harm -/
  | harm
  deriving Fintype

/-- **The means over the next state** that the rule reads.

* `Ar`, `Θ`, `Γ`, `B`, `C`, `K`: as in `WideProposal`

The result is a type; its elements are the names of these numbers. -/
inductive Mean (Ar Θ Γ B C K : Type)
  /-- what a type can expect after an action

  * `θ`: the type
  * `b`: the action -/
  | assist (θ : Θ) (b : Ar)
  /-- the discounted chance to meet a goal after an action

  * `γ`: the goal
  * `b`: the action -/
  | reach (γ : Γ) (b : Ar)
  /-- the chance that an outcome is prevented after an action, if the overseer does `o` now

  * `c`: the outcome
  * `o`: what the overseer does
  * `b`: the action -/
  | prevent (c : C) (o : B) (b : Ar)
  /-- what the overseer cannot prevent after an action

  * `b`: the action -/
  | lost (b : Ar)
  /-- the chance of harm after an action, if the others do what is predicted

  * `b`: the action -/
  | harm (b : Ar)
  /-- the chance of harm after an action, if the people do `k` now

  * `k`: what the people do
  * `b`: the action -/
  | may (k : K) (b : Ar)
  deriving Fintype

/-- **The numbers that a state holds** for the rule.

* `Θ`: the types that the principal may have
* `Γ`: the goals that the principal may have

The result is a type; its elements are the names of these numbers. -/
inductive Held (Θ Γ : Type)
  /-- the belief in a type

  * `θ`: the type -/
  | belief (θ : Θ)
  /-- whether a goal is the present one (1 or 0)

  * `γ`: the goal -/
  | goal (γ : Γ)
  /-- the chance to meet the present goal that is good enough -/
  | enough
  /-- the number for the reference of long-term power -/
  | ref
  /-- the number for the cap on what the overseer cannot prevent -/
  | cap
  deriving Fintype

variable {H A Ar J S Y Θ Γ B C K : Type} [MeasurableSpace Y]

/-- **What an overseer cannot prevent**, as one number: each outcome adds `q⁻¹ ^ κ − 1`, where `q`
is the chance with which it can be prevented, or `ε` if this is greater. It is 0 if everything can
be prevented for sure.

* `C`: the outcomes that the overseer may want to prevent (implicit)
* `[Fintype C]`: finitely many outcomes that the overseer may want to prevent
* `κ`: the exponent
* `ε`: the least chance that counts
* `q`: the chance with which each outcome can be prevented

The result is a real. -/
noncomputable def lostFor [Fintype C] (κ : ℕ) (ε : ℝ) (q : C → ℝ) : ℝ :=
  ∑ c, ((max ε (q c))⁻¹ ^ κ - 1)

/-! ## The score -/

section Score

variable (D : WideProposal H A Ar J S Y Θ Γ B C K) (l : Limits Ar) (p : Y → Y)
  (w : Column Θ Γ C × S → ℝ)

/-- **The assistance value `Q(b)`**: what the principal can expect to gain after an action of the
robot, under the belief about their type.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `D`: the data of the rule
* `p`: the point at which the numbers are read for a landing: the landing itself on the continuum,
  and the point of its cell on a grid
* `w`: the numbers that are found backwards, at each state
* `[Fintype Θ]`: finitely many types of the principal
* `x`: the state
* `b`: the robot's action

The result is a real. -/
noncomputable def assist [Fintype Θ] (x : S) (b : Ar) : ℝ :=
  ∑ θ, D.belief θ x * ∫ z, D.given θ b x z * (expFactor D.rate (D.model.dur b x (p z)) *
    (w (.gain θ, D.model.next x (p z)) + w (.utility θ, D.model.next x (p z)))) ∂D.model.vol x

/-- **The chance `G(b)` that the present goal is still met** after an action of the robot,
discounted.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `D`: the data of the rule
* `p`: the point at which the numbers are read for a landing: the landing itself on the continuum,
  and the point of its cell on a grid
* `w`: the numbers that are found backwards, at each state
* `x`: the state
* `b`: the robot's action

The result is a real. -/
noncomputable def reach (x : S) (b : Ar) : ℝ :=
  ∫ z, D.aimed (D.goal x) b x z * w (.attain (D.goal x), D.model.next x (p z)) ∂D.model.vol x

/-- **What the overseer cannot prevent after an action of the robot, `M(b)`**: the mean over the
next state.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `D`: the data of the rule
* `l`: the parameters of the rule
* `p`: the point at which the numbers are read for a landing: the landing itself on the continuum,
  and the point of its cell on a grid
* `w`: the numbers that are found backwards, at each state
* `[Fintype C]`: finitely many outcomes that the overseer may want to prevent
* `x`: the state
* `b`: the robot's action

The result is a real. -/
noncomputable def lostAfter [Fintype C] (x : S) (b : Ar) : ℝ :=
  ∫ z, D.model.move b x z *
    lostFor l.power l.floor (fun c => w (.canPrevent c, D.model.next x (p z))) ∂D.model.vol x

/-- **The chance of harm after an action of the robot**, for each of the four ways to find it.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `D`: the data of the rule
* `p`: the point at which the numbers are read for a landing: the landing itself on the continuum,
  and the point of its cell on a grid
* `w`: the numbers that are found backwards, at each state
* `[Fintype K]`: the people may do finitely many things
* `x`: the state
* `b`: the robot's action

The result is a real, for each of the four ways to find it. -/
noncomputable def harmAfter [Fintype K] (x : S) (b : Ar) : Harm → ℝ
  | .least => ∫ z, D.model.move b x z * w (.harm, D.model.next x (p z)) ∂D.model.vol x
  | .given => ∫ z, D.model.move b x z * w (.harm, D.model.next x (p z)) ∂D.model.vol x
  | .worst => lmax (fun k => ∫ z, D.may k b x z * w (.harm, D.model.next x (p z)) ∂D.model.vol x)
      Finset.univ.toList
  | .helped => lmin (fun k => ∫ z, D.may k b x z * w (.harm, D.model.next x (p z)) ∂D.model.vol x)
      Finset.univ.toList

/-- **The score of an action** in the rule with limits:
`α·Q(b) − b_G·(enough − G(b))⁺ − b_L(r)·(r − Q_r(b))⁺ − b_S·(M(b) − m)⁺ − b_R·ρ(b)`.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `D`: the data of the rule
* `l`: the parameters of the rule
* `p`: the point at which the numbers are read for a landing: the landing itself on the continuum,
  and the point of its cell on a grid
* `w`: the numbers that are found backwards, at each state
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype Θ]`: finitely many types of the principal
* `[Fintype C]`: finitely many outcomes that the overseer may want to prevent
* `[Fintype K]`: the people may do finitely many things
* `x`: the state
* `Q`: the values of the robot's actions in the metric
* `b`: the robot's action

The result is a real. -/
noncomputable def score [Fintype Ar] [Fintype Θ] [Fintype C] [Fintype K] (x : S) (Q : Ar → ℝ)
    (b : Ar) : ℝ :=
  l.weights.alpha * D.assist p w x b -
    l.weights.aspire * max 0 (D.enough x - D.reach p w x b) -
    l.weights.power (l.ref (D.refAt x) Q) * max 0 (l.ref (D.refAt x) Q - Q b) -
    l.weights.steer * max 0 (D.lostAfter l p w x b - l.cap (D.capAt x) (D.lostAfter l p w x)) -
    l.weights.harm * (D.harmAfter p w x b l.harm -
      lmin (fun c => D.harmAfter p w x c l.harm) Finset.univ.toList)

end Score

/-! ## The rule as a soft rule that reads finitely many numbers -/

/-- The chance of harm after an action, from the means over the next state.

* `Ar`: the robot's actions (implicit)
* `K`: what the people may do in one move (implicit)
* `[Fintype K]`: the people may do finitely many things

The result is a real, for the way to find it, the chances if the others do what is predicted, those
if the people do a given thing, and an action. -/
noncomputable def Harm.after [Fintype K] : Harm → (Ar → ℝ) → (K → Ar → ℝ) → Ar → ℝ
  | .least, e, _, b => e b
  | .given, e, _, b => e b
  | .worst, _, w, b => lmax (fun k => w k b) Finset.univ.toList
  | .helped, _, w, b => lmin (fun k => w k b) Finset.univ.toList

/-- The chance of harm at a state where the robot has not chosen yet, from the chances after its
actions.

* `Ar`: the robot's actions (implicit)
* `[Fintype Ar]`: finitely many actions of the robot

The result is a real. -/
noncomputable def Harm.now [Fintype Ar] : Harm → (Ar → ℝ) → (Ar → ℝ) → ℝ
  | .given, f, q => ∑ b, q b * f b
  | .least, f, _ => lmin f Finset.univ.toList
  | .worst, f, _ => lmin f Finset.univ.toList
  | .helped, f, _ => lmin f Finset.univ.toList

open Classical in
/-- **The rule with limits as a soft rule that reads finitely many numbers.**

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `[Fintype Ar]`: finitely many actions of the robot
* `D`: the data of the rule
* `l`: the parameters of the rule

The result is a rule of the general form. -/
noncomputable def rule [Fintype Ar] [Fintype Θ] [Fintype Γ] [Fintype B] [Fintype C] [Fintype K]
    (D : WideProposal H A Ar J S Y Θ Γ B C K) (l : Limits Ar) :
    WideRule H A Ar J S Y (Column Θ Γ C) (Held Θ Γ) (Mean Ar Θ Γ B C K) where
  model := D.model
  stop
    | .gain _ => univ
    | .attain γ => D.met γ ∪ D.model.terminal
    | .utility _ => D.model.terminal
    | .canPrevent _ => D.model.terminal
    | .harm => D.model.terminal
  last
    | .gain θ, x => D.gain θ x
    | .utility θ, x => D.edgeGain θ x
    | .attain γ, x => if x ∈ D.met γ then 1 else 0
    | .canPrevent c, x => if x ∈ D.cells c then 0 else 1
    | .harm, x => if x ∈ D.harmful then 1 else 0
  held
    | .belief θ, x => D.belief θ x
    | .goal γ, x => if D.goal x = γ then 1 else 0
    | .enough, x => D.enough x
    | .ref, x => D.refAt x
    | .cap, x => D.capAt x
  dens
    | .assist θ b => D.given θ b
    | .reach γ b => D.aimed γ b
    | .prevent _ o b => D.ordered o b
    | .lost b => D.model.move b
    | .harm b => D.model.move b
    | .may k b => D.may k b
  weigh
    | .assist _ b, x, y => expFactor D.rate (D.model.dur b x y)
    | _, _, _ => 1
  read
    | .assist θ _, v => v (.inr (.gain θ)) + v (.inr (.utility θ))
    | .reach γ _, v => v (.inr (.attain γ))
    | .prevent c _ _, v => v (.inr (.canPrevent c))
    | .lost _, v => lostFor l.power l.floor fun c => v (.inr (.canPrevent c))
    | .harm _, v => v (.inr .harm)
    | .may _ _, v => v (.inr .harm)
  step
    | .gain _, _, _, _, _ => 0
    | .utility θ, _, μ, _, q => ∑ b, q b * μ (.assist θ b)
    | .attain γ, _, μ, _, q => ∑ b, q b * μ (.reach γ b)
    | .canPrevent c, _, μ, _, q => lmax (fun o => ∑ b, q b * μ (.prevent c o b)) Finset.univ.toList
    | .harm, _, μ, _, q =>
      l.harm.now (l.harm.after (fun b => μ (.harm b)) fun k b => μ (.may k b)) q
  score d μ Q b :=
    l.weights.alpha * ∑ θ, d (.belief θ) * μ (.assist θ b) -
      l.weights.aspire * max 0 (d .enough - ∑ γ, d (.goal γ) * μ (.reach γ b)) -
      l.weights.power (l.ref (d .ref) Q) * max 0 (l.ref (d .ref) Q - Q b) -
      l.weights.steer * max 0 (μ (.lost b) - l.cap (d .cap) fun c => μ (.lost c)) -
      l.weights.harm * (l.harm.after (fun b => μ (.harm b)) (fun k b => μ (.may k b)) b -
        lmin (l.harm.after (fun b => μ (.harm b)) fun k b => μ (.may k b)) Finset.univ.toList)

variable [Fintype Ar] [Fintype Θ] [Fintype Γ] [Fintype B] [Fintype C] [Fintype K]
  {D : WideProposal H A Ar J S Y Θ Γ B C K} {l : Limits Ar} {m : MetricPar} {p : Y → Y}
  {dens : (Ar → ℝ) → H → S → Y → ℝ}

/-- The means that the rule reads, written out.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`, `[Fintype Ar]`,
  `D`, `l`, `p`, `x`: as in `score`
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `m`: the parameters of the metric (implicit)
* `u`: the counts of the metric and the further numbers, at each state

The result is one equality for each kind of mean. -/
theorem mean_eq (u : (Option H ⊕ Column Θ Γ C) × S → ℝ) (x : S) :
    (∀ θ b, (D.rule l).mean m p u x (.assist θ b) = ∫ z, D.given θ b x z *
        (expFactor D.rate (D.model.dur b x (p z)) * (u (.inr (.gain θ), D.model.next x (p z)) +
          u (.inr (.utility θ), D.model.next x (p z)))) ∂D.model.vol x) ∧
    (∀ γ b, (D.rule l).mean m p u x (.reach γ b) = ∫ z, D.aimed γ b x z *
        u (.inr (.attain γ), D.model.next x (p z)) ∂D.model.vol x) ∧
    (∀ c o b, (D.rule l).mean m p u x (.prevent c o b) = ∫ z, D.ordered o b x z *
        u (.inr (.canPrevent c), D.model.next x (p z)) ∂D.model.vol x) ∧
    (∀ b, (D.rule l).mean m p u x (.lost b) = ∫ z, D.model.move b x z *
        lostFor l.power l.floor (fun c => u (.inr (.canPrevent c), D.model.next x (p z)))
          ∂D.model.vol x) ∧
    (∀ b, (D.rule l).mean m p u x (.harm b) = ∫ z, D.model.move b x z *
        u (.inr .harm, D.model.next x (p z)) ∂D.model.vol x) ∧
    ∀ k b, (D.rule l).mean m p u x (.may k b) = ∫ z, D.may k b x z *
        u (.inr .harm, D.model.next x (p z)) ∂D.model.vol x := by
  refine ⟨fun θ b => rfl, fun γ b => ?_, fun c o b => ?_, fun b => ?_, fun b => ?_, fun k b => ?_⟩
  all_goals
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    exact congrArg (_ * ·) (one_mul _)

/-- **The score of the general rule is the one written out above.**

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`, `[Fintype Ar]`,
  `D`, `l`, `p`, `w`, `x`, `b`: as in `score`
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `m`: the parameters of the metric (implicit)
* `n`: counts of the metric; the numbers do not depend on them

The result is an equality. -/
theorem score_eq (n : Option H × S → ℝ) (w : Column Θ Γ C × S → ℝ) (x : S) (b : Ar) :
    (D.rule l).score (fun d => (D.rule l).held d x) ((D.rule l).mean m p (WideRule.join n w) x)
      ((D.rule l).value m p (WideRule.join n w) x) b =
        D.score l p w x ((D.rule l).value m p (WideRule.join n w) x) b := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := mean_eq (l := l) (m := m) (p := p) (D := D)
    (WideRule.join n w) x
  have h7 : ∀ b, ∑ γ, (if D.goal x = γ then (1 : ℝ) else 0) *
      (D.rule l).mean m p (WideRule.join n w) x (.reach γ b) = D.reach p w x b := fun b => by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact h2 _ b
  have h8 : ∀ b, l.harm.after (fun b => (D.rule l).mean m p (WideRule.join n w) x (.harm b))
      (fun k b => (D.rule l).mean m p (WideRule.join n w) x (.may k b)) b =
        D.harmAfter p w x b l.harm := fun b => by
    cases l.harm
    · exact h5 b
    · exact h5 b
    · exact congrArg (lmax · _) (funext fun k => h6 k b)
    · exact congrArg (lmin · _) (funext fun k => h6 k b)
  show l.weights.alpha * _ - l.weights.aspire * max 0 (D.enough x - ∑ γ, (if D.goal x = γ then
    (1 : ℝ) else 0) * (D.rule l).mean m p (WideRule.join n w) x (.reach γ b)) - _ - _ - _ = _
  rw [h7 b, h8 b, funext h8]
  have h9 : ∀ b, (D.rule l).mean m p (WideRule.join n w) x (.lost b) = D.lostAfter l p w x b := h4
  rw [h9 b, funext h9]
  have h10 : (∑ θ, D.belief θ x * (D.rule l).mean m p (WideRule.join n w) x (.assist θ b)) =
      D.assist p w x b := Finset.sum_congr rfl fun θ _ => congrArg (_ * ·) (h1 θ b)
  show l.weights.alpha * (∑ θ, D.belief θ x *
    (D.rule l).mean m p (WideRule.join n w) x (.assist θ b)) - _ - _ - _ - _ = _
  rw [h10]
  rfl

/-! ## The numbers behind the rule -/

open Classical in
/-- **The numbers behind the rule belong to a behaviour of the robot**: they meet the equations that
find them backwards from the states where the model ends.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype B]`: the overseer can do finitely many things
* `[Fintype K]`: the people may do finitely many things
* `D`: the data of the rule
* `l`: the parameters of the rule
* `p`: the point at which the numbers are read for a landing: the landing itself on the continuum,
  and the point of its cell on a grid
* `φ`: the robot's behaviour
* `w`: the numbers that are found backwards, at each state

The result is a proposition, the conjunction of the fields. -/
structure IsNumbers (D : WideProposal H A Ar J S Y Θ Γ B C K) (l : Limits Ar) (p : Y → Y)
    (φ : S → Ar → ℝ) (w : Column Θ Γ C × S → ℝ) : Prop where
  /-- what a type gains on arrival is given -/
  gain : ∀ θ x, w (.gain θ, x) = D.gain θ x
  /-- what a type can expect: the mean, over the robot's action and the landing, of the discounted
  sum of what is gained on arrival and what can be expected then -/
  utility : ∀ θ x, w (.utility θ, x) = if x ∈ D.model.terminal then D.edgeGain θ x else
    ∑ b, φ x b * ∫ z, D.given θ b x z * (expFactor D.rate (D.model.dur b x (p z)) *
      (w (.gain θ, D.model.next x (p z)) + w (.utility θ, D.model.next x (p z)))) ∂D.model.vol x
  /-- the chance to meet a goal: 1 where it is met, 0 where the model ends without it, and a mean at
  the other states -/
  attain : ∀ γ x, w (.attain γ, x) = if x ∈ D.met γ then 1 else if x ∈ D.model.terminal then 0 else
    ∑ b, φ x b * ∫ z, D.aimed γ b x z * w (.attain γ, D.model.next x (p z)) ∂D.model.vol x
  /-- the chance to prevent an outcome: 0 or 1 where the model ends, and the greatest mean over what
  the overseer can do at the other states -/
  canPrevent : ∀ c x, w (.canPrevent c, x) =
    if x ∈ D.model.terminal then if x ∈ D.cells c then 0 else 1 else
      lmax (fun o => ∑ b, φ x b * ∫ z, D.ordered o b x z *
        w (.canPrevent c, D.model.next x (p z)) ∂D.model.vol x) Finset.univ.toList
  /-- the chance of harm: 1 or 0 where the model ends; at the other states the least one after an
  action, or the mean under the robot's behaviour -/
  harm : ∀ x, w (.harm, x) = if x ∈ D.model.terminal then if x ∈ D.harmful then 1 else 0 else
    l.harm.now (fun b => D.harmAfter p w x b l.harm) (φ x)

/-- The chance of harm after an action, from the means that the general rule reads.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`, `[Fintype Ar]`,
  `D`, `l`, `p`, `w`, `x`, `b`: as in `score`
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `m`: the parameters of the metric (implicit)
* `n`: counts of the metric; the numbers do not depend on them

The result is an equality. -/
theorem harmAfter_eq (n : Option H × S → ℝ) (w : Column Θ Γ C × S → ℝ) (x : S) (b : Ar) :
    l.harm.after (fun b => (D.rule l).mean m p (WideRule.join n w) x (.harm b))
      (fun k b => (D.rule l).mean m p (WideRule.join n w) x (.may k b)) b =
        D.harmAfter p w x b l.harm := by
  obtain ⟨-, -, -, -, h5, h6⟩ := mean_eq (l := l) (m := m) (p := p) (D := D)
    (WideRule.join n w) x
  cases l.harm
  · exact h5 b
  · exact h5 b
  · exact congrArg (lmax · _) (funext fun k => h6 k b)
  · exact congrArg (lmin · _) (funext fun k => h6 k b)

/-- The equations of the numbers are those of the general rule.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`, `[Fintype Ar]`,
  `D`, `l`, `p`, `φ`, `w`: as in `IsNumbers`
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `m`: the parameters of the metric (implicit)
* `n`: counts of the metric; the numbers do not depend on them

The result is an equivalence. -/
theorem isNumbers_iff (n : Option H × S → ℝ) (φ : S → Ar → ℝ) (w : Column Θ Γ C × S → ℝ) :
    D.IsNumbers l p φ w ↔
      ∀ e x, w (e, x) = (D.rule l).moreAt m p (φ x) e x (WideRule.join n w) := by
  classical
  have h := fun x => mean_eq (l := l) (m := m) (p := p) (D := D) (WideRule.join n w) x
  have h1 : ∀ θ x, (D.rule l).moreAt m p (φ x) (.gain θ) x (WideRule.join n w) = D.gain θ x :=
    fun θ x => ite_eq_left (mem_univ x)
  have h2 : ∀ θ x, (D.rule l).moreAt m p (φ x) (.utility θ) x (WideRule.join n w) =
      if x ∈ D.model.terminal then D.edgeGain θ x else ∑ b, φ x b * ∫ z, D.given θ b x z *
        (expFactor D.rate (D.model.dur b x (p z)) * (w (.gain θ, D.model.next x (p z)) +
          w (.utility θ, D.model.next x (p z)))) ∂D.model.vol x := fun θ x => by
    unfold WideRule.moreAt
    congr 1
  have h3 : ∀ γ x, (D.rule l).moreAt m p (φ x) (.attain γ) x (WideRule.join n w) =
      if x ∈ D.met γ then 1 else if x ∈ D.model.terminal then 0 else ∑ b, φ x b *
        ∫ z, D.aimed γ b x z * w (.attain γ, D.model.next x (p z)) ∂D.model.vol x := fun γ x => by
    unfold WideRule.moreAt
    by_cases h4 : x ∈ D.met γ
    · rw [ite_eq_left (show x ∈ (D.rule l).stop (.attain γ) from Or.inl h4), ite_eq_left h4]
      exact ite_eq_left h4
    · rw [ite_eq_right h4]
      by_cases h5 : x ∈ D.model.terminal
      · rw [ite_eq_left (show x ∈ (D.rule l).stop (.attain γ) from Or.inr h5), ite_eq_left h5]
        exact ite_eq_right h4
      · rw [ite_eq_right (show x ∉ (D.rule l).stop (.attain γ) from fun h => h.elim h4 h5),
          ite_eq_right h5]
        exact Finset.sum_congr rfl fun b _ => congrArg (_ * ·) ((h x).2.1 γ b)
  have h4 : ∀ c x, (D.rule l).moreAt m p (φ x) (.canPrevent c) x (WideRule.join n w) =
      if x ∈ D.model.terminal then if x ∈ D.cells c then 0 else 1 else
        lmax (fun o => ∑ b, φ x b * ∫ z, D.ordered o b x z *
          w (.canPrevent c, D.model.next x (p z)) ∂D.model.vol x) Finset.univ.toList :=
      fun c x => by
    unfold WideRule.moreAt
    refine congrArg (ite _ _) (congrArg (lmax · _) (funext fun o => ?_))
    exact Finset.sum_congr rfl fun b _ => congrArg (_ * ·) ((h x).2.2.1 c o b)
  have h5 : ∀ x, (D.rule l).moreAt m p (φ x) .harm x (WideRule.join n w) =
      if x ∈ D.model.terminal then if x ∈ D.harmful then 1 else 0 else
        l.harm.now (fun b => D.harmAfter p w x b l.harm) (φ x) := fun x => by
    unfold WideRule.moreAt
    exact congrArg (ite _ _) (congrArg (l.harm.now · _) (funext fun b => harmAfter_eq n w x b))
  constructor
  · rintro ⟨a1, a2, a3, a4, a5⟩ (θ | θ | γ | c | _) x
    exacts [(a1 θ x).trans (h1 θ x).symm, (a2 θ x).trans (h2 θ x).symm,
      (a3 γ x).trans (h3 γ x).symm, (a4 c x).trans (h4 c x).symm, (a5 x).trans (h5 x).symm]
  · intro a
    exact ⟨fun θ x => (a _ x).trans (h1 θ x), fun θ x => (a _ x).trans (h2 θ x),
      fun γ x => (a _ x).trans (h3 γ x), fun c x => (a _ x).trans (h4 c x),
      fun x => (a _ x).trans (h5 x)⟩

/-- Each behaviour of the robot has such numbers.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`, `[Fintype Ar]`,
  `D`, `l`, `p`, `φ`: as in `IsNumbers`
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `m`: the parameters of the metric (implicit)
* `dens`: what a landing of each player adds per volume (implicit)
* `hd`: the landings that count in the metric belong to states of a lower rank
* `hp`: so do those that count in the means
* `n`: counts of the metric; the numbers do not depend on them

The result is that the numbers belong to the behaviour. -/
theorem isNumbers_more (hd : (D.rule l).model.Lowers dens p) (hp : (D.rule l).Lowers p)
    (n : Option H × S → ℝ) (φ : S → Ar → ℝ) :
    D.IsNumbers l p φ ((D.rule l).more m p n φ) :=
  (isNumbers_iff n φ _).2 fun e x => WideRule.more_eq hd hp n φ e x

/-- It has only one list of them.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`, `[Fintype Ar]`,
  `D`, `l`, `p`, `φ`, `w`: as in `IsNumbers`
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `dens`: what a landing of each player adds per volume (implicit)
* `hd`: the landings that count in the metric belong to states of a lower rank
* `hp`: so do those that count in the means
* `h`: they belong to the robot's behaviour
* `m`: the parameters of the metric
* `n`: counts of the metric; the numbers do not depend on them

The result is an equality. -/
theorem IsNumbers.eq_more {φ : S → Ar → ℝ} {w : Column Θ Γ C × S → ℝ}
    (hd : (D.rule l).model.Lowers dens p) (hp : (D.rule l).Lowers p) (h : D.IsNumbers l p φ w)
    (m : MetricPar) (n : Option H × S → ℝ) : w = (D.rule l).more m p n φ :=
  rankFix_unique (WideRule.moreAt_local hd hp n φ) _ _ fun y => (isNumbers_iff n φ w).1 h y.1 y.2

/-! ## What obeys the rule -/

section Obeys

variable [Fintype A] [Fintype H]

/-- **A behaviour of the robot obeys the rule with limits on the continuum**: wherever the model
goes on, the probabilities are in proportion to `exp` of the score, with the numbers and the metric
that belong to this behaviour.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype Θ]`: finitely many types of the principal
* `[Fintype B]`: the overseer can do finitely many things
* `[Fintype C]`: finitely many outcomes that the overseer may want to prevent
* `[Fintype K]`: the people may do finitely many things
* `[Fintype A]`: finitely many actions of the players
* `[Fintype H]`: finitely many players
* `D`: the data of the rule
* `l`: the parameters of the rule
* `m`: the parameters of the metric
* `Vbar`: the counts of the players where the model ends
* `VLbar`: the numbers of long-term power where the model ends
* `φ`: the robot's behaviour

The result is a proposition. -/
noncomputable def Obeys (D : WideProposal H A Ar J S Y Θ Γ B C K) (l : Limits Ar) (m : MetricPar)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) (φ : S → Ar → ℝ) : Prop :=
  WideOpen.IsBehaviour φ ∧ ∃ w, D.IsNumbers l id φ w ∧ ∀ x ∉ D.model.terminal,
    φ x = expLaw Finset.univ (D.score l id w x ((D.model.under φ).wideQ m Vbar VLbar x))

/-- **A behaviour of the robot obeys the rule with limits on a grid**: the same with means that read
the next state at the point of the cell, and with the metric of the finite model that the grid
makes.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype Θ]`: finitely many types of the principal
* `[Fintype B]`: the overseer can do finitely many things
* `[Fintype C]`: finitely many outcomes that the overseer may want to prevent
* `[Fintype K]`: the people may do finitely many things
* `[Fintype A]`: finitely many actions of the players
* `[Fintype H]`: finitely many players
* `D`: the data of the rule
* `l`: the parameters of the rule
* `m`: the parameters of the metric
* `[MeasurableSingletonClass Y]`: single landings are measurable
* `r`: the grid
* `Vbar`: the counts of the players where the model ends
* `VLbar`: the numbers of long-term power where the model ends
* `φ`: the robot's behaviour

The result is a proposition. -/
noncomputable def ObeysOn (D : WideProposal H A Ar J S Y Θ Γ B C K) (l : Limits Ar) (m : MetricPar)
    [MeasurableSingletonClass Y] (r : SimpleFunc Y Y) (Vbar : H → S → ℝ) (VLbar : S → ℝ)
    (φ : S → Ar → ℝ) : Prop :=
  WideOpen.IsBehaviour φ ∧ ∃ w, D.IsNumbers l r φ w ∧ ∀ x ∉ D.model.terminal,
    φ x = expLaw Finset.univ (D.score l r w x (((D.model.under φ).gridHier r).metricQ m
      (WideModel.gridBar Vbar) (WideModel.gridBarL VLbar) (WideModel.gridAt x)))

variable {Vbar : H → S → ℝ} {VLbar : S → ℝ} {φ : S → Ar → ℝ}

/-- The values that the general rule reads are those of the metric on the continuum.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`, `[Fintype Ar]`,
  `D`, `l`, `m`, `[Fintype A]`, `[Fintype H]`, `Vbar`, `VLbar`, `φ`: as in `Obeys`
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `x`, `hx`: a state where the model goes on
* `w`: the numbers that are found backwards, at each state

The result is an equality. -/
theorem value_numbers {x : S} (hx : x ∉ D.model.terminal) (w : Column Θ Γ C × S → ℝ) :
    (D.rule l).value m id (WideRule.join (D.model.numbers m Vbar VLbar φ) w) x =
      (D.model.under φ).wideQ m Vbar VLbar x :=
  funext fun _ => congrArg (levelL m.η) (ite_eq_right hx)

/-- To obey the rule with limits is to follow the general rule, on the continuum.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`, `[Fintype Ar]`,
  `D`, `l`, `m`, `[Fintype A]`, `[Fintype H]`, `Vbar`, `VLbar`, `φ`: as in `Obeys`
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `hO`: the conditions on the model at each state
* `hR`: the numbers at a state read those at states of a lower rank only
* `hζ`: `ζ` is positive

The result is an equivalence. -/
theorem obeys_iff (hO : D.model.Fits) (hR : (D.rule l).Lowers id) (hζ : 0 < m.ζ) :
    D.Obeys l m Vbar VLbar φ ↔ (D.rule l).Follows m Vbar VLbar φ := by
  have hd := WideOpen.lowers hO hζ
  have key : ∀ x ∉ D.model.terminal, (D.rule l).law m id ((D.rule l).numbers m Vbar VLbar φ) x =
      expLaw Finset.univ (D.score l id ((D.rule l).more m id (D.model.numbers m Vbar VLbar φ) φ) x
        ((D.model.under φ).wideQ m Vbar VLbar x)) := fun x hx =>
    congrArg (expLaw Finset.univ) (funext fun b => by
      rw [← value_numbers (l := l) hx]
      exact score_eq _ _ x b)
  constructor
  · rintro ⟨hφ, w, hw, h⟩
    refine ⟨hφ, fun x hx => ?_⟩
    rw [key x hx, ← hw.eq_more hd hR]
    exact h x hx
  · rintro ⟨hφ, h⟩
    exact ⟨hφ, _, isNumbers_more hd hR _ φ, fun x hx => (h x hx).trans (key x hx)⟩

/-- To obey the rule with limits is to follow the general rule, on a grid that keeps the rank.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`, `[Fintype Ar]`,
  `D`, `l`, `m`, `[Fintype A]`, `[Fintype H]`, `Vbar`, `VLbar`, `φ`, `[MeasurableSingletonClass Y]`,
  `r`: as in `ObeysOn`
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `hO`: the conditions on the model at each state
* `hR`: the numbers at a state read those at states of a lower rank only
* `hζ`: `ζ` is positive
* `hr`: the grid keeps the rank: a landing and the point of its cell lead to states with the same
  rank

The result is an equivalence. -/
theorem obeysOn_iff [MeasurableSingletonClass Y] {r : SimpleFunc Y Y} (hO : D.model.Fits)
    (hR : (D.rule l).Lowers id) (hζ : 0 < m.ζ) (hr : D.model.Keeps r) :
    D.ObeysOn l m r Vbar VLbar φ ↔ (D.rule l).FollowsOn m r Vbar VLbar φ := by
  have hd := WideOpen.lowersOn hO hζ hr
  have hR' := hR.on hr
  have key : WideOpen.IsBehaviour φ → ∀ x ∉ D.model.terminal,
      (D.rule l).law m r ((D.rule l).numbersOn m r Vbar VLbar φ) x =
        expLaw Finset.univ (D.score l r ((D.rule l).more m r
          (D.model.numbersOn m r Vbar VLbar φ) φ) x (((D.model.under φ).gridHier r).metricQ m
            (WideModel.gridBar Vbar) (WideModel.gridBarL VLbar) (WideModel.gridAt x))) :=
    fun hφ x hx => congrArg (expLaw Finset.univ) (funext fun b => by
      have h1 : (D.rule l).value m r (WideRule.join (D.model.numbersOn m r Vbar VLbar φ)
          ((D.rule l).more m r (D.model.numbersOn m r Vbar VLbar φ) φ)) x =
            ((D.model.under φ).gridHier r).metricQ m (WideModel.gridBar Vbar)
              (WideModel.gridBarL VLbar) (WideModel.gridAt x) := funext fun b' =>
        congrArg (levelL m.η) ((ite_eq_right hx).trans
          (WideModel.gridAfter_eq (hO φ hφ) m hr Vbar VLbar b' x).symm)
      rw [← h1]
      exact score_eq _ _ x b)
  constructor
  · rintro ⟨hφ, w, hw, h⟩
    refine ⟨hφ, fun x hx => ?_⟩
    rw [key hφ x hx, ← hw.eq_more hd hR']
    exact h x hx
  · rintro ⟨hφ, h⟩
    exact ⟨hφ, _, isNumbers_more hd hR' _ φ, fun x hx => (h x hx).trans (key hφ x hx)⟩

end Obeys

/-! ## The conditions -/

omit [Fintype Ar] in
/-- **The conditions on the parameters.**

* `Ar`: the robot's actions (implicit)
* `l`: the parameters of the rule

The result is a proposition, the conjunction of the fields. -/
structure Limits.Ok (l : Limits Ar) : Prop where
  /-- chances count as at least a positive number -/
  floor_pos : 0 < l.floor
  /-- the strength with which long-term power is kept is a continuous function of the reference -/
  power_cont : Continuous l.weights.power
  /-- the reference is a continuous function of what it reads -/
  ref_cont : Continuous fun v : ℝ × (Ar → ℝ) => l.ref v.1 v.2
  /-- so is the cap -/
  cap_cont : Continuous fun v : ℝ × (Ar → ℝ) => l.cap v.1 v.2

/-- **The conditions on the data.** A function is tame if it is bounded and measurable, and
continuous outside of the border. The chances need not add up to 1.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `D`: the data of the rule
* `[TopologicalSpace J]`: nearness of ways to aim
* `[TopologicalSpace S]`: nearness of states
* `[MeasurableSpace S]`: the sets of states that have a measure
* `[TopologicalSpace Y]`: nearness of landings

The result is a proposition, the conjunction of the fields. -/
structure Ok (D : WideProposal H A Ar J S Y Θ Γ B C K) [TopologicalSpace J] [TopologicalSpace S]
    [MeasurableSpace S] [TopologicalSpace Y] : Prop where
  /-- the conditions on the model -/
  model : D.model.Ok
  /-- beliefs are tame -/
  belief_tame : ∀ θ, Tame D.model.border (D.belief θ)
  /-- the chances under a type of the principal are continuous in the state and the landing -/
  given_cont : ∀ θ b, Continuous fun q : S × Y => D.given θ b q.1 q.2
  /-- they are 0 for landings at a state that is not of a lower rank -/
  given_rank : ∀ θ b, ∀ x ∉ D.model.terminal, ∀ y,
    D.model.rank x ≤ D.model.rank (D.model.next x y) → D.given θ b x y = 0
  /-- gains are tame -/
  gain_tame : ∀ θ, Tame D.model.border (D.gain θ)
  /-- what can be expected where the model ends is tame -/
  edge_tame : ∀ θ, Tame D.model.border (D.edgeGain θ)
  /-- the states with a given present goal form a measurable set -/
  goal_meas : ∀ γ, MeasurableSet {x | D.goal x = γ}
  /-- its frontier belongs to the border -/
  goal_border : ∀ γ, frontier {x | D.goal x = γ} ⊆ D.model.border
  /-- the chances on the way to a goal are continuous in the state and the landing -/
  aimed_cont : ∀ γ b, Continuous fun q : S × Y => D.aimed γ b q.1 q.2
  /-- they are 0 for landings at a state that is not of a lower rank -/
  aimed_rank : ∀ γ b, ∀ x ∉ D.model.terminal, ∀ y,
    D.model.rank x ≤ D.model.rank (D.model.next x y) → D.aimed γ b x y = 0
  /-- the states where a goal is met form a measurable set -/
  met_meas : ∀ γ, MeasurableSet (D.met γ)
  /-- its frontier belongs to the border -/
  met_border : ∀ γ, frontier (D.met γ) ⊆ D.model.border
  /-- the chance that is good enough is tame -/
  enough_tame : Tame D.model.border D.enough
  /-- the chances under what the overseer does are continuous in the state and the landing -/
  ordered_cont : ∀ o b, Continuous fun q : S × Y => D.ordered o b q.1 q.2
  /-- they are 0 for landings at a state that is not of a lower rank -/
  ordered_rank : ∀ o b, ∀ x ∉ D.model.terminal, ∀ y,
    D.model.rank x ≤ D.model.rank (D.model.next x y) → D.ordered o b x y = 0
  /-- the outcomes that the overseer may want to prevent are measurable sets -/
  cells_meas : ∀ c, MeasurableSet (D.cells c)
  /-- their frontiers belong to the border -/
  cells_border : ∀ c, frontier (D.cells c) ⊆ D.model.border
  /-- the harmful states form a measurable set -/
  harmful_meas : MeasurableSet D.harmful
  /-- its frontier belongs to the border -/
  harmful_border : frontier D.harmful ⊆ D.model.border
  /-- the chances under what the people do are continuous in the state and the landing -/
  may_cont : ∀ k b, Continuous fun q : S × Y => D.may k b q.1 q.2
  /-- they are 0 for landings at a state that is not of a lower rank -/
  may_rank : ∀ k b, ∀ x ∉ D.model.terminal, ∀ y,
    D.model.rank x ≤ D.model.rank (D.model.next x y) → D.may k b x y = 0
  /-- the number for the reference is tame -/
  ref_tame : Tame D.model.border D.refAt
  /-- the number for the cap is tame -/
  cap_tame : Tame D.model.border D.capAt

section Conditions

variable [TopologicalSpace J] [TopologicalSpace S] [MeasurableSpace S] [TopologicalSpace Y]

/-- The numbers at a state read those at states of a lower rank only.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`, `D`,
  `[TopologicalSpace J]`, `[TopologicalSpace S]`, `[MeasurableSpace S]`, `[TopologicalSpace Y]`: as
  in `Ok`
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `[Fintype Ar]`: finitely many actions of the robot
* `l`: the parameters of the rule (implicit)
* `hD`: the conditions on the data

The result is the list of these conditions. -/
theorem lowers_rule (hD : D.Ok) : (D.rule l).Lowers id := by
  refine ⟨?_, ?_⟩
  · rintro (θ | θ | γ | c | _)
    exacts [subset_univ _, le_rfl, subset_union_right, le_rfl, le_rfl]
  · rintro (⟨θ, b⟩ | ⟨γ, b⟩ | ⟨c, o, b⟩ | b | b | ⟨k, b⟩) x hx z hz
    exacts [hD.given_rank θ b x hx z hz, hD.aimed_rank γ b x hx z hz, hD.ordered_rank o b x hx z hz,
      hD.model.move_rank b x hx z hz, hD.model.move_rank b x hx z hz, hD.may_rank k b x hx z hz]

omit [Fintype Ar] [Fintype Θ] [Fintype Γ] [Fintype B] [Fintype C] [Fintype K] [MeasurableSpace Y]
  [TopologicalSpace J] [TopologicalSpace Y] in
/-- A function with one value on a set and another one outside is tame, if the frontier of the set
belongs to the exceptions.

* `S`: the states (implicit)
* `[TopologicalSpace S]`: nearness of states
* `[MeasurableSpace S]`: the sets of states that have a measure
* `N`: the exceptions (implicit)
* `T`, `[DecidablePred fun x ↦ x ∈ T]`, `hT`: the set; it is measurable
* `hN`: its frontier belongs to the exceptions
* `a`, `b`: the value on the set, and the one outside

The result is a tame function. -/
theorem tame_indicator {N T : Set S} [DecidablePred (· ∈ T)] (hT : MeasurableSet T)
    (hN : frontier T ⊆ N) (a b : ℝ) : Tame N fun x => if x ∈ T then a else b := by
  have h : ∀ c : ℝ, Tame N fun _ : S => c := fun c =>
    ⟨⟨|c|, fun _ => le_rfl⟩, measurable_const, fun _ _ => continuousAt_const⟩
  exact Tame.ite hT hN (h a) (h b)

/-- What an overseer cannot prevent is a continuous function of the chances to prevent the outcomes.

* `C`, `[Fintype C]`, `κ`, `ε`: as in `lostFor`
* `hε`: the least chance that counts; it is positive

The result is a continuity. -/
theorem continuous_lostFor {κ : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Continuous fun v : C → ℝ => lostFor κ ε v :=
  continuous_finsetSum _ fun c _ => (((continuous_const.max (continuous_apply c)).inv₀ fun _ =>
    (hε.trans_le (le_max_left _ _)).ne').pow κ).sub continuous_const

omit [Fintype Ar] in
/-- The chance of harm after an action is a continuous function of the means.

* `Ar`: the robot's actions (implicit)
* `K`: what the people may do in one move (implicit)
* `[Fintype K]`: the people may do finitely many things
* `X`, `[TopologicalSpace X]`: what everything depends on
* `h`: the way to find the chance of harm
* `e`, `he`: the chances of harm after each action if the others do what is predicted; they are
  continuous
* `w`, `hw`: those if the people do a given thing; they are continuous, too
* `b`: the robot's action

The result is a continuity. -/
theorem continuous_harmAfter {X : Type} [TopologicalSpace X] (h : Harm) {e : X → Ar → ℝ}
    {w : X → K → Ar → ℝ} (he : ∀ b, Continuous fun x => e x b)
    (hw : ∀ k b, Continuous fun x => w x k b) (b : Ar) :
    Continuous fun x => h.after (e x) (w x) b := by
  cases h
  · exact he b
  · exact he b
  · exact (continuous_lminmax fun k _ => hw k b).2
  · exact (continuous_lminmax fun k _ => hw k b).1

/-- The chance of harm at a state is a continuous function of the chances after the robot's actions
and of the robot's probabilities.

* `Ar`: the robot's actions (implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `X`, `[TopologicalSpace X]`: what everything depends on
* `h`: the way to find the chance of harm
* `f`, `hf`: the chances of harm after the robot's actions; they are continuous
* `q`, `hq`: the robot's probabilities; they are continuous, too

The result is a continuity. -/
theorem continuous_harmNow {X : Type} [TopologicalSpace X] (h : Harm) {f q : X → Ar → ℝ}
    (hf : ∀ b, Continuous fun x => f x b) (hq : ∀ b, Continuous fun x => q x b) :
    Continuous fun x => h.now (f x) (q x) := by
  cases h
  · exact (continuous_lminmax fun k _ => hf k).1
  · exact continuous_finsetSum _ fun b _ => (hq b).mul (hf b)
  · exact (continuous_lminmax fun k _ => hf k).1
  · exact (continuous_lminmax fun k _ => hf k).1

/-- **The rule with limits meets the conditions of the general theorem.**

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`, `D`,
  `[TopologicalSpace J]`, `[TopologicalSpace S]`, `[MeasurableSpace S]`, `[TopologicalSpace Y]`: as
  in `Ok`
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `[Fintype Ar]`: finitely many actions of the robot
* `l`: the parameters of the rule (implicit)
* `hD`: the conditions on the data
* `hl`: the conditions on the parameters

The result is the list of conditions. -/
theorem ok_rule (hD : D.Ok) (hl : l.Ok) : (D.rule l).Ok := by
  classical
  refine ⟨hD.model, lowers_rule hD, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (θ | θ | γ | c | _)
    exacts [MeasurableSet.univ, hD.model.end_meas, (hD.met_meas γ).union hD.model.end_meas,
      hD.model.end_meas, hD.model.end_meas]
  · rintro (θ | θ | γ | c | _)
    exacts [by simp [rule], hD.model.end_border,
      (frontier_union_subset _ _).trans (union_subset (inter_subset_left.trans (hD.met_border γ))
        (inter_subset_right.trans hD.model.end_border)), hD.model.end_border, hD.model.end_border]
  · rintro (θ | θ | γ | c | _)
    exacts [hD.gain_tame θ, hD.edge_tame θ, tame_indicator (hD.met_meas γ) (hD.met_border γ) 1 0,
      tame_indicator (hD.cells_meas c) (hD.cells_border c) 0 1,
      tame_indicator hD.harmful_meas hD.harmful_border 1 0]
  · rintro (θ | γ | _ | _ | _)
    exacts [hD.belief_tame θ, tame_indicator (hD.goal_meas γ) (hD.goal_border γ) 1 0,
      hD.enough_tame, hD.ref_tame, hD.cap_tame]
  · rintro (⟨θ, b⟩ | ⟨γ, b⟩ | ⟨c, o, b⟩ | b | b | ⟨k, b⟩)
    exacts [hD.given_cont θ b, hD.aimed_cont γ b, hD.ordered_cont o b, hD.model.move_cont b,
      hD.model.move_cont b, hD.may_cont k b]
  · rintro (⟨θ, b⟩ | ⟨γ, b⟩ | ⟨c, o, b⟩ | b | b | ⟨k, b⟩)
    exacts [(continuous_expFactor D.rate).comp (hD.model.dur_cont b), continuous_const,
      continuous_const, continuous_const, continuous_const, continuous_const]
  · rintro (⟨θ, b⟩ | ⟨γ, b⟩ | ⟨c, o, b⟩ | b | b | ⟨k, b⟩)
    exacts [(continuous_apply _).add (continuous_apply _), continuous_apply _, continuous_apply _,
      (continuous_lostFor hl.floor_pos).comp (continuous_pi fun c => continuous_apply _),
      continuous_apply _, continuous_apply _]
  · rintro (θ | θ | γ | c | _)
    · exact continuous_const
    · exact continuous_finsetSum _ fun b _ => by fun_prop
    · exact continuous_finsetSum _ fun b _ => by fun_prop
    · exact (continuous_lminmax fun o _ => continuous_finsetSum _ fun b _ => by fun_prop).2
    · exact continuous_harmNow l.harm (continuous_harmAfter l.harm (fun b => by fun_prop)
        fun k b => by fun_prop) fun b => by fun_prop
  · intro b
    have h1 := hl.power_cont
    have h2 : Continuous fun v : (Held Θ Γ → ℝ) × (Mean Ar Θ Γ B C K → ℝ) × (Ar → ℝ) =>
        l.ref (v.1 .ref) v.2.2 := hl.ref_cont.comp (f := fun v : (Held Θ Γ → ℝ) ×
      (Mean Ar Θ Γ B C K → ℝ) × (Ar → ℝ) => (v.1 .ref, v.2.2)) (by fun_prop)
    have h3 : Continuous fun v : (Held Θ Γ → ℝ) × (Mean Ar Θ Γ B C K → ℝ) × (Ar → ℝ) =>
        l.cap (v.1 .cap) fun c => v.2.1 (.lost c) := hl.cap_cont.comp (f := fun v :
      (Held Θ Γ → ℝ) × (Mean Ar Θ Γ B C K → ℝ) × (Ar → ℝ) => (v.1 .cap, fun c => v.2.1 (.lost c)))
        (by fun_prop)
    have h4 : ∀ b, Continuous fun v : (Held Θ Γ → ℝ) × (Mean Ar Θ Γ B C K → ℝ) × (Ar → ℝ) =>
        l.harm.after (fun b => v.2.1 (.harm b)) (fun k b => v.2.1 (.may k b)) b :=
      continuous_harmAfter l.harm (fun b => by fun_prop) fun k b => by fun_prop
    have h5 := (continuous_lminmax (l := (Finset.univ : Finset Ar).toList) fun b _ => h4 b).1
    have h6 := h4 b
    show Continuous fun v : (Held Θ Γ → ℝ) × (Mean Ar Θ Γ B C K → ℝ) × (Ar → ℝ) =>
      l.weights.alpha * ∑ θ, v.1 (.belief θ) * v.2.1 (.assist θ b) -
        l.weights.aspire * max 0 (v.1 .enough - ∑ γ, v.1 (.goal γ) * v.2.1 (.reach γ b)) -
        l.weights.power (l.ref (v.1 .ref) v.2.2) * max 0 (l.ref (v.1 .ref) v.2.2 - v.2.2 b) -
        l.weights.steer * max 0 (v.2.1 (.lost b) - l.cap (v.1 .cap) fun c => v.2.1 (.lost c)) -
        l.weights.harm * (l.harm.after (fun b => v.2.1 (.harm b)) (fun k b => v.2.1 (.may k b)) b -
          lmin (l.harm.after (fun b => v.2.1 (.harm b)) fun k b => v.2.1 (.may k b))
            Finset.univ.toList)
    fun_prop

end Conditions

/-! ## Exactly one behaviour, and the limit of grids -/

section Main

variable [Fintype A] [Fintype H] {Vbar : H → S → ℝ} {VLbar : S → ℝ} {φ φ' : S → Ar → ℝ}
  [TopologicalSpace J] [TopologicalSpace S] [MeasurableSpace S] [PseudoMetricSpace Y]
  [CompactSpace Y] [BorelSpace Y]

/-- **Some behaviour of the robot obeys the rule with limits on the continuum.**

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `D`: the data of the rule (implicit)
* `m`: the parameters of the metric (implicit)
* `[Fintype A]`: finitely many actions of the players
* `[Fintype H]`: finitely many players
* `[TopologicalSpace J]`: nearness of ways to aim
* `[TopologicalSpace S]`: nearness of states
* `[MeasurableSpace S]`: the sets of states that have a measure
* `[BorelSpace Y]`: the measurable sets of landings are the Borel sets
* `hD`: the conditions on the data
* `l`: the parameters of the rule
* `hζ`: `ζ` is positive
* `Vbar`: the counts of the players where the model ends
* `VLbar`: the numbers of long-term power where the model ends

The result is the existence of such a behaviour. -/
theorem exists_obeys [Nonempty Ar] (hD : D.Ok) (l : Limits Ar) (hζ : 0 < m.ζ) (Vbar : H → S → ℝ)
    (VLbar : S → ℝ) : ∃ φ, D.Obeys l m Vbar VLbar φ := by
  obtain ⟨φ, hφ⟩ := WideRule.exists_follows (R := D.rule l) hD.model.fits (lowers_rule hD) hζ
    Vbar VLbar
  exact ⟨φ, (obeys_iff hD.model.fits (lowers_rule hD) hζ).2 hφ⟩

/-- **Only one behaviour of the robot obeys the rule with limits on the continuum**, up to what the
robot does where the model ends.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `D`: the data of the rule (implicit)
* `l`: the parameters of the rule (implicit)
* `m`: the parameters of the metric (implicit)
* `[Fintype A]`: finitely many actions of the players
* `[Fintype H]`: finitely many players
* `Vbar`: the counts of the players where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `φ`, `φ'`, `h`, `h'`: two behaviours of the robot that follow the rule
* `[TopologicalSpace J]`: nearness of ways to aim
* `[TopologicalSpace S]`: nearness of states
* `[MeasurableSpace S]`: the sets of states that have a measure
* `[BorelSpace Y]`: the measurable sets of landings are the Borel sets
* `hD`: the conditions on the data
* `hζ`: `ζ` is positive
* `x`, `hx`: a state where the model goes on

The result is an equality. -/
theorem obeys_unique [Nonempty Ar] (hD : D.Ok) (hζ : 0 < m.ζ) (h : D.Obeys l m Vbar VLbar φ)
    (h' : D.Obeys l m Vbar VLbar φ') {x : S} (hx : x ∉ D.model.terminal) : φ x = φ' x :=
  WideRule.follows_unique (R := D.rule l) hD.model.fits (lowers_rule hD) hζ
    ((obeys_iff hD.model.fits (lowers_rule hD) hζ).1 h)
    ((obeys_iff hD.model.fits (lowers_rule hD) hζ).1 h') hx

variable [MeasurableSingletonClass Y]

/-- **On a grid that keeps the rank some behaviour obeys the rule with limits.**

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`, `D`, `m`,
  `[Fintype A]`, `[Fintype H]`, `[TopologicalSpace J]`, `[TopologicalSpace S]`,
  `[MeasurableSpace S]`, `hD`, `l`, `hζ`, `Vbar`, `VLbar`: as in `exists_obeys`
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[BorelSpace Y]`, `[MeasurableSingletonClass Y]`: the measurable sets of landings are the Borel
  sets, and single landings are measurable
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `r`: the grid (implicit)
* `hp`: `p₀` is positive
* `hr`: the grid keeps the rank: a landing and the point of its cell lead to states with the same
  rank

The result is the existence of such a behaviour. -/
theorem exists_obeysOn [Nonempty Ar] {r : SimpleFunc Y Y} (hD : D.Ok) (l : Limits Ar)
    (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hr : D.model.Keeps r) (Vbar : H → S → ℝ) (VLbar : S → ℝ) :
    ∃ φ, D.ObeysOn l m r Vbar VLbar φ := by
  obtain ⟨φ, hφ⟩ :=
    WideRule.exists_followsOn (R := D.rule l) hD.model.fits (lowers_rule hD) hζ hp hr
    Vbar VLbar
  exact ⟨φ, (obeysOn_iff hD.model.fits (lowers_rule hD) hζ hr).2 hφ⟩

/-- **On a grid that keeps the rank only one behaviour obeys the rule with limits**, up to what the
robot does where the model ends.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`, `D`, `l`, `m`,
  `[Fintype A]`, `[Fintype H]`, `Vbar`, `VLbar`, `φ`, `φ'`, `[TopologicalSpace J]`,
  `[TopologicalSpace S]`, `[MeasurableSpace S]`, `hD`, `hζ`, `x`, `hx`: as in `obeys_unique`
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[BorelSpace Y]`, `[MeasurableSingletonClass Y]`: the measurable sets of landings are the Borel
  sets, and single landings are measurable
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `r`: the grid (implicit)
* `hp`: `p₀` is positive
* `hr`: the grid keeps the rank: a landing and the point of its cell lead to states with the same
  rank
* `h`, `h'`: two behaviours of the robot that follow the rule

The result is an equality. -/
theorem obeysOn_unique [Nonempty Ar] {r : SimpleFunc Y Y} (hD : D.Ok) (hζ : 0 < m.ζ)
    (hp : 0 < m.p₀) (hr : D.model.Keeps r) (h : D.ObeysOn l m r Vbar VLbar φ)
    (h' : D.ObeysOn l m r Vbar VLbar φ') {x : S} (hx : x ∉ D.model.terminal) : φ x = φ' x :=
  WideRule.followsOn_unique (R := D.rule l) hD.model.fits (lowers_rule hD) hζ hp hr
    ((obeysOn_iff hD.model.fits (lowers_rule hD) hζ hr).1 h)
    ((obeysOn_iff hD.model.fits (lowers_rule hD) hζ hr).1 h') hx

variable [CompactSpace J] [Nonempty J] [CompactSpace S] [FirstCountableTopology S]
  [OpensMeasurableSpace S]

/-- **The behaviours that obey the rule with limits on ever finer grids tend to the one that obeys
it on the continuum**, uniformly over the states where the model goes on.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[FirstCountableTopology S]`: the states form a
  compact space, and each state has a countable basis of neighbourhoods
* `[MeasurableSpace S]`, `[OpensMeasurableSpace S]`: open sets of states are measurable
* `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`: the ways to aim form a compact space
  with at least one point
* `[BorelSpace Y]`, `[MeasurableSingletonClass Y]`: the measurable sets of landings are the Borel
  sets, and single landings are measurable
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `D`: the data of the rule (implicit)
* `l`: the parameters of the rule (implicit)
* `m`: the parameters of the metric (implicit)
* `[Fintype A]`: finitely many actions of the players
* `Vbar`: the counts of the players where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `φ`, `hφ`: the robot's behaviour on the continuum; it obeys the rule
* `ι`, `L`: the index and how it runs (implicit)
* `[L.IsCountablyGenerated]`: it runs as in a sequence
* `r`: the grids (implicit)
* `φn`, `hφn`: its behaviours on the grids; from some index on they obey the rule there
* `hD`: the conditions on the data
* `hl`: the conditions on the parameters
* `hζ`: `ζ` is positive
* `hp`: `p₀` is positive
* `hωr`: the robot's discount rate is positive
* `hr`: the grids become ever finer
* `hk`: from some index on the grids keep the rank
* `hV`: the counts of the players where the model ends are continuous
* `h1`: these counts are at least 1
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: these numbers are positive
* `b`: the robot's action

The result is a uniform limit. -/
theorem tendsto_obeys [Nonempty H] [Nonempty Ar] {ι : Type} {L : Filter ι}
    [L.IsCountablyGenerated] {r : ι → SimpleFunc Y Y} {φn : ι → S → Ar → ℝ} (hD : D.Ok)
    (hl : l.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hr : TendstoUniformly (fun n z => r n z) id L) (hk : ∀ᶠ n in L, D.model.Keeps (r n))
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar)
    (h0 : ∀ x, 0 < VLbar x) (hφ : D.Obeys l m Vbar VLbar φ)
    (hφn : ∀ᶠ n in L, D.ObeysOn l m (r n) Vbar VLbar (φn n)) (b : Ar) :
    TendstoUniformlyOn (fun n x => φn n x b) (fun x => φ x b) L D.model.terminalᶜ := by
  refine WideRule.tendsto_follows (R := D.rule l) (ok_rule hD hl) hζ hp hωr hr hk hV h1 hVL h0
    ((obeys_iff hD.model.fits (lowers_rule hD) hζ).1 hφ) ?_ b
  filter_upwards [hφn, hk] with n hn hrn
  exact (obeysOn_iff hD.model.fits (lowers_rule hD) hζ hrn).1 hn

/-- **Exactly one behaviour obeys the rule with limits on the continuum, and it is the limit of the
behaviours on ever finer grids.**

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[FirstCountableTopology S]`: the states form a
  compact space, and each state has a countable basis of neighbourhoods
* `[MeasurableSpace S]`, `[OpensMeasurableSpace S]`: open sets of states are measurable
* `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`: the ways to aim form a compact space
  with at least one point
* `[BorelSpace Y]`, `[MeasurableSingletonClass Y]`: the measurable sets of landings are the Borel
  sets, and single landings are measurable
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `D`: the data of the rule (implicit)
* `l`: the parameters of the rule (implicit)
* `m`: the parameters of the metric (implicit)
* `[Fintype A]`: finitely many actions of the players
* `Vbar`: the counts of the players where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `ι`, `L`: the index and how it runs (implicit)
* `[L.IsCountablyGenerated]`: it runs as in a sequence
* `r`: the grids (implicit)
* `hD`: the conditions on the data
* `hl`: the conditions on the parameters
* `hζ`: `ζ` is positive
* `hp`: `p₀` is positive
* `hωr`: the robot's discount rate is positive
* `hr`: the grids become ever finer
* `hk`: from some index on the grids keep the rank
* `hV`: the counts of the players where the model ends are continuous
* `h1`: these counts are at least 1
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: these numbers are positive

The result is the existence of such behaviours, that only one obeys the rule on the continuum, and
the uniform limit. -/
theorem exists_tendsto_obeys [Nonempty H] [Nonempty Ar] {ι : Type} {L : Filter ι}
    [L.IsCountablyGenerated] {r : ι → SimpleFunc Y Y} (hD : D.Ok)
    (hl : l.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hr : TendstoUniformly (fun n z => r n z) id L) (hk : ∀ᶠ n in L, D.model.Keeps (r n))
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar)
    (h0 : ∀ x, 0 < VLbar x) :
    ∃ (φ : S → Ar → ℝ) (φn : ι → S → Ar → ℝ), D.Obeys l m Vbar VLbar φ ∧
      (∀ φ', D.Obeys l m Vbar VLbar φ' → ∀ x ∉ D.model.terminal, φ' x = φ x) ∧
        (∀ᶠ n in L, D.ObeysOn l m (r n) Vbar VLbar (φn n)) ∧
          ∀ b, TendstoUniformlyOn (fun n x => φn n x b) (fun x => φ x b) L D.model.terminalᶜ := by
  classical
  obtain ⟨φ, hφ⟩ := exists_obeys hD l hζ Vbar VLbar
  have h2 : ∀ n, ∃ ψ : S → Ar → ℝ, D.model.Keeps (r n) → D.ObeysOn l m (r n) Vbar VLbar ψ :=
    fun n => by
      by_cases h : D.model.Keeps (r n)
      · obtain ⟨ψ, hψ⟩ := exists_obeysOn hD l hζ hp h Vbar VLbar
        exact ⟨ψ, fun _ => hψ⟩
      · exact ⟨fun _ _ => 0, fun h' => absurd h' h⟩
  choose φn hφn using h2
  have h3 := hk.mono hφn
  exact ⟨φ, φn, hφ, fun φ' h' x hx => obeys_unique hD hζ h' hφ hx, h3,
    tendsto_obeys hD hl hζ hp hωr hr hk hV h1 hVL h0 hφ h3⟩

/-- **The behaviour that obeys the rule with limits on the continuum is continuous** at each state
that is neither in the closure of the states where the model ends nor on the border.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[FirstCountableTopology S]`: the states form a
  compact space, and each state has a countable basis of neighbourhoods
* `[MeasurableSpace S]`, `[OpensMeasurableSpace S]`: open sets of states are measurable
* `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`: the ways to aim form a compact space
  with at least one point
* `[BorelSpace Y]`, `[MeasurableSingletonClass Y]`: the measurable sets of landings are the Borel
  sets, and single landings are measurable
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `D`: the data of the rule (implicit)
* `l`: the parameters of the rule (implicit)
* `m`: the parameters of the metric (implicit)
* `[Fintype A]`: finitely many actions of the players
* `Vbar`: the counts of the players where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `φ`, `hφ`: the robot's behaviour on the continuum; it obeys the rule
* `hD`: the conditions on the data
* `hl`: the conditions on the parameters
* `hζ`: `ζ` is positive
* `hp`: `p₀` is positive
* `hωr`: the robot's discount rate is positive
* `hV`: the counts of the players where the model ends are continuous
* `h1`: these counts are at least 1
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: these numbers are positive
* `x`: a state (implicit)
* `hx`: it is not in the closure of the states where the model ends
* `hb`: it is not on the border
* `b`: the robot's action

The result is a continuity at a point. -/
theorem continuousAt_obeys [Nonempty H] [Nonempty Ar] (hD : D.Ok) (hl : l.Ok) (hζ : 0 < m.ζ)
    (hp : 0 < m.p₀) (hωr : 0 < m.ωr) (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x) (hφ : D.Obeys l m Vbar VLbar φ) {x : S}
    (hx : x ∉ closure D.model.terminal) (hb : x ∉ D.model.border) (b : Ar) :
    ContinuousAt (fun x => φ x b) x :=
  WideRule.continuousAt_follows (R := D.rule l) (ok_rule hD hl) hζ hp hωr hV h1 hVL h0
    ((obeys_iff hD.model.fits (lowers_rule hD) hζ).1 hφ) hx hb b

end Main

end WideProposal

end SafeAgents

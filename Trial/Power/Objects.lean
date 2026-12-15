import SafeAgents.Power.Axioms.Objects
import Trial.Power.Round

/-!
# Trial: the abstract objects of the power metrics (step 8 of the batch)

Phase A, step 1 (`notes/phase-a-move.md`) moved the definitions and the proved theorems of this
file, unchanged, to `SafeAgents/Power/Axioms/Objects.lean`. What stays here: the examples.

The specification is `notes/model-design.md`, Section 8.1, with Section 6.7 for the objects per
human of the other orders of aggregation and Section 8.1a for rulings 57 and 58.  A level of a
metric first exists as an *abstract object*: a function on the models of a domain, without a
formula (plan decision 16).  The axioms of part (e) are predicates on these objects.  No formula
is here, and nothing here is a metric.

## What is here

* **How an object takes discounting** (ruling 27; ruling 38: no model has a time unit).
  `Discount`: a rate with its factor function, where `factor d` stands for `e^(−rate·d)` at the
  duration `d`; `Discount.Fits` says so over the real numbers, and `Discount.ofRate` is the pair
  that fits.  `DiscountRule`: a `Discount` for the robot (`none`) and for each human (`some h`),
  at each state; `DiscountRule.weight` is the weight per move that it gives;
  `DiscountRule.paper` is the rule of the paper's candidate, one pair for the robot and one for
  all humans.  A rule is the metric's, the same in all models of one modeller (ruling 20 (ii));
  no model is mentioned in `Fits`.
* **The rule is part of the object** (ruling 57, 14 December 2026): `RuleFamily`, a rule for
  each world model, is the field `rule` of every general object.  "The same rates in all models
  of one modeller" (ruling 20 (ii)) is `RuleFamily.SameAlong`, a relation between the rules of
  two models along the modeller's correspondence of players and states (`DiscountRule.AgreeAlong`);
  the paper's family `RuleFamily.paper` satisfies it along every correspondence.
* **On the general layer**: `GACObject`, `IPObject`, `CountObject`, `PPObject`, `TPObject`,
  `LPObject`, each with its rule and a value that is a function of a world model, a record over
  goal sets with volume and the modeller's own policy, and then of what it evaluates;
  `GACObjectAt` for models with blind spots (ruling 30), whose data are given for each human and
  goal; `ITPObject` and `ILPObject`, a human's power along one trajectory and over time and
  trajectories (ruling 36).  The objects of the levels P, T and L may read the record's weights
  (ruling 58).
* **On the models of the Round domain as a type** (`RoundModel`): `RoundGACObject`,
  `RoundIPObject`, `RoundCountObject`, `RoundPPObject`, `RoundTPObject`, `RoundLPObject`,
  `RoundITPObject`, `RoundILPObject`.  They take no discount rule: every round of every model of
  the Round domain has the duration 1, so the factors of a round are fixed with the object.

Each object is a structure with one field, `val`, a function of the model for all types of
states, actions and labels.  The values lie in the scalars of the model (plan decision 15).

## What the arguments are

* **The modeller's own policy** is the parameter of plan decision 13: on a `RoundModel` the
  robot's policy, on the general layer a profile, of which the parts of the modeller's own movers
  are read.  `LPObject` and `ILPObject` take a second profile, which generates the law of the
  paths (`H.plain W.toEventGameForm π′`).
* **The humans whose power counts** (ruling 12) are an argument of the aggregating objects: on
  the general layer a function of the state, by default the record's field `relevant`; in the
  Round domain, whose population is constant, one list.  Which of them an object sums at which
  state is the rule of its candidate (ruling 28).
* **Every general object has a whole discount rule for each model**; which entries it reads is
  its own.  Before ruling 57 the rule was an argument of `val`; a statement that fixed or
  quantified over that argument now reads the object's `rule`, and says the same (an object at a
  fixed rule is an object with that rule).

## Readings and choices

* Recommendations of Section 11.1 followed: the twelve objects are objects of models without
  exits and without blind spots, and a candidate for models with blind spots is an object
  `GACObjectAt K D` with the type of its data chosen by the candidate (item 8); `CountObject` is
  an object of its own (item 15); the aggregating objects take the humans whose power counts as
  an argument (item 14).
* Open (Section 6.7): the axioms of the orders through lives, their treatment of births and
  deaths, and which factor they use.  None of this is decided by a type here.
* `DiscountRule.paper_fits` is a small statement that the specification does not print.
* Ruling 57, choices of Section 8.1a: the rule reads the world model only, not the record (a);
  "the same rates" is stated per modeller, along a correspondence, and per object only for the
  paper's family (d).  The rules of the levels of one candidate are not tied by a property.

## Awkward spots

* **An object is a function on all models**, also on those outside a domain, where no axiom
  speaks about it.  The alternative, a function that takes a proof of membership, would make
  every statement carry that proof.
* **The two lists differ in their arguments** (the rule component, the second profile,
  histories in place of lists of states), so part (e) needs, for the predicate, the definitions
  that fix these arguments in the Round domain.
* **Structures that differ only in their arguments.**  A structure is used instead of a plain
  function type because a variable of a function type with implicit arguments is elaborated with
  its implicit arguments filled in at once.
-/

namespace SafeAgents

variable {S : GameSig} {X K : Type}

/-! ### On the general layer

Each general object has two fields: `rule`, its discount rule for each model (ruling 57), and
`val`, its value, which no longer takes a rule.  The objects of the levels P, T and L may read the
weights of the record (ruling 58). -/

/-- **what a general object evaluates for a goal of a human, as a term**: the capability under
the record's policies for the aims, with the weight that the object's rule gives for the human
in the model.  In a formula: `x ↦ C_h^g(x)`, the capability (`HumanModel.cap`) for the goal `g`
of `h` under the own policy `π`, with the weight per move of the rule `C.rule W` for `h` and the
continuation 0 at terminal states.

* `S`: the signature of the model (movers, event types, information states, actions)
* `X`: the states
* `K`: the scalars
* `[Field K]`: the scalars form a field (the discount weights need one)
* `Γ`, `A`: the goal labels and the aims
* `C`: the general object of the capability, read for its discount rule only
* `W`: the world model
* `H`: the modeller's record, with goal sets as goal families
* `π`: the own policy, the profile of the modeller's own movers
* `h`: the human whose goal it is
* `g`: the goal label

The result is the capability of `h` for `g` as a function of the state, `X → K`. -/
noncomputable example [Field K] {Γ A : Type} (C : GACObject K) (W : WorldModel S X K)
    (H : HumanModel S (GoalSet Γ A X K) A X K) (π : Profile S K) (h : S.M) (g : Γ) : X → K :=
  H.cap W.toEventGameForm ((C.rule W).weight W.toEventGameForm (some h)) π h (fun _ _ => 0) g

end SafeAgents

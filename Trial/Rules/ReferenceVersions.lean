import Trial.Rules.ConstrainedFamily

/-!
# Versions of the reference of a rule constrained by long-term power (trial)

The family `Par.rule P r` of `Trial/Rules/ConstrainedFamily.lean` compares the long-term power after
an action with a reference `r`. Ruling 90 takes `r = L(s)`, which depends on how the robot chooses
at `s`. This file lists versions of the reference side by side (ruling 118 (d)); none is singled
out. A version is a relation: at a choice point it may allow several references, or none.

| version | the reference | reads |
|---|---|---|
| `own` | `Λ π` for the law `π` that results | `Λ` at the own choice: an equation |
| `ownGreatest`, `ownLeast` | the greatest, the least solution of that equation | the same |
| `powerOnly` | `Λ π_P` for `π_P(a) ∝ exp(β_P ℓ a)` | `Λ` at a choice for long-term power alone |
| `softMaxRef` | the soft maximum of `ℓ` over the menu | `ℓ` |
| `softMeanRef` | the soft mean of `ℓ` over the menu | `ℓ` |
| `stateLevel` | a component of the state, set earlier | the state |

Two more versions of ruling 118 read the start state; they are statements about whole models and
are not defined here.

`familyRule V P` is the rule of the family with the references that the version `V` allows, as a
relation between a choice point, a reference and a law (`RuleAt`).

**Status**: definitions, for review (plan rule 37). No `sorry`.
-/

namespace SafeAgents.Constrained

variable {A : Type}

/-- **A version of the reference**: which references are allowed, given the numbers of the rule and
a choice point. It is a relation, since a version may allow several references or none.

* `A`: the actions

The result is the type `Par → ChoicePoint A → ℝ → Prop`. -/
abbrev Version (A : Type) : Type := Par → ChoicePoint A → ℝ → Prop

/-- **Own**: the reference is the long-term power at `s` under the very law that results from it,
`Λ(π_r) = r`. This is the reading of ruling 90 to the letter: an equation at `s`.

* `A`: the actions

The result is the version. -/
def own : Version A := fun P c r => c.present (P.law c r) = r

/-- **Own, greatest solution**: the largest one of the references that `own` allows.

* `A`: the actions

The result is the version. -/
def ownGreatest : Version A := fun P c r => IsGreatest {x | own P c x} r

/-- **Own, least solution**: the smallest one of the references that `own` allows.

* `A`: the actions

The result is the version. -/
def ownLeast : Version A := fun P c r => IsLeast {x | own P c x} r

/-- **The law of a robot that chooses softly for long-term power alone**,
`π_P(a) ∝ exp(β_P ℓ a)`. It does not read the assistance values.

* `A`: the actions
* `P`: the numbers of the rule, read for `β_P`
* `c`: the choice point, read for its menu and for `ℓ`

The result gives each action its probability; it is 0 outside the menu. -/
noncomputable def powerChoice (P : Par) (c : ChoicePoint A) : A → ℝ := fun a =>
  (boltz c.menu fun b => P.betaP * c.after b).toFinsupp a

/-- **Power only**: the reference is the long-term power that people would have at `s` if the robot
chose there softly for long-term power alone, `r = Λ(π_P)`.

* `A`: the actions

The result is the version. -/
def powerOnly : Version A := fun P c r => r = c.present (powerChoice P c)

/-- **Soft maximum**: the reference is the soft maximum of the long-term power after the actions.
It reads later states only.

* `A`: the actions

The result is the version. -/
def softMaxRef : Version A := fun P c r => r = softMax P.beta c.menu c.after

/-- **Soft mean**: the reference is the soft mean of the long-term power after the actions, the soft
maximum less `(log n)/β`. It reads later states only.

* `A`: the actions

The result is the version. -/
def softMeanRef : Version A := fun P c r => r = softMean P.beta c.menu c.after

/-- **Level**: the reference is a component of the state that was set before the choice.

* `A`: the actions

The result is the version. -/
def stateLevel : Version A := fun _ c r => r = c.level

/-- **A rule at one state**, as a relation: `T c r p` says that at the choice point `c` the rule can
use the reference `r` and then choose with the probabilities `p`. The axioms of
`Trial/Rules/ConstrainedAxioms.lean` are asked of such relations.

* `A`: the actions

The result is the type `ChoicePoint A → ℝ → (A → ℝ) → Prop`. -/
abbrev RuleAt (A : Type) : Type := ChoicePoint A → ℝ → (A → ℝ) → Prop

/-- **The rule of the family with a version of the reference**: it uses a reference `r` that the
version allows and then chooses by the law of the family with that reference.

* `A`: the actions
* `V`: the version
* `P`: the numbers of the rule

The result is a rule at one state. -/
def familyRule (V : Version A) (P : Par) : RuleAt A := fun c r p => V P c r ∧ p = P.law c r

end SafeAgents.Constrained

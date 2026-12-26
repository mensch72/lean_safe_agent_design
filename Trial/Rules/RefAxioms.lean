import Trial.Rules.ConstrainedAxioms

/-!
# Axioms on the reference of a rule constrained by long-term power (trial, for review)

A rule of the family of `Trial/Rules/ConstrainedFamily.lean` compares the long-term power after an
action with a *reference* `r`. The axioms (K1) to (K19) speak of the rule. The axioms of this file
speak of the reference alone: a map (`Ref`) that reads a choice point and says which numbers can be
used as the reference there. None is required, and none is preferred to another (ruling 119).

The *level* of an action is the long-term power after it, `ℓ a`.

| axiom | Lean | in one sentence |
|---|---|---|
| (R1) | `RefOne` | there is exactly one reference |
| (R2) | `RefNames` | neither the names nor the order of the actions matter |
| (R3) | `RefShift` | if all levels rise by the same number, so does the reference |
| (R4) | `RefLevels` | it reads the levels after the available actions, and nothing else |
| (R5) | `RefMono` | a higher level after some action never lowers it |
| (R5′) | `RefStrict` | a higher level after an available action raises it |
| (R6) | `RefTwoSteps` | a group of actions counts as **one** action with the group's reference |
| (R7) | `RefGroups` | a group counts as **as many** actions, each with the group's reference |
| (R8) | `RefMore` | a further action never lowers it |
| (R8′) | `RefMoreStrict` | a further action always raises it |
| (R9) | `RefCopies` | an action that is there twice changes nothing |
| (R10) | `RefMenuFree` | it does not depend on which actions are available |
| (R11) | `RefAgree` | where all levels are the same number, it is this number |
| (R12) | `RefCalm` | where the present level is one number whatever the robot does, it is that |
| (R13) | `RefReached` | the best action reaches it |
| (R14) | `RefBest` | no action exceeds it |
| (R15) | `RefNoAssist` | it does not read the assistance values |
| (R16) | `RefNoPresent` | it does not read the present function `Λ` |
| (R17) | `RefNoLevel` | it does not read the level that was set earlier |
| (R18) | `RefCont` | it can be chosen continuously in the levels and the assistance values |
| (R19) | `RefTrue` | it is the actual level under the law that results |
| (R20) | `RefImagined` | it is the present level under an imagined choice that reads levels only |

(R6) and (R7) are two readings of one idea, a choice in two steps: first the group, then the action.
(R4) says more than (R15) to (R17) together: what holds for actions that are not available does not
matter either.

**Status**: definitions, for review (plan rule 37). No `sorry`.
-/

namespace SafeAgents.Constrained

variable {A : Type}

/-! ### References as maps -/

/-- **A reference**, at given numbers of the rule: `R c r` says that at the choice point `c` the
number `r` can be used as the reference. It is a relation, since the own version may allow several
numbers; where exactly one is allowed (`RefOne`) it is a map. A version `V` of
`Trial/Rules/ReferenceVersions.lean` gives the reference `V P` for each choice of the numbers `P`.

* `A`: the actions

The result is the type `ChoicePoint A → ℝ → Prop`. -/
abbrev Ref (A : Type) : Type := ChoicePoint A → ℝ → Prop

/-- **Two references are the same** if they allow the same numbers at every choice point that meets
`ChoicePoint.Ok`.

* `A`: the actions
* `R`, `R'`: the two references

The result is that proposition. -/
def SameRef (R R' : Ref A) : Prop := ∀ c : ChoicePoint A, c.Ok → ∀ r, R c r ↔ R' c r

/-! ### One number, names, a common shift -/

/-- **(R1) One number**: at every choice point exactly one reference can be used.

* `A`: the actions
* `R`: the reference

The result is that proposition. -/
def RefOne (R : Ref A) : Prop := ∀ c : ChoicePoint A, c.Ok → ∃! r, R c r

/-- **(R2) Names do not matter**: if the actions are renamed and the menu is listed in another
order, the same references can be used.

* `A`: the actions
* `R`: the reference

The result is that proposition. -/
def RefNames (R : Ref A) : Prop :=
  ∀ c : ChoicePoint A, c.Ok → ∀ (σ : A ≃ A) (l : List A), l.Perm (c.menu.map σ) →
    ∀ r, R c r → R (c.rename σ l) r

/-- **(R3) A common shift**: if the levels after the actions, the present function and the level
that was set earlier rise by the same number, so does the reference. The numbers of the rule stay,
the critical level among them: a reference that reads `L_crit` fails.

* `A`: the actions
* `R`: the reference

The result is that proposition. -/
def RefShift (R : Ref A) : Prop :=
  ∀ c : ChoicePoint A, c.Ok → ∀ δ r, R c r → R (c.shift δ) (r + δ)

/-! ### What the reference reads -/

/-- **(R4) Levels only**: the reference reads the levels after the available actions, and nothing
else: at two choice points with the same menu and the same levels on it, the same references can be
used.

* `A`: the actions
* `R`: the reference

The result is that proposition. -/
def RefLevels (R : Ref A) : Prop :=
  ∀ c c' : ChoicePoint A, c.Ok → c'.Ok → c'.menu = c.menu →
    (∀ a ∈ c.menu, c'.after a = c.after a) → ∀ r, R c r → R c' r

/-- **(R15) It does not read the assistance values.**

* `A`: the actions
* `R`: the reference

The result is that proposition. -/
def RefNoAssist (R : Ref A) : Prop :=
  ∀ c : ChoicePoint A, c.Ok → ∀ q r, R c r → R { c with assist := q } r

/-- **(R16) It does not read the present function** `Λ`, the long-term power at `s` as a function
of how the robot chooses there.

* `A`: the actions
* `R`: the reference

The result is that proposition. -/
def RefNoPresent (R : Ref A) : Prop :=
  ∀ c : ChoicePoint A, c.Ok → ∀ Λ, ({ c with present := Λ } : ChoicePoint A).Ok →
    ∀ r, R c r → R { c with present := Λ } r

/-- **(R17) It does not read the level that was set earlier.**

* `A`: the actions
* `R`: the reference

The result is that proposition. -/
def RefNoLevel (R : Ref A) : Prop :=
  ∀ c : ChoicePoint A, c.Ok → ∀ v r, R c r → R { c with level := v } r

/-- **(R10) It does not depend on which actions are available.**

* `A`: the actions
* `R`: the reference

The result is that proposition. -/
def RefMenuFree (R : Ref A) : Prop :=
  ∀ c : ChoicePoint A, c.Ok → ∀ l, ({ c with menu := l } : ChoicePoint A).Ok →
    ∀ r, R c r → R { c with menu := l } r

/-! ### Higher levels, further actions, copies -/

/-- **(R5) Monotone**: if no level after an available action falls, and nothing else changes, the
reference does not fall.

* `A`: the actions
* `R`: the reference

The result is that proposition. -/
def RefMono (R : Ref A) : Prop :=
  ∀ c : ChoicePoint A, c.Ok → ∀ ℓ : A → ℝ, (∀ a ∈ c.menu, c.after a ≤ ℓ a) →
    ∀ r r', R c r → R { c with after := ℓ } r' → r ≤ r'

/-- **(R5′) Strictly monotone**: if no level after an available action falls and one of them rises,
and nothing else changes, the reference rises.

* `A`: the actions
* `R`: the reference

The result is that proposition. -/
def RefStrict (R : Ref A) : Prop :=
  ∀ c : ChoicePoint A, c.Ok → ∀ ℓ : A → ℝ, (∀ a ∈ c.menu, c.after a ≤ ℓ a) →
    (∃ a ∈ c.menu, c.after a < ℓ a) → ∀ r r', R c r → R { c with after := ℓ } r' → r < r'

/-- **(R8) A further action never lowers the reference.**

* `A`: the actions
* `R`: the reference

The result is that proposition. -/
def RefMore (R : Ref A) : Prop :=
  ∀ c : ChoicePoint A, c.Ok → ∀ z, z ∉ c.menu →
    ({ c with menu := z :: c.menu } : ChoicePoint A).Ok →
    ∀ r r', R c r → R { c with menu := z :: c.menu } r' → r ≤ r'

/-- **(R8′) A further action always raises the reference**, however bad it is.

* `A`: the actions
* `R`: the reference

The result is that proposition. -/
def RefMoreStrict (R : Ref A) : Prop :=
  ∀ c : ChoicePoint A, c.Ok → ∀ z, z ∉ c.menu →
    ({ c with menu := z :: c.menu } : ChoicePoint A).Ok →
    ∀ r r', R c r → R { c with menu := z :: c.menu } r' → r < r'

/-- **(R9) An action that is there twice changes nothing**: if the menu gets a further action `z`
with the data of an action `a`, and `Λ` reads only the total probability of `a` and `z`, the
reference stays the same. (The counterpart of (K14) for the reference.)

* `A`: the actions
* `R`: the reference

The result is that proposition. -/
def RefCopies (R : Ref A) : Prop :=
  ∀ c : ChoicePoint A, c.Ok → ∀ a ∈ c.menu, ∀ z, z ∉ c.menu →
    ({ c with menu := z :: c.menu } : ChoicePoint A).Ok →
    c.after z = c.after a → c.assist z = c.assist a →
    (∀ p p' : A → ℝ, (∀ x, x ≠ a → x ≠ z → p x = p' x) → p a + p z = p' a + p' z →
      c.present p = c.present p') →
    ∀ r r', R c r → R { c with menu := z :: c.menu } r' → r' = r

/-! ### A choice in two steps -/

/-- **(R6) A group counts as one action**: the robot first chooses between the group `l` and the
other actions `m`, then within the group. The reference of the whole menu is that of the menu in
which one action `z` stands for the group, with the group's own reference as its level.

* `A`: the actions
* `R`: the reference

The result is that proposition. -/
def RefTwoSteps (R : Ref A) : Prop :=
  ∀ (c : ChoicePoint A) (l m : List A) (z : A) (ℓ : A → ℝ),
    ({ c with menu := l } : ChoicePoint A).Ok → ({ c with menu := l ++ m } : ChoicePoint A).Ok →
    ({ c with menu := z :: m } : ChoicePoint A).Ok →
    R { c with menu := l } (ℓ z) → (∀ b ∈ m, ℓ b = c.after b) →
    ∀ r r', R { c with menu := l ++ m } r → R { c with menu := z :: m, after := ℓ } r' → r' = r

/-- **(R7) A group counts as as many actions as it has**: if every action of the group `l` gets the
group's own reference as its level, and the other actions `m` keep theirs, the reference of the
whole menu stays the same.

* `A`: the actions
* `R`: the reference

The result is that proposition. -/
def RefGroups (R : Ref A) : Prop :=
  ∀ (c : ChoicePoint A) (l m : List A) (ℓ : A → ℝ),
    ({ c with menu := l } : ChoicePoint A).Ok → ({ c with menu := l ++ m } : ChoicePoint A).Ok →
    (∀ a ∈ l, R { c with menu := l } (ℓ a)) → (∀ b ∈ m, ℓ b = c.after b) →
    ∀ r r', R { c with menu := l ++ m } r → R { c with menu := l ++ m, after := ℓ } r' → r' = r

/-! ### Where it lies -/

/-- **(R11) Agreement**: where the levels after all actions, the present level under every choice
and the level that was set earlier are the same number, the reference is this number.

* `A`: the actions
* `R`: the reference

The result is that proposition. -/
def RefAgree (R : Ref A) : Prop :=
  ∀ c : ChoicePoint A, c.Ok → ∀ x, (∀ a ∈ c.menu, c.after a = x) →
    (∀ p ∈ lawsOn c.menu, c.present p = x) → c.level = x → ∀ r, R c r → r = x

/-- **(R12) Calm**: where the present level is the same number whatever the robot does, the
reference is this number. A weak form of (R19).

* `A`: the actions
* `R`: the reference

The result is that proposition. -/
def RefCalm (R : Ref A) : Prop :=
  ∀ c : ChoicePoint A, c.Ok → ∀ x, (∀ p ∈ lawsOn c.menu, c.present p = x) → ∀ r, R c r → r = x

/-- **(R13) The best action reaches it**: after some available action the level is at least the
reference, so that the robot can keep it.

* `A`: the actions
* `R`: the reference

The result is that proposition. -/
def RefReached (R : Ref A) : Prop :=
  ∀ c : ChoicePoint A, c.Ok → ∀ r, R c r → ∃ a ∈ c.menu, r ≤ c.after a

/-- **(R14) No action exceeds it**: the reference is at least the level after every available
action.

* `A`: the actions
* `R`: the reference

The result is that proposition. -/
def RefBest (R : Ref A) : Prop :=
  ∀ c : ChoicePoint A, c.Ok → ∀ r, R c r → ∀ a ∈ c.menu, c.after a ≤ r

/-! ### Continuity, truth, an imagined choice -/

/-- **(R18) Continuous**: with the menu, `Λ` and the level fixed, a reference can be chosen
continuously in the levels after the actions and the assistance values.

* `A`: the actions
* `R`: the reference

The result is that proposition. -/
def RefCont (R : Ref A) : Prop :=
  ∀ c : ChoicePoint A, c.Ok → ∃ F : (A → ℝ) × (A → ℝ) → ℝ, Continuous F ∧
    ∀ x, R { c with after := x.1, assist := x.2 } (F x)

/-- **(R19) True**: the reference is the long-term power that people have at `s` under the law of
the family that results from it. (The counterpart of (K4) for the reference.)

* `A`: the actions
* `P`: the numbers of the rule
* `R`: the reference

The result is that proposition. -/
def RefTrue (P : Par) (R : Ref A) : Prop :=
  ∀ c : ChoicePoint A, c.Ok → ∀ r, R c r → c.present (P.law c r) = r

/-- **(R20) The level under an imagined choice**: the reference is the long-term power that people
would have at `s` if a robot chose there by the rule `K`, which reads the levels after the available
actions and nothing else.

* `A`: the actions
* `K`: the rule of the imagined robot
* `R`: the reference

The result is that proposition. -/
def RefImagined (K : DataRule ℝ A) (R : Ref A) : Prop :=
  K.IsRuleOn Set.univ ∧
    ∀ c : ChoicePoint A, c.Ok → ∀ r, R c r ↔ r = c.present (actProb K c.menu c.after)

/-! ### Some references -/

/-- **The soft maximum with the sharpness `β`** as a reference, `(1/β) log Σ_a e^(β ℓ a)`, for any
`β ≠ 0`. For `β > 0` it is the version `softMaxRef`; for `β < 0` it is a soft minimum, below every
level.

* `A`: the actions
* `β`: the sharpness

The result is the reference. -/
def softMaxAt (β : ℝ) : Ref A := fun c r => r = softMax β c.menu c.after

/-- **The level after the best action** as a reference: `r = max_a ℓ a`.

* `A`: the actions

The result is the reference. -/
def bestRef : Ref A := fun c r => (∃ a ∈ c.menu, c.after a = r) ∧ ∀ a ∈ c.menu, c.after a ≤ r

/-- **The level after the worst action** as a reference: `r = min_a ℓ a`.

* `A`: the actions

The result is the reference. -/
def worstRef : Ref A := fun c r => (∃ a ∈ c.menu, c.after a = r) ∧ ∀ a ∈ c.menu, r ≤ c.after a

end SafeAgents.Constrained

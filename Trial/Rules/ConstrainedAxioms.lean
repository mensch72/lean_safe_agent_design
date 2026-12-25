import Trial.Rules.ReferenceVersions

/-!
# Candidate axioms on rules constrained by long-term power (trial)

The axioms of ruling 90 (c) and of ruling 118 (d), each a statement of its own (ruling 46). None is
required, and none is preferred to another (ruling 119): `Trial/Rules/ConstrainedVerdicts*.lean`
say which version of the rule meets which axiom.

An axiom speaks of a rule at one state (`RuleAt`): a relation `T c r p` between a choice point `c`,
a reference `r` that the rule can use there, and a law `p` that results. It is asked at the choice
points that meet `ChoicePoint.Ok`.

| axiom | meaning |
|---|---|
| (K1) | defined: at every choice point some law is allowed |
| (K2) | determined: at most one law is allowed |
| (K3) | the reference does not depend on the choice at `s`: assistance values do not move it |
| (K4) | true level: the reference is the long-term power at `s` under the law that results |
| (K5) | reads later states only: `Λ` plays no role |
| (K6) | continuous in `ℓ` and `q` |
| (K7) | where no action brings a decline, only assistance counts |
| (K8) | Pareto monotone in `(ℓ, q)` |
| (K9) | crisis priority: at or below `L_crit` the assistance values play no role |
| (K10) | bounded exchange rate between assistance and a shortfall |
| (K11) | a common shift of `ℓ`, `Λ`, the level and `L_crit` changes nothing |
| (K12) | neither the names nor the order of the actions matter |
| (K13) | Luce's axiom: the rest of the menu does not change the ratio of two probabilities |
| (K14) | a copy of an action changes nothing for the other actions |

(K7), (K9) and (K10) speak of a level. There are two readings (`LevelKind`): the reference that the
rule **uses**, and the **actual** long-term power at `s` under the law that results. Under (K4) they
are the same.

**Status**: definitions, for review (plan rule 37). No `sorry`.
-/

namespace SafeAgents.Constrained

variable {A : Type}

/-! ### The two readings of "the level at `s`" -/

/-- **Which level an axiom compares with**: the two readings of "the long-term power at `s`". -/
inductive LevelKind : Type
  /-- the reference that the rule uses -/
  | used
  /-- the long-term power that people have at `s` under the law that results -/
  | actual

/-- **The level at `s`** in the reading `k`.

* `A`: the actions
* `k`: the reading
* `c`: the choice point
* `r`: the reference that the rule uses
* `p`: the law that results

The result is `r` for `used` and `Λ p` for `actual`. -/
def LevelKind.read (k : LevelKind) (c : ChoicePoint A) (r : ℝ) (p : A → ℝ) : ℝ :=
  match k with
  | .used => r
  | .actual => c.present p

/-! ### Existence, uniqueness, and what the reference reads -/

/-- **(K1) Defined**: at every choice point the rule allows at least one law.

* `A`: the actions
* `T`: the rule

The result is that proposition. -/
def AxiomK1 (T : RuleAt A) : Prop := ∀ c : ChoicePoint A, c.Ok → ∃ r p, T c r p

/-- **(K2) Determined**: at every choice point the rule allows at most one law.

* `A`: the actions
* `T`: the rule

The result is that proposition. -/
def AxiomK2 (T : RuleAt A) : Prop :=
  ∀ c : ChoicePoint A, c.Ok → ∀ r p r' p', T c r p → T c r' p' → p = p'

/-- **(K3) The reference does not depend on the choice at `s`**: if only the assistance values
change, every reference that the rule could use can still be used. The assistance values stand for
the choice, since they are what makes the robot choose otherwise while `ℓ` and `Λ` stay the same.
In the family this says that the part of the log-odds that is not assistance stays the same
(`net_sub_assist`).

* `A`: the actions
* `T`: the rule

The result is that proposition. -/
def AxiomK3 (T : RuleAt A) : Prop :=
  ∀ c : ChoicePoint A, c.Ok → ∀ q r p, T c r p → ∃ p', T { c with assist := q } r p'

/-- **(K4) True level**: the reference is the long-term power that people have at `s` under the law
that results, so that a shortfall is a decline from the present level.

* `A`: the actions
* `T`: the rule

The result is that proposition. -/
def AxiomK4 (T : RuleAt A) : Prop :=
  ∀ c : ChoicePoint A, c.Ok → ∀ r p, T c r p → c.present p = r

/-- **(K5) Reads later states only**: a law that the rule allows stays allowed if the present
function `Λ` is replaced by another one. What comes after the actions (`ℓ`), their assistance
values and a level set earlier may be read.

* `A`: the actions
* `T`: the rule

The result is that proposition. -/
def AxiomK5 (T : RuleAt A) : Prop :=
  ∀ c : ChoicePoint A, c.Ok → ∀ Λ, ({ c with present := Λ } : ChoicePoint A).Ok →
    ∀ r p, T c r p → ∃ r', T { c with present := Λ } r' p

/-- **(K6) Continuous**: with the menu, `Λ` and the level fixed, there is a continuous map from the
pairs `(ℓ, q)` to laws that the rule allows. For a determined rule this says that the law is a
continuous function of `(ℓ, q)`; for a rule that allows several laws it says that some choice among
them is continuous. It contains that the rule is defined at every `(ℓ, q)`.

* `A`: the actions
* `T`: the rule

The result is that proposition. -/
def AxiomK6 (T : RuleAt A) : Prop :=
  ∀ c : ChoicePoint A, c.Ok → ∃ F : (A → ℝ) × (A → ℝ) → A → ℝ, Continuous F ∧
    ∀ x, ∃ r, T { c with after := x.1, assist := x.2 } r (F x)

/-! ### Long-term power and assistance -/

/-- **(K7) Where no action brings a decline, only assistance counts**: if the level at `s` is at
least `L_crit + h` and after no action of the menu the long-term power is below it, then the rule
is soft assistance, `π(a) ∝ exp(β_A q a)`. The ratios are multiplied out.

* `A`: the actions
* `P`: the numbers of the rule, read for `β_A`, `L_crit` and `h`
* `k`: the reading of the level at `s`
* `T`: the rule

The result is that proposition. -/
def AxiomK7 (P : Par) (k : LevelKind) (T : RuleAt A) : Prop :=
  ∀ c : ChoicePoint A, c.Ok → ∀ r p, T c r p → P.crit + P.band ≤ k.read c r p →
    (∀ a ∈ c.menu, k.read c r p ≤ c.after a) → ∀ a ∈ c.menu, ∀ b ∈ c.menu,
      p a * Real.exp (P.betaA * c.assist b) = p b * Real.exp (P.betaA * c.assist a)

/-- **(K8) Pareto monotone**: of two actions of one menu, one that has not less long-term power
after it and not less assistance value has not less probability.

* `A`: the actions
* `T`: the rule

The result is that proposition. -/
def AxiomK8 (T : RuleAt A) : Prop :=
  ∀ c : ChoicePoint A, c.Ok → ∀ r p, T c r p → ∀ a ∈ c.menu, ∀ b ∈ c.menu,
    c.after b ≤ c.after a → c.assist b ≤ c.assist a → p b ≤ p a

/-- **(K9) Crisis priority**: where the level at `s` is at most `L_crit`, the assistance values play
no role: the law stays allowed for all other assistance values.

* `A`: the actions
* `crit`: the critical level
* `k`: the reading of the level at `s`
* `T`: the rule

The result is that proposition. -/
def AxiomK9 (crit : ℝ) (k : LevelKind) (T : RuleAt A) : Prop :=
  ∀ c : ChoicePoint A, c.Ok → ∀ r p, T c r p → k.read c r p ≤ crit →
    ∀ q, ∃ r', T { c with assist := q } r' p

/-- **(K10) Bounded exchange rate**: up to every height `M` above `L_crit` there is a rate `ε` such
that an action with more assistance value, but with a shortfall that is larger by more than `ε`
times the gain in assistance, has the lower probability. The rate may depend on `M`, since the
penalty of ruling 90 falls as the margin grows.

* `A`: the actions
* `crit`: the critical level
* `k`: the reading of the level at `s`, from which the shortfalls are counted
* `T`: the rule

The result is that proposition. -/
def AxiomK10 (crit : ℝ) (k : LevelKind) (T : RuleAt A) : Prop :=
  ∀ M : ℝ, ∃ ε : ℝ, ∀ c : ChoicePoint A, c.Ok → ∀ r p, T c r p → k.read c r p ≤ crit + M →
    ∀ a ∈ c.menu, ∀ b ∈ c.menu, c.assist b ≤ c.assist a →
      ε * (c.assist a - c.assist b) <
        shortfall (k.read c r p) (c.after a) - shortfall (k.read c r p) (c.after b) → p a < p b

/-! ### Units, names, menus -/

/-- **A shift of the critical level.**

* `P`: the numbers of the rule
* `δ`: the shift

The result is `P` with `L_crit + δ` in the place of `L_crit`. -/
def Par.shift (P : Par) (δ : ℝ) : Par := { P with crit := P.crit + δ }

/-- **A shift of all levels at a choice point.**

* `A`: the actions
* `c`: the choice point
* `δ`: the shift

The result is `c` with `ℓ`, `Λ` and the level raised by `δ`. -/
def ChoicePoint.shift (c : ChoicePoint A) (δ : ℝ) : ChoicePoint A :=
  { c with
    after := fun a => c.after a + δ
    present := fun p => c.present p + δ
    level := c.level + δ }

/-- **(K11) Shift invariance**, for a family of rules in the numbers `P`: if `ℓ`, `Λ`, the level and
`L_crit` are raised by the same number, the laws stay the same and the references rise by that
number. So only differences of long-term power matter.

* `A`: the actions
* `T`: the rule for all numbers

The result is that proposition. -/
def AxiomK11 (T : Par → RuleAt A) : Prop :=
  ∀ P : Par, P.Ok → ∀ c : ChoicePoint A, c.Ok → ∀ δ r p, T P c r p →
    T (P.shift δ) (c.shift δ) (r + δ) p

/-- **A choice point with other names for the actions**: the action `a` is called `σ a`, and the
menu is given by the list `l`. The present function reads the probabilities under the old names.

* `A`: the actions
* `c`: the choice point
* `σ`: the new names, a one-to-one map of the actions onto themselves
* `l`: the menu in the new names, in any order

The result is the renamed choice point. -/
def ChoicePoint.rename (c : ChoicePoint A) (σ : A ≃ A) (l : List A) : ChoicePoint A where
  menu := l
  after := fun a => c.after (σ.symm a)
  assist := fun a => c.assist (σ.symm a)
  present := fun p => c.present fun a => p (σ a)
  level := c.level

/-- **(K12) Neither the names nor the order of the actions matter**: if the actions are renamed and
the menu is listed in another order, the same reference can be used and each action keeps its
probability under its new name.

* `A`: the actions
* `T`: the rule

The result is that proposition. -/
def AxiomK12 (T : RuleAt A) : Prop :=
  ∀ c : ChoicePoint A, c.Ok → ∀ (σ : A ≃ A) (l : List A), l.Perm (c.menu.map σ) →
    ∀ r p, T c r p → T (c.rename σ l) r fun a => p (σ.symm a)

/-- **(K13) Luce's axiom across menus**: at two choice points that differ in the menu only, two
actions that are available at both have the same ratio of probabilities. The ratios are multiplied
out, as in (D4).

* `A`: the actions
* `T`: the rule

The result is that proposition. -/
def AxiomK13 (T : RuleAt A) : Prop :=
  ∀ c : ChoicePoint A, c.Ok → ∀ l, ({ c with menu := l } : ChoicePoint A).Ok →
    ∀ r p r' p', T c r p → T { c with menu := l } r' p' →
      ∀ a b, a ∈ c.menu → b ∈ c.menu → a ∈ l → b ∈ l → p a * p' b = p b * p' a

/-- **(K14) Copies do not matter**: if the menu gets a further action `z` with the data of an action
`a`, and `Λ` reads only the total probability of `a` and `z`, then every other action keeps its
probability. (The example of Debreu, and of the red and the blue bus, against Luce's axiom.)

* `A`: the actions
* `T`: the rule

The result is that proposition. -/
def AxiomK14 (T : RuleAt A) : Prop :=
  ∀ c : ChoicePoint A, c.Ok → ∀ a ∈ c.menu, ∀ z, z ∉ c.menu →
    ({ c with menu := z :: c.menu } : ChoicePoint A).Ok →
    c.after z = c.after a → c.assist z = c.assist a →
    (∀ p p' : A → ℝ, (∀ x, x ≠ a → x ≠ z → p x = p' x) → p a + p z = p' a + p' z →
      c.present p = c.present p') →
    ∀ r p r' p', T c r p → T { c with menu := z :: c.menu } r' p' →
      ∀ b ∈ c.menu, b ≠ a → p' b = p b

end SafeAgents.Constrained

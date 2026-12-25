import Trial.Power.PolicyModel
import SafeAgents.Power.Axioms.DecisionRuleChain

/-!
# Candidate axioms on decision rules (trial; plan task 3.2, ruling 71, question B2)

Ruling 71 asks that the form of the robot's policy on the rescaled scale be derived from axioms.
This file states candidate axioms on the decision rules of `Trial/Power/PolicyModel.lean`, for
review (plan rule 37). None is required and none is chosen (ruling 46): the theorems say which
axioms force which form (`Trial/Power/DecisionForms.lean`, `Trial/Power/DecisionFormsCost.lean`)
and which rule meets which axioms (`Trial/Power/DecisionVerdicts.lean`). The axioms on rules that
read the law of `L` at the successors are in `Trial/Power/DecisionFormsLaw.lean`.

**The frame.** A rule gets the available actions and one datum per action; a small cost is good.
At the count level the datum is the cost `c(a) = E[2^(−ηρ L)]` of the action `a`, the expectation
over its successors, a positive real; up to the discount factor it is the action's share in the
count of the present state. `DataRule V A` is the type of the rules that read a datum of any type
`V`; `DecisionRule ℝ A` is the case `V = ℝ`. The axioms speak of the probabilities `actProb` at
the menus `IsMenu D l x` only: the list `l` of the available actions is not empty and lists no
action twice, and every datum lies in the set `D` of the admissible data (for costs the positive
reals, `costs`).

**The axioms.**

* (D1) `AxiomD1`: an action enters only through its cost. On `DecisionRule ℝ A` this is the type
  together with the law `reads`; it is a condition on rules that could read more
  (`axiomD1_iff_factor`).
* (D2) `AxiomD2`: neither the names of the actions nor their order in the list matter.
* (D3) `AxiomD3`: every available action has a positive probability.
* (D4) `AxiomD4`: Luce's choice axiom.
* (D5) `AxiomD5`: a common factor of all costs changes nothing (a shift of `L`).
* (D5′) `AxiomD5Shift`: a common summand of all costs changes nothing.
* (D6) `AxiomD6`, `AxiomD6Strict`: a lower cost never gets a lower probability; a strictly lower
  cost gets a strictly higher one.
* (D7) `AxiomD7`: for a family of rules with a parameter `β`, rescaling the action values
  together with `β` changes nothing.

**Status**: definitions, and proofs of the elementary facts about them; no `sorry`.
-/

namespace SafeAgents

variable {V W A : Type}

/-! ### Rules that read data, probabilities, menus -/

/-- A **decision rule that reads data of a type `V`**: a total, single-valued map from the list
of the available actions and one datum per action to a weighted list of actions with real weights.
It is `DecisionRule` with the type of what is read set free, so `DataRule ℝ A` is
`DecisionRule ℝ A`. Why set free: axiom (D1), that an action enters only through its cost, says
something only about rules that could read more. Two cases are used: `V = ℝ`, the cost of the
action, and `V = FinDist ℝ ℝ`, the law of `L` at the successors of the action, which form (a) of
question B2 reads.

* `V`: the data
* `A`: the actions

The result is the type `List A → (A → V) → FinDist ℝ A`. -/
abbrev DataRule (V A : Type) : Type := List A → (A → V) → FinDist ℝ A

/-- The **probability of an action** under a rule: the total weight that the rule's weighted list
gives to the action (an action may stand in it several times).

* `V`, `A`: the data and the actions
* `R`: the rule
* `l`: the available actions
* `x`: the datum of each action
* `a`: the action

The result is a real number. -/
noncomputable def actProb (R : DataRule V A) (l : List A) (x : A → V) (a : A) : ℝ :=
  (R l x).toFinsupp a

/-- The **admissible costs**: the positive reals. A count-level cost `E[2^(−ηρ L)]` is positive,
since `L` is finite at every state.

The result is the set `(0, ∞)` of reals. -/
abbrev costs : Set ℝ := Set.Ioi 0

/-- A **menu with data**: at least one action is available, no action is listed twice, and the
datum of every available action is admissible. The axioms are asked at such menus only.

* `V`, `A`: the data and the actions
* `D`: the admissible data
* `l`: the available actions
* `x`: the datum of each action

The result is a proposition. -/
structure IsMenu (D : Set V) (l : List A) (x : A → V) : Prop where
  /-- at least one action is available

  * `V`, `A`, `D`, `l`, `x`: as in `IsMenu`
  * `self`: the proof that this is a menu -/
  ne_nil : l ≠ []
  /-- no action is listed twice

  * `V`, `A`, `D`, `l`, `x`: as in `IsMenu`
  * `self`: the proof that this is a menu -/
  nodup : l.Nodup
  /-- the data of the available actions are admissible

  * `V`, `A`, `D`, `l`, `x`: as in `IsMenu`
  * `self`: the proof that this is a menu -/
  mem : ∀ a ∈ l, x a ∈ D

/-- The **laws of a rule on admissible data**: at every menu it charges only available actions,
reads the data of the available actions only, and is a probability. These are the laws
`DecisionRule.IsRule`, asked at the menus only (`DecisionRule.IsRule.isRuleOn`).

* `V`, `A`: the data and the actions
* `D`: the admissible data
* `R`: the rule

The result is a proposition. -/
structure DataRule.IsRuleOn (D : Set V) (R : DataRule V A) : Prop where
  /-- only available actions are charged

  * `V`, `A`, `D`, `R`: as in `DataRule.IsRuleOn`
  * `self`: the proof of the laws
  * `l`, `x`: the menu
  * `a`: the action -/
  onList : ∀ l x a, IsMenu D l x → (R l x).Charges a → a ∈ l
  /-- the rule reads the data of the available actions only

  * `V`, `A`, `D`, `R`: as in `DataRule.IsRuleOn`
  * `self`: the proof of the laws
  * `l`: the available actions
  * `x`, `x'`: two assignments of data that agree on `l` -/
  reads : ∀ l x x', IsMenu D l x → (∀ a ∈ l, x a = x' a) → R l x = R l x'
  /-- the rule is a probability

  * `V`, `A`, `D`, `R`: as in `DataRule.IsRuleOn`
  * `self`: the proof of the laws
  * `l`, `x`: the menu -/
  prob : ∀ l x, IsMenu D l x → (R l x).IsProb

/-- **Two rules are the same on admissible data**: at every menu every available action has the
same probability under both. "The rule has the form F" means below that it is the same as the
rule F in this sense; the order of the entries of the weighted lists is left open.

* `V`, `A`: the data and the actions
* `D`: the admissible data
* `R`, `R'`: the two rules

The result is a proposition. -/
def SameOn (D : Set V) (R R' : DataRule V A) : Prop :=
  ∀ l x, IsMenu D l x → ∀ a ∈ l, actProb R l x a = actProb R' l x a

/-! ### The axioms -/

/-- **(D1) An action enters only through its cost**: if every available action has the same
score `s` under two assignments of data, the probabilities are the same. With
`s d = E_d[2^(−ηρ L)]` on the laws `d` of `L` at the successors, this is "dependence on an action
only through its count-level cost"; with `s` the law itself (the denotation of a weighted list),
it is the wider example of ruling 71, "only through the law of L at its successors".

* `V`, `W`, `A`: the data, the scores and the actions
* `D`: the admissible data
* `s`: the score of a datum, for example its cost
* `R`: the rule

The result is that proposition. -/
def AxiomD1 (D : Set V) (s : V → W) (R : DataRule V A) : Prop :=
  ∀ l x x', IsMenu D l x → IsMenu D l x' → (∀ b ∈ l, s (x b) = s (x' b)) →
    ∀ a ∈ l, actProb R l x a = actProb R l x' a

/-- **(D2) Relabelling the actions changes nothing**: if the menu `l'` lists the actions `σ a`,
`a ∈ l`, in any order, and `σ a` has there the datum that `a` has in `l`, then `σ a` has in `l'`
the probability that `a` has in `l`. So neither the name of an action nor its place in the list
matters; the place counts as a label too, since a menu is a set of actions. The map `σ` is
one-to-one on `l`, because `l'` lists no action twice.

* `V`, `A`: the data and the actions
* `D`: the admissible data
* `R`: the rule

The result is that proposition. -/
def AxiomD2 (D : Set V) (R : DataRule V A) : Prop :=
  ∀ (σ : A → A) (l l' : List A) (x x' : A → V), IsMenu D l x → IsMenu D l' x' →
    l'.Perm (l.map σ) → (∀ a ∈ l, x' (σ a) = x a) →
      ∀ a ∈ l, actProb R l' x' (σ a) = actProb R l x a

/-- **(D3) Every available action has a positive probability**: the robot excludes no available
action, however high its cost.

* `V`, `A`: the data and the actions
* `D`: the admissible data
* `R`: the rule

The result is that proposition. -/
def AxiomD3 (D : Set V) (R : DataRule V A) : Prop :=
  ∀ l x, IsMenu D l x → ∀ a ∈ l, 0 < actProb R l x a

/-- **(D4) Luce's choice axiom** (independence of the rest of the menu): the ratio of the
probabilities of two actions is the same in every menu that contains both, with the same data.
The ratio is multiplied out, `p(a) p'(b) = p(b) p'(a)`, so that the axiom also speaks of rules
that give some actions the probability 0; under (D3) it is the equality of the ratios.

* `V`, `A`: the data and the actions
* `D`: the admissible data
* `R`: the rule

The result is that proposition. -/
def AxiomD4 (D : Set V) (R : DataRule V A) : Prop :=
  ∀ l l' x, IsMenu D l x → IsMenu D l' x → ∀ a b, a ∈ l → b ∈ l → a ∈ l' → b ∈ l' →
    actProb R l x a * actProb R l' x b = actProb R l x b * actProb R l' x a

/-- **A common transformation of the data changes nothing**: the frame of (D5) and (D5′). It is
asked where the data are admissible before and after the transformation.

* `V`, `A`: the data and the actions
* `D`: the admissible data
* `T`: the transformation of a datum, applied to every action
* `R`: the rule

The result is that proposition. -/
def InvariantUnder (D : Set V) (T : V → V) (R : DataRule V A) : Prop :=
  ∀ l x, IsMenu D l x → IsMenu D l (fun b => T (x b)) →
    ∀ a ∈ l, actProb R l (fun b => T (x b)) a = actProb R l x a

/-- **(D5) Scale invariance**: a common factor of all costs changes nothing. A shift of `L` by
`δ` at all successors multiplies every cost `E[2^(−ηρ L)]` by `2^(−ηρδ)`, and leaving out or
putting in the discount factor multiplies it by `γ`; so the axiom says that only differences of
`L` matter, and that the discount factor may be left out of the cost.

* `A`: the actions
* `r`: the rule on costs

The result is that proposition. -/
def AxiomD5 (r : DecisionRule ℝ A) : Prop :=
  ∀ k : ℝ, 0 < k → InvariantUnder costs (fun c => k * c) r

/-- **(D5′) Shift invariance**: a common summand of all costs changes nothing, as long as all
costs stay positive. The count of the present state is a term `2^(−η P(s))`, the same for all
actions, plus the discounted cost of the action; so the axiom says that it does not matter
whether that common term is put into the cost.

* `A`: the actions
* `r`: the rule on costs

The result is that proposition. -/
def AxiomD5Shift (r : DecisionRule ℝ A) : Prop :=
  ∀ t : ℝ, InvariantUnder costs (fun c => c + t) r

/-- **(D6) Monotone**: a lower cost never gets a lower probability, and equal costs get equal
probabilities; two actions of one menu are compared.

* `V`, `A`: the data and the actions
* `D`: the admissible data
* `s`: the cost of a datum (for a rule on costs: `id`)
* `R`: the rule

The result is that proposition. -/
def AxiomD6 (D : Set V) (s : V → ℝ) (R : DataRule V A) : Prop :=
  ∀ l x, IsMenu D l x → ∀ a ∈ l, ∀ b ∈ l, s (x a) ≤ s (x b) → actProb R l x b ≤ actProb R l x a

/-- **(D6), strict**: of two actions of one menu, the one with the lower cost has the higher
probability.

* `V`, `A`: the data and the actions
* `D`: the admissible data
* `s`: the cost of a datum (for a rule on costs: `id`)
* `R`: the rule

The result is that proposition. -/
def AxiomD6Strict (D : Set V) (s : V → ℝ) (R : DataRule V A) : Prop :=
  ∀ l x, IsMenu D l x → ∀ a ∈ l, ∀ b ∈ l, s (x a) < s (x b) → actProb R l x b < actProb R l x a

/-- **(D7) Rescaling the action values together with `β` changes nothing**, for a family of rules
with a parameter `β > 0`. The value of an action is `−log₂ c(a)`, up to a constant factor; it is
multiplied by `t` when the cost is raised to the power `t`. So the axiom says that `β` is measured
in the inverse unit of the action values. If every action has a single successor, the action value
is `L` there, and the axiom speaks of rescaling `L` itself.

* `A`: the actions
* `r`: the family of rules on costs, one for each `β`

The result is that proposition. -/
def AxiomD7 (r : ℝ → DecisionRule ℝ A) : Prop :=
  ∀ β t : ℝ, 0 < β → 0 < t → ∀ l c, IsMenu costs l c →
    ∀ a ∈ l, actProb (r (β / t)) l (fun b => c b ^ t) a = actProb (r β) l c a

/-! ### Elementary facts -/

/-- A decision rule obeys the laws of a rule on every set of admissible data.

* `A`: the actions
* `r`: the decision rule
* `h`: `r` obeys the laws of a decision rule
* `D`: the admissible data

The result is `DataRule.IsRuleOn D r`. -/
theorem DecisionRule.IsRule.isRuleOn {r : DecisionRule ℝ A} (h : r.IsRule) (D : Set ℝ) :
    DataRule.IsRuleOn D r where
  onList l x a _ ha := h.onList l x a ha
  reads l x x' _ hx := h.reads l x x' hx
  prob l x hm := h.prob l x hm.ne_nil

/-- The probabilities of the available actions add up to 1.

* `V`, `A`: the data and the actions
* `D`: the admissible data
* `R`: the rule
* `hR`: `R` obeys the laws of a rule on `D`
* `l`, `x`: the menu
* `h`: `l`, `x` is a menu with admissible data

The result is `∑_{a ∈ l} actProb R l x a = 1`. -/
theorem DataRule.IsRuleOn.sum_actProb {D : Set V} {R : DataRule V A} (hR : R.IsRuleOn D)
    {l : List A} {x : A → V} (h : IsMenu D l x) : (l.map (actProb R l x)).sum = 1 :=
  (FinDist.sum_map_toFinsupp (R l x) h.nodup fun a ha => hR.onList l x a h ha).trans
    (hR.prob l x h).2

/-- The probability of an action is not negative.

* `V`, `A`: the data and the actions
* `D`: the admissible data
* `R`: the rule
* `hR`: `R` obeys the laws of a rule on `D`
* `l`, `x`: the menu
* `h`: `l`, `x` is a menu with admissible data
* `a`: the action

The result is `0 ≤ actProb R l x a`. -/
theorem DataRule.IsRuleOn.actProb_nonneg {D : Set V} {R : DataRule V A} (hR : R.IsRuleOn D)
    {l : List A} {x : A → V} (h : IsMenu D l x) (a : A) : 0 ≤ actProb R l x a :=
  (FinDist.IsProb.toFinsupp (hR.prob l x h)).1 a

/-- Two assignments of data that agree on the available actions give the same probabilities.

* `V`, `A`: the data and the actions
* `D`: the admissible data
* `R`: the rule
* `hR`: `R` obeys the laws of a rule on `D`
* `l`: the available actions
* `x`, `x'`: the two assignments of data
* `h`: `l`, `x` is a menu with admissible data
* `hx`: `x` and `x'` agree on `l`
* `a`: the action

The result is `actProb R l x a = actProb R l x' a`. -/
theorem DataRule.IsRuleOn.actProb_congr {D : Set V} {R : DataRule V A} (hR : R.IsRuleOn D)
    {l : List A} {x x' : A → V} (h : IsMenu D l x) (hx : ∀ a ∈ l, x a = x' a) (a : A) :
    actProb R l x a = actProb R l x' a := by
  rw [actProb, actProb, hR.reads l x x' h hx]

/-- "The same on admissible data" is symmetric.

* `V`, `A`: the data and the actions
* `D`: the admissible data
* `R`, `R'`: the two rules
* `h`: `R` is the same as `R'` on `D`

The result is `SameOn D R' R`. -/
theorem SameOn.symm {D : Set V} {R R' : DataRule V A} (h : SameOn D R R') : SameOn D R' R :=
  fun l x hm a ha => (h l x hm a ha).symm

/-- "The same on admissible data" is transitive.

* `V`, `A`: the data and the actions
* `D`: the admissible data
* `R`, `R'`, `R''`: the three rules
* `h`: `R` is the same as `R'` on `D`
* `h'`: `R'` is the same as `R''` on `D`

The result is `SameOn D R R''`. -/
theorem SameOn.trans {D : Set V} {R R' R'' : DataRule V A} (h : SameOn D R R')
    (h' : SameOn D R' R'') : SameOn D R R'' :=
  fun l x hm a ha => (h l x hm a ha).trans (h' l x hm a ha)

/-- **(D1) says that the rule is a rule on scores**: a rule meets (D1) with the score `s` exactly
if it is, at every menu, a rule that is given the scores of the available actions alone. For
`W = ℝ` and `s` the cost: the rule comes from a `DecisionRule ℝ A`. So (D1) is built into the type
of the rules on costs.

* `V`, `W`, `A`: the data, the scores and the actions
* `D`: the admissible data
* `s`: the score of a datum
* `R`: the rule

The result is the equivalence of (D1) with the existence of such a rule `r` on scores: `r` reads
the scores of the available actions only and gives the probabilities of `R` at every menu. -/
theorem axiomD1_iff_factor (D : Set V) (s : V → W) (R : DataRule V A) :
    AxiomD1 D s R ↔ ∃ r : DataRule W A,
      (∀ l y y', (∀ a ∈ l, y a = y' a) → r l y = r l y') ∧
        ∀ l x, IsMenu D l x → ∀ a ∈ l, actProb R l x a = actProb r l (fun b => s (x b)) a := by
  classical
  constructor
  · intro h
    rcases isEmpty_or_nonempty V with hV | hV
    · exact ⟨fun _ _ => ⟨[]⟩, fun _ _ _ _ => rfl, fun l x _ a _ => (hV.false (x a)).elim⟩
    · refine ⟨fun l y => R l fun a => if a ∈ l then Function.invFunOn s D (y a) else
        Classical.arbitrary V, fun l y y' hy => ?_, fun l x hm a ha => ?_⟩
      · refine congrArg (R l) (funext fun a => ?_)
        by_cases ha : a ∈ l
        · simp only [ite_eq_left ha, hy a ha]
        · simp only [ite_eq_right ha]
      · have hex : ∀ b ∈ l, ∃ d ∈ D, s d = s (x b) := fun b hb => ⟨x b, hm.mem b hb, rfl⟩
        refine h l x _ hm ⟨hm.ne_nil, hm.nodup, fun b hb => ?_⟩ (fun b hb => ?_) a ha
        · rw [ite_eq_left hb]
          exact Function.invFunOn_mem (hex b hb)
        · rw [ite_eq_left hb]
          exact (Function.invFunOn_eq (hex b hb)).symm
  · rintro ⟨r, hreads, hr⟩ l x x' hm hm' hs a ha
    rw [hr l x hm a ha, hr l x' hm' a ha, actProb, actProb, hreads l _ _ hs]

end SafeAgents

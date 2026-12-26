import Trial.Power.CompoundH1Not

/-!
# Trial: All actions of one decision must be evaluated on the same hierarchy of models

The public note "A candidate power metric for a hierarchy of models" asks in (H4): "at one
decision, every action is evaluated on the same hierarchy". This is a condition on the use of the
metric, not on the count, so it is a predicate on the assignment `on` of hierarchies to actions.

* `SameHierarchy`: (H4) for a menu.
* `evalOn`: the value of an action with the consequence `law a`, a law on the situations, on the
  hierarchy `on a`.
* `evalOn_congr`: under (H4) two actions with the same consequence have the same value, for every
  count.
* `evalOn_differ`: without (H4) this fails for the count of the candidate metric: two actions with
  the same consequence get the values 2 and 3, because the second is evaluated on a hierarchy with
  a consistent refinement more. The difference is one of resolution, not of power.
* The metric of `Trial/Power/CompoundMetric.lean` meets (H4) by construction: `metricQ` and
  `metricPi` take one hierarchy for all actions.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

variable {K D H A Ar ι : Type} {St : ι → Type} [Field K]

/-- **(H4) Same hierarchy for all actions**, for one decision.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `B`: the type of the robot's actions at the decision (implicit)
* `menu`: the actions that are compared
* `on`: the hierarchy on which each action is evaluated

The result is a proposition. -/
def SameHierarchy {B : Type} (menu : Finset B) (on : B → Hierarchy K D H A Ar ι St) : Prop :=
  ∀ a ∈ menu, ∀ b ∈ menu, on a = on b

/-- the value for a human of an action that leads to the situations with the law `law a`, when it is
evaluated on the hierarchy `on a`.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `B`: the type of the robot's actions at the decision (implicit)
* `F`: the count on hierarchies
* `Vbar`: the continuation counts
* `h`: the human
* `on`: the hierarchy on which each action is evaluated
* `law`: the law of the next situation under each action
* `a`: the action

The result is a scalar. -/
noncomputable def evalOn {B : Type} (F : HierCount K D H A Ar) (Vbar : H → Sit ι St → K) (h : H)
    (on : B → Hierarchy K D H A Ar ι St) (law : B → Meas K (Sit ι St)) (a : B) : K :=
  Meas.expect (law a) (F ι St (on a) Vbar h)

/-- **Under (H4) two actions with the same consequence have the same value**, for every count.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `B`: the type of the robot's actions at the decision (implicit)
* `F`, `Vbar`, `h`, `on`, `law`: as in `evalOn` (`on`, `law` implicit)
* `menu`: the actions that are compared (implicit)
* `h4`: (H4) holds for the menu
* `a`, `b`: two actions (implicit)
* `ha`, `hb`: `a` and `b` are on the menu
* `hl`: `a` and `b` have the same consequence

The result is `evalOn F Vbar h on law a = evalOn F Vbar h on law b`. -/
theorem evalOn_congr {B : Type} (F : HierCount K D H A Ar) (Vbar : H → Sit ι St → K) (h : H)
    {menu : Finset B} {on : B → Hierarchy K D H A Ar ι St} (h4 : SameHierarchy menu on)
    {law : B → Meas K (Sit ι St)} {a b : B} (ha : a ∈ menu) (hb : b ∈ menu)
    (hl : law a = law b) : evalOn F Vbar h on law a = evalOn F Vbar h on law b := by
  unfold evalOn
  rw [hl, h4 a ha b hb]

/-- **Without (H4) the comparison is one of resolutions**: two actions with the same consequence,
the situation `x` of the example of `Trial/Power/CompoundH1Not.lean`, the first evaluated on the
hierarchy without and the second on the one with the fine model, have the values 2 and 3.

* `K`, `D`: the scalars and the durations (implicit)
* `[Field K]`: the scalars form a field
* `term`: the term (implicit)
* `ht`: `term` is 1 at 1 and 1
* `p₀`: the yardstick (implicit)
* `hp`: `p₀` is not 0
* `disc`: the discount (implicit)
* `d₀`: a duration (implicit)
* `hd`: the discount of `d₀` is 1

The result is the pair of the two values. -/
theorem evalOn_differ {term : K → K → K} (ht : term 1 1 = 1) {p₀ : K} (hp : p₀ ≠ 0)
    {disc : D → K} {d₀ : D} (hd : disc d₀ = 1) :
    evalOn (compoundCount term p₀ disc) (fun _ _ => 1) () (h1Tree p₀ d₀)
        (fun _ => Meas.pure [⟨false, 0⟩]) false = 2 ∧
      evalOn (compoundCount term p₀ disc) (fun _ _ => 1) () (h1Tree p₀ d₀)
        (fun _ => Meas.pure [⟨false, 0⟩]) true = 3 := by
  constructor
  · refine (Meas.expect_pure _ _).trans ((h1Tree_count_coarse p₀ d₀ disc term hp hd ht _).trans ?_)
    norm_num
  · refine (Meas.expect_pure _ _).trans ((h1Tree_count_fine p₀ d₀ disc term hp hd ht _).trans ?_)
    norm_num

end SafeAgents

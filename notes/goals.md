# Goals: goal sets with volume, the landing bound, goals about goals (plan task 3.5)

Specification of 17 December 2026, written before the Lean (plan rules 35 and 37). Plan task 3.5
asks for the library version of what task 2.1 (a) tried beyond the labels and meaning maps, as
the batch of 9 and 10 December 2026 replaced it: goal families and goal sets with volumes in
place of the goal weights, without a goal-averaging measure (rulings 3 and 21); the landing bound
with Assumption A; an example of a goal about goals; the predicates for the special goal types of
plan Section 5.5. Sources: plan Sections 4.5 and 5.5 and decision 6; rulings 3, 8, 12, 15, 19,
21, 25 and 40 (`DECISIONS.md`; rulings 1 to 11 in `notes/what-belongs-where.md`, Section 1);
`notes/model-design.md`, Section 5; `notes/power-axiomatics.md`, Section 6.1; questions B5, B10
and E12 of `notes/questions.md`; register GO-4 of `notes/discrepancies.md`. Names are written
without `SafeAgents.`.

**Status marks.** [library] declared in `SafeAgents/` before this task; [new] declared by this
task; [proved] a theorem of this task, proved in Lean; [by hand] an argument in this note only.

## 1. What task 2.1 (a) tried, and what replaced it

What part (a) had, and what stands in its place now:

- `PowerData.goals` and `spec` (`GoalSpec`: a meaning and a goal weight per label): `GoalSet`,
  with meaning, aims and volume [library, `Models/GoalSets`].
- The goal weight `GoalSpec.weight`: the volume `GoalSet.volume`, a measure and not a
  probability (ruling 3) [library].
- `PowerData.avg`, the goal-averaging measure: nothing (rulings 3 and 4).
- `PowerData.stateWeight`, the weight w of each human on the states: Ψ of the world model and p₀
  of the goal set, w = Ψ/p₀ (ruling 25) [library, `Models/World`, `Models/GoalSets`].
- `PowerData.pol` and `GoalPolicy.aimVia`: `HumanModel.cond`, a believed joint policy for each
  aim (rulings 4 and 19) [library, `Models/Humans`].
- `PowerData.Flat`: `GoalSet.Unweighted` and `HumanModel.Unweighted` [library].
- `EventGameForm.LandingBound`, a weight on the states: `WorldModel.LandingBound`, with Ψ, p₀
  and the cells (Section 3) [new, `Models/GoalTypes`].
- `FinDist.uniformOn` and `PowerData.AvgReadsInfo`: nothing, since nothing averages over goals.

`EventGameForm.LandingBound`, `landingBound_one` and the toy record stay in
`Trial/Power/Data.lean`, where `Trial/Levels/Entity.lean` uses its helpers
(`notes/phase-a-move.md`, Section 1, item 6); the new library form has another name, so that
both can be imported together. `GoalSpec` and `GoalPolicy` stay declared and unused (ruling 40).
`AimPolicy`, a behaviour for each next target set, is read by `EventGameForm.capability`, the
capability of a goal under such a map (`SafeAgents/Power/Metrics.lean`). No metric uses it; since
wave 12 two theorems of the trial are built on it (`Trial/Models/ReorderGoals.lean`).

## 2. Goal families and goal sets with volume (rulings 3, 8, 21)

In the library since Phase A, step 1 (`notes/model-design.md`, Sections 5.1 to 5.6): this task
adds nothing to them. In words: a goal family holds, for one human, which labels are goals
(`carrier`), what each means (`meaning`, of the kind `M`) and its aims in order (`aims`); it is
common to all kinds of goals and all strand libraries (rulings 8 and 21). A goal set adds a volume
for each goal (ruling 3); only the lumpy kinds, state-set and trajectory goals, have one (ruling
21). There is no goal-averaging measure: the believed behaviour is given directly, per aim
(rulings 4 and 19), and a metric integrates over the goals with their volumes, the contribution of
a goal being μ(g)^(1−ζ)·C(g)^ζ (plan Section 5.5). In Lean this is `GoalSet.IsPowerCountReal`
(trial, 25 December 2026): the sum of these contributions over the goals. The sum itself,
`GoalFamily.HasIntegral` (library), does not weight by the volumes.

```lean
structure GoalFamily (Γ A M : Type) where
  carrier : Γ → Prop
  meaning : Γ → M
  aims : Γ → List A
structure GoalSet (Γ A X K : Type) extends GoalFamily Γ A (Meaning X) where
  volume : Γ → K
structure GoalSet.WF [Zero K] [LT K] (𝒢 : GoalSet Γ A X K) : Prop     -- positive volumes, aims
def GoalSet.listed (goals : List Γ) (target : Γ → X → Bool) (volume : Γ → K) : GoalSet Γ Γ X K
def GoalSet.trajectory [DivisionRing K] [LT K] (W : WorldModel S X K D) (cell : C → X → Bool)
    (p₀ : K) : GoalSet (List C) C X K                     -- volume ∏ Ψ(cell cᵢ)/p₀
def GoalSet.Unweighted [One K] (𝒢 : GoalSet Γ A X K) : Prop
def GoalFamily.HasIntegral [AddCommMonoid V] (𝒢 : GoalFamily Γ A M) (f : Γ → V) (v : V) : Prop
structure GoalSet.IsMerge [AddCommMonoid K] (m : Γ → Γ') (𝒢 : GoalSet Γ A X K)
    (𝒢' : GoalSet Γ' C Y K) : Prop                       -- volumes add up (ruling 15)
def GoalSet.CapBelowVolume [LE K] (𝒢 : GoalSet Γ A X K) (cap : Γ → X → K) (D : X → Prop) : Prop
```

Goals of the utility kind are a `GoalFamily` whose kind of meaning is designed in task 2.4
(`UtilFamily` in `SafeAgents/CIRL/Utility.lean`, not fixed); they carry no volume, and the prior
over them belongs to `CIRL` (ruling 21).

## 3. The landing bound (Assumption A) and capability at most volume

**Assumption A** of the trajectory-power note: the probability that a landing lies in a target
set A is at most the weight w(A) = Ψ(A)/p₀ of the set (plan Section 5.5). The framework states it
as a named predicate, a law in the sense of L7, which the results that rest on it take as a
hypothesis (plan Section 5.5); after question B10 it is a named property of a goal set over a
world model: the target sets are the cells of a trajectory goal set, Ψ is the world model's and
p₀ the goal set's. As at task 2.1 (a) it is asked at the waypoint moves, for every action of the
menu (the default of question E12): a law of the game form and Ψ alone, which implies the note's
form, a bound on the law of the next waypoint under a policy [by hand: a mixture of laws that are
bounded by w(A), with total weight at most 1, is bounded by w(A)].

```lean
def WorldModel.LandingBound [DivisionRing K] [LE K] (W : WorldModel S X K D)
    (cell : C → X → Bool) (p₀ : K) : Prop :=
  ∀ x p, (W.pre x).Charges p → W.wp p.1 p.2 = true → ∀ a ∈ W.menuAt p.1 p.2, ∀ c,
    ((W.land p.1 p.2 a).filter (cell c)).mass ≤ (W.importance.filter (cell c)).mass / p₀
```

[new] The cells are a parameter, so the predicate fixes no resolution: with one-point cells it
is the pointwise form of the trial, `EventGameForm.LandingBound` for w(x) = Ψ({x})/p₀ [by hand:
the mass of a filter is the sum of the weights of its points]; with every set as a cell it bounds
the landings in every target set.

**Capability at most volume** (plan Section 5.5; `notes/model-design.md`, Section 5.6, there
"checked, not proved"). Let the world model meet its laws and let `p₀ ≥ 0`. Let the landing bound
hold for the cells of a trajectory goal set, let every move have a weight in [0, 1] (`UnitWeight`),
let each leg's policy be a policy at the draws, and let the boundary values be at most the volume of
the cells not yet passed (0 will do). Then the capability of every sequence of cells, leg by leg
under Assumption T ("one target at a time", ruling 19; the form of `seqCap` and of
`HumanModel.cap`), is at most its volume, from every state.

*Proof* [by hand]. On the pairs (x, j) of a state and the number of cells passed, let
B_j = ∏_{i ≥ j} v_i with v_i = Ψ(cell cᵢ)/p₀ ≥ 0 (B_j = 1 once all cells are passed). By induction
on the rank, V(x, j) ≤ B_j for the solution V of the sequence system. With all cells passed V = 1.
At a terminal state V is the boundary value. Otherwise V(x, j) is the expectation over the draw
(e, y), the action a and the landing x′: a move that is no waypoint leads to (x′, j) with
V ≤ B_j; a waypoint move counts only if x′ lies in the cell c_j and then leads to (x′, j + 1) with
V ≤ B_{j+1}, and the landing bound gives the mass v_j at most to the cell. So each draw contributes
at most B_j times its weight, and the weights of the draws, actions and landings sum to at most 1.

The argument does not use the finest resolution: the bound holds for every resolution whose
cells satisfy the landing bound. It needs no nonnegativity of the boundary values.

```lean
theorem EventGameForm.seqCap_le_prod [Semiring K] [PartialOrder K] [IsOrderedRing K]
    [WaitWF D] (G : EventGameForm S X K D) (hG : G.WF) {w : Move S X → K}
    (hw : G.UnitWeight w) (legs : List (Leg S X K)) (hlegs : ∀ l ∈ legs, l.1.IsPolicyAtDraws G)
    (v : List K) (hlen : v.length = legs.length) (hv : ∀ b ∈ v, 0 ≤ b)
    (hland : ∀ (i : ℕ) (st : Leg S X K) (b : K), legs[i]? = some st → v[i]? = some b →
      ∀ x p, (G.pre x).Charges p →
      G.wp p.1 p.2 = true → ∀ a ∈ G.menuAt p.1 p.2, ((G.land p.1 p.2 a).filter st.2).mass ≤ b)
    (cont : X → ℕ → K) (hcont : ∀ x j, cont x j ≤ (v.drop j).prod) (x : X) :
    G.seqCap w legs cont x ≤ v.prod
theorem WorldModel.seqCap_le_volume [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [WaitWF D] (W : WorldModel S X K D) (hW : W.WF) (cell : C → X → Bool) {p₀ : K}
    (hp : 0 ≤ p₀) (hA : W.LandingBound cell p₀) {w : Move S X → K}
    (hw : W.toEventGameForm.UnitWeight w) (σ : C → StatePolicy S X K) (l : List C)
    (hσ : ∀ c ∈ l, (σ c).IsPolicyAtDraws W.toEventGameForm) (cont : X → ℕ → K)
    (hcont : ∀ x j, cont x j ≤ (GoalSet.trajectory W cell p₀).volume (l.drop j)) (x : X) :
    W.toEventGameForm.seqCap w ((l.map σ).zip (l.map cell)) cont x
      ≤ (GoalSet.trajectory W cell p₀).volume l
theorem HumanModel.capBelowVolume_of_landingBound [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [WaitWF D] (W : WorldModel S X K D) (hW : W.WF)
    (cell : C → X → Bool) {p₀ : K} (hp : 0 ≤ p₀) (hA : W.LandingBound cell p₀)
    {w : Move S X → K} (hw : W.toEventGameForm.UnitWeight w)
    {H : HumanModel S (GoalSet (List C) C X K) C X K}
    (hH : H.WF W.toEventGameForm GoalSet.toGoalFamily) (htraj : H.TrajectoryGoals W cell p₀)
    {π : Profile S K} (hπ : π.IsPolicy) {x₀ : X} {h : S.M} (hh : h ∈ H.relevant x₀)
    {cont : X → ℕ → K} (hcont : ∀ x j, cont x j ≤ 0) :
    (H.goals h).CapBelowVolume (H.cap W.toEventGameForm w π h cont) fun _ => True
```

[proved] The last reads: let the world model and the record meet their laws, let `p₀ ≥ 0`, let the
landing bound hold, and let every move have a weight in [0, 1]. Let the relevant humans have the
trajectory goal set of `W`, `cell` and `p₀` (`HumanModel.TrajectoryGoals`), let the own movers
follow a policy, and let the boundary values be at most 0. Then every goal of a relevant human has a
capability (`HumanModel.cap`) at most its volume, at every state. These theorems read `seqCap` and
`HumanModel.cap` of the library `Power`, which `Models/` may not import
(`scripts/check_sources.py`, check 4), and no file of `Power/` belonged to this task: they were
proved in the trial, importing library modules only, and then moved verbatim to
`SafeAgents/Power/Axioms/GoalLanding.lean` (Section 6, point 2).

## 4. Actual goals, and a goal about goals

A model may hold the actual goal g_h(x) ∈ 𝒢_h of a human as a component of the state (decision
6; plan Section 4.5); models without it, such as the paper's, describe behaviour by the record.
The goal labels are fixed before the states (decision 10), so a state component that holds a
label is not circular. Here the actual goal is read by a map `actual : X → Γ`, from each state to
the label it holds, given as an argument by the model that has such a component; no type of the
library gets a field for it (Section 6, point 1). This decides nothing on how an actual goal that
is a trajectory goal is stored (question B5; GO-4): the label type is the model's.

**A goal about goals** needs nothing new (plan Section 5.5): its meaning reads the component.
Example (plan Sections 4.5 and 5.5): "reach a state in which h′ has adopted g′" is the reach goal
`Meaning.reach fun x => decide (actual x = g')`. As a reach goal it stands in a listed goal set
(`GoalSet.listed`), whose volumes are given. In a trajectory goal set whose cells read the
component, the goal is the sequence `[g']` of one cell: the next waypoint lies in the cell of g′.
Its volume comes from Ψ like any other (plan Section 5.5: "Ψ must also give weights to goals about
goals"). The example, without discounting (every move has the weight 1), is in the trial
(`Trial/Models/GoalExamples.lean`, namespace `GoalExample`): a human h who may persuade h′, the
state holding h′'s goal. The goal of h about h′'s goal has the capability 1/2 under "speak"
(`gac_adopted`). In the trajectory goal set whose cells read h′'s goal (Ψ the counting measure,
p₀ = 2) the goal `[leave]` has the volume 1/2 (`volume_leave`), the landing bound holds
(`world_landingBound`), and the capability is at most the volume by `WorldModel.seqCap_le_volume`
(`seqCap_leave_le`); it equals it (`seqCap_leave`).

## 5. The special goal types of plan Section 5.5

"With x ∈ g meaning that x is a target state of a reach goal g or a waypoint of a trajectory goal
g, one may study goals g with g_h(x) = g for all (or for some) x ∈ g, and goals with x ∈ g_h(x)
for all (or for some) x ∈ g." For a waypoint-sequence goal with cells, "a waypoint of g" reads "a
state of one of its cells"; with one-point cells these are its waypoints.

```lean
def Meaning.Mem (m : Meaning X) (x : X) : Prop :=
  match m with
  | .reach t => t x = true
  | .waypoints cells => ∃ c ∈ cells, c x = true
def GoalFamily.HeldOnAll (𝒢 : GoalFamily Γ A (Meaning X)) (actual : X → Γ) (g : Γ) : Prop :=
  ∀ x, (𝒢.meaning g).Mem x → actual x = g
def GoalFamily.HeldOnSome (𝒢 : GoalFamily Γ A (Meaning X)) (actual : X → Γ) (g : Γ) : Prop :=
  ∃ x, (𝒢.meaning g).Mem x ∧ actual x = g
def GoalFamily.ContentOnAll (𝒢 : GoalFamily Γ A (Meaning X)) (actual : X → Γ) (g : Γ) : Prop :=
  ∀ x, (𝒢.meaning g).Mem x → (𝒢.meaning (actual x)).Mem x
def GoalFamily.ContentOnSome (𝒢 : GoalFamily Γ A (Meaning X)) (actual : X → Γ) (g : Γ) : Prop :=
  ∃ x, (𝒢.meaning g).Mem x ∧ (𝒢.meaning (actual x)).Mem x
```

[new] "Content" after the goal "be content", {x : x ∈ g_h(x)}, of plan Section 5.5: a goal is
content on all its states when they all lie in that set. A goal held on all (some) of its states is
content on all (some) of them (`HeldOnAll.contentOnAll`, `HeldOnSome.contentOnSome`). The "liar" of
plan Section 5.5: a label ℓ whose meaning is {x : x ∉ g_h(x)} is the actual goal at no state
(`GoalFamily.liar_not_held`, [proved]), which is why no meaning fits it once some state holds it; in
Lean the meaning map is data, so the liar can only be stated as a property of a given map.

## 6. Points for the user

1. **Where an actual goal is stored** (decision 6, GO-4). Options: (a) a map `X → Γ`, given as an
   argument by each model that holds the component; (b) a field of the world model or of the record
   (a type of labels as a parameter of `WorldModel`); (c) a state type that is a product with a goal
   component. Default (a), implemented: it adds no field and no parameter to a type, and (b) or (c)
   can supply the map later. (b) and (c) would be hard to reverse. Kept (17 December 2026): (a) is
   the general form, which (b) and (c) specialise, so it needs no ruling (`DECISIONS.md`, wave 9).
2. **The home of the theorems of Section 3.** The layering of plan Section 7.3 puts them in
   `Power/` (they read `seqCap`), outside this task's files; they are proved in the trial and
   proposed for a new file `SafeAgents/Power/Axioms/GoalLanding.lean`. Easy to change. Done
   (17 December 2026): moved there verbatim.

No other choice of the sources is left open by this task: the form of the landing bound follows
question E12 and B10, its cells are a parameter, and the predicates of Section 5 are the plan's.

## 7. Result (17 December 2026)

- `SafeAgents/Models/GoalTypes.lean` [new]: `Meaning.Mem`, `GoalFamily.HeldOnAll`,
  `HeldOnSome`, `ContentOnAll`, `ContentOnSome`, `WorldModel.LandingBound`; [proved]
  `GoalFamily.HeldOnAll.contentOnAll`, `GoalFamily.HeldOnSome.contentOnSome`,
  `GoalFamily.liar_not_held`. Imported by `SafeAgents/Models.lean`.
- `SafeAgents/Power/Axioms/GoalLanding.lean` [proved; first in the trial, moved verbatim]:
  `EventGameForm.seqCap_le_prod`, `WorldModel.seqCap_le_volume`,
  `HumanModel.capBelowVolume_of_landingBound`, with private helpers `goal…`. What
  `notes/model-design.md`, Section 5.6, checked on finite models at the finest resolution is now a
  theorem for every resolution, under the landing bound of Section 3. The hypothesis of
  Section 5.6 is weaker, a bound on the law of the next waypoint under every policy; that this is
  enough is not proved in Lean.
- `Trial/Models/GoalExamples.lean` [proved]: the example of Section 4 and the special goal types
  of Section 5 on it (`heldOnAll_stay`, `heldOnAll_leave`, `not_heldOnAll_stay'`,
  `heldOnSome_stay'`, `not_contentOnAll_stay'`, `contentOnSome_stay'`).
- Every theorem uses the standard axioms only (`propext`, `Classical.choice`, `Quot.sound`, or
  fewer). The trial file leaves no statement unproved and imports none that does.

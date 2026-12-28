import Trial.Rules.WideOwnPick
import Trial.Rules.WideAlong

/-!
# The rule that assists within limits, with the present levels as references, on a continuum

In the rule of `Trial/Rules/WideProposal.lean` the robot assists softly within four limits. There
the reference `r` of long-term power and the cap `m` on the lack of control are given numbers. In
the formula of `notes/proposed-rule.md` they are the present levels: `r = L(s)`, the long-term power
now, and `m = M(s)`, what the overseer cannot prevent now. Both depend on what the robot does at the
state itself. So its probabilities solve an equation, which can have several solutions. A sentence
picks one: the greatest `L(s)`, and among these the least `M(s)`.

* `levelNow`, `lostNow`: the present levels `L(x)` and `M(x)` of a behaviour.
* `ownHolding`: the data with the references `r x (L x)` and `c x (M x)`. For the formula of the
  note `r` and `c` give back the level; they may also ask for a part of it, or cut it off.
* `ObeysAt`, `ObeysOwn`: the behaviour obeys the rule at a state, and at all states where the model
  goes on.
* `PickedOwn`: moreover, at each state no other choice that obeys the rule there, with the same
  later choices, has a greater `L(x)`, or the same `L(x)` and a smaller `M(x)`.
* **`obeysOwn_iff`**, **`pickedOwn_iff`**: these are the notions of `Trial/Rules/WideOwn.lean`, if
  the general rule reads the present levels by `ownRefs`.

That exactly one behaviour is picked, and what it can lose over a whole play, is in
`Trial/Rules/WideOwnPlay.lean`.
-/

namespace SafeAgents

open MeasureTheory WideGrid Constrained Set Filter
open Responsibility (lmin lmax)

namespace WideProposal

variable {H A Ar J S Y Θ Γ B C K : Type} [MeasurableSpace Y]

/-- The same data with other references.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `D`: the data of the rule
* `r`, `c`: the reference of long-term power and the cap on the lack of control, at each state

The result is the changed data. -/
def holding (D : WideProposal H A Ar J S Y Θ Γ B C K) (r c : S → ℝ) :
    WideProposal H A Ar J S Y Θ Γ B C K :=
  { D with refAt := r, capAt := c }

variable [Fintype Ar] [Fintype Θ] [Fintype Γ] [Fintype B] [Fintype C] [Fintype K] [Fintype A]
  [Fintype H]

section Definitions

variable (D : WideProposal H A Ar J S Y Θ Γ B C K) (l : Limits Ar) (r c : S → ℝ → ℝ)
  (m : MetricPar) (Vbar : H → S → ℝ) (VLbar : S → ℝ)

/-- **The present long-term power** `L(x)` of a behaviour, in bits.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype A]`: finitely many actions of the players
* `[Fintype H]`: finitely many players
* `D`: the data of the rule
* `m`: the parameters of the metric
* `Vbar`: the counts of the players where the model ends
* `VLbar`: the numbers of long-term power where the model ends
* `φ`: the robot's behaviour
* `x`: the state

The result is a number of bits. -/
noncomputable def levelNow (φ : S → Ar → ℝ) (x : S) : ℝ := (D.model.under φ).wideL m Vbar VLbar x

/-- **What the overseer cannot prevent now**, `M(x)`, for a behaviour.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype A]`: finitely many actions of the players
* `[Fintype H]`: finitely many players
* `D`: the data of the rule
* `l`: the parameters of the rule
* `m`: the parameters of the metric
* `Vbar`: the counts of the players where the model ends
* `VLbar`: the numbers of long-term power where the model ends
* `φ`: the robot's behaviour
* `x`: the state

The result is a number. -/
noncomputable def lostNow (φ : S → Ar → ℝ) (x : S) : ℝ :=
  lostFor l.power l.floor fun k =>
    (D.rule l).more m id (D.model.numbers m Vbar VLbar φ) φ (.canPrevent k, x)

/-- The data with the references that belong to a behaviour.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`, `[Fintype Ar]`,
  `[Fintype A]`, `[Fintype H]`, `D`, `l`, `m`, `Vbar`, `VLbar`, `φ`: as in `lostNow`
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `r`, `c`: the reference of long-term power and the cap on the lack of control, from the state and
  the present level

The result is the changed data. -/
noncomputable def ownHolding (φ : S → Ar → ℝ) : WideProposal H A Ar J S Y Θ Γ B C K :=
  D.holding (fun x => r x (D.levelNow m Vbar VLbar φ x))
    fun x => c x (D.lostNow l m Vbar VLbar φ x)

/-- **The behaviour obeys the rule at a state**, with references that are read off its own present
levels.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype A]`: finitely many actions of the players
* `[Fintype H]`: finitely many players
* `D`: the data of the rule
* `l`: the parameters of the rule
* `r`, `c`: the reference of long-term power and the cap on the lack of control, from the state and
  the present level
* `m`: the parameters of the metric
* `Vbar`: the counts of the players where the model ends
* `VLbar`: the numbers of long-term power where the model ends
* `φ`: the robot's behaviour
* `x`: the state

The result is a condition. -/
def ObeysAt (φ : S → Ar → ℝ) (x : S) : Prop :=
  φ x = expLaw Finset.univ ((D.ownHolding l r c m Vbar VLbar φ).score l id
    ((D.rule l).more m id (D.model.numbers m Vbar VLbar φ) φ) x
      ((D.model.under φ).wideQ m Vbar VLbar x))

/-- **The behaviour obeys the rule with its own present levels as references**, at each state where
the model goes on.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype A]`: finitely many actions of the players
* `[Fintype H]`: finitely many players
* `D`: the data of the rule
* `l`: the parameters of the rule
* `r`, `c`: the reference of long-term power and the cap on the lack of control, from the state and
  the present level
* `m`: the parameters of the metric
* `Vbar`: the counts of the players where the model ends
* `VLbar`: the numbers of long-term power where the model ends
* `φ`: the robot's behaviour

The result is a condition on the behaviour. -/
def ObeysOwn (φ : S → Ar → ℝ) : Prop :=
  WideOpen.IsBehaviour φ ∧ ∀ x ∉ D.model.terminal, D.ObeysAt l r c m Vbar VLbar φ x

/-- **The behaviour is picked**: it obeys the rule, and at each state no other choice that obeys the
rule there, with the same later choices, has a greater `L(x)`, or the same `L(x)` and a smaller
`M(x)`.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype A]`: finitely many actions of the players
* `[Fintype H]`: finitely many players
* `D`: the data of the rule
* `l`: the parameters of the rule
* `r`, `c`: the reference of long-term power and the cap on the lack of control, from the state and
  the present level
* `m`: the parameters of the metric
* `Vbar`: the counts of the players where the model ends
* `VLbar`: the numbers of long-term power where the model ends
* `φ`: the robot's behaviour

The result is a condition on the behaviour. -/
def PickedOwn (φ : S → Ar → ℝ) : Prop :=
  D.ObeysOwn l r c m Vbar VLbar φ ∧ ∀ x ∉ D.model.terminal, ∀ φ' : S → Ar → ℝ,
    WideOpen.IsBehaviour φ' → (∀ y, y ≠ x → φ' y = φ y) → D.ObeysAt l r c m Vbar VLbar φ' x →
      D.levelNow m Vbar VLbar φ' x < D.levelNow m Vbar VLbar φ x ∨
        D.levelNow m Vbar VLbar φ' x = D.levelNow m Vbar VLbar φ x ∧
          D.lostNow l m Vbar VLbar φ x ≤ D.lostNow l m Vbar VLbar φ' x

/-- How the general rule reads the present levels here, and the two numbers that pick.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `[Fintype Ar]`: finitely many actions of the robot
* `D`: the data of the rule
* `l`: the parameters of the rule
* `r`, `c`: the reference of long-term power and the cap on the lack of control, from the state and
  the present level

The result is a way to read the present levels. -/
noncomputable def ownRefs : WideOwn H S (Column Θ Γ C) (Held Θ Γ) where
  own x v
    | .belief θ => (D.rule l).held (.belief θ) x
    | .goal γ => (D.rule l).held (.goal γ) x
    | .enough => (D.rule l).held .enough x
    | .ref => r x (v (.inl none))
    | .cap => c x (lostFor l.power l.floor fun k => v (.inr (.canPrevent k)))
  crit := [fun v => v (.inl none),
    fun v => -lostFor l.power l.floor fun k => v (.inr (.canPrevent k))]

end Definitions

variable {D : WideProposal H A Ar J S Y Θ Γ B C K} {l : Limits Ar} {r c : S → ℝ → ℝ}
  {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ} {φ φ' : S → Ar → ℝ}

omit [Fintype A] [Fintype H] in
/-- The two numbers that pick determine what the rule reads.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`, `[Fintype Ar]`,
  `D`, `l`, `r`, `c`: as in `ObeysAt`
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do

The result says that they separate. -/
theorem ownRefs_separates : (D.ownRefs l r c (H := H)).Separates := by
  intro x w w' h
  have h1 : w (.inl none) = w' (.inl none) := h _ List.mem_cons_self
  have h2 : (lostFor l.power l.floor fun k => w (.inr (.canPrevent k))) =
      lostFor l.power l.floor fun k => w' (.inr (.canPrevent k)) :=
    neg_injective (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
  funext d
  cases d with
  | ref => exact congrArg (r x) h1
  | cap => exact congrArg (c x) h2
  | _ => rfl

/-- What the general rule holds at a state is what the data with the own references hold.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`, `[Fintype Ar]`,
  `[Fintype A]`, `[Fintype H]`, `D`, `l`, `r`, `c`, `m`, `Vbar`, `VLbar`, `φ`, `x`: as in `ObeysAt`
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `d`: which number

The result is an equality. -/
theorem own_held (x : S) (d : Held Θ Γ) :
    (D.ownRefs l r c).own x (WideRule.levels m ((D.rule l).numbers m Vbar VLbar φ) x) d =
      ((D.ownHolding l r c m Vbar VLbar φ).rule l).held d x := by
  have e1 : WideRule.levels m ((D.rule l).numbers m Vbar VLbar φ) x (.inl none) =
      D.levelNow m Vbar VLbar φ x := rfl
  have e2 : (lostFor l.power l.floor fun k => WideRule.levels m ((D.rule l).numbers m Vbar VLbar φ)
      x (.inr (.canPrevent k))) = D.lostNow l m Vbar VLbar φ x := rfl
  cases d with
  | belief θ => rfl
  | goal γ => rfl
  | enough => rfl
  | ref => exact congrArg (r x) e1
  | cap => exact congrArg (c x) e2

/-- The general rule gives the probabilities of this one.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`, `[Fintype Ar]`,
  `[Fintype A]`, `[Fintype H]`, `D`, `l`, `r`, `c`, `m`, `Vbar`, `VLbar`, `φ`, `x`: as in `ObeysAt`
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `hx`: a state where the model goes on

The result is an equality. -/
theorem ownLaw_eq {x : S} (hx : x ∉ D.model.terminal) :
    (D.rule l).ownLaw (D.ownRefs l r c) m
      (WideRule.levels m ((D.rule l).numbers m Vbar VLbar φ) x)
        ((D.rule l).numbers m Vbar VLbar φ) x =
      expLaw Finset.univ ((D.ownHolding l r c m Vbar VLbar φ).score l id
        ((D.rule l).more m id (D.model.numbers m Vbar VLbar φ) φ) x
          ((D.model.under φ).wideQ m Vbar VLbar x)) := by
  have h1 := value_numbers (D := D) (l := l) (m := m) (Vbar := Vbar) (VLbar := VLbar) (φ := φ) hx
    ((D.rule l).more m id (D.model.numbers m Vbar VLbar φ) φ)
  have h2 := score_eq (D := D.ownHolding l r c m Vbar VLbar φ) (l := l) (m := m) (p := id)
    (D.model.numbers m Vbar VLbar φ) ((D.rule l).more m id (D.model.numbers m Vbar VLbar φ) φ) x
  unfold WideRule.ownLaw
  rw [funext (own_held (D := D) (l := l) (r := r) (c := c) (m := m) (Vbar := Vbar)
    (VLbar := VLbar) (φ := φ) x), ← h1]
  exact congrArg (expLaw Finset.univ) (funext h2)

/-- To obey the rule at a state is to take the probabilities of the general rule there.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`, `[Fintype Ar]`,
  `[Fintype A]`, `[Fintype H]`, `D`, `l`, `r`, `c`, `m`, `Vbar`, `VLbar`, `φ`, `x`: as in `ObeysAt`
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `hx`: a state where the model goes on

The result is an equivalence. -/
theorem obeysAt_iff {x : S} (hx : x ∉ D.model.terminal) :
    D.ObeysAt l r c m Vbar VLbar φ x ↔ φ x = (D.rule l).ownLaw (D.ownRefs l r c) m
      (WideRule.levels m ((D.rule l).numbers m Vbar VLbar φ) x)
        ((D.rule l).numbers m Vbar VLbar φ) x := by
  unfold ObeysAt
  rw [ownLaw_eq hx]

/-- **To obey the rule is to follow the general one.**

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`, `[Fintype Ar]`,
  `[Fintype A]`, `[Fintype H]`, `D`, `l`, `r`, `c`, `m`, `Vbar`, `VLbar`, `φ`: as in `ObeysAt`
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do

The result is an equivalence. -/
theorem obeysOwn_iff : D.ObeysOwn l r c m Vbar VLbar φ ↔
    (D.rule l).FollowsOwn (D.ownRefs l r c) m Vbar VLbar φ :=
  and_congr_right fun _ => forall₂_congr fun _ hx => obeysAt_iff hx

/-- **The picked behaviours are those of the general rule.**

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype A]`: finitely many actions of the players
* `[Fintype H]`: finitely many players
* `D`: the data of the rule (implicit)
* `l`: the parameters of the rule (implicit)
* `r`, `c`: the reference of long-term power and the cap on the lack of control, from the state and
  the present level (implicit)
* `m`: the parameters of the metric (implicit)
* `Vbar`: the counts of the players where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `φ`: the robot's behaviour (implicit)
* `hO`: the conditions on the model at each state
* `hR`: the numbers at a state read those at states of a lower rank only
* `hζ`: `ζ` is positive

The result is an equivalence. -/
theorem pickedOwn_iff (hO : D.model.Fits) (hR : (D.rule l).Lowers id) (hζ : 0 < m.ζ) :
    D.PickedOwn l r c m Vbar VLbar φ ↔
      (D.rule l).PicksOwn (D.ownRefs l r c) m Vbar VLbar φ := by
  classical
  have key : ∀ (φ' : S → Ar → ℝ) (x : S), WideOpen.IsBehaviour φ → WideOpen.IsBehaviour φ' →
      (∀ y, D.model.rank y < D.model.rank x → φ' y = φ y) →
      WideRule.levels m ((D.rule l).present m Vbar VLbar (φ' x) ((D.rule l).numbers m Vbar VLbar φ))
        x = WideRule.levels m ((D.rule l).numbers m Vbar VLbar φ') x := fun φ' x h h' he =>
    WideRule.levels_congr fun k => (WideRule.numbers_change hO hR hζ h h' he k).symm
  have hcrit : ∀ (φ' : S → Ar → ℝ) (x : S), WideOpen.IsBehaviour φ → WideOpen.IsBehaviour φ' →
      (∀ y, D.model.rank y < D.model.rank x → φ' y = φ y) →
      (AtLeast ((D.ownRefs l r c).crit.map fun c q => c (WideRule.levels m
        ((D.rule l).present m Vbar VLbar q ((D.rule l).numbers m Vbar VLbar φ)) x)) (φ x) (φ' x) ↔
          D.levelNow m Vbar VLbar φ' x < D.levelNow m Vbar VLbar φ x ∨
            D.levelNow m Vbar VLbar φ' x = D.levelNow m Vbar VLbar φ x ∧
              D.lostNow l m Vbar VLbar φ x ≤ D.lostNow l m Vbar VLbar φ' x) := by
    intro φ' x h h' he
    rw [atLeast_map, key φ' x h h' he, key φ x h h fun _ _ => rfl]
    show (D.levelNow m Vbar VLbar φ' x < D.levelNow m Vbar VLbar φ x ∨
      (D.levelNow m Vbar VLbar φ' x = D.levelNow m Vbar VLbar φ x ∧
        (-D.lostNow l m Vbar VLbar φ' x < -D.lostNow l m Vbar VLbar φ x ∨
          (-D.lostNow l m Vbar VLbar φ' x = -D.lostNow l m Vbar VLbar φ x ∧ True)))) ↔ _
    rw [and_true, neg_lt_neg_iff, neg_inj, le_iff_lt_or_eq, eq_comm (a := D.lostNow l m _ _ φ' x)]
  constructor
  · rintro ⟨h, h1⟩
    refine ⟨h.1, fun x hx => ⟨?_, fun q hq => ?_⟩⟩
    · exact (WideRule.solvesAt_change hO hR hζ h.1 h.1 hx fun _ _ => rfl).2
        ((obeysAt_iff hx).1 (h.2 x hx))
    · have : Nonempty Ar := by
        by_contra h2
        rw [not_nonempty_iff] at h2
        have h3 := h.1.sum_one x
        rw [Finset.univ_eq_empty, Finset.sum_empty] at h3
        exact zero_ne_one h3
      obtain ⟨φ', rfl, he⟩ : ∃ φ' : S → Ar → ℝ, φ' x = q ∧ ∀ y, y ≠ x → φ' y = φ y :=
        ⟨Function.update φ x q, Function.update_self .., fun y hy => Function.update_of_ne hy ..⟩
      have hb : WideOpen.IsBehaviour φ' := by
        refine ⟨fun y b => ?_, fun y => ?_⟩ <;> by_cases hy : y = x
        · exact hy ▸ hq.prob.1 b
        · exact he y hy ▸ h.1.nonneg y b
        · exact hy ▸ hq.prob.2
        · exact he y hy ▸ h.1.sum_one y
      have he' : ∀ y, D.model.rank y < D.model.rank x → φ' y = φ y := fun y hy =>
        he y fun h => absurd (h ▸ hy) (lt_irrefl _)
      exact (hcrit φ' x h.1 hb he').2 (h1 x hx φ' hb he ((obeysAt_iff hx).2
        ((WideRule.solvesAt_change (o := D.ownRefs l r c) hO hR hζ h.1 hb hx he').1 hq)))
  · rintro h
    have h1 := obeysOwn_iff.2 (h.follows hO hR hζ)
    refine ⟨h1, fun x hx φ' hb he hφ' => ?_⟩
    have he' : ∀ y, D.model.rank y < D.model.rank x → φ' y = φ y := fun y hy =>
      he y fun h => absurd (h ▸ hy) (lt_irrefl _)
    exact (hcrit φ' x h.1 hb he').1 ((h.2 x hx).2 _
      ((WideRule.solvesAt_change hO hR hζ h.1 hb hx he').2 ((obeysAt_iff hx).1 hφ')))

end WideProposal

end SafeAgents

import Trial.Rules.WideRuleLimit
import Trial.Rules.WidePick

/-!
# Soft rules that read the robot's own present levels, on a continuum of states

In `Trial/Rules/WideRule.lean` the score of an action reads numbers that the state holds, means over
the next state, and the values of the actions in the metric. If a limit says "long-term power does
not fall below its present level", the score also reads the level at the present state, and this
level depends on what the robot does there. So the probabilities at a state solve an equation, which
can have several solutions. A list of numbers picks one of them: the greatest value of the first
number, among these the greatest value of the second one, and so on.

This file has such rules, and it shows that at most one behaviour is picked.

* `WideOwn`: how the rule reads the present levels, and the numbers that pick. They *separate* if
  they determine what the rule reads (`WideOwn.Separates`).
* `present`: the numbers at a state if the robot takes its actions with given probabilities there,
  from given numbers at the next state.
* `SolvesAt`, `PickedAt`: probabilities that solve the equation at a state, and those that are
  picked among all solutions there.
* `FollowsOwn`, `PicksOwn`: a behaviour that follows the rule with its own present levels, and one
  that takes the picked probabilities at each state.
* `numbers_present`, `numbers_change`: the numbers that belong to a behaviour are at each state
  those that `present` gives, also if the robot changes its choice there but not later.
* **`picksOwn_unique`**: at most one behaviour is picked, up to what the robot does where the model
  ends. This needs no condition on how the numbers depend on the state.

That a behaviour is picked, and that it is measurable, is in `Trial/Rules/WideOwnPick.lean`. An
example is the rule that assists within limits (`Trial/Rules/WideOwnProposal.lean`).
-/

namespace SafeAgents

open MeasureTheory WideGrid Constrained

/-- **How a rule reads the present levels**, and the numbers that pick one of several solutions.

* `H`: the players
* `S`: the states
* `E`: the names of the further numbers
* `D`: the names of the numbers that a state holds

Its fields are what the rule reads and the numbers that pick. -/
structure WideOwn (H S E D : Type) where
  /-- the held numbers of the rule at a state, for given present levels -/
  own : S → (Option H ⊕ E → ℝ) → D → ℝ
  /-- the numbers that pick one of several solutions, the most important one first -/
  crit : List ((Option H ⊕ E → ℝ) → ℝ)

/-- The numbers that pick determine what the rule reads.

* `H`, `S`, `E`, `D`: as in `WideOwn`
* `o`: how the rule reads the present levels

The result is a condition. -/
def WideOwn.Separates {H S E D : Type} (o : WideOwn H S E D) : Prop :=
  ∀ x w w', (∀ c ∈ o.crit, c w = c w') → o.own x w = o.own x w'

namespace WideRule

variable {H A Ar J S Y E D I : Type} [MeasurableSpace Y]

section Definitions

variable [Fintype Ar] [Fintype H] [Fintype A] (R : WideRule H A Ar J S Y E D I)
  (o : WideOwn H S E D) (m : MetricPar) (Vbar : H → S → ℝ) (VLbar : S → ℝ)

/-- **The numbers at a state if the robot takes its actions with the probabilities `q` there**, from
given numbers at the next state.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`: as in `WideRule` (all but the
  instance implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype H]`: finitely many players
* `[Fintype A]`: finitely many actions of the players
* `R`: the rule
* `m`: the parameters of the metric
* `Vbar`: the counts of the players where the model ends
* `VLbar`: the numbers of long-term power where the model ends
* `q`: the probabilities of the robot's actions at the state
* `u`: the numbers at each state, read at the next one

The result is the list of numbers. -/
noncomputable def present (q : Ar → ℝ) (u : (Option H ⊕ E) × S → ℝ) : (Option H ⊕ E) × S → ℝ
  | (.inl k, x) =>
    R.model.metricStep m (R.model.densAt m) id Vbar VLbar (fun _ => q) (k, x) (ofMetric u)
  | (.inr e, x) => R.moreAt m id q e x u

/-- The probabilities that the rule gives at a state if the present levels are `w`.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`: as in `WideRule` (all but the
  instance implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `R`: the rule
* `o`: how the rule reads the present levels, and the numbers that pick
* `m`: the parameters of the metric
* `w`: the present levels
* `u`: the numbers at each state, read at the next one
* `x`: the state

The result is a probability for each action. -/
noncomputable def ownLaw (w : Option H ⊕ E → ℝ) (u : (Option H ⊕ E) × S → ℝ) (x : S) : Ar → ℝ :=
  expLaw Finset.univ (R.score (o.own x w) (R.mean m id u x) (R.value m id u x))

/-- **Probabilities that solve the equation at a state**: the rule gives them, with the present
levels that belong to them.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`: as in `WideRule` (all but the
  instance implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype H]`: finitely many players
* `[Fintype A]`: finitely many actions of the players
* `R`: the rule
* `o`: how the rule reads the present levels, and the numbers that pick
* `m`: the parameters of the metric
* `Vbar`: the counts of the players where the model ends
* `VLbar`: the numbers of long-term power where the model ends
* `u`: the numbers at each state, read at the next one
* `x`: the state
* `q`: the probabilities of the robot's actions at the state

The result is a condition on the probabilities. -/
def SolvesAt (u : (Option H ⊕ E) × S → ℝ) (x : S) (q : Ar → ℝ) : Prop :=
  q = R.ownLaw o m (levels m (R.present m Vbar VLbar q u) x) u x

/-- **The picked probabilities at a state**: they solve the equation, and no other solution is
better by the numbers that pick, the first number first.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`: as in `WideRule` (all but the
  instance implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype H]`: finitely many players
* `[Fintype A]`: finitely many actions of the players
* `R`: the rule
* `o`: how the rule reads the present levels, and the numbers that pick
* `m`: the parameters of the metric
* `Vbar`: the counts of the players where the model ends
* `VLbar`: the numbers of long-term power where the model ends
* `u`: the numbers at each state, read at the next one
* `x`: the state
* `q`: the probabilities of the robot's actions at the state

The result is a condition on the probabilities. -/
def PickedAt (u : (Option H ⊕ E) × S → ℝ) (x : S) (q : Ar → ℝ) : Prop :=
  R.SolvesAt o m Vbar VLbar u x q ∧ ∀ q', R.SolvesAt o m Vbar VLbar u x q' →
    AtLeast (o.crit.map fun c q => c (levels m (R.present m Vbar VLbar q u) x)) q q'

/-- **A behaviour follows the rule with its own present levels**, at each state where the model goes
on.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`: as in `WideRule` (all but the
  instance implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype H]`: finitely many players
* `[Fintype A]`: finitely many actions of the players
* `R`: the rule
* `o`: how the rule reads the present levels, and the numbers that pick
* `m`: the parameters of the metric
* `Vbar`: the counts of the players where the model ends
* `VLbar`: the numbers of long-term power where the model ends
* `φ`: the robot's behaviour

The result is a condition on the behaviour. -/
def FollowsOwn (φ : S → Ar → ℝ) : Prop :=
  WideOpen.IsBehaviour φ ∧ ∀ x ∉ R.model.terminal, φ x =
    R.ownLaw o m (levels m (R.numbers m Vbar VLbar φ) x) (R.numbers m Vbar VLbar φ) x

/-- **The picked behaviour**: at each state where the model goes on the robot takes the picked
probabilities, with the numbers of its own later choices.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`: as in `WideRule` (all but the
  instance implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype H]`: finitely many players
* `[Fintype A]`: finitely many actions of the players
* `R`: the rule
* `o`: how the rule reads the present levels, and the numbers that pick
* `m`: the parameters of the metric
* `Vbar`: the counts of the players where the model ends
* `VLbar`: the numbers of long-term power where the model ends
* `φ`: the robot's behaviour

The result is a condition on the behaviour. -/
def PicksOwn (φ : S → Ar → ℝ) : Prop :=
  WideOpen.IsBehaviour φ ∧ ∀ x ∉ R.model.terminal,
    R.PickedAt o m Vbar VLbar (R.numbers m Vbar VLbar φ) x (φ x)

end Definitions

variable [Fintype Ar] [Fintype H] [Fintype A] {R : WideRule H A Ar J S Y E D I}
  {o : WideOwn H S E D} {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
  {u u' : (Option H ⊕ E) × S → ℝ} {x : S} {q q' : Ar → ℝ} {φ φ' : S → Ar → ℝ}

/-- Where the model ends the numbers do not depend on the probabilities.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `[Fintype Ar]`,
  `[Fintype H]`, `[Fintype A]`, `R`, `m`, `Vbar`, `VLbar`, `u`, `x`, `q`: as in `SolvesAt`
* `u'`: two lists of numbers (implicit)
* `q'`: two choices of probabilities of the robot's actions (implicit)
* `hR`: the numbers at a state read those at states of a lower rank only
* `hx`: a state where the model ends
* `k`: the name of what is read

The result is an equality. -/
theorem present_end (hR : R.Lowers id) (hx : x ∈ R.model.terminal) (k : Option H ⊕ E) :
    R.present m Vbar VLbar q u (k, x) = R.present m Vbar VLbar q' u' (k, x) := by
  classical
  rcases k with (_ | h) | e
  · show R.model.lowAt m id VLbar q x _ _ = R.model.lowAt m id VLbar q' x _ _
    unfold WideOpen.lowAt
    rw [ite_eq_left hx, ite_eq_left hx]
  · show R.model.countAt (R.model.densAt m) id Vbar q h x _ =
      R.model.countAt (R.model.densAt m) id Vbar q' h x _
    unfold WideOpen.countAt
    rw [ite_eq_left hx, ite_eq_left hx]
  · show R.moreAt m id q e x u = R.moreAt m id q' e x u'
    unfold moreAt
    rw [ite_eq_left (hR.stop_sub e hx), ite_eq_left (hR.stop_sub e hx)]

/-- The numbers at a state read the next numbers at states of a lower rank only.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `[Fintype Ar]`,
  `[Fintype H]`, `[Fintype A]`, `R`, `m`, `Vbar`, `VLbar`, `u`, `x`, `q`: as in `SolvesAt`
* `u'`, `hu`: two lists of numbers that agree at the states of a lower rank
* `hO`: the conditions on the model at each state
* `hR`: the numbers at a state read those at states of a lower rank only
* `hζ`: `ζ` is positive
* `h0`, `h1`: the probabilities of the robot's actions; none is negative, and they add up to 1
* `k`: the name of what is read

The result is an equality. -/
theorem present_congr (hO : R.model.Fits) (hR : R.Lowers id) (hζ : 0 < m.ζ) (h0 : ∀ b, 0 ≤ q b)
    (h1 : ∑ b, q b = 1)
    (hu : ∀ y : (Option H ⊕ E) × S, R.model.rank y.2 < R.model.rank x → u y = u' y)
    (k : Option H ⊕ E) :
    R.present m Vbar VLbar q u (k, x) = R.present m Vbar VLbar q u' (k, x) := by
  have hd := WideOpen.lowers hO hζ
  have h' : ∀ y : Option H × S, R.model.rank y.2 < R.model.rank x → ofMetric u y = ofMetric u' y :=
    fun y hy => hu (.inl y.1, y.2) hy
  have h2 : ∀ h, R.model.countAt (R.model.densAt m) id Vbar q h x (ofMetric u) =
      R.model.countAt (R.model.densAt m) id Vbar q h x (ofMetric u') := fun h =>
    WideOpen.countAt_congr hd h0 h1 h h'
  rcases k with (_ | h) | e
  · show R.model.lowAt m id VLbar q x (fun h => R.model.countAt (R.model.densAt m) id Vbar q h x
      (ofMetric u)) (ofMetric u) = _
    rw [funext h2, WideOpen.lowAt_congr hd _ _ h']
    rfl
  · exact h2 h
  · exact moreAt_congr hd hR q e hu

/-- The numbers that belong to a behaviour are at each state those that belong to the present choice
and to the later numbers.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`: as in `WideRule` (all but the
  instance implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype H]`: finitely many players
* `[Fintype A]`: finitely many actions of the players
* `R`: the rule (implicit)
* `m`: the parameters of the metric (implicit)
* `Vbar`: the counts of the players where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `φ`, `hφ`: the robot's behaviour: probabilities of its actions at each state
* `hO`: the conditions on the model at each state
* `hR`: the numbers at a state read those at states of a lower rank only
* `hζ`: `ζ` is positive
* `k`: the name of what is read
* `x`: the state

The result is an equality. -/
theorem numbers_present (hO : R.model.Fits) (hR : R.Lowers id) (hζ : 0 < m.ζ)
    (hφ : WideOpen.IsBehaviour φ) (k : Option H ⊕ E) (x : S) :
    R.numbers m Vbar VLbar φ (k, x) =
      R.present m Vbar VLbar (φ x) (R.numbers m Vbar VLbar φ) (k, x) := by
  obtain ⟨h1, h2⟩ := WideOpen.isMetric_numbers hO hζ Vbar VLbar hφ x
  rcases k with (_ | h) | e
  · show R.model.numbers m Vbar VLbar φ (none, x) = R.model.lowAt m id VLbar (φ x) x
      (fun h => R.model.countAt (R.model.densAt m) id Vbar (φ x) h x
        (R.model.numbers m Vbar VLbar φ)) (R.model.numbers m Vbar VLbar φ)
    rw [h2, funext h1]
  · exact h1 h
  · exact more_eq (WideOpen.lowers hO hζ) hR _ φ e x

/-- Only the numbers of the behaviour have this property.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `[Fintype Ar]`,
  `[Fintype H]`, `[Fintype A]`, `R`, `m`, `Vbar`, `VLbar`, `φ`, `hO`, `hR`, `hζ`, `hφ`: as in
  `numbers_present`
* `u`, `hu`: numbers at each state that belong to the present choice and to the later numbers

The result is an equality. -/
theorem eq_numbers (hO : R.model.Fits) (hR : R.Lowers id) (hζ : 0 < m.ζ)
    (hφ : WideOpen.IsBehaviour φ)
    (hu : ∀ k x, u (k, x) = R.present m Vbar VLbar (φ x) u (k, x)) :
    u = R.numbers m Vbar VLbar φ := by
  suffices key : ∀ (n : ℕ) (x : S), R.model.rank x = n → ∀ k,
      u (k, x) = R.numbers m Vbar VLbar φ (k, x) from funext fun y => key _ y.2 rfl y.1
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx k
    rw [hu, numbers_present hO hR hζ hφ]
    exact present_congr hO hR hζ (hφ.nonneg x) (hφ.sum_one x)
      (fun y hy => ih _ (hx ▸ hy) y.2 rfl y.1) k

/-- If two behaviours agree at all states of a lower rank, so do their numbers.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `[Fintype Ar]`,
  `[Fintype H]`, `[Fintype A]`, `R`, `m`, `Vbar`, `VLbar`, `x`, `φ`, `hO`, `hR`, `hζ`, `hφ`: as in
  `numbers_present`
* `φ'`, `hφ'`: two behaviours of the robot
* `h`: they agree at the states of a lower rank
* `y`, `hy`: a number and a state of a lower rank

The result is an equality. -/
theorem numbers_lower (hO : R.model.Fits) (hR : R.Lowers id) (hζ : 0 < m.ζ)
    (hφ : WideOpen.IsBehaviour φ) (hφ' : WideOpen.IsBehaviour φ')
    (h : ∀ y, R.model.rank y < R.model.rank x → φ' y = φ y) (y : (Option H ⊕ E) × S)
    (hy : R.model.rank y.2 < R.model.rank x) :
    R.numbers m Vbar VLbar φ' y = R.numbers m Vbar VLbar φ y := by
  obtain ⟨k, y⟩ := y
  induction hn : R.model.rank y using Nat.strong_induction_on generalizing y k with
  | _ n ih =>
    subst hn
    rw [numbers_present hO hR hζ hφ', numbers_present hO hR hζ hφ, h y hy]
    exact present_congr hO hR hζ (hφ.nonneg y) (hφ.sum_one y)
      (fun z hz => ih _ hz z.1 z.2 (hz.trans hy) rfl) k

/-- **If the robot changes its choice at a state, but not later, the numbers at the state are those
of the changed choice** with the old numbers for later.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `[Fintype Ar]`,
  `[Fintype H]`, `[Fintype A]`, `R`, `m`, `Vbar`, `VLbar`, `x`, `φ`, `hO`, `hR`, `hζ`, `hφ`, `k`: as
  in `numbers_present`
* `φ'`, `hφ'`: two behaviours of the robot
* `h`: they agree at the states of a lower rank

The result is an equality. -/
theorem numbers_change (hO : R.model.Fits) (hR : R.Lowers id) (hζ : 0 < m.ζ)
    (hφ : WideOpen.IsBehaviour φ) (hφ' : WideOpen.IsBehaviour φ')
    (h : ∀ y, R.model.rank y < R.model.rank x → φ' y = φ y) (k : Option H ⊕ E) :
    R.numbers m Vbar VLbar φ' (k, x) =
      R.present m Vbar VLbar (φ' x) (R.numbers m Vbar VLbar φ) (k, x) := by
  rw [numbers_present hO hR hζ hφ']
  exact present_congr hO hR hζ (hφ'.nonneg x) (hφ'.sum_one x)
    (numbers_lower hO hR hζ hφ hφ' h) k

omit [Fintype H] in
/-- What the rule gives at a state reads the numbers at states of a lower rank only.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `[Fintype Ar]`,
  `[Fintype A]`, `R`, `m`, `x`, `hO`, `hR`, `hζ`: as in `numbers_present`
* `o`: how the rule reads the present levels, and the numbers that pick (implicit)
* `u`, `u'`, `hu`: two lists of numbers that agree at the states of a lower rank
* `hx`: a state where the model goes on
* `w`: the present levels

The result is an equality. -/
theorem ownLaw_congr (hO : R.model.Fits) (hR : R.Lowers id) (hζ : 0 < m.ζ)
    (hx : x ∉ R.model.terminal)
    (hu : ∀ y : (Option H ⊕ E) × S, R.model.rank y.2 < R.model.rank x → u y = u' y)
    (w : Option H ⊕ E → ℝ) : R.ownLaw o m w u x = R.ownLaw o m w u' x := by
  unfold ownLaw
  rw [mean_congr hR hx hu, value_congr (WideOpen.lowers hO hζ) hu]

/-- A changed choice solves the equation at the state exactly if the changed behaviour follows the
rule there.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `[Fintype Ar]`,
  `[Fintype H]`, `[Fintype A]`, `R`, `m`, `Vbar`, `VLbar`, `x`, `φ`, `hO`, `hR`, `hζ`, `hφ`: as in
  `numbers_present`
* `o`: how the rule reads the present levels, and the numbers that pick (implicit)
* `φ'`, `hφ'`: two behaviours of the robot
* `hx`: a state where the model goes on
* `h`: they agree at the states of a lower rank

The result is an equivalence. -/
theorem solvesAt_change (hO : R.model.Fits) (hR : R.Lowers id) (hζ : 0 < m.ζ)
    (hφ : WideOpen.IsBehaviour φ) (hφ' : WideOpen.IsBehaviour φ') (hx : x ∉ R.model.terminal)
    (h : ∀ y, R.model.rank y < R.model.rank x → φ' y = φ y) :
    R.SolvesAt o m Vbar VLbar (R.numbers m Vbar VLbar φ) x (φ' x) ↔ φ' x =
      R.ownLaw o m (levels m (R.numbers m Vbar VLbar φ') x) (R.numbers m Vbar VLbar φ') x := by
  unfold SolvesAt
  rw [levels_congr fun k => (numbers_change hO hR hζ hφ hφ' h k).symm,
    ownLaw_congr hO hR hζ hx (numbers_lower hO hR hζ hφ hφ' h)]

omit [Fintype H] [Fintype A] in
/-- The rule gives probabilities.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `o`, `m`, `w`, `u`, `x`:
  as in `ownLaw`
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one

The result says that they are not negative and add up to 1. -/
theorem ownLaw_prob [Nonempty Ar] (w : Option H ⊕ E → ℝ) (u : (Option H ⊕ E) × S → ℝ) (x : S) :
    (∀ b, 0 ≤ R.ownLaw o m w u x b) ∧ ∑ b, R.ownLaw o m w u x b = 1 := by
  have h := isBehaviour_law (R := { R with held := fun d x => o.own x w d }) m id u
  exact ⟨h.nonneg x, h.sum_one x⟩

/-- A solution consists of probabilities.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `[Fintype H]`, `[Fintype A]`,
  `R`, `o`, `m`, `Vbar`, `VLbar`, `u`, `x`, `q`: as in `SolvesAt`
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `h`: they solve the equation

The result says that they are not negative and add up to 1. -/
theorem SolvesAt.prob [Nonempty Ar] (h : R.SolvesAt o m Vbar VLbar u x q) :
    (∀ b, 0 ≤ q b) ∧ ∑ b, q b = 1 := by
  rw [h]
  exact ownLaw_prob _ u x

/-- Whether probabilities solve the equation at a state depends on the numbers at states of a lower
rank only.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `[Fintype H]`, `[Fintype A]`,
  `R`, `o`, `m`, `Vbar`, `VLbar`, `u`, `x`, `q`: as in `SolvesAt`
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `u'`, `hu`: two lists of numbers that agree at the states of a lower rank
* `hO`: the conditions on the model at each state
* `hR`: the numbers at a state read those at states of a lower rank only
* `hζ`: `ζ` is positive
* `hx`: a state where the model goes on
* `h`: they solve the equation

The result says that the probabilities solve the equation for both lists. -/
theorem solvesAt_congr [Nonempty Ar] (hO : R.model.Fits) (hR : R.Lowers id) (hζ : 0 < m.ζ)
    (hx : x ∉ R.model.terminal)
    (hu : ∀ y : (Option H ⊕ E) × S, R.model.rank y.2 < R.model.rank x → u y = u' y)
    (h : R.SolvesAt o m Vbar VLbar u x q) : R.SolvesAt o m Vbar VLbar u' x q := by
  obtain ⟨h0, h1⟩ := h.prob
  have h2 : levels m (R.present m Vbar VLbar q u) x = levels m (R.present m Vbar VLbar q u') x :=
    levels_congr fun k => present_congr hO hR hζ h0 h1 hu k
  unfold SolvesAt at h ⊢
  rwa [← h2, ← ownLaw_congr hO hR hζ hx hu]

/-- Whether probabilities are picked at a state depends on the numbers at states of a lower rank
only.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `[Fintype H]`, `[Fintype A]`,
  `R`, `o`, `m`, `Vbar`, `VLbar`, `u`, `x`, `q`: as in `SolvesAt`
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `u'`, `hu`: two lists of numbers that agree at the states of a lower rank
* `hO`: the conditions on the model at each state
* `hR`: the numbers at a state read those at states of a lower rank only
* `hζ`: `ζ` is positive
* `hx`: a state where the model goes on
* `h`: they are picked

The result says that the probabilities are picked for both lists. -/
theorem pickedAt_congr [Nonempty Ar] (hO : R.model.Fits) (hR : R.Lowers id) (hζ : 0 < m.ζ)
    (hx : x ∉ R.model.terminal)
    (hu : ∀ y : (Option H ⊕ E) × S, R.model.rank y.2 < R.model.rank x → u y = u' y)
    (h : R.PickedAt o m Vbar VLbar u x q) : R.PickedAt o m Vbar VLbar u' x q := by
  refine ⟨solvesAt_congr hO hR hζ hx hu h.1, fun q' hq' => ?_⟩
  have h1 := solvesAt_congr hO hR hζ hx (fun y hy => (hu y hy).symm) hq'
  have h2 : ∀ q, R.SolvesAt o m Vbar VLbar u x q → levels m (R.present m Vbar VLbar q u) x =
      levels m (R.present m Vbar VLbar q u') x := fun q hq =>
    levels_congr fun k => present_congr hO hR hζ hq.prob.1 hq.prob.2 hu k
  have h3 := h.2 q' h1
  have e : ∀ v : (Option H ⊕ E) × S → ℝ,
      (o.crit.map fun c q => c (levels m (R.present m Vbar VLbar q v) x)) =
        o.crit.map fun c (q : Ar → ℝ) => c ((fun q => levels m (R.present m Vbar VLbar q v) x) q) :=
    fun v => rfl
  rw [e, atLeast_map] at h3 ⊢
  rwa [← h2 q h.1, ← h2 q' h1]

/-- **At one state at most one solution is picked**, if the numbers that pick separate.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `[Fintype Ar]`,
  `[Fintype H]`, `[Fintype A]`, `R`, `o`, `m`, `Vbar`, `VLbar`, `u`, `x`, `q`: as in `SolvesAt`
* `q'`, `h`, `h'`: two choices of probabilities that are picked
* `hs`: the numbers that pick determine what the rule reads

The result is an equality. -/
theorem pickedAt_unique (hs : o.Separates) (h : R.PickedAt o m Vbar VLbar u x q)
    (h' : R.PickedAt o m Vbar VLbar u x q') : q = q' := by
  have h1 := atLeast_antisymm (h.2 q' h'.1) (h'.2 q h.1)
  rw [h.1, h'.1]
  unfold ownLaw
  rw [hs x _ _ fun c hc => h1 _ (List.mem_map.2 ⟨c, hc, rfl⟩)]

/-- The picked behaviour follows the rule.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `[Fintype Ar]`,
  `[Fintype H]`, `[Fintype A]`, `R`, `m`, `Vbar`, `VLbar`, `φ`, `hO`, `hR`, `hζ`: as in
  `numbers_present`
* `o`: how the rule reads the present levels, and the numbers that pick (implicit)
* `h`: the robot's behaviour; it is picked

The result says that the behaviour follows the rule. -/
theorem PicksOwn.follows (hO : R.model.Fits) (hR : R.Lowers id) (hζ : 0 < m.ζ)
    (h : R.PicksOwn o m Vbar VLbar φ) : R.FollowsOwn o m Vbar VLbar φ := by
  refine ⟨h.1, fun x hx => (h.2 x hx).1.trans ?_⟩
  rw [levels_congr fun k => (numbers_present hO hR hζ h.1 k x).symm]

/-- **At most one behaviour is picked**, up to what the robot does where the model ends.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`: as in `WideRule` (all but the
  instance implicit)
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `[Fintype H]`: finitely many players
* `[Fintype A]`: finitely many actions of the players
* `R`: the rule (implicit)
* `o`: how the rule reads the present levels, and the numbers that pick (implicit)
* `m`: the parameters of the metric (implicit)
* `Vbar`: the counts of the players where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `x`, `hx`: a state where the model goes on
* `φ`, `φ'`, `h`, `h'`: two behaviours that are picked
* `hO`: the conditions on the model at each state
* `hR`: the numbers at a state read those at states of a lower rank only
* `hζ`: `ζ` is positive
* `hs`: the numbers that pick determine what the rule reads

The result is an equality. -/
theorem picksOwn_unique [Nonempty Ar] (hO : R.model.Fits) (hR : R.Lowers id) (hζ : 0 < m.ζ)
    (hs : o.Separates) (h : R.PicksOwn o m Vbar VLbar φ) (h' : R.PicksOwn o m Vbar VLbar φ')
    (hx : x ∉ R.model.terminal) : φ x = φ' x := by
  have key : ∀ (n : ℕ) (x : S), R.model.rank x = n → (x ∉ R.model.terminal → φ x = φ' x) ∧
      ∀ k, R.numbers m Vbar VLbar φ (k, x) = R.numbers m Vbar VLbar φ' (k, x) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx
      have hu : ∀ y : (Option H ⊕ E) × S, R.model.rank y.2 < R.model.rank x →
          R.numbers m Vbar VLbar φ y = R.numbers m Vbar VLbar φ' y := fun y hy =>
        (ih _ (hx ▸ hy) y.2 rfl).2 y.1
      have h1 : x ∉ R.model.terminal → φ x = φ' x := fun ht =>
        pickedAt_unique hs (pickedAt_congr hO hR hζ ht hu (h.2 x ht)) (h'.2 x ht)
      refine ⟨h1, fun k => ?_⟩
      rw [numbers_present hO hR hζ h.1, numbers_present hO hR hζ h'.1]
      by_cases ht : x ∈ R.model.terminal
      · exact present_end hR ht k
      · rw [h1 ht]
        exact present_congr hO hR hζ (h'.1.nonneg x) (h'.1.sum_one x) hu k
  exact (key _ x rfl).1 hx

end WideRule

end SafeAgents

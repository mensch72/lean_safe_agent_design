import Trial.Power.WideOwnRule
import Trial.Rules.VersionsSoft

/-!
# Soft rules that read finitely many numbers, on a continuum of states

The soft rule of the published note takes an action with a probability that grows with the long-term
power after it (`Trial/Power/WideLoop.lean`). Other rules read more than that: what a principal
would gain, whether a goal can still be met, what an overseer can still prevent, how likely harm is.
This file has a general form of such rules for models whose states may fill a continuum, and for a
robot that follows the rule itself.

* The probability of an action `b` at a state is proportional to `exp(score b)`. The score is a
  function of finitely many numbers that the state holds, of finitely many *means* over the next
  state, and of the values `Q(x, ·)` that the robot's actions have in the metric.
* A mean is an integral over the landings. At the next state it reads the power of the players, the
  long-term power, and *further numbers*.
* A further number is given on some set of states, for example where the model ends. At the other
  states it is a function of the same means, and of the probabilities with which the robot acts.

All these numbers belong to the robot's own behaviour. So the rule is an equation for the behaviour.
There is a number that every move lowers, the rank, and the numbers at a state read those at states
of a lower rank only. Therefore:

* **`exists_follows`**, **`follows_unique`**: on the continuum exactly one behaviour follows the
  rule, up to what the robot does where the model ends;
* `exists_followsOn`, `followsOn_unique`: so it is on each grid that keeps the rank.

`Trial/Rules/WideRuleLimit.lean` shows that the behaviours on ever finer grids tend to the one on
the continuum. `Trial/Rules/WideProposal.lean` has the rule that assists within limits as a case.

Definitions: `WideRule`, `ofMetric`, `join`, `levels`, `mean`, `value`, `law`, `moreAt`, `more`,
`Lowers`, `loopStep`, `FollowsBy`, `numbers`, `Follows`, `numbersOn`, `FollowsOn`.
-/

namespace SafeAgents

open MeasureTheory WideGrid Constrained

/-- **A soft rule that reads finitely many numbers**, with the model on which it acts.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen`
* `E`: the names of the further numbers
* `D`: the names of the numbers that a state holds
* `I`: the names of the means

The result is a type; its elements are such rules. -/
structure WideRule (H A Ar J S Y E D I : Type) [MeasurableSpace Y] where
  /-- the model without a behaviour of the robot -/
  model : WideOpen H A Ar J S Y
  /-- the states where a further number is given -/
  stop : E → Set S
  /-- its value there -/
  last : E → S → ℝ
  /-- the numbers that a state holds -/
  held : D → S → ℝ
  /-- `dens i x y`: the chance per volume to land at `y` from `x`, for the mean `i` -/
  dens : I → S → Y → ℝ
  /-- `weigh i x y`: the weight of this landing in the mean `i`, for example a discount factor -/
  weigh : I → S → Y → ℝ
  /-- what the mean `i` reads at the next state, from the power of each player there (`some h`), the
  long-term power (`none`), and the further numbers -/
  read : I → (Option H ⊕ E → ℝ) → ℝ
  /-- a further number where it is not given, from the numbers that the state holds, the means, the
  values of the robot's actions, and their probabilities -/
  step : E → (D → ℝ) → (I → ℝ) → (Ar → ℝ) → (Ar → ℝ) → ℝ
  /-- the score of an action, from the numbers that the state holds, the means, and the values of
  the robot's actions -/
  score : (D → ℝ) → (I → ℝ) → (Ar → ℝ) → Ar → ℝ

namespace WideRule

variable {H A Ar J S Y E D I : Type} [MeasurableSpace Y]

/-- The counts of the metric among all numbers.

* `H`: the players (implicit)
* `S`: the states (implicit)
* `E`: the names of the further numbers (implicit)
* `u`: the counts of the metric and the further numbers, at each state
* `y`: the name of a count, and the state

The result is a real for each name of a number and each state. -/
def ofMetric (u : (Option H ⊕ E) × S → ℝ) (y : Option H × S) : ℝ := u (.inl y.1, y.2)

/-- The counts of the metric and the further numbers, together.

* `H`: the players (implicit)
* `S`: the states (implicit)
* `E`: the names of the further numbers (implicit)
* `n`: the counts of the metric at each state
* `w`: the further numbers at each state

The result is a real for each name of a number and each state. -/
def join (n : Option H × S → ℝ) (w : E × S → ℝ) : (Option H ⊕ E) × S → ℝ
  | (.inl o, x) => n (o, x)
  | (.inr e, x) => w (e, x)

/-- **What a mean can read at a state**: the power of each player in bits, long-term power in bits,
and the further numbers.

* `H`: the players (implicit)
* `S`: the states (implicit)
* `E`: the names of the further numbers (implicit)
* `m`: the parameters of the metric
* `u`: the counts of the metric and the further numbers, at each state
* `x`: the state

The result is a real for each name of what can be read. -/
noncomputable def levels (m : MetricPar) (u : (Option H ⊕ E) × S → ℝ) (x : S) : Option H ⊕ E → ℝ
  | .inl (some h) => levelI m.ζ (u (.inl (some h), x))
  | .inl none => levelL m.η (u (.inl none, x))
  | .inr e => u (.inr e, x)

variable (R : WideRule H A Ar J S Y E D I)

/-- **A mean over the next state.**

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`: as in `WideRule` (all but the
  instance implicit)
* `R`: the rule
* `m`: the parameters of the metric
* `p`: the point at which the numbers are read for a landing: the landing itself on the continuum,
  and the point of its cell on a grid
* `u`: the counts of the metric and the further numbers, at each state
* `x`: the state
* `i`: the name of the mean

The result is a real. -/
noncomputable def mean (m : MetricPar) (p : Y → Y) (u : (Option H ⊕ E) × S → ℝ) (x : S) (i : I) :
    ℝ :=
  ∫ z, R.dens i x z * (R.weigh i x (p z) * R.read i (levels m u (R.model.next x (p z))))
    ∂R.model.vol x

/-- **The value `Q(x, b)` of an action of the robot** in bits of long-term power, from given counts
at the next states.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`: as in `WideRule` (all but the
  instance implicit)
* `R`: the rule
* `m`: the parameters of the metric
* `p`: the point at which the numbers are read for a landing: the landing itself on the continuum,
  and the point of its cell on a grid
* `u`: the counts of the metric and the further numbers, at each state
* `x`: the state
* `b`: the robot's action

The result is a real. -/
noncomputable def value (m : MetricPar) (p : Y → Y) (u : (Option H ⊕ E) × S → ℝ) (x : S) (b : Ar) :
    ℝ :=
  levelL m.η (R.model.meanAt p (ofMetric u) x b)

/-- **The soft rule for given numbers**: a probability in proportion to `exp` of the score.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`: as in `WideRule` (all but the
  instance implicit)
* `R`: the rule
* `[Fintype Ar]`: finitely many actions of the robot
* `m`: the parameters of the metric
* `p`: the point at which the numbers are read for a landing: the landing itself on the continuum,
  and the point of its cell on a grid
* `u`: the counts of the metric and the further numbers, at each state
* `x`: the state

The result is a probability for each action of the robot. -/
noncomputable def law [Fintype Ar] (m : MetricPar) (p : Y → Y) (u : (Option H ⊕ E) × S → ℝ)
    (x : S) : Ar → ℝ :=
  expLaw Finset.univ (R.score (fun d => R.held d x) (R.mean m p u x) (R.value m p u x))

open Classical in
/-- **A further number at one state**, from given numbers at the next states.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`: as in `WideRule` (all but the
  instance implicit)
* `R`: the rule
* `m`: the parameters of the metric
* `p`: the point at which the numbers are read for a landing: the landing itself on the continuum,
  and the point of its cell on a grid
* `q`: the robot's probabilities at the state
* `e`: the name of the further number
* `x`: the state
* `u`: the counts of the metric and the further numbers, at each state

The result is a real. -/
noncomputable def moreAt (m : MetricPar) (p : Y → Y) (q : Ar → ℝ) (e : E) (x : S)
    (u : (Option H ⊕ E) × S → ℝ) : ℝ :=
  if x ∈ R.stop e then R.last e x
  else R.step e (fun d => R.held d x) (R.mean m p u x) (R.value m p u x) q

/-- **The further numbers of a behaviour of the robot**, found backwards, for given counts of the
metric.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`: as in `WideRule` (all but the
  instance implicit)
* `R`: the rule
* `m`: the parameters of the metric
* `p`: the point at which the numbers are read for a landing: the landing itself on the continuum,
  and the point of its cell on a grid
* `n`: the counts of the metric at each state
* `φ`: the robot's behaviour

The result is a real for each name of a further number and each state. -/
noncomputable def more (m : MetricPar) (p : Y → Y) (n : Option H × S → ℝ) (φ : S → Ar → ℝ) :
    E × S → ℝ :=
  rankFix (fun y => R.model.rank y.2) (fun y w => R.moreAt m p (φ y.2) y.1 y.2 (join n w))
    fun _ => 0

/-- **The numbers at a state read those at states of a lower rank only.**

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`: as in `WideRule` (all but the
  instance implicit)
* `R`: the rule
* `p`: the point at which the numbers are read for a landing: the landing itself on the continuum,
  and the point of its cell on a grid

The result is a proposition, the conjunction of the fields. -/
structure Lowers (p : Y → Y) : Prop where
  /-- where the model ends all further numbers are given -/
  stop_sub : ∀ e, R.model.terminal ⊆ R.stop e
  /-- before, no mean counts a landing at a state that is not of a lower rank -/
  dens_zero : ∀ i, ∀ x ∉ R.model.terminal, ∀ z,
    R.model.rank x ≤ R.model.rank (R.model.next x (p z)) → R.dens i x z = 0

variable [Fintype Ar] [Fintype H]

/-- One step of all numbers, for a robot that follows the rule for these numbers.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`: as in `WideRule` (all but the
  instance implicit)
* `R`: the rule
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype H]`: finitely many players
* `m`: the parameters of the metric
* `dens`: what a landing of each player adds per volume
* `p`: the point at which the numbers are read for a landing: the landing itself on the continuum,
  and the point of its cell on a grid
* `Vbar`: the counts of the players where the model ends
* `VLbar`: the numbers of long-term power where the model ends

The result is a real, for a name of a number with a state, and for the numbers at all states. -/
noncomputable def loopStep (m : MetricPar) (dens : (Ar → ℝ) → H → S → Y → ℝ) (p : Y → Y)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) :
    (Option H ⊕ E) × S → ((Option H ⊕ E) × S → ℝ) → ℝ
  | (.inl o, x), u => R.model.metricStep m dens p Vbar VLbar (R.law m p u) (o, x) (ofMetric u)
  | (.inr e, x), u => R.moreAt m p (R.law m p u x) e x u

/-- **A behaviour follows the rule**, for a given way to find the counts of the metric that belong
to a behaviour.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`: as in `WideRule` (all but the
  instance implicit)
* `R`: the rule
* `[Fintype Ar]`: finitely many actions of the robot
* `m`: the parameters of the metric
* `p`: the point at which the numbers are read for a landing: the landing itself on the continuum,
  and the point of its cell on a grid
* `N`: the counts of the metric that belong to each behaviour
* `φ`: the robot's behaviour

The result is a proposition. -/
def FollowsBy (m : MetricPar) (p : Y → Y) (N : (S → Ar → ℝ) → Option H × S → ℝ)
    (φ : S → Ar → ℝ) : Prop :=
  WideOpen.IsBehaviour φ ∧
    ∀ x ∉ R.model.terminal, φ x = R.law m p (join (N φ) (R.more m p (N φ) φ)) x

variable {R} {m : MetricPar} {dens : (Ar → ℝ) → H → S → Y → ℝ} {p : Y → Y} {Vbar : H → S → ℝ}
  {VLbar : S → ℝ} {u u' : (Option H ⊕ E) × S → ℝ} {x : S}

omit [Fintype H] in
/-- The rule gives probabilities.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `m`, `p`, `u`: as in
  `mean`
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one

The result is a behaviour of the robot. -/
theorem isBehaviour_law [Nonempty Ar] (m : MetricPar) (p : Y → Y)
    (u : (Option H ⊕ E) × S → ℝ) : WideOpen.IsBehaviour (R.law m p u) := by
  have h0 : ∀ s : Ar → ℝ, 0 < ∑ c, Real.exp (s c) := fun s =>
    Finset.sum_pos (fun c _ => Real.exp_pos _) Finset.univ_nonempty
  refine ⟨fun x b => ?_, fun x => ?_⟩
  · unfold law
    rw [expLaw_of (Finset.mem_univ b)]
    exact div_nonneg (Real.exp_pos _).le (h0 _).le
  · unfold law
    rw [Finset.sum_congr rfl fun b hb => expLaw_of hb, ← Finset.sum_div, div_self (h0 _).ne']

omit [Fintype Ar] [Fintype H] in
/-- What a mean can read at a state depends on the numbers at this state only.

* `H`, `S`, `E`, `m`, `u`, `x`: as in `levels`
* `u'`, `h`: other numbers that agree with them at the state

The result is an equality. -/
theorem levels_congr (h : ∀ k, u (k, x) = u' (k, x)) : levels m u x = levels m u' x :=
  funext fun k => by
    rcases k with (_ | h') | e
    · exact congrArg (levelL m.η) (h _)
    · exact congrArg (levelI m.ζ) (h _)
    · exact h _

omit [Fintype Ar] [Fintype H] in
/-- The means depend on the numbers at states of a lower rank only.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `m`, `p`, `u`, `x`: as
  in `mean`
* `u'`, `hu`: other numbers that agree with them at all states of a lower rank
* `hp`: so do those that count in the means
* `hx`: a state where the model goes on

The result is an equality. -/
theorem mean_congr (hp : R.Lowers p) (hx : x ∉ R.model.terminal)
    (hu : ∀ y : (Option H ⊕ E) × S, R.model.rank y.2 < R.model.rank x → u y = u' y) :
    R.mean m p u x = R.mean m p u' x := by
  refine funext fun i => integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  show R.dens i x z * _ = R.dens i x z * _
  rcases lt_or_ge (R.model.rank (R.model.next x (p z))) (R.model.rank x) with hz | hz
  · rw [levels_congr fun k => hu (k, R.model.next x (p z)) hz]
  · rw [hp.dens_zero i x hx z hz, zero_mul, zero_mul]

omit [Fintype H] in
/-- The values of the robot's actions depend on the numbers at states of a lower rank only.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `[Fintype Ar]`, `m`,
  `p`, `u`, `x`: as in `law`
* `dens`: what a landing of each player adds per volume (implicit)
* `u'`, `hu`: other numbers that agree with them at all states of a lower rank
* `hd`: the landings that count in the metric belong to states of a lower rank

The result is an equality. -/
theorem value_congr (hd : R.model.Lowers dens p)
    (hu : ∀ y : (Option H ⊕ E) × S, R.model.rank y.2 < R.model.rank x → u y = u' y) :
    R.value m p u x = R.value m p u' x := by
  refine funext fun b => congrArg (levelL m.η) ?_
  unfold WideOpen.meanAt
  split_ifs with hx
  · rfl
  · refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    show R.model.move b x z * u (.inl none, R.model.next x (p z)) =
      R.model.move b x z * u' (.inl none, R.model.next x (p z))
    rcases lt_or_ge (R.model.rank (R.model.next x (p z))) (R.model.rank x) with hz | hz
    · rw [hu (.inl none, R.model.next x (p z)) hz]
    · rw [hd.move_zero b x hx z hz, zero_mul, zero_mul]

omit [Fintype H] in
/-- The rule depends on the numbers at states of a lower rank only.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `[Fintype Ar]`, `m`,
  `p`, `u`, `x`: as in `law`
* `dens`: what a landing of each player adds per volume (implicit)
* `u'`, `hu`: other numbers that agree with them at all states of a lower rank
* `hd`: the landings that count in the metric belong to states of a lower rank
* `hp`: so do those that count in the means
* `hx`: a state where the model goes on

The result is an equality. -/
theorem law_congr (hd : R.model.Lowers dens p) (hp : R.Lowers p) (hx : x ∉ R.model.terminal)
    (hu : ∀ y : (Option H ⊕ E) × S, R.model.rank y.2 < R.model.rank x → u y = u' y) :
    R.law m p u x = R.law m p u' x := by
  unfold law
  rw [mean_congr hp hx hu, value_congr hd hu]

omit [Fintype H] in
/-- A further number depends on the numbers at states of a lower rank only, once the robot's
probabilities at the state are given.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `m`, `p`, `u`, `x`, `q`,
  `e`: as in `moreAt`
* `[Fintype Ar]`: finitely many actions of the robot
* `dens`: what a landing of each player adds per volume (implicit)
* `u'`, `hu`: other numbers that agree with them at all states of a lower rank
* `hd`: the landings that count in the metric belong to states of a lower rank
* `hp`: so do those that count in the means

The result is an equality. -/
theorem moreAt_congr (hd : R.model.Lowers dens p) (hp : R.Lowers p) (q : Ar → ℝ) (e : E)
    (hu : ∀ y : (Option H ⊕ E) × S, R.model.rank y.2 < R.model.rank x → u y = u' y) :
    R.moreAt m p q e x u = R.moreAt m p q e x u' := by
  unfold moreAt
  split_ifs with hx
  · rfl
  · rw [mean_congr hp (fun h => hx (hp.stop_sub e h)) hu, value_congr hd hu]

omit [Fintype H] in
/-- The same in the form that the recursion over the rank needs.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `m`, `p`, `n`, `φ`: as
  in `more`
* `[Fintype Ar]`: finitely many actions of the robot
* `dens`: what a landing of each player adds per volume (implicit)
* `hd`: the landings that count in the metric belong to states of a lower rank
* `hp`: so do those that count in the means

The result is that the step reads the numbers at states of a lower rank only. -/
theorem moreAt_local (hd : R.model.Lowers dens p) (hp : R.Lowers p) (n : Option H × S → ℝ)
    (φ : S → Ar → ℝ) : RankLocal (fun y : E × S => R.model.rank y.2)
      fun y w => R.moreAt m p (φ y.2) y.1 y.2 (join n w) := by
  rintro ⟨e, x⟩ v v' h
  refine moreAt_congr hd hp (φ x) e fun y hy => ?_
  obtain ⟨o | e', x'⟩ := y
  · rfl
  · exact h (e', x') hy

/-- One step of the loop reads the numbers at states of a lower rank only.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `[Fintype H]`, `m`,
  `dens`, `p`, `Vbar`, `VLbar`: as in `loopStep`
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `hd`: the landings that count in the metric belong to states of a lower rank
* `hp`: so do those that count in the means

The result is that the step reads the numbers at states of a lower rank only. -/
theorem loopStep_local [Nonempty Ar] (hd : R.model.Lowers dens p) (hp : R.Lowers p) :
    RankLocal (fun y : (Option H ⊕ E) × S => R.model.rank y.2)
      (R.loopStep m dens p Vbar VLbar) := by
  classical
  rintro ⟨k, x⟩ v v' h
  have h : ∀ y : (Option H ⊕ E) × S, R.model.rank y.2 < R.model.rank x → v y = v' y := h
  have h' : ∀ y : Option H × S, R.model.rank y.2 < R.model.rank x → ofMetric v y = ofMetric v' y :=
    fun y hy => h (.inl y.1, y.2) hy
  have hb := isBehaviour_law (R := R) m p v'
  by_cases hx : x ∈ R.model.terminal
  · rcases k with (_ | h1) | e
    · show R.model.lowAt m p VLbar _ x _ _ = R.model.lowAt m p VLbar _ x _ _
      unfold WideOpen.lowAt
      rw [ite_eq_left hx, ite_eq_left hx]
    · show R.model.countAt dens p Vbar _ h1 x _ = R.model.countAt dens p Vbar _ h1 x _
      unfold WideOpen.countAt
      rw [ite_eq_left hx, ite_eq_left hx]
    · show R.moreAt m p _ e x v = R.moreAt m p _ e x v'
      unfold moreAt
      rw [ite_eq_left (hp.stop_sub e hx), ite_eq_left (hp.stop_sub e hx)]
  · have hl := law_congr (m := m) hd hp hx h
    have h2 : ∀ h1, R.model.countAt dens p Vbar (R.law m p v x) h1 x (ofMetric v) =
        R.model.countAt dens p Vbar (R.law m p v' x) h1 x (ofMetric v') := fun h1 => by
      rw [hl, WideOpen.countAt_congr hd (hb.nonneg x) (hb.sum_one x) h1 h']
    rcases k with (_ | h1) | e
    · show R.model.lowAt m p VLbar (R.law m p v x) x (fun h1 => R.model.countAt dens p Vbar
        (R.law m p v x) h1 x (ofMetric v)) (ofMetric v) = _
      rw [funext h2, hl, WideOpen.lowAt_congr hd _ _ h']
      rfl
    · exact h2 h1
    · show R.moreAt m p (R.law m p v x) e x v = R.moreAt m p (R.law m p v' x) e x v'
      rw [hl, moreAt_congr hd hp _ e h]

omit [Fintype H] in
/-- The further numbers of a behaviour meet their equation.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `[Fintype Ar]`, `m`,
  `p`, `x`: as in `law`
* `dens`: what a landing of each player adds per volume (implicit)
* `hd`: the landings that count in the metric belong to states of a lower rank
* `hp`: so do those that count in the means
* `n`: the counts of the metric at each state
* `φ`: the robot's behaviour
* `e`: the name of the further number

The result is an equality. -/
theorem more_eq (hd : R.model.Lowers dens p) (hp : R.Lowers p) (n : Option H × S → ℝ)
    (φ : S → Ar → ℝ) (e : E) (x : S) :
    R.more m p n φ (e, x) = R.moreAt m p (φ x) e x (join n (R.more m p n φ)) :=
  rankFix_eq (moreAt_local hd hp n φ) _ (e, x)

/-- The numbers of a behaviour that follows the rule solve the loop.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `[Fintype Ar]`,
  `[Fintype H]`, `m`, `dens`, `p`, `Vbar`, `VLbar`: as in `loopStep`
* `hd`: the landings that count in the metric belong to states of a lower rank
* `hp`: so do those that count in the means
* `N`, `hN`: the counts of the metric that belong to each behaviour; they meet the equations of the
  metric
* `φ`: the robot's behaviour (implicit)
* `hφ`: it follows the rule
* `y`: the name of a number, and the state

The result is an equality. -/
theorem loop_of_follows (hd : R.model.Lowers dens p) (hp : R.Lowers p)
    {N : (S → Ar → ℝ) → Option H × S → ℝ}
    (hN : ∀ φ, WideOpen.IsBehaviour φ → R.model.IsMetric m dens p Vbar VLbar φ (N φ))
    {φ : S → Ar → ℝ} (hφ : R.FollowsBy m p N φ) (y : (Option H ⊕ E) × S) :
    join (N φ) (R.more m p (N φ) φ) y =
      R.loopStep m dens p Vbar VLbar y (join (N φ) (R.more m p (N φ) φ)) := by
  classical
  obtain ⟨k, x⟩ := y
  set v := join (N φ) (R.more m p (N φ) φ) with hv
  have hm : ofMetric v = N φ := rfl
  obtain ⟨h1, h2⟩ := hN φ hφ.1 x
  by_cases hx : x ∈ R.model.terminal
  · rcases k with (_ | h) | e
    · show N φ (none, x) = R.model.lowAt m p VLbar _ x _ _
      rw [h2]
      unfold WideOpen.lowAt
      rw [ite_eq_left hx, ite_eq_left hx]
    · show N φ (some h, x) = R.model.countAt dens p Vbar _ h x _
      rw [h1]
      unfold WideOpen.countAt
      rw [ite_eq_left hx, ite_eq_left hx]
    · show R.more m p (N φ) φ (e, x) = R.moreAt m p _ e x v
      rw [more_eq hd hp]
      unfold moreAt
      rw [ite_eq_left (hp.stop_sub e hx), ite_eq_left (hp.stop_sub e hx)]
  · have hl : R.law m p v x = φ x := (hφ.2 x hx).symm
    rcases k with (_ | h) | e
    · show N φ (none, x) = R.model.lowAt m p VLbar (R.law m p v x) x
        (fun h => R.model.countAt dens p Vbar (R.law m p v x) h x (ofMetric v)) (ofMetric v)
      rw [hl, hm, h2, funext h1]
    · show N φ (some h, x) = R.model.countAt dens p Vbar (R.law m p v x) h x (ofMetric v)
      rw [hl, hm, h1 h]
    · show R.more m p (N φ) φ (e, x) = R.moreAt m p (R.law m p v x) e x v
      rw [hl, more_eq hd hp]

/-- **A solution of the loop gives a behaviour that follows the rule**, and it consists of the
numbers of this behaviour.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `[Fintype H]`, `m`,
  `dens`, `p`, `Vbar`, `VLbar`: as in `loopStep`
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `u`: the counts of the metric and the further numbers, at each state (implicit)
* `hd`: the landings that count in the metric belong to states of a lower rank
* `hp`: so do those that count in the means
* `N`, `hN`: the counts of the metric that belong to each behaviour; they meet the equations of the
  metric
* `hu`: they solve the loop

The result is that the behaviour follows the rule, and an equality of numbers. -/
theorem follows_of_loop [Nonempty Ar] (hd : R.model.Lowers dens p) (hp : R.Lowers p)
    {N : (S → Ar → ℝ) → Option H × S → ℝ}
    (hN : ∀ φ, WideOpen.IsBehaviour φ → R.model.IsMetric m dens p Vbar VLbar φ (N φ))
    (hu : ∀ y, u y = R.loopStep m dens p Vbar VLbar y u) :
    R.FollowsBy m p N (R.law m p u) ∧
      join (N (R.law m p u)) (R.more m p (N (R.law m p u)) (R.law m p u)) = u := by
  have hb := isBehaviour_law (R := R) m p u
  have h1 : N (R.law m p u) = ofMetric u := by
    refine WideOpen.IsMetric.unique hd hb (hN _ hb) fun x => ⟨fun h => hu (.inl (some h), x), ?_⟩
    have h2 : (fun h => ofMetric u (some h, x)) = fun h => R.model.countAt dens p Vbar
        (R.law m p u x) h x (ofMetric u) := funext fun h => hu (.inl (some h), x)
    rw [h2]
    exact hu (.inl none, x)
  have h3 : R.more m p (N (R.law m p u)) (R.law m p u) = fun y => u (.inr y.1, y.2) := by
    refine (rankFix_unique (moreAt_local hd hp _ _) _ _ fun y => ?_).symm
    have h4 : join (N (R.law m p u)) (fun y => u (.inr y.1, y.2)) = u := funext fun y => by
      obtain ⟨o | e, x⟩ := y
      · exact congrFun h1 (o, x)
      · rfl
    rw [h4]
    exact hu (.inr y.1, y.2)
  have h5 : join (N (R.law m p u)) (R.more m p (N (R.law m p u)) (R.law m p u)) = u := by
    rw [h3]
    refine funext fun y => ?_
    obtain ⟨o | e, x⟩ := y
    · exact congrFun h1 (o, x)
    · rfl
  exact ⟨⟨hb, fun x _ => by rw [h5]⟩, h5⟩

/-- **Some behaviour follows the rule**, for each way to find the counts that meets the equations of
the metric.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `[Fintype H]`, `m`,
  `dens`, `p`, `Vbar`, `VLbar`: as in `loopStep`
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `hd`: the landings that count in the metric belong to states of a lower rank
* `hp`: so do those that count in the means
* `N`, `hN`: the counts of the metric that belong to each behaviour; they meet the equations of the
  metric

The result is the existence of such a behaviour. -/
theorem exists_followsBy [Nonempty Ar] (hd : R.model.Lowers dens p) (hp : R.Lowers p)
    {N : (S → Ar → ℝ) → Option H × S → ℝ}
    (hN : ∀ φ, WideOpen.IsBehaviour φ → R.model.IsMetric m dens p Vbar VLbar φ (N φ)) :
    ∃ φ, R.FollowsBy m p N φ :=
  ⟨_, (follows_of_loop hd hp hN (rankFix_eq (loopStep_local (m := m) (Vbar := Vbar) (VLbar := VLbar)
    hd hp) fun _ => 0)).1⟩

/-- **Two behaviours that follow the rule agree** wherever the model goes on.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `[Fintype H]`, `m`,
  `dens`, `p`, `Vbar`, `VLbar`: as in `loopStep`
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `x`, `hx`: a state where the model goes on
* `hd`: the landings that count in the metric belong to states of a lower rank
* `hp`: so do those that count in the means
* `N`, `hN`: the counts of the metric that belong to each behaviour; they meet the equations of the
  metric
* `φ`, `φ'`, `h`, `h'`: two behaviours of the robot that follow the rule

The result is an equality. -/
theorem followsBy_unique [Nonempty Ar] (hd : R.model.Lowers dens p) (hp : R.Lowers p)
    {N : (S → Ar → ℝ) → Option H × S → ℝ}
    (hN : ∀ φ, WideOpen.IsBehaviour φ → R.model.IsMetric m dens p Vbar VLbar φ (N φ))
    {φ φ' : S → Ar → ℝ} (h : R.FollowsBy m p N φ) (h' : R.FollowsBy m p N φ')
    (hx : x ∉ R.model.terminal) : φ x = φ' x := by
  have h1 := rankFix_unique (loopStep_local (m := m) (Vbar := Vbar) (VLbar := VLbar) hd hp)
    (fun _ => 0) _ (loop_of_follows hd hp hN h)
  have h2 := rankFix_unique (loopStep_local (m := m) (Vbar := Vbar) (VLbar := VLbar) hd hp)
    (fun _ => 0) _ (loop_of_follows hd hp hN h')
  rw [h.2 x hx, h'.2 x hx, h1, h2]

/-! ## On the continuum and on a grid -/

variable [Fintype A] {φ φ' : S → Ar → ℝ}

variable (R) in
/-- **All numbers of a behaviour on the continuum**: the counts of the metric and the further
numbers.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`: as in `WideRule` (all but the
  instance implicit)
* `R`: the rule
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype H]`: finitely many players
* `[Fintype A]`: finitely many actions of the players
* `m`: the parameters of the metric
* `Vbar`: the counts of the players where the model ends
* `VLbar`: the numbers of long-term power where the model ends
* `φ`: the robot's behaviour

The result is a real for each name of a number and each state. -/
noncomputable def numbers (m : MetricPar) (Vbar : H → S → ℝ) (VLbar : S → ℝ) (φ : S → Ar → ℝ) :
    (Option H ⊕ E) × S → ℝ :=
  join (R.model.numbers m Vbar VLbar φ) (R.more m id (R.model.numbers m Vbar VLbar φ) φ)

variable (R) in
/-- **The robot follows the rule on the continuum.**

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`: as in `WideRule` (all but the
  instance implicit)
* `R`: the rule
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype H]`: finitely many players
* `[Fintype A]`: finitely many actions of the players
* `m`: the parameters of the metric
* `Vbar`: the counts of the players where the model ends
* `VLbar`: the numbers of long-term power where the model ends
* `φ`: the robot's behaviour

The result is a proposition. -/
def Follows (m : MetricPar) (Vbar : H → S → ℝ) (VLbar : S → ℝ) (φ : S → Ar → ℝ) : Prop :=
  WideOpen.IsBehaviour φ ∧
    ∀ x ∉ R.model.terminal, φ x = R.law m id (R.numbers m Vbar VLbar φ) x

/-- **On the continuum some behaviour follows the rule.**

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`: as in `WideRule` (all but the
  instance implicit)
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `R`: the rule (implicit)
* `[Fintype H]`: finitely many players
* `m`: the parameters of the metric (implicit)
* `[Fintype A]`: finitely many actions of the players
* `hO`: the conditions on the model at each state
* `hR`: the numbers at a state read those at states of a lower rank only
* `hζ`: `ζ` is positive
* `Vbar`: the counts of the players where the model ends
* `VLbar`: the numbers of long-term power where the model ends

The result is the existence of such a behaviour. -/
theorem exists_follows [Nonempty Ar] (hO : R.model.Fits) (hR : R.Lowers id) (hζ : 0 < m.ζ)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) : ∃ φ, R.Follows m Vbar VLbar φ :=
  exists_followsBy (WideOpen.lowers hO hζ) hR fun _ hφ => WideOpen.isMetric_numbers hO hζ _ _ hφ

/-- **On the continuum only one behaviour follows the rule**, up to what the robot does where the
model ends.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`: as in `WideRule` (all but the
  instance implicit)
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `R`: the rule (implicit)
* `[Fintype H]`: finitely many players
* `m`: the parameters of the metric (implicit)
* `Vbar`: the counts of the players where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `x`, `hx`: a state where the model goes on
* `[Fintype A]`: finitely many actions of the players
* `φ`, `φ'`, `h`, `h'`: two behaviours of the robot that follow the rule
* `hO`: the conditions on the model at each state
* `hR`: the numbers at a state read those at states of a lower rank only
* `hζ`: `ζ` is positive

The result is an equality. -/
theorem follows_unique [Nonempty Ar] (hO : R.model.Fits) (hR : R.Lowers id) (hζ : 0 < m.ζ)
    (h : R.Follows m Vbar VLbar φ) (h' : R.Follows m Vbar VLbar φ') (hx : x ∉ R.model.terminal) :
    φ x = φ' x :=
  followsBy_unique (WideOpen.lowers hO hζ) hR
    (fun _ hφ => WideOpen.isMetric_numbers hO hζ Vbar VLbar hφ) h h' hx

variable [MeasurableSingletonClass Y] {r : SimpleFunc Y Y}

variable (R) in
/-- **All numbers of a behaviour on a grid**: the counts of the metric of the finite model that the
grid makes, and the further numbers, with means that read the next state at the point of the cell.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`: as in `WideRule` (all but the
  instance implicit)
* `R`: the rule
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype H]`: finitely many players
* `[Fintype A]`: finitely many actions of the players
* `m`: the parameters of the metric
* `r`: the grid
* `Vbar`: the counts of the players where the model ends
* `VLbar`: the numbers of long-term power where the model ends
* `φ`: the robot's behaviour

The result is a real for each name of a number and each state. -/
noncomputable def numbersOn (m : MetricPar) (r : SimpleFunc Y Y) (Vbar : H → S → ℝ)
    (VLbar : S → ℝ) (φ : S → Ar → ℝ) : (Option H ⊕ E) × S → ℝ :=
  join (R.model.numbersOn m r Vbar VLbar φ) (R.more m r (R.model.numbersOn m r Vbar VLbar φ) φ)

variable (R) in
/-- **The robot follows the rule on a grid.**

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`: as in `WideRule` (all but the
  instance implicit)
* `R`: the rule
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype H]`: finitely many players
* `[Fintype A]`: finitely many actions of the players
* `m`: the parameters of the metric
* `r`: the grid
* `Vbar`: the counts of the players where the model ends
* `VLbar`: the numbers of long-term power where the model ends
* `φ`: the robot's behaviour

The result is a proposition. -/
def FollowsOn (m : MetricPar) (r : SimpleFunc Y Y) (Vbar : H → S → ℝ) (VLbar : S → ℝ)
    (φ : S → Ar → ℝ) : Prop :=
  WideOpen.IsBehaviour φ ∧
    ∀ x ∉ R.model.terminal, φ x = R.law m r (R.numbersOn m r Vbar VLbar φ) x

omit [Fintype H] [Fintype A] [Fintype Ar] [MeasurableSingletonClass Y] in
/-- On a grid that keeps the rank the numbers read those at states of a lower rank only, if they do
so on the continuum.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`: as in `WideRule` (all but the
  instance implicit)
* `R`: the rule (implicit)
* `r`: the grid (implicit)
* `hR`: the numbers at a state read those at states of a lower rank only
* `hr`: the grid keeps the rank: a landing and the point of its cell lead to states with the same
  rank

The result is the list of these conditions. -/
theorem Lowers.on (hR : R.Lowers id) (hr : R.model.Keeps r) : R.Lowers r :=
  ⟨hR.stop_sub, fun i x hx z hz => hR.dens_zero i x hx z (hz.trans (hr x z).le)⟩

/-- **On a grid that keeps the rank some behaviour follows the rule.**

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `[Fintype H]`, `m`,
  `[Fintype A]`, `hO`, `hR`, `hζ`, `Vbar`, `VLbar`: as in `exists_follows`
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `[MeasurableSingletonClass Y]`: single landings are measurable
* `r`: the grid (implicit)
* `hp`: `p₀` is positive
* `hr`: the grid keeps the rank: a landing and the point of its cell lead to states with the same
  rank

The result is the existence of such a behaviour. -/
theorem exists_followsOn [Nonempty Ar] (hO : R.model.Fits) (hR : R.Lowers id) (hζ : 0 < m.ζ)
    (hp : 0 < m.p₀) (hr : R.model.Keeps r) (Vbar : H → S → ℝ) (VLbar : S → ℝ) :
    ∃ φ, R.FollowsOn m r Vbar VLbar φ :=
  exists_followsBy (WideOpen.lowersOn hO hζ hr) (hR.on hr)
    fun _ hφ => WideOpen.isMetric_numbersOn hO hζ hp hr _ _ hφ

/-- **On a grid that keeps the rank only one behaviour follows the rule**, up to what the robot does
where the model ends.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `[Fintype H]`, `m`,
  `Vbar`, `VLbar`, `x`, `[Fintype A]`, `φ`, `φ'`, `hO`, `hR`, `hζ`, `hx`: as in `follows_unique`
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `[MeasurableSingletonClass Y]`: single landings are measurable
* `r`: the grid (implicit)
* `hp`: `p₀` is positive
* `hr`: the grid keeps the rank: a landing and the point of its cell lead to states with the same
  rank
* `h`, `h'`: two behaviours of the robot that follow the rule

The result is an equality. -/
theorem followsOn_unique [Nonempty Ar] (hO : R.model.Fits) (hR : R.Lowers id) (hζ : 0 < m.ζ)
    (hp : 0 < m.p₀) (hr : R.model.Keeps r) (h : R.FollowsOn m r Vbar VLbar φ)
    (h' : R.FollowsOn m r Vbar VLbar φ') (hx : x ∉ R.model.terminal) : φ x = φ' x :=
  followsBy_unique (WideOpen.lowersOn hO hζ hr) (hR.on hr)
    (fun _ hφ => WideOpen.isMetric_numbersOn hO hζ hp hr Vbar VLbar hφ) h h' hx

omit [MeasurableSingletonClass Y] in
/-- The numbers of the behaviour that follows the rule on the continuum solve the loop.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `[Fintype Ar]`,
  `[Fintype H]`, `m`, `Vbar`, `VLbar`, `[Fintype A]`, `φ`, `h`, `hO`, `hR`, `hζ`: as in
  `follows_unique`
* `y`: the name of a number, and the state

The result is an equality. -/
theorem Follows.loop (h : R.Follows m Vbar VLbar φ) (hO : R.model.Fits) (hR : R.Lowers id)
    (hζ : 0 < m.ζ) (y : (Option H ⊕ E) × S) : R.numbers m Vbar VLbar φ y =
      R.loopStep m (R.model.densAt m) id Vbar VLbar y (R.numbers m Vbar VLbar φ) :=
  loop_of_follows (WideOpen.lowers hO hζ) hR
    (fun _ hφ => WideOpen.isMetric_numbers hO hζ Vbar VLbar hφ) h y

/-- The numbers of the behaviour that follows the rule on a grid solve the loop of the grid.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `[Fintype Ar]`,
  `[Fintype H]`, `m`, `Vbar`, `VLbar`, `[Fintype A]`, `φ`, `hO`, `hR`, `hζ`: as in `follows_unique`
* `[MeasurableSingletonClass Y]`: single landings are measurable
* `r`: the grid (implicit)
* `h`: it follows the rule
* `hp`: `p₀` is positive
* `hr`: the grid keeps the rank: a landing and the point of its cell lead to states with the same
  rank
* `y`: the name of a number, and the state

The result is an equality. -/
theorem FollowsOn.loop (h : R.FollowsOn m r Vbar VLbar φ) (hO : R.model.Fits) (hR : R.Lowers id)
    (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hr : R.model.Keeps r) (y : (Option H ⊕ E) × S) :
    R.numbersOn m r Vbar VLbar φ y =
      R.loopStep m (R.model.densOn m r) r Vbar VLbar y (R.numbersOn m r Vbar VLbar φ) :=
  loop_of_follows (WideOpen.lowersOn hO hζ hr) (hR.on hr)
    (fun _ hφ => WideOpen.isMetric_numbersOn hO hζ hp hr Vbar VLbar hφ) h y

end WideRule

end SafeAgents

import Trial.Power.WideGridLow

/-!
# A robot that follows its own soft rule where the states fill a continuum

What a person can reach depends on what the robot does, and the robot's soft rule depends on what
the persons can reach. `Trial/Power/WideModel.lean` takes the behaviour of the robot as given. Here
the chances of the persons are given for each action of the robot (`WideOpen`), any behaviour `φ` of
the robot then makes a model of them (`WideOpen.under`), and the question is for which `φ` the
robot does what the soft rule for the metric of that model says (`WideOpen.Follows`).

**Exactly one behaviour does so** on the states where the model goes on (`exists_follows`,
`follows_unique`), and the same holds on every grid that keeps the rank (`exists_followsOn`,
`followsOn_unique`). The reason is the same as for finitely many states: the rule at a state reads
the counts of powerlessness after the move only, and those belong to states of a lower rank.

Both cases are one lemma. `dens q h x z` stands for what a landing of the player `h` at `z` adds per
volume if the robot acts at `x` with the probabilities `q`, and `p z` is the landing after which the
values for `z` are read: `z` itself on the continuum, the point of the cell of `z` on a grid.
`Trial/Power/WideOwnRule.lean` shows that the behaviours on ever finer grids tend to that on the
continuum, and `Trial/Power/WideKeep.lean` is an example.
-/

namespace SafeAgents

open MeasureTheory WideGrid

/-- **A model on a continuum of states for any behaviour of the robot**: the same data as
`WideModel`, but the persons' chances are given for each action of the robot, and there is no
behaviour of the robot.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideModel`

The result is a type; its fields are the data. -/
structure WideOpen (H A Ar J S Y : Type) [MeasurableSpace Y] where
  /-- the states where the model ends -/
  terminal : Set S
  /-- the border: the states where the robot's behaviour may jump from one value to another -/
  border : Set S
  /-- `next x y`: the state where the play goes on after the landing `y` from `x` -/
  next : S → Y → S
  /-- `vol x`: the volume of a set of landings, seen from the state `x` -/
  vol : S → Measure Y
  /-- the weight of an action of a player -/
  actW : H → A → ℝ
  /-- the number of persons a player stands for -/
  humans : H → ℝ
  /-- the chance per volume of the player `h` to take the action `a` (or none) and land at `y`, with
  the way `j` to aim, if the robot takes `b` at `x`: `aimIf h a j b x y` -/
  aimIf : H → Option A → J → Ar → S → Y → ℝ
  /-- the chance per volume to land at `y` if nobody aims and the robot takes `b` at `x` -/
  move : Ar → S → Y → ℝ
  /-- how long the move takes -/
  dur : Ar → S → Y → ℝ
  /-- a number that every move lowers -/
  rank : S → ℕ

namespace WideOpen

variable {H A Ar J S Y : Type} [MeasurableSpace Y] (O : WideOpen H A Ar J S Y) [Fintype Ar]

/-- **A behaviour of the robot**: probabilities of its actions at each state.

* `Ar`: the robot's actions (implicit)
* `S`: the states (implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `φ`: the robot's behaviour

The result is a proposition, the conjunction of the fields. -/
structure IsBehaviour (φ : S → Ar → ℝ) : Prop where
  /-- probabilities are not negative -/
  nonneg : ∀ x b, 0 ≤ φ x b
  /-- they add up to 1 -/
  sum_one : ∀ x, ∑ b, φ x b = 1

/-- **The model that a behaviour of the robot makes**: the chance of a person is the mean of those
for the single actions of the robot.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `O`: the model without a behaviour of the robot
* `[Fintype Ar]`: finitely many actions of the robot
* `φ`: the robot's behaviour

The result is a model. -/
noncomputable def under (φ : S → Ar → ℝ) : WideModel H A Ar J S Y where
  terminal := O.terminal
  border := O.border
  next := O.next
  vol := O.vol
  actW := O.actW
  humans := O.humans
  aim h a j x y := ∑ b, φ x b * O.aimIf h a j b x y
  move := O.move
  dur := O.dur
  robot := φ
  rank := O.rank

/-- **The conditions at each single state**, for whatever the robot does.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `O`: the model without a behaviour of the robot
* `[Fintype Ar]`: finitely many actions of the robot

The result is a proposition. -/
def Fits : Prop := ∀ φ : S → Ar → ℝ, IsBehaviour φ → (O.under φ).Fits

/-! ## The loop, for the continuum and for a grid at once -/

open Classical in
/-- The mean count of powerlessness after an action of the robot, from given counts at the next
states. Where the model ends nothing is to be decided, and the number is 1.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `O`: the model without a behaviour of the robot
* `p`: the point at which the counts are read for a landing
* `u`: the counts at the next states: those of the players and those of powerlessness
* `x`: the state
* `b`: the robot's action

The result is a real. -/
noncomputable def meanAt (p : Y → Y) (u : Option H × S → ℝ) (x : S) (b : Ar) : ℝ :=
  if x ∈ O.terminal then 1 else ∫ z, O.move b x z * u (none, O.next x (p z)) ∂O.vol x

/-- **The soft rule for given counts of powerlessness** after the move. Where the model ends nothing
is to be decided, and all actions have the same probability.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `O`: the model without a behaviour of the robot
* `[Fintype Ar]`: finitely many actions of the robot
* `m`: the parameters of the metric
* `p`: the point at which the counts are read for a landing
* `u`: the counts at the next states: those of the players and those of powerlessness
* `x`: the state
* `b`: the robot's action

The result is a real. -/
noncomputable def ruleFor (m : MetricPar) (p : Y → Y) (u : Option H × S → ℝ) (x : S) (b : Ar) : ℝ :=
  softRule Finset.univ m.β (fun b => levelL m.η (O.meanAt p u x b)) b

open Classical in
/-- The count of a player at a state, from the counts at the next states.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `O`: the model without a behaviour of the robot
* `dens`: what a landing of each player adds per volume
* `p`: the point at which the counts are read for a landing
* `Vbar`: the counts where the model ends
* `q`: the probabilities of the robot's actions
* `h`: the player
* `x`: the state
* `u`: the counts at the next states: those of the players and those of powerlessness

The result is a real. -/
noncomputable def countAt (dens : (Ar → ℝ) → H → S → Y → ℝ) (p : Y → Y) (Vbar : H → S → ℝ)
    (q : Ar → ℝ) (h : H) (x : S) (u : Option H × S → ℝ) : ℝ :=
  if x ∈ O.terminal then Vbar h x else 1 + ∫ z, dens q h x z * u (some h, O.next x (p z)) ∂O.vol x

/-- The lack of power for given counts of the players.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `O`: the model without a behaviour of the robot
* `[Fintype H]`: finitely many players
* `m`: the parameters of the metric
* `v`: the counts of the players now

The result is a real. -/
noncomputable def lowFor [Fintype H] (m : MetricPar) (v : H → ℝ) : ℝ :=
  (2 : ℝ) ^ (-(m.η * levelP m.ξ O.humans fun h => levelI m.ζ (v h)))

open Classical in
/-- The count of powerlessness at a state, from the counts of the players there and the counts of
powerlessness at the next states.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `O`: the model without a behaviour of the robot
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype H]`: finitely many players
* `m`: the parameters of the metric
* `p`: the point at which the counts are read for a landing
* `VLbar`: the numbers of long-term power where the model ends
* `q`: the probabilities of the robot's actions
* `x`: the state
* `v`: the counts of the players now
* `u`: the counts at the next states: those of the players and those of powerlessness

The result is a real. -/
noncomputable def lowAt [Fintype H] (m : MetricPar) (p : Y → Y) (VLbar : S → ℝ) (q : Ar → ℝ) (x : S)
    (v : H → ℝ) (u : Option H × S → ℝ) : ℝ :=
  if x ∈ O.terminal then VLbar x else ∑ b, q b * ∫ z, O.move b x z *
    (stayExp m.ωr (O.dur b x (p z)) * O.lowFor m v +
      expFactor m.ωr (O.dur b x (p z)) * u (none, O.next x (p z))) ∂O.vol x

/-- **`u` is the metric for the behaviour `φ`**: `u (some h, x)` is the count of the player `h` at
`x`, and `u (none, x)` the count of powerlessness.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `O`: the model without a behaviour of the robot
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype H]`: finitely many players
* `m`: the parameters of the metric
* `dens`: what a landing of each player adds per volume
* `p`: the point at which the counts are read for a landing
* `Vbar`: the counts where the model ends
* `VLbar`: the numbers of long-term power where the model ends
* `φ`: the robot's behaviour
* `u`: the counts of all states

The result is a proposition. -/
def IsMetric [Fintype H] (m : MetricPar) (dens : (Ar → ℝ) → H → S → Y → ℝ) (p : Y → Y)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) (φ : S → Ar → ℝ) (u : Option H × S → ℝ) : Prop :=
  ∀ x, (∀ h, u (some h, x) = O.countAt dens p Vbar (φ x) h x u) ∧
    u (none, x) = O.lowAt m p VLbar (φ x) x (fun h => u (some h, x)) u

/-- One step of the counts under a behaviour of the robot.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `O`: the model without a behaviour of the robot
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype H]`: finitely many players
* `m`: the parameters of the metric
* `dens`: what a landing of each player adds per volume
* `p`: the point at which the counts are read for a landing
* `Vbar`: the counts where the model ends
* `VLbar`: the numbers of long-term power where the model ends
* `φ`: the robot's behaviour

The result is a real, for a name of a count with a state, and for the counts of all states. -/
noncomputable def metricStep [Fintype H] (m : MetricPar) (dens : (Ar → ℝ) → H → S → Y → ℝ)
    (p : Y → Y) (Vbar : H → S → ℝ) (VLbar : S → ℝ) (φ : S → Ar → ℝ) :
    Option H × S → (Option H × S → ℝ) → ℝ
  | (some h, x), u => O.countAt dens p Vbar (φ x) h x u
  | (none, x), u => O.lowAt m p VLbar (φ x) x (fun h => O.countAt dens p Vbar (φ x) h x u) u

/-- One step of the counts for a robot that follows the soft rule for these counts.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `O`: the model without a behaviour of the robot
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype H]`: finitely many players
* `m`: the parameters of the metric
* `dens`: what a landing of each player adds per volume
* `p`: the point at which the counts are read for a landing
* `Vbar`: the counts where the model ends
* `VLbar`: the numbers of long-term power where the model ends

* `y`: the name of a count, and the state
* `u`: the counts of all states

The result is a real. -/
noncomputable def loopStep [Fintype H] (m : MetricPar) (dens : (Ar → ℝ) → H → S → Y → ℝ)
    (p : Y → Y) (Vbar : H → S → ℝ) (VLbar : S → ℝ) (y : Option H × S) (u : Option H × S → ℝ) : ℝ :=
  O.metricStep m dens p Vbar VLbar (O.ruleFor m p u) y u

/-- The landings that count belong to states of a lower rank.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[Fintype Ar]`, `dens`, `p`: as in
  `IsMetric`

The result is a proposition, the conjunction of the fields. -/
structure Lowers (dens : (Ar → ℝ) → H → S → Y → ℝ) (p : Y → Y) : Prop where
  /-- what a landing of a player adds -/
  dens_zero : ∀ q : Ar → ℝ, (∀ b, 0 ≤ q b) → ∑ b, q b = 1 → ∀ h, ∀ x ∉ O.terminal, ∀ z,
    O.rank x ≤ O.rank (O.next x (p z)) → dens q h x z = 0
  /-- the chance per volume to land if nobody aims -/
  move_zero : ∀ b, ∀ x ∉ O.terminal, ∀ z, O.rank x ≤ O.rank (O.next x (p z)) → O.move b x z = 0

variable {O} {m : MetricPar} {dens : (Ar → ℝ) → H → S → Y → ℝ} {p : Y → Y} {Vbar : H → S → ℝ}
  {VLbar : S → ℝ} {u u' : Option H × S → ℝ} {x : S}

/-- The soft rule is a behaviour.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `m`, `p`, `u`: as in `ruleFor`
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one

The result is a behaviour of the robot. -/
theorem isBehaviour_ruleFor [Nonempty Ar] (m : MetricPar) (p : Y → Y) (u : Option H × S → ℝ) :
    IsBehaviour (O.ruleFor m p u) :=
  ⟨fun _ b => softRule_nonneg _ _ _ b, fun _ => softRule_sum Finset.univ_nonempty _ _⟩

/-- The soft rule at a state reads the counts at states of a lower rank only.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[Fintype Ar]`, `m`, `p`, `u`, `x`: as
  in `ruleFor`
* `dens`: what a landing of each player adds per volume (implicit)
* `u'`, `hu`: two families of counts that agree at states of a lower rank
* `hd`: the landings that count belong to states of a lower rank

The result is an equality. -/
theorem ruleFor_congr (hd : O.Lowers dens p)
    (hu : ∀ y : Option H × S, O.rank y.2 < O.rank x → u y = u' y) :
    O.ruleFor m p u x = O.ruleFor m p u' x := by
  unfold ruleFor meanAt
  split_ifs with hx
  · rfl
  · refine funext fun b => congrArg (softRule Finset.univ m.β · b) (funext fun b => ?_)
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    show O.move b x z * u (none, O.next x (p z)) = O.move b x z * u' (none, O.next x (p z))
    rcases lt_or_ge (O.rank (O.next x (p z))) (O.rank x) with hz | hz
    · rw [hu (none, O.next x (p z)) hz]
    · rw [hd.move_zero b x hx z hz, zero_mul, zero_mul]

/-- The count at a state reads the counts at states of a lower rank only.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `O`: the model without a behaviour of the robot (implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `dens`: what a landing of each player adds per volume (implicit)
* `p`: the point at which the counts are read for a landing (implicit)
* `Vbar`: the counts where the model ends (implicit)
* `u`, `u'`, `hu`: two families of counts that agree at states of a lower rank
* `x`: the state (implicit)
* `hd`: the landings that count belong to states of a lower rank
* `q`, `h0`, `h1`: probabilities of the robot's actions
* `h`: the player

The result is an equality. -/
theorem countAt_congr (hd : O.Lowers dens p) {q : Ar → ℝ} (h0 : ∀ b, 0 ≤ q b)
    (h1 : ∑ b, q b = 1) (h : H)
    (hu : ∀ y : Option H × S, O.rank y.2 < O.rank x → u y = u' y) :
    O.countAt dens p Vbar q h x u = O.countAt dens p Vbar q h x u' := by
  unfold countAt
  split_ifs with hx
  · rfl
  · congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    show dens q h x z * u (some h, O.next x (p z)) = dens q h x z * u' (some h, O.next x (p z))
    rcases lt_or_ge (O.rank (O.next x (p z))) (O.rank x) with hz | hz
    · rw [hu (some h, O.next x (p z)) hz]
    · rw [hd.dens_zero q h0 h1 h x hx z hz, zero_mul, zero_mul]

variable [Fintype H]

/-- The count of powerlessness at a state reads the counts at states of a lower rank only.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[Fintype Ar]`, `m`, `p`, `VLbar`, `u`,
  `x`, `[Fintype H]`, `q`, `v`: as in `lowAt`
* `dens`: what a landing of each player adds per volume (implicit)
* `u'`, `hu`: two families of counts that agree at states of a lower rank
* `hd`: the landings that count belong to states of a lower rank

The result is an equality. -/
theorem lowAt_congr (hd : O.Lowers dens p) (q : Ar → ℝ) (v : H → ℝ)
    (hu : ∀ y : Option H × S, O.rank y.2 < O.rank x → u y = u' y) :
    O.lowAt m p VLbar q x v u = O.lowAt m p VLbar q x v u' := by
  unfold lowAt
  split_ifs with hx
  · rfl
  · refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    show O.move b x z * (_ + _ * u (none, O.next x (p z))) =
      O.move b x z * (_ + _ * u' (none, O.next x (p z)))
    rcases lt_or_ge (O.rank (O.next x (p z))) (O.rank x) with hz | hz
    · rw [hu (none, O.next x (p z)) hz]
    · rw [hd.move_zero b x hx z hz, zero_mul, zero_mul]

/-- **A behaviour has at most one metric.**

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[Fintype Ar]`, `m`, `dens`, `p`,
  `Vbar`, `VLbar`, `u`, `[Fintype H]`, `φ`: as in `IsMetric`
* `u'`, `h'`: another one
* `hd`: the landings that count belong to states of a lower rank
* `hφ`: the robot's behaviour: probabilities of its actions at each state
* `h`: a metric of this behaviour

The result is an equality of functions. -/
theorem IsMetric.unique (hd : O.Lowers dens p) {φ : S → Ar → ℝ} (hφ : IsBehaviour φ)
    (h : O.IsMetric m dens p Vbar VLbar φ u) (h' : O.IsMetric m dens p Vbar VLbar φ u') :
    u = u' := by
  suffices key : ∀ (n : ℕ) (x : S), O.rank x = n → ∀ o, u (o, x) = u' (o, x) from
    funext fun y => key _ y.2 rfl y.1
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx
    have hu : ∀ y : Option H × S, O.rank y.2 < O.rank x → u y = u' y := fun y hy =>
      ih _ (hx ▸ hy) y.2 rfl y.1
    have h1 : ∀ h, u (some h, x) = u' (some h, x) := fun i => by
      rw [(h x).1 i, (h' x).1 i, countAt_congr hd (hφ.nonneg x) (hφ.sum_one x) i hu]
    intro o
    cases o with
    | some i => exact h1 i
    | none =>
      rw [(h x).2, (h' x).2, lowAt_congr hd _ _ hu, funext h1]

/-- One step of the loop reads the counts at states of a lower rank only.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `O`: the model without a behaviour of the robot (implicit)
* `m`: the parameters of the metric (implicit)
* `dens`: what a landing of each player adds per volume (implicit)
* `p`: the point at which the counts are read for a landing (implicit)
* `Vbar`: the counts where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `[Fintype H]`: finitely many players
* `hd`: the landings that count belong to states of a lower rank

The result is that the step reads lower ranks only. -/
theorem loopStep_local [Nonempty Ar] (hd : O.Lowers dens p) :
    RankLocal (fun y : Option H × S => O.rank y.2) (O.loopStep m dens p Vbar VLbar) := by
  rintro ⟨o, x⟩ v v' hv
  have h1 := isBehaviour_ruleFor (O := O) m p v'
  have h2 : ∀ h, O.countAt dens p Vbar (O.ruleFor m p v x) h x v =
      O.countAt dens p Vbar (O.ruleFor m p v' x) h x v' := fun h => by
    rw [ruleFor_congr hd hv, countAt_congr hd (h1.nonneg x) (h1.sum_one x) h hv]
  cases o with
  | some h => exact h2 h
  | none =>
    show O.lowAt m p VLbar (O.ruleFor m p v x) x (fun h => O.countAt dens p Vbar
      (O.ruleFor m p v x) h x v) v = _
    rw [funext h2, ruleFor_congr hd hv, lowAt_congr hd _ _ hv]
    rfl

/-- **The loop has a solution**: a behaviour and its metric such that the behaviour is the soft rule
for the metric.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `dens`, `p`, `[Fintype H]`, `hd`, `m`,
  `Vbar`, `VLbar`: as in `loopStep_local`
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one

The result is a solution of the loop. -/
theorem exists_loop [Nonempty Ar] (hd : O.Lowers dens p) (m : MetricPar) (Vbar : H → S → ℝ)
    (VLbar : S → ℝ) : ∃ u : Option H × S → ℝ, (∀ y, u y = O.loopStep m dens p Vbar VLbar y u) ∧
      O.IsMetric m dens p Vbar VLbar (O.ruleFor m p u) u := by
  have h1 := rankFix_eq (loopStep_local (m := m) (Vbar := Vbar) (VLbar := VLbar) hd) 0
  set u := rankFix (fun y : Option H × S => O.rank y.2) (O.loopStep m dens p Vbar VLbar) 0
  have h2 : ∀ x h, u (some h, x) = O.countAt dens p Vbar (O.ruleFor m p u x) h x u :=
    fun x h => h1 (some h, x)
  refine ⟨u, h1, fun x => ⟨h2 x, (h1 (none, x)).trans ?_⟩⟩
  show O.lowAt m p VLbar _ x (fun h => O.countAt dens p Vbar (O.ruleFor m p u x) h x u) u = _
  rw [← funext (h2 x)]

/-- If a behaviour agrees with the soft rule for its own metric wherever the model goes on, then its
metric solves the loop.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[Fintype Ar]`, `m`, `dens`, `p`,
  `Vbar`, `VLbar`, `u`, `[Fintype H]`, `φ`: as in `IsMetric`
* `h`: a metric of this behaviour
* `hφ`: the robot's behaviour; it is the soft rule for `u` where the model goes on
* `y`: the player, or none for powerlessness, and the state

The result is an equality. -/
theorem IsMetric.loop {φ : S → Ar → ℝ} (h : O.IsMetric m dens p Vbar VLbar φ u)
    (hφ : ∀ x ∉ O.terminal, φ x = O.ruleFor m p u x) (y : Option H × S) :
    u y = O.loopStep m dens p Vbar VLbar y u := by
  have h1 : ∀ x h, O.countAt dens p Vbar (φ x) h x u =
      O.countAt dens p Vbar (O.ruleFor m p u x) h x u := fun x h => by
    by_cases hx : x ∈ O.terminal
    · unfold countAt
      rw [ite_eq_left hx, ite_eq_left hx]
    · rw [hφ x hx]
  obtain ⟨o, x⟩ := y
  cases o with
  | some i => exact ((h x).1 i).trans (h1 x i)
  | none =>
    refine (h x).2.trans ?_
    show _ = O.lowAt m p VLbar _ x (fun h => O.countAt dens p Vbar (O.ruleFor m p u x) h x u) u
    rw [← funext (h1 x), ← funext (h x).1]
    by_cases hx : x ∈ O.terminal
    · unfold lowAt
      rw [ite_eq_left hx, ite_eq_left hx]
    · rw [hφ x hx]

/-- **The loop has one solution only.**

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `m`, `dens`, `p`, `Vbar`, `VLbar`, `u`,
  `[Fintype H]`: as in `IsMetric`
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `u'`, `h'`: another one
* `hd`: the landings that count belong to states of a lower rank
* `h`: a solution of the loop

The result is an equality of functions. -/
theorem loop_unique [Nonempty Ar] (hd : O.Lowers dens p)
    (h : ∀ y, u y = O.loopStep m dens p Vbar VLbar y u)
    (h' : ∀ y, u' y = O.loopStep m dens p Vbar VLbar y u') : u = u' := by
  rw [rankFix_unique (loopStep_local (m := m) (Vbar := Vbar) (VLbar := VLbar) hd) 0 u h,
    rankFix_unique (loopStep_local (m := m) (Vbar := Vbar) (VLbar := VLbar) hd) 0 u' h']

/-! ## The continuum -/

variable [Fintype A] {φ φ' : S → Ar → ℝ}

variable (O) in
omit [Fintype H] in
/-- What a landing of the player `h` at `z` adds per volume if the robot acts at `x` with the
probabilities `q`.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `O`: the model without a behaviour of the robot
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype A]`: finitely many own actions
* `m`: the parameters of the metric
* `q`: the probabilities of the robot's actions
* `h`: the player
* `x`: the state
* `z`: the landing

The result is a real. -/
noncomputable def densAt (m : MetricPar) (q : Ar → ℝ) (h : H) (x : S)
    (z : Y) : ℝ :=
  (O.under fun _ => q).countDens m h x z

variable (O) in
/-- The numbers of the metric for a behaviour of the robot: the counts of the players and the count
of powerlessness.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `O`: the model without a behaviour of the robot
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype H]`: finitely many players
* `[Fintype A]`: finitely many own actions
* `m`: the parameters of the metric
* `Vbar`: the counts where the model ends
* `VLbar`: the numbers of long-term power where the model ends
* `φ`: the robot's behaviour

The result is a real for each pair of a player (or none) and a state. -/
noncomputable def numbers (m : MetricPar) (Vbar : H → S → ℝ) (VLbar : S → ℝ) (φ : S → Ar → ℝ) :
    Option H × S → ℝ
  | (some h, x) => (O.under φ).wideV m Vbar h x
  | (none, x) => (O.under φ).wideVL m Vbar VLbar x

variable (O) in
/-- **The robot follows the soft rule of its own metric**: wherever the model goes on it does what
the soft rule for the metric of the model says that its behaviour makes.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `O`: the model without a behaviour of the robot
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype H]`: finitely many players
* `[Fintype A]`: finitely many own actions
* `m`: the parameters of the metric
* `Vbar`: the counts where the model ends
* `VLbar`: the numbers of long-term power where the model ends
* `φ`: the robot's behaviour

The result is a proposition. -/
def Follows (m : MetricPar) (Vbar : H → S → ℝ) (VLbar : S → ℝ) (φ : S → Ar → ℝ) : Prop :=
  IsBehaviour φ ∧ ∀ x ∉ O.terminal, ∀ b, φ x b = (O.under φ).widePi m Vbar VLbar x b

omit [MeasurableSpace Y] [Fintype H] [Fintype A] in
/-- If the robot takes one action only, that is a behaviour.

* `Ar`, `S`, `[Fintype Ar]`, `b`: as in `ruleFor`
* `[DecidableEq Ar]`: equality of actions is decidable

The result is a behaviour of the robot. -/
theorem isBehaviour_single [DecidableEq Ar] (b : Ar) :
    IsBehaviour fun (_ : S) b' => if b' = b then (1 : ℝ) else 0 :=
  ⟨fun _ b' => by split_ifs; exacts [zero_le_one, le_rfl], fun _ => by
    rw [Finset.sum_ite_eq' Finset.univ b fun _ => (1 : ℝ), ite_eq_left (Finset.mem_univ b)]⟩

omit [Fintype H] in
/-- On the continuum the landings that count belong to states of a lower rank.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `O`: the model without a behaviour of the robot (implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `m`: the parameters of the metric (implicit)
* `[Fintype A]`: finitely many own actions
* `hO`: the conditions at each state, whatever the robot does
* `hζ`: `ζ` is positive

The result is that the landings lower the rank. -/
theorem lowers (hO : O.Fits) (hζ : 0 < m.ζ) : O.Lowers (O.densAt m) id := by
  classical
  exact ⟨fun q h0 h1 h x hx z hz => WideModel.countDens_eq_zero
    (hO _ ⟨fun _ => h0, fun _ => h1⟩) hζ h hx hz,
    fun b x hx z hz => (hO _ (isBehaviour_single b)).move_rank b x hx z hz⟩

/-- The numbers of the metric are the metric in the sense of the loop.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[Fintype Ar]`, `m`, `[Fintype H]`,
  `[Fintype A]`, `φ`, `Vbar`, `VLbar`: as in `numbers`
* `hO`: the conditions at each state, whatever the robot does
* `hζ`: `ζ` is positive
* `hφ`: the robot's behaviour: probabilities of its actions at each state

The result is the metric in the sense of `IsMetric`. -/
theorem isMetric_numbers (hO : O.Fits) (hζ : 0 < m.ζ) (Vbar : H → S → ℝ) (VLbar : S → ℝ)
    (hφ : IsBehaviour φ) :
    O.IsMetric m (O.densAt m) id Vbar VLbar φ (O.numbers m Vbar VLbar φ) := fun x =>
  ⟨fun h => WideModel.wideV_eq (hO φ hφ) hζ Vbar h x,
    WideModel.wideVL_eq (hO φ hφ) Vbar VLbar x⟩

/-- The rule of the loop is the soft rule of the metric.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[Fintype Ar]`, `m`, `Vbar`, `VLbar`,
  `[Fintype H]`, `[Fintype A]`, `φ`: as in `numbers`
* `x`: the state (implicit)
* `hx`: the model goes on there

The result is an equality. -/
theorem ruleFor_numbers (hx : x ∉ O.terminal) :
    O.ruleFor m id (O.numbers m Vbar VLbar φ) x = (O.under φ).widePi m Vbar VLbar x := by
  unfold ruleFor meanAt
  simp only [hx, ite_false]
  rfl

/-- What the robot follows, in the words of the loop.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[Fintype Ar]`: as in `numbers`
* `m`, `Vbar`, `VLbar`, `[Fintype H]`, `[Fintype A]`, `φ`: as in `numbers`, too

The result is an equivalence. -/
theorem follows_iff : O.Follows m Vbar VLbar φ ↔ IsBehaviour φ ∧
    ∀ x ∉ O.terminal, φ x = O.ruleFor m id (O.numbers m Vbar VLbar φ) x :=
  and_congr_right fun _ => forall₂_congr fun x hx => by rw [ruleFor_numbers hx, funext_iff]

/-- **Some behaviour of the robot follows the soft rule of its own metric.**

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `O`: the model without a behaviour of the robot (implicit)
* `m`: the parameters of the metric (implicit)
* `[Fintype H]`: finitely many players
* `[Fintype A]`: finitely many own actions
* `hO`: the conditions at each state, whatever the robot does
* `hζ`: `ζ` is positive
* `Vbar`: the counts where the model ends
* `VLbar`: the numbers of long-term power where the model ends

The result is the existence of such a behaviour. -/
theorem exists_follows [Nonempty Ar] (hO : O.Fits) (hζ : 0 < m.ζ) (Vbar : H → S → ℝ)
    (VLbar : S → ℝ) : ∃ φ, O.Follows m Vbar VLbar φ := by
  obtain ⟨u, -, h2⟩ := exists_loop (lowers hO hζ) m Vbar VLbar
  have h3 := isBehaviour_ruleFor (O := O) m id u
  refine ⟨_, follows_iff.2 ⟨h3, fun x _ => ?_⟩⟩
  rw [← h2.unique (lowers hO hζ) h3 (isMetric_numbers hO hζ Vbar VLbar h3)]

/-- The metric of a behaviour that follows its own rule solves the loop.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[Fintype Ar]`, `m`, `Vbar`, `VLbar`,
  `[Fintype H]`, `[Fintype A]`, `hO`, `hζ`: as in `exists_follows`
* `φ`: the robot's behaviour (implicit)
* `h`: it follows the soft rule of its own metric
* `y`: the player, or none for powerlessness, and the state

The result is an equality. -/
theorem Follows.loop (h : O.Follows m Vbar VLbar φ) (hO : O.Fits) (hζ : 0 < m.ζ)
    (y : Option H × S) : O.numbers m Vbar VLbar φ y =
      O.loopStep m (O.densAt m) id Vbar VLbar y (O.numbers m Vbar VLbar φ) :=
  (isMetric_numbers hO hζ Vbar VLbar h.1).loop (follows_iff.1 h).2 y

/-- **All behaviours that do so have the same metric.**

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `m`, `Vbar`, `VLbar`, `[Fintype H]`,
  `[Fintype A]`, `hO`, `hζ`: as in `exists_follows`
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `φ`: the robot's behaviour (implicit)
* `φ'`, `h'`: another such behaviour
* `h`: it follows the soft rule of its own metric

The result is an equality of functions. -/
theorem numbers_unique [Nonempty Ar] (hO : O.Fits) (hζ : 0 < m.ζ) (h : O.Follows m Vbar VLbar φ)
    (h' : O.Follows m Vbar VLbar φ') :
    O.numbers m Vbar VLbar φ = O.numbers m Vbar VLbar φ' :=
  loop_unique (lowers hO hζ) (h.loop hO hζ) (h'.loop hO hζ)

/-- **They are the same behaviour** on the states where the model goes on.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `m`, `Vbar`, `VLbar`, `[Fintype H]`,
  `[Fintype A]`, `hO`, `hζ`: as in `exists_follows`
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `x`: the state (implicit)
* `φ`: the robot's behaviour (implicit)
* `φ'`, `h'`: another such behaviour
* `h`: it follows the soft rule of its own metric
* `hx`: the model goes on there

The result is an equality of functions. -/
theorem follows_unique [Nonempty Ar] (hO : O.Fits) (hζ : 0 < m.ζ) (h : O.Follows m Vbar VLbar φ)
    (h' : O.Follows m Vbar VLbar φ') (hx : x ∉ O.terminal) : φ x = φ' x := by
  rw [(follows_iff.1 h).2 x hx, (follows_iff.1 h').2 x hx, numbers_unique hO hζ h h']

/-! ## Grids -/

variable [MeasurableSingletonClass Y] {r : SimpleFunc Y Y}

variable (O) in
omit [Fintype Ar] [Fintype H] [Fintype A] [MeasurableSingletonClass Y] in
/-- **The grid keeps the rank**: from each state the point of a cell leads to the same rank as the
landings in the cell.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `O`: the model without a behaviour of the robot
* `r`: the grid

The result is a proposition. -/
def Keeps (r : SimpleFunc Y Y) : Prop :=
  ∀ x z, O.rank (O.next x (r z)) = O.rank (O.next x z)

variable (O) in
omit [Fintype H] [MeasurableSingletonClass Y] in
/-- What a landing of the player `h` in the cell of `z` adds per volume if the robot acts at `x`
with the probabilities `q`.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `O`: the model without a behaviour of the robot
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype A]`: finitely many own actions
* `m`: the parameters of the metric
* `r`: the grid
* `q`: the probabilities of the robot's actions
* `h`: the player
* `x`: the state
* `z`: the landing

The result is a real. -/
noncomputable def densOn (m : MetricPar) (r : SimpleFunc Y Y) (q : Ar → ℝ) (h : H) (x : S)
    (z : Y) : ℝ :=
  (O.under fun _ => q).gridDens m r h x z

variable (O) in
omit [MeasurableSingletonClass Y] in
/-- The numbers of the metric on a grid for a behaviour of the robot.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[Fintype Ar]`, `[Fintype H]`,
  `[Fintype A]`, `m`, `Vbar`, `VLbar`, `φ`: as in `numbers`
* `r`: the grid

The result is a real for each pair of a player (or none) and a state. -/
noncomputable def numbersOn (m : MetricPar) (r : SimpleFunc Y Y) (Vbar : H → S → ℝ) (VLbar : S → ℝ)
    (φ : S → Ar → ℝ) : Option H × S → ℝ
  | (some h, x) => (O.under φ).gridV m r Vbar h x
  | (none, x) => (O.under φ).gridVL m r Vbar VLbar x

variable (O) in
omit [MeasurableSingletonClass Y] in
/-- **The robot follows the soft rule of its own metric on a grid.**

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `O`: the model without a behaviour of the robot
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype H]`: finitely many players
* `[Fintype A]`: finitely many own actions
* `m`: the parameters of the metric
* `r`: the grid
* `Vbar`: the counts where the model ends
* `VLbar`: the numbers of long-term power where the model ends
* `φ`: the robot's behaviour

The result is a proposition. -/
def FollowsOn (m : MetricPar) (r : SimpleFunc Y Y) (Vbar : H → S → ℝ) (VLbar : S → ℝ)
    (φ : S → Ar → ℝ) : Prop :=
  IsBehaviour φ ∧ ∀ x ∉ O.terminal, ∀ b, φ x b = ((O.under φ).gridHier r).metricPi m
    (WideModel.gridBar Vbar) (WideModel.gridBarL VLbar) (WideModel.gridAt x) b

omit [Fintype H] in
/-- On a grid that keeps the rank the cells that count belong to points of a lower rank.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `O`: the model without a behaviour of the robot (implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `m`: the parameters of the metric (implicit)
* `[Fintype A]`: finitely many own actions
* `[MeasurableSingletonClass Y]`: single landings are measurable
* `r`: the grid (implicit)
* `hO`: the conditions at each state, whatever the robot does
* `hζ`: `ζ` is positive
* `hr`: the grid keeps the rank: a landing and the point of its cell lead to states with the same
  rank

The result is that the landings lower the rank. -/
theorem lowersOn (hO : O.Fits) (hζ : 0 < m.ζ) (hr : O.Keeps r) :
    O.Lowers (O.densOn m r) r := by
  classical
  exact ⟨fun q h0 h1 h x hx z hz => WideModel.gridDens_eq_zero
    (hO _ ⟨fun _ => h0, fun _ => h1⟩) hζ hr h hx hz,
    fun b x hx z hz => (hO _ (isBehaviour_single b)).move_rank b x hx z (hz.trans (hr x z).le)⟩

/-- The numbers of the metric on a grid are the metric in the sense of the loop.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[Fintype Ar]`, `m`, `[Fintype H]`,
  `[Fintype A]`, `hO`, `hζ`, `Vbar`, `VLbar`: as in `exists_follows`
* `φ`, `hφ`: the robot's behaviour: probabilities of its actions at each state
* `[MeasurableSingletonClass Y]`: single landings are measurable
* `r`: the grid (implicit)
* `hp`: the reference chance `p₀` is positive
* `hr`: the grid keeps the rank: a landing and the point of its cell lead to states with the same
  rank

The result is the metric in the sense of `IsMetric`. -/
theorem isMetric_numbersOn (hO : O.Fits) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hr : O.Keeps r) (Vbar : H → S → ℝ) (VLbar : S → ℝ)
    (hφ : IsBehaviour φ) :
    O.IsMetric m (O.densOn m r) r Vbar VLbar φ (O.numbersOn m r Vbar VLbar φ) := fun x =>
  ⟨fun h => WideModel.gridV_eq (hO φ hφ) hζ hp hr Vbar h x,
    WideModel.gridVL_eq (hO φ hφ) hr Vbar VLbar x⟩

/-- The rule of the loop is the soft rule of the metric on the grid.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[Fintype Ar]`, `m`, `Vbar`, `VLbar`,
  `[Fintype H]`, `[Fintype A]`, `φ`, `r`: as in `FollowsOn`
* `x`: the state (implicit)
* `[MeasurableSingletonClass Y]`: single landings are measurable
* `hO`: the conditions at each state, whatever the robot does
* `hr`: the grid keeps the rank: a landing and the point of its cell lead to states with the same
  rank
* `hφ`: the robot's behaviour: probabilities of its actions at each state
* `hx`: the model goes on there

The result is an equality. -/
theorem ruleFor_numbersOn (hO : O.Fits) (hr : O.Keeps r) (hφ : IsBehaviour φ)
    (hx : x ∉ O.terminal) :
    O.ruleFor m r (O.numbersOn m r Vbar VLbar φ) x = fun b =>
      ((O.under φ).gridHier r).metricPi m (WideModel.gridBar Vbar)
        (WideModel.gridBarL VLbar) (WideModel.gridAt x) b := by
  unfold ruleFor meanAt
  simp only [hx, ite_false]
  refine funext fun b => congrArg (softRule Finset.univ m.β · b) (funext fun b' => ?_)
  exact congrArg (levelL m.η) (WideModel.gridAfter_eq (hO φ hφ) m hr Vbar VLbar b' x).symm

/-- What the robot follows on a grid, in the words of the loop.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[Fintype Ar]`, `m`, `Vbar`, `VLbar`,
  `[Fintype H]`, `[Fintype A]`, `φ`, `r`: as in `FollowsOn`
* `[MeasurableSingletonClass Y]`: single landings are measurable
* `hO`: the conditions at each state, whatever the robot does
* `hr`: the grid keeps the rank: a landing and the point of its cell lead to states with the same
  rank

The result is an equivalence. -/
theorem followsOn_iff (hO : O.Fits) (hr : O.Keeps r) : O.FollowsOn m r Vbar VLbar φ ↔
    IsBehaviour φ ∧
    ∀ x ∉ O.terminal, φ x = O.ruleFor m r (O.numbersOn m r Vbar VLbar φ) x :=
  and_congr_right fun hφ => forall₂_congr fun x hx => by
    rw [ruleFor_numbersOn hO hr hφ hx, funext_iff]

/-- **On a grid that keeps the rank some behaviour of the robot follows the soft rule of its own
metric.**

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `O`: the model without a behaviour of the robot (implicit)
* `m`: the parameters of the metric (implicit)
* `[Fintype H]`: finitely many players
* `[Fintype A]`: finitely many own actions
* `[MeasurableSingletonClass Y]`: single landings are measurable
* `r`: the grid (implicit)
* `hO`: the conditions at each state, whatever the robot does
* `hζ`: `ζ` is positive
* `hp`: the reference chance `p₀` is positive
* `hr`: the grid keeps the rank: a landing and the point of its cell lead to states with the same
  rank
* `Vbar`: the counts where the model ends
* `VLbar`: the numbers of long-term power where the model ends

The result is the existence of such a behaviour. -/
theorem exists_followsOn [Nonempty Ar] (hO : O.Fits) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hr : O.Keeps r) (Vbar : H → S → ℝ) (VLbar : S → ℝ) :
    ∃ φ, O.FollowsOn m r Vbar VLbar φ := by
  obtain ⟨u, -, h2⟩ := exists_loop (lowersOn hO hζ hr) m Vbar VLbar
  have h3 := isBehaviour_ruleFor (O := O) m r u
  refine ⟨_, (followsOn_iff hO hr).2 ⟨h3, fun x _ => ?_⟩⟩
  rw [← h2.unique (lowersOn hO hζ hr) h3 (isMetric_numbersOn hO hζ hp hr Vbar VLbar h3)]

/-- The metric on a grid of a behaviour that follows its own rule there solves the loop.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[Fintype Ar]`, `m`, `Vbar`, `VLbar`,
  `[Fintype H]`, `[Fintype A]`, `[MeasurableSingletonClass Y]`, `r`, `hO`, `hζ`, `hp`, `hr`: as in
  `exists_followsOn`
* `φ`: the robot's behaviour (implicit)
* `h`: it follows the soft rule of its own metric on the grid
* `y`: the player, or none for powerlessness, and the state

The result is an equality. -/
theorem FollowsOn.loop (h : O.FollowsOn m r Vbar VLbar φ) (hO : O.Fits) (hζ : 0 < m.ζ)
    (hp : 0 < m.p₀) (hr : O.Keeps r) (y : Option H × S) :
    O.numbersOn m r Vbar VLbar φ y =
      O.loopStep m (O.densOn m r) r Vbar VLbar y (O.numbersOn m r Vbar VLbar φ) :=
  (isMetric_numbersOn hO hζ hp hr Vbar VLbar h.1).loop ((followsOn_iff hO hr).1 h).2 y

/-- **There is only one** on the states where the model goes on.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `m`, `Vbar`, `VLbar`, `[Fintype H]`,
  `[Fintype A]`, `[MeasurableSingletonClass Y]`, `r`, `hO`, `hζ`, `hp`, `hr`: as in
  `exists_followsOn`
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `x`: the state (implicit)
* `φ`: the robot's behaviour (implicit)
* `φ'`, `h'`: another such behaviour
* `h`: it follows the soft rule of its own metric on the grid
* `hx`: the model goes on there

The result is an equality of functions. -/
theorem followsOn_unique [Nonempty Ar] (hO : O.Fits) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hr : O.Keeps r) (h : O.FollowsOn m r Vbar VLbar φ)
    (h' : O.FollowsOn m r Vbar VLbar φ') (hx : x ∉ O.terminal) : φ x = φ' x := by
  rw [((followsOn_iff hO hr).1 h).2 x hx, ((followsOn_iff hO hr).1 h').2 x hx,
    loop_unique (lowersOn hO hζ hr) (h.loop hO hζ hp hr) (h'.loop hO hζ hp hr)]

end WideOpen

end SafeAgents

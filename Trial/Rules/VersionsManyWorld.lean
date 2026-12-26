import SafeAgents.Power.CompoundSingle
import Trial.Rules.VersionsManyCeiling

/-!
# A world with one human and a robot, read by the note's rule

The data of the note's rule (`OpenHier`, `SafeAgents/Rules/HierRule.lean`) are given numbers: which
waypoints a human can aim at, with what chance they get there for each action of the robot, and what
the robot expects if people aim at nothing. This file starts from a world instead, and all these
numbers are read off from it.

* **`OneHumanWorld`**: places, the actions of one human and of the robot in each place, and the law
  of the next place for each pair of actions. Each move takes one unit of time. Play may end in some
  places.
* **`OneHumanWorld.data`**: the data of the metric and the rule for this world. A waypoint is an
  action of the human together with a place to which it can lead, as in the published note, and
  every such pair counts, whether people would want to get there or not. The chance of a waypoint is
  the chance to get to its place with its action. If people aim at nothing in particular they do
  what they do in that case (`idle`), which is one of their actions.
* `sound`, `handLaw`, `time_shrinks`: these data obey their laws, and each move takes time.
* **`count_step`**: the recursion for the numbers of goals, written out. What one action adds:
  `adds_sure` if it leads to one place, `adds_luck` if it leads to one of two places, and `adds_le`,
  a bound for `ζ ≥ 1`.
* **`low_step`**, `rule_two`: the recursion for `V_L`, and the rule for a robot with two actions.
* `ceiling_of`, `within_le`: a ceiling for the numbers of goals from one number for each place, and
  a bound for one policy.

Used by `Trial/Rules/VersionsManyGarden.lean`.

Definitions: `OneHumanWorld`, `OneHumanWorld.Ok`, `.reach`, `.model`, `.data`, `.chance`, `.adds`,
`.count`, `.luck`.
-/

namespace SafeAgents

open Hierarchy Constrained Filter Topology

/-- **A world with one human and a robot.** In each place both choose an action at the same time,
and the next place is drawn from a law that depends on both. Each move takes one unit of time.

* `A`: the actions of the human
* `Ar`: the actions of the robot
* `X`: the places

The result is the type of such worlds. -/
structure OneHumanWorld (A Ar X : Type) where
  /-- the places where play ends -/
  ends : X → Bool
  /-- what the human can do in each place -/
  menu : X → Finset A
  /-- what the human does there if they want nothing in particular -/
  idle : X → A
  /-- what the robot can do there -/
  acts : X → Finset Ar
  /-- the law of the next place, for each place, action of the human and action of the robot -/
  law : X → A → Ar → Meas ℝ X

namespace OneHumanWorld

variable {A Ar X : Type}

/-- **The laws of a world**: doing nothing in particular is an action like others, the robot can
always do something, and the next place is drawn from a probability.

* `A`, `Ar`, `X`: the actions of the human, those of the robot, and the places (implicit)
* `w`: the world

The result is a proposition. -/
structure Ok (w : OneHumanWorld A Ar X) : Prop where
  /-- what the human does if they want nothing in particular is one of their actions

  * `x`: the place -/
  idle_mem : ∀ x, w.idle x ∈ w.menu x
  /-- the robot has some action

  * `x`: the place -/
  acts_ne : ∀ x, (w.acts x).Nonempty
  /-- the next place is drawn from a probability

  * `x`, `a`, `r`: the place, the action of the human, and the action of the robot -/
  law : ∀ x a r, Meas.IsProb (w.law x a r)

open Classical in
/-- **The places to which an action of the human can lead**, for some action of the robot.

* `A`, `Ar`, `X`: the actions of the human, those of the robot, and the places (implicit)
* `w`: the world
* `x`, `a`: the place and the action of the human

The result is a finite set of places. -/
noncomputable def reach (w : OneHumanWorld A Ar X) (x : X) (a : A) : Finset X :=
  (w.acts x).biUnion fun r => (w.law x a r).support

open Classical in
/-- **What the metric reads from a world.** The waypoints of the human are all pairs of an action
and a place to which it can lead. Every waypoint has the same volume. If the human aims at nothing
they do what they do in that case.

* `A`, `Ar`, `X`: the actions of the human, those of the robot, and the places (implicit)
* `w`: the world
* `p₀`: the volume of each waypoint, which is also the unit of volume

The result is a model for the metric; its laws under a policy of the robot are not read. -/
noncomputable def model (w : OneHumanWorld A Ar X) (p₀ : ℝ) : WayModel ℝ ℝ Unit A Ar X where
  terminal := w.ends
  stateW _ := p₀
  actW _ _ := 1
  ways _ x := (w.menu x).biUnion fun a => (w.reach x a).image fun y => (some a, y)
  aimLaw _ _ _ := 0
  moveLaw _ := 0
  robotMenu := w.acts
  moveLawOf x r := Meas.map (fun y => ((1 : ℝ), y)) (w.law x (w.idle x) r)
  rank _ := 0

/-- **The data of the metric and the rule for a world**: one player who stands for one human, and
one model. The chance of a waypoint is the chance to get to its place with its action.

* `A`, `Ar`, `X`: the actions of the human, those of the robot, and the places (implicit)
* `w`: the world
* `m`: the numbers of the metric and the rule
* `v`, `l`: the number of goals and the value of `V_L` in each place where play ends

The result is the data. -/
noncomputable def data (w : OneHumanWorld A Ar X) (m : MetricPar) (v l : X → ℝ) :
    OpenHier Unit A Ar Unit fun _ => X where
  base := Hierarchy.single (w.model m.p₀) fun _ => 1
  aimOf _ _ x y r := y.1.elim 0 (fun a => w.law x a r y.2) • Meas.pure 1
  par := m
  edgeV _ s := match s with
    | [] => 1
    | ix :: _ => v ix.2
  edgeVL s := match s with
    | [] => 1
    | ix :: _ => l ix.2

variable {w : OneHumanWorld A Ar X} {m : MetricPar} {v l : X → ℝ}

/-! ### The data obey their laws -/

/-- The robot chooses wherever play has not ended.

* `A`, `Ar`, `X`: the actions of the human, those of the robot, and the places (implicit)
* `w`, `m`, `v`, `l`: the world, the numbers, and the values where play ends (implicit)
* `x`, `hx`: a place where play does not end (the first implicit)
* `up`: the rest of the chain

The result is a proposition. -/
theorem moves {x : X} (hx : w.ends x = false) (up : Sit Unit fun _ => X) :
    (w.data m v l).Moves ((⟨(), x⟩ : Σ _ : Unit, X) :: up) := by
  refine ⟨?_, hx⟩
  show Hierarchy.hand _ _ = none
  rw [Hierarchy.hand_cons, ite_eq_right (by
    rw [show ((w.data m v l).base.model ()).terminal x = false from hx]
    exact Bool.false_ne_true)]
  rfl

/-- A situation of one place needs no hand-over.

* `A`, `Ar`, `X`: the actions of the human, those of the robot, and the places (implicit)
* `w`, `m`, `v`, `l`: the world, the numbers, and the values where play ends (implicit)
* `x`: the place

The result is an equation. -/
theorem hand_one (x : X) : (w.data m v l).base.hand [⟨(), x⟩] = none :=
  Hierarchy.single_hand_one _ _ _

/-- Longer chains do not occur in a play. For them the hand-over drops the place below.

* `A`, `Ar`, `X`: the actions of the human, those of the robot, and the places (implicit)
* `w`, `m`, `v`, `l`: the world, the numbers, and the values where play ends (implicit)
* `x`, `hx`: a place where play ends (the first implicit)
* `iy`, `up`: the rest of the chain

The result is an equation. -/
theorem hand_two {x : X} (hx : w.ends x = true) (iy : Σ _ : Unit, X) (up : Sit Unit fun _ => X) :
    (w.data m v l).base.hand ((⟨(), x⟩ : Σ _ : Unit, X) :: iy :: up) =
      some (Meas.pure ((⟨(), x⟩ : Σ _ : Unit, X) :: up)) := by
  show Hierarchy.hand _ _ = _
  rw [Hierarchy.hand_cons, ite_eq_left
    (show ((w.data m v l).base.model ()).terminal x = true from hx)]
  exact congrArg some Finsupp.mapDomain_single

/-- Hand-overs lower the rank.

* `A`, `Ar`, `X`: the actions of the human, those of the robot, and the places (implicit)
* `w`, `m`, `v`, `l`: the world, the numbers, and the values where play ends (implicit)

The result is `HandLaw`. -/
theorem handLaw : (w.data m v l).base.HandLaw := Hierarchy.single_handLaw _ _

/-- **The data are sound.**

* `A`, `Ar`, `X`: the actions of the human, those of the robot, and the places (implicit)
* `w`, `hw`: the world and its laws (the first implicit)
* `m`: the numbers (implicit)
* `hζ`, `hp`, `hω`: `ζ`, `p₀` and `ω_r` are positive
* `v`, `l`, `hv`, `hl`: the values where play ends; at least 1, and positive (the first two
  implicit)

The result is `Sound`. -/
theorem sound (hw : w.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hω : 0 < m.ωr) (hv : ∀ x, 1 ≤ v x)
    (hl : ∀ x, 0 < l x) : (w.data m v l).Sound where
  stateW _ _ := hp.le
  actW _ _ _ := zero_le_one
  unit := hp.le
  zeta := hζ
  humans _ := zero_lt_one
  aim _ _ x y r := by
    refine fun d => mul_nonneg ?_ ((Meas.isProb_pure (1 : ℝ)).1 d)
    rcases y with ⟨_ | a, y⟩
    · exact le_rfl
    · exact (hw.law x a r).1 y
  move _ x _ r _ := (hw.law x (w.idle x) r).map _
  dur _ x _ r _ m' hm' := by
    classical
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hm')
    exact zero_le_one
  handed s μ hμ := by
    match s with
    | [] => exact absurd hμ (by simp [hand])
    | [ix] => exact absurd ((hand_one ix.2).symm.trans hμ) (by simp)
    | ⟨(), x⟩ :: iy :: up =>
      cases hx : w.ends x with
      | false => exact absurd ((moves hx (iy :: up)).1.symm.trans hμ) (by simp)
      | true =>
        rw [← Option.some.inj ((hand_two hx iy up).symm.trans hμ)]
        exact Meas.isProb_pure _
  rate := hω
  one_le_edge _ s := by
    cases s with
    | nil => exact le_rfl
    | cons ix up => exact hv ix.2
  edge_pos s := by
    cases s with
    | nil => exact zero_lt_one
    | cons ix up => exact hl ix.2

/-- **Each move takes time.**

* `A`, `Ar`, `X`: the actions of the human, those of the robot, and the places (implicit)
* `w`, `hw`: the world and its laws (the first implicit)
* `m`: the numbers (implicit)
* `hω`: `ω_r` is positive
* `v`, `l`: the values where play ends (implicit)
* `B`, `h1`, `hl`: a bound of the values of `V_L` where play ends, at least 1 (the first implicit)

The result is a bound of the discount factor of a move. -/
theorem time_shrinks (hw : w.Ok) (hω : 0 < m.ωr) {B : ℝ} (h1 : 1 ≤ B) (hl : ∀ x, l x ≤ B) :
    (w.data m v l).TimeShrinks (Real.exp (-m.ωr)) B where
  nonneg := (Real.exp_pos _).le
  lt_one := by rw [Real.exp_lt_one_iff]; linarith
  time ix up _ r _ := by
    show Meas.expect (Meas.map (fun y => ((1 : ℝ), y)) (w.law ix.2 (w.idle ix.2) r))
      (fun m' => expFactor m.ωr m'.1) ≤ _
    rw [Meas.expect_map]
    show Meas.expect _ (fun _ => expFactor m.ωr 1) ≤ _
    rw [expect_const, (hw.law _ _ _).2, one_mul, expFactor, mul_one]
  edgeL s := by
    cases s with
    | nil => exact h1
    | cons ix up => exact hl ix.2

/-! ### The recursion for the number of goals -/

/-- **The chance to get to a place** with an action of the human, if the robot draws its action.

* `A`, `Ar`, `X`: the actions of the human, those of the robot, and the places (implicit)
* `w`: the world
* `q`: the chance of each action of the robot
* `x`, `a`, `y`: the place, the action of the human, and the next place

The result is a number. -/
noncomputable def chance (w : OneHumanWorld A Ar X) (q : Ar → ℝ) (x : X) (a : A) (y : X) : ℝ :=
  ∑ r ∈ w.acts x, q r * w.law x a r y

/-- **What one action of the human adds to the number of goals**: the sum over the places to which
it can lead.

* `A`, `Ar`, `X`: the actions of the human, those of the robot, and the places (implicit)
* `w`, `m`: the world and the numbers of the metric
* `q`: the chance of each action of the robot
* `f`: the number of goals in each place after the move
* `x`, `a`: the place and the action of the human

The result is a number. -/
noncomputable def adds (w : OneHumanWorld A Ar X) (m : MetricPar) (q : Ar → ℝ) (f : X → ℝ) (x : X)
    (a : A) : ℝ :=
  ∑ y ∈ w.reach x a, (Real.exp (-m.ωH) * w.chance q x a y) ^ m.ζ * f y

/-- **One step of the recursion for the number of goals.**

* `A`, `Ar`, `X`: the actions of the human, those of the robot, and the places (implicit)
* `w`, `m`, `v`: the world, the numbers of the metric, and the number of goals where play ends
* `q`: the chance of each action of the robot in this place
* `f`: the number of goals in each place after the move
* `x`: the place

The result is a number. -/
noncomputable def count (w : OneHumanWorld A Ar X) (m : MetricPar) (v : X → ℝ) (q : Ar → ℝ)
    (f : X → ℝ) (x : X) : ℝ :=
  if w.ends x then v x else 1 + ∑ a ∈ w.menu x, w.adds m q f x a

/-- The places that count may be taken from any set that contains all to which the action can lead.

* `A`, `Ar`, `X`: the actions of the human, those of the robot, and the places (implicit)
* `w`: the world (implicit)
* `m`: the numbers (implicit)
* `hζ`: `ζ` is positive
* `q`, `f`: the chances of the robot's actions, and the numbers after the move
* `x`, `a`: the place and the action of the human (implicit)
* `S`, `hS`: the set (the first implicit)

The result is an equation. -/
theorem adds_eq (hζ : 0 < m.ζ) (q : Ar → ℝ) (f : X → ℝ) {x : X} {a : A} {S : Finset X}
    (hS : ∀ r ∈ w.acts x, (w.law x a r).support ⊆ S) :
    w.adds m q f x a = ∑ y ∈ S, (Real.exp (-m.ωH) * w.chance q x a y) ^ m.ζ * f y := by
  classical
  refine Finset.sum_subset (Finset.biUnion_subset.2 hS) fun y _ hy => ?_
  have h1 : w.chance q x a y = 0 := Finset.sum_eq_zero fun r hr => by
    rw [Finsupp.notMem_support_iff.1 fun h => hy (Finset.mem_biUnion.2 ⟨r, hr, h⟩), mul_zero]
  rw [h1, mul_zero, Real.zero_rpow hζ.ne', zero_mul]

/-- The chances of the robot's actions, for a policy.

* `A`, `Ar`, `X`: the actions of the human, those of the robot, and the places (implicit)
* `w`, `m`, `v`, `l`: the world, the numbers, and the values where play ends (implicit)
* `p`, `hp`: a policy (the first implicit)
* `x`, `hx`: a place where play does not end (the first implicit)
* `up`: the rest of the chain

The result: they are not negative, and they add up to 1. -/
theorem laws_acts {p : Sit Unit (fun _ => X) → Ar → ℝ} (hp : (w.data m v l).Laws p) {x : X}
    (hx : w.ends x = false) (up : Sit Unit fun _ => X) :
    (∀ r, 0 ≤ p ((⟨(), x⟩ : Σ _ : Unit, X) :: up) r) ∧
      ∑ r ∈ w.acts x, p ((⟨(), x⟩ : Σ _ : Unit, X) :: up) r = 1 := by
  have hl := hp _ (moves hx up)
  exact ⟨hl.1, OpenHier.sum_laws hl⟩

/-- A chance is from `[0, 1]`.

* `A`, `Ar`, `X`: the actions of the human, those of the robot, and the places (implicit)
* `w`, `hw`: the world and its laws (the first implicit)
* `x`: the place (implicit)
* `q`, `h0`, `h1`: the chances of the robot's actions there (the first implicit)
* `a`, `y`: the action of the human and the next place

The result is the conjunction of two bounds. -/
theorem chance_mem (hw : w.Ok) {x : X} {q : Ar → ℝ} (h0 : ∀ r, 0 ≤ q r)
    (h1 : ∑ r ∈ w.acts x, q r = 1) (a : A) (y : X) :
    0 ≤ w.chance q x a y ∧ w.chance q x a y ≤ 1 := by
  have h2 : ∀ r, w.law x a r y ≤ 1 := fun r => by
    by_cases hy : y ∈ (w.law x a r).support
    · have h3 := (hw.law x a r).2
      rw [← h3]
      exact Finset.single_le_sum (f := fun y => w.law x a r y) (fun y _ => (hw.law x a r).1 y) hy
    · rw [Finsupp.notMem_support_iff.1 hy]
      exact zero_le_one
  refine ⟨Finset.sum_nonneg fun r _ => mul_nonneg (h0 r) ((hw.law x a r).1 y), ?_⟩
  rw [← h1]
  exact Finset.sum_le_sum fun r _ => mul_le_of_le_one_right (h0 r) (h2 r)

/-- **The recursion of the numbers of goals, written out.**

* `A`, `Ar`, `X`: the actions of the human, those of the robot, and the places (implicit)
* `w`, `m`, `v`, `l`: the world, the numbers, and the values where play ends (implicit)
* `hp₀`: `p₀` is positive
* `p`: the policy
* `f`: the numbers after the step
* `x`, `up`, `hx`: a place, and the rest of the chain; if play ends there, the rest is empty

The result is an equation. -/
theorem count_step (hp₀ : 0 < m.p₀) (p : Sit Unit (fun _ => X) → Ar → ℝ)
    (f : Sit Unit (fun _ => X) → ℝ) (x : X) (up : Sit Unit fun _ => X)
    (hx : w.ends x = true → up = []) :
    (w.data m v l).countGiven () ((⟨(), x⟩ : Σ _ : Unit, X) :: up) +
        (w.data m v l).countPart p () f ((⟨(), x⟩ : Σ _ : Unit, X) :: up) =
      w.count m v (p ((⟨(), x⟩ : Σ _ : Unit, X) :: up))
        (fun y => f ((⟨(), y⟩ : Σ _ : Unit, X) :: up)) x := by
  classical
  unfold count
  split_ifs with he
  · rw [hx he]
    exact OpenHier.step_edge p () f (hand_one x) he
  · rw [OpenHier.step_move p () f (moves (by simpa using he) up)]
    have hd : ((w.menu x : Finset A) : Set A).PairwiseDisjoint
        fun a => (w.reach x a).image fun y => ((some a, y) : Option A × X) := by
      intro a _ b _ hab
      refine Finset.disjoint_left.2 fun y h1 h2 => hab ?_
      obtain ⟨y1, -, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨y2, -, h3⟩ := Finset.mem_image.1 h2
      exact Option.some.inj (congrArg Prod.fst h3).symm
    show 1 + ∑ y ∈ (w.menu x).biUnion fun a => (w.reach x a).image fun y => (some a, y),
      (w.data m v l).wayTerm p () ⟨(), x⟩ up y * f ((⟨(), y.2⟩ : Σ _ : Unit, X) :: up) = _
    rw [Finset.sum_biUnion hd]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun a _ => ?_)
    rw [Finset.sum_image fun y _ y' _ h => congrArg Prod.snd h]
    refine Finset.sum_congr rfl fun y _ => congrArg (· * _) ?_
    show termReal m.ζ ((w.model m.p₀).wayW () (some a, y) / m.p₀) (∑ r ∈ w.acts x,
      p ((⟨(), x⟩ : Σ _ : Unit, X) :: up) r *
        Meas.expect (w.law x a r y • Meas.pure (1 : ℝ)) (expFactor m.ωH)) = _
    have h1 : (w.model m.p₀).wayW () (some a, y) / m.p₀ = 1 := by
      simp [WayModel.wayW, model, hp₀.ne']
    rw [h1, termReal, Real.one_rpow, one_mul, chance, Finset.mul_sum]
    refine congrArg (· ^ m.ζ) (Finset.sum_congr rfl fun r _ => ?_)
    rw [Meas.expect_smul, Meas.expect_pure, expFactor, mul_one, smul_eq_mul]
    ring

/-- One step keeps the order of numbers that are not negative.

* `A`, `Ar`, `X`: the actions of the human, those of the robot, and the places (implicit)
* `w`, `hw`: the world and its laws (the first implicit)
* `m`, `v`: the numbers, and the number of goals where play ends (implicit)
* `x`: the place (implicit)
* `q`, `h0`: the chances of the robot's actions there, which are not negative (the first implicit)
* `f`, `g`, `h`: numbers after the step, the second at least as great (the first two implicit)

The result is an inequality. -/
theorem count_mono (hw : w.Ok) {x : X} {q : Ar → ℝ} (h0 : ∀ r, 0 ≤ q r) {f g : X → ℝ}
    (h : ∀ y, f y ≤ g y) : w.count m v q f x ≤ w.count m v q g x := by
  unfold count
  split_ifs
  · exact le_rfl
  · refine add_le_add_right (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun y _ => ?_) 1
    refine mul_le_mul_of_nonneg_left (h y) (Real.rpow_nonneg (mul_nonneg (Real.exp_pos _).le ?_) _)
    exact Finset.sum_nonneg fun r _ => mul_nonneg (h0 r) ((hw.law x a r).1 y)

/-- **A bound of the cuts for one policy**: numbers that a step does not raise.

* `A`, `Ar`, `X`: the actions of the human, those of the robot, and the places (implicit)
* `w`, `hw`: the world and its laws (the first implicit)
* `m`, `v`, `l`: the numbers, and the values where play ends (implicit)
* `hp₀`: `p₀` is positive
* `p`, `hp`: a policy (the first implicit)
* `B`, `h1`, `h2`: the bound of each place; it is at least 1, and a step does not raise it (the
  first implicit)
* `n`, `x`: the number of steps and the place

The result is an inequality. -/
theorem within_le (hw : w.Ok) (hp₀ : 0 < m.p₀) {p : Sit Unit (fun _ => X) → Ar → ℝ}
    (hp : (w.data m v l).Laws p) {B : X → ℝ} (h1 : ∀ x, 1 ≤ B x)
    (h2 : ∀ x, w.count m v (p [⟨(), x⟩]) B x ≤ B x) :
    ∀ n x, (w.data m v l).countWithin p () n [⟨(), x⟩] ≤ B x
  | 0, x => h1 x
  | n + 1, x => by
    refine ((count_step hp₀ p _ x [] fun _ => rfl).trans_le ?_).trans (h2 x)
    cases hx : w.ends x with
    | true => simp [count, hx]
    | false => exact count_mono hw (laws_acts hp hx []).1 (within_le hw hp₀ hp h1 h2 n)

/-- **A ceiling from one for each place.**

* `A`, `Ar`, `X`: the actions of the human, those of the robot, and the places (implicit)
* `w`: the world (implicit)
* `m`, `v`, `l`: the numbers, and the values where play ends (implicit)
* `hp₀`: `p₀` is positive
* `B`, `h1`: a bound for each place, at least 1 (the first implicit)
* `h2`: no step raises it, whatever the robot does
* `h3`: where play ends it is at least the given number

The result is a ceiling. -/
theorem ceiling_of (hp₀ : 0 < m.p₀) {B : X → ℝ} (h1 : ∀ x, 1 ≤ B x)
    (h2 : ∀ x, w.ends x = false → ∀ q : Ar → ℝ, (∀ r, 0 ≤ q r) → ∑ r ∈ w.acts x, q r = 1 →
      w.count m v q B x ≤ B x) (h3 : ∀ x, w.ends x = true → v x ≤ B x) :
    ∃ C, (w.data m v l).Ceiling C := by
  refine ⟨fun _ s => match s with
    | [] => 1
    | ix :: _ => B ix.2, fun _ s => ?_, fun p hp _ s => ?_⟩
  · cases s with
    | nil => exact le_rfl
    | cons ix up => exact h1 ix.2
  · match s with
    | [] => exact (OpenHier.step_edge (N := w.data m v l) p () _ rfl rfl).le
    | ⟨(), x⟩ :: up =>
      cases hx : w.ends x with
      | false =>
        have hl := laws_acts hp hx up
        exact (count_step hp₀ p _ x up fun h => absurd (hx.symm.trans h) (by simp)).trans_le
          (h2 x hx _ hl.1 hl.2)
      | true =>
        cases up with
        | nil => exact (OpenHier.step_edge p () _ (hand_one x) hx).trans_le (h3 x hx)
        | cons iy up =>
          refine (OpenHier.step_hand p () _ (hand_two hx iy up)).trans_le ?_
          rw [Meas.expect_pure]

/-! ### Moves that can end in one or two places -/

/-- **A lot between two places.**

* `X`: the places (implicit)
* `c`: the chance of the first one
* `y`, `z`: the two places

The result is the law of the next place. -/
noncomputable def luck (c : ℝ) (y z : X) : Meas ℝ X := c • Meas.pure y + (1 - c) • Meas.pure z

/-- The mean over a lot.

* `X`: the places (implicit)
* `c`: the chance of the first place
* `y`, `z`: the two places
* `f`: the numbers

The result is an equation. -/
theorem expect_luck (c : ℝ) (y z : X) (f : X → ℝ) :
    Meas.expect (luck c y z) f = c * f y + (1 - c) * f z := by
  rw [luck, Meas.expect_add, Meas.expect_smul, Meas.expect_smul, Meas.expect_pure, Meas.expect_pure,
    smul_eq_mul, smul_eq_mul]

/-- A lot is a probability.

* `X`: the places (implicit)
* `c`, `h0`, `h1`: the chance of the first place, from `[0, 1]` (the first implicit)
* `y`, `z`: the two places

The result is a proposition. -/
theorem isProb_luck {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (y z : X) : Meas.IsProb (luck c y z) := by
  refine ⟨fun x => ?_, ?_⟩
  · show 0 ≤ c * Meas.pure y x + (1 - c) * Meas.pure z x
    exact add_nonneg (mul_nonneg h0 ((Meas.isProb_pure y).1 x))
      (mul_nonneg (sub_nonneg.2 h1) ((Meas.isProb_pure z).1 x))
  · rw [Meas.mass_eq_expect, expect_luck]
    ring

/-- A lot that is sure to end in the first place.

* `X`: the places (implicit)
* `y`, `z`: the two places

The result is an equation. -/
theorem luck_one (y z : X) : luck 1 y z = Meas.pure y := by simp [luck]

/-- A lot that is sure to end in the second place.

* `X`: the places (implicit)
* `y`, `z`: the two places

The result is an equation. -/
theorem luck_zero (y z : X) : luck 0 y z = Meas.pure z := by simp [luck]

/-- **What an action adds that leads to one place**, whatever the robot does.

* `A`, `Ar`, `X`: the actions of the human, those of the robot, and the places (implicit)
* `w`, `m`: the world and the numbers (implicit)
* `hζ`: `ζ` is positive
* `q`, `h1`: the chances of the robot's actions, which add up to 1 (the first implicit)
* `f`: the numbers after the move
* `x`, `a`, `y`: the place, the action of the human, and the next place (implicit)
* `h`: the move ends there for sure

The result is an equation. -/
theorem adds_sure (hζ : 0 < m.ζ) {q : Ar → ℝ} {x : X} (h1 : ∑ r ∈ w.acts x, q r = 1) (f : X → ℝ)
    {a : A} {y : X} (h : ∀ r ∈ w.acts x, w.law x a r = Meas.pure y) :
    w.adds m q f x a = Real.exp (-m.ωH) ^ m.ζ * f y := by
  rw [adds_eq hζ q f (S := {y}) fun r hr => by rw [h r hr]; exact Finsupp.support_single_subset,
    Finset.sum_singleton]
  have e : w.chance q x a y = 1 := by
    rw [← h1]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [h r hr]
    exact (congrArg _ Finsupp.single_eq_same).trans (mul_one _)
  rw [e, mul_one]

/-- **What an action adds that leads to one of two places**, with chances that depend on what the
robot does.

* `A`, `Ar`, `X`: the actions of the human, those of the robot, and the places (implicit)
* `w`, `m`: the world and the numbers (implicit)
* `hζ`: `ζ` is positive
* `q`, `f`: the chances of the robot's actions, and the numbers after the move
* `x`, `a`: the place and the action of the human (implicit)
* `y`, `z`, `hyz`: the two places (the first two implicit)
* `c`, `h`: the chance of the first one for each action of the robot (the first implicit)

The result is an equation. -/
theorem adds_luck (hζ : 0 < m.ζ) (q : Ar → ℝ) (f : X → ℝ) {x : X} {a : A} {y z : X} (hyz : y ≠ z)
    {c : Ar → ℝ} (h : ∀ r ∈ w.acts x, w.law x a r = luck (c r) y z) :
    w.adds m q f x a = (Real.exp (-m.ωH) * ∑ r ∈ w.acts x, q r * c r) ^ m.ζ * f y +
      (Real.exp (-m.ωH) * ∑ r ∈ w.acts x, q r * (1 - c r)) ^ m.ζ * f z := by
  classical
  have e : ∀ (c : ℝ) (x : X), luck c y z x =
      c * (if y = x then 1 else 0) + (1 - c) * (if z = x then 1 else 0) := fun c x => by
    show c * Meas.pure y x + (1 - c) * Meas.pure z x = _
    simp only [Meas.pure, Finsupp.single_apply]
  rw [adds_eq hζ q f (S := {y, z}) fun r hr v hv => ?_, Finset.sum_pair hyz]
  · have h1 : w.chance q x a y = ∑ r ∈ w.acts x, q r * c r := Finset.sum_congr rfl fun r hr => by
      rw [h r hr, e]
      simp [hyz.symm]
    have h2 : w.chance q x a z = ∑ r ∈ w.acts x, q r * (1 - c r) :=
      Finset.sum_congr rfl fun r hr => by
        rw [h r hr, e]
        simp [hyz]
    rw [h1, h2]
  · by_contra hne
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
    refine Finsupp.mem_support_iff.1 hv ?_
    rw [h r hr, e]
    simp [Ne.symm hne.1, Ne.symm hne.2]

/-- What an action adds is not negative.

* `A`, `Ar`, `X`: the actions of the human, those of the robot, and the places (implicit)
* `w`, `hw`: the world and its laws (the first implicit)
* `m`: the numbers (implicit)
* `x`: the place (implicit)
* `q`, `h0`: the chances of the robot's actions there, which are not negative (the first implicit)
* `f`, `hf`: the numbers after the move, which are not negative (the first implicit)
* `a`: the action of the human

The result is an inequality. -/
theorem adds_nonneg (hw : w.Ok) {x : X} {q : Ar → ℝ} (h0 : ∀ r, 0 ≤ q r) {f : X → ℝ}
    (hf : ∀ y, 0 ≤ f y) (a : A) : 0 ≤ w.adds m q f x a :=
  Finset.sum_nonneg fun y _ => mul_nonneg (Real.rpow_nonneg (mul_nonneg (Real.exp_pos _).le
    (Finset.sum_nonneg fun r _ => mul_nonneg (h0 r) ((hw.law x a r).1 y))) _) (hf y)

/-- **With `ζ ≥ 1` an action adds at most the mean** of the numbers over the next place.

* `A`, `Ar`, `X`: the actions of the human, those of the robot, and the places (implicit)
* `w`, `hw`: the world and its laws (the first implicit)
* `m`: the numbers (implicit)
* `hζ`, `hωH`: `ζ` is at least 1, and `ω_H` is not negative
* `x`: the place (implicit)
* `q`, `h0`, `h1`: the chances of the robot's actions there (the first implicit)
* `f`, `hf`: the numbers after the move, which are not negative (the first implicit)
* `a`: the action of the human

The result is an inequality. -/
theorem adds_le (hw : w.Ok) (hζ : 1 ≤ m.ζ) (hωH : 0 ≤ m.ωH) {x : X} {q : Ar → ℝ}
    (h0 : ∀ r, 0 ≤ q r) (h1 : ∑ r ∈ w.acts x, q r = 1) {f : X → ℝ} (hf : ∀ y, 0 ≤ f y) (a : A) :
    w.adds m q f x a ≤ ∑ r ∈ w.acts x, q r * Meas.expect (w.law x a r) f := by
  have hE : Real.exp (-m.ωH) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : ∀ r ∈ w.acts x, Meas.expect (w.law x a r) f =
      ∑ y ∈ w.reach x a, w.law x a r y * f y := fun r hr => by
    classical
    refine Finset.sum_subset (Finset.subset_biUnion_of_mem (fun r => (w.law x a r).support) hr)
      fun y _ hy => ?_
    rw [Finsupp.notMem_support_iff.1 hy]
    exact zero_mul _
  rw [Finset.sum_congr rfl fun r hr => by rw [h2 r hr, Finset.mul_sum], Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  have h3 := chance_mem hw h0 h1 a y
  have h4 : Real.exp (-m.ωH) * w.chance q x a y ≤ w.chance q x a y :=
    mul_le_of_le_one_left h3.1 hE
  calc (Real.exp (-m.ωH) * w.chance q x a y) ^ m.ζ * f y ≤ w.chance q x a y * f y :=
        mul_le_mul_of_nonneg_right ((Real.rpow_le_self_of_le_one
          (mul_nonneg (Real.exp_pos _).le h3.1) (h4.trans h3.2) hζ).trans h4) (hf y)
    _ = ∑ r ∈ w.acts x, q r * (w.law x a r y * f y) := by
        rw [chance, Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ => mul_assoc _ _ _

/-! ### The recursion for `V_L`, and the rule -/

/-- **The mean of a function over the next place, if people want nothing in particular.**

* `A`, `Ar`, `X`: the actions of the human, those of the robot, and the places (implicit)
* `w`, `m`, `v`, `l`: the world, the numbers, and the values where play ends (implicit)
* `W`: the function of the situation
* `x`, `up`, `r`: the place, the rest of the chain, and the action of the robot

The result is an equation. -/
theorem after_eq (W : Sit Unit (fun _ => X) → ℝ) (x : X) (up : Sit Unit fun _ => X) (r : Ar) :
    (w.data m v l).after W ((⟨(), x⟩ : Σ _ : Unit, X) :: up) r =
      Meas.expect (w.law x (w.idle x) r) fun y => W ((⟨(), y⟩ : Σ _ : Unit, X) :: up) :=
  Meas.expect_map _ _ _

/-- **The recursion for `V_L`, written out**: the present power counts while the move lasts, and
then the mean over the next place, discounted.

* `A`, `Ar`, `X`: the actions of the human, those of the robot, and the places (implicit)
* `w`, `hw`: the world and its laws (the first implicit)
* `m`, `v`, `l`: the numbers, and the values where play ends (implicit)
* `hξ`: `ξ` is positive
* `p`, `hp`: a policy (the first implicit)
* `V`, `W`: the numbers of goals and the values of `V_L` (implicit)
* `x`, `hx`: a place where play does not end (the first implicit)
* `hV`: the number of goals there is positive
* `h`: the recursion for `V_L` holds there

The result is an equation. -/
theorem low_step (hw : w.Ok) (hξ : 0 < m.ξ) {p : Sit Unit (fun _ => X) → Ar → ℝ}
    (hp : (w.data m v l).Laws p) {V : Unit → Sit Unit (fun _ => X) → ℝ}
    {W : Sit Unit (fun _ => X) → ℝ} {x : X} (hx : w.ends x = false)
    (hV : 0 < V () [⟨(), x⟩]) (h : (w.data m v l).LowsOn {[⟨(), x⟩]} p V W) :
    W [⟨(), x⟩] = V () [⟨(), x⟩] ^ (-(m.η / m.ζ)) * stayExp m.ωr 1 + Real.exp (-m.ωr) *
      ∑ r ∈ w.acts x, p [⟨(), x⟩] r * Meas.expect (w.law x (w.idle x) r) fun y => W [⟨(), y⟩] := by
  have hP : (w.data m v l).powerOf V [⟨(), x⟩] = 1 / m.ζ * Real.logb 2 (V () [⟨(), x⟩]) := by
    show -(1 / m.ξ) * Real.logb 2 (∑ _h : Unit, 1 * (2 : ℝ) ^ (-(m.ξ * (1 / m.ζ *
      Real.logb 2 (V () [⟨(), x⟩]))))) = _
    rw [Fintype.sum_unique, one_mul, Real.logb_rpow two_pos (by norm_num)]
    field_simp
  have h2 : (2 : ℝ) ^ (-(m.η * (1 / m.ζ * Real.logb 2 (V () [⟨(), x⟩])))) =
      V () [⟨(), x⟩] ^ (-(m.η / m.ζ)) := by
    rw [show -(m.η * (1 / m.ζ * Real.logb 2 (V () [⟨(), x⟩]))) =
      Real.logb 2 (V () [⟨(), x⟩]) * -(m.η / m.ζ) by ring,
      Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) hV]
  have h3 : ∀ r, (w.data m v l).lowAfter V W ⟨(), x⟩ [] r =
      V () [⟨(), x⟩] ^ (-(m.η / m.ζ)) * stayExp m.ωr 1 + Real.exp (-m.ωr) *
        Meas.expect (w.law x (w.idle x) r) fun y => W [⟨(), y⟩] := by
    intro r
    show Meas.expect (Meas.map (fun y => ((1 : ℝ), y)) (w.law x (w.idle x) r)) (fun m' =>
      (2 : ℝ) ^ (-(m.η * (w.data m v l).powerOf V [⟨(), x⟩])) * stayExp m.ωr m'.1 +
        expFactor m.ωr m'.1 * W [⟨(), m'.2⟩]) = _
    rw [Meas.expect_map, hP, h2]
    show Meas.expect _ (fun y => V () [⟨(), x⟩] ^ (-(m.η / m.ζ)) * stayExp m.ωr 1 +
      expFactor m.ωr 1 * W [⟨(), y⟩]) = _
    rw [Meas.expect_add_fun, expect_const, (hw.law _ _ _).2, one_mul, expect_mul_left, expFactor,
      mul_one]
  refine (h.move ⟨(), x⟩ [] (Finset.mem_singleton_self _) (moves hx [])).trans ?_
  show ∑ r ∈ w.acts x, p [⟨(), x⟩] r * (w.data m v l).lowAfter V W ⟨(), x⟩ [] r = _
  rw [Finset.sum_congr rfl fun r _ => by rw [h3 r, mul_add], Finset.sum_add_distrib,
    ← Finset.sum_mul, (laws_acts hp hx []).2, one_mul, Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun r _ => by ring)

/-- **The note's rule for a robot with two actions**: the chance of the first one is
`b ^ γ / (a ^ γ + b ^ γ)` with `γ = β / η`, where `a` and `b` are the means of `V_L` after the first
and after the second. So the action with the lower mean gets the greater chance.

* `β`, `η`: the numbers of the rule (implicit)
* `W`: the mean of `V_L` after each action (implicit)
* `h`: these means are positive

The result is an equation. -/
theorem rule_two {β η : ℝ} {W : Bool → ℝ} (h : ∀ r, 0 < W r) :
    softRule (Finset.univ : Finset Bool) β (fun r => levelL η (W r)) true =
      W false ^ (β / η) / (W true ^ (β / η) + W false ^ (β / η)) := by
  have e : ∀ r, (2 : ℝ) ^ (β * levelL η (W r)) = (W r ^ (β / η))⁻¹ := fun r => by
    rw [levelL, show β * (-(1 / η) * Real.logb 2 (W r)) = Real.logb 2 (W r) * -(β / η) by ring,
      Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) (h r), Real.rpow_neg (h r).le]
  have h1 := (Real.rpow_pos_of_pos (h true) (β / η)).ne'
  have h2 := (Real.rpow_pos_of_pos (h false) (β / η)).ne'
  simp only [softRule, Finset.mem_univ, ite_true, Fintype.sum_bool, e]
  field_simp
  rw [add_comm]

end OneHumanWorld

end SafeAgents

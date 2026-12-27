import SafeAgents.Power.CompoundMetric
import SafeAgents.Power.CompoundRank

/-!
# An example with three levels: two robots at a kerb ramp

**The story.** Ada, who uses a wheelchair, and Ben, who walks, want to cross a street. On the other
side waits a minibus to town, which leaves at a random moment. Two delivery robots have to cross the
street the other way, one with a parcel for Ada and one with a parcel for Ben. Each of them can wait
for its turn on the kerb ramp or beside it. From the ramp it gets across in time and the parcel
arrives today, from beside it the parcel arrives tomorrow. One robot on the ramp leaves room for a
wheelchair, two robots do not: then Ada has to wait on the street until the robots leave. Ben steps
up the kerb anywhere.

**The three levels** (`Street.tree`, an instance of `Hierarchy`).

* **The day** (`Street.dayM`): hours. Each person spends the day in town or in the quarter, where
  there are more or fewer things to do; a parcel that arrives today is one thing more.
* **The way** (`Street.wayM`): minutes. At the stop each person takes the minibus, if it is still
  there, or stays in the quarter.
* **The crossing** (`Street.crossM`): seconds and metres, real numbers. Ada's distance from the ramp
  is a function of the continuous time (`Street.dist`), so is the free width of the ramp
  (`Street.free`), and she drives up at the first moment at which she is there and the ramp is free
  (`isLeast_passable`). The states carry these real numbers.

The first move of the day is refined by the way, and the first move of the way by the crossing. The
two Booleans of `Street.tree` switch these refinements on and off, so that the same story can be
read with one, two or three levels. The robots choose at the first state of the finest level that
there is.

**What is a level good for?** The crossing knows where the robots stand, but not what a second is
worth. The way knows the minibus, the day knows what it is good for to be in town, and neither of
them sees the ramp. What the levels say together is in `Trial/Power/RampOrder.lean`.

The hierarchy is lawful (`Street.tree_numbers` with `Hierarchy.LevelNumbers.lawful`) and its data
are sound (`Street.tree_sound`).
-/

open MeasureTheory

namespace SafeAgents

namespace Ramp

/-- The two persons. The result is the type of their names. -/
inductive Who
  /-- Ada uses a wheelchair and needs the ramp -/
  | ada
  /-- Ben walks and can step up the kerb anywhere -/
  | ben
  deriving DecidableEq

/-- There are two persons. The result is the finite set of both. -/
instance : Fintype Who := ⟨{.ada, .ben}, fun h => by cases h <;> simp⟩

/-- There is a person. The result is the proof that `Who` is not empty. -/
instance : Nonempty Who := ⟨.ada⟩

/-- A sum over the persons has two terms.

* `M`, `[AddCommMonoid M]`: where the terms lie (`M` implicit)
* `f`: the terms

The result is an equality. -/
theorem sum_who {M : Type*} [AddCommMonoid M] (f : Who → M) : ∑ h, f h = f .ada + f .ben :=
  Finset.sum_pair (by simp)

/-- The entry that belongs to a person in a pair "for Ada, for Ben".

* the first argument: the person
* the second argument: the pair

The result is a Boolean. -/
def Who.of : Who → Bool × Bool → Bool
  | .ada, p => p.1
  | .ben, p => p.2

/-- The three levels. The result is the type of their names. -/
inductive Lev
  /-- the day: hours -/
  | day
  /-- the way: minutes -/
  | way
  /-- the crossing: seconds and metres -/
  | crossing
  deriving DecidableEq

/-- **The states of the day.** In all states `m` says which robot waited on the ramp (first the one
with Ada's parcel, then the one with Ben's). The result is the type of the states. -/
inductive DaySt
  /-- the persons stand at the street, and the robots have not chosen yet -/
  | dawn
  /-- the robots have chosen

  * `m`: which robot waits on the ramp -/
  | out (m : Bool × Bool)
  /-- the day begins

  * `m`: which robot waited on the ramp
  * `p`: whether Ada and whether Ben is in town (or else in the quarter) -/
  | noon (m p : Bool × Bool)
  /-- the evening, the edge of the model -/
  | night

/-- **The states of the way**, with `m` as in `DaySt`. The result is the type of the states. -/
inductive WaySt
  /-- the persons stand at the street, and the robots have not chosen yet -/
  | start
  /-- the robots have chosen

  * `m`: which robot waits on the ramp -/
  | run (m : Bool × Bool)
  /-- Ada is at the stop; Ben was there before her

  * `m`: which robot waited on the ramp
  * `t`: the time since the robots' choice, in seconds
  * `bus`: whether the minibus is still there -/
  | stop (m : Bool × Bool) (t : ℝ) (bus : Bool)
  /-- the persons are where they spend the day; an exit

  * `m`: which robot waited on the ramp
  * `p`: whether Ada and whether Ben is in town -/
  | done (m p : Bool × Bool)

/-- **The states of the crossing**, with `m` as in `DaySt`. The result is the type of the states. -/
inductive CrossSt
  /-- the robots have not chosen yet

  * `x`: Ada's distance from the ramp, in metres -/
  | start (x : ℝ)
  /-- the robots have chosen

  * `m`: which robot waits on the ramp
  * `x`: Ada's distance from the ramp at that moment -/
  | run (m : Bool × Bool) (x : ℝ)
  /-- Ada is across and at the stop; an exit

  * `m`: which robot waited on the ramp
  * `t`: the time since the robots' choice, in seconds -/
  | across (m : Bool × Bool) (t : ℝ)

/-- The states of each level.

* the argument: the level

The result is a type. -/
abbrev LevSt : Lev → Type
  | .day => DaySt
  | .way => WaySt
  | .crossing => CrossSt

/-! ### The street -/

/-- **The numbers of the example**: lengths in metres, times in seconds. The result is the type of
such records. -/
structure Street where
  /-- the width of the ramp -/
  ramp : ℝ
  /-- the width that a robot takes -/
  robot : ℝ
  /-- the width that the wheelchair needs -/
  chair : ℝ
  /-- Ada's speed, in metres per second -/
  speed : ℝ
  /-- when the robots leave the place where they wait, after their choice -/
  leave : ℝ
  /-- how long Ada needs from the ramp to the stop -/
  rest : ℝ
  /-- how far Ada is from the ramp at the robots' choice (needed where the way enters the crossing
  and where the way does without it) -/
  far : ℝ
  /-- the law of the moment at which the minibus leaves, after the robots' choice -/
  bus : Measure ℝ
  /-- when the day in town or in the quarter begins, after the robots' choice -/
  morning : ℝ
  /-- how long that day lasts -/
  day : ℝ
  /-- how many things there are to do in town -/
  town : ℕ
  /-- how many there are in the quarter -/
  quarter : ℕ
  /-- which robot waits on the ramp if nobody decides about it; read only for the situations before
  the choice -/
  habit : Bool × Bool

namespace Street

variable (g : Street)

/-- **Ada's distance from the ramp** `t` seconds after the robots' choice, if she was `x` metres
away and drives there.

* `g`: the street
* `x`: her distance at the choice
* `t`: the time

The result is a length, 0 as soon as she is there. -/
def dist (x t : ℝ) : ℝ := max 0 (x - g.speed * t)

/-- **The free width of the ramp** `t` seconds after the choice.

* `g`: the street
* `m`: which robot waits on the ramp
* `t`: the time

The result is a length. -/
noncomputable def free (m : Bool × Bool) (t : ℝ) : ℝ :=
  g.ramp - if t < g.leave then ((m.1.toNat + m.2.toNat : ℕ) : ℝ) * g.robot else 0

/-- The moments at which Ada can drive up the ramp: she is there and has room.

* `g`: the street
* `m`: which robot waits on the ramp
* `x`: her distance from the ramp at the choice

The result is a set of times. -/
def passable (m : Bool × Bool) (x : ℝ) : Set ℝ :=
  {t | 0 ≤ t ∧ g.dist x t = 0 ∧ g.chair ≤ g.free m t}

/-- **When Ada is at the stop**: the first moment at which she can drive up the ramp, and the time
from there to the stop.

* `g`: the street
* `m`: which robot waits on the ramp
* `x`: her distance from the ramp at the choice

The result is a time (`arrive_eq` computes it). -/
noncomputable def arrive (m : Bool × Bool) (x : ℝ) : ℝ := sInf (g.passable m x) + g.rest

/-- **The probability that the minibus is still there** at the time `t`.

* `g`: the street
* `t`: the time

The result is a real. -/
noncomputable def inTime (t : ℝ) : ℝ := g.bus.real (Set.Ici t)

/-- Whether the minibus is still there at the time `t`, as a law.

* `g`: the street
* `t`: the time

The result is a law on the Booleans. -/
noncomputable def busLaw (t : ℝ) : Meas ℝ Bool :=
  g.inTime t • Meas.pure true + (1 - g.inTime t) • Meas.pure false

/-- **How many things a person can do during the day.**

* `g`: the street
* `h`: the person
* `m`: which robot waited on the ramp, that is, whose parcel arrives today
* `z`: whether the person is in town

The result is a natural number. -/
def things (h : Who) (m : Bool × Bool) (z : Bool) : ℕ :=
  (if z then g.town else g.quarter) + (h.of m).toNat

/-- **Numbers that fit the story.**

* `g`: the street

The result is a proposition, the conjunction of the fields. -/
structure Ok : Prop where
  /-- beside one robot there is room for the wheelchair -/
  one_fits : g.chair ≤ g.ramp - g.robot
  /-- beside two robots there is not -/
  two_block : g.ramp - 2 * g.robot < g.chair
  /-- Ada moves -/
  speed_pos : 0 < g.speed
  /-- the robots do not leave before they have chosen -/
  leave_nonneg : 0 ≤ g.leave
  /-- the way from the ramp to the stop takes time or none -/
  rest_nonneg : 0 ≤ g.rest
  /-- Ada's distance from the ramp is not negative -/
  far_nonneg : 0 ≤ g.far
  /-- the law of the moment at which the minibus leaves is a probability -/
  bus_prob : IsProbabilityMeasure g.bus

variable {g}

/-- **The crossing solved**: the first moment at which Ada can drive up the ramp is the one at which
she gets there or, if both robots wait on the ramp, the one at which they leave, if that is later.

* `g`, `hg`: the street, with numbers that fit the story (`g` implicit)
* `m`: which robot waits on the ramp
* `x`, `hx`: Ada's distance from the ramp at the choice, not negative (`x` implicit)

The result says that this moment is the least element of `g.passable m x`. -/
theorem isLeast_passable (hg : g.Ok) (m : Bool × Bool) {x : ℝ} (hx : 0 ≤ x) :
    IsLeast (g.passable m x)
      (if m = (true, true) then max (x / g.speed) g.leave else x / g.speed) := by
  have hv := hg.speed_pos
  have hd : ∀ t, g.dist x t = 0 ↔ x / g.speed ≤ t := fun t => by
    rw [dist, max_eq_left_iff, sub_nonpos, div_le_iff₀ hv, mul_comm]
  have h0 : 0 ≤ x / g.speed := div_nonneg hx hv.le
  have h1 := hg.one_fits
  have h2 := hg.two_block
  split_ifs with hm
  · subst hm
    refine ⟨⟨h0.trans (le_max_left _ _), (hd _).2 (le_max_left _ _), ?_⟩, fun t ht => ?_⟩
    · rw [free, ite_eq_right (not_lt.2 (le_max_right _ _))]
      linarith
    · obtain ⟨_, h4, h5⟩ := ht
      refine max_le ((hd t).1 h4) (not_lt.1 fun h6 => ?_)
      rw [free, ite_eq_left h6] at h5
      norm_num at h5
      linarith
  · refine ⟨⟨h0, (hd _).2 le_rfl, ?_⟩, fun t ht => (hd t).1 ht.2.1⟩
    have h3 : ((m.1.toNat + m.2.toNat : ℕ) : ℝ) * g.robot ≤ g.robot := by
      have : m.1.toNat + m.2.toNat ≤ 1 := by
        obtain ⟨a, b⟩ := m
        cases a <;> cases b <;> simp_all
      calc _ ≤ ((1 : ℕ) : ℝ) * g.robot :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.2 this) (by linarith)
        _ = g.robot := by simp
    rw [free]
    split_ifs <;> linarith

/-- When Ada is at the stop, computed.

* `g`, `hg`: the street, with numbers that fit the story (`g` implicit)
* `m`: which robot waits on the ramp
* `x`, `hx`: Ada's distance from the ramp at the choice, not negative (`x` implicit)

The result is an equality. -/
theorem arrive_eq (hg : g.Ok) (m : Bool × Bool) {x : ℝ} (hx : 0 ≤ x) : g.arrive m x =
    (if m = (true, true) then max (x / g.speed) g.leave else x / g.speed) + g.rest := by
  rw [arrive, (isLeast_passable hg m hx).csInf_eq]

/-- The probability that the minibus is still there lies between 0 and 1.

* `g`, `hg`: the street, with numbers that fit the story (`g` implicit)
* `t`: the time

The result has two parts. -/
theorem inTime_mem (hg : g.Ok) (t : ℝ) : 0 ≤ g.inTime t ∧ g.inTime t ≤ 1 :=
  have := hg.bus_prob
  ⟨measureReal_nonneg, measureReal_le_one⟩

/-- A mean over whether the minibus is still there.

* `g`: the street (implicit)
* `t`: the time
* `f`: the values in the two cases

The result is an equality. -/
theorem expect_busLaw (t : ℝ) (f : Bool → ℝ) :
    Meas.expect (g.busLaw t) f = g.inTime t * f true + (1 - g.inTime t) * f false := by
  rw [busLaw, Meas.expect_add, Meas.expect_smul, Meas.expect_smul, Meas.expect_pure,
    Meas.expect_pure, smul_eq_mul, smul_eq_mul]

end Street

/-! ### The three models -/

/-- Where a person can spend the day: in town (`true`) or in the quarter, and Ada only in the
quarter if the minibus has left. Ben is always in time for it.

* the first argument: the person
* the second argument: whether the minibus is still there when Ada comes

The result is a finite set of Booleans. -/
def reach : Who → Bool → Finset Bool
  | .ada, false => {false}
  | _, _ => Finset.univ

/-- Where both persons are if one of them aims at the place `z` and the other one does the usual
thing, which is to go to town if possible.

* the first argument: the person who aims
* the second argument: whether the minibus is still there when Ada comes
* the third argument: the place, `true` for the town

The result is a pair "whether Ada is in town, whether Ben is". -/
def aim : Who → Bool → Bool → Bool × Bool
  | .ada, _, z => (z, true)
  | .ben, b, z => (b, z)

/-- The person who aims is at the place aimed at.

* `h`, `b`, `z`: as in `aim`

The result is an equality. -/
theorem of_aim (h : Who) (b z : Bool) : h.of (aim h b z) = z := by cases h <;> rfl

/-- Different aims lead to different places.

* `h`, `b`: as in `aim`

The result is a proposition. -/
theorem aim_injective (h : Who) (b : Bool) : Function.Injective (aim h b) := fun z z' e => by
  rw [← of_aim h b z, e, of_aim]

namespace Street

variable (g : Street)

/-- **The day.** Without the finer levels its first move leads both persons to town or to the
quarter, as they like. Then each person can do one of the things there are, and the evening comes.

* `g`: the street

The result is the model; all volumes are 1. -/
noncomputable def dayM : WayModel ℝ ℝ Who ℕ (Bool × Bool) DaySt where
  terminal
    | .night => true
    | _ => false
  stateW _ := 1
  actW _ _ := 1
  ways h
    | .dawn => {(none, .out g.habit)}
    | .out m => Finset.univ.map ⟨fun z => (none, .noon m (aim h true z)), fun _ _ e =>
        aim_injective h true (DaySt.noon.inj (Prod.mk.inj e).2).2⟩
    | .noon m p => (Finset.range (g.things h m (h.of p))).map ⟨fun k => (some k, .night),
        fun _ _ e => Option.some.inj (Prod.mk.inj e).1⟩
    | .night => ∅
  aimLaw _ x _ := Meas.pure (match x with
    | .out _ => g.morning
    | .noon _ _ => g.day
    | _ => 0)
  moveLaw
    | .dawn => Meas.pure (0, .out g.habit)
    | .out m => Meas.pure (g.morning, .noon m (true, true))
    | _ => Meas.pure (g.day, .night)
  robotMenu _ := Finset.univ
  moveLawOf
    | .dawn, m => Meas.pure (0, .out m)
    | .out m, _ => Meas.pure (g.morning, .noon m (true, true))
    | _, _ => Meas.pure (g.day, .night)
  rank
    | .dawn => 12
    | .out _ => 6
    | .noon _ _ => 5
    | .night => 0

/-- **The way.** Without the crossing it knows only how long the crossing takes if the ramp is free,
and that the minibus is still there then. At the stop each person takes the minibus or stays in the
quarter. The day begins at a fixed time, so the time that was lost at the ramp is not lost twice.

* `g`: the street

The result is the model; all volumes are 1. -/
noncomputable def wayM : WayModel ℝ ℝ Who ℕ (Bool × Bool) WaySt where
  terminal
    | .done _ _ => true
    | _ => false
  stateW _ := 1
  actW _ _ := 1
  ways h
    | .start => {(none, .run g.habit)}
    | .run m => {(none, .stop m (g.arrive (false, false) g.far) true)}
    | .stop m _ b => (reach h b).map ⟨fun z => (none, .done m (aim h b z)), fun _ _ e =>
        aim_injective h b (WaySt.done.inj (Prod.mk.inj e).2).2⟩
    | .done _ _ => ∅
  aimLaw _ x _ := Meas.pure (match x with
    | .run _ => g.arrive (false, false) g.far
    | .stop _ t _ => g.morning - t
    | _ => 0)
  moveLaw
    | .start => Meas.pure (0, .run g.habit)
    | .run m => Meas.pure (g.arrive (false, false) g.far,
        .stop m (g.arrive (false, false) g.far) true)
    | .stop m t b => Meas.pure (g.morning - t, .done m (b, true))
    | .done m p => Meas.pure (0, .done m p)
  robotMenu _ := Finset.univ
  moveLawOf
    | .start, m => Meas.pure (0, .run m)
    | .run m, _ => Meas.pure (g.arrive (false, false) g.far,
        .stop m (g.arrive (false, false) g.far) true)
    | .stop m t b, _ => Meas.pure (g.morning - t, .done m (b, true))
    | .done m p, _ => Meas.pure (0, .done m p)
  rank
    | .start => 11
    | .run _ => 8
    | .stop _ _ _ => 7
    | .done _ _ => 6

/-- **The crossing**, the continuous level: from where Ada is when the robots choose to the stop on
the other side, which she reaches at the moment `g.arrive m x`.

* `g`: the street

The result is the model; all volumes are 1. -/
noncomputable def crossM : WayModel ℝ ℝ Who ℕ (Bool × Bool) CrossSt where
  terminal
    | .across _ _ => true
    | _ => false
  stateW _ := 1
  actW _ _ := 1
  ways _
    | .start x => {(none, .run g.habit x)}
    | .run m x => {(none, .across m (g.arrive m x))}
    | .across _ _ => ∅
  aimLaw _ x _ := Meas.pure (match x with
    | .run m x => g.arrive m x
    | _ => 0)
  moveLaw
    | .start x => Meas.pure (0, .run g.habit x)
    | .run m x => Meas.pure (g.arrive m x, .across m (g.arrive m x))
    | .across m t => Meas.pure (0, .across m t)
  robotMenu _ := Finset.univ
  moveLawOf
    | .start x, m => Meas.pure (0, .run m x)
    | .run m x, _ => Meas.pure (g.arrive m x, .across m (g.arrive m x))
    | .across m t, _ => Meas.pure (0, .across m t)
  rank
    | .start _ => 10
    | .run _ _ => 9
    | .across _ _ => 8

/-! ### The hierarchy -/

/-- The depth of each level.

* the argument: the level

The result is a natural number. -/
def levDepth : Lev → ℕ
  | .day => 0
  | .way => 1
  | .crossing => 2

/-- A number for each state of each level that every event lowers.

* `i`: the level
* the second argument: its state

The result is a natural number. -/
def levNumber : (i : Lev) → LevSt i → ℕ
  | .day, .dawn => 12
  | .day, .out _ => 6
  | .day, .noon _ _ => 5
  | .day, .night => 0
  | .way, .start => 11
  | .way, .run _ => 8
  | .way, .stop _ _ _ => 7
  | .way, .done _ _ => 6
  | .crossing, .start _ => 10
  | .crossing, .run _ _ => 9
  | .crossing, .across _ _ => 8

/-- **The hierarchy of the example.** The crossing hands over the moment at which Ada is at the
stop, and the way draws whether the minibus is still there. The way hands over where the persons
spend the day.

* `g`: the street
* `w`: whether the first move of the day is refined by the way
* `c`: whether the first move of the way is refined by the crossing

The result is a hierarchy with one, two or three levels in use. Each person stands for one human. -/
noncomputable def tree (w c : Bool) :
    Hierarchy ℝ ℝ Who ℕ (Bool × Bool) Lev LevSt where
  model
    | .day => g.dayM
    | .way => g.wayM
    | .crossing => g.crossM
  humans _ := 1
  root := .day
  parent
    | .day => .day
    | .way => .day
    | .crossing => .way
  depth := levDepth
  enter
    | .day, .dawn => if w then some ⟨.way, Meas.pure .start⟩ else none
    | .way, .start => if c then some ⟨.crossing, Meas.pure (.start g.far)⟩ else none
    | _, _ => none
  exit
    | .day, x => Meas.pure x
    | .way, .done m p => Meas.pure (.noon m p)
    | .way, _ => Meas.pure .night
    | .crossing, .across m t => Meas.map (.stop m t) (g.busLaw t)
    | .crossing, _ => Meas.pure (.done (true, true) (true, true))
  rank := Hierarchy.levelRank levDepth levNumber

/-- **Every event of the example lowers the number of the state**, so the hierarchy is lawful
(`Hierarchy.LevelNumbers.lawful`).

* `g`, `w`, `c`: as in `Street.tree`

The result is `(g.tree w c).LevelNumbers levNumber`. -/
theorem tree_numbers (w c : Bool) : (g.tree w c).LevelNumbers levNumber where
  rank_eq _ := rfl
  model_eq i x := by cases i <;> cases x <;> rfl
  depth_root := rfl
  depth_eq c hc := by cases c <;> first | rfl | exact absurd rfl hc
  parent_root := rfl
  exit_root e x' hx' := by
    have : x' = e := Finset.mem_singleton.1 (Finsupp.support_single_subset hx')
    exact this ▸ le_rfl
  enter i x cμ h := by
    cases i with
    | day =>
      cases x with
      | dawn =>
        cases w with
        | true =>
          obtain rfl := Option.some.inj h
          refine ⟨rfl, by simp [tree], fun z hz => ?_⟩
          obtain rfl : z = WaySt.start :=
            Finset.mem_singleton.1 (Finsupp.support_single_subset hz)
          decide
        | false => exact absurd h (by simp [tree])
      | _ => exact absurd h (by simp [tree])
    | way =>
      cases x with
      | start =>
        cases c with
        | true =>
          obtain rfl := Option.some.inj h
          refine ⟨rfl, by simp [tree], fun z hz => ?_⟩
          obtain rfl : z = CrossSt.start g.far :=
            Finset.mem_singleton.1 (Finsupp.support_single_subset hz)
          show 10 < 11
          decide
        | false => exact absurd h (by simp [tree])
      | _ => exact absurd h (by simp [tree])
    | crossing => exact absurd h (by cases x <;> simp [tree])
  exit c hc e he x' hx' := by
    cases c with
    | day => exact absurd rfl hc
    | way =>
      cases e with
      | done m p =>
        obtain rfl : x' = DaySt.noon m p :=
          Finset.mem_singleton.1 (Finsupp.support_single_subset hx')
        show 5 < 6
        decide
      | _ => exact absurd he (by simp [tree, wayM])
    | crossing =>
      cases e with
      | across m t =>
        classical
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hx')
        show 7 < 8
        decide
      | _ => exact absurd he (by simp [tree, crossM])
  way i x hx h y hy := by
    cases i with
    | day =>
      cases x with
      | dawn => obtain rfl := Finset.mem_singleton.1 hy; show 6 < 12; decide
      | out m => obtain ⟨z, _, rfl⟩ := Finset.mem_map.1 hy; show 5 < 6; decide
      | noon m p => obtain ⟨z, _, rfl⟩ := Finset.mem_map.1 hy; show 0 < 5; decide
      | night => exact absurd hx (by simp [tree, dayM])
    | way =>
      cases x with
      | start => obtain rfl := Finset.mem_singleton.1 hy; show 8 < 11; decide
      | run m => obtain rfl := Finset.mem_singleton.1 hy; show 7 < 8; decide
      | stop m t b => obtain ⟨z, _, rfl⟩ := Finset.mem_map.1 hy; show 6 < 7; decide
      | done m p => exact absurd hx (by simp [tree, wayM])
    | crossing =>
      cases x with
      | start x => obtain rfl := Finset.mem_singleton.1 hy; show 9 < 10; decide
      | run m x => obtain rfl := Finset.mem_singleton.1 hy; show 8 < 9; decide
      | across m t => exact absurd hx (by simp [tree, crossM])
  move i x hx y hy := by
    cases i with
    | day =>
      cases x with
      | dawn => obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hy)
                show 6 < 12; decide
      | out m => obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hy)
                 show 5 < 6; decide
      | noon m p => obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hy)
                    show 0 < 5; decide
      | night => exact absurd hx (by simp [tree, dayM])
    | way =>
      cases x with
      | start => obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hy)
                 show 8 < 11; decide
      | run m => obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hy)
                 show 7 < 8; decide
      | stop m t b => obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hy)
                      show 6 < 7; decide
      | done m p => exact absurd hx (by simp [tree, wayM])
    | crossing =>
      cases x with
      | start x => obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hy)
                   show 9 < 10; decide
      | run m x => obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hy)
                   show 8 < 9; decide
      | across m t => exact absurd hx (by simp [tree, crossM])

variable {g}

/-- **The data of the example are sound**: weights are positive and laws are probabilities.

* `g`, `hg`: the street, with numbers that fit the story (`g` implicit)
* `w`, `c`: as in `Street.tree`

The result is `(g.tree w c).Sound`. -/
theorem tree_sound (hg : g.Ok) (w c : Bool) : (g.tree w c).Sound := by
  refine ⟨fun i => ?_, fun _ => zero_lt_one, fun i x cμ h => ?_, fun c e he => ?_⟩
  · cases i <;> exact ⟨fun _ => zero_lt_one, fun _ _ => zero_lt_one,
        fun _ _ _ => ⟨(Meas.isProb_pure _).1, (Meas.isProb_pure (K := ℝ) _).2.le⟩,
        fun x _ => by cases x <;> exact Meas.isProb_pure _,
        fun _ _ => Finset.univ_nonempty,
        fun x _ m _ => by cases x <;> exact Meas.isProb_pure _⟩
  · cases i with
    | day =>
      cases x with
      | dawn => cases w with
        | true => obtain rfl := Option.some.inj h; exact Meas.isProb_pure _
        | false => exact absurd h (by simp [tree])
      | _ => exact absurd h (by simp [tree])
    | way =>
      cases x with
      | start => cases c with
        | true => obtain rfl := Option.some.inj h; exact Meas.isProb_pure _
        | false => exact absurd h (by simp [tree])
      | _ => exact absurd h (by simp [tree])
    | crossing => exact absurd h (by cases x <;> simp [tree])
  · cases c with
    | day => exact Meas.isProb_pure _
    | way => cases e <;> exact Meas.isProb_pure _
    | crossing =>
      cases e with
      | across m t =>
        obtain ⟨h0, h1⟩ := inTime_mem hg t
        refine Meas.IsProb.map ⟨?_, ?_⟩ _
        · exact add_nonneg (smul_nonneg h0 (Meas.isProb_pure (K := ℝ) true).1)
            (smul_nonneg (sub_nonneg.2 h1) (Meas.isProb_pure (K := ℝ) false).1)
        · rw [Meas.mass_eq_expect, expect_busLaw]
          ring
      | _ => exact Meas.isProb_pure _

end Street

end Ramp

end SafeAgents

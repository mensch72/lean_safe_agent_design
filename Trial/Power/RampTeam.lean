import Trial.Rules.HierTeamArranged
import Trial.Rules.TeamExamples
import Trial.Power.RampCount

/-!
# The two robots at the kerb ramp as a team, each with its own rule

In the example of the kerb ramp (`notes/example-ramp.md`; `Trial/Power/RampModel.lean`,
`RampCount.lean`) two delivery robots wait for a parcel, each on a ramp or beside it, while Ada
needs the ramp to catch her minibus. There the two robots choose one joint action. Here each has an
action of its own, a principal of its own and the rule that assists within limits
(`Trial/Rules/HierTeam.lean`, `HierTeamArranged.lean`), on the same three levels: the day, the way
and the crossing, the last one with a continuum of places for Ada. The file sets this up; what the
robots then do is in `Trial/Power/RampLimits.lean`.

* `Ramp.Street.split`, `Ramp.Street.play`: the hierarchy with an action for each robot, ended at
  noon, with the metric's count of the time after noon as values at the end.
* `Ramp.Street.courier`, `Ramp.Street.couriers`: one robot with its rule, and the two as a team. A
  robot's owner gains `u` if today's parcel arrives by noon. The harm in question is that Ada misses
  the minibus. `Ramp.Street.couriers_ok`, `Ramp.Street.play_sound`: all general theorems on teams
  apply.
* `Ramp.Street.before`, `Ramp.Street.placed`: the situation in which the robots choose, and the one
  right after it, for a model with the crossing or without it.
* **After the choice everything is settled**, whatever the robots do later:
  `Ramp.Street.harmChance_placed` and `leastHarm_placed` (the chance of the harm, and the least one
  that is left), `utility_placed`, `assist_before` (what the owners gain today), `VL_placed` (the
  long-term powerlessness is the closed form of the example), `unprevented_placed` (what an overseer
  can no longer prevent). *Reason:* `Ramp.Street.through`: a number that is handed on where levels
  end is, after the choice, the mean of its two values at noon.

Two readings are fixed here. The count of the moment of the choice itself is taken with the place
that the robots usually choose; it plays no role, because the choice takes no time. A time that
would be negative counts as 0; this happens only in states that are never reached.
-/

namespace SafeAgents

namespace Ramp

open Hierarchy Constrained Finset HierProposal
open Responsibility (lmin lmax)
open Constrained.TeamRule (together)

/-! ### Two separate choices -/

/-- The places of the two robots as the example writes them: first Ada's robot, then Ben's.

* `a`: what each robot does

The result is the pair. -/
def pair (a : Bool → Bool) : Bool × Bool := (a false, a true)

/-- Whose robot it is: `false` is Ada's, `true` is Ben's. -/
def owner : Bool → Who
  | false => .ada
  | true => .ben

/-- A person's entry of the pair of places is what the own robot does.

* `a`: what each robot does
* `i`: the robot

The result is an equation. -/
theorem of_pair (a : Bool → Bool) (i : Bool) : (owner i).of (pair a) = a i := by cases i <;> rfl

/-- **Where the robots choose their places**: at dawn, at the start of the way and at the start of
the crossing. Elsewhere they have nothing to decide in this example.

* `i`: the level and its state

The result is a truth value. -/
def choosing : (i : Lev) → LevSt i → Bool
  | .day, .dawn => true
  | .way, .start => true
  | .crossing, .start _ => true
  | _, _ => false

/-- Noon, where the play of this example ends. What comes after it is in the values there.

* `i`: the level and its state

The result is a truth value. -/
def atNoon : (i : Lev) → LevSt i → Bool
  | .day, .noon _ _ => true
  | _, _ => false

/-- The places a robot can choose from: on the ramp (`true`) or beside it (`false`) where there is a
choice, only the second one elsewhere.

* `i`, `x`: the level and its state

The result is the menu. -/
def places (i : Lev) (x : LevSt i) : Finset Bool := if choosing i x then univ else {false}

/-- There is always a place to choose.

* `i`, `x`: the level and its state

The result says that the menu is not empty. -/
theorem places_nonempty (i : Lev) (x : LevSt i) : (places i x).Nonempty := by
  unfold places
  split_ifs
  · exact univ_nonempty
  · exact singleton_nonempty _

/-- **The harm in question**: it is noon and Ada is not in town, because the minibus left without
her. -/
def missed : Sit Lev LevSt → Bool
  | ⟨.day, .noon _ p⟩ :: _ => !p.1
  | _ => false

/-- What today's parcel is worth to a robot's owner: `u` if it has arrived by noon, 0 if not. It
arrives exactly if the own robot waited on the ramp.

* `u`: what a parcel is worth
* `i`: the robot

The result is a real. -/
def brought (u : ℝ) (i : Bool) : Sit Lev LevSt → ℝ
  | ⟨.day, .noon m _⟩ :: _ => if (owner i).of m then u else 0
  | _ => 0

/-- Whether a person is in town at noon.

* `h`: the person

The result is a truth value. -/
def inTown (h : Who) : Sit Lev LevSt → Bool
  | ⟨.day, .noon _ p⟩ :: _ => h.of p
  | _ => false

namespace Street

variable (g : Street)

/-- **The hierarchy of the example with an action for each robot**: the day, the way and the
crossing as before, but instead of one menu of joint actions each robot has its own menu, and the
play ends at noon.

* `g`: the street; its numbers fit the story where this is needed
* `w`: whether the model has the level of the way
* `c`: whether the model has the level of the crossing

The result is the hierarchy. -/
noncomputable def split (w c : Bool) : Hierarchy ℝ ℝ Who ℕ (Bool → Bool) Lev LevSt where
  model i :=
    { terminal := fun x => ((g.tree w c).model i).terminal x || atNoon i x
      stateW := ((g.tree w c).model i).stateW
      actW := ((g.tree w c).model i).actW
      ways := ((g.tree w c).model i).ways
      aimLaw := ((g.tree w c).model i).aimLaw
      moveLaw := ((g.tree w c).model i).moveLaw
      robotMenu := fun x => Fintype.piFinset fun _ => places i x
      moveLawOf := fun x a => Meas.map (fun m => (max 0 m.1, m.2))
        (((g.tree w c).model i).moveLawOf x (pair a))
      rank := ((g.tree w c).model i).rank }
  humans := (g.tree w c).humans
  root := (g.tree w c).root
  parent := (g.tree w c).parent
  depth := (g.tree w c).depth
  enter := (g.tree w c).enter
  exit := (g.tree w c).exit
  rank := (g.tree w c).rank

/-- The states of each level can be numbered so that every step leads to a smaller number, with the
numbers of the example.

* `g`: the street; its numbers fit the story where this is needed
* `w`: whether the model has the level of the way
* `c`: whether the model has the level of the crossing

The result says that these numbers fit. -/
theorem split_numbers (w c : Bool) : (g.split w c).LevelNumbers levNumber where
  rank_eq := (g.tree_numbers w c).rank_eq
  model_eq := (g.tree_numbers w c).model_eq
  depth_root := (g.tree_numbers w c).depth_root
  depth_eq := (g.tree_numbers w c).depth_eq
  parent_root := (g.tree_numbers w c).parent_root
  exit_root := (g.tree_numbers w c).exit_root
  enter := (g.tree_numbers w c).enter
  exit i hi e he := (g.tree_numbers w c).exit i hi e (by
    have h : atNoon i e = false := by
      cases i with
      | day => exact absurd rfl hi
      | _ => rfl
    have h1 : (((g.tree w c).model i).terminal e || atNoon i e) = true := he
    rwa [h, Bool.or_false] at h1)
  way i x hx := (g.tree_numbers w c).way i x (Bool.or_eq_false_iff.1 hx).1
  move i x hx := (g.tree_numbers w c).move i x (Bool.or_eq_false_iff.1 hx).1

/-- Every step leads to a state with a smaller number.

* `g`: the street; its numbers fit the story where this is needed
* `w`: whether the model has the level of the way
* `c`: whether the model has the level of the crossing
* `i`, `x`, `hx`: the level and a state at which the model goes on
* `m`: which robot waits on the ramp
* `y`: the next state

The result is an inequality. -/
theorem moves_down (w c : Bool) (i : Lev) (x : LevSt i)
    (hx : ((g.tree w c).model i).terminal x = false) (m : Bool × Bool) :
    ∀ y ∈ (((g.tree w c).model i).moveLawOf x m).support, levNumber i y.2 < levNumber i x := by
  intro y hy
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

/-- Also under every joint action of the two robots each step leads to a situation nearer to the
end.

* `g`: the street; its numbers fit the story where this is needed
* `w`: whether the model has the level of the way
* `c`: whether the model has the level of the crossing

The result says so for all levels. -/
theorem split_act (w c : Bool) : (g.split w c).ActLaw := fun i x up _ ht a _ m hm => by
  classical
  obtain ⟨m', hm', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hm)
  rw [(g.split_numbers w c).rank_eq, (g.split_numbers w c).rank_eq]
  exact Nat.add_lt_add_left
    (g.moves_down w c i x (Bool.or_eq_false_iff.1 ht).1 (pair a) m' hm') _

/-- What a person can choose from at noon, as the example counts it (`worth`). Elsewhere, where the
play does not end, the value is 1 and plays no role.

* `g`: the street; its numbers fit the story where this is needed
* `h`: the person

The result is a real. -/
noncomputable def countAtNoon (h : Who) : Sit Lev LevSt → ℝ
  | ⟨.day, .noon m p⟩ :: _ => g.worth h m (h.of p)
  | _ => 1

/-- The long-term powerlessness from noon on, as the example counts it (`later`). Elsewhere the
value is 1 and plays no role.

* `P`, `v`: the parameters of the metric and the value at the evening
* `g`: the street; its numbers fit the story where this is needed

The result is a real. -/
noncomputable def lowAtNoon (P : MetricPar) (v : ℝ) : Sit Lev LevSt → ℝ
  | ⟨.day, .noon m p⟩ :: _ => g.later P v m p
  | _ => 1

/-- **The play of the two robots**: the hierarchy `split`, the parameters of the metric, and what
comes after noon as values at its end.

* `P`, `v`: the parameters of the metric and the value at the evening
* `g`: the street; its numbers fit the story where this is needed
* `w`: whether the model has the level of the way
* `c`: whether the model has the level of the crossing

The result is the play. -/
noncomputable def play (w c : Bool) (P : MetricPar) (v : ℝ) :
    OpenHier Who ℕ (Bool → Bool) Lev LevSt where
  base := g.split w c
  aimOf i h x y _ := ((g.tree w c).model i).aimLaw h x y
  par := P
  edgeV := g.countAtNoon
  edgeVL := g.lowAtNoon P v

/-- The play is well formed: every step leads nearer to the end, and there is always a joint action.

* `P`, `v`: the parameters of the metric and the value at the evening
* `g`: the street; its numbers fit the story where this is needed
* `w`: whether the model has the level of the way
* `c`: whether the model has the level of the crossing

The result says that the conditions of `OpenHier.Ok` hold. -/
theorem play_ok (w c : Bool) (P : MetricPar) (v : ℝ) : (g.play w c P v).Ok where
  hand := (g.split_numbers w c).lawful.1.hand
  way := (g.split_numbers w c).lawful.1.way
  act := g.split_act w c
  menu s _ ht := by
    cases s with
    | nil => exact absurd ht (by simp [atEdge])
    | cons ix up => exact Fintype.piFinset_nonempty.2 fun _ => places_nonempty ix.1 ix.2

variable {g}

/-- At noon a person can choose from at least one thing.

* `g`: the street; its numbers fit the story where this is needed (implicit)
* `h`: the person
* `m`: which robot waited on the ramp, and who is in town
* `z`: whether the person is in town

The result is an inequality. -/
theorem one_le_worth (h : Who) (m : Bool × Bool) (z : Bool) : 1 ≤ g.worth h m z :=
  le_add_of_nonneg_right (Nat.cast_nonneg _)

/-- The powerlessness from noon on is positive.

* `P`, `v`: the parameters of the metric and the value at the evening (implicit)
* `g`: the street; its numbers fit the story where this is needed (implicit)
* `hP`: the parameters of the metric; they fit where this is needed
* `hday`: the day takes time
* `hv`: the value at the evening; not negative where this is needed
* `m`, `p`: which robot waited on the ramp, and who is in town

The result is an inequality. -/
theorem later_pos {P : MetricPar} (hP : Fits P) (hday : 0 < g.day) {v : ℝ} (hv : 0 ≤ v)
    (m p : Bool × Bool) : 0 < g.later P v m p := by
  have h1 : ∀ h z, 0 < g.worth h m z := fun h z => zero_lt_one.trans_le (one_le_worth h m z)
  have h2 : 0 < low2 P (g.worth .ada m p.1) (g.worth .ben m p.2) :=
    Real.rpow_pos_of_pos (add_pos (Real.rpow_pos_of_pos (h1 _ _) _)
      (Real.rpow_pos_of_pos (h1 _ _) _)) _
  have h3 : 0 < stayExp P.ωr g.day := div_pos (sub_pos.2 (by
    rw [expFactor, Real.exp_lt_one_iff]
    exact neg_neg_of_pos (mul_pos hP.ω_pos hday))) hP.ω_pos
  exact add_pos_of_pos_of_nonneg (mul_pos h2 h3) (mul_nonneg (Real.exp_pos _).le hv)

/-- The numbers of the play fit: weights are not negative, chances sum to 1, values at the end are
positive.

* `P`, `v`: the parameters of the metric and the value at the evening (implicit)
* `g`, `hg`: the street; its numbers fit the story where this is needed
* `hP`: the parameters of the metric; they fit where this is needed
* `hday`: the day takes time
* `hv`: the value at the evening; not negative where this is needed
* `w`: whether the model has the level of the way
* `c`: whether the model has the level of the crossing

The result says that the conditions of `OpenHier.Sound` hold. -/
theorem play_sound {P : MetricPar} (hg : g.Ok) (hP : Fits P) (hday : 0 < g.day) {v : ℝ}
    (hv : 0 ≤ v) (w c : Bool) : (g.play w c P v).Sound where
  stateW i x := by cases i <;> exact zero_le_one
  actW i h a := by cases i <;> exact zero_le_one
  unit := by
    show 0 ≤ P.p₀
    rw [hP.unit]
    exact zero_le_one
  zeta := hP.ζ_pos
  humans _ := zero_lt_one
  aim i h x y _ := by cases i <;> exact (Meas.isProb_pure _).1
  move i x _ a _ := Meas.IsProb.map (by cases i <;> cases x <;> exact Meas.isProb_pure _) _
  dur i x _ a _ m hm := by
    classical
    obtain ⟨m', _, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hm)
    exact le_max_left _ _
  handed s μ hμ := by
    cases s with
    | nil => exact absurd hμ (by simp [hand])
    | cons ix up =>
      obtain ⟨i, x⟩ := ix
      rw [hand_cons] at hμ
      split_ifs at hμ with ht
      · cases up with
        | nil => exact absurd hμ (by simp [exitStep])
        | cons jy up =>
          rw [← Option.some.inj hμ]
          refine Meas.IsProb.map ?_ _
          by_cases h : ((g.tree w c).model i).terminal x = true
          · exact (tree_sound hg w c).exit_prob i x h
          · cases i <;> cases x <;> first | exact Meas.isProb_pure _ | exact absurd rfl h
      · cases he : (g.split w c).enter i x with
        | none => exact absurd hμ (by simp [play, enterStep, he])
        | some cμ =>
          have h1 : Meas.map (fun z => (⟨cμ.1, z⟩ : Σ i, LevSt i) :: ⟨i, x⟩ :: up) cμ.2 = μ := by
            have := hμ
            simp only [play, enterStep, he, Option.map_some] at this
            exact Option.some.inj this
          rw [← h1]
          exact Meas.IsProb.map ((tree_sound hg w c).enter_prob i x cμ he) _
  rate := hP.ω_pos
  one_le_edge h s := by
    show 1 ≤ g.countAtNoon h s
    unfold countAtNoon
    split
    · exact one_le_worth _ _ _
    · exact le_rfl
  edge_pos s := by
    show 0 < g.lowAtNoon P v s
    unfold lowAtNoon
    split
    · exact later_pos hP hday hv _ _
    · exact zero_lt_one

/-! ### From the choice to the noon -/

variable (g) in
/-- **When Ada is at the stop, as the model says**: from her distance and the robots' places if the
model has the crossing, otherwise as on a day with a free ramp.

* `g`: the street; its numbers fit the story where this is needed
* `c`: whether the model has the level of the crossing
* `x`: Ada's distance from the ramp; not negative where this is needed
* `m`: which robot waits on the ramp

The result is a real. -/
noncomputable def time (c : Bool) (x : ℝ) (m : Bool × Bool) : ℝ :=
  if c then g.arrive m x else g.arrive (false, false) g.far

variable (g) in
/-- **The chance that Ada is in time for the minibus, as the model says**. Without the crossing the
model does not know that she can be late, so there it is 1.

* `g`, `c`, `x`, `m`: as in `time`

The result is a real. -/
noncomputable def chance (c : Bool) (x : ℝ) (m : Bool × Bool) : ℝ :=
  if c then g.inTime (g.arrive m x) else 1

/-- **The situation in which the robots choose their places**: at the start of the crossing with Ada
`x` metres away if the model has that level, otherwise at the start of the way.

* `c`: whether the model has the level of the crossing
* `x`: Ada's distance from the ramp; not negative where this is needed

The result is the situation. -/
def before (c : Bool) (x : ℝ) : Sit Lev LevSt :=
  if c then [⟨.crossing, .start x⟩, ⟨.way, .start⟩, ⟨.day, .dawn⟩]
  else [⟨.way, .start⟩, ⟨.day, .dawn⟩]

/-- The situation right after the robots have chosen their places.

* `c`: whether the model has the level of the crossing
* `x`: Ada's distance from the ramp; not negative where this is needed
* `m`: which robot waits on the ramp

The result is the situation. -/
def placed (c : Bool) (x : ℝ) (m : Bool × Bool) : Sit Lev LevSt :=
  if c then [⟨.crossing, .run m x⟩, ⟨.way, .start⟩, ⟨.day, .dawn⟩]
  else [⟨.way, .run m⟩, ⟨.day, .dawn⟩]

/-- Ada is not at the stop before the robots choose.

* `g`, `c`, `x`, `m`: as in `time`
* `hg`: the street; its numbers fit the story where this is needed

The result is an inequality. -/
theorem time_nonneg (hg : g.Ok) (c : Bool) (x : ℝ) (m : Bool × Bool) : 0 ≤ g.time c x m := by
  have h : ∀ m x, 0 ≤ g.arrive m x := fun m x =>
    add_nonneg (Real.sInf_nonneg fun t ht => ht.1) hg.rest_nonneg
  cases c <;> exact h _ _

/-- The chance that she is in time lies between 0 and 1.

* `g`, `c`, `x`, `m`: as in `time`
* `hg`: the street; its numbers fit the story where this is needed

The result has two parts. -/
theorem chance_mem (hg : g.Ok) (c : Bool) (x : ℝ) (m : Bool × Bool) :
    0 ≤ g.chance c x m ∧ g.chance c x m ≤ 1 := by
  cases c
  · exact ⟨zero_le_one, le_rfl⟩
  · exact inTime_mem hg _

variable (g) in
/-- **A state in which only time passes**: the robots have nothing to choose there, and the next
state and the time until then are certain.

* `g`: the street; its numbers fit the story where this is needed
* `w`: whether the model has the level of the way
* `c`: whether the model has the level of the crossing
* `i`, `x`, `x'`: the level, the state and the next one
* `d`: the time until then

Its fields are the conditions. -/
structure Quiet (w c : Bool) (i : Lev) (x x' : LevSt i) (d : ℝ) : Prop where
  /-- the model goes on at this state -/
  on : ((g.split w c).model i).terminal x = false
  /-- it enters no finer model there -/
  enter : (g.split w c).enter i x = none
  /-- the robots have nothing to choose -/
  set : choosing i x = false
  /-- the next state and the time until then -/
  law : ((g.tree w c).model i).moveLawOf x (false, false) = Meas.pure (d, x')

/-- After the choice at the crossing Ada needs the time that the example gives until she is at the
stop, and nothing else happens.

* `g`, `w`, `c`, `m`: as in `moves_down`
* `x`: Ada's distance from the ramp

The result says that the state is quiet. -/
theorem quiet_ramp (w c : Bool) (m : Bool × Bool) (x : ℝ) : g.Quiet w c .crossing (.run m x)
    (.across m (g.arrive m x)) (g.arrive m x) := ⟨rfl, rfl, rfl, rfl⟩

/-- If the model has no crossing, her way to the stop takes the time of a day with a free ramp, and
nothing else happens.

* `g`, `w`, `c`, `m`: as in `moves_down`

The result says that the state is quiet. -/
theorem quiet_walk (w c : Bool) (m : Bool × Bool) : g.Quiet w c .way (.run m)
    (.stop m (g.arrive (false, false) g.far) true) (g.arrive (false, false) g.far) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- From the stop to the end of the morning only time passes.

* `g`, `w`, `c`, `m`: as in `moves_down`
* `t`: when Ada is at the stop
* `b`: whether the minibus is still there

The result says that the state is quiet. -/
theorem quiet_stop (w c : Bool) (m : Bool × Bool) (t : ℝ) (b : Bool) :
    g.Quiet w c .way (.stop m t b) (.done m (b, true)) (g.morning - t) := ⟨rfl, rfl, rfl, rfl⟩

/-- At the end of the crossing the way goes on at the stop, with or without a minibus, each with its
chance.

* `g`, `w`, `c`, `m`: as in `moves_down`
* `t`: when Ada is at the stop
* `ky`, `jy`: the state of the way and that of the day

The result is an equation. -/
theorem hand_across (w c : Bool) (m : Bool × Bool) (t : ℝ) (ky jy : Σ i, LevSt i) :
    (g.split w c).hand [⟨.crossing, .across m t⟩, ky, jy] =
      some (Meas.map (fun x' => [(⟨.way, x'⟩ : Σ i, LevSt i), jy])
        (Meas.map (WaySt.stop m t) (g.busLaw t))) := rfl

/-- At the end of the way the day goes on at noon.

* `g`, `w`, `c`, `m`: as in `moves_down`
* `p`: which robot waited on the ramp, and who is in town
* `jy`: the state of the day

The result is an equation. -/
theorem hand_done (w c : Bool) (m p : Bool × Bool) (jy : Σ i, LevSt i) :
    (g.split w c).hand [⟨.way, .done m p⟩, jy] =
      some (Meas.map (fun x' => [(⟨.day, x'⟩ : Σ i, LevSt i)]) (Meas.pure (DaySt.noon m p))) := rfl

/-- **Numbers that are handed on**: if a number takes its mean where one level hands over to another
one, and a factor for the time that passes in quiet states, then right after the choice it is the
mean of its two values at noon, Ada in town or not, times the factors.

* `g`: the street; its numbers fit the story where this is needed (implicit)
* `w`: whether the model has the level of the way (implicit)
* `c`: whether the model has the level of the crossing (implicit)
* `f`: the number for each situation (implicit)
* `k`: the factor for the time that passes (implicit)
* `h1`, `h2`: the number is handed on in this way
* `x`: Ada's distance from the ramp; not negative where this is needed
* `m`: which robot waits on the ramp

The result is an equation. -/
theorem through {w c : Bool} {f : Sit Lev LevSt → ℝ} {k : ℝ → ℝ}
    (h1 : ∀ s μ, (g.split w c).hand s = some μ → f s = Meas.expect μ f)
    (h2 : ∀ (i : Lev) (x x' : LevSt i) (d : ℝ), g.Quiet w c i x x' d → ∀ up,
      f (⟨i, x⟩ :: up) = k (max 0 d) * f (⟨i, x'⟩ :: up)) (x : ℝ) (m : Bool × Bool) :
    f (placed c x m) = k (max 0 (g.time c x m)) * (k (max 0 (g.morning - g.time c x m)) *
      (g.chance c x m * f [⟨.day, .noon m (true, true)⟩] +
        (1 - g.chance c x m) * f [⟨.day, .noon m (false, true)⟩])) := by
  have h3 : ∀ p jy, f [⟨.way, .done m p⟩, jy] = f [⟨.day, .noon m p⟩] := fun p jy =>
    (h1 _ _ (hand_done w c m p jy)).trans
      ((Meas.expect_map _ _ _).trans (Meas.expect_pure _ _))
  have h4 : ∀ t b jy, f [⟨.way, .stop m t b⟩, jy] =
      k (max 0 (g.morning - t)) * f [⟨.day, .noon m (b, true)⟩] := fun t b jy =>
    (h2 _ _ _ _ (quiet_stop w c m t b) [jy]).trans (congrArg _ (h3 _ jy))
  cases c with
  | false =>
    refine (h2 _ _ _ _ (quiet_walk w false m) [⟨.day, .dawn⟩]).trans ?_
    rw [h4]
    simp [time, chance]
  | true =>
    refine (h2 _ _ _ _ (quiet_ramp w true m x) [⟨.way, .start⟩, ⟨.day, .dawn⟩]).trans ?_
    rw [h1 _ _ (hand_across w true m _ _ _), Meas.expect_map, Meas.expect_map, expect_busLaw,
      h4, h4]
    simp only [time, chance, ite_true]
    ring

/-! ### The functions of the rule at such a situation -/

variable {P : MetricPar} {v : ℝ}

/-- In a quiet state the model itself goes on: it is not at its end and enters no finer model.

* `P`, `v`: the parameters of the metric and the value at the evening (implicit)
* `g`, `w`, `c`, `i`, `x`, `x'`, `d`: as in `Quiet`
* `h`: a quiet state of a level, the next one and the time until then
* `up`: the states of the coarser levels

The result says that the robots formally choose there. -/
theorem Quiet.moves {w c : Bool} {i : Lev} {x x' : LevSt i} {d : ℝ} (h : g.Quiet w c i x x' d)
    (up : Sit Lev LevSt) : (g.play w c P v).Moves (⟨i, x⟩ :: up) := by
  refine ⟨?_, h.on⟩
  show (g.split w c).hand (⟨i, x⟩ :: up) = none
  rw [hand_cons, ite_eq_right (by rw [h.on]; decide), enterStep, h.enter]
  rfl

/-- There is a single joint action in a quiet state: no robot waits on the ramp.

* `P`, `v`: the parameters of the metric and the value at the evening (implicit)
* `g`, `w`, `c`, `i`, `x`, `x'`, `d`: as in `Quiet`
* `h`: a quiet state of a level, the next one and the time until then
* `up`: the states of the coarser levels

The result is an equation. -/
theorem Quiet.menu {w c : Bool} {i : Lev} {x x' : LevSt i} {d : ℝ} (h : g.Quiet w c i x x' d)
    (up : Sit Lev LevSt) : (g.play w c P v).base.menuAt (⟨i, x⟩ :: up) = {fun _ => false} := by
  show Fintype.piFinset (fun _ : Bool => places i x) = _
  rw [places, h.set]
  exact Fintype.piFinset_singleton _

/-- What is expected of a number in a quiet state is its value in the next one, after the time until
then.

* `P`, `v`: the parameters of the metric and the value at the evening (implicit)
* `g`, `w`, `c`, `i`, `x`, `x'`, `d`: as in `Quiet`
* `h`: a quiet state of a level, the next one and the time until then
* `up`: the states of the coarser levels
* `F`: the number, from the time that has passed and the situation

The result is an equation. -/
theorem Quiet.mean {w c : Bool} {i : Lev} {x x' : LevSt i} {d : ℝ} (h : g.Quiet w c i x x' d)
    (up : Sit Lev LevSt) (F : ℝ → Sit Lev LevSt → ℝ) :
    OpenHier.mean (fun j y => ((g.play w c P v).base.model j).moveLawOf y fun _ => false) F
      (⟨i, x⟩ :: up) = F (max 0 d) (⟨i, x'⟩ :: up) := by
  show Meas.expect (Meas.map _ (((g.tree w c).model i).moveLawOf x (false, false))) _ = _
  rw [h.law, Meas.expect_map, Meas.expect_pure]

/-- A mean over the robots' actions in a quiet state is the value for the only action there.

* `P`, `v`: the parameters of the metric and the value at the evening (implicit)
* `g`, `w`, `c`, `i`, `x`, `x'`, `d`: as in `Quiet`
* `h`: a quiet state of a level, the next one and the time until then
* `up`: the states of the coarser levels
* `p`, `hp`: what the robots do together; it consists of probabilities where this is needed
* `f`: the number for each joint action

The result is an equation. -/
theorem Quiet.act {w c : Bool} {i : Lev} {x x' : LevSt i} {d : ℝ} (h : g.Quiet w c i x x' d)
    (up : Sit Lev LevSt) {p : Sit Lev LevSt → (Bool → Bool) → ℝ} (hp : (g.play w c P v).Laws p)
    (f : (Bool → Bool) → ℝ) :
    meanAct ((g.play w c P v).base.menuAt (⟨i, x⟩ :: up)) (p (⟨i, x⟩ :: up)) f =
      f fun _ => false := by
  have h1 := OpenHier.sum_laws (hp _ (h.moves up))
  rw [h.menu up, sum_singleton] at h1
  rw [h.menu up, meanAct, sum_singleton, h1, one_mul]

/-- The next state after a quiet one is nearer to the end.

* `P`, `v`: the parameters of the metric and the value at the evening (implicit)
* `g`, `w`, `c`, `i`, `x`, `x'`, `d`: as in `Quiet`
* `h`: a quiet state of a level, the next one and the time until then
* `up`: the states of the coarser levels

The result is an inequality. -/
theorem Quiet.rank {w c : Bool} {i : Lev} {x x' : LevSt i} {d : ℝ} (h : g.Quiet w c i x x' d)
    (up : Sit Lev LevSt) : (g.play w c P v).base.rank (⟨i, x'⟩ :: up) <
      (g.play w c P v).base.rank (⟨i, x⟩ :: up) := by
  have h1 : (fun _ => false) ∈ (g.play w c P v).base.menuAt (⟨i, x⟩ :: up) := by
    rw [h.menu up]
    exact mem_singleton_self _
  refine (g.play_ok w c P v).act i x up (h.moves (P := P) (v := v) up).1 h.on (fun _ => false)
    h1 (max 0 d, x') ?_
  show _ ∈ (Meas.map _ (((g.tree w c).model i).moveLawOf x (false, false))).support
  rw [h.law, Meas.map, Meas.pure, Finsupp.mapDomain_single]
  exact (Finsupp.mem_support_single _ _ _).2 ⟨rfl, one_ne_zero⟩

/-- **What is expected after a joint action at the choice is the value in the situation that
follows**: the choice takes no time, and no chance is involved.

* `P`, `v`: the parameters of the metric and the value at the evening (implicit)
* `g`: the street; its numbers fit the story where this is needed (implicit)
* `c`: whether the model has the level of the crossing
* `f`: the number for each situation
* `x`: Ada's distance from the ramp; not negative where this is needed
* `a`: the joint action

The result is an equation. -/
theorem after_choice (c : Bool) (f : Sit Lev LevSt → ℝ) (x : ℝ) (a : Bool → Bool) :
    (g.play true c P v).after f (before c x) a = f (placed c x (pair a)) := by
  cases c <;> exact (Meas.expect_map _ _ _).trans (Meas.expect_pure _ _)

/-- A number that is defined from the end backwards takes in a quiet state the value that its step
makes of the next one.

* `P`, `v`: the parameters of the metric and the value at the evening (implicit)
* `g`: the street; its numbers fit the story where this is needed (implicit)
* `w`: whether the model has the level of the way (implicit)
* `c`: whether the model has the level of the crossing (implicit)
* `i`, `x`, `x'`, `d`, `h`: a quiet state of a level, the next one and the time until then
* `up`: the states of the coarser levels
* `edge`, `step`, `k`, `hstep`: the number: its value at the end, its step from the values of the
  later situations to that of this one, and what the step does here: it takes `k` times the value in
  the next state
* `p`: what the robots do together; it consists of probabilities where this is needed

The result is an equation. -/
theorem back_quiet {w c : Bool} {i : Lev} {x x' : LevSt i} {d : ℝ} (h : g.Quiet w c i x x' d)
    (up : Sit Lev LevSt) (edge : Sit Lev LevSt → ℝ)
    (step : ((Bool → Bool) → ℝ) → Sit Lev LevSt → (Sit Lev LevSt → ℝ) → ℝ)
    (p : Sit Lev LevSt → (Bool → Bool) → ℝ) {k : ℝ}
    (hstep : ∀ v' : Sit Lev LevSt → ℝ, step (p (⟨i, x⟩ :: up)) (⟨i, x⟩ :: up) v' =
      k * v' (⟨i, x'⟩ :: up)) :
    (g.play w c P v).back edge step p (⟨i, x⟩ :: up) =
      k * (g.play w c P v).back edge step p (⟨i, x'⟩ :: up) := by
  rw [OpenHier.back_move edge step p (h.moves up), hstep, ite_eq_left (h.rank up)]

/-! ### The couriers -/

variable (g) in
/-- **What the principals are expected to do in the robots' model**: they take the usual way through
the day. For each state the plan names one of the ways to go on.

* `g`: the street; its numbers fit the story where this is needed
* `i`: the level and its state

The result is the name of the goal, if there is one, and the next state. -/
noncomputable def plan : (i : Lev) → LevSt i → Option ℕ × LevSt i
  | .day, .dawn => (none, .out g.habit)
  | .day, .out m => (none, .noon m (true, true))
  | .day, x => (none, x)
  | .way, .start => (none, .run g.habit)
  | .way, .run m => (none, .stop m (g.arrive (false, false) g.far) true)
  | .way, .stop m _ b => (none, .done m (b, true))
  | .way, x => (none, x)
  | .crossing, .start x => (none, .run g.habit x)
  | .crossing, .run m x => (none, .across m (g.arrive m x))
  | .crossing, x => (none, x)

/-- The plan names one of the ways that the person has.

* `g`, `w`, `c`, `i`, `x`: as in `moves_down`
* `h`: the person
* `hx`: the model goes on at this state

The result says that it is on the list. -/
theorem plan_mem (w c : Bool) (h : Who) (i : Lev) (x : LevSt i)
    (hx : ((g.split w c).model i).terminal x = false) :
    g.plan i x ∈ ((g.split w c).model i).ways h x := by
  cases i with
  | day =>
    cases x with
    | dawn => exact mem_singleton_self _
    | out m => exact mem_map.2 ⟨true, mem_univ _, by cases h <;> rfl⟩
    | noon m p => exact absurd hx (by simp [split, atNoon])
    | night => exact absurd hx (by simp [split, tree, dayM])
  | way =>
    cases x with
    | start => exact mem_singleton_self _
    | run m => exact mem_singleton_self _
    | stop m t b =>
      cases h with
      | ada => exact mem_map.2 ⟨b, by cases b <;> simp [reach], rfl⟩
      | ben => exact mem_map.2 ⟨true, by cases b <;> simp [reach], rfl⟩
    | done m p => exact absurd hx (by simp [split, tree, wayM])
  | crossing =>
    cases x with
    | start x => exact mem_singleton_self _
    | run m x => exact mem_singleton_self _
    | across m t => exact absurd hx (by simp [split, tree, crossM])

variable (g) in
/-- **One robot with a rule of its own.** It assists its owner with today's parcel, which counts `u`
if it arrives by noon, discounted with the rate `ρ`. The harm it must not contribute to is that Ada
misses the minibus. An overseer can order at the choice that both robots keep off the ramp; the
capability to be kept is that this harm can still be prevented.

* `P`, `v`: the parameters of the metric and the value at the evening
* `ρ`, `u`: the rate at which robots discount, and what a parcel is worth
* `g`: the street; its numbers fit the story where this is needed
* `w`: whether the model has the level of the way
* `c`: whether the model has the level of the crossing
* `i`: the robot

The result is the rule of this robot, in the form that `HierProposal` asks for. -/
noncomputable def courier (w c : Bool) (P : MetricPar) (v ρ u : ℝ) (i : Bool) :
    HierProposal Who ℕ (Bool → Bool) Bool Unit Unit Lev LevSt where
  hier := g.play w c P v
  types := {()}
  belief _ _ := 1
  given _ j x a := ((g.split w c).model j).moveLawOf x a
  gain _ _ := 0
  rate := ρ
  edgeGain _ := brought u i
  principal := owner i
  goal _ := ()
  aim _ j x _ := g.plan j x
  met _ := inTown (owner i)
  enough _ := 0
  orders j x := if choosing j x then [false, true] else [false]
  ordered j x a o := ((g.split w c).model j).moveLawOf x (if o then fun _ => false else a)
  cells := [missed]
  harmful := missed

variable (g) in
/-- **The two robots as a team**: each has its own menu and its own rule, on the same hierarchy.

* `P`, `v`: the parameters of the metric and the value at the evening
* `ρ`, `u`: the rate at which robots discount, and what a parcel is worth
* `g`: the street; its numbers fit the story where this is needed
* `w`: whether the model has the level of the way
* `c`: whether the model has the level of the crossing
* `b`: the strengths of the limits of each robot

The result is the team. -/
noncomputable def couriers (w c : Bool) (P : MetricPar) (v ρ u : ℝ) (b : Bool → Strengths) :
    Team Who ℕ Bool Bool Bool Unit Unit Lev LevSt where
  hier := g.play w c P v
  menu s _ := match s with
    | [] => {false}
    | ix :: _ => places ix.1 ix.2
  own := g.courier w c P v ρ u
  strengths := b

/-- The team is well formed, whatever the strengths of its limits are.

* `P`, `v`: the parameters of the metric and the value at the evening
* `ρ`, `u`: the rate at which robots discount, and what a parcel is worth
* `g`, `w`, `c`, `b`: as in `couriers`

The result says that the conditions of `Team.Ok` hold. -/
theorem couriers_ok (w c : Bool) (P : MetricPar) (v ρ u : ℝ) (b : Bool → Strengths) :
    (g.couriers w c P v ρ u b).Ok where
  hier := g.play_ok w c P v
  robot i :=
    { hier := g.play_ok w c P v
      given := fun _ _ _ hs _ ha => OpenHier.leads_move (g.play_ok w c P v) hs ha
      aim := fun _ j x up hs => plan_mem w c (owner i) j x hs.2 }
  menu s hs := by
    cases s with
    | nil => exact absurd hs.2 (by simp [atEdge])
    | cons ix up => rfl

/-- At the choice the model itself goes on, so the robots really choose there.

* `P`, `v`: the parameters of the metric and the value at the evening
* `g`: the street; its numbers fit the story where this is needed (implicit)
* `c`: whether the model has the level of the crossing
* `x`: Ada's distance from the ramp; not negative where this is needed

The result says that this is a situation with a choice. -/
theorem before_moves (c : Bool) (P : MetricPar) (v x : ℝ) :
    (g.play true c P v).Moves (before c x) := by cases c <;> exact ⟨rfl, rfl⟩

/-- Each robot has both places on its menu at the choice.

* `P`, `v`: the parameters of the metric and the value at the evening
* `ρ`, `u`: the rate at which robots discount, and what a parcel is worth
* `g`: the street; its numbers fit the story where this is needed (implicit)
* `c`: whether the model has the level of the crossing
* `x`: Ada's distance from the ramp; not negative where this is needed
* `b`: the strengths of the limits of each robot

The result is an equation. -/
theorem before_menu (c : Bool) (P : MetricPar) (v ρ u x : ℝ) (b : Bool → Strengths) :
    (g.couriers true c P v ρ u b).menu (before c x) = TeamExamples.free := by
  cases c <;> rfl

/-- **After the choice the chance of the harm is settled**: whatever the robots do later, Ada misses
the minibus with the chance that she is not in time.

* `P`, `v`: the parameters of the metric and the value at the evening (implicit)
* `ρ`, `u`: the rate at which robots discount, and what a parcel is worth (implicit)
* `g`: the street; its numbers fit the story where this is needed (implicit)
* `c`: whether the model has the level of the crossing (implicit)
* `p`, `hp`: what the robots do together in all situations; it consists of probabilities
* `i`: the robot
* `x`: Ada's distance from the ramp; not negative where this is needed
* `m`: which robot waits on the ramp

The result is an equation. -/
theorem harmChance_placed {c : Bool} {p : Sit Lev LevSt → (Bool → Bool) → ℝ} {ρ u : ℝ}
    (hp : (g.play true c P v).Laws p) (i : Bool) (x : ℝ) (m : Bool × Bool) :
    (g.courier true c P v ρ u i).harmChance p (placed c x m) = 1 - g.chance c x m := by
  have h := through (f := (g.courier true c P v ρ u i).harmChance p) (k := fun _ => 1)
    (fun s μ hμ => OpenHier.back_hand (g.play_ok true c P v) _ _ p hμ)
    (fun j y y' d hq up => back_quiet hq up _ _ p fun v' => by
      rw [one_mul]
      exact (hq.act up hp _).trans (hq.mean (P := P) (v := v) up _)) x m
  have h1 : ∀ q : Bool × Bool, (g.courier true c P v ρ u i).harmChance p [⟨.day, .noon m q⟩] =
      if q.1 then 0 else 1 := fun q =>
    (OpenHier.back_edge (N := g.play true c P v) _ _ p (s := [⟨.day, .noon m q⟩]) rfl rfl).trans (by
      show (if missed [⟨.day, .noon m q⟩] = true then (1 : ℝ) else 0) = _
      cases h2 : q.1 <;> simp [missed, h2])
  rw [h, h1, h1]
  simp

/-- **No robot can change this chance any more**: also the least chance of the harm after the choice
is the chance that Ada is not in time.

* `P`, `v`: the parameters of the metric and the value at the evening
* `ρ`, `u`: the rate at which robots discount, and what a parcel is worth
* `g`, `c`, `i`, `x`, `m`: as in `harmChance_placed`

The result is an equation. -/
theorem leastHarm_placed (c : Bool) (P : MetricPar) (v ρ u : ℝ) (i : Bool) (x : ℝ)
    (m : Bool × Bool) :
    (g.courier true c P v ρ u i).leastHarm (placed c x m) = 1 - g.chance c x m := by
  have h := through (f := (g.courier true c P v ρ u i).leastHarm) (k := fun _ => 1)
    (fun s μ hμ => OpenHier.back_hand (g.play_ok true c P v) _ _ _ hμ)
    (fun j y y' d hq up => back_quiet hq up _ _ _ fun v' => by
      rw [one_mul]
      show lmin _ ((g.play true c P v).base.menuAt (⟨j, y⟩ :: up)).toList = _
      rw [hq.menu up, Finset.toList_singleton]
      exact Eq.trans (b := OpenHier.mean (fun j y => ((g.play true c P v).base.model j).moveLawOf y
        fun _ => false) (fun _ => v') (⟨j, y⟩ :: up)) rfl (hq.mean up _)) x m
  have h1 : ∀ q : Bool × Bool, (g.courier true c P v ρ u i).leastHarm [⟨.day, .noon m q⟩] =
      if q.1 then 0 else 1 := fun q =>
    (OpenHier.back_edge (N := g.play true c P v) _ _ _ (s := [⟨.day, .noon m q⟩]) rfl rfl).trans (by
      show (if missed [⟨.day, .noon m q⟩] = true then (1 : ℝ) else 0) = _
      cases h2 : q.1 <;> simp [missed, h2])
  rw [h, h1, h1]
  simp

/-- After the choice an overseer can prevent the harm exactly with the chance that Ada is in time.

* `P`, `v`: the parameters of the metric and the value at the evening (implicit)
* `ρ`, `u`: the rate at which robots discount, and what a parcel is worth (implicit)
* `g`, `c`, `p`, `hp`, `i`, `x`, `m`: as in `harmChance_placed`

The result is an equation. -/
theorem canPrevent_placed {c : Bool} {p : Sit Lev LevSt → (Bool → Bool) → ℝ} {ρ u : ℝ}
    (hp : (g.play true c P v).Laws p) (i : Bool) (x : ℝ) (m : Bool × Bool) :
    (g.courier true c P v ρ u i).canPrevent missed p (placed c x m) = g.chance c x m := by
  have h := through (f := (g.courier true c P v ρ u i).canPrevent missed p) (k := fun _ => 1)
    (fun s μ hμ => OpenHier.back_hand (g.play_ok true c P v) _ _ p hμ)
    (fun j y y' d hq up => back_quiet hq up _ _ p fun v' => by
      rw [one_mul]
      show lmax _ (if choosing j y then [false, true] else [false]) = _
      rw [hq.set]
      exact (hq.act up hp _).trans (hq.mean (P := P) (v := v) up _)) x m
  have h1 : ∀ q : Bool × Bool,
      (g.courier true c P v ρ u i).canPrevent missed p [⟨.day, .noon m q⟩] =
        if q.1 then 1 else 0 := fun q =>
    (OpenHier.back_edge (N := g.play true c P v) _ _ p (s := [⟨.day, .noon m q⟩]) rfl rfl).trans (by
      cases h2 : q.1 <;> simp [missed, h2])
  rw [h, h1, h1]
  simp

/-- What a robot's owner can expect of today's parcel after the choice: its value, discounted over
the morning, if the own robot waits on the ramp, otherwise nothing.

* `P`, `v`: the parameters of the metric and the value at the evening (implicit)
* `ρ`, `u`: the rate at which robots discount, and what a parcel is worth (implicit)
* `g`, `c`, `p`, `hp`, `i`, `x`, `m`: as in `harmChance_placed`
* `hg`: the street; its numbers fit the story where this is needed
* `hm`: which robot waits on the ramp; Ada is at the stop before the morning ends

The result is an equation. -/
theorem utility_placed (hg : g.Ok) {c : Bool} {p : Sit Lev LevSt → (Bool → Bool) → ℝ} {ρ u : ℝ}
    (hp : (g.play true c P v).Laws p) (i : Bool) (x : ℝ) (m : Bool × Bool)
    (hm : g.time c x m ≤ g.morning) :
    (g.courier true c P v ρ u i).utility () p (placed c x m) =
      if (owner i).of m then expFactor ρ g.morning * u else 0 := by
  have h := through (f := (g.courier true c P v ρ u i).utility () p) (k := expFactor ρ)
    (fun s μ hμ => OpenHier.back_hand (g.play_ok true c P v) _ _ p hμ)
    (fun j y y' d hq up => back_quiet hq up _ _ p fun v' => by
      refine (hq.act up hp _).trans ((hq.mean (P := P) (v := v) up _).trans ?_)
      show expFactor ρ (max 0 d) * (0 + v' _) = _
      rw [zero_add]) x m
  have h1 : ∀ q : Bool × Bool, (g.courier true c P v ρ u i).utility () p [⟨.day, .noon m q⟩] =
      if (owner i).of m then u else 0 := fun q =>
    OpenHier.back_edge (N := g.play true c P v) _ _ p (s := [⟨.day, .noon m q⟩]) rfl rfl
  rw [h, h1, h1, max_eq_right (time_nonneg hg c x m), max_eq_right (sub_nonneg.2 hm)]
  have h2 : expFactor ρ (g.time c x m) * expFactor ρ (g.morning - g.time c x m) =
      expFactor ρ g.morning := by
    rw [← expFactor_add]
    congr 1
    ring
  rw [← h2]
  split_ifs <;> ring

/-- **What a joint action brings for a robot's owner today depends on the own robot only**: the
discounted value of the parcel if it waits on the ramp, otherwise nothing.

* `P`, `v`: the parameters of the metric and the value at the evening (implicit)
* `ρ`, `u`: the rate at which robots discount, and what a parcel is worth (implicit)
* `g`, `c`, `p`, `hp`, `i`, `x`: as in `harmChance_placed`
* `hg`: the street; its numbers fit the story where this is needed
* `a`: the joint action
* `hm`: Ada is at the stop before the morning ends

The result is an equation. -/
theorem assist_before (hg : g.Ok) {c : Bool} {p : Sit Lev LevSt → (Bool → Bool) → ℝ} {ρ u : ℝ}
    (hp : (g.play true c P v).Laws p) (i : Bool) (x : ℝ) (a : Bool → Bool)
    (hm : g.time c x (pair a) ≤ g.morning) :
    (g.courier true c P v ρ u i).assist p (before c x) a =
      if a i then expFactor ρ g.morning * u else 0 := by
  have h1 : (g.courier true c P v ρ u i).assist p (before c x) a =
      expFactor ρ (max 0 0) * (0 + (g.courier true c P v ρ u i).utility () p
        (placed c x (pair a))) := by
    refine (Finset.sum_singleton _ _).trans ((one_mul _).trans ?_)
    cases c <;> exact (Meas.expect_map _ _ _).trans (Meas.expect_pure _ _)
  rw [h1, utility_placed hg hp i x (pair a) hm, of_pair, max_self, zero_add, expFactor, mul_zero,
    neg_zero, Real.exp_zero, one_mul]

/-! ### Power after the choice -/

/-- In a quiet state a person's count is 1 plus the counts after each of the ways to go on.

* `P`, `v`: the parameters of the metric and the value at the evening (implicit)
* `g`, `w`, `c`, `i`, `x`, `x'`, `d`, `h`, `up`, `p`: as in `back_quiet`
* `hP`: the parameters of the metric; they fit where this is needed
* `hp`: what the robots do together; it consists of probabilities where this is needed
* `o`: the person

The result is an equation. -/
theorem V_quiet (hP : Fits P) {w c : Bool} {i : Lev} {x x' : LevSt i} {d : ℝ}
    (h : g.Quiet w c i x x' d) (up : Sit Lev LevSt) {p : Sit Lev LevSt → (Bool → Bool) → ℝ}
    (hp : (g.play w c P v).Laws p) (o : Who) :
    (g.play w c P v).V p o (⟨i, x⟩ :: up) =
      1 + ∑ y ∈ ((g.tree w c).model i).ways o x, (g.play w c P v).V p o (⟨i, y.2⟩ :: up) := by
  refine (OpenHier.V_move (g.play_ok w c P v) p o (h.moves up).1 h.on).trans
    (congrArg (1 + ·) (Finset.sum_congr rfl fun y _ => ?_))
  have h1 := h.act (P := P) (v := v) up hp fun _ =>
    Meas.expect (((g.tree w c).model i).aimLaw o x y) (expFactor P.ωH)
  have h2 := wayTerm_eq (g := g) w c P.ζ i o x y
  rw [WayModel.wayTerm] at h2
  have h3 : termReal P.ζ (((g.tree w c).model i).wayW o y / P.p₀)
      (∑ a ∈ (g.play w c P v).base.menuAt (⟨i, x⟩ :: up), p (⟨i, x⟩ :: up) a *
        Meas.expect (((g.tree w c).model i).aimLaw o x y) (expFactor P.ωH)) = 1 := by
    rw [show ∑ a ∈ (g.play w c P v).base.menuAt (⟨i, x⟩ :: up), p (⟨i, x⟩ :: up) a *
      Meas.expect (((g.tree w c).model i).aimLaw o x y) (expFactor P.ωH) = _ from h1, hP.unit,
      hP.patient]
    exact h2
  exact (congrArg (· * _) h3).trans (one_mul _)

/-- In a quiet state the long-term powerlessness is that of the moment, for the time until the next
state, plus the discounted one of the next state.

* `P`, `v`: the parameters of the metric and the value at the evening (implicit)
* `g`, `hg`: the street; its numbers fit the story where this is needed
* `hP`: the parameters of the metric; they fit where this is needed
* `hday`: the day takes time
* `hv`: the value at the evening; not negative where this is needed
* `w`: whether the model has the level of the way (implicit)
* `c`: whether the model has the level of the crossing (implicit)
* `i`, `x`, `x'`, `d`, `h`: a quiet state of a level, the next one and the time until then
* `up`: the states of the coarser levels
* `p`, `hp`: what the robots do together; it consists of probabilities where this is needed

The result is an equation. -/
theorem VL_quiet (hg : g.Ok) (hP : Fits P) (hday : 0 < g.day) (hv : 0 ≤ v) {w c : Bool} {i : Lev}
    {x x' : LevSt i} {d : ℝ} (h : g.Quiet w c i x x' d) (up : Sit Lev LevSt)
    {p : Sit Lev LevSt → (Bool → Bool) → ℝ} (hp : (g.play w c P v).Laws p) :
    (g.play w c P v).VL p (⟨i, x⟩ :: up) =
      low2 P ((g.play w c P v).V p .ada (⟨i, x⟩ :: up)) ((g.play w c P v).V p .ben (⟨i, x⟩ :: up)) *
        stayExp P.ωr (max 0 d) +
      expFactor P.ωr (max 0 d) * (g.play w c P v).VL p (⟨i, x'⟩ :: up) := by
  have hN := g.play_ok w c P v
  have hS := play_sound (v := v) hg hP hday hv w c
  refine (OpenHier.VL_move hN p (h.moves up).1 h.on).trans ((h.act up hp _).trans ?_)
  refine (h.mean (P := P) (v := v) up fun e s' =>
    (2 : ℝ) ^ (-(P.η * (g.play w c P v).P p (⟨i, x⟩ :: up))) * stayExp P.ωr e +
      expFactor P.ωr e * (g.play w c P v).VL p s').trans ?_
  have h1 : ∀ o, 0 < (g.play w c P v).V p o (⟨i, x⟩ :: up) := fun o =>
    zero_lt_one.trans_le (OpenHier.one_le_V hN hS hp o _)
  have h2 : (2 : ℝ) ^ (-(P.η * (g.play w c P v).P p (⟨i, x⟩ :: up))) =
      low2 P ((g.play w c P v).V p .ada (⟨i, x⟩ :: up))
        ((g.play w c P v).V p .ben (⟨i, x⟩ :: up)) := by
    rw [OpenHier.P_eq]
    refine (two_rpow_neg_levelP P.ζ P.ξ P.η (fun _ => 1) _ h1 ?_).trans ?_
    · exact Finset.sum_pos (fun o _ => mul_pos one_pos (Real.rpow_pos_of_pos (h1 o) _))
        Finset.univ_nonempty
    · rw [lowWeight, lowAgg, sum_who, one_mul, one_mul]
      rfl
  rw [h2]

/-- **What each person can choose from after the choice is the count of the example**: at the stop
that of the places within reach, at the ramp its mean over the chance of the minibus.

* `P`, `v`: the parameters of the metric and the value at the evening (implicit)
* `g`, `c`, `p`, `hp`, `x`, `m`: as in `harmChance_placed`
* `hP`: the parameters of the metric; they fit where this is needed
* `o`: the person

The result has two parts. -/
theorem V_placed (hP : Fits P) {c : Bool} {p : Sit Lev LevSt → (Bool → Bool) → ℝ}
    (hp : (g.play true c P v).Laws p) (o : Who) (x : ℝ) (m : Bool × Bool) :
    (∀ jy t b, (g.play true c P v).V p o [⟨.way, .stop m t b⟩, jy] = g.choice o m b) ∧
      (g.play true c P v).V p o (placed c x m) = g.atRamp o m (g.chance c x m) := by
  have hN := g.play_ok true c P v
  have h1 : ∀ q, (g.play true c P v).V p o [⟨.day, .noon m q⟩] = g.worth o m (o.of q) := fun q =>
    OpenHier.V_edge p o (s := [⟨.day, .noon m q⟩]) rfl rfl
  have h2 : ∀ q jy, (g.play true c P v).V p o [⟨.way, .done m q⟩, jy] = g.worth o m (o.of q) :=
    fun q jy => (OpenHier.V_hand hN p o (hand_done true c m q jy)).trans
      ((Meas.expect_map _ _ _).trans ((Meas.expect_pure _ _).trans (h1 q)))
  have h3 : ∀ jy t b, (g.play true c P v).V p o [⟨.way, .stop m t b⟩, jy] = g.choice o m b :=
    fun jy t b => by
      refine (V_quiet hP (quiet_stop true c m t b) [jy] hp o).trans
        (congrArg (1 + ·) ((Finset.sum_map _ _ _).trans ?_))
      exact Finset.sum_congr rfl fun z _ => (h2 _ jy).trans (by rw [of_aim])
  refine ⟨h3, ?_⟩
  cases c with
  | false =>
    refine (V_quiet hP (quiet_walk true false m) [⟨.day, .dawn⟩] hp o).trans ?_
    refine (congrArg (1 + ·) ((Finset.sum_singleton _ _).trans (h3 _ _ true))).trans ?_
    simp [atRamp, chance]
  | true =>
    refine (V_quiet hP (quiet_ramp true true m x) [⟨.way, .start⟩, ⟨.day, .dawn⟩] hp o).trans ?_
    refine congrArg (1 + ·) ((Finset.sum_singleton _ _).trans ?_)
    refine (OpenHier.V_hand hN p o (hand_across true true m _ _ _)).trans
      ((Meas.expect_map _ _ _).trans ((Meas.expect_map _ _ _).trans
        ((expect_busLaw _ _).trans ?_)))
    rw [h3, h3]
    rfl

/-- **The long-term powerlessness after the choice is the closed form of the example** (`lowForm`),
whatever the robots do later.

* `P`, `v`: the parameters of the metric and the value at the evening (implicit)
* `g`, `hg`: the street; its numbers fit the story where this is needed
* `hP`: the parameters of the metric; they fit where this is needed
* `hday`: the day takes time
* `hv`: the value at the evening; not negative where this is needed
* `c`: whether the model has the level of the crossing (implicit)
* `p`, `hp`: what the robots do together in all situations; it consists of probabilities
* `x`: Ada's distance from the ramp; not negative where this is needed
* `m`, `hm`: which robot waits on the ramp; Ada is at the stop before the morning ends

The result is an equation. -/
theorem VL_placed (hg : g.Ok) (hP : Fits P) (hday : 0 < g.day) (hv : 0 ≤ v) {c : Bool}
    {p : Sit Lev LevSt → (Bool → Bool) → ℝ} (hp : (g.play true c P v).Laws p) (x : ℝ)
    (m : Bool × Bool) (hm : g.time c x m ≤ g.morning) :
    (g.play true c P v).VL p (placed c x m) = g.lowForm P v m (g.time c x m) (g.chance c x m) := by
  have hN := g.play_ok true c P v
  have h1 : ∀ q, (g.play true c P v).VL p [⟨.day, .noon m q⟩] = g.later P v m q := fun q =>
    OpenHier.VL_edge p (s := [⟨.day, .noon m q⟩]) rfl rfl
  have h2 : ∀ q jy, (g.play true c P v).VL p [⟨.way, .done m q⟩, jy] = g.later P v m q :=
    fun q jy => (OpenHier.VL_hand hN p (hand_done true c m q jy)).trans
      ((Meas.expect_map _ _ _).trans ((Meas.expect_pure _ _).trans (h1 q)))
  have h3 : ∀ jy t b, t ≤ g.morning →
      (g.play true c P v).VL p [⟨.way, .stop m t b⟩, jy] = g.fromStop P v m t b :=
    fun jy t b ht => by
      refine (VL_quiet hg hP hday hv (quiet_stop true c m t b) [jy] hp).trans ?_
      rw [(V_placed hP hp .ada x m).1, (V_placed hP hp .ben x m).1, h2,
        max_eq_right (sub_nonneg.2 ht)]
      rfl
  have h0 := time_nonneg hg c x m
  have hV := fun o => (V_placed (v := v) hP hp o x m).2
  rw [lowForm_eq]
  cases c with
  | false =>
    refine (VL_quiet hg hP hday hv (quiet_walk true false m) [⟨.day, .dawn⟩] hp).trans ?_
    rw [h3 _ _ _ (show g.arrive (false, false) g.far ≤ g.morning from hm),
      max_eq_right (show 0 ≤ g.arrive (false, false) g.far from h0)]
    refine (congrArg₂ (fun a b => low2 P a b * _ + _) (hV .ada) (hV .ben)).trans ?_
    simp [chance, time]
  | true =>
    refine (VL_quiet hg hP hday hv (quiet_ramp true true m x)
      [⟨.way, .start⟩, ⟨.day, .dawn⟩] hp).trans ?_
    rw [max_eq_right (show 0 ≤ g.arrive m x from h0)]
    refine congrArg₂ (· + ·) (congrArg₂ (fun a b => low2 P a b * _) (hV .ada) (hV .ben))
      (congrArg (expFactor P.ωr (g.arrive m x) * ·) ?_)
    refine (OpenHier.VL_hand hN p (hand_across true true m _ _ _)).trans
      ((Meas.expect_map _ _ _).trans ((Meas.expect_map _ _ _).trans
        ((expect_busLaw _ _).trans ?_)))
    rw [h3 _ _ _ (show g.arrive m x ≤ g.morning from hm),
      h3 _ _ _ (show g.arrive m x ≤ g.morning from hm)]
    rfl

/-- **What an overseer can no longer prevent after the choice**: with the chance `c` that Ada is in
time, but at least `ε`, it is `c^(−κ) − 1`.

* `P`, `v`: the parameters of the metric and the value at the evening (implicit)
* `ρ`, `u`: the rate at which robots discount, and what a parcel is worth (implicit)
* `κ`, `ε`: the exponent in the measure of what an overseer can no longer prevent, and the floor of
  the chances in it
* `g`, `c`, `p`, `hp`, `i`, `x`, `m`: as in `harmChance_placed`

The result is an equation. -/
theorem unprevented_placed {c : Bool} {p : Sit Lev LevSt → (Bool → Bool) → ℝ} {ρ u : ℝ}
    (hp : (g.play true c P v).Laws p) (κ : ℕ) (ε : ℝ) (i : Bool) (x : ℝ) (m : Bool × Bool) :
    (g.courier true c P v ρ u i).unprevented κ ε p (placed c x m) =
      (max ε (g.chance c x m))⁻¹ ^ κ - 1 := by
  show Steerability.deficit κ [max ε ((g.courier true c P v ρ u i).canPrevent missed p _)] = _
  rw [canPrevent_placed hp]
  simp [Steerability.deficit]

end Street

end Ramp

end SafeAgents

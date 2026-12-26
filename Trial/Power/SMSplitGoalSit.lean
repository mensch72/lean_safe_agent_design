import Trial.Power.SMSplitGoalUnit

/-!
# Trial: Splitting a wait with the goals kept: the split model and its laws

`SMSplitGoal.gsit σ T` has the world, profile and times of `SMSplitExposure.splitSit σ T`, the
humans, weights and goals of `σ` (false at the new states), the conditioned policies lifted as
the joint policy is, and as start states the old starts and the midpoints of the cut moves.
It is a strict goal-coupled split of `σ` (`gsit_goalSplitOfStrict`) and a member of the
SemiMarkov domain (`gsit_isSemiMarkov`, given `AimSitWorld`, proved as `aimSitWorld` in
`Trial/Power/SMSplitGoalCover.lean`).  Weak coverage of it is the closed claim
`GoalSplitCoverage`, proved as `goalSplitCoverage` in `Trial/Power/SMSplitGoalGac.lean`; from it
every repair of the exposure follows
(`exposure_strictW_of_coverage`, `exposure_strictUnit_of_coverage`,
`smGoalSplitExposureUnit_of_coverage`).
-/

namespace SafeAgents

namespace SMSplitGoal

open SMSplitExposure

/-- The situation `σ` with the policy conditioned on the goal `g` of `h` as its joint policy
(so that the lift of the joint policy of the library lifts a conditioned policy).

* `σ`: the timed situation
* `h`: the human
* `g`: the goal

The result is the timed situation. -/
abbrev aimSit (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) : TimedSit ℝ :=
  { σ with H := { σ.H with joint := σ.H.cond h g } }

/-- **The split world of `aimSit σ h g` is that of `σ`**: the world does not read the record.
Proved: `aimSitWorld` (`Trial/Power/SMSplitGoalCover.lean`), by cases on the refined states; `rfl`
fails, because the matchers of `splitWorld` carry the situation.

The claim has no parameters; the result is that proposition. -/
def AimSitWorld : Prop :=
  ∀ (σ : TimedSit ℝ) (T : ℝ) (h : σ.S.M) (g : σ.Γ),
    splitWorld (aimSit σ h g) T = splitWorld σ T

/-- **The record of `σ` on the refined states**: the movers, relevant humans and weights of
`σ`; each goal of `σ` with its volume, its target that of `σ` at the old states and false at
the new ones; the joint and conditioned policies lifted by `splitJoint`.

* `σ`: the original timed situation

The result is the record of the humans on the states `SplitState`. -/
noncomputable def gRecord (σ : TimedSit ℝ) :
    HumanModel (splitSig σ.S σ.X) (GoalSet σ.Γ σ.Γ (SplitState σ.S σ.X) ℝ) σ.Γ
      (SplitState σ.S σ.X) ℝ where
  own := σ.H.own
  relevant := fun z => σ.H.relevant z.base
  goals := fun h =>
    { carrier := (σ.H.goals h).carrier
      meaning := fun g => Meaning.reach fun z => !z.isNew && σ.target h g z.base
      aims := fun g => [g]
      volume := (σ.H.goals h).volume }
  cond := fun h g => splitJoint (aimSit σ h g)
  joint := splitJoint σ
  weight := σ.H.weight

open Classical in
/-- The start states of the split with the record: the old starts and the midpoints of the cut
moves (a midpoint of a move that is not cut is never reached).

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split

The result is the test of the start states. -/
noncomputable def gStart (σ : TimedSit ℝ) (T : ℝ) : SplitState σ.S σ.X → Bool
  | .old x => σ.start x
  | .cutPre _ _ _ => false
  | .cutMid m => decide (CutMove σ T m)

/-- **The split of `σ` at `T` with the record of `σ`** (a meaning for review).

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split

The result is the timed situation. -/
noncomputable def gsit (σ : TimedSit ℝ) (T : ℝ) : TimedSit ℝ where
  S := splitSig σ.S σ.X
  X := SplitState σ.S σ.X
  Γ := σ.Γ
  decX := inferInstance
  W := splitWorld σ T
  H := gRecord σ
  r := σ.r
  humans := σ.humans
  start := gStart σ T
  π := splitProfile σ
  t := splitTime σ T
  τ := splitEventTime σ T

/-- The start states of the split with the record are start states of its world.

* `σ`, `T`: the situation and the time of the split
* `hS`: the start states of `σ`

The result is `StartStates` of `gStart σ T`. -/
theorem gStartStates (σ : TimedSit ℝ) (T : ℝ)
    (hS : σ.W.toEventGameForm.StartStates σ.start) :
    (splitWorld σ T).toEventGameForm.StartStates (gStart σ T) where
  wp_lands := by
    intro m hm hw
    cases isMove_cases σ T hm with
    | old q hq hc =>
      change σ.start q.dst = true
      exact hS.wp_lands q hq (by simpa [oldMove, splitWorld] using hw)
    | cutSub q hq hc hwp =>
      simp [cutSubMove, splitWorld, hwp] at hw
    | first q hq =>
      change gStart σ T (.cutMid q) = true
      simp [gStart, hq]
    | second q hq =>
      exact hS.wp_lands q hq.1 hq.2.2
  sub_lands := by
    intro m hm hw
    cases isMove_cases σ T hm with
    | old q hq hc =>
      change σ.start q.dst = false
      exact hS.sub_lands q hq (by simpa [oldMove, splitWorld] using hw)
    | cutSub q hq hc hwp =>
      change σ.start q.dst = false
      exact hS.sub_lands q hq hwp
    | first q hq =>
      exact Bool.noConfusion (hq.2.2.symm.trans hw)
    | second q hq =>
      simp [secondMove, splitWorld] at hw

/-- **The split with the record is a member of the SemiMarkov domain.**

* `hW`: the claim `AimSitWorld`
* `σ`, `T`: the situation and the time of the split
* `hA`: `σ` is admissible

The result is `IsSemiMarkov` of its world, record, robot, humans and start states. -/
theorem gsit_isSemiMarkov (hW : AimSitWorld) (σ : TimedSit ℝ) (T : ℝ) (hA : σ.Adm) :
    IsSemiMarkov (splitWorld σ T) (gRecord σ) σ.r σ.humans (gStart σ T) := by
  have hM := hA.1.1
  have haim : ∀ h ∈ σ.humans, ∀ g, g ∈ (σ.H.goals h).aims g := by
    intro h hh g
    obtain ⟨goals, tgt, vol, he⟩ := hM.listed h hh
    rw [he]
    exact List.mem_singleton.2 rfl
  refine
    { gameWF := splitGameWF σ T hM.gameWF hA.2
      dataWF := ⟨
        { own_player := hM.dataWF.1.own_player
          relevant_nodup := fun z => hM.dataWF.1.relevant_nodup z.base
          relevant_believed := fun z => hM.dataWF.1.relevant_believed z.base
          joint_isPolicy := splitJoint_isPolicyOn σ T _ hM.dataWF.1.joint_isPolicy
          cond_isPolicy := ?_ }, ?_⟩
      flat := fun z h hh g hg => hM.flat z.base h hh g hg
      posWeights := fun z => hM.posWeights z.base
      robot := hM.robot
      relevant_eq := fun z => hM.relevant_eq z.base
      listed := ?_
      reach := fun h _ g _ => ⟨_, rfl⟩
      starts := gStartStates σ T hM.starts
      sub := split_sub_noWait σ T hM.sub }
  · intro z h hh g hg a ha
    obtain rfl : a = g := List.mem_singleton.1 ha
    have hh' : h ∈ σ.humans := by rw [← hM.relevant_eq z.base]; exact hh
    have hw : splitWorld (aimSit σ h a) T = splitWorld σ T := hW σ T h a
    have hj := splitJoint_isPolicyOn (aimSit σ h a) T σ.H.believed
      (hM.dataWF.1.cond_isPolicy z.base h hh a hg a (haim h hh' a))
    rw [hw] at hj
    exact hj
  · intro h hh
    exact
      { volume_pos := (hM.dataWF.2 h hh).volume_pos
        aims_reach := fun _ _ _ _ => rfl
        aims_waypoints := fun g cells _ hm => by cases hm }
  · intro h hh
    obtain ⟨goals, tgt, vol, he⟩ := hM.listed h hh
    refine ⟨goals, fun g z => !z.isNew && tgt g z.base, vol, ?_⟩
    simp only [gRecord, SemiMarkovSit.target, he]
    rfl

/-- **Weak coverage of the split with the record**: every counted human has, at every old
start state and at the midpoint of every cut move, a goal that it reaches with positive
probability.  Proved: `goalSplitCoverage` (`Trial/Power/SMSplitGoalGac.lean`), since the
capability at `old x` is that of `σ` at `x` and that at the midpoint of `m` is that of `σ` at the
destination of `m`, a start state.

The claim has no parameters; the result is that proposition. -/
def GoalSplitCoverage : Prop :=
  ∀ (σ : TimedSit ℝ) (T : ℝ), σ.Adm →
    WeakCoverage (splitWorld σ T) (gRecord σ) (splitProfile σ) σ.humans (gStart σ T)

/-- The split with the record is admissible, given its weak coverage.

* `hW`: the claim `AimSitWorld`
* `hC`: the weak coverage
* `σ`, `T`: the situation and the time of the split
* `hA`: `σ` is admissible

The result is `(gsit σ T).Adm`. -/
theorem gsit_adm (hW : AimSitWorld) (hC : GoalSplitCoverage) (σ : TimedSit ℝ) (T : ℝ) (hA : σ.Adm) :
    (gsit σ T).Adm :=
  ⟨⟨gsit_isSemiMarkov hW σ T hA, splitProfile_isPolicy σ hA.1.2.1, hC σ T hA⟩,
    splitTimed σ T hA.2⟩

/-- **The split with the record is a strict goal-coupled split**, along the identities of
the movers and of the goal labels.

* `σ`, `T`: the situation and the time of the split
* `hA`: `σ` is admissible

The result is `σ.GoalSplitOfStrict (gsit σ T) (oldEmbed σ T) (splitNew σ T) id id`. -/
theorem gsit_goalSplitOfStrict (σ : TimedSit ℝ) (T : ℝ) (hA : σ.Adm) :
    σ.GoalSplitOfStrict (gsit σ T) (oldEmbed σ T) (splitNew σ T) id id := by
  refine ⟨⟨split_splitOf σ T hA, (List.map_id _).symm, fun x => (List.map_id _).symm,
    fun _ => rfl, fun _ _ => Iff.rfl, fun _ g' _ => ⟨g', rfl⟩, fun _ _ => rfl,
    fun _ _ _ => rfl⟩, ?_⟩
  intro h g z hz
  cases z with
  | old x => exact Bool.noConfusion hz
  | cutPre _ _ _ => rfl
  | cutMid _ => rfl

/-- The split with the record has unit weights where `σ` has.

* `σ`, `T`: the situation and the time of the split
* `hU`: `σ` has unit weights

The result is `(gsit σ T).Unit`. -/
theorem gsit_unit (σ : TimedSit ℝ) (T : ℝ) (hU : σ.Unit) : (gsit σ T).Unit :=
  fun z h hh => hU z.base h hh

/-- **Every age of a play is exposed by the split with the record**, given its weak coverage
(the proof of `SMSplitExposure.splitExposes_at`, which reads the world and the times only).

* `hW`: the claim `AimSitWorld`
* `hC`: the weak coverage
* `σ`, `x`, `hist`: the situation, the start state and the play
* `hA`: `σ` is admissible
* `hp`: `hist` is a play from `x`
* `u`, `hu`, `hD`: the age, not negative and before the end

The result is `ExposesBy goalStrictW σ x hist u`, and the exposing split has unit weights if
`σ` has. -/
theorem gsit_exposes (hW : AimSitWorld) (hC : GoalSplitCoverage) (σ : TimedSit ℝ) (x : σ.X)
    (hist : List (Move σ.S σ.X)) (hA : σ.Adm) (hp : σ.IsPlay x hist) (u : ℝ) (hu : 0 ≤ u)
    (hD : u < σ.t (EventGameForm.endState x hist) - σ.t x) :
    ExposesBy goalStrictW σ x hist u ∧ (σ.Unit → ExposesBy goalStrictUnit σ x hist u) := by
  let T : ℝ := σ.t x + u
  have hxT : σ.t x ≤ T := by dsimp [T]; linarith
  have hTend : T < σ.t (EventGameForm.endState x hist) := by dsimp [T]; linarith
  obtain ⟨z, hz, hzT⟩ := exists_time_mem_startSeq_refineHist σ T hA.2 x hist hp.2.1 hxT hTend
  have hh := refineHist_isHistory σ T x hist hp.2.1
  have hm := startSeq_timeMono (splitTimed σ T hA.2) (.old x) (refineHist σ T hist) hh
  obtain ⟨a, b, y, hl, hyT, hb⟩ := exists_last_decomp (fun z => splitTime σ T z = T)
    ((splitWorld σ T).startSeq (.old x) (refineHist σ T hist)) ⟨z, hz, hzT⟩
  have hm' : EvTimeMono (splitTime σ T) (a ++ y :: b) := by
    rw [← hl]
    exact hm
  have hs := evTimeMono_suffix a y b hm'
  have hlater : ∀ z' ∈ b, u < (gsit σ T).t z' - σ.t x := by
    intro z' hz'
    have hge := evTimeMono_head_le y b hs z' (List.mem_cons_of_mem y hz')
    have hge' : T ≤ splitTime σ T z' := by rwa [hyT] at hge
    have hne : splitTime σ T z' ≠ T := hb z' hz'
    have hgt : T < splitTime σ T z' := lt_of_le_of_ne hge' (Ne.symm hne)
    change u < splitTime σ T z' - σ.t x
    dsimp [T] at hgt
    linarith
  have hplay : (gsit σ T).IsPlay (oldEmbed σ T x) (refineHist σ T hist) :=
    ⟨hp.1, (refineHist_isPlay σ T hp).2.1, (refineHist_isPlay σ T hp).2.2⟩
  have hfil : ((gsit σ T).W.startSeq (oldEmbed σ T x) (refineHist σ T hist)).filter
      (fun z => !splitNew σ T z) = (σ.W.startSeq x hist).map (oldEmbed σ T) := by
    have h := startSeq_refineHist_filter σ T hp
    have e : (fun z : SplitState σ.S σ.X => !splitNew σ T z) = fun z => !z.isNew :=
      funext fun z => by rw [splitNew_eq_isNew]
    rw [show oldEmbed σ T = SplitState.old from funext (oldEmbed_eq_old σ T)]
    exact (congrArg (fun f => List.filter f _) e).trans h
  have htime : (gsit σ T).t y - σ.t x = u := by
    change splitTime σ T y - σ.t x = u
    rw [hyT]
    dsimp [T]
    ring
  exact ⟨⟨gsit σ T, oldEmbed σ T, splitNew σ T, refineHist σ T hist, a, b, y,
      gsit_adm hW hC σ T hA, ⟨id, id, gsit_goalSplitOfStrict σ T hA⟩, hplay, hfil, hl, htime,
      hlater⟩,
    fun hU => ⟨gsit σ T, oldEmbed σ T, splitNew σ T, refineHist σ T hist, a, b, y,
      gsit_adm hW hC σ T hA, ⟨gsit_unit σ T hU, id, id, gsit_goalSplitOfStrict σ T hA⟩, hplay,
      hfil, hl, htime, hlater⟩⟩

/-- **Weak coverage gives the exposure by strict goal-coupled splits**, general weights.

* `hW`: the claim `AimSitWorld`
* `hC`: the weak coverage of the split with the record

The result is `SMGoalStrictSplitExposureW`. -/
theorem exposure_strictW_of_coverage (hW : AimSitWorld) (hC : GoalSplitCoverage) :
    SMGoalStrictSplitExposureW :=
  fun σ x hist hA _ hp u h0 hu => (gsit_exposes hW hC σ x hist hA hp u h0 hu).1

/-- **Weak coverage gives the exposure by strict goal-coupled splits with unit weights**, for
the situations with unit weights.

* `hW`: the claim `AimSitWorld`
* `hC`: the weak coverage of the split with the record

The result is `SMGoalStrictSplitExposureUnit`. -/
theorem exposure_strictUnit_of_coverage (hW : AimSitWorld) (hC : GoalSplitCoverage) :
    SMGoalStrictSplitExposureUnit :=
  fun σ x hist hA hU hp u h0 hu => (gsit_exposes hW hC σ x hist hA hp u h0 hu).2 hU

/-- **Weak coverage gives the second repair** (`SMGoalSplitExposureW`).

* `hW`: the claim `AimSitWorld`
* `hC`: the weak coverage of the split with the record

The result is `SMGoalSplitExposureW`. -/
theorem smGoalSplitExposureW_of_coverage (hW : AimSitWorld) (hC : GoalSplitCoverage) :
    SMGoalSplitExposureW :=
  (exposure_strictW_of_coverage hW hC).mono (fun _ h => h)
    fun _ _ _ _ ⟨μ, γ, h⟩ => ⟨μ, γ, h.1⟩

/-- **Weak coverage gives the first repair** (`SMGoalSplitExposureUnit` of round 1).

* `hW`: the claim `AimSitWorld`
* `hC`: the weak coverage of the split with the record

The result is `SMGoalSplitExposureUnit`. -/
theorem smGoalSplitExposureUnit_of_coverage (hW : AimSitWorld) (hC : GoalSplitCoverage) :
    SMGoalSplitExposureUnit :=
  smGoalSplitExposureUnit_iff.2 ((exposure_strictUnit_of_coverage hW hC).mono (fun _ h => h)
    fun _ _ _ _ ⟨hU, μ, γ, h⟩ => ⟨hU, μ, γ, h.1⟩)

end SMSplitGoal

end SafeAgents

import SafeAgents.Power.Axioms.SMSplitExposurePath

namespace SafeAgents

open Set

namespace SMSplitExposure

open scoped BigOperators

/-- The counted humans of the refinement have unit weights.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
The result is the proposition stated by the declaration.
-/
theorem splitSit_unit (σ : TimedSit ℝ) (T : ℝ) : (splitSit σ T).Unit := by
  intro x h hh
  simp [splitSit, splitRecord]

/-- Start states of the refinement are exactly old starts and midpoints.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `hS`: the original start-state or zero-submove-wait law used by the declaration
The result is the proposition stated by the declaration.
-/
theorem splitStartStates (σ : TimedSit ℝ) (T : ℝ)
    (hS : σ.W.toEventGameForm.StartStates σ.start) :
    (splitWorld σ T).toEventGameForm.StartStates (splitStart σ) where
  wp_lands := by
    intro m hm hw
    cases isMove_cases σ T hm with
    | old q hq hc =>
      change σ.start q.dst = true
      exact hS.wp_lands q hq (by simpa [oldMove, splitWorld] using hw)
    | cutSub q hq hc hwp =>
      simp [cutSubMove, splitWorld, hwp] at hw
    | first q hq =>
      rfl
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

/-- A move that does not end a refined event has no wait.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `hS`: the original start-state or zero-submove-wait law used by the declaration
* `m`: the original move represented in the refinement
* `hm`: the validity proof for the move used by the declaration
* `hw`: the waypoint-flag hypothesis for the move
The result is the proposition stated by the declaration.
-/
theorem split_sub_noWait (σ : TimedSit ℝ) (T : ℝ)
    (hS : ∀ m, σ.W.IsMove m → σ.W.wp m.e m.y = false → σ.W.hold m = WaitLaw.none)
    (m : Move (splitSig σ.S σ.X) (SplitState σ.S σ.X))
    (hm : (splitWorld σ T).IsMove m) (hw : (splitWorld σ T).wp m.e m.y = false) :
    (splitWorld σ T).hold m = WaitLaw.none := by
  cases isMove_cases σ T hm with
  | old q hq hc => exact hS q hq (by simpa [oldMove, splitWorld] using hw)
  | cutSub q hq hc hwp => rfl
  | first q hq => exact Bool.noConfusion (hq.2.2.symm.trans hw)
  | second q hq => simp [secondMove, splitWorld] at hw

/-- The refined time is in the state and its pending event times satisfy the event-time laws.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `hT`: the proof that the original event game form is timed
The result is the proposition stated by the declaration.
-/
theorem splitTimed (σ : TimedSit ℝ) (T : ℝ)
    (hT : σ.W.toEventGameForm.Timed WaitLaw.fixed σ.t σ.τ) :
    (splitWorld σ T).toEventGameForm.Timed WaitLaw.fixed (splitTime σ T)
      (splitEventTime σ T) where
  time := by
    intro m hm
    constructor
    · intro hw
      cases isMove_cases σ T hm with
      | old q hq hc =>
        simpa [oldMove, splitWorld, splitTime] using
          (hT.time q hq).1 (by simpa [oldMove, splitWorld] using hw)
      | cutSub q hq hc hwp => simp [cutSubMove, splitWorld, hwp] at hw
      | first q hq =>
        change WaitLaw.fixed (T - σ.t q.src) = WaitLaw.fixed (T - σ.t q.src)
        rfl
      | second q hq =>
        change WaitLaw.fixed (σ.t q.dst - T) = WaitLaw.fixed (σ.t q.dst - T)
        rfl
    · intro hw
      cases isMove_cases σ T hm with
      | old q hq hc =>
        change σ.t q.dst = σ.t q.src
        exact (hT.time q hq).2 (by simpa [oldMove, splitWorld] using hw)
      | cutSub q hq hc hwp =>
        change σ.t q.dst = σ.t q.src
        exact (hT.time q hq).2 hwp
      | first q hq => exact Bool.noConfusion (hq.2.2.symm.trans hw)
      | second q hq => simp [secondMove, splitWorld] at hw
  events :=
    { land_time := by
        intro m hm hw
        cases isMove_cases σ T hm with
        | old q hq hc =>
          change σ.t q.dst = σ.τ q.y
          exact hT.events.land_time q hq (by simpa [oldMove, splitWorld] using hw)
        | cutSub q hq hc hwp => simp [cutSubMove, splitWorld, hwp] at hw
        | first q hq => rfl
        | second q hq => exact hT.events.land_time q hq.1 hq.2.2
      keep := by
        intro m hm hw
        rintro ⟨e, z⟩ hp
        cases isMove_cases σ T hm with
        | old q hq hc =>
          have hwp : σ.W.wp q.e q.y = false := by simpa [oldMove, splitWorld] using hw
          obtain ⟨y, hp', hpq⟩ := (charges_old_pre_iff σ T q.dst e z).1 hp
          have hτ := hT.events.keep q hq hwp (e, y) hp'
          have htime := (hT.time q hq).2 hwp
          have hc_eq : cutDraw σ T q.dst e y = cutDraw σ T q.src q.e q.y := by
            simp [cutDraw, hτ, htime]
          by_cases hc' : cutDraw σ T q.dst e y
          · exact (hc (hc_eq ▸ hc')).elim
          · simp only [hc', ↓reduceIte] at hpq
            rw [hpq]
            exact hτ
        | cutSub q hq hc hwp =>
          obtain ⟨y, hp', hpq⟩ := (charges_old_pre_iff σ T q.dst e z).1 hp
          have hτ := hT.events.keep q hq hwp (e, y) hp'
          have htime := (hT.time q hq).2 hwp
          have hc_eq : cutDraw σ T q.dst e y = cutDraw σ T q.src q.e q.y := by
            simp [cutDraw, hτ, htime]
          by_cases hc' : cutDraw σ T q.dst e y
          · simp only [hc', ↓reduceIte] at hpq
            rw [hpq]
            rfl
          · exact (hc' (hc_eq.symm ▸ hc)).elim
        | first q hq => exact Bool.noConfusion (hq.2.2.symm.trans hw)
        | second q hq => exact Bool.noConfusion hw
      not_past := by
        intro z
        rintro ⟨e, z'⟩ hp
        cases z with
        | old x =>
          obtain ⟨y, hp', hpq⟩ := (charges_old_pre_iff σ T x e z').1 hp
          by_cases hc : cutDraw σ T x e y
          · simp only [hc, ↓reduceIte] at hpq
            rw [hpq]
            exact le_of_lt hc.1
          · simp only [hc, ↓reduceIte] at hpq
            rw [hpq]
            exact hT.events.not_past x (e, y) hp'
        | cutPre x e y => exact (SMGadget.not_charges_zero hp).elim
        | cutMid m =>
          obtain ⟨hm, he, hy⟩ := (charges_mid_pre_iff σ T m e z').1 hp
          rw [hy]
          exact le_of_lt hm.2.1.2
    }

/-- The refined record satisfies the SemiMarkov data laws.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `hM`: the proof that the original situation belongs to the SemiMarkov domain
* `hπ`: the proof that the original robot profile is a policy
The result is the proposition stated by the declaration.
-/
theorem splitRecordWF (σ : TimedSit ℝ) (T : ℝ)
    (hM : IsSemiMarkov σ.W σ.H σ.r σ.humans σ.start) (hπ : σ.π.IsPolicy) :
    (splitRecord σ).WF (splitWorld σ T).toEventGameForm GoalSet.toGoalFamily where
  own_player := hM.dataWF.1.own_player
  relevant_nodup := by simp [splitRecord]
  relevant_believed := by intro z h hh; simp [splitRecord] at hh
  joint_isPolicy := splitJoint_isPolicyOn σ T _ hM.dataWF.1.joint_isPolicy
  cond_isPolicy := by intro z h hh; simp [splitRecord] at hh

/-- The refinement is a member of the SemiMarkov domain, given an original state for the
counted-human list's nodup proof and a policy proof.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `x₀`: an original state, supplied as a witness for the construction
* `hM`: the proof that the original situation belongs to the SemiMarkov domain
* `hπ`: the proof that the original robot profile is a policy
* `hT`: the proof that the original event game form is timed
The result is the proposition stated by the declaration.
-/
theorem splitIsSemiMarkov (σ : TimedSit ℝ) (T : ℝ) (x₀ : σ.X)
    (hM : IsSemiMarkov σ.W σ.H σ.r σ.humans σ.start) (hπ : σ.π.IsPolicy)
    (hT : σ.W.toEventGameForm.Timed WaitLaw.fixed σ.t σ.τ) :
    IsSemiMarkov (splitWorld σ T) (splitRecord σ) σ.r [] (splitStart σ) where
  gameWF := splitGameWF σ T hM.gameWF hT
  dataWF := ⟨splitRecordWF σ T hM hπ, fun h hh => splitGoals_wf σ h⟩
  flat := by intro x h hh; simp [splitRecord] at hh
  posWeights := by intro x h hh; simp [splitRecord] at hh
  robot := hM.robot
  relevant_eq := by intro x; rfl
  listed := by intro h hh; simp at hh
  reach := by intro h hh; simp at hh
  starts := splitStartStates σ T hM.starts
  sub := split_sub_noWait σ T hM.sub

/-- The refinement is admissible.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `x₀`: an original state, supplied as a witness for the construction
* `hA`: the proof that the original situation is admissible
The result is the proposition stated by the declaration.
-/
theorem splitSit_adm (σ : TimedSit ℝ) (T : ℝ) (x₀ : σ.X) (hA : σ.Adm) : (splitSit σ T).Adm := by
  refine ⟨⟨splitIsSemiMarkov σ T x₀ hA.1.1 hA.1.2.1 hA.2, splitProfile_isPolicy σ hA.1.2.1,
    splitWeakCoverage σ T⟩, ?_⟩
  exact splitTimed σ T hA.2

/-! ### Lifting an arbitrary play -/

open Classical in
/-- Lift every original move and insert its deterministic second half after a cut waypoint.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
The result is the refinement component described above.
-/
noncomputable def refineHist (σ : TimedSit ℝ) (T : ℝ) :
    List (Move σ.S σ.X) → List (Move (splitSig σ.S σ.X) (SplitState σ.S σ.X))
  | [] => []
  | m :: hist => liftFirst σ T m ::
      if CutMove σ T m then secondMove σ m :: refineHist σ T hist else refineHist σ T hist

/-- Projection removes exactly the inserted midpoint moves.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `hist`: the history being refined or projected
The result is the proposition stated by the declaration.
-/
theorem projectHist_refineHist (σ : TimedSit ℝ) (T : ℝ) (hist : List (Move σ.S σ.X)) :
    projectHist σ (refineHist σ T hist) = hist := by
  induction hist with
  | nil => rfl
  | cons m hist ih =>
    by_cases hm : CutMove σ T m <;>
      simp [refineHist, hm, projectHist_liftFirst_cons, projectHist_second_cons, ih]

/-- A non-cut lift lands at the old original destination.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `m`: the original move represented in the refinement
* `hm`: the validity proof for the move used by the declaration
* `hc`: the input used by this refinement declaration
The result is the proposition stated by the declaration.
-/
theorem liftFirst_dst_of_not_cut (σ : TimedSit ℝ) (T : ℝ) {m : Move σ.S σ.X}
    (hm : σ.W.IsMove m) (hc : ¬ CutMove σ T m) :
    (liftFirst σ T m).dst = .old m.dst := by
  by_cases hcd : cutDraw σ T m.src m.e m.y
  · by_cases hwp : σ.W.wp m.e m.y = true
    · exact (hc ⟨hm, hcd, hwp⟩).elim
    · simp [liftFirst, hcd, hwp, cutSubMove]
  · simp [liftFirst, hcd, oldMove]

/-- Every original move lifts to a refined move from its old source.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `m`: the original move represented in the refinement
* `hm`: the validity proof for the move used by the declaration
The result is the stated move validity or move-shape characterization.
-/
theorem isMove_liftFirst (σ : TimedSit ℝ) (T : ℝ) {m : Move σ.S σ.X}
    (hm : σ.W.IsMove m) : (splitWorld σ T).IsMove (liftFirst σ T m) := by
  by_cases hc : cutDraw σ T m.src m.e m.y
  · by_cases hw : σ.W.wp m.e m.y = true
    · have hcut : CutMove σ T m := ⟨hm, hc, hw⟩
      simp only [liftFirst, hc, hw, ↓reduceIte, firstMove]
      refine ⟨?_, ?_, ?_⟩
      · exact FinDist.charges_map_iff.2 ⟨(m.e, m.y), hm.1, by simp [hc]⟩
      · rw [split_menuAt_cutPre]
        exact hm.2.1
      · simp only [firstMove, splitWorld, ite_true]
        exact FinDist.charges_map_iff.2 ⟨m.dst, hm.2.2, by simp [hw]⟩
    · have hw' : σ.W.wp m.e m.y = false := Bool.eq_false_of_not_eq_true hw
      simp only [liftFirst, hc, hw', Bool.false_eq_true, ↓reduceIte, cutSubMove]
      refine ⟨?_, ?_, ?_⟩
      · exact FinDist.charges_map_iff.2 ⟨(m.e, m.y), hm.1, by simp [hc]⟩
      · rw [split_menuAt_cutPre]
        exact hm.2.1
      · simp only [cutSubMove, splitWorld, ite_true, hw', Bool.false_eq_true, ↓reduceIte]
        exact FinDist.charges_map_iff.2 ⟨m.dst, hm.2.2, rfl⟩
  · simp only [liftFirst, hc, ↓reduceIte, oldMove]
    refine ⟨?_, ?_, ?_⟩
    · exact FinDist.charges_map_iff.2 ⟨(m.e, m.y), hm.1, by simp [hc]⟩
    · rw [split_menuAt_old]
      exact hm.2.1
    · exact FinDist.charges_map_iff.2 ⟨m.dst, hm.2.2, rfl⟩

/-- The second half of a cut move is a refined move.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `m`: the original move represented in the refinement
* `hm`: the validity proof for the move used by the declaration
The result is the stated move validity or move-shape characterization.
-/
theorem isMove_second (σ : TimedSit ℝ) (T : ℝ) {m : Move σ.S σ.X}
    (hm : CutMove σ T m) : (splitWorld σ T).IsMove (secondMove σ m) := by
  unfold secondMove
  refine ⟨?_, ?_, ?_⟩
  · rw [split_pre_mid σ T m hm]
    exact FinDist.charges_pure _
  · rw [split_menuAt_cutMid, if_pos rfl]
    exact List.mem_singleton_self _
  · simp only [secondMove, splitWorld, if_pos rfl]
    exact FinDist.charges_pure _

/-- The lift of a history is a history.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `x`: the original state at which the declaration is read
* `hist`: the history being refined or projected
The result is the proposition stated by the declaration.
-/
theorem refineHist_isHistory (σ : TimedSit ℝ) (T : ℝ) :
    ∀ (x : σ.X) (hist : List (Move σ.S σ.X)), σ.W.IsHistory x hist →
      (splitWorld σ T).IsHistory (.old x) (refineHist σ T hist) := by
  intro x hist
  induction hist generalizing x with
  | nil => intro hh; trivial
  | cons m hist ih =>
    intro hh
    rcases hh with ⟨hsrc, hm, hh'⟩
    subst x
    have hfirst := isMove_liftFirst σ T hm
    by_cases hc : CutMove σ T m
    · have hlift : liftFirst σ T m = firstMove σ m := by
        simp [liftFirst, hc.2.1, hc.2.2]
      rw [hlift] at hfirst
      simp only [refineHist, hc, ↓reduceIte]
      rw [hlift]
      exact ⟨rfl, hfirst, rfl, isMove_second σ T hc, ih m.dst hh'⟩
    · simp only [refineHist, hc, ↓reduceIte]
      refine ⟨?_, hfirst, ?_⟩
      · unfold liftFirst
        split_ifs <;> rfl
      · rw [liftFirst_dst_of_not_cut σ T hm hc]
        exact ih m.dst hh'

/-- The lifted history has the old original end state.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `x`: the original state at which the declaration is read
* `hist`: the history being refined or projected
The result is the proposition stated by the declaration.
-/
theorem endState_refineHist (σ : TimedSit ℝ) (T : ℝ) :
    ∀ (x : σ.X) (hist : List (Move σ.S σ.X)), σ.W.IsHistory x hist →
      EventGameForm.endState (.old x) (refineHist σ T hist) =
        .old (EventGameForm.endState x hist) := by
  intro x hist
  induction hist generalizing x with
  | nil => intro hh; rfl
  | cons m hist ih =>
    intro hh
    rcases hh with ⟨hsrc, hm, hh'⟩
    by_cases hc : CutMove σ T m
    · have hlift : liftFirst σ T m = firstMove σ m := by
        simp [liftFirst, hc.2.1, hc.2.2]
      simp [refineHist, hc, hlift, EventGameForm.endState_cons, secondMove, ih m.dst hh']
    · have hdst := liftFirst_dst_of_not_cut σ T hm hc
      simp [refineHist, hc, EventGameForm.endState_cons, hdst, ih m.dst hh']

/-- The lift of a play is a play.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `x`: the original state at which the declaration is read
* `hist`: the history being refined or projected
* `hp`: the proof that the given history is a play from `x`
The result is the proposition stated by the declaration.
-/
theorem refineHist_isPlay (σ : TimedSit ℝ) (T : ℝ) {x : σ.X}
    {hist : List (Move σ.S σ.X)} (hp : σ.IsPlay x hist) :
    (splitSit σ T).IsPlay (.old x) (refineHist σ T hist) := by
  refine ⟨hp.1, refineHist_isHistory σ T x hist hp.2.1, ?_⟩
  change (splitWorld σ T).isTerminal
    (EventGameForm.endState (.old x) (refineHist σ T hist)) = true
  rw [endState_refineHist σ T x hist hp.2.1, split_isTerminal_old]
  exact hp.2.2

/-- The old states of the lifted start sequence are the original start states.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `x`: the original state at which the declaration is read
* `hist`: the history being refined or projected
* `hp`: the proof that the given history is a play from `x`
The result is the stated start-sequence identity or membership.
-/
theorem startSeq_refineHist_filter (σ : TimedSit ℝ) (T : ℝ) {x : σ.X}
    {hist : List (Move σ.S σ.X)} (hp : σ.IsPlay x hist) :
    ((splitWorld σ T).startSeq (.old x) (refineHist σ T hist)).filter
        (fun z => !z.isNew) =
      (σ.W.startSeq x hist).map SplitState.old := by
  have hh := refineHist_isHistory σ T x hist hp.2.1
  have hend : (splitWorld σ T).isTerminal
      (EventGameForm.endState (.old x) (refineHist σ T hist)) = true := by
    rw [endState_refineHist σ T x hist hp.2.1, split_isTerminal_old]
    exact hp.2.2
  have hs := startTimes_project σ T x (refineHist σ T hist) hh hend
  simp only [splitNew_eq_isNew] at hs
  have hf := congrArg (List.map Prod.fst) hs
  change ((splitWorld σ T).startSeq (.old x) (refineHist σ T hist)).filter
      (fun z => !z.isNew) = (σ.W.startSeq x hist).map SplitState.old
  simpa [List.filter_map, List.map_map, Function.comp_def, splitNew_eq_isNew,
    SplitState.isNew, splitTime,
    projectHist_refineHist] using hf

/-- The old source is the head of every lifted start sequence.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `x`: the original state at which the declaration is read
* `hist`: the history being refined or projected
The result is the stated start-sequence identity or membership.
-/
theorem mem_old_src_startSeq_refineHist (σ : TimedSit ℝ) (T : ℝ) (x : σ.X)
    (hist : List (Move σ.S σ.X)) :
    SplitState.old x ∈ (splitWorld σ T).startSeq (.old x) (refineHist σ T hist) := by
  simp [EventGameForm.startSeq]

/-- A cut move contributes its midpoint to the lifted start sequence.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `m`: the original move represented in the refinement
* `hm`: the validity proof for the move used by the declaration
* `hist`: the history being refined or projected
The result is the stated start-sequence identity or membership.
-/
theorem mem_mid_startSeq_refineHist_cons (σ : TimedSit ℝ) (T : ℝ)
    {m : Move σ.S σ.X} (hm : CutMove σ T m) (hist : List (Move σ.S σ.X)) :
    SplitState.cutMid m ∈ (splitWorld σ T).startSeq (.old m.src) (refineHist σ T (m :: hist)) := by
  have hlift : liftFirst σ T m = firstMove σ m := by
    simp [liftFirst, hm.2.1, hm.2.2]
  simp [refineHist, hm, hlift, EventGameForm.startSeq, firstMove, secondMove,
    splitWorld, hm.2.2]

/-- An original waypoint destination belongs to the lifted start sequence.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `m`: the original move represented in the refinement
* `hm`: the validity proof for the move used by the declaration
* `hw`: the waypoint-flag hypothesis for the move
* `hist`: the history being refined or projected
The result is the stated start-sequence identity or membership.
-/
theorem mem_old_dst_startSeq_refineHist_cons (σ : TimedSit ℝ) (T : ℝ)
    {m : Move σ.S σ.X} (hm : σ.W.IsMove m) (hw : σ.W.wp m.e m.y = true)
    (hist : List (Move σ.S σ.X)) :
    SplitState.old m.dst ∈ (splitWorld σ T).startSeq (.old m.src) (refineHist σ T (m :: hist)) := by
  by_cases hc : CutMove σ T m
  · have hlift : liftFirst σ T m = firstMove σ m := by
      simp [liftFirst, hc.2.1, hc.2.2]
    simp [refineHist, hc, hlift, EventGameForm.startSeq, firstMove, secondMove,
      splitWorld, hw]
  · have hcd : ¬ cutDraw σ T m.src m.e m.y := by
      intro hcd
      exact hc ⟨hm, hcd, hw⟩
    have hlift : liftFirst σ T m = oldMove σ m := by
      simp [liftFirst, hcd]
    simp [refineHist, hc, hlift, EventGameForm.startSeq, oldMove, splitWorld, hw]

/-- Start-sequence membership is preserved from the tail of a lifted history.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `m`: the original move represented in the refinement
* `hm`: the validity proof for the move used by the declaration
* `hist`: the history being refined or projected
* `y`: the state or pre-event state being read
* `hne`: the proof that `y` is not the old destination `old m.dst`
* `hy`: the membership proof for `y` in the start sequence of the refined tail
The result is the stated start-sequence identity or membership.
-/
theorem mem_startSeq_refineHist_tail (σ : TimedSit ℝ) (T : ℝ)
    {m : Move σ.S σ.X} (hm : σ.W.IsMove m) {hist : List (Move σ.S σ.X)}
    {y : SplitState σ.S σ.X} (hne : y ≠ .old m.dst)
    (hy : y ∈ (splitWorld σ T).startSeq (.old m.dst) (refineHist σ T hist)) :
    y ∈ (splitWorld σ T).startSeq (.old m.src) (refineHist σ T (m :: hist)) := by
  have hy' := (List.mem_cons.1 hy).resolve_left hne
  by_cases hc : CutMove σ T m
  · have hlift : liftFirst σ T m = firstMove σ m := by
      simp [liftFirst, hc.2.1, hc.2.2]
    simp only [refineHist, hc, ↓reduceIte, hlift, EventGameForm.startSeq,
      List.filter_cons, firstMove, secondMove, splitWorld, hc.2.2, ↓reduceIte,
      List.map_cons, List.mem_cons]
    exact Or.inr (Or.inr (Or.inr hy'))
  · simp only [refineHist, hc, ↓reduceIte, EventGameForm.startSeq, List.filter_cons,
      List.mem_cons]
    refine Or.inr ?_
    by_cases hwf : (splitWorld σ T).wp (liftFirst σ T m).e (liftFirst σ T m).y = true
    · simp only [hwf, ↓reduceIte]
      exact List.mem_cons_of_mem _ hy'
    · simpa [hwf] using hy'

/-- If a history starts no later than `T` and ends after `T`, its lifted start sequence contains
an old boundary state at `T` or the midpoint of the event that straddles `T`.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `hT`: the proof that the original event game form is timed
* `x`: the original state at which the declaration is read
* `hist`: the history being refined or projected
The result is the stated start-sequence identity or membership.
-/
theorem exists_time_mem_startSeq_refineHist (σ : TimedSit ℝ) (T : ℝ)
    (hT : σ.W.toEventGameForm.Timed WaitLaw.fixed σ.t σ.τ) :
    ∀ (x : σ.X) (hist : List (Move σ.S σ.X)), σ.W.IsHistory x hist →
      σ.t x ≤ T → T < σ.t (EventGameForm.endState x hist) →
      ∃ y ∈ (splitWorld σ T).startSeq (.old x) (refineHist σ T hist),
        splitTime σ T y = T := by
  intro x hist
  induction hist generalizing x with
  | nil =>
    intro hh hx hend
    simp [EventGameForm.endState] at hend
    linarith
  | cons m hist ih =>
    intro hh hx hend
    rcases hh with ⟨hsrc, hm, hh'⟩
    subst x
    rw [EventGameForm.endState_cons] at hend
    by_cases hxT : σ.t m.src = T
    · exact ⟨.old m.src, mem_old_src_startSeq_refineHist σ T m.src (m :: hist), hxT⟩
    have hxlt : σ.t m.src < T := lt_of_le_of_ne hx hxT
    by_cases hw : σ.W.wp m.e m.y = true
    · have hland := hT.events.land_time m hm hw
      by_cases hTd : T < σ.t m.dst
      · have hc : CutMove σ T m := ⟨hm, ⟨hxlt, by rwa [← hland]⟩, hw⟩
        exact ⟨.cutMid m, mem_mid_startSeq_refineHist_cons σ T hc hist, rfl⟩
      · have hle : σ.t m.dst ≤ T := le_of_not_gt hTd
        by_cases hdeq : σ.t m.dst = T
        · exact ⟨.old m.dst, mem_old_dst_startSeq_refineHist_cons σ T hm hw hist, hdeq⟩
        · have hlt : σ.t m.dst < T := lt_of_le_of_ne hle hdeq
          obtain ⟨y, hy, hty⟩ := ih m.dst hh' hle hend
          have hne : y ≠ .old m.dst := by
            intro he
            subst y
            exact hdeq hty
          exact ⟨y, mem_startSeq_refineHist_tail σ T hm hne hy, hty⟩
    · have hw' : σ.W.wp m.e m.y = false := Bool.eq_false_of_not_eq_true hw
      have htime := (hT.time m hm).2 hw'
      obtain ⟨y, hy, hty⟩ := ih m.dst hh' (htime ▸ hx) hend
      have hne : y ≠ .old m.dst := by
        intro he
        subst y
        exact hxT (htime ▸ hty)
      exact ⟨y, mem_startSeq_refineHist_tail σ T hm hne hy, hty⟩

/-- Time monotonicity restricts to the suffix beginning at a chosen state.

* `X`: the type of states
* `t`: the time function on states
* `a`: the point, or the prefix before the chosen state, as appropriate
* `y`: the state or pre-event state being read
* `b`: the suffix after the chosen state
The result is the proposition stated by the declaration.
-/
theorem evTimeMono_suffix {X : Type} {t : X → ℝ} :
    ∀ (a : List X) (y : X) (b : List X), EvTimeMono t (a ++ y :: b) → EvTimeMono t (y :: b) := by
  intro a
  induction a with
  | nil => intro y b h; exact h
  | cons z a ih =>
    intro y b h
    cases a with
    | nil => exact h.2
    | cons w a => exact ih y b h.2

/-- The constructed refinement exposes every age before the end of an arbitrary play.

* `σ`: the original timed situation
* `x`: the original state at which the declaration is read
* `hist`: the history being refined or projected
* `hA`: the proof that the original situation is admissible
* `hp`: the proof that the given history is a play from `x`
* `u`: the age measured from the start of the play
* `hu`: the nonnegativity hypothesis for the age `u`
* `hD`: the hypothesis that `u` is strictly before the end of the play
The result is the proposition stated by the declaration.
-/
theorem splitExposes_at (σ : TimedSit ℝ) (x : σ.X) (hist : List (Move σ.S σ.X))
    (hA : σ.Adm) (hp : σ.IsPlay x hist) (u : ℝ) (hu : 0 ≤ u)
    (hD : u < σ.t (EventGameForm.endState x hist) - σ.t x) : σ.SplitExposes x hist u := by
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
  have hlater : ∀ z' ∈ b, u < (splitSit σ T).t z' - σ.t x := by
    intro z' hz'
    have hge := evTimeMono_head_le y b hs z' (List.mem_cons_of_mem y hz')
    have hge' : T ≤ splitTime σ T z' := by rwa [hyT] at hge
    have hne : splitTime σ T z' ≠ T := hb z' hz'
    have hgt : T < splitTime σ T z' := lt_of_le_of_ne hge' (Ne.symm hne)
    change u < splitTime σ T z' - σ.t x
    dsimp [T] at hgt
    linarith
  refine ⟨splitSit σ T, oldEmbed σ T, splitNew σ T, refineHist σ T hist, a, b, y,
    splitSit_adm σ T x hA, splitSit_unit σ T, split_splitOf σ T hA,
    refineHist_isPlay σ T hp, ?_, ?_, ?_, hlater⟩
  · simp only [splitSit_X, splitSit_W, splitNew_eq_isNew]
    rw [show oldEmbed σ T = SplitState.old from funext (oldEmbed_eq_old σ T)]
    exact startSeq_refineHist_filter σ T hp
  · exact hl
  · change splitTime σ T y - σ.t x = u
    rw [hyT]
    dsimp [T]
    ring

/-- Every age of every play is exposed by a split. -/
theorem smSplitExposure : _root_.SafeAgents.SMSplitExposure := by
  intro σ x hist hA hp u hu hD
  exact splitExposes_at σ x hist hA hp u hu hD

/-- The instant-path claim with the aggregate evaluated at the end state. -/
theorem smInstPathStepEndClaim : _root_.SafeAgents.SMInstPathStepEndClaim :=
  smInstPathStepEndClaim_iff.2 smSplitExposure

end SMSplitExposure

end SafeAgents

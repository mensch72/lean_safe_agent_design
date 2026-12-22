import SafeAgents.Power.Axioms.SMInstForms
import SafeAgents.Power.Axioms.ParPathLaw

/-!
# Exposure of every instant by a split of the waits

This module refines one absolute time `T` into every event that straddles it.  Old ranks are
 doubled and the old path policy is read through the underlying original state.  A new
intermediate state stores the original move, so its second, deterministic step has rank between
those of the old source and destination.  Events containing sub-moves are refined as a whole:
all their pre-event states receive the new event time `T`, as required by `EventTimes.keep`.

The human record of the refinement has one universal reach goal and unit weights.  `SplitOf`
does not relate goals or weights of a split to those of the original situation; its path-law
condition concerns only the unchanged joint policy and robot profile.
-/

namespace SafeAgents

open Set

/-- **The claim with P at the end state**: the instant path of a play is its step path when the
state is constant between events and `P` at the end state is the final value `y`.

The claim has no parameters; the result is that proposition. -/
def SMInstPathStepEndClaim : Prop :=
  ∀ (P : PPObject ℝ) (σ : TimedSit ℝ) (x : σ.X) (hist : List (Move σ.S σ.X))
    (qs : List (ℝ × ℝ)) (y : ℝ), σ.Adm → σ.IsPlay x hist →
    eventPairs (σ.ppv P) σ.t (σ.W.startSeq x hist) = qs ++ [(y, 1)] →
    σ.StepConstant P x hist → σ.ppv P (EventGameForm.endState x hist) = y →
    InstPath P σ x hist (stepPath qs y)

/-- **Every age of every play of an admissible situation is exposed by some split.**

The claim has no parameters; the result is that proposition. -/
def SMSplitExposure : Prop :=
  ∀ (σ : TimedSit ℝ) (x : σ.X) (hist : List (Move σ.S σ.X)), σ.Adm → σ.IsPlay x hist →
    σ.StepExposed x hist

/-- **`SMInstPathStepEndClaim` is the exposure of every age**: with the aggregate 0 the
constancy and the end state hold on every play, so the claim gives the instant path and with it
the exposure (`TimedSit.instPath_stepPath_iff`); conversely the exposure, the constancy and the
end state give the instant path.

It has no parameters; the result is `SMInstPathStepEndClaim ↔ SMSplitExposure`. -/
theorem smInstPathStepEndClaim_iff : SMInstPathStepEndClaim ↔ SMSplitExposure := by
  constructor
  · intro h σ x hist hA hp
    have hl : σ.W.startSeq x hist = x :: (hist.filter fun m => σ.W.wp m.e m.y).map Move.dst :=
      rfl
    obtain ⟨a₀, w₀, ha₀, -⟩ := σ.time_endState hA.2 x hist hp.2.1
    obtain ⟨qs, hq⟩ := eventPairs_append_singleton (σ.ppv zeroPP) σ.t a₀ w₀
    rw [← ha₀] at hq
    have hC : σ.StepConstant zeroPP x hist := by
      intro u p₀ hu _ hv
      obtain ⟨σ', ι, new, hist', a, b, y, -, -, -, -, -, -, -, -, rfl⟩ := hv
      obtain ⟨a', b', w, hd, hw, hb⟩ := exists_last_decomp (fun z => σ.t z - σ.t x ≤ u)
        (σ.W.startSeq x hist) ⟨x, by rw [hl]; exact List.mem_cons_self, by simpa using hu⟩
      exact ⟨a', b', w, hd, hw, fun z hz => not_le.1 (hb z hz), rfl⟩
    exact ((σ.instPath_stepPath_iff zeroPP hA x hist hp qs 0 hq).1
      (h zeroPP σ x hist qs 0 hA hp hq hC rfl)).1
  · intro h P σ x hist qs y hA hp he hC hP
    exact (σ.instPath_stepPath_iff P hA x hist hp qs y he).2 ⟨h σ x hist hA hp, hC, hP⟩

namespace SMSplitExposure

open scoped BigOperators

/-- The states of the refinement: an old state, an adjusted pre-event state, or the midpoint of
an original move.

* `S`: the original game signature
* `X`: the type of states
The result is the type whose constructors represent the indicated refined states or cases.
-/
inductive SplitState (S : GameSig) (X : Type) : Type
/-- An old original state embedded in the refinement.

* `x`: the original state being embedded

The result is the old-state constructor of `SplitState`. -/
  | old (x : X)
/-- The adjusted pre-event state of an event straddling the split time.

* `src`: the source of the event
* `e`: its event type
* `y`: its original pre-event state

The result is the adjusted-pre-state constructor of `SplitState`. -/
  | cutPre (src : X) (e : S.E) (y : X)
/-- The midpoint inserted into an original waypoint move.

* `m`: the original move whose wait is split

The result is the midpoint constructor of `SplitState`. -/
  | cutMid (m : Move S X)
  deriving DecidableEq

namespace SplitState

variable {S : GameSig} {X : Type}

/-- The original pre-event state whose information a refined state carries.

* `S`: the original game signature
* `X`: the type of states
The result is the refinement component described above.
-/
def base : SplitState S X → X
  | old x => x
  | cutPre _ _ y => y
  | cutMid m => m.y

/-- The original destination represented by a refined state.

* `S`: the original game signature
* `X`: the type of states
The result is the refinement component described above.
-/
def baseDst : SplitState S X → X
  | old x => x
  | cutPre _ _ y => y
  | cutMid m => m.dst

/-- Whether a refined state is new, without passing through `splitSit`.

* `S`: the original game signature
* `X`: the type of states
The result is the refinement component described above.
-/
def isNew : SplitState S X → Bool
  | old _ => false
  | cutPre _ _ _ => true
  | cutMid _ => true

/-- The tag put in the refined information states.

* `S`: the original game signature
* `X`: the type of states
The result is the refinement component described above.
-/
def tag : SplitState S X → Option (Move S X)
  | old _ => none
  | cutPre _ _ _ => none
  | cutMid m => some m

end SplitState

/-- The signature of the refinement.  A midpoint has its original move in its information state;
its menu contains exactly the action of that move.

* `S`: the original game signature
* `X`: the type of states
The result is the refinement component described above.
-/
@[reducible] noncomputable def splitSig (S : GameSig) (X : Type) : GameSig where
  M := S.M
  E := S.E
  B := Option (Move S X) × S.B
  A := S.A
  decB := Classical.decEq _
  kind := S.kind
  owner := S.owner
  menu := fun e b => match b.1 with
    | none => S.menu e b.2
    | some m => if e = m.e then [m.a] else []

/-- The robot profile of the refinement; it is deterministic at the tagged midpoint labels.

* `σ`: the original timed situation
The result is the refinement component described above.
-/
noncomputable def splitProfile (σ : TimedSit ℝ) : Profile (splitSig σ.S σ.X) ℝ :=
  fun e b => match b.1 with
    | none => σ.π e b.2
    | some m => if e = m.e then FinDist.pure m.a else FinDist.zero

/-- The joint policy of the refinement.  Untagged information tuples are those of the original
model; a tagged owner determines the unique midpoint action.

* `σ`: the original timed situation
The result is the refinement component described above.
-/
noncomputable def splitJoint (σ : TimedSit ℝ) : InfoPolicy (splitSig σ.S σ.X) ℝ :=
  fun e bs => match (bs (σ.S.owner e)).bind (fun b => b.1) with
    | none => σ.H.joint e (fun i => (bs i).map Prod.snd)
    | some m => if e = m.e then FinDist.pure m.a else FinDist.zero

/-- The human record of the refinement: the original ownership and joint behaviour, one
universal reach goal for every mover, and unit weights.

* `σ`: the original timed situation
The result is the refinement component described above.
-/
noncomputable def splitRecord (σ : TimedSit ℝ) :
    HumanModel (splitSig σ.S σ.X) (GoalSet Unit Unit (SplitState σ.S σ.X) ℝ)
      Unit (SplitState σ.S σ.X) ℝ where
  own := σ.H.own
  relevant := fun _ => []
  goals := fun _ => GoalSet.listed [()] (fun _ _ => true) (fun _ => 1)
  cond := fun _ _ => splitJoint σ
  joint := splitJoint σ
  weight := fun _ => 1

/-- Whether the event drawn at `x` straddles the refinement time.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `x`: the original state at which the declaration is read
* `e`: the event type being read
* `y`: the state or pre-event state being read
The result is the refinement component described above.
-/
def cutDraw (σ : TimedSit ℝ) (T : ℝ) (x : σ.X) (e : σ.S.E) (y : σ.X) : Prop :=
  σ.t x < T ∧ T < σ.τ y

/-- Whether an original move has a midpoint in the refinement.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `m`: the original move represented in the refinement
The result is the refinement component described above.
-/
def CutMove (σ : TimedSit ℝ) (T : ℝ) (m : Move σ.S σ.X) : Prop :=
  σ.W.IsMove m ∧ cutDraw σ T m.src m.e m.y ∧ σ.W.wp m.e m.y = true

open Classical in
/-- The world obtained by cutting every event from before `T` to after `T` into two events.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
The result is the refinement component described above.
-/
noncomputable def splitWorld (σ : TimedSit ℝ) (T : ℝ) :
    WorldModel (splitSig σ.S σ.X) (SplitState σ.S σ.X) ℝ where
  info := fun i z => (z.tag, σ.W.info i z.base)
  pre := fun
    | .old x => (σ.W.pre x).map fun p =>
        (p.1, if cutDraw σ T x p.1 p.2 then .cutPre x p.1 p.2 else .old p.2)
    | .cutPre _ _ _ => FinDist.zero
    | .cutMid m => if CutMove σ T m then FinDist.pure (m.e, SplitState.cutMid m)
      else FinDist.zero
  land := fun e z a => match z with
    | .old y => (σ.W.land e y a).map SplitState.old
    | .cutPre x e₀ y => if e = e₀ then (σ.W.land e y a).map fun dst =>
        if σ.W.wp e y then .cutMid ⟨x, e, y, a, dst⟩ else .old dst
      else FinDist.zero
    | .cutMid m => if e = m.e then FinDist.pure (.old m.dst) else FinDist.zero
  hold := fun m => match m.src, m.y, m.dst with
    | .old x, .old y, .old dst => σ.W.hold ⟨x, m.e, y, m.a, dst⟩
    | .old x, .cutPre _ _ _, .cutMid _ => WaitLaw.fixed (T - σ.t x)
    | .cutMid q, _, .old _ => WaitLaw.fixed (σ.t q.dst - T)
    | _, _, _ => WaitLaw.none
  wp := fun e z => match z with
    | .old y => σ.W.wp e y
    | .cutPre _ _ y => σ.W.wp e y
    | .cutMid _ => true
  rank := fun
    | .old x => 2 * σ.W.rank x
    | .cutPre _ _ _ => 0
    | .cutMid m => 2 * σ.W.rank m.src - 1
  importance := FinDist.zero

/-- The start states of the refinement: old starts and all midpoints.

* `σ`: the original timed situation
The result is the refinement component described above.
-/
def splitStart (σ : TimedSit ℝ) : SplitState σ.S σ.X → Bool
  | .old x => σ.start x
  | .cutPre _ _ _ => false
  | .cutMid _ => true

/-- The state times of the refinement.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
The result is the refinement component described above.
-/
def splitTime (σ : TimedSit ℝ) (T : ℝ) : SplitState σ.S σ.X → ℝ
  | .old x => σ.t x
  | .cutPre _ _ _ => T
  | .cutMid _ => T

/-- The pending event times of the refinement.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
The result is the refinement component described above.
-/
def splitEventTime (σ : TimedSit ℝ) (T : ℝ) : SplitState σ.S σ.X → ℝ
  | .old y => σ.τ y
  | .cutPre _ _ _ => T
  | .cutMid m => σ.τ m.y

/-- The timed situation refining `σ` at `T`.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
The result is the refinement component described above.
-/
noncomputable def splitSit (σ : TimedSit ℝ) (T : ℝ) : TimedSit ℝ where
  S := splitSig σ.S σ.X
  X := SplitState σ.S σ.X
  Γ := Unit
  decX := inferInstance
  W := splitWorld σ T
  H := splitRecord σ
  r := σ.r
  humans := []
  start := splitStart σ
  π := splitProfile σ
  t := splitTime σ T
  τ := splitEventTime σ T

/-- The embedding of old states in the refinement.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
The result is the refinement component described above.
-/
def oldEmbed (σ : TimedSit ℝ) (T : ℝ) : σ.X → (splitSit σ T).X := SplitState.old

/-- The new states of the refinement.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
The result is the refinement component described above.
-/
def splitNew (σ : TimedSit ℝ) (T : ℝ) : (splitSit σ T).X → Bool
  | .old _ => false
  | .cutPre _ _ _ => true
  | .cutMid _ => true

/-- The direct newness flag agrees with `splitNew`.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `z`: the refined state being tested
The result is the proposition stated by the declaration.
-/
theorem splitNew_eq_isNew (σ : TimedSit ℝ) (T : ℝ) (z : SplitState σ.S σ.X) :
    splitNew σ T z = z.isNew := by
  cases z <;> rfl

/-! ### The closed policy of the refinement -/

/-- The refinement property or component `splitSig_owner`.

* `S`: the original game signature
* `X`: the type of states
The result is the proposition stated by the declaration.
-/
@[simp] theorem splitSig_owner (S : GameSig) (X : Type) :
    (splitSig S X).owner = S.owner := rfl

/-- The refinement property or component `splitRecord_own`.

* `σ`: the original timed situation
The result is the proposition stated by the declaration.
-/
@[simp] theorem splitRecord_own (σ : TimedSit ℝ) : (splitRecord σ).own = σ.H.own := rfl

/-- The refinement property or component `splitRecord_joint`.

* `σ`: the original timed situation
The result is the proposition stated by the declaration.
-/
@[simp] theorem splitRecord_joint (σ : TimedSit ℝ) : (splitRecord σ).joint = splitJoint σ := rfl

/-- The refinement property or component `split_believed`.

* `σ`: the original timed situation
* `i`: the mover whose policy or belief is read
The result is the proposition stated by the declaration.
-/
@[simp] theorem split_believed (σ : TimedSit ℝ) (i : σ.S.M) :
    believed (splitSig σ.S σ.X) (splitRecord σ).own i = believed σ.S σ.H.own i := rfl

/-- The refinement property or component `splitSig_believed_apply`.

* `σ`: the original timed situation
* `i`: the mover whose policy or belief is read
The result is the proposition stated by the declaration.
-/
@[simp] theorem splitSig_believed_apply (σ : TimedSit ℝ) (i : σ.S.M) :
    believed (splitSig σ.S σ.X) σ.H.own i = believed σ.S σ.H.own i := rfl

/-- The refinement property or component `splitSig_believed`.

* `σ`: the original timed situation
The result is the proposition stated by the declaration.
-/
@[simp] theorem splitSig_believed (σ : TimedSit ℝ) :
    believed (splitSig σ.S σ.X) σ.H.own = believed σ.S σ.H.own :=
  funext (splitSig_believed_apply σ)

/-- The robot profile is a policy of the refined signature.

* `σ`: the original timed situation
* `hπ`: the proof that the original robot profile is a policy
The result is the proposition stated by the declaration.
-/
theorem splitProfile_isPolicy (σ : TimedSit ℝ) (hπ : σ.π.IsPolicy) :
    (splitProfile σ).IsPolicy where
  onMenu := by
    intro e b a ha
    rcases b with ⟨tag, b⟩
    cases tag with
    | none => exact hπ.onMenu e b a ha
    | some m =>
      by_cases he : e = m.e
      · subst e
        simp only [splitProfile, if_pos rfl] at ha
        obtain rfl := FinDist.Charges.of_pure ha
        simp [splitSig]
      · simp only [splitProfile, if_neg he] at ha
        exact (SMGadget.not_charges_zero ha).elim
  prob := by
    intro e b hmenu
    rcases b with ⟨tag, b⟩
    cases tag with
    | none => exact hπ.prob e b hmenu
    | some m =>
      by_cases he : e = m.e
      · subst e
        simp only [splitProfile, if_pos rfl]
        exact FinDist.isProb_pure _
      · simp [splitSig, he] at hmenu

/-- The joint policy at an old state is the original joint policy.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `grp`: the group of movers whose joint policy is used
* `e`: the event type being read
* `y`: the state or pre-event state being read
The result is the proposition stated by the declaration.
-/
theorem splitJoint_old (σ : TimedSit ℝ) (T : ℝ) (grp : σ.S.M → Bool) (e : σ.S.E) (y : σ.X) :
    (splitWorld σ T).toEventGameForm.liftInfo grp (splitJoint σ) e (.old y) =
      σ.W.toEventGameForm.liftInfo grp σ.H.joint e y := by
  by_cases hgrp : grp (σ.S.owner e) = true <;>
    simp [EventGameForm.liftInfo, EventGameForm.infoTuple, splitWorld, splitJoint,
      SplitState.tag, SplitState.base, hgrp] <;> rfl

/-- The joint policy at an adjusted pre-event state is the original joint policy.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `grp`: the group of movers whose joint policy is used
* `x`: the original state at which the declaration is read
* `e₀`: the event type stored at the adjusted pre-event state
* `y`: the state or pre-event state being read
The result is the proposition stated by the declaration.
-/
theorem splitJoint_cutPre (σ : TimedSit ℝ) (T : ℝ) (grp : σ.S.M → Bool)
    (x : σ.X) (e₀ : σ.S.E) (y : σ.X) :
    (splitWorld σ T).toEventGameForm.liftInfo grp (splitJoint σ) e₀ (.cutPre x e₀ y) =
      σ.W.toEventGameForm.liftInfo grp σ.H.joint e₀ y := by
  by_cases hgrp : grp (σ.S.owner e₀) = true <;>
    simp [EventGameForm.liftInfo, EventGameForm.infoTuple, splitWorld, splitJoint,
      SplitState.tag, SplitState.base, hgrp] <;> rfl

/-- At a midpoint of its own event type, the joint policy is the pure stored action.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `grp`: the group of movers whose joint policy is used
* `e`: the event type being read
* `m`: the original move represented in the refinement
* `hgrp`: the input used by this refinement declaration
The result is the proposition stated by the declaration.
-/
theorem splitJoint_cutMid (σ : TimedSit ℝ) (T : ℝ) (grp : σ.S.M → Bool)
    (e : σ.S.E) (m : Move σ.S σ.X) (hgrp : grp (σ.S.owner e) = true) :
    (splitWorld σ T).toEventGameForm.liftInfo grp (splitJoint σ) e (.cutMid m) =
      if e = m.e then FinDist.pure m.a else FinDist.zero := by
  simp [EventGameForm.liftInfo, EventGameForm.infoTuple, splitWorld, splitJoint,
    SplitState.tag, hgrp]

/-- The closed plain policy agrees with the original one at every old state.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `e`: the event type being read
* `y`: the state or pre-event state being read
The result is the proposition stated by the declaration.
-/
theorem splitPlain_old (σ : TimedSit ℝ) (T : ℝ) (e : σ.S.E) (y : σ.X) :
    (splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ) e (.old y) =
      σ.H.plain σ.W.toEventGameForm σ.π e y := by
  unfold HumanModel.plain EventGameForm.closeWith
  simp only [splitRecord_own, splitRecord_joint, splitSig_believed]
  split_ifs with h
  · exact splitJoint_old σ T _ e y
  · rfl

/-- The closed plain policy agrees with the original one at an adjusted pre-event state.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `x`: the original state at which the declaration is read
* `e`: the event type being read
* `y`: the state or pre-event state being read
The result is the proposition stated by the declaration.
-/
theorem splitPlain_cutPre (σ : TimedSit ℝ) (T : ℝ) (x : σ.X) (e : σ.S.E) (y : σ.X) :
    (splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ) e
        (.cutPre x e y) = σ.H.plain σ.W.toEventGameForm σ.π e y := by
  unfold HumanModel.plain EventGameForm.closeWith
  simp only [splitRecord_own, splitRecord_joint, splitSig_believed]
  split_ifs with h
  · exact splitJoint_cutPre σ T _ x e y
  · rfl

/-- The closed plain policy at a midpoint is pure at its own event type and zero otherwise.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `e`: the event type being read
* `m`: the original move represented in the refinement
The result is the proposition stated by the declaration.
-/
theorem splitPlain_cutMid (σ : TimedSit ℝ) (T : ℝ) (e : σ.S.E) (m : Move σ.S σ.X) :
    (splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ) e (.cutMid m) =
      if e = m.e then FinDist.pure m.a else FinDist.zero := by
  unfold HumanModel.plain EventGameForm.closeWith
  simp only [splitRecord_own, splitRecord_joint, splitSig_believed]
  split_ifs with h he
  · rw [splitJoint_cutMid σ T _ e m h, if_pos he]
  · rw [splitJoint_cutMid σ T _ e m h, if_neg he]
  · simp_all [splitWorld, EventGameForm.infoAt, SplitState.tag, splitProfile]
  · simp_all [splitWorld, EventGameForm.infoAt, SplitState.tag, splitProfile]

/-- The menu at an old state is the original menu.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `e`: the event type being read
* `y`: the state or pre-event state being read
The result is the proposition stated by the declaration.
-/
theorem split_menuAt_old (σ : TimedSit ℝ) (T : ℝ) (e : σ.S.E) (y : σ.X) :
    (splitWorld σ T).toEventGameForm.menuAt e (.old y) = σ.W.toEventGameForm.menuAt e y := rfl

/-- The menu at an adjusted pre-event state is the original menu.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `x`: the original state at which the declaration is read
* `e₀`: the event type stored at the adjusted pre-event state
* `y`: the state or pre-event state being read
* `e`: the event type being read
The result is the proposition stated by the declaration.
-/
theorem split_menuAt_cutPre (σ : TimedSit ℝ) (T : ℝ) (x : σ.X) (e₀ : σ.S.E) (y : σ.X)
    (e : σ.S.E) :
    (splitWorld σ T).toEventGameForm.menuAt e (.cutPre x e₀ y) =
      σ.W.toEventGameForm.menuAt e y := rfl

/-- The menu at a midpoint is the singleton of its stored action at its own event type.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `e`: the event type being read
* `m`: the original move represented in the refinement
The result is the proposition stated by the declaration.
-/
theorem split_menuAt_cutMid (σ : TimedSit ℝ) (T : ℝ) (e : σ.S.E) (m : Move σ.S σ.X) :
    (splitWorld σ T).toEventGameForm.menuAt e (.cutMid m) =
      if e = m.e then [m.a] else [] := by
  simp [EventGameForm.menuAt, EventGameForm.infoAt, splitWorld, splitSig, SplitState.tag]

/-- The joint policy at an adjusted pre-event state, for any event type.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `grp`: the group of movers whose joint policy is used
* `x`: the original state at which the declaration is read
* `e₀`: the event type stored at the adjusted pre-event state
* `y`: the state or pre-event state being read
* `e`: the event type being read
The result is the proposition stated by the declaration.
-/
theorem splitJoint_cutPre_any (σ : TimedSit ℝ) (T : ℝ) (grp : σ.S.M → Bool)
    (x : σ.X) (e₀ : σ.S.E) (y : σ.X) (e : σ.S.E) :
    (splitWorld σ T).toEventGameForm.liftInfo grp (splitJoint σ) e (.cutPre x e₀ y) =
      σ.W.toEventGameForm.liftInfo grp σ.H.joint e y := by
  by_cases hgrp : grp (σ.S.owner e) = true <;>
    simp [EventGameForm.liftInfo, EventGameForm.infoTuple, splitWorld, splitJoint,
      SplitState.tag, SplitState.base, hgrp] <;> rfl

/-- The original joint policy lifts to a policy of the refined world.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `grp`: the group of movers whose joint policy is used
* `hJ`: the proof that the original joint policy is a policy on `grp`
The result is the proposition stated by the declaration.
-/
theorem splitJoint_isPolicyOn (σ : TimedSit ℝ) (T : ℝ) (grp : σ.S.M → Bool)
    (hJ : σ.H.joint.IsPolicyOn σ.W.toEventGameForm grp) :
    (splitJoint σ).IsPolicyOn (splitWorld σ T).toEventGameForm grp where
  onMenu := by
    intro e he z a ha
    cases z with
    | old y =>
      rw [splitJoint_old] at ha
      exact hJ.onMenu e he y a ha
    | cutPre x e₀ y =>
      rw [splitJoint_cutPre_any] at ha
      exact hJ.onMenu e he y a ha
    | cutMid m =>
      rw [splitJoint_cutMid σ T grp e m he] at ha
      by_cases heq : e = m.e
      · subst e
        simp only [if_pos rfl] at ha
        obtain rfl := FinDist.Charges.of_pure ha
        rw [split_menuAt_cutMid, if_pos rfl]
        exact List.mem_singleton_self _
      · simp only [if_neg heq] at ha
        exact (SMGadget.not_charges_zero ha).elim
  prob := by
    intro z q hq he hmenu
    rcases q with ⟨e, y⟩
    cases z with
    | old x =>
      obtain ⟨p, hp, hpq⟩ := FinDist.charges_map_iff.1 hq
      rcases p with ⟨e₀, y₀⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq
      by_cases hs : cutDraw σ T x e₀ y₀
      · simp only [hs, and_true, ↓reduceIte] at hmenu ⊢
        rw [splitJoint_cutPre]
        rw [split_menuAt_cutPre] at hmenu
        exact hJ.prob x (e₀, y₀) hp he hmenu
      · simp only [hs, ↓reduceIte] at hmenu ⊢
        rw [splitJoint_old]
        rw [split_menuAt_old] at hmenu
        exact hJ.prob x (e₀, y₀) hp he hmenu
    | cutPre x e₀ y => exact (SMGadget.not_charges_zero hq).elim
    | cutMid m =>
      by_cases hm : CutMove σ T m
      · simp only [splitWorld, hm, ↓reduceIte] at hq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (FinDist.Charges.of_pure hq)
        rw [splitJoint_cutMid σ T grp m.e m he]
        simp only [if_pos rfl]
        exact FinDist.isProb_pure _
      · simp only [splitWorld, if_neg hm] at hq
        exact (SMGadget.not_charges_zero hq).elim

/-- Every mover's universal goal set satisfies the goal-set laws.

* `σ`: the original timed situation
* `h`: the side-condition or membership hypothesis used by the declaration
The result is the proposition stated by the declaration.
-/
theorem splitGoals_wf (σ : TimedSit ℝ) (h : σ.S.M) : ((splitRecord σ).goals h).WF where
  volume_pos := by intro g hg; simp [splitRecord, GoalSet.listed]
  aims_reach := by intro g t hg hm; simp [splitRecord, GoalSet.listed]
  aims_waypoints := by intro g cells hg hm; simp [splitRecord, GoalSet.listed] at hm

/-- Every state is covered by the universal goal of every counted human.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
The result is the proposition stated by the declaration.
-/
theorem splitCoverage (σ : TimedSit ℝ) (T : ℝ) :
    Coverage (splitRecord σ) [] (splitStart σ) := by
  intro h hh z hz
  simp at hh

/-- Weak coverage of the refinement follows from its universal coverage.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
The result is the proposition stated by the declaration.
-/
theorem splitWeakCoverage (σ : TimedSit ℝ) (T : ℝ) :
    WeakCoverage (splitWorld σ T) (splitRecord σ) (splitProfile σ) [] (splitStart σ) :=
  (splitCoverage σ T).weak (fun h _ => splitGoals_wf σ h) (splitProfile σ)

/-! ### The four kinds of refined move -/

/-- An unchanged original move.

* `σ`: the original timed situation
* `m`: the original move represented in the refinement
The result is the refinement component described above.
-/
def oldMove (σ : TimedSit ℝ) (m : Move σ.S σ.X) :
    Move (splitSig σ.S σ.X) (SplitState σ.S σ.X) :=
  ⟨.old m.src, m.e, .old m.y, m.a, .old m.dst⟩

/-- An adjusted sub-move of an event that straddles `T`.

* `σ`: the original timed situation
* `m`: the original move represented in the refinement
The result is the refinement component described above.
-/
def cutSubMove (σ : TimedSit ℝ) (m : Move σ.S σ.X) :
    Move (splitSig σ.S σ.X) (SplitState σ.S σ.X) :=
  ⟨.old m.src, m.e, .cutPre m.src m.e m.y, m.a, .old m.dst⟩

/-- The first half of a waypoint move that straddles `T`.

* `σ`: the original timed situation
* `m`: the original move represented in the refinement
The result is the refinement component described above.
-/
def firstMove (σ : TimedSit ℝ) (m : Move σ.S σ.X) :
    Move (splitSig σ.S σ.X) (SplitState σ.S σ.X) :=
  ⟨.old m.src, m.e, .cutPre m.src m.e m.y, m.a, .cutMid m⟩

/-- The deterministic second half of a waypoint move that straddles `T`.

* `σ`: the original timed situation
* `m`: the original move represented in the refinement
The result is the refinement component described above.
-/
def secondMove (σ : TimedSit ℝ) (m : Move σ.S σ.X) :
    Move (splitSig σ.S σ.X) (SplitState σ.S σ.X) :=
  ⟨.cutMid m, m.e, .cutMid m, m.a, .old m.dst⟩

/-- The original move represented by a refined move other than a second half.

* `σ`: the original timed situation
* `m`: the original move represented in the refinement
The result is the refinement component described above.
-/
def projectMove (σ : TimedSit ℝ) (m : Move (splitSig σ.S σ.X) (SplitState σ.S σ.X)) :
    Move σ.S σ.X where
  src := match m.src with
    | .old x => x
    | .cutPre x _ _ => x
    | .cutMid q => q.dst
  e := m.e
  y := m.y.base
  a := m.a
  dst := m.dst.baseDst

/-- Drop second halves and project every other refined move to the original one.

* `σ`: the original timed situation
The result is the refinement component described above.
-/
def projectHist (σ : TimedSit ℝ) :
    List (Move (splitSig σ.S σ.X) (SplitState σ.S σ.X)) → List (Move σ.S σ.X)
  | [] => []
  | m :: hist => match m.src with
    | .cutMid _ => projectHist σ hist
    | _ => projectMove σ m :: projectHist σ hist

/-- The four possibilities for a refined move.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
The result is the type whose constructors represent the indicated refined states or cases.
-/
inductive MoveCase (σ : TimedSit ℝ) (T : ℝ) :
    Move (splitSig σ.S σ.X) (SplitState σ.S σ.X) → Prop
/-- The case of an unchanged original move whose event does not straddle `T`.

* `m`: the original move
* `hm`: its validity proof
* `hc`: the proof that its event does not straddle `T`

The result is the unchanged-move case of `MoveCase`. -/
  | old (m : Move σ.S σ.X) (hm : σ.W.IsMove m) (hc : ¬ cutDraw σ T m.src m.e m.y) :
      MoveCase σ T (oldMove σ m)
/-- The case of an adjusted sub-move in an event straddling `T`.

* `m`: the original sub-move
* `hm`: its validity proof
* `hc`: the straddling proof
* `hw`: its non-waypoint proof

The result is the adjusted-sub-move case of `MoveCase`. -/
  | cutSub (m : Move σ.S σ.X) (hm : σ.W.IsMove m)
      (hc : cutDraw σ T m.src m.e m.y) (hw : σ.W.wp m.e m.y = false) :
      MoveCase σ T (cutSubMove σ m)
/-- The first half of a cut waypoint move.

* `m`: the original move
* `hm`: the proof that it is a valid cut waypoint move

The result is the first-half case of `MoveCase`. -/
  | first (m : Move σ.S σ.X) (hm : CutMove σ T m) : MoveCase σ T (firstMove σ m)
/-- The deterministic second half of a cut waypoint move.

* `m`: the original move
* `hm`: the proof that it is a valid cut waypoint move

The result is the second-half case of `MoveCase`. -/
  | second (m : Move σ.S σ.X) (hm : CutMove σ T m) : MoveCase σ T (secondMove σ m)

/-- Every move of the refined world is one of the four cases.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `m`: the original move represented in the refinement
* `hm`: the validity proof for the move used by the declaration
The result is the stated move validity or move-shape characterization.
-/
theorem isMove_cases (σ : TimedSit ℝ) (T : ℝ)
    {m : Move (splitSig σ.S σ.X) (SplitState σ.S σ.X)} (hm : (splitWorld σ T).IsMove m) :
    MoveCase σ T m := by
  rcases m with ⟨src, e, y, a, dst⟩
  rcases hm with ⟨hpre, hmenu, hland⟩
  cases src with
  | cutPre x e₀ y₀ => exact (SMGadget.not_charges_zero hpre).elim
  | cutMid q =>
    by_cases hq : CutMove σ T q
    · simp only [splitWorld, hq, ↓reduceIte] at hpre
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (FinDist.Charges.of_pure hpre)
      rw [split_menuAt_cutMid, if_pos rfl] at hmenu
      obtain rfl := List.mem_singleton.1 hmenu
      simp only [splitWorld, if_pos rfl] at hland
      obtain rfl := FinDist.Charges.of_pure hland
      exact MoveCase.second q hq
    · simp only [splitWorld, if_neg hq] at hpre
      exact (SMGadget.not_charges_zero hpre).elim
  | old x =>
    obtain ⟨p, hp, hpq⟩ := FinDist.charges_map_iff.1 hpre
    rcases p with ⟨e₀, y₀⟩
    obtain ⟨he, hy⟩ := Prod.mk.inj hpq
    change e₀ = e at he
    by_cases hc : cutDraw σ T x e₀ y₀
    · simp [hc] at hy
      subst e
      subst y
      rw [split_menuAt_cutPre] at hmenu
      simp [splitWorld] at hland
      obtain ⟨dst₀, hd, hdq⟩ := FinDist.charges_map_iff.1 hland
      by_cases hw : σ.W.wp e₀ y₀ = true
      · simp only [hw, ↓reduceIte] at hdq
        change SplitState.cutMid ⟨x, e₀, y₀, a, dst₀⟩ = dst at hdq
        subst dst
        exact MoveCase.first ⟨x, e₀, y₀, a, dst₀⟩
          ⟨⟨hp, hmenu, hd⟩, (by simpa [cutDraw] using hc), hw⟩
      · have hw' : σ.W.wp e₀ y₀ = false := Bool.eq_false_of_not_eq_true hw
        simp only [hw', Bool.false_eq_true, ↓reduceIte] at hdq
        change SplitState.old dst₀ = dst at hdq
        subst dst
        exact MoveCase.cutSub ⟨x, e₀, y₀, a, dst₀⟩ ⟨hp, hmenu, hd⟩ (by simpa [cutDraw] using hc) hw'
    · simp [hc] at hy
      subst e
      subst y
      rw [split_menuAt_old] at hmenu
      obtain ⟨dst₀, hd, hdq⟩ := FinDist.charges_map_iff.1 hland
      change SplitState.old dst₀ = dst at hdq
      subst dst
      exact MoveCase.old ⟨x, e₀, y₀, a, dst₀⟩ ⟨hp, hmenu, hd⟩
        (by simpa [cutDraw] using hc)

open Classical in
/-- Charged draws at an old state are exactly the original draws, with the pre-event state
adjusted precisely when its event straddles `T`.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `x`: the original state at which the declaration is read
* `e`: the event type being read
* `z`: the refined state being tested
The result is the proposition stated by the declaration.
-/
theorem charges_old_pre_iff (σ : TimedSit ℝ) (T : ℝ) (x : σ.X) (e : σ.S.E)
    (z : SplitState σ.S σ.X) :
    ((splitWorld σ T).pre (.old x)).Charges (e, z) ↔
      ∃ y, (σ.W.pre x).Charges (e, y) ∧
        z = if cutDraw σ T x e y then SplitState.cutPre x e y else SplitState.old y := by
  constructor
  · intro h
    obtain ⟨p, hp, hpq⟩ := FinDist.charges_map_iff.1 h
    rcases p with ⟨e₀, y⟩
    obtain ⟨he, hz⟩ := Prod.mk.inj hpq
    change e₀ = e at he
    subst e
    refine ⟨y, hp, ?_⟩
    exact hz.symm
  · rintro ⟨y, hp, rfl⟩
    exact FinDist.charges_map_iff.2 ⟨(e, y), hp, rfl⟩

/-- A midpoint has exactly its stored draw, and only when the stored move is cut.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `m`: the original move represented in the refinement
* `e`: the event type being read
* `z`: the refined state being tested
The result is the proposition stated by the declaration.
-/
theorem charges_mid_pre_iff (σ : TimedSit ℝ) (T : ℝ) (m : Move σ.S σ.X)
    (e : σ.S.E) (z : SplitState σ.S σ.X) :
    ((splitWorld σ T).pre (.cutMid m)).Charges (e, z) ↔
      CutMove σ T m ∧ e = m.e ∧ z = .cutMid m := by
  by_cases hm : CutMove σ T m
  · simp only [splitWorld, if_pos hm]
    constructor
    · intro h
      obtain ⟨he, hz⟩ := Prod.mk.inj (FinDist.Charges.of_pure h)
      exact ⟨hm, he, hz⟩
    · rintro ⟨-, rfl, rfl⟩
      exact FinDist.charges_pure _
  · simp only [splitWorld, if_neg hm]
    constructor
    · intro h; exact (SMGadget.not_charges_zero h).elim
    · rintro ⟨h, -, -⟩
      exact (hm h).elim

/-- Mapping a finite distribution preserves nonnegativity.

* `α`: the point type of the input finite distribution
* `β`: the point type produced by the first map or kernel
* `d`: the finite distribution being transformed
* `h`: the side-condition or membership hypothesis used by the declaration
* `f`: the map or kernel used in the finite-distribution identity
The result is the proposition stated by the declaration.
-/
theorem nonNeg_map {α β : Type} {d : FinDist ℝ α} (h : d.NonNeg) (f : α → β) :
    (d.map f).NonNeg := by
  intro p hp
  simp only [FinDist.map, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact h q hq

/-- Mapping a finite distribution preserves its mass.

* `α`: the point type of the input finite distribution
* `β`: the point type produced by the first map or kernel
* `f`: the map or kernel used in the finite-distribution identity
* `d`: the finite distribution being transformed
The result is the proposition stated by the declaration.
-/
theorem mass_map {α β : Type} (f : α → β) (d : FinDist ℝ α) : (d.map f).mass = d.mass := by
  simp [FinDist.mass, FinDist.map, List.map_map, Function.comp_def]

/-- Old states are terminal in the refinement exactly when they are terminal originally.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `x`: the original state at which the declaration is read
The result is the proposition stated by the declaration.
-/
theorem split_isTerminal_old (σ : TimedSit ℝ) (T : ℝ) (x : σ.X) :
    (splitWorld σ T).isTerminal (.old x) = σ.W.isTerminal x := by
  simp [EventGameForm.isTerminal, splitWorld, FinDist.map]

/-- The refined event game form is well formed.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `hG`: the well-formedness proof for the original event game form
* `hT`: the proof that the original event game form is timed
The result is the proposition stated by the declaration.
-/
theorem splitGameWF (σ : TimedSit ℝ) (T : ℝ)
    (hG : σ.W.toEventGameForm.WF)
    (hT : σ.W.toEventGameForm.Timed WaitLaw.fixed σ.t σ.τ) :
    (splitWorld σ T).toEventGameForm.WF where
  pre_nonneg := by
    intro z
    cases z with
    | old x => exact nonNeg_map (hG.pre_nonneg x) _
    | cutPre x e y =>
      intro p hp
      simp [splitWorld, FinDist.zero] at hp
    | cutMid m =>
      by_cases hm : CutMove σ T m
      · simp only [splitWorld, hm, ↓reduceIte]
        intro p hp
        simp [FinDist.pure] at hp
        rw [hp]
        exact zero_le_one
      · intro p hp
        simp [splitWorld, hm, FinDist.zero] at hp
  pre_mass := by
    intro z
    cases z with
    | old x =>
      rw [split_isTerminal_old]
      rcases hG.pre_mass x with ht | hm
      · exact Or.inl ht
      · exact Or.inr (mass_map _ _ |>.trans hm)
    | cutPre x e y => exact Or.inl rfl
    | cutMid m =>
      by_cases hm : CutMove σ T m
      · simp [EventGameForm.isTerminal, splitWorld, hm, FinDist.mass, FinDist.pure]
      · exact Or.inl (by simp [EventGameForm.isTerminal, splitWorld, hm, FinDist.zero])
  menu_ok := by
    intro z q hq
    cases z with
    | old x =>
      rcases q with ⟨e, y⟩
      obtain ⟨y₀, hp, rfl⟩ := (charges_old_pre_iff σ T x e y).1 hq
      by_cases hc : cutDraw σ T x e y₀
      · simp only [hc, ↓reduceIte, split_menuAt_cutPre]
        exact hG.menu_ok x (e, y₀) hp
      · simp only [hc, ↓reduceIte, split_menuAt_old]
        exact hG.menu_ok x (e, y₀) hp
    | cutPre x e y => exact (SMGadget.not_charges_zero hq).elim
    | cutMid m =>
      rcases q with ⟨e, y⟩
      obtain ⟨hm, rfl, rfl⟩ := (charges_mid_pre_iff σ T m e y).1 hq
      simp [split_menuAt_cutMid]
  chance_forced := by
    intro z q hq hc
    cases z with
    | old x =>
      rcases q with ⟨e, y⟩
      obtain ⟨y₀, hp, rfl⟩ := (charges_old_pre_iff σ T x e y).1 hq
      by_cases hs : cutDraw σ T x e y₀
      · simp only [hs, ↓reduceIte, split_menuAt_cutPre]
        exact hG.chance_forced x (e, y₀) hp hc
      · simp only [hs, ↓reduceIte, split_menuAt_old]
        exact hG.chance_forced x (e, y₀) hp hc
    | cutPre x e y => exact (SMGadget.not_charges_zero hq).elim
    | cutMid m =>
      rcases q with ⟨e, y⟩
      obtain ⟨hm, rfl, rfl⟩ := (charges_mid_pre_iff σ T m e y).1 hq
      simp [split_menuAt_cutMid]
  land_prob := by
    intro z q hq a ha
    cases z with
    | old x =>
      rcases q with ⟨e, y⟩
      obtain ⟨y₀, hp, rfl⟩ := (charges_old_pre_iff σ T x e y).1 hq
      by_cases hc : cutDraw σ T x e y₀
      · simp only [hc, ↓reduceIte] at ha ⊢
        rw [split_menuAt_cutPre] at ha
        simpa [splitWorld] using (hG.land_prob x (e, y₀) hp a ha).map _
      · simp only [hc, ↓reduceIte] at ha ⊢
        rw [split_menuAt_old] at ha
        exact (hG.land_prob x (e, y₀) hp a ha).map _
    | cutPre x e y => exact (SMGadget.not_charges_zero hq).elim
    | cutMid m =>
      rcases q with ⟨e, y⟩
      obtain ⟨hm, rfl, rfl⟩ := (charges_mid_pre_iff σ T m e y).1 hq
      rw [split_menuAt_cutMid, if_pos rfl] at ha
      obtain rfl := List.mem_singleton.1 ha
      simp only [splitWorld, if_pos rfl]
      exact FinDist.isProb_pure _
  rank_lt := by
    intro m hm
    cases isMove_cases σ T hm with
    | old q hq hc =>
      have hr := hG.rank_lt q hq
      simp [oldMove, splitWorld]
      omega
    | cutSub q hq hc hw =>
      have hr := hG.rank_lt q hq
      simp [cutSubMove, splitWorld]
      omega
    | first q hq =>
      have hr := hG.rank_lt q hq.1
      simp [firstMove, splitWorld]
      omega
    | second q hq =>
      have hr := hG.rank_lt q hq.1
      simp [secondMove, splitWorld]
      omega
  hold_wf := by
    intro m hm
    cases isMove_cases σ T hm with
    | old q hq hc => exact hG.hold_wf q hq
    | cutSub q hq hc hw => exact WaitLaw.none_wf
    | first q hq =>
      exact WaitLaw.fixed_wf (sub_nonneg.2 (le_of_lt hq.2.1.1))
    | second q hq =>
      have ht := hT.events.land_time q hq.1 hq.2.2
      exact WaitLaw.fixed_wf (sub_nonneg.2 (le_of_lt (ht ▸ hq.2.1.2)))

/-! ### Projection through the one-step laws -/

open Classical in
/-- The refined representative of an original move at an old source.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `m`: the original move represented in the refinement
The result is the refinement component described above.
-/
noncomputable def liftFirst (σ : TimedSit ℝ) (T : ℝ) (m : Move σ.S σ.X) :
    Move (splitSig σ.S σ.X) (SplitState σ.S σ.X) :=
  if cutDraw σ T m.src m.e m.y then
    if σ.W.wp m.e m.y then firstMove σ m else cutSubMove σ m
  else oldMove σ m

/-- Projection undoes `liftFirst`.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `m`: the original move represented in the refinement
The result is the proposition stated by the declaration.
-/
theorem projectMove_liftFirst (σ : TimedSit ℝ) (T : ℝ) (m : Move σ.S σ.X) :
    projectMove σ (liftFirst σ T m) = m := by
  unfold liftFirst
  split_ifs <;> rfl

/-- Projection on a history beginning with `liftFirst m` conses `m`.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `m`: the original move represented in the refinement
* `hist`: the history being refined or projected
The result is the proposition stated by the declaration.
-/
theorem projectHist_liftFirst_cons (σ : TimedSit ℝ) (T : ℝ) (m : Move σ.S σ.X)
    (hist : List (Move (splitSig σ.S σ.X) (SplitState σ.S σ.X))) :
    projectHist σ (liftFirst σ T m :: hist) = m :: projectHist σ hist := by
  unfold liftFirst
  split_ifs <;> rfl

/-- The plain closed policy of the refinement is a policy at its draws.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `hM`: the proof that the original situation belongs to the SemiMarkov domain
* `hπ`: the proof that the original robot profile is a policy
The result is the proposition stated by the declaration.
-/
theorem splitPlain_isPolicy (σ : TimedSit ℝ) (T : ℝ)
    (hM : IsSemiMarkov σ.W σ.H σ.r σ.humans σ.start) (hπ : σ.π.IsPolicy) :
    ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ)).IsPolicyAtDraws
      (splitWorld σ T).toEventGameForm := by
  unfold HumanModel.plain
  exact EventGameForm.closeWith_isPolicy _ (splitRecord σ).own (splitProfile_isPolicy σ hπ)
    (splitJoint_isPolicyOn σ T (believed (splitSig σ.S σ.X) (splitRecord σ).own)
      (by simpa using hM.dataWF.1.joint_isPolicy))

/-- Mapping a bind is binding the mapped continuations.

* `α`: the point type of the input finite distribution
* `β`: the point type produced by the first map or kernel
* `γ`: the point type produced by the second map
* `d`: the finite distribution being transformed
* `f`: the map or kernel used in the finite-distribution identity
* `g`: the second map or kernel used in the finite-distribution identity
The result is the proposition stated by the declaration.
-/
theorem finDist_map_bind {α β γ : Type} (d : FinDist ℝ α) (f : α → FinDist ℝ β)
    (g : β → γ) : (d.bind f).map g = d.bind fun a => (f a).map g := by
  simp [FinDist.bind, FinDist.map, List.map_flatMap, List.map_map, Function.comp_def]

/-- Binding a mapped distribution is binding after the map.

* `α`: the point type of the input finite distribution
* `β`: the point type produced by the first map or kernel
* `γ`: the point type produced by the second map
* `d`: the finite distribution being transformed
* `f`: the map or kernel used in the finite-distribution identity
* `g`: the second map or kernel used in the finite-distribution identity
The result is the proposition stated by the declaration.
-/
theorem finDist_bind_map {α β γ : Type} (d : FinDist ℝ α) (f : α → β)
    (g : β → FinDist ℝ γ) : (d.map f).bind g = d.bind fun a => g (f a) := by
  simp [FinDist.bind, FinDist.map, List.flatMap_map]

/-- Mapping twice is mapping the composite.

* `α`: the point type of the input finite distribution
* `β`: the point type produced by the first map or kernel
* `γ`: the point type produced by the second map
* `d`: the finite distribution being transformed
* `f`: the map or kernel used in the finite-distribution identity
* `g`: the second map or kernel used in the finite-distribution identity
The result is the proposition stated by the declaration.
-/
theorem finDist_map_map {α β γ : Type} (d : FinDist ℝ α) (f : α → β) (g : β → γ) :
    (d.map f).map g = d.map (g ∘ f) := by
  simp [FinDist.map, List.map_map, Function.comp_def]

/-- A pure distribution binds by substitution.

* `α`: the point type of the input finite distribution
* `β`: the point type produced by the first map or kernel
* `a`: the point, or the prefix before the chosen state, as appropriate
* `f`: the map or kernel used in the finite-distribution identity
The result is the proposition stated by the declaration.
-/
theorem finDist_pure_bind {α β : Type} (a : α) (f : α → FinDist ℝ β) :
    (FinDist.pure a).bind f = f a := by
  simp [FinDist.pure, FinDist.bind]

/-- Binds with pointwise equal continuations agree.

* `α`: the point type of the input finite distribution
* `β`: the point type produced by the first map or kernel
* `d`: the finite distribution being transformed
* `f`: the map or kernel used in the finite-distribution identity
* `g`: the second map or kernel used in the finite-distribution identity
* `h`: the side-condition or membership hypothesis used by the declaration
The result is the proposition stated by the declaration.
-/
theorem finDist_bind_congr {α β : Type} (d : FinDist ℝ α) {f g : α → FinDist ℝ β}
    (h : ∀ a, f a = g a) : d.bind f = d.bind g := by
  rw [funext h]

open Classical in
/-- The pre-event law at an old state.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `x`: the original state at which the declaration is read
The result is the proposition stated by the declaration.
-/
theorem split_pre_old (σ : TimedSit ℝ) (T : ℝ) (x : σ.X) :
    (splitWorld σ T).pre (.old x) = (σ.W.pre x).map fun p =>
      (p.1, if cutDraw σ T x p.1 p.2 then .cutPre x p.1 p.2 else .old p.2) := rfl

/-- The pre-event law at a valid midpoint.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `m`: the original move represented in the refinement
* `hm`: the validity proof for the move used by the declaration
The result is the proposition stated by the declaration.
-/
theorem split_pre_mid (σ : TimedSit ℝ) (T : ℝ) (m : Move σ.S σ.X)
    (hm : CutMove σ T m) :
    (splitWorld σ T).pre (.cutMid m) = FinDist.pure (m.e, .cutMid m) := by
  simp [splitWorld, hm]

/-- The move law at an old state is the original move law mapped through `liftFirst`.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `x`: the original state at which the declaration is read
The result is the proposition stated by the declaration.
-/
theorem split_moveLaw_old (σ : TimedSit ℝ) (T : ℝ) (x : σ.X) :
    (splitWorld σ T).moveLaw
        ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ)) (.old x) =
      (σ.W.moveLaw (σ.H.plain σ.W.toEventGameForm σ.π) x).map (liftFirst σ T) := by
  unfold EventGameForm.moveLaw
  rw [split_pre_old, finDist_bind_map, finDist_map_bind]
  apply finDist_bind_congr
  rintro ⟨e, y⟩
  by_cases hc : cutDraw σ T x e y
  · simp only [hc, ↓reduceIte]
    rw [splitPlain_cutPre]
    simp [splitWorld, finDist_map_bind, finDist_map_map, liftFirst, hc,
      firstMove, cutSubMove]
    apply finDist_bind_congr
    intro a
    congr 1
    funext dst
    by_cases hw : σ.W.wp e y = true <;>
      simp [liftFirst, hc, hw, firstMove, cutSubMove, Function.comp_def]
  · simp only [hc, ↓reduceIte]
    rw [splitPlain_old]
    simp [splitWorld, finDist_map_bind, finDist_map_map, liftFirst, hc, oldMove]
    apply finDist_bind_congr
    intro a
    congr 1
    funext dst
    simp [liftFirst, hc, oldMove, Function.comp_def]

/-- A valid midpoint has exactly one move, its second half.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `m`: the original move represented in the refinement
* `hm`: the validity proof for the move used by the declaration
The result is the proposition stated by the declaration.
-/
theorem split_moveLaw_mid (σ : TimedSit ℝ) (T : ℝ) (m : Move σ.S σ.X)
    (hm : CutMove σ T m) :
    (splitWorld σ T).moveLaw
        ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ)) (.cutMid m) =
      FinDist.pure (secondMove σ m) := by
  have hp := splitPlain_cutMid σ T m.e m
  simp only [ite_true] at hp
  unfold EventGameForm.moveLaw
  rw [split_pre_mid σ T m hm, finDist_pure_bind, hp, finDist_pure_bind]
  simp [splitWorld, FinDist.pure, FinDist.map, secondMove]

/-- A valid midpoint is not terminal.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `m`: the original move represented in the refinement
* `hm`: the validity proof for the move used by the declaration
The result is the proposition stated by the declaration.
-/
theorem split_isTerminal_mid (σ : TimedSit ℝ) (T : ℝ) (m : Move σ.S σ.X)
    (hm : CutMove σ T m) : (splitWorld σ T).isTerminal (.cutMid m) = false := by
  simp [EventGameForm.isTerminal, splitWorld, hm, FinDist.pure]

/-- The rank of an old state is doubled.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `x`: the original state at which the declaration is read
The result is the proposition stated by the declaration.
-/
theorem split_rank_old (σ : TimedSit ℝ) (T : ℝ) (x : σ.X) :
    (splitWorld σ T).rank (.old x) = 2 * σ.W.rank x := rfl

/-- Projection drops a second half at the head of a history.

* `σ`: the original timed situation
* `m`: the original move represented in the refinement
* `hist`: the history being refined or projected
The result is the proposition stated by the declaration.
-/
theorem projectHist_second_cons (σ : TimedSit ℝ) (m : Move σ.S σ.X)
    (hist : List (Move (splitSig σ.S σ.X) (SplitState σ.S σ.X))) :
    projectHist σ (secondMove σ m :: hist) = projectHist σ hist := rfl

/-- A valid midpoint's path law consists of its second half followed by the old continuation.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `m`: the original move represented in the refinement
* `hm`: the validity proof for the move used by the declaration
* `k`: the rank or fuel parameter of the old continuation
The result is the proposition stated by the declaration.
-/
theorem split_pathLaw_mid (σ : TimedSit ℝ) (T : ℝ) (m : Move σ.S σ.X)
    (hm : CutMove σ T m) (k : ℕ) :
    (splitWorld σ T).pathLaw
        ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ))
        (2 * k + 1) (.cutMid m) =
      ((splitWorld σ T).pathLaw
        ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ))
        (2 * k) (.old m.dst)).map (secondMove σ m :: ·) := by
  simp only [EventGameForm.pathLaw, split_isTerminal_mid σ T m hm, Bool.false_eq_true,
    ↓reduceIte, split_moveLaw_mid σ T m hm, finDist_pure_bind, secondMove]

/-- Projection commutes with the full path law, at the denotational level.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `hA`: the proof that the original situation is admissible
* `x`: the original state at which the declaration is read
The result is the proposition stated by the declaration.
-/
theorem split_pathLawFrom_project (σ : TimedSit ℝ) (T : ℝ) (hA : σ.Adm) (x : σ.X) :
    (((splitWorld σ T).pathLawFrom
        ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ)) (.old x)).map
      (projectHist σ)).toFinsupp = (σ.W.pathLawFrom (σ.H.plain σ.W.toEventGameForm σ.π) x).toFinsupp := by
  have hG := hA.1.1.gameWF
  have hRG := splitGameWF σ T hG hA.2
  have hOπ := HumanModel.plain_isPolicy hA.1.1.dataWF.1 hA.1.2.1
  have hRπ := splitPlain_isPolicy σ T hA.1.1 hA.1.2.1
  have main : ∀ (r : ℕ) (x : σ.X), σ.W.rank x = r →
      (((splitWorld σ T).pathLawFrom
          ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ)) (.old x)).map
        (projectHist σ)).toFinsupp =
        (σ.W.pathLawFrom (σ.H.plain σ.W.toEventGameForm σ.π) x).toFinsupp := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro x hx
      cases r with
      | zero =>
        simp [EventGameForm.pathLawFrom, EventGameForm.pathLaw, hx, splitWorld,
          projectHist, FinDist.pure, FinDist.map]
      | succ k =>
        by_cases ht : σ.W.isTerminal x = true
        · rw [EventGameForm.pathLawFrom, EventGameForm.pathLawFrom, split_rank_old, hx,
            show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
          simp [EventGameForm.pathLaw, ht, split_isTerminal_old,
            projectHist, FinDist.pure, FinDist.map]
        · have hnt : σ.W.isTerminal x = false := Bool.eq_false_of_not_eq_true ht
          rw [EventGameForm.pathLawFrom, EventGameForm.pathLawFrom, split_rank_old, hx,
            show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
          conv_lhs => rw [EventGameForm.pathLaw]
          conv_rhs => rw [EventGameForm.pathLaw]
          simp only [split_isTerminal_old, hnt, Bool.false_eq_true, ↓reduceIte]
          rw [split_moveLaw_old, finDist_bind_map, finDist_map_bind]
          apply FinDist.toFinsupp_bind_congr
          intro m hm
          obtain ⟨hsrc, hmv, ha⟩ := σ.W.moveLaw_charges hOπ.onMenu hm
          have hlt := hG.rank_lt m hmv
          rw [hsrc, hx] at hlt
          have hi := ih (σ.W.rank m.dst) (by omega) m.dst rfl
          have hOstab : (σ.W.pathLaw (σ.H.plain σ.W.toEventGameForm σ.π) k m.dst).toFinsupp =
              (σ.W.pathLawFrom (σ.H.plain σ.W.toEventGameForm σ.π) m.dst).toFinsupp :=
            parSG_pathLaw_toFinsupp_of_rank_le _ hG hOπ k m.dst (by omega)
          rw [FinDist.toFinsupp_map] at hi
          have hfun : (projectHist σ ∘ fun z => liftFirst σ T m :: z) =
              (m :: ·) ∘ projectHist σ := by
            funext z
            exact projectHist_liftFirst_cons σ T m z
          simp only [FinDist.toFinsupp_map, Meas.map_map]
          rw [hfun, ← Meas.map_map]
          by_cases hc : cutDraw σ T m.src m.e m.y
          · by_cases hw : σ.W.wp m.e m.y = true
            · have hcut : CutMove σ T m := ⟨hmv, hc, hw⟩
              simp only [liftFirst, hc, hw, ↓reduceIte, firstMove]
              rw [split_pathLaw_mid σ T m hcut, FinDist.toFinsupp_map]
              have hfun₂ : (projectHist σ ∘ fun z => secondMove σ m :: z) = projectHist σ := by
                funext z
                exact projectHist_second_cons σ m z
              have hdrop : Meas.map (projectHist σ)
                  (Meas.map (secondMove σ m :: ·)
                    (((splitWorld σ T).pathLaw
                      ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ))
                      (2 * k) (.old m.dst)).toFinsupp)) =
                  Meas.map (projectHist σ)
                    (((splitWorld σ T).pathLaw
                      ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ))
                      (2 * k) (.old m.dst)).toFinsupp) := by
                rw [Meas.map_map, hfun₂]
              rw [hdrop]
              have hRstab : ((splitWorld σ T).pathLaw
                  ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ))
                  (2 * k) (.old m.dst)).toFinsupp =
                  ((splitWorld σ T).pathLawFrom
                    ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ))
                    (.old m.dst)).toFinsupp :=
                parSG_pathLaw_toFinsupp_of_rank_le _ hRG hRπ (2 * k) (.old m.dst)
                  (by rw [split_rank_old]; omega)
              rw [hRstab, hi, hOstab]
            · have hw' : σ.W.wp m.e m.y = false := Bool.eq_false_of_not_eq_true hw
              simp only [liftFirst, hc, hw', Bool.false_eq_true, ↓reduceIte, cutSubMove]
              have hRstab : ((splitWorld σ T).pathLaw
                  ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ))
                  (2 * k + 1) (.old m.dst)).toFinsupp =
                  ((splitWorld σ T).pathLawFrom
                    ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ))
                    (.old m.dst)).toFinsupp :=
                parSG_pathLaw_toFinsupp_of_rank_le _ hRG hRπ (2 * k + 1) (.old m.dst)
                  (by rw [split_rank_old]; omega)
              rw [hRstab, hi, hOstab]
          · simp only [liftFirst, hc, ↓reduceIte, oldMove]
            have hRstab : ((splitWorld σ T).pathLaw
                ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ))
                (2 * k + 1) (.old m.dst)).toFinsupp =
                ((splitWorld σ T).pathLawFrom
                  ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ))
                  (.old m.dst)).toFinsupp :=
              parSG_pathLaw_toFinsupp_of_rank_le _ hRG hRπ (2 * k + 1) (.old m.dst)
                (by rw [split_rank_old]; omega)
            rw [hRstab, hi, hOstab]
  exact main (σ.W.rank x) x rfl

/-- A refined move sourced at a midpoint is the second half of that same original move.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `q`: the original move stored at a midpoint
* `m`: the original move represented in the refinement
* `hm`: the validity proof for the move used by the declaration
* `hsrc`: the equality identifying the source of the refined move
The result is the stated move validity or move-shape characterization.
-/
theorem isMove_mid_src (σ : TimedSit ℝ) (T : ℝ) {q : Move σ.S σ.X}
    {m : Move (splitSig σ.S σ.X) (SplitState σ.S σ.X)}
    (hm : (splitWorld σ T).IsMove m) (hsrc : m.src = .cutMid q) :
    CutMove σ T q ∧ m = secondMove σ q := by
  cases isMove_cases σ T hm with
  | old q' hq' hc => simp [oldMove] at hsrc
  | cutSub q' hq' hc hw => simp [cutSubMove] at hsrc
  | first q' hq' => simp [firstMove] at hsrc
  | second q' hq' =>
    have hq : q' = q := by injection hsrc
    subst q'
    exact ⟨hq', rfl⟩

/-- Start states and times, filtered to old states, commute with projection on every complete
refined history.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `x`: the original state at which the declaration is read
* `hist`: the history being refined or projected
The result is the proposition stated by the declaration.
-/
theorem startTimes_project (σ : TimedSit ℝ) (T : ℝ) (x : σ.X) :
    ∀ (hist : List (Move (splitSig σ.S σ.X) (SplitState σ.S σ.X))),
      (splitWorld σ T).IsHistory (.old x) hist →
      (splitWorld σ T).isTerminal (EventGameForm.endState (.old x) hist) = true →
      (((splitWorld σ T).startSeq (.old x) hist).map fun y => (y, splitTime σ T y)).filter
          (fun p => !splitNew σ T p.1) =
        (σ.W.startSeq x (projectHist σ hist)).map fun y => (.old y, σ.t y) := by
  intro hist
  have main : ∀ (n : ℕ) (hist : List (Move (splitSig σ.S σ.X) (SplitState σ.S σ.X))),
      hist.length ≤ n → ∀ x, (splitWorld σ T).IsHistory (.old x) hist →
      (splitWorld σ T).isTerminal (EventGameForm.endState (.old x) hist) = true →
      (((splitWorld σ T).startSeq (.old x) hist).map fun y => (y, splitTime σ T y)).filter
          (fun p => !splitNew σ T p.1) =
        (σ.W.startSeq x (projectHist σ hist)).map fun y => (.old y, σ.t y) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hist hlen x hh hend
      cases hist with
      | nil => simp [EventGameForm.startSeq, projectHist, splitNew, splitTime]
      | cons m rest =>
        rcases hh with ⟨hsrc, hmv, hh'⟩
        rw [EventGameForm.endState_cons] at hend
        have hlt : rest.length < n := by
          simp only [List.length_cons] at hlen
          omega
        cases isMove_cases σ T hmv with
        | old q hq hc =>
          have hx : q.src = x := by injection hsrc
          subst x
          change (splitWorld σ T).IsHistory (.old q.dst) rest at hh'
          change (splitWorld σ T).isTerminal (EventGameForm.endState (.old q.dst) rest) = true at hend
          have hi := ih rest.length hlt rest le_rfl q.dst hh' hend
          by_cases hw : σ.W.wp q.e q.y = true <;>
            simp [EventGameForm.startSeq, projectHist, projectMove, oldMove, splitWorld,
              SplitState.base, SplitState.baseDst, splitNew, splitTime, hw] at hi ⊢ <;> exact hi
        | cutSub q hq hc hw =>
          have hx : q.src = x := by injection hsrc
          subst x
          change (splitWorld σ T).IsHistory (.old q.dst) rest at hh'
          change (splitWorld σ T).isTerminal (EventGameForm.endState (.old q.dst) rest) = true at hend
          have hi := ih rest.length hlt rest le_rfl q.dst hh' hend
          simp [EventGameForm.startSeq, projectHist, projectMove, cutSubMove, splitWorld,
            SplitState.base, SplitState.baseDst, splitNew, splitTime, hw] at hi ⊢
          exact hi
        | first q hq =>
          have hx : q.src = x := by injection hsrc
          subst x
          cases rest with
          | nil =>
            change (splitWorld σ T).isTerminal (.cutMid q) = true at hend
            rw [split_isTerminal_mid σ T q hq] at hend
            contradiction
          | cons m' rest =>
            rcases hh' with ⟨hsrcn, hnv, hh''⟩
            obtain ⟨hq', rfl⟩ := isMove_mid_src σ T hnv hsrcn
            rw [EventGameForm.endState_cons] at hend
            change (splitWorld σ T).IsHistory (.old q.dst) rest at hh''
            change (splitWorld σ T).isTerminal (EventGameForm.endState (.old q.dst) rest) = true at hend
            have hlt' : rest.length < n := by
              simp only [List.length_cons] at hlt
              omega
            have hi := ih rest.length hlt' rest le_rfl q.dst hh'' hend
            simp [EventGameForm.startSeq, projectHist, projectMove, firstMove, secondMove,
              splitWorld, SplitState.base, SplitState.baseDst, splitNew, splitTime,
              hq.2.2] at hi ⊢
            exact hi
        | second q hq => simp [secondMove] at hsrc
  exact main hist.length hist le_rfl x

/-- Definitional projection of the refined world.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
The result is the proposition stated by the declaration.
-/
theorem splitSit_W (σ : TimedSit ℝ) (T : ℝ) : (splitSit σ T).W = splitWorld σ T := rfl

/-- Definitional projection of the refined state type.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
The result is the proposition stated by the declaration.
-/
theorem splitSit_X (σ : TimedSit ℝ) (T : ℝ) : (splitSit σ T).X = SplitState σ.S σ.X := rfl

/-- Definitional projection of the refined state times.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
The result is the proposition stated by the declaration.
-/
theorem splitSit_t (σ : TimedSit ℝ) (T : ℝ) : (splitSit σ T).t = splitTime σ T := rfl

/-- Definitional projection of the refined human record.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
The result is the proposition stated by the declaration.
-/
theorem splitSit_H (σ : TimedSit ℝ) (T : ℝ) : (splitSit σ T).H = splitRecord σ := rfl

/-- Definitional projection of the refined robot profile.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
The result is the proposition stated by the declaration.
-/
theorem splitSit_π (σ : TimedSit ℝ) (T : ℝ) : (splitSit σ T).π = splitProfile σ := rfl

/-- Definitional reduction of the old-state embedding.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `x`: the original state at which the declaration is read
The result is the proposition stated by the declaration.
-/
theorem oldEmbed_eq_old (σ : TimedSit ℝ) (T : ℝ) (x : σ.X) :
    oldEmbed σ T x = SplitState.old x := rfl

/-- The filtered start-times law of the refinement is the original start-times law carried
along the old-state embedding.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `hA`: the proof that the original situation is admissible
* `x`: the original state at which the declaration is read
The result is the proposition stated by the declaration.
-/
theorem split_startTimesLaw (σ : TimedSit ℝ) (T : ℝ) (hA : σ.Adm) (x : σ.X) :
    (((splitSit σ T).startTimesLaw (oldEmbed σ T x)).map fun l =>
        l.filter fun p => !splitNew σ T p.1).toFinsupp =
      ((σ.startTimesLaw x).map fun l => l.map fun p => (oldEmbed σ T p.1, p.2)).toFinsupp := by
  have hG := hA.1.1.gameWF
  have hRG := splitGameWF σ T hG hA.2
  have hRπ := splitPlain_isPolicy σ T hA.1.1 hA.1.2.1
  let oldStartO : List (Move σ.S σ.X) → List (SplitState σ.S σ.X × ℝ) :=
    fun hist => (σ.W.startSeq x hist).map fun y => (SplitState.old y, σ.t y)
  have hcompose : ∀ hist,
      (fun hist => (σ.W.startSeq x (projectHist σ hist)).map
        (fun y => (SplitState.old y, σ.t y))) hist = (oldStartO ∘ projectHist σ) hist := by
    intro hist
    rfl
  unfold TimedSit.startTimesLaw SemiMarkovSit.plainLaw
  simp only [splitSit_X, splitSit_W, splitSit_H, splitSit_π, splitSit_t, oldEmbed_eq_old]
  calc
    _ = (((splitWorld σ T).pathLawFrom
          ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ)) (.old x)).map
        (oldStartO ∘ projectHist σ)).toFinsupp := by
      rw [finDist_map_map]
      apply levelCEnd_toFinsupp_map_congr
      intro hist hc
      change (((splitWorld σ T).startSeq (.old x) hist).map fun y =>
        (y, splitTime σ T y)).filter (fun p => !splitNew σ T p.1) =
        (oldStartO ∘ projectHist σ) hist
      change _ = oldStartO (projectHist σ hist)
      dsimp only [oldStartO]
      obtain ⟨hh, hend, -⟩ :=
        ((splitWorld σ T).charges_pathLawFrom_iff hRG hRπ (.old x) hist).1 hc
      change (((splitWorld σ T).startSeq (.old x) hist).map fun y =>
        (y, splitTime σ T y)).filter (fun p => !splitNew σ T p.1) =
        (σ.W.startSeq x (projectHist σ hist)).map fun y => (SplitState.old y, σ.t y)
      exact startTimes_project σ T x hist hh hend
    _ = ((((splitWorld σ T).pathLawFrom
          ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ)) (.old x)).map
          (projectHist σ)).map oldStartO).toFinsupp :=
      congrArg FinDist.toFinsupp (finDist_map_map _ _ _).symm
    _ = Meas.map oldStartO
        (((splitWorld σ T).pathLawFrom
          ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ)) (.old x)).map
          (projectHist σ)).toFinsupp := by
      rw [FinDist.toFinsupp_map]
    _ = Meas.map oldStartO
        (σ.W.pathLawFrom (σ.H.plain σ.W.toEventGameForm σ.π) x).toFinsupp := by
      rw [split_pathLawFrom_project σ T hA x]
    _ = _ := by
      rw [FinDist.toFinsupp_map, FinDist.toFinsupp_map, Meas.map_map]
      congr 1
      funext hist
      change (σ.W.startSeq x hist).map (fun y => (SplitState.old y, σ.t y)) =
        ((σ.W.startSeq x hist).map (fun y => (y, σ.t y))).map
          (fun p => (oldEmbed σ T p.1, p.2))
      rw [List.map_map]
      apply List.map_congr_left
      intro y hy
      rfl

/-- The refinement is a split of the original waits, in the sense of `SplitOf`.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `hA`: the proof that the original situation is admissible
The result is the proposition stated by the declaration.
-/
theorem split_splitOf (σ : TimedSit ℝ) (T : ℝ) (hA : σ.Adm) :
    σ.SplitOf (splitSit σ T) (oldEmbed σ T) (splitNew σ T) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    rfl
  · intro x
    rfl
  · intro x hx
    exact hx
  · intro x hx
    exact split_startTimesLaw σ T hA x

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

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
condition concerns only the unchanged joint policy and robot profile. Consequently the proof
establishes the current existential formulation, not a stronger intended coupling of split and
original human goals. Strengthening `SplitOf` with such a coupling would require a new proof.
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

/-- The decision procedure underlying decidable equality of refined states.

* `S`: the original game signature
* `X`: the type of original states
* `[DecidableEq X]`: decidable equality of original states
* `x`, `y`: the refined states being compared

The result decides whether `x` and `y` are equal by comparing their constructors and fields. -/
def instDecidableEqSplitState.decEq {S : GameSig} {X : Type} [DecidableEq X]
    (x y : SplitState S X) : Decidable (x = y) :=
  match x, y with
  | .old x, .old y =>
      if h : x = y then isTrue (by rw [h])
      else isFalse fun he => h (SplitState.old.inj he)
  | .old _, .cutPre _ _ _ => isFalse fun h => by cases h
  | .old _, .cutMid _ => isFalse fun h => by cases h
  | .cutPre _ _ _, .old _ => isFalse fun h => by cases h
  | .cutPre src e y, .cutPre src' e' y' =>
      if hsrc : src = src' then
        if he : e = e' then
          if hy : y = y' then isTrue (by cases hsrc; cases he; cases hy; rfl)
          else isFalse fun h => hy (SplitState.cutPre.inj h).2.2
        else isFalse fun h => he (SplitState.cutPre.inj h).2.1
      else isFalse fun h => hsrc (SplitState.cutPre.inj h).1
  | .cutPre _ _ _, .cutMid _ => isFalse fun h => by cases h
  | .cutMid _, .old _ => isFalse fun h => by cases h
  | .cutMid _, .cutPre _ _ _ => isFalse fun h => by cases h
  | .cutMid m, .cutMid m' =>
      if h : m = m' then isTrue (by rw [h])
      else isFalse fun he => h (SplitState.cutMid.inj he)

/-- Decidable equality of refined states, using decidable equality of original states.

* `S`: the original game signature
* `X`: the type of original states
* `[DecidableEq X]`: decidable equality of original states

The result is the decision procedure `instDecidableEqSplitState.decEq`. -/
instance instDecidableEqSplitState {S : GameSig} {X : Type} [DecidableEq X] :
    DecidableEq (SplitState S X) :=
  instDecidableEqSplitState.decEq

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

end SMSplitExposure

end SafeAgents

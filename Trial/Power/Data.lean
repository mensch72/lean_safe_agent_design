import SafeAgents.Examples.Toy
import SafeAgents.Power.Axioms.Capability

/-!
# Trial: Helpers on distributions and policies, and the record of the toy model

Until step 8 of the batch (`notes/model-design.md`, Section 10.4) this file held `PowerData`, the
data that the power metrics read beside an event game form (plan task 2.1 (a)).  The record of
the other players (`HumanModel`, `SafeAgents/Models/Humans.lean`) with its goal sets
(`SafeAgents/Models/GoalSets.lean`) and the world model (`SafeAgents/Models/World.lean`) replace it
(Sections 5.7 and 6.5 of the specification): `PowerData`, its laws, the flat case,
`AvgReadsInfo` and `GoalPolicy.aimVia` are gone.  What does not concern the record stays here,
unchanged in content, and the data of the toy model are restated for the record.

## What is here

* `Meas.apply_le_one`: a point of a probability measure has weight at most 1.
* `FinDist.uniformOn`: the uniform weighted list on a list, a probability on a non-empty list
  (`FinDist.uniformOn_isProb`).  Nothing uses it since the goal-averaging measure went
  (ruling 3); it is kept.
* `Profile.IsPolicyFor`: one mover's part of a profile is a policy, with
  `Profile.IsPolicy.isPolicyFor` and `Profile.IsPolicy.update`.
* `InfoPolicy.ofProfile`: a profile as a joint policy, in which every mover's law reads its own
  information state; it is a policy on every group if the profile is a policy
  (`InfoPolicy.ofProfile_isPolicyOn`) and uncorrelated (`InfoPolicy.ofProfile_uncorrelated`).  The
  specification does not print it; the record of the toy model needs it.
* `EventGameForm.LandingBound`: Assumption A of the trajectory-power note for a weight on the
  states; it holds for the weight 1 (`EventGameForm.landingBound_one`).
* The record for the toy model of task 1.8 (`Toy.humanModel`; its one human has the weight 1,
  ruling 58), with its laws (`Toy.humanModel_wf`), the flat case (`Toy.humanModel_unweighted`)
  and Assumption A (`Toy.game_landingBound`).

Everything is proved; the file has no `sorry`.

## Awkward spots

* **Assumption A at sub-moves.**  A waypoint move may be a sub-move with a deterministic landing
  (in the toy model the human's move is one), and `LandingBound` then forces weight at least 1 on
  the state it lands in.  The note's form of the assumption, a bound on the law of the next
  waypoint under a policy, does not; it needs the kernel of the waypoint chain.  See question
  E12.
* **The believed behaviour of the toy model when no goal is conditioned on** (`joint`) is a
  choice of this file: the human plays as in `Toy.prof`.  The data of part (a) had a
  goal-averaging measure in its place, which ruling 3 removed.
-/

namespace SafeAgents

/-! ### Two additions to the distributions -/

namespace Meas

variable {K α : Type}

/-- a point of a probability measure has weight at most 1.
In a formula: `d(a) ≤ 1` for a probability measure `d` (weights `≥ 0`, total mass 1).

* `K`: the scalars
* `α`: the outcomes
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring
* `d`: the finite measure on `α`
* `hd`: `d` is a probability (`IsProb`)
* `a`: the outcome

The result is `d a ≤ 1`. -/
theorem apply_le_one [Semiring K] [PartialOrder K] [IsOrderedRing K] {d : Meas K α}
    (hd : IsProb d) (a : α) : d a ≤ 1 := by
  have hnn : ∀ b, 0 ≤ d b := (nonNeg_iff d).1 hd.1
  rw [← hd.2, mass, Finsupp.sum]
  by_cases ha : a ∈ d.support
  · exact Finset.single_le_sum (fun b _ => hnn b) ha
  · rw [Finsupp.notMem_support_iff.1 ha]
    exact Finset.sum_nonneg fun b _ => hnn b

end Meas

namespace FinDist

variable {K α : Type}

/-- **The uniform weighted list** on a list: every entry gets the weight `1 / n`, where `n` is
the length of the list.  On a list without repetitions it denotes the uniform distribution.

* `K`: the scalars
* `α`: the entries
* `[DivisionRing K]`: the scalars have inverses, for `1 / n`
* `l`: the list of entries (with repetitions, an entry gets `1 / n` per occurrence)

The result is a weighted list on `α`, `FinDist K α`. -/
def uniformOn [DivisionRing K] (l : List α) : FinDist K α := ofFn l fun _ => (l.length : K)⁻¹

/-- the uniform weighted list on a non-empty list is a probability.

* `K`: the scalars
* `α`: the entries
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `l`: the list
* `hl`: `l` is not empty

The result is `(uniformOn l).IsProb`: weights `≥ 0` and total mass 1. -/
theorem uniformOn_isProb [Field K] [LinearOrder K] [IsStrictOrderedRing K] {l : List α}
    (hl : l ≠ []) : (uniformOn l : FinDist K α).IsProb := by
  have hn : (0 : K) < (l.length : K) := by exact_mod_cast List.length_pos_iff.2 hl
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hp
    exact inv_nonneg.2 hn.le
  · simp [uniformOn, ofFn, mass, List.map_map, Function.comp_def, hn.ne']

end FinDist

/-! ### One mover's part of a profile as a policy -/

namespace Profile

variable {S : GameSig} {K : Type} [Semiring K] [PartialOrder K]

/-- **A policy for the mover `i`**: at the labels of the event types that `i` owns, only actions of
the menu are charged, and where the menu is not empty the policy is a probability.  Nothing is
asked of the other movers' parts.

* `S`: the signature of the game (movers, event types, information states, actions)
* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order in which being a probability is
  stated
* `π`: the profile
* `i`: the mover whose part is asked

The result is that proposition, for every event type `e` owned by `i` and every information state
`b`. -/
def IsPolicyFor (π : Profile S K) (i : S.M) : Prop :=
  ∀ e, S.owner e = i → ∀ b,
    (∀ a, (π e b).Charges a → a ∈ S.menu e b) ∧ (S.menu e b ≠ [] → (π e b).IsProb)

/-- a profile that is a policy is a policy for every mover.

* `S`: the signature of the game
* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of a probability
* `π`: the profile
* `h`: `π` is a policy (`Profile.IsPolicy`)
* `i`: the mover

The result is `π.IsPolicyFor i`. -/
theorem IsPolicy.isPolicyFor {π : Profile S K} (h : π.IsPolicy) (i : S.M) : π.IsPolicyFor i :=
  fun e _ b => ⟨h.onMenu e b, h.prob e b⟩

/-- replacing one mover's part of a profile that is a policy by a part that is a policy for that
mover gives a profile that is a policy.

* `S`: the signature of the game
* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of a probability
* `π`: the profile that is a policy
* `σ`: the profile whose part of `i` replaces that of `π`
* `i`: the mover whose part is replaced
* `hπ`: `π` is a policy
* `hσ`: `σ` is a policy for `i` (`IsPolicyFor`)

The result is `(π.update i σ).IsPolicy`. -/
theorem IsPolicy.update {π σ : Profile S K} {i : S.M} (hπ : π.IsPolicy) (hσ : σ.IsPolicyFor i) :
    (π.update i σ).IsPolicy := by
  have key : ∀ e, S.owner e = i → π.update i σ e = σ e := fun e he => by
    simp [Profile.update, he]
  refine ⟨fun e b a ha => ?_, fun e b hne => ?_⟩
  · by_cases he : S.owner e = i
    · rw [key e he] at ha
      exact (hσ e he b).1 a ha
    · rw [Profile.update_other π σ i e he] at ha
      exact hπ.onMenu e b a ha
  · by_cases he : S.owner e = i
    · rw [key e he]
      exact (hσ e he b).2 hne
    · rw [Profile.update_other π σ i e he]
      exact hπ.prob e b hne

end Profile

/-! ### A profile as a joint policy -/

namespace InfoPolicy

variable {S : GameSig} {X K : Type}

/-- **a profile as a joint policy**: every mover's law reads its own information state; at a
tuple without the owner's information state the law is empty.
In a formula: `τ(e, t) = π(e, b)` when the tuple `t` of information states has `b` at the owner of
`e`, and the empty weighted list when it has none.

* `S`: the signature of the game
* `K`: the scalars
* `π`: the profile

The result is a joint policy, `InfoPolicy S K`. -/
def ofProfile (π : Profile S K) : InfoPolicy S K := fun e t =>
  match t (S.owner e) with
  | some b => π e b
  | none => FinDist.zero

/-- at an event type of the group, its lift is the lift of the profile.

* `S`: the signature of the game
* `X`: the states
* `K`: the scalars
* `G`: the event game form
* `grp`: the group of movers whose part is lifted
* `π`: the profile
* `e`: the event type
* `he`: the owner of `e` is in the group
* `y`: the pre-event state

The result: the lifted state policy at `e` and `y` (`G.liftInfo grp (ofProfile π)`) is `π` at `e`
and the owner's information state `G.infoAt e y`. -/
theorem liftInfo_ofProfile (G : EventGameForm S X K) {grp : S.M → Bool} (π : Profile S K)
    {e : S.E} (he : grp (S.owner e) = true) (y : X) :
    G.liftInfo grp (ofProfile π) e y = π e (G.infoAt e y) := by
  simp [EventGameForm.liftInfo, EventGameForm.infoTuple, ofProfile, he, EventGameForm.infoAt]

/-- a profile that is a policy, as a joint policy, is a policy on every group.

* `S`: the signature of the game
* `X`: the states
* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of a probability
* `G`: the event game form
* `grp`: the group of movers
* `π`: the profile
* `hπ`: `π` is a policy

The result is `(ofProfile π).IsPolicyOn G grp`. -/
theorem ofProfile_isPolicyOn [Semiring K] [PartialOrder K] (G : EventGameForm S X K)
    (grp : S.M → Bool) {π : Profile S K} (hπ : π.IsPolicy) : (ofProfile π).IsPolicyOn G grp := by
  refine ⟨fun e he y a ha => ?_, fun x p _ hg hne => ?_⟩
  · rw [liftInfo_ofProfile G π he] at ha
    exact hπ.onMenu e _ a ha
  · rw [liftInfo_ofProfile G π hg]
    exact hπ.prob p.1 _ hne

/-- a profile, as a joint policy, is uncorrelated on every group.

* `S`: the signature of the game
* `K`: the scalars
* `[Semiring K]`: the scalars form a semiring (for the denotations)
* `π`: the profile
* `grp`: the group of movers

The result is `(ofProfile π).Uncorrelated grp`, with `π` itself as the witness. -/
theorem ofProfile_uncorrelated [Semiring K] (π : Profile S K) (grp : S.M → Bool) :
    (ofProfile π).Uncorrelated grp :=
  ⟨π, fun e _ t b hb => by simp [ofProfile, hb]⟩

end InfoPolicy

/-! ### Assumption A -/

namespace EventGameForm

variable {S : GameSig} {X K : Type} (G : EventGameForm S X K)

/-- **Assumption A of the trajectory-power note** for the weight `w` on the states: at every
charged draw of a waypoint move and for every action of its menu, the landing kernel gives no
state more than its weight.  Since the weight of a set is the sum of the weights of its states,
the probability of landing in a target set is then at most the weight of the set.  A law of the
game form alone (plan L7), which a result that rests on it takes as a hypothesis.
In a formula: `L(x' | e, y, a) ≤ w(x')` for every charged draw `(e, y)` of a waypoint move, every
action `a` of its menu and every state `x'`.

* `S`: the signature of the game
* `X`: the states
* `K`: the scalars
* `G`: the event game form
* `[Semiring K]`, `[LE K]`: the arithmetic of the weights and their order
* `w`: the weight on the states

The result is that proposition. -/
def LandingBound [Semiring K] [LE K] (w : X → K) : Prop :=
  ∀ x p, (G.pre x).Charges p → G.wp p.1 p.2 = true →
    ∀ a ∈ G.menuAt p.1 p.2, ∀ x', (G.land p.1 p.2 a).toFinsupp x' ≤ w x'

/-- in the flat case Assumption A says nothing: it holds for the weight 1 on every state.

* `S`: the signature of the game
* `X`: the states
* `K`: the scalars
* `G`: the event game form
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring
* `hG`: the laws of the form (`G.WF`), under which every landing law is a probability

The result is `G.LandingBound (fun _ => 1)`. -/
theorem landingBound_one [Semiring K] [PartialOrder K] [IsOrderedRing K] (hG : G.WF) :
    G.LandingBound fun _ => 1 := fun x p hp _ a ha x' =>
  Meas.apply_le_one (hG.land_prob x p hp a ha).toFinsupp x'

end EventGameForm

/-! ### The toy model of task 1.8 -/

namespace Toy

/-- the goal labels of the toy model: to end in `win`, to end in `lose`.  It has no parameters;
the result is a type with two labels. -/
inductive Goal
  /-- the goal to end in the state `win` -/
  | win
  /-- the goal to end in the state `lose` -/
  | lose
  deriving DecidableEq, Repr

/-- **the record for the toy model**: the robot `Mv.r` is the modeller's own mover; the human
`Mv.h` counts at every state; two listed reach goals with the volume 1.  With the aim `win` the
believed players play as in `prof`, with the aim `lose` the human plays always `L`; when no goal
is conditioned on they play as in `prof`.

It has no parameters.  The result is a record over the toy model's signature `sig` and states
`St`, with goal sets over the labels `Goal` and the scalars ℚ. -/
def humanModel : HumanModel sig (GoalSet Goal Goal St ℚ) Goal St ℚ where
  own := fun i => decide (i = Mv.r)
  relevant := fun _ => [Mv.h]
  goals := fun _ => GoalSet.listed [Goal.win, Goal.lose]
    (fun g x =>
      match g with
      | .win => decide (x = St.win)
      | .lose => decide (x = St.lose))
    fun _ => 1
  cond := fun _ g =>
    match g with
    | .win => InfoPolicy.ofProfile prof
    | .lose => InfoPolicy.ofProfile (prof.update Mv.h humanL)
  joint := InfoPolicy.ofProfile prof
  weight := fun _ => 1

/-- **the laws of the record of the toy model** (`HumanModel.WF`) at the game form `game`, the
goal sets read as goal families.  It has no parameters; the result is that proposition. -/
theorem humanModel_wf : humanModel.WF game GoalSet.toGoalFamily where
  own_player := by
    intro i hi
    obtain rfl : i = Mv.r := by simpa [humanModel] using hi
    rfl
  relevant_nodup := fun _ => by simp [humanModel]
  relevant_believed := by
    intro _ j hj
    obtain rfl : j = Mv.h := by simpa [humanModel] using hj
    rfl
  joint_isPolicy := InfoPolicy.ofProfile_isPolicyOn game _ prof_isPolicy
  cond_isPolicy := by
    intro _ _ _ g _ a ha
    have ha' : a = g := by simpa [humanModel, GoalSet.listed] using ha
    subst ha'
    cases a
    · exact InfoPolicy.ofProfile_isPolicyOn game _ prof_isPolicy
    · exact InfoPolicy.ofProfile_isPolicyOn game _ humanL_isPolicy

/-- the flat case: every goal of the record has the volume 1.

It has no parameters; the result is `humanModel.Unweighted`. -/
theorem humanModel_unweighted : humanModel.Unweighted := fun _ _ _ _ _ => rfl

/-- Assumption A holds in the toy model for the weight 1 on every state (the flat case).

It has no parameters; the result is `game.LandingBound (fun _ => 1)`. -/
theorem game_landingBound : game.LandingBound fun _ => 1 :=
  game.landingBound_one game_wf

end Toy

end SafeAgents

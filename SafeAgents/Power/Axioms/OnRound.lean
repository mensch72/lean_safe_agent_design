import SafeAgents.Power.Axioms.SemiMarkovReadings
import SafeAgents.Models.RoundImage

/-!
# The restriction of the general objects to the Round domain

A general object (`GACObject`, `IPObject`, `PPObject`, `TPObject`, `LPObject`) is read on a model
of the Round domain through its world model `RoundModel.toWorld`, its record
`RoundModel.toHumanModel` and the profile of the robot's policy (`RoundModel.roundProfile`; each
human takes the first action of the menu, a choice that the record does not read, since the
humans follow the record [by hand]). The restriction maps `GACObject.onRound` to
`LPObject.onRound` give the Round objects; a trajectory of the Round domain (a start state and
the later states) is read along a history whose start states are those of the trajectory
(`RoundModel.imageHist`, chosen classically).

The agreement lemmas say that the values of the restrictions are those of the general objects in
the image of the model as a situation of the SemiMarkov domain (`RoundModel.imageSit`, through
`SemiMarkovModel.ofRound` and `SemiMarkovModel.sit`): a SemiMarkov form, restricted to Round
images, can so be compared with the Round form (`notes/phase-a-g-semimarkov.md`, Section 3.1,
step Y1). That the images of admissible Round models are admissible situations is proved in
`RoundModel.imageSit_adm`.
-/

namespace SafeAgents

/-! ### The humans' part of the profile -/

namespace RoundForm

variable {n : ℕ} {St Ar Ah K : Type}

/-- **the first action of the menu**, as a policy of a human: the sure law on the first action
of the menu of `h` at `s`, the zero law where the menu is empty.

* `n`, `St`, `Ar`, `Ah`, `K`: the number of humans, the states, the robot's and the humans'
  actions, and the scalars (implicit)
* `[Zero K]`, `[One K]`: the weights 0 and 1 of the laws
* `F`: the form
* `h`: the human
* `s`: the state

The result is a finite law on the actions of `h`. -/
def firstHumanPolicy [Zero K] [One K] (F : RoundForm n St Ar Ah K) (h : Fin n) (s : St) :
    FinDist K Ah :=
  match F.humanMenu h s with
  | [] => FinDist.zero
  | a :: _ => FinDist.pure a

/-- the first action of the menu is a policy on the menu.

* `n`, `St`, `Ar`, `Ah`, `K`: the number of humans, the states, the robot's and the humans'
  actions, and the scalars (implicit)
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring
* `F`: the form
* `h`: the human

The result is `IsPolicy (F.humanMenu h) (F.firstHumanPolicy h)`. -/
theorem firstHumanPolicy_isPolicy [Semiring K] [PartialOrder K] [IsOrderedRing K]
    (F : RoundForm n St Ar Ah K) (h : Fin n) :
    IsPolicy (F.humanMenu h) (F.firstHumanPolicy h) := by
  intro s
  unfold firstHumanPolicy
  split
  next hm =>
    refine ⟨fun a ha => ?_, fun hne => (hne hm).elim⟩
    obtain ⟨w, hw, -⟩ := ha
    simp [FinDist.zero] at hw
  next a l hm =>
    refine ⟨fun b hb => ?_, fun _ => FinDist.isProb_pure a⟩
    rw [FinDist.Charges.of_pure hb, hm]
    exact List.mem_cons.2 (Or.inl rfl)

end RoundForm

/-! ### The image of a Round model -/

namespace RoundModel

variable {n : ℕ} {St Ar Ah Γ K : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **the profile of a Round model under the robot's policy**: the robot plays `πr`, each human
the first action of the menu (`RoundForm.firstHumanPolicy`), chance the action `go`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Semiring K]`: the arithmetic of the weights
* `M`: the model
* `πr`: the robot's policy

The result is a profile on the interpreted signature. -/
def roundProfile [Semiring K] (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar) :
    Profile M.toRoundForm.sig K :=
  M.toRoundForm.toProfile πr M.toRoundForm.firstHumanPolicy

/-- the profile of a Round model under a policy of the robot is a policy.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring
* `M`: the model
* `πr`: the robot's policy (implicit)
* `hr`: the hypothesis that `πr` is a policy on the robot's menu

The result is `(M.roundProfile πr).IsPolicy`. -/
theorem roundProfile_isPolicy [Semiring K] [PartialOrder K] [IsOrderedRing K]
    (M : RoundModel n St Ar Ah Γ K) {πr : St → FinDist K Ar}
    (hr : IsPolicy M.toRoundForm.robotMenu πr) : (M.roundProfile πr).IsPolicy :=
  M.toRoundForm.toProfile_isPolicy hr M.toRoundForm.firstHumanPolicy_isPolicy

/-- **the image of a Round model as a situation of the SemiMarkov domain**: the situation of
`SemiMarkovModel.ofRound M` (every wait of length 1) under `πr` and the first actions of the
humans' menus.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `[Field K]`, `[DecidableEq K]`: the arithmetic of the conditional laws
* `M`: the model
* `πr`: the robot's policy

The result is a situation of the SemiMarkov domain. -/
def imageSit [Field K] [DecidableEq K] (M : RoundModel n St Ar Ah Γ K)
    (πr : St → FinDist K Ar) : SemiMarkovSit K :=
  (SemiMarkovModel.ofRound M).sit πr M.toRoundForm.firstHumanPolicy

/-- **the image of an admissible Round model is an admissible situation**: if the model is
well formed and `πr` is a policy on the robot's menu, `M.imageSit πr` satisfies `Adm`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the weights
* `M`: the model
* `hM`: the model is well formed
* `πr`: the robot's policy
* `hr`: `πr` is a policy on the robot's menu

The result is `(M.imageSit πr).Adm`. -/
theorem imageSit_adm [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (M : RoundModel n St Ar Ah Γ K) (hM : M.WF)
    {πr : St → FinDist K Ar} (hr : IsPolicy M.toRoundForm.robotMenu πr) :
    (M.imageSit πr).Adm := by
  classical
  have hR := M.toGame_isRound hM
  have hW : (M.imageSit πr).W = M.toWorld := rfl
  have hH : (M.imageSit πr).H = M.toHumanModel := rfl
  have hr' : (M.imageSit πr).r = RoundMover.robot := rfl
  have hh : (M.imageSit πr).humans = (List.finRange n).map RoundMover.human := rfl
  have hs : (M.imageSit πr).start = (fun x => x.stage == 0) := rfl
  have hp : (M.imageSit πr).π = M.roundProfile πr := rfl
  unfold SemiMarkovSit.Adm SemiMarkovSit.AdmAt
  refine ⟨?_, ?_, ?_⟩
  · rw [hW, hH, hr', hh, hs]
    exact hR.toSemiMarkov
  · rw [hp]
    exact M.roundProfile_isPolicy hr
  · rw [hW, hH, hh, hs]
    exact hR.coverage'.weak hR.dataWF.2 (M.roundProfile πr)

open Classical in
/-- **a history for a trajectory of the Round domain**: some history from `round s` whose start
states are `round s` and the rounds of `rest`, chosen classically; the empty history if there is
none.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `[Semiring K]`: the arithmetic of the weights
* `M`: the model
* `s`: the start state of the trajectory
* `rest`: the later states of the trajectory

The result is a list of moves of the interpreted form (classical, not computable). -/
noncomputable def imageHist [Semiring K] (M : RoundModel n St Ar Ah Γ K) (s : St)
    (rest : List St) : List (Move M.toRoundForm.sig (RoundState St Ar Ah)) :=
  if h : ∃ hist, M.toWorld.IsHistory (RoundState.round s) hist ∧
      M.toWorld.startSeq (RoundState.round s) hist = (s :: rest).map RoundState.round then
    h.choose
  else []

/-- the history that `imageHist` chooses, when there is one, is a history with the asked start
states.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `[Semiring K]`: the arithmetic of the weights
* `M`: the model
* `s`: the start state of the trajectory
* `rest`: the later states of the trajectory
* `hex`: the hypothesis that some history from `round s` has these start states

The result is that `M.imageHist s rest` is a history from `round s` with the start states
`round s` and the rounds of `rest`. -/
theorem imageHist_spec [Semiring K] (M : RoundModel n St Ar Ah Γ K) (s : St) (rest : List St)
    (hex : ∃ hist, M.toWorld.IsHistory (RoundState.round s) hist ∧
      M.toWorld.startSeq (RoundState.round s) hist = (s :: rest).map RoundState.round) :
    M.toWorld.IsHistory (RoundState.round s) (M.imageHist s rest) ∧
      M.toWorld.startSeq (RoundState.round s) (M.imageHist s rest)
        = (s :: rest).map RoundState.round := by
  unfold imageHist
  split
  next h => exact h.choose_spec
  next h => exact absurd hex h

end RoundModel

/-! ### The restriction maps -/

variable {K : Type} [Field K] [DecidableEq K]

/-- **the restriction of a capability object to the Round domain**: in a model `M` under the
robot's policy `πr`, the capability of `h` for `g` at `s` is that of the object at `round s` in
the world model, the record and the profile of `M` (decidable equality of the states and
actions chosen classically).

* `K`: the scalars (implicit)
* `[Field K]`, `[DecidableEq K]`: the arithmetic of the conditional laws of the record
* `C`: the capability object (level C)

The result is a capability object on the Round domain (classical, not computable). -/
noncomputable def GACObject.onRound (C : GACObject K) : RoundGACObject K where
  val := fun {_n St Ar Ah _Γ} M πr h g s =>
    haveI := Classical.decEq St; haveI := Classical.decEq Ar; haveI := Classical.decEq Ah
    C.val M.toWorld M.toHumanModel (M.roundProfile πr) (RoundMover.human h) g
      (RoundState.round s)

/-- **the restriction of an individual power object to the Round domain**: as
`GACObject.onRound`, the power of `h` at `round s`.

* `K`: the scalars (implicit)
* `[Field K]`, `[DecidableEq K]`: the arithmetic of the conditional laws of the record
* `I`: the individual power object (level I)

The result is an individual power object on the Round domain (classical, not computable). -/
noncomputable def IPObject.onRound (I : IPObject K) : RoundIPObject K where
  val := fun {_n St Ar Ah _Γ} M πr h s =>
    haveI := Classical.decEq St; haveI := Classical.decEq Ar; haveI := Classical.decEq Ah
    I.val M.toWorld M.toHumanModel (M.roundProfile πr) (RoundMover.human h) (RoundState.round s)

/-- **the restriction of an aggregate object to the Round domain**: as `GACObject.onRound`, the
aggregate at `round s` with the humans `who` counted at every state.

* `K`: the scalars (implicit)
* `[Field K]`, `[DecidableEq K]`: the arithmetic of the conditional laws of the record
* `P`: the aggregate object (level P)

The result is an aggregate object on the Round domain (classical, not computable). -/
noncomputable def PPObject.onRound (P : PPObject K) : RoundPPObject K where
  val := fun {_n St Ar Ah _Γ} M πr who s =>
    haveI := Classical.decEq St; haveI := Classical.decEq Ar; haveI := Classical.decEq Ah
    P.val M.toWorld M.toHumanModel (M.roundProfile πr) (fun _ => who.map RoundMover.human)
      (RoundState.round s)

/-- **the restriction of a trajectory-specific object to the Round domain**: as
`PPObject.onRound`, the value along the history that `RoundModel.imageHist` chooses for the
trajectory `(s, rest)`.

* `K`: the scalars (implicit)
* `[Field K]`, `[DecidableEq K]`: the arithmetic of the conditional laws of the record
* `T`: the trajectory-specific object (level T)

The result is a trajectory-specific object on the Round domain (classical, not computable). -/
noncomputable def TPObject.onRound (T : TPObject K) : RoundTPObject K where
  val := fun {_n St Ar Ah _Γ} M πr who s rest =>
    haveI := Classical.decEq St; haveI := Classical.decEq Ar; haveI := Classical.decEq Ah
    T.val M.toWorld M.toHumanModel (M.roundProfile πr) (fun _ => who.map RoundMover.human)
      (RoundState.round s) (M.imageHist s rest)

/-- **the restriction of a long-term object to the Round domain**: as `PPObject.onRound`, with
the paths generated by the same profile.

* `K`: the scalars (implicit)
* `[Field K]`, `[DecidableEq K]`: the arithmetic of the conditional laws of the record
* `L`: the long-term object (level L)

The result is a long-term object on the Round domain (classical, not computable). -/
noncomputable def LPObject.onRound (L : LPObject K) : RoundLPObject K where
  val := fun {_n St Ar Ah _Γ} M πr who s =>
    haveI := Classical.decEq St; haveI := Classical.decEq Ar; haveI := Classical.decEq Ah
    L.val M.toWorld M.toHumanModel (M.roundProfile πr) (M.roundProfile πr)
      (fun _ => who.map RoundMover.human) (RoundState.round s)

/-! ### Agreement with the image situation -/

namespace RoundModel

variable {n : ℕ} {St Ar Ah Γ : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **agreement at level C**: the capability of the restriction is that of the object in the
image situation, at the round of the state.

* `K`: the scalars (implicit)
* `[Field K]`, `[DecidableEq K]`: the arithmetic of the conditional laws of the record
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans'
  actions and the goal labels (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `C`: the capability object
* `M`: the model
* `πr`: the robot's policy
* `h`: the human
* `g`: the goal label
* `s`: the state

The result is `(M.imageSit πr).capv C (human h) g (round s) = C.onRound.val M πr h g s`. -/
theorem imageSit_capv (C : GACObject K) (M : RoundModel n St Ar Ah Γ K)
    (πr : St → FinDist K Ar) (h : Fin n) (g : Γ) (s : St) :
    (M.imageSit πr).capv C (RoundMover.human h) g (RoundState.round s)
      = C.onRound.val M πr h g s := by
  obtain rfl : ‹DecidableEq St› = Classical.decEq St := Subsingleton.elim _ _
  obtain rfl : ‹DecidableEq Ar› = Classical.decEq Ar := Subsingleton.elim _ _
  obtain rfl : ‹DecidableEq Ah› = Classical.decEq Ah := Subsingleton.elim _ _
  rfl

/-- **agreement at level I**: the power of the restriction is that of the object in the image
situation.

* `K`: the scalars (implicit)
* `[Field K]`, `[DecidableEq K]`: the arithmetic of the conditional laws of the record
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans'
  actions and the goal labels (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `I`: the individual power object
* `M`: the model
* `πr`: the robot's policy
* `h`: the human
* `s`: the state

The result is `(M.imageSit πr).ipv I (human h) (round s) = I.onRound.val M πr h s`. -/
theorem imageSit_ipv (I : IPObject K) (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (h : Fin n) (s : St) :
    (M.imageSit πr).ipv I (RoundMover.human h) (RoundState.round s) = I.onRound.val M πr h s := by
  obtain rfl : ‹DecidableEq St› = Classical.decEq St := Subsingleton.elim _ _
  obtain rfl : ‹DecidableEq Ar› = Classical.decEq Ar := Subsingleton.elim _ _
  obtain rfl : ‹DecidableEq Ah› = Classical.decEq Ah := Subsingleton.elim _ _
  rfl

/-- **agreement at level P**: the aggregate of the restriction, all humans counted, is that of
the object in the image situation.

* `K`: the scalars (implicit)
* `[Field K]`, `[DecidableEq K]`: the arithmetic of the conditional laws of the record
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans'
  actions and the goal labels (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `P`: the aggregate object
* `M`: the model
* `πr`: the robot's policy
* `s`: the state

The result is `(M.imageSit πr).ppv P (round s) = P.onRound.val M πr (List.finRange n) s`. -/
theorem imageSit_ppv (P : PPObject K) (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (s : St) :
    (M.imageSit πr).ppv P (RoundState.round s) = P.onRound.val M πr (List.finRange n) s := by
  obtain rfl : ‹DecidableEq St› = Classical.decEq St := Subsingleton.elim _ _
  obtain rfl : ‹DecidableEq Ar› = Classical.decEq Ar := Subsingleton.elim _ _
  obtain rfl : ‹DecidableEq Ah› = Classical.decEq Ah := Subsingleton.elim _ _
  rfl

/-- **agreement at level L**: the long-term power of the restriction, all humans counted, is
that of the object in the image situation.

* `K`: the scalars (implicit)
* `[Field K]`, `[DecidableEq K]`: the arithmetic of the conditional laws of the record
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans'
  actions and the goal labels (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `L`: the long-term object
* `M`: the model
* `πr`: the robot's policy
* `s`: the state

The result is `(M.imageSit πr).lpv L (round s) = L.onRound.val M πr (List.finRange n) s`. -/
theorem imageSit_lpv (L : LPObject K) (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (s : St) :
    (M.imageSit πr).lpv L (RoundState.round s) = L.onRound.val M πr (List.finRange n) s := by
  obtain rfl : ‹DecidableEq St› = Classical.decEq St := Subsingleton.elim _ _
  obtain rfl : ‹DecidableEq Ar› = Classical.decEq Ar := Subsingleton.elim _ _
  obtain rfl : ‹DecidableEq Ah› = Classical.decEq Ah := Subsingleton.elim _ _
  rfl

/-- **agreement at level T**: if the object reads, along the histories from `round s` in the
image situation, only the start states, its value along a history with the start states of the
trajectory `(s, rest)` is that of the restriction, all humans counted.

* `K`: the scalars (implicit)
* `[Field K]`, `[DecidableEq K]`: the arithmetic of the conditional laws of the record
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans'
  actions and the goal labels (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `T`: the trajectory-specific object
* `M`: the model
* `πr`: the robot's policy
* `s`: the start state of the trajectory
* `rest`: the later states of the trajectory
* `hist`: a history from `round s`
* `hh`: the hypothesis that `hist` is a history of the world model from `round s`
* `hs`: the hypothesis that its start states are `round s` and the rounds of `rest`
* `hT`: the hypothesis that, along the histories from `round s` with these start states, the
  value of `T` in the image situation is one

The result is `(M.imageSit πr).tpv T (round s) hist = T.onRound.val M πr (List.finRange n) s
rest`. -/
theorem imageSit_tpv (T : TPObject K) (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (s : St) (rest : List St) (hist : List (Move M.toRoundForm.sig (RoundState St Ar Ah)))
    (hh : M.toWorld.IsHistory (RoundState.round s) hist)
    (hs : M.toWorld.startSeq (RoundState.round s) hist = (s :: rest).map RoundState.round)
    (hT : ∀ hist', M.toWorld.IsHistory (RoundState.round s) hist' →
      M.toWorld.startSeq (RoundState.round s) hist' = (s :: rest).map RoundState.round →
      (M.imageSit πr).tpv T (RoundState.round s) hist'
        = (M.imageSit πr).tpv T (RoundState.round s) hist) :
    (M.imageSit πr).tpv T (RoundState.round s) hist
      = T.onRound.val M πr (List.finRange n) s rest := by
  obtain ⟨h1, h2⟩ := M.imageHist_spec s rest ⟨hist, hh, hs⟩
  rw [← hT _ h1 h2]
  obtain rfl : ‹DecidableEq St› = Classical.decEq St := Subsingleton.elim _ _
  obtain rfl : ‹DecidableEq Ar› = Classical.decEq Ar := Subsingleton.elim _ _
  obtain rfl : ‹DecidableEq Ah› = Classical.decEq Ah := Subsingleton.elim _ _
  rfl

end RoundModel

end SafeAgents

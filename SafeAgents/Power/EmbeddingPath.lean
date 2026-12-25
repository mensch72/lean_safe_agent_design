import SafeAgents.Models.RoundImage
import SafeAgents.Power.Axioms.LevelCOps
import SafeAgents.Power.Axioms.LevelCRt
import SafeAgents.Power.Axioms.OnRound
import SafeAgents.Power.Axioms.Realise

/-!
# The embedding theorem: the trajectories of the paper and the histories of the embedded model

Plan task 3.1 (Phase B), the part that levels T and L need.  The EMPO paper's trajectories are
lists of states; the histories of the general layer are lists of moves.  A round of the paper is
one event of the embedded model (`RoundForm.toGame`): the robot's move, one sub-move per human and
the landing of chance.  This file proves that both layers speak of the same trajectories, with the
same probabilities.

* `EventGameForm.embPath_step`: the law of the paths of an event game form, one move unfolded.
* `RoundModel.embedded_path_expect`: **the law of the start states of the events along a path of
  the embedded model is the law of the paper's trajectories** (`RoundForm.restLaw`): the
  expectations of every function of the list of the start states agree, for every policy of the
  robot and every joint law of the humans.
* `RoundModel.embedded_path_law`: the same as an equation of two laws on lists of states.
* `RoundModel.embedded_exists_history`: every possible trajectory of the paper (`IsPlay`) is the
  list of the start states of some history of the embedded model.
* `RoundModel.imageHist_startSeq`: so the history that the restriction of an object of level T
  chooses (`RoundModel.imageHist`) has the start states of the trajectory.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace EventGameForm

variable {S : GameSig} {X K D V : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [WaitWF D] [AddCommMonoid V] [Module K V]

/-- **The law of the paths, one move unfolded.**  The expectation of a function of the path from
`x` is its value at the empty path if `x` is terminal; otherwise it is the expectation over the
first move `m` of the expectation over the path from the landing state of `m`.

* `S`, `X`, `K`, `D`, `V`: the signature, the states, the scalars, the laws of waiting times and
  the values (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the event game form
* `hG`: `G` is well formed
* `σ`: the state policy (implicit)
* `hσ`: `σ` is a policy at the draws of `G`
* `x`: the start state
* `f`: the integrand on the paths

The result is that equation. -/
theorem embPath_step (G : EventGameForm S X K D) (hG : G.WF) {σ : StatePolicy S X K}
    (hσ : σ.IsPolicyAtDraws G) (x : X) (f : List (Move S X) → V) :
    (G.pathLawFrom σ x).expect f = if G.isTerminal x = true then f [] else
      (G.moveLawAt (fun _ => 1) σ x).expect fun m =>
        (G.pathLawFrom σ m.dst).expect fun rest => f (m :: rest) := by
  rw [← G.levelCRt_expect_fuel hG hσ (Nat.le_succ (G.rank x)), G.levelCOps_expect_pathLaw_succ]
  split_ifs with ht
  · rfl
  · rw [moveLawAt, FinDist.expect_reweight, FinDist.expect_reweight]
    refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
    obtain ⟨hs, hmv, -⟩ := G.moveLaw_charges hσ.onMenu ⟨p.2, hp, hp0⟩
    have hr := hG.rank_lt p.1 hmv
    rw [hs] at hr
    rw [G.levelCRt_expect_fuel hG hσ (by omega)]

end EventGameForm

namespace RoundModel

variable {n : ℕ} {St Ar Ah Γ K V : Type}

section Rest

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommMonoid V] [Module K V]

/-- **The law of the paper's trajectories, one round unfolded**, for values in a module (the case
of scalar values is `RoundModel.trajExpect_restLaw_step`).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`, `V`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels, the scalars and the values (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `M`: the model (implicit)
* `hM`: the laws of the model
* `π`: the robot's policy (implicit)
* `hπ`: `π` is a policy on the robot's menus
* `ν`: the joint law of the humans' joint action at each state (implicit)
* `hν`: `ν` is a joint law
* `s`: the state (implicit)
* `hs`: `s` is not terminal
* `F`: the integrand, a function of the list of the later states

The result is `E_{rest|s} F(rest) = E_{s'|s} E_{rest|s'} F(s' :: rest)`. -/
theorem embPath_restLaw_step {M : RoundModel n St Ar Ah Γ K} (hM : M.WF) {π : St → FinDist K Ar}
    (hπ : IsPolicy M.robotMenu π) {ν : St → FinDist K (List Ah)}
    (hν : M.toRoundForm.IsJoint ν) {s : St} (hs : M.terminal s = false) (F : List St → V) :
    (M.restLaw π ν s).expect F =
      (M.stepLaw π ν s).expect fun y => (M.restLaw π ν y).expect fun rest => F (y :: rest) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt (trajRank_pos hM hπ hν hs)
  rw [RoundForm.restLaw, hr, zero_add]
  simp only [RoundForm.restLawAux, hs, Bool.false_eq_true, ↓reduceIte]
  rw [FinDist.expect_bind]
  refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
  have hy := stepLaw_rank_lt hM hπ hν hs ⟨p.2, hp, hp0⟩
  rw [FinDist.expect_map, ← FinDist.expect_toFinsupp,
    trajRestLawAux_eq_restLaw hM hπ hν r p.1 (by omega), FinDist.expect_toFinsupp]

end Rest

variable [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

section Law

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [AddCommMonoid V]
  [Module K V]

/-- **The start states along a path of the embedded model have the law of the paper's
trajectories.**  For every function `Φ` of a list of states of the image, the expectation of `Φ`
at the list of the start states of the events, under the law of the paths of the image from the
start of a round, is the expectation of `Φ` at the paper's trajectory, under `restLaw`.  In a
formula: `E_path Φ(startSeq path) = E_{rest ∼ restLaw(s)} Φ(s :: rest)`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`, `V`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels, the scalars and the values (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: the scalars, an
  ordered field
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `M`: the model of the Round domain (implicit)
* `hM`: the laws of the model
* `πr`: the robot's policy (implicit)
* `hπ`: `πr` is a policy on the robot's menus
* `πh`: the humans' part of the profile, which the law of the paths does not read (implicit)
* `hh`: it consists of policies
* `ν`: the joint law of the humans' joint action at each state (implicit)
* `hν`: `ν` is a joint law
* `s`: the state in which the first round begins
* `Φ`: the function of the list of the start states

The result is that equation. -/
theorem embedded_path_expect {M : RoundModel n St Ar Ah Γ K} (hM : M.WF)
    {πr : St → FinDist K Ar} (hπ : IsPolicy M.robotMenu πr) {πh : Fin n → St → FinDist K Ah}
    (hh : ∀ h, IsPolicy (M.humanMenu h) (πh h)) {ν : St → FinDist K (List Ah)}
    (hν : M.toRoundForm.IsJoint ν) (s : St) (Φ : List (RoundState St Ar Ah) → V) :
    ((M.toRoundForm.toGame.pathLawFrom (M.toRoundForm.toGame.closeWith
        (fun i => decide (i = RoundMover.robot)) (M.toRoundForm.toProfile πr πh)
        (M.toRoundForm.toInfoPolicy ν)) (RoundState.round s)).expect fun hist =>
          Φ (M.toRoundForm.toGame.startSeq (RoundState.round s) hist))
      = (M.restLaw πr ν s).expect fun rest => Φ ((s :: rest).map RoundState.round) := by
  have hF := hM.form
  have hG := M.toRoundForm.toGame_wf hF
  have hσ := M.toRoundForm.toGame.closeWith_isPolicy (fun i => decide (i = RoundMover.robot))
    (M.toRoundForm.toProfile_isPolicy hπ hh)
    (M.toRoundForm.toInfoPolicy_isPolicyOn
      (by convert M.toRoundForm.probAtDraws_of_isJoint hF hν))
  have hwp : ∀ e y, M.toRoundForm.toGame.wp e y = decide (e = RoundMover.chance) :=
    fun _ _ => rfl
  induction hk : M.rank s using Nat.strong_induction_on generalizing s Φ with
  | _ k ih =>
    subst hk
    rw [EventGameForm.embPath_step _ hG hσ]
    by_cases hs : M.terminal s = true
    · rw [ite_eq_left (by simp [EventGameForm.isTerminal, RoundForm.toGame, hs, FinDist.zero]),
        trajRestLaw_terminal hs, FinDist.expect_pure]
      rfl
    · have hs' : M.terminal s = false := by simpa using hs
      rw [ite_eq_right (by simp [EventGameForm.isTerminal, RoundForm.toGame, hs', FinDist.pure]),
        M.toRoundForm.domQB_moveLawAt_round _ rfl _ πr πh _ hs',
        embPath_restLaw_step hM hπ hν hs', RoundForm.stepLaw, FinDist.expect_bind]
      refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
      have har : p.1 ∈ M.robotMenu s := (hπ s).1 p.1 ⟨p.2, hp, hp0⟩
      rw [one_smul, FinDist.expect_bind]
      have key := M.toRoundForm.domQB_chain_start (V := V) hF ν hs' (hν s hs')
        (fun x => (M.toRoundForm.toGame.pathLawFrom (M.toRoundForm.toGame.closeWith
          (fun i => decide (i = RoundMover.robot)) (M.toRoundForm.toProfile πr πh)
          (M.toRoundForm.toInfoPolicy ν)) x).expect fun hist =>
            Φ (RoundState.round s :: (hist.filter fun m =>
              M.toRoundForm.toGame.wp m.e m.y).map Move.dst))
        (fun ar l => (M.trans s ar l).expect fun s₁ => (M.restLaw πr ν s₁).expect fun rest =>
          Φ (RoundState.round s :: (s₁ :: rest).map RoundState.round))
        (fun ar as hl hv => ?_) (fun ar as hv hl => ?_) har
      · exact key
      · have ht : M.toRoundForm.toGame.isTerminal (RoundState.mid s ar as) = false := by
          simp [EventGameForm.isTerminal, RoundForm.toGame, hv, hl, FinDist.pure]
        rw [EventGameForm.embPath_step _ hG hσ, ite_eq_right (by simp [ht]),
          M.toRoundForm.domQB_moveLawAt_human _ rfl _ πr πh ν hv hl]
        simp only [one_smul, List.filter_cons, hwp, reduceCtorEq, decide_false, Bool.false_eq_true,
          ↓reduceIte]
        convert rfl
      · have hl' : ¬ as.length < n := by omega
        have ht : M.toRoundForm.toGame.isTerminal (RoundState.mid s ar as) = false := by
          simp [EventGameForm.isTerminal, RoundForm.toGame, hv, hl', FinDist.pure]
        obtain ⟨-, har', hok⟩ := (M.toRoundForm.domQB_validMid_iff s ar as).1 hv
        rw [EventGameForm.embPath_step _ hG hσ, ite_eq_right (by simp [ht]),
          M.toRoundForm.domQB_moveLawAt_chance _ rfl _ πr πh _ hv hl]
        refine FinDist.expect_congr _ _ _ fun q hq hq0 => ?_
        have hlt : M.rank q.1 < M.rank s :=
          hF.rank_lt s hs' ar har' as ⟨hl, hok⟩ q.1 ⟨q.2, hq, hq0⟩
        have h1 := ih (M.rank q.1) hlt q.1 (fun l => Φ (RoundState.round s :: l)) rfl
        simp only [one_smul, List.filter_cons, hwp, decide_true, ↓reduceIte, List.map_cons]
        exact h1

/-- **The law of the start states along a path of the embedded model is the law of the paper's
trajectories**, as an equation of finite measures on the lists of states: the image of the law of
the paths under `startSeq` is the image of `restLaw` under `rest ↦ (s, rest)`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: the scalars, an
  ordered field
* `M`: the model of the Round domain (implicit)
* `hM`: the laws of the model
* `πr`: the robot's policy (implicit)
* `hπ`: `πr` is a policy on the robot's menus
* `πh`: the humans' part of the profile, which the law of the paths does not read (implicit)
* `hh`: it consists of policies
* `ν`: the joint law of the humans' joint action at each state (implicit)
* `hν`: `ν` is a joint law
* `s`: the state in which the first round begins

The result is that equation. -/
theorem embedded_path_law {M : RoundModel n St Ar Ah Γ K} (hM : M.WF)
    {πr : St → FinDist K Ar} (hπ : IsPolicy M.robotMenu πr) {πh : Fin n → St → FinDist K Ah}
    (hh : ∀ h, IsPolicy (M.humanMenu h) (πh h)) {ν : St → FinDist K (List Ah)}
    (hν : M.toRoundForm.IsJoint ν) (s : St) :
    ((M.toRoundForm.toGame.pathLawFrom (M.toRoundForm.toGame.closeWith
        (fun i => decide (i = RoundMover.robot)) (M.toRoundForm.toProfile πr πh)
        (M.toRoundForm.toInfoPolicy ν)) (RoundState.round s)).map
          (M.toRoundForm.toGame.startSeq (RoundState.round s))).toFinsupp
      = ((M.restLaw πr ν s).map fun rest => (s :: rest).map RoundState.round).toFinsupp := by
  rw [FinDist.toFinsupp, FinDist.toFinsupp, FinDist.expect_map, FinDist.expect_map]
  exact embedded_path_expect hM hπ hh hν s fun l => Finsupp.single l (1 : K)

end Law

section Histories

/-- **Every possible trajectory of the paper is the list of the start states of a history of the
embedded model**: for a trajectory `s, rest` with an action of the robot's menu and a joint action
of the humans' menus behind each transition (`IsPlay`), the moves of the rounds, written out one
after the other, are a history of the image.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `[Semiring K]`, `[Nontrivial K]`: the arithmetic of the weights, with `1 ≠ 0`
* `M`: the model of the Round domain
* `rest`: the later states of the trajectory
* `s`: its start state
* `h`: `s, rest` is a possible trajectory up to a terminal state

The result is that there is a history of the image from the start of the round at `s` whose start
states are `s, rest`. -/
theorem embedded_exists_history [Semiring K] [Nontrivial K] (M : RoundModel n St Ar Ah Γ K) :
    ∀ (rest : List St) (s : St), M.IsPlay s rest →
      ∃ hist, M.toWorld.IsHistory (RoundState.round s) hist ∧
        M.toWorld.startSeq (RoundState.round s) hist = (s :: rest).map RoundState.round
  | [], _, _ => ⟨[], trivial, rfl⟩
  | s' :: rest, s, ⟨hs, ⟨ar, har, as, has, hch⟩, hplay⟩ => by
    obtain ⟨tl, htl, hseq⟩ := embedded_exists_history M rest s' hplay
    have hwp : ∀ e y, M.toWorld.wp e y = decide (e = RoundMover.chance) := fun _ _ => rfl
    have hval : ∀ p l : List Ah, p ++ l = as → M.validMid s ar p = true := fun p l hp => by
      refine (M.toRoundForm.domQB_validMid_iff s ar p).2 ⟨hs, har, ?_, fun h a ha => ?_⟩
      · have := has.1
        rw [← hp, List.length_append] at this
        omega
      · refine has.2.2 h a ?_
        rw [← hp, List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha).1]
        exact ha
    have key : ∀ l p : List Ah, p ++ l = as →
        ∃ hist, M.toWorld.IsHistory (RoundState.mid s ar p) hist ∧
          (hist.filter fun m => M.toWorld.wp m.e m.y).map Move.dst
            = (s' :: rest).map RoundState.round := by
      intro l
      induction l with
      | nil =>
        intro p hp
        have hv := hval p [] hp
        rw [List.append_nil] at hp
        subst hp
        have hl : ¬ p.length < n := by have := has.1; omega
        refine ⟨⟨.mid s ar p, RoundMover.chance, .mid s ar p, RoundAct.go, .round s'⟩ :: tl,
          ⟨rfl, ⟨?_, List.mem_singleton.2 rfl, ?_⟩, htl⟩, ?_⟩
        · exact ⟨1, by simp [toWorld, RoundForm.toGame, hv, hl, FinDist.pure], one_ne_zero⟩
        · exact FinDist.charges_map_iff.2 ⟨s', hch, rfl⟩
        · simp only [List.filter_cons, hwp, decide_true, ↓reduceIte, List.map_cons]
          exact hseq
      | cons a l ih =>
        intro p hp
        have hv := hval p (a :: l) hp
        obtain ⟨hist, h1, h2⟩ := ih (p ++ [a]) (by simpa using hp)
        have hl : p.length < n := by
          have := has.1
          rw [← hp, List.length_append, List.length_cons] at this
          omega
        have ha : a ∈ M.humanMenu ⟨p.length, hl⟩ s :=
          has.2.2 ⟨p.length, hl⟩ a (by rw [← hp]; simp)
        refine ⟨⟨.mid s ar p, RoundMover.human ⟨p.length, hl⟩, .mid s ar p, RoundAct.h a,
          .mid s ar (p ++ [a])⟩ :: hist, ⟨rfl, ⟨?_, List.mem_map.2 ⟨a, ha, rfl⟩, ?_⟩, h1⟩, ?_⟩
        · exact ⟨1, by simp [toWorld, RoundForm.toGame, hv, hl, FinDist.pure], one_ne_zero⟩
        · exact ⟨1, by simp [toWorld, RoundForm.toGame, FinDist.pure], one_ne_zero⟩
        · simp only [List.filter_cons, hwp, reduceCtorEq, decide_false, Bool.false_eq_true,
            ↓reduceIte]
          exact h2
    obtain ⟨hist, h1, h2⟩ := key as [] rfl
    refine ⟨⟨.round s, RoundMover.robot, .round s, RoundAct.r ar, .mid s ar []⟩ :: hist,
      ⟨rfl, ⟨?_, List.mem_map.2 ⟨ar, har, rfl⟩, ?_⟩, h1⟩, ?_⟩
    · exact ⟨1, by simp [toWorld, RoundForm.toGame, hs, FinDist.pure], one_ne_zero⟩
    · exact ⟨1, by simp [toWorld, RoundForm.toGame, FinDist.pure], one_ne_zero⟩
    · simp only [EventGameForm.startSeq, List.filter_cons, hwp, reduceCtorEq, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      exact congrArg (RoundState.round s :: ·) h2

/-- **The history that the restriction of an object of level T chooses has the start states of the
trajectory**, for every possible trajectory of the paper.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `[Semiring K]`, `[Nontrivial K]`: the arithmetic of the weights, with `1 ≠ 0`
* `M`: the model of the Round domain
* `s`: the start state of the trajectory (implicit)
* `rest`: its later states (implicit)
* `h`: `s, rest` is a possible trajectory up to a terminal state

The result is `startSeq (imageHist s rest) = s, rest`, read in the states of the image. -/
theorem imageHist_startSeq [Semiring K] [Nontrivial K] (M : RoundModel n St Ar Ah Γ K) {s : St}
    {rest : List St} (h : M.IsPlay s rest) :
    M.toWorld.startSeq (RoundState.round s) (M.imageHist s rest)
      = (s :: rest).map RoundState.round :=
  (M.imageHist_spec s rest (M.embedded_exists_history rest s h)).2

end Histories

end RoundModel

end SafeAgents

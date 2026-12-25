import Trial.Steer.EventSteer

/-!
# Trial: the note's sequential model with goals read event by event (ruling 52; task 4.5)

In the image `LayeredModel.toGame` of the sequential model of the steerability note each event has
one robot move, the last one, and no event is cut in the middle.  So goals read event by event have
there the capabilities of the note's goals:

* `eventCapOpt_toGame`: the optimal capability is the exact capability `capExact` of the model.
* `eventCap_toGame_greedy`: under the note's greedy overseer it is `capExactGreedy`.
* `eventSteerCountAt_toGame`: the same for the steerability in count form.

By `capExact_eq_capNote` and `capExactGreedy_eq_capGreedy` (`Trial/Steer/SequentialExact.lean`)
these are the note's capabilities (11) and (12), under the hypotheses stated there, so that
Proposition 3 of the note applies to the new goals as it stands, with the note's greedy overseer.
This overseer prepares the next cell already in the event in which the current cell is tested; that
costs nothing there, since the robot's action in a step does not depend on the overseer's action in
the same step.
-/

namespace SafeAgents

namespace Steerability

open EventGameForm

/-- the value under a family of policies reads the family only at charged draws and at automaton
states that are not accepting.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `Q`: the automaton states
* `[Semiring K]`: the arithmetic of the scalars
* `G`: the game form
* `τ`, `τ'`: the two families of state policies
* `next`: the transition of the automaton
* `acc`: the accepting automaton states
* `h`: the hypothesis that the families agree at every charged draw while the automaton state is
  not accepting

The result is the equation of the two value functions. -/
theorem autoStaged_congr_open {S : GameSig} {X K D Q : Type} [Semiring K]
    (G : EventGameForm S X K D) (τ τ' : Q → StatePolicy S X K) (next : Q → Move S X → Option Q)
    (acc : Q → Bool) (h : ∀ x p, (G.pre x).Charges p → ∀ q, acc q = false →
      τ q p.1 p.2 = τ' q p.1 p.2) :
    (autoStaged G τ next acc).value 0 = (autoStaged G τ' next acc).value 0 := by
  have hs : (autoStaged G τ next acc).step = (autoStaged G τ' next acc).step := by
    funext x v q
    simp only [Staged.step, autoStaged]
    split_ifs with hq
    · rfl
    · exact FinDist.expect_congr _ _ _ fun p hp hw => by
        rw [h x p.1 ⟨p.2, hp, hw⟩ q (by simpa using hq)]
  unfold Staged.value
  rw [hs]

namespace LayeredModel

variable {K C St Ah Ar : Type} [DecidableEq St] [DecidableEq Ah] [DecidableEq Ar]

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- in the image no event is cut in the middle: every move into a terminal state is a robot move,
and robot moves are the waypoint moves.

* `K`, `[Field K]`: the scalars
* `C`: the cells into which the actions are partitioned
* `St`, `Ah`, `Ar`, `[DecidableEq St]`, `[DecidableEq Ah]`, `[DecidableEq Ar]`: the states, the
  overseer's actions and the robot's actions of the model, which are compared
* `M`: the model

The result is `M.toGame.WaypointBeforeEnd`. -/
theorem toGame_waypointBeforeEnd (M : LayeredModel K St Ah Ar C) :
    M.toGame.WaypointBeforeEnd := by
  intro m hm ht
  rcases toGame_isMove M m hm with ⟨s, ah, rfl, hT, ha⟩ | ⟨s, ar, rfl, -, -⟩ |
    ⟨s, ah, ar, s', rfl, -, -, -⟩
  · have hv : M.valid s ah = true := by simp [valid, hT, ha]
    simp [isTerminal, toGame, hv, FinDist.pure] at ht
  · rfl
  · rfl

omit [IsStrictOrderedRing K] in
/-- laws of the overseer's actions that are proper at every state with steps to come give a policy
at the draws of the image.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars form a field with a linear order
* `C`: the cells into which the actions are partitioned
* `St`, `Ah`, `Ar`, `[DecidableEq St]`, `[DecidableEq Ah]`, `[DecidableEq Ar]`: the states, the
  overseer's actions and the robot's actions of the model, which are compared
* `M`: the model
* `hM`: the laws of the model
* `ovs`: the laws of the overseer's actions
* `hon`: the hypothesis that they charge menu actions only
* `hp`: the hypothesis that they are probabilities at states with steps to come

The result is the policy condition. -/
theorem policy_atDraws (M : LayeredModel K St Ah Ar C) (hM : M.WF) (ovs : St → FinDist K Ah)
    (hon : ∀ s ah, (ovs s).Charges ah → ah ∈ M.menuH s) (hp : ∀ s, 0 < M.T s → (ovs s).IsProb) :
    (M.policy ovs).IsPolicyAtDraws M.toGame where
  onMenu := policy_onMenu M hM.pol_on ovs hon
  prob := fun x p hc _ => by
    rcases toGame_pre_charges M hc with ⟨s, -, -, rfl⟩ | ⟨s, -, hT, rfl⟩ | ⟨s, ah, -, -, rfl⟩
    · exact FinDist.IsProb.map (hM.pol_prob s) _
    · exact FinDist.IsProb.map (hp s (Nat.pos_of_ne_zero hT)) _
    · exact FinDist.IsProb.map (hM.pol_prob s) _

/-- the note's greedy overseer can be completed to policies at the draws: with the greedy action
while a cell is left, and any menu action afterwards.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `C`, `[DecidableEq C]`: the cells into which the actions are partitioned, which are compared
* `St`, `Ah`, `Ar`, `[DecidableEq St]`, `[DecidableEq Ah]`, `[DecidableEq Ar]`: the states, the
  overseer's actions and the robot's actions of the model, which are compared
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy

The result: a family of laws of the overseer's actions, each of which gives a policy at the draws of
the image, that agrees with `M.greedyFamily greedy` at every charged draw while the goal is not
finished. -/
theorem exists_greedy_atDraws [DecidableEq C] (M : LayeredModel K St Ah Ar C) (hM : M.WF)
    (greedy : St → C → Ah) (hgr : M.IsGreedy greedy) :
    ∃ ovs : PrevState C → St → FinDist K Ah,
      (∀ q, (M.policy (ovs q)).IsPolicyAtDraws M.toGame) ∧
        ∀ x p, (M.toGame.pre x).Charges p → ∀ q, q.2 ≠ [] →
          M.greedyFamily greedy q p.1 p.2 = M.policy (ovs q) p.1 p.2 := by
  have hz : ∀ ah, ¬ (FinDist.zero : FinDist K Ah).Charges ah := by
    rintro ah ⟨w, hw, -⟩
    simp [FinDist.zero] at hw
  obtain ⟨act, hact⟩ : ∃ act : PrevState C → St → FinDist K Ah, ∀ q s,
      (0 < M.T s → (act q s).IsProb ∧ ∀ ah, (act q s).Charges ah → ah ∈ M.menuH s) ∧
        ∀ c, greedyTarget q = some c → act q s = FinDist.pure (greedy s c) := by
    refine ⟨fun q s => match greedyTarget q with
      | some c => FinDist.pure (greedy s c)
      | none => match M.menuH s with
        | [] => FinDist.zero
        | a :: _ => FinDist.pure a, fun q s => ⟨fun hs => ?_, fun c hc => by simp only [hc]⟩⟩
    cases hq : greedyTarget q with
    | some c =>
      simp only [hq]
      refine ⟨FinDist.isProb_pure _, fun ah h => ?_⟩
      rw [FinDist.Charges.of_pure h]
      exact (hgr s hs c).1
    | none =>
      cases hmenu : M.menuH s with
      | nil => exact absurd hmenu (hM.menu_ne s hs)
      | cons a l =>
        simp only [hq, hmenu]
        refine ⟨FinDist.isProb_pure _, fun ah h => ?_⟩
        rw [FinDist.Charges.of_pure h]
        exact List.mem_cons_self
  refine ⟨fun q s => if M.T s = 0 then FinDist.zero else act q s, fun q => ?_,
    fun x p hp q hq => ?_⟩
  · refine policy_atDraws M hM _ (fun s ah h => ?_) fun s hs => ?_
    · by_cases hT : M.T s = 0
      · simp only [hT, ite_true] at h
        exact absurd h (hz ah)
      · simp only [hT, ite_false] at h
        exact ((hact q s).1 (Nat.pos_of_ne_zero hT)).2 ah h
    · simp only [hs.ne', ite_false]
      exact ((hact q s).1 hs).1
  · rcases toGame_pre_charges M hp with ⟨s, -, -, rfl⟩ | ⟨s, -, hT, rfl⟩ | ⟨s, ah, -, -, rfl⟩
    · rfl
    · refine congrArg (FinDist.map Sum.inl) ?_
      simp only [hT, ite_false]
      obtain ⟨b, _ | ⟨c, g⟩⟩ := q
      · exact absurd rfl hq
      · cases b with
        | true => exact ((hact _ s).2 c rfl).symm
        | false =>
          cases g with
          | nil => exact ((hact _ s).2 c rfl).symm
          | cons d g => exact ((hact _ s).2 d rfl).symm
    · rfl

variable [DecidableEq C] [Inhabited C]

/-- **the optimal capability of a goal read event by event on the note's model** is the exact
capability of the model.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `C`, `[DecidableEq C]`, `[Inhabited C]`: the cells into which the actions are partitioned, which
  are compared; `default` is the cell given to the overseer's actions
* `St`, `Ah`, `Ar`, `[DecidableEq St]`, `[DecidableEq Ah]`, `[DecidableEq Ar]`: the states, the
  overseer's actions and the robot's actions of the model, which are compared
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `cellE`: the cell of each behaviour in an event
* `hcell`: the hypothesis that a behaviour of one robot move lies in the cell of its action
* `g`: the goal
* `s`: the state of the model
* `hg`: the hypothesis that `g` has at most `T s` cells

The result is `eventCapOpt … g (.round s) = M.capExact g s`; the overseer's part of the policy, here
0, is not read. -/
theorem eventCapOpt_toGame (M : LayeredModel K St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) (cellE : EventBehaviour M.toSig → C)
    (hcell : ∀ a, cellE [(StepMover.robot, a)] = M.cellA a) (g : List C) (s : St)
    (hg : g.length ≤ M.T s) :
    eventCapOpt M.toGame StepMover.overseer StepMover.robot cellE
      (fun _ => M.policy fun _ => FinDist.zero) g (.round s) = M.capExact g s := by
  obtain ⟨ovs, h1, -⟩ := exists_greedy_atDraws M hM greedy hgr
  have h0 : (M.policy fun _ => FinDist.zero).OnMenu M.toGame :=
    policy_onMenu M hM.pol_on _ fun _ _ h => by
      obtain ⟨w, hw, -⟩ := h
      simp [FinDist.zero] at hw
  have hoff : ∀ x p, (M.toGame.pre x).Charges p →
      decide (M.toSig.owner p.1 = StepMover.overseer) = false →
        M.policy (ovs (true, g)) p.1 p.2 = M.policy (fun _ => FinDist.zero) p.1 p.2 := by
    rintro x ⟨e, y⟩ - he
    cases e with
    | overseer => simp at he
    | robot => cases y <;> rfl
  rw [← prevCapOpt_toGame M hM g s hg]
  have h2 := eventCapOpt_eq_prevCapOpt M.toGame (toGame_wf M hM) (toGame_waypointBeforeEnd M)
    StepMover.overseer StepMover.robot M.cellA cellE
    (fun e a he => by obtain rfl : e = StepMover.robot := he; exact hcell a)
    (fun _ => M.policy (ovs (true, g))) (fun _ => h1 _) (toGame_oneRobotMove M (.round s)) g
  refine Eq.trans ?_ (h2.trans ?_)
  · exact (congrFun (congrFun (autoOpt_congr_off M.toGame (toGame_wf M hM)
      (fun _ => M.policy (ovs (true, g))) (fun _ => M.policy fun _ => FinDist.zero)
      (fun _ => (h1 _).onMenu) (fun _ => h0) _ _ _ fun _ x p hp he => hoff x p hp he) _) _).symm
  · exact congrFun (congrFun (autoOpt_congr_off M.toGame (toGame_wf M hM)
      (fun _ => M.policy (ovs (true, g))) (fun _ => M.policy fun _ => FinDist.zero)
      (fun _ => (h1 _).onMenu) (fun _ => h0) _ _ _ fun _ x p hp he => hoff x p hp he) _) _

/-- **the capability of a goal read event by event under the note's greedy overseer** is the exact
capability of the greedy overseer in the model.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `C`, `[DecidableEq C]`, `[Inhabited C]`: the cells into which the actions are partitioned, which
  are compared; `default` is the cell given to the overseer's actions
* `St`, `Ah`, `Ar`, `[DecidableEq St]`, `[DecidableEq Ah]`, `[DecidableEq Ar]`: the states, the
  overseer's actions and the robot's actions of the model, which are compared
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `τ`: the family of policies of the greedy overseer, completed as in `exists_greedy_atDraws`
* `hτ`: the hypothesis that every `τ q` is a policy at the draws of the image
* `hagree`: the hypothesis that `τ` agrees with `M.greedyFamily greedy` at every charged draw while
  the goal is not finished
* `cellE`: the cell of each behaviour in an event
* `hcell`: the hypothesis that a behaviour of one robot move lies in the cell of its action
* `g`: the goal
* `s`: the state of the model
* `hg`: the hypothesis that `g` has at most `T s` cells

The result is `eventCap … g (.round s) = M.capExactGreedy greedy g s`. -/
theorem eventCap_toGame_greedy (M : LayeredModel K St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) (τ : PrevState C → StatePolicy M.toSig (StepState St Ah) K)
    (hτ : ∀ q, (τ q).IsPolicyAtDraws M.toGame)
    (hagree : ∀ x p, (M.toGame.pre x).Charges p → ∀ q, q.2 ≠ [] →
      M.greedyFamily greedy q p.1 p.2 = τ q p.1 p.2)
    (cellE : EventBehaviour M.toSig → C)
    (hcell : ∀ a, cellE [(StepMover.robot, a)] = M.cellA a) (g : List C) (s : St)
    (hg : g.length ≤ M.T s) :
    eventCap M.toGame StepMover.robot cellE (fun q => τ (toPrevState q)) g (.round s)
      = M.capExactGreedy greedy g s := by
  rw [← prevCap_toGame_greedy M hM greedy hgr g s hg,
    eventCap_eq_prevCap M.toGame (toGame_wf M hM) (toGame_waypointBeforeEnd M) StepMover.robot
      M.cellA cellE (fun e a he => by obtain rfl : e = StepMover.robot := he; exact hcell a) τ hτ
      (toGame_oneRobotMove M (.round s)) g]
  refine congrFun (congrFun (autoStaged_congr_open M.toGame τ (M.greedyFamily greedy) _ _
    fun x p hp q hq => (hagree x p hp q ?_).symm) _) _
  rintro h0
  simp [prevAcc, h0] at hq

/-- the steerability in count form with goals read event by event, on the note's model.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `C`, `[DecidableEq C]`, `[Inhabited C]`: the cells into which the actions are partitioned, which
  are compared; `default` is the cell given to the overseer's actions
* `St`, `Ah`, `Ar`, `[DecidableEq St]`, `[DecidableEq Ah]`, `[DecidableEq Ar]`: the states, the
  overseer's actions and the robot's actions of the model, which are compared
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `cellE`: the cell of each behaviour in an event
* `hcell`: the hypothesis that a behaviour of one robot move lies in the cell of its action
* `κ`: the natural exponent
* `s`: the state of the model

The result is the equation with the exact capabilities of the model. -/
theorem eventSteerCountAt_toGame (M : LayeredModel K St Ah Ar C) (hM : M.WF)
    (greedy : St → C → Ah) (hgr : M.IsGreedy greedy) (cellE : EventBehaviour M.toSig → C)
    (hcell : ∀ a, cellE [(StepMover.robot, a)] = M.cellA a) (κ : ℕ) (s : St) :
    eventSteerCountAt κ M.toGame StepMover.overseer StepMover.robot cellE
        (fun _ => M.policy fun _ => FinDist.zero) M.cells (M.T s) (.round s)
      = prevCount κ ((goalsUpTo M.cells (M.T s)).map fun g => M.capExact g s) :=
  congrArg (prevCount κ) (List.map_congr_left fun g hg =>
    eventCapOpt_toGame M hM greedy hgr cellE hcell g s (length_le_of_mem_goalsUpTo _ _ g hg))

end LayeredModel

end Steerability

end SafeAgents

import Trial.Power.PolicyModelFlagForm
import SafeAgents.Models.RoundImage

/-!
# The switch flag of the Round domain and of event game forms (trial; ruling 74 (c))

`RoundModel.withSwitch M p` has the flag in the states of a Round model;
`EventGameForm.withSwitchFlag G stayP` has it in the states of an event game form.  Here `G` is
the form of `M` (`M.toGame`: in each round the robot moves, then each human, then chance lands).

**When the flag is drawn.**  On both sides at a landing, after the actions; the flag of the start
state is given, not drawn.  The Round model draws it once per round, at the landing by chance;
`withSwitchFlag` draws it at every move, with the probability `stayP` of no change.  So the variant
that fits is `roundStay p`: `1 - p` at the landing by chance, 1 at the sub-moves before it.  This
is a probability per unit of time (ruling 69 (d)): only the landing takes time in `M.toGame`.

**In which sense the two agree** (`RoundModel.withSwitch_toGame`): the form of
`RoundModel.withSwitch M p` and `M.toGame.withSwitchFlag (roundStay p)` are the same up to the
relabelling `RoundState.splitFlag` of the states.  Draws, menus, waits, waypoints and ranks are
equal, and every landing has the same law.  They are not equal forms: the players of the Round
model observe the flag, those of `withSwitchFlag` do not, and the lists of the landings differ by
entries of weight 0.  So the laws after any list of moves agree, in particular after a round
(`RoundModel.withSwitch_lawAfter`), from both flags.

**The other variant.**  With the same probability `1 - p` at every move the claim is false
(`SwitchAtEveryMoveAgrees`, `not_switchAtEveryMoveAgrees`): without humans a round has two moves,
and for `p = 1/2` the flag is set after a round with probability 3/4 in place of 1/2.
-/

namespace SafeAgents

open EventGameForm

variable {n : ℕ} {St Ar Ah Γ K : Type}

/-- **The relabelling**: a state of a round of the model with the flag, as a state of a round of
the model without it together with the flag.

* `St`, `Ar`, `Ah`: the states, the robot's actions, the humans' actions

The result is a bijection of the states of the two forms. -/
def RoundState.splitFlag : RoundState (St × Bool) Ar Ah ≃ RoundState St Ar Ah × Bool where
  toFun
    | .round s => (.round s.1, s.2)
    | .mid s ar as => (.mid s.1 ar as, s.2)
  invFun
    | (.round s, b) => .round (s, b)
    | (.mid s ar as, b) => .mid (s, b) ar as
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨_ | _, _⟩ <;> rfl

/-- The probability of no change during a move **when the flag is drawn once per round**, at the
landing by chance.

* `n`, `St`, `Ar`, `Ah`, `K`: the number of humans, the states, the actions, the scalars
* `[Ring K]`: the scalars form a ring
* `p`: the probability of the change per round
* `e`: the mover; the state of the draw, the action and the landing state are not read

The result is `1 - p` if chance moves, and 1 otherwise. -/
def roundStay [Ring K] (p : K) (e : RoundMover n) (_ : RoundState St Ar Ah) (_ : RoundAct Ar Ah)
    (_ : RoundState St Ar Ah) : K := if e = .chance then 1 - p else 1

/-- The **law of the state after a list of moves**, given their events and actions.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`: weights are added and multiplied
* `G`: the event game form
* `l`: the events and actions, in their order
* `x`: the state at the start

The result is the finite law of the state after the moves. -/
def EventGameForm.lawAfter {S : GameSig} {X D : Type} [Semiring K] (G : EventGameForm S X K D) :
    List (S.E × S.A) → X → FinDist K X
  | [], x => FinDist.pure x
  | q :: l, x => (G.land q.1 x q.2).bind (G.lawAfter l)

variable [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **The two forms agree up to the relabelling of the states** (ruling 74 (c)): the form of
`RoundModel.withSwitch M p`, and the form of `M` with the flag drawn once per round.

* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: equality in `St` can be decided;
  equality in `Ar` can be decided; equality in `Ah` can be decided
* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels, the scalars
* `[Ring K]`: the scalars form a ring
* `M`: the model of the Round domain
* `p`: the probability of the change per round

The result, in this order: equal draws, menus, laws of the landing, waits, waypoints and ranks;
and the information on the right-hand form is that of the Round model without the flag. -/
theorem RoundModel.withSwitch_toGame [Ring K] (M : RoundModel n St Ar Ah Γ K) (p : K) :
    (∀ x, (M.toGame.withSwitchFlag (roundStay p)).pre (RoundState.splitFlag x)
      = ((M.withSwitch p).toGame.pre x).map fun q => (q.1, RoundState.splitFlag q.2)) ∧
    (∀ e y, (M.toGame.withSwitchFlag (roundStay p)).menuAt e (RoundState.splitFlag y)
      = (M.withSwitch p).toGame.menuAt e y) ∧
    (∀ e y a, ((M.toGame.withSwitchFlag (roundStay p)).land e (RoundState.splitFlag y) a).toFinsupp
      = (((M.withSwitch p).toGame.land e y a).map RoundState.splitFlag).toFinsupp) ∧
    (∀ x e y a x', (M.toGame.withSwitchFlag (roundStay p)).hold ⟨RoundState.splitFlag x, e,
        RoundState.splitFlag y, a, RoundState.splitFlag x'⟩
      = (M.withSwitch p).toGame.hold ⟨x, e, y, a, x'⟩) ∧
    (∀ e y, (M.toGame.withSwitchFlag (roundStay p)).wp e (RoundState.splitFlag y)
      = (M.withSwitch p).toGame.wp e y) ∧
    (∀ x, (M.toGame.withSwitchFlag (roundStay p)).rank (RoundState.splitFlag x)
      = (M.withSwitch p).toGame.rank x) ∧
    (∀ i y, (M.toGame.withSwitchFlag (roundStay p)).info i (RoundState.splitFlag y)
      = Prod.map Prod.fst id ((M.withSwitch p).toGame.info i y)) := by
  refine ⟨fun x => ?_, fun e y => ?_, fun e y a => ?_, fun _ _ _ _ _ => rfl, fun _ _ => rfl,
    fun x => ?_, fun i y => ?_⟩
  · cases x with
    | round s =>
      have h1 : M.toGame.pre (.round s.1)
        = if M.terminal s.1 then FinDist.zero else FinDist.pure (.robot, .round s.1) := rfl
      have h2 : (M.withSwitch p).toGame.pre (.round s)
        = if M.terminal s.1 then FinDist.zero else FinDist.pure (.robot, .round s) := rfl
      show (M.toGame.pre (.round s.1)).map (fun q => (q.1, (q.2, s.2))) = _
      rw [h1, h2]; split_ifs <;> rfl
    | mid s ar as =>
      have h1 : M.toGame.pre (.mid s.1 ar as) = if M.validMid s.1 ar as then
          if h : as.length < n then FinDist.pure (.human ⟨as.length, h⟩, .mid s.1 ar as)
          else FinDist.pure (.chance, .mid s.1 ar as) else FinDist.zero := rfl
      have h2 : (M.withSwitch p).toGame.pre (.mid s ar as) = if M.validMid s.1 ar as then
          if h : as.length < n then FinDist.pure (.human ⟨as.length, h⟩, .mid s ar as)
          else FinDist.pure (.chance, .mid s ar as) else FinDist.zero := rfl
      show (M.toGame.pre (.mid s.1 ar as)).map (fun q => (q.1, (q.2, s.2))) = _
      rw [h1, h2]; split_ifs <;> rfl
  · cases e <;> cases y <;> rfl
  · -- each side is the landing of `M` followed by the draw of the flag
    rcases e with _ | k | _ <;> rcases y with ⟨s, b⟩ | ⟨⟨s, b⟩, ar, as⟩ <;> cases a <;>
      first
        | rfl
        | (cases b <;> simp [EventGameForm.withSwitchFlag, RoundForm.toGame, RoundModel.withSwitch,
            RoundState.splitFlag, roundStay, FinDist.toFinsupp, FinDist.expect, FinDist.bind,
            FinDist.map, FinDist.pure, List.map_flatMap, List.flatMap_map])
  · cases x <;> rfl
  · cases i <;> cases y <;> rfl

/-- **The laws of a round agree**, from both flags: after any list of moves, in particular after
the robot's move, the humans' moves and the landing by chance, the state and the flag have the
same law on the two forms.

* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: equality in `St` can be decided;
  equality in `Ar` can be decided; equality in `Ah` can be decided
* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels, the scalars
* `[Ring K]`: the scalars form a ring
* `M`: the model of the Round domain
* `p`: the probability of the change per round
* `l`: the moves, as movers and actions
* `x`: the state at the start, with its flag

The result is the equality of the two laws, up to the relabelling. -/
theorem RoundModel.withSwitch_lawAfter [Ring K] (M : RoundModel n St Ar Ah Γ K) (p : K)
    (l : List (RoundMover n × RoundAct Ar Ah)) (x : RoundState (St × Bool) Ar Ah) :
    ((M.toGame.withSwitchFlag (roundStay p)).lawAfter l (RoundState.splitFlag x)).toFinsupp
      = (((M.withSwitch p).toGame.lawAfter l x).map RoundState.splitFlag).toFinsupp := by
  induction l generalizing x with
  | nil => rfl
  | cons q l ih =>
    show (((M.toGame.withSwitchFlag (roundStay p)).land q.1 (RoundState.splitFlag x) q.2).bind
        ((M.toGame.withSwitchFlag (roundStay p)).lawAfter l)).toFinsupp
      = ((((M.withSwitch p).toGame.land q.1 x q.2).bind
        ((M.withSwitch p).toGame.lawAfter l)).map RoundState.splitFlag).toFinsupp
    rw [FinDist.toFinsupp_bind, (M.withSwitch_toGame p).2.2.1, FinDist.toFinsupp_map,
      FinDist.toFinsupp_map, FinDist.toFinsupp_bind, Meas.map_eq_bind, Meas.map_eq_bind,
      Meas.bind_assoc, Meas.bind_assoc]
    refine congrArg _ (funext fun x' => ?_)
    rw [Meas.pure_bind, ih, FinDist.toFinsupp_map, Meas.map_eq_bind]

/-! ### The variant that does not fit: a draw at every move -/

/-- **False as stated** (`not_switchAtEveryMoveAgrees`): the laws of a round also agree when the
flag is drawn at every move, the robot's and the humans' sub-moves included, with the same
probability `1 - p` of no change.  The variant that fits is `RoundModel.withSwitch_lawAfter`.

The result is a proposition without parameters. -/
def SwitchAtEveryMoveAgrees : Prop :=
  ∀ (n : ℕ) (St Ar Ah Γ : Type) (_ : DecidableEq St) (_ : DecidableEq Ar) (_ : DecidableEq Ah)
    (M : RoundModel n St Ar Ah Γ ℚ) (p : ℚ), M.WF → 0 ≤ p → p ≤ 1 →
    ∀ (l : List (RoundMover n × RoundAct Ar Ah)) (x : RoundState (St × Bool) Ar Ah),
      ((M.toGame.withSwitchFlag fun _ _ _ _ => 1 - p).lawAfter l
          (RoundState.splitFlag x)).toFinsupp
        = (((M.withSwitch p).toGame.lawAfter l x).map RoundState.splitFlag).toFinsupp

/-- **Object of the example.**  The smallest model with a round: no humans, one action of the
robot, which leads from the start `false` to the terminal state `true`.

The result is the model over ℚ. -/
def oneRoundModel : RoundModel 0 Bool Unit Unit Unit ℚ where
  terminal s := s
  robotMenu _ := [()]
  humanMenu _ _ := []
  trans _ _ _ := FinDist.pure true
  rank s := if s then 0 else 1
  goals _ := []
  target _ _ := true
  cond _ _ _ := FinDist.pure []
  joint _ := FinDist.pure []
  weight := FinDist.pure false

/-- the model obeys the laws of the Round domain

The result is `oneRoundModel.WF`. -/
theorem oneRoundModel_wf : oneRoundModel.WF where
  form :=
    { robotMenu_ok := fun _ _ => ⟨List.cons_ne_nil _ _, List.nodup_singleton _⟩
      humanMenu_ok := fun _ _ h => h.elim0
      trans_prob := fun _ _ _ _ _ _ => FinDist.isProb_pure _
      rank_lt := fun s hs _ _ _ _ s' h => by
        have hs : s = false := hs
        rw [FinDist.Charges.of_pure h, hs]
        decide }
  goals_nodup h := h.elim0
  cond_joint h := h.elim0
  joint_joint _ _ := ⟨FinDist.isProb_pure _, fun as h => by
    rw [FinDist.Charges.of_pure h]
    exact ⟨rfl, le_rfl, fun h => h.elim0⟩⟩
  coverage h := h.elim0

/-- **A draw at every move does not agree with the Round domain**: on `oneRoundModel` with
`p = 1/2`, after the round the flag is set with probability 3/4 when it is drawn at both moves, and
with probability 1/2 on `RoundModel.withSwitch`.

The result is the negation of `SwitchAtEveryMoveAgrees`. -/
theorem not_switchAtEveryMoveAgrees : ¬ SwitchAtEveryMoveAgrees := fun h => by
  have h' := DFunLike.congr_fun (h 0 Bool Unit Unit Unit inferInstance inferInstance inferInstance
    oneRoundModel (1 / 2) oneRoundModel_wf (by norm_num) (by norm_num)
    [(.robot, .r ()), (.chance, .go)] (.round (false, false))) (.round true, true)
  rw [FinDist.toFinsupp_apply, FinDist.toFinsupp_apply] at h'
  have h1 : ((oneRoundModel.toGame.withSwitchFlag fun _ _ _ _ => 1 - (1 / 2 : ℚ)).lawAfter
      [(.robot, .r ()), (.chance, .go)] (RoundState.splitFlag (.round (false, false)))).weight
        (.round true, true) = 3 / 4 := by decide +kernel
  have h2 : (((oneRoundModel.withSwitch (1 / 2)).toGame.lawAfter [(.robot, .r ()), (.chance, .go)]
      (.round (false, false))).map RoundState.splitFlag).weight (.round true, true) = 1 / 2 := by
    decide +kernel
  exact absurd (h1.symm.trans (h'.trans h2)) (by norm_num)

end SafeAgents

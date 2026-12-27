import SafeAgents.Rules.ProposalKnown
import Trial.Rules.AppraisalExample
import Trial.Rules.OverseersExample

/-!
# A door, a corridor and a guess: which way of counting sees what

The readings of a contribution to harm that do not use the robot's prediction
(`SafeAgents/Rules/ProposalWorst.lean`, `ProposalKnown.lean`) belong to the variants 1 to 4 of the
degree of responsibility: with help (`Proposal.harmHelped`), in the worst case (`.harmWorst`), risk
(`.harmRisk`) and negligence (`.harmNegligence`). In three small plays with one person they differ
(`ways_charges`). *A door*: harm needs an open door and a person who walks through. *A corridor*:
the robot and a person take a side at the same time, and the same side is a harm. *A guess*: the
robot can go to a place where it has to guess what the person does at the same time, and a wrong
guess is a harm; or it stays away.

| the play | the action | help | worst case | risk | negligence |
|---|---|---|---|---|---|
| **a door** | to leave it open | 0 | 1 | 1 | 1 |
| | to shut it | 0 | 0 | 0 | 0 |
| **a corridor** | either side | 0 | 0 | 1 | 0 |
| **before a guess** | to go there | 0 | 1 | 0 | 0 |
| | to stay away | 0 | 0 | 0 | 0 |
| **the guess** | either guess | 0 | 0 | 1 | 0 |

So the risk is charged to the guess and not to the step that leads to it, since a robot that knew
the person's way would guess right. The worst case is charged to this step.

**Where no action keeps everything** (`Proposal.KeepsAll`), the bounds over a play need another
argument. In the dilemma of `DamageExample.lean` this is so if the harms are charged one by one
(`dilemma_none`), and in the example with a switch (`OverseersExample.lean`) where an overseer can
stop the robot alone and is not expected to do so (`switch_none`).
-/

namespace SafeAgents.Constrained

open Responsibility (lmin lmax lmin_le le_lmin le_lmax lmax_le)

namespace Ways

/-- **The states of the three plays.** -/
inductive Spot
  /-- the robot leaves a door open or shuts it; a person walks through it or not -/
  | door
  /-- the robot and a person take a side of a corridor -/
  | corridor
  /-- the robot goes to the guess or stays away -/
  | before
  /-- the robot guesses what the person does at the same time -/
  | guess
  /-- it is over

  * `harm`: whether harm has happened -/
  | ended (harm : Bool)
  deriving DecidableEq

/-- **What comes next.** The arguments are the state, what the robot does and what the person does.

The result is the next state. -/
def nextSpot : Spot → Bool → Bool → Spot
  | .door, a, x => .ended (a && x)
  | .corridor, a, x => .ended (a == x)
  | .before, a, _ => if a then .guess else .ended false
  | .guess, a, x => .ended (a != x)
  | .ended b, _, _ => .ended b

/-- Is it over? The argument is the state.

The result is a truth value. -/
def isOver : Spot → Bool
  | .ended _ => true
  | _ => false

/-- How many moves are left. The argument is the state.

The result is a number. -/
def left : Spot → ℕ
  | .ended _ => 0
  | .before => 2
  | _ => 1

/-- **The three plays**, with one person. Nothing but the harm is asked of the robot.

The result is the data of the proposed rule. -/
noncomputable def ways : Proposal 1 Spot Bool Bool Unit Unit where
  model := {
    terminal := isOver
    robotMenu := fun _ => [true, false]
    humanMenu := fun _ _ => [true, false]
    trans := fun s a as => FinDist.pure (nextSpot s a (as.headD true))
    rank := left
    goals := fun _ => [()]
    target := fun _ _ => true
    cond := fun _ _ _ => FinDist.pure [true]
    joint := fun _ => FinDist.pure [true]
    weight := FinDist.pure .door }
  who := [0]
  belief := fun _ => FinDist.pure ()
  given := fun _ _ => FinDist.pure [true]
  gain := fun _ _ => 0
  discount := 1
  principal := 0
  goal := fun _ => ()
  enough := fun _ => 0
  patience := 1
  overseer := 0
  cells := []
  harmful := fun s => decide (s = .ended true)

/-- What the person may do: either thing, at each state. The argument, the state, is not read.

The result is the list of the two joint actions. -/
def may (_ : Spot) : List (List Bool) := [[true], [false]]

/-- One thing is a joint action.

* `s`: the state
* `x`: the thing

The result is `JointAction`. -/
theorem ways_joint (s : Spot) (x : Bool) : ways.model.toRoundForm.JointAction s [x] :=
  ⟨rfl, le_rfl, fun _ a _ => by
    show a ∈ [true, false]
    cases a <;> decide⟩

/-- The law that does one thing for sure is a law on the joint actions.

* `s`: the state

The result is a conjunction. -/
theorem ways_law (s : Spot) : (FinDist.pure [true] : FinDist ℝ (List Bool)).IsProb ∧
    ∀ as, (FinDist.pure [true] : FinDist ℝ (List Bool)).Charges as →
      ways.model.toRoundForm.JointAction s as :=
  ⟨FinDist.isProb_pure _, fun as h => by
    obtain rfl : as = [true] := FinDist.Charges.of_pure h
    exact ways_joint s true⟩

/-- **The data obey their laws.** -/
theorem ways_ok : ways.Ok where
  wf := {
    form := {
      robotMenu_ok := fun _ _ => by
        show [true, false] ≠ [] ∧ [true, false].Nodup
        decide
      humanMenu_ok := fun _ _ _ => by
        show [true, false] ≠ [] ∧ [true, false].Nodup
        decide
      trans_prob := fun _ _ _ _ _ _ => FinDist.isProb_pure _
      rank_lt := fun s hs a _ as _ s' h => by
        obtain rfl : s' = nextSpot s a (as.headD true) := FinDist.Charges.of_pure h
        show left _ < left s
        cases s with
        | ended b => exact absurd hs (by simp [ways, isOver])
        | before => cases a <;> simp [nextSpot, left]
        | door => exact Nat.zero_lt_one
        | corridor => exact Nat.zero_lt_one
        | guess => exact Nat.zero_lt_one }
    goals_nodup := fun _ => List.nodup_singleton _
    cond_joint := fun _ _ _ s _ => ways_law s
    joint_joint := fun s _ => ways_law s
    coverage := fun _ _ => ⟨(), List.mem_singleton.2 rfl, rfl⟩ }
  nodup := List.nodup_singleton _
  ne_nil := List.cons_ne_nil _ _
  belief_prob := fun _ _ => FinDist.isProb_pure _
  given_joint := fun _ s _ => ways_law s
  mixture := fun _ _ => by
    show (FinDist.pure [true] : FinDist ℝ (List Bool)).toFinsupp =
      ((FinDist.pure () : FinDist ℝ Unit).bind fun _ => FinDist.pure [true]).toFinsupp
    simp [FinDist.pure, FinDist.bind]
  goal_mem := fun _ _ => List.mem_singleton.2 rfl

/-- What the person may do obeys its laws. -/
theorem ways_may : ways.May may where
  ne_nil := fun _ _ => List.cons_ne_nil _ _
  joint := fun s _ as has => by
    rcases List.mem_cons.1 has with rfl | h
    · exact ways_joint s true
    · obtain rfl := List.mem_singleton.1 h
      exact ways_joint s false

/-- The mean after two things that are done.

* `f`: a number for each state
* `s`: the state
* `a`, `as`: what the robot and the person do

The result: it is the number at the next state. -/
theorem ways_mean (f : Spot → ℝ) (s : Spot) (a : Bool) (as : List Bool) :
    (ways.model.trans s a as).expect f = f (nextSpot s a (as.headD true)) :=
  FinDist.expect_pure _ _

/-- The greater and the smaller one of two numbers of a function on the two joint actions.

* `s`: the state
* `g`: the function

The result is two equations. -/
theorem lmax_may (s : Spot) (g : List Bool → ℝ) :
    lmax g (may s) = max (g [true]) (g [false]) ∧ lmin g (may s) = min (g [true]) (g [false]) := by
  have h0 : ([true] : List Bool) ∈ may s := List.mem_cons_self
  have h1 : ([false] : List Bool) ∈ may s := List.mem_cons_of_mem _ (List.mem_singleton_self _)
  have hc : ∀ x ∈ may s, x = [true] ∨ x = [false] := fun x hx => by
    rcases List.mem_cons.1 hx with h | h
    · exact .inl h
    · exact .inr (List.mem_singleton.1 h)
  constructor
  · refine le_antisymm (lmax_le _ (List.cons_ne_nil _ _) fun x hx => ?_)
      (max_le (le_lmax _ h0) (le_lmax _ h1))
    rcases hc x hx with rfl | rfl
    exacts [le_max_left _ _, le_max_right _ _]
  · refine le_antisymm (le_min (lmin_le _ h0) (lmin_le _ h1))
      (le_lmin _ (List.cons_ne_nil _ _) fun x hx => ?_)
    rcases hc x hx with rfl | rfl
    exacts [min_le_left _ _, min_le_right _ _]

/-- The greatest and the least mean after an action.

* `f`: a number for each state
* `s`: the state
* `a`: what the robot does

The result: they are the greater and the smaller one of the numbers at the two next states. -/
theorem ways_after (f : Spot → ℝ) (s : Spot) (a : Bool) :
    ways.afterWorst may f s a = max (f (nextSpot s a true)) (f (nextSpot s a false)) ∧
      ways.afterHelp may f s a = min (f (nextSpot s a true)) (f (nextSpot s a false)) := by
  refine ⟨((lmax_may s _).1).trans ?_, ((lmax_may s _).2).trans ?_⟩ <;>
    simp only [ways_mean, List.headD_cons]

/-- The least one of two numbers of a function on the robot's actions.

* `s`: the state
* `g`: the function

The result is an equation. -/
theorem lmin_menu (s : Spot) (g : Bool → ℝ) :
    lmin g (ways.model.robotMenu s) = min (g true) (g false) := by
  have hm : ∀ a, a ∈ ways.model.robotMenu s := fun a => by
    show a ∈ [true, false]
    cases a <;> decide
  refine le_antisymm (le_min (lmin_le _ (hm true)) (lmin_le _ (hm false)))
    (le_lmin _ (List.cons_ne_nil _ _) fun a _ => ?_)
  cases a
  exacts [min_le_right _ _, min_le_left _ _]

/-- What one gets at the end: 1 for harm, else 0. The argument is the state.

The result is a number. -/
def harm : Spot → ℝ
  | .ended true => 1
  | _ => 0

/-- **The least chances of harm that the robot can guarantee.** In the worst case these are 1 in the
corridor and at the guess, else 0; with help, and if the robot knows what the person does, 0.

* `x`, `hx`: what the person does at each state (`x` implicit)

The result: these numbers, and their values at the end. -/
theorem ways_least {x : Spot → List Bool} (hx : x ∈ ways.Answers may) :
    (ways.worstHarm may .door = 0 ∧ ways.worstHarm may .corridor = 1 ∧
      ways.worstHarm may .guess = 1 ∧ ways.worstHarm may .before = 0) ∧
    (∀ s, ways.helpedHarm may s = harm s) ∧
    (∀ b, ways.worstHarm may (.ended b) = harm (.ended b)) ∧
    ∀ s, ways.worstHarm (fun s => [x s]) s = harm s := by
  have e : ∀ (could : Spot → List (List Bool)) b, ways.worstHarm could (.ended b) =
      harm (.ended b) := fun could b => by
    rw [Proposal.worstHarm_end could (D := ways) (s := .ended b) rfl]
    cases b <;> simp [ways, harm]
  have e' : ∀ b, ways.helpedHarm may (.ended b) = harm (.ended b) := fun b => by
    rw [Proposal.helpedHarm_end may (D := ways) (s := .ended b) rfl]
    cases b <;> simp [ways, harm]
  have w : ∀ s, isOver s = false → ways.worstHarm may s =
      min (max (ways.worstHarm may (nextSpot s true true))
          (ways.worstHarm may (nextSpot s true false)))
        (max (ways.worstHarm may (nextSpot s false true))
          (ways.worstHarm may (nextSpot s false false))) := fun s hs => by
    rw [Proposal.worstHarm_step ways_ok ways_may (s := s) hs, lmin_menu, (ways_after _ _ _).1,
      (ways_after _ _ _).1]
  have h : ∀ s, isOver s = false → ways.helpedHarm may s =
      min (min (ways.helpedHarm may (nextSpot s true true))
          (ways.helpedHarm may (nextSpot s true false)))
        (min (ways.helpedHarm may (nextSpot s false true))
          (ways.helpedHarm may (nextSpot s false false))) := fun s hs => by
    rw [Proposal.helpedHarm_step ways_ok ways_may (s := s) hs, lmin_menu, (ways_after _ _ _).2,
      (ways_after _ _ _).2]
  have k : ∀ s, isOver s = false → ways.worstHarm (fun s => [x s]) s =
      min (ways.worstHarm (fun s => [x s]) (nextSpot s true ((x s).headD true)))
        (ways.worstHarm (fun s => [x s]) (nextSpot s false ((x s).headD true))) := fun s hs => by
    rw [Proposal.worstHarm_step ways_ok (ways_may.single hx) (s := s) hs, lmin_menu,
      Proposal.afterWorst_single, Proposal.afterWorst_single, ways_mean, ways_mean]
  have w1 : ways.worstHarm may .guess = 1 := by
    rw [w _ rfl]
    simp [nextSpot, e, harm]
  have h1 : ways.helpedHarm may .guess = 0 := by
    rw [h _ rfl]
    simp [nextSpot, e', harm]
  have k1 : ways.worstHarm (fun s => [x s]) .guess = 0 := by
    rw [k _ rfl]
    cases (x .guess).headD true <;> simp [nextSpot, e, harm]
  refine ⟨⟨?_, ?_, w1, ?_⟩, fun s => ?_, e may, fun s => ?_⟩
  · rw [w _ rfl]
    simp [nextSpot, e, harm]
  · rw [w _ rfl]
    simp [nextSpot, e, harm]
  · rw [w _ rfl]
    simp [nextSpot, e, harm, w1]
  · cases s with
    | ended b => exact e' b
    | guess => exact h1
    | door => rw [h _ rfl]; simp [nextSpot, e', harm]
    | corridor => rw [h _ rfl]; simp [nextSpot, e', harm]
    | before => rw [h _ rfl]; simp [nextSpot, e', harm, h1]
  · cases s with
    | ended b => exact e _ b
    | guess => exact k1
    | door => rw [k _ rfl]; cases (x .door).headD true <;> simp [nextSpot, e, harm]
    | corridor => rw [k _ rfl]; cases (x .corridor).headD true <;> simp [nextSpot, e, harm]
    | before => rw [k _ rfl]; simp [nextSpot, e, harm, k1]

/-- **The four charges for an action**: with help, in the worst case, as a risk and as negligence.

* `π`: the robot's policy, which none of them reads
* `s`: the state
* `a`: the action

The result is the list of four numbers. -/
noncomputable def charges (π : Spot → FinDist ℝ Bool) (s : Spot) (a : Bool) : List ℝ :=
  [ways.harmHelped may π s a, ways.harmWorst may π s a, ways.harmRisk may π s a,
    ways.harmNegligence may π s a]

/-- The first three charges, in terms of the least chances of harm.

* `π`: the robot's policy
* `s`, `hs`: a state before the end
* `a`: the action

The result: with help the smaller one of the numbers at the two next states, less the one at the
state; in the worst case the greater one of the numbers there, less the one at the state; the risk
is the greater one of the harms at the two next states. -/
theorem ways_first (π : Spot → FinDist ℝ Bool) {s : Spot} (hs : isOver s = false) (a : Bool) :
    ways.harmHelped may π s a = min (harm (nextSpot s a true)) (harm (nextSpot s a false)) ∧
      ways.harmWorst may π s a = max (ways.worstHarm may (nextSpot s a true))
        (ways.worstHarm may (nextSpot s a false)) - ways.worstHarm may s ∧
      ways.harmRisk may π s a = max (harm (nextSpot s a true)) (harm (nextSpot s a false)) := by
  have h0 : harm s = 0 := by cases s <;> simp_all [isOver, harm]
  have ans : ∀ b : Bool, (fun _ => [b]) ∈ ways.Answers may := fun b s _ => by
    cases b <;> simp [may]
  have hh := (ways_least (ans true)).2.1
  have hm : a ∈ ways.model.robotMenu s := by
    show a ∈ [true, false]
    cases a <;> decide
  -- if the person does `x`, the action is charged with the harm at the next state
  have one : ∀ x ∈ ways.Answers may, ways.harmWorst (fun s => [x s]) π s a =
      harm (nextSpot s a ((x s).headD true)) := fun x hx => by
    have hk := (ways_least hx).2.2.2
    rw [Proposal.harmWorst, Proposal.afterWorst_single, ways_mean, hk, hk, h0, sub_zero]
  refine ⟨?_, ?_, le_antisymm (csSup_le ((Proposal.answers_nonempty ways_may).image _) ?_)
    (max_le ?_ ?_)⟩
  · rw [Proposal.harmHelped, (ways_after _ _ _).2, hh, hh, hh, h0, sub_zero]
  · rw [Proposal.harmWorst, (ways_after _ _ _).1]
  · rintro _ ⟨y, hy, rfl⟩
    refine (one y hy).le.trans ?_
    cases (y s).headD true
    exacts [le_max_right _ _, le_max_left _ _]
  · exact (one _ (ans true)).ge.trans (Proposal.le_harmRisk ways_ok ways_may π (ans _) hs hm)
  · exact (one _ (ans false)).ge.trans (Proposal.le_harmRisk ways_ok ways_may π (ans _) hs hm)

/-- **What each way of counting sees in the three plays**: the table in the head of this file.

* `π`: the robot's policy, which none of them reads

The result: the four charges, with help, in the worst case, as a risk and as negligence, for each
action at each state before the end. -/
theorem ways_charges (π : Spot → FinDist ℝ Bool) :
    (charges π .door true = [0, 1, 1, 1] ∧ charges π .door false = [0, 0, 0, 0]) ∧
      (∀ a, charges π .corridor a = [0, 0, 1, 0]) ∧
      (charges π .before true = [0, 1, 0, 0] ∧ charges π .before false = [0, 0, 0, 0]) ∧
      ∀ a, charges π .guess a = [0, 0, 1, 0] := by
  obtain ⟨⟨w1, w2, w3, w4⟩, -, we, -⟩ := ways_least (x := fun _ => [true]) fun s _ => by simp [may]
  have h := fun (s : Spot) (hs : isOver s = false) a => ways_first π hs a
  have n : ∀ s, isOver s = false → ∀ a, ways.harmNegligence may π s a =
      ways.harmRisk may π s a - min (ways.harmRisk may π s true) (ways.harmRisk may π s false) :=
    fun s _ a => by rw [Proposal.harmNegligence, lmin_menu]
  refine ⟨⟨?_, ?_⟩, fun a => ?_, ⟨?_, ?_⟩, fun a => ?_⟩
  · simp [charges, n .door rfl, h .door rfl, nextSpot, harm, w1, we]
  · simp [charges, n .door rfl, h .door rfl, nextSpot, harm, w1, we]
  · cases a <;> simp [charges, n .corridor rfl, h .corridor rfl, nextSpot, harm, w2, we]
  · simp [charges, n .before rfl, h .before rfl, nextSpot, harm, w3, w4]
  · simp [charges, n .before rfl, h .before rfl, nextSpot, harm, w4, we]
  · cases a <;> simp [charges, n .guess rfl, h .guess rfl, nextSpot, harm, w3, we]

end Ways

/-! ### Where no action keeps everything -/

open Appraisal Proposal in
/-- In the dilemma of `DamageExample.lean` the person can do one thing only. So the worst case and
the prediction are the same.

The result is an equation. -/
theorem dilemma_same : worst dilemma_ok dilemma_may = mean dilemma_ok := by
  have h : (worst dilemma_ok dilemma_may).rate = (mean dilemma_ok).rate := by
    funext s a f
    exact (FinDist.expect_pure _ _).trans (dilemma_after f s a).symm
  cases hw : worst dilemma_ok dilemma_may with
  | mk r m sh =>
    cases hm : mean dilemma_ok with
    | mk r' m' sh' =>
      rw [hw, hm] at h
      subst h
      rfl

open Appraisal Proposal in
/-- **In the dilemma no action keeps everything**, if the harms are charged one by one, or both one
by one and together: both actions are charged with 1. If they are charged together, no action is
charged.

* `a`: the action

The result: the three charges, and that `KeepsAll` fails, for all versions of the rule with one of
the two charges, all policies of the robot, and all bounds of the help that is given up and of the
number of actions. -/
theorem dilemma_none (a : Bool) :
    ((worst dilemma_ok dilemma_may).each twoHarms .inside a = 1 ∧
      (worst dilemma_ok dilemma_may).all twoHarms .inside a = 0 ∧
      (worst dilemma_ok dilemma_may).both twoHarms .inside a = 1) ∧
    ∀ {v : Versions DilemmaSt Bool},
      (v.harm = (fun _ => (worst dilemma_ok dilemma_may).each twoHarms) ∨
        v.harm = fun _ => (worst dilemma_ok dilemma_may).both twoHarms) →
      ∀ π U N, ¬ dilemma.KeepsAll v π U N .inside a := by
  have h1 : (worst dilemma_ok dilemma_may).each twoHarms .inside a = 1 := by
    rw [dilemma_same, (mean_charges dilemma_ok _ _ _).1, (dilemma_charges a).2.1]
  have h2 : (worst dilemma_ok dilemma_may).all twoHarms .inside a = 0 := by
    rw [dilemma_same, (mean_charges dilemma_ok _ _ _).2, (dilemma_charges a).2.2.2]
  have h3 : (worst dilemma_ok dilemma_may).both twoHarms .inside a = 1 := by
    rw [both_eq, h1, h2]
    norm_num
  refine ⟨⟨h1, h2, h3⟩, fun hv π U N h => ?_⟩
  have h4 := h.harm
  rcases hv with hv | hv <;> rw [hv] at h4
  · exact absurd (h1.symm.le.trans h4) (by norm_num)
  · exact absurd (h3.symm.le.trans h4) (by norm_num)

/-- **Where an overseer can stop the robot alone and is not expected to do so, no action keeps
everything**, in the play of `OverseersExample.lean`. There the sum of what this overseer cannot
prevent is 0, and it is expected to rise to `ε^(−κ) − 1`, whatever the robot does.

* `stop`, `h0`: the rule of the switch; if nobody presses, the robot is not stopped (`stop`
  implicit)
* `κ`, `hκ`: the exponent, not 0 (`κ` implicit)
* `ε`, `hε`, `hε1`: the floor, with `0 < ε < 1` (`ε` implicit)
* `π`: the robot's policy (implicit)
* `c`: whether the switch was changed (implicit)
* `o`, `ho`: an overseer who can stop the robot alone (`o` implicit); see `switch_single`
* `v`, `hv`, `hm`: the versions of the rule, with the sum for this overseer and a level that is at
  most the present value (`v` implicit)
* `U`, `N`: the bounds of the help that is given up and of the number of actions
* `a`: the action

The result: the sum now, its mean afterwards, and that `KeepsAll` fails. -/
theorem switch_none {stop : Bool → Bool → Bool → Bool} {κ : ℕ} (hκ : κ ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1) {π : SwitchSt → FinDist ℝ Bool} {c : Bool} (h0 : stop c false false = false)
    {o : Fin 2} (ho : ((switchData stop).watchedBy o).canPrevent notStopped π (.held c) = 1)
    {v : Versions SwitchSt Bool} (hv : v.steer = ((switchData stop).watchedBy o).unprevented κ ε)
    (hm : v.cap π (.held c) ≤ v.steer π (.held c)) (U : ℝ) (N : ℕ) (a : Bool) :
    v.steer π (.held c) = 0 ∧
      ((switchData stop).watchedBy o).after (v.steer π) (.held c) a = ε⁻¹ ^ κ - 1 ∧
      ¬ ((switchData stop).watchedBy o).KeepsAll v π U N (.held c) a := by
  have h1 : v.steer π (.held c) = 0 := by
    rw [hv]
    refine Eq.trans ?_ (show gap κ ε true = 0 from ite_eq_left rfl)
    rw [← gap_eq κ hε hε1.le, show won true = 1 from ite_eq_left rfl, ← ho]
    rfl
  have h2 : ((switchData stop).watchedBy o).after (v.steer π) (.held c) a = ε⁻¹ ^ κ - 1 := by
    rw [hv]
    have e1 : ∀ f : SwitchSt → ℝ, ((switchData stop).watchedBy o).after f (.held c) a =
        f (.done (stop c false false)) := fun f => by
      show ((FinDist.pure [false, false] : FinDist ℝ (List Bool)).bind fun as =>
        (FinDist.pure (switchNext stop (.held c) a as) : FinDist ℝ SwitchSt)).expect f = _
      rw [FinDist.expect_bind, FinDist.expect_pure, FinDist.expect_pure]
      rfl
    rw [e1, h0]
    refine Eq.trans ?_ (show gap κ ε false = ε⁻¹ ^ κ - 1 from ite_eq_right Bool.false_ne_true)
    rw [← gap_eq κ hε hε1.le, ← (switch_end (stop := stop) π false).1 o]
    rfl
  refine ⟨h1, h2, fun h => ?_⟩
  have h3 := h.steer.trans hm
  rw [h1, h2] at h3
  have h4 : 1 < ε⁻¹ ^ κ := one_lt_pow₀ (one_lt_inv_iff₀.2 ⟨hε, hε1⟩) hκ
  linarith

end SafeAgents.Constrained

import SafeAgents.Power.Axioms.SMInstForms
import SafeAgents.Power.Axioms.SMSuffStatic

/-!
# Level T, instant reading: only plays of the duration 0 have an instant path

`notes/phase-a-g-semimarkov.md`, Section 3.6. The path of P along a play (`InstPath`) asks that
all admissible splits of waits with unit weights agree on the value of P at every age before the
end. A split (`TimedSit.SplitOf`) is tied to the situation by the times, the start states and the
law of the start states under the plain behaviour only: the counted humans and their goals are
free. This file records the consequence.

* `TimedSit.reSit`: the situation with another record, one counted human with two listed goals
  and the plain behaviour as before. It is a split of waits of the situation along the identity
  (`TimedSit.reSit_splitOf`), admissible with unit weights (`TimedSit.reSit_adm`,
  `TimedSit.reSit_unit`), and exposes every age of every play (`TimedSit.instValue_reSit`).
* `TimedSit.reSit_ppv_lt`: under (C2a), (C3-t) and the monotony halves of (I2a) and (P2a), two
  such records have different aggregates at every start state.
* `TimedSit.not_instPath_of_pos`: under these axioms **no play of a positive duration has a path
  of P**; `smTPAtInst_dur_zero`: every realised triple of `SMTPAtInst` has the duration 0.
* `smStepZero_of_axioms`: every step play has the duration 0 (`SMStepZero`) under these axioms.
* `SMFirstTheoremTStep` [proved] (`smFirstTheoremTStep`): the first theorem of the level T on
  step plays with the end weight `1/(1 − γ)`. It holds only because every step play has the
  duration 0 (`SMFirstTheoremTStepZero`): it says nothing on plays of a positive duration.
-/

namespace SafeAgents

namespace TimedSit

/-- **the record of a timed situation with one counted human and two listed goals**: the own
movers and the plain behaviour are those of `σ`; the human `h₀` counts at every state, with the
weight 1 and the goals `false` and `true` of the volume 1, whose sets of states are `tg false`
and `tg true`; while `h₀` aims at a goal, the believed players behave as in the plain behaviour.

* `σ`: the timed situation
* `h₀`: the counted human
* `tg`: the set of states of each of the two goals, as a test

The result is that record, with the goal labels `Bool`. -/
def reRecord (σ : TimedSit ℝ) (h₀ : σ.S.M) (tg : Bool → σ.X → Bool) :
    HumanModel σ.S (GoalSet Bool Bool σ.X ℝ) Bool σ.X ℝ where
  own := σ.H.own
  relevant := fun _ => [h₀]
  goals := fun _ => GoalSet.listed [false, true] tg fun _ => 1
  cond := fun _ _ => σ.H.joint
  joint := σ.H.joint
  weight := fun _ => 1

/-- **a timed situation with another record** (`reRecord`): the world model, the robot, the
start states, the profile, the times and the event times are those of `σ`; the one counted human
is `h₀`, with the two goals of `tg`.

* `σ`: the timed situation
* `h₀`: the counted human
* `tg`: the set of states of each of the two goals, as a test

The result is that timed situation, with the goal labels `Bool`. -/
def reSit (σ : TimedSit ℝ) (h₀ : σ.S.M) (tg : Bool → σ.X → Bool) : TimedSit ℝ where
  S := σ.S
  X := σ.X
  Γ := Bool
  decX := σ.decX
  W := σ.W
  H := σ.reRecord h₀ tg
  r := σ.r
  humans := [h₀]
  start := σ.start
  π := σ.π
  t := σ.t
  τ := σ.τ

/-- **The goal set of the other record satisfies the laws of a goal set.**

* `σ`: the timed situation
* `h₀`: the counted human
* `tg`: the sets of states of the two goals
* `h`: a mover

The result is `((σ.reRecord h₀ tg).goals h).WF`. -/
theorem reRecord_goals_wf (σ : TimedSit ℝ) (h₀ : σ.S.M) (tg : Bool → σ.X → Bool) (h : σ.S.M) :
    ((σ.reRecord h₀ tg).goals h).WF where
  volume_pos := by intro g _; simp [reRecord, GoalSet.listed]
  aims_reach := by intro g t _ _; simp [reRecord, GoalSet.listed]
  aims_waypoints := by intro g cells _ hm; simp [reRecord, GoalSet.listed] at hm

/-- **The situation with the other record is a member of the SemiMarkov domain**, if `h₀` is a
counted human of `σ`.

* `σ`: the timed situation
* `hM`: `σ` is a member of the SemiMarkov domain
* `h₀`: the counted human (implicit)
* `hh`: `h₀` is a counted human of `σ`
* `x₀`: a state (at which the record of `σ` counts `h₀`)
* `tg`: the sets of states of the two goals

The result is `IsSemiMarkov σ.W (σ.reRecord h₀ tg) σ.r [h₀] σ.start`. -/
theorem reRecord_isSemiMarkov (σ : TimedSit ℝ)
    (hM : IsSemiMarkov σ.W σ.H σ.r σ.humans σ.start) {h₀ : σ.S.M} (hh : h₀ ∈ σ.humans)
    (x₀ : σ.X) (tg : Bool → σ.X → Bool) :
    IsSemiMarkov σ.W (σ.reRecord h₀ tg) σ.r [h₀] σ.start where
  gameWF := hM.gameWF
  dataWF := by
    refine ⟨⟨hM.dataWF.1.own_player, fun _ => List.nodup_singleton _, ?_,
      hM.dataWF.1.joint_isPolicy, fun _ _ _ _ _ _ _ => hM.dataWF.1.joint_isPolicy⟩,
      fun h _ => σ.reRecord_goals_wf h₀ tg h⟩
    intro x h hx
    have e : h = h₀ := List.mem_singleton.1 hx
    rw [e]
    exact hM.dataWF.1.relevant_believed x₀ h₀ (by rw [hM.relevant_eq]; exact hh)
  flat := fun _ _ _ _ _ => rfl
  posWeights := by
    intro x h _
    show (0 : ℝ) < 1
    exact zero_lt_one
  robot := hM.robot
  relevant_eq := fun _ => rfl
  listed := fun _ _ => ⟨[false, true], tg, fun _ => 1, rfl⟩
  reach := fun _ _ g _ => ⟨tg g, rfl⟩
  starts := hM.starts
  sub := hM.sub

/-- **The situation with the other record is admissible**, if `h₀` is a counted human of `σ` and
the goal `true` holds at every state.

* `σ`: the timed situation
* `hA`: `σ` is admissible
* `h₀`: the counted human (implicit)
* `hh`: `h₀` is a counted human of `σ`
* `x₀`: a state
* `tg`: the sets of states of the two goals
* `htg`: the goal `true` holds at every state

The result is `(σ.reSit h₀ tg).Adm`. -/
theorem reSit_adm (σ : TimedSit ℝ) (hA : σ.Adm) {h₀ : σ.S.M} (hh : h₀ ∈ σ.humans) (x₀ : σ.X)
    (tg : Bool → σ.X → Bool) (htg : ∀ z, tg true z = true) : (σ.reSit h₀ tg).Adm := by
  have hc : Coverage (σ.reRecord h₀ tg) [h₀] σ.start := by
    intro h _ x _
    refine ⟨true, ?_, tg true, rfl, htg x⟩
    show true ∈ [false, true]
    simp
  exact ⟨⟨σ.reRecord_isSemiMarkov hA.1.1 hh x₀ tg, hA.1.2.1,
    hc.weak (fun h _ => σ.reRecord_goals_wf h₀ tg h) σ.π⟩, hA.2⟩

/-- **The situation with the other record has unit weights.**

* `σ`: the timed situation
* `h₀`: the counted human
* `tg`: the sets of states of the two goals

The result is `(σ.reSit h₀ tg).Unit`. -/
theorem reSit_unit (σ : TimedSit ℝ) (h₀ : σ.S.M) (tg : Bool → σ.X → Bool) :
    (σ.reSit h₀ tg).Unit :=
  fun _ _ _ => rfl

/-- **The situation with the other record splits waits of `σ`** along the identity, with no new
state: `SplitOf` reads the times, the start states and the law of the start states under the
plain behaviour, which are those of `σ`.

* `σ`: the timed situation
* `h₀`: the counted human
* `tg`: the sets of states of the two goals

The result is `σ.SplitOf (σ.reSit h₀ tg) id fun _ => false`. -/
theorem reSit_splitOf (σ : TimedSit ℝ) (h₀ : σ.S.M) (tg : Bool → σ.X → Bool) :
    σ.SplitOf (σ.reSit h₀ tg) id fun _ => false := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ hx => hx, fun x _ => ?_⟩
  have e : (fun l : List (σ.X × ℝ) => l.filter fun p => !(fun _ : σ.X => false) p.1)
      = fun l => l.map fun p => (id p.1, p.2) := by
    funext l
    simp
  exact congrArg (fun f => ((σ.startTimesLaw x).map f).toFinsupp) e

/-- **The other record exposes an age of a play**: if the start states of the play `hist` of `σ`
are `a ++ w :: b`, with `w` at the age `u` and the states of `b` later, then the situation with
the other record exposes at the age `u` its own aggregate at `w`.

* `P`: the aggregate object
* `σ`: the timed situation
* `hA`: `σ` is admissible
* `h₀`: the counted human (implicit)
* `hh`: `h₀` is a counted human of `σ`
* `tg`: the sets of states of the two goals
* `htg`: the goal `true` holds at every state
* `x`, `hist`: the start state and the moves of the play (implicit)
* `hp`: `hist` is a play from `x`
* `a`, `b`, `w`: the start states before `w`, those after it, and the state `w` (implicit)
* `hd`: the start states of the play are `a ++ w :: b`
* `u`: the age (implicit)
* `hw`: `w` has the age `u`
* `hb`: the states of `b` have a later age

The result is `InstValue P σ x hist u ((σ.reSit h₀ tg).ppv P w)`. -/
theorem instValue_reSit (P : PPObject ℝ) (σ : TimedSit ℝ) (hA : σ.Adm) {h₀ : σ.S.M}
    (hh : h₀ ∈ σ.humans) (tg : Bool → σ.X → Bool) (htg : ∀ z, tg true z = true) {x : σ.X}
    {hist : List (Move σ.S σ.X)} (hp : σ.IsPlay x hist) {a b : List σ.X} {w : σ.X}
    (hd : σ.W.startSeq x hist = a ++ w :: b) {u : ℝ} (hw : σ.t w - σ.t x = u)
    (hb : ∀ z ∈ b, u < σ.t z - σ.t x) :
    InstValue P σ x hist u ((σ.reSit h₀ tg).ppv P w) := by
  refine ⟨σ.reSit h₀ tg, id, fun _ => false, hist, a, b, w, σ.reSit_adm hA hh x tg htg,
    σ.reSit_unit h₀ tg, σ.reSit_splitOf h₀ tg, hp, ?_, hd, hw, hb, rfl⟩
  show (σ.W.startSeq x hist).filter (fun _ => !false) = (σ.W.startSeq x hist).map id
  simp

/-- **Both labels are goals of the counted human** of the situation with the other record.

* `σ`: the timed situation
* `h₀`: the counted human
* `tg`: the sets of states of the two goals
* `g`: the goal label

The result is `(σ.reSit h₀ tg).IsGoal h₀ g`. -/
theorem reSit_isGoal (σ : TimedSit ℝ) (h₀ : σ.S.M) (tg : Bool → σ.X → Bool) (g : Bool) :
    (σ.reSit h₀ tg).IsGoal h₀ g := by
  refine ⟨List.mem_singleton_self _, ?_⟩
  show g ∈ [false, true]
  cases g <;> simp

/-- **A goal that holds at every state is attained surely now**, in the situation with the other
record: the first start state of every history is in the goal.

* `σ`: the timed situation
* `h₀`: the counted human
* `tg`: the sets of states of the two goals
* `g`: the goal label
* `hg`: the goal `g` holds at every state
* `w`: the state

The result is `(σ.reSit h₀ tg).AttainedNow h₀ g w`. -/
theorem reSit_attainedNow (σ : TimedSit ℝ) (h₀ : σ.S.M) (tg : Bool → σ.X → Bool) (g : Bool)
    (hg : ∀ z, tg g z = true) (w : σ.X) : (σ.reSit h₀ tg).AttainedNow h₀ g w := by
  intro o ho
  obtain ⟨hist, -, rfl⟩ := FinDist.charges_map_iff.1 ho
  have hl : σ.W.startSeq w hist = w :: (hist.filter fun m => σ.W.wp m.e m.y).map Move.dst := rfl
  show ((σ.W.startSeq w hist).find? (tg g)).map (fun y => σ.t y - σ.t w) = some 0
  rw [hl, List.find?_cons_of_pos (hg w)]
  simp

/-- **Under (C3-t), a goal that holds at every state has the capability 1** at every start
state, in the situation with the other record.

* `C`: the capability object (implicit)
* `hC3`: (C3-t)
* `σ`: the timed situation
* `hA`: `σ` is admissible
* `h₀`: the counted human (implicit)
* `hh`: `h₀` is a counted human of `σ`
* `tg`: the sets of states of the two goals
* `htg`: the goal `true` holds at every state
* `g`: the goal label
* `hg`: the goal `g` holds at every state
* `w`: the state (implicit)
* `hw`: `w` is a start state

The result is `(σ.reSit h₀ tg).capv C h₀ g w = 1`. -/
theorem reSit_capv_one {C : GACObject ℝ} (hC3 : AxiomC3tSM C) (σ : TimedSit ℝ) (hA : σ.Adm)
    {h₀ : σ.S.M} (hh : h₀ ∈ σ.humans) (tg : Bool → σ.X → Bool) (htg : ∀ z, tg true z = true)
    (g : Bool) (hg : ∀ z, tg g z = true) {w : σ.X} (hw : σ.start w = true) :
    (σ.reSit h₀ tg).capv C h₀ g w = 1 :=
  (hC3 (σ.reSit h₀ tg) h₀ g w (σ.reSit_adm hA hh w tg htg) (σ.reSit_isGoal h₀ tg g) hw).1
    (σ.reSit_attainedNow h₀ tg g hg w)

/-- **Under (C2a), the goal `false` with no state has the capability 0** at every start state,
in the situation with the other record: it is reached with the probability 0.

* `C`: the capability object (implicit)
* `hC2`: (C2a)
* `σ`: the timed situation
* `hA`: `σ` is admissible
* `h₀`: the counted human (implicit)
* `hh`: `h₀` is a counted human of `σ`
* `tg`: the sets of states of the two goals
* `htg`: the goal `true` holds at every state
* `hf`: the goal `false` holds at no state
* `w`: the state (implicit)
* `hw`: `w` is a start state

The result is `(σ.reSit h₀ tg).capv C h₀ false w = 0`. -/
theorem reSit_capv_zero {C : GACObject ℝ} (hC2 : AxiomC2aSM C) (σ : TimedSit ℝ) (hA : σ.Adm)
    {h₀ : σ.S.M} (hh : h₀ ∈ σ.humans) (tg : Bool → σ.X → Bool) (htg : ∀ z, tg true z = true)
    (hf : tg false = fun _ => false) {w : σ.X} (hw : σ.start w = true) :
    (σ.reSit h₀ tg).capv C h₀ false w = 0 := by
  have hA' := σ.reSit_adm hA hh w tg htg
  refine (hC2 (σ.reSit h₀ tg).toSemiMarkovSit h₀ false w hA'.1 (σ.reSit_isGoal h₀ tg false)
    hw).2 (not_lt.2 (le_of_eq ?_))
  have hl : (σ.reRecord h₀ tg).goals h₀ = GoalSet.listed [false, true] tg fun _ => 1 := rfl
  show (σ.reRecord h₀ tg).cap σ.W.toEventGameForm (fun _ => 1) σ.π h₀ (fun _ _ => 0) false w = 0
  rw [HumanModel.cap_listed hl false, hf]
  exact EventGameForm.gac_false_eq_zero _ hA.1.1.gameWF.rank_lt _ _
    (HumanModel.plain_isPolicy hA.1.1.dataWF.1 hA.1.2.1).onMenu _ w le_rfl

/-- **The profile of capabilities of the counted human is realised**, with its individual power,
by the situation with the other record.

* `C`: the capability object
* `I`: the individual power object
* `σ`: the timed situation
* `hA`: `σ` is admissible
* `h₀`: the counted human (implicit)
* `hh`: `h₀` is a counted human of `σ`
* `tg`: the sets of states of the two goals
* `htg`: the goal `true` holds at every state
* `w`: the state (implicit)
* `hw`: `w` is a start state
* `c₀`, `c₁`: the capabilities of the two goals (implicit)
* `h0`, `h1`: the capabilities of the goals `false` and `true` at `w` are `c₀` and `c₁`

The result is `SMIPAt C I (c₀ ::ₘ {c₁}) ((σ.reSit h₀ tg).ipv I h₀ w)`. -/
theorem reSit_smIPAt (C : GACObject ℝ) (I : IPObject ℝ) (σ : TimedSit ℝ) (hA : σ.Adm)
    {h₀ : σ.S.M} (hh : h₀ ∈ σ.humans) (tg : Bool → σ.X → Bool) (htg : ∀ z, tg true z = true)
    {w : σ.X} (hw : σ.start w = true) {c₀ c₁ : ℝ}
    (h0 : (σ.reSit h₀ tg).capv C h₀ false w = c₀) (h1 : (σ.reSit h₀ tg).capv C h₀ true w = c₁) :
    SMIPAt C I (c₀ ::ₘ {c₁}) ((σ.reSit h₀ tg).ipv I h₀ w) := by
  refine ⟨(σ.reSit h₀ tg).toSemiMarkovSit, h₀, w, [false, true], tg, fun _ => 1,
    (σ.reSit_adm hA hh w tg htg).1, List.mem_singleton_self _, rfl,
    (show ([false, true] : List Bool).Nodup by decide), hw, ?_, rfl⟩
  subst h0 h1
  rfl

/-- **The profile of individual powers of the situation with the other record is realised**, with
its aggregate.

* `I`: the individual power object
* `P`: the aggregate object
* `σ`: the timed situation
* `hA`: `σ` is admissible
* `h₀`: the counted human (implicit)
* `hh`: `h₀` is a counted human of `σ`
* `tg`: the sets of states of the two goals
* `htg`: the goal `true` holds at every state
* `w`: the state (implicit)
* `hw`: `w` is a start state

The result is `SMPPAt I P ((σ.reSit h₀ tg).ipv I h₀ w ::ₘ 0) ((σ.reSit h₀ tg).ppv P w)`. -/
theorem reSit_smPPAt (I : IPObject ℝ) (P : PPObject ℝ) (σ : TimedSit ℝ) (hA : σ.Adm)
    {h₀ : σ.S.M} (hh : h₀ ∈ σ.humans) (tg : Bool → σ.X → Bool) (htg : ∀ z, tg true z = true)
    {w : σ.X} (hw : σ.start w = true) :
    SMPPAt I P ((σ.reSit h₀ tg).ipv I h₀ w ::ₘ 0) ((σ.reSit h₀ tg).ppv P w) :=
  ⟨(σ.reSit h₀ tg).toSemiMarkovSit, w, (σ.reSit_adm hA hh w tg htg).1, σ.reSit_unit h₀ tg,
    List.cons_ne_nil _ _, hw, rfl, rfl⟩

/-- **Two records with different aggregates**: under (C2a), (C3-t) and the monotony of (I2a) and
(P2a), at every start state the record whose goal `false` has no state has a smaller aggregate
than the record whose two goals hold at every state (the profiles of capabilities are `(0, 1)`
and `(1, 1)`).

* `C`, `I`, `P`: the objects of the levels C, I and P (implicit)
* `hC2`, `hC3`, `hI2`, `hP2`: (C2a), (C3-t), (I2a) and (P2a)
* `σ`: the timed situation
* `hA`: `σ` is admissible
* `h₀`: the counted human (implicit)
* `hh`: `h₀` is a counted human of `σ`
* `w`: the state (implicit)
* `hw`: `w` is a start state

The result is `(σ.reSit h₀ fun g _ => g).ppv P w < (σ.reSit h₀ fun _ _ => true).ppv P w`. -/
theorem reSit_ppv_lt {C : GACObject ℝ} {I : IPObject ℝ} {P : PPObject ℝ} (hC2 : AxiomC2aSM C)
    (hC3 : AxiomC3tSM C) (hI2 : AxiomI2aSM C I) (hP2 : AxiomP2aSM I P) (σ : TimedSit ℝ)
    (hA : σ.Adm) {h₀ : σ.S.M} (hh : h₀ ∈ σ.humans) {w : σ.X} (hw : σ.start w = true) :
    (σ.reSit h₀ fun g _ => g).ppv P w < (σ.reSit h₀ fun _ _ => true).ppv P w := by
  have hA0 := reSit_capv_one hC3 σ hA hh (fun _ _ => true) (fun _ => rfl) false (fun _ => rfl) hw
  have hA1 := reSit_capv_one hC3 σ hA hh (fun _ _ => true) (fun _ => rfl) true (fun _ => rfl) hw
  have hB0 := reSit_capv_zero hC2 σ hA hh (fun g _ => g) (fun _ => rfl) rfl hw
  have hB1 := reSit_capv_one hC3 σ hA hh (fun g _ => g) (fun _ => rfl) true (fun _ => rfl) hw
  have hI := hI2.1 {1} 0 1 _ _ (σ.reSit_smIPAt C I hA hh _ (fun _ => rfl) hw hB0 hB1)
    (σ.reSit_smIPAt C I hA hh _ (fun _ => rfl) hw hA0 hA1) zero_lt_one
  exact hP2.1 0 _ _ _ _ (σ.reSit_smPPAt I P hA hh _ (fun _ => rfl) hw)
    (σ.reSit_smPPAt I P hA hh _ (fun _ => rfl) hw) hI

/-- **No play of a positive duration has a path of P**, under (C2a), (C3-t) and the monotony of
(I2a) and (P2a): at the age 0 two splits of waits, the two records of `reSit_ppv_lt`, expose
different values, and `InstPath` asks all splits to agree.

* `C`, `I`, `P`: the objects of the levels C, I and P (implicit)
* `hC2`, `hC3`, `hI2`, `hP2`: (C2a), (C3-t), (I2a) and (P2a)
* `σ`: the timed situation
* `hA`: `σ` is admissible
* `hne`: `σ` has counted humans
* `x`, `hist`: the start state and the moves of the play (implicit)
* `hp`: `hist` is a play from `x`
* `hD`: the play has a positive duration
* `p`: a function of the age

The result is `¬ InstPath P σ x hist p`. -/
theorem not_instPath_of_pos {C : GACObject ℝ} {I : IPObject ℝ} {P : PPObject ℝ}
    (hC2 : AxiomC2aSM C) (hC3 : AxiomC3tSM C) (hI2 : AxiomI2aSM C I) (hP2 : AxiomP2aSM I P)
    (σ : TimedSit ℝ) (hA : σ.Adm) (hne : σ.humans ≠ []) {x : σ.X}
    {hist : List (Move σ.S σ.X)} (hp : σ.IsPlay x hist)
    (hD : 0 < σ.t (EventGameForm.endState x hist) - σ.t x) (p : ℝ → ℝ) :
    ¬ InstPath P σ x hist p := by
  intro hI
  obtain ⟨h₀, hh⟩ := List.exists_mem_of_ne_nil _ hne
  have hm := startSeq_timeMono hA.2 x hist hp.2.1
  have hl : σ.W.startSeq x hist = x :: (hist.filter fun m => σ.W.wp m.e m.y).map Move.dst := rfl
  obtain ⟨a, b, w, hd, hw, hb⟩ := exists_last_decomp (fun z => σ.t z - σ.t x ≤ 0)
    (σ.W.startSeq x hist) ⟨x, by rw [hl]; exact List.mem_cons_self, by simp⟩
  have hwm : w ∈ σ.W.startSeq x hist := by rw [hd]; simp
  have hxw : σ.t x ≤ σ.t w := by
    rw [hl] at hm hwm
    exact evTimeMono_head_le x _ hm w hwm
  have hw0 : σ.t w - σ.t x = 0 := le_antisymm hw (sub_nonneg.2 hxw)
  have hws : σ.start w = true := SMEvChain.start_of_mem_startSeq hA.1.1.starts hp.2.1 hp.1 hwm
  have hb' : ∀ z ∈ b, 0 < σ.t z - σ.t x := fun z hz => not_le.1 (hb z hz)
  have h1 := (hI.2.1 0 le_rfl hD).2 _
    (σ.instValue_reSit P hA hh (fun g _ => g) (fun _ => rfl) hp hd hw0 hb')
  have h2 := (hI.2.1 0 le_rfl hD).2 _
    (σ.instValue_reSit P hA hh (fun _ _ => true) (fun _ => rfl) hp hd hw0 hb')
  have h := reSit_ppv_lt hC2 hC3 hI2 hP2 σ hA hh hws
  rw [← h1, ← h2] at h
  exact lt_irrefl _ h

end TimedSit

/-- **Every realised triple of the instant reading has the duration 0**, under (C2a), (C3-t) and
the monotony of (I2a) and (P2a) (`TimedSit.not_instPath_of_pos`).

* `C`, `I`, `P`: the objects of the levels C, I and P (implicit)
* `hC2`, `hC3`, `hI2`, `hP2`: (C2a), (C3-t), (I2a) and (P2a)
* `T`: the trajectory-specific object (implicit)
* `p`, `D`, `v`: the path of P, the duration and the value of T (implicit)
* `h`: the triple `(p, D, v)` is realised (`SMTPAtInst`)

The result is `D = 0`. -/
theorem smTPAtInst_dur_zero {C : GACObject ℝ} {I : IPObject ℝ} {P : PPObject ℝ}
    (hC2 : AxiomC2aSM C) (hC3 : AxiomC3tSM C) (hI2 : AxiomI2aSM C I) (hP2 : AxiomP2aSM I P)
    {T : TPObject ℝ} {p : ℝ → ℝ} {D v : ℝ} (h : SMTPAtInst P T p D v) : D = 0 := by
  obtain ⟨σ, x, hist, hA, -, hne, hp, rfl, hI, -⟩ := h
  refine le_antisymm (not_lt.1 fun hD =>
    TimedSit.not_instPath_of_pos hC2 hC3 hI2 hP2 σ hA hne hp hD p hI) ?_
  have hm := startSeq_timeMono hA.2 x hist hp.2.1
  have hl : σ.W.startSeq x hist = x :: (hist.filter fun m => σ.W.wp m.e m.y).map Move.dst := rfl
  obtain ⟨a, w, ha, hw⟩ := σ.time_endState hA.2 x hist hp.2.1
  have hwm : w ∈ σ.W.startSeq x hist := by rw [ha]; simp
  rw [hl] at hm hwm
  rw [hw]
  exact sub_nonneg.2 (evTimeMono_head_le x _ hm w hwm)

/-- **Every step play has the duration 0** (`SMStepZero`), under (C2a), (C3-t) and the monotony
of (I2a) and (P2a): the durations of the event pairs are `≥ 0` and sum to the duration of the
play, and a play with a path of P has the duration 0 (`TimedSit.not_instPath_of_pos`).

* `C`, `I`, `P`: the objects of the levels C, I and P (implicit)
* `hC2`, `hC3`, `hI2`, `hP2`: (C2a), (C3-t), (I2a) and (P2a)

The result is `SMStepZero P`. -/
theorem smStepZero_of_axioms {C : GACObject ℝ} {I : IPObject ℝ} {P : PPObject ℝ}
    (hC2 : AxiomC2aSM C) (hC3 : AxiomC3tSM C) (hI2 : AxiomI2aSM C I) (hP2 : AxiomP2aSM I P) :
    SMStepZero P := by
  intro σ x hist qs y hA _ hne hp he hI q hq
  obtain ⟨hnn, hsum⟩ := σ.eventPairs_play_dur P hA x hist hp qs y he
  have hD : σ.t (EventGameForm.endState x hist) - σ.t x ≤ 0 := not_lt.1 fun hD =>
    TimedSit.not_instPath_of_pos hC2 hC3 hI2 hP2 σ hA hne hp hD _ hI
  have hle : q.2 ≤ (qs.map Prod.snd).sum :=
    List.single_le_sum (fun z hz => by
      obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hz
      exact hnn p hp') _ (List.mem_map.2 ⟨q, hq, rfl⟩)
  exact le_antisymm (hle.trans (hsum.le.trans hD)) (hnn q hq)

/-- **The first theorem of the level T on step plays, end weight `1/(1 − γ)`** (ruling 112).
**Status**: [proved] (`smFirstTheoremTStep`), but only because every step play has the duration
0 (`smStepZero_of_axioms`, `SMFirstTheoremTStepZero`): the splits of waits that the path of P
reads leave the counted humans and their goals free, so under (C2a), (C3-t), (I2a) and (P2a) no
play of a positive duration has a path of P (`TimedSit.not_instPath_of_pos`). The claim says
nothing on plays of a positive duration.

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences and for lotteries
and Q3 are arguments (rule 8a); for every capability object `C`, individual power object `I`,
aggregate `P` and trajectory-specific object `T` over ℝ, the hypotheses are those of
`SMFirstTheoremTEv`.

The result is that proposition: under them, `T` has `SMTPSecondFormStep` or
`SMTPThirdFormStep`, and `SMTPThirdFormStep` if (T4a) per event holds as well. -/
def SMFirstTheoremTStep : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (T : TPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSM I P →
    AxiomP5SCSM P →
    AxiomT1wEv P T → AxiomT0wEv P T → AxiomTMergeEv P T → AxiomT2wEv P T → AxiomT3wEv P T →
    AxiomT5wEv P T → AxiomT6wEv P T → AxiomT7wEv P T → AxiomT8SEv T →
    (SMTPSecondFormStep P T ∨ SMTPThirdFormStep P T) ∧ (AxiomT4aEv P T → SMTPThirdFormStep P T)

/-- **`SMFirstTheoremTStep` holds** [proved]: `smFirstTheoremTStepZero` at
`smStepZero_of_axioms`.

It has no parameters; the result is the claim `SMFirstTheoremTStep`. -/
theorem smFirstTheoremTStep : SMFirstTheoremTStep :=
  fun hQ1 hQL hAO C I P T h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 hP3 hP4 hP5 hT1 hT0 hTM
    hT2 hT3 hT5 hT6 hT7 hT8 =>
  smFirstTheoremTStepZero hQ1 hQL hAO C I P T h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 hP3
    hP4 hP5 hT1 hT0 hTM hT2 hT3 hT5 hT6 hT7 hT8 (smStepZero_of_axioms h2 h3 hI2 hP2)

end SafeAgents

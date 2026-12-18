import SafeAgents.Power.Axioms.SMFirstIPPow
import SafeAgents.Power.Axioms.TickFirstGACGadgets

/-!
# The zero individual power on the Tick domain

The counter-model of `SMFirstIPPow.lean` on the Tick domain: the zero individual power
`SMLeak.zeroI` has the sum form (A-I) of the Tick domain (`TickIPSumForm`) with the inner function
`SMLeak.negSq` and the outer function `SMLeak.posPart`, for every capability object
(`SMLeak.tickIPSumForm_zeroI`), and meets (I6a) on the Tick domain emptily
(`SMLeak.axiomI6aTick_zeroI`).  A gadget of the Tick domain with the one goal `later`
(`SMLeak.tickSit`, the chain gadget of `TickFirstGACGadgets.lean` with one branch of length 0 and
another record) realises the profile `{1}` for `levelCEndGAC 1` (`SMLeak.tick_realise_one`).
-/

namespace SafeAgents

namespace SMLeak

open SMGadget (sig Mv Gl)

/-! ### The zero power on the Tick domain -/

/-- **The zero power has the sum form on the Tick domain** with the inner function `negSq` and
the outer function `posPart`, for every capability object: a sum of values of `negSq` is not
positive.

* `C`: the capability object

The result is `TickIPSumForm C zeroI negSq posPart`. -/
theorem tickIPSumForm_zeroI (C : GACObject ℝ) : TickIPSumForm C zeroI negSq posPart := by
  obtain ⟨h1, h2, h3, h4, -⟩ := smIPSumForm_zeroI C
  refine ⟨h1, h2, h3, h4, ?_⟩
  rintro m v ⟨σ, h, x, goals, tg, vol, -, -, -, -, -, -, rfl⟩
  have hs : (m.map negSq).sum ≤ 0 := by
    have := Multiset.sum_map_le_sum_map (s := m) negSq (fun _ => (0 : ℝ))
      fun a _ => neg_nonpos.2 (sq_nonneg (a - a ^ 2))
    simpa using this
  exact (max_eq_right hs).symm

/-- **(I6a) holds for the zero power on the Tick domain**, for every capability object: its
premise compares two powers strictly, which are both 0.

* `C`: the capability object

The result is `AxiomI6aTick C zeroI`. -/
theorem axiomI6aTick_zeroI (C : GACObject ℝ) : AxiomI6aTick C zeroI := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlt
  exact (lt_irrefl (0 : ℝ) hlt).elim

/-! ### A gadget of the Tick domain with one goal -/

/-- the states of the chain gadgets with one branch -/
local notation "TSt" => TickGadget.St Unit

/-- the state `root` of the chain gadgets with one branch -/
local notation "troot" => (TickGadget.St.root : TickGadget.St Unit)

/-- **The specification of the Tick gadget with one goal**: one branch, of probability 1, with a
chain of length 0 and the goal at its end for sure.

It has no parameters; the result is the specification. -/
def tickSpec : TickGadget.Spec Unit := ⟨fun _ => 1, fun _ => 0, fun _ => 1⟩

/-- The specification `tickSpec` meets the laws of a specification.

It has no parameters; the result is `tickSpec.WF`. -/
theorem tickSpec_wf : tickSpec.WF :=
  ⟨fun _ => zero_le_one, by simp [tickSpec], fun _ => zero_le_one, fun _ => le_rfl⟩

/-- the world model of the chain gadget of `tickSpec` -/
local notation "TW" => TickGadget.world tickSpec

/-- **The record of the Tick gadget with one goal**: as `TickGadget.record`, with the one listed
goal `later` (every state but `root`) of the volume 1.

It has no parameters; the result is the record over ℝ. -/
noncomputable def tickRecord : HumanModel sig (GoalSet Gl Gl (TSt) ℝ) Gl (TSt) ℝ where
  own := fun i => decide (i = Mv.robot)
  relevant := fun _ => [Mv.human]
  goals := fun _ => GoalSet.listed [Gl.later] TickGadget.target fun _ => 1
  cond := fun _ _ _ _ => FinDist.zero
  joint := fun _ _ => FinDist.zero
  weight := fun _ => 1

/-- **The Tick gadget with one goal as a situation of the Tick domain**: the world model of
`tickSpec`, the record `tickRecord`; every state is a start state; the profile plays `()`.

It has no parameters; the result is the situation over ℝ. -/
@[reducible] noncomputable def tickSit : TickSit ℝ where
  S := sig
  X := TSt
  Γ := Gl
  decX := inferInstance
  W := TW
  H := tickRecord
  r := Mv.robot
  humans := [Mv.human]
  start := fun _ => true
  t := tickSpec.time
  τ := tickSpec.etime
  π := fun _ _ => FinDist.pure ()

/-- The record `tickRecord` is well formed.

It has no parameters; the result is `tickRecord.WF (TW).toEventGameForm
GoalSet.toGoalFamily`. -/
theorem tickRecord_wf : tickRecord.WF (TW).toEventGameForm GoalSet.toGoalFamily where
  own_player := by intro i hi; cases i <;> simp_all [tickRecord, sig]
  relevant_nodup := by intro _; simp [tickRecord]
  relevant_believed := by
    intro _ i hi
    simp [tickRecord] at hi
    subst hi
    simp [believed, tickRecord, sig]
  joint_isPolicy := by
    refine ⟨fun e he => ?_, fun s p _ hg => ?_⟩
    · simp [believed, tickRecord, sig] at he
    · simp [believed, tickRecord, sig] at hg
  cond_isPolicy := by
    intro _ _ _ _ _ _ _
    refine ⟨fun e he => ?_, fun s p _ hg => ?_⟩
    · simp [believed, tickRecord, sig] at he
    · simp [believed, tickRecord, sig] at hg

/-- The goal sets of every mover of `tickRecord` are well formed.

* `h`: the mover

The result is `(tickRecord.goals h).WF`. -/
theorem tickRecord_goals_wf (h : Mv) : (tickRecord.goals h).WF where
  volume_pos := by intro _ _; simp [tickRecord, GoalSet.listed]
  aims_reach := by intro _ _ _ _; simp [tickRecord, GoalSet.listed]
  aims_waypoints := by intro _ _ _ hm; simp [tickRecord, GoalSet.listed] at hm

/-- The Tick gadget with one goal meets the clauses of the Tick domain: the clauses on the world
model, the start states and the times are those of the chain gadget (`TickGadget.isTick`).

It has no parameters; the result is `IsTick` of the parts of `tickSit`. -/
theorem tickSit_isTick :
    IsTick tickSit.W tickSit.H tickSit.r tickSit.humans tickSit.start tickSit.t tickSit.τ :=
  have h := TickGadget.isTick tickSpec_wf
  { gameWF := h.gameWF
    dataWF := ⟨tickRecord_wf, fun h _ => tickRecord_goals_wf h⟩
    flat := by intro _ h hh g _; simp [tickSit, tickRecord, GoalSet.listed]
    unitWeights := by intro _ _ _; simp [tickSit, tickRecord]
    robot := by intro i; cases i <;> simp [tickSit, tickRecord]
    relevant_eq := by intro _; rfl
    listed := by intro h _; exact ⟨_, _, _, rfl⟩
    reach := by intro h _ g _; exact ⟨_, rfl⟩
    starts := h.starts
    time := h.time
    unit := h.unit
    sub := h.sub
    events := h.events }

/-- The capability of `tickRecord` is the goal-attainment capability under `TickGadget.pol`.

* `w`: the weights of the moves
* `h`: the mover
* `cont`: the continuation values
* `g`: the goal
* `x`: the state

The result is the equality of `tickSit.H.cap` with `gac` of `TickGadget.target g`. -/
theorem tickSit_cap_eq (w : Move sig (TSt) → ℝ) (h : Mv) (cont : TSt → ℕ → ℝ) (g : Gl)
    (x : TSt) :
    tickSit.H.cap tickSit.W.toEventGameForm w tickSit.π h cont g x =
      (TW).gac w TickGadget.pol (TickGadget.target g) (fun y => cont y 0) x := rfl

/-- **The capability of `later` at `root`** with the weight `w` of the moves: the one move from
`root` hits `later`.

* `w`: the weight of the moves
* `h`: the mover

The result is that the capability is `w (mRoot () 0)`. -/
theorem tickSit_cap_root (w : Move sig (TSt) → ℝ) (h : Mv) :
    tickSit.H.cap tickSit.W.toEventGameForm w tickSit.π h (fun _ _ => 0) Gl.later troot =
      w (TickGadget.mRoot () 0) := by
  rw [tickSit_cap_eq, EventGameForm.gac]
  simp only [TickGadget.target, Bool.false_eq_true, ↓reduceIte]
  rw [EventGameForm.gacBelow_eq _ (TickGadget.rankLaw tickSpec) _ TickGadget.pol
      (TickGadget.pol_onMenu tickSpec), EventGameForm.moveLawAt, FinDist.expect_reweight,
    TickGadget.expect_moveLaw_root]
  have hT : (TW).isTerminal troot = false := rfl
  have hH : ∀ j, (TW).hit (TickGadget.target Gl.later)
      (TickGadget.mRoot j (tickSpec.k j)) = true := fun _ => rfl
  simp only [hT, hH, Bool.false_eq_true, ↓reduceIte, smul_eq_mul, mul_one, zero_add]
  simp [tickSpec]

/-- **Weak coverage in the Tick gadget with one goal**: the goal `later` has the capability 1
with the weight 1 at `root`, and holds elsewhere.

It has no parameters; the result is `WeakCoverage` of `tickSit` at its start states. -/
theorem tickSit_weakCoverage :
    WeakCoverage tickSit.W tickSit.H tickSit.π tickSit.humans tickSit.start := by
  intro h _ x _
  refine ⟨Gl.later, List.mem_singleton_self _, ?_⟩
  cases x with
  | root => rw [tickSit_cap_root]; exact one_pos
  | node j n => rw [tickSit_cap_eq, EventGameForm.gac]; simp [TickGadget.target]
  | goal j => rw [tickSit_cap_eq, EventGameForm.gac]; simp [TickGadget.target]
  | dead j => rw [tickSit_cap_eq, EventGameForm.gac]; simp [TickGadget.target]

/-- **The Tick gadget with one goal is admissible**.

It has no parameters; the result is `tickSit.Adm`. -/
theorem tickSit_adm : tickSit.Adm :=
  ⟨tickSit_isTick, TickGadget.isPolicy tickSpec, tickSit_weakCoverage⟩

/-- **The capability of `levelCEndGAC 1` for `later` at `root` is 1**: the one move from `root`
takes no time.

It has no parameters; the result is `tickSit.capv (levelCEndGAC 1) human later root = 1`. -/
theorem tickSit_capv : tickSit.capv (levelCEndGAC 1) Mv.human Gl.later troot = 1 := by
  have hx : ¬ ∃ m, (TW).IsMove m ∧ (TW).wp m.e m.y = false ∧
      m.dst = troot := by
    rintro ⟨m, -, hw, -⟩
    simp [TickGadget.world] at hw
  simp only [TickSit.capv, levelCEndGAC, hx, ↓reduceIte]
  rw [tickSit_cap_root]
  simp [levelCEndWeight, TickGadget.world, levelCEnd_discount_fixed, expFactor, TickGadget.mRoot,
    TickGadget.Spec.time, tickSpec]

/-- **The Tick gadget with one goal realises the profile `{1}`** for `levelCEndGAC 1`.

* `I`: the individual power object

The result is `∃ v, TickIPAt (levelCEndGAC 1) I {1} v`. -/
theorem tick_realise_one (I : IPObject ℝ) : ∃ v, TickIPAt (levelCEndGAC 1) I {1} v :=
  ⟨_, tickSit, Mv.human, troot, [Gl.later], TickGadget.target, fun _ => 1, tickSit_adm,
    List.mem_singleton_self _, rfl, List.nodup_singleton _, rfl,
    by rw [List.map_singleton, tickSit_capv]; rfl, rfl⟩

end SMLeak

end SafeAgents

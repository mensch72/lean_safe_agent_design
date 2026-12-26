import SafeAgents.Power.Axioms.Bases
import SafeAgents.Power.Axioms.BasesMin
import SafeAgents.Power.Axioms.C
import SafeAgents.Power.Axioms.I
import SafeAgents.Power.Axioms.T
import Trial.Power.Operations

/-!
# Trial: The least capability state by state is not a lower bound for every policy: an example

Phase A, step 1 (`notes/phase-a-move.md`) moved the definitions and the proved theorems of this
file, unchanged, to `SafeAgents/Power/Axioms/Bases.lean`. What stays here: the comparison of the
state-wise minimum with a profile, which is false as it was stated (`not_gacMinOver_le_profile`,
with its counter-model `domQBMinCounter`); its repair is proved in
`SafeAgents/Power/Axioms/BasesMin.lean` (`gacMinOver_le_profile_same`).

The specification is `notes/robot-policy-bases.md`.  A *basis* fixes the behaviour of the AI
players under which a value is computed: the planned policy itself (the EMPO paper's basis), a
reference policy (passive), the worst case (adversarial), or the planned policy left for a fixed
alternative at most once and for good, with a probability per unit of time (switching).

* **Bases that are maps** are operations on objects (`RoundGACObject.planned`, `.passive`,
  `.switching`; `RoundLBasis.planned`, `.passive`, `.switching`), so every reading of part (e)
  can be asked of the candidate they give.  Most readings compare the values with laws under the
  planned policy, so the candidate of another basis can fail them.
* **Bases that are worst cases** are named properties relating two objects: `B` is adversarial
  for `C` if it takes the least value wherever one exists (`RoundGACObject.IsAdversarialOf`,
  `.IsSwitchEvilOf`, `RoundLPObject.IsAdversarialOf`, `GACObject.IsAdversarialOf`).  Over a
  generic ordered field a least value over randomised policies need not exist; the forms over a
  finite list of policies (`adversarialOver`) and over the real numbers (`adversarialInf`) are
  defined beside it.
* **The switch flag** is a component of the state of the computation (`RoundModel.withSwitch`).
  On the general layer the probability of staying unswitched during a move is the discount
  weight of its wait at the switch rate (`switchStay`); an event with no wait, or of duration 0,
  carries no switch (`switchStay_none`, `switchStay_fixed_zero`).
* **The minimiser reads the AI players' information states** (ruling 65): on the general layer the
  minimum ranges over the profiles that are policies, which are laws per event type and information
  state. On the Round domain the robot's policy reads the state, the special case.  The state-wise
  minimum of the library is a lower bound of the capability under a policy when both sides close
  the model with the same profile (`gacMinOver_le_profile_same`, in the library); with an
  arbitrary profile on the left it is not (`not_gacMinOver_le_profile`, Phase A, plan task 3.8
  (b); ruling 108).
* By ruling 74 (c) the switching basis is the only model of the hedge against a robot that turns
  adversarial or stops acting; no other form of it is defined here.
* *14 December 2026, ruling 57* (`notes/model-design.md`, Section 8.1a): on the general layer the
  rule is a part of the object.  `GACObject.passive` keeps the rule of `C`;
  `GACObject.IsAdversarialOf` compares the values of `B` and `C` without a rule argument and asks
  that `B` has the rule of `C` (before, both were evaluated at one rule given as an input), a
  change of scope.  The bases on the Round domain are unchanged.

The readings of level C and L in `Trial/Power/Axioms/` are those for the planned basis
(`forBasisC_planned`, `lpAtB_planned`, `axiomL1aB_planned`, `axiomL1bB_planned`).
-/

namespace SafeAgents

variable {K : Type} {n : ℕ}

/-! ### The general layer -/

/-! ### The counter-model of `gacMinOver_le_profile` -/

namespace domQBMinCounter

/-- a signature with chance alone, with one event type, one information state and one action.

It has no parameters; the result is a signature whose one mover is chance. -/
def sig : GameSig where
  M := Unit
  E := Unit
  B := Unit
  A := Unit
  kind := fun _ => Kind.chance
  owner := id
  menu := fun _ _ => [()]

/-- the world model: from the state `false` one event of chance leads to `true`, which is
terminal; the move is a waypoint with no wait; the importance is zero.

It has no parameters; the result is a world model on `sig` with the states `Bool` over ℚ. -/
def world : WorldModel sig Bool ℚ where
  info := fun _ _ => ()
  pre := fun s => if s then FinDist.zero else FinDist.pure ((), false)
  land := fun _ y _ => if y then FinDist.zero else FinDist.pure true
  hold := fun _ => WaitLaw.none
  wp := fun _ _ => true
  rank := fun s => if s then 0 else 1
  importance := FinDist.zero

/-- the record: no own mover, no relevant human, no goal; every believed law is zero (there is no
believed player).

It has no parameters; the result is a record of the other players of `world`. -/
def record : HumanModel sig (GoalSet Unit Unit Bool ℚ) Unit Bool ℚ where
  own := fun _ => false
  relevant := fun _ => []
  goals := fun _ => GoalSet.listed [] (fun _ _ => false) fun _ => 1
  cond := fun _ _ _ _ => FinDist.zero
  joint := fun _ _ => FinDist.zero
  weight := fun _ => 1

/-- the profile given to `H.aimed` on the left: chance's one action with the weight 2, not a
policy.

It has no parameters; the result is a profile of `sig` over ℚ. -/
def twice : Profile sig ℚ := fun _ _ => ⟨[((), 2)]⟩

/-- the profile on the right: chance's one action with probability 1, a policy.

It has no parameters; the result is a profile of `sig` over ℚ. -/
def sure : Profile sig ℚ := fun _ _ => FinDist.pure ()

/-- the world model satisfies its laws, by the Boolean checker.

It has no parameters; the result is `world.WF`. -/
theorem world_wf : world.WF := by
  refine ⟨(EventGameForm.wfB_iff _).1 (by decide +kernel), fun p hp => ?_⟩
  simp [world, FinDist.zero] at hp

/-- `sure` is a policy.

It has no parameters; the result is `sure.IsPolicy`. -/
theorem sure_isPolicy : sure.IsPolicy :=
  ⟨fun _ _ _ _ => List.mem_singleton.2 rfl, fun _ _ _ => FinDist.isProb_pure _⟩

/-- the two capabilities of the goal `{true}` at `false`, with the weight 1 of every move: 2 on the
left (chance's move weighs 2 under `twice`, and there is no own mover to minimise over) and 1 on
the right; computed by the tables of the library (`gacMinOver_eq_table`, `gac_eq_table`).

It has no parameters; the result is the conjunction of the two equations. -/
theorem values :
    world.toEventGameForm.gacMinOver record.own (fun _ => 1)
        (record.aimed world.toEventGameForm twice () ()) (fun s => s) (fun _ => 0) false = 2 ∧
      world.toEventGameForm.gac (fun _ => 1) (record.aimed world.toEventGameForm sure () ())
        (fun s => s) (fun _ => 0) false = 1 := by
  have hc : world.toEventGameForm.closedB [false, true] = true := by decide +kernel
  rw [EventGameForm.gacMinOver_eq_table _ _ _ _ (fun _ _ _ _ => List.mem_singleton.2 rfl) _ _ _ hc
      _ (by simp),
    EventGameForm.gac_eq_table _ _ _ (fun _ _ _ _ => List.mem_singleton.2 rfl) _ _ _ hc _
      (by simp)]
  decide +kernel

end domQBMinCounter

/-- **the state-wise minimum is not a lower bound of the capability under every policy, as it was
stated** (ruling 108; plan task 3.8 (b)).  The statement `gacMinOver_le_profile` (ruling 65) said:
the capability with the action stage of the modeller's own movers replaced by the minimum over
their menus, under the closed policy `H.aimed W π h a` for any profile `π`, is at most the
capability under `H.aimed W σ h a` for every profile `σ` that is a policy.  It is false: `π` is
read at the events of chance and of the ambiguity agent, where it need not be a policy.  The
counter-model (`domQBMinCounter`): one event of chance into the goal, `π` with the weight 2 on
chance's action; the left side is 2, the right side 1.  The repair, both sides with the same
profile and the believed players' policy a policy, is `gacMinOver_le_profile_same` (library).

It has no parameters; the result is the negation of that statement, which quantifies over all of
the original's arguments: `K` an ordered field, `S`, `Γ`, `A`, `X`, the world model `W`, the
record `H`, the weight `w`, the profiles `π` and `σ`, the human `h`, the aim `a`, the goal `tg`,
the state `x`, and the hypotheses `W.WF`, `0 ≤ w` and `σ.IsPolicy`. -/
theorem not_gacMinOver_le_profile :
    ¬ ∀ {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {S : GameSig}
      {Γ A X : Type} (W : WorldModel S X K) (H : HumanModel S (GoalSet Γ A X K) A X K)
      (w : Move S X → K) (π σ : Profile S K) (h : S.M) (a : A) (tg : X → Bool) (x : X),
      W.WF → (∀ m, 0 ≤ w m) → σ.IsPolicy →
      W.toEventGameForm.gacMinOver H.own w (H.aimed W.toEventGameForm π h a) tg (fun _ => 0) x
        ≤ W.toEventGameForm.gac w (H.aimed W.toEventGameForm σ h a) tg (fun _ => 0) x := by
  intro hall
  have := hall domQBMinCounter.world domQBMinCounter.record (fun _ => 1) domQBMinCounter.twice
    domQBMinCounter.sure () () (fun s => s) false domQBMinCounter.world_wf (fun _ => zero_le_one)
    domQBMinCounter.sure_isPolicy
  rw [domQBMinCounter.values.1, domQBMinCounter.values.2] at this
  norm_num at this

end SafeAgents

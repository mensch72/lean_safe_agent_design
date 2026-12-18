import SafeAgents.Power.Axioms.SMMultiGadget
import SafeAgents.Power.Axioms.SMIPC01Race

/-!
# Static race products with several counted humans on the SemiMarkov domain

Step Y7 of `notes/phase-a-g-semimarkov.md`, Section 6, with several counted humans: the static
situation `SMMulti.statN N k` (one state, `N` humans, each with `k` goals that hold there) and its
race product with the gadget `SMMulti.sit` of `SafeAgents/Power/Axioms/SMMultiGadget.lean`.

* `SMMulti.statN_adm`, `SMMulti.statN_static`: the static situation is admissible and static.
* `SMMulti.race_parAdm`, `SMMulti.raceFresh_adm`: the race product is admissible (`ParAdm`), also
  with the fresh pairs of start states as its start states (`SMMulti.raceFresh`).
* `SMMulti.race_staticPair`: the gadget at either root and the static situation are a static pair
  (`StaticPairSM`), the pair used by (I7-S), (P5-S) and (P8-S).
* `SMMulti.statN_capv`, `SMMulti.statN_goalCount`: every goal of the static situation has the
  capability 1, and each human lies in its `k` goals.

The proofs follow those for one human in `SafeAgents/Power/Axioms/SMIPC01Race.lean`, with the
generic lemmas on race products there.
-/

namespace SafeAgents

namespace SMMulti

/-! ### The static situation -/

/-- **The signature of the static situation**: the movers `Mv N` of the gadget, of the same
kinds, no event types, one belief and one action.

* `N`: the number of humans

The result is the signature. -/
@[reducible] def statSig (N : ℕ) : GameSig where
  M := Mv N
  E := Empty
  B := Unit
  A := Unit
  kind := fun
    | .chance => Kind.chance
    | _ => Kind.player
  owner := fun e => e.elim
  menu := fun _ _ => [()]

/-- **The world model of the static situation**: one state, no draws, no wait, rank 0.

* `N`: the number of humans

The result is the world model over ℝ. -/
noncomputable def statWorld (N : ℕ) : WorldModel (statSig N) Unit ℝ where
  info := fun _ _ => ()
  pre := fun _ => FinDist.zero
  land := fun _ _ _ => FinDist.zero
  hold := fun _ => WaitLaw.none
  wp := fun _ _ => true
  rank := fun _ => 0
  importance := FinDist.zero

/-- **The record of the static situation**: the robot is `robot`, the relevant humans are
`human i`; every mover has the listed goals `j : Fin k`, each of which holds at the one state,
with the volume 1; no believed behaviour is charged; every weight is 1.

* `N`: the number of humans
* `k`: the number of goals

The result is the record over ℝ. -/
noncomputable def statRecord (N k : ℕ) :
    HumanModel (statSig N) (GoalSet (Fin k) (Fin k) Unit ℝ) (Fin k) Unit ℝ where
  own := fun i => decide (i = Mv.robot)
  relevant := fun _ => (List.finRange N).map Mv.human
  goals := fun _ => GoalSet.listed (List.finRange k) (fun _ _ => true) fun _ => 1
  cond := fun _ _ _ _ => FinDist.zero
  joint := fun _ _ => FinDist.zero
  weight := fun _ => 1

/-- **The static situation with `N` humans and `k` goals**: one state, which is a start state at
the time 0, no draws, and for each human `k` goals that hold there.

* `N`: the number of humans
* `k`: the number of goals

The result is the timed situation over ℝ. -/
@[reducible] noncomputable def statN (N k : ℕ) : TimedSit ℝ where
  S := statSig N
  X := Unit
  Γ := Fin k
  decX := inferInstance
  W := statWorld N
  H := statRecord N k
  r := Mv.robot
  humans := (List.finRange N).map Mv.human
  start := fun _ => true
  π := fun e _ => e.elim
  t := fun _ => 0
  τ := fun _ => 0

/-- The static situation charges no draw.

* `N`: the number of humans (implicit)
* `x`: the state
* `p`: the draw

The result is `¬ ((statWorld N).pre x).Charges p`. -/
theorem stat_noCharges {N : ℕ} (x : Unit) (p : Empty × Unit) :
    ¬ ((statWorld N).pre x).Charges p :=
  FinDist.not_charges_zero _

/-- The form of the static situation is well formed.

* `N`: the number of humans

The result is `(statWorld N).toEventGameForm.WF`. -/
theorem stat_gameWF (N : ℕ) : (statWorld N).toEventGameForm.WF where
  pre_nonneg := fun _ p hp => by simp [statWorld, FinDist.zero] at hp
  pre_mass := fun _ => Or.inl rfl
  menu_ok := fun _ p hp => absurd hp (stat_noCharges _ _)
  chance_forced := fun _ p hp => absurd hp (stat_noCharges _ _)
  land_prob := fun _ p hp => absurd hp (stat_noCharges _ _)
  rank_lt := fun _ hm => absurd hm.1 (stat_noCharges _ _)
  hold_wf := fun _ hm => absurd hm.1 (stat_noCharges _ _)

/-- The record of the static situation is well formed.

* `N`: the number of humans
* `k`: the number of goals

The result is `(statRecord N k).WF (statWorld N).toEventGameForm GoalSet.toGoalFamily`. -/
theorem stat_recordWF (N k : ℕ) :
    (statRecord N k).WF (statWorld N).toEventGameForm GoalSet.toGoalFamily where
  own_player := by intro i hi; cases i <;> simp_all [statRecord]
  relevant_nodup := by intro _; exact humans_nodup N
  relevant_believed := by
    intro _ i hi
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
    simp [believed, statRecord]
  joint_isPolicy := ⟨fun e => e.elim, fun _ p hp => absurd hp (stat_noCharges _ _)⟩
  cond_isPolicy := fun _ _ _ _ _ _ _ =>
    ⟨fun e => e.elim, fun _ p hp => absurd hp (stat_noCharges _ _)⟩

/-- The static situation meets the clauses of the SemiMarkov domain.

* `N`: the number of humans
* `k`: the number of goals

The result is `IsSemiMarkov` of the world model, the record, the robot, the humans and the start
states of `statN N k`. -/
theorem stat_isSemiMarkov (N k : ℕ) :
    IsSemiMarkov (statN N k).W (statN N k).H (statN N k).r (statN N k).humans
      (statN N k).start where
  gameWF := stat_gameWF N
  dataWF := ⟨stat_recordWF N k, fun h _ => ⟨by intro _ _; simp [statRecord, GoalSet.listed],
    by intro _ _ _ _; simp [statRecord, GoalSet.listed],
    by intro _ _ _ hm; simp [statRecord, GoalSet.listed] at hm⟩⟩
  flat := by intro _ h hh g _; simp [statRecord, GoalSet.listed]
  posWeights := by intro _ _ _; simp [statRecord]
  robot := by intro i; cases i <;> simp [statRecord]
  relevant_eq := by intro _; rfl
  listed := by intro h _; exact ⟨_, _, _, rfl⟩
  reach := by intro h _ g _; exact ⟨_, rfl⟩
  starts := ⟨fun _ hm => absurd hm.1 (stat_noCharges _ _),
    fun _ hm => absurd hm.1 (stat_noCharges _ _)⟩
  sub := fun _ hm => absurd hm.1 (stat_noCharges _ _)

/-- The static situation is timed.

* `N`: the number of humans
* `k`: the number of goals

The result is `Timed WaitLaw.fixed` of the form of `statN N k` for its times. -/
theorem stat_timed (N k : ℕ) :
    (statN N k).W.toEventGameForm.Timed WaitLaw.fixed (statN N k).t (statN N k).τ :=
  ⟨fun _ hm => absurd hm.1 (stat_noCharges _ _),
    ⟨fun _ hm => absurd hm.1 (stat_noCharges _ _), fun _ hm => absurd hm.1 (stat_noCharges _ _),
      fun _ _ hp => absurd hp (stat_noCharges _ _)⟩⟩

/-- **The static situation is admissible**, for at least one goal.

* `N`: the number of humans (implicit)
* `k`: the number of goals (implicit)
* `hk`: `0 < k`

The result is `(statN N k).Adm`. -/
theorem statN_adm {N k : ℕ} (hk : 0 < k) : (statN N k).Adm := by
  refine ⟨⟨stat_isSemiMarkov N k, ⟨fun e => e.elim, fun e => e.elim⟩, ?_⟩, stat_timed N k⟩
  intro h _ x _
  refine ⟨⟨0, hk⟩, List.mem_finRange _, ?_⟩
  simp [HumanModel.cap, HumanModel.capability, EventGameForm.gac, statRecord, GoalSet.listed]

/-- **The static situation is static**: its one state is terminal.

* `N`: the number of humans
* `k`: the number of goals

The result is `(statN N k).IsStatic`. -/
theorem statN_static (N k : ℕ) : (statN N k).IsStatic := fun _ => rfl

/-- **Each human of the static situation lies in its `k` goals** at the one state.

* `N`: the number of humans
* `k`: the number of goals

The result is `(statN N k).GoalCountAt (statN N k).humans () k`. -/
theorem statN_goalCount (N k : ℕ) :
    (statN N k).toSemiMarkovSit.GoalCountAt (statN N k).humans () k := by
  intro h _
  refine ⟨List.finRange k, fun _ _ => true, fun _ => 1, rfl, List.nodup_finRange k, ?_⟩
  have e : List.countP (fun g => (statN N k).target h g ()) (List.finRange k)
      = (List.finRange k).length := List.countP_eq_length.2 fun _ _ => rfl
  rw [e, List.length_finRange]

/-- The identity is a matching of the movers of the gadget and of the static situation.

* `N`: the number of humans

The result is `GameSig.IsMatching (sig N) (statSig N) id id`. -/
theorem isMatching (N : ℕ) : GameSig.IsMatching (sig N) (statSig N) id id :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun i => by cases i <;> rfl⟩

/-! ### The race product of the gadget and the static situation -/

section Race

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The time of a gadget meeting its laws is not negative.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification (implicit)
* `hs`: `s` meets its laws
* `x`: the state

The result is `0 ≤ s.time x`. -/
theorem time_nonneg {s : Spec ι} (hs : s.WF) (x : St ι) : 0 ≤ s.time x := by
  cases x with
  | root => exact le_rfl
  | mid => exact le_rfl
  | goal l => exact hs.D_nonneg l

/-- The relevant humans of the race product are those of the gadget.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `N`: the number of humans
* `s`: the specification
* `n`: the number of goals of each human in the gadget
* `T`: the targets of the gadget
* `k`: the number of goals of the static situation
* `x`: the state of the product

The result is the relevant humans at `x` equal to `(List.finRange N).map Mv.human`. -/
theorem race_relevant (N : ℕ) (s : Spec ι) (n : ℕ) (T : Fin N → Fin n → St ι → Bool) (k : ℕ)
    (x : ((sit N s n T).par (statN N k) id id).X) :
    ((sit N s n T).par (statN N k) id id).H.relevant x = (List.finRange N).map Mv.human :=
  List.filter_eq_self.2 fun _ hh => decide_eq_true hh

/-- The form of the race product of the gadget and the static situation is well formed.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `N`: the number of humans (implicit)
* `s`: the specification (implicit)
* `hs`: `s` meets its laws
* `n`: the number of goals of each human in the gadget
* `T`: the targets of the gadget
* `k`: the number of goals of the static situation

The result is the well-formedness of the form of `(sit N s n T).par (statN N k) id id`. -/
theorem race_gameWF {N : ℕ} {s : Spec ι} (hs : s.WF) (n : ℕ) (T : Fin N → Fin n → St ι → Bool)
    (k : ℕ) : ((sit N s n T).par (statN N k) id id).W.toEventGameForm.WF :=
  EventGameForm.parA_wf (hμ := isMatching N)
    (hm := fun _ _ hp => absurd hp (stat_noCharges _ _))
    (hfix := fun _ hd => WaitLaw.fixed_wf hd) (hnone := WaitLaw.none_wf) (hG₁ := gameWF hs)
    (hG₂ := stat_gameWF N) (he₁ := (timed (n := n) (T := T) hs).events)
    (he₂ := (stat_timed N k).events)

/-- The record of the race product of the gadget and the static situation is well formed.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `N`: the number of humans
* `s`: the specification
* `n`: the number of goals of each human in the gadget
* `T`: the targets of the gadget
* `k`: the number of goals of the static situation

The result is the well-formedness of the record of `(sit N s n T).par (statN N k) id id`. -/
theorem race_recordWF (N : ℕ) (s : Spec ι) (n : ℕ) (T : Fin N → Fin n → St ι → Bool) (k : ℕ) :
    ((sit N s n T).par (statN N k) id id).H.WF
      ((sit N s n T).par (statN N k) id id).W.toEventGameForm GoalSet.toGoalFamily where
  own_player := by
    intro i hi; cases i <;> simp_all [TimedSit.par, HumanModel.par, GameSig.par, record,
        statRecord]
  relevant_nodup := by intro x; rw [race_relevant]; exact humans_nodup N
  relevant_believed := by
    intro x i hi
    rw [race_relevant] at hi
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
    simp [TimedSit.par, believed, HumanModel.par, GameSig.par, record, statRecord]
  joint_isPolicy := by
    refine ⟨fun e he => ?_, fun _ p _ hg => ?_⟩
    · rcases e with e | e
      · simp [TimedSit.par, believed, HumanModel.par, GameSig.par, record, statRecord] at he
      · exact e.elim
    · rcases p with ⟨e | e, _⟩
      · simp [TimedSit.par, believed, HumanModel.par, GameSig.par, record, statRecord] at hg
      · exact e.elim
  cond_isPolicy := by
    intro _ _ _ _ _ _ _
    refine ⟨fun e he => ?_, fun _ p _ hg => ?_⟩
    · rcases e with e | e
      · simp [TimedSit.par, believed, HumanModel.par, GameSig.par, record, statRecord] at he
      · exact e.elim
    · rcases p with ⟨e | e, _⟩
      · simp [TimedSit.par, believed, HumanModel.par, GameSig.par, record, statRecord] at hg
      · exact e.elim

/-- The goals of a mover in the race product of the gadget and the static situation are
listed: the pairs of `List.finRange n ×ˢ List.finRange k`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `N`: the number of humans
* `s`: the specification
* `n`: the number of goals of each human in the gadget
* `T`: the targets of the gadget
* `k`: the number of goals of the static situation
* `h`: the mover

The result is the goal set of `h` in the product equal to the listed goal set of the pairs. -/
theorem race_goals (N : ℕ) (s : Spec ι) (n : ℕ) (T : Fin N → Fin n → St ι → Bool) (k : ℕ)
    (h : Mv N) :
    ((sit N s n T).par (statN N k) id id).H.goals h
      = GoalSet.listed (List.finRange n ×ˢ List.finRange k)
          (fun g x => Tm T h g.1 x.1 && true) (fun _ => 1 * 1) :=
  GoalSet.par_listed _ _ _ _ _ _

/-- **The race product of the gadget and the static situation meets the clauses of the
SemiMarkov domain**, at every start states of its form.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `N`: the number of humans (implicit)
* `s`: the specification (implicit)
* `hs`: `s` meets its laws
* `n`: the number of goals of each human in the gadget (implicit)
* `T`: the targets of the gadget (implicit)
* `k`: the number of goals of the static situation (implicit)
* `st`: the start states (implicit)
* `hst`: `st` are start states of the form of the product

The result is `IsSemiMarkov` of the world model, the record, the robot and the humans of the
product, with the start states `st`. -/
theorem race_isSemiMarkov {N : ℕ} {s : Spec ι} (hs : s.WF) {n : ℕ}
    {T : Fin N → Fin n → St ι → Bool} {k : ℕ} {st : ((sit N s n T).par (statN N k) id id).X → Bool}
    (hst : ((sit N s n T).par (statN N k) id id).W.toEventGameForm.StartStates st) :
    IsSemiMarkov ((sit N s n T).par (statN N k) id id).W ((sit N s n T).par (statN N k) id id).H
      ((sit N s n T).par (statN N k) id id).r ((sit N s n T).par (statN N k) id id).humans st where
  gameWF := race_gameWF hs n T k
  dataWF := by
    refine ⟨race_recordWF N s n T k, fun h _ => ?_⟩
    rw [show ((sit N s n T).par (statN N k) id id).H.goals h = _ from race_goals N s n T k h]
    exact ⟨by intro _ _; simp [GoalSet.listed], by intro _ _ _ _; rfl,
      by intro _ _ _ hm; simp [GoalSet.listed] at hm⟩
  flat := by
    intro _ h _
    rw [show ((sit N s n T).par (statN N k) id id).H.goals h = _ from race_goals N s n T k h]
    intro _ _
    simp [GoalSet.listed]
  posWeights := by intro _ _ _; simp [TimedSit.par, HumanModel.par, record]
  robot := by
    intro i; cases i <;> simp [TimedSit.par, HumanModel.par, GameSig.par, record, statRecord]
  relevant_eq := fun x => race_relevant N s n T k x
  listed := by intro h _; exact ⟨_, _, _, race_goals N s n T k h⟩
  reach := by
    intro h _ g _
    rw [show ((sit N s n T).par (statN N k) id id).H.goals h = _ from race_goals N s n T k h]
    exact ⟨_, rfl⟩
  starts := hst
  sub := by
    intro m _ hwp
    change (if EventGameForm.parWp _ _ m.e m.y = true then _ else _) = _
    change EventGameForm.parWp _ _ m.e m.y = false at hwp
    rw [hwp]
    rfl

/-- The profile of the race product of the gadget and the static situation is a policy.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `N`: the number of humans
* `s`: the specification
* `n`: the number of goals of each human in the gadget
* `T`: the targets of the gadget
* `k`: the number of goals of the static situation

The result is `((sit N s n T).par (statN N k) id id).π.IsPolicy`. -/
theorem race_isPolicy (N : ℕ) (s : Spec ι) (n : ℕ) (T : Fin N → Fin n → St ι → Bool) (k : ℕ) :
    ((sit N s n T).par (statN N k) id id).π.IsPolicy := by
  refine ⟨fun e b a ha => ?_, fun e b _ => ?_⟩
  · rcases e with e | e
    · obtain ⟨c, -, rfl⟩ := FinDist.charges_map_iff.1 ha
      exact List.mem_map.2 ⟨c, List.mem_singleton.2 rfl, rfl⟩
    · exact e.elim
  · rcases e with e | e
    · exact (FinDist.isProb_pure _).map _
    · exact e.elim

/-- The race product of the gadget and the static situation is timed.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `N`: the number of humans (implicit)
* `s`: the specification (implicit)
* `hs`: `s` meets its laws
* `n`: the number of goals of each human in the gadget
* `T`: the targets of the gadget
* `k`: the number of goals of the static situation

The result is `Timed WaitLaw.fixed` of the form of the product for its times. -/
theorem race_timed {N : ℕ} {s : Spec ι} (hs : s.WF) (n : ℕ) (T : Fin N → Fin n → St ι → Bool)
    (k : ℕ) :
    ((sit N s n T).par (statN N k) id id).W.toEventGameForm.Timed WaitLaw.fixed
      ((sit N s n T).par (statN N k) id id).t ((sit N s n T).par (statN N k) id id).τ :=
  ⟨EventGameForm.parA_timeInState (G₁ := (world N s).toEventGameForm)
      (G₂ := (statWorld N).toEventGameForm) (t₁ := s.time) (μ := id) (κ := id)
      (τ₁ := (sit N s n T).τ) (τ₂ := (statN N k).τ)
      (hm := fun _ _ hp => absurd hp (stat_noCharges _ _))
      (h₁ := (timed (n := n) (T := T) hs).time) (h₂ := (stat_timed N k).time),
    EventGameForm.parA_eventTimes_static _ _ _ _ _ _ _ _ _ (fun _ _ => stat_noCharges _ _)
      (timed (n := n) (T := T) hs).events⟩

/-- The discount weight at the rate 0 of every move of the race product is 1: every move of the
product waits a fixed duration or not at all.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `N`: the number of humans
* `s`: the specification
* `n`: the number of goals of each human in the gadget
* `T`: the targets of the gadget
* `k`: the number of goals of the static situation

The result is `levelCEndWeight 0` of the world model of the product equal to the weight 1. -/
theorem race_weight_zero (N : ℕ) (s : Spec ι) (n : ℕ) (T : Fin N → Fin n → St ι → Bool)
    (k : ℕ) : levelCEndWeight 0 ((sit N s n T).par (statN N k) id id).W = fun _ => 1 := by
  funext m
  unfold levelCEndWeight
  change WaitLaw.discount 0 (expFactor 0) (if _ then _ else _) = 1
  split_ifs
  · rw [levelCEnd_discount_fixed]
    simp [expFactor]
  · exact levelCEnd_discount_none _ _

omit [DecidableEq ι] in
/-- The discount weight at the rate 0 of every move of the gadget is 1.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `N`: the number of humans
* `s`: the specification

The result is `levelCEndWeight 0 (world N s)` equal to the weight 1. -/
theorem gadget_weight_zero (N : ℕ) (s : Spec ι) :
    levelCEndWeight 0 (world N s) = fun _ => 1 := by
  funext m
  unfold levelCEndWeight
  change WaitLaw.discount 0 (expFactor 0) (WaitLaw.fixed _) = 1
  rw [levelCEnd_discount_fixed]
  simp [expFactor]

/-- **The capability with the weight 1 in the race product is that of the gadget**: at
`(x₁, (), fresh)`, for the pair `(g₁, g₂)` of goals of the human `i`, the capability of the
product is that of `g₁` at `x₁` in the gadget (`TimedSit.par_gac_static` at the rate 0).

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `N`: the number of humans (implicit)
* `s`: the specification (implicit)
* `hs`: `s` meets its laws
* `n`: the number of goals of each human in the gadget (implicit)
* `T`: the targets of the gadget (implicit)
* `hcov`: each human has, below each root, a goal that contains every state `goal l b`
* `k`: the number of goals of the static situation
* `i`: the human
* `g₁`: the goal of the gadget
* `g₂`: the goal of the static situation
* `x₁`: the state of the gadget

The result is the equality of the two capabilities with the weight 1 and the continuation 0. -/
theorem race_cap {N : ℕ} {s : Spec ι} (hs : s.WF) {n : ℕ} {T : Fin N → Fin n → St ι → Bool}
    (hcov : ∀ i l, ∃ j, ∀ b, T i j (St.goal l b) = true) (k : ℕ) (i : Fin N) (g₁ : Fin n)
    (g₂ : Fin k) (x₁ : St ι) :
    ((sit N s n T).par (statN N k) id id).H.cap
        ((sit N s n T).par (statN N k) id id).W.toEventGameForm (fun _ => 1)
        ((sit N s n T).par (statN N k) id id).π (Mv.human i) (fun _ _ => 0) (g₁, g₂)
        (x₁, (), .fresh)
      = (sit N s n T).H.cap (sit N s n T).W.toEventGameForm (fun _ => 1) (sit N s n T).π
          (Mv.human i) (fun _ _ => 0) g₁ x₁ := by
  have hA₁ := sit_adm hs hcov
  have hown : ∀ i, ((sit N s n T).H.own i && (statN N k).H.own (id i))
      = (sit N s n T).H.own i := by
    intro i
    cases i <;> simp [record, statRecord]
  have hmem : Mv.human i ∈ (List.finRange N).map Mv.human :=
    List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
  have hs' := (HumanModel.aimed_isPolicy (race_recordWF N s n T k) (race_isPolicy N s n T k)
    (x := ((x₁, (), .fresh) : ((sit N s n T).par (statN N k) id id).X)) (h := Mv.human i)
    ((race_relevant N s n T k (x₁, (), .fresh)).symm ▸ hmem) (g := (g₁, g₂))
    ⟨List.mem_finRange _, List.mem_finRange _⟩ (a := (g₁, g₂))
    (List.mem_singleton_self _)).onMenu
  have hs₁ := (HumanModel.aimed_isPolicy (recordWF N s n T) (isPolicy N s n T)
    (x := x₁) (h := Mv.human i) hmem (g := g₁) (List.mem_finRange g₁)
    (a := g₁) (List.mem_singleton_self _)).onMenu
  have hpol : ∀ e y, ((sit N s n T).par (statN N k) id id).H.aimed
      ((sit N s n T).par (statN N k) id id).W.toEventGameForm
        ((sit N s n T).par (statN N k) id id).π (Mv.human i) (g₁, g₂) (Sum.inl e)
        (y, (), .in₁ none)
        = ((sit N s n T).H.aimed (sit N s n T).W.toEventGameForm (sit N s n T).π (Mv.human i) g₁
            e y).map (β := ((sit N s n T).par (statN N k) id id).S.A) Sum.inl := fun e y =>
    TimedSit.par_closeWith_inl (sit N s n T) (statN N k) id id hown
      ((sit N s n T).H.cond (Mv.human i) g₁) ((statN N k).H.cond (Mv.human i) g₂) e
      (y, (), .in₁ none)
  have key := TimedSit.par_gac_static (sit N s n T) (statN N k) id id hA₁ (statN_static N k)
    (race_gameWF hs n T k).rank_lt 0 _ hs' _ hs₁ () hpol (fun x => T i g₁ x.1 && true)
    (T i g₁) (fun v φ => by simp) x₁ (time_nonneg hs x₁) .fresh (Or.inl rfl)
  rw [race_weight_zero, show levelCEndWeight 0 (sit N s n T).W = fun _ => 1 from
    gadget_weight_zero N s] at key
  exact key

/-- **Weak coverage of the race product** at the fresh pairs of start states: for each human,
the goal of the gadget with a positive capability there, paired with a goal of the static
situation.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `N`: the number of humans (implicit)
* `s`: the specification (implicit)
* `hs`: `s` meets its laws
* `n`: the number of goals of each human in the gadget (implicit)
* `T`: the targets of the gadget (implicit)
* `hcov`: each human has, below each root, a goal that contains every state `goal l b`
* `k`: the number of goals of the static situation (implicit)
* `hk`: `0 < k`

The result is `WeakCoverage` of the product at `parFreshStart` of the two start states. -/
theorem race_weakCoverage {N : ℕ} {s : Spec ι} (hs : s.WF) {n : ℕ}
    {T : Fin N → Fin n → St ι → Bool} (hcov : ∀ i l, ∃ j, ∀ b, T i j (St.goal l b) = true)
    {k : ℕ} (hk : 0 < k) :
    WeakCoverage ((sit N s n T).par (statN N k) id id).W ((sit N s n T).par (statN N k) id id).H
      ((sit N s n T).par (statN N k) id id).π ((sit N s n T).par (statN N k) id id).humans
      (parFreshStart (sit N s n T).start (statN N k).start) := by
  rintro h hh ⟨x₁, ⟨⟩, φ⟩ hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hh
  cases φ <;> simp [parFreshStart, ParPhase.isFresh] at hx
  obtain ⟨g₁, hg₁, hpos⟩ := (sit_adm hs hcov).1.2.2 (Mv.human i)
    (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩) x₁ rfl
  refine ⟨(g₁, ⟨0, hk⟩), ⟨hg₁, List.mem_finRange _⟩, ?_⟩
  exact lt_of_lt_of_eq hpos (race_cap hs hcov k i g₁ ⟨0, hk⟩ x₁).symm

/-- **The race product of the gadget and the static situation is admissible** (`ParAdm`).

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `N`: the number of humans (implicit)
* `s`: the specification (implicit)
* `hs`: `s` meets its laws
* `n`: the number of goals of each human in the gadget (implicit)
* `T`: the targets of the gadget (implicit)
* `hcov`: each human has, below each root, a goal that contains every state `goal l b`
* `k`: the number of goals of the static situation (implicit)
* `hk`: `0 < k`

The result is `(sit N s n T).ParAdm (statN N k) id id`. -/
theorem race_parAdm {N : ℕ} {s : Spec ι} (hs : s.WF) {n : ℕ} {T : Fin N → Fin n → St ι → Bool}
    (hcov : ∀ i l, ∃ j, ∀ b, T i j (St.goal l b) = true) {k : ℕ} (hk : 0 < k) :
    (sit N s n T).ParAdm (statN N k) id id :=
  ⟨⟨race_isSemiMarkov hs (EventGameForm.parA_startStates (G₁ := (world N s).toEventGameForm)
      (G₂ := (statWorld N).toEventGameForm) (t₁ := s.time) (τ₁ := s.etime)
      (τ₂ := fun _ => 0)),
    race_isPolicy N s n T k, race_weakCoverage hs hcov hk⟩, race_timed hs n T k⟩

/-- **The race product with the fresh pairs of start states as its start states**: the race
product of the gadget and the static situation, with `parFreshStart` in place of `parStart`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `N`: the number of humans
* `s`: the specification
* `n`: the number of goals of each human in the gadget
* `T`: the targets of the gadget
* `k`: the number of goals of the static situation

The result is the timed situation over ℝ. -/
@[reducible] noncomputable def raceFresh (N : ℕ) (s : Spec ι) (n : ℕ)
    (T : Fin N → Fin n → St ι → Bool) (k : ℕ) : TimedSit ℝ :=
  { (sit N s n T).par (statN N k) id id with
    start := parFreshStart (sit N s n T).start (statN N k).start }

/-- **The race product with the fresh pairs of start states is admissible**: with the second
signature without event types no draw is pending, and the end of an event of the gadget lands at
a fresh pair (`EventGameForm.parA_freshStart_static`).

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `N`: the number of humans (implicit)
* `s`: the specification (implicit)
* `hs`: `s` meets its laws
* `n`: the number of goals of each human in the gadget (implicit)
* `T`: the targets of the gadget (implicit)
* `hcov`: each human has, below each root, a goal that contains every state `goal l b`
* `k`: the number of goals of the static situation (implicit)
* `hk`: `0 < k`

The result is `(raceFresh N s n T k).Adm`. -/
theorem raceFresh_adm {N : ℕ} {s : Spec ι} (hs : s.WF) {n : ℕ}
    {T : Fin N → Fin n → St ι → Bool} (hcov : ∀ i l, ∃ j, ∀ b, T i j (St.goal l b) = true)
    {k : ℕ} (hk : 0 < k) : (raceFresh N s n T k).Adm :=
  ⟨⟨race_isSemiMarkov hs (EventGameForm.parA_freshStart_static (world N s).toEventGameForm
      (statWorld N).toEventGameForm s.time s.etime (fun _ => 0) (fun _ => 0) id id
      WaitLaw.fixed (fun _ _ => stat_noCharges _ _) inferInstance
      (isSemiMarkov (n := n) (T := T) hs).starts (fun _ => rfl)),
    race_isPolicy N s n T k, race_weakCoverage hs hcov hk⟩, race_timed hs n T k⟩

/-- **The gadget and the static situation are a static pair** (`StaticPairSM`) at `root l` and
the one state.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `N`: the number of humans (implicit)
* `s`: the specification (implicit)
* `hs`: `s` meets its laws
* `n`: the number of goals of each human in the gadget (implicit)
* `T`: the targets of the gadget (implicit)
* `hcov`: each human has, below each root, a goal that contains every state `goal l b`
* `k`: the number of goals of the static situation (implicit)
* `hk`: `0 < k`
* `l`: the root

The result is `StaticPairSM (sit N s n T) (statN N k) id id (St.root l) ()`. -/
theorem race_staticPair {N : ℕ} {s : Spec ι} (hs : s.WF) {n : ℕ}
    {T : Fin N → Fin n → St ι → Bool} (hcov : ∀ i l, ∃ j, ∀ b, T i j (St.goal l b) = true)
    {k : ℕ} (hk : 0 < k) (l : Bool) :
    StaticPairSM (sit N s n T) (statN N k) id id (St.root l) () :=
  ⟨sit_adm hs hcov, statN_adm hk, race_parAdm hs hcov hk, statN_static N k, rfl, rfl, rfl,
    (List.map_id _).symm⟩

end Race

/-! ### The values of the static situation -/

/-- **The law of the hitting time in the static situation**: the goal holds at once.

* `N`: the number of humans (implicit)
* `k`: the number of goals (implicit)
* `i`: the human
* `j`: the goal

The result is `(statN N k).hitTimeLaw (Mv.human i) j ()` equal to the law of `some (0 − 0)`. -/
theorem statN_hitTimeLaw {N k : ℕ} (i : Fin N) (j : Fin k) :
    (statN N k).hitTimeLaw (Mv.human i) j () = FinDist.pure (some ((0 : ℝ) - 0)) := rfl

/-- **The goals of the static situation have the capability 1**, for a capability object with
the form `SMGACForm` whose values on the timed part lie in `[0, 1]`: the goal holds at once.

* `C`: the capability object (implicit)
* `hF`: `C` has the form `SMGACForm`
* `hmem`: `C` lies in `[0, 1]` at the start states of the admissible timed situations
* `N`: the number of humans (implicit)
* `k`: the number of goals (implicit)
* `hk`: `0 < k`
* `i`: the human
* `j`: the goal

The result is `(statN N k).capv C (Mv.human i) j () = 1`. -/
theorem statN_capv {C : GACObject ℝ} (hF : SMGACForm C)
    (hmem : ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true → σ.capv C h g x ∈ Set.Icc (0 : ℝ) 1)
    {N k : ℕ} (hk : 0 < k) (i : Fin N) (j : Fin k) : (statN N k).capv C (Mv.human i) j () = 1 := by
  obtain ⟨f, a, -, hfm, -, hf1, -, -, hform⟩ := hF
  have hg : (statN N k).IsGoal (Mv.human i) j :=
    ⟨List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩, List.mem_finRange j⟩
  have he := hform (statN N k) (Mv.human i) j () (statN_adm hk) hg rfl
  rw [statN_hitTimeLaw, FinDist.expect_pure] at he
  have h1 : f ((statN N k).capv C (Mv.human i) j ()) = f 1 := by
    rw [he, hf1]
    show Real.rpow a ((0 : ℝ) - 0) = 1
    rw [sub_self]
    exact Real.rpow_zero a
  exact hfm.injOn (hmem _ _ _ _ (statN_adm hk) hg rfl) ⟨zero_le_one, le_rfl⟩ h1

end SMMulti

end SafeAgents

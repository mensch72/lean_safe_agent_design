import SafeAgents.Power.Axioms.SMEvChainLaws
import SafeAgents.Power.Axioms.SMIPC01Race

/-!
# The race products of the chain of events with the static situations

The race product of the chain `SMEvChain.sit s N`
(`SafeAgents/Power/Axioms/SMEvChainWorld.lean`) and the static situation `SMIPC01.stat j` with
`j` goals (`SafeAgents/Power/Axioms/SMIPC01Race.lean`), after the pattern of `SMIPC01.race_*`.

* `SMEvChain.race_parAdm`, `SMEvChain.raceFresh_adm`: the product is admissible (`ParAdm`), and
  so is the product read with the fresh pairs of start states (`SMEvChain.raceFresh`).
* `SMEvChain.race_staticPair`: the chain and the static situation are a static pair at `x 0`.
* `SMEvChain.par_capv_le`: the object `levelCEndGAC ω` of a pair of goals at `(x₁, x₂, fresh)`
  in a race product with a static component whose time at `x₂` is not after that at `x₁`
  (`TimedSit.par_capv_static` without the equality of the times).
* `SMEvChain.race_capv`: at `(y, (), fresh)` with a start state `y` of the chain, the capability
  of the pair `(g, i)` in the product is that of `g` at `y` in the chain, for every capability
  object with the form `SMGACForm` and values in `[0, 1]`.
-/

namespace SafeAgents

namespace SMEvChain

open SMGadget

/-- **The identity is a matching of the movers of the chain and of the static situation.**

It has no parameters; the result is `GameSig.IsMatching sig SMIPC01.statSig id id`. -/
theorem isMatching : GameSig.IsMatching sig SMIPC01.statSig id id :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun i => by cases i <;> rfl⟩

/-- **The form of the race product of the chain and the static situation is well formed.**

* `s`: the specification (implicit)
* `hs`: the laws of `s`
* `N`: the number of goals of each link
* `j`: the number of goals of the static situation

The result is the well-formedness of the form of `(sit s N).par (SMIPC01.stat j) id id`. -/
theorem race_gameWF {s : Spec} (hs : s.WF) (N j : ℕ) :
    ((sit s N).par (SMIPC01.stat j) id id).W.toEventGameForm.WF :=
  EventGameForm.parA_wf (hμ := isMatching)
    (hm := fun _ _ hp => absurd hp (SMIPC01.stat_noCharges _ _))
    (hfix := fun _ hd => WaitLaw.fixed_wf hd) (hnone := WaitLaw.none_wf) (hG₁ := gameWF hs)
    (hG₂ := SMIPC01.stat_gameWF) (he₁ := (timed (N := N) hs).events)
    (he₂ := (SMIPC01.stat_timed j).events)

/-- **The record of the race product of the chain and the static situation is well formed.**

* `s`: the specification
* `N`: the number of goals of each link
* `j`: the number of goals of the static situation

The result is the well-formedness of the record of `(sit s N).par (SMIPC01.stat j) id id`. -/
theorem race_recordWF (s : Spec) (N j : ℕ) :
    ((sit s N).par (SMIPC01.stat j) id id).H.WF
      ((sit s N).par (SMIPC01.stat j) id id).W.toEventGameForm GoalSet.toGoalFamily where
  own_player := by
    intro i hi; cases i <;> simp_all [TimedSit.par, HumanModel.par, GameSig.par, record,
        SMIPC01.statRecord, List.filter]
  relevant_nodup := by intro _; simp [TimedSit.par, HumanModel.par, GameSig.par, record,
      SMIPC01.statRecord, List.filter]
  relevant_believed := by
    intro _ i hi
    obtain rfl : i = Mv.human := List.mem_singleton.1 (by
      simpa [TimedSit.par, HumanModel.par, GameSig.par, record, SMIPC01.statRecord,
        List.filter] using hi)
    simp [TimedSit.par, believed, HumanModel.par, GameSig.par, record, SMIPC01.statRecord,
      List.filter]
  joint_isPolicy := by
    refine ⟨fun e he => ?_, fun _ p _ hg => ?_⟩
    · rcases e with e | e
      · cases e <;> simp [TimedSit.par, believed, HumanModel.par, GameSig.par, record,
          SMIPC01.statRecord, List.filter] at he
      · exact e.elim
    · rcases p with ⟨e | e, _⟩
      · cases e <;> simp [TimedSit.par, believed, HumanModel.par, GameSig.par, record,
          SMIPC01.statRecord, List.filter] at hg
      · exact e.elim
  cond_isPolicy := by
    intro _ _ _ _ _ _ _
    refine ⟨fun e he => ?_, fun _ p _ hg => ?_⟩
    · rcases e with e | e
      · cases e <;> simp [TimedSit.par, believed, HumanModel.par, GameSig.par, record,
          SMIPC01.statRecord, List.filter] at he
      · exact e.elim
    · rcases p with ⟨e | e, _⟩
      · cases e <;> simp [TimedSit.par, believed, HumanModel.par, GameSig.par, record,
          SMIPC01.statRecord, List.filter] at hg
      · exact e.elim

/-- **The goals of the human in the race product of the chain and the static situation are listed**:
the pairs of `goalList s.n N ×ˢ List.finRange j`.

* `s`: the specification
* `N`: the number of goals of each link
* `j`: the number of goals of the static situation
* `h`: the mover

The result is the goal set of `h` in the product equal to the listed goal set of the pairs. -/
theorem race_goals (s : Spec) (N j : ℕ) (h : Mv) :
    ((sit s N).par (SMIPC01.stat j) id id).H.goals h
      = GoalSet.listed (goalList s.n N ×ˢ List.finRange j)
          (fun g x => tgt g.1 x.1 && true) (fun _ => 1 * 1) :=
  GoalSet.par_listed _ _ _ _ _ _

/-- **The race product of the chain and the static situation meets the clauses of the
SemiMarkov domain**, at every start states of its form.

* `s`: the specification (implicit)
* `hs`: the laws of `s`
* `N`: the number of goals of each link (implicit)
* `j`: the number of goals of the static situation (implicit)
* `st`: the start states (implicit)
* `hst`: `st` are start states of the form of the product

The result is `IsSemiMarkov` of the world model, the record, the robot and the humans of the
product, with the start states `st`. -/
theorem race_isSemiMarkov {s : Spec} (hs : s.WF) {N j : ℕ}
    {st : ((sit s N).par (SMIPC01.stat j) id id).X → Bool}
    (hst : ((sit s N).par (SMIPC01.stat j) id id).W.toEventGameForm.StartStates st) :
    IsSemiMarkov ((sit s N).par (SMIPC01.stat j) id id).W
      ((sit s N).par (SMIPC01.stat j) id id).H ((sit s N).par (SMIPC01.stat j) id id).r
      ((sit s N).par (SMIPC01.stat j) id id).humans st where
  gameWF := race_gameWF hs N j
  dataWF := by
    refine ⟨race_recordWF s N j, fun h _ => ?_⟩
    rw [show ((sit s N).par (SMIPC01.stat j) id id).H.goals h = _ from race_goals s N j h]
    exact ⟨by intro _ _; simp [GoalSet.listed], by intro _ _ _ _; rfl,
      by intro _ _ _ hm; simp [GoalSet.listed] at hm⟩
  flat := by
    intro _ h _
    rw [show ((sit s N).par (SMIPC01.stat j) id id).H.goals h = _ from race_goals s N j h]
    intro _ _
    simp [GoalSet.listed]
  posWeights := by intro _ _ _; simp [TimedSit.par, HumanModel.par, record]
  robot := by
    intro i; cases i <;> simp [TimedSit.par, HumanModel.par, GameSig.par, record,
      SMIPC01.statRecord, List.filter]
  relevant_eq := by intro _; simp [TimedSit.par, HumanModel.par, GameSig.par, record,
      SMIPC01.statRecord, List.filter]
  listed := by intro h _; exact ⟨_, _, _, race_goals s N j h⟩
  reach := by
    intro h _ g _
    rw [show ((sit s N).par (SMIPC01.stat j) id id).H.goals h = _ from race_goals s N j h]
    exact ⟨_, rfl⟩
  starts := hst
  sub := by
    intro m _ hwp
    change (if EventGameForm.parWp _ _ m.e m.y = true then _ else _) = _
    change EventGameForm.parWp _ _ m.e m.y = false at hwp
    rw [hwp]
    rfl

/-- **The profile of the race product of the chain and the static situation is a policy.**

* `s`: the specification
* `N`: the number of goals of each link
* `j`: the number of goals of the static situation

The result is `((sit s N).par (SMIPC01.stat j) id id).π.IsPolicy`. -/
theorem race_isPolicy (s : Spec) (N j : ℕ) :
    ((sit s N).par (SMIPC01.stat j) id id).π.IsPolicy := by
  refine ⟨fun e b a ha => ?_, fun e b _ => ?_⟩
  · rcases e with e | e
    · obtain ⟨c, hc, rfl⟩ := FinDist.charges_map_iff.1 ha
      have := FinDist.Charges.of_pure hc
      subst this
      exact List.mem_map.2 ⟨false, by cases e <;> simp, rfl⟩
    · exact e.elim
  · rcases e with e | e
    · exact (FinDist.isProb_pure _).map _
    · exact e.elim

/-- **The race product of the chain and the static situation is timed.**

* `s`: the specification (implicit)
* `hs`: the laws of `s`
* `N`: the number of goals of each link
* `j`: the number of goals of the static situation

The result is `Timed WaitLaw.fixed` of the form of the product for its times. -/
theorem race_timed {s : Spec} (hs : s.WF) (N j : ℕ) :
    ((sit s N).par (SMIPC01.stat j) id id).W.toEventGameForm.Timed WaitLaw.fixed
      ((sit s N).par (SMIPC01.stat j) id id).t ((sit s N).par (SMIPC01.stat j) id id).τ :=
  ⟨EventGameForm.parA_timeInState (G₁ := (world s).toEventGameForm)
      (G₂ := SMIPC01.statWorld.toEventGameForm) (t₁ := s.time) (μ := id) (κ := id)
      (τ₁ := (sit s N).τ) (τ₂ := (SMIPC01.stat j).τ)
      (hm := fun _ _ hp => absurd hp (SMIPC01.stat_noCharges _ _))
      (h₁ := (timed (N := N) hs).time) (h₂ := (SMIPC01.stat_timed j).time),
    EventGameForm.parA_eventTimes_static _ _ _ _ _ _ _ _ _
      (fun _ _ => SMIPC01.stat_noCharges _ _) (timed (N := N) hs).events⟩

/-- **The discount weight at the rate 0 of every move of the race product is 1.**

* `s`: the specification
* `N`: the number of goals of each link
* `j`: the number of goals of the static situation

The result is `levelCEndWeight 0` of the world model of the product equal to the weight 1. -/
theorem race_weight_zero (s : Spec) (N j : ℕ) :
    levelCEndWeight 0 ((sit s N).par (SMIPC01.stat j) id id).W = fun _ => 1 := by
  funext m
  unfold levelCEndWeight
  change WaitLaw.discount 0 (expFactor 0) (if _ then _ else _) = 1
  split_ifs
  · rw [levelCEnd_discount_fixed]
    simp [expFactor]
  · exact levelCEnd_discount_none _ _

/-- **The discount weight at the rate 0 of every move of the chain is 1.**

* `s`: the specification

The result is `levelCEndWeight 0 (world s)` equal to the weight 1. -/
theorem chain_weight_zero (s : Spec) : levelCEndWeight 0 (world s) = fun _ => 1 := by
  funext m
  unfold levelCEndWeight
  change WaitLaw.discount 0 (expFactor 0) (if _ then _ else _) = 1
  split_ifs
  · rw [levelCEnd_discount_fixed]
    simp [expFactor]
  · exact levelCEnd_discount_none _ _

/-- **The capability with the weight 1 in the race product is that of the chain**: at
`(x₁, (), fresh)`, for the pair `(g₁, g₂)` of goals of the human, the capability of the product
is that of `g₁` at `x₁` in the chain (`TimedSit.par_gac_static` at the rate 0).

* `s`: the specification (implicit)
* `hs`: the laws of `s`
* `N`: the number of goals of each link (implicit)
* `hN`: `0 < N`
* `j`: the number of goals of the static situation
* `g₁`: the goal of the chain (implicit)
* `hg₁`: `g₁` is listed
* `g₂`: the goal of the static situation
* `x₁`: the state of the chain

The result is the equality of the two capabilities with the weight 1 and the continuation 0. -/
theorem race_cap {s : Spec} (hs : s.WF) {N : ℕ} (hN : 0 < N) (j : ℕ) {g₁ : ℕ × Fin N}
    (hg₁ : g₁ ∈ goalList s.n N) (g₂ : Fin j) (x₁ : St) :
    ((sit s N).par (SMIPC01.stat j) id id).H.cap
        ((sit s N).par (SMIPC01.stat j) id id).W.toEventGameForm (fun _ => 1)
        ((sit s N).par (SMIPC01.stat j) id id).π Mv.human (fun _ _ => 0) (g₁, g₂)
        (x₁, (), .fresh)
      = (sit s N).H.cap (sit s N).W.toEventGameForm (fun _ => 1) (sit s N).π
          Mv.human (fun _ _ => 0) g₁ x₁ := by
  have hA₁ := sit_adm hs hN
  have hown : ∀ i, ((sit s N).H.own i && (SMIPC01.stat j).H.own (id i))
      = (sit s N).H.own i := by
    intro i
    cases i <;> rfl
  have hs' := (HumanModel.aimed_isPolicy (race_recordWF s N j) (race_isPolicy s N j)
    (x := ((x₁, (), .fresh) : ((sit s N).par (SMIPC01.stat j) id id).X)) (h := Mv.human)
    (by
      simp [TimedSit.par, HumanModel.par, record, SMIPC01.statRecord, List.filter]
      exact List.mem_singleton_self _) (g := (g₁, g₂))
    ⟨hg₁, List.mem_finRange _⟩ (a := (g₁, g₂))
    (List.mem_singleton_self _)).onMenu
  have hs₁ := (HumanModel.aimed_isPolicy (recordWF s N) (isPolicy s N)
    (x := x₁) (h := Mv.human) (List.mem_singleton_self _) (g := g₁) hg₁
    (a := g₁) (List.mem_singleton_self _)).onMenu
  have hpol : ∀ e y, ((sit s N).par (SMIPC01.stat j) id id).H.aimed
      ((sit s N).par (SMIPC01.stat j) id id).W.toEventGameForm
        ((sit s N).par (SMIPC01.stat j) id id).π Mv.human (g₁, g₂) (Sum.inl e) (y, (), .in₁ none)
        = ((sit s N).H.aimed (sit s N).W.toEventGameForm (sit s N).π Mv.human g₁
            e y).map (β := ((sit s N).par (SMIPC01.stat j) id id).S.A) Sum.inl := fun e y =>
    TimedSit.par_closeWith_inl (sit s N) (SMIPC01.stat j) id id hown
      ((sit s N).H.cond Mv.human g₁) ((SMIPC01.stat j).H.cond Mv.human g₂) e (y, (), .in₁ none)
  have key := TimedSit.par_gac_static (sit s N) (SMIPC01.stat j) id id hA₁
    (SMIPC01.stat_static j) (race_gameWF hs N j).rank_lt 0 _ hs' _ hs₁ () hpol
    (fun x => tgt g₁ x.1 && true) (tgt g₁) (fun v φ => by simp) x₁ (time_nonneg hs x₁) .fresh
    (Or.inl rfl)
  rw [race_weight_zero, show levelCEndWeight 0 (sit s N).W = fun _ => 1 from
    chain_weight_zero s] at key
  exact key

/-- **Weak coverage of the race product** at the fresh pairs of start states: the goal of the
chain with a positive capability there, paired with a goal of the static situation.

* `s`: the specification (implicit)
* `hs`: the laws of `s`
* `N`: the number of goals of each link (implicit)
* `hN`: `0 < N`
* `j`: the number of goals of the static situation (implicit)
* `hj`: `0 < j`

The result is `WeakCoverage` of the product at `parFreshStart` of the two start states. -/
theorem race_weakCoverage {s : Spec} (hs : s.WF) {N : ℕ} (hN : 0 < N) {j : ℕ} (hj : 0 < j) :
    WeakCoverage ((sit s N).par (SMIPC01.stat j) id id).W
      ((sit s N).par (SMIPC01.stat j) id id).H ((sit s N).par (SMIPC01.stat j) id id).π
      ((sit s N).par (SMIPC01.stat j) id id).humans
      (parFreshStart (sit s N).start (SMIPC01.stat j).start) := by
  rintro h hh ⟨x₁, ⟨⟩, φ⟩ hx
  obtain rfl : h = Mv.human := List.mem_singleton.1 hh
  have hx₁ : (sit s N).start x₁ = true := by
    cases φ <;> simp_all [parFreshStart, ParPhase.isFresh]
  obtain ⟨g₁, hg₁, hpos⟩ := (sit_adm hs hN).1.2.2 Mv.human (List.mem_singleton_self _) x₁ hx₁
  refine ⟨(g₁, ⟨0, hj⟩), ⟨hg₁, List.mem_finRange _⟩, ?_⟩
  have hφ : φ = .fresh := by
    cases φ <;> simp_all [parFreshStart, ParPhase.isFresh]
  subst hφ
  exact lt_of_lt_of_eq hpos (race_cap hs hN j hg₁ ⟨0, hj⟩ x₁).symm

/-- **The race product of the chain and the static situation is admissible** (`ParAdm`).

* `s`: the specification (implicit)
* `hs`: the laws of `s`
* `N`: the number of goals of each link (implicit)
* `hN`: `0 < N`
* `j`: the number of goals of the static situation (implicit)
* `hj`: `0 < j`

The result is `(sit s N).ParAdm (SMIPC01.stat j) id id`. -/
theorem race_parAdm {s : Spec} (hs : s.WF) {N : ℕ} (hN : 0 < N) {j : ℕ} (hj : 0 < j) :
    (sit s N).ParAdm (SMIPC01.stat j) id id :=
  ⟨⟨race_isSemiMarkov hs (EventGameForm.parA_startStates (G₁ := (world s).toEventGameForm)
      (G₂ := SMIPC01.statWorld.toEventGameForm) (t₁ := s.time) (τ₁ := s.etime)
      (τ₂ := fun _ => 0)),
    race_isPolicy s N j, race_weakCoverage hs hN hj⟩, race_timed hs N j⟩

/-- **The race product with the fresh pairs of start states as its start states**: the race
product of the chain and the static situation, with `parFreshStart` in place of `parStart`.

* `s`: the specification
* `N`: the number of goals of each link
* `j`: the number of goals of the static situation

The result is the timed situation over ℝ. -/
@[reducible] noncomputable def raceFresh (s : Spec) (N j : ℕ) : TimedSit ℝ :=
  { (sit s N).par (SMIPC01.stat j) id id with
    start := parFreshStart (sit s N).start (SMIPC01.stat j).start }

/-- **The race product with the fresh pairs of start states is admissible**
(`EventGameForm.parA_freshStart_static`).

* `s`: the specification (implicit)
* `hs`: the laws of `s`
* `N`: the number of goals of each link (implicit)
* `hN`: `0 < N`
* `j`: the number of goals of the static situation (implicit)
* `hj`: `0 < j`

The result is `(raceFresh s N j).Adm`. -/
theorem raceFresh_adm {s : Spec} (hs : s.WF) {N : ℕ} (hN : 0 < N) {j : ℕ} (hj : 0 < j) :
    (raceFresh s N j).Adm :=
  ⟨⟨race_isSemiMarkov hs (EventGameForm.parA_freshStart_static (world s).toEventGameForm
      SMIPC01.statWorld.toEventGameForm s.time s.etime (fun _ => 0) (fun _ => 0) id id
      WaitLaw.fixed (fun _ _ => SMIPC01.stat_noCharges _ _) inferInstance
      (isSemiMarkov (N := N) hs).starts (fun _ => rfl)),
    race_isPolicy s N j, race_weakCoverage hs hN hj⟩, race_timed hs N j⟩

/-- **The chain and the static situation are a static pair** (`StaticPairSM`) at `x 0` and the
one state.

* `s`: the specification (implicit)
* `hs`: the laws of `s`
* `N`: the number of goals of each link (implicit)
* `hN`: `0 < N`
* `j`: the number of goals of the static situation (implicit)
* `hj`: `0 < j`

The result is `StaticPairSM (sit s N) (SMIPC01.stat j) id id (x 0) ()`. -/
theorem race_staticPair {s : Spec} (hs : s.WF) {N : ℕ} (hN : 0 < N) {j : ℕ} (hj : 0 < j) :
    StaticPairSM (sit s N) (SMIPC01.stat j) id id (St.x 0) () :=
  ⟨sit_adm hs hN, SMIPC01.stat_adm hj, race_parAdm hs hN hj, SMIPC01.stat_static j,
    by simp [chainStart], rfl, by simp [Spec.time, Spec.T], rfl⟩

/-! ### The capabilities in the race product -/

/-- **The object `levelCEndGAC ω` of a pair of goals in a race product with a static component**,
at `(x₁, x₂, fresh)` with the time at `x₂` not after that at `x₁`: the object for `g₁` at `x₁`
in `σ₁` if `g₂` holds at `x₂`, and 0 otherwise. The proof of `TimedSit.par_capv_static`, with the
inequality of the times in place of a static pair.

* `σ₁`, `σ₂`: the two timed situations over ℝ
* `μ`, `κ`: the matching of movers and its way back
* `ω`: the rate
* `hA₁`: `σ₁` is admissible
* `hPA`: the race product is admissible (`ParAdm`)
* `hst`: `σ₂` is static
* `hown`: the own movers of the product are those of `σ₁`
* `x₁`, `x₂`: the states (implicit)
* `hs₁`: `x₁` is a start state of `σ₁`
* `ht`: `σ₂.t x₂ ≤ σ₁.t x₁`
* `h`: the counted human (implicit)
* `hh`: `h` is counted in `σ₁`
* `gs₁`, `tg₁`, `vol₁`: the listed goals of `h` in `σ₁` (implicit)
* `hL₁`: the goal set of `h` in `σ₁` is that list
* `gs₂`, `tg₂`, `vol₂`: the listed goals of `μ h` in `σ₂` (implicit)
* `hL₂`: the goal set of `μ h` in `σ₂` is that list
* `g₁`: a goal of `h` in `σ₁` (implicit)
* `hg₁`: `g₁` is listed
* `g₂`: a goal of `μ h` in `σ₂` (implicit)
* `hg₂`: `g₂` is listed

The result is `C^{(g₁, g₂)}(x₁, x₂, fresh) = if g₂ holds at x₂ then C^{g₁}(x₁) else 0`. -/
theorem par_capv_le (σ₁ σ₂ : TimedSit ℝ) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (ω : ℝ)
    (hA₁ : σ₁.Adm) (hPA : σ₁.ParAdm σ₂ μ κ) (hst : σ₂.IsStatic)
    (hown : ∀ i, (σ₁.H.own i && σ₂.H.own (μ i)) = σ₁.H.own i) {x₁ : σ₁.X} {x₂ : σ₂.X}
    (hs₁ : σ₁.start x₁ = true) (ht : σ₂.t x₂ ≤ σ₁.t x₁) {h : σ₁.S.M} (hh : h ∈ σ₁.humans)
    {gs₁ : List σ₁.Γ} {tg₁ : σ₁.Γ → σ₁.X → Bool} {vol₁ : σ₁.Γ → ℝ}
    (hL₁ : σ₁.H.goals h = GoalSet.listed gs₁ tg₁ vol₁) {gs₂ : List σ₂.Γ}
    {tg₂ : σ₂.Γ → σ₂.X → Bool} {vol₂ : σ₂.Γ → ℝ}
    (hL₂ : σ₂.H.goals (μ h) = GoalSet.listed gs₂ tg₂ vol₂) {g₁ : σ₁.Γ} (hg₁ : g₁ ∈ gs₁)
    {g₂ : σ₂.Γ} (hg₂ : g₂ ∈ gs₂) :
    (σ₁.par σ₂ μ κ).capv (levelCEndGAC ω) h (g₁, g₂) (x₁, x₂, .fresh)
      = if tg₂ g₂ x₂ then σ₁.capv (levelCEndGAC ω) h g₁ x₁ else 0 := by
  have hSM := hPA.1.1
  have hL : (σ₁.par σ₂ μ κ).H.goals h
      = (GoalSet.listed gs₁ tg₁ vol₁).par (GoalSet.listed gs₂ tg₂ vol₂) := by
    change (σ₁.H.goals h).par (σ₂.H.goals (μ h)) = _
    rw [hL₁, hL₂]
  have hmean : ((σ₁.par σ₂ μ κ).H.goals h).meaning (g₁, g₂)
      = .reach (fun x => tg₁ g₁ x.1 && tg₂ g₂ x.2.1) := by
    rw [hL]
    rfl
  have haims : ((σ₁.par σ₂ μ κ).H.goals h).aims (g₁, g₂) = [(g₁, g₂)] := by
    rw [hL]
    rfl
  have hgoal' : (σ₁.par σ₂ μ κ).IsGoal h (g₁, g₂) := ⟨hh, by rw [hL]; exact ⟨hg₁, hg₂⟩⟩
  have hgoal₁ : σ₁.IsGoal h g₁ := ⟨hh, by rw [hL₁]; exact hg₁⟩
  obtain ⟨-, -, hσ'⟩ := SemiMarkovSit.levelCEnd_goal hPA.1 hgoal' (x₁, x₂, .fresh)
  obtain ⟨-, -, hσ₁⟩ := SemiMarkovSit.levelCEnd_goal hA₁.1 hgoal₁ x₁
  have hmean₁ : (σ₁.H.goals h).meaning g₁ = .reach (tg₁ g₁) := by
    rw [hL₁]
    rfl
  have haims₁ : (σ₁.H.goals h).aims g₁ = [g₁] := by
    rw [hL₁]
    rfl
  unfold SemiMarkovSit.capv
  rw [levelCEndGAC_val_eq _ _ _ _ _ ω hmean haims
      (levelCEnd_not_sub_of_start _ hSM.starts (x := (x₁, x₂, .fresh)) rfl),
    levelCEndGAC_val_eq _ _ _ _ _ ω hmean₁ haims₁
      (levelCEnd_not_sub_of_start _ hA₁.1.1.starts hs₁)]
  have hpol : ∀ e y, (σ₁.par σ₂ μ κ).H.aimed (σ₁.par σ₂ μ κ).W.toEventGameForm
      (σ₁.par σ₂ μ κ).π h (g₁, g₂) (Sum.inl e) (y, x₂, .in₁ none)
        = (σ₁.H.aimed σ₁.W.toEventGameForm σ₁.π h g₁ e y).map
          (β := (σ₁.par σ₂ μ κ).S.A) Sum.inl := fun e y =>
    TimedSit.par_closeWith_inl σ₁ σ₂ μ κ hown (σ₁.H.cond h g₁) (σ₂.H.cond (μ h) g₂) e
      (y, x₂, .in₁ none)
  split_ifs with h2
  · exact TimedSit.par_gac_static σ₁ σ₂ μ κ hA₁ hst hSM.gameWF.rank_lt ω _ hσ'.onMenu _
      hσ₁.onMenu x₂ hpol _ (tg₁ g₁) (fun v φ => by simp [h2]) x₁ ht .fresh (Or.inl rfl)
  · rw [TimedSit.par_gac_static σ₁ σ₂ μ κ hA₁ hst hSM.gameWF.rank_lt ω _ hσ'.onMenu _
      hσ₁.onMenu x₂ hpol _ (fun _ => false) (fun v φ => by simp [h2]) x₁ ht .fresh (Or.inl rfl)]
    exact EventGameForm.gac_false_eq_zero _ hA₁.1.1.gameWF.rank_lt _ _ hσ₁.onMenu _ x₁ le_rfl

/-- **The capabilities in the race product are those of the chain**, for a capability object
with the form `SMGACForm` whose values on the timed part lie in `[0, 1]`: at `(y, (), fresh)`
with a start state `y` of the chain, the pair `(g, i)` has the capability of `g` at `y`. With
`ω = −log a`, `f` of either is the object `levelCEndGAC ω` (`SMIPC01.form_eq_levelCEnd`), and
these agree (`par_capv_le`); `f` is injective on `[0, 1]`.

* `C`: the capability object (implicit)
* `hF`: `C` has the form `SMGACForm`
* `hmem`: `C` lies in `[0, 1]` at the start states of the admissible timed situations
* `s`: the specification (implicit)
* `hs`: the laws of `s`
* `N`: the number of goals of each link (implicit)
* `hN`: `0 < N`
* `j`: the number of goals of the static situation (implicit)
* `hj`: `0 < j`
* `g`: the goal of the chain (implicit)
* `hg`: `g` is listed
* `i`: the goal of the static situation
* `y`: the state of the chain (implicit)
* `hy`: `y` is a start state of the chain

The result is `(raceFresh s N j).capv C human (g, i) (y, (), fresh)` equal to
`(sit s N).capv C human g y`. -/
theorem race_capv {C : GACObject ℝ} (hF : SMGACForm C)
    (hmem : ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true → σ.capv C h g x ∈ Set.Icc (0 : ℝ) 1)
    {s : Spec} (hs : s.WF) {N : ℕ} (hN : 0 < N) {j : ℕ} (hj : 0 < j) {g : ℕ × Fin N}
    (hg : g ∈ goalList s.n N) (i : Fin j) {y : St} (hy : chainStart s.n y = true) :
    (raceFresh s N j).capv C Mv.human (g, i) (y, (), .fresh) = (sit s N).capv C Mv.human g y := by
  obtain ⟨f, a, -, hfm, -, -, ha0, -, hform⟩ := hF
  have hA' := raceFresh_adm hs hN hj
  have hA₁ := sit_adm hs hN
  have hg' : (raceFresh s N j).IsGoal Mv.human (g, i) :=
    ⟨List.mem_singleton_self _, hg, List.mem_finRange i⟩
  have hg₁ : (sit s N).IsGoal Mv.human g := ⟨List.mem_singleton_self _, hg⟩
  have hx' : (raceFresh s N j).start (y, (), .fresh) = true := by
    simp [parFreshStart, ParPhase.isFresh, hy]
  have hown : ∀ i, ((sit s N).H.own i && (SMIPC01.stat j).H.own (id i))
      = (sit s N).H.own i := by
    intro i
    cases i <;> rfl
  have e₁ := SMIPC01.form_eq_levelCEnd f a ha0 hform _ _ _ _ hA' hg' hx'
  have e₂ := SMIPC01.form_eq_levelCEnd f a ha0 hform _ _ _ y hA₁ hg₁ hy
  have e₃ := par_capv_le (sit s N) (SMIPC01.stat j) id id (-Real.log a) hA₁
    (race_parAdm hs hN hj) (SMIPC01.stat_static j) hown (x₂ := ()) hy (time_nonneg hs y)
    (h := Mv.human)
    (List.mem_singleton_self _) (gs₁ := goalList s.n N) (tg₁ := tgt) (vol₁ := fun _ => 1) rfl
    (gs₂ := List.finRange j) (tg₂ := fun _ _ => true) (vol₂ := fun _ => 1) rfl hg
    (List.mem_finRange i)
  have h : f ((raceFresh s N j).capv C Mv.human (g, i) (y, (), .fresh))
      = f ((sit s N).capv C Mv.human g y) := by
    rw [e₁, e₂]
    exact e₃.trans (by simp)
  exact hfm.injOn (hmem _ _ _ _ hA' hg' hx') (hmem _ _ _ y hA₁ hg₁ hy) h

end SMEvChain

end SafeAgents

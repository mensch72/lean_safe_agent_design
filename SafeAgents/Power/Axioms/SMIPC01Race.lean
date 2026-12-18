import SafeAgents.Power.Axioms.SMIPC01
import SafeAgents.Power.Axioms.SMSuffStatic
import SafeAgents.Models.Domains.Parallel.ProductProof

/-!
# Admissible race products with a static component on the SemiMarkov domain (wave 11)

The race product `parA` of two forms (`SafeAgents/Models/Domains/Parallel/Product.lean`) whose
second form has no draws (a static component) runs the moves of the first form, with the second
standing still: every draw of the product is a draw of component 1 at the phase `in₁ q`
(`EventGameForm.parPre_charges_static`), and every move is a move of component 1
(`EventGameForm.parA_isMove_static`).  Hence the event times of the product are those of
component 1 against the time of component 2 (`parA_eventTimes_static`), and when the second
signature has no event types the fresh pairs of start states are start states of the product
(`parA_freshStart_static`).

On these laws the file builds an admissible race product (`TimedSit.ParAdm`) of the gadget of
`SafeAgents/Power/Axioms/SMIPC01Gadget.lean` and a static situation `SMIPC01.stat k` with one state
and `k` goals that hold there (`SMIPC01.parAdm`), and from it the static multiples of every
capability object with the form `SMGACForm` (`SMIPC01.smStaticMultiples`): a static pair realises
`m`, `k` ones and `k • m` together.
-/

namespace SafeAgents

namespace EventGameForm

section Static

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type} [Ring K] [LinearOrder K] [DecidableEq X₁]
  [DecidableEq X₂] (G₁ : EventGameForm S₁ X₁ K D) (G₂ : EventGameForm S₂ X₂ K D)
  (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K)

/-- **The draws of the race product with a second form without draws**: every draw of the
product is a draw `(e, y₁)` of component 1 at its state, carried to the phase `in₁ q`, and the
time of the product state is the later of the two component times.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, the component states, the scalars and the
  laws of waiting times (implicit)
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`: as in `parPre`
* `G₁`, `G₂`: the two forms
* `t₁`, `τ₁`: the times and event times of component 1
* `t₂`, `τ₂`: the times and event times of component 2
* `hst`: the second form charges no draw
* `x`: the product state (implicit)
* `p`: the draw (implicit)
* `h`: `parPre G₁ G₂ t₁ τ₁ τ₂ x` charges `p`

The result is the existence of `e`, `y₁` and `q` with `(e, y₁)` charged by `G₁.pre x.1`,
`p = (inl e, (y₁, x.2.1, in₁ q))` and `parTime t₁ t₂ x = max (t₁ x.1) (t₂ x.2.1)`. -/
theorem parPre_charges_static (hst : ∀ x p, ¬ (G₂.pre x).Charges p)
    {x : ParState S₁ S₂ X₁ X₂} {p : (S₁.E ⊕ S₂.E) × ParState S₁ S₂ X₁ X₂}
    (h : (parPre G₁ G₂ t₁ τ₁ τ₂ x).Charges p) :
    ∃ e y₁ q, (G₁.pre x.1).Charges (e, y₁) ∧ p = (.inl e, (y₁, x.2.1, .in₁ q)) ∧
      parTime t₁ t₂ x = max (t₁ x.1) (t₂ x.2.1) := by
  obtain ⟨x₁, x₂, φ⟩ := x
  have hl₁ : ∀ c, (parLaw₁ G₁ (x₁, x₂, φ)).Charges c → (G₁.pre x₁).Charges c := by
    intro c hc
    cases φ <;> simp only [parLaw₁] at hc <;> try exact hc
    split_ifs at hc with h'
    · rwa [FinDist.Charges.of_pure hc]
    · exact absurd hc (FinDist.not_charges_zero _)
  have hl₂ : ∀ c, ¬ (parLaw₂ G₂ (x₁, x₂, φ)).Charges c := by
    intro c hc
    cases φ <;> simp only [parLaw₂] at hc <;> try exact hst _ _ hc
    split_ifs at hc with h'
    · exact hst _ _ h'
    · exact FinDist.not_charges_zero _ hc
  cases φ with
  | in₁ q =>
    obtain ⟨c, hc, rfl⟩ := FinDist.charges_map_iff.1 h
    exact ⟨c.1, c.2, q, hc, rfl, rfl⟩
  | in₂ q =>
    obtain ⟨c, hc, -⟩ := FinDist.charges_map_iff.1 h
    exact absurd hc (hst _ _)
  | joint₁ old p₂ =>
    simp only [parPre] at h
    split_ifs at h with hg
    · exact absurd hg.1 (hst _ _)
    · exact absurd h (FinDist.not_charges_zero _)
  | jointMid new p₂ =>
    simp only [parPre] at h
    split_ifs at h with hg
    · exact absurd hg.1 (hst _ _)
    · exact absurd h (FinDist.not_charges_zero _)
  | joint₂ new =>
    simp only [parPre] at h
    split_ifs at h
    · obtain ⟨c, hc, -⟩ := FinDist.charges_map_iff.1 h
      exact absurd hc (hst _ _)
    · exact absurd h (FinDist.not_charges_zero _)
  | fresh =>
    rcases FinDist.race_charges_draws h with ⟨c, q, hc, rfl⟩ | ⟨c, q, hc, -⟩ | ⟨c, c₂, -, hc, -⟩
    · exact ⟨c.1, c.2, q, hl₁ c hc, rfl, rfl⟩
    · exact absurd hc (hl₂ c)
    · exact absurd hc (hl₂ c₂)
  | pend₁ p₁ =>
    rcases FinDist.race_charges_draws h with ⟨c, q, hc, rfl⟩ | ⟨c, q, hc, -⟩ | ⟨c, c₂, -, hc, -⟩
    · exact ⟨c.1, c.2, q, hl₁ c hc, rfl, rfl⟩
    · exact absurd hc (hl₂ c)
    · exact absurd hc (hl₂ c₂)
  | pend₂ p₂ =>
    rcases FinDist.race_charges_draws h with ⟨c, q, hc, rfl⟩ | ⟨c, q, hc, -⟩ | ⟨c, c₂, -, hc, -⟩
    · exact ⟨c.1, c.2, q, hl₁ c hc, rfl, rfl⟩
    · exact absurd hc (hl₂ c)
    · exact absurd hc (hl₂ c₂)

variable [NoWait D] (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (fixed : K → D)

/-- **The moves of the race product with a second form without draws** are moves of
component 1, outside a joint event, with component 2 standing still at the state of the source.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA` (implicit)
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `t₁`, `τ₁`, `t₂`, `τ₂`, `μ`, `κ`, `fixed`: the data of `parA`
* `hst`: the second form charges no draw
* `m`: the move (implicit)
* `h`: `m` is a move of `parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂`

The result is the existence of a move `⟨x₁, e₁, y₁, a₁, x₁'⟩` of `G₁` and of `q` with
`m.src.1 = x₁`, the time of the source the later of `t₁ x₁` and `t₂ m.src.2.1`,
`m.e = inl e₁`, `m.y = (y₁, m.src.2.1, in₁ q)`, `m.a = inl a₁`, and the landing at
`(x₁', m.src.2.1, after₁ q)` if the move ends the event and at `(x₁', m.src.2.1, in₁ q)`
otherwise. -/
theorem parA_isMove_static (hst : ∀ x p, ¬ (G₂.pre x).Charges p)
    {m : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)}
    (h : (parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂).IsMove m) :
    ∃ x₁ e₁ y₁ a₁ x₁' q, G₁.IsMove ⟨x₁, e₁, y₁, a₁, x₁'⟩ ∧ m.src.1 = x₁ ∧
      parTime t₁ t₂ m.src = max (t₁ x₁) (t₂ m.src.2.1) ∧ m.e = .inl e₁ ∧
      m.y = (y₁, m.src.2.1, .in₁ q) ∧ m.a = .inl a₁ ∧
      m.dst = if G₁.wp e₁ y₁ then (x₁', m.src.2.1, ParPhase.after₁ q)
        else (x₁', m.src.2.1, .in₁ q) := by
  obtain ⟨src, e, y, a, dst⟩ := m
  have hm : ParMatched G₂ μ κ := fun x p hp => absurd hp (hst x p)
  rcases parA_isMove_cases (G₁ := G₁) (G₂ := G₂) (t₁ := t₁) (τ₁ := τ₁) (τ₂ := τ₂) hm h with
    ⟨x₁, x₂, e₁, y₁, a₁, x₁', q, hmv, h1, h2, -, ht, he, hy, ha, hd⟩ | hc | hc | hc
  · subst h2
    exact ⟨x₁, e₁, y₁, a₁, x₁', q, hmv, h1, ht, he, hy, ha, hd⟩
  · obtain ⟨_, _, _, _, _, _, _, hmv, _⟩ := hc
    exact absurd hmv.1 (hst _ _)
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hc, _⟩ := hc
    exact absurd hc (hst _ _)
  · obtain ⟨_, _, _, _, _, _, _, hmv, _⟩ := hc
    exact absurd hmv.1 (hst _ _)

/-- **The event times of the race product with a second form without draws**: the later of the
two times at the states and the winner's event time, from the event times of component 1.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA` (implicit)
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `t₁`, `τ₁`, `t₂`, `τ₂`, `μ`, `κ`, `fixed`: the data of `parA`
* `hst`: the second form charges no draw
* `he₁`: `t₁` and `τ₁` are event times of `G₁`

The result is `EventTimes` of `parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂` for `parTime t₁ t₂` and
`parEventTime t₁ τ₁ t₂ τ₂`. -/
theorem parA_eventTimes_static (hst : ∀ x p, ¬ (G₂.pre x).Charges p)
    (he₁ : EventTimes G₁ t₁ τ₁) :
    EventTimes (parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂) (parTime t₁ t₂)
      (parEventTime t₁ τ₁ t₂ τ₂) where
  land_time := by
    intro m hm hwp
    obtain ⟨x₁, e₁, y₁, a₁, x₁', q, hmv, -, -, he, hy, -, hd⟩ :=
      parA_isMove_static G₁ G₂ t₁ τ₁ t₂ τ₂ μ κ fixed hst hm
    have hw : G₁.wp e₁ y₁ = true := by
      rw [he, hy] at hwp
      simpa [parA, parWp, ParPhase.isJoint₁] using hwp
    have hl := he₁.land_time _ hmv hw
    simp only at hl
    rw [hd, hy]
    simp only [hw, ↓reduceIte]
    cases q <;> simp [parTime, parEventTime, ParPhase.after₁, hl]
  keep := by
    intro m hm hwp p hp
    obtain ⟨x₁, e₁, y₁, a₁, x₁', q, hmv, -, -, he, hy, -, hd⟩ :=
      parA_isMove_static G₁ G₂ t₁ τ₁ t₂ τ₂ μ κ fixed hst hm
    have hw : G₁.wp e₁ y₁ = false := by
      rw [he, hy] at hwp
      simpa [parA, parWp, ParPhase.isJoint₁] using hwp
    simp only [hd, hw, Bool.false_eq_true, ↓reduceIte] at hp
    obtain ⟨e', y', q', hc, rfl, -⟩ := parPre_charges_static G₁ G₂ t₁ τ₁ t₂ τ₂ hst hp
    have hk := he₁.keep _ hmv hw (e', y') hc
    simp only at hk
    rw [hy]
    simp [parEventTime, hk]
  not_past := by
    intro x p hp
    obtain ⟨e, y₁, q, hc, rfl, ht⟩ := parPre_charges_static G₁ G₂ t₁ τ₁ t₂ τ₂ hst hp
    rw [ht]
    exact max_le_max (he₁.not_past _ _ hc) le_rfl

/-- **The fresh pairs of start states are start states of the race product** with a second form
without draws, when the second signature has no event types (so that no draw is ever pending)
and every state of component 2 is a start state.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA` (implicit)
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `t₁`, `τ₁`, `t₂`, `τ₂`, `μ`, `κ`, `fixed`: the data of `parA`
* `hst`: the second form charges no draw
* `hE`: the second signature has no event types
* `start₁`: the start states of component 1 (implicit)
* `start₂`: the start states of component 2 (implicit)
* `hs₁`: `start₁` are start states of `G₁`
* `hs₂`: every state of component 2 is a start state

The result is `StartStates (parFreshStart start₁ start₂)` of `parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂`.
-/
theorem parA_freshStart_static (hst : ∀ x p, ¬ (G₂.pre x).Charges p) (hE : IsEmpty S₂.E)
    {start₁ : X₁ → Bool} {start₂ : X₂ → Bool} (hs₁ : G₁.StartStates start₁)
    (hs₂ : ∀ x, start₂ x = true) :
    (parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂).StartStates (parFreshStart start₁ start₂) where
  wp_lands := by
    intro m hm hwp
    obtain ⟨x₁, e₁, y₁, a₁, x₁', q, hmv, -, -, he, hy, -, hd⟩ :=
      parA_isMove_static G₁ G₂ t₁ τ₁ t₂ τ₂ μ κ fixed hst hm
    have hw : G₁.wp e₁ y₁ = true := by
      rw [he, hy] at hwp
      simpa [parA, parWp, ParPhase.isJoint₁] using hwp
    have hq : q = none := by
      rcases q with _ | ⟨e₂, _⟩
      · rfl
      · exact (IsEmpty.false e₂).elim
    subst hq
    have hl := hs₁.wp_lands _ hmv hw
    simp only at hl
    rw [hd]
    simp [hw, parFreshStart, ParPhase.after₁, ParPhase.isFresh, hl, hs₂]
  sub_lands := by
    intro m hm hwp
    obtain ⟨x₁, e₁, y₁, a₁, x₁', q, hmv, -, -, he, hy, -, hd⟩ :=
      parA_isMove_static G₁ G₂ t₁ τ₁ t₂ τ₂ μ κ fixed hst hm
    have hw : G₁.wp e₁ y₁ = false := by
      rw [he, hy] at hwp
      simpa [parA, parWp, ParPhase.isJoint₁] using hwp
    rw [hd]
    simp [hw, parFreshStart, ParPhase.isFresh]

end Static

end EventGameForm

/-- **The pair of two listed goal sets is listed**: the pairs of the list product, the target
reading both component states, the product of the volumes.

* `Γ₁`, `Γ₂`, `X₁`, `X₂`, `P`, `K`: the goal labels, the component states, the phases and the
  scalars (implicit)
* `[Mul K]`: the volumes are multiplied
* `gs₁`, `tg₁`, `v₁`: the goals, targets and volumes of component 1
* `gs₂`, `tg₂`, `v₂`: the goals, targets and volumes of component 2

The result is `(GoalSet.listed gs₁ tg₁ v₁).par (GoalSet.listed gs₂ tg₂ v₂)` equal to
`GoalSet.listed (gs₁ ×ˢ gs₂) (fun g x => tg₁ g.1 x.1 && tg₂ g.2 x.2.1) (fun g => v₁ g.1 * v₂ g.2)`.
-/
theorem GoalSet.par_listed {Γ₁ Γ₂ X₁ X₂ P K : Type} [Mul K] (gs₁ : List Γ₁)
    (tg₁ : Γ₁ → X₁ → Bool) (v₁ : Γ₁ → K) (gs₂ : List Γ₂) (tg₂ : Γ₂ → X₂ → Bool) (v₂ : Γ₂ → K) :
    ((GoalSet.listed gs₁ tg₁ v₁).par (GoalSet.listed gs₂ tg₂ v₂) :
        GoalSet (Γ₁ × Γ₂) (Γ₁ × Γ₂) (X₁ × X₂ × P) K)
      = GoalSet.listed (gs₁ ×ˢ gs₂) (fun g x => tg₁ g.1 x.1 && tg₂ g.2 x.2.1)
          (fun g => v₁ g.1 * v₂ g.2) := by
  have hc : (fun g : Γ₁ × Γ₂ => g.1 ∈ gs₁ ∧ g.2 ∈ gs₂) = fun g => g ∈ gs₁ ×ˢ gs₂ := by
    funext g
    exact propext List.mem_product.symm
  simp only [GoalSet.par, GoalSet.listed, Meaning.par, List.zip_cons_cons, List.zip_nil_left, hc]

namespace SMIPC01

open SMGadget

/-! ### The static situation -/

/-- **The signature of the static situation**: the movers `Mv` of the gadget, of the same kinds,
no event types, one belief and one action.

It has no parameters; the result is the signature. -/
@[reducible] def statSig : GameSig where
  M := Mv
  E := Empty
  B := Unit
  A := Unit
  kind := fun
    | .chance => Kind.chance
    | _ => Kind.player
  owner := fun e => e.elim
  menu := fun _ _ => [()]

/-- **The world model of the static situation**: one state, no draws, no wait, rank 0.

It has no parameters; the result is the world model over ℝ. -/
noncomputable def statWorld : WorldModel statSig Unit ℝ where
  info := fun _ _ => ()
  pre := fun _ => FinDist.zero
  land := fun _ _ _ => FinDist.zero
  hold := fun _ => WaitLaw.none
  wp := fun _ _ => true
  rank := fun _ => 0
  importance := FinDist.zero

/-- **The record of the static situation**: the robot is `robot`, the relevant human `human`;
every mover has the listed goals `i : Fin k`, each of which holds at the one state, with the
volume 1; no believed behaviour is charged; every weight is 1.

* `k`: the number of goals

The result is the record over ℝ. -/
noncomputable def statRecord (k : ℕ) :
    HumanModel statSig (GoalSet (Fin k) (Fin k) Unit ℝ) (Fin k) Unit ℝ where
  own := fun i => decide (i = Mv.robot)
  relevant := fun _ => [Mv.human]
  goals := fun _ => GoalSet.listed (List.finRange k) (fun _ _ => true) fun _ => 1
  cond := fun _ _ _ _ => FinDist.zero
  joint := fun _ _ => FinDist.zero
  weight := fun _ => 1

/-- **The static situation with `k` goals**: one state, which is a start state at the time 0, no
draws, and for the human `k` goals that hold there.

* `k`: the number of goals

The result is the timed situation over ℝ. -/
@[reducible] noncomputable def stat (k : ℕ) : TimedSit ℝ where
  S := statSig
  X := Unit
  Γ := Fin k
  decX := inferInstance
  W := statWorld
  H := statRecord k
  r := Mv.robot
  humans := [Mv.human]
  start := fun _ => true
  π := fun e _ => e.elim
  t := fun _ => 0
  τ := fun _ => 0

/-- The static situation charges no draw.

* `x`: the state
* `p`: the draw

The result is `¬ (statWorld.pre x).Charges p`. -/
theorem stat_noCharges (x : Unit) (p : Empty × Unit) : ¬ (statWorld.pre x).Charges p :=
  FinDist.not_charges_zero _

/-- The form of the static situation is well formed.

It has no parameters; the result is `statWorld.toEventGameForm.WF`. -/
theorem stat_gameWF : statWorld.toEventGameForm.WF where
  pre_nonneg := fun _ p hp => by simp [statWorld, FinDist.zero] at hp
  pre_mass := fun _ => Or.inl rfl
  menu_ok := fun _ p hp => absurd hp (stat_noCharges _ _)
  chance_forced := fun _ p hp => absurd hp (stat_noCharges _ _)
  land_prob := fun _ p hp => absurd hp (stat_noCharges _ _)
  rank_lt := fun _ hm => absurd hm.1 (stat_noCharges _ _)
  hold_wf := fun _ hm => absurd hm.1 (stat_noCharges _ _)

/-- The record of the static situation is well formed.

* `k`: the number of goals

The result is `(statRecord k).WF statWorld.toEventGameForm GoalSet.toGoalFamily`. -/
theorem stat_recordWF (k : ℕ) :
    (statRecord k).WF statWorld.toEventGameForm GoalSet.toGoalFamily where
  own_player := by intro i hi; cases i <;> simp_all [statRecord]
  relevant_nodup := by intro _; simp [statRecord]
  relevant_believed := by
    intro _ i hi
    simp [statRecord] at hi
    subst hi
    simp [believed, statRecord]
  joint_isPolicy := ⟨fun e => e.elim, fun _ p hp => absurd hp (stat_noCharges _ _)⟩
  cond_isPolicy := fun _ _ _ _ _ _ _ =>
    ⟨fun e => e.elim, fun _ p hp => absurd hp (stat_noCharges _ _)⟩

/-- The static situation meets the clauses of the SemiMarkov domain.

* `k`: the number of goals

The result is `IsSemiMarkov` of the world model, the record, the robot, the humans and the start
states of `stat k`. -/
theorem stat_isSemiMarkov (k : ℕ) :
    IsSemiMarkov (stat k).W (stat k).H (stat k).r (stat k).humans (stat k).start where
  gameWF := stat_gameWF
  dataWF := ⟨stat_recordWF k, fun h _ => ⟨by intro _ _; simp [statRecord, GoalSet.listed],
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

* `k`: the number of goals

The result is `Timed WaitLaw.fixed` of the form of `stat k` for its times. -/
theorem stat_timed (k : ℕ) :
    (stat k).W.toEventGameForm.Timed WaitLaw.fixed (stat k).t (stat k).τ :=
  ⟨fun _ hm => absurd hm.1 (stat_noCharges _ _),
    ⟨fun _ hm => absurd hm.1 (stat_noCharges _ _), fun _ hm => absurd hm.1 (stat_noCharges _ _),
      fun _ _ hp => absurd hp (stat_noCharges _ _)⟩⟩

/-- **The static situation is admissible**, for at least one goal.

* `k`: the number of goals (implicit)
* `hk`: `0 < k`

The result is `(stat k).Adm`. -/
theorem stat_adm {k : ℕ} (hk : 0 < k) : (stat k).Adm := by
  refine ⟨⟨stat_isSemiMarkov k, ⟨fun e => e.elim, fun e => e.elim⟩, ?_⟩, stat_timed k⟩
  intro h _ x _
  refine ⟨⟨0, hk⟩, List.mem_finRange _, ?_⟩
  simp [HumanModel.cap, HumanModel.capability, EventGameForm.gac, statRecord, GoalSet.listed]

/-- **The static situation is static**: its one state is terminal.

* `k`: the number of goals

The result is `(stat k).IsStatic`. -/
theorem stat_static (k : ℕ) : (stat k).IsStatic := fun _ => rfl

/-! ### The race product of the gadget and the static situation -/

/-- The identity is a matching of the movers of the gadget and of the static situation.

It has no parameters; the result is `GameSig.IsMatching sig statSig id id`. -/
theorem isMatching : GameSig.IsMatching sig statSig id id :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun i => by cases i <;> rfl⟩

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
  | mid _ => exact hs.d₀_nonneg
  | goal j => exact add_nonneg hs.d₀_nonneg (hs.d_nonneg j)
  | dead j => exact add_nonneg hs.d₀_nonneg (hs.d_nonneg j)

/-- The form of the race product of the gadget and the static situation is well formed.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification (implicit)
* `hs`: `s` meets its laws
* `n`: the number of goals of the gadget
* `tgt`: the targets of the gadget
* `k`: the number of goals of the static situation

The result is the well-formedness of the form of `(sit s n tgt).par (stat k) id id`. -/
theorem race_gameWF {s : Spec ι} (hs : s.WF) (n : ℕ) (tgt : Fin n → St ι → Bool) (k : ℕ) :
    ((sit s n tgt).par (stat k) id id).W.toEventGameForm.WF :=
  EventGameForm.parA_wf (hμ := isMatching) (hm := fun _ _ hp => absurd hp (stat_noCharges _ _))
    (hfix := fun _ hd => WaitLaw.fixed_wf hd) (hnone := WaitLaw.none_wf) (hG₁ := gameWF hs)
    (hG₂ := stat_gameWF) (he₁ := (timed hs).events) (he₂ := (stat_timed k).events)

/-- The record of the race product of the gadget and the static situation is well formed.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `n`: the number of goals of the gadget
* `tgt`: the targets of the gadget
* `k`: the number of goals of the static situation

The result is the well-formedness of the record of `(sit s n tgt).par (stat k) id id`. -/
theorem race_recordWF (s : Spec ι) (n : ℕ) (tgt : Fin n → St ι → Bool) (k : ℕ) :
    ((sit s n tgt).par (stat k) id id).H.WF ((sit s n tgt).par (stat k) id id).W.toEventGameForm
      GoalSet.toGoalFamily where
  own_player := by
    intro i hi; cases i <;> simp_all [TimedSit.par, HumanModel.par, GameSig.par, record,
        statRecord, List.filter]
  relevant_nodup := by intro _; simp [TimedSit.par, HumanModel.par, GameSig.par, record,
      statRecord, List.filter]
  relevant_believed := by
    intro _ i hi
    obtain rfl : i = Mv.human := List.mem_singleton.1 (by
      simpa [TimedSit.par, HumanModel.par, GameSig.par, record, statRecord, List.filter] using hi)
    simp [TimedSit.par, believed, HumanModel.par, GameSig.par, record, statRecord, List.filter]
  joint_isPolicy := by
    refine ⟨fun e he => ?_, fun _ p _ hg => ?_⟩
    · rcases e with e | e
      · simp [TimedSit.par, believed, HumanModel.par, GameSig.par, record, statRecord,
          List.filter] at he
      · exact e.elim
    · rcases p with ⟨e | e, _⟩
      · simp [TimedSit.par, believed, HumanModel.par, GameSig.par, record, statRecord,
          List.filter] at hg
      · exact e.elim
  cond_isPolicy := by
    intro _ _ _ _ _ _ _
    refine ⟨fun e he => ?_, fun _ p _ hg => ?_⟩
    · rcases e with e | e
      · simp [TimedSit.par, believed, HumanModel.par, GameSig.par, record, statRecord,
          List.filter] at he
      · exact e.elim
    · rcases p with ⟨e | e, _⟩
      · simp [TimedSit.par, believed, HumanModel.par, GameSig.par, record, statRecord,
          List.filter] at hg
      · exact e.elim

/-- The goals of the human in the race product of the gadget and the static situation are
listed: the pairs of `List.finRange n ×ˢ List.finRange k`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `n`: the number of goals of the gadget
* `tgt`: the targets of the gadget
* `k`: the number of goals of the static situation
* `h`: the mover

The result is the goal set of `h` in the product equal to the listed goal set of the pairs. -/
theorem race_goals (s : Spec ι) (n : ℕ) (tgt : Fin n → St ι → Bool) (k : ℕ) (h : Mv) :
    ((sit s n tgt).par (stat k) id id).H.goals h
      = GoalSet.listed (List.finRange n ×ˢ List.finRange k)
          (fun g x => tgt g.1 x.1 && true) (fun _ => 1 * 1) :=
  GoalSet.par_listed _ _ _ _ _ _

/-- **The race product of the gadget and the static situation meets the clauses of the
SemiMarkov domain**, at every start states of its form.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification (implicit)
* `hs`: `s` meets its laws
* `n`: the number of goals of the gadget (implicit)
* `tgt`: the targets of the gadget (implicit)
* `k`: the number of goals of the static situation (implicit)
* `st`: the start states (implicit)
* `hst`: `st` are start states of the form of the product

The result is `IsSemiMarkov` of the world model, the record, the robot and the humans of the
product, with the start states `st`. -/
theorem race_isSemiMarkov {s : Spec ι} (hs : s.WF) {n : ℕ} {tgt : Fin n → St ι → Bool} {k : ℕ}
    {st : ((sit s n tgt).par (stat k) id id).X → Bool}
    (hst : ((sit s n tgt).par (stat k) id id).W.toEventGameForm.StartStates st) :
    IsSemiMarkov ((sit s n tgt).par (stat k) id id).W ((sit s n tgt).par (stat k) id id).H
      ((sit s n tgt).par (stat k) id id).r ((sit s n tgt).par (stat k) id id).humans st where
  gameWF := race_gameWF hs n tgt k
  dataWF := by
    refine ⟨race_recordWF s n tgt k, fun h _ => ?_⟩
    rw [show ((sit s n tgt).par (stat k) id id).H.goals h = _ from race_goals s n tgt k h]
    exact ⟨by intro _ _; simp [GoalSet.listed], by intro _ _ _ _; rfl,
      by intro _ _ _ hm; simp [GoalSet.listed] at hm⟩
  flat := by
    intro _ h _
    rw [show ((sit s n tgt).par (stat k) id id).H.goals h = _ from race_goals s n tgt k h]
    intro _ _
    simp [GoalSet.listed]
  posWeights := by intro _ _ _; simp [TimedSit.par, HumanModel.par, record]
  robot := by
    intro i; cases i <;> simp [TimedSit.par, HumanModel.par, GameSig.par, record, statRecord,
        List.filter]
  relevant_eq := by intro _; simp [TimedSit.par, HumanModel.par, GameSig.par, record, statRecord,
      List.filter]
  listed := by intro h _; exact ⟨_, _, _, race_goals s n tgt k h⟩
  reach := by
    intro h _ g _
    rw [show ((sit s n tgt).par (stat k) id id).H.goals h = _ from race_goals s n tgt k h]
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
* `s`: the specification
* `n`: the number of goals of the gadget
* `tgt`: the targets of the gadget
* `k`: the number of goals of the static situation

The result is `((sit s n tgt).par (stat k) id id).π.IsPolicy`. -/
theorem race_isPolicy (s : Spec ι) (n : ℕ) (tgt : Fin n → St ι → Bool) (k : ℕ) :
    ((sit s n tgt).par (stat k) id id).π.IsPolicy := by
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
* `s`: the specification (implicit)
* `hs`: `s` meets its laws
* `n`: the number of goals of the gadget
* `tgt`: the targets of the gadget
* `k`: the number of goals of the static situation

The result is `Timed WaitLaw.fixed` of the form of the product for its times. -/
theorem race_timed {s : Spec ι} (hs : s.WF) (n : ℕ) (tgt : Fin n → St ι → Bool) (k : ℕ) :
    ((sit s n tgt).par (stat k) id id).W.toEventGameForm.Timed WaitLaw.fixed
      ((sit s n tgt).par (stat k) id id).t ((sit s n tgt).par (stat k) id id).τ :=
  ⟨EventGameForm.parA_timeInState (G₁ := (world s).toEventGameForm)
      (G₂ := statWorld.toEventGameForm) (t₁ := s.time) (μ := id) (κ := id) (τ₁ := (sit s n tgt).τ)
      (τ₂ := (stat k).τ) (hm := fun _ _ hp => absurd hp (stat_noCharges _ _))
      (h₁ := (timed hs).time) (h₂ := (stat_timed k).time),
    EventGameForm.parA_eventTimes_static _ _ _ _ _ _ _ _ _ (fun _ _ => stat_noCharges _ _)
      (timed hs).events⟩

/-- The discount weight at the rate 0 of every move of the race product is 1: every move of the
product waits a fixed duration or not at all.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `n`: the number of goals of the gadget
* `tgt`: the targets of the gadget
* `k`: the number of goals of the static situation

The result is `levelCEndWeight 0` of the world model of the product equal to the weight 1. -/
theorem race_weight_zero (s : Spec ι) (n : ℕ) (tgt : Fin n → St ι → Bool) (k : ℕ) :
    levelCEndWeight 0 ((sit s n tgt).par (stat k) id id).W = fun _ => 1 := by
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
* `s`: the specification

The result is `levelCEndWeight 0 (world s)` equal to the weight 1. -/
theorem gadget_weight_zero (s : Spec ι) : levelCEndWeight 0 (world s) = fun _ => 1 := by
  funext m
  unfold levelCEndWeight
  change WaitLaw.discount 0 (expFactor 0) (WaitLaw.fixed _) = 1
  rw [levelCEnd_discount_fixed]
  simp [expFactor]

/-- **The capability with the weight 1 in the race product is that of the gadget**: at
`(x₁, (), fresh)`, for the pair `(g₁, g₂)` of goals of the human, the capability of the product is
that of `g₁` at `x₁` in the gadget (`TimedSit.par_gac_static` at the rate 0).

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification (implicit)
* `hs`: `s` meets its laws
* `n`: the number of goals of the gadget (implicit)
* `tgt`: the targets of the gadget (implicit)
* `j₀`: a goal of the gadget
* `hj₀`: its target contains every state `goal b` and `dead b`
* `k`: the number of goals of the static situation
* `g₁`: the goal of the gadget
* `g₂`: the goal of the static situation
* `x₁`: the state of the gadget

The result is the equality of the two capabilities with the weight 1 and the continuation 0. -/
theorem race_cap {s : Spec ι} (hs : s.WF) {n : ℕ} {tgt : Fin n → St ι → Bool} (j₀ : Fin n)
    (hj₀ : ∀ b, tgt j₀ (St.goal b) = true ∧ tgt j₀ (St.dead b) = true) (k : ℕ) (g₁ : Fin n)
    (g₂ : Fin k) (x₁ : St ι) :
    ((sit s n tgt).par (stat k) id id).H.cap ((sit s n tgt).par (stat k) id id).W.toEventGameForm
        (fun _ => 1) ((sit s n tgt).par (stat k) id id).π Mv.human (fun _ _ => 0) (g₁, g₂)
        (x₁, (), .fresh)
      = (sit s n tgt).H.cap (sit s n tgt).W.toEventGameForm (fun _ => 1) (sit s n tgt).π
          Mv.human (fun _ _ => 0) g₁ x₁ := by
  have hA₁ := sit_adm hs j₀ hj₀
  have hown : ∀ i, ((sit s n tgt).H.own i && (stat k).H.own (id i)) = (sit s n tgt).H.own i := by
    intro i
    cases i <;> rfl
  have hs' := (HumanModel.aimed_isPolicy (race_recordWF s n tgt k) (race_isPolicy s n tgt k)
    (x := ((x₁, (), .fresh) : ((sit s n tgt).par (stat k) id id).X)) (h := Mv.human)
    (by
      simp [TimedSit.par, HumanModel.par, record, statRecord, List.filter]
      exact List.mem_singleton_self _) (g := (g₁, g₂))
    ⟨List.mem_finRange _, List.mem_finRange _⟩ (a := (g₁, g₂))
    (List.mem_singleton_self _)).onMenu
  have hs₁ := (HumanModel.aimed_isPolicy (SMIPC01.recordWF s n tgt) (SMIPC01.isPolicy s n tgt)
    (x := x₁) (h := Mv.human) (List.mem_singleton_self _) (g := g₁) (List.mem_finRange g₁)
    (a := g₁) (List.mem_singleton_self _)).onMenu
  have hpol : ∀ e y, ((sit s n tgt).par (stat k) id id).H.aimed
      ((sit s n tgt).par (stat k) id id).W.toEventGameForm ((sit s n tgt).par (stat k) id id).π
        Mv.human (g₁, g₂) (Sum.inl e) (y, (), .in₁ none)
        = ((sit s n tgt).H.aimed (sit s n tgt).W.toEventGameForm (sit s n tgt).π Mv.human g₁
            e y).map (β := ((sit s n tgt).par (stat k) id id).S.A) Sum.inl := fun e y =>
    TimedSit.par_closeWith_inl (sit s n tgt) (stat k) id id hown ((sit s n tgt).H.cond Mv.human g₁)
      ((stat k).H.cond Mv.human g₂) e (y, (), .in₁ none)
  have key := TimedSit.par_gac_static (sit s n tgt) (stat k) id id hA₁ (stat_static k)
    (race_gameWF hs n tgt k).rank_lt 0 _ hs' _ hs₁ () hpol (fun x => tgt g₁ x.1 && true)
    (tgt g₁) (fun v φ => by simp) x₁ (time_nonneg hs x₁) .fresh (Or.inl rfl)
  rw [race_weight_zero, show levelCEndWeight 0 (sit s n tgt).W = fun _ => 1 from
    gadget_weight_zero s] at key
  exact key

/-- **Weak coverage of the race product** at the fresh pairs of start states: the goal of the
gadget with a positive capability there, paired with a goal of the static situation.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification (implicit)
* `hs`: `s` meets its laws
* `n`: the number of goals of the gadget (implicit)
* `tgt`: the targets of the gadget (implicit)
* `j₀`: a goal of the gadget
* `hj₀`: its target contains every state `goal b` and `dead b`
* `k`: the number of goals of the static situation (implicit)
* `hk`: `0 < k`

The result is `WeakCoverage` of the product at `parFreshStart` of the two start states. -/
theorem race_weakCoverage {s : Spec ι} (hs : s.WF) {n : ℕ} {tgt : Fin n → St ι → Bool}
    (j₀ : Fin n) (hj₀ : ∀ b, tgt j₀ (St.goal b) = true ∧ tgt j₀ (St.dead b) = true) {k : ℕ}
    (hk : 0 < k) :
    WeakCoverage ((sit s n tgt).par (stat k) id id).W ((sit s n tgt).par (stat k) id id).H
      ((sit s n tgt).par (stat k) id id).π ((sit s n tgt).par (stat k) id id).humans
      (parFreshStart (sit s n tgt).start (stat k).start) := by
  rintro h hh ⟨x₁, ⟨⟩, φ⟩ hx
  obtain rfl : h = Mv.human := List.mem_singleton.1 hh
  cases φ <;> simp [parFreshStart, ParPhase.isFresh] at hx
  obtain ⟨g₁, hg₁, hpos⟩ := (sit_adm hs j₀ hj₀).1.2.2 Mv.human (List.mem_singleton_self _) x₁ rfl
  refine ⟨(g₁, ⟨0, hk⟩), ⟨hg₁, List.mem_finRange _⟩, ?_⟩
  exact lt_of_lt_of_eq hpos (race_cap hs j₀ hj₀ k g₁ ⟨0, hk⟩ x₁).symm

/-- **The race product of the gadget and the static situation is admissible** (`ParAdm`).

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification (implicit)
* `hs`: `s` meets its laws
* `n`: the number of goals of the gadget (implicit)
* `tgt`: the targets of the gadget (implicit)
* `j₀`: a goal of the gadget
* `hj₀`: its target contains every state `goal b` and `dead b`
* `k`: the number of goals of the static situation (implicit)
* `hk`: `0 < k`

The result is `(sit s n tgt).ParAdm (stat k) id id`. -/
theorem race_parAdm {s : Spec ι} (hs : s.WF) {n : ℕ} {tgt : Fin n → St ι → Bool} (j₀ : Fin n)
    (hj₀ : ∀ b, tgt j₀ (St.goal b) = true ∧ tgt j₀ (St.dead b) = true) {k : ℕ} (hk : 0 < k) :
    (sit s n tgt).ParAdm (stat k) id id :=
  ⟨⟨race_isSemiMarkov hs (EventGameForm.parA_startStates (G₁ := (world s).toEventGameForm)
      (G₂ := statWorld.toEventGameForm) (t₁ := s.time) (τ₁ := s.etime) (τ₂ := fun _ => 0)),
    race_isPolicy s n tgt k, race_weakCoverage hs j₀ hj₀ hk⟩, race_timed hs n tgt k⟩

/-- **The race product with the fresh pairs of start states as its start states**: the race
product of the gadget and the static situation, with `parFreshStart` in place of `parStart`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `n`: the number of goals of the gadget
* `tgt`: the targets of the gadget
* `k`: the number of goals of the static situation

The result is the timed situation over ℝ. -/
@[reducible] noncomputable def raceFresh (s : Spec ι) (n : ℕ) (tgt : Fin n → St ι → Bool)
    (k : ℕ) : TimedSit ℝ :=
  { (sit s n tgt).par (stat k) id id with
    start := parFreshStart (sit s n tgt).start (stat k).start }

/-- **The race product with the fresh pairs of start states is admissible**: with the second
signature without event types no draw is pending, and the end of an event of the gadget lands at
a fresh pair (`EventGameForm.parA_freshStart_static`).

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification (implicit)
* `hs`: `s` meets its laws
* `n`: the number of goals of the gadget (implicit)
* `tgt`: the targets of the gadget (implicit)
* `j₀`: a goal of the gadget
* `hj₀`: its target contains every state `goal b` and `dead b`
* `k`: the number of goals of the static situation (implicit)
* `hk`: `0 < k`

The result is `(raceFresh s n tgt k).Adm`. -/
theorem raceFresh_adm {s : Spec ι} (hs : s.WF) {n : ℕ} {tgt : Fin n → St ι → Bool} (j₀ : Fin n)
    (hj₀ : ∀ b, tgt j₀ (St.goal b) = true ∧ tgt j₀ (St.dead b) = true) {k : ℕ} (hk : 0 < k) :
    (raceFresh s n tgt k).Adm :=
  ⟨⟨race_isSemiMarkov hs (EventGameForm.parA_freshStart_static (world s).toEventGameForm
      statWorld.toEventGameForm s.time s.etime (fun _ => 0) (fun _ => 0) id id WaitLaw.fixed
      (fun _ _ => stat_noCharges _ _) inferInstance
      (SMIPC01.isSemiMarkov (n := n) (tgt := tgt) hs).starts
      (fun _ => rfl)),
    race_isPolicy s n tgt k, race_weakCoverage hs j₀ hj₀ hk⟩, race_timed hs n tgt k⟩

/-- **The gadget and the static situation are a static pair** (`StaticPairSM`) at `root` and the
one state.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification (implicit)
* `hs`: `s` meets its laws
* `n`: the number of goals of the gadget (implicit)
* `tgt`: the targets of the gadget (implicit)
* `j₀`: a goal of the gadget
* `hj₀`: its target contains every state `goal b` and `dead b`
* `k`: the number of goals of the static situation (implicit)
* `hk`: `0 < k`

The result is `StaticPairSM (sit s n tgt) (stat k) id id St.root ()`. -/
theorem race_staticPair {s : Spec ι} (hs : s.WF) {n : ℕ} {tgt : Fin n → St ι → Bool}
    (j₀ : Fin n) (hj₀ : ∀ b, tgt j₀ (St.goal b) = true ∧ tgt j₀ (St.dead b) = true) {k : ℕ}
    (hk : 0 < k) : StaticPairSM (sit s n tgt) (stat k) id id St.root () :=
  ⟨sit_adm hs j₀ hj₀, stat_adm hk, race_parAdm hs j₀ hj₀ hk, stat_static k, rfl, rfl, rfl, rfl⟩

end Race

/-! ### The values -/

/-- **The law of the hitting time in the static situation**: the goal holds at once.

* `k`: the number of goals (implicit)
* `i`: the goal

The result is `(stat k).hitTimeLaw Mv.human i ()` equal to the law of `some (0 − 0)`. -/
theorem stat_hitTimeLaw {k : ℕ} (i : Fin k) :
    (stat k).hitTimeLaw Mv.human i () = FinDist.pure (some ((0 : ℝ) - 0)) := rfl

/-- **The power of the form `SMGACForm` at the rate `ω = −log a`**: at the start states of an
admissible timed situation, `f` of the object is the object `levelCEndGAC ω`.

* `C`: the capability object (implicit)
* `f`: the strictly increasing function of the form
* `a`: the base of the form
* `ha0`: `0 < a`
* `hform`: the equation of the form
* `σ`: the timed situation
* `h`: the human
* `g`: the goal
* `x`: the state
* `hA`: `σ` is admissible
* `hg`: `g` is a goal of the counted human `h`
* `hx`: `x` is a start state

The result is `f (σ.capv C h g x) = σ.capv (levelCEndGAC (-Real.log a)) h g x`. -/
theorem form_eq_levelCEnd {C : GACObject ℝ} (f : ℝ → ℝ) (a : ℝ) (ha0 : 0 < a)
    (hform : ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true →
      f (σ.capv C h g x) = (σ.hitTimeLaw h g x).expect fun o => match o with
        | some k => Real.rpow a k
        | none => 0)
    (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X) (hA : σ.Adm) (hg : σ.IsGoal h g)
    (hx : σ.start x = true) :
    f (σ.capv C h g x) = σ.capv (levelCEndGAC (-Real.log a)) h g x := by
  rw [hform σ h g x hA hg hx, σ.levelCEnd_capv_hitTime _ hA hg hx]
  refine FinDist.expect_congr _ _ _ fun o _ _ => ?_
  rcases o.1 with _ | d
  · rfl
  · change Real.rpow a d = expFactor (-Real.log a) d
    rw [expFactor, show Real.rpow a d = a ^ d from rfl, Real.rpow_def_of_pos ha0]
    congr 1
    ring

/-- **The goals of the static situation have the capability 1**, for a capability object with
the form `SMGACForm` whose values on the timed part lie in `[0, 1]`: the goal holds at once.

* `C`: the capability object (implicit)
* `hF`: `C` has the form `SMGACForm`
* `hmem`: `C` lies in `[0, 1]` at the start states of the admissible timed situations
* `k`: the number of goals (implicit)
* `hk`: `0 < k`
* `i`: the goal

The result is `(stat k).capv C Mv.human i () = 1`. -/
theorem stat_capv {C : GACObject ℝ} (hF : SMGACForm C)
    (hmem : ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true → σ.capv C h g x ∈ Set.Icc (0 : ℝ) 1)
    {k : ℕ} (hk : 0 < k) (i : Fin k) : (stat k).capv C Mv.human i () = 1 := by
  obtain ⟨f, a, -, hfm, -, hf1, -, -, hform⟩ := hF
  have hg : (stat k).IsGoal Mv.human i := ⟨List.mem_singleton_self _, List.mem_finRange i⟩
  have he := hform (stat k) Mv.human i () (stat_adm hk) hg rfl
  rw [stat_hitTimeLaw, FinDist.expect_pure] at he
  have h1 : f ((stat k).capv C Mv.human i ()) = f 1 := by
    rw [he, hf1]
    show Real.rpow a ((0 : ℝ) - 0) = 1
    rw [sub_self]
    exact Real.rpow_zero a
  exact hfm.injOn (hmem _ _ _ _ (stat_adm hk) hg rfl) ⟨zero_le_one, le_rfl⟩ h1

section Race

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The capabilities in the race product are those of the gadget**, for a capability object
with the form `SMGACForm` whose values on the timed part lie in `[0, 1]`: at
`(root, (), fresh)`, the pair `(j, i)` has the capability of `j` at `root` in the gadget.  With
`ω = −log a`, `f` of either is the object `levelCEndGAC ω` (`form_eq_levelCEnd`), and these agree
(`TimedSit.par_capv_static`); `f` is injective on `[0, 1]`.

* `C`: the capability object (implicit)
* `hF`: `C` has the form `SMGACForm`
* `hmem`: `C` lies in `[0, 1]` at the start states of the admissible timed situations
* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification (implicit)
* `hs`: `s` meets its laws
* `n`: the number of goals of the gadget (implicit)
* `tgt`: the targets of the gadget (implicit)
* `j₀`: a goal of the gadget
* `hj₀`: its target contains every state `goal b` and `dead b`
* `k`: the number of goals of the static situation (implicit)
* `hk`: `0 < k`
* `j`: the goal of the gadget
* `i`: the goal of the static situation

The result is `(raceFresh s n tgt k).capv C Mv.human (j, i) (root, (), fresh)` equal to
`(sit s n tgt).capv C Mv.human j root`. -/
theorem race_capv {C : GACObject ℝ} (hF : SMGACForm C)
    (hmem : ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true → σ.capv C h g x ∈ Set.Icc (0 : ℝ) 1)
    {s : Spec ι} (hs : s.WF) {n : ℕ} {tgt : Fin n → St ι → Bool} (j₀ : Fin n)
    (hj₀ : ∀ b, tgt j₀ (St.goal b) = true ∧ tgt j₀ (St.dead b) = true) {k : ℕ} (hk : 0 < k)
    (j : Fin n) (i : Fin k) :
    (raceFresh s n tgt k).capv C Mv.human (j, i) (St.root, (), .fresh)
      = (sit s n tgt).capv C Mv.human j St.root := by
  obtain ⟨f, a, -, hfm, -, -, ha0, -, hform⟩ := hF
  have hA' := raceFresh_adm hs j₀ hj₀ hk
  have hA₁ := sit_adm hs j₀ hj₀
  have hg' : (raceFresh s n tgt k).IsGoal Mv.human (j, i) :=
    ⟨List.mem_singleton_self _, List.mem_finRange j, List.mem_finRange i⟩
  have hg₁ : (sit s n tgt).IsGoal Mv.human j := ⟨List.mem_singleton_self _, List.mem_finRange j⟩
  have hx' : (raceFresh s n tgt k).start (St.root, (), .fresh) = true := rfl
  have e₁ := form_eq_levelCEnd f a ha0 hform _ _ _ _ hA' hg' hx'
  have e₂ := form_eq_levelCEnd f a ha0 hform _ _ _ St.root hA₁ hg₁ rfl
  have e₃ := TimedSit.par_capv_static (sit s n tgt) (stat k) id id (-Real.log a)
    (race_staticPair hs j₀ hj₀ hk) (h := Mv.human) (List.mem_singleton_self _)
    (gs₁ := List.finRange n) (tg₁ := tgt) (vol₁ := fun _ => 1) rfl (gs₂ := List.finRange k)
    (tg₂ := fun _ _ => true) (vol₂ := fun _ => 1) rfl (List.mem_finRange j) (List.mem_finRange i)
  have h : f ((raceFresh s n tgt k).capv C Mv.human (j, i) (St.root, (), .fresh))
      = f ((sit s n tgt).capv C Mv.human j St.root) := by
    rw [e₁, e₂]
    exact e₃.trans (by simp)
  exact hfm.injOn (hmem _ _ _ _ hA' hg' hx') (hmem _ _ _ St.root hA₁ hg₁ rfl) h

end Race

/-- **The profile of the pairs is `k` copies of the profile of the first entries**: the values of
the first entries over the list product, as a multiset.

* `α`, `β`: the two types of entries (implicit)
* `l₁`, `l₂`: the two lists
* `p`: the value of a first entry

The result is `↑((l₁ ×ˢ l₂).map fun g => p g.1) = l₂.length • ↑(l₁.map p)`. -/
theorem coe_map_product_fst {α β : Type} (l₁ : List α) (l₂ : List β) (p : α → ℝ) :
    (((l₁ ×ˢ l₂).map fun g => p g.1 : List ℝ) : Multiset ℝ)
      = l₂.length • ((l₁.map p : List ℝ) : Multiset ℝ) := by
  induction l₁ with
  | nil => simp
  | cons a l ih =>
    rw [List.product_cons, List.map_append, ← Multiset.coe_add, ih, List.map_cons,
      ← Multiset.cons_coe, Multiset.nsmul_cons, Multiset.nsmul_singleton, List.map_map]
    congr 1
    simp [Function.comp_def]
    exact Multiset.coe_replicate _ _

end SMIPC01

/-- **Static race products realise the multiples of the profiles on `[0, 1]`** [proved], for
every capability object with the form `SMGACForm` whose values on the timed part lie in
`[0, 1]`: the gadget `SMIPC01.sit` realising `m` at `root` (`SMIPC01.realise_sit`) and the static
situation `SMIPC01.stat k` are a static pair (`SMIPC01.race_staticPair`), and the race product,
read with the fresh pairs of start states (`SMIPC01.raceFresh`), realises `k • m`
(`SMIPC01.race_capv`).

* `C`: the capability object (implicit)
* `I`: the individual power object
* `hF`: `C` has the form `SMGACForm`
* `hmem`: `C` lies in `[0, 1]` at the start states of the admissible timed situations

The result is `SMStaticMultiples C I`. -/
theorem smStaticMultiples {C : GACObject ℝ} (I : IPObject ℝ) (hF : SMGACForm C)
    (hmem : ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true → σ.capv C h g x ∈ Set.Icc (0 : ℝ) 1) :
    SMStaticMultiples C I := by
  intro m hm hpos k hk
  obtain ⟨p, hpm⟩ := SMIPC01.exists_point (rfl : Multiset.card m = Multiset.card m)
  have hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1 := fun j =>
    hm _ (hpm ▸ Multiset.mem_map_of_mem p (Finset.mem_univ_val j))
  have hpos' : ∃ j, 0 < p j := by
    obtain ⟨y, hy, hy0⟩ := hpos
    rw [← hpm] at hy
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hy
    exact ⟨j, hy0⟩
  obtain ⟨q, D, pos, hs, ⟨j₀, hj₀⟩, hcap⟩ := SMIPC01.realise_sit hF hmem p hp hpos'
  have hk0 : 0 < k := hk
  have hmp : ((List.finRange (Multiset.card m)).map p : Multiset ℝ) = m := by
    rw [← List.ofFn_eq_map, ← Fin.univ_val_map]
    exact hpm
  refine ⟨SMIPC01.sit (SMIPC01.spec q D) (Multiset.card m) (SMIPC01.tgt pos), SMIPC01.stat k, id,
    id, SMGadget.Mv.human, SMGadget.St.root, (), SMIPC01.race_staticPair hs j₀ hj₀ hk0,
    List.mem_singleton_self _, ?_, ?_, ?_⟩
  · refine ⟨_, SMGadget.Mv.human, SMGadget.St.root, List.finRange (Multiset.card m),
      SMIPC01.tgt pos, fun _ => 1, (SMIPC01.sit_adm hs j₀ hj₀).1, List.mem_singleton_self _, rfl,
      List.nodup_finRange _, rfl, ?_, rfl⟩
    exact (congrArg _ (List.map_congr_left fun j _ => hcap j)).trans hmp
  · refine ⟨_, SMGadget.Mv.human, (), List.finRange k, fun _ _ => true, fun _ => 1,
      (SMIPC01.stat_adm hk0).1, List.mem_singleton_self _, rfl, List.nodup_finRange _, rfl, ?_,
      rfl⟩
    rw [List.map_congr_left fun i _ => SMIPC01.stat_capv hF hmem hk0 i]
    simp only [List.map_const', List.length_finRange]
    rfl
  · refine ⟨(SMIPC01.raceFresh (SMIPC01.spec q D) (Multiset.card m) (SMIPC01.tgt pos)
      k).toSemiMarkovSit, SMGadget.Mv.human, (SMGadget.St.root, (), .fresh),
      List.finRange (Multiset.card m) ×ˢ List.finRange k, _, _,
      (SMIPC01.raceFresh_adm hs j₀ hj₀ hk0).1, List.mem_singleton_self _,
      SMIPC01.race_goals _ _ _ _ _, (List.nodup_finRange _).product (List.nodup_finRange _), rfl,
      ?_, rfl⟩
    have e : ∀ g ∈ List.finRange (Multiset.card m) ×ˢ List.finRange k,
        (SMIPC01.raceFresh (SMIPC01.spec q D) (Multiset.card m) (SMIPC01.tgt pos) k).capv C
          SMGadget.Mv.human g (SMGadget.St.root, (), .fresh) = p g.1 := fun g _ =>
      (SMIPC01.race_capv hF hmem hs j₀ hj₀ hk0 g.1 g.2).trans (hcap g.1)
    refine (congrArg _ (List.map_congr_left e)).trans ?_
    rw [SMIPC01.coe_map_product_fst, List.length_finRange, hmp]

end SafeAgents

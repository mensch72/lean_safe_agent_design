import Trial.Models.Humans

/-!
# Trial: the independent parallel evolution (plan task 2.19 (b))

The specification is `notes/parallel-product.md`, Sections 1 to 5 (ruling 39: the product along
a matching of the movers; ruling 47 (c): independent parallel evolution with a race between the
next events; ruling 48 (b): the world time is in the state).  The file changes nothing in the
core and nothing in the other trial files; it imports `Trial.Models.Humans` only, not
`Operations.lean`, which has `sorry`.  The product is an operation on models: the file states
what holds of it.

* **The product.**  `GameSig.par` (event types and actions are sums, the owner of a move of
  component 2 is found by `κ`), `ParPhase`, `ParState`, `TimeData` (the time at a state and the
  event time of a draw), `ParState.time` (the later component time), `ParWins` and `parRace`
  (the race), the guard `parOK`, `parPre`, `parInfo`, `parWp`, `EventGameForm.par` (the
  information map is an argument: question C43).  Named properties: `EventTimeAt` (condition 1
  of `notes/model-design.md`, Section 2.5, with the time in the state), `EventNotEarly`,
  `MatchedOwners`, `ParInfoAgrees`, `ParInfoBlind`, `StatePolicy.ReadsNoPending`.
* **The draws.**  `par_pre_charges`, `parPre_charges_inl`, `parPre_charges_inr`, `parPre_mid₁`,
  `parPre_mid₂`, `par_draw_inl`, `par_draw_inr`, `par_land_inl`, `par_land_inr`,
  `par_menuAt_inl`, `par_menuAt_inr`, `par_hold`; a move of the product is a move of one
  component and keeps the other state (`par_isMove_inl`, `par_isMove_inr`).
* **The laws.**  `parInfo_agrees`, `par_rankLaw` (the sum of the ranks, under the guard),
  `par_wf`, `par_timeInState`, `par_instantSubmoves`, `par_hold_inl`, `par_hold_inr` (where a
  component moved last, the product's law of its move is the component's),
  `lift_par_readsNoPending`.
* **The guard cuts no reachable state.**  `ParInv`, `parOK_of_inv`, `parInv_start`,
  `parInv_of_inl`, `parInv_of_inr`, `parInv_step`, `par_reach_ok`.
* **Policies and the record.**  `Profile.par` with `Profile.par_legal`, `lift_par_inl`,
  `lift_par_inr`, `InfoPolicy.par` with `liftInfo_par_inl`, `liftInfo_par_inr`, `Meaning.par`,
  `GoalSet.par`, `HumanModel.par`, `WorldModel.par`, `parSplit`.  Independence (`par_split`) is
  the open statement of `ParallelOpen.lean`.
* **Example over ℚ, by the kernel** (`ParExample`): Section 1.3 of the specification, with the
  instances `prodF_wf`, `prodF_timeInState` and `ex1_split` (`par_split` on ex1).
-/

namespace SafeAgents

/-! ### The signature, the phases and the states -/

/-- **the signature of the parallel product** along a matching (ruling 39): the movers and
kinds of the first signature; event types and actions are sums, since a move is one component's;
the owner of a move of the second component is found by `κ`; information states are pairs -/
@[reducible] def GameSig.par (S₁ S₂ : GameSig) (κ : S₂.M → S₁.M) : GameSig where
  M := S₁.M
  E := S₁.E ⊕ S₂.E
  B := S₁.B × S₂.B
  A := S₁.A ⊕ S₂.A
  kind := S₁.kind
  owner := Sum.elim S₁.owner (fun e => κ (S₂.owner e))
  menu := fun e b => match e with
    | .inl e₁ => (S₁.menu e₁ b.1).map Sum.inl
    | .inr e₂ => (S₂.menu e₂ b.2).map Sum.inr

/-- the phase of a product state: `start`, or which component moved last, whether that move did
not end an event (`mid`), and the pending draw of the other component -/
inductive ParPhase (E₁ X₁ E₂ X₂ : Type) : Type
  | start
  | last₁ (mid : Bool) (pend : Option (E₂ × X₂))
  | last₂ (mid : Bool) (pend : Option (E₁ × X₁))
  deriving DecidableEq

namespace ParPhase

variable {E₁ X₁ E₂ X₂ : Type}

/-- component 1 moved last, with the flag `b`; a pending draw of component 2 is kept -/
def setLast₁ (b : Bool) : ParPhase E₁ X₁ E₂ X₂ → ParPhase E₁ X₁ E₂ X₂
  | .last₁ _ pend => .last₁ b pend
  | _ => .last₁ b none

/-- component 2 moved last, with the flag `b`; a pending draw of component 1 is kept -/
def setLast₂ (b : Bool) : ParPhase E₁ X₁ E₂ X₂ → ParPhase E₁ X₁ E₂ X₂
  | .last₂ _ pend => .last₂ b pend
  | _ => .last₂ b none

/-- what of the phase is past: who moved last, whether inside an event, whether a draw is
pending; not the pending draw itself -/
def shape : ParPhase E₁ X₁ E₂ X₂ → Option (Bool × Bool × Bool)
  | .start => none
  | .last₁ b pend => some (true, b, pend.isSome)
  | .last₂ b pend => some (false, b, pend.isSome)

end ParPhase

/-- a state of the product: the two component states and the phase -/
structure ParState (S₁ S₂ : GameSig) (X₁ X₂ : Type) where
  s₁ : X₁
  s₂ : X₂
  ph : ParPhase S₁.E X₁ S₂.E X₂
  deriving DecidableEq

/-- the time data of a form: the time at a state, and the event time of a draw `(e, y)` from a
state, the time at which the event that the draw begins happens -/
structure TimeData (S : GameSig) (X K : Type) where
  t : X → K
  et : X → S.E → X → K

variable {S S₁ S₂ : GameSig} {X X₁ X₂ K D : Type}

namespace EventGameForm

/-- **condition 1 of Section 2.5 with the time in the state**: a move that ends an event lands at
the event time of its draw; after a sub-move every draw has the event time of the draw of the
sub-move -/
def EventTimeAt [Zero K] (G : EventGameForm S X K D) (c : TimeData S X K) : Prop :=
  ∀ m, G.IsMove m →
    (G.wp m.e m.y = true → c.t m.dst = c.et m.src m.e m.y) ∧
    (G.wp m.e m.y = false → ∀ p, (G.pre m.dst).Charges p →
      c.et m.dst p.1 p.2 = c.et m.src m.e m.y)

/-- no event is drawn for a time before the time of its state -/
def EventNotEarly [Zero K] [LE K] (G : EventGameForm S X K D) (c : TimeData S X K) : Prop :=
  ∀ x p, (G.pre x).Charges p → c.t x ≤ c.et x p.1 p.2

/-- the owners of the draws of the second form are matched, with their kinds -/
def MatchedOwners [Zero K] (G₂ : EventGameForm S₂ X₂ K D) (S₁ : GameSig) (μ : S₁.M → S₂.M)
    (κ : S₂.M → S₁.M) : Prop :=
  ∀ x p, (G₂.pre x).Charges p →
    μ (κ (S₂.owner p.1)) = S₂.owner p.1 ∧ S₁.kind (κ (S₂.owner p.1)) = S₂.kind (S₂.owner p.1)

end EventGameForm

/-- the time of a product state: the later of the two component times -/
def ParState.time [Max K] (c₁ : TimeData S₁ X₁ K) (c₂ : TimeData S₂ X₂ K)
    (x : ParState S₁ S₂ X₁ X₂) : K := max (c₁.t x.s₁) (c₂.t x.s₂)

/-- the draw `p₁` of component 1 wins the race against the draw `p₂` of component 2: its event
is earlier, or the two are simultaneous and the order `tie` puts component 1 first -/
def ParWins [LinearOrder K] (c₁ : TimeData S₁ X₁ K) (c₂ : TimeData S₂ X₂ K)
    (tie : S₁.E → X₁ → S₂.E → X₂ → Bool) (x₁ : X₁) (x₂ : X₂) (p₁ : S₁.E × X₁)
    (p₂ : S₂.E × X₂) : Prop :=
  c₁.et x₁ p₁.1 p₁.2 < c₂.et x₂ p₂.1 p₂.2 ∨
    (c₁.et x₁ p₁.1 p₁.2 = c₂.et x₂ p₂.1 p₂.2 ∧ tie p₁.1 p₁.2 p₂.1 p₂.2 = true)

instance [LinearOrder K] (c₁ : TimeData S₁ X₁ K) (c₂ : TimeData S₂ X₂ K)
    (tie : S₁.E → X₁ → S₂.E → X₂ → Bool) (x₁ : X₁) (x₂ : X₂) (p₁ : S₁.E × X₁)
    (p₂ : S₂.E × X₂) : Decidable (ParWins c₁ c₂ tie x₁ x₂ p₁ p₂) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- the product draw of a race: the winner moves, the loser's draw is pending -/
def parRace [LinearOrder K] (c₁ : TimeData S₁ X₁ K) (c₂ : TimeData S₂ X₂ K)
    (tie : S₁.E → X₁ → S₂.E → X₂ → Bool) (x₁ : X₁) (x₂ : X₂) (p₁ : S₁.E × X₁)
    (p₂ : S₂.E × X₂) : (S₁.E ⊕ S₂.E) × ParState S₁ S₂ X₁ X₂ :=
  if ParWins c₁ c₂ tie x₁ x₂ p₁ p₂ then (.inl p₁.1, ⟨p₁.2, x₂, .last₁ false (some p₂)⟩)
  else (.inr p₂.1, ⟨x₁, p₂.2, .last₂ false (some p₁)⟩)

/-- **the guard**: the product draws only at states where a pending draw is charged by its
component's state and no draw that can come next is earlier than the time of the state; at a
start state the two times are equal -/
def parOK [Semiring K] [LinearOrder K] [DecidableEq X₁] [DecidableEq X₂]
    (G₁ : EventGameForm S₁ X₁ K D) (G₂ : EventGameForm S₂ X₂ K D) (c₁ : TimeData S₁ X₁ K)
    (c₂ : TimeData S₂ X₂ K) (x : ParState S₁ S₂ X₁ X₂) : Bool :=
  let τ := x.time c₁ c₂
  let ok₁ := (G₁.pre x.s₁).support.all fun p => decide (τ ≤ c₁.et x.s₁ p.1 p.2)
  let ok₂ := (G₂.pre x.s₂).support.all fun p => decide (τ ≤ c₂.et x.s₂ p.1 p.2)
  match x.ph with
  | .start => decide (c₁.t x.s₁ = c₂.t x.s₂) && ok₁ && ok₂
  | .last₁ _ pend => ok₁ && match pend with
    | none => true
    | some p => decide ((G₂.pre x.s₂).Charges p) && decide (τ ≤ c₂.et x.s₂ p.1 p.2)
  | .last₂ _ pend => ok₂ && match pend with
    | none => true
    | some p => decide ((G₁.pre x.s₁).Charges p) && decide (τ ≤ c₁.et x.s₁ p.1 p.2)

/-- the pre-event kernel of the product, before the guard -/
def parPre [Semiring K] [LinearOrder K] (G₁ : EventGameForm S₁ X₁ K D)
    (G₂ : EventGameForm S₂ X₂ K D) (c₁ : TimeData S₁ X₁ K) (c₂ : TimeData S₂ X₂ K)
    (tie : S₁.E → X₁ → S₂.E → X₂ → Bool) :
    ParState S₁ S₂ X₁ X₂ → FinDist K ((S₁.E ⊕ S₂.E) × ParState S₁ S₂ X₁ X₂)
  | ⟨x₁, x₂, .start⟩ =>
    if G₁.isTerminal x₁ then (G₂.pre x₂).map fun p => (.inr p.1, ⟨x₁, p.2, .last₂ false none⟩)
    else if G₂.isTerminal x₂ then
      (G₁.pre x₁).map fun p => (.inl p.1, ⟨p.2, x₂, .last₁ false none⟩)
    else (G₁.pre x₁).bind fun p₁ => (G₂.pre x₂).map fun p₂ => parRace c₁ c₂ tie x₁ x₂ p₁ p₂
  | ⟨x₁, x₂, .last₁ true pend⟩ =>
    (G₁.pre x₁).map fun p => (.inl p.1, ⟨p.2, x₂, .last₁ true pend⟩)
  | ⟨x₁, x₂, .last₁ false none⟩ =>
    (G₁.pre x₁).map fun p => (.inl p.1, ⟨p.2, x₂, .last₁ false none⟩)
  | ⟨x₁, x₂, .last₁ false (some p₂)⟩ =>
    if G₁.isTerminal x₁ then FinDist.pure (.inr p₂.1, ⟨x₁, p₂.2, .last₂ false none⟩)
    else (G₁.pre x₁).map fun p₁ => parRace c₁ c₂ tie x₁ x₂ p₁ p₂
  | ⟨x₁, x₂, .last₂ true pend⟩ =>
    (G₂.pre x₂).map fun p => (.inr p.1, ⟨x₁, p.2, .last₂ true pend⟩)
  | ⟨x₁, x₂, .last₂ false none⟩ =>
    (G₂.pre x₂).map fun p => (.inr p.1, ⟨x₁, p.2, .last₂ false none⟩)
  | ⟨x₁, x₂, .last₂ false (some p₁)⟩ =>
    if G₂.isTerminal x₂ then FinDist.pure (.inl p₁.1, ⟨p₁.2, x₂, .last₁ false none⟩)
    else (G₂.pre x₂).map fun p₂ => parRace c₁ c₂ tie x₁ x₂ p₁ p₂

/-- the information of the product by default: the pair along the matching `μ` -/
def parInfo (G₁ : EventGameForm S₁ X₁ K D) (G₂ : EventGameForm S₂ X₂ K D) (μ : S₁.M → S₂.M) :
    S₁.M → ParState S₁ S₂ X₁ X₂ → S₁.B × S₂.B :=
  fun i x => (G₁.info i x.s₁, G₂.info (μ i) x.s₂)

/-- the waypoint flag of a product draw: that of its component -/
def parWp (G₁ : EventGameForm S₁ X₁ K D) (G₂ : EventGameForm S₂ X₂ K D) :
    S₁.E ⊕ S₂.E → ParState S₁ S₂ X₁ X₂ → Bool
  | .inl e₁, y => G₁.wp e₁ y.s₁
  | .inr e₂, y => G₂.wp e₂ y.s₂

/-- **the parallel product** of two forms with the time in the state: the information map `I` is
an argument (question C43); the law of a move that ends an event is the fixed duration between
the product times, that of a sub-move is no wait -/
def EventGameForm.par [Semiring K] [LinearOrder K] [Sub K] [NoWait D] [DecidableEq X₁]
    [DecidableEq X₂]
    (G₁ : EventGameForm S₁ X₁ K D) (G₂ : EventGameForm S₂ X₂ K D)
    (c₁ : TimeData S₁ X₁ K) (c₂ : TimeData S₂ X₂ K) (κ : S₂.M → S₁.M)
    (I : S₁.M → ParState S₁ S₂ X₁ X₂ → S₁.B × S₂.B) (fixed : K → D)
    (tie : S₁.E → X₁ → S₂.E → X₂ → Bool) :
    EventGameForm (S₁.par S₂ κ) (ParState S₁ S₂ X₁ X₂) K D where
  info := I
  pre := fun x => if parOK G₁ G₂ c₁ c₂ x then parPre G₁ G₂ c₁ c₂ tie x else FinDist.zero
  land := fun e y a => match e, a with
    | .inl e₁, .inl a₁ =>
      (G₁.land e₁ y.s₁ a₁).map fun x' => ⟨x', y.s₂, y.ph.setLast₁ (!G₁.wp e₁ y.s₁)⟩
    | .inr e₂, .inr a₂ =>
      (G₂.land e₂ y.s₂ a₂).map fun x' => ⟨y.s₁, x', y.ph.setLast₂ (!G₂.wp e₂ y.s₂)⟩
    | _, _ => FinDist.zero
  hold := fun m =>
    if parWp G₁ G₂ m.e m.y then fixed (m.dst.time c₁ c₂ - m.src.time c₁ c₂) else NoWait.noWait
  wp := parWp G₁ G₂
  rank := fun x => G₁.rank x.s₁ + G₂.rank x.s₂

/-- the information map agrees with the components at the owners' own component -/
def ParInfoAgrees [Zero K] (G₁ : EventGameForm S₁ X₁ K D) (G₂ : EventGameForm S₂ X₂ K D)
    (κ : S₂.M → S₁.M) (I : S₁.M → ParState S₁ S₂ X₁ X₂ → S₁.B × S₂.B) : Prop :=
  (∀ e₁ y, (I (S₁.owner e₁) y).1 = G₁.infoAt e₁ y.s₁) ∧
  (∀ x₂ p, (G₂.pre x₂).Charges p → ∀ y : ParState S₁ S₂ X₁ X₂, y.s₂ = p.2 →
    (I (κ (S₂.owner p.1)) y).2 = G₂.infoAt p.1 p.2)

/-- the information map does not read the phase (so not the pending draw) -/
def ParInfoBlind (I : S₁.M → ParState S₁ S₂ X₁ X₂ → S₁.B × S₂.B) : Prop :=
  ∀ i y y', y.s₁ = y'.s₁ → y.s₂ = y'.s₂ → I i y = I i y'

/-- a state policy of the product does not read the pending draw -/
def StatePolicy.ReadsNoPending {κ : S₂.M → S₁.M}
    (σ : StatePolicy (S₁.par S₂ κ) (ParState S₁ S₂ X₁ X₂) K) : Prop :=
  ∀ e y y', y.s₁ = y'.s₁ → y.s₂ = y'.s₂ → y.ph.shape = y'.ph.shape → σ e y = σ e y'

/-! ### The draws of the product -/

section Draws

variable [Ring K] [LinearOrder K] [NoWait D] [DecidableEq X₁] [DecidableEq X₂]
  {G₁ : EventGameForm S₁ X₁ K D} {G₂ : EventGameForm S₂ X₂ K D}
  {c₁ : TimeData S₁ X₁ K} {c₂ : TimeData S₂ X₂ K} {κ : S₂.M → S₁.M}
  {I : S₁.M → ParState S₁ S₂ X₁ X₂ → S₁.B × S₂.B} {fixed : K → D}
  {tie : S₁.E → X₁ → S₂.E → X₂ → Bool}

omit [LinearOrder K] in
private theorem not_charges_zero {α : Type} {a : α} :
    ¬ (FinDist.zero : FinDist K α).Charges a := by
  rintro ⟨w, hw, -⟩
  simp [FinDist.zero] at hw

omit [Ring K] [DecidableEq X₁] [DecidableEq X₂] in
theorem ParWins.le {x₁ : X₁} {x₂ : X₂} {p₁ : S₁.E × X₁} {p₂ : S₂.E × X₂}
    (h : ParWins c₁ c₂ tie x₁ x₂ p₁ p₂) : c₁.et x₁ p₁.1 p₁.2 ≤ c₂.et x₂ p₂.1 p₂.2 :=
  h.elim le_of_lt fun h => h.1.le

omit [Ring K] [DecidableEq X₁] [DecidableEq X₂] in
theorem ParWins.ge_of_not {x₁ : X₁} {x₂ : X₂} {p₁ : S₁.E × X₁} {p₂ : S₂.E × X₂}
    (h : ¬ ParWins c₁ c₂ tie x₁ x₂ p₁ p₂) : c₂.et x₂ p₂.1 p₂.2 ≤ c₁.et x₁ p₁.1 p₁.2 :=
  not_lt.1 fun h' => h (Or.inl h')

omit [Ring K] [DecidableEq X₁] [DecidableEq X₂] in
theorem parRace_inl {x₁ : X₁} {x₂ : X₂} {p₁ : S₁.E × X₁} {p₂ : S₂.E × X₂} {e₁ : S₁.E}
    {y : ParState S₁ S₂ X₁ X₂} (h : parRace c₁ c₂ tie x₁ x₂ p₁ p₂ = (.inl e₁, y)) :
    ParWins c₁ c₂ tie x₁ x₂ p₁ p₂ ∧ p₁.1 = e₁ ∧ y = ⟨p₁.2, x₂, .last₁ false (some p₂)⟩ := by
  unfold parRace at h
  split_ifs at h with hw
  · simp only [Prod.mk.injEq, Sum.inl.injEq] at h
    exact ⟨hw, h.1, h.2.symm⟩
  · simp at h

omit [Ring K] [DecidableEq X₁] [DecidableEq X₂] in
theorem parRace_inr {x₁ : X₁} {x₂ : X₂} {p₁ : S₁.E × X₁} {p₂ : S₂.E × X₂} {e₂ : S₂.E}
    {y : ParState S₁ S₂ X₁ X₂} (h : parRace c₁ c₂ tie x₁ x₂ p₁ p₂ = (.inr e₂, y)) :
    ¬ ParWins c₁ c₂ tie x₁ x₂ p₁ p₂ ∧ p₂.1 = e₂ ∧ y = ⟨x₁, p₂.2, .last₂ false (some p₁)⟩ := by
  unfold parRace at h
  split_ifs at h with hw
  · simp at h
  · simp only [Prod.mk.injEq, Sum.inr.injEq] at h
    exact ⟨hw, h.1, h.2.symm⟩

omit [NoWait D] in
theorem parOK_start {x₁ : X₁} {x₂ : X₂} :
    parOK G₁ G₂ c₁ c₂ ⟨x₁, x₂, .start⟩ = true ↔ c₁.t x₁ = c₂.t x₂ ∧
      (∀ p, (G₁.pre x₁).Charges p → max (c₁.t x₁) (c₂.t x₂) ≤ c₁.et x₁ p.1 p.2) ∧
      (∀ p, (G₂.pre x₂).Charges p → max (c₁.t x₁) (c₂.t x₂) ≤ c₂.et x₂ p.1 p.2) := by
  simp [parOK, ParState.time, FinDist.mem_support_iff, and_assoc]

omit [NoWait D] in
theorem parOK_last₁ {x₁ : X₁} {x₂ : X₂} {b : Bool} {pend : Option (S₂.E × X₂)} :
    parOK G₁ G₂ c₁ c₂ ⟨x₁, x₂, .last₁ b pend⟩ = true ↔
      (∀ p, (G₁.pre x₁).Charges p → max (c₁.t x₁) (c₂.t x₂) ≤ c₁.et x₁ p.1 p.2) ∧
      (∀ p₂, pend = some p₂ →
        (G₂.pre x₂).Charges p₂ ∧ max (c₁.t x₁) (c₂.t x₂) ≤ c₂.et x₂ p₂.1 p₂.2) := by
  cases pend <;> simp [parOK, ParState.time, FinDist.mem_support_iff]

omit [NoWait D] in
theorem parOK_last₂ {x₁ : X₁} {x₂ : X₂} {b : Bool} {pend : Option (S₁.E × X₁)} :
    parOK G₁ G₂ c₁ c₂ ⟨x₁, x₂, .last₂ b pend⟩ = true ↔
      (∀ p, (G₂.pre x₂).Charges p → max (c₁.t x₁) (c₂.t x₂) ≤ c₂.et x₂ p.1 p.2) ∧
      (∀ p₁, pend = some p₁ →
        (G₁.pre x₁).Charges p₁ ∧ max (c₁.t x₁) (c₂.t x₂) ≤ c₁.et x₁ p₁.1 p₁.2) := by
  cases pend <;> simp [parOK, ParState.time, FinDist.mem_support_iff]

/-- a draw of the product passes the guard and is a draw of `parPre` -/
theorem par_pre_charges {x : ParState S₁ S₂ X₁ X₂} {d : (S₁.E ⊕ S₂.E) × ParState S₁ S₂ X₁ X₂}
    (h : ((G₁.par G₂ c₁ c₂ κ I fixed tie).pre x).Charges d) :
    parOK G₁ G₂ c₁ c₂ x = true ∧ (parPre G₁ G₂ c₁ c₂ tie x).Charges d := by
  by_cases hok : parOK G₁ G₂ c₁ c₂ x = true
  · simp only [EventGameForm.par, hok, ↓reduceIte] at h; exact ⟨hok, h⟩
  · simp only [EventGameForm.par, hok] at h; exact absurd h not_charges_zero

omit [NoWait D] in
/-- **the draws of component 1**: a draw `(inl e₁, y)` of `parPre` at a state that passes the
guard is a draw of component 1 from its state, not earlier than the time, with the other state
kept and a phase `last₁ b pend`; the flag `b` is set only where component 1 was inside an event;
a pending draw of component 2 is charged, not earlier than the time, and, unless component 1
continues an event, not earlier than the draw -/
theorem parPre_charges_inl {x y : ParState S₁ S₂ X₁ X₂} {e₁ : S₁.E}
    (hok : parOK G₁ G₂ c₁ c₂ x = true) (h : (parPre G₁ G₂ c₁ c₂ tie x).Charges (.inl e₁, y)) :
    (G₁.pre x.s₁).Charges (e₁, y.s₁) ∧ y.s₂ = x.s₂ ∧ x.time c₁ c₂ ≤ c₁.et x.s₁ e₁ y.s₁ ∧
    ∃ b pend, y.ph = .last₁ b pend ∧ (b = true → x.ph = .last₁ true pend) ∧
      ∀ p₂, pend = some p₂ → (G₂.pre x.s₂).Charges p₂ ∧ x.time c₁ c₂ ≤ c₂.et x.s₂ p₂.1 p₂.2 ∧
        (b = false → c₁.et x.s₁ e₁ y.s₁ ≤ c₂.et x.s₂ p₂.1 p₂.2) := by
  obtain ⟨x₁, x₂, ph⟩ := x
  rcases ph with _ | ⟨b, pend⟩ | ⟨b, pend⟩
  · obtain ⟨-, ok₁, ok₂⟩ := parOK_start.1 hok
    simp only [parPre] at h
    split_ifs at h with ht₁ ht₂
    · obtain ⟨p, -, hp⟩ := FinDist.charges_map_iff.1 h
      simp at hp
    · obtain ⟨⟨e, z⟩, hp, hpe⟩ := FinDist.charges_map_iff.1 h
      simp only [Prod.mk.injEq, Sum.inl.injEq] at hpe
      obtain ⟨rfl, rfl⟩ := hpe
      exact ⟨hp, rfl, ok₁ _ hp, false, none, rfl, by simp, by simp⟩
    · obtain ⟨⟨e, z⟩, hp₁, hq⟩ := FinDist.Charges.of_bind h
      obtain ⟨p₂, hp₂, hr⟩ := FinDist.charges_map_iff.1 hq
      obtain ⟨hw, rfl, rfl⟩ := parRace_inl hr
      refine ⟨hp₁, rfl, ok₁ _ hp₁, false, some p₂, rfl, by simp, ?_⟩
      rintro _ ⟨⟩
      exact ⟨hp₂, ok₂ _ hp₂, fun _ => hw.le⟩
  · obtain ⟨ok₁, okp⟩ := parOK_last₁.1 hok
    cases b with
    | true =>
      simp only [parPre] at h
      obtain ⟨⟨e, z⟩, hp, hpe⟩ := FinDist.charges_map_iff.1 h
      simp only [Prod.mk.injEq, Sum.inl.injEq] at hpe
      obtain ⟨rfl, rfl⟩ := hpe
      exact ⟨hp, rfl, ok₁ _ hp, true, pend, rfl, fun _ => rfl,
        fun p₂ hp₂ => ⟨(okp p₂ hp₂).1, (okp p₂ hp₂).2, by simp⟩⟩
    | false =>
      cases pend with
      | none =>
        simp only [parPre] at h
        obtain ⟨⟨e, z⟩, hp, hpe⟩ := FinDist.charges_map_iff.1 h
        simp only [Prod.mk.injEq, Sum.inl.injEq] at hpe
        obtain ⟨rfl, rfl⟩ := hpe
        exact ⟨hp, rfl, ok₁ _ hp, false, none, rfl, by simp, by simp⟩
      | some p₂ =>
        simp only [parPre] at h
        split_ifs at h with ht₁
        · have hq := FinDist.Charges.of_pure h
          simp at hq
        · obtain ⟨⟨e, z⟩, hp₁, hr⟩ := FinDist.charges_map_iff.1 h
          obtain ⟨hw, rfl, rfl⟩ := parRace_inl hr
          refine ⟨hp₁, rfl, ok₁ _ hp₁, false, some p₂, rfl, by simp, ?_⟩
          rintro _ ⟨⟩
          exact ⟨(okp p₂ rfl).1, (okp p₂ rfl).2, fun _ => hw.le⟩
  · obtain ⟨ok₂, okp⟩ := parOK_last₂.1 hok
    cases b with
    | true =>
      simp only [parPre] at h
      obtain ⟨p, -, hp⟩ := FinDist.charges_map_iff.1 h
      simp at hp
    | false =>
      cases pend with
      | none =>
        simp only [parPre] at h
        obtain ⟨p, -, hp⟩ := FinDist.charges_map_iff.1 h
        simp at hp
      | some p₁ =>
        obtain ⟨e', z'⟩ := p₁
        obtain ⟨hc₁, hτ₁⟩ := okp (e', z') rfl
        simp only [parPre] at h
        split_ifs at h with ht₂
        · have hq := FinDist.Charges.of_pure h
          simp only [Prod.mk.injEq, Sum.inl.injEq] at hq
          obtain ⟨rfl, rfl⟩ := hq
          exact ⟨hc₁, rfl, hτ₁, false, none, rfl, by simp, by simp⟩
        · obtain ⟨p₂, hp₂, hr⟩ := FinDist.charges_map_iff.1 h
          obtain ⟨hw, rfl, rfl⟩ := parRace_inl hr
          refine ⟨hc₁, rfl, hτ₁, false, some p₂, rfl, by simp, ?_⟩
          rintro _ ⟨⟩
          exact ⟨hp₂, ok₂ _ hp₂, fun _ => hw.le⟩

omit [NoWait D] in
/-- **the draws of component 2**, as `parPre_charges_inl` -/
theorem parPre_charges_inr {x y : ParState S₁ S₂ X₁ X₂} {e₂ : S₂.E}
    (hok : parOK G₁ G₂ c₁ c₂ x = true) (h : (parPre G₁ G₂ c₁ c₂ tie x).Charges (.inr e₂, y)) :
    (G₂.pre x.s₂).Charges (e₂, y.s₂) ∧ y.s₁ = x.s₁ ∧ x.time c₁ c₂ ≤ c₂.et x.s₂ e₂ y.s₂ ∧
    ∃ b pend, y.ph = .last₂ b pend ∧ (b = true → x.ph = .last₂ true pend) ∧
      ∀ p₁, pend = some p₁ → (G₁.pre x.s₁).Charges p₁ ∧ x.time c₁ c₂ ≤ c₁.et x.s₁ p₁.1 p₁.2 ∧
        (b = false → c₂.et x.s₂ e₂ y.s₂ ≤ c₁.et x.s₁ p₁.1 p₁.2) := by
  obtain ⟨x₁, x₂, ph⟩ := x
  rcases ph with _ | ⟨b, pend⟩ | ⟨b, pend⟩
  · obtain ⟨-, ok₁, ok₂⟩ := parOK_start.1 hok
    simp only [parPre] at h
    split_ifs at h with ht₁ ht₂
    · obtain ⟨⟨e, z⟩, hp, hpe⟩ := FinDist.charges_map_iff.1 h
      simp only [Prod.mk.injEq, Sum.inr.injEq] at hpe
      obtain ⟨rfl, rfl⟩ := hpe
      exact ⟨hp, rfl, ok₂ _ hp, false, none, rfl, by simp, by simp⟩
    · obtain ⟨p, -, hp⟩ := FinDist.charges_map_iff.1 h
      simp at hp
    · obtain ⟨p₁, hp₁, hq⟩ := FinDist.Charges.of_bind h
      obtain ⟨⟨e, z⟩, hp₂, hr⟩ := FinDist.charges_map_iff.1 hq
      obtain ⟨hw, rfl, rfl⟩ := parRace_inr hr
      refine ⟨hp₂, rfl, ok₂ _ hp₂, false, some p₁, rfl, by simp, ?_⟩
      rintro _ ⟨⟩
      exact ⟨hp₁, ok₁ _ hp₁, fun _ => ParWins.ge_of_not hw⟩
  · obtain ⟨ok₁, okp⟩ := parOK_last₁.1 hok
    cases b with
    | true =>
      simp only [parPre] at h
      obtain ⟨p, -, hp⟩ := FinDist.charges_map_iff.1 h
      simp at hp
    | false =>
      cases pend with
      | none =>
        simp only [parPre] at h
        obtain ⟨p, -, hp⟩ := FinDist.charges_map_iff.1 h
        simp at hp
      | some p₂ =>
        obtain ⟨e', z'⟩ := p₂
        obtain ⟨hc₂, hτ₂⟩ := okp (e', z') rfl
        simp only [parPre] at h
        split_ifs at h with ht₁
        · have hq := FinDist.Charges.of_pure h
          simp only [Prod.mk.injEq, Sum.inr.injEq] at hq
          obtain ⟨rfl, rfl⟩ := hq
          exact ⟨hc₂, rfl, hτ₂, false, none, rfl, by simp, by simp⟩
        · obtain ⟨p₁, hp₁, hr⟩ := FinDist.charges_map_iff.1 h
          obtain ⟨hw, rfl, rfl⟩ := parRace_inr hr
          refine ⟨hc₂, rfl, hτ₂, false, some p₁, rfl, by simp, ?_⟩
          rintro _ ⟨⟩
          exact ⟨hp₁, ok₁ _ hp₁, fun _ => ParWins.ge_of_not hw⟩
  · obtain ⟨ok₂, okp⟩ := parOK_last₂.1 hok
    cases b with
    | true =>
      simp only [parPre] at h
      obtain ⟨⟨e, z⟩, hp, hpe⟩ := FinDist.charges_map_iff.1 h
      simp only [Prod.mk.injEq, Sum.inr.injEq] at hpe
      obtain ⟨rfl, rfl⟩ := hpe
      exact ⟨hp, rfl, ok₂ _ hp, true, pend, rfl, fun _ => rfl,
        fun p₁ hp₁ => ⟨(okp p₁ hp₁).1, (okp p₁ hp₁).2, by simp⟩⟩
    | false =>
      cases pend with
      | none =>
        simp only [parPre] at h
        obtain ⟨⟨e, z⟩, hp, hpe⟩ := FinDist.charges_map_iff.1 h
        simp only [Prod.mk.injEq, Sum.inr.injEq] at hpe
        obtain ⟨rfl, rfl⟩ := hpe
        exact ⟨hp, rfl, ok₂ _ hp, false, none, rfl, by simp, by simp⟩
      | some p₁ =>
        simp only [parPre] at h
        split_ifs at h with ht₂
        · have hq := FinDist.Charges.of_pure h
          simp at hq
        · obtain ⟨⟨e, z⟩, hp₂, hr⟩ := FinDist.charges_map_iff.1 h
          obtain ⟨hw, rfl, rfl⟩ := parRace_inr hr
          refine ⟨hp₂, rfl, ok₂ _ hp₂, false, some p₁, rfl, by simp, ?_⟩
          rintro _ ⟨⟩
          exact ⟨(okp p₁ rfl).1, (okp p₁ rfl).2, fun _ => ParWins.ge_of_not hw⟩

omit [NoWait D] [DecidableEq X₁] [DecidableEq X₂] in
/-- inside an event of component 1 only component 1 draws, and the phase is kept -/
theorem parPre_mid₁ {x : ParState S₁ S₂ X₁ X₂} {pend : Option (S₂.E × X₂)}
    (hx : x.ph = .last₁ true pend) {d : (S₁.E ⊕ S₂.E) × ParState S₁ S₂ X₁ X₂}
    (h : (parPre G₁ G₂ c₁ c₂ tie x).Charges d) :
    ∃ p, (G₁.pre x.s₁).Charges p ∧ d = (.inl p.1, ⟨p.2, x.s₂, .last₁ true pend⟩) := by
  obtain ⟨x₁, x₂, ph⟩ := x
  simp only at hx
  subst hx
  simp only [parPre] at h
  obtain ⟨p, hp, rfl⟩ := FinDist.charges_map_iff.1 h
  exact ⟨p, hp, rfl⟩

omit [NoWait D] [DecidableEq X₁] [DecidableEq X₂] in
/-- inside an event of component 2 only component 2 draws, and the phase is kept -/
theorem parPre_mid₂ {x : ParState S₁ S₂ X₁ X₂} {pend : Option (S₁.E × X₁)}
    (hx : x.ph = .last₂ true pend) {d : (S₁.E ⊕ S₂.E) × ParState S₁ S₂ X₁ X₂}
    (h : (parPre G₁ G₂ c₁ c₂ tie x).Charges d) :
    ∃ p, (G₂.pre x.s₂).Charges p ∧ d = (.inr p.1, ⟨x.s₁, p.2, .last₂ true pend⟩) := by
  obtain ⟨x₁, x₂, ph⟩ := x
  simp only at hx
  subst hx
  simp only [parPre] at h
  obtain ⟨p, hp, rfl⟩ := FinDist.charges_map_iff.1 h
  exact ⟨p, hp, rfl⟩

theorem par_draw_inl {x y : ParState S₁ S₂ X₁ X₂} {e₁ : S₁.E}
    (h : ((G₁.par G₂ c₁ c₂ κ I fixed tie).pre x).Charges (.inl e₁, y)) :
    (G₁.pre x.s₁).Charges (e₁, y.s₁) ∧ y.s₂ = x.s₂ ∧ x.time c₁ c₂ ≤ c₁.et x.s₁ e₁ y.s₁ := by
  obtain ⟨hok, h⟩ := par_pre_charges h
  obtain ⟨h1, h2, h3, -⟩ := parPre_charges_inl hok h
  exact ⟨h1, h2, h3⟩

theorem par_draw_inr {x y : ParState S₁ S₂ X₁ X₂} {e₂ : S₂.E}
    (h : ((G₁.par G₂ c₁ c₂ κ I fixed tie).pre x).Charges (.inr e₂, y)) :
    (G₂.pre x.s₂).Charges (e₂, y.s₂) ∧ y.s₁ = x.s₁ ∧ x.time c₁ c₂ ≤ c₂.et x.s₂ e₂ y.s₂ := by
  obtain ⟨hok, h⟩ := par_pre_charges h
  obtain ⟨h1, h2, h3, -⟩ := parPre_charges_inr hok h
  exact ⟨h1, h2, h3⟩

theorem par_land_inl {e₁ : S₁.E} {y : ParState S₁ S₂ X₁ X₂} {a : S₁.A ⊕ S₂.A}
    {z : ParState S₁ S₂ X₁ X₂}
    (h : ((G₁.par G₂ c₁ c₂ κ I fixed tie).land (.inl e₁) y a).Charges z) :
    ∃ a₁, a = .inl a₁ ∧ (G₁.land e₁ y.s₁ a₁).Charges z.s₁ ∧ z.s₂ = y.s₂ ∧
      z.ph = y.ph.setLast₁ (!G₁.wp e₁ y.s₁) := by
  cases a with
  | inl a₁ =>
    obtain ⟨x', hx', rfl⟩ := FinDist.charges_map_iff.1 h
    exact ⟨a₁, rfl, hx', rfl, rfl⟩
  | inr a₂ => exact absurd h not_charges_zero

theorem par_land_inr {e₂ : S₂.E} {y : ParState S₁ S₂ X₁ X₂} {a : S₁.A ⊕ S₂.A}
    {z : ParState S₁ S₂ X₁ X₂}
    (h : ((G₁.par G₂ c₁ c₂ κ I fixed tie).land (.inr e₂) y a).Charges z) :
    ∃ a₂, a = .inr a₂ ∧ (G₂.land e₂ y.s₂ a₂).Charges z.s₂ ∧ z.s₁ = y.s₁ ∧
      z.ph = y.ph.setLast₂ (!G₂.wp e₂ y.s₂) := by
  cases a with
  | inl a₁ => exact absurd h not_charges_zero
  | inr a₂ =>
    obtain ⟨x', hx', rfl⟩ := FinDist.charges_map_iff.1 h
    exact ⟨a₂, rfl, hx', rfl, rfl⟩

theorem par_menuAt_inl (hI : ParInfoAgrees G₁ G₂ κ I) (e₁ : S₁.E) (y : ParState S₁ S₂ X₁ X₂) :
    (G₁.par G₂ c₁ c₂ κ I fixed tie).menuAt (.inl e₁) y = (G₁.menuAt e₁ y.s₁).map Sum.inl := by
  show (S₁.menu e₁ (I (S₁.owner e₁) y).1).map Sum.inl = _
  rw [hI.1 e₁ y]; rfl

theorem par_menuAt_inr (hI : ParInfoAgrees G₁ G₂ κ I) {x₂ : X₂} {e₂ : S₂.E}
    {y : ParState S₁ S₂ X₁ X₂} (hc : (G₂.pre x₂).Charges (e₂, y.s₂)) :
    (G₁.par G₂ c₁ c₂ κ I fixed tie).menuAt (.inr e₂) y = (G₂.menuAt e₂ y.s₂).map Sum.inr := by
  show (S₂.menu e₂ (I (κ (S₂.owner e₂)) y).2).map Sum.inr = _
  rw [hI.2 x₂ (e₂, y.s₂) hc y rfl]; rfl

theorem par_hold (m : Move (S₁.par S₂ κ) (ParState S₁ S₂ X₁ X₂)) :
    (G₁.par G₂ c₁ c₂ κ I fixed tie).hold m =
      if parWp G₁ G₂ m.e m.y then fixed (m.dst.time c₁ c₂ - m.src.time c₁ c₂)
      else NoWait.noWait := rfl

/-- **a move of the product in component 1 is a move of component 1**; the state of component 2
is kept -/
theorem par_isMove_inl (hI : ParInfoAgrees G₁ G₂ κ I)
    {m : Move (S₁.par S₂ κ) (ParState S₁ S₂ X₁ X₂)} {e₁ : S₁.E}
    (hm : (G₁.par G₂ c₁ c₂ κ I fixed tie).IsMove m) (he : m.e = .inl e₁) :
    ∃ a₁, m.a = .inl a₁ ∧ G₁.IsMove ⟨m.src.s₁, e₁, m.y.s₁, a₁, m.dst.s₁⟩ ∧
      m.y.s₂ = m.src.s₂ ∧ m.dst.s₂ = m.src.s₂ ∧
      m.dst.ph = m.y.ph.setLast₁ (!G₁.wp e₁ m.y.s₁) := by
  obtain ⟨src, e, y, a, dst⟩ := m
  simp only at he
  subst he
  obtain ⟨hpre, hmenu, hland⟩ := hm
  obtain ⟨h1, h2, -⟩ := par_draw_inl hpre
  obtain ⟨a₁, rfl, hl, hz, hph⟩ := par_land_inl hland
  have hmenu' : Sum.inl a₁ ∈ (G₁.par G₂ c₁ c₂ κ I fixed tie).menuAt (.inl e₁) y := hmenu
  rw [par_menuAt_inl hI] at hmenu'
  exact ⟨a₁, rfl, ⟨h1, (List.mem_map_of_injective Sum.inl_injective).1 hmenu', hl⟩, h2,
    hz.trans h2, hph⟩

/-- **a move of the product in component 2 is a move of component 2**; the state of component 1
is kept -/
theorem par_isMove_inr (hI : ParInfoAgrees G₁ G₂ κ I)
    {m : Move (S₁.par S₂ κ) (ParState S₁ S₂ X₁ X₂)} {e₂ : S₂.E}
    (hm : (G₁.par G₂ c₁ c₂ κ I fixed tie).IsMove m) (he : m.e = .inr e₂) :
    ∃ a₂, m.a = .inr a₂ ∧ G₂.IsMove ⟨m.src.s₂, e₂, m.y.s₂, a₂, m.dst.s₂⟩ ∧
      m.y.s₁ = m.src.s₁ ∧ m.dst.s₁ = m.src.s₁ ∧
      m.dst.ph = m.y.ph.setLast₂ (!G₂.wp e₂ m.y.s₂) := by
  obtain ⟨src, e, y, a, dst⟩ := m
  simp only at he
  subst he
  obtain ⟨hpre, hmenu, hland⟩ := hm
  obtain ⟨h1, h2, -⟩ := par_draw_inr hpre
  obtain ⟨a₂, rfl, hl, hz, hph⟩ := par_land_inr hland
  have hmenu' : Sum.inr a₂ ∈ (G₁.par G₂ c₁ c₂ κ I fixed tie).menuAt (.inr e₂) y := hmenu
  rw [par_menuAt_inr hI h1] at hmenu'
  exact ⟨a₂, rfl, ⟨h1, (List.mem_map_of_injective Sum.inr_injective).1 hmenu', hl⟩, h2,
    hz.trans h2, hph⟩

end Draws

/-! ### The laws of the product -/

section Laws

variable [Ring K] [LinearOrder K] [NoWait D] [DecidableEq X₁] [DecidableEq X₂]
  {G₁ : EventGameForm S₁ X₁ K D} {G₂ : EventGameForm S₂ X₂ K D}
  {c₁ : TimeData S₁ X₁ K} {c₂ : TimeData S₂ X₂ K} {κ : S₂.M → S₁.M}
  {I : S₁.M → ParState S₁ S₂ X₁ X₂ → S₁.B × S₂.B} {fixed : K → D}
  {tie : S₁.E → X₁ → S₂.E → X₂ → Bool}

omit [LinearOrder K] [NoWait D] [DecidableEq X₁] [DecidableEq X₂] in
/-- the information pair along a matching agrees with the components -/
theorem parInfo_agrees {μ : S₁.M → S₂.M} (h : G₂.MatchedOwners S₁ μ κ) :
    ParInfoAgrees G₁ G₂ κ (parInfo G₁ G₂ μ) :=
  ⟨fun _ _ => rfl, fun x₂ p hp y hy => by
    show G₂.info (μ (κ (S₂.owner p.1))) y.s₂ = G₂.info (S₂.owner p.1) p.2
    rw [(h x₂ p hp).1, hy]⟩

/-- the rank law of the product: the sum of the ranks, under the guard -/
theorem par_rankLaw (hI : ParInfoAgrees G₁ G₂ κ I) (h₁ : G₁.RankLaw) (h₂ : G₂.RankLaw) :
    (G₁.par G₂ c₁ c₂ κ I fixed tie).RankLaw := by
  intro m hm
  show G₁.rank m.dst.s₁ + G₂.rank m.dst.s₂ < G₁.rank m.src.s₁ + G₂.rank m.src.s₂
  rcases he : m.e with e₁ | e₂
  · obtain ⟨a₁, -, hm₁, -, hd, -⟩ := par_isMove_inl hI hm he
    rw [hd]; exact Nat.add_lt_add_right (h₁ _ hm₁) _
  · obtain ⟨a₂, -, hm₂, -, hd, -⟩ := par_isMove_inr hI hm he
    rw [hd]; exact Nat.add_lt_add_left (h₂ _ hm₂) _

private theorem nonNeg_map {α β : Type} {d : FinDist K α} (hd : d.NonNeg) (g : α → β) :
    (d.map g).NonNeg := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := FinDist.mem_entries_map.1 hq
  exact hd p hp

private theorem nonNeg_bind [IsOrderedRing K] {α β : Type} {d : FinDist K α}
    {f : α → FinDist K β} (hd : d.NonNeg) (hf : ∀ a, (f a).NonNeg) : (d.bind f).NonNeg := by
  intro q hq
  obtain ⟨p, hp, r, hr, rfl⟩ := FinDist.mem_entries_bind.1 hq
  exact mul_nonneg (hd p hp) (hf p.1 r hr)

omit [LinearOrder K] in
private theorem mass_map {α β : Type} (d : FinDist K α) (g : α → β) :
    (d.map g).mass = d.mass := by
  simp [FinDist.mass, FinDist.map, List.map_map, Function.comp_def]

omit [Ring K] [LinearOrder K] in
private theorem isEmpty_map {α β : Type} (d : FinDist K α) (g : α → β) :
    (d.map g).entries.isEmpty = d.entries.isEmpty := by
  simp [FinDist.map]

omit [NoWait D] [DecidableEq X₁] [DecidableEq X₂] in
theorem parPre_nonneg [IsOrderedRing K] (h₁ : ∀ x, (G₁.pre x).NonNeg)
    (h₂ : ∀ x, (G₂.pre x).NonNeg) (x : ParState S₁ S₂ X₁ X₂) :
    (parPre G₁ G₂ c₁ c₂ tie x).NonNeg := by
  obtain ⟨x₁, x₂, ph⟩ := x
  rcases ph with _ | ⟨_ | _, _ | p⟩ | ⟨_ | _, _ | p⟩ <;> simp only [parPre] <;>
    (try split_ifs) <;>
    first
    | exact nonNeg_map (h₁ _) _
    | exact nonNeg_map (h₂ _) _
    | exact (FinDist.isProb_pure _).1
    | exact nonNeg_bind (h₁ _) fun _ => nonNeg_map (h₂ _) _

omit [NoWait D] [DecidableEq X₁] [DecidableEq X₂] in
theorem parPre_mass (h₁ : ∀ x, G₁.isTerminal x = true ∨ (G₁.pre x).mass = 1)
    (h₂ : ∀ x, G₂.isTerminal x = true ∨ (G₂.pre x).mass = 1) (x : ParState S₁ S₂ X₁ X₂) :
    (parPre G₁ G₂ c₁ c₂ tie x).entries.isEmpty = true ∨ (parPre G₁ G₂ c₁ c₂ tie x).mass = 1 := by
  obtain ⟨x₁, x₂, ph⟩ := x
  rcases ph with _ | ⟨_ | _, _ | p⟩ | ⟨_ | _, _ | p⟩ <;> simp only [parPre] <;>
    (try split_ifs)
  all_goals try first
    | (rw [isEmpty_map, mass_map]; exact h₁ _)
    | (rw [isEmpty_map, mass_map]; exact h₂ _)
    | exact Or.inr (FinDist.mass_pure _)
  rename_i ht ht'
  right
  rw [FinDist.mass_bind]
  have hf : (fun p₁ : S₁.E × X₁ => ((G₂.pre x₂).map fun p₂ =>
      parRace c₁ c₂ tie x₁ x₂ p₁ p₂).mass) = fun _ => 1 := by
    funext p₁
    rw [mass_map]
    exact (h₂ x₂).resolve_left ht'
  rw [hf, ← FinDist.mass_eq_expect]
  exact (h₁ x₁).resolve_left ht

/-- **the product is well-formed** -/
theorem par_wf [IsOrderedRing K] [WaitWF D] (h₁ : G₁.WF) (h₂ : G₂.WF)
    (hI : ParInfoAgrees G₁ G₂ κ I)
    (hk : ∀ x p, (G₂.pre x).Charges p → S₁.kind (κ (S₂.owner p.1)) = S₂.kind (S₂.owner p.1))
    (hfix : ∀ d : K, 0 ≤ d → WaitWF.WF (fixed d)) (hnw : WaitWF.WF (NoWait.noWait : D))
    (he₁ : G₁.EventTimeAt c₁) (he₂ : G₂.EventTimeAt c₂) :
    (G₁.par G₂ c₁ c₂ κ I fixed tie).WF where
  pre_nonneg x := by
    show (if parOK G₁ G₂ c₁ c₂ x then parPre G₁ G₂ c₁ c₂ tie x else FinDist.zero).NonNeg
    split_ifs
    · exact parPre_nonneg h₁.pre_nonneg h₂.pre_nonneg x
    · intro p hp; simp [FinDist.zero] at hp
  pre_mass x := by
    show (if parOK G₁ G₂ c₁ c₂ x then parPre G₁ G₂ c₁ c₂ tie x else FinDist.zero).entries.isEmpty
        = true ∨ (if parOK G₁ G₂ c₁ c₂ x then parPre G₁ G₂ c₁ c₂ tie x else FinDist.zero).mass = 1
    split_ifs
    · exact parPre_mass h₁.pre_mass h₂.pre_mass x
    · exact Or.inl rfl
  menu_ok := by
    rintro x ⟨e₁ | e₂, y⟩ hp
    · obtain ⟨hc, -, -⟩ := par_draw_inl hp
      obtain ⟨hne, hnd⟩ := h₁.menu_ok _ _ hc
      dsimp only
      rw [par_menuAt_inl hI]
      exact ⟨fun h => hne (List.map_eq_nil_iff.1 h), hnd.map Sum.inl_injective⟩
    · obtain ⟨hc, -, -⟩ := par_draw_inr hp
      obtain ⟨hne, hnd⟩ := h₂.menu_ok _ _ hc
      dsimp only
      rw [par_menuAt_inr hI hc]
      exact ⟨fun h => hne (List.map_eq_nil_iff.1 h), hnd.map Sum.inr_injective⟩
  chance_forced := by
    rintro x ⟨e₁ | e₂, y⟩ hp hch
    · obtain ⟨hc, -, -⟩ := par_draw_inl hp
      dsimp only
      rw [par_menuAt_inl hI, List.length_map]
      exact h₁.chance_forced _ _ hc hch
    · obtain ⟨hc, -, -⟩ := par_draw_inr hp
      dsimp only
      rw [par_menuAt_inr hI hc, List.length_map]
      exact h₂.chance_forced _ _ hc ((hk _ _ hc).symm.trans hch)
  land_prob := by
    rintro x ⟨e₁ | e₂, y⟩ hp a ha
    · obtain ⟨hc, -, -⟩ := par_draw_inl hp
      have ha' : a ∈ (G₁.par G₂ c₁ c₂ κ I fixed tie).menuAt (.inl e₁) y := ha
      rw [par_menuAt_inl hI] at ha'
      obtain ⟨a₁, ha₁, rfl⟩ := List.mem_map.1 ha'
      exact (h₁.land_prob _ _ hc a₁ ha₁).map _
    · obtain ⟨hc, -, -⟩ := par_draw_inr hp
      have ha' : a ∈ (G₁.par G₂ c₁ c₂ κ I fixed tie).menuAt (.inr e₂) y := ha
      rw [par_menuAt_inr hI hc] at ha'
      obtain ⟨a₂, ha₂, rfl⟩ := List.mem_map.1 ha'
      exact (h₂.land_prob _ _ hc a₂ ha₂).map _
  rank_lt := par_rankLaw hI h₁.rank_lt h₂.rank_lt
  hold_wf m hm := by
    rw [par_hold]
    split_ifs with hw
    · apply hfix
      rw [sub_nonneg]
      rcases he : m.e with e₁ | e₂
      · obtain ⟨a₁, -, hm₁, -, hd, -⟩ := par_isMove_inl hI hm he
        have hp : ((G₁.par G₂ c₁ c₂ κ I fixed tie).pre m.src).Charges (.inl e₁, m.y) :=
          he ▸ hm.1
        obtain ⟨-, -, hτ⟩ := par_draw_inl hp
        rw [he] at hw
        have ht := (he₁ _ hm₁).1 hw
        simp only [ParState.time] at hτ ⊢
        rw [hd, ht]
        exact le_trans hτ (le_max_left _ _)
      · obtain ⟨a₂, -, hm₂, -, hd, -⟩ := par_isMove_inr hI hm he
        have hp : ((G₁.par G₂ c₁ c₂ κ I fixed tie).pre m.src).Charges (.inr e₂, m.y) :=
          he ▸ hm.1
        obtain ⟨-, -, hτ⟩ := par_draw_inr hp
        rw [he] at hw
        have ht := (he₂ _ hm₂).1 hw
        simp only [ParState.time] at hτ ⊢
        rw [hd, ht]
        exact le_trans hτ (le_max_right _ _)
    · exact hnw

/-- **the world time is in the product's state**: the larger of the component times -/
theorem par_timeInState (hI : ParInfoAgrees G₁ G₂ κ I) {fixed₁ fixed₂ : K → D}
    (ht₁ : G₁.TimeInState fixed₁ c₁.t) (ht₂ : G₂.TimeInState fixed₂ c₂.t) :
    (G₁.par G₂ c₁ c₂ κ I fixed tie).TimeInState fixed (ParState.time c₁ c₂) := by
  intro m hm
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · have hw' : parWp G₁ G₂ m.e m.y = true := hw
    simp only [par_hold, hw', ↓reduceIte]
  · simp only [ParState.time]
    rcases he : m.e with e₁ | e₂
    · obtain ⟨a₁, -, hm₁, -, hd, -⟩ := par_isMove_inl hI hm he
      have hw₁ : G₁.wp e₁ m.y.s₁ = false := by
        have h := hw; simp only [EventGameForm.par, he, parWp] at h; exact h
      rw [(ht₁ _ hm₁).2 hw₁, hd]
    · obtain ⟨a₂, -, hm₂, -, hd, -⟩ := par_isMove_inr hI hm he
      have hw₂ : G₂.wp e₂ m.y.s₂ = false := by
        have h := hw; simp only [EventGameForm.par, he, parWp] at h; exact h
      rw [(ht₂ _ hm₂).2 hw₂, hd]

/-- the sub-moves of the product are instantaneous -/
theorem par_instantSubmoves (hI : ParInfoAgrees G₁ G₂ κ I) (h₁ : G₁.InstantSubmoves)
    (h₂ : G₂.InstantSubmoves) : (G₁.par G₂ c₁ c₂ κ I fixed tie).InstantSubmoves := by
  rintro ⟨src, e, y, a, ⟨d₁, d₂, dph⟩⟩ hm hw
  refine ⟨?_, ?_⟩
  · have hw' : parWp G₁ G₂ _ _ = false := hw
    simp only [par_hold, hw', Bool.false_eq_true, ↓reduceIte]
  rintro ⟨e', y'⟩ hp
  obtain ⟨hok, hpre⟩ := par_pre_charges hm.1
  obtain ⟨-, hpre'⟩ := par_pre_charges hp
  rcases e with e₁ | e₂
  · obtain ⟨a₁, -, hm₁, -, -, hph⟩ := par_isMove_inl hI hm rfl
    have hw₁ : G₁.wp e₁ y.s₁ = false := hw
    obtain ⟨-, hy⟩ := h₁ _ hm₁ hw₁
    obtain ⟨-, -, -, b, pend, hyph, -, -⟩ := parPre_charges_inl hok hpre
    simp only at hyph hph
    simp only [hyph, hw₁, ParPhase.setLast₁, Bool.not_false] at hph
    obtain ⟨p, hp', hd⟩ := parPre_mid₁ hph hpre'
    simp only [Prod.mk.injEq] at hd
    obtain ⟨-, rfl⟩ := hd
    simp only at hp' hy ⊢
    rw [hy p hp', hph]
  · obtain ⟨a₂, -, hm₂, -, -, hph⟩ := par_isMove_inr hI hm rfl
    have hw₂ : G₂.wp e₂ y.s₂ = false := hw
    obtain ⟨-, hy⟩ := h₂ _ hm₂ hw₂
    obtain ⟨-, -, -, b, pend, hyph, -, -⟩ := parPre_charges_inr hok hpre
    simp only at hyph hph
    simp only [hyph, hw₂, ParPhase.setLast₂, Bool.not_false] at hph
    obtain ⟨p, hp', hd⟩ := parPre_mid₂ hph hpre'
    simp only [Prod.mk.injEq] at hd
    obtain ⟨-, rfl⟩ := hd
    simp only at hp' hy ⊢
    rw [hy p hp', hph]

/-- where component 1 moved last (its time is the product's), the law of a move that ends an
event of component 1 is component 1's -/
theorem par_hold_inl (hI : ParInfoAgrees G₁ G₂ κ I) (ht₁ : G₁.TimeInState fixed c₁.t)
    (he₁ : G₁.EventTimeAt c₁) {m : Move (S₁.par S₂ κ) (ParState S₁ S₂ X₁ X₂)} {e₁ : S₁.E}
    {a₁ : S₁.A} (hm : (G₁.par G₂ c₁ c₂ κ I fixed tie).IsMove m) (he : m.e = .inl e₁)
    (ha : m.a = .inl a₁) (hw : G₁.wp e₁ m.y.s₁ = true) (hlast : c₂.t m.src.s₂ ≤ c₁.t m.src.s₁) :
    (G₁.par G₂ c₁ c₂ κ I fixed tie).hold m = G₁.hold ⟨m.src.s₁, e₁, m.y.s₁, a₁, m.dst.s₁⟩ := by
  obtain ⟨a₁', ha', hm₁, -, hd, -⟩ := par_isMove_inl hI hm he
  obtain rfl := Sum.inl_injective (ha.symm.trans ha')
  have hp : ((G₁.par G₂ c₁ c₂ κ I fixed tie).pre m.src).Charges (.inl e₁, m.y) := he ▸ hm.1
  obtain ⟨-, -, hτ⟩ := par_draw_inl hp
  have ht := (he₁ _ hm₁).1 hw
  have hw' : parWp G₁ G₂ m.e m.y = true := by rw [he]; exact hw
  rw [(ht₁ _ hm₁).1 hw]
  simp only [par_hold, hw', ↓reduceIte]
  simp only [ParState.time] at hτ ⊢
  rw [hd, max_eq_left hlast, max_eq_left]
  simp only at ht
  rw [ht]
  exact le_trans (le_max_right _ _) hτ

/-- where component 2 moved last, the law of a move that ends an event of component 2 is
component 2's -/
theorem par_hold_inr (hI : ParInfoAgrees G₁ G₂ κ I) (ht₂ : G₂.TimeInState fixed c₂.t)
    (he₂ : G₂.EventTimeAt c₂) {m : Move (S₁.par S₂ κ) (ParState S₁ S₂ X₁ X₂)} {e₂ : S₂.E}
    {a₂ : S₂.A} (hm : (G₁.par G₂ c₁ c₂ κ I fixed tie).IsMove m) (he : m.e = .inr e₂)
    (ha : m.a = .inr a₂) (hw : G₂.wp e₂ m.y.s₂ = true) (hlast : c₁.t m.src.s₁ ≤ c₂.t m.src.s₂) :
    (G₁.par G₂ c₁ c₂ κ I fixed tie).hold m = G₂.hold ⟨m.src.s₂, e₂, m.y.s₂, a₂, m.dst.s₂⟩ := by
  obtain ⟨a₂', ha', hm₂, -, hd, -⟩ := par_isMove_inr hI hm he
  obtain rfl := Sum.inr_injective (ha.symm.trans ha')
  have hp : ((G₁.par G₂ c₁ c₂ κ I fixed tie).pre m.src).Charges (.inr e₂, m.y) := he ▸ hm.1
  obtain ⟨-, -, hτ⟩ := par_draw_inr hp
  have ht := (he₂ _ hm₂).1 hw
  have hw' : parWp G₁ G₂ m.e m.y = true := by rw [he]; exact hw
  rw [(ht₂ _ hm₂).1 hw]
  simp only [par_hold, hw', ↓reduceIte]
  simp only [ParState.time] at hτ ⊢
  rw [hd, max_eq_right hlast, max_eq_right]
  simp only at ht
  rw [ht]
  exact le_trans (le_max_left _ _) hτ

/-- under an information map that does not read the phase, the lift of every profile reads no
pending draw -/
theorem lift_par_readsNoPending (hI : ParInfoBlind I) (π : Profile (S₁.par S₂ κ) K) :
    StatePolicy.ReadsNoPending ((G₁.par G₂ c₁ c₂ κ I fixed tie).lift π) := by
  intro e y y' h₁ h₂ _
  exact congrArg (π e) (hI _ y y' h₁ h₂)

end Laws

/-! ### The reachable states pass the guard -/

/-- **the invariant of the states that a play from a start state reaches**: every draw of the
component that moved last is not earlier than the time; a pending draw is charged and not earlier
than the time; inside an event of one component, its draws are not later than the pending draw
of the other (the race was decided at the first draw of the event) -/
def ParInv [Zero K] [LinearOrder K] (G₁ : EventGameForm S₁ X₁ K D)
    (G₂ : EventGameForm S₂ X₂ K D) (c₁ : TimeData S₁ X₁ K) (c₂ : TimeData S₂ X₂ K)
    (x : ParState S₁ S₂ X₁ X₂) : Prop :=
  match x.ph with
  | .start => c₁.t x.s₁ = c₂.t x.s₂ ∧
      (∀ p, (G₁.pre x.s₁).Charges p → x.time c₁ c₂ ≤ c₁.et x.s₁ p.1 p.2) ∧
      (∀ p, (G₂.pre x.s₂).Charges p → x.time c₁ c₂ ≤ c₂.et x.s₂ p.1 p.2)
  | .last₁ b pend => (∀ p, (G₁.pre x.s₁).Charges p → x.time c₁ c₂ ≤ c₁.et x.s₁ p.1 p.2) ∧
      ∀ p₂, pend = some p₂ → (G₂.pre x.s₂).Charges p₂ ∧ x.time c₁ c₂ ≤ c₂.et x.s₂ p₂.1 p₂.2 ∧
        (b = true → ∀ p, (G₁.pre x.s₁).Charges p → c₁.et x.s₁ p.1 p.2 ≤ c₂.et x.s₂ p₂.1 p₂.2)
  | .last₂ b pend => (∀ p, (G₂.pre x.s₂).Charges p → x.time c₁ c₂ ≤ c₂.et x.s₂ p.1 p.2) ∧
      ∀ p₁, pend = some p₁ → (G₁.pre x.s₁).Charges p₁ ∧ x.time c₁ c₂ ≤ c₁.et x.s₁ p₁.1 p₁.2 ∧
        (b = true → ∀ p, (G₂.pre x.s₂).Charges p → c₂.et x.s₂ p.1 p.2 ≤ c₁.et x.s₁ p₁.1 p₁.2)

section Reach

variable [Ring K] [LinearOrder K] [NoWait D] [DecidableEq X₁] [DecidableEq X₂]
  {G₁ : EventGameForm S₁ X₁ K D} {G₂ : EventGameForm S₂ X₂ K D}
  {c₁ : TimeData S₁ X₁ K} {c₂ : TimeData S₂ X₂ K} {κ : S₂.M → S₁.M}
  {I : S₁.M → ParState S₁ S₂ X₁ X₂ → S₁.B × S₂.B} {fixed : K → D}
  {tie : S₁.E → X₁ → S₂.E → X₂ → Bool}

omit [NoWait D] in
theorem parOK_of_inv {x : ParState S₁ S₂ X₁ X₂} (h : ParInv G₁ G₂ c₁ c₂ x) :
    parOK G₁ G₂ c₁ c₂ x = true := by
  obtain ⟨x₁, x₂, ph⟩ := x
  rcases ph with _ | ⟨b, pend⟩ | ⟨b, pend⟩
  · exact parOK_start.2 h
  · exact parOK_last₁.2 ⟨h.1, fun p₂ hp => ⟨(h.2 p₂ hp).1, (h.2 p₂ hp).2.1⟩⟩
  · exact parOK_last₂.2 ⟨h.1, fun p₁ hp => ⟨(h.2 p₁ hp).1, (h.2 p₁ hp).2.1⟩⟩

omit [NoWait D] [DecidableEq X₁] [DecidableEq X₂] in
theorem parInv_start (hn₁ : G₁.EventNotEarly c₁) (hn₂ : G₂.EventNotEarly c₂) {x₁ : X₁}
    {x₂ : X₂} (h0 : c₁.t x₁ = c₂.t x₂) : ParInv G₁ G₂ c₁ c₂ ⟨x₁, x₂, .start⟩ := by
  refine ⟨h0, fun p hp => ?_, fun p hp => ?_⟩ <;> simp only [ParState.time, h0, max_self]
  · rw [← h0]; exact hn₁ x₁ p hp
  · exact hn₂ x₂ p hp

omit [NoWait D] [DecidableEq X₁] [DecidableEq X₂] in
/-- the invariant after a move of component 1 -/
theorem parInv_of_inl {fixed₁ : K → D} (ht₁ : G₁.TimeInState fixed₁ c₁.t)
    (he₁ : G₁.EventTimeAt c₁) (hn₁ : G₁.EventNotEarly c₁) {src dst : ParState S₁ S₂ X₁ X₂}
    {e₁ : S₁.E} {y₁ : X₁} {a₁ : S₁.A} {pend : Option (S₂.E × X₂)}
    (hm₁ : G₁.IsMove ⟨src.s₁, e₁, y₁, a₁, dst.s₁⟩) (h₂ : dst.s₂ = src.s₂)
    (hph : dst.ph = .last₁ (!G₁.wp e₁ y₁) pend) (hτ : src.time c₁ c₂ ≤ c₁.et src.s₁ e₁ y₁)
    (hpend : ∀ p₂, pend = some p₂ → (G₂.pre src.s₂).Charges p₂ ∧
      src.time c₁ c₂ ≤ c₂.et src.s₂ p₂.1 p₂.2 ∧ c₁.et src.s₁ e₁ y₁ ≤ c₂.et src.s₂ p₂.1 p₂.2) :
    ParInv G₁ G₂ c₁ c₂ dst := by
  cases hw : G₁.wp e₁ y₁ with
  | false =>
    have htt : c₁.t dst.s₁ = c₁.t src.s₁ := (ht₁ _ hm₁).2 hw
    have hdt : dst.time c₁ c₂ = src.time c₁ c₂ := by simp only [ParState.time, htt, h₂]
    have het : ∀ p, (G₁.pre dst.s₁).Charges p → c₁.et dst.s₁ p.1 p.2 = c₁.et src.s₁ e₁ y₁ :=
      (he₁ _ hm₁).2 hw
    rw [hw] at hph
    unfold ParInv
    rw [hph]
    dsimp only
    rw [hdt, h₂]
    refine ⟨fun p hp => by rw [het p hp]; exact hτ, fun p₂ hp₂ => ?_⟩
    obtain ⟨hc, hle, hlt⟩ := hpend p₂ hp₂
    exact ⟨hc, hle, fun _ p hp => by rw [het p hp]; exact hlt⟩
  | true =>
    have htt : c₁.t dst.s₁ = c₁.et src.s₁ e₁ y₁ := (he₁ _ hm₁).1 hw
    have hdt : dst.time c₁ c₂ = c₁.et src.s₁ e₁ y₁ := by
      simp only [ParState.time, htt, h₂]
      exact max_eq_left (le_trans (le_max_right _ _) hτ)
    rw [hw] at hph
    unfold ParInv
    rw [hph]
    dsimp only
    rw [hdt, h₂]
    refine ⟨fun p hp => by rw [← htt]; exact hn₁ _ p hp, fun p₂ hp₂ => ?_⟩
    obtain ⟨hc, -, hlt⟩ := hpend p₂ hp₂
    exact ⟨hc, hlt, by simp⟩

omit [NoWait D] [DecidableEq X₁] [DecidableEq X₂] in
/-- the invariant after a move of component 2 -/
theorem parInv_of_inr {fixed₂ : K → D} (ht₂ : G₂.TimeInState fixed₂ c₂.t)
    (he₂ : G₂.EventTimeAt c₂) (hn₂ : G₂.EventNotEarly c₂) {src dst : ParState S₁ S₂ X₁ X₂}
    {e₂ : S₂.E} {y₂ : X₂} {a₂ : S₂.A} {pend : Option (S₁.E × X₁)}
    (hm₂ : G₂.IsMove ⟨src.s₂, e₂, y₂, a₂, dst.s₂⟩) (h₁ : dst.s₁ = src.s₁)
    (hph : dst.ph = .last₂ (!G₂.wp e₂ y₂) pend) (hτ : src.time c₁ c₂ ≤ c₂.et src.s₂ e₂ y₂)
    (hpend : ∀ p₁, pend = some p₁ → (G₁.pre src.s₁).Charges p₁ ∧
      src.time c₁ c₂ ≤ c₁.et src.s₁ p₁.1 p₁.2 ∧ c₂.et src.s₂ e₂ y₂ ≤ c₁.et src.s₁ p₁.1 p₁.2) :
    ParInv G₁ G₂ c₁ c₂ dst := by
  cases hw : G₂.wp e₂ y₂ with
  | false =>
    have htt : c₂.t dst.s₂ = c₂.t src.s₂ := (ht₂ _ hm₂).2 hw
    have hdt : dst.time c₁ c₂ = src.time c₁ c₂ := by simp only [ParState.time, htt, h₁]
    have het : ∀ p, (G₂.pre dst.s₂).Charges p → c₂.et dst.s₂ p.1 p.2 = c₂.et src.s₂ e₂ y₂ :=
      (he₂ _ hm₂).2 hw
    rw [hw] at hph
    unfold ParInv
    rw [hph]
    dsimp only
    rw [hdt, h₁]
    refine ⟨fun p hp => by rw [het p hp]; exact hτ, fun p₁ hp₁ => ?_⟩
    obtain ⟨hc, hle, hlt⟩ := hpend p₁ hp₁
    exact ⟨hc, hle, fun _ p hp => by rw [het p hp]; exact hlt⟩
  | true =>
    have htt : c₂.t dst.s₂ = c₂.et src.s₂ e₂ y₂ := (he₂ _ hm₂).1 hw
    have hdt : dst.time c₁ c₂ = c₂.et src.s₂ e₂ y₂ := by
      simp only [ParState.time, htt, h₁]
      exact max_eq_right (le_trans (le_max_left _ _) hτ)
    rw [hw] at hph
    unfold ParInv
    rw [hph]
    dsimp only
    rw [hdt, h₁]
    refine ⟨fun p hp => by rw [← htt]; exact hn₂ _ p hp, fun p₁ hp₁ => ?_⟩
    obtain ⟨hc, -, hlt⟩ := hpend p₁ hp₁
    exact ⟨hc, hlt, by simp⟩

/-- **the invariant is kept by every move of the product** -/
theorem parInv_step (hI : ParInfoAgrees G₁ G₂ κ I) {fixed₁ fixed₂ : K → D}
    (ht₁ : G₁.TimeInState fixed₁ c₁.t) (ht₂ : G₂.TimeInState fixed₂ c₂.t)
    (he₁ : G₁.EventTimeAt c₁) (he₂ : G₂.EventTimeAt c₂)
    (hn₁ : G₁.EventNotEarly c₁) (hn₂ : G₂.EventNotEarly c₂)
    {m : Move (S₁.par S₂ κ) (ParState S₁ S₂ X₁ X₂)}
    (hm : (G₁.par G₂ c₁ c₂ κ I fixed tie).IsMove m) (hinv : ParInv G₁ G₂ c₁ c₂ m.src) :
    ParInv G₁ G₂ c₁ c₂ m.dst := by
  obtain ⟨hok, hpre⟩ := par_pre_charges hm.1
  rcases he : m.e with e₁ | e₂
  · obtain ⟨a₁, -, hm₁, -, hd, hph⟩ := par_isMove_inl hI hm he
    rw [he] at hpre
    obtain ⟨-, -, hτ, b, pend, hyph, hb, hpend⟩ := parPre_charges_inl hok hpre
    rw [hyph] at hph
    refine parInv_of_inl ht₁ he₁ hn₁ hm₁ hd (by rw [hph]; rfl) hτ fun p₂ hp₂ => ?_
    obtain ⟨hc, hle, hlt⟩ := hpend p₂ hp₂
    refine ⟨hc, hle, ?_⟩
    cases b with
    | false => exact hlt rfl
    | true =>
      have hx := hb rfl
      unfold ParInv at hinv
      rw [hx] at hinv
      exact (hinv.2 p₂ hp₂).2.2 rfl _ hm₁.1
  · obtain ⟨a₂, -, hm₂, -, hd, hph⟩ := par_isMove_inr hI hm he
    rw [he] at hpre
    obtain ⟨-, -, hτ, b, pend, hyph, hb, hpend⟩ := parPre_charges_inr hok hpre
    rw [hyph] at hph
    refine parInv_of_inr ht₂ he₂ hn₂ hm₂ hd (by rw [hph]; rfl) hτ fun p₁ hp₁ => ?_
    obtain ⟨hc, hle, hlt⟩ := hpend p₁ hp₁
    refine ⟨hc, hle, ?_⟩
    cases b with
    | false => exact hlt rfl
    | true =>
      have hx := hb rfl
      unfold ParInv at hinv
      rw [hx] at hinv
      exact (hinv.2 p₁ hp₁).2.2 rfl _ hm₂.1

/-- **no state that a play from a start state reaches is cut by the guard** -/
theorem par_reach_ok (hI : ParInfoAgrees G₁ G₂ κ I) {fixed₁ fixed₂ : K → D}
    (ht₁ : G₁.TimeInState fixed₁ c₁.t) (ht₂ : G₂.TimeInState fixed₂ c₂.t)
    (he₁ : G₁.EventTimeAt c₁) (he₂ : G₂.EventTimeAt c₂)
    (hn₁ : G₁.EventNotEarly c₁) (hn₂ : G₂.EventNotEarly c₂) {x₁ : X₁} {x₂ : X₂}
    (h0 : c₁.t x₁ = c₂.t x₂) (h : List (Move (S₁.par S₂ κ) (ParState S₁ S₂ X₁ X₂)))
    (hh : (G₁.par G₂ c₁ c₂ κ I fixed tie).IsHistory ⟨x₁, x₂, .start⟩ h) :
    parOK G₁ G₂ c₁ c₂ (EventGameForm.endState ⟨x₁, x₂, .start⟩ h) = true := by
  apply parOK_of_inv
  suffices hs : ∀ x, ParInv G₁ G₂ c₁ c₂ x → (G₁.par G₂ c₁ c₂ κ I fixed tie).IsHistory x h →
      ParInv G₁ G₂ c₁ c₂ (EventGameForm.endState x h) from
    hs _ (parInv_start hn₁ hn₂ h0) hh
  clear hh
  induction h with
  | nil => intro x hx _; exact hx
  | cons m h ih =>
    rintro x hx ⟨hs, hm, hh⟩
    rw [EventGameForm.endState_cons]
    exact ih m.dst (parInv_step hI ht₁ ht₂ he₁ he₂ hn₁ hn₂ hm (hs ▸ hx)) hh

end Reach

/-! ### Policies and the record -/

/-- **the goal-wise product of two profiles**: a move of component 1 reads the first part of the
information state with `π₁`, one of component 2 the second part with `π₂` -/
def Profile.par {κ : S₂.M → S₁.M} (π₁ : Profile S₁ K) (π₂ : Profile S₂ K) :
    Profile (S₁.par S₂ κ) K := fun e b => match e with
  | .inl e₁ => (π₁ e₁ b.1).map Sum.inl
  | .inr e₂ => (π₂ e₂ b.2).map Sum.inr

/-- the product of two legal profiles is legal -/
theorem Profile.par_legal [Semiring K] [PartialOrder K] {κ : S₂.M → S₁.M} {π₁ : Profile S₁ K}
    {π₂ : Profile S₂ K} (h₁ : π₁.Legal) (h₂ : π₂.Legal) :
    (Profile.par (κ := κ) π₁ π₂).Legal where
  onMenu := by
    rintro (e₁ | e₂) b a ha
    · obtain ⟨a₁, ha₁, rfl⟩ := FinDist.charges_map_iff.1 ha
      exact List.mem_map_of_mem (h₁.onMenu e₁ b.1 a₁ ha₁)
    · obtain ⟨a₂, ha₂, rfl⟩ := FinDist.charges_map_iff.1 ha
      exact List.mem_map_of_mem (h₂.onMenu e₂ b.2 a₂ ha₂)
  prob := by
    rintro (e₁ | e₂) b hne
    · refine (h₁.prob e₁ b.1 fun h => hne ?_).map _
      show (S₁.menu e₁ b.1).map Sum.inl = []
      rw [h]; rfl
    · refine (h₂.prob e₂ b.2 fun h => hne ?_).map _
      show (S₂.menu e₂ b.2).map Sum.inr = []
      rw [h]; rfl

/-- the product of two joint policies along a matching: a move is one component's, so its law
reads that component's part of the tuple (for component 2 at the entries of `κ j`) -/
def InfoPolicy.par (κ : S₂.M → S₁.M) (own₁ : S₁.M → Bool) (own₂ : S₂.M → Bool)
    (τ₁ : InfoPolicy S₁ K) (τ₂ : InfoPolicy S₂ K) : InfoPolicy (S₁.par S₂ κ) K :=
  fun e t => match e with
  | .inl e₁ =>
    (τ₁ e₁ fun i => if believed S₁ own₁ i = true then (t i).map Prod.fst else none).map Sum.inl
  | .inr e₂ =>
    (τ₂ e₂ fun j => if believed S₂ own₂ j = true then (t (κ j)).map Prod.snd else none).map
      Sum.inr

section Record

variable [Ring K] [LinearOrder K] [NoWait D] [DecidableEq X₁] [DecidableEq X₂]
  {G₁ : EventGameForm S₁ X₁ K D} {G₂ : EventGameForm S₂ X₂ K D}
  {c₁ : TimeData S₁ X₁ K} {c₂ : TimeData S₂ X₂ K} {κ : S₂.M → S₁.M}
  {I : S₁.M → ParState S₁ S₂ X₁ X₂ → S₁.B × S₂.B} {fixed : K → D}
  {tie : S₁.E → X₁ → S₂.E → X₂ → Bool}

/-- the lift of a product profile at a move of component 1 is component 1's lift -/
theorem lift_par_inl (hI : ParInfoAgrees G₁ G₂ κ I) (π₁ : Profile S₁ K) (π₂ : Profile S₂ K)
    (e₁ : S₁.E) (y : ParState S₁ S₂ X₁ X₂) :
    (G₁.par G₂ c₁ c₂ κ I fixed tie).lift (Profile.par π₁ π₂) (.inl e₁) y =
      (G₁.lift π₁ e₁ y.s₁).map Sum.inl := by
  show (π₁ e₁ (I (S₁.owner e₁) y).1).map Sum.inl = _
  rw [hI.1 e₁ y]; rfl

/-- the lift of a product profile at a draw of component 2 is component 2's lift -/
theorem lift_par_inr (hI : ParInfoAgrees G₁ G₂ κ I) (π₁ : Profile S₁ K) (π₂ : Profile S₂ K)
    {x₂ : X₂} {e₂ : S₂.E} {y : ParState S₁ S₂ X₁ X₂} (hc : (G₂.pre x₂).Charges (e₂, y.s₂)) :
    (G₁.par G₂ c₁ c₂ κ I fixed tie).lift (Profile.par π₁ π₂) (.inr e₂) y =
      (G₂.lift π₂ e₂ y.s₂).map Sum.inr := by
  show (π₂ e₂ (I (κ (S₂.owner e₂)) y).2).map Sum.inr = _
  rw [hI.2 x₂ (e₂, y.s₂) hc y rfl]; rfl

/-- **the lift of a product of joint policies** under the information pair, at a move of
component 1: component 1's lift -/
theorem liftInfo_par_inl {μ : S₁.M → S₂.M} (own₁ : S₁.M → Bool) (own₂ : S₂.M → Bool)
    (τ₁ : InfoPolicy S₁ K) (τ₂ : InfoPolicy S₂ K) (e₁ : S₁.E) (y : ParState S₁ S₂ X₁ X₂) :
    (G₁.par G₂ c₁ c₂ κ (parInfo G₁ G₂ μ) fixed tie).liftInfo
        (believed (S₁.par S₂ κ) fun i => own₁ i && own₂ (μ i))
        (InfoPolicy.par κ own₁ own₂ τ₁ τ₂) (.inl e₁) y
      = (G₁.liftInfo (believed S₁ own₁) τ₁ e₁ y.s₁).map Sum.inl := by
  have h1 : (fun i => if believed S₁ own₁ i = true then
        ((G₁.par G₂ c₁ c₂ κ (parInfo G₁ G₂ μ) fixed tie).infoTuple
          (believed (S₁.par S₂ κ) fun i => own₁ i && own₂ (μ i)) y i).map Prod.fst
        else none) = G₁.infoTuple (believed S₁ own₁) y.s₁ := by
    funext i
    by_cases hi : believed S₁ own₁ i = true
    · have hk : S₁.kind i = Kind.player ∧ own₁ i = false := by simpa [believed] using hi
      simp [EventGameForm.infoTuple, believed, hk.1, hk.2, EventGameForm.par, parInfo]
    · simp [EventGameForm.infoTuple, hi]
  show (τ₁ e₁ fun i => if believed S₁ own₁ i = true then
      ((G₁.par G₂ c₁ c₂ κ (parInfo G₁ G₂ μ) fixed tie).infoTuple
        (believed (S₁.par S₂ κ) fun i => own₁ i && own₂ (μ i)) y i).map Prod.fst
      else none).map Sum.inl = (τ₁ e₁ (G₁.infoTuple (believed S₁ own₁) y.s₁)).map Sum.inl
  rw [h1]

/-- **the lift of a product of joint policies** under the information pair, at a move of
component 2: component 2's lift, where the players of component 2 are matched -/
theorem liftInfo_par_inr {μ : S₁.M → S₂.M} (hb : ∀ j, S₂.kind j = Kind.player → μ (κ j) = j)
    (hk : ∀ j, S₂.kind j = Kind.player → S₁.kind (κ j) = Kind.player) (own₁ : S₁.M → Bool)
    (own₂ : S₂.M → Bool) (τ₁ : InfoPolicy S₁ K) (τ₂ : InfoPolicy S₂ K) (e₂ : S₂.E)
    (y : ParState S₁ S₂ X₁ X₂) :
    (G₁.par G₂ c₁ c₂ κ (parInfo G₁ G₂ μ) fixed tie).liftInfo
        (believed (S₁.par S₂ κ) fun i => own₁ i && own₂ (μ i))
        (InfoPolicy.par κ own₁ own₂ τ₁ τ₂) (.inr e₂) y
      = (G₂.liftInfo (believed S₂ own₂) τ₂ e₂ y.s₂).map Sum.inr := by
  have h2 : (fun j => if believed S₂ own₂ j = true then
        ((G₁.par G₂ c₁ c₂ κ (parInfo G₁ G₂ μ) fixed tie).infoTuple
          (believed (S₁.par S₂ κ) fun i => own₁ i && own₂ (μ i)) y (κ j)).map Prod.snd
        else none) = G₂.infoTuple (believed S₂ own₂) y.s₂ := by
    funext j
    by_cases hj : believed S₂ own₂ j = true
    · have hk' : S₂.kind j = Kind.player ∧ own₂ j = false := by simpa [believed] using hj
      have hb' := hb j hk'.1
      have hκ := hk j hk'.1
      simp [EventGameForm.infoTuple, believed, hκ, hb', hk'.1, hk'.2, EventGameForm.par,
        parInfo]
    · simp [EventGameForm.infoTuple, hj]
  show (τ₂ e₂ fun j => if believed S₂ own₂ j = true then
      ((G₁.par G₂ c₁ c₂ κ (parInfo G₁ G₂ μ) fixed tie).infoTuple
        (believed (S₁.par S₂ κ) fun i => own₁ i && own₂ (μ i)) y (κ j)).map Prod.snd
      else none).map Sum.inr = (τ₂ e₂ (G₂.infoTuple (believed S₂ own₂) y.s₂)).map Sum.inr
  rw [h2]

end Record

/-- the pair of two meanings on the product states: a pair of reach goals is attained where
both hold; pairs of sequences cell by cell -/
def Meaning.par : Meaning X₁ → Meaning X₂ → Meaning (ParState S₁ S₂ X₁ X₂)
  | .reach t₁, .reach t₂ => .reach fun x => t₁ x.s₁ && t₂ x.s₂
  | .waypoints c₁, .waypoints c₂ =>
      .waypoints (List.zipWith (fun a b => fun x : ParState S₁ S₂ X₁ X₂ => a x.s₁ && b x.s₂)
        c₁ c₂)
  | _, _ => .reach fun _ => false

/-- the pair of two goal sets on the product states; volumes multiply -/
def GoalSet.par {Γ₁ Γ₂ A₁ A₂ : Type} [Mul K] (𝒢₁ : GoalSet Γ₁ A₁ X₁ K)
    (𝒢₂ : GoalSet Γ₂ A₂ X₂ K) : GoalSet (Γ₁ × Γ₂) (A₁ × A₂) (ParState S₁ S₂ X₁ X₂) K where
  carrier := fun g => 𝒢₁.carrier g.1 ∧ 𝒢₂.carrier g.2
  meaning := fun g => (𝒢₁.meaning g.1).par (𝒢₂.meaning g.2)
  aims := fun g => (𝒢₁.aims g.1).zip (𝒢₂.aims g.2)
  volume := fun g => 𝒢₁.volume g.1 * 𝒢₂.volume g.2

/-- the record of the product along a matching, as `HumanModel.prod` -/
def HumanModel.par {Γ₁ Γ₂ A₁ A₂ : Type} [Mul K] (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M)
    (H₁ : HumanModel S₁ (GoalSet Γ₁ A₁ X₁ K) A₁ X₁ K)
    (H₂ : HumanModel S₂ (GoalSet Γ₂ A₂ X₂ K) A₂ X₂ K) :
    HumanModel (S₁.par S₂ κ) (GoalSet (Γ₁ × Γ₂) (A₁ × A₂) (ParState S₁ S₂ X₁ X₂) K) (A₁ × A₂)
      (ParState S₁ S₂ X₁ X₂) K where
  own := fun i => H₁.own i && H₂.own (μ i)
  relevant := fun x => (H₁.relevant x.s₁).filter fun h => decide (μ h ∈ H₂.relevant x.s₂)
  goals := fun i => (H₁.goals i).par (H₂.goals (μ i))
  cond := fun i a => InfoPolicy.par κ H₁.own H₂.own (H₁.cond i a.1) (H₂.cond (μ i) a.2)
  joint := InfoPolicy.par κ H₁.own H₂.own H₁.joint H₂.joint

/-- the world model of the product: the information pair, fixed durations, and the product
weight at the start states -/
def WorldModel.par [Ring K] [LinearOrder K] [DecidableEq X₁] [DecidableEq X₂]
    (W₁ : WorldModel S₁ X₁ K) (W₂ : WorldModel S₂ X₂ K) (c₁ : TimeData S₁ X₁ K)
    (c₂ : TimeData S₂ X₂ K) (κ : S₂.M → S₁.M) (μ : S₁.M → S₂.M)
    (tie : S₁.E → X₁ → S₂.E → X₂ → Bool) : WorldModel (S₁.par S₂ κ) (ParState S₁ S₂ X₁ X₂) K :=
  { W₁.toEventGameForm.par W₂.toEventGameForm c₁ c₂ κ
      (parInfo W₁.toEventGameForm W₂.toEventGameForm μ) WaitLaw.fixed tie with
    importance := (W₁.importance.bind fun x₁ => W₂.importance.map fun x₂ => (x₁, x₂)).map
      fun p => (⟨p.1, p.2, .start⟩ : ParState S₁ S₂ X₁ X₂) }

/-- the component moves of a product history, as a pair of lists -/
def parSplit (κ : S₂.M → S₁.M) : List (Move (S₁.par S₂ κ) (ParState S₁ S₂ X₁ X₂)) →
    List (Move S₁ X₁) × List (Move S₂ X₂)
  | [] => ([], [])
  | m :: h =>
    let r := parSplit κ h
    match m.e, m.a with
    | .inl e₁, .inl a₁ => (⟨m.src.s₁, e₁, m.y.s₁, a₁, m.dst.s₁⟩ :: r.1, r.2)
    | .inr e₂, .inr a₂ => (r.1, ⟨m.src.s₂, e₂, m.y.s₂, a₂, m.dst.s₂⟩ :: r.2)
    | _, _ => r

/-! ### The example (Section 1.3 of the specification), over ℚ by the kernel -/

namespace ParExample

inductive Mv | h deriving DecidableEq, Repr
inductive Ev | ea | ed | eb deriving DecidableEq, Repr
inductive Ac | go | L | R deriving DecidableEq, Repr
inductive SA | a0 | a1 | a2 | c0 | cL | cR deriving DecidableEq, Repr
inductive SB | b0 | p1 | p3 | b1 | b3 deriving DecidableEq, Repr

instance : Enum SA := ⟨[.a0, .a1, .a2, .c0, .cL, .cR], fun x => by cases x <;> decide, by decide⟩
instance : Enum SB := ⟨[.b0, .p1, .p3, .b1, .b3], fun x => by cases x <;> decide, by decide⟩

/-- one human, a player; the information state is the state of the component -/
def sig : GameSig where
  M := Mv
  E := Ev
  B := SA ⊕ SB
  A := Ac
  kind _ := .player
  owner _ := .h
  menu e _ := match e with
    | .ed => [.L, .R]
    | _ => [.go]

/-- component A: `a0 → a1 → a2` (events at the times 1 and 2, forced), and `c0 → cL | cR` (the
human decides at the time `d`) -/
def formA (d : ℚ) : EventGameForm sig SA ℚ where
  info _ x := .inl x
  pre x := match x with
    | .a0 => FinDist.pure (.ea, .a0)
    | .a1 => FinDist.pure (.ea, .a1)
    | .c0 => FinDist.pure (.ed, .c0)
    | _ => FinDist.zero
  land e y a := match e, y, a with
    | .ea, .a0, .go => FinDist.pure .a1
    | .ea, .a1, .go => FinDist.pure .a2
    | .ed, .c0, .L => FinDist.pure .cL
    | .ed, .c0, .R => FinDist.pure .cR
    | _, _, _ => FinDist.zero
  hold m := match m.src with
    | .c0 => WaitLaw.fixed d
    | _ => WaitLaw.fixed 1
  wp _ _ := true
  rank x := match x with
    | .a0 => 2
    | .a1 | .c0 => 1
    | _ => 0

/-- the times of component A -/
def timeA (d : ℚ) : TimeData sig SA ℚ where
  t x := match x with
    | .a1 => 1
    | .a2 => 2
    | .cL | .cR => d
    | _ => 0
  et x _ _ := match x with
    | .a0 => 1
    | .a1 => 2
    | .c0 => d
    | _ => 0

/-- component B: one event of nature, at the time `u` or `v` with probability 1/2 each -/
def formB (u v : ℚ) : EventGameForm sig SB ℚ where
  info _ x := .inr x
  pre x := match x with
    | .b0 => ⟨[((.eb, .p1), 1 / 2), ((.eb, .p3), 1 / 2)]⟩
    | _ => FinDist.zero
  land e y _ := match e, y with
    | .eb, .p1 => FinDist.pure .b1
    | .eb, .p3 => FinDist.pure .b3
    | _, _ => FinDist.zero
  hold m := match m.y with
    | .p1 => WaitLaw.fixed u
    | _ => WaitLaw.fixed v
  wp _ _ := true
  rank x := match x with
    | .b0 => 1
    | _ => 0

/-- the times of component B -/
def timeB (u v : ℚ) : TimeData sig SB ℚ where
  t x := match x with
    | .b1 => u
    | .b3 => v
    | _ => 0
  et _ _ y := match y with
    | .p1 => u
    | .p3 => v
    | _ => 0

theorem formA_wf : (formA 1).WF := (formA 1).wfB_iff.1 (by decide +kernel)
theorem formB_wf : (formB 1 3).WF := (formB 1 3).wfB_iff.1 (by decide +kernel)

/-- the moves of component A -/
theorem formA_moves (d : ℚ) {m : Move sig SA} (hm : (formA d).IsMove m) :
    m = ⟨.a0, .ea, .a0, .go, .a1⟩ ∨ m = ⟨.a1, .ea, .a1, .go, .a2⟩ ∨
      m = ⟨.c0, .ed, .c0, .L, .cL⟩ ∨ m = ⟨.c0, .ed, .c0, .R, .cR⟩ := by
  obtain ⟨src, e, y, a, dst⟩ := m
  obtain ⟨hp, ha, hl⟩ := hm
  cases src <;> simp only [formA] at hp
  all_goals try exact absurd hp not_charges_zero
  all_goals
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (FinDist.Charges.of_pure hp)
    cases a <;> simp only [formA] at hl <;>
      first
      | exact absurd hl not_charges_zero
      | (obtain rfl := FinDist.Charges.of_pure hl; simp)

/-- the moves of component B -/
theorem formB_moves (u v : ℚ) {m : Move sig SB} (hm : (formB u v).IsMove m) :
    m = ⟨.b0, .eb, .p1, .go, .b1⟩ ∨ m = ⟨.b0, .eb, .p3, .go, .b3⟩ := by
  obtain ⟨src, e, y, a, dst⟩ := m
  obtain ⟨hp, ha, hl⟩ := hm
  cases src <;> simp only [formB] at hp
  all_goals try exact absurd hp not_charges_zero
  obtain ⟨w, hw, -⟩ := hp
  simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hw
  rcases hw with ⟨⟨rfl, rfl⟩, -⟩ | ⟨⟨rfl, rfl⟩, -⟩ <;>
    obtain rfl : a = Ac.go := List.mem_singleton.1 ha <;>
    obtain rfl := FinDist.Charges.of_pure hl <;> simp

theorem formA_eventTime (d : ℚ) : (formA d).EventTimeAt (timeA d) := by
  intro m hm
  rcases formA_moves d hm with rfl | rfl | rfl | rfl <;>
    exact ⟨fun _ => rfl, fun h => absurd h (by simp [formA])⟩

theorem formB_eventTime (u v : ℚ) : (formB u v).EventTimeAt (timeB u v) := by
  intro m hm
  rcases formB_moves u v hm with rfl | rfl <;>
    exact ⟨fun _ => rfl, fun h => absurd h (by simp [formB])⟩

theorem formA_time (d : ℚ) : (formA d).TimeInState WaitLaw.fixed (timeA d).t := by
  intro m hm
  rcases formA_moves d hm with rfl | rfl | rfl | rfl <;>
    refine ⟨fun _ => ?_, fun h => absurd h (by simp [formA])⟩ <;>
    norm_num [formA, timeA]

theorem formB_time (u v : ℚ) : (formB u v).TimeInState WaitLaw.fixed (timeB u v).t := by
  intro m hm
  rcases formB_moves u v hm with rfl | rfl <;>
    refine ⟨fun _ => ?_, fun h => absurd h (by simp [formB])⟩ <;>
    norm_num [formB, timeB]

abbrev PS := ParState sig sig SA SB

/-- the product with the order `first` at ties (true: A first) -/
def prodF (d u v : ℚ) (first : Bool) : EventGameForm (sig.par sig id) PS ℚ :=
  (formA d).par (formB u v) (timeA d) (timeB u v) id (parInfo (formA d) (formB u v) id)
    WaitLaw.fixed (fun _ _ _ _ => first)

theorem prodF_agrees (d u v : ℚ) :
    ParInfoAgrees (formA d) (formB u v) id (parInfo (formA d) (formB u v) id) :=
  parInfo_agrees fun _ _ _ => ⟨rfl, rfl⟩

/-- the product of ex1 is well-formed (`par_wf`) -/
theorem prodF_wf (first : Bool) : (prodF 1 1 3 first).WF :=
  par_wf formA_wf formB_wf (prodF_agrees 1 1 3) (fun _ _ _ => rfl)
    (fun _ hd => WaitLaw.fixed_wf hd) WaitLaw.none_wf (formA_eventTime 1) (formB_eventTime 1 3)

/-- the world time is in the state of the product (`par_timeInState`) -/
theorem prodF_timeInState (d u v : ℚ) (first : Bool) :
    (prodF d u v first).TimeInState WaitLaw.fixed (ParState.time (timeA d) (timeB u v)) :=
  par_timeInState (prodF_agrees d u v) (formA_time d) (formB_time u v)

def πgo : Profile sig ℚ := Profile.pure fun e _ => match e with
  | .ed => .L
  | _ => .go

def start (x : SA) : PS := ⟨x, .b0, .start⟩

/-- the event types and the durations along each history, with its weight -/
def trace (d u v : ℚ) (first : Bool) (x : SA) (σ : StatePolicy (sig.par sig id) PS ℚ) :
    List (List (Ev ⊕ Ev) × List ℚ × ℚ) :=
  ((prodF d u v first).pathLawFrom σ (start x)).entries.map fun p =>
    (p.1.map Move.e, p.1.map fun m =>
      m.dst.time (timeA d) (timeB u v) - m.src.time (timeA d) (timeB u v), p.2)

def σgo (d u v : ℚ) (first : Bool) : StatePolicy (sig.par sig id) PS ℚ :=
  (prodF d u v first).lift (Profile.par πgo πgo)

/-- (1) fixed durations and a tie at the time 1: A first -/
theorem ex1_tieA : trace 1 1 3 true .a0 (σgo 1 1 3 true) =
    [([.inl .ea, .inr .eb, .inl .ea], [1, 0, 1], 1 / 2),
     ([.inl .ea, .inl .ea, .inr .eb], [1, 1, 1], 1 / 2)] := by
  decide +kernel

/-- (1) B first -/
theorem ex1_tieB : trace 1 1 3 false .a0 (σgo 1 1 3 false) =
    [([.inr .eb, .inl .ea, .inl .ea], [1, 0, 1], 1 / 2),
     ([.inl .ea, .inl .ea, .inr .eb], [1, 1, 1], 1 / 2)] := by
  decide +kernel

/-- (1) **independence on ex1** (`par_split`, by the kernel): the law of the component moves of
the product's histories is the product of the two path laws, for both orders at ties -/
theorem ex1_split (first : Bool) :
    (((prodF 1 1 3 first).pathLawFrom (σgo 1 1 3 first) (start .a0)).map (parSplit id)).toFinsupp
      = (((formA 1).pathLawFrom ((formA 1).lift πgo) .a0).bind fun h₁ =>
          ((formB 1 3).pathLawFrom ((formB 1 3).lift πgo) .b0).map fun h₂ =>
            (h₁, h₂)).toFinsupp := by
  rw [← FinDist.equivB_iff]
  cases first <;> decide +kernel

/-- a pair goal that reads the state between the two events of a tie: (a1, b0) holds at the
time 1 in both histories under the order A first, and under B first only when B's event is
late -/
def goal1 (x : PS) : Bool := decide (x.s₁ = .a1) && decide (x.s₂ = .b0)

theorem ex1_pairGoal :
    (prodF 1 1 3 true).gacMaxOver (fun _ => false) (fun _ => 1) (σgo 1 1 3 true) goal1
      (fun _ => 0) (start .a0) = 1 ∧
    (prodF 1 1 3 false).gacMaxOver (fun _ => false) (fun _ => 1) (σgo 1 1 3 false) goal1
      (fun _ => 0) (start .a0) = 1 / 2 := by
  decide +kernel

/-- the guard: a pending draw that the state of its component does not charge, or one that is
earlier than the time of the state, gives no draw -/
theorem guard_cuts :
    ((prodF 1 1 3 true).pre ⟨.a1, .b0, .last₁ false (some (.eb, .b1))⟩).entries = [] ∧
    ((prodF 1 1 3 true).pre ⟨.a2, .b0, .last₁ false (some (.eb, .p1))⟩).entries = [] ∧
    ((prodF 1 1 3 true).pre ⟨.a1, .b0, .last₁ false (some (.eb, .p1))⟩).entries.length = 1 := by
  decide +kernel

/-- (2) the human decides in A at the time 1, and B's event is at the time 1 too; the human
observes B (the information pair) and plays `L` once B has moved -/
def πobs : Profile (sig.par sig id) ℚ := fun e b => match e with
  | .inl .ed => match (b.2 : SA ⊕ SB) with
    | .inr .b0 => FinDist.pure (.inl .R)
    | _ => FinDist.pure (.inl .L)
  | .inl _ => FinDist.pure (.inl .go)
  | .inr _ => FinDist.pure (.inr .go)

def acts (d u v : ℚ) (first : Bool) (x : SA) (σ : StatePolicy (sig.par sig id) PS ℚ) :
    List (List (Ac ⊕ Ac) × ℚ) :=
  ((prodF d u v first).pathLawFrom σ (start x)).entries.map fun p => (p.1.map Move.a, p.2)

theorem ex2_order :
    acts 1 1 1 true .c0 ((prodF 1 1 1 true).lift πobs)
      = [([.inl .R, .inr .go], 1 / 2), ([.inl .R, .inr .go], 1 / 2)] ∧
    acts 1 1 1 false .c0 ((prodF 1 1 1 false).lift πobs)
      = [([.inr .go, .inl .L], 1 / 2), ([.inr .go, .inl .L], 1 / 2)] ∧
    acts 1 1 1 true .c0 (σgo 1 1 1 true)
      = [([.inl .L, .inr .go], 1 / 2), ([.inl .L, .inr .go], 1 / 2)] ∧
    acts 1 1 1 false .c0 (σgo 1 1 1 false)
      = [([.inr .go, .inl .L], 1 / 2), ([.inr .go, .inl .L], 1 / 2)] := by
  decide +kernel

/-- (3) the human decides in A at the time 2; B's event comes at the time 3 or 4 and is pending
when the human decides.  The goal: (cL, b1) or (cR, b3). -/
def goal3 (x : PS) : Bool :=
  (decide (x.s₁ = .cL) && decide (x.s₂ = .b1)) || (decide (x.s₁ = .cR) && decide (x.s₂ = .b3))

def πL : Profile sig ℚ := Profile.pure fun e _ => match e with
  | .ed => .L
  | _ => .go

def πR : Profile sig ℚ := Profile.pure fun e _ => match e with
  | .ed => .R
  | _ => .go

def cap3 (who : Bool) (σ : StatePolicy (sig.par sig id) PS ℚ) : ℚ :=
  (prodF 2 3 4 true).gacMaxOver (fun _ => who) (fun _ => 1) σ goal3 (fun _ => 0) (start .c0)

/-- the state-wise optimum reads the pending draw (1); each policy that does not read it
attains 1/2 -/
theorem ex3_clairvoyant :
    cap3 true (σgo 2 3 4 true) = 1 ∧
    cap3 false ((prodF 2 3 4 true).lift (Profile.par πL πgo)) = 1 / 2 ∧
    cap3 false ((prodF 2 3 4 true).lift (Profile.par πR πgo)) = 1 / 2 := by
  decide +kernel

end ParExample

end SafeAgents

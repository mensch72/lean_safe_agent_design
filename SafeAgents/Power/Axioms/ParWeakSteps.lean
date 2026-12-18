import SafeAgents.Power.Axioms.ParWeakReach

/-!
# The race product of two members: one move keeps the reach goals in sight

Helpers of the weak coverage of the race product (`SafeAgents/Power/Axioms/ParWeakCover.lean`).

* The draws and landings of the product that the race and the events of the components make
  (`parSG_pre_race_both`, `parSG_pre_in₁`, `parSG_pre_joint₁`, `parSG_land_in₁_charges`, …).
* The invariant of the phases (`parSGPosInv`): each component is where its goal is reached or
  reachable, in the form that the phase asks; from each of its states one charged move of the
  product hits the pair goal or stays in the invariant (`parSG_par_step`).
-/

namespace SafeAgents

/-! ### The draws and landings of the product -/

section Steps

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type} [Field K] [LinearOrder K] [DecidableEq X₁]
  [DecidableEq X₂] [NoWait D] (G₁ : EventGameForm S₁ X₁ K D) (G₂ : EventGameForm S₂ X₂ K D)
  (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (fixed : K → D) (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K)

/- In this section `𝒫` is the race product `G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂`. -/
local notation "𝒫" => EventGameForm.parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂

/-- **The pre-event kernel of the product at a phase of the race** is the race of the
components' laws of draws.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, the component states, the scalars and the
  laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `a`, `b`: the component states
* `φ`: the phase
* `hφ`: `φ` is `fresh`, `pend₁ p` or `pend₂ p`

The result is the equation of the pre-event kernel at `(a, b, φ)` with the race. -/
theorem parSG_pre_race (a : X₁) (b : X₂) (φ : ParPhase S₁.E X₁ S₂.E X₂)
    (hφ : φ = .fresh ∨ (∃ p, φ = .pend₁ p) ∨ ∃ p, φ = .pend₂ p) :
    (𝒫).pre (a, b, φ) = FinDist.race (EventGameForm.parLaw₁ G₁ (a, b, φ))
      (EventGameForm.parLaw₂ G₂ (a, b, φ)) (fun p => τ₁ p.2) (fun p => τ₂ p.2)
      (fun p q => (Sum.inl p.1, (p.2, b, .in₁ q))) (fun p q => (Sum.inr p.1, (a, p.2, .in₂ q)))
      (fun p₁ p₂ => (Sum.inl p₁.1, (p₁.2, b, .joint₁ a p₂))) := by
  rcases hφ with rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩ <;> rfl

/-- **The race of two charged draws in the product**: at a phase of the race the product charges
the move of the earlier draw, with the other stored, or the joint event of a tie.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `a`, `b`: the component states
* `φ`: the phase
* `hφ`: `φ` is `fresh`, `pend₁ p` or `pend₂ p`
* `p₁`, `p₂`: the draws of the two components
* `h₁`: component 1's law in the race charges `p₁`
* `h₂`: component 2's law in the race charges `p₂`

The result is that the product charges at `(a, b, φ)` the draw of component 1 with `p₂` stored
if `τ₁ p₁.2 < τ₂ p₂.2`, that of component 2 with `p₁` stored if `τ₂ p₂.2 < τ₁ p₁.2`, and the
draw of component 1 starting the joint event otherwise. -/
theorem parSG_pre_race_both {a : X₁} {b : X₂} {φ : ParPhase S₁.E X₁ S₂.E X₂}
    (hφ : φ = .fresh ∨ (∃ p, φ = .pend₁ p) ∨ ∃ p, φ = .pend₂ p) {p₁ : S₁.E × X₁}
    {p₂ : S₂.E × X₂} (h₁ : (EventGameForm.parLaw₁ G₁ (a, b, φ)).Charges p₁)
    (h₂ : (EventGameForm.parLaw₂ G₂ (a, b, φ)).Charges p₂) :
    ((𝒫).pre (a, b, φ)).Charges
      (if τ₁ p₁.2 < τ₂ p₂.2 then (Sum.inl p₁.1, (p₁.2, b, .in₁ (some p₂)))
        else if τ₂ p₂.2 < τ₁ p₁.2 then (Sum.inr p₂.1, (a, p₂.2, .in₂ (some p₁)))
        else (Sum.inl p₁.1, (p₁.2, b, .joint₁ a p₂))) := by
  rw [parSG_pre_race G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ a b φ hφ]
  exact parSG_race_both h₁ h₂

/-- **The race of a charged draw of component 1 against no draw** in the product.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `a`, `b`: the component states
* `φ`: the phase
* `hφ`: `φ` is `fresh`, `pend₁ p` or `pend₂ p`
* `p₁`: the draw of component 1
* `h₁`: component 1's law in the race charges `p₁`
* `h₂`: component 2's law in the race is empty

The result is that the product charges `(inl p₁.1, (p₁.2, b, in₁ none))` at `(a, b, φ)`. -/
theorem parSG_pre_race_left {a : X₁} {b : X₂} {φ : ParPhase S₁.E X₁ S₂.E X₂}
    (hφ : φ = .fresh ∨ (∃ p, φ = .pend₁ p) ∨ ∃ p, φ = .pend₂ p) {p₁ : S₁.E × X₁}
    (h₁ : (EventGameForm.parLaw₁ G₁ (a, b, φ)).Charges p₁)
    (h₂ : (EventGameForm.parLaw₂ G₂ (a, b, φ)).entries = []) :
    ((𝒫).pre (a, b, φ)).Charges (Sum.inl p₁.1, (p₁.2, b, .in₁ none)) := by
  rw [parSG_pre_race G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ a b φ hφ]
  exact parSG_race_left h₁ h₂

/-- **The race of no draw of component 1 against a charged draw of component 2** in the
product.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `a`, `b`: the component states
* `φ`: the phase
* `hφ`: `φ` is `fresh`, `pend₁ p` or `pend₂ p`
* `p₂`: the draw of component 2
* `h₁`: component 1's law in the race is empty
* `h₂`: component 2's law in the race charges `p₂`

The result is that the product charges `(inr p₂.1, (a, p₂.2, in₂ none))` at `(a, b, φ)`. -/
theorem parSG_pre_race_right {a : X₁} {b : X₂} {φ : ParPhase S₁.E X₁ S₂.E X₂}
    (hφ : φ = .fresh ∨ (∃ p, φ = .pend₁ p) ∨ ∃ p, φ = .pend₂ p) {p₂ : S₂.E × X₂}
    (h₁ : (EventGameForm.parLaw₁ G₁ (a, b, φ)).entries = [])
    (h₂ : (EventGameForm.parLaw₂ G₂ (a, b, φ)).Charges p₂) :
    ((𝒫).pre (a, b, φ)).Charges (Sum.inr p₂.1, (a, p₂.2, .in₂ none)) := by
  rw [parSG_pre_race G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ a b φ hφ]
  exact parSG_race_right h₁ h₂

omit [DecidableEq X₂] [NoWait D] in
/-- **A stored draw of component 1** is its law in the race when it is charged at its state.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parLaw₁`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X₁]`: as in `parLaw₁`
* `G₁`: the first form
* `a`, `b`: the component states
* `p`: the stored draw
* `h`: `G₁.pre a` charges `p`

The result is that `parLaw₁ G₁ (a, b, pend₁ p)` charges `p`. -/
theorem parSG_law₁_pend {a : X₁} {b : X₂} {p : S₁.E × X₁} (h : (G₁.pre a).Charges p) :
    (EventGameForm.parLaw₁ (S₂ := S₂) G₁ (a, b, .pend₁ p)).Charges p := by
  simp only [EventGameForm.parLaw₁]
  rw [ite_eq_left h]
  exact FinDist.charges_pure _

omit [DecidableEq X₁] [NoWait D] in
/-- **A stored draw of component 2** is its law in the race when it is charged at its state.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parLaw₂`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X₂]`: as in `parLaw₂`
* `G₂`: the second form
* `a`, `b`: the component states
* `p`: the stored draw
* `h`: `G₂.pre b` charges `p`

The result is that `parLaw₂ G₂ (a, b, pend₂ p)` charges `p`. -/
theorem parSG_law₂_pend {a : X₁} {b : X₂} {p : S₂.E × X₂} (h : (G₂.pre b).Charges p) :
    (EventGameForm.parLaw₂ (S₁ := S₁) G₂ (a, b, .pend₂ p)).Charges p := by
  simp only [EventGameForm.parLaw₂]
  rw [ite_eq_left h]
  exact FinDist.charges_pure _

/-- **A draw of component 1 inside its event** is a draw of the product.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `a`, `b`: the component states
* `q`: the stored draw of component 2
* `e`, `y`: the draw of component 1
* `h`: `G₁.pre a` charges `(e, y)`

The result is that the product charges `(inl e, (y, b, in₁ q))` at `(a, b, in₁ q)`. -/
theorem parSG_pre_in₁ {a : X₁} {b : X₂} {q : Option (S₂.E × X₂)} {e : S₁.E} {y : X₁}
    (h : (G₁.pre a).Charges (e, y)) :
    ((𝒫).pre (a, b, .in₁ q)).Charges (Sum.inl e, (y, b, .in₁ q)) :=
  FinDist.charges_map_iff.2 ⟨(e, y), h, rfl⟩

/-- **A draw of component 2 inside its event** is a draw of the product.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `a`, `b`: the component states
* `q`: the stored draw of component 1
* `e`, `y`: the draw of component 2
* `h`: `G₂.pre b` charges `(e, y)`

The result is that the product charges `(inr e, (a, y, in₂ q))` at `(a, b, in₂ q)`. -/
theorem parSG_pre_in₂ {a : X₁} {b : X₂} {q : Option (S₁.E × X₁)} {e : S₂.E} {y : X₂}
    (h : (G₂.pre b).Charges (e, y)) :
    ((𝒫).pre (a, b, .in₂ q)).Charges (Sum.inr e, (a, y, .in₂ q)) :=
  FinDist.charges_map_iff.2 ⟨(e, y), h, rfl⟩

/-- **A draw of component 1 in its part of a joint event** is a draw of the product, when the
draw of component 2 is charged and the time has not gone back.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `a`, `b`: the component states
* `old`: component 1's state before the instant
* `p`: component 2's draw of the instant
* `e`, `y`: the draw of component 1
* `hp`: `G₂.pre b` charges `p`
* `ht`: `t₁ old ≤ t₁ a`
* `h`: `G₁.pre a` charges `(e, y)`

The result is that the product charges `(inl e, (y, b, joint₁ old p))` at `(a, b, joint₁ old p)`.
-/
theorem parSG_pre_joint₁ {a : X₁} {b : X₂} {old : X₁} {p : S₂.E × X₂} {e : S₁.E} {y : X₁}
    (hp : (G₂.pre b).Charges p) (ht : t₁ old ≤ t₁ a) (h : (G₁.pre a).Charges (e, y)) :
    ((𝒫).pre (a, b, .joint₁ old p)).Charges (Sum.inl e, (y, b, .joint₁ old p)) := by
  show (EventGameForm.parPre G₁ G₂ t₁ τ₁ τ₂ (a, b, .joint₁ old p)).Charges _
  simp only [EventGameForm.parPre]
  rw [ite_eq_left ⟨hp, ht⟩]
  exact FinDist.charges_map_iff.2 ⟨(e, y), h, rfl⟩

/-- **Between the two parts of a joint event** the product draws component 2's stored draw.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `a`, `b`: the component states
* `new`: component 1's landing, not yet shown
* `p`: component 2's draw of the instant
* `hp`: `G₂.pre b` charges `p`
* `ht`: `t₁ a ≤ t₁ new`

The result is that the product charges `(inr p.1, (a, p.2, joint₂ new))` at
`(a, b, jointMid new p)`. -/
theorem parSG_pre_jointMid {a : X₁} {b : X₂} {new : X₁} {p : S₂.E × X₂}
    (hp : (G₂.pre b).Charges p) (ht : t₁ a ≤ t₁ new) :
    ((𝒫).pre (a, b, .jointMid new p)).Charges (Sum.inr p.1, (a, p.2, .joint₂ new)) := by
  show (EventGameForm.parPre G₁ G₂ t₁ τ₁ τ₂ (a, b, .jointMid new p)).Charges _
  simp only [EventGameForm.parPre]
  rw [ite_eq_left ⟨hp, ht⟩]
  exact FinDist.charges_pure _

/-- **A draw of component 2 in its part of a joint event** is a draw of the product, when the
time has not gone back.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `a`, `b`: the component states
* `new`: component 1's landing, not yet shown
* `e`, `y`: the draw of component 2
* `ht`: `t₁ a ≤ t₁ new`
* `h`: `G₂.pre b` charges `(e, y)`

The result is that the product charges `(inr e, (a, y, joint₂ new))` at `(a, b, joint₂ new)`. -/
theorem parSG_pre_joint₂ {a : X₁} {b : X₂} {new : X₁} {e : S₂.E} {y : X₂}
    (ht : t₁ a ≤ t₁ new) (h : (G₂.pre b).Charges (e, y)) :
    ((𝒫).pre (a, b, .joint₂ new)).Charges (Sum.inr e, (a, y, .joint₂ new)) := by
  show (EventGameForm.parPre G₁ G₂ t₁ τ₁ τ₂ (a, b, .joint₂ new)).Charges _
  simp only [EventGameForm.parPre]
  rw [ite_eq_left ht]
  exact FinDist.charges_map_iff.2 ⟨(e, y), h, rfl⟩

/-- **A landing of component 1 inside its event** is a landing of the product: the stored draw
comes back at a waypoint.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `e`, `y`, `c`: the event type, the pre-event state and the action of component 1
* `b`: component 2's state
* `q`: the stored draw of component 2
* `x'`: the landing of component 1
* `h`: `G₁.land e y c` charges `x'`

The result is that the product's landing charges `(x', b, after₁ q)` at a waypoint and
`(x', b, in₁ q)` otherwise. -/
theorem parSG_land_in₁_charges {e : S₁.E} {y : X₁} {c : S₁.A} {b : X₂} {q : Option (S₂.E × X₂)}
    {x' : X₁} (h : (G₁.land e y c).Charges x') :
    ((𝒫).land (Sum.inl e) (y, b, .in₁ q) (Sum.inl c)).Charges
      (if G₁.wp e y then (x', b, ParPhase.after₁ q) else (x', b, .in₁ q)) :=
  FinDist.charges_map_iff.2 ⟨x', h, rfl⟩

/-- **A landing of component 2 inside its event** is a landing of the product: the stored draw
comes back at a waypoint.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `e`, `y`, `c`: the event type, the pre-event state and the action of component 2
* `a`: component 1's state
* `q`: the stored draw of component 1
* `x'`: the landing of component 2
* `h`: `G₂.land e y c` charges `x'`

The result is that the product's landing charges `(a, x', after₂ q)` at a waypoint and
`(a, x', in₂ q)` otherwise. -/
theorem parSG_land_in₂_charges {e : S₂.E} {y : X₂} {c : S₂.A} {a : X₁} {q : Option (S₁.E × X₁)}
    {x' : X₂} (h : (G₂.land e y c).Charges x') :
    ((𝒫).land (Sum.inr e) (a, y, .in₂ q) (Sum.inr c)).Charges
      (if G₂.wp e y then (a, x', ParPhase.after₂ q) else (a, x', .in₂ q)) :=
  FinDist.charges_map_iff.2 ⟨x', h, rfl⟩

/-- **A landing of component 1 in its part of a joint event** is a landing of the product: at a
waypoint component 1 is shown at its state before the instant and its landing is stored.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `e`, `y`, `c`: the event type, the pre-event state and the action of component 1
* `b`: component 2's state
* `old`: component 1's state before the instant
* `p`: component 2's draw of the instant
* `x'`: the landing of component 1
* `h`: `G₁.land e y c` charges `x'`

The result is that the product's landing charges `(old, b, jointMid x' p)` at a waypoint and
`(x', b, joint₁ old p)` otherwise. -/
theorem parSG_land_joint₁_charges {e : S₁.E} {y : X₁} {c : S₁.A} {b : X₂} {old : X₁}
    {p : S₂.E × X₂} {x' : X₁} (h : (G₁.land e y c).Charges x') :
    ((𝒫).land (Sum.inl e) (y, b, .joint₁ old p) (Sum.inl c)).Charges
      (if G₁.wp e y then (old, b, .jointMid x' p) else (x', b, .joint₁ old p)) :=
  FinDist.charges_map_iff.2 ⟨x', h, rfl⟩

/-- **A landing of component 2 in its part of a joint event** is a landing of the product: at a
waypoint both landings are shown.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `e`, `y`, `c`: the event type, the pre-event state and the action of component 2
* `a`: component 1's state before the instant
* `new`: component 1's landing, not yet shown
* `x'`: the landing of component 2
* `h`: `G₂.land e y c` charges `x'`

The result is that the product's landing charges `(new, x', fresh)` at a waypoint and
`(a, x', joint₂ new)` otherwise. -/
theorem parSG_land_joint₂_charges {e : S₂.E} {y : X₂} {c : S₂.A} {a : X₁} {new : X₁} {x' : X₂}
    (h : (G₂.land e y c).Charges x') :
    ((𝒫).land (Sum.inr e) (a, y, .joint₂ new) (Sum.inr c)).Charges
      (if G₂.wp e y then (new, x', .fresh) else (a, x', .joint₂ new)) :=
  FinDist.charges_map_iff.2 ⟨x', h, rfl⟩

/-- **A move of the product hits the pair goal** when it is a waypoint move and both landings
are in their goals.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `g₁`, `g₂`: the goals of the two components
* `x`, `E`, `Y`, `A`, `Z`: the source, event type, pre-event state, action and landing
* `hw`: the move is a waypoint move of the product
* `h₁`: `g₁ Z.1`
* `h₂`: `g₂ Z.2.1`

The result is that the move hits `fun x => g₁ x.1 && g₂ x.2.1`. -/
theorem parSG_hit_par (g₁ : X₁ → Bool) (g₂ : X₂ → Bool) {x : ParState S₁ S₂ X₁ X₂}
    {E : S₁.E ⊕ S₂.E} {Y : ParState S₁ S₂ X₁ X₂} {A : S₁.A ⊕ S₂.A} {Z : ParState S₁ S₂ X₁ X₂}
    (hw : (𝒫).wp E Y = true) (h₁ : g₁ Z.1 = true) (h₂ : g₂ Z.2.1 = true) :
    (𝒫).hit (fun x => g₁ x.1 && g₂ x.2.1) ⟨x, E, Y, A, Z⟩ = true := by
  simp only [EventGameForm.hit, hw, h₁, h₂, Bool.and_self]

/-- **The waypoint flag of the product inside an event of component 1** is that of component 1.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `e`, `y`: the draw of component 1
* `b`: component 2's state
* `q`: the stored draw of component 2

The result is the equation of the product's waypoint flag at `(inl e, (y, b, in₁ q))` with
`G₁.wp e y`. -/
theorem parSG_wp_in₁ (e : S₁.E) (y : X₁) (b : X₂) (q : Option (S₂.E × X₂)) :
    (𝒫).wp (Sum.inl e) (y, b, .in₁ q) = G₁.wp e y := by
  show (G₁.wp e y && !ParPhase.isJoint₁ (ParPhase.in₁ q)) = G₁.wp e y
  simp [ParPhase.isJoint₁]

end Steps

/-! ### The invariant of the phases and the induction on the rank -/

section Main

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [WaitWF D] (G₁ : EventGameForm S₁ X₁ K D)
  (G₂ : EventGameForm S₂ X₂ K D) (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (fixed : K → D)
  (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K)

/- In this section `𝒫` is the race product `G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂`. -/
local notation "𝒫" => EventGameForm.parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂

/-- **The invariant of the phases**: each component is where its goal is reached or reachable,
in the form that the phase asks.  At `fresh` not both goals hold; a stored draw starts a good
move; a component inside its event has a positive reach probability; in a joint event the time of
component 1 has not gone back.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, the component states, the scalars and the
  laws of waiting times
* `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `G₁`, `G₂`: the two forms
* `t₁`: the time at the states of component 1
* `σ₁`, `σ₂`: the state policies of the two components
* `g₁`, `g₂`: the reach goals of the two components

The result is a predicate on the product states. -/
def parSGPosInv (σ₁ : StatePolicy S₁ X₁ K) (σ₂ : StatePolicy S₂ X₂ K) (g₁ : X₁ → Bool)
    (g₂ : X₂ → Bool) : ParState S₁ S₂ X₁ X₂ → Prop
  | (a, b, .fresh) => parSGPos G₁ σ₁ g₁ a ∧ parSGPos G₂ σ₂ g₂ b ∧ ¬ (g₁ a = true ∧ g₂ b = true)
  | (a, b, .pend₁ p) => parSGDraw G₁ σ₁ g₁ a p ∧ parSGPos G₂ σ₂ g₂ b
  | (a, b, .pend₂ p) => parSGPos G₁ σ₁ g₁ a ∧ parSGDraw G₂ σ₂ g₂ b p
  | (a, b, .in₁ q) => 0 < parSGReach G₁ σ₁ g₁ a ∧ parSGOpt G₂ σ₂ g₂ b q
  | (a, b, .in₂ q) => parSGOpt G₁ σ₁ g₁ a q ∧ 0 < parSGReach G₂ σ₂ g₂ b
  | (a, b, .joint₁ old p) =>
      0 < parSGReach G₁ σ₁ g₁ a ∧ parSGDraw G₂ σ₂ g₂ b p ∧ t₁ old ≤ t₁ a
  | (a, b, .jointMid new p) => parSGPos G₁ σ₁ g₁ new ∧ parSGDraw G₂ σ₂ g₂ b p ∧ t₁ a ≤ t₁ new
  | (a, b, .joint₂ new) => parSGPos G₁ σ₁ g₁ new ∧ 0 < parSGReach G₂ σ₂ g₂ b ∧ t₁ a ≤ t₁ new

/-- **One move of the product keeps the invariant or hits the pair goal**: under a policy of
the product that plays the components' policies, from every state of the invariant some charged
move hits the pair goal or lands in the invariant.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, the component states, the scalars and the
  laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered field
* `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in `parA`
* `[WaitWF D]`: the well-formed laws of waiting times
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `hm`: every owner of a draw of `G₂` is matched back to itself (`ParMatched`)
* `hG₁`, `hG₂`: both forms are well formed
* `hti₁`: the time `t₁` is in the states of `G₁` (`TimeInState`)
* `hev₁`: `t₁`, `τ₁` are event times of `G₁`
* `hwe₁`, `hwe₂`: every play of each form ends with a waypoint move (`WaypointBeforeEnd`)
* `σ₁`, `σ₂`: the state policies of the two components
* `σ'`: the state policy of the product
* `hσ₁`, `hσ₂`: the components' policies are policies at the draws
* `hpol₁`: at an event of component 1 the product plays `σ₁`
* `hpol₂`: at an event of component 2 with a matched owner the product plays `σ₂`
* `g₁`, `g₂`: the reach goals of the two components
* `hp₁`, `hp₂`: they are persistent
* `x`: the product state
* `hI`: `x` is in the invariant `parSGPosInv`

The result is `parSGStepTo` of the product, `σ'`, the pair goal and the invariant at `x`. -/
theorem parSG_par_step (hm : EventGameForm.ParMatched G₂ μ κ) (hG₁ : G₁.WF) (hG₂ : G₂.WF)
    (hti₁ : G₁.TimeInState fixed t₁) (hev₁ : G₁.EventTimes t₁ τ₁)
    (hwe₁ : G₁.WaypointBeforeEnd) (hwe₂ : G₂.WaypointBeforeEnd)
    {σ₁ : StatePolicy S₁ X₁ K} {σ₂ : StatePolicy S₂ X₂ K}
    {σ' : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K}
    (hσ₁ : σ₁.IsPolicyAtDraws G₁) (hσ₂ : σ₂.IsPolicyAtDraws G₂)
    (hpol₁ : ∀ e y, σ' (Sum.inl e) y = (σ₁ e y.1).map Sum.inl)
    (hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e →
      σ' (Sum.inr e) y = (σ₂ e y.2.1).map Sum.inr)
    {g₁ : X₁ → Bool} {g₂ : X₂ → Bool} (hp₁ : G₁.Persistent g₁) (hp₂ : G₂.Persistent g₂)
    (x : ParState S₁ S₂ X₁ X₂) (hI : parSGPosInv G₁ G₂ t₁ σ₁ σ₂ g₁ g₂ x) :
    parSGStepTo (𝒫) σ' (fun x => g₁ x.1 && g₂ x.2.1) (parSGPosInv G₁ G₂ t₁ σ₁ σ₂ g₁ g₂) x := by
  obtain ⟨a, b, φ⟩ := x
  have mv₁ : ∀ {m₁ : Move S₁ X₁}, parSGGood G₁ σ₁ g₁ m₁ →
      G₁.IsMove m₁ ∧ (σ₁ m₁.e m₁.y).Charges m₁.a := fun hg =>
    ⟨(G₁.moveLaw_charges hσ₁.onMenu hg.1).2.1, (G₁.moveLaw_charges hσ₁.onMenu hg.1).2.2⟩
  have mv₂ : ∀ {m₂ : Move S₂ X₂}, parSGGood G₂ σ₂ g₂ m₂ →
      G₂.IsMove m₂ ∧ (σ₂ m₂.e m₂.y).Charges m₂.a := fun hg =>
    ⟨(G₂.moveLaw_charges hσ₂.onMenu hg.1).2.1, (G₂.moveLaw_charges hσ₂.onMenu hg.1).2.2⟩
  have pol₁ : ∀ (m₁ : Move S₁ X₁) (Y : ParState S₁ S₂ X₁ X₂), Y.1 = m₁.y →
      parSGGood G₁ σ₁ g₁ m₁ → (σ' (Sum.inl m₁.e) Y).Charges (Sum.inl m₁.a) := by
    intro m₁ Y hY hg
    rw [hpol₁, hY]
    exact FinDist.charges_map_iff.2 ⟨m₁.a, (mv₁ hg).2, rfl⟩
  have pol₂ : ∀ (m₂ : Move S₂ X₂) (Y : ParState S₁ S₂ X₁ X₂), Y.2.1 = m₂.y →
      parSGGood G₂ σ₂ g₂ m₂ → (σ' (Sum.inr m₂.e) Y).Charges (Sum.inr m₂.a) := by
    intro m₂ Y hY hg
    rw [hpol₂ _ _ (hm _ _ (mv₂ hg).1.1), hY]
    exact FinDist.charges_map_iff.2 ⟨m₂.a, (mv₂ hg).2, rfl⟩
  have s₁ : ∀ (q : Option (S₂.E × X₂)) (m₁ : Move S₁ X₁),
      ((𝒫).pre (a, b, φ)).Charges (Sum.inl m₁.e, (m₁.y, b, .in₁ q)) →
      parSGGood G₁ σ₁ g₁ m₁ → parSGOpt G₂ σ₂ g₂ b q →
      parSGStepTo (𝒫) σ' (fun x => g₁ x.1 && g₂ x.2.1) (parSGPosInv G₁ G₂ t₁ σ₁ σ₂ g₁ g₂)
        (a, b, φ) := by
    intro q m₁ hpre hg hq
    have hl := parSG_land_in₁_charges G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ (b := b) (q := q)
      (mv₁ hg).1.2.2
    by_cases hw : G₁.wp m₁.e m₁.y = true
    · rw [ite_eq_left hw] at hl
      refine ⟨_, _, _, _, hpre, pol₁ m₁ _ rfl hg, hl, ?_⟩
      by_cases hgg : g₁ m₁.dst = true ∧ g₂ b = true
      · exact Or.inl (parSG_hit_par G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ g₁ g₂
          ((parSG_wp_in₁ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ _ _ _ _).trans hw) hgg.1 hgg.2)
      · right
        cases q with
        | none =>
          simp only [ParPhase.after₁, parSGPosInv]
          exact ⟨parSG_pos_dst G₁ σ₁ g₁ hg.2, hq, hgg⟩
        | some p =>
          simp only [ParPhase.after₁, parSGPosInv]
          exact ⟨parSG_pos_dst G₁ σ₁ g₁ hg.2, hq⟩
    · rw [ite_eq_right hw] at hl
      refine ⟨_, _, _, _, hpre, pol₁ m₁ _ rfl hg, hl, Or.inr ?_⟩
      simp only [parSGPosInv]
      exact ⟨parSG_pos_dst_sub G₁ σ₁ g₁ hg.2 hw, hq⟩
  have s₂ : ∀ (q : Option (S₁.E × X₁)) (m₂ : Move S₂ X₂),
      ((𝒫).pre (a, b, φ)).Charges (Sum.inr m₂.e, (a, m₂.y, .in₂ q)) →
      parSGGood G₂ σ₂ g₂ m₂ → parSGOpt G₁ σ₁ g₁ a q →
      parSGStepTo (𝒫) σ' (fun x => g₁ x.1 && g₂ x.2.1) (parSGPosInv G₁ G₂ t₁ σ₁ σ₂ g₁ g₂)
        (a, b, φ) := by
    intro q m₂ hpre hg hq
    have hl := parSG_land_in₂_charges G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ (a := a) (q := q)
      (mv₂ hg).1.2.2
    by_cases hw : G₂.wp m₂.e m₂.y = true
    · rw [ite_eq_left hw] at hl
      refine ⟨_, _, _, _, hpre, pol₂ m₂ _ rfl hg, hl, ?_⟩
      by_cases hgg : g₁ a = true ∧ g₂ m₂.dst = true
      · exact Or.inl (parSG_hit_par G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ g₁ g₂ hw hgg.1 hgg.2)
      · right
        cases q with
        | none =>
          simp only [ParPhase.after₂, parSGPosInv]
          exact ⟨hq, parSG_pos_dst G₂ σ₂ g₂ hg.2, hgg⟩
        | some p =>
          simp only [ParPhase.after₂, parSGPosInv]
          exact ⟨hq, parSG_pos_dst G₂ σ₂ g₂ hg.2⟩
    · rw [ite_eq_right hw] at hl
      refine ⟨_, _, _, _, hpre, pol₂ m₂ _ rfl hg, hl, Or.inr ?_⟩
      simp only [parSGPosInv]
      exact ⟨hq, parSG_pos_dst_sub G₂ σ₂ g₂ hg.2 hw⟩
  have sJ₁ : ∀ (old : X₁) (p : S₂.E × X₂) (m₁ : Move S₁ X₁),
      ((𝒫).pre (a, b, φ)).Charges (Sum.inl m₁.e, (m₁.y, b, .joint₁ old p)) →
      parSGGood G₁ σ₁ g₁ m₁ → parSGDraw G₂ σ₂ g₂ b p → t₁ old ≤ t₁ m₁.src →
      parSGStepTo (𝒫) σ' (fun x => g₁ x.1 && g₂ x.2.1) (parSGPosInv G₁ G₂ t₁ σ₁ σ₂ g₁ g₂)
        (a, b, φ) := by
    intro old p m₁ hpre hg hd ht
    have htm : t₁ m₁.src ≤ t₁ m₁.dst := parSG_time_le hti₁ hev₁ (mv₁ hg).1
    have hl := parSG_land_joint₁_charges G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ (b := b) (old := old)
      (p := p) (mv₁ hg).1.2.2
    by_cases hw : G₁.wp m₁.e m₁.y = true
    · rw [ite_eq_left hw] at hl
      refine ⟨_, _, _, _, hpre, pol₁ m₁ _ rfl hg, hl, Or.inr ?_⟩
      simp only [parSGPosInv]
      exact ⟨parSG_pos_dst G₁ σ₁ g₁ hg.2, hd, ht.trans htm⟩
    · rw [ite_eq_right hw] at hl
      refine ⟨_, _, _, _, hpre, pol₁ m₁ _ rfl hg, hl, Or.inr ?_⟩
      simp only [parSGPosInv]
      exact ⟨parSG_pos_dst_sub G₁ σ₁ g₁ hg.2 hw, hd, ht.trans htm⟩
  have sJ₂ : ∀ (new : X₁) (m₂ : Move S₂ X₂),
      ((𝒫).pre (a, b, φ)).Charges (Sum.inr m₂.e, (a, m₂.y, .joint₂ new)) →
      parSGGood G₂ σ₂ g₂ m₂ → parSGPos G₁ σ₁ g₁ new → t₁ a ≤ t₁ new →
      parSGStepTo (𝒫) σ' (fun x => g₁ x.1 && g₂ x.2.1) (parSGPosInv G₁ G₂ t₁ σ₁ σ₂ g₁ g₂)
        (a, b, φ) := by
    intro new m₂ hpre hg hn ht
    have hl := parSG_land_joint₂_charges G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ (a := a) (new := new)
      (mv₂ hg).1.2.2
    by_cases hw : G₂.wp m₂.e m₂.y = true
    · rw [ite_eq_left hw] at hl
      refine ⟨_, _, _, _, hpre, pol₂ m₂ _ rfl hg, hl, ?_⟩
      by_cases hgg : g₁ new = true ∧ g₂ m₂.dst = true
      · exact Or.inl (parSG_hit_par G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ g₁ g₂ hw hgg.1 hgg.2)
      · right
        simp only [parSGPosInv]
        exact ⟨hn, parSG_pos_dst G₂ σ₂ g₂ hg.2, hgg⟩
    · rw [ite_eq_right hw] at hl
      refine ⟨_, _, _, _, hpre, pol₂ m₂ _ rfl hg, hl, Or.inr ?_⟩
      simp only [parSGPosInv]
      exact ⟨hn, parSG_pos_dst_sub G₂ σ₂ g₂ hg.2 hw, ht⟩
  have R₁ : ∀ d : FinDist K (S₁.E × X₁), d = G₁.pre a → parSGPos G₁ σ₁ g₁ a →
      (∃ m₁ : Move S₁ X₁, m₁.src = a ∧ parSGGood G₁ σ₁ g₁ m₁ ∧ d.Charges (m₁.e, m₁.y)) ∨
        (d.entries = [] ∧ g₁ a = true) := by
    rintro d rfl hpos
    cases ht : G₁.isTerminal a
    · obtain ⟨m₁, hs, hg⟩ := parSG_good_of_pos G₁ hG₁ hσ₁ g₁ hp₁ hwe₁ hpos ht
      exact Or.inl ⟨m₁, hs, hg, hs ▸ (mv₁ hg).1.1⟩
    · exact Or.inr ⟨List.isEmpty_iff.1 ht, parSG_target_of_terminal G₁ hG₁ hσ₁ g₁ hpos ht⟩
  have R₂ : ∀ d : FinDist K (S₂.E × X₂), d = G₂.pre b → parSGPos G₂ σ₂ g₂ b →
      (∃ m₂ : Move S₂ X₂, m₂.src = b ∧ parSGGood G₂ σ₂ g₂ m₂ ∧ d.Charges (m₂.e, m₂.y)) ∨
        (d.entries = [] ∧ g₂ b = true) := by
    rintro d rfl hpos
    cases ht : G₂.isTerminal b
    · obtain ⟨m₂, hs, hg⟩ := parSG_good_of_pos G₂ hG₂ hσ₂ g₂ hp₂ hwe₂ hpos ht
      exact Or.inl ⟨m₂, hs, hg, hs ▸ (mv₂ hg).1.1⟩
    · exact Or.inr ⟨List.isEmpty_iff.1 ht, parSG_target_of_terminal G₂ hG₂ hσ₂ g₂ hpos ht⟩
  have sR : (φ = .fresh ∨ (∃ p, φ = .pend₁ p) ∨ ∃ p, φ = .pend₂ p) →
      ((∃ m₁ : Move S₁ X₁, m₁.src = a ∧ parSGGood G₁ σ₁ g₁ m₁ ∧
          (EventGameForm.parLaw₁ G₁ (a, b, φ)).Charges (m₁.e, m₁.y)) ∨
        ((EventGameForm.parLaw₁ G₁ (a, b, φ)).entries = [] ∧ g₁ a = true)) →
      ((∃ m₂ : Move S₂ X₂, m₂.src = b ∧ parSGGood G₂ σ₂ g₂ m₂ ∧
          (EventGameForm.parLaw₂ G₂ (a, b, φ)).Charges (m₂.e, m₂.y)) ∨
        ((EventGameForm.parLaw₂ G₂ (a, b, φ)).entries = [] ∧ g₂ b = true)) →
      ¬ (((EventGameForm.parLaw₁ G₁ (a, b, φ)).entries = [] ∧ g₁ a = true) ∧
        ((EventGameForm.parLaw₂ G₂ (a, b, φ)).entries = [] ∧ g₂ b = true)) →
      parSGStepTo (𝒫) σ' (fun x => g₁ x.1 && g₂ x.2.1) (parSGPosInv G₁ G₂ t₁ σ₁ σ₂ g₁ g₂)
        (a, b, φ) := by
    intro hφ h₁ h₂ hne
    rcases h₁ with ⟨m₁, hs₁, hg₁, hc₁⟩ | he₁ <;> rcases h₂ with ⟨m₂, hs₂, hg₂, hc₂⟩ | he₂
    · have hpre := parSG_pre_race_both G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hφ hc₁ hc₂
      split_ifs at hpre with hlt hgt
      · exact s₁ _ m₁ hpre hg₁ ⟨m₂, hs₂, rfl, hg₂⟩
      · exact s₂ _ m₂ hpre hg₂ ⟨m₁, hs₁, rfl, hg₁⟩
      · exact sJ₁ a _ m₁ hpre hg₁ ⟨m₂, hs₂, rfl, hg₂⟩ (congrArg t₁ hs₁).ge
    · have hpre := parSG_pre_race_left G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hφ hc₁ he₂.1
      exact s₁ none m₁ hpre hg₁ (Or.inl he₂.2)
    · have hpre := parSG_pre_race_right G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hφ he₁.1 hc₂
      exact s₂ none m₂ hpre hg₂ (Or.inl he₁.2)
    · exact absurd ⟨he₁, he₂⟩ hne
  cases φ with
  | fresh =>
    simp only [parSGPosInv] at hI
    obtain ⟨h₁, h₂, h₃⟩ := hI
    exact sR (Or.inl rfl) (R₁ _ rfl h₁) (R₂ _ rfl h₂) fun h => h₃ ⟨h.1.2, h.2.2⟩
  | pend₁ p =>
    simp only [parSGPosInv] at hI
    obtain ⟨⟨m₁, hs₁, rfl, hg₁⟩, h₂⟩ := hI
    have hc₁ := parSG_law₁_pend (S₂ := S₂) G₁ (b := b) (hs₁ ▸ (mv₁ hg₁).1.1)
    exact sR (Or.inr (Or.inl ⟨_, rfl⟩)) (Or.inl ⟨m₁, hs₁, hg₁, hc₁⟩) (R₂ _ rfl h₂)
      fun h => parSG_entries_ne_nil hc₁ h.1.1
  | pend₂ p =>
    simp only [parSGPosInv] at hI
    obtain ⟨h₁, ⟨m₂, hs₂, rfl, hg₂⟩⟩ := hI
    have hc₂ := parSG_law₂_pend (S₁ := S₁) G₂ (a := a) (hs₂ ▸ (mv₂ hg₂).1.1)
    exact sR (Or.inr (Or.inr ⟨_, rfl⟩)) (R₁ _ rfl h₁) (Or.inl ⟨m₂, hs₂, hg₂, hc₂⟩)
      fun h => parSG_entries_ne_nil hc₂ h.2.1
  | in₁ q =>
    simp only [parSGPosInv] at hI
    obtain ⟨hV, hq⟩ := hI
    obtain ⟨m₁, hs, hg⟩ := parSG_good_of_gacBelow_pos G₁ hG₁ hσ₁ g₁ hV
    exact s₁ q m₁ (parSG_pre_in₁ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ (hs ▸ (mv₁ hg).1.1)) hg hq
  | in₂ q =>
    simp only [parSGPosInv] at hI
    obtain ⟨hq, hV⟩ := hI
    obtain ⟨m₂, hs, hg⟩ := parSG_good_of_gacBelow_pos G₂ hG₂ hσ₂ g₂ hV
    exact s₂ q m₂ (parSG_pre_in₂ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ (hs ▸ (mv₂ hg).1.1)) hg hq
  | joint₁ old p =>
    simp only [parSGPosInv] at hI
    obtain ⟨hV, ⟨m₂, hs₂, rfl, hg₂⟩, ht⟩ := hI
    obtain ⟨m₁, hs, hg⟩ := parSG_good_of_gacBelow_pos G₁ hG₁ hσ₁ g₁ hV
    exact sJ₁ old _ m₁ (parSG_pre_joint₁ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
      (hs₂ ▸ (mv₂ hg₂).1.1) ht (hs ▸ (mv₁ hg).1.1)) hg ⟨m₂, hs₂, rfl, hg₂⟩ (hs ▸ ht)
  | jointMid new p =>
    simp only [parSGPosInv] at hI
    obtain ⟨hn, ⟨m₂, hs₂, rfl, hg₂⟩, ht⟩ := hI
    exact sJ₂ new m₂ (parSG_pre_jointMid G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
      (hs₂ ▸ (mv₂ hg₂).1.1) ht) hg₂ hn ht
  | joint₂ new =>
    simp only [parSGPosInv] at hI
    obtain ⟨hn, hV, ht⟩ := hI
    obtain ⟨m₂, hs, hg⟩ := parSG_good_of_gacBelow_pos G₂ hG₂ hσ₂ g₂ hV
    exact sJ₂ new m₂ (parSG_pre_joint₂ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ ht (hs ▸ (mv₂ hg).1.1)) hg
      hn ht

end Main

end SafeAgents

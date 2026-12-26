import SafeAgents.Models.GoalSets

/-!
# Special goal types, and the landing bound

The predicates for the special goal types of plan Section 5.5, which read the actual goal of a
human through a map from the states to the labels (decision 6): a goal held at all (some) of its
states, and a goal content at all (some) of them; the "liar" of plan Section 5.5. The landing
bound, Assumption A of the trajectory-power note, for the cells of a trajectory goal set over a
world model (`WorldModel.LandingBound`); that it bounds the capability of every sequence of cells
by its volume reads the capability of the library `Power` and is proved in
`SafeAgents/Power/Axioms/GoalLanding.lean`.

Plan task 3.5. Specification: `notes/goals.md`, Sections 3 and 5.
-/

namespace SafeAgents

variable {S : GameSig} {X K D Γ A C : Type}

/-! ## Section 5 of `notes/goals.md`: the special goal types

`x ∈ g` means that `x` is a target state of a reach goal `g`, or a state of one of the cells of a
waypoint-sequence goal `g` (with one-point cells: one of its waypoints).  The actual goal of the
human is read by a map `actual : X → Γ`, from each state to the label that its goal component
holds; a goal about goals reads it in its meaning, and needs nothing new (plan Section 5.5). -/

/-- **A state of a goal**: `x ∈ g`.  For a reach goal with the target set `t`, `x ∈ t`; for a
waypoint-sequence goal with the cells `C₁, …, Cₙ`, `x ∈ Cᵢ` for some `i`.

* `X`: the states
* `m`: the meaning of the goal
* `x`: the state

The result is that proposition. -/
def Meaning.Mem (m : Meaning X) (x : X) : Prop :=
  match m with
  | .reach t => t x = true
  | .waypoints cells => ∃ c ∈ cells, c x = true

/-- **Held on all its states**: the goal `g` is the actual goal at every state of `g`,
`g_h(x) = g` for all `x ∈ g` (plan Section 5.5).

* `X`, `Γ`, `A`: the states, the goal labels and the aims
* `𝒢`: the goal family of the human, read for its meaning map
* `actual`: the actual goal of the human at each state, `x ↦ g_h(x)`
* `g`: the goal label

The result is a proposition. -/
def GoalFamily.HeldOnAll (𝒢 : GoalFamily Γ A (Meaning X)) (actual : X → Γ) (g : Γ) : Prop :=
  ∀ x, (𝒢.meaning g).Mem x → actual x = g

/-- **Held on some of its states**: the goal `g` is the actual goal at some state of `g`,
`g_h(x) = g` for some `x ∈ g` (plan Section 5.5).

* `X`, `Γ`, `A`: the states, the goal labels and the aims
* `𝒢`: the goal family of the human, read for its meaning map
* `actual`: the actual goal of the human at each state, `x ↦ g_h(x)`
* `g`: the goal label

The result is a proposition. -/
def GoalFamily.HeldOnSome (𝒢 : GoalFamily Γ A (Meaning X)) (actual : X → Γ) (g : Γ) : Prop :=
  ∃ x, (𝒢.meaning g).Mem x ∧ actual x = g

/-- **Content on all its states**: every state of the goal `g` lies in the actual goal there,
`x ∈ g_h(x)` for all `x ∈ g` (plan Section 5.5); that is, `g` lies inside the goal "be content",
`{x : x ∈ g_h(x)}`.

* `X`, `Γ`, `A`: the states, the goal labels and the aims
* `𝒢`: the goal family of the human, read for its meaning map
* `actual`: the actual goal of the human at each state, `x ↦ g_h(x)`
* `g`: the goal label

The result is a proposition. -/
def GoalFamily.ContentOnAll (𝒢 : GoalFamily Γ A (Meaning X)) (actual : X → Γ) (g : Γ) : Prop :=
  ∀ x, (𝒢.meaning g).Mem x → (𝒢.meaning (actual x)).Mem x

/-- **Content on some of its states**: some state of the goal `g` lies in the actual goal there,
`x ∈ g_h(x)` for some `x ∈ g` (plan Section 5.5).

* `X`, `Γ`, `A`: the states, the goal labels and the aims
* `𝒢`: the goal family of the human, read for its meaning map
* `actual`: the actual goal of the human at each state, `x ↦ g_h(x)`
* `g`: the goal label

The result is a proposition. -/
def GoalFamily.ContentOnSome (𝒢 : GoalFamily Γ A (Meaning X)) (actual : X → Γ) (g : Γ) :
    Prop :=
  ∃ x, (𝒢.meaning g).Mem x ∧ (𝒢.meaning (actual x)).Mem x

/-- A goal held on all its states is content on all of them: `g_h(x) = g` gives `x ∈ g_h(x)`.

* `X`, `Γ`, `A`: the states, the goal labels and the aims
* `𝒢`: the goal family of the human
* `actual`: the actual goal of the human at each state
* `g`: the goal label
* `h`: the hypothesis that `g` is held on all its states

The result is `𝒢.ContentOnAll actual g`. -/
theorem GoalFamily.HeldOnAll.contentOnAll {𝒢 : GoalFamily Γ A (Meaning X)} {actual : X → Γ}
    {g : Γ} (h : 𝒢.HeldOnAll actual g) : 𝒢.ContentOnAll actual g := fun x hx => by
  rw [h x hx]
  exact hx

/-- A goal held on some of its states is content on some of them.

* `X`, `Γ`, `A`: the states, the goal labels and the aims
* `𝒢`: the goal family of the human
* `actual`: the actual goal of the human at each state
* `g`: the goal label
* `h`: the hypothesis that `g` is held on some of its states

The result is `𝒢.ContentOnSome actual g`. -/
theorem GoalFamily.HeldOnSome.contentOnSome {𝒢 : GoalFamily Γ A (Meaning X)} {actual : X → Γ}
    {g : Γ} (h : 𝒢.HeldOnSome actual g) : 𝒢.ContentOnSome actual g := by
  obtain ⟨x, hx, hg⟩ := h
  exact ⟨x, hx, hg ▸ hx⟩

/-- **The liar** of plan Section 5.5: if the label `ℓ` means `{x : x ∉ g_h(x)}`, then `ℓ` is the
actual goal at no state.  So no meaning map gives `ℓ` that meaning once some state holds `ℓ`; in
Lean the meaning map is data, and the liar is a property of a given map.

* `x`: the state
* `X`, `Γ`, `A`: the states, the goal labels and the aims
* `𝒢`: the goal family of the human, read for its meaning map
* `actual`: the actual goal of the human at each state
* `ℓ`: the label
* `hℓ`: the hypothesis that `x ∈ ℓ` exactly when `x ∉ g_h(x)`, at every state `x`

The result is that `g_h(x) ≠ ℓ` at every state `x`. -/
theorem GoalFamily.liar_not_held (𝒢 : GoalFamily Γ A (Meaning X)) (actual : X → Γ) (ℓ : Γ)
    (hℓ : ∀ x, (𝒢.meaning ℓ).Mem x ↔ ¬ (𝒢.meaning (actual x)).Mem x) : ∀ x, actual x ≠ ℓ :=
  fun x hx => iff_not_self (hx ▸ hℓ x)

/-! ## Section 3 of `notes/goals.md`: the landing bound

Assumption A of the trajectory-power note, as a named property of a trajectory goal set over a
world model (question B10): the cells are the target sets, Ψ is the world model's, `p₀` the goal
set's.  It is asked at the waypoint moves, for every action of the menu (question E12), as the
weight form `EventGameForm.LandingBound` of `Trial/Power/Data.lean` (task 2.1 (a)) is; with
one-point cells and the weight `Ψ({x})/p₀` the two agree. -/

/-- **The landing bound** (Assumption A of the trajectory-power note) for the cells `cell` and
the precision `p₀`: at every charged draw of a waypoint move and for every action of its menu,
the landing law gives each cell at most its weight.
In a formula: `L_e(y, a; cell c) ≤ Ψ(cell c)/p₀` for every charged draw `(e, y)` with
`wp(e, y)`, every action `a` of the menu and every cell label `c`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `C`: the cell labels
* `[DivisionRing K]`, `[LE K]`: the division by `p₀` and the order of the masses
* `W`: the world model, read for its form and its importance measure Ψ
* `cell`: the set of states of each cell label, as its indicator
* `p₀`: the precision, by which the mass of each cell is divided

The result is that proposition. -/
def WorldModel.LandingBound [DivisionRing K] [LE K] (W : WorldModel S X K D)
    (cell : C → X → Bool) (p₀ : K) : Prop :=
  ∀ x p, (W.pre x).Charges p → W.wp p.1 p.2 = true → ∀ a ∈ W.menuAt p.1 p.2, ∀ c,
    ((W.land p.1 p.2 a).filter (cell c)).mass ≤ (W.importance.filter (cell c)).mass / p₀

end SafeAgents

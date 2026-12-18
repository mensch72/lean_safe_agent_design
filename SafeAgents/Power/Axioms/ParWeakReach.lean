import SafeAgents.Power.Axioms.ParDecidedCap

/-!
# Positive reach probabilities along moves, and races

Helpers of the weak coverage of the race product (`SafeAgents/Power/Axioms/ParWeakCover.lean`).

* Positivity of a reach probability along one move, and a move along which it stays positive
  (`parSG_gacBelow_pos_of_move`, `parSG_good_of_gacBelow_pos`); a state in a persistent goal has a
  positive reach probability below it unless it is terminal (`parSG_gacBelow_pos_of_target`).
* An invariant from each of whose states some move hits the goal or stays in it has a positive
  reach probability (`parSGStepTo`, `parSG_gacBelow_pos_of_step`).
* The outcomes that a race of charged draws charges (`parSG_race_both`, `parSG_race_left`,
  `parSG_race_right`).
-/

namespace SafeAgents

/-! ### Positive reach probabilities along moves -/

section Pos

variable {S : GameSig} {X K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [WaitWF D]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **A law of mass one charges a point.**

* `K`: the scalars
* `[Field K]`: the scalars, a field (`0 ≠ 1`)
* `α`: the points
* `d`: the law
* `h`: its mass is 1

The result is a point that `d` charges. -/
theorem parSG_exists_charges {α : Type} {d : FinDist K α} (h : d.mass = 1) :
    ∃ a, d.Charges a := by
  by_contra hc
  have h0 : d.mass = 0 := by
    unfold FinDist.mass
    refine List.sum_eq_zero fun w hw => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
    by_contra h0
    exact hc ⟨p.1, p.2, hp, h0⟩
  rw [h0] at h
  exact zero_ne_one h

/-- **The reach probability below `x` of the reach goal `g`**, `G.gacBelow` with the weight 1 of
every move and the continuation value 0.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`: the scalars, a field
* `G`: the game form
* `σ`: the state policy
* `g`: the reach goal

The result is a function of the state. -/
noncomputable abbrev parSGReach (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (g : X → Bool) : X → K :=
  G.gacBelow (fun _ => 1) σ g fun _ => 0

/-- **A good move** for the reach goal `g`: a move charged by the law of one move from its source
that hits `g` or lands where the reach probability is positive.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `G`: the game form
* `σ`: the state policy
* `g`: the reach goal
* `m`: the move

The result is a proposition. -/
def parSGGood (G : EventGameForm S X K D) (σ : StatePolicy S X K) (g : X → Bool)
    (m : Move S X) : Prop :=
  (G.moveLaw σ m.src).Charges m ∧ (G.hit g m = true ∨ 0 < parSGReach G σ g m.dst)

/-- **A state from which the goal is reached or reachable**: in the goal, or with a positive
reach probability below it.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `G`: the game form
* `σ`: the state policy
* `g`: the reach goal
* `z`: the state

The result is a proposition. -/
def parSGPos (G : EventGameForm S X K D) (σ : StatePolicy S X K) (g : X → Bool) (z : X) : Prop :=
  g z = true ∨ 0 < parSGReach G σ g z

/-- **A draw that starts a good move**: some good move from `z` has the draw `p`.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `G`: the game form
* `σ`: the state policy
* `g`: the reach goal
* `z`: the source state
* `p`: the draw `(e, y)`

The result is a proposition. -/
def parSGDraw (G : EventGameForm S X K D) (σ : StatePolicy S X K) (g : X → Bool) (z : X)
    (p : S.E × X) : Prop :=
  ∃ m : Move S X, m.src = z ∧ (m.e, m.y) = p ∧ parSGGood G σ g m

/-- **The reach probability is positive below a state with a good-enough move**: a move charged
from `x` that hits `g`, or lands where the reach probability is positive.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered field
* `[WaitWF D]`: the well-formed laws of waiting times
* `G`: the game form
* `hG`: it is well formed
* `σ`: the state policy
* `hσ`: it is a policy at the draws
* `g`: the reach goal
* `x`: the state
* `m`: the move
* `hm`: the law of one move from `x` charges `m`
* `h`: `m` hits `g`, or the reach probability below its landing is positive

The result is `0 < parSGReach G σ g x`. -/
theorem parSG_gacBelow_pos_of_move (G : EventGameForm S X K D) (hG : G.WF)
    {σ : StatePolicy S X K} (hσ : σ.IsPolicyAtDraws G) (g : X → Bool) {x : X} {m : Move S X}
    (hm : (G.moveLaw σ x).Charges m) (h : G.hit g m = true ∨ 0 < parSGReach G σ g m.dst) :
    0 < parSGReach G σ g x := by
  have hw1 : G.UnitWeight fun _ => (1 : K) := fun _ _ => ⟨zero_le_one, le_rfl⟩
  show 0 < G.gacBelow (fun _ => 1) σ g (fun _ => 0) x
  rw [G.gacBelow_eq hG.rank_lt _ σ hσ.onMenu g _ x, EventGameForm.expect_moveLawAt]
  simp only [ite_self, zero_add, mul_one]
  obtain ⟨wm, hmem, hw0⟩ := hm
  have hn : 0 ≤ wm := (G.moveLaw_isSubProb hG hσ x).1 _ hmem
  have hf : 0 < (if G.hit g m then 1 else G.gacBelow (fun _ => 1) σ g (fun _ => 0) m.dst) := by
    split_ifs with hh
    · exact zero_lt_one
    · rcases h with h | h
      · exact absurd h hh
      · exact h
  have hterm := mul_pos (lt_of_le_of_ne hn (Ne.symm hw0)) hf
  refine lt_of_lt_of_le hterm (List.single_le_sum (fun z hz => ?_) _
    (List.mem_map.2 ⟨(m, wm), hmem, rfl⟩))
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hz
  refine mul_nonneg ((G.moveLaw_isSubProb hG hσ x).1 q hq) ?_
  split_ifs
  · exact zero_le_one
  · exact EventGameForm.gacBelow_nonneg hG hσ hw1 (fun _ => le_rfl) _

/-- **A positive reach probability has a good move**: below `x` it is positive only if some move
charged from `x` hits `g` or lands where it is positive.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered field
* `[WaitWF D]`: the well-formed laws of waiting times
* `G`: the game form
* `hG`: it is well formed
* `σ`: the state policy
* `hσ`: it is a policy at the draws
* `g`: the reach goal
* `x`: the state
* `h`: the reach probability below `x` is positive

The result is a good move from `x`. -/
theorem parSG_good_of_gacBelow_pos (G : EventGameForm S X K D) (hG : G.WF)
    {σ : StatePolicy S X K} (hσ : σ.IsPolicyAtDraws G) (g : X → Bool) {x : X}
    (h : 0 < parSGReach G σ g x) : ∃ m : Move S X, m.src = x ∧ parSGGood G σ g m := by
  change 0 < G.gacBelow (fun _ => 1) σ g (fun _ => 0) x at h
  rw [G.gacBelow_eq hG.rank_lt _ σ hσ.onMenu g _ x, EventGameForm.expect_moveLawAt] at h
  simp only [ite_self, zero_add, mul_one] at h
  obtain ⟨p, hp, hpp⟩ : ∃ p ∈ (G.moveLaw σ x).entries,
      0 < p.2 * (if G.hit g p.1 then 1 else G.gacBelow (fun _ => 1) σ g (fun _ => 0) p.1.dst) :=
    List.exists_lt_of_sum_lt (fun _ => (0 : K)) _ (by simpa using h)
  have hn : 0 ≤ p.2 := (G.moveLaw_isSubProb hG hσ x).1 p hp
  have h0 : p.2 ≠ 0 := fun e => by simp [e] at hpp
  have hc : (G.moveLaw σ x).Charges p.1 := ⟨p.2, hp, h0⟩
  have hsrc : p.1.src = x := (G.moveLaw_charges hσ.onMenu hc).1
  refine ⟨p.1, hsrc, hsrc ▸ hc, ?_⟩
  by_cases hh : G.hit g p.1 = true
  · exact Or.inl hh
  · simp only [hh, Bool.false_eq_true, ↓reduceIte] at hpp
    exact Or.inr (pos_of_mul_pos_right hpp hn)

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
/-- **A state with a charged draw is not terminal.**

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`: the scalars
* `G`: the game form
* `x`: the state
* `p`: the draw
* `hp`: `G.pre x` charges `p`

The result is `G.isTerminal x = false`. -/
theorem parSG_not_terminal (G : EventGameForm S X K D) {x : X} {p : S.E × X}
    (hp : (G.pre x).Charges p) : G.isTerminal x = false := by
  obtain ⟨w, hw, -⟩ := hp
  unfold EventGameForm.isTerminal
  cases h : (G.pre x).entries with
  | nil => rw [h] at hw; cases hw
  | cons _ _ => rfl

/-- **A charged draw starts a charged move**: its menu is not empty, the state policy is a
probability there and the landing is a probability.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered field
* `[WaitWF D]`: the well-formed laws of waiting times
* `G`: the game form
* `hG`: it is well formed
* `σ`: the state policy
* `hσ`: it is a policy at the draws
* `x`: the state
* `p`: the draw
* `hp`: `G.pre x` charges `p`

The result is an action `a` and a landing `x'` with the move `⟨x, p.1, p.2, a, x'⟩` charged by
the law of one move from `x`. -/
theorem parSG_move_of_draw (G : EventGameForm S X K D) (hG : G.WF) {σ : StatePolicy S X K}
    (hσ : σ.IsPolicyAtDraws G) {x : X} {p : S.E × X} (hp : (G.pre x).Charges p) :
    ∃ a x', (G.moveLaw σ x).Charges ⟨x, p.1, p.2, a, x'⟩ := by
  obtain ⟨hne, -⟩ := hG.menu_ok x p hp
  obtain ⟨a, ha⟩ := parSG_exists_charges (hσ.prob x p hp hne).2
  have hma : a ∈ G.menuAt p.1 p.2 := hσ.onMenu _ _ a ha
  obtain ⟨x', hx'⟩ := parSG_exists_charges (hG.land_prob x p hp a hma).2
  exact ⟨a, x', G.moveLaw_charges_of (m := ⟨x, p.1, p.2, a, x'⟩) ⟨hp, hma, hx'⟩ ha⟩

/-- **A state in a persistent goal has a positive reach probability below it** unless it is
terminal, when every play ends with a waypoint move: every move keeps the goal, and the first
waypoint move hits it.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered field
* `[WaitWF D]`: the well-formed laws of waiting times
* `G`: the game form
* `hG`: it is well formed
* `σ`: the state policy
* `hσ`: it is a policy at the draws
* `g`: the reach goal
* `hp`: `g` is persistent
* `hwe`: every play ends with a waypoint move
* `x`: the state, bound in the result

The result is that every state `x` in `g` that is not terminal has `0 < parSGReach G σ g x`. -/
theorem parSG_gacBelow_pos_of_target (G : EventGameForm S X K D) (hG : G.WF)
    {σ : StatePolicy S X K} (hσ : σ.IsPolicyAtDraws G) (g : X → Bool) (hp : G.Persistent g)
    (hwe : G.WaypointBeforeEnd) :
    ∀ x, g x = true → G.isTerminal x = false → 0 < parSGReach G σ g x := by
  intro x
  induction hx : G.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro hg ht
    have hmass : (G.pre x).mass = 1 := (hG.pre_mass x).resolve_left (by simp [ht])
    obtain ⟨p, hpc⟩ := parSG_exists_charges hmass
    obtain ⟨a, x', hm⟩ := parSG_move_of_draw G hG hσ hpc
    have hmv := (G.moveLaw_charges hσ.onMenu hm).2.1
    have hg' : g x' = true := hp _ hmv hg
    refine parSG_gacBelow_pos_of_move G hG hσ g hm ?_
    by_cases hw : G.wp p.1 p.2 = true
    · left
      show (G.wp p.1 p.2 && g x') = true
      simp [hw, hg']
    · right
      have hnt : G.isTerminal x' = false := by
        cases h : G.isTerminal x'
        · rfl
        · exact absurd (hwe _ hmv h) hw
      exact ih _ (hx ▸ hG.rank_lt _ hmv) x' rfl hg' hnt

/-- **A state from which the goal is reached or reachable, and that is not terminal, has a good
move.**

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered field
* `[WaitWF D]`: the well-formed laws of waiting times
* `G`: the game form
* `hG`: it is well formed
* `σ`: the state policy
* `hσ`: it is a policy at the draws
* `g`: the reach goal
* `hp`: `g` is persistent
* `hwe`: every play ends with a waypoint move
* `x`: the state
* `h`: `x` is in `g` or has a positive reach probability below it
* `ht`: `x` is not terminal

The result is a good move from `x`. -/
theorem parSG_good_of_pos (G : EventGameForm S X K D) (hG : G.WF) {σ : StatePolicy S X K}
    (hσ : σ.IsPolicyAtDraws G) (g : X → Bool) (hp : G.Persistent g) (hwe : G.WaypointBeforeEnd)
    {x : X} (h : parSGPos G σ g x) (ht : G.isTerminal x = false) :
    ∃ m : Move S X, m.src = x ∧ parSGGood G σ g m :=
  parSG_good_of_gacBelow_pos G hG hσ g
    (h.elim (fun hg => parSG_gacBelow_pos_of_target G hG hσ g hp hwe x hg ht) id)

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **A good move keeps the goal reached or reachable at its landing.**

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `G`: the game form
* `σ`: the state policy
* `g`: the reach goal
* `m`: the move
* `h`: `m` hits `g`, or the reach probability below its landing is positive

The result is `parSGPos G σ g m.dst`. -/
theorem parSG_pos_dst (G : EventGameForm S X K D) (σ : StatePolicy S X K) (g : X → Bool)
    {m : Move S X} (h : G.hit g m = true ∨ 0 < parSGReach G σ g m.dst) : parSGPos G σ g m.dst := by
  rcases h with h | h
  · left
    simp only [EventGameForm.hit, Bool.and_eq_true] at h
    exact h.2
  · exact Or.inr h

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **After a good move inside an event the reach probability is positive**: a move that is not
a waypoint does not hit.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `G`: the game form
* `σ`: the state policy
* `g`: the reach goal
* `m`: the move
* `h`: `m` hits `g`, or the reach probability below its landing is positive
* `hw`: `m` is not a waypoint move

The result is `0 < parSGReach G σ g m.dst`. -/
theorem parSG_pos_dst_sub (G : EventGameForm S X K D) (σ : StatePolicy S X K) (g : X → Bool)
    {m : Move S X} (h : G.hit g m = true ∨ 0 < parSGReach G σ g m.dst)
    (hw : ¬ G.wp m.e m.y = true) : 0 < parSGReach G σ g m.dst := by
  rcases h with h | h
  · simp only [EventGameForm.hit, Bool.and_eq_true] at h
    exact absurd h.1 hw
  · exact h

/-- **A state from which the goal is reached or reachable that is terminal is in the goal.**

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered field
* `[WaitWF D]`: the well-formed laws of waiting times
* `G`: the game form
* `hG`: it is well formed
* `σ`: the state policy
* `hσ`: it is a policy at the draws
* `g`: the reach goal
* `x`: the state
* `h`: `x` is in `g` or has a positive reach probability below it
* `ht`: `x` is terminal

The result is `g x = true`. -/
theorem parSG_target_of_terminal (G : EventGameForm S X K D) (hG : G.WF)
    {σ : StatePolicy S X K} (hσ : σ.IsPolicyAtDraws G) (g : X → Bool) {x : X}
    (h : parSGPos G σ g x) (ht : G.isTerminal x = true) : g x = true := by
  rcases h with h | h
  · exact h
  · obtain ⟨m, hs, hc, -⟩ := parSG_good_of_gacBelow_pos G hG hσ g h
    have hpre := (G.moveLaw_charges hσ.onMenu hc).2.1.1
    rw [← hs, parSG_not_terminal G hpre] at ht
    cases ht

/-- **The optional stored draw of a component**: with no draw stored, the goal is reached or
reachable; with a draw stored, it starts a good move.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `G`: the game form
* `σ`: the state policy
* `g`: the reach goal
* `z`: the state

The result is a function of the optional stored draw, giving a proposition. -/
def parSGOpt (G : EventGameForm S X K D) (σ : StatePolicy S X K) (g : X → Bool) (z : X) :
    Option (S.E × X) → Prop
  | none => parSGPos G σ g z
  | some p => parSGDraw G σ g z p

/-- **A move to a hit or to an invariant**: from `x` some move of the form, charged by the law of
one move under `σ`, hits `g` or lands in `I`.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`: the scalars, a field
* `G`: the game form
* `σ`: the state policy
* `g`: the reach goal
* `I`: the invariant
* `x`: the state

The result is a proposition. -/
def parSGStepTo (G : EventGameForm S X K D) (σ : StatePolicy S X K) (g : X → Bool)
    (I : X → Prop) (x : X) : Prop :=
  ∃ E Y A Z, (G.pre x).Charges (E, Y) ∧ (σ E Y).Charges A ∧ (G.land E Y A).Charges Z ∧
    (G.hit g ⟨x, E, Y, A, Z⟩ = true ∨ I Z)

/-- **An invariant with a move to a hit or back into it has a positive reach probability**, by
induction on the rank.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered field
* `[WaitWF D]`: the well-formed laws of waiting times
* `G`: the game form
* `hG`: it is well formed
* `σ`: the state policy
* `hσ`: it is a policy at the draws
* `g`: the reach goal
* `I`: the invariant
* `hstep`: from every state of `I` a move hits `g` or lands in `I` (`parSGStepTo`)
* `x`: the state, bound in the result

The result is that every state `x` of `I` has `0 < parSGReach G σ g x`. -/
theorem parSG_gacBelow_pos_of_step (G : EventGameForm S X K D) (hG : G.WF)
    {σ : StatePolicy S X K} (hσ : σ.IsPolicyAtDraws G) (g : X → Bool) (I : X → Prop)
    (hstep : ∀ x, I x → parSGStepTo G σ g I x) : ∀ x, I x → 0 < parSGReach G σ g x := by
  intro x
  induction hx : G.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro hI
    obtain ⟨E, Y, A, Z, hp, ha, hl, h⟩ := hstep x hI
    have hmv : G.IsMove ⟨x, E, Y, A, Z⟩ := ⟨hp, hσ.onMenu E Y A ha, hl⟩
    refine parSG_gacBelow_pos_of_move G hG hσ g (G.moveLaw_charges_of hmv ha) ?_
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (ih _ (hx ▸ hG.rank_lt _ hmv) Z rfl h)

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **A positive reach probability with the state counted**: `0 < G.gac` with the weight 1 and
the continuation value 0 means that the goal is reached or reachable.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`, `[LinearOrder K]`: the scalars
* `G`: the game form
* `σ`: the state policy
* `g`: the reach goal
* `x`: the state
* `h`: `0 < G.gac (fun _ => 1) σ g (fun _ => 0) x`

The result is `parSGPos G σ g x`. -/
theorem parSG_pos_of_gac_pos (G : EventGameForm S X K D) (σ : StatePolicy S X K) (g : X → Bool)
    {x : X} (h : 0 < G.gac (fun _ => 1) σ g (fun _ => 0) x) : parSGPos G σ g x := by
  unfold EventGameForm.gac at h
  by_cases hg : g x = true
  · exact Or.inl hg
  · rw [ite_eq_right hg] at h
    exact Or.inr h

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
/-- **A charged law is not empty.**

* `K`: the scalars
* `[Zero K]`: the weight 0
* `α`: the points
* `d`: the law
* `a`: the point
* `h`: `d` charges `a`

The result is `d.entries ≠ []`. -/
theorem parSG_entries_ne_nil [Zero K] {α : Type} {d : FinDist K α} {a : α} (h : d.Charges a) :
    d.entries ≠ [] := by
  obtain ⟨w, hw, -⟩ := h
  intro he
  rw [he] at hw
  cases hw

end Pos

/-! ### Races -/

section Race

variable {K α β γ : Type} [Field K] [LinearOrder K]

/-- **A race of two charged draws** charges the outcome that compares their event times.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: the weights and the order of the event times
* `α`, `β`, `γ`: the draws of each law and the outcomes
* `d₁`, `d₂`, `τ₁`, `τ₂`, `win₁`, `win₂`, `tie`: the data of `FinDist.race`
* `a`, `b`: the two draws
* `ha`: `d₁` charges `a`
* `hb`: `d₂` charges `b`

The result is that the race charges `win₁ a (some b)` if `τ₁ a < τ₂ b`, `win₂ b (some a)` if
`τ₂ b < τ₁ a`, and `tie a b` otherwise. -/
theorem parSG_race_both {d₁ : FinDist K α} {d₂ : FinDist K β} {τ₁ : α → K} {τ₂ : β → K}
    {win₁ : α → Option β → γ} {win₂ : β → Option α → γ} {tie : α → β → γ} {a : α} {b : β}
    (ha : d₁.Charges a) (hb : d₂.Charges b) :
    (FinDist.race d₁ d₂ τ₁ τ₂ win₁ win₂ tie).Charges
      (if τ₁ a < τ₂ b then win₁ a (some b) else if τ₂ b < τ₁ a then win₂ b (some a)
        else tie a b) := by
  unfold FinDist.race
  have h₁ : d₁.entries.isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]
    exact parSG_entries_ne_nil ha
  have h₂ : d₂.entries.isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]
    exact parSG_entries_ne_nil hb
  rw [h₁, h₂]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact FinDist.charges_map_iff.2 ⟨(a, b), FinDist.charges_bind ha
    (FinDist.charges_map_iff.2 ⟨b, hb, rfl⟩), rfl⟩

/-- **A race against an empty law** charges the win of a charged draw with no loser.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: the weights and the order of the event times
* `α`, `β`, `γ`: the draws of each law and the outcomes
* `d₁`, `d₂`, `τ₁`, `τ₂`, `win₁`, `win₂`, `tie`: the data of `FinDist.race`
* `a`: the draw
* `ha`: `d₁` charges `a`
* `hb`: `d₂` is empty

The result is that the race charges `win₁ a none`. -/
theorem parSG_race_left {d₁ : FinDist K α} {d₂ : FinDist K β} {τ₁ : α → K} {τ₂ : β → K}
    {win₁ : α → Option β → γ} {win₂ : β → Option α → γ} {tie : α → β → γ} {a : α}
    (ha : d₁.Charges a) (hb : d₂.entries = []) :
    (FinDist.race d₁ d₂ τ₁ τ₂ win₁ win₂ tie).Charges (win₁ a none) := by
  unfold FinDist.race
  have h₁ : d₁.entries.isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]
    exact parSG_entries_ne_nil ha
  rw [h₁, hb]
  simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
  exact FinDist.charges_map_iff.2 ⟨a, ha, rfl⟩

/-- **A race of an empty law** charges the win of a charged draw of the other law with no loser.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: the weights and the order of the event times
* `α`, `β`, `γ`: the draws of each law and the outcomes
* `d₁`, `d₂`, `τ₁`, `τ₂`, `win₁`, `win₂`, `tie`: the data of `FinDist.race`
* `b`: the draw
* `ha`: `d₁` is empty
* `hb`: `d₂` charges `b`

The result is that the race charges `win₂ b none`. -/
theorem parSG_race_right {d₁ : FinDist K α} {d₂ : FinDist K β} {τ₁ : α → K} {τ₂ : β → K}
    {win₁ : α → Option β → γ} {win₂ : β → Option α → γ} {tie : α → β → γ} {b : β}
    (ha : d₁.entries = []) (hb : d₂.Charges b) :
    (FinDist.race d₁ d₂ τ₁ τ₂ win₁ win₂ tie).Charges (win₂ b none) := by
  unfold FinDist.race
  rw [ha]
  simp only [List.isEmpty_nil, ↓reduceIte]
  exact FinDist.charges_map_iff.2 ⟨b, hb, rfl⟩

end Race

end SafeAgents

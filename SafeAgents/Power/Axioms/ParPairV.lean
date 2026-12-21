import SafeAgents.Power.Axioms.ParPairMoves

/-!
# The race product of two members: a function below the capability of the pair goal

Helpers of the product inequality of capabilities of the race product
(`SafeAgents/Power/Axioms/ParPairCap.lean`).  At each phase the function `parSGPrV` is the product
of a value of each component relative to the time of the product state (`parTime`): the value of
a component that is in its goal and waits for the other is 1, the value of a stored draw is its
value relative to that time, the value of a component inside an event is its value relative to
that time, and the value of component 1 that has ended its part of a joint event is the factor
from that time to its landing time times its capability.  No value is divided: the factor from
the time of the product to an event time is a multiplier.

* The values of a component with a stored draw (`parSGPrOpt`, `parSGOptVal`) and their bounds,
  monotonicity and change of the time of reference.
* The hypotheses on the components (`parSGPrHyps`).
* The function `parSGPrV`, the invariant of the phases `parSGPrInv` and the integrand of the
  one-step operator of the product `parSGPrT`.
* For one draw of a component, its value times the other's is at most the expectation of the
  integrand over the moves that start with the draw (`parSG_pr_draw_in₁`, `parSG_pr_draw_in₂`,
  `parSG_pr_draw_joint₁`, `parSG_pr_draw_joint₂`).
-/

namespace SafeAgents

/-! ### The values of a component with a stored draw -/

section Opt

variable {S : GameSig} {X K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [WaitWF D] (G : EventGameForm S X K D)

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
/-- **The law of the draws of a component whose draw may be stored**: the stored draw if any, else
the draws at its state.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`: the scalars, a field
* `G`: the game form
* `z`: the state of the component

The result is a law of draws. -/
def parSGPrOpt (z : X) : Option (S.E × X) → FinDist K (S.E × X)
  | some p => FinDist.pure p
  | none => G.pre z

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
/-- **The value of a component with a stored draw relative to a time**: 1 if the flag `c` is set,
else the expectation over its draws (`parSGPrOpt`) of their values relative to `s`.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`: the scalars, a field
* `G`: the game form
* `w`: the weight of the moves
* `σ`: the state policy
* `g`: the goal
* `χ`: the factor of a duration
* `τ`: the event times
* `c`: the flag of the value 1
* `z`: the state of the component
* `q`: the stored draw, if any
* `s`: the time of reference

The result is a scalar. -/
noncomputable def parSGOptVal (w : Move S X → K) (σ : StatePolicy S X K) (g : X → Bool)
    (χ : K → K) (τ : X → K) (c : Bool) (z : X) (q : Option (S.E × X)) (s : K) : K :=
  if c then 1 else (parSGPrOpt G z q).expect fun p => parSGDrawRel G w σ g χ τ z p s

variable {w : Move S X → K} {σ : StatePolicy S X K} {g : X → Bool} {χ : K → K} {τ : X → K}

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
/-- **A draw charged by the law with a stored draw** is charged at the state, when the stored draw
is.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`: the scalars, a field
* `G`: the game form
* `z`: the state of the component
* `q`: the stored draw, if any
* `p`: the draw
* `hq`: the stored draw, if any, is charged at `z`
* `h`: `parSGPrOpt G z q` charges `p`

The result is that `G.pre z` charges `p`. -/
theorem parSG_opt_charges {z : X} {q : Option (S.E × X)} {p : S.E × X}
    (hq : ∀ p₀, q = some p₀ → (G.pre z).Charges p₀) (h : (parSGPrOpt G z q).Charges p) :
    (G.pre z).Charges p := by
  cases q with
  | none => exact h
  | some p₀ =>
    rw [FinDist.Charges.of_pure h]
    exact hq p₀ rfl

/-- **The law with a stored draw has weights that are not negative.**

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered
  field
* `[WaitWF D]`: the well-formed laws of waiting times
* `G`: the game form
* `hG`: it is well formed
* `z`: the state of the component
* `q`: the stored draw, if any

The result is `(parSGPrOpt G z q).NonNeg`. -/
theorem parSG_opt_nonneg (hG : G.WF) (z : X) (q : Option (S.E × X)) :
    (parSGPrOpt G z q).NonNeg := by
  cases q with
  | none => exact hG.pre_nonneg z
  | some p₀ => exact (FinDist.isProb_pure p₀).1

omit [IsStrictOrderedRing K] in
/-- **A law with a stored draw that has entries is a probability.**

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`, `[LinearOrder K]`: the scalars, a linearly ordered field
* `[WaitWF D]`: the well-formed laws of waiting times
* `G`: the game form
* `hG`: it is well formed
* `z`: the state of the component
* `q`: the stored draw, if any
* `h`: the law has entries

The result is `(parSGPrOpt G z q).mass = 1`. -/
theorem parSG_opt_mass (hG : G.WF) {z : X} {q : Option (S.E × X)}
    (h : (parSGPrOpt G z q).entries.isEmpty = false) : (parSGPrOpt G z q).mass = 1 := by
  cases q with
  | none =>
    change (G.pre z).entries.isEmpty = false at h
    exact (hG.pre_mass z).resolve_left (by simp [EventGameForm.isTerminal, h])
  | some p₀ => exact FinDist.mass_pure p₀

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
/-- **A law with a stored draw that has no entries** stores no draw, at a terminal state.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`: the scalars, a field
* `G`: the game form
* `z`: the state of the component
* `q`: the stored draw, if any
* `h`: the law has no entries

The result is `q = none` and `G.isTerminal z = true`. -/
theorem parSG_opt_empty {z : X} {q : Option (S.E × X)}
    (h : (parSGPrOpt G z q).entries.isEmpty = true) : q = none ∧ G.isTerminal z = true := by
  cases q with
  | none => exact ⟨rfl, h⟩
  | some p₀ => simp [parSGPrOpt, FinDist.pure] at h

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
/-- **The value with a stored draw `p`**: 1 if the flag is set, else the value of `p`.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`: the scalars, a field
* `G`: the game form
* `w`, `σ`, `g`, `χ`, `τ`: as in `parSGOptVal`
* `c`: the flag of the value 1
* `z`: the state of the component
* `p`: the stored draw
* `s`: the time of reference

The result is `parSGOptVal G w σ g χ τ c z (some p) s = if c then 1 else parSGDrawRel … z p s`. -/
theorem parSG_optVal_some (c : Bool) (z : X) (p : S.E × X) (s : K) :
    parSGOptVal G w σ g χ τ c z (some p) s
      = if c then 1 else parSGDrawRel G w σ g χ τ z p s := by
  simp only [parSGOptVal, parSGPrOpt, FinDist.expect_pure]

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
/-- **The value with no stored draw and the flag of the goal** is the value relative to the time
(`parSGRel`), or 1 in the goal.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`: the scalars, a field
* `G`: the game form
* `w`, `σ`, `g`, `χ`, `τ`: as in `parSGOptVal`
* `c`: the flag of the value 1
* `z`: the state of the component
* `s`: the time of reference

The result is `parSGOptVal G w σ g χ τ c z none s = if c then 1 else parSGRel … z s`. -/
theorem parSG_optVal_none (c : Bool) (z : X) (s : K) :
    parSGOptVal G w σ g χ τ c z none s = if c then 1 else parSGRel G w σ g χ τ z s :=
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
/-- **The value with a stored draw as an expectation** over a law of mass 1.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`: the scalars, a field
* `G`: the game form
* `w`, `σ`, `g`, `χ`, `τ`: as in `parSGOptVal`
* `c`: the flag of the value 1
* `z`: the state of the component
* `q`: the stored draw, if any
* `s`: the time of reference
* `hm`: the law with the stored draw has mass 1

The result is `parSGOptVal … c z q s = E_{p ∼ parSGPrOpt G z q}[if c then 1 else parSGDrawRel …
z p s]`. -/
theorem parSG_optVal_eq_expect (c : Bool) (z : X) (q : Option (S.E × X)) (s : K)
    (hm : (parSGPrOpt G z q).mass = 1) :
    parSGOptVal G w σ g χ τ c z q s
      = (parSGPrOpt G z q).expect fun p => if c then 1 else parSGDrawRel G w σ g χ τ z p s := by
  cases c
  · rfl
  · simp only [parSGOptVal, ↓reduceIte]
    exact (parSG_expect_const_one hm 1).symm

/-- **The value with a stored draw is in `[0, 1]`**, when every draw of the law is charged at the
state with an event time not before the time of reference.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered
  field
* `[WaitWF D]`: the well-formed laws of waiting times
* `G`: the game form
* `hG`: it is well formed
* `w`, `σ`, `g`, `χ`, `τ`: as in `parSGOptVal`
* `hσ`: `σ` is a policy at the draws
* `hw`: the weights are in `[0, 1]`
* `hχ`: the factor of a duration that is not negative is in `[0, 1]`
* `c`: the flag of the value 1
* `z`: the state of the component
* `q`: the stored draw, if any
* `s`: the time of reference
* `hq`: every draw of the law is charged at `z`, with an event time not before `s`

The result is `0 ≤ parSGOptVal … c z q s ≤ 1`. -/
theorem parSG_optVal_mem (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (hw : G.UnitWeight w)
    (hχ : ∀ d, 0 ≤ d → 0 ≤ χ d ∧ χ d ≤ 1) (c : Bool) (z : X) (q : Option (S.E × X)) (s : K)
    (hq : ∀ p, (parSGPrOpt G z q).Charges p → (G.pre z).Charges p ∧ s ≤ τ p.2) :
    0 ≤ parSGOptVal G w σ g χ τ c z q s ∧ parSGOptVal G w σ g χ τ c z q s ≤ 1 := by
  unfold parSGOptVal
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · have hm : (parSGPrOpt G z q).IsSubProb := by
      cases q with
      | none => exact G.pre_isSubProb hG z
      | some p₀ => exact (FinDist.isProb_pure p₀).isSubProb
    exact ⟨parSG_expect_nonneg hm.1 fun p h =>
        (parSG_drawRel_mem G hG hσ hw hχ (hq p h).1 (hq p h).2).1,
      parSG_expect_le_one hm fun p h =>
        (parSG_drawRel_mem G hG hσ hw hχ (hq p h).1 (hq p h).2).2⟩

omit [WaitWF D] in
/-- **A later time of reference for the value with a stored draw**: without the flag, the value
relative to `s` is the factor from `s` to `s'` times the value relative to `s'`.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered
  field
* `G`: the game form
* `w`, `σ`, `g`, `χ`, `τ`: as in `parSGOptVal`
* `hσ`: `σ` charges menu actions only
* `hχmul`: `χ (a + b) = χ a * χ b` for `a, b ≥ 0`
* `z`: the state of the component
* `q`: the stored draw, if any
* `s`, `s'`: the times of reference, `s ≤ s'`
* `hs`: `s ≤ s'`
* `hq`: every draw of the law is charged at `z`, with an event time not before `s'`

The result is `parSGOptVal … false z q s = χ (s' - s) * parSGOptVal … false z q s'`. -/
theorem parSG_optVal_shift (hσ : σ.OnMenu G)
    (hχmul : ∀ a b, 0 ≤ a → 0 ≤ b → χ (a + b) = χ a * χ b) (z : X) (q : Option (S.E × X))
    {s s' : K} (hs : s ≤ s')
    (hq : ∀ p, (parSGPrOpt G z q).Charges p → (G.pre z).Charges p ∧ s' ≤ τ p.2) :
    parSGOptVal G w σ g χ τ false z q s = χ (s' - s) * parSGOptVal G w σ g χ τ false z q s' := by
  simp only [parSGOptVal, Bool.false_eq_true, ↓reduceIte]
  rw [← parSG_expect_mul_left]
  refine FinDist.expect_congr _ _ _ fun p hp h0 => ?_
  exact parSG_drawRel_shift G hσ hχmul (hq p.1 ⟨p.2, hp, h0⟩).1 hs (hq p.1 ⟨p.2, hp, h0⟩).2

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **A later time of reference for a stored value, with localized multiplicativity**: as
`parSG_optVal_shift`, but multiplicativity is required only for each charged draw's two displayed
durations.

* `S`: the signature
* `X`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the scalars, a linearly ordered field
* `G`, `w`, `σ`, `g`, `χ`, `τ`: the component data
* `hσ`: the policy charges menu actions only
* `z`, `q`: the state and stored draw, if any
* `s`, `s'`: the two times of reference
* `hχmul`: the shift equation of multiplicativity at each charged draw
* `hs`: `s ≤ s'`
* `hq`: every charged draw is charged at `z`, with event time at least `s'`

The result is the same shift equation as `parSG_optVal_shift`. -/
theorem parSG_optVal_shift_at (hσ : σ.OnMenu G) (z : X) (q : Option (S.E × X)) {s s' : K}
    (hχmul : ∀ p, (parSGPrOpt G z q).Charges p →
      χ (τ p.2 - s' + (s' - s)) = χ (τ p.2 - s') * χ (s' - s))
    (hs : s ≤ s') (hq : ∀ p, (parSGPrOpt G z q).Charges p → (G.pre z).Charges p ∧ s' ≤ τ p.2) :
    parSGOptVal G w σ g χ τ false z q s = χ (s' - s) * parSGOptVal G w σ g χ τ false z q s' := by
  simp only [parSGOptVal, Bool.false_eq_true, ↓reduceIte]
  rw [← parSG_expect_mul_left]
  refine FinDist.expect_congr _ _ _ fun p hp h0 => ?_
  exact parSG_drawRel_shift_at G hσ (hχmul p.1 ⟨p.2, hp, h0⟩) (hq p.1 ⟨p.2, hp, h0⟩).1 hs
    (hq p.1 ⟨p.2, hp, h0⟩).2

/-- **The value with a stored draw does not fall with a later time of reference.**

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered
  field
* `[WaitWF D]`: the well-formed laws of waiting times
* `G`: the game form
* `hG`: it is well formed
* `w`, `σ`, `g`, `χ`, `τ`: as in `parSGOptVal`
* `hσ`: `σ` is a policy at the draws
* `hw`: the weights are in `[0, 1]`
* `hχ`: the factor of a duration that is not negative is in `[0, 1]`
* `hχmul`: `χ (a + b) = χ a * χ b` for `a, b ≥ 0`
* `c`: the flag of the value 1
* `z`: the state of the component
* `q`: the stored draw, if any
* `s`, `s'`: the times of reference
* `hs`: `s ≤ s'`
* `hq`: every draw of the law is charged at `z`, with an event time not before `s'`

The result is `parSGOptVal … c z q s ≤ parSGOptVal … c z q s'`. -/
theorem parSG_optVal_mono (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (hw : G.UnitWeight w)
    (hχ : ∀ d, 0 ≤ d → 0 ≤ χ d ∧ χ d ≤ 1)
    (hχmul : ∀ a b, 0 ≤ a → 0 ≤ b → χ (a + b) = χ a * χ b) (c : Bool) (z : X)
    (q : Option (S.E × X)) {s s' : K} (hs : s ≤ s')
    (hq : ∀ p, (parSGPrOpt G z q).Charges p → (G.pre z).Charges p ∧ s' ≤ τ p.2) :
    parSGOptVal G w σ g χ τ c z q s ≤ parSGOptVal G w σ g χ τ c z q s' := by
  cases c
  · rw [parSG_optVal_shift G hσ.onMenu hχmul z q hs hq]
    have h1 := parSG_optVal_mem G hG hσ hw hχ (g := g) false z q s' hq
    have h2 := hχ (s' - s) (by linarith)
    nlinarith
  · simp [parSGOptVal]

/-- **A stored value does not fall with a later time of reference, with localized
multiplicativity**: as `parSG_optVal_mono`, with multiplicativity required only for each charged
draw's two displayed durations.

* `S`: the signature
* `X`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered field
* `[WaitWF D]`: the well-formed laws of waiting times
* `G`, `w`, `σ`, `g`, `χ`, `τ`: the component data
* `hG`: the form is well formed
* `hσ`: the policy is a policy at the draws
* `hw`: the move weights are in `[0, 1]`
* `hχ`: the factor of a nonnegative duration is in `[0, 1]`
* `z`, `q`, `c`: the state, stored draw and goal flag
* `s`, `s'`: the two times of reference
* `hχmul`: the shift equation of multiplicativity at each charged draw
* `hs`: `s ≤ s'`
* `hq`: every charged draw is charged at `z`, with event time at least `s'`

The result is `parSGOptVal … c z q s ≤ parSGOptVal … c z q s'`. -/
theorem parSG_optVal_mono_at (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (hw : G.UnitWeight w)
    (hχ : ∀ d, 0 ≤ d → 0 ≤ χ d ∧ χ d ≤ 1) (c : Bool) (z : X) (q : Option (S.E × X)) {s s' : K}
    (hχmul : ∀ p, (parSGPrOpt G z q).Charges p →
      χ (τ p.2 - s' + (s' - s)) = χ (τ p.2 - s') * χ (s' - s))
    (hs : s ≤ s') (hq : ∀ p, (parSGPrOpt G z q).Charges p → (G.pre z).Charges p ∧ s' ≤ τ p.2) :
    parSGOptVal G w σ g χ τ c z q s ≤ parSGOptVal G w σ g χ τ c z q s' := by
  cases c
  · rw [parSG_optVal_shift_at G hσ.onMenu z q hχmul hs hq]
    have h1 := parSG_optVal_mem G hG hσ hw hχ (g := g) false z q s' hq
    have h2 := hχ (s' - s) (by linarith)
    nlinarith
  · simp [parSGOptVal]

end Opt

/-! ### The stored draws of the phases -/

section Phases

variable {S₁ S₂ : GameSig} {X₁ X₂ : Type}

/-- **Component 1's stored draw at a phase**: `p` at `pend₁ p`, else none.

* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the component states

The result is component 1's stored draw, if any. -/
def parSGPrSt₁ : ParPhase S₁.E X₁ S₂.E X₂ → Option (S₁.E × X₁)
  | .pend₁ p => some p
  | _ => none

/-- **Component 2's stored draw at a phase**: `q` at `pend₂ q`, else none.

* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the component states

The result is component 2's stored draw, if any. -/
def parSGPrSt₂ : ParPhase S₁.E X₁ S₂.E X₂ → Option (S₂.E × X₂)
  | .pend₂ q => some q
  | _ => none

end Phases

/-! ### The function, the invariant and the integrand -/

section Values

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [WaitWF D] (G₁ : EventGameForm S₁ X₁ K D)
  (G₂ : EventGameForm S₂ X₂ K D) (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (fixed : K → D)
  (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K) (w₁ : Move S₁ X₁ → K) (w₂ : Move S₂ X₂ → K)
  (σ₁ : StatePolicy S₁ X₁ K) (σ₂ : StatePolicy S₂ X₂ K) (g₁ : X₁ → Bool) (g₂ : X₂ → Bool)
  (χ : K → K) {timeDom : K → Prop}

/- In this section `𝒫` is the race product, `𝒪₁`, `𝒪₂` the values with a stored draw, `𝒟₁`, `𝒟₂`
the values of a draw and `𝒢₁`, `𝒢₂` the capabilities of the components. -/
local notation "𝒫" => EventGameForm.parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
local notation "𝒪₁" => parSGOptVal G₁ w₁ σ₁ g₁ χ τ₁
local notation "𝒪₂" => parSGOptVal G₂ w₂ σ₂ g₂ χ τ₂
local notation "𝒟₁" => parSGDrawRel G₁ w₁ σ₁ g₁ χ τ₁
local notation "𝒟₂" => parSGDrawRel G₂ w₂ σ₂ g₂ χ τ₂
local notation "𝒢₁" => EventGameForm.gac G₁ w₁ σ₁ g₁ (fun _ => 0)

omit [IsStrictOrderedRing K] [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [WaitWF D] in
/-- **The function below the capability of the pair goal**: at each phase the product of a value
of each component relative to the time of the product state.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, the component states, the scalars and the
  laws of waiting times
* `[Field K]`, `[LinearOrder K]`: the scalars, a linearly ordered field
* `G₁`, `G₂`: the forms of the components
* `t₁`, `τ₁`, `t₂`, `τ₂`: the times and event times of the components
* `w₁`, `w₂`: the weights of the moves of the components
* `σ₁`, `σ₂`: the state policies of the components
* `g₁`, `g₂`: the goals of the components
* `χ`: the factor of a duration

The result is a scalar. -/
noncomputable def parSGPrV : ParState S₁ S₂ X₁ X₂ → K
  | (a, b, .in₁ q) => 𝒪₁ (g₁ a && !g₂ b) a none (max (t₁ a) (t₂ b)) *
      𝒪₂ (g₂ b) b q (max (t₁ a) (t₂ b))
  | (a, b, .in₂ q) => 𝒪₁ (g₁ a) a q (max (t₁ a) (t₂ b)) *
      𝒪₂ (g₂ b && !g₁ a) b none (max (t₁ a) (t₂ b))
  | (a, b, .joint₁ old q) => 𝒪₁ (g₁ a && !g₂ b) a none (max (t₁ old) (t₂ b)) *
      𝒪₂ (g₂ b) b (some q) (max (t₁ old) (t₂ b))
  | (old, b, .jointMid new q) =>
      (if g₁ new && !g₂ b then 1 else χ (t₁ new - max (t₁ old) (t₂ b)) * 𝒢₁ new) *
        𝒪₂ (g₂ b) b (some q) (max (t₁ old) (t₂ b))
  | (old, b, .joint₂ new) =>
      (if g₁ new && !g₂ b then 1 else χ (t₁ new - max (t₁ old) (t₂ b)) * 𝒢₁ new) *
        𝒪₂ (g₂ b) b none (max (t₁ old) (t₂ b))
  | (a, b, φ) => 𝒪₁ (g₁ a) a (parSGPrSt₁ φ) (max (t₁ a) (t₂ b)) *
      𝒪₂ (g₂ b) b (parSGPrSt₂ φ) (max (t₁ a) (t₂ b))

omit [IsStrictOrderedRing K] [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [WaitWF D] in
/-- **The invariant of the phases**: the conditions on the times, the event times and the stored
draws under which `parSGPrV` is below the capability of the pair goal.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, the component states, the scalars and the
  laws of waiting times
* `[Field K]`, `[LinearOrder K]`: the scalars, a linearly ordered field
* `G₁`, `G₂`: the forms of the components
* `t₁`, `τ₁`, `t₂`, `τ₂`: the times and event times of the components
* `g₁`, `g₂`: the goals of the components

The result is a proposition. -/
def parSGPrInv : ParState S₁ S₂ X₁ X₂ → Prop
  | (a, b, .in₁ q) => G₁.isTerminal a = false ∧
      (∀ p, (G₁.pre a).Charges p → max (t₁ a) (t₂ b) ≤ τ₁ p.2) ∧
      (q = none → G₂.isTerminal b = true) ∧
      ∀ q', (parSGPrOpt G₂ b q).Charges q' → (G₂.pre b).Charges q' ∧
        max (t₁ a) (t₂ b) ≤ τ₂ q'.2 ∧ ∀ p, (G₁.pre a).Charges p → τ₁ p.2 ≤ τ₂ q'.2
  | (a, b, .in₂ q) => G₂.isTerminal b = false ∧
      (∀ p, (G₂.pre b).Charges p → max (t₁ a) (t₂ b) ≤ τ₂ p.2) ∧
      (q = none → G₁.isTerminal a = true) ∧
      ∀ p', (parSGPrOpt G₁ a q).Charges p' → (G₁.pre a).Charges p' ∧
        max (t₁ a) (t₂ b) ≤ τ₁ p'.2 ∧ ∀ p, (G₂.pre b).Charges p → τ₂ p.2 ≤ τ₁ p'.2
  | (a, b, .joint₁ old q) => G₁.isTerminal a = false ∧ (G₂.pre b).Charges q ∧ t₁ old ≤ t₁ a ∧
      (∀ p, (G₁.pre a).Charges p → τ₁ p.2 = τ₂ q.2) ∧ max (t₁ old) (t₂ b) ≤ τ₂ q.2
  | (old, b, .jointMid new q) => (G₂.pre b).Charges q ∧ t₁ old ≤ t₁ new ∧ t₁ new = τ₂ q.2 ∧
      max (t₁ old) (t₂ b) ≤ τ₂ q.2
  | (old, b, .joint₂ new) => G₂.isTerminal b = false ∧ t₁ old ≤ t₁ new ∧
      (∀ p, (G₂.pre b).Charges p → τ₂ p.2 = t₁ new) ∧ max (t₁ old) (t₂ b) ≤ t₁ new
  | (a, b, φ) => ¬(g₁ a = true ∧ g₂ b = true) ∧
      (∀ p, (parSGPrOpt G₁ a (parSGPrSt₁ φ)).Charges p → (G₁.pre a).Charges p ∧
        max (t₁ a) (t₂ b) ≤ τ₁ p.2) ∧
      ∀ q, (parSGPrOpt G₂ b (parSGPrSt₂ φ)).Charges q → (G₂.pre b).Charges q ∧
        max (t₁ a) (t₂ b) ≤ τ₂ q.2

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **The integrand of the one-step operator of the product**: the weight `χ` of the duration in
the product at a waypoint move (1 at a sub-move), times 1 at a hit of the pair goal and the
function `parSGPrV` restricted to the invariant at the landing otherwise.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `w₁`, `w₂`: the weights of the moves of the components
* `σ₁`, `σ₂`: the state policies of the components
* `g₁`, `g₂`: the goals of the components
* `χ`: the factor of a duration
* `m`: the move of the product

The result is a scalar. -/
noncomputable def parSGPrT (m : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)) : K :=
  (if (𝒫).wp m.e m.y then χ (parTime t₁ t₂ m.dst - parTime t₁ t₂ m.src) else 1) *
    (if (𝒫).hit (fun x => g₁ x.1 && g₂ x.2.1) m then 1
      else parSGRestr (parSGPrInv G₁ G₂ t₁ τ₁ t₂ τ₂ g₁ g₂)
        (parSGPrV G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ) m.dst)

omit [DecidableEq X₁] [DecidableEq X₂] [NoWait D] in
/-- **The hypotheses on the components** of the product inequality: well-formed forms, policies
at the draws, weights in `[0, 1]` that are the factor `χ` of the duration at a waypoint move and 1
at a sub-move, event times, time kept along a sub-move, every play ending with a waypoint move,
persistent goals, and a multiplicative factor in `[0, 1]`.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, the component states, the scalars and the
  laws of waiting times
* `[Field K]`, `[LinearOrder K]`: the scalars, a linearly ordered field
* `[WaitWF D]`: the well-formed laws of waiting times
* `G₁`, `G₂`: the forms of the components
* `t₁`, `τ₁`, `t₂`, `τ₂`: the times and event times of the components
* `w₁`, `w₂`: the weights of the moves of the components
* `σ₁`, `σ₂`: the state policies of the components
* `g₁`, `g₂`: the goals of the components
* `χ`: the factor of a duration
* `timeDom`: the additive domain of component times on which `χ` is multiplicative

The result is a proposition; its fields are below. -/
structure parSGPrHyps {timeDom : K → Prop} : Prop where
  /-- component 1 is well formed -/
  wf₁ : G₁.WF
  /-- component 2 is well formed -/
  wf₂ : G₂.WF
  /-- `σ₁` is a policy at the draws of component 1 -/
  pol₁ : σ₁.IsPolicyAtDraws G₁
  /-- `σ₂` is a policy at the draws of component 2 -/
  pol₂ : σ₂.IsPolicyAtDraws G₂
  /-- the weights of component 1 are in `[0, 1]` -/
  unit₁ : G₁.UnitWeight w₁
  /-- the weights of component 2 are in `[0, 1]` -/
  unit₂ : G₂.UnitWeight w₂
  /-- the event times of component 1 -/
  ev₁ : G₁.EventTimes t₁ τ₁
  /-- the event times of component 2 -/
  ev₂ : G₂.EventTimes t₂ τ₂
  /-- a sub-move of component 1 keeps the time -/
  ts₁ : ∀ m, G₁.IsMove m → G₁.wp m.e m.y = false → t₁ m.dst = t₁ m.src
  /-- a sub-move of component 2 keeps the time -/
  ts₂ : ∀ m, G₂.IsMove m → G₂.wp m.e m.y = false → t₂ m.dst = t₂ m.src
  /-- the weight of a waypoint move of component 1 is the factor of its duration -/
  wfix₁ : ∀ m, G₁.IsMove m → G₁.wp m.e m.y = true → w₁ m = χ (t₁ m.dst - t₁ m.src)
  /-- the weight of a waypoint move of component 2 is the factor of its duration -/
  wfix₂ : ∀ m, G₂.IsMove m → G₂.wp m.e m.y = true → w₂ m = χ (t₂ m.dst - t₂ m.src)
  /-- the weight of a sub-move of component 1 is 1 -/
  wsub₁ : ∀ m, G₁.IsMove m → G₁.wp m.e m.y = false → w₁ m = 1
  /-- the weight of a sub-move of component 2 is 1 -/
  wsub₂ : ∀ m, G₂.IsMove m → G₂.wp m.e m.y = false → w₂ m = 1
  /-- every play of component 1 ends with a waypoint move -/
  end₁ : G₁.WaypointBeforeEnd
  /-- every play of component 2 ends with a waypoint move -/
  end₂ : G₂.WaypointBeforeEnd
  /-- the goal of component 1 is persistent -/
  pers₁ : G₁.Persistent g₁
  /-- the goal of component 2 is persistent -/
  pers₂ : G₂.Persistent g₂
  /-- the factor of a duration that is not negative is in `[0, 1]` -/
  χmem : ∀ d, 0 ≤ d → 0 ≤ χ d ∧ χ d ≤ 1
  /-- zero belongs to the time domain -/
  dom_zero : timeDom 0
  /-- the time domain is closed under addition -/
  dom_add : ∀ {a b}, timeDom a → timeDom b → timeDom (a + b)
  /-- the time domain is closed under subtraction -/
  dom_sub : ∀ {a b}, timeDom a → timeDom b → timeDom (a - b)
  /-- every time of component 1 belongs to the time domain -/
  tmem₁ : ∀ x, timeDom (t₁ x)
  /-- every time of component 2 belongs to the time domain -/
  tmem₂ : ∀ x, timeDom (t₂ x)
  /-- every event time of component 1 belongs to the time domain -/
  τmem₁ : ∀ x, timeDom (τ₁ x)
  /-- every event time of component 2 belongs to the time domain -/
  τmem₂ : ∀ x, timeDom (τ₂ x)
  /-- the factor is multiplicative on nonnegative durations in the time domain -/
  χmul : ∀ a b, 0 ≤ a → 0 ≤ b → timeDom a → timeDom b → χ (a + b) = χ a * χ b

variable {G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ}

omit [IsStrictOrderedRing K] [DecidableEq X₁] [DecidableEq X₂] [NoWait D] in
/-- **The later of two component times belongs to the time domain.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the scalars, a linearly ordered field
* `[WaitWF D]`: the well-formed laws of waiting times
* `G₁`, `G₂`, `t₁`, `τ₁`, `t₂`, `τ₂`: the component forms and times
* `w₁`, `w₂`, `σ₁`, `σ₂`, `g₁`, `g₂`, `χ`: the other component data
* `timeDom`: the additive domain of component times on which `χ` is multiplicative
* `H`: the component hypotheses
* `a`, `b`: the component states

The result is `max (t₁ a) (t₂ b) ∈ timeDom`. -/
theorem parSGPrHyps.max_time_mem (H : parSGPrHyps (timeDom := timeDom) G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ)
    (a : X₁) (b : X₂) : timeDom (max (t₁ a) (t₂ b)) := by
  cases le_total (t₁ a) (t₂ b) with
  | inl h => rw [max_eq_right h]; exact H.tmem₂ b
  | inr h => rw [max_eq_left h]; exact H.tmem₁ a

omit [IsStrictOrderedRing K] [DecidableEq X₁] [DecidableEq X₂] [NoWait D] in
/-- **Multiplicativity at two successive differences of times in the domain.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the scalars, a linearly ordered field
* `[WaitWF D]`: the well-formed laws of waiting times
* `G₁`, `G₂`, `t₁`, `τ₁`, `t₂`, `τ₂`: the component forms and times
* `w₁`, `w₂`, `σ₁`, `σ₂`, `g₁`, `g₂`, `χ`: the other component data
* `timeDom`: the additive domain of component times on which `χ` is multiplicative
* `H`: the component hypotheses
* `u`, `v`, `w`: three times in the domain
* `hu`, `hv`, `hw`: proofs that they belong to the domain
* `hvw`: `0 ≤ v - w`
* `hwu`: `0 ≤ w - u`

The result is `χ ((v - w) + (w - u)) = χ (v - w) * χ (w - u)`. -/
theorem parSGPrHyps.χmul_shift (H : parSGPrHyps (timeDom := timeDom) G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ)
    {u v w : K} (hu : timeDom u) (hv : timeDom v) (hw : timeDom w)
    (hvw : 0 ≤ v - w) (hwu : 0 ≤ w - u) :
    χ (v - w + (w - u)) = χ (v - w) * χ (w - u) :=
  H.χmul _ _ hvw hwu (H.dom_sub hv hw) (H.dom_sub hw hu)

omit [IsStrictOrderedRing K] [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [WaitWF D] in
/-- **The function after component 1 ends an event outside a joint event**: its value is 1 or
its capability relative to the time, times the value of component 2 with its stored draw.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parSGPrV`
* `[Field K]`, `[LinearOrder K]`: the scalars, a linearly ordered field
* `G₁`, `G₂`, `t₁`, `τ₁`, `t₂`, `τ₂`, `w₁`, `w₂`, `σ₁`, `σ₂`, `g₁`, `g₂`, `χ`: as in `parSGPrV`
* `x`: component 1's landing
* `b`: component 2's state
* `q`: component 2's stored draw, if any

The result is the value of `parSGPrV` at `(x, b, after₁ q)`. -/
theorem parSG_prV_after₁ (x : X₁) (b : X₂) (q : Option (S₂.E × X₂)) :
    parSGPrV G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ (x, b, ParPhase.after₁ q)
      = 𝒪₁ (g₁ x) x none (max (t₁ x) (t₂ b)) * 𝒪₂ (g₂ b) b q (max (t₁ x) (t₂ b)) := by
  cases q <;> rfl

omit [IsStrictOrderedRing K] [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [WaitWF D] in
/-- **The function after component 2 ends an event outside a joint event**: the value of
component 1 with its stored draw, times 1 or component 2's capability relative to the time.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parSGPrV`
* `[Field K]`, `[LinearOrder K]`: the scalars, a linearly ordered field
* `G₁`, `G₂`, `t₁`, `τ₁`, `t₂`, `τ₂`, `w₁`, `w₂`, `σ₁`, `σ₂`, `g₁`, `g₂`, `χ`: as in `parSGPrV`
* `a`: component 1's state
* `x`: component 2's landing
* `q`: component 1's stored draw, if any

The result is the value of `parSGPrV` at `(a, x, after₂ q)`. -/
theorem parSG_prV_after₂ (a : X₁) (x : X₂) (q : Option (S₁.E × X₁)) :
    parSGPrV G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ (a, x, ParPhase.after₂ q)
      = 𝒪₁ (g₁ a) a q (max (t₁ a) (t₂ x)) * 𝒪₂ (g₂ x) x none (max (t₁ a) (t₂ x)) := by
  cases q <;> rfl

omit [IsStrictOrderedRing K] [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [WaitWF D] in
/-- **The invariant after component 1 ends an event outside a joint event.**

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parSGPrInv`
* `[Field K]`, `[LinearOrder K]`: the scalars, a linearly ordered field
* `G₁`, `G₂`, `t₁`, `τ₁`, `t₂`, `τ₂`, `g₁`, `g₂`: as in `parSGPrInv`
* `x`: component 1's landing
* `b`: component 2's state
* `q`: component 2's stored draw, if any
* `h₀`: the two components are not both in their goals
* `h₁`: every draw at `x` has an event time not before the time of the product state
* `h₂`: every draw of component 2's law is charged, with an event time not before it

The result is `parSGPrInv … (x, b, after₁ q)`. -/
theorem parSG_prInv_after₁ {x : X₁} {b : X₂} {q : Option (S₂.E × X₂)}
    (h₀ : ¬(g₁ x = true ∧ g₂ b = true))
    (h₁ : ∀ p, (G₁.pre x).Charges p → max (t₁ x) (t₂ b) ≤ τ₁ p.2)
    (h₂ : ∀ q', (parSGPrOpt G₂ b q).Charges q' → (G₂.pre b).Charges q' ∧
      max (t₁ x) (t₂ b) ≤ τ₂ q'.2) :
    parSGPrInv G₁ G₂ t₁ τ₁ t₂ τ₂ g₁ g₂ (x, b, ParPhase.after₁ q) := by
  cases q <;> exact ⟨h₀, fun p h => ⟨h, h₁ p h⟩, h₂⟩

omit [IsStrictOrderedRing K] [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [WaitWF D] in
/-- **The invariant after component 2 ends an event outside a joint event.**

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parSGPrInv`
* `[Field K]`, `[LinearOrder K]`: the scalars, a linearly ordered field
* `G₁`, `G₂`, `t₁`, `τ₁`, `t₂`, `τ₂`, `g₁`, `g₂`: as in `parSGPrInv`
* `a`: component 1's state
* `x`: component 2's landing
* `q`: component 1's stored draw, if any
* `h₀`: the two components are not both in their goals
* `h₁`: every draw of component 1's law is charged, with an event time not before the time of
  the product state
* `h₂`: every draw at `x` has an event time not before it

The result is `parSGPrInv … (a, x, after₂ q)`. -/
theorem parSG_prInv_after₂ {a : X₁} {x : X₂} {q : Option (S₁.E × X₁)}
    (h₀ : ¬(g₁ a = true ∧ g₂ x = true))
    (h₁ : ∀ p, (parSGPrOpt G₁ a q).Charges p → (G₁.pre a).Charges p ∧
      max (t₁ a) (t₂ x) ≤ τ₁ p.2)
    (h₂ : ∀ q', (G₂.pre x).Charges q' → max (t₁ a) (t₂ x) ≤ τ₂ q'.2) :
    parSGPrInv G₁ G₂ t₁ τ₁ t₂ τ₂ g₁ g₂ (a, x, ParPhase.after₂ q) := by
  cases q <;> exact ⟨h₀, h₁, fun q' h => ⟨h, h₂ q' h⟩⟩

omit [Field K] [IsStrictOrderedRing K] [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [WaitWF D] in
/-- **The time of the product after a component ends an event outside a joint event** is the
later of the two times.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`: the signatures, the component states and the scalars
* `[LinearOrder K]`: the times are linearly ordered
* `t₁`, `t₂`: the times of the components
* `a`, `b`: the component states
* `q`, `q'`: the stored draws, if any

The result is `parTime t₁ t₂ (a, b, after₁ q) = max (t₁ a) (t₂ b)` and the same at `after₂ q'`. -/
theorem parSG_parTime_after (a : X₁) (b : X₂) (q : Option (S₂.E × X₂))
    (q' : Option (S₁.E × X₁)) :
    parTime t₁ t₂ ((a, b, ParPhase.after₁ q) : ParState S₁ S₂ X₁ X₂) = max (t₁ a) (t₂ b) ∧
      parTime t₁ t₂ ((a, b, ParPhase.after₂ q') : ParState S₁ S₂ X₁ X₂) = max (t₁ a) (t₂ b) :=
  ⟨by cases q <;> rfl, by cases q' <;> rfl⟩


/- `𝒯` is the integrand of the one-step operator of the product, `𝒱` the function and `ℐ` the
invariant. -/
local notation "𝒯" => parSGPrT G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ
local notation "𝒱" => parSGPrV G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ
local notation "ℐ" => parSGPrInv G₁ G₂ t₁ τ₁ t₂ τ₂ g₁ g₂

/-- **A draw of component 1 outside a joint event**: its value relative to the time of the
product state (or 1 under a flag that says component 1 is in its goal and component 2 is not),
times the value of component 2 with its stored draw, is at most the expectation of the integrand
over the moves of the product that start with the draw.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq X₁]`,
  `[DecidableEq X₂]`, `[NoWait D]`, `[WaitWF D]`: as in `parA`, with an ordered field and
  well-formed laws of waiting times
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `w₁`, `w₂`, `σ₁`, `σ₂`, `g₁`, `g₂`, `χ`: the weights, state policies and goals of the
  components and the factor of a duration
* `timeDom`: the additive domain of component times on which `χ` is multiplicative
* `H`: the hypotheses on the components (`parSGPrHyps`)
* `src`: the source of the moves of the product
* `a`, `b`: the component states
* `q`: component 2's stored draw, if any
* `hsrc`: the time of `src` is `max (t₁ a) (t₂ b)`
* `p`: the draw of component 1
* `hp`: `G₁.pre a` charges `p`
* `hPp`: the event time of `p` is not before the time of `src`
* `hq`: every draw of component 2's law is charged at `b`, with an event time not before the time
  of `src` and not before that of `p`
* `hn`: without a stored draw component 2 is at a terminal state
* `c`: the flag of the value 1
* `hc`: under the flag component 1 is in its goal and component 2 is not

The result is the inequality of the value times the value of component 2 with the expectation of
`parSGPrT` over `parSGDrawLaw G₁ σ₁ a p`, carried into the product. -/
theorem parSG_pr_draw_in₁ (H : parSGPrHyps (timeDom := timeDom) G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ)
    (src : ParState S₁ S₂ X₁ X₂) (a : X₁) (b : X₂) (q : Option (S₂.E × X₂))
    (hsrc : parTime t₁ t₂ src = max (t₁ a) (t₂ b)) (p : S₁.E × X₁) (hp : (G₁.pre a).Charges p)
    (hPp : max (t₁ a) (t₂ b) ≤ τ₁ p.2)
    (hq : ∀ q', (parSGPrOpt G₂ b q).Charges q' → (G₂.pre b).Charges q' ∧
      max (t₁ a) (t₂ b) ≤ τ₂ q'.2 ∧ τ₁ p.2 ≤ τ₂ q'.2)
    (hn : q = none → G₂.isTerminal b = true) (c : Bool)
    (hc : c = true → g₁ a = true ∧ g₂ b = false) :
    (if c then 1 else 𝒟₁ a p (max (t₁ a) (t₂ b))) * 𝒪₂ (g₂ b) b q (max (t₁ a) (t₂ b))
      ≤ (parSGDrawLaw G₁ σ₁ a p).expect fun m => 𝒯 ⟨src, Sum.inl m.e, (m.y, b, .in₁ q),
          Sum.inl m.a, parSGPrIn₁ G₁ b q m.e m.y m.dst⟩ := by
  set P := max (t₁ a) (t₂ b) with hP
  have hPb : t₂ b ≤ P := le_max_right _ _
  have hA₂ := parSG_optVal_mem G₂ (g := g₂) H.wf₂ H.pol₂ H.unit₂ H.χmem (g₂ b) b q P
    fun q' h => ⟨(hq q' h).1, (hq q' h).2.1⟩
  have hprob := parSG_drawLaw_isProb G₁ H.wf₁ H.pol₁ hp
  have key : ∀ m, (parSGDrawLaw G₁ σ₁ a p).Charges m →
      (if c then 1 else χ (τ₁ m.y - P) * parSGEv G₁ w₁ σ₁ g₁ m) * 𝒪₂ (g₂ b) b q P
        ≤ 𝒯 ⟨src, Sum.inl m.e, (m.y, b, .in₁ q), Sum.inl m.a,
          parSGPrIn₁ G₁ b q m.e m.y m.dst⟩ := by
    intro m hm
    obtain ⟨hsa, -, hy, hmv, -⟩ := parSG_drawLaw_charges G₁ H.pol₁.onMenu hp hm
    have hcg : c = true → g₁ m.dst = true ∧ g₂ b = false := fun h =>
      ⟨H.pers₁ m hmv (hsa ▸ (hc h).1), (hc h).2⟩
    unfold parSGPrT
    simp only [EventGameForm.hit]
    simp only [parSG_wp_in₁ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂]
    cases hwp : G₁.wp m.e m.y
    · -- a move inside the event
      have hd : parSGPrIn₁ G₁ b q m.e m.y m.dst = (m.dst, b, .in₁ q) := by
        simp [parSGPrIn₁, hwp]
      have ht : t₁ m.dst = t₁ a := (H.ts₁ m hmv hwp).trans (congrArg t₁ hsa)
      have hkeep : ∀ p', (G₁.pre m.dst).Charges p' → τ₁ p'.2 = τ₁ p.2 := fun p' h' =>
        (H.ev₁.keep m hmv hwp p' h').trans (congrArg τ₁ hy)
      have hI : ℐ (m.dst, b, .in₁ q) := by
        refine ⟨?_, ?_, hn, ?_⟩
        · cases ht' : G₁.isTerminal m.dst
          · rfl
          · have := H.end₁ m hmv ht'
            rw [hwp] at this
            exact absurd this Bool.false_ne_true
        · intro p' h'
          rw [ht, hkeep p' h']
          exact hPp
        · intro q' h'
          refine ⟨(hq q' h').1, by rw [ht]; exact (hq q' h').2.1, fun p' h'' => ?_⟩
          rw [hkeep p' h'']
          exact (hq q' h').2.2
      rw [hd, Bool.false_and, parSG_restr_of hI]
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul, parSGPrV]
      rw [ht]
      refine mul_le_mul_of_nonneg_right ?_ hA₂.1
      have hev : parSGEv G₁ w₁ σ₁ g₁ m = parSGMid G₁ w₁ σ₁ g₁ m.dst := by
        simp [parSGEv, hwp]
      have hsub := parSG_rel_sub G₁ H.wf₁.rank_lt H.pol₁.onMenu H.ev₁ hmv hwp (w := w₁)
        (g := g₁) (χ := χ) P
      have hmem := parSG_rel_mem G₁ H.wf₁ H.pol₁ H.unit₁ H.χmem (g := g₁) (τ := τ₁)
        (z := m.dst) (s := P)
        fun p' h' => by rw [hkeep p' h']; exact hPp
      rw [parSG_optVal_none]
      cases c
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hev, ← hsub]
        split_ifs
        · exact hmem.2
        · exact le_rfl
      · obtain ⟨h1, h2⟩ := hcg rfl
        simp [h1, h2]
    · -- a waypoint move
      have hd : parSGPrIn₁ G₁ b q m.e m.y m.dst = (m.dst, b, ParPhase.after₁ q) := by
        simp [parSGPrIn₁, hwp]
      have ht : t₁ m.dst = τ₁ p.2 := (H.ev₁.land_time m hmv hwp).trans (congrArg τ₁ hy)
      have hP' : max (t₁ m.dst) (t₂ b) = τ₁ p.2 := by
        rw [ht]
        exact max_eq_left (hPb.trans hPp)
      rw [hd, (parSG_parTime_after m.dst b q none).1, hP', hsrc, Bool.true_and, hy]
      simp only [↓reduceIte]
      have hev : parSGEv G₁ w₁ σ₁ g₁ m = 𝒢₁ m.dst := by simp [parSGEv, hwp]
      rw [hev]
      have hΓ := parSG_gac_mem G₁ H.wf₁ H.pol₁ H.unit₁ (g := g₁) m.dst
      have hχP := H.χmem (τ₁ p.2 - P) (by linarith)
      cases hhit : (g₁ m.dst && g₂ b)
      · -- not a hit: the landing is in the invariant
        have hI : ℐ (m.dst, b, ParPhase.after₁ q) := by
          refine parSG_prInv_after₁ ?_ ?_ ?_
          · intro ⟨h1, h2⟩
            rw [h1, h2] at hhit
            exact Bool.noConfusion hhit
          · intro p' h'
            rw [hP', ← ht]
            exact H.ev₁.not_past _ _ h'
          · intro q' h'
            rw [hP']
            exact ⟨(hq q' h').1, (hq q' h').2.2⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [parSG_restr_of hI, parSG_prV_after₁, hP']
        have hgac : 𝒪₁ (g₁ m.dst) m.dst none (τ₁ p.2) = 𝒢₁ m.dst := by
          rw [← ht]
          exact (parSG_gac_eq_rel G₁ H.wf₁.rank_lt H.pol₁.onMenu H.ev₁ H.ts₁ H.wfix₁ H.wsub₁
            m.dst).symm
        rw [hgac]
        have hq'' : ∀ q', (parSGPrOpt G₂ b q).Charges q' → (G₂.pre b).Charges q' ∧
            τ₁ p.2 ≤ τ₂ q'.2 := fun q' h => ⟨(hq q' h).1, (hq q' h).2.2⟩
        cases c
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hmono := parSG_optVal_mono_at G₂ (g := g₂) H.wf₂ H.pol₂ H.unit₂ H.χmem
            (g₂ b) b q (fun q' hq' => H.χmul_shift (H.max_time_mem a b) (H.τmem₂ q'.2)
              (H.τmem₁ p.2) (sub_nonneg.2 (hq'' q' hq').2) (sub_nonneg.2 hPp)) hPp hq''
          calc χ (τ₁ p.2 - P) * 𝒢₁ m.dst * 𝒪₂ (g₂ b) b q P
              = χ (τ₁ p.2 - P) * (𝒢₁ m.dst * 𝒪₂ (g₂ b) b q P) := by ring
            _ ≤ χ (τ₁ p.2 - P) * (𝒢₁ m.dst * 𝒪₂ (g₂ b) b q (τ₁ p.2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono hΓ.1) hχP.1
        · obtain ⟨h1, h2⟩ := hcg rfl
          have hg1 : 𝒢₁ m.dst = 1 := by simp [EventGameForm.gac, h1]
          simp only [↓reduceIte, one_mul, hg1, h2]
          exact le_of_eq (parSG_optVal_shift_at G₂ (g := g₂) H.pol₂.onMenu b q
            (fun q' hq' => H.χmul_shift (H.max_time_mem a b) (H.τmem₂ q'.2) (H.τmem₁ p.2)
              (sub_nonneg.2 (hq'' q' hq').2) (sub_nonneg.2 hPp)) hPp hq'')
      · -- a hit of the pair goal
        simp only [↓reduceIte, mul_one]
        cases c
        · simp only [Bool.false_eq_true, ↓reduceIte]
          calc χ (τ₁ p.2 - P) * 𝒢₁ m.dst * 𝒪₂ (g₂ b) b q P
              = χ (τ₁ p.2 - P) * (𝒢₁ m.dst * 𝒪₂ (g₂ b) b q P) := by ring
            _ ≤ χ (τ₁ p.2 - P) * 1 :=
              mul_le_mul_of_nonneg_left (by
                simpa using mul_le_mul hΓ.2 hA₂.2 hA₂.1 zero_le_one) hχP.1
            _ = χ (τ₁ p.2 - P) := mul_one _
        · obtain ⟨-, h2⟩ := hcg rfl
          rw [h2, Bool.and_false] at hhit
          exact Bool.noConfusion hhit
  calc (if c then 1 else 𝒟₁ a p P) * 𝒪₂ (g₂ b) b q P
      = (parSGDrawLaw G₁ σ₁ a p).expect fun m =>
          (if c then 1 else χ (τ₁ m.y - P) * parSGEv G₁ w₁ σ₁ g₁ m) * 𝒪₂ (g₂ b) b q P := by
        rw [parSG_expect_mul_right]
        congr 1
        cases c
        · rfl
        · exact (parSG_expect_const_one hprob.2 1).symm
    _ ≤ _ := parSG_expect_le hprob.1 key

end Values

end SafeAgents

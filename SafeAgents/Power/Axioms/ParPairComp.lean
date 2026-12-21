import SafeAgents.Power.Axioms.ParWeakCover

/-!
# The race product of two members: the values of a component relative to a time

Helpers of the product inequality of capabilities of the race product
(`SafeAgents/Power/Axioms/ParPairCap.lean`).  A component's capability under a weight that is
`χ (t dst - t src)` at a waypoint move and 1 at a sub-move is written without division: it is the
expectation, over the moves from a state, of the factor `χ (τ y - s)` from a time `s` to the event
time `τ y`, times the value of the move relative to its event time.

* Finite laws: monotone expectations, constant integrands, the expectation over a race
  (`parSG_expect_le`, `parSG_expect_const_one`, `parSG_expect_race`, …).
* The law of the moves that start with one draw (`parSGDrawLaw`).
* The value of a state inside an event relative to the event time (`parSGMid`), of a move relative
  to its event time (`parSGEv`), of a draw relative to a time (`parSGDrawRel`) and of a state
  relative to a time (`parSGRel`).
* The capability below a state is its value relative to its own time
  (`parSG_gacBelow_eq_rel`); the bounds and the change of the time of reference.
* A function that the one-step operator of the capability below does not lower, with its values
  off an invariant read as 0 (`parSGRestr`), lies below the capability (`parSG_le_gacBelow`).
-/

namespace SafeAgents

/-! ### Expectations of finite laws -/

section Expect

variable {K α : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **The expectation of a constant under a law of mass one** is the constant.

* `K`: the scalars
* `α`: the points
* `[Field K]`: the scalars, a field
* `d`: the law
* `hd`: its mass is 1
* `c`: the constant

The result is `E_d[c] = c`. -/
theorem parSG_expect_const_one {d : FinDist K α} (hd : d.mass = 1) (c : K) :
    (d.expect fun _ => c) = c := by
  rw [parSG_expect_const, hd, mul_one]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **The expectation under a law without entries** is 0.

* `K`: the scalars
* `α`: the points
* `[Field K]`: the scalars, a field
* `d`: the law
* `hd`: it has no entries
* `f`: the integrand

The result is `E_d[f] = 0`. -/
theorem parSG_expect_empty {d : FinDist K α} (hd : d.entries.isEmpty = true) (f : α → K) :
    d.expect f = 0 := by
  simp [FinDist.expect, List.isEmpty_iff.1 hd]

/-- **The expectation is monotone** under a law with weights that are not negative, in the values
at the charged points.

* `K`: the scalars
* `α`: the points
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered
  field
* `d`: the law
* `hd`: its weights are not negative
* `f`, `g`: the two integrands
* `h`: `f ≤ g` at every point that `d` charges

The result is `E_d[f] ≤ E_d[g]`. -/
theorem parSG_expect_le {d : FinDist K α} (hd : d.NonNeg) {f g : α → K}
    (h : ∀ a, d.Charges a → f a ≤ g a) : d.expect f ≤ d.expect g := by
  unfold FinDist.expect
  apply List.sum_le_sum
  intro p hp
  by_cases h0 : p.2 = 0
  · simp [h0]
  · exact smul_le_smul_of_nonneg_left (h p.1 ⟨p.2, hp, h0⟩) (hd p hp)

/-- **The expectation of an integrand that is not negative** at the charged points is not
negative.

* `K`: the scalars
* `α`: the points
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered
  field
* `d`: the law
* `hd`: its weights are not negative
* `f`: the integrand
* `h`: `0 ≤ f` at every point that `d` charges

The result is `0 ≤ E_d[f]`. -/
theorem parSG_expect_nonneg {d : FinDist K α} (hd : d.NonNeg) {f : α → K}
    (h : ∀ a, d.Charges a → 0 ≤ f a) : 0 ≤ d.expect f := by
  have h' := parSG_expect_le hd (f := fun _ => 0) h
  simpa [FinDist.expect] using h'

/-- **The expectation under a sub-probability of an integrand at most 1** at the charged points is
at most 1.

* `K`: the scalars
* `α`: the points
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered
  field
* `d`: the law
* `hd`: it is a sub-probability
* `f`: the integrand
* `h`: `f ≤ 1` at every point that `d` charges

The result is `E_d[f] ≤ 1`. -/
theorem parSG_expect_le_one {d : FinDist K α} (hd : d.IsSubProb) {f : α → K}
    (h : ∀ a, d.Charges a → f a ≤ 1) : d.expect f ≤ 1 :=
  (parSG_expect_le hd.1 h).trans (by rw [← FinDist.mass_eq_expect]; exact hd.2)

omit [IsStrictOrderedRing K] in
/-- **The expectation over a race**: over the draws of the one law if the other has no entries,
else over pairs of draws, by the order of their event times.

* `K`: the scalars
* `α`: the points
* `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `β`, `γ`: the draws of the second law and the outcomes
* `d₁`, `d₂`: the two laws of draws
* `τ₁`, `τ₂`: their event times
* `w₁`, `w₂`, `tie`: the outcomes, as in `FinDist.race`
* `f`: the integrand on the outcomes

The result is the expectation of `f` over `FinDist.race d₁ d₂ τ₁ τ₂ w₁ w₂ tie` as iterated
expectations. -/
theorem parSG_expect_race {β γ : Type} (d₁ : FinDist K α) (d₂ : FinDist K β) (τ₁ : α → K)
    (τ₂ : β → K) (w₁ : α → Option β → γ) (w₂ : β → Option α → γ) (tie : α → β → γ)
    (f : γ → K) :
    (FinDist.race d₁ d₂ τ₁ τ₂ w₁ w₂ tie).expect f =
      if d₁.entries.isEmpty then d₂.expect fun b => f (w₂ b none)
      else if d₂.entries.isEmpty then d₁.expect fun a => f (w₁ a none)
      else d₁.expect fun a => d₂.expect fun b =>
        if τ₁ a < τ₂ b then f (w₁ a (some b))
        else if τ₂ b < τ₁ a then f (w₂ b (some a)) else f (tie a b) := by
  unfold FinDist.race
  split_ifs
  · exact FinDist.expect_map _ _ _
  · exact FinDist.expect_map _ _ _
  · rw [FinDist.expect_map, FinDist.prod, FinDist.expect_bind]
    congr 1
    funext a
    rw [FinDist.expect_map]
    congr 1
    funext b
    split_ifs <;> rfl

end Expect

/-! ### The values of a component relative to a time -/

section Values

variable {S : GameSig} {X K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [WaitWF D] (G : EventGameForm S X K D)

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
/-- **The law of the moves from `z` that start with the draw `p`**: the action of the owner under
`σ`, then the landing.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`: the scalars, a field
* `G`: the game form
* `σ`: the state policy
* `z`: the source state
* `p`: the draw `(e, y)`

The result is a law of moves. -/
def parSGDrawLaw (σ : StatePolicy S X K) (z : X) (p : S.E × X) : FinDist K (Move S X) :=
  (σ p.1 p.2).bind fun a => (G.land p.1 p.2 a).map fun x' => ⟨z, p.1, p.2, a, x'⟩

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
/-- **The law of one move is the draw followed by the moves that start with it.**

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`: the scalars, a field
* `G`: the game form
* `σ`: the state policy
* `z`: the source state

The result is `G.moveLaw σ z = (G.pre z).bind (parSGDrawLaw G σ z)`. -/
theorem parSG_moveLaw_eq_bind (σ : StatePolicy S X K) (z : X) :
    G.moveLaw σ z = (G.pre z).bind (parSGDrawLaw G σ z) := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
/-- **A move charged by the law of the moves that start with a charged draw** is a move of the
form from `z` with that draw, and its action is charged.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`: the scalars, a field
* `G`: the game form
* `σ`: the state policy
* `hσ`: it charges menu actions only
* `z`: the source state
* `p`: the draw
* `m`: the move
* `hp`: `G.pre z` charges `p`
* `hm`: `parSGDrawLaw G σ z p` charges `m`

The result: `m.src = z`, `m.e = p.1`, `m.y = p.2`, `m` is a move and `σ` charges its action. -/
theorem parSG_drawLaw_charges {σ : StatePolicy S X K} (hσ : σ.OnMenu G) {z : X} {p : S.E × X}
    {m : Move S X} (hp : (G.pre z).Charges p) (hm : (parSGDrawLaw G σ z p).Charges m) :
    m.src = z ∧ m.e = p.1 ∧ m.y = p.2 ∧ G.IsMove m ∧ (σ m.e m.y).Charges m.a := by
  obtain ⟨a, ha, h1⟩ := FinDist.Charges.of_bind hm
  obtain ⟨x', hx', rfl⟩ := FinDist.charges_map_iff.1 h1
  exact ⟨rfl, rfl, rfl, ⟨hp, hσ _ _ a ha, hx'⟩, ha⟩

/-- **The law of the moves that start with a charged draw is a probability**, under a policy at
the draws of a well-formed form.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered
  field
* `[WaitWF D]`: the well-formed laws of waiting times
* `G`: the game form
* `hG`: it is well formed
* `σ`: the state policy
* `hσ`: it is a policy at the draws
* `z`: the source state
* `p`: the draw
* `hp`: `G.pre z` charges `p`

The result is `(parSGDrawLaw G σ z p).IsProb`. -/
theorem parSG_drawLaw_isProb (hG : G.WF) {σ : StatePolicy S X K} (hσ : σ.IsPolicyAtDraws G)
    {z : X} {p : S.E × X} (hp : (G.pre z).Charges p) : (parSGDrawLaw G σ z p).IsProb :=
  G.moveInner_isProb hG hσ hp

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
/-- **The value of a state inside an event relative to the time of the event**: the linear
metric with the weight 1 of every move that ends at the first waypoint move with the capability
of its landing.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`: the scalars, a field
* `G`: the game form
* `w`: the weight of every move of the capability
* `σ`: the state policy
* `g`: the reach goal

The result is a function of the state. -/
noncomputable def parSGMid (w : Move S X → K) (σ : StatePolicy S X K) (g : X → Bool) :
    X → K :=
  G.linValue (fun _ => 1) σ
    (fun m => if G.wp m.e m.y then G.gac w σ g (fun _ => 0) m.dst else 0)
    (fun m => if G.wp m.e m.y then 0 else 1) fun _ => 0

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
/-- **The value of a move relative to its event time**: the capability of its landing if it ends
the event, else the value of its landing inside the event (`parSGMid`).

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`: the scalars, a field
* `G`: the game form
* `w`: the weight of every move of the capability
* `σ`: the state policy
* `g`: the reach goal
* `m`: the move

The result is a scalar. -/
noncomputable def parSGEv (w : Move S X → K) (σ : StatePolicy S X K) (g : X → Bool)
    (m : Move S X) : K :=
  if G.wp m.e m.y then G.gac w σ g (fun _ => 0) m.dst else parSGMid G w σ g m.dst

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
/-- **The value of a draw relative to a time `s`**: the expectation over the moves from `z` that
start with the draw `p` of the factor `χ (τ y - s)` from `s` to the event time, times the value of
the move relative to its event time (`parSGEv`).

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`: the scalars, a field
* `G`: the game form
* `w`: the weight of every move of the capability
* `σ`: the state policy
* `g`: the reach goal
* `χ`: the factor of a duration
* `τ`: the event times
* `z`: the source state
* `p`: the draw
* `s`: the time of reference

The result is a scalar. -/
noncomputable def parSGDrawRel (w : Move S X → K) (σ : StatePolicy S X K) (g : X → Bool)
    (χ : K → K) (τ : X → K) (z : X) (p : S.E × X) (s : K) : K :=
  (parSGDrawLaw G σ z p).expect fun m => χ (τ m.y - s) * parSGEv G w σ g m

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
/-- **The value of a state relative to a time `s`**: the expectation over the draws at `z` of
their values relative to `s` (`parSGDrawRel`).

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`: the scalars, a field
* `G`: the game form
* `w`: the weight of every move of the capability
* `σ`: the state policy
* `g`: the reach goal
* `χ`: the factor of a duration
* `τ`: the event times
* `z`: the state
* `s`: the time of reference

The result is a scalar. -/
noncomputable def parSGRel (w : Move S X → K) (σ : StatePolicy S X K) (g : X → Bool)
    (χ : K → K) (τ : X → K) (z : X) (s : K) : K :=
  (G.pre z).expect fun p => parSGDrawRel G w σ g χ τ z p s

variable {w : Move S X → K} {σ : StatePolicy S X K} {g : X → Bool} {χ : K → K} {t τ : X → K}

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
/-- **The value of a state relative to a time** as an expectation over the moves from it.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`: the scalars, a field
* `G`: the game form
* `w`: the weight of every move of the capability
* `σ`: the state policy
* `g`: the reach goal
* `χ`: the factor of a duration
* `τ`: the event times
* `z`: the state
* `s`: the time of reference

The result is `parSGRel G w σ g χ τ z s = E_{m ∼ moveLaw σ z}[χ (τ m.y - s) parSGEv m]`. -/
theorem parSG_rel_eq (z : X) (s : K) :
    parSGRel G w σ g χ τ z s
      = (G.moveLaw σ z).expect fun m => χ (τ m.y - s) * parSGEv G w σ g m := by
  rw [parSG_moveLaw_eq_bind, FinDist.expect_bind]
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
/-- **The value of a terminal state relative to a time** is 0.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`: the scalars, a field
* `G`: the game form
* `w`: the weight of every move of the capability
* `σ`: the state policy
* `g`: the reach goal
* `χ`: the factor of a duration
* `τ`: the event times
* `z`: the state
* `hz`: it is terminal
* `s`: the time of reference

The result is `parSGRel G w σ g χ τ z s = 0`. -/
theorem parSG_rel_terminal {z : X} (hz : G.isTerminal z = true) (s : K) :
    parSGRel G w σ g χ τ z s = 0 :=
  parSG_expect_empty hz _

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
/-- **The defining equation of the value inside an event**: the expectation over the moves of the
value of the move relative to its event time.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`: the scalars, a field
* `G`: the game form
* `hG`: the rank law of `G`
* `w`: the weight of every move of the capability
* `σ`: the state policy
* `hσ`: it charges menu actions only
* `g`: the reach goal
* `z`: the state

The result is `parSGMid G w σ g z = E_{m ∼ moveLaw σ z}[parSGEv G w σ g m]`. -/
theorem parSG_mid_eq (hG : G.RankLaw) (hσ : σ.OnMenu G) (z : X) :
    parSGMid G w σ g z = (G.moveLaw σ z).expect (parSGEv G w σ g) := by
  unfold parSGMid
  rw [G.linValue_eq hG _ σ hσ, ite_self, zero_add, EventGameForm.moveLawAt,
    FinDist.expect_reweight]
  apply FinDist.expect_congr
  intro p _ _
  unfold parSGEv parSGMid
  split_ifs <;> simp

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **The value of the landing of a sub-move relative to a time** is the factor from that time to
the event time, times its value inside the event: every draw at the landing has the event time of
the sub-move.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (of event times)
* `G`: the game form
* `hG`: the rank law of `G`
* `w`: the weight of every move of the capability
* `σ`: the state policy
* `hσ`: it charges menu actions only
* `g`: the reach goal
* `χ`: the factor of a duration
* `t`, `τ`: the times and the event times
* `hev`: they are event times of `G`
* `m₀`: the sub-move
* `hm₀`: it is a move
* `hw`: it does not end its event
* `s`: the time of reference

The result is `parSGRel G w σ g χ τ m₀.dst s = χ (τ m₀.y - s) * parSGMid G w σ g m₀.dst`. -/
theorem parSG_rel_sub (hG : G.RankLaw) (hσ : σ.OnMenu G) (hev : G.EventTimes t τ)
    {m₀ : Move S X} (hm₀ : G.IsMove m₀) (hw : G.wp m₀.e m₀.y = false) (s : K) :
    parSGRel G w σ g χ τ m₀.dst s = χ (τ m₀.y - s) * parSGMid G w σ g m₀.dst := by
  rw [parSG_rel_eq, parSG_mid_eq G hG hσ, ← parSG_expect_mul_left]
  apply FinDist.expect_congr
  intro p hp h0
  obtain ⟨hsrc, hmv, -⟩ := G.moveLaw_charges hσ ⟨p.2, hp, h0⟩
  rw [hev.keep m₀ hm₀ hw (p.1.e, p.1.y) (hsrc ▸ hmv.1)]

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **The capability below a state is its value relative to its own time**, for a weight that is
`χ (t dst - t src)` at a waypoint move and 1 at a sub-move.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (of event times)
* `G`: the game form
* `hG`: the rank law of `G`
* `w`: the weight of every move of the capability
* `σ`: the state policy
* `hσ`: it charges menu actions only
* `g`: the reach goal
* `χ`: the factor of a duration
* `t`, `τ`: the times and the event times
* `hev`: they are event times of `G`
* `hts`: a sub-move keeps the time
* `hw₁`: the weight of a waypoint move is `χ (t dst - t src)`
* `hw₀`: the weight of a sub-move is 1
* `z`: the state, bound in the result

The result is `G.gacBelow w σ g 0 z = parSGRel G w σ g χ τ z (t z)` at every state `z`. -/
theorem parSG_gacBelow_eq_rel (hG : G.RankLaw) (hσ : σ.OnMenu G) (hev : G.EventTimes t τ)
    (hts : ∀ m, G.IsMove m → G.wp m.e m.y = false → t m.dst = t m.src)
    (hw₁ : ∀ m, G.IsMove m → G.wp m.e m.y = true → w m = χ (t m.dst - t m.src))
    (hw₀ : ∀ m, G.IsMove m → G.wp m.e m.y = false → w m = 1) :
    ∀ z, G.gacBelow w σ g (fun _ => 0) z = parSGRel G w σ g χ τ z (t z) := by
  intro z
  induction hz : G.rank z using Nat.strong_induction_on generalizing z with
  | _ n ih =>
    rw [G.gacBelow_eq hG w σ hσ g _ z, ite_self, zero_add, EventGameForm.moveLawAt,
      FinDist.expect_reweight, parSG_rel_eq]
    apply FinDist.expect_congr
    intro p hp h0
    obtain ⟨hsrc, hmv, -⟩ := G.moveLaw_charges hσ ⟨p.2, hp, h0⟩
    simp only [smul_eq_mul]
    cases hwp : G.wp p.1.e p.1.y
    · have hh : G.hit g p.1 = false := by simp [EventGameForm.hit, hwp]
      have hr : G.rank p.1.dst < n := hz ▸ hsrc ▸ hG p.1 hmv
      rw [hw₀ _ hmv hwp, hh]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih _ hr _ rfl, hts _ hmv hwp, hsrc, parSG_rel_sub G hG hσ hev hmv hwp]
      simp [parSGEv, hwp]
    · rw [hw₁ _ hmv hwp, hev.land_time _ hmv hwp, hsrc]
      simp [parSGEv, hwp, EventGameForm.hit, EventGameForm.gac]

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **The capability of a state is its value relative to its own time**, or 1 in the goal (as
`parSG_gacBelow_eq_rel`).

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (of event times)
* `G`: the game form
* `hG`: the rank law of `G`
* `w`: the weight of every move of the capability
* `σ`: the state policy
* `hσ`: it charges menu actions only
* `g`: the reach goal
* `χ`: the factor of a duration
* `t`, `τ`: the times and the event times
* `hev`: they are event times of `G`
* `hts`: a sub-move keeps the time
* `hw₁`: the weight of a waypoint move is `χ (t dst - t src)`
* `hw₀`: the weight of a sub-move is 1
* `z`: the state

The result is `G.gac w σ g 0 z = if g z then 1 else parSGRel G w σ g χ τ z (t z)`. -/
theorem parSG_gac_eq_rel (hG : G.RankLaw) (hσ : σ.OnMenu G) (hev : G.EventTimes t τ)
    (hts : ∀ m, G.IsMove m → G.wp m.e m.y = false → t m.dst = t m.src)
    (hw₁ : ∀ m, G.IsMove m → G.wp m.e m.y = true → w m = χ (t m.dst - t m.src))
    (hw₀ : ∀ m, G.IsMove m → G.wp m.e m.y = false → w m = 1) (z : X) :
    G.gac w σ g (fun _ => 0) z = if g z then 1 else parSGRel G w σ g χ τ z (t z) := by
  unfold EventGameForm.gac
  rw [parSG_gacBelow_eq_rel G hG hσ hev hts hw₁ hw₀ z]

/-- **The capability below a state is at most 1**, for weights in `[0, 1]`.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered
  field
* `[WaitWF D]`: the well-formed laws of waiting times
* `G`: the game form
* `hG`: it is well formed
* `w`: the weight of every move
* `σ`: the state policy
* `hσ`: it is a policy at the draws
* `hw`: every weight of a move lies in `[0, 1]`
* `g`: the reach goal
* `z`: the state, bound in the result

The result is `G.gacBelow w σ g 0 z ≤ 1` at every state `z`. -/
theorem parSG_gacBelow_le_one (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (hw : G.UnitWeight w) :
    ∀ z, G.gacBelow w σ g (fun _ => 0) z ≤ 1 := by
  intro z
  induction hz : G.rank z using Nat.strong_induction_on generalizing z with
  | _ n ih =>
    rw [G.gacBelow_eq hG.rank_lt w σ hσ.onMenu g _ z, ite_self, zero_add, EventGameForm.moveLawAt,
      FinDist.expect_reweight]
    refine parSG_expect_le_one (G.moveLaw_isSubProb hG hσ z) fun m hm => ?_
    obtain ⟨hsrc, hmv, -⟩ := G.moveLaw_charges hσ.onMenu hm
    have hwm := hw m hmv
    have hv : (if G.hit g m then 1 else G.gacBelow w σ g (fun _ => 0) m.dst) ≤ 1 := by
      split_ifs
      · exact le_rfl
      · exact ih _ (hz ▸ hsrc ▸ hG.rank_lt m hmv) _ rfl
    have hv0 : 0 ≤ (if G.hit g m then 1 else G.gacBelow w σ g (fun _ => 0) m.dst) := by
      split_ifs
      · exact zero_le_one
      · exact EventGameForm.gacBelow_nonneg hG hσ hw (fun _ => le_rfl) _
    simp only [smul_eq_mul]
    nlinarith

/-- **The capability is in `[0, 1]`**, for weights in `[0, 1]`.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered
  field
* `[WaitWF D]`: the well-formed laws of waiting times
* `G`: the game form
* `hG`: it is well formed
* `w`: the weight of every move
* `σ`: the state policy
* `hσ`: it is a policy at the draws
* `hw`: every weight of a move lies in `[0, 1]`
* `g`: the reach goal
* `z`: the state

The result is `0 ≤ G.gac w σ g 0 z ≤ 1`. -/
theorem parSG_gac_mem (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (hw : G.UnitWeight w) (z : X) :
    0 ≤ G.gac w σ g (fun _ => 0) z ∧ G.gac w σ g (fun _ => 0) z ≤ 1 := by
  refine ⟨EventGameForm.gac_nonneg hG hσ hw z, ?_⟩
  unfold EventGameForm.gac
  split_ifs
  · exact le_rfl
  · exact parSG_gacBelow_le_one G hG hσ hw z

/-- **The value inside an event and the value of a move are in `[0, 1]`**, for weights of the
capability in `[0, 1]`.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered
  field
* `[WaitWF D]`: the well-formed laws of waiting times
* `G`: the game form
* `hG`: it is well formed
* `w`: the weight of every move of the capability
* `σ`: the state policy
* `hσ`: it is a policy at the draws
* `hw`: every weight of a move lies in `[0, 1]`
* `g`: the reach goal
* `z`: the state, bound in the result

The result is `0 ≤ parSGMid G w σ g z ≤ 1` at every state `z`. -/
theorem parSG_mid_mem (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (hw : G.UnitWeight w) :
    ∀ z, 0 ≤ parSGMid G w σ g z ∧ parSGMid G w σ g z ≤ 1 := by
  intro z
  induction hz : G.rank z using Nat.strong_induction_on generalizing z with
  | _ n ih =>
    rw [parSG_mid_eq G hG.rank_lt hσ.onMenu]
    have hm : ∀ m, (G.moveLaw σ z).Charges m →
        0 ≤ parSGEv G w σ g m ∧ parSGEv G w σ g m ≤ 1 := by
      intro m hm
      obtain ⟨hsrc, hmv, -⟩ := G.moveLaw_charges hσ.onMenu hm
      unfold parSGEv
      split_ifs
      · exact parSG_gac_mem G hG hσ hw _
      · exact ih _ (hz ▸ hsrc ▸ hG.rank_lt m hmv) _ rfl
    exact ⟨parSG_expect_nonneg (G.moveLaw_isSubProb hG hσ z).1 fun m h => (hm m h).1,
      parSG_expect_le_one (G.moveLaw_isSubProb hG hσ z) fun m h => (hm m h).2⟩

/-- **The value of a move relative to its event time is in `[0, 1]`**, for weights of the
capability in `[0, 1]`.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered
  field
* `[WaitWF D]`: the well-formed laws of waiting times
* `G`: the game form
* `hG`: it is well formed
* `w`: the weight of every move of the capability
* `σ`: the state policy
* `hσ`: it is a policy at the draws
* `hw`: every weight of a move lies in `[0, 1]`
* `g`: the reach goal
* `m`: the move

The result is `0 ≤ parSGEv G w σ g m ≤ 1`. -/
theorem parSG_ev_mem (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (hw : G.UnitWeight w)
    (m : Move S X) : 0 ≤ parSGEv G w σ g m ∧ parSGEv G w σ g m ≤ 1 := by
  unfold parSGEv
  split_ifs
  · exact parSG_gac_mem G hG hσ hw _
  · exact parSG_mid_mem G hG hσ hw _

/-- **The value of a charged draw relative to a time is in `[0, 1]`**, when the time is not after
the event time of the draw and the factor of a duration that is not negative is in `[0, 1]`.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered
  field
* `[WaitWF D]`: the well-formed laws of waiting times
* `G`: the game form
* `hG`: it is well formed
* `w`: the weight of every move of the capability
* `σ`: the state policy
* `hσ`: it is a policy at the draws
* `hw`: every weight of a move lies in `[0, 1]`
* `g`: the reach goal
* `χ`: the factor of a duration
* `hχ`: `0 ≤ χ d ≤ 1` for `d ≥ 0`
* `τ`: the event times
* `z`: the source state
* `p`: the draw
* `hp`: `G.pre z` charges `p`
* `s`: the time of reference
* `hs`: `s ≤ τ p.2`

The result is `0 ≤ parSGDrawRel G w σ g χ τ z p s ≤ 1`. -/
theorem parSG_drawRel_mem (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (hw : G.UnitWeight w)
    (hχ : ∀ d, 0 ≤ d → 0 ≤ χ d ∧ χ d ≤ 1) {z : X} {p : S.E × X} (hp : (G.pre z).Charges p)
    {s : K} (hs : s ≤ τ p.2) :
    0 ≤ parSGDrawRel G w σ g χ τ z p s ∧ parSGDrawRel G w σ g χ τ z p s ≤ 1 := by
  have hd := parSG_drawLaw_isProb G hG hσ hp
  have hm : ∀ m, (parSGDrawLaw G σ z p).Charges m →
      0 ≤ χ (τ m.y - s) * parSGEv G w σ g m ∧ χ (τ m.y - s) * parSGEv G w σ g m ≤ 1 := by
    intro m hm
    obtain ⟨-, -, hy, -⟩ := parSG_drawLaw_charges G hσ.onMenu hp hm
    have hc := hχ (τ m.y - s) (by rw [hy]; linarith)
    have he := parSG_ev_mem G hG hσ hw (g := g) m
    exact ⟨mul_nonneg hc.1 he.1, by nlinarith⟩
  exact ⟨parSG_expect_nonneg hd.1 fun m h => (hm m h).1,
    parSG_expect_le_one hd.isSubProb fun m h => (hm m h).2⟩

/-- **The value of a state relative to a time is in `[0, 1]`**, when the time is not after the
event time of any charged draw and the factor of a duration that is not negative is in `[0, 1]`.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered
  field
* `[WaitWF D]`: the well-formed laws of waiting times
* `G`: the game form
* `hG`: it is well formed
* `w`: the weight of every move of the capability
* `σ`: the state policy
* `hσ`: it is a policy at the draws
* `hw`: every weight of a move lies in `[0, 1]`
* `g`: the reach goal
* `χ`: the factor of a duration
* `hχ`: `0 ≤ χ d ≤ 1` for `d ≥ 0`
* `τ`: the event times
* `z`: the state
* `s`: the time of reference
* `hs`: `s ≤ τ p.2` for every draw `p` that `G.pre z` charges

The result is `0 ≤ parSGRel G w σ g χ τ z s ≤ 1`. -/
theorem parSG_rel_mem (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (hw : G.UnitWeight w)
    (hχ : ∀ d, 0 ≤ d → 0 ≤ χ d ∧ χ d ≤ 1) {z : X} {s : K}
    (hs : ∀ p, (G.pre z).Charges p → s ≤ τ p.2) :
    0 ≤ parSGRel G w σ g χ τ z s ∧ parSGRel G w σ g χ τ z s ≤ 1 :=
  ⟨parSG_expect_nonneg (G.pre_isSubProb hG z).1 fun p h =>
      (parSG_drawRel_mem G hG hσ hw hχ h (hs p h)).1,
    parSG_expect_le_one (G.pre_isSubProb hG z) fun p h =>
      (parSG_drawRel_mem G hG hσ hw hχ h (hs p h)).2⟩

omit [WaitWF D] in
/-- **A later time of reference for a draw**: the value relative to `s` is the factor from `s` to
`s'` times the value relative to `s'`, for `s ≤ s' ≤ τ p.2` and a multiplicative factor.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered
  field
* `G`: the game form
* `w`: the weight of every move of the capability
* `σ`: the state policy
* `hσ`: it charges menu actions only
* `g`: the reach goal
* `χ`: the factor of a duration
* `hχmul`: `χ (a + b) = χ a * χ b` for `a, b ≥ 0`
* `τ`: the event times
* `z`: the source state
* `p`: the draw
* `hp`: `G.pre z` charges `p`
* `s`, `s'`: the two times of reference
* `h₁`: `s ≤ s'`
* `h₂`: `s' ≤ τ p.2`

The result is `parSGDrawRel … z p s = χ (s' - s) * parSGDrawRel … z p s'`. -/
theorem parSG_drawRel_shift (hσ : σ.OnMenu G)
    (hχmul : ∀ a b, 0 ≤ a → 0 ≤ b → χ (a + b) = χ a * χ b) {z : X} {p : S.E × X}
    (hp : (G.pre z).Charges p) {s s' : K} (h₁ : s ≤ s') (h₂ : s' ≤ τ p.2) :
    parSGDrawRel G w σ g χ τ z p s = χ (s' - s) * parSGDrawRel G w σ g χ τ z p s' := by
  unfold parSGDrawRel
  rw [← parSG_expect_mul_left]
  apply FinDist.expect_congr
  intro m hm h0
  obtain ⟨-, -, hy, -⟩ := parSG_drawLaw_charges G hσ hp ⟨m.2, hm, h0⟩
  have h := hχmul (τ m.1.y - s') (s' - s) (by rw [hy]; linarith) (by linarith)
  rw [show τ m.1.y - s' + (s' - s) = τ m.1.y - s by ring] at h
  rw [h]
  ring

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **A later time of reference for a draw, with one multiplicativity equation**: as
`parSG_drawRel_shift`, but the multiplicativity law is required only for the two durations that
occur in the displayed shift.

* `S`: the signature
* `X`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the scalars, a linearly ordered field
* `G`, `w`, `σ`, `g`, `χ`, `τ`: the component data
* `hσ`: the policy charges menu actions only
* `z`, `p`: the source state and draw
* `s`, `s'`: the two times of reference
* `hχmul`: `χ ((τ p.2 - s') + (s' - s))` splits into the two displayed factors
* `hp`: the draw is charged at `z`
* `h₁`: `s ≤ s'`
* `h₂`: `s' ≤ τ p.2`

The result is the same shift equation as `parSG_drawRel_shift`. -/
theorem parSG_drawRel_shift_at (hσ : σ.OnMenu G) {z : X} {p : S.E × X} {s s' : K}
    (hχmul : χ (τ p.2 - s' + (s' - s)) = χ (τ p.2 - s') * χ (s' - s))
    (hp : (G.pre z).Charges p) (h₁ : s ≤ s') (h₂ : s' ≤ τ p.2) :
    parSGDrawRel G w σ g χ τ z p s = χ (s' - s) * parSGDrawRel G w σ g χ τ z p s' := by
  have _h₁₂ : s ≤ τ p.2 := h₁.trans h₂
  unfold parSGDrawRel
  rw [← parSG_expect_mul_left]
  apply FinDist.expect_congr
  intro m hm h0
  obtain ⟨-, -, hy, -⟩ := parSG_drawLaw_charges G hσ hp ⟨m.2, hm, h0⟩
  rw [hy]
  have h := hχmul
  rw [show τ p.2 - s' + (s' - s) = τ p.2 - s by ring] at h
  rw [h]
  ring

omit [WaitWF D] in
/-- **A later time of reference for a state**: the value relative to `s` is the factor from `s` to
`s'` times the value relative to `s'`, for `s ≤ s'` not after the event time of any charged draw.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered
  field
* `G`: the game form
* `w`: the weight of every move of the capability
* `σ`: the state policy
* `hσ`: it charges menu actions only
* `g`: the reach goal
* `χ`: the factor of a duration
* `hχmul`: `χ (a + b) = χ a * χ b` for `a, b ≥ 0`
* `τ`: the event times
* `z`: the state
* `s`, `s'`: the two times of reference
* `h₁`: `s ≤ s'`
* `h₂`: `s' ≤ τ p.2` for every draw `p` that `G.pre z` charges

The result is `parSGRel … z s = χ (s' - s) * parSGRel … z s'`. -/
theorem parSG_rel_shift (hσ : σ.OnMenu G)
    (hχmul : ∀ a b, 0 ≤ a → 0 ≤ b → χ (a + b) = χ a * χ b) {z : X} {s s' : K} (h₁ : s ≤ s')
    (h₂ : ∀ p, (G.pre z).Charges p → s' ≤ τ p.2) :
    parSGRel G w σ g χ τ z s = χ (s' - s) * parSGRel G w σ g χ τ z s' := by
  unfold parSGRel
  rw [← parSG_expect_mul_left]
  apply FinDist.expect_congr
  intro p hp h0
  exact parSG_drawRel_shift G hσ hχmul ⟨p.2, hp, h0⟩ h₁ (h₂ _ ⟨p.2, hp, h0⟩)

end Values

/-! ### A function below the capability -/

section Below

variable {S : GameSig} {X K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [WaitWF D] (G : EventGameForm S X K D)

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
open Classical in
/-- **A function restricted to an invariant**: its value on the states of the invariant, 0
elsewhere.

* `X`, `K`: the states and the scalars
* `[Field K]`: the scalars, a field (its 0)
* `Inv`: the invariant
* `V`: the function
* `y`: the state

The result is `V y` if `Inv y`, else 0. -/
noncomputable def parSGRestr (Inv : X → Prop) (V : X → K) (y : X) : K :=
  if Inv y then V y else 0

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
/-- **On the invariant the restriction is the function.**

* `X`, `K`: the states and the scalars
* `[Field K]`: the scalars, a field
* `Inv`: the invariant
* `V`: the function
* `y`: the state
* `h`: `Inv y`

The result is `parSGRestr Inv V y = V y`. -/
theorem parSG_restr_of {Inv : X → Prop} {V : X → K} {y : X} (h : Inv y) :
    parSGRestr Inv V y = V y := by
  classical
  unfold parSGRestr
  simp [h]

omit [IsStrictOrderedRing K] in
/-- **The restriction of a function that is not negative on the invariant** is not negative.

* `X`, `K`: the states and the scalars
* `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `Inv`: the invariant
* `V`: the function
* `h`: `0 ≤ V y` at every state `y` of the invariant
* `y`: the state

The result is `0 ≤ parSGRestr Inv V y`. -/
theorem parSG_restr_nonneg {Inv : X → Prop} {V : X → K} (h : ∀ y, Inv y → 0 ≤ V y) (y : X) :
    0 ≤ parSGRestr Inv V y := by
  classical
  unfold parSGRestr
  split_ifs with hy
  · exact h y hy
  · exact le_rfl

/-- **A function that the one-step operator does not lower lies below the capability**: if at
every state of an invariant `V` is at most the expectation over the moves of the weight times 1 at
a hit and times `V` restricted to the invariant at the landing otherwise, then `V` is at most the
capability below every state of the invariant.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered
  field
* `[WaitWF D]`: the well-formed laws of waiting times
* `G`: the game form
* `hG`: it is well formed
* `w`: the weight of every move
* `σ`: the state policy
* `hσ`: it is a policy at the draws
* `hw`: every weight of a move lies in `[0, 1]`
* `g`: the reach goal
* `Inv`: the invariant
* `V`: the function
* `hstep`: the one-step inequality at the states of the invariant
* `x`: the state, bound in the result

The result is `V x ≤ G.gacBelow w σ g 0 x` at every state `x` of the invariant. -/
theorem parSG_le_gacBelow (hG : G.WF) {w : Move S X → K} {σ : StatePolicy S X K}
    (hσ : σ.IsPolicyAtDraws G) (hw : G.UnitWeight w) (g : X → Bool) (Inv : X → Prop)
    (V : X → K)
    (hstep : ∀ x, Inv x → V x ≤ (G.moveLaw σ x).expect fun m =>
      w m * (if G.hit g m then 1 else parSGRestr Inv V m.dst)) :
    ∀ x, Inv x → V x ≤ G.gacBelow w σ g (fun _ => 0) x := by
  classical
  intro x
  induction hx : G.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro hI
    rw [G.gacBelow_eq hG.rank_lt w σ hσ.onMenu g _ x, ite_self, zero_add, EventGameForm.moveLawAt,
      FinDist.expect_reweight]
    simp only [smul_eq_mul]
    refine (hstep x hI).trans (parSG_expect_le (G.moveLaw_isSubProb hG hσ x).1 fun m hm => ?_)
    obtain ⟨hsrc, hmv, -⟩ := G.moveLaw_charges hσ.onMenu hm
    refine mul_le_mul_of_nonneg_left ?_ (hw m hmv).1
    split_ifs
    · exact le_rfl
    · unfold parSGRestr
      split_ifs with hI'
      · exact ih _ (hx ▸ hsrc ▸ hG.rank_lt m hmv) _ rfl hI'
      · exact EventGameForm.gacBelow_nonneg hG hσ hw (fun _ => le_rfl) _

end Below

end SafeAgents

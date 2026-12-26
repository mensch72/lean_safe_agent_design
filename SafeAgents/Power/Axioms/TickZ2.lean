import SafeAgents.Power.Axioms.TickZ2Product

/-!
# (I7-Z) against (I5a) and against formula (2) on the Tick domain

The axiom (I7-Z) as read on the Tick domain (`AxiomI7Z`: the individual power adds up on a race
product with a component decided at once) asks for no condition on the two components beyond the
admissibility of the product.  It then contradicts every dependence of the individual power on the
capabilities (wave 12, task S3TC; point 2 of its notes).

**The products.**  The second component has one goal that contains every state, so its capability
is 1, and an event of duration 0 that ends by a move inside the event at a terminal state.  In the
race product this event comes first and the product stops inside it, at a terminal state: the first
component, whose event has the duration 1, never moves (`Z2Gadget.cut_gacBelow`).  A goal of the
first component that does not hold already has the capability 0 in the product, whatever its
capability in the component.  The product is admissible at all its start states, since the pair of
the goals that contain every state holds everywhere.

**The contradiction.**  The first component has the capabilities `G (a p)`, `G (a q)`, `G 1`, where
the human may be given any probabilities `p`, `q` of a success; the product has `G 0`, `G 0`,
`G 1`.  If the power is a function of the list of capabilities, (I7-Z) makes the power at
`G (a p)`, `G (a q)`, `G 1` the same for all `p`, `q` (`Z2Gadget.ipAt_const`).  This contradicts
(I5a) (`not_axiomI7Z_of_axiomI5aTick`) and formula (2) (`not_axiomI7Z_of_logPowTick`).

The capability enters through the form `C = G (E a^τ)` at the start states of the admissible
situations, `τ` the hitting time and `G` continuous and strictly increasing on `[0, 1]` with
`G 0 = 0` (`Z2Gadget.MeanForm`): the power form `TickGACPowForm` is `G q = q^s`, and the level C
with the steps read at the end of the event gives such a `G` (`LevelCEndPow.tick_capv_eq`).
-/

namespace SafeAgents

namespace Z2Gadget

open Set

variable {n : ℕ}

/-! ### The capabilities of a component -/

/-- The discount weight of the moves of a component whose event ends by a waypoint move.

* `a`: the factor per tick (implicit)
* `ha`: `0 < a`
* `d`: the duration of the event, 0 or 1 units (a natural number)
* `μ`: the move

The result is that the weight is `a ^ d`. -/
theorem weight_eq {a : ℝ} (ha : 0 < a) (d : ℕ) (μ : Move sig St) :
    levelCEndWeight (-Real.log a) (world d true) μ = a ^ d := by
  show WaitLaw.discount _ _ (WaitLaw.fixed (((d : ℕ) : ℤ) : ℝ)) = a ^ d
  rw [levelCEnd_discount_fixed]
  simp [expFactor, Real.exp_mul, Real.exp_log ha]

/-- **A component is admissible** if one of its goals contains every state.

* `n`: the number of goals (implicit)
* `d`: the duration of the event (implicit)
* `hd`: it is 0 or 1
* `w`: whether the event ends by a waypoint move (implicit)
* `hw`: the duration is 0 if it does not
* `T`: the targets of the goals (implicit)
* `p`: the probabilities of a success (implicit)
* `hp`: they lie in `[0, 1]`
* `g`: the goal (implicit)
* `hg`: it contains every state

The result is that the component is admissible. -/
theorem sit_adm {d : ℤ} (hd : d = 0 ∨ d = 1) {w : Bool} (hw : w = false → d = 0)
    {T : Fin n → St → Bool} {p : Fin n → ℝ} (hp : ∀ g, p g ∈ Icc (0 : ℝ) 1) {g : Fin n}
    (hg : ∀ x, T g x = true) : (sit d w T p).Adm := by
  refine ⟨isTick hd hw T hp, isPolicy d w T p, fun h _ x _ => ⟨g, List.mem_finRange _, ?_⟩⟩
  show 0 < (if T g x = true then (1 : ℝ) else _)
  rw [ite_eq_left (hg x)]
  exact one_pos

/-- **The mean discount of the hitting time in a component**, at `start`: 1 for a goal that holds
there, otherwise `a^d` times the probability of landing in the goal.

* `n`: the number of goals (implicit)
* `a`: the factor per tick (implicit)
* `ha`: `0 < a`
* `d`: the duration of the event (a natural number)
* `T`: the targets of the goals (implicit)
* `p`: the probabilities of a success (implicit)
* `hA`: the component is admissible
* `g`: the goal

The result is the formula. -/
theorem tickDisc_sit {a : ℝ} (ha : 0 < a) (d : ℕ) {T : Fin n → St → Bool} {p : Fin n → ℝ}
    (hA : (sit d true T p).Adm) (g : Fin n) :
    LevelCEndPow.tickDisc a (sit d true T p) Mv.human g St.start =
      if T g St.start then 1 else
        a ^ d * (p g * (if T g St.hit then 1 else 0) +
          (1 - p g) * (if T g St.miss then 1 else 0)) := by
  rw [tickDisc_eq_gac ha hA ⟨List.mem_singleton.2 rfl, List.mem_finRange _⟩ (by simp)]
  exact gac_start d (weight_eq ha d) (fun _ _ => rfl) (T g)

/-- **The mean discount of the hitting time in the product that is cut inside the event**, at the
pair of the start states: 1 for a pair of goals that holds there, and 0 for every other pair.

* `n`, `m`: the numbers of goals of the two components (implicit)
* `a`: the factor per tick (implicit)
* `ha`: `0 < a`
* `T₁`, `p₁`, `T₂`, `p₂`: the data of `par` (implicit)
* `hp₁`, `hp₂`: the probabilities of a success lie in `[0, 1]`
* `hA`: the product is admissible
* `g`: the pair of goals

The result is the formula. -/
theorem tickDisc_cut {m : ℕ} {a : ℝ} (ha : 0 < a) {T₁ : Fin n → St → Bool} {p₁ : Fin n → ℝ}
    (hp₁ : ∀ g, p₁ g ∈ Icc (0 : ℝ) 1) {T₂ : Fin m → St → Bool} {p₂ : Fin m → ℝ}
    (hp₂ : ∀ g, p₂ g ∈ Icc (0 : ℝ) 1) (hA : (par false T₁ p₁ T₂ p₂).Adm) (g : Fin n × Fin m) :
    LevelCEndPow.tickDisc a (par false T₁ p₁ T₂ p₂) Mv.human g (St.start, St.start, .fresh) =
      if (T₁ g.1 St.start && T₂ g.2 St.start) = true then 1 else 0 := by
  have hg := par_isGoal false T₁ p₁ T₂ p₂ g
  refine (tickDisc_eq_gac ha hA hg (x := (St.start, St.start, .fresh)) rfl).trans ?_
  have h0 := cut_gacBelow T₁ hp₁ T₂ hp₂
    (levelCEndWeight (-Real.log a) (par false T₁ p₁ T₂ p₂).W) _
    (TickSit.levelCEnd_goal hA hg (St.start, St.start, .fresh)).2.2.onMenu
    ((par false T₁ p₁ T₂ p₂).target Mv.human g)
  exact congrArg (fun v : ℝ => if (T₁ g.1 St.start && T₂ g.2 St.start) = true then 1 else v) h0

/-! ### The two components and their product -/

/-- **The targets of the first component**: two goals `{hit}` and the goal that contains every
state.

It has no parameters; the result maps a goal to its target. -/
def cutT : Fin 3 → St → Bool :=
  ![fun x => decide (x = St.hit), fun x => decide (x = St.hit), fun _ => true]

/-- **The target of the second component**: its one goal contains every state.

It has no parameters; the result maps the goal to its target. -/
def allT : Fin 1 → St → Bool := fun _ _ => true

/-- The probabilities of a success in the first component lie in `[0, 1]`.

* `g`: one of three
* `p`, `q`: the probabilities for the two goals `{hit}` (implicit)
* `hp`, `hq`: they lie in `[0, 1]`

The result is the bound for the three goals. -/
theorem cutP_mem {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) (g : Fin 3) :
    (![p, q, 0] : Fin 3 → ℝ) g ∈ Icc (0 : ℝ) 1 := by
  fin_cases g
  · exact hp
  · exact hq
  · exact ⟨le_rfl, zero_le_one⟩

/-- **(I7-Z) makes the power of three capabilities constant**: if the capability has the form
`G (E a^τ)` and the power is a function of the list of capabilities, then under (I7-Z) the power at
the capabilities `G (a p)`, `G (a q)`, `G 1` is the same for all probabilities `p`, `q`.

* `C`: the capability object (implicit)
* `I`: the individual power (implicit)
* `G`: the function of the mean discount (implicit)
* `a`: the factor per tick (implicit)
* `ha`: `0 < a`
* `hform`: `C = G (E a^τ)` at every start state of every admissible situation, for the goals of
  the counted humans
* `hfun`: the power is a function of the list of capabilities
* `h7`: (I7-Z) on the Tick domain
* `p`, `q`, `p'`, `q'`: the probabilities (implicit)
* `hp`, `hq`, `hp'`, `hq'`: they lie in `[0, 1]`

The result is a value `v` that is realised as the power at both lists. -/
theorem ipAt_const {C : GACObject ℝ} {I : IPObject ℝ} {G : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hform : ∀ (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true → σ.capv C h g x = G (LevelCEndPow.tickDisc a σ h g x))
    (hfun : ∀ m v v', TickIPAt C I m v → TickIPAt C I m v' → v = v') (h7 : AxiomI7Z I)
    {p q p' q' : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) (hp' : p' ∈ Icc (0 : ℝ) 1)
    (hq' : q' ∈ Icc (0 : ℝ) 1) :
    ∃ v, TickIPAt C I {G (a * p), G (a * q), G 1} v ∧
      TickIPAt C I {G (a * p'), G (a * q'), G 1} v := by
  have h0 : ∀ g : Fin 1, (0 : ℝ) ∈ Icc (0 : ℝ) 1 := fun _ => ⟨le_rfl, zero_le_one⟩
  have hA₂ : (sit 0 false allT fun _ => 0).Adm :=
    sit_adm (T := allT) (Or.inl rfl) (fun _ => rfl) h0 (g := 0) fun _ => rfl
  -- the first component and the product, for given probabilities
  have key : ∀ {p q : ℝ}, p ∈ Icc (0 : ℝ) 1 → q ∈ Icc (0 : ℝ) 1 → ∃ v V,
      TickIPAt C I {G (a * p), G (a * q), G 1} v ∧ TickIPAt C I {G 0, G 0, G 1} V ∧
        V = v + (sit 0 false allT fun _ => 0).ipv I Mv.human St.start := by
    intro p q hp hq
    have hP := cutP_mem hp hq
    have hA₁ : (sit 1 true cutT ![p, q, 0]).Adm :=
      sit_adm (w := true) (T := cutT) (Or.inr rfl) nofun hP (g := 2) fun _ => rfl
    have hA : (par false cutT ![p, q, 0] allT fun _ => 0).Adm :=
      par_adm false hP h0 (g₁ := 2) (fun _ => rfl) (g₂ := 0) fun _ => rfl
    refine ⟨(sit 1 true cutT ![p, q, 0]).ipv I Mv.human St.start,
      (par false cutT ![p, q, 0] allT fun _ => 0).ipv I Mv.human (St.start, St.start, .fresh),
      ⟨_, Mv.human, St.start, List.finRange 3, _, _, hA₁, List.mem_singleton.2 rfl, rfl,
        List.nodup_finRange 3, rfl, ?_, rfl⟩,
      ⟨_, Mv.human, (St.start, St.start, .fresh), _, _, _, hA, List.mem_singleton.2 rfl,
        par_goals _ _ _ _ _ _, (List.nodup_finRange 3).product (List.nodup_finRange 1), rfl,
        ?_, rfl⟩, ?_⟩
    · have hc : ∀ g : Fin 3, (sit 1 true cutT ![p, q, 0]).capv C Mv.human g St.start =
          (![G (a * p), G (a * q), G 1] : Fin 3 → ℝ) g := fun g =>
        (hform (sit 1 true cutT ![p, q, 0]) Mv.human g St.start hA₁
          ⟨List.mem_singleton.2 rfl, List.mem_finRange _⟩ rfl).trans
          ((congrArg G (tickDisc_sit ha 1 hA₁ g)).trans (by fin_cases g <;> simp [cutT]))
      exact congrArg (fun l : List ℝ => (l : Multiset ℝ))
        (List.map_congr_left (l := List.finRange 3) fun g _ => hc g)
    · have hc : ∀ g : Fin 3 × Fin 1, (par false cutT ![p, q, 0] allT fun _ => 0).capv C Mv.human g
          (St.start, St.start, .fresh) = (![G 0, G 0, G 1] : Fin 3 → ℝ) g.1 := fun g =>
        (hform (par false cutT ![p, q, 0] allT fun _ => 0) Mv.human g
          (St.start, St.start, .fresh) hA (par_isGoal _ _ _ _ _ g) rfl).trans
          ((congrArg G (tickDisc_cut ha hP h0 hA g)).trans
            (by obtain ⟨g, g'⟩ := g; fin_cases g <;> simp [cutT, allT]))
      exact congrArg (fun l : List ℝ => (l : Multiset ℝ))
        (List.map_congr_left (l := (List.finRange 3).product (List.finRange 1)) fun g _ => hc g)
    · refine h7 (sit 1 true cutT ![p, q, 0]) (sit 0 false allT fun _ => 0) id id Mv.human St.start
        St.start hA₁ hA₂ ⟨hA.1, hA.2.1, fun h hh x hx => ?_⟩ (List.mem_singleton.2 rfl)
        ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, ?_⟩
      · refine hA.2.2 h hh x ?_
        obtain ⟨x₁, x₂, φ⟩ := x
        cases φ <;> first | rfl | simp [parFreshStart, ParPhase.isFresh] at hx
      · intro μ hμ _
        rw [((isMove_iff 0 false μ).1 hμ).2]
        cases μ.a <;> rfl
  obtain ⟨v, V, h1, h2, h3⟩ := key hp hq
  obtain ⟨v', V', h1', h2', h3'⟩ := key hp' hq'
  have : v = v' := by
    have := hfun _ _ _ h2 h2'
    linarith
  exact ⟨v, h1, this ▸ h1'⟩

/-! ### The form of the capability -/

/-- **The capability is a function of the mean discount of the hitting time** (a device of the
proofs): `C = G (E a^τ)` at the start states of the admissible situations of the Tick domain, for
the goals of the counted humans, with `0 < a < 1` and `G` continuous and strictly increasing on
`[0, 1]` with `G 0 = 0`.

* `C`: the capability object

The result is the proposition that such a `G` and `a` exist. -/
def MeanForm (C : GACObject ℝ) : Prop :=
  ∃ (G : ℝ → ℝ) (a : ℝ), 0 < a ∧ a < 1 ∧ ContinuousOn G (Icc 0 1) ∧ StrictMonoOn G (Icc 0 1) ∧
    G 0 = 0 ∧ ∀ (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true → σ.capv C h g x = G (LevelCEndPow.tickDisc a σ h g x)

/-- The power form gives the mean form, with `G q = q ^ s`.

* `C`: the capability object (implicit)
* `hC`: it has the form `TickGACPowForm`

The result is the mean form of `C`. -/
theorem meanForm_of_powForm {C : GACObject ℝ} (hC : TickGACPowForm C) : MeanForm C := by
  obtain ⟨s, a, hs, ha, ha1, h⟩ := hC
  exact ⟨fun q => q ^ s, a, ha, ha1, (Real.continuous_rpow_const hs.le).continuousOn,
    fun x hx _ _ hxy => Real.rpow_lt_rpow hx.1 hxy hs, Real.zero_rpow hs.ne', h⟩

/-- The axioms of the level C with the steps read at the end of the event give the mean form
(`LevelCEndPow.tick_capv_eq`).

* `C`: the capability object (implicit)
* `h1`: (C1c) on the Tick domain
* `h2`: (C2a) on the Tick domain
* `h3`: (C3-t) on the Tick domain
* `h4`: (C4-t) with the steps read at the end of the event
* `h5`: (C5a) with the steps read at the end of the event

The result is the mean form of `C`. -/
theorem meanForm_of_axioms {C : GACObject ℝ} (h1 : AxiomC1cTick C) (h2 : AxiomC2aTick C)
    (h3 : AxiomC3t C) (h4 : AxiomC4tEnd C) (h5 : AxiomC5aTickEnd C) : MeanForm C := by
  obtain ⟨a, ha, ha1, hc⟩ := LevelCEndPow.tick_capv_eq h1 h2 h3 h4 h5
  exact ⟨_, a, ha, ha1, TickFirstGAC.lawCap_continuousOn h1 h2 h3 h5,
    fun _ hq _ hq' hlt => TickFirstGAC.lawCap_lt h1 h2 h3 h5 0 hq hq' hlt,
    TickFirstGAC.lawCap_zero h1 h2 0, fun σ h g x hA hg hx => (hc σ h g x hA hg hx).2⟩

end Z2Gadget

/-! ### The contradictions -/

open Set in
/-- **(I7-Z) contradicts (I5a) on the Tick domain**: no individual power that is a function of the
list of capabilities meets both, for a capability of the mean form.  By (I7-Z) the power at the
capabilities `G (a p)`, `G (a q)`, `G 1` is the same for all probabilities `p`, `q`
(`Z2Gadget.ipAt_const`); by (I5a) it is greater at `G 0`, `G a`, `G 1` than at two capabilities
between `G 0` and `G a` with the same sum.

* `C`: the capability object (implicit)
* `I`: the individual power (implicit)
* `hC`: `C` has the mean form
* `hfun`: the power is a function of the list of capabilities
* `h5`: (I5a) on the Tick domain

The result is that `I` does not meet (I7-Z). -/
theorem not_axiomI7Z_of_axiomI5aTick {C : GACObject ℝ} {I : IPObject ℝ} (hC : Z2Gadget.MeanForm C)
    (hfun : ∀ m v v', TickIPAt C I m v → TickIPAt C I m v' → v = v') (h5 : AxiomI5aTick C I) :
    ¬ AxiomI7Z I := by
  intro h7
  obtain ⟨G, a, ha, ha1, hGc, hGm, -, hform⟩ := hC
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hD : G 0 < G a := hGm h0m ⟨ha.le, ha1.le⟩ ha
  have hcont : ContinuousOn (fun p => G (a * p)) (Icc 0 1) :=
    hGc.comp (by fun_prop) fun p hp => ⟨mul_nonneg ha.le hp.1,
      (mul_le_of_le_one_right ha.le hp.2).trans ha1.le⟩
  have hiv : Icc (G (a * 0)) (G (a * 1)) ⊆ (fun p => G (a * p)) '' Icc 0 1 :=
    intermediate_value_Icc zero_le_one hcont
  rw [mul_zero, mul_one] at hiv
  obtain ⟨p, hp, hpv⟩ := hiv (show G 0 + (G a - G 0) / 3 ∈ Icc (G 0) (G a) from
    ⟨by linarith, by linarith⟩)
  obtain ⟨q, hq, hqv⟩ := hiv (show G 0 + 2 * (G a - G 0) / 3 ∈ Icc (G 0) (G a) from
    ⟨by linarith, by linarith⟩)
  obtain ⟨v, h1, h2⟩ := Z2Gadget.ipAt_const ha hform hfun h7 hp hq h0m h1m
  simp only at hpv hqv
  rw [hpv, hqv] at h1
  rw [mul_zero, mul_one] at h2
  refine lt_irrefl v (h5 {G 1} (G 0 + (G a - G 0) / 3) (G 0 + 2 * (G a - G 0) / 3)
    ((G a - G 0) / 3) v v (by linarith) (by linarith) h1 ?_)
  rw [show G 0 + (G a - G 0) / 3 - (G a - G 0) / 3 = G 0 by ring,
    show G 0 + 2 * (G a - G 0) / 3 + (G a - G 0) / 3 = G a by ring]
  exact h2

open Set in
/-- **(I7-Z) contradicts formula (2) on the Tick domain**: the individual power `λ ld ∑ C^ζ` with
`λ > 0` and `ζ > 0` does not meet (I7-Z), for a capability of the mean form: by (I7-Z) the power
at the capabilities `G (a p)`, `G (a q)`, `G 1` is the same for all probabilities `p`, `q`
(`Z2Gadget.ipAt_const`), and formula (2) differs at `p = q = 0` and at `p = q = 1`.

* `C`: the capability object (implicit)
* `I`: the individual power (implicit)
* `hC`: `C` has the mean form
* `lam`, `ζ`: the parameters of formula (2) (implicit)
* `hlam`: `0 < lam`
* `hζ`: `0 < ζ`
* `hI`: the individual power is `lam * ld ∑ C^ζ` at every realised list of capabilities

The result is that `I` does not meet (I7-Z). -/
theorem not_axiomI7Z_of_logPowTick {C : GACObject ℝ} {I : IPObject ℝ} (hC : Z2Gadget.MeanForm C)
    {lam ζ : ℝ} (hlam : 0 < lam) (hζ : 0 < ζ) (hI : ∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum) : ¬ AxiomI7Z I := by
  intro h7
  obtain ⟨G, a, ha, ha1, -, hGm, hG0, hform⟩ := hC
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hGa : 0 < G a := hG0 ▸ hGm h0m ⟨ha.le, ha1.le⟩ ha
  have hG1 : 0 < G 1 := hG0 ▸ hGm h0m h1m zero_lt_one
  obtain ⟨v, h1, h2⟩ := Z2Gadget.ipAt_const ha hform
    (fun m v v' hv hv' => (hI m v hv).trans (hI m v' hv').symm) h7 h0m h0m h1m h1m
  have h := (hI _ _ h1).symm.trans (hI _ _ h2)
  simp only [mul_zero, mul_one, hG0, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton,
    Real.zero_rpow hζ.ne', zero_add] at h
  have hlt : Real.logb 2 (G 1 ^ ζ) < Real.logb 2 (G a ^ ζ + (G a ^ ζ + G 1 ^ ζ)) :=
    Real.logb_lt_logb one_lt_two (Real.rpow_pos_of_pos hG1 ζ) (by
      have := Real.rpow_pos_of_pos hGa ζ
      linarith)
  exact absurd h (mul_lt_mul_of_pos_left hlt hlam).ne

end SafeAgents

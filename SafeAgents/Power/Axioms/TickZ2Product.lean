import SafeAgents.Power.Axioms.TickZ2Gadget
import SafeAgents.Models.Domains.Parallel.SemiMarkovProductProof

/-!
# The race product of two situations with one event

The race product of two gadgets of `SafeAgents/Power/Axioms/TickZ2Gadget.lean` along the identity
matching (`Z2Gadget.par`), the first with an event of duration 1 and the second with an event of
duration 0: the products of (I7-Z) and (P8-Z) (wave 12, task S3TC).

* `Z2Gadget.par_isTick`, `Z2Gadget.par_isPolicy`: the product meets the clauses of the Tick
  domain, for every state of the product and not only for the states that a start state reaches.
* `Z2Gadget.par_goals`: its goals are the pairs of goals.
* `Z2Gadget.par_adm`: with a goal of each component that contains every state it is admissible at
  every start state.
* `Z2Gadget.par_first_move`: from the pair of the start states the event of the second component
  comes first.
* `Z2Gadget.cut_gacBelow`: if that event ends by a move inside the event, the product stops there,
  and no goal that does not hold already is reached.
-/

namespace SafeAgents

namespace Z2Gadget

open Set

variable {n m : ℕ}

/-- **The race product of two gadgets**, along the identity matching: the first has an event of
duration 1 that ends by a waypoint move, the second an event of duration 0.

* `n`, `m`: the numbers of goals of the two components (implicit)
* `w`: whether the event of the second component ends by a waypoint move
* `T₁`, `p₁`: the targets of the goals of the first component, and the probabilities of a success
* `T₂`, `p₂`: the same for the second component

The result is the situation over ℝ. -/
@[reducible] noncomputable def par (w : Bool) (T₁ : Fin n → St → Bool) (p₁ : Fin n → ℝ)
    (T₂ : Fin m → St → Bool) (p₂ : Fin m → ℝ) : TickSit ℝ :=
  (sit 1 true T₁ p₁).par (sit 0 w T₂ p₂) id id

/-- The time at every state of the product is 0 or 1.

* `d₁`, `d₂`: the durations of the two events (implicit)
* `h₁`, `h₂`: they are 0 or 1
* `x`: the state of the product

The result is `0 ≤ parTime (time d₁) (time d₂) x ≤ 1`. -/
theorem parTime_mem {d₁ d₂ : ℤ} (h₁ : d₁ = 0 ∨ d₁ = 1) (h₂ : d₂ = 0 ∨ d₂ = 1)
    (x : ParState sig sig St St) :
    0 ≤ parTime (time d₁) (time d₂) x ∧ parTime (time d₁) (time d₂) x ≤ 1 := by
  have key : ∀ {d : ℤ}, d = 0 ∨ d = 1 → ∀ y, 0 ≤ time d y ∧ time d y ≤ 1 := by
    rintro d (rfl | rfl) y <;> cases y <;> simp [time]
  have hmax : ∀ y z, 0 ≤ max (time d₁ y) (time d₂ z) ∧ max (time d₁ y) (time d₂ z) ≤ 1 :=
    fun y z => ⟨le_max_of_le_left (key h₁ y).1, max_le (key h₁ y).2 (key h₂ z).2⟩
  obtain ⟨y, z, φ⟩ := x
  cases φ <;> exact hmax _ _

/-- **The race product of two gadgets meets the clauses of the Tick domain.**

* `n`, `m`: the numbers of goals (implicit)
* `w`: whether the event of the second component ends by a waypoint move
* `T₁`, `T₂`: the targets of the goals
* `p₁`, `p₂`: the probabilities of a success (implicit)
* `hp₁`, `hp₂`: they lie in `[0, 1]`

The result is `IsTick` of the parts of the product. -/
theorem par_isTick (w : Bool) (T₁ : Fin n → St → Bool) {p₁ : Fin n → ℝ}
    (hp₁ : ∀ g, p₁ g ∈ Icc (0 : ℝ) 1) (T₂ : Fin m → St → Bool) {p₂ : Fin m → ℝ}
    (hp₂ : ∀ g, p₂ g ∈ Icc (0 : ℝ) 1) :
    IsTick (par w T₁ p₁ T₂ p₂).W (par w T₁ p₁ T₂ p₂).H (par w T₁ p₁ T₂ p₂).r
      (par w T₁ p₁ T₂ p₂).humans (par w T₁ p₁ T₂ p₂).start (par w T₁ p₁ T₂ p₂).t
      (par w T₁ p₁ T₂ p₂).τ := by
  obtain ⟨h, ht, hu, -⟩ := parA_isTick_reach (μ := id) (κ := id)
    (isTick (w := true) (Or.inr rfl) nofun T₁ hp₁)
    (isTick (w := w) (Or.inl rfl) (fun _ => rfl) T₂ hp₂)
    (GameSig.IsMatching.id sig) (fun _ _ _ => rfl) rfl rfl fun _ => rfl
  exact
    { gameWF := h.gameWF
      dataWF := h.dataWF
      flat := h.flat
      unitWeights := hu
      robot := h.robot
      relevant_eq := h.relevant_eq
      listed := h.listed
      reach := h.reach
      starts := h.starts
      time := ht.time
      unit := by
        intro m hm hw
        have h1 : parTime (time 1) (time 0) m.src ≤ parTime (time 1) (time 0) m.dst := by
          exact_mod_cast ht.time_le hm hw
        have h2 := parTime_mem (Or.inr rfl) (Or.inl rfl) m.src (d₁ := 1) (d₂ := 0)
        have h3 := parTime_mem (Or.inr rfl) (Or.inl rfl) m.dst (d₁ := 1) (d₂ := 0)
        show parTime (time 1) (time 0) m.dst = parTime (time 1) (time 0) m.src ∨
          parTime (time 1) (time 0) m.dst = parTime (time 1) (time 0) m.src + 1
        omega
      sub := h.sub
      events := ht.events }

/-- The profile of the product is a policy.

* `n`, `m`: the numbers of goals (implicit)
* `w`, `T₁`, `p₁`, `T₂`, `p₂`: the data of `par`

The result is that the profile is a policy. -/
theorem par_isPolicy (w : Bool) (T₁ : Fin n → St → Bool) (p₁ : Fin n → ℝ)
    (T₂ : Fin m → St → Bool) (p₂ : Fin m → ℝ) : (par w T₁ p₁ T₂ p₂).π.IsPolicy := by
  refine ⟨fun e b a ha => ?_, fun e b _ => ?_⟩
  · rcases e with e | e <;>
    · obtain ⟨c, -, rfl⟩ := FinDist.charges_map_iff.1 ha
      exact List.mem_map.2 ⟨c, by cases c <;> simp, rfl⟩
  · rcases e with e | e <;> exact (FinDist.isProb_pure _).map _

/-- **The goals of the product are the pairs of goals**, a pair holding where both goals hold.

* `n`, `m`: the numbers of goals (implicit)
* `w`, `T₁`, `p₁`, `T₂`, `p₂`: the data of `par`
* `h`: the mover

The result is the listed goal set of the pairs. -/
theorem par_goals (w : Bool) (T₁ : Fin n → St → Bool) (p₁ : Fin n → ℝ)
    (T₂ : Fin m → St → Bool) (p₂ : Fin m → ℝ) (h : Mv) :
    (par w T₁ p₁ T₂ p₂).H.goals h =
      GoalSet.listed ((List.finRange n).product (List.finRange m))
        (fun g x => T₁ g.1 x.1 && T₂ g.2 x.2.1) (fun _ => 1 * 1) :=
  GoalSet.listed_par _ _ _ _ _ _

/-- Every pair is a goal of the human in the product.

* `n`, `m`: the numbers of goals (implicit)
* `w`, `T₁`, `p₁`, `T₂`, `p₂`: the data of `par`
* `g`: the pair

The result is that `g` is a goal of the counted human. -/
theorem par_isGoal (w : Bool) (T₁ : Fin n → St → Bool) (p₁ : Fin n → ℝ)
    (T₂ : Fin m → St → Bool) (p₂ : Fin m → ℝ) (g : Fin n × Fin m) :
    (par w T₁ p₁ T₂ p₂).IsGoal Mv.human g :=
  ⟨List.mem_singleton.2 rfl, List.mem_finRange _, List.mem_finRange _⟩

/-- **The product is admissible at every start state** if each component has a goal that contains
every state.

* `n`, `m`: the numbers of goals (implicit)
* `w`: whether the event of the second component ends by a waypoint move
* `T₁`, `T₂`: the targets of the goals (implicit)
* `p₁`, `p₂`: the probabilities of a success (implicit)
* `hp₁`, `hp₂`: they lie in `[0, 1]`
* `g₁`, `g₂`: the two goals (implicit)
* `h₁`, `h₂`: they contain every state

The result is that the product is admissible. -/
theorem par_adm (w : Bool) {T₁ : Fin n → St → Bool} {p₁ : Fin n → ℝ}
    (hp₁ : ∀ g, p₁ g ∈ Icc (0 : ℝ) 1) {T₂ : Fin m → St → Bool} {p₂ : Fin m → ℝ}
    (hp₂ : ∀ g, p₂ g ∈ Icc (0 : ℝ) 1) {g₁ : Fin n} (h₁ : ∀ x, T₁ g₁ x = true) {g₂ : Fin m}
    (h₂ : ∀ x, T₂ g₂ x = true) : (par w T₁ p₁ T₂ p₂).Adm := by
  refine ⟨par_isTick w T₁ hp₁ T₂ hp₂, par_isPolicy w T₁ p₁ T₂ p₂, fun h _ x _ => ?_⟩
  refine ⟨(g₁, g₂), ⟨List.mem_finRange _, List.mem_finRange _⟩, ?_⟩
  have hT : (T₁ g₁ x.1 && T₂ g₂ x.2.1) = true := by rw [h₁, h₂]; rfl
  show 0 < (if (T₁ g₁ x.1 && T₂ g₂ x.2.1) = true then (1 : ℝ) else _)
  rw [ite_eq_left hT]
  exact one_pos

/-! ### The first move -/

/-- **From the pair of the start states the event of the second component comes first**, since its
duration is 0 and that of the first component is 1: it ends the event of the second component, or
stays inside it, according to the flag `w`.

* `n`, `m`: the numbers of goals (implicit)
* `w`, `T₁`, `p₁`, `T₂`, `p₂`: the data of `par` (implicit)
* `μ`: the move (implicit)
* `hm`: it is a move of the product
* `hs`: it starts at the pair of the start states with no pending draw

The result is the flag of the move and its landing state. -/
theorem par_first_move {w : Bool} {T₁ : Fin n → St → Bool} {p₁ : Fin n → ℝ}
    {T₂ : Fin m → St → Bool} {p₂ : Fin m → ℝ}
    {μ : Move (par w T₁ p₁ T₂ p₂).S (par w T₁ p₁ T₂ p₂).X}
    (hm : (par w T₁ p₁ T₂ p₂).W.IsMove μ) (hs : μ.src = (St.start, St.start, .fresh)) :
    (par w T₁ p₁ T₂ p₂).W.wp μ.e μ.y = w ∧ ∃ (b : Bool) (q : Unit × St),
      μ.dst = (St.start, goto b, if w then .pend₁ q else .in₂ (some q)) := by
  obtain ⟨src, e, y, a, dst⟩ := μ
  obtain ⟨hp, -, hl⟩ := hm
  simp only at hs hp hl ⊢
  subst hs
  have hpre : (par w T₁ p₁ T₂ p₂).W.pre (St.start, St.start, .fresh) =
      (((world 1 true).pre St.start).prod ((world 0 w).pre St.start)).map fun p =>
        (Sum.inr p.2.1, (St.start, p.2.2, .in₂ (some p.1))) := by
    show FinDist.race ((world 1 true).pre St.start) ((world 0 w).pre St.start)
      (fun _ => ((1 : ℤ) : ℝ)) (fun _ => ((0 : ℤ) : ℝ))
      (fun p q => (Sum.inl p.1, (p.2, St.start, ParPhase.in₁ q)))
      (fun p q => (Sum.inr p.1, (St.start, p.2, ParPhase.in₂ q)))
      (fun p q => (Sum.inl p.1, (p.2, St.start, ParPhase.joint₁ St.start q))) = _
    have h10 : ¬ (1 : ℝ) < 0 := by norm_num
    rw [FinDist.race]
    simp [world, h10]
  rw [hpre] at hp
  obtain ⟨p, -, hpq⟩ := FinDist.charges_map_iff.1 hp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq
  refine ⟨rfl, ?_⟩
  rcases a with a | a
  · exact absurd hl (by rintro ⟨_, h, -⟩; exact (List.not_mem_nil h).elim)
  · obtain ⟨x, hx, rfl⟩ := FinDist.charges_map_iff.1 hl
    have hx' : x = goto a := by
      obtain ⟨u, hu, -⟩ := hx
      exact (Prod.mk.inj (List.mem_singleton.1 hu)).1
    refine ⟨a, p.1, ?_⟩
    rw [hx']
    cases w <;> rfl

/-! ### The product that is cut inside the event -/

/-- **No move, no goal**: where every move from a state misses the target and lands where the
capability below the target is 0, that capability is 0 at the state too, with the continuation 0.

* `S`, `X`: the signature and the states (implicit)
* `G`: the event game form
* `hG`: every move lowers the rank
* `wt`: the weights of the moves
* `σ`: the state policy
* `hσ`: it plays on the menu
* `T`: the target
* `x`: the state (implicit)
* `h`: every move from `x` misses `T` and lands where the capability below `T` is 0

The result is that `gacBelow` is 0 at `x`. -/
theorem gacBelow_eq_zero {S : GameSig} {X : Type} (G : EventGameForm S X ℝ) (hG : G.RankLaw)
    (wt : Move S X → ℝ) (σ : StatePolicy S X ℝ) (hσ : σ.OnMenu G) (T : X → Bool) {x : X}
    (h : ∀ μ, G.IsMove μ → μ.src = x →
      G.hit T μ = false ∧ G.gacBelow wt σ T (fun _ => 0) μ.dst = 0) :
    G.gacBelow wt σ T (fun _ => 0) x = 0 := by
  rw [G.gacBelow_eq hG wt σ hσ, ite_self, zero_add, EventGameForm.moveLawAt,
    FinDist.expect_reweight]
  refine (FinDist.expect_congr _ _ (fun _ => 0) fun μ hμ hw => ?_).trans
    (by simp [FinDist.expect])
  obtain ⟨h1, h2, -⟩ := G.moveLaw_charges hσ ⟨_, hμ, hw⟩
  obtain ⟨h3, h4⟩ := h _ h2 h1
  simp only [h3, h4, Bool.false_eq_true, ↓reduceIte, smul_zero]

/-- **The product is cut inside the event of the second component**: if that event, of duration 0,
ends by a move inside the event, then from the pair of the start states the product lands inside
it, at a terminal state; the first component never moves, and below the start no pair of goals is
reached.

* `n`, `m`: the numbers of goals (implicit)
* `T₁`, `T₂`: the targets of the goals
* `p₁`, `p₂`: the probabilities of a success (implicit)
* `hp₁`, `hp₂`: they lie in `[0, 1]`
* `wt`: the weights of the moves
* `σ`: the state policy
* `hσ`: it plays on the menu
* `T`: the target

The result is that `gacBelow` with the continuation 0 is 0 at the pair of the start states. -/
theorem cut_gacBelow (T₁ : Fin n → St → Bool) {p₁ : Fin n → ℝ}
    (hp₁ : ∀ g, p₁ g ∈ Icc (0 : ℝ) 1) (T₂ : Fin m → St → Bool) {p₂ : Fin m → ℝ}
    (hp₂ : ∀ g, p₂ g ∈ Icc (0 : ℝ) 1)
    (wt : Move (par false T₁ p₁ T₂ p₂).S (par false T₁ p₁ T₂ p₂).X → ℝ)
    (σ : StatePolicy (par false T₁ p₁ T₂ p₂).S (par false T₁ p₁ T₂ p₂).X ℝ)
    (hσ : σ.OnMenu (par false T₁ p₁ T₂ p₂).W.toEventGameForm)
    (T : (par false T₁ p₁ T₂ p₂).X → Bool) :
    (par false T₁ p₁ T₂ p₂).W.toEventGameForm.gacBelow wt σ T (fun _ => 0)
      (St.start, St.start, .fresh) = 0 := by
  have hG := (par_isTick false T₁ hp₁ T₂ hp₂).gameWF.rank_lt
  refine gacBelow_eq_zero _ hG wt σ hσ T fun μ hm hs => ?_
  obtain ⟨hw, b, q, hd⟩ := par_first_move hm hs
  refine ⟨by simp only [EventGameForm.hit, hw, Bool.false_and], ?_⟩
  rw [hd]
  refine gacBelow_eq_zero _ hG wt σ hσ T fun ν hν hs' => ?_
  exfalso
  obtain ⟨hp, -⟩ := hν
  rw [hs'] at hp
  cases b <;> obtain ⟨_, h, -⟩ := hp <;> exact (List.not_mem_nil h).elim

end Z2Gadget

end SafeAgents

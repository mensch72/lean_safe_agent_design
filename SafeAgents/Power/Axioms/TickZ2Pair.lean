import SafeAgents.Power.Axioms.TickZ2
import SafeAgents.Power.Axioms.ParDecidedCap
import SafeAgents.Power.Axioms.ParWeakSteps

/-!
# A component decided at once: the capabilities multiply at the pair

What (I7-Z) needs of the capability (wave 12, task S3TC).  The race product of two situations of
the Tick domain, at a pair of start states where the second component is decided at once
(`DecidedPair`): if the product is taken along a matching, every play of both components ends with
a waypoint move, and a goal of the second component that holds at `r` holds after its event, then
the capability in time of a pair of goals is the product of the two capabilities
(`selCPaper_capv_par`, from (PE2), `parA_decided_cap_of_carrier`).  Without these conditions it is
not: `Z2Gadget.tickDisc_cut` is a pair at which every play stops inside the event of the second
component.

For the gadgets of `TickZ2Gadget.lean`, with both events ending by a waypoint move:

* `Z2Gadget.par_adm_of_adm`: the product is admissible at every start state, also with a draw
  pending, if some goal of the first component contains every state;
* `Z2Gadget.tickDisc_par`: the mean discounts of the hitting times multiply.
-/

namespace SafeAgents

/-- **The capabilities multiply at a pair with a component decided at once** (PE2), for the
capability in time `selCPaper ω`: along a matching of the movers and of the counted humans, with
every play of both components ending by a waypoint move, and with a goal of the second component
that is kept by its event if it holds before it.

* `σ₁`, `σ₂`: the two situations (implicit)
* `μ`, `κ`: the matching of the movers and its way back (implicit)
* `ω`: the rate of discount
* `hA₁`, `hA₂`: the two situations are admissible
* `hP`: their race product is admissible (`ParAdm`)
* `hμ`: `μ`, `κ` are a matching of the movers
* `hm`: the owner of every event of the second component is matched back to itself
* `hh`: the counted humans of the second are the images of those of the first
* `hwe₁`, `hwe₂`: every play of each component ends with a waypoint move
* `h`: the human (implicit)
* `hmem`: it is a counted human of the first component
* `x₁`, `r`: the pair of start states (implicit)
* `hD`: the second component is decided at once at `r`, and the first takes one unit of time
* `g₁`, `g₂`: the goals (implicit)
* `hg₁`, `hg₂`: they are goals of `h` and of `μ h`
* `hk`: if `g₂` holds at `r`, it holds after every move from `r`

The result is that the capability of `(g₁, g₂)` at `(x₁, r, fresh)` is the product of the
capability of `g₁` at `x₁` and that of `g₂` at `r`. -/
theorem selCPaper_capv_par {σ₁ σ₂ : TickSit ℝ} {μ : σ₁.S.M → σ₂.S.M} {κ : σ₂.S.M → σ₁.S.M}
    (ω : ℝ) (hA₁ : σ₁.Adm) (hA₂ : σ₂.Adm) (hP : σ₁.ParAdm σ₂ μ κ)
    (hμ : GameSig.IsMatching σ₁.S σ₂.S μ κ) (hm : σ₂.W.toEventGameForm.ParMatched μ κ)
    (hh : σ₂.humans = σ₁.humans.map μ) (hwe₁ : σ₁.W.toEventGameForm.WaypointBeforeEnd)
    (hwe₂ : σ₂.W.toEventGameForm.WaypointBeforeEnd) {h : σ₁.S.M} (hmem : h ∈ σ₁.humans)
    {x₁ : σ₁.X} {r : σ₂.X} (hD : DecidedPair σ₁ σ₂ x₁ r) {g₁ : σ₁.Γ} {g₂ : σ₂.Γ}
    (hg₁ : (σ₁.H.goals h).carrier g₁) (hg₂ : (σ₂.H.goals (μ h)).carrier g₂)
    (hk : σ₂.target (μ h) g₂ r = true →
      ∀ m, σ₂.W.IsMove m → m.src = r → σ₂.target (μ h) g₂ m.dst = true) :
    (σ₁.par σ₂ μ κ).capv (selCPaper ω) h (g₁, g₂) (x₁, r, .fresh) =
      σ₁.capv (selCPaper ω) h g₁ x₁ * σ₂.capv (selCPaper ω) (μ h) g₂ r := by
  obtain ⟨-, -, hx, hd₁, hd₂, hnt, hl⟩ := hD
  have hr : μ σ₁.r = σ₂.r := by
    have h1 : (σ₁.H.own σ₁.r && σ₂.H.own (μ σ₁.r)) = true := (hP.1.robot σ₁.r).2 rfl
    exact (hA₂.1.robot _).1 (by simpa using (Bool.and_eq_true_iff.1 h1).2)
  have hmem₂ : μ h ∈ σ₂.humans := hh ▸ List.mem_map_of_mem hmem
  exact parA_decided_cap_of_carrier hA₁.1 hA₂.1 hμ hm hr hh.symm hwe₁ hwe₂ hA₁.2.1 hA₂.2.1
    (fun w => WaitLaw.discount ω (expFactor ω) w)
    (by rw [levelCEnd_discount_fixed]; simp [expFactor]) hmem g₁ g₂
    (TickSit.levelCEnd_goal hA₂ ⟨hmem₂, hg₂⟩ r).1 ⟨by simp, hnt, hl, hk⟩
    (fun p hp => by have := hd₂ p hp; omega) hx (fun p hp => by have := hd₁ p hp; omega) hg₁ hg₂

namespace Z2Gadget

open Set

variable {n m : ℕ}

/-- **The mean discount of the hitting time is the capability in time**: at a start state of an
admissible situation of the Tick domain, for a goal of a counted human, `tickDisc a` is
`selCPaper ω` with `ω = −log a`.

* `a`: the discount per unit of time (implicit)
* `ha`: it is positive
* `σ`: the situation (implicit)
* `hA`: it is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `x`: the state (implicit)
* `hx`: it is a start state

The result is the equation. -/
theorem tickDisc_eq_capv {a : ℝ} (ha : 0 < a) {σ : TickSit ℝ} (hA : σ.Adm) {h : σ.S.M} {g : σ.Γ}
    (hg : σ.IsGoal h g) {x : σ.X} (hx : σ.start x = true) :
    LevelCEndPow.tickDisc a σ h g x = σ.capv (selCPaper (-Real.log a)) h g x := by
  rw [σ.selCPaper_capv (-Real.log a) hA hg hx]
  refine FinDist.expect_congr _ _ _ fun o ho hw => ?_
  rcases o with ⟨_ | k, u⟩
  · rfl
  · have hk := LevelCEndPow.tick_hitTime_nonneg hA hg x k ⟨u, ho, hw⟩
    show a ^ k.toNat = expFactor (-Real.log a) k
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    simp [expFactor, Real.exp_mul, Real.exp_log ha]

/-- **The policy under which a goal is evaluated is a policy at the draws**, in a situation that
meets the clauses of the Tick domain with a profile that is a policy (weak coverage is not asked).

* `σ`: the situation (implicit)
* `hT`: it meets the clauses of the domain
* `hπ`: its profile is a policy
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `x`: a state

The result is `IsPolicyAtDraws` of the policy. -/
theorem aimed_isPolicy {σ : TickSit ℝ}
    (hT : IsTick σ.W σ.H σ.r σ.humans σ.start σ.t σ.τ) (hπ : σ.π.IsPolicy) {h : σ.S.M} {g : σ.Γ}
    (hg : σ.IsGoal h g) (x : σ.X) :
    (σ.H.aimed σ.W.toEventGameForm σ.π h g).IsPolicyAtDraws σ.W.toEventGameForm := by
  obtain ⟨goals, target, volume, hL⟩ := hT.listed h hg.1
  exact HumanModel.aimed_isPolicy hT.dataWF.1 hπ (x := x)
    (by rw [hT.relevant_eq x]; exact hg.1) hg.2 (by rw [hL]; exact List.mem_singleton_self g)

/-! ### The product of two gadgets whose events end by a waypoint move -/

/-- The gadget whose event ends by a waypoint move meets the condition that every play ends with
one.

* `d`: the duration of the event

The result is `WaypointBeforeEnd` of the form. -/
theorem world_waypointBeforeEnd (d : ℤ) :
    (world d true).toEventGameForm.WaypointBeforeEnd := fun _ _ _ => rfl

/-- **The pair of the start states meets the proviso of (I7-Z)**: the first component takes one
unit of time, the second is decided at once.

* `n`: the number of humans (implicit)
* `m`: a natural number (implicit)
* `T₁`, `p₁`: the targets and the probabilities of the first component
* `T₂`, `p₂`: those of the second

The result is `DecidedPair` at the two start states. -/
theorem par_decidedPair (T₁ : Fin n → St → Bool) (p₁ : Fin n → ℝ) (T₂ : Fin m → St → Bool)
    (p₂ : Fin m → ℝ) :
    DecidedPair (sit 1 true T₁ p₁) (sit 0 true T₂ p₂) St.start St.start := by
  refine ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, fun μ hμ _ => ?_⟩
  rw [((isMove_iff 0 true μ).1 hμ).2]
  cases μ.a <;> rfl

/-- At `start` every state is a possible pre-event state.

* `d`: the duration of the event
* `w`: whether the event ends by a waypoint move
* `y`: the state

The result is that the law of the draws at `start` charges `((), y)`. -/
theorem start_charges (d : ℤ) (w : Bool) (y : St) :
    ((world d w).pre St.start).Charges ((), y) := by
  cases y <;> simp [world, FinDist.Charges]

/-- **A draw of the second component comes first**: where the second component is at `start` and
no event is in progress, the product draws the event of the second component, whether a draw is
pending or not, since its duration is 0.

* `n`: the number of humans (implicit)
* `m`: a natural number (implicit)
* `T₁`, `p₁`: the targets and the probabilities of the first component
* `T₂`, `p₂`: those of the second
* `x₁`: the state of the first component
* `φ`: the phase (implicit)
* `hφ`: no event is in progress

The result is a draw of the second component that the product charges. -/
theorem par_second_charges (T₁ : Fin n → St → Bool) (p₁ : Fin n → ℝ) (T₂ : Fin m → St → Bool)
    (p₂ : Fin m → ℝ) (x₁ : St) {φ : ParPhase Unit St Unit St}
    (hφ : φ = .fresh ∨ (∃ p, φ = .pend₁ p) ∨ ∃ p, φ = .pend₂ p) :
    ∃ (y : St) (q : Option (Unit × St)),
      ((par true T₁ p₁ T₂ p₂).W.pre (x₁, St.start, φ)).Charges
        (Sum.inr (), (x₁, y, .in₂ q)) := by
  have h₂ : ∃ y, (EventGameForm.parLaw₂ (S₁ := sig) (world 0 true).toEventGameForm
      (x₁, St.start, φ)).Charges ((), y) := by
    rcases hφ with rfl | ⟨p, rfl⟩ | ⟨⟨⟨⟩, y⟩, rfl⟩
    · exact ⟨St.start, start_charges 0 true _⟩
    · exact ⟨St.start, start_charges 0 true _⟩
    · exact ⟨y, parSG_law₂_pend _ (start_charges 0 true y)⟩
  obtain ⟨y, hy⟩ := h₂
  by_cases hx : x₁ = St.start
  · subst hx
    have h₁ : ∃ p, (EventGameForm.parLaw₁ (S₂ := sig) (world 1 true).toEventGameForm
        (St.start, St.start, φ)).Charges p := by
      rcases hφ with rfl | ⟨⟨⟨⟩, z⟩, rfl⟩ | ⟨p, rfl⟩
      · exact ⟨_, start_charges 1 true St.start⟩
      · exact ⟨_, parSG_law₁_pend _ (start_charges 1 true z)⟩
      · exact ⟨_, start_charges 1 true St.start⟩
    obtain ⟨q, hq⟩ := h₁
    have h := parSG_pre_race_both (world 1 true).toEventGameForm (world 0 true).toEventGameForm
      id id WaitLaw.fixed (fun x => ((time 1 x : ℤ) : ℝ)) (fun _ => ((1 : ℤ) : ℝ))
      (fun x => ((time 0 x : ℤ) : ℝ)) (fun _ => ((0 : ℤ) : ℝ)) hφ hq hy
    have h10 : ¬ ((1 : ℤ) : ℝ) < ((0 : ℤ) : ℝ) := by norm_num
    have h01 : ((0 : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by norm_num
    rw [ite_eq_right h10, ite_eq_left h01] at h
    exact ⟨y, _, h⟩
  · have h₁ : (EventGameForm.parLaw₁ (S₂ := sig) (world 1 true).toEventGameForm
        (x₁, St.start, φ)).entries = [] := by
      have h0 : ((world 1 true).pre x₁).entries = [] := by
        cases x₁
        · exact absurd rfl hx
        · rfl
        · rfl
      rcases hφ with rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact h0
      · have hn : ¬ ((world 1 true).pre x₁).Charges p := fun h =>
          hx (start_of_charges 1 true h)
        simp only [EventGameForm.parLaw₁]
        rw [ite_eq_right hn]
        rfl
      · exact h0
    exact ⟨y, _, parSG_pre_race_right (world 1 true).toEventGameForm
      (world 0 true).toEventGameForm id id WaitLaw.fixed (fun x => ((time 1 x : ℤ) : ℝ))
      (fun _ => ((1 : ℤ) : ℝ)) (fun x => ((time 0 x : ℤ) : ℝ)) (fun _ => ((0 : ℤ) : ℝ))
      hφ h₁ hy⟩

/-- **The product is admissible at every start state**, also with a draw pending, if some goal of
the first component contains every state and the second component is admissible: the second
component is at a terminal state, or its event, of duration 0, comes next.

* `n`: the number of humans (implicit)
* `m`: a natural number (implicit)
* `T₁`: the targets of the goals of the first component (implicit)
* `p₁`: the probabilities of a success there (implicit)
* `hp₁`: they lie in `[0, 1]`
* `T₂`: the targets of the goals of the second component (implicit)
* `p₂`: the probabilities of a success there (implicit)
* `hp₂`: they lie in `[0, 1]`
* `g₁`: the goal of the first component that contains every state (implicit)
* `h₁`: it contains every state
* `h₂`: the second component is admissible

The result is that the product is admissible. -/
theorem par_adm_of_adm {T₁ : Fin n → St → Bool} {p₁ : Fin n → ℝ}
    (hp₁ : ∀ g, p₁ g ∈ Icc (0 : ℝ) 1) {T₂ : Fin m → St → Bool} {p₂ : Fin m → ℝ}
    (hp₂ : ∀ g, p₂ g ∈ Icc (0 : ℝ) 1) {g₁ : Fin n} (h₁ : ∀ x, T₁ g₁ x = true)
    (h₂ : (sit 0 true T₂ p₂).Adm) : (par true T₁ p₁ T₂ p₂).Adm := by
  have hT := par_isTick true T₁ hp₁ T₂ hp₂
  have hπ := par_isPolicy true T₁ p₁ T₂ p₂
  refine ⟨hT, hπ, fun h hh x hx => ?_⟩
  obtain rfl : h = Mv.human := List.mem_singleton.1 hh
  obtain ⟨x₁, x₂, φ⟩ := x
  obtain ⟨g₂, -, hpos⟩ := h₂.2.2 Mv.human (List.mem_singleton.2 rfl) x₂ rfl
  refine ⟨(g₁, g₂), ⟨List.mem_finRange _, List.mem_finRange _⟩, ?_⟩
  have hpos' : 0 < (if T₂ g₂ x₂ = true then (1 : ℝ) else
      (world 0 true).toEventGameForm.gacBelow (fun _ => 1) (fun _ _ => bern (p₂ g₂)) (T₂ g₂)
        (fun _ => 0) x₂) := hpos
  show 0 < (if (T₁ g₁ x₁ && T₂ g₂ x₂) = true then (1 : ℝ) else _)
  by_cases ht : T₂ g₂ x₂ = true
  · rw [ite_eq_left (by rw [h₁, ht]; rfl)]
    exact one_pos
  rw [ite_eq_right (by rw [h₁, Bool.true_and]; exact ht)]
  rw [ite_eq_right ht] at hpos'
  have hs : x₂ = St.start := by
    cases x₂
    · rfl
    · exact absurd hpos' (by
        rw [show St.hit = goto true from rfl, gacBelow_goto]; exact lt_irrefl _)
    · exact absurd hpos' (by
        rw [show St.miss = goto false from rfl, gacBelow_goto]; exact lt_irrefl _)
  subst hs
  rw [gacBelow_start 0 (fun _ => rfl) (fun _ _ => rfl), one_mul] at hpos'
  -- an action of the human that leads into the goal of the second component
  obtain ⟨b, hb, hTb⟩ : ∃ b, (bern (p₂ g₂)).Charges b ∧ T₂ g₂ (goto b) = true := by
    obtain ⟨hp0, hp1⟩ := hp₂ g₂
    by_cases hc : T₂ g₂ St.hit = true ∧ 0 < p₂ g₂
    · exact ⟨true, ⟨p₂ g₂, by simp [bern], hc.2.ne'⟩, hc.1⟩
    · by_cases hd : T₂ g₂ St.miss = true ∧ 0 < 1 - p₂ g₂
      · exact ⟨false, ⟨1 - p₂ g₂, by simp [bern], hd.2.ne'⟩, hd.1⟩
      · exfalso
        have e1 : p₂ g₂ * (if T₂ g₂ St.hit = true then 1 else 0) = 0 := by
          split_ifs with hT'
          · rw [mul_one]
            exact le_antisymm (not_lt.1 fun h => hc ⟨hT', h⟩) hp0
          · rw [mul_zero]
        have e2 : (1 - p₂ g₂) * (if T₂ g₂ St.miss = true then 1 else 0) = 0 := by
          split_ifs with hT'
          · rw [mul_one]
            exact le_antisymm (not_lt.1 fun h => hd ⟨hT', h⟩) (sub_nonneg.2 hp1)
          · rw [mul_zero]
        rw [e1, e2, add_zero] at hpos'
        exact lt_irrefl _ hpos'
  have hφ : φ = .fresh ∨ (∃ p, φ = .pend₁ p) ∨ ∃ p, φ = .pend₂ p := by
    cases φ
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    all_goals exact (Bool.false_ne_true hx).elim
  obtain ⟨y, q, hq⟩ := par_second_charges T₁ p₁ T₂ p₂ x₁ hφ
  have hland : ((par true T₁ p₁ T₂ p₂).W.land (Sum.inr ()) (x₁, y, .in₂ q)
      (Sum.inr b)).Charges (x₁, goto b, ParPhase.after₂ q) :=
    parSG_land_in₂_charges (world 1 true).toEventGameForm (world 0 true).toEventGameForm id id
      WaitLaw.fixed (fun x => ((time 1 x : ℤ) : ℝ)) (fun _ => ((1 : ℤ) : ℝ))
      (fun x => ((time 0 x : ℤ) : ℝ)) (fun _ => ((0 : ℤ) : ℝ)) (e := ()) (y := y) (c := b)
      (FinDist.charges_pure (goto b))
  have hmv : (par true T₁ p₁ T₂ p₂).W.IsMove ⟨(x₁, St.start, φ), Sum.inr (), (x₁, y, .in₂ q),
      Sum.inr b, (x₁, goto b, ParPhase.after₂ q)⟩ :=
    ⟨hq, List.mem_map.2 ⟨b, by cases b <;> simp, rfl⟩, hland⟩
  have hσ : ((par true T₁ p₁ T₂ p₂).H.aimed (par true T₁ p₁ T₂ p₂).W.toEventGameForm
      (par true T₁ p₁ T₂ p₂).π Mv.human (g₁, g₂)).IsPolicyAtDraws
        (par true T₁ p₁ T₂ p₂).W.toEventGameForm :=
    aimed_isPolicy hT hπ (par_isGoal true T₁ p₁ T₂ p₂ (g₁, g₂)) (x₁, St.start, φ)
  have ha : ((par true T₁ p₁ T₂ p₂).H.aimed (par true T₁ p₁ T₂ p₂).W.toEventGameForm
      (par true T₁ p₁ T₂ p₂).π Mv.human (g₁, g₂) (Sum.inr ()) (x₁, y, .in₂ q)).Charges
        (Sum.inr b) := FinDist.charges_map_iff.2 ⟨b, hb, rfl⟩
  exact parSG_gacBelow_pos_of_move _ hT.gameWF hσ (fun x => T₁ g₁ x.1 && T₂ g₂ x.2.1)
    (EventGameForm.moveLaw_charges_of _ hmv ha)
    (Or.inl (by
      show (true && (T₁ g₁ x₁ && T₂ g₂ (goto b))) = true
      rw [h₁, hTb]
      rfl))

/-- **The mean discounts of the hitting times multiply** at the pair of the start states of two
gadgets whose events end by a waypoint move, for a goal of the second that contains every state if
it holds at `start`.

* `n`: the number of humans (implicit)
* `m`: a natural number (implicit)
* `a`: the discount per unit of time (implicit)
* `ha`: it is positive
* `T₁`, `p₁`: the targets and the probabilities of the first component (implicit)
* `T₂`, `p₂`: those of the second (implicit)
* `hA₁`, `hA₂`: the two gadgets are admissible
* `hA`: their product is admissible at every start state
* `g₁`, `g₂`: the goals (implicit)
* `hk`: if `g₂` holds at `start`, it holds at every state

The result is the equation. -/
theorem tickDisc_par {a : ℝ} (ha : 0 < a) {T₁ : Fin n → St → Bool} {p₁ : Fin n → ℝ}
    {T₂ : Fin m → St → Bool} {p₂ : Fin m → ℝ} (hA₁ : (sit 1 true T₁ p₁).Adm)
    (hA₂ : (sit 0 true T₂ p₂).Adm) (hA : (par true T₁ p₁ T₂ p₂).Adm) {g₁ : Fin n} {g₂ : Fin m}
    (hk : T₂ g₂ St.start = true → ∀ x, T₂ g₂ x = true) :
    LevelCEndPow.tickDisc a (par true T₁ p₁ T₂ p₂) Mv.human (g₁, g₂)
        (St.start, St.start, .fresh) =
      LevelCEndPow.tickDisc a (sit 1 true T₁ p₁) Mv.human g₁ St.start *
        LevelCEndPow.tickDisc a (sit 0 true T₂ p₂) Mv.human g₂ St.start := by
  have hh : Mv.human ∈ [Mv.human] := List.mem_singleton.2 rfl
  have hP : (sit 1 true T₁ p₁).ParAdm (sit 0 true T₂ p₂) id id :=
    ⟨hA.1, hA.2.1, fun h hh x hx => hA.2.2 h hh x (by
      obtain ⟨x₁, x₂, φ⟩ := x
      cases φ <;> first | rfl | simp [parFreshStart, ParPhase.isFresh] at hx)⟩
  have h := selCPaper_capv_par (σ₁ := sit 1 true T₁ p₁) (σ₂ := sit 0 true T₂ p₂) (μ := id)
    (κ := id) (-Real.log a) hA₁ hA₂ hP (GameSig.IsMatching.id sig) (fun _ _ _ => rfl) rfl
    (world_waypointBeforeEnd 1) (world_waypointBeforeEnd 0) hh (par_decidedPair T₁ p₁ T₂ p₂)
    (g₁ := g₁) (g₂ := g₂) (List.mem_finRange _) (List.mem_finRange _) (fun h _ _ _ => hk h _)
  exact (tickDisc_eq_capv ha hA (par_isGoal true T₁ p₁ T₂ p₂ (g₁, g₂)) rfl).trans (h.trans
    (congrArg₂ (· * ·) (tickDisc_eq_capv ha hA₁ ⟨hh, List.mem_finRange _⟩ rfl).symm
      (tickDisc_eq_capv ha hA₂ ⟨hh, List.mem_finRange _⟩ rfl).symm))

end Z2Gadget

end SafeAgents

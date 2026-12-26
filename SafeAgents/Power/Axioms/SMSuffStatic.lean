import SafeAgents.Power.Axioms.LevelCEndSat
import SafeAgents.Power.Axioms.SMLevels

/-!
# The race product with a static component, for the object `levelCEndGAC`

A race product `σ₁.par σ₂ μ κ` of timed situations whose second component is static
(`TimedSit.IsStatic`: every state terminal) runs, from `(x₁, x₂, fresh)`, the plays of `σ₁` with
`σ₂` standing still at `x₂`: the race at the phase `fresh` is won by component 1 with nothing
pending (the phase `in₁ none`), and the end of an event of component 1 returns to `fresh`.

* The kernels at the phases `fresh` and `in₁ none` (`par_pre_static`, `par_land_in₁`,
  `par_wp_in₁`) and the closed policies (`par_closeWith_inl`).
* The moves of the product from such a state are the moves of `σ₁` lifted (`parLift`,
  `par_expect_moveLaw_static`).
* The capability below a state with the discount weights of `levelCEndGAC ω` is that of `σ₁`
  (`par_gacBelow_static`), and the object for a pair of goals at `(x₁, x₂, fresh)` is the object
  for the first goal at `x₁` where the second goal holds at `x₂`, and 0 otherwise
  (`par_capv_static`).
-/

namespace SafeAgents

namespace TimedSit

variable (σ₁ σ₂ : TimedSit ℝ) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M)

/-! ### The kernels at the phases `fresh` and `in₁ none` -/

/-- **the draws of the product at `fresh` and `in₁ none` with a static component**: those of
component 1, at the phase `in₁ none`.

* `σ₁`, `σ₂`: the two timed situations over ℝ
* `μ`, `κ`: the matching of movers and its way back
* `hst`: `σ₂` is static
* `u`: the state of component 1
* `x₂`: the state of component 2
* `φ`: the phase
* `hφ`: `φ` is `fresh` or `in₁ none`

The result is `(σ₁.par σ₂ μ κ).W.pre (u, x₂, φ)` equal to the image of `σ₁.W.pre u` under
`p ↦ (inl p.1, (p.2, x₂, in₁ none))`. -/
theorem par_pre_static (hst : σ₂.IsStatic) (u : σ₁.X) (x₂ : σ₂.X)
    (φ : ParPhase σ₁.S.E σ₁.X σ₂.S.E σ₂.X) (hφ : φ = .fresh ∨ φ = .in₁ none) :
    (σ₁.par σ₂ μ κ).W.pre (u, x₂, φ)
      = (σ₁.W.pre u).map (β := (σ₁.par σ₂ μ κ).S.E × (σ₁.par σ₂ μ κ).X) fun p =>
          (Sum.inl p.1, (p.2, x₂, .in₁ none)) := by
  rcases hφ with rfl | rfl
  · have h2 : (σ₂.W.pre x₂).entries = [] := by
      simpa [EventGameForm.isTerminal] using hst x₂
    rw [show (σ₁.par σ₂ μ κ).W.pre (u, x₂, .fresh) = FinDist.race (K := ℝ) (σ₁.W.pre u)
        (σ₂.W.pre x₂) (fun p => σ₁.τ p.2) (fun p => σ₂.τ p.2)
        (fun p q => ((Sum.inl p.1 : (σ₁.par σ₂ μ κ).S.E), ((p.2, x₂, .in₁ q) : (σ₁.par σ₂ μ κ).X)))
        (fun p q => (Sum.inr p.1, (u, p.2, .in₂ q)))
        (fun p₁ p₂ => (Sum.inl p₁.1, (p₁.2, x₂, .joint₁ u p₂))) from rfl]
    unfold FinDist.race
    by_cases h1 : (σ₁.W.pre u).entries = []
    · simp only [h1, List.isEmpty_nil, ↓reduceIte]
      ext1
      simp only [FinDist.map, h1, h2, List.map_nil]
      rfl
    · have h1' : (σ₁.W.pre u).entries.isEmpty = false := by
        cases hl : (σ₁.W.pre u).entries with
        | nil => exact absurd hl h1
        | cons _ _ => rfl
      simp only [h1', h2, List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte]
      rfl
  · rfl

/-- **the landing of a move of component 1 at the phase `in₁ none`**: that of component 1, at
the phase `fresh` if the move ends the event and `in₁ none` otherwise.

* `σ₁`, `σ₂`: the two timed situations over ℝ
* `μ`, `κ`: the matching of movers and its way back
* `e`: the event type of component 1
* `y`: the pre-event state of component 1
* `x₂`: the state of component 2
* `a`: the action

The result is the landing law of the product at `(inl e, (y, x₂, in₁ none), inl a)`. -/
theorem par_land_in₁ (e : σ₁.S.E) (y : σ₁.X) (x₂ : σ₂.X) (a : σ₁.S.A) :
    (σ₁.par σ₂ μ κ).W.land (Sum.inl e) (y, x₂, .in₁ none) (Sum.inl a)
      = (σ₁.W.land e y a).map (β := (σ₁.par σ₂ μ κ).X) fun x' =>
          (x', x₂, if σ₁.W.wp e y then .fresh else .in₁ none) := by
  change (σ₁.W.land e y a).map (fun x₁' => if σ₁.W.wp e y then (x₁', x₂, ParPhase.after₁ none)
    else (x₁', x₂, .in₁ none)) = _
  congr 1
  funext x'
  split_ifs <;> rfl

/-- **the waypoint flag of a move of component 1 at the phase `in₁ none`** is that of
component 1.

* `σ₁`, `σ₂`: the two timed situations over ℝ
* `μ`, `κ`: the matching of movers and its way back
* `e`: the event type of component 1
* `y`: the pre-event state of component 1
* `x₂`: the state of component 2

The result is `(σ₁.par σ₂ μ κ).W.wp (inl e) (y, x₂, in₁ none) = σ₁.W.wp e y`. -/
theorem par_wp_in₁ (e : σ₁.S.E) (y : σ₁.X) (x₂ : σ₂.X) :
    (σ₁.par σ₂ μ κ).W.wp (Sum.inl e) (y, x₂, .in₁ none) = σ₁.W.wp e y := by
  change (σ₁.W.wp e y && !false) = _
  simp

/-- **the closed policy of the product at an event of component 1**: with the own movers of the
product those of component 1, the closed policy of the product for the product of two joint
policies is that of component 1 for the first, carried to the product actions.

* `σ₁`, `σ₂`: the two timed situations over ℝ
* `μ`, `κ`: the matching of movers and its way back
* `hown`: the own movers of the product (own in both components) are those of component 1
* `τ₁`, `τ₂`: the joint policies of the two components
* `e`: the event type of component 1
* `y`: the pre-event state of the product

The result is the closed policy of the product at `(inl e, y)` equal to the image of that of
component 1 at `(e, y.1)` under `inl`. -/
theorem par_closeWith_inl (hown : ∀ i, (σ₁.H.own i && σ₂.H.own (μ i)) = σ₁.H.own i)
    (τ₁ : InfoPolicy σ₁.S ℝ) (τ₂ : InfoPolicy σ₂.S ℝ) (e : σ₁.S.E)
    (y : (σ₁.par σ₂ μ κ).X) :
    (σ₁.par σ₂ μ κ).W.closeWith (σ₁.par σ₂ μ κ).H.own (σ₁.par σ₂ μ κ).π
        (InfoPolicy.par κ σ₁.H.own σ₂.H.own τ₁ τ₂) (Sum.inl e) y
      = (σ₁.W.closeWith σ₁.H.own σ₁.π τ₁ e y.1).map (β := (σ₁.par σ₂ μ κ).S.A) Sum.inl := by
  have hb : believed (σ₁.par σ₂ μ κ).S (σ₁.par σ₂ μ κ).H.own = believed σ₁.S σ₁.H.own := by
    funext i
    simp only [believed]
    exact congrArg (fun b => decide (σ₁.S.kind i = Kind.player) && !b) (hown i)
  unfold EventGameForm.closeWith
  rw [hb]
  show (if believed σ₁.S σ₁.H.own (σ₁.S.owner e) = true then _ else _) = _
  split_ifs with h
  · show (τ₁ e _).map Sum.inl = (τ₁ e _).map Sum.inl
    congr 2
    funext i
    simp only [EventGameForm.infoTuple]
    split_ifs <;> rfl
  · rfl

/-! ### The moves from `fresh` and `in₁ none` -/

/-- **the lift of a move of component 1** to the product with component 2 at `x₂`, from the
phase `φ`: the pre-event state at `in₁ none`, the landing at `fresh` if the move ends the event
and at `in₁ none` otherwise.

* `σ₁`, `σ₂`: the two timed situations over ℝ
* `μ`, `κ`: the matching of movers and its way back
* `x₂`: the state of component 2
* `φ`: the phase of the source
* `m`: the move of component 1

The result is a move of the product. -/
noncomputable def parLift (x₂ : σ₂.X) (φ : ParPhase σ₁.S.E σ₁.X σ₂.S.E σ₂.X) (m : Move σ₁.S σ₁.X) :
    Move (σ₁.par σ₂ μ κ).S (σ₁.par σ₂ μ κ).X :=
  ⟨(m.src, x₂, φ), Sum.inl m.e, (m.y, x₂, .in₁ none), Sum.inl m.a,
    (m.dst, x₂, if σ₁.W.wp m.e m.y then .fresh else .in₁ none)⟩

/-- **the moves of the product from `fresh` or `in₁ none` with a static component are the lifted
moves of component 1**, for an expectation, when the product's state policy at the events of
component 1 is that of component 1.

* `σ₁`, `σ₂`: the two timed situations over ℝ
* `μ`, `κ`: the matching of movers and its way back
* `hst`: `σ₂` is static
* `s'`: the state policy of the product
* `s`: the state policy of component 1
* `x₂`: the state of component 2
* `hpol`: at `(inl e, (y, x₂, in₁ none))`, `s'` is the image of `s` at `(e, y)` under `inl`
* `u`: the state of component 1
* `φ`: the phase
* `hφ`: `φ` is `fresh` or `in₁ none`
* `f`: the integrand

The result is `E[f]` under the law of the move of the product from `(u, x₂, φ)` equal to
`E[f ∘ parLift x₂ φ]` under the law of the move of component 1 from `u`. -/
theorem par_expect_moveLaw_static (hst : σ₂.IsStatic)
    (s' : StatePolicy (σ₁.par σ₂ μ κ).S (σ₁.par σ₂ μ κ).X ℝ) (s : StatePolicy σ₁.S σ₁.X ℝ)
    (x₂ : σ₂.X) (hpol : ∀ e y, s' (Sum.inl e) (y, x₂, .in₁ none)
      = (s e y).map (β := (σ₁.par σ₂ μ κ).S.A) Sum.inl)
    (u : σ₁.X) (φ : ParPhase σ₁.S.E σ₁.X σ₂.S.E σ₂.X) (hφ : φ = .fresh ∨ φ = .in₁ none)
    (f : Move (σ₁.par σ₂ μ κ).S (σ₁.par σ₂ μ κ).X → ℝ) :
    ((σ₁.par σ₂ μ κ).W.toEventGameForm.moveLaw s' (u, x₂, φ)).expect f
      = (σ₁.W.toEventGameForm.moveLaw s u).expect fun m => f (parLift σ₁ σ₂ μ κ x₂ φ m) := by
  simp only [EventGameForm.moveLaw, FinDist.expect_bind, FinDist.expect_map]
  rw [show (σ₁.par σ₂ μ κ).W.toEventGameForm.pre (u, x₂, φ) = _ from
    par_pre_static σ₁ σ₂ μ κ hst u x₂ φ hφ, FinDist.expect_map]
  refine FinDist.expect_congr _ _ _ fun p _ _ => ?_
  simp only [hpol]
  refine (FinDist.expect_map _ _ _).trans ?_
  refine FinDist.expect_congr _ _ _ fun a _ _ => ?_
  have hl := par_land_in₁ σ₁ σ₂ μ κ p.1.1 p.1.2 x₂ a.1
  simp only [hl]
  exact FinDist.expect_map _ _ _

/-! ### The capability below a state -/

/-- **the discount weight of a lifted move** is that of the move, when component 2's time is not
after the source's time in component 1.

* `σ₁`, `σ₂`: the two timed situations over ℝ
* `μ`, `κ`: the matching of movers and its way back
* `hA₁`: `σ₁` is admissible
* `ω`: the rate
* `x₂`: the state of component 2
* `φ`: the phase of the source
* `hφ`: `φ` is `fresh` or `in₁ none`
* `m`: the move of component 1
* `hm`: `m` is a move of `σ₁`
* `ht`: the time of `x₂` is at most that of the source of `m`

The result is `levelCEndWeight ω` of the lifted move equal to that of `m`. -/
theorem par_weight_lift (hA₁ : σ₁.Adm) (ω : ℝ) (x₂ : σ₂.X)
    (φ : ParPhase σ₁.S.E σ₁.X σ₂.S.E σ₂.X) (hφ : φ = .fresh ∨ φ = .in₁ none)
    (m : Move σ₁.S σ₁.X) (hm : σ₁.W.IsMove m) (ht : σ₂.t x₂ ≤ σ₁.t m.src) :
    levelCEndWeight ω (σ₁.par σ₂ μ κ).W (parLift σ₁ σ₂ μ κ x₂ φ m)
      = levelCEndWeight ω σ₁.W m := by
  have hmono := levelCEnd_time_mono σ₁.W (fun m hm hwp => (hA₁.2.time m hm).2 hwp)
    hA₁.2.events m hm
  rw [levelCEndWeight_eq σ₁.W ω (fun m hm hwp => (hA₁.2.time m hm).1 hwp) hA₁.1.1.sub m hm]
  have hsrc : parTime σ₁.t σ₂.t ((m.src, x₂, φ) : (σ₁.par σ₂ μ κ).X)
      = max (σ₁.t m.src) (σ₂.t x₂) := by
    rcases hφ with rfl | rfl <;> rfl
  have hhold : (σ₁.par σ₂ μ κ).W.hold (parLift σ₁ σ₂ μ κ x₂ φ m) =
      if σ₁.W.wp m.e m.y then
        WaitLaw.fixed (max (σ₁.t m.dst) (σ₂.t x₂) - max (σ₁.t m.src) (σ₂.t x₂))
      else WaitLaw.none := by
    change (if (σ₁.par σ₂ μ κ).W.wp (Sum.inl m.e) (m.y, x₂, .in₁ none) then
      WaitLaw.fixed (parTime σ₁.t σ₂.t ((m.dst, x₂, if σ₁.W.wp m.e m.y then .fresh else .in₁ none) :
        (σ₁.par σ₂ μ κ).X) - parTime σ₁.t σ₂.t ((m.src, x₂, φ) : (σ₁.par σ₂ μ κ).X))
      else WaitLaw.none) = _
    rw [par_wp_in₁, hsrc]
    split_ifs <;> rfl
  rw [levelCEndWeight, hhold]
  split_ifs with hw
  · rw [levelCEnd_discount_fixed, max_eq_left ht, max_eq_left (ht.trans hmono)]
  · exact levelCEnd_discount_none _ _

/-- **the capability below a state of the product with a static component is that of
component 1**, with the discount weights of `levelCEndGAC ω`, from the phases `fresh` and
`in₁ none`, for a target of the product that reads component 1's state there.

* `n`: the number of humans
* `u`: the state of component 1
* `σ₁`, `σ₂`: the two timed situations over ℝ
* `μ`, `κ`: the matching of movers and its way back
* `hA₁`: `σ₁` is admissible
* `hst`: `σ₂` is static
* `hR`: the rank of the product decreases along its moves
* `ω`: the rate
* `s'`: the state policy of the product
* `hs'`: `s'` is on the menu of the product
* `s`: the state policy of component 1
* `hs`: `s` is on the menu of component 1
* `x₂`: the state of component 2
* `hpol`: at `(inl e, (y, x₂, in₁ none))`, `s'` is the image of `s` at `(e, y)` under `inl`
* `T'`: the target in the product
* `T`: the target in component 1
* `hT`: `T'` at `(v, x₂, φ)` is `T v`

The result: for every `n`, every state `u` of component 1 of rank at most `n` whose time is not
before that of `x₂`, and the phases `fresh` and `in₁ none`, the capability below `(u, x₂, φ)` in
the product is that below `u` in `σ₁`. -/
theorem par_gacBelow_static (hA₁ : σ₁.Adm) (hst : σ₂.IsStatic)
    (hR : (σ₁.par σ₂ μ κ).W.toEventGameForm.RankLaw) (ω : ℝ)
    (s' : StatePolicy (σ₁.par σ₂ μ κ).S (σ₁.par σ₂ μ κ).X ℝ)
    (hs' : s'.OnMenu (σ₁.par σ₂ μ κ).W.toEventGameForm)
    (s : StatePolicy σ₁.S σ₁.X ℝ) (hs : s.OnMenu σ₁.W.toEventGameForm) (x₂ : σ₂.X)
    (hpol : ∀ e y, s' (Sum.inl e) (y, x₂, .in₁ none)
      = (s e y).map (β := (σ₁.par σ₂ μ κ).S.A) Sum.inl)
    (T' : (σ₁.par σ₂ μ κ).X → Bool) (T : σ₁.X → Bool) (hT : ∀ v φ, T' (v, x₂, φ) = T v) :
    ∀ n (u : σ₁.X), σ₁.W.rank u ≤ n → σ₂.t x₂ ≤ σ₁.t u →
      ∀ φ : ParPhase σ₁.S.E σ₁.X σ₂.S.E σ₂.X, (φ = .fresh ∨ φ = .in₁ none) →
      (σ₁.par σ₂ μ κ).W.toEventGameForm.gacBelow (levelCEndWeight ω (σ₁.par σ₂ μ κ).W) s' T'
          (fun _ => 0) (u, x₂, φ)
        = σ₁.W.toEventGameForm.gacBelow (levelCEndWeight ω σ₁.W) s T (fun _ => 0) u := by
  have hR₁ : σ₁.W.toEventGameForm.RankLaw := hA₁.1.1.gameWF.rank_lt
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u hu ht φ hφ
  rw [EventGameForm.gacBelow_eq _ hR _ _ hs' _ _ (u, x₂, φ),
    EventGameForm.gacBelow_eq _ hR₁ _ _ hs _ _ u]
  simp only [ite_self, zero_add, EventGameForm.moveLawAt, FinDist.expect_reweight]
  rw [par_expect_moveLaw_static σ₁ σ₂ μ κ hst s' s x₂ hpol u φ hφ]
  refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
  obtain ⟨hsrc, hmv, -⟩ := σ₁.W.toEventGameForm.moveLaw_charges hs ⟨p.2, hp, hp0⟩
  have hlt := hR₁ p.1 hmv
  rw [hsrc] at hlt
  have hmono := levelCEnd_time_mono σ₁.W (fun m hm hwp => (hA₁.2.time m hm).2 hwp)
    hA₁.2.events p.1 hmv
  rw [hsrc] at hmono
  rw [par_weight_lift σ₁ σ₂ μ κ hA₁ ω x₂ φ hφ p.1 hmv (hsrc ▸ ht)]
  have hhit : (σ₁.par σ₂ μ κ).W.toEventGameForm.hit T' (parLift σ₁ σ₂ μ κ x₂ φ p.1)
      = σ₁.W.toEventGameForm.hit T p.1 := by
    change ((σ₁.par σ₂ μ κ).W.wp (Sum.inl p.1.e) (p.1.y, x₂, .in₁ none) &&
      T' (p.1.dst, x₂, if σ₁.W.wp p.1.e p.1.y then .fresh else .in₁ none)) = _
    rw [par_wp_in₁, hT]
    rfl
  rw [hhit]
  split_ifs
  · rfl
  · congr 1
    exact ih _ (lt_of_lt_of_le hlt hu) p.1.dst le_rfl (ht.trans hmono) _
      (by split_ifs <;> simp)

/-- **the capability at a state of the product with a static component is that of component 1**
(`par_gacBelow_static`, with the target checked first).

* `σ₁`, `σ₂`: the two timed situations over ℝ
* `μ`, `κ`: the matching of movers and its way back
* `hA₁`: `σ₁` is admissible
* `hst`: `σ₂` is static
* `hR`: the rank of the product decreases along its moves
* `ω`: the rate
* `s'`: the state policy of the product
* `hs'`: `s'` is on the menu of the product
* `s`: the state policy of component 1
* `hs`: `s` is on the menu of component 1
* `x₂`: the state of component 2
* `hpol`: at `(inl e, (y, x₂, in₁ none))`, `s'` is the image of `s` at `(e, y)` under `inl`
* `T'`: the target in the product
* `T`: the target in component 1
* `hT`: `T'` at `(v, x₂, φ)` is `T v`
* `u`: the state of component 1
* `ht`: the time of `x₂` is at most that of `u`
* `φ`: the phase
* `hφ`: `φ` is `fresh` or `in₁ none`

The result is the capability at `(u, x₂, φ)` in the product equal to that at `u` in `σ₁`. -/
theorem par_gac_static (hA₁ : σ₁.Adm) (hst : σ₂.IsStatic)
    (hR : (σ₁.par σ₂ μ κ).W.toEventGameForm.RankLaw) (ω : ℝ)
    (s' : StatePolicy (σ₁.par σ₂ μ κ).S (σ₁.par σ₂ μ κ).X ℝ)
    (hs' : s'.OnMenu (σ₁.par σ₂ μ κ).W.toEventGameForm)
    (s : StatePolicy σ₁.S σ₁.X ℝ) (hs : s.OnMenu σ₁.W.toEventGameForm) (x₂ : σ₂.X)
    (hpol : ∀ e y, s' (Sum.inl e) (y, x₂, .in₁ none)
      = (s e y).map (β := (σ₁.par σ₂ μ κ).S.A) Sum.inl)
    (T' : (σ₁.par σ₂ μ κ).X → Bool) (T : σ₁.X → Bool) (hT : ∀ v φ, T' (v, x₂, φ) = T v)
    (u : σ₁.X) (ht : σ₂.t x₂ ≤ σ₁.t u) (φ : ParPhase σ₁.S.E σ₁.X σ₂.S.E σ₂.X)
    (hφ : φ = .fresh ∨ φ = .in₁ none) :
    (σ₁.par σ₂ μ κ).W.toEventGameForm.gac (levelCEndWeight ω (σ₁.par σ₂ μ κ).W) s' T'
        (fun _ => 0) (u, x₂, φ)
      = σ₁.W.toEventGameForm.gac (levelCEndWeight ω σ₁.W) s T (fun _ => 0) u := by
  unfold EventGameForm.gac
  rw [hT]
  split_ifs
  · rfl
  · exact par_gacBelow_static σ₁ σ₂ μ κ hA₁ hst hR ω s' hs' s hs x₂ hpol T' T hT _ u le_rfl ht φ hφ

end TimedSit

namespace EventGameForm

variable {S : GameSig} {X D : Type} (G : EventGameForm S X ℝ D)

/-- **the capability for a target that is never met is 0**, for every weight, with the
continuation 0.

* `n`: the number of humans
* `u`: a state
* `S`, `X`, `D`: the signature, the states and the laws of waiting times (implicit)
* `G`: the event game form over ℝ
* `hR`: the rank decreases along the moves
* `w`: the weight of each move
* `s`: the state policy
* `hs`: `s` is on the menu

The result: for every `n` and every state `u` of rank at most `n`, the capability for the
constantly false target at `u` is 0. -/
theorem gac_false_eq_zero (hR : G.RankLaw) (w : Move S X → ℝ) (s : StatePolicy S X ℝ)
    (hs : s.OnMenu G) :
    ∀ n (u : X), G.rank u ≤ n → G.gac w s (fun _ => false) (fun _ => 0) u = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u hu
  simp only [gac, Bool.false_eq_true, ↓reduceIte]
  rw [G.gacBelow_eq hR w s hs]
  simp only [ite_self, zero_add, moveLawAt, FinDist.expect_reweight]
  rw [FinDist.expect_congr _ _ (fun _ => 0) fun p hp hp0 => ?_]
  · simp [FinDist.expect]
  obtain ⟨hsrc, hmv, -⟩ := G.moveLaw_charges hs ⟨p.2, hp, hp0⟩
  have hlt := hR p.1 hmv
  rw [hsrc] at hlt
  have h0 := ih _ (lt_of_lt_of_le hlt hu) p.1.dst le_rfl
  simp only [gac, Bool.false_eq_true, ↓reduceIte] at h0
  simp [hit, h0]

end EventGameForm

/-! ### The object for pairs of goals -/

namespace TimedSit

variable (σ₁ σ₂ : TimedSit ℝ) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M)

/-- **the own movers of the product are those of component 1** in a composition with a static
component: in both the robot is the one own mover.

* `σ₁`, `σ₂`: the two timed situations over ℝ
* `μ`, `κ`: the matching of movers and its way back
* `x₁`, `x₂`: the start states (implicit)
* `hP`: the composition with a static component (`StaticPairSM`)
* `i`: a mover

The result is `(σ₁.H.own i && σ₂.H.own (μ i)) = σ₁.H.own i`. -/
theorem par_own_eq {x₁ : σ₁.X} {x₂ : σ₂.X} (hP : StaticPairSM σ₁ σ₂ μ κ x₁ x₂) (i : σ₁.S.M) :
    (σ₁.H.own i && σ₂.H.own (μ i)) = σ₁.H.own i :=
  Bool.eq_iff_iff.2 ((hP.2.2.1.1.1.robot i).trans (hP.1.1.1.robot i).symm)

/-- **the object for a pair of goals in a composition with a static component**: at
`(x₁, x₂, fresh)`, `levelCEndGAC ω` for the pair `(g₁, g₂)` of listed goals of a counted human is
the object for `g₁` at `x₁` in `σ₁` if `g₂` holds at `x₂`, and 0 otherwise.

* `σ₁`, `σ₂`: the two timed situations over ℝ
* `μ`, `κ`: the matching of movers and its way back
* `ω`: the rate
* `x₁`, `x₂`: the start states (implicit)
* `hP`: the composition with a static component (`StaticPairSM`)
* `h`: the counted human (implicit)
* `hh`: `h` is counted in `σ₁`
* `gs₁`, `tg₁`, `vol₁`: the listed goals of `h` in `σ₁`, their targets and volumes (implicit)
* `hL₁`: the goal set of `h` in `σ₁` is that list
* `gs₂`, `tg₂`, `vol₂`: the listed goals of `μ h` in `σ₂` (implicit)
* `hL₂`: the goal set of `μ h` in `σ₂` is that list
* `g₁`: a goal of `h` in `σ₁` (implicit)
* `hg₁`: `g₁` is listed
* `g₂`: a goal of `μ h` in `σ₂` (implicit)
* `hg₂`: `g₂` is listed

The result is `C^{(g₁, g₂)}(x₁, x₂, fresh) = if g₂ holds at x₂ then C^{g₁}(x₁) else 0`. -/
theorem par_capv_static (ω : ℝ) {x₁ : σ₁.X} {x₂ : σ₂.X} (hP : StaticPairSM σ₁ σ₂ μ κ x₁ x₂)
    {h : σ₁.S.M} (hh : h ∈ σ₁.humans) {gs₁ : List σ₁.Γ} {tg₁ : σ₁.Γ → σ₁.X → Bool}
    {vol₁ : σ₁.Γ → ℝ} (hL₁ : σ₁.H.goals h = GoalSet.listed gs₁ tg₁ vol₁) {gs₂ : List σ₂.Γ}
    {tg₂ : σ₂.Γ → σ₂.X → Bool} {vol₂ : σ₂.Γ → ℝ}
    (hL₂ : σ₂.H.goals (μ h) = GoalSet.listed gs₂ tg₂ vol₂) {g₁ : σ₁.Γ} (hg₁ : g₁ ∈ gs₁)
    {g₂ : σ₂.Γ} (hg₂ : g₂ ∈ gs₂) :
    (σ₁.par σ₂ μ κ).capv (levelCEndGAC ω) h (g₁, g₂) (x₁, x₂, .fresh)
      = if tg₂ g₂ x₂ then σ₁.capv (levelCEndGAC ω) h g₁ x₁ else 0 := by
  have hown := par_own_eq σ₁ σ₂ μ κ hP
  obtain ⟨hA₁, -, hPA, hst, hs₁, -, ht, -⟩ := hP
  have hSM := hPA.1.1
  have hL : (σ₁.par σ₂ μ κ).H.goals h
      = (GoalSet.listed gs₁ tg₁ vol₁).par (GoalSet.listed gs₂ tg₂ vol₂) := by
    change (σ₁.H.goals h).par (σ₂.H.goals (μ h)) = _
    rw [hL₁, hL₂]
  have hmean : ((σ₁.par σ₂ μ κ).H.goals h).meaning (g₁, g₂)
      = .reach (fun x => tg₁ g₁ x.1 && tg₂ g₂ x.2.1) := by
    rw [hL]
    rfl
  have haims : ((σ₁.par σ₂ μ κ).H.goals h).aims (g₁, g₂) = [(g₁, g₂)] := by
    rw [hL]
    rfl
  have hgoal' : (σ₁.par σ₂ μ κ).IsGoal h (g₁, g₂) := ⟨hh, by rw [hL]; exact ⟨hg₁, hg₂⟩⟩
  have hgoal₁ : σ₁.IsGoal h g₁ := ⟨hh, by rw [hL₁]; exact hg₁⟩
  obtain ⟨-, -, hσ'⟩ := SemiMarkovSit.levelCEnd_goal hPA.1 hgoal' (x₁, x₂, .fresh)
  obtain ⟨-, -, hσ₁⟩ := SemiMarkovSit.levelCEnd_goal hA₁.1 hgoal₁ x₁
  have hmean₁ : (σ₁.H.goals h).meaning g₁ = .reach (tg₁ g₁) := by
    rw [hL₁]
    rfl
  have haims₁ : (σ₁.H.goals h).aims g₁ = [g₁] := by
    rw [hL₁]
    rfl
  unfold SemiMarkovSit.capv
  rw [levelCEndGAC_val_eq _ _ _ _ _ ω hmean haims
      (levelCEnd_not_sub_of_start _ hSM.starts (x := (x₁, x₂, .fresh)) rfl),
    levelCEndGAC_val_eq _ _ _ _ _ ω hmean₁ haims₁
      (levelCEnd_not_sub_of_start _ hA₁.1.1.starts hs₁)]
  have hpol : ∀ e y, (σ₁.par σ₂ μ κ).H.aimed (σ₁.par σ₂ μ κ).W.toEventGameForm
      (σ₁.par σ₂ μ κ).π h (g₁, g₂) (Sum.inl e) (y, x₂, .in₁ none)
        = (σ₁.H.aimed σ₁.W.toEventGameForm σ₁.π h g₁ e y).map
          (β := (σ₁.par σ₂ μ κ).S.A) Sum.inl := fun e y =>
    par_closeWith_inl σ₁ σ₂ μ κ hown (σ₁.H.cond h g₁) (σ₂.H.cond (μ h) g₂) e (y, x₂, .in₁ none)
  split_ifs with h2
  · exact par_gac_static σ₁ σ₂ μ κ hA₁ hst hSM.gameWF.rank_lt ω _ hσ'.onMenu _ hσ₁.onMenu x₂
      hpol _ (tg₁ g₁) (fun v φ => by simp [h2]) x₁ ht.ge .fresh (Or.inl rfl)
  · rw [par_gac_static σ₁ σ₂ μ κ hA₁ hst hSM.gameWF.rank_lt ω _ hσ'.onMenu _ hσ₁.onMenu x₂
      hpol _ (fun _ => false) (fun v φ => by simp [h2]) x₁ ht.ge .fresh (Or.inl rfl)]
    exact EventGameForm.gac_false_eq_zero _ hA₁.1.1.gameWF.rank_lt _ _ hσ₁.onMenu _ x₁ le_rfl

end TimedSit

end SafeAgents

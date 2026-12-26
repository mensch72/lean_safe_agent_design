import SafeAgents.Power.Axioms.SMEvChainPlay

/-!
# The plain law of a race product with a static component

A race product `σ₁.par σ₂ μ κ` whose second component is static (`TimedSit.IsStatic`) runs, from
`(u, x₂, fresh)`, the plays of `σ₁` with `σ₂` standing still at `x₂`
(`SafeAgents/Power/Axioms/SMSuffStatic.lean`). Here the laws of the histories are compared, for
an expectation with values in a module.

* The law of a move (`TimedSit.par_expect_moveLaw_static_mod`) and the law of the histories with
  any fuel (`TimedSit.par_expect_pathLaw_static`) of the product are those of `σ₁`, carried by the
  lift `SMEvChain.parLiftHist`.
* The plain law of the product from `(u, x₂, fresh)` is that of `σ₁` from `u`, lifted, when the
  own movers of the product are those of `σ₁` and `x₂` has the rank 0
  (`TimedSit.par_expect_plainLaw_static`).
* The law of the value of a play as an expectation (`valueLaw_eq_expect`), the realised laws of
  `SMLPAtEv` are lotteries (`smLPAtEv_mem`), and at a terminal state the hitting time is 0 or
  none (`TimedSit.expect_hitTimeLaw_terminal`), so that a capability of the form `SMGACForm` is 1
  or 0 there (`TimedSit.capv_terminal`).
-/

namespace SafeAgents

namespace TimedSit

variable (σ₁ σ₂ : TimedSit ℝ) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M)

/-- **the moves of the product from `fresh` or `in₁ none` with a static component are the lifted
moves of component 1**, for an expectation with values in a module (`par_expect_moveLaw_static`
with real values).

* `σ₁`, `σ₂`: the two timed situations over ℝ
* `μ`, `κ`: the matching of movers and its way back
* `V`: the values of the integrand (implicit)
* `[AddCommMonoid V]`, `[Module ℝ V]`: `V` is a module over ℝ
* `hst`: `σ₂` is static
* `s'`: the state policy of the product
* `s`: the state policy of component 1
* `x₂`: the state of component 2
* `hpol`: at the events of component 1, `s'` is `s` carried to the product actions
* `u`: the state of component 1
* `φ`: the phase
* `hφ`: `φ` is `fresh` or `in₁ none`
* `f`: the integrand

The result is `E[f]` under the law of the move of the product from `(u, x₂, φ)` equal to
`E[f ∘ parLift x₂ φ]` under the law of the move of component 1 from `u`. -/
theorem par_expect_moveLaw_static_mod {V : Type} [AddCommMonoid V] [Module ℝ V]
    (hst : σ₂.IsStatic) (s' : StatePolicy (σ₁.par σ₂ μ κ).S (σ₁.par σ₂ μ κ).X ℝ)
    (s : StatePolicy σ₁.S σ₁.X ℝ) (x₂ : σ₂.X) (hpol : ∀ e y, s' (Sum.inl e) (y, x₂, .in₁ none)
      = (s e y).map (β := (σ₁.par σ₂ μ κ).S.A) Sum.inl)
    (u : σ₁.X) (φ : ParPhase σ₁.S.E σ₁.X σ₂.S.E σ₂.X) (hφ : φ = .fresh ∨ φ = .in₁ none)
    (f : Move (σ₁.par σ₂ μ κ).S (σ₁.par σ₂ μ κ).X → V) :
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

/-- **the histories of the product from `fresh` or `in₁ none` with a static component are the
lifted histories of component 1**, for every fuel and an expectation with values in a module.

* `n`: the number of humans
* `u`: the state of component 1
* `φ`: the phase
* `σ₁`, `σ₂`: the two timed situations over ℝ
* `μ`, `κ`: the matching of movers and its way back
* `V`: the values of the integrand (implicit)
* `[AddCommMonoid V]`, `[Module ℝ V]`: `V` is a module over ℝ
* `hst`: `σ₂` is static
* `s'`: the state policy of the product
* `s`: the state policy of component 1
* `x₂`: the state of component 2
* `hpol`: at the events of component 1, `s'` is `s` carried to the product actions

The result: for every fuel `n`, state `u`, phase `φ` that is `fresh` or `in₁ none` and integrand
`F`, `E[F]` under the law of the histories of the product from `(u, x₂, φ)` is
`E[F ∘ parLiftHist x₂ φ]` under that of component 1 from `u`. -/
theorem par_expect_pathLaw_static {V : Type} [AddCommMonoid V] [Module ℝ V]
    (hst : σ₂.IsStatic) (s' : StatePolicy (σ₁.par σ₂ μ κ).S (σ₁.par σ₂ μ κ).X ℝ)
    (s : StatePolicy σ₁.S σ₁.X ℝ) (x₂ : σ₂.X) (hpol : ∀ e y, s' (Sum.inl e) (y, x₂, .in₁ none)
      = (s e y).map (β := (σ₁.par σ₂ μ κ).S.A) Sum.inl) :
    ∀ (n : ℕ) (u : σ₁.X) (φ : ParPhase σ₁.S.E σ₁.X σ₂.S.E σ₂.X), (φ = .fresh ∨ φ = .in₁ none) →
      ∀ F : List (Move (σ₁.par σ₂ μ κ).S (σ₁.par σ₂ μ κ).X) → V,
      ((σ₁.par σ₂ μ κ).W.toEventGameForm.pathLaw s' n (u, x₂, φ)).expect F
        = (σ₁.W.toEventGameForm.pathLaw s n u).expect fun l =>
            F (SMEvChain.parLiftHist σ₁ σ₂ μ κ x₂ φ l) := by
  intro n
  induction n with
  | zero =>
    intro u φ _ F
    simp only [EventGameForm.pathLaw, FinDist.expect_pure]
    rfl
  | succ n ih =>
    intro u φ hφ F
    simp only [EventGameForm.pathLaw]
    rw [SMEvChain.par_isTerminal_static σ₁ σ₂ μ κ hst u x₂ φ hφ]
    split_ifs with ht
    · simp only [FinDist.expect_pure]
      rfl
    · rw [FinDist.expect_bind, FinDist.expect_bind,
        par_expect_moveLaw_static_mod σ₁ σ₂ μ κ hst s' s x₂ hpol u φ hφ]
      refine FinDist.expect_congr _ _ _ fun p _ _ => ?_
      rw [FinDist.expect_map, FinDist.expect_map]
      exact ih p.1.dst (if σ₁.W.wp p.1.e p.1.y then .fresh else .in₁ none)
        (by split_ifs <;> simp) _

/-- **the plain law of the product from `(u, x₂, fresh)` with a static component is that of
component 1 from `u`, lifted**, when the own movers of the product are those of component 1 and
`x₂` has the rank 0, for an expectation with values in a module.

* `σ₁`, `σ₂`: the two timed situations over ℝ
* `μ`, `κ`: the matching of movers and its way back
* `V`: the values of the integrand (implicit)
* `[AddCommMonoid V]`, `[Module ℝ V]`: `V` is a module over ℝ
* `hst`: `σ₂` is static
* `hown`: the own movers of the product (own in both components) are those of component 1
* `x₂`: the state of component 2
* `hr`: `x₂` has the rank 0
* `u`: the state of component 1
* `F`: the integrand

The result is `E[F]` under the plain law of the product from `(u, x₂, fresh)` equal to
`E[F ∘ parLiftHist x₂ fresh]` under the plain law of `σ₁` from `u`. -/
theorem par_expect_plainLaw_static {V : Type} [AddCommMonoid V] [Module ℝ V]
    (hst : σ₂.IsStatic) (hown : ∀ i, (σ₁.H.own i && σ₂.H.own (μ i)) = σ₁.H.own i) (x₂ : σ₂.X)
    (hr : σ₂.W.rank x₂ = 0) (u : σ₁.X)
    (F : List (Move (σ₁.par σ₂ μ κ).S (σ₁.par σ₂ μ κ).X) → V) :
    ((σ₁.par σ₂ μ κ).plainLaw (u, x₂, .fresh)).expect F
      = (σ₁.plainLaw u).expect fun l => F (SMEvChain.parLiftHist σ₁ σ₂ μ κ x₂ .fresh l) := by
  have hrk : (σ₁.par σ₂ μ κ).W.toEventGameForm.rank (u, x₂, .fresh) = σ₁.W.rank u := by
    show σ₁.W.rank u + σ₂.W.rank x₂ = _
    rw [hr, Nat.add_zero]
  unfold SemiMarkovSit.plainLaw EventGameForm.pathLawFrom
  rw [hrk]
  exact par_expect_pathLaw_static σ₁ σ₂ μ κ hst _ _ x₂
    (fun e y => par_closeWith_inl σ₁ σ₂ μ κ hown σ₁.H.joint σ₂.H.joint e (y, x₂, .in₁ none))
    _ u .fresh (Or.inl rfl) F

/-- **At a terminal state the hitting time is 0 or none**: the law of the histories is the empty
history, whose one start state is the state itself.

* `σ`: the timed situation over ℝ
* `h`: the human
* `g`: the goal
* `x`: the state
* `hx`: `x` is terminal
* `F`: the integrand on the hitting times

The result is `E[F]` under `σ.hitTimeLaw h g x` equal to `F (some 0)` if the target of `g`
holds at `x` and to `F none` otherwise. -/
theorem expect_hitTimeLaw_terminal (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X)
    (hx : σ.W.isTerminal x = true) (F : Option ℝ → ℝ) :
    (σ.hitTimeLaw h g x).expect F = F (if σ.target h g x = true then some 0 else none) := by
  have hl : σ.law h g x = FinDist.pure [] := by
    unfold SemiMarkovSit.law EventGameForm.pathLawFrom
    cases σ.W.toEventGameForm.rank x with
    | zero => rfl
    | succ n =>
      simp only [EventGameForm.pathLaw, hx, ↓reduceIte]
  rw [TimedSit.hitTimeLaw, FinDist.expect_map, hl, FinDist.expect_pure]
  congr 1
  by_cases hg : σ.target h g x = true
  · simp [EventGameForm.hitTimeIn, EventGameForm.startSeq, hg]
  · simp [EventGameForm.hitTimeIn, EventGameForm.startSeq, hg]

/-- **At a terminal start state a capability of the form `SMGACForm` is 1 or 0**: 1 if the
target holds there and 0 otherwise, for values in `[0, 1]` (`expect_hitTimeLaw_terminal`).

* `C`: the capability object (implicit)
* `hF`: `C` has the form `SMGACForm`
* `hmem`: `C` lies in `[0, 1]` at the start states of the admissible timed situations
* `σ`: the timed situation over ℝ
* `h`: the human
* `g`: the goal
* `x`: the state
* `hA`: `σ` is admissible
* `hg`: `g` is a goal of the counted human `h`
* `hx`: `x` is a start state
* `ht`: `x` is terminal

The result is `σ.capv C h g x = if σ.target h g x then 1 else 0`. -/
theorem capv_terminal {C : GACObject ℝ} (hF : SMGACForm C)
    (hmem : ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true → σ.capv C h g x ∈ Set.Icc (0 : ℝ) 1)
    (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X) (hA : σ.Adm) (hg : σ.IsGoal h g)
    (hx : σ.start x = true) (ht : σ.W.isTerminal x = true) :
    σ.capv C h g x = if σ.target h g x = true then 1 else 0 := by
  obtain ⟨f, a, -, hfm, hf0, hf1, -, -, hform⟩ := hF
  have he := hform σ h g x hA hg hx
  rw [expect_hitTimeLaw_terminal σ h g x ht] at he
  have hm := hmem σ h g x hA hg hx
  split_ifs with htg
  · simp only [htg, ↓reduceIte] at he
    refine hfm.injOn hm ⟨zero_le_one, le_rfl⟩ (he.trans ?_)
    rw [hf1]
    exact Real.rpow_zero a
  · simp only [htg, Bool.false_eq_true, ↓reduceIte] at he
    exact hfm.injOn hm ⟨le_rfl, zero_le_one⟩ (he.trans hf0.symm)

end TimedSit

/-- **The law of the value of a play as an expectation**: the expectation of the point masses at
the values.

* `α`: the outcomes (implicit)
* `d`: the finite law of the outcomes
* `v`: the value of each outcome

The result is `valueLaw d v = E_d[δ_{v}]`. -/
theorem valueLaw_eq_expect {α : Type} (d : FinDist ℝ α) (v : α → ℝ) :
    valueLaw d v = d.expect fun a => Finsupp.single (v a) (1 : ℝ) := by
  rw [valueLaw, FinDist.toFinsupp, FinDist.expect_map]

/-- **The realised laws of T per event are lotteries**: the plain law of an admissible
situation is a probability (`EventGameForm.pathLaw_isProb`), and so is its image.

* `T`: the trajectory-specific object (implicit)
* `L`: the long-term object (implicit)
* `ℓ`: the law (implicit)
* `v`: the value of L (implicit)
* `h`: `SMLPAtEv T L ℓ v`

The result is `ℓ ∈ finLotteries univ`. -/
theorem smLPAtEv_mem {T : TPObject ℝ} {L : LPObject ℝ} {ℓ : Meas ℝ ℝ} {v : ℝ}
    (h : SMLPAtEv T L ℓ v) : ℓ ∈ finLotteries Set.univ := by
  obtain ⟨σ, x, hA, -, -, -, rfl, -⟩ := h
  have hp := σ.W.toEventGameForm.pathLaw_isProb hA.1.1.gameWF _
    (HumanModel.plain_isPolicy hA.1.1.dataWF.1 hA.1.2.1) (σ.W.toEventGameForm.rank x) x
  exact mem_finLotteries_iff.2 ⟨(hp.map _).toFinsupp, fun _ _ => Set.mem_univ _⟩

end SafeAgents

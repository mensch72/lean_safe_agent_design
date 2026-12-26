import Trial.Mind.InferenceFixed

/-!
# Trial: A Bayesian player that reads its own action: recursive and linear value of a plan agree

* `sophFixed_eq_linear_bayes`: with the rule `UpdateRule.ownInput r dec bayes`, from the point
  mass at the start, the sophisticated value of a fixed procedure is its linear value, if the
  sensor shows `r` its own play.  The statement is the one of plan task 2.7, unchanged: the start
  memory lists the start state only, so the first repair of `Trial/Mind/InferenceFixed.lean` asks
  nothing more than that the rank of the start is at most the horizon.
* `ownInput_bayes_isBeliefAt`: under this rule every memory is the belief given the memory, for
  every procedure, although the procedure reads the memory.

Neither rests on `Filter.exact` or `fwd_factor` (`Trial/Mind/Belief.lean`, task 5.2): the route is
by one step at a time.

* `isBeliefAt_of_step`: **exactness from one step**: if at every memory that is a probability the
  meaning of the updated memory is a posterior of the forward step on the form with a mind, then
  from a memory that means the start state every memory is the belief given the memory.  The state
  policy may read the memory.
* `map_fst_bayesStep_withMind`: one forward step under a procedure that reads the memory is the
  step with the own action as an input times the weight that the procedure gives to the action
  shown (the form of `fwd_factor` for one reading, for the form with a mind).
* `ownInput_bayes_succ`: at the readings of moves the rule believes only successors.  At other
  readings it need not: a reading may show an action off the menu.
* `expect_bayesStep`, `bayesStep_toFinsupp_nonNeg`: the forward step, unfolded and non-negative.
-/

namespace SafeAgents
namespace Mind

open EventGameForm

variable {S : GameSig} {X K D Ω : Type}

/-! ### The forward step -/

/-- the mean over one forward step of the filter, unfolded into the belief, the draw, the action
and the landing.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Semiring K]`: sums and products of weights
* `[DecidableEq Ω]`: the test of the reading
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the form
* `σ`: the state policy
* `see`: the sensor
* `b`: the belief
* `ω`: the reading
* `f`: the integrand, a function of the landing state

The result is the equation of `(bayesStep G σ see b ω).expect f` and the iterated mean of `f` at
the moves with the reading `ω`. -/
theorem expect_bayesStep [Semiring K] [DecidableEq Ω] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω) (b : FinDist K X)
    (ω : Ω) (f : X → V) :
    (bayesStep G σ see b ω).expect f
      = b.expect fun x => (G.pre x).expect fun p => (σ p.1 p.2).expect fun a =>
          (G.land p.1 p.2 a).expect fun x' => if see p.1 p.2 a x' = ω then f x' else 0 := by
  rw [bayesStep, FinDist.expect_map, expect_filter_ite _ fun m => see.ofMove m = ω]
  simp only [FinDist.expect_bind, FinDist.expect_map, moveLaw, Sensor.ofMove]
  rfl

/-- the forward step of a belief that is non-negative as a measure is so (compare
`bayesStep_nonNeg`, on the lists).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring of weights
* `[DecidableEq Ω]`: the test of the reading
* `G`: the form
* `σ`: the state policy
* `see`: the sensor
* `hm`: every law of one move is non-negative
* `b`: the belief
* `hb`: `b` is non-negative as a measure
* `ω`: the reading

The result is `Meas.NonNeg (bayesStep G σ see b ω).toFinsupp`. -/
theorem bayesStep_toFinsupp_nonNeg [Semiring K] [PartialOrder K] [IsOrderedRing K]
    [DecidableEq Ω] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)
    (hm : ∀ x, (G.moveLaw σ x).NonNeg) (b : FinDist K X) (hb : Meas.NonNeg b.toFinsupp) (ω : Ω) :
    Meas.NonNeg (bayesStep G σ see b ω).toFinsupp := by
  have hq : Meas.NonNeg (b.bind (G.moveLaw σ)).toFinsupp := by
    rw [FinDist.toFinsupp_bind]
    exact Meas.NonNeg.bind hb fun x _ => (hm x).toFinsupp
  rw [bayesStep, FinDist.toFinsupp_map, FinDist.toFinsupp_filter, Meas.map_eq_bind]
  refine Meas.NonNeg.bind (fun m => ?_) fun m _ => (Meas.isProb_pure m.dst).1
  rw [Finsupp.filter_apply]
  split_ifs
  · exact hq m
  · exact le_rfl

/-! ### Exactness from one step -/

/-- **exactness from one step**: if at every memory whose meaning is a probability the meaning of
the updated memory is a posterior of the forward step on the form with a mind, and the start
memory means the start state, then every memory is the belief given the memory.  The state policy
may read the memory (`Filter.exact` states this for a policy that does not).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`: the test of the reading
* `Mem`: the memories
* `[DecidableEq Mem]`: the fibres of the memory
* `G`: the form
* `see`: the sensor
* `upd`: the update of the memory
* `τ`: the state policy of the form with a mind
* `hG`: `G` is well formed
* `hτ`: τ is a policy at the draws of the form with a mind
* `bel`: the meaning of each memory, a belief
* `hstep`: the condition on one step, at the belief `bel μ` paired with the memory `μ`
* `x₀`: the start state
* `μ₀`: the start memory
* `h₀`: the meaning of `μ₀` is a posterior of the point mass at `x₀`

The result is `IsBeliefAt` on `withMind G see upd` under `τ` from `(x₀, μ₀)`, about the first
component, with the meaning `bel`. -/
theorem isBeliefAt_of_step [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    [DecidableEq Ω] {Mem : Type} [DecidableEq Mem] (G : EventGameForm S X K D)
    (see : Sensor S X Ω) (upd : Mem → Ω → Mem) (τ : StatePolicy S (X × Mem) K) (hG : G.WF)
    (hτ : τ.IsPolicyAtDraws (withMind G see upd)) (bel : Mem → FinDist K X)
    (hstep : ∀ μ, Meas.IsProb (bel μ).toFinsupp → ∀ ω, IsPosteriorOf (bel (upd μ ω)).toFinsupp
      (Meas.map Prod.fst (bayesStep (withMind G see upd) τ (see.comap Prod.fst)
        ((bel μ).map fun x => (x, μ)) ω).toFinsupp))
    (x₀ : X) (μ₀ : Mem) (h₀ : IsPosteriorOf (bel μ₀).toFinsupp (Meas.pure x₀)) :
    IsBeliefAt (withMind G see upd) τ (x₀, μ₀) Prod.snd Prod.fst bel := by
  classical
  let H := withMind G see upd
  have hHr : H.RankLaw := withMind_rankLaw G see _ hG.rank_lt
  have hHn := moveLaw_nonNeg H τ (withMind_wf G see _ hG) hτ
  intro μ' x'
  -- the defect of the equation at `(μ', x')`, a linear functional of the measure
  let D' : Meas K (X × Mem) →ₗ[K] K :=
    (bel μ').toFinsupp x' • Finsupp.linearCombination K (fun z => if z.2 = μ' then (1 : K) else 0)
      - Finsupp.linearCombination K fun z => if z.2 = μ' ∧ z.1 = x' then (1 : K) else 0
  have hD : ∀ j, D' j = (bel μ').toFinsupp x' * Meas.mass (Meas.map Prod.fst
      (fibre Prod.snd j μ')) - Meas.map Prod.fst (fibre Prod.snd j μ') x' := fun j => by
    rw [mass_map_fibre, map_fibre_apply]
    rfl
  suffices hs : D' (occ H τ (x₀, μ₀)) = 0 by
    rw [hD] at hs
    exact sub_eq_zero.1 hs
  -- the defect of the occupation measure, averaged over the meaning of a memory, is 0
  have key : ∀ n μ, Meas.IsProb (bel μ).toFinsupp →
      (∀ x, (bel μ).toFinsupp x ≠ 0 → G.rank x < n) →
      Meas.expect (bel μ).toFinsupp (fun x => D' (occ H τ (x, μ))) = 0 := by
    intro n
    induction n with
    | zero =>
      intro μ _ hr
      rw [Meas.expect_congr (g := fun _ => (0 : K))
        fun x hx => absurd (hr x (Finsupp.mem_support_iff.1 hx)) (Nat.not_lt_zero _),
        expect_const_meas, smul_zero]
    | succ n ih =>
      intro μ hμ hr
      let J : Meas K (Move S (X × Mem)) :=
        Meas.bind (bel μ).toFinsupp fun x => (H.moveLaw τ (x, μ)).toFinsupp
      have hJn : Meas.NonNeg J := Meas.NonNeg.bind hμ.1 fun x _ => (hHn (x, μ)).toFinsupp
      -- a move that occurs starts at a state of the memory and lands at the updated memory
      have hJ : ∀ m, J m ≠ 0 → (bel μ).toFinsupp m.src.1 ≠ 0 ∧ G.rank m.dst.1 < G.rank m.src.1
          ∧ m.dst.2 = upd μ ((see.comap Prod.fst).ofMove m) := fun m hm => by
        obtain ⟨x, hx, hxm⟩ := exists_of_bind_ne_zero _ _ _ hm
        obtain ⟨hs, hmv, -⟩ := H.moveLaw_charges hτ.onMenu
          (FinDist.charges_of_mem_support (Finsupp.mem_support_iff.2 hxm))
        obtain ⟨h1, h2⟩ := withMind_memoryOf G see upd m hmv
        refine ⟨by rw [hs]; exact hx, hHr m hmv, ?_⟩
        rw [h2, h1, hs]
      have hc : ∀ ω, IsPosteriorOf (bel (upd μ ω)).toFinsupp (Meas.map (fun m => m.dst.1)
          (fibre (see.comap Prod.fst).ofMove J ω)) := fun ω => by
        have := hstep μ hμ ω
        rw [bayesStep, FD.bind_map, FinDist.toFinsupp_map, FinDist.toFinsupp_filter,
          Meas.map_map, FinDist.toFinsupp_bind] at this
        simp only [decide_eq_true_eq] at this
        exact this
      have h1 : Meas.expect (bel μ).toFinsupp (fun x => D' (occ H τ (x, μ)))
          = Meas.expect (bel μ).toFinsupp (fun x => D' (Meas.pure (x, μ)))
            + Meas.expect J fun m => D' (occ H τ m.dst) := by
        rw [Meas.expect_bind, ← Meas.expect_add_fun]
        congr 1
        funext x
        rw [occ_eq H τ hHr hτ.onMenu, map_add, FD.map_expect, FinDist.expect_toFinsupp]
      -- the first visit: the memory itself, a probability
      have h2 : Meas.expect (bel μ).toFinsupp (fun x => D' (Meas.pure (x, μ))) = 0 := by
        have hp : ∀ x, D' (Meas.pure (x, μ)) = (bel μ').toFinsupp x' * (if μ = μ' then 1 else 0)
            - if μ = μ' ∧ x = x' then 1 else 0 := fun x => by
          simp only [D', LinearMap.sub_apply, LinearMap.smul_apply, Meas.pure,
            Finsupp.linearCombination_single, smul_eq_mul, one_mul]
        simp only [hp]
        by_cases h : μ = μ'
        · subst h
          have hx : Meas.expect (bel μ).toFinsupp (fun x => if x = x' then (1 : K) else 0)
              = (bel μ).toFinsupp x' := by
            conv_rhs => rw [← Meas.bind_pure (bel μ).toFinsupp, Meas.bind_apply]
            simp only [Meas.pure, Finsupp.single_apply]
          simp only [true_and, ↓reduceIte, mul_one]
          rw [SafeAgents.expect_sub_fun, expect_const_meas, hμ.2, one_smul, hx, sub_self]
        · simp only [h, false_and, ↓reduceIte, mul_zero, sub_zero]
          rw [expect_const_meas, smul_zero]
      -- the later visits: the tower law with the reading as the label, then the induction
      have h3 : Meas.expect J (fun m => D' (occ H τ m.dst)) = 0 := by
        rw [Meas.expect_congr (g := fun m => D' (occ H τ (m.dst.1,
            upd μ ((see.comap Prod.fst).ofMove m)))) fun m hm => by
              rw [← (hJ m (Finsupp.mem_support_iff.1 hm)).2.2],
          expect_tower J (see.comap Prod.fst).ofMove (fun m => m.dst.1)
            (fun ω => (bel (upd μ ω)).toFinsupp) hc fun ω x => D' (occ H τ (x, upd μ ω)),
          Meas.expect_congr (g := fun _ => (0 : K)) fun m hm => ?_, expect_const_meas, smul_zero]
        have hm := Finsupp.mem_support_iff.1 hm
        let ω := (see.comap Prod.fst).ofMove m
        have hfn : Meas.NonNeg (fibre (see.comap Prod.fst).ofMove J ω) := fun m' => by
          rw [fibre, Finsupp.filter_apply]
          split_ifs
          · exact hJn m'
          · exact le_rfl
        have hjn : Meas.NonNeg (Meas.map (fun m => m.dst.1)
            (fibre (see.comap Prod.fst).ofMove J ω)) := by
          rw [Meas.map_eq_bind]
          exact Meas.NonNeg.bind hfn fun m' _ => (Meas.isProb_pure m'.dst.1).1
        have hM : Meas.mass (Meas.map (fun m => m.dst.1)
            (fibre (see.comap Prod.fst).ofMove J ω)) ≠ 0 := fun h0 => by
          rw [Meas.mass_map] at h0
          have := apply_eq_zero_of_mass_zero _ hfn h0 m
          rw [fibre, Finsupp.filter_apply_pos (fun m' => (see.comap Prod.fst).ofMove m' = ω) J
            rfl] at this
          exact hm this
        refine ih (upd μ ω) (isProb_of_posterior _ _ hjn hM (hc ω)) fun x hx => ?_
        have hx2 : Meas.map (fun m => m.dst.1) (fibre (see.comap Prod.fst).ofMove J ω) x ≠ 0 := by
          rw [← hc ω x]
          exact mul_ne_zero hx hM
        rw [Meas.map_eq_bind] at hx2
        obtain ⟨m', hm', hxm⟩ := exists_of_bind_ne_zero _ _ _ hx2
        rw [fibre, Finsupp.filter_apply] at hm'
        split_ifs at hm' with hω
        · have hxe : m'.dst.1 = x := by
            by_contra hne
            exact hxm (Finsupp.single_eq_of_ne (Ne.symm hne))
          obtain ⟨h4, h5, -⟩ := hJ m' hm'
          have h6 := hr _ h4
          rw [← hxe]
          omega
        · exact absurd rfl hm'
      rw [h1, h2, h3, add_zero]
  have hb₀ : (bel μ₀).toFinsupp = Meas.pure x₀ := by
    ext x
    have := h₀ x
    rwa [Meas.mass_pure, mul_one] at this
  have hk := key (G.rank x₀ + 1) μ₀ (by rw [hb₀]; exact Meas.isProb_pure x₀) fun x hx => by
    rw [hb₀] at hx
    have hxe : x₀ = x := by
      by_contra hne
      exact hx (Finsupp.single_eq_of_ne (Ne.symm hne))
    rw [hxe]
    exact Nat.lt_succ_self _
  rw [hb₀, Meas.expect_pure] at hk
  exact hk

/-! ### The own action as an input -/

/-- **one forward step under a procedure that reads the memory** is the step with the own action
as an input, times the weight that the procedure gives to the action shown (1 at a reading that
shows no own move).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[CommSemiring K]`: a commutative semiring of weights
* `[DecidableEq Ω]`: the test of the reading
* `Mem`: the memories
* `G`: the form
* `σ`: the state policy of the other movers
* `see`: the sensor
* `r`: the agent
* `dec`: the decoding of a reading
* `hsee`: the sensor shows `r` its own play, decoded by `dec`
* `upd`: the update of the memory
* `pol`: the procedure
* `μ`: the memory
* `b`: the belief at the memory `μ`
* `ω`: the reading

The result is the equation of the image, under the first component, of the step on
`withMind G see upd` at `b` paired with `μ`, and
`ownWeight pol upd dec μ [ω] • (bayesStepFree G σ r see dec b ω).toFinsupp`. -/
theorem map_fst_bayesStep_withMind [CommSemiring K] [DecidableEq Ω] {Mem : Type}
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω) (r : S.M)
    (dec : Ω → Option (S.Label × S.A)) (hsee : SeesOwnPlay G r see dec) (upd : Mem → Ω → Mem)
    (pol : Mem → S.E → S.B → FinDist K S.A) (μ : Mem) (b : FinDist K X) (ω : Ω) :
    Meas.map Prod.fst (bayesStep (withMind G see upd) (mindPolicy G r pol σ)
        (see.comap Prod.fst) (b.map fun x => (x, μ)) ω).toFinsupp
      = ownWeight pol upd dec μ [ω] • (bayesStepFree G σ r see dec b ω).toFinsupp := by
  -- `T p a`: the landing law of the action `a` at the draw `p`, cut to the reading `ω`
  let T : S.E × X → S.A → Meas K X := fun p a =>
    (G.land p.1 p.2 a).expect fun x' => if see p.1 p.2 a x' = ω then Finsupp.single x' 1 else 0
  have hT : ∀ p a, dec ω ≠ (if S.owner p.1 = r then some (G.label p.1 p.2, a) else none) →
      T p a = 0 := by
    intro p a hne
    have : ∀ x', see p.1 p.2 a x' ≠ ω := fun x' h => hne (by rw [← h]; exact hsee p.1 p.2 a x')
    simp only [T, this, ↓reduceIte]
    exact expect_zero_fun _
  have hF : ∀ σ' : StatePolicy S X K, (bayesStep G σ' see b ω).toFinsupp
      = b.expect fun x => (G.pre x).expect fun p => (σ' p.1 p.2).expect (T p) := fun σ' =>
    expect_bayesStep G σ' see b ω _
  have hL : Meas.map Prod.fst (bayesStep (withMind G see upd) (mindPolicy G r pol σ)
        (see.comap Prod.fst) (b.map fun x => (x, μ)) ω).toFinsupp
      = b.expect fun x => (G.pre x).expect fun p =>
          (mindPolicy G r pol σ p.1 (p.2, μ)).expect (T p) := by
    rw [← FinDist.toFinsupp_map, FinDist.toFinsupp, FinDist.expect_map, expect_bayesStep]
    simp only [withMind, EventGameForm.augment, FinDist.expect_map, Sensor.comap]
    rfl
  rw [hL]
  rcases hd : dec ω with _ | ⟨l, a⟩
  · have hκ : ownWeight pol upd dec μ [ω] = 1 := by simp [ownWeight, hd]
    have hB : bayesStepFree G σ r see dec b ω = bayesStep G σ see b ω := by
      simp only [bayesStepFree, hd]
    rw [hκ, one_smul, hB, hF]
    congr 1
    funext x
    congr 1
    funext p
    by_cases h : S.owner p.1 = r
    · have h0 : T p = fun _ => 0 := funext fun a => hT p a (by simp [hd, h])
      rw [h0, expect_zero_fun, expect_zero_fun]
    · simp only [mindPolicy, h, ↓reduceIte]
  · have hκ : ownWeight pol upd dec μ [ω] = (pol μ l.1 l.2).weight a := by simp [ownWeight, hd]
    have hB : bayesStepFree G σ r see dec b ω
        = bayesStep G (σ.update r fun _ _ => FinDist.pure a) see b ω := by
      simp only [bayesStepFree, hd]
    rw [hκ, hB, hF, smul_expect]
    congr 1
    funext x
    rw [smul_expect]
    congr 1
    funext p
    by_cases h : S.owner p.1 = r
    · simp only [mindPolicy, StatePolicy.update, h, ↓reduceIte, FinDist.expect_pure]
      by_cases hl : G.label p.1 p.2 = l
      · subst hl
        have hi : G.info r p.2 = G.infoAt p.1 p.2 := by rw [infoAt, h]
        rw [hi]
        exact expect_eq_weight_smul _ a (T p) fun a' ha' => hT p a' (by
          simp only [hd, h, ↓reduceIte, ne_eq, Option.some.injEq, Prod.mk.injEq, true_and]
          exact Ne.symm ha')
      · have h0 : T p = fun _ => 0 := funext fun a' => hT p a' (by
          simp only [hd, h, ↓reduceIte, ne_eq, Option.some.injEq, Prod.mk.injEq, not_and]
          exact fun hl' => absurd hl'.symm hl)
        rw [h0, expect_zero_fun, smul_zero]
    · have h0 : T p = fun _ => 0 := funext fun a' => hT p a' (by simp [hd, h])
      rw [h0, expect_zero_fun, expect_zero_fun, smul_zero]

/-- **at the reading of a move, `bayes` with the own action as an input believes only
successors**.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`: the inverse in `normalise`
* `[DecidableEq Ω]`: the test of the reading
* `G`: the form
* `σ`: the state policy
* `see`: the sensor
* `r`: the agent
* `dec`: the decoding of a reading
* `hσ`: σ charges only actions of the menu
* `hsee`: the sensor shows `r` its own play, decoded by `dec`
* `b`: the belief
* `m`: the move whose reading is taken
* `x'`: the state
* `hm`: `m` is a move of `G`
* `h`: the updated belief charges `x'`

The result is a state charged by `b` with a move to `x'`. -/
theorem ownInput_bayes_succ [Field K] [DecidableEq Ω] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) (r : S.M) (dec : Ω → Option (S.Label × S.A))
    (hσ : σ.OnMenu G) (hsee : SeesOwnPlay G r see dec) (b : FinDist K X) (m : Move S X) (x' : X)
    (hm : G.IsMove m)
    (h : (UpdateRule.ownInput r dec bayes G σ see b (see.ofMove m)).Charges x') :
    ∃ x, b.Charges x ∧ G.Succ x x' := by
  rw [ownInput_bayes] at h
  have h := FinDist.charges_reweight h
  have hdm := hsee m.e m.y m.a m.dst
  unfold bayesStepFree at h
  rcases hd : dec (see.ofMove m) with _ | ⟨l, a⟩
  · rw [hd] at h
    exact succ_of_charges_bayesStep G σ hσ see b _ x' h
  · rw [hd] at h
    obtain ⟨m', ⟨w, hw, hw0⟩, rfl⟩ := FinDist.charges_map_iff.1 h
    obtain ⟨hw, hs⟩ := List.mem_filter.1 hw
    simp only [decide_eq_true_eq] at hs
    obtain ⟨x, hx, hm'⟩ := FinDist.Charges.of_bind ⟨w, hw, hw0⟩
    obtain ⟨p, hp, h1⟩ := FinDist.Charges.of_bind hm'
    obtain ⟨a', -, h2⟩ := FinDist.Charges.of_bind h1
    obtain ⟨x'', hx'', rfl⟩ := FinDist.charges_map_iff.1 h2
    refine ⟨x, hx, _, ⟨hp, ?_, hx''⟩, rfl, rfl⟩
    -- the action shown is on the menu of the label shown, for it is the one of the move `m`
    have hd' := hsee p.1 p.2 a' x''
    simp only [Sensor.ofMove] at hs hd
    rw [hs, hd] at hd'
    rw [hd] at hdm
    split_ifs at hd' with ho
    split_ifs at hdm with ho'
    obtain ⟨hl, ha⟩ := Prod.mk.injEq _ _ _ _ ▸ Option.some.inj hd'
    obtain ⟨hl', ha'⟩ := Prod.mk.injEq _ _ _ _ ▸ Option.some.inj hdm
    show a' ∈ S.menu (G.label p.1 p.2).1 (G.label p.1 p.2).2
    rw [← hl, ← ha, hl', ha']
    exact hm.2.1

/-- **with `bayes` and the own action as an input, every memory is the belief given the memory**,
from the point mass at the start and for every procedure, if the sensor shows `r` its own play.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`: the test of the reading
* `[DecidableEq (FinDist K X)]`: the fibres of the memory
* `G`: the model
* `σ`: the state policy
* `see`: the sensor
* `r`: the agent
* `dec`: the decoding of a reading
* `pol`: the procedure
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws of `G`
* `hpol`: for every memory the procedure is a policy
* `hsee`: the sensor shows `r` its own play, decoded by `dec`
* `x₀`: the start state

The result is `IsBeliefAt` on the form with a mind of the rule `UpdateRule.ownInput r dec bayes`,
under the procedure, from `(x₀, FinDist.pure x₀)`, with the memory as its own meaning. -/
theorem ownInput_bayes_isBeliefAt [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    [DecidableEq Ω] [DecidableEq (FinDist K X)] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) (r : S.M) (dec : Ω → Option (S.Label × S.A))
    (pol : FinDist K X → S.E → S.B → FinDist K S.A) (hG : G.WF) (hσ : σ.IsPolicyAtDraws G)
    (hpol : ∀ μ, Profile.IsPolicy (pol μ)) (hsee : SeesOwnPlay G r see dec) (x₀ : X) :
    IsBeliefAt (withMind G see (UpdateRule.ownInput r dec bayes G σ see)) (mindPolicy G r pol σ)
      (x₀, FinDist.pure x₀) Prod.snd Prod.fst id := by
  have hτ := mindPolicy_isPolicyAtDraws G see (UpdateRule.ownInput r dec bayes G σ see) r pol σ
    hpol hσ
  refine isBeliefAt_of_step G see _ _ hG hτ id (fun μ hμ ω => ?_) x₀ _ ?_
  · have hJ : Meas.NonNeg (Meas.map Prod.fst (bayesStep (withMind G see
        (UpdateRule.ownInput r dec bayes G σ see)) (mindPolicy G r pol σ) (see.comap Prod.fst)
        ((id μ).map fun x => (x, μ)) ω).toFinsupp) := by
      rw [Meas.map_eq_bind]
      refine Meas.NonNeg.bind (bayesStep_toFinsupp_nonNeg _ _ _
        (moveLaw_nonNeg _ _ (withMind_wf G see _ hG) hτ) _ ?_ ω) fun z _ =>
          (Meas.isProb_pure z.1).1
      rw [FinDist.toFinsupp_map, Meas.map_eq_bind]
      exact Meas.NonNeg.bind hμ.1 fun x _ => (Meas.isProb_pure (x, μ)).1
    rw [map_fst_bayesStep_withMind G σ see r dec hsee] at hJ ⊢
    show IsPosteriorOf (UpdateRule.ownInput r dec bayes G σ see μ ω).toFinsupp _
    rw [ownInput_bayes]
    exact normalise_isPosteriorOf_smul _ _ hJ
  · intro x
    rw [id, FinDist.toFinsupp_pure, Meas.mass_pure, mul_one]

/-- **with `bayes` and the own action as an input, the sophisticated value of a fixed procedure is
its linear value**, from the point mass at the start, if the sensor shows `r` its own play.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`: the test of the reading
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the model
* `σ`: the state policy
* `see`: the sensor
* `r`: the agent
* `dec`: the decoding of a reading
* `cost`: the cost
* `pol`: the procedure
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws of `G`
* `hpol`: for every memory the procedure is a policy
* `hsee`: the sensor shows `r` its own play, decoded by `dec`
* `x₀`: the start state
* `n`: the horizon
* `hn`: the rank of `x₀` is at most `n`

The result is the equation of the two values with the rule `UpdateRule.ownInput r dec bayes`. -/
theorem sophFixed_eq_linear_bayes [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    [DecidableEq Ω] {V : Type} [AddCommMonoid V] [Module K V] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) (r : S.M) (dec : Ω → Option (S.Label × S.A))
    (cost : FinDist K X → S.E → S.B → S.A → V) (pol : FinDist K X → S.E → S.B → FinDist K S.A)
    (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (hpol : ∀ μ, Profile.IsPolicy (pol μ))
    (hsee : SeesOwnPlay G r see dec) (x₀ : X) (n : ℕ) (hn : G.rank x₀ ≤ n) :
    fixedValue G σ see (UpdateRule.ownInput r dec bayes) r cost pol (x₀, FinDist.pure x₀)
      = sophFixed G σ see (UpdateRule.ownInput r dec bayes) r cost pol n (FinDist.pure x₀) := by
  classical
  exact sophFixed_eq_linear_general G σ see _ r cost pol hG hσ hpol FinDist.Charges
    (fun _ _ h => FinDist.charges_of_mem_support (Finsupp.mem_support_iff.2 h))
    (fun b m x' hm h => ownInput_bayes_succ G σ see r dec hσ.onMenu hsee b m x' hm h) x₀ _
    (ownInput_bayes_isBeliefAt G σ see r dec pol hG hσ hpol hsee x₀) n
    fun x hx => by rw [FinDist.Charges.of_pure hx]; exact hn

end Mind
end SafeAgents

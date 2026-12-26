import SafeAgents.Analyst.Interp

/-!
# Reality read in a model where each real state stands for a law on model states

An `InterpMap` gives each real state one state of the model.  In another version a real state stands
for a law on the states of the model.  This fits a model that settles something before reality does:
if the model tosses a coin first, the real state before the toss stands for “heads” with chance 1/2
and “tails” with chance 1/2.

* `linSolve_eq_expect_law`: **if the moves carry these laws along, the value of a real state is the
  mean of the values of the model states under its law**.  This is the theorem
  `ModelFamily.ConsistentMean.value_eq` with the roles exchanged: there a state of the model stands
  for a law on real states.
* `carry_pure_iff`: if each law is a point, this is the reading by a map.
* `ReadsAsLaw`, `ReadsAsLaw.linValue_eq`: the same for event game forms and linear values.
  `EventGameForm.expect_linKernel_toKern` and `EventGameForm.linValue_ends_eq` help to check it.

The statement speaks of given behaviour in reality and in the model, not of the best behaviour.  An
example with a coin that no map fits, and where the best bets have different values, is in
`VersionsLawReadingEx.lean`.
-/

namespace SafeAgents

section Linear

variable {K V X X' : Type} [Semiring K] [AddCommMonoid V] [Module K V]

/-- **Values agree in the mean if the moves carry the laws along.**

* `K`: the scalars
* `V`: the values
* `X`: the real states
* `X'`: the states of the model
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: the arithmetic of the scalars and the values
* `rank`, `rank'`: the ranks of the real states and of those of the model
* `k`, `k'`: the kernels of reality and of the model
* `hk`, `hk'`: the hypotheses that every move lowers the rank
* `c`, `c'`: what the first move from each state brings, or the value of an end
* `ρ`: the law on model states that each real state stands for
* `hpay`: the hypothesis that what a real state brings is the mean of what the model states bring
* `hcarry`: the hypothesis that one move in the model from the law of a real state gives the law of
  the real landing state
* `x`: the real state

The result is the equation of the real value at `x` with the mean of the model's values under
`ρ x`. -/
theorem linSolve_eq_expect_law {rank : X → ℕ} {rank' : X' → ℕ} {k : Kern K X X} {k' : Kern K X' X'}
    (hk : RankDecreasing rank k) (hk' : RankDecreasing rank' k') {c : X → V} {c' : X' → V}
    (ρ : X → Meas K X') (hpay : ∀ x, c x = Meas.expect (ρ x) c')
    (hcarry : ∀ x, Meas.bind (ρ x) k' = Meas.bind (k x) ρ) (x : X) :
    linSolve rank c k x = Meas.expect (ρ x) (linSolve rank' c' k') := by
  refine (congrFun (linSolve_unique hk c (fun x => Meas.expect (ρ x) (linSolve rank' c' k'))
    fun x => ?_) x).symm
  have h1 : Meas.expect (ρ x) (linSolve rank' c' k')
      = Meas.expect (ρ x) fun x' => c' x' + Meas.expect (k' x') (linSolve rank' c' k') :=
    Meas.expect_congr fun x' _ => linSolve_eq hk' c' x'
  rw [h1, Meas.expect_add_fun, ← hpay, ← Meas.expect_bind, hcarry, Meas.expect_bind]

omit [AddCommMonoid V] [Module K V] in
/-- **A map is the case where each law is a point**: then the moves carry the laws along exactly if
the model moves from the image of `x` to the image of where reality moves.

* `K`: the scalars
* `X`: the real states
* `X'`: the states of the model
* `[Semiring K]`: the arithmetic of the scalars
* `f`: the map
* `k`, `k'`: the kernels of reality and of the model
* `x`: the real state

The result is the equivalence. -/
theorem carry_pure_iff (f : X → X') (k : Kern K X X) (k' : Kern K X' X') (x : X) :
    Meas.bind (Meas.pure (f x)) k' = Meas.bind (k x) (fun y => Meas.pure (f y)) ↔
      Meas.map f (k x) = k' (f x) := by
  rw [Meas.pure_bind, Meas.map_eq_bind]
  exact eq_comm

omit [AddCommMonoid V] [Module K V] in
/-- Two laws are equal if all functions have the same mean under them.

* `K`: the scalars
* `X`: the outcomes
* `[Semiring K]`: the arithmetic of the scalars
* `d`, `d'`: the two laws
* `h`: the hypothesis that each function has the same mean under both

The result is `d = d'`. -/
theorem Meas.eq_of_forall_expect {d d' : Meas K X}
    (h : ∀ f : X → K, Meas.expect d f = Meas.expect d' f) : d = d' := by
  classical
  have key : ∀ (e : Meas K X) (a : X),
      Meas.expect e (fun b => if b = a then (1 : K) else 0) = e a := by
    intro e a
    rw [Meas.expect, Finsupp.sum, Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [hb]
    · intro ha
      simp [Finsupp.notMem_support_iff.1 ha]
  ext a
  rw [← key d a, ← key d' a, h]

end Linear

section Forms

variable {K V X X' D D' : Type} {S S' : GameSig} [CommSemiring K] [AddCommMonoid V] [Module K V]

/-- **Each real state stands for a law on model states, and the moves carry these laws along**, for
given behaviour in reality and in the model.

* `K`, `V`, `X`, `X'`, `D`, `D'`: the scalars, the values, the real states and those of the model,
  and the laws of waiting times of both
* `S`, `S'`: the signatures of reality and of the model
* `[CommSemiring K]`, `[AddCommMonoid V]`, `[Module K V]`: the arithmetic of the scalars and the
  values
* `ρ`: the law on model states of each real state
* `G`, `σ`: reality, and what everybody does there
* `w`, `cm`, `κ`, `cont`: the weight, the contribution and the factor of each real move, and the
  value of each real end
* `G'`, `σ'`: the model, and what everybody does there
* `w'`, `cm'`, `κ'`, `cont'`: the same data for the model

The result is a proposition, the conjunction of its two fields. -/
structure ReadsAsLaw (ρ : X → Meas K X') (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (w : Move S X → K) (cm : Move S X → V) (κ : Move S X → K) (cont : X → V)
    (G' : EventGameForm S' X' K D') (σ' : StatePolicy S' X' K)
    (w' : Move S' X' → K) (cm' : Move S' X' → V) (κ' : Move S' X' → K) (cont' : X' → V) :
    Prop where
  /-- what a real state brings with its next move, or its value if it is an end, is the mean of
  what the model states bring -/
  pay : ∀ x, G.linConst σ (fun m => w m • cm m) cont x
    = Meas.expect (ρ x) (G'.linConst σ' (fun m => w' m • cm' m) cont')
  /-- one move in the model from the law of a real state gives the law of the real landing state -/
  carry : ∀ x, Meas.bind (ρ x) (G'.linKernel σ' fun m => w' m * κ' m).toKern
    = Meas.bind ((G.linKernel σ fun m => w m * κ m).toKern x) ρ

/-- The mean under the kernel of a form, as a mean over its first move.

* `K`, `X`, `D`: the scalars, the states and the laws of waiting times
* `S`: the signature
* `[CommSemiring K]`: the arithmetic of the scalars
* `G`: the event game form
* `σ`: what everybody does
* `κ`: the factor of each move
* `x`: the state
* `f`: a function of the landing state

The result is the equation of the two means. -/
theorem EventGameForm.expect_linKernel_toKern (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (κ : Move S X → K) (x : X) (f : X → K) :
    Meas.expect ((G.linKernel σ κ).toKern x) f = (G.pre x).expect fun p =>
      (σ p.1 p.2).expect fun a => (G.land p.1 p.2 a).expect fun x' =>
        κ ⟨x, p.1, p.2, a, x'⟩ * f x' := by
  change Meas.expect (G.linKernel σ κ x).toFinsupp f = _
  rw [FinDist.expect_toFinsupp]
  simp only [EventGameForm.linKernel, EventGameForm.moveLaw, FinDist.expect_map,
    FinDist.expect_reweight, FinDist.expect_bind, smul_eq_mul]

/-- The value of a form with no payments on the way, one move ahead.

* `K`, `X`, `D`: the scalars, the states and the laws of waiting times
* `S`: the signature
* `[CommSemiring K]`: the arithmetic of the scalars
* `G`: the event game form
* `hG`: the hypothesis that every move lowers the rank
* `σ`: what everybody does
* `hσ`: the hypothesis that everybody chooses from the menus
* `cont`: what the ends are worth
* `x`: the state

The result is the equation of the value at `x` with the mean of the values one move later. -/
theorem EventGameForm.linValue_ends_eq (G : EventGameForm S X K D) (hG : G.RankLaw)
    (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (cont : X → K) (x : X) :
    G.linValue (fun _ => 1) σ (fun _ => (0 : K)) (fun _ => 1) cont x
      = (if G.isTerminal x then cont x else 0) + (G.pre x).expect fun p =>
        (σ p.1 p.2).expect fun a => (G.land p.1 p.2 a).expect fun x' =>
          G.linValue (fun _ => 1) σ (fun _ => (0 : K)) (fun _ => 1) cont x' := by
  rw [G.linValue_eq hG _ σ hσ]
  simp only [EventGameForm.moveLawAt, FinDist.expect_reweight, EventGameForm.moveLaw,
    FinDist.expect_bind, FinDist.expect_map, zero_add, one_smul]

/-- **Values agree in the mean**: if each real state stands for a law on model states that the moves
carry along, the real value is the mean of the model's values under this law.

* `K`, `V`, `X`, `X'`, `D`, `D'`: the scalars, the values, the real states and those of the model,
  and the laws of waiting times of both
* `S`, `S'`: the signatures of reality and of the model
* `[CommSemiring K]`, `[AddCommMonoid V]`, `[Module K V]`: the arithmetic of the scalars and the
  values
* `ρ`: the law on model states of each real state
* `G`, `σ`: reality, and what everybody does there
* `w`, `cm`, `κ`, `cont`: the weight, the contribution and the factor of each real move, and the
  value of each real end
* `G'`, `σ'`: the model, and what everybody does there
* `w'`, `cm'`, `κ'`, `cont'`: the same data for the model
* `h`: the hypothesis `ReadsAsLaw`
* `hG`, `hG'`: the hypotheses that every move lowers the rank, in reality and in the model
* `hσ`, `hσ'`: the hypotheses that everybody chooses from the menus, in reality and in the model
* `x`: the real state

The result is the equation of the two values. -/
theorem ReadsAsLaw.linValue_eq {ρ : X → Meas K X'} {G : EventGameForm S X K D}
    {σ : StatePolicy S X K} {w : Move S X → K} {cm : Move S X → V} {κ : Move S X → K}
    {cont : X → V} {G' : EventGameForm S' X' K D'} {σ' : StatePolicy S' X' K}
    {w' : Move S' X' → K} {cm' : Move S' X' → V} {κ' : Move S' X' → K} {cont' : X' → V}
    (h : ReadsAsLaw ρ G σ w cm κ cont G' σ' w' cm' κ' cont') (hG : G.RankLaw) (hG' : G'.RankLaw)
    (hσ : σ.OnMenu G) (hσ' : σ'.OnMenu G') (x : X) :
    G.linValue w σ cm κ cont x = Meas.expect (ρ x) (G'.linValue w' σ' cm' κ' cont') :=
  linSolve_eq_expect_law (G.linKernel_rankDecreasing hG σ hσ _).toKern
    (G'.linKernel_rankDecreasing hG' σ' hσ' _).toKern ρ h.pay h.carry x

end Forms

end SafeAgents

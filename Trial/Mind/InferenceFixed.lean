import Trial.Mind.InferenceTower

/-!
# Trial: the linear form of a fixed procedure (plan task 2.7)

The sophisticated value of a fixed procedure is its linear value on the form with a mind (value
consistency in the path law, ruling 94 (a)), for every rule whose memories are beliefs given the
memory and that believes only successors.  The claim `sophFixed_eq_linear` of plan task 2.7 reads
"believes" on the list of a memory in the second hypothesis and on its measure in the first, and
is false for that reason (`Trial/Mind/InferenceCounter.lean`).  Its repairs, side by side:

* `sophFixed_eq_linear_of_rank_le`: every state that the start memory lists has a rank at most the
  horizon (in place of the rank of the start state).  The bound is sharp: in the counter-model the
  start memory lists a state of rank one above the horizon.
* `sophFixed_eq_linear_of_support`: the claim unchanged, but "believes only successors" is read on
  the measures, as the other hypothesis is.
* `sophFixed_eq_linear_of_nonNeg`: the claim unchanged, for a non-negative start memory.

All three are instances of `sophFixed_eq_linear_general`, for any notion of "the memory holds the
state possible" that contains the support of the measure (a state with a weight other than 0 in the
list, or in the measure); there the rule has to believe only successors at the readings of moves
only, which `UpdateRule.ownInput r dec bayes` does (`Trial/Mind/InferenceBayes.lean`).

The proof pairs the recursion with the occupation measure of the form with a mind:

* `expect_draws_decBelief`: in the mean over the draws of a non-negative memory, the pre-event
  state may be drawn anew from the belief at the decision (the tower law);
* `sophFixed_succ_eq`: at a memory that is a probability, one step of the recursion is the mean,
  over the memory, of the cost and the value after the next move on the form with a mind;
* `sophFixed_fuel`: a horizon at least the ranks of all states held possible does not change the
  value (compare `sophV_fuel`, for any decision rule, with ranks below the horizon).
-/

namespace SafeAgents
namespace Mind

open EventGameForm

variable {S : GameSig} {X K D Ω : Type}

/-! ### One step of the recursion -/

/-- **the pre-event state may be drawn anew from the belief at the decision**, in the mean over
the draws of a memory that is non-negative as a measure.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the model
* `hG`: `G` is well formed
* `b`: the memory
* `hb`: `b` is non-negative as a measure
* `φ`: the integrand, a function of the label of the draw and of the pre-event state

The result is the equation of the mean of `φ` at the label and the pre-event state of the draw,
and of its mean with the pre-event state drawn from `decBelief G b` at the label. -/
theorem expect_draws_decBelief [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    {V : Type} [AddCommMonoid V] [Module K V] (G : EventGameForm S X K D) (hG : G.WF)
    (b : FinDist K X) (hb : Meas.NonNeg b.toFinsupp) (φ : S.E × S.B → X → V) :
    (b.bind G.pre).expect (fun p => φ (p.1, G.infoAt p.1 p.2) p.2)
      = (b.bind G.pre).expect fun p =>
          (decBelief G b p.1 (G.infoAt p.1 p.2)).expect (φ (p.1, G.infoAt p.1 p.2)) := by
  classical
  have hq : Meas.NonNeg (b.bind G.pre).toFinsupp := by
    rw [FinDist.toFinsupp_bind]
    exact Meas.NonNeg.bind hb fun x _ => (hG.pre_nonneg x).toFinsupp
  have hc : ∀ l : S.E × S.B, IsPosteriorOf (decBelief G b l.1 l.2).toFinsupp
      (Meas.map Prod.snd (fibre (fun p : S.E × X => (p.1, G.infoAt p.1 p.2))
        (b.bind G.pre).toFinsupp l)) := by
    intro l
    rw [← pendingBelief_toFinsupp]
    refine normalise_isPosteriorOf_meas _ ?_
    rw [pendingBelief_toFinsupp, Meas.map_eq_bind]
    refine Meas.NonNeg.bind (fun p => ?_) fun p _ => (Meas.isProb_pure p.2).1
    rw [fibre, Finsupp.filter_apply]
    split_ifs
    · exact hq p
    · exact le_rfl
  have h := expect_tower (b.bind G.pre).toFinsupp (fun p => (p.1, G.infoAt p.1 p.2)) Prod.snd
    (fun l => (decBelief G b l.1 l.2).toFinsupp) hc φ
  simp only [FinDist.expect_toFinsupp] at h
  exact h

/-- **one step of the recursion of a fixed procedure is one move on the form with a mind**, in the
mean over the memory, for a memory that is a probability as a measure.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the model
* `σ`: the state policy
* `see`: the sensor
* `U`: the updating rule
* `r`: the agent
* `cost`: the cost
* `pol`: the procedure
* `hG`: `G` is well formed
* `hpol`: for every memory the procedure is a policy
* `n`: the number of moves after the next
* `b`: the memory
* `hb`: `b` is a probability as a measure

The result is that `sophFixed … (n + 1) b` is the mean over `b` of the mean, under the law of the
next move from `(x, b)`, of the cost of the move plus `sophFixed … n` at the memory after it. -/
theorem sophFixed_succ_eq [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    {V : Type} [AddCommMonoid V] [Module K V] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) (U : UpdateRule S X K D Ω) (r : S.M)
    (cost : FinDist K X → S.E → S.B → S.A → V) (pol : FinDist K X → S.E → S.B → FinDist K S.A)
    (hG : G.WF) (hpol : ∀ μ, Profile.IsPolicy (pol μ))
    (n : ℕ) (b : FinDist K X) (hb : Meas.IsProb b.toFinsupp) :
    sophFixed G σ see U r cost pol (n + 1) b
      = b.expect fun x => ((withMind G see (U G σ see)).moveLaw (mindPolicy G r pol σ)
          (x, b)).expect fun m =>
            efeMoveCost G r cost m + sophFixed G σ see U r cost pol n m.dst.2 := by
  have hm : b.mass = 1 := by rw [← FinDist.mass_toFinsupp]; exact hb.2
  have hn : normalise b = b := by
    unfold normalise
    rw [hm, inv_one]
    exact FD.reweight_one b
  -- `f`: the value after a reading; `C`: the part of a draw that does not read `decBelief`;
  -- `φ`: the mean of `f` after an own move, a function of the label and the pre-event state
  let f : Ω → V := fun ω => sophFixed G σ see U r cost pol n (U G σ see b ω)
  let C : S.E × X → V := fun p =>
    if S.owner p.1 = r then (pol b p.1 (G.infoAt p.1 p.2)).expect (cost b p.1 (G.infoAt p.1 p.2))
    else (σ p.1 p.2).expect fun a => (G.land p.1 p.2 a).expect fun x' => f (see p.1 p.2 a x')
  let φ : S.E × S.B → X → V := fun l y =>
    if S.owner l.1 = r then (pol b l.1 l.2).expect fun a => (ownObs G see l.1 y a).expect f
    else 0
  have hL : sophFixed G σ see U r cost pol (n + 1) b = (b.bind G.pre).expect fun p =>
      C p + (decBelief G b p.1 (G.infoAt p.1 p.2)).expect (φ (p.1, G.infoAt p.1 p.2)) := by
    rw [sophFixed, sophV_succ, hn]
    congr 1
    funext p
    simp only [C, φ]
    split_ifs with h
    · change (pol b p.1 (G.infoAt p.1 p.2)).expect (fun a => cost b p.1 (G.infoAt p.1 p.2) a
        + (predObs G see b p.1 (G.infoAt p.1 p.2) a).expect f) = _
      rw [FinDist.expect_add_fun, FD.expect_comm]
      simp only [predObs, FinDist.expect_bind]
    · simp only [FinDist.expect, smul_zero, List.map_const', List.sum_replicate, add_zero]
      rfl
  have hR : (b.expect fun x => ((withMind G see (U G σ see)).moveLaw (mindPolicy G r pol σ)
      (x, b)).expect fun m =>
        efeMoveCost G r cost m + sophFixed G σ see U r cost pol n m.dst.2)
      = (b.bind G.pre).expect fun p => C p + φ (p.1, G.infoAt p.1 p.2) p.2 := by
    simp only [expect_moveLaw_withMind]
    refine (FinDist.expect_bind b G.pre fun p => (mindPolicy G r pol σ p.1 (p.2, b)).expect
      fun a => (G.land p.1 p.2 a).expect fun x' =>
        efeMoveCost G r cost ⟨(p.2, b), p.1, (p.2, b), a, (x', U G σ see b (see p.1 p.2 a x'))⟩
          + f (see p.1 p.2 a x')).symm.trans ?_
    refine FinDist.expect_congr _ _ _ fun q hq hq0 => ?_
    obtain ⟨x, -, hx⟩ := FinDist.Charges.of_bind ⟨q.2, hq, hq0⟩
    obtain ⟨⟨e, y⟩, w⟩ := q
    simp only [C, φ, mindPolicy, efeMoveCost]
    split_ifs with h
    · have hi : G.infoAt e y = G.info r y := by rw [infoAt, h]
      rw [← FinDist.expect_add_fun (pol b e (G.infoAt e y)), hi]
      refine FinDist.expect_congr (V := V) (pol b e (G.info r y)) _ _ fun a ha ha0 => ?_
      have hmenu : a.1 ∈ G.menuAt e y := by
        rw [menuAt, hi]
        exact (hpol b).onMenu e _ a.1 ⟨a.2, ha, ha0⟩
      rw [FinDist.expect_add_fun, ← FinDist.expect_toFinsupp, expect_const_meas,
        FinDist.mass_toFinsupp, (hG.land_prob x (e, y) hx a.1 hmenu).2, one_smul, ownObs,
        FinDist.expect_map]
    · simp only [zero_add, add_zero]
  rw [hL, hR, FinDist.expect_add_fun, FinDist.expect_add_fun, expect_draws_decBelief G hG b hb.1 φ]

/-! ### The horizon -/

/-- **a horizon at least the rank of every state that the memory holds possible does not change the
value of a fixed procedure**, for a rule that believes only successors at the readings of moves.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the model
* `σ`: the state policy
* `see`: the sensor
* `U`: the updating rule
* `r`: the agent
* `cost`: the cost
* `pol`: the procedure
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws of `G`
* `hpol`: for every memory the procedure is a policy
* `Poss`: the states that a memory holds possible, a relation
* `hPoss`: a memory holds every state of its support as a measure possible
* `hU`: at `(G, σ, see)` and the reading of a move, a state that the updated memory holds possible
  is a successor of a state that the memory held possible
* `n`: the horizon (bound in the result)
* `b`: the memory (bound in the result)

The result is: if every state that `b` holds possible has a rank at most `n`, then
`sophFixed … n b = sophFixed … (n + 1) b`. -/
theorem sophFixed_fuel [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    {V : Type} [AddCommMonoid V] [Module K V] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) (U : UpdateRule S X K D Ω) (r : S.M)
    (cost : FinDist K X → S.E → S.B → S.A → V) (pol : FinDist K X → S.E → S.B → FinDist K S.A)
    (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (hpol : ∀ μ, Profile.IsPolicy (pol μ))
    (Poss : FinDist K X → X → Prop) (hPoss : ∀ b x, b.toFinsupp x ≠ 0 → Poss b x)
    (hU : ∀ b m x', G.IsMove m → Poss (U G σ see b (see.ofMove m)) x' →
      ∃ x, Poss b x ∧ G.Succ x x') :
    ∀ (n : ℕ) (b : FinDist K X), (∀ x, Poss b x → G.rank x ≤ n) →
      sophFixed G σ see U r cost pol n b = sophFixed G σ see U r cost pol (n + 1) b := by
  intro n
  induction n with
  | zero =>
    intro b hb
    rw [sophFixed, sophFixed, sophV_zero, sophV_succ, FinDist.expect_bind,
      ← FinDist.expect_toFinsupp, normalise_toFinsupp, Meas.expect_smul,
      Meas.expect_congr (g := fun _ => (0 : V)) fun x hx => ?_]
    · rw [expect_const_meas, smul_zero, smul_zero]
    · have ht := isTerminal_of_rank_eq_zero G σ hG hσ x
        (Nat.le_zero.1 (hb x (hPoss b x (Finsupp.mem_support_iff.1 hx))))
      simp only [FinDist.expect, List.isEmpty_iff.1 ht, List.map_nil, List.sum_nil]
  | succ n ih =>
    intro b hb
    have key : ∀ m, G.IsMove m → sophFixed G σ see U r cost pol n (U G σ see b (see.ofMove m))
        = sophFixed G σ see U r cost pol (n + 1) (U G σ see b (see.ofMove m)) := by
      intro m hm
      refine ih _ fun x' hx' => ?_
      obtain ⟨x, hx, m', hm', hs, hd⟩ := hU b m x' hm hx'
      have h1 := hG.rank_lt m' hm'
      have h2 := hb x hx
      rw [hs, hd] at h1
      omega
    rw [sophFixed, sophFixed, sophV_succ, sophV_succ]
    refine FinDist.expect_congr _ _ _ fun q hq hq0 => ?_
    obtain ⟨x, -, hx⟩ := FinDist.Charges.of_bind ⟨q.2, hq, hq0⟩
    obtain ⟨⟨e, y⟩, w⟩ := q
    simp only
    split_ifs with h
    · have hi : G.infoAt e y = G.info r y := by rw [infoAt, h]
      refine FinDist.expect_congr _ _ _ fun a ha ha0 => ?_
      simp only [sophQ]
      congr 1
      refine FinDist.expect_congr _ _ _ fun ω hω hω0 => ?_
      -- a predicted reading is the reading of a move
      obtain ⟨y', hy', hω'⟩ := FinDist.Charges.of_bind ⟨ω.2, hω, hω0⟩
      obtain ⟨p, ⟨v, hv, hv0⟩, rfl⟩ := FinDist.charges_map_iff.1 (FinDist.charges_reweight hy')
      obtain ⟨hv, hpe⟩ := List.mem_filter.1 hv
      simp only [decide_eq_true_eq] at hpe
      obtain ⟨x₁, -, hx₁⟩ := FinDist.Charges.of_bind ⟨v, hv, hv0⟩
      obtain ⟨x', hx', hs⟩ := FinDist.charges_map_iff.1 hω'
      have hmove : G.IsMove ⟨x₁, e, p.2, a.1, x'⟩ := by
        refine ⟨by rw [← hpe.1]; exact hx₁, ?_, hx'⟩
        show a.1 ∈ S.menu e (G.infoAt e p.2)
        rw [← hpe.1, hpe.2, hpe.1, hi]
        exact (hpol b).onMenu e _ a.1 ⟨a.2, by rw [← hi]; exact ha, ha0⟩
      have := key _ hmove
      simp only [Sensor.ofMove, hs] at this
      exact this
    · refine FinDist.expect_congr _ _ _ fun a ha ha0 => ?_
      refine FinDist.expect_congr _ _ _ fun x' hx' hx'0 => ?_
      exact key ⟨x, e, y, a.1, x'.1⟩ ⟨hx, hσ.onMenu _ _ _ ⟨a.2, ha, ha0⟩, ⟨x'.2, hx', hx'0⟩⟩

/-! ### The linear form -/

/-- **the sophisticated value of a fixed procedure is its linear value**, general form: for any
notion `Poss` of "the memory holds the state possible" that contains the support of the measure, a
rule whose memories are beliefs given the memory and that believes only successors at the readings
of moves, and a horizon at least the rank of every state that the start memory holds possible.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq (FinDist K X)]`: the fibres of the memory
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the model
* `σ`: the state policy
* `see`: the sensor
* `U`: the updating rule
* `r`: the agent
* `cost`: the cost
* `pol`: the procedure
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws of `G`
* `hpol`: for every memory the procedure is a policy
* `Poss`: the states that a memory holds possible, a relation
* `hPoss`: a memory holds every state of its support as a measure possible
* `hU`: at `(G, σ, see)` and the reading of a move, a state that the updated memory holds possible
  is a successor of a state that the memory held possible
* `x₀`: the start state
* `b₀`: the start memory
* `hbel`: every memory is the belief given the memory, on the form with a mind from `(x₀, b₀)`
* `n`: the horizon
* `hn`: every state that `b₀` holds possible has a rank at most `n`

The result is `fixedValue … pol (x₀, b₀) = sophFixed … pol n b₀`. -/
theorem sophFixed_eq_linear_general [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    [DecidableEq (FinDist K X)] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)
    (U : UpdateRule S X K D Ω) (r : S.M) (cost : FinDist K X → S.E → S.B → S.A → V)
    (pol : FinDist K X → S.E → S.B → FinDist K S.A) (hG : G.WF) (hσ : σ.IsPolicyAtDraws G)
    (hpol : ∀ μ, Profile.IsPolicy (pol μ))
    (Poss : FinDist K X → X → Prop) (hPoss : ∀ b x, b.toFinsupp x ≠ 0 → Poss b x)
    (hU : ∀ b m x', G.IsMove m → Poss (U G σ see b (see.ofMove m)) x' →
      ∃ x, Poss b x ∧ G.Succ x x')
    (x₀ : X) (b₀ : FinDist K X)
    (hbel : IsBeliefAt (withMind G see (U G σ see)) (mindPolicy G r pol σ) (x₀, b₀) Prod.snd
      Prod.fst id)
    (n : ℕ) (hn : ∀ x, Poss b₀ x → G.rank x ≤ n) :
    fixedValue G σ see U r cost pol (x₀, b₀) = sophFixed G σ see U r cost pol n b₀ := by
  let H := withMind G see (U G σ see)
  let τ := mindPolicy G r pol σ
  have hHr : H.RankLaw := withMind_rankLaw G see _ hG.rank_lt
  have hτ : τ.IsPolicyAtDraws H := mindPolicy_isPolicyAtDraws G see _ r pol σ hpol hσ
  let W := sophFixed G σ see U r cost pol
  let o := occ H τ (x₀, b₀)
  have ho : Meas.NonNeg o :=
    occ_nonNeg H τ hHr hτ.onMenu (moveLaw_nonNeg H τ (withMind_wf G see _ hG) hτ) _
  -- every memory that occurs holds only states of rank at most `n` possible
  have hrank : ∀ z, o z ≠ 0 → ∀ x, Poss z.2 x → G.rank x ≤ n := fun z hz =>
    occ_support_inv H τ hHr hτ.onMenu (fun z => ∀ x, Poss z.2 x → G.rank x ≤ n)
      (fun m hm hs x' hx' => by
        obtain ⟨h1, h2⟩ := withMind_memoryOf G see (U G σ see) m hm
        rw [h2, h1] at hx'
        obtain ⟨x, hx, m', hm', hs', hd'⟩ :=
          hU _ m.forget x' ((G.augment_isMove _ _ m).1 hm).1 hx'
        have h3 := hG.rank_lt m' hm'
        have h4 := hs x hx
        rw [hs', hd'] at h3
        omega) (x₀, b₀) hn z hz
  -- the linear value, paired with the occupation measure
  have e1 : fixedValue G σ see U r cost pol (x₀, b₀)
      = Meas.expect o fun z => (H.moveLaw τ z).expect (efeMoveCost G r cost) :=
    linValue_eq_expect_occ H τ hHr hτ.onMenu _ _
  -- the flow equation of the occupation measure, for the recursion's value of the memory
  have e2 : Meas.expect o (fun z => W n z.2)
      = W n b₀ + Meas.expect o fun z => (H.moveLaw τ z).expect fun m => W n m.dst.2 :=
    expect_occ_eq H τ hHr hτ.onMenu (fun z => W n z.2) (x₀, b₀)
  -- the horizon, and one step of the recursion, at every memory that occurs
  have e3 : Meas.expect o (fun z => W n z.2)
      = Meas.expect o fun z => z.2.expect fun x => (H.moveLaw τ (x, z.2)).expect fun m =>
          efeMoveCost G r cost m + W n m.dst.2 :=
    Meas.expect_congr fun z hz => by
      have hz := Finsupp.mem_support_iff.1 hz
      exact (sophFixed_fuel G σ see U r cost pol hG hσ hpol Poss hPoss hU n z.2 (hrank z hz)).trans
        (sophFixed_succ_eq G σ see U r cost pol hG hpol n z.2
          (isProb_of_posterior_fibre o ho z hz _ (hbel z.2)))
  -- the memory is the belief given the memory: the state may be drawn anew from it
  have e4 := expect_tower o Prod.snd Prod.fst (fun μ : FinDist K X => μ.toFinsupp) hbel
    fun μ x => (H.moveLaw τ (x, μ)).expect fun m => efeMoveCost G r cost m + W n m.dst.2
  simp only [FinDist.expect_toFinsupp, Prod.mk.eta, FinDist.expect_add_fun,
    Meas.expect_add_fun] at e3 e4
  rw [← e4, ← e1] at e3
  exact (add_right_cancel_of_module (K := K) (e2.symm.trans e3)).symm

/-- **the start memory holds the start state possible**, if it is the belief given the memory.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `Mem`: the memories
* `[DecidableEq Mem]`: the fibres of the memory
* `G`: the model
* `σ`: the state policy
* `see`: the sensor
* `upd`: the update of the memory
* `r`: the agent
* `pol`: the procedure
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws of `G`
* `hpol`: for every memory the procedure is a policy
* `x₀`: the start state
* `μ₀`: the start memory
* `b`: the meaning of the start memory, a measure
* `hbel`: `b` is a posterior of the states with the memory `μ₀`, on the form with a mind

The result is that `b` and the mass of the states with the memory `μ₀` are not 0 at `x₀`. -/
theorem start_ne_zero_of_isBeliefAt [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    {Mem : Type} [DecidableEq Mem] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (see : Sensor S X Ω) (upd : Mem → Ω → Mem) (r : S.M) (pol : Mem → S.E → S.B → FinDist K S.A)
    (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (hpol : ∀ μ, Profile.IsPolicy (pol μ)) (x₀ : X)
    (μ₀ : Mem) (b : Meas K X)
    (hbel : IsPosteriorOf b (Meas.map Prod.fst
      (fibre Prod.snd (occ (withMind G see upd) (mindPolicy G r pol σ) (x₀, μ₀)) μ₀))) :
    b x₀ ≠ 0 ∧ Meas.mass (Meas.map Prod.fst
      (fibre Prod.snd (occ (withMind G see upd) (mindPolicy G r pol σ) (x₀, μ₀)) μ₀)) ≠ 0 := by
  have hτ := mindPolicy_isPolicyAtDraws G see upd r pol σ hpol hσ
  have h0 := occ_start_ne_zero _ _ (withMind_rankLaw G see upd hG.rank_lt) hτ.onMenu
    (moveLaw_nonNeg _ _ (withMind_wf G see upd hG) hτ) (x₀, μ₀)
  have h1 := hbel x₀
  rw [fst_fibre_mass_apply] at h1
  rw [← h1] at h0
  exact ⟨left_ne_zero_of_mul h0, right_ne_zero_of_mul h0⟩

/-- every state in the support of the start memory has a rank at most that of the start state, if
the memory is the belief given the memory.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `Mem`: the memories
* `[DecidableEq Mem]`: the fibres of the memory
* `G`: the model
* `σ`: the state policy
* `see`: the sensor
* `upd`: the update of the memory
* `r`: the agent
* `pol`: the procedure
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws of `G`
* `hpol`: for every memory the procedure is a policy
* `x₀`: the start state
* `μ₀`: the start memory
* `b`: the meaning of the start memory, a measure
* `hbel`: `b` is a posterior of the states with the memory `μ₀`, on the form with a mind
* `x`: the state
* `hx`: `b` has a weight other than 0 at `x`

The result is `G.rank x ≤ G.rank x₀`. -/
theorem rank_le_of_isBeliefAt [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    {Mem : Type} [DecidableEq Mem] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (see : Sensor S X Ω) (upd : Mem → Ω → Mem) (r : S.M) (pol : Mem → S.E → S.B → FinDist K S.A)
    (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (hpol : ∀ μ, Profile.IsPolicy (pol μ)) (x₀ : X)
    (μ₀ : Mem) (b : Meas K X)
    (hbel : IsPosteriorOf b (Meas.map Prod.fst
      (fibre Prod.snd (occ (withMind G see upd) (mindPolicy G r pol σ) (x₀, μ₀)) μ₀)))
    (x : X) (hx : b x ≠ 0) : G.rank x ≤ G.rank x₀ := by
  have hHr := withMind_rankLaw G see upd hG.rank_lt
  have hτ := mindPolicy_isPolicyAtDraws G see upd r pol σ hpol hσ
  have hM := (start_ne_zero_of_isBeliefAt G σ see upd r pol hG hσ hpol x₀ μ₀ b hbel).2
  have h2 := hbel x
  rw [fst_fibre_mass_apply] at h2
  exact occ_support_inv _ _ hHr hτ.onMenu (fun z => G.rank z.1 ≤ G.rank x₀)
    (fun m hm hs => ((hHr m hm).le).trans hs) (x₀, μ₀) le_rfl (x, μ₀)
    (by rw [← h2]; exact mul_ne_zero hx hM)

/-! ### The repairs of `SophFixedEqLinear`, side by side -/

/-- **the sophisticated value of a fixed procedure is its linear value**, first repair of
`SophFixedEqLinear`: at a horizon at least the rank of every state that the start memory lists
with a weight other than 0; the start state is one of them (`start_ne_zero_of_isBeliefAt`).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq (FinDist K X)]`: the fibres of the memory
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the model
* `σ`: the state policy
* `see`: the sensor
* `U`: the updating rule
* `r`: the agent
* `cost`: the cost
* `pol`: the procedure
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws of `G`
* `hpol`: for every memory the procedure is a policy
* `hU`: at `(G, σ, see)` the rule believes only successors
* `x₀`: the start state
* `b₀`: the start memory
* `hbel`: every memory is the belief given the memory, on the form with a mind from `(x₀, b₀)`
* `n`: the horizon
* `hn`: every state that `b₀` charges has a rank at most `n`

The result is `fixedValue … pol (x₀, b₀) = sophFixed … pol n b₀`. -/
theorem sophFixed_eq_linear_of_rank_le [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [WaitWF D] [DecidableEq (FinDist K X)] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)
    (U : UpdateRule S X K D Ω) (r : S.M) (cost : FinDist K X → S.E → S.B → S.A → V)
    (pol : FinDist K X → S.E → S.B → FinDist K S.A) (hG : G.WF) (hσ : σ.IsPolicyAtDraws G)
    (hpol : ∀ μ, Profile.IsPolicy (pol μ))
    (hU : ∀ b ω x', (U G σ see b ω).Charges x' → ∃ x, b.Charges x ∧ G.Succ x x')
    (x₀ : X) (b₀ : FinDist K X)
    (hbel : IsBeliefAt (withMind G see (U G σ see)) (mindPolicy G r pol σ) (x₀, b₀) Prod.snd
      Prod.fst id)
    (n : ℕ) (hn : ∀ x, b₀.Charges x → G.rank x ≤ n) :
    fixedValue G σ see U r cost pol (x₀, b₀) = sophFixed G σ see U r cost pol n b₀ :=
  sophFixed_eq_linear_general G σ see U r cost pol hG hσ hpol FinDist.Charges
    (fun _ _ h => FinDist.charges_of_mem_support (Finsupp.mem_support_iff.2 h))
    (fun b _ x' _ h => hU b _ x' h) x₀ b₀ hbel n hn

/-- **the sophisticated value of a fixed procedure is its linear value**, second repair of
`SophFixedEqLinear`: the claim unchanged, but that the rule believes only successors is read on
the measures (`toFinsupp`), as the hypothesis on the beliefs is.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq (FinDist K X)]`: the fibres of the memory
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the model
* `σ`: the state policy
* `see`: the sensor
* `U`: the updating rule
* `r`: the agent
* `cost`: the cost
* `pol`: the procedure
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws of `G`
* `hpol`: for every memory the procedure is a policy
* `hU`: at `(G, σ, see)`, a state in the support of the updated memory is a successor of a state
  in the support of the memory
* `x₀`: the start state
* `b₀`: the start memory
* `hbel`: every memory is the belief given the memory, on the form with a mind from `(x₀, b₀)`
* `n`: the horizon
* `hn`: the rank of `x₀` is at most `n`

The result is `fixedValue … pol (x₀, b₀) = sophFixed … pol n b₀`. -/
theorem sophFixed_eq_linear_of_support [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [WaitWF D] [DecidableEq (FinDist K X)] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)
    (U : UpdateRule S X K D Ω) (r : S.M) (cost : FinDist K X → S.E → S.B → S.A → V)
    (pol : FinDist K X → S.E → S.B → FinDist K S.A) (hG : G.WF) (hσ : σ.IsPolicyAtDraws G)
    (hpol : ∀ μ, Profile.IsPolicy (pol μ))
    (hU : ∀ b ω x', (U G σ see b ω).toFinsupp x' ≠ 0 → ∃ x, b.toFinsupp x ≠ 0 ∧ G.Succ x x')
    (x₀ : X) (b₀ : FinDist K X)
    (hbel : IsBeliefAt (withMind G see (U G σ see)) (mindPolicy G r pol σ) (x₀, b₀) Prod.snd
      Prod.fst id)
    (n : ℕ) (hn : G.rank x₀ ≤ n) :
    fixedValue G σ see U r cost pol (x₀, b₀) = sophFixed G σ see U r cost pol n b₀ :=
  sophFixed_eq_linear_general G σ see U r cost pol hG hσ hpol (fun b x => b.toFinsupp x ≠ 0)
    (fun _ _ h => h) (fun b _ x' _ h => hU b _ x' h) x₀ b₀ hbel n fun x hx =>
      (rank_le_of_isBeliefAt G σ see (U G σ see) r pol hG hσ hpol x₀ b₀ _ (hbel b₀) x hx).trans hn

/-- **the sophisticated value of a fixed procedure is its linear value**, third repair of
`SophFixedEqLinear`: the claim unchanged, for a non-negative start memory.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq (FinDist K X)]`: the fibres of the memory
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the model
* `σ`: the state policy
* `see`: the sensor
* `U`: the updating rule
* `r`: the agent
* `cost`: the cost
* `pol`: the procedure
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws of `G`
* `hpol`: for every memory the procedure is a policy
* `hU`: at `(G, σ, see)` the rule believes only successors
* `x₀`: the start state
* `b₀`: the start memory
* `hb₀`: the listed weights of `b₀` are non-negative
* `hbel`: every memory is the belief given the memory, on the form with a mind from `(x₀, b₀)`
* `n`: the horizon
* `hn`: the rank of `x₀` is at most `n`

The result is `fixedValue … pol (x₀, b₀) = sophFixed … pol n b₀`. -/
theorem sophFixed_eq_linear_of_nonNeg [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [WaitWF D] [DecidableEq (FinDist K X)] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)
    (U : UpdateRule S X K D Ω) (r : S.M) (cost : FinDist K X → S.E → S.B → S.A → V)
    (pol : FinDist K X → S.E → S.B → FinDist K S.A) (hG : G.WF) (hσ : σ.IsPolicyAtDraws G)
    (hpol : ∀ μ, Profile.IsPolicy (pol μ))
    (hU : ∀ b ω x', (U G σ see b ω).Charges x' → ∃ x, b.Charges x ∧ G.Succ x x')
    (x₀ : X) (b₀ : FinDist K X) (hb₀ : b₀.NonNeg)
    (hbel : IsBeliefAt (withMind G see (U G σ see)) (mindPolicy G r pol σ) (x₀, b₀) Prod.snd
      Prod.fst id)
    (n : ℕ) (hn : G.rank x₀ ≤ n) :
    fixedValue G σ see U r cost pol (x₀, b₀) = sophFixed G σ see U r cost pol n b₀ :=
  sophFixed_eq_linear_of_rank_le G σ see U r cost pol hG hσ hpol hU x₀ b₀ hbel n fun x hx =>
    (rank_le_of_isBeliefAt G σ see (U G σ see) r pol hG hσ hpol x₀ b₀ _ (hbel b₀) x
      (Finsupp.mem_support_iff.1 ((FinDist.mem_support_toFinsupp_iff b₀ hb₀ x).2 hx))).trans hn

end Mind
end SafeAgents

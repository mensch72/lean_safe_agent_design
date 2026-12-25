import Trial.Mind.BeliefOcc

/-!
# Trial: the own policy factors out of the filter (plan task 5.2, decision 4)

On an AI player `r` whose sensor shows its own play, proved:

* `fwd_factor`: the filter is the filter with the own actions as inputs, times the product of the
  weights that `r`'s decision procedure gives to the actions shown.
* `posterior_update`: hence the normalised filter does not depend on `r`'s own policy, wherever
  the readings have a non-zero mass; `posterior_update_withMind`: the same on the form with the
  memory, where the hypotheses on the memory and the policies hold by construction.

The proof goes by induction on the readings, with the belief and the memory `μ₀` that all its
states share.  One step (`bayesStep_factor`): a reading that shows no move of `r` leaves nothing to
factor; a reading that shows `r` the label `l` and the action `a` keeps only the draws with this
label, where σ gives `a` the weight `pol μ₀ l.1 l.2 a`, for the memory at a draw is the memory
before it.  The step of the belief, not normalised, lies again within one memory (the update of
`μ₀`), and the rest of the filter is linear in the belief (`fwdFree_smul`).
-/

namespace SafeAgents
namespace Mind

open EventGameForm

variable {S : GameSig} {X K D Ω Mem : Type}

/-! ## Means over finite laws -/

/-- a constant factor comes out of a mean.

* `K`: the scalars, the weights
* `α`: the points
* `V`: the values
* `[CommSemiring K]`, `[AddCommMonoid V]`, `[Module K V]`: values with commuting weights in `K`
* `d`: the law
* `c`: the factor
* `f`: the function

The result is `(d.expect fun a => c • f a) = c • d.expect f`. -/
theorem FD.expect_smul_fun [CommSemiring K] {α V : Type} [AddCommMonoid V] [Module K V]
    (d : FinDist K α) (c : K) (f : α → V) : (d.expect fun a => c • f a) = c • d.expect f := by
  rw [← FinDist.expect_toFinsupp, Meas.expect_smul_fun, FinDist.expect_toFinsupp]

/-- the mean of a function that is 0 outside one point.

* `K`: the scalars, the weights
* `α`: the points
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: values with weights in `K`
* `[DecidableEq α]`: the weight of a point
* `d`: the law
* `a`: the point
* `g`: the function
* `h`: `g` is 0 at every other point

The result is `d.expect g = d.weight a • g a`. -/
theorem FD.expect_eq_weight_smul [Semiring K] {α V : Type} [AddCommMonoid V] [Module K V]
    [DecidableEq α] (d : FinDist K α) (a : α) (g : α → V) (h : ∀ a', a' ≠ a → g a' = 0) :
    d.expect g = d.weight a • g a := by
  have h1 := FD.map_expect (LinearMap.toSpanSingleton K V (g a)) d
    fun b => if b = a then (1 : K) else 0
  rw [LinearMap.toSpanSingleton_apply] at h1
  rw [FinDist.weight_eq_expect, h1]
  refine congrArg d.expect (funext fun b => ?_)
  rw [LinearMap.toSpanSingleton_apply]
  split_ifs with hb
  · rw [hb, one_smul]
  · rw [h b hb, zero_smul]

/-- the mean over the law of the next move: over the draw, the action and the landing.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: values with weights in `K`
* `G`: the form
* `σ`: the state policy
* `x`: the state
* `f`: the function of the move

The result is the equation of the mean and the three nested means. -/
theorem expect_moveLaw_eq [Semiring K] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (x : X) (f : Move S X → V) :
    (G.moveLaw σ x).expect f = (G.pre x).expect fun p => (σ p.1 p.2).expect fun a =>
      (G.land p.1 p.2 a).expect fun x' => f ⟨x, p.1, p.2, a, x'⟩ := by
  unfold moveLaw
  simp only [FinDist.expect_bind, FinDist.expect_map]

/-- on a well-formed form every charged draw is the draw of a move.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `G`: the form
* `hG`: `G` is well formed
* `x`: the state
* `p`: the draw, a mover event and a decision state
* `hp`: the draw is charged at `x`

The result is a move of `G` from `x` with this mover event and this decision state. -/
theorem exists_isMove_of_charges [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    (G : EventGameForm S X K D) (hG : G.WF) {x : X} {p : S.E × X} (hp : (G.pre x).Charges p) :
    ∃ m, G.IsMove m ∧ m.src = x ∧ m.y = p.2 := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hG.menu_ok x p hp).1
  obtain ⟨x', hx'⟩ := Aspiration.exists_charges_of_mass _ (hG.land_prob x p hp a ha).2
  exact ⟨⟨x, p.1, p.2, a, x'⟩, ⟨hp, ha, hx'⟩, rfl, rfl⟩

/-! ## One step -/

/-- **one step of the factorisation**: at a reading that shows `r` the label `l` and the action
`a`, the step of a belief within the memory `μ₀` is the step under the policy that plays `a` at the
moves of `r`, times the weight that `pol` gives `a` at the memory `μ₀` and the label `l`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `Mem`: the memories
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`: the test of the reading
* `G`: the form
* `σ`: the state policy
* `r`: the AI player
* `see`: the sensor
* `dec`: the decoding
* `mem`: the memory read in each state
* `upd`: the update of the memory
* `pol`: the decision procedure
* `hG`: `G` is well formed
* `hsee`: the sensor shows `r` its own play
* `hmem`: `mem` is a memory with the update `upd`
* `hpol`: σ is `pol` at the moves of `r`
* `b`: the belief
* `μ₀`: the memory
* `hb`: every state charged by `b` has the memory `μ₀`
* `ω`: the reading
* `l`: the label shown
* `a`: the action shown
* `hd`: the decoding of `ω` is `l` and `a`

The result is the equation of the two steps, as measures. -/
theorem bayesStep_factor [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    [DecidableEq Ω] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M)
    (see : Sensor S X Ω) (dec : Ω → Option (S.Label × S.A)) (mem : X → Mem) (upd : Mem → Ω → Mem)
    (pol : Mem → S.E → S.B → FinDist K S.A) (hG : G.WF) (hsee : SeesOwnPlay G r see dec)
    (hmem : MemoryOf G see mem upd)
    (hpol : ∀ e, S.owner e = r → ∀ y, σ e y = pol (mem y) e (G.info r y))
    (b : FinDist K X) (μ₀ : Mem) (hb : ∀ x, b.Charges x → mem x = μ₀) (ω : Ω) (l : S.Label)
    (a : S.A) (hd : dec ω = some (l, a)) :
    (bayesStep G σ see b ω).toFinsupp = (pol μ₀ l.1 l.2).weight a •
      (bayesStep G (σ.update r fun _ _ => FinDist.pure a) see b ω).toFinsupp := by
  rw [FinDist.toFinsupp, FinDist.toFinsupp, bayesStep_expect, bayesStep_expect,
    ← FD.expect_smul_fun]
  refine FinDist.expect_congr b _ _ fun q hq hq0 => ?_
  have hx : mem q.1 = μ₀ := hb q.1 ⟨q.2, hq, hq0⟩
  rw [expect_moveLaw_eq, expect_moveLaw_eq, ← FD.expect_smul_fun]
  refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
  -- the landing measure of an action; it is 0 unless the draw has the label and the action is `a`
  let g : S.A → Meas K X := fun a' => (G.land p.1.1 p.1.2 a').expect fun x' =>
    if see.ofMove ⟨q.1, p.1.1, p.1.2, a', x'⟩ = ω then Finsupp.single x' 1 else 0
  have h0 : ∀ a', ¬ (S.owner p.1.1 = r ∧ G.label p.1.1 p.1.2 = l ∧ a' = a) → g a' = 0 := by
    intro a' hn
    refine FD.expect_eq_zero _ _ fun x' _ => ite_eq_right fun hω => hn ?_
    have h1 := hsee p.1.1 p.1.2 a' x'
    rw [show see p.1.1 p.1.2 a' x' = ω from hω, hd] at h1
    split_ifs at h1 with ho
    have h2 := Prod.mk.inj (Option.some.inj h1)
    exact ⟨ho, h2.1.symm, h2.2.symm⟩
  show (σ p.1.1 p.1.2).expect g
    = _ • ((σ.update r fun _ _ => FinDist.pure a) p.1.1 p.1.2).expect g
  by_cases ho : S.owner p.1.1 = r
  · have hu : (σ.update r fun _ _ => FinDist.pure a) p.1.1 p.1.2 = FinDist.pure a := by
      simp [StatePolicy.update, ho]
    rw [hu, FinDist.expect_pure,
      FD.expect_eq_weight_smul _ a g fun a' ha' => h0 a' fun hn => ha' hn.2.2]
    by_cases hl : G.label p.1.1 p.1.2 = l
    · obtain ⟨m, hm, hs, hy⟩ := exists_isMove_of_charges G hG ⟨p.2, hp, hp0⟩
      have hμ : mem p.1.2 = μ₀ := by rw [← hy, (hmem m hm).1, hs, hx]
      have hl1 : l = (p.1.1, G.info r p.1.2) := by
        rw [← hl, ← ho]
        rfl
      rw [hpol p.1.1 ho, hμ, hl1]
    · rw [h0 a fun hn => hl hn.2.1, smul_zero, smul_zero]
  · have h1 : ∀ d : FinDist K S.A, d.expect g = 0 := fun d =>
      FD.expect_eq_zero _ _ fun a' _ => h0 a' fun hn => ho hn.1
    rw [h1, h1, smul_zero]

/-! ## The filter with the own actions as inputs is linear in the belief -/

/-- a step of the filter with the own actions as inputs commutes with a constant factor.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Semiring K]`: weights are added and multiplied
* `[DecidableEq Ω]`: the test of the reading
* `G`: the form
* `σ`: the state policy
* `r`: the AI player
* `see`: the sensor
* `dec`: the decoding
* `b`, `b'`: the two beliefs
* `c`: the factor
* `h`: as measures, `b` is `c • b'`
* `ω`: the reading

The result is that the step of `b` is `c •` the step of `b'`, as measures. -/
theorem bayesStepFree_smul [Semiring K] [DecidableEq Ω] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (r : S.M) (see : Sensor S X Ω) (dec : Ω → Option (S.Label × S.A))
    {b b' : FinDist K X} {c : K} (h : b.toFinsupp = c • b'.toFinsupp) (ω : Ω) :
    (bayesStepFree G σ r see dec b ω).toFinsupp
      = c • (bayesStepFree G σ r see dec b' ω).toFinsupp := by
  unfold bayesStepFree
  rcases dec ω with _ | ⟨l, a⟩
  · exact bayesStep_smul G σ see h ω
  · exact bayesStep_smul G _ see h ω

/-- the filter with the own actions as inputs commutes with a constant factor.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Semiring K]`: weights are added and multiplied
* `[DecidableEq Ω]`: the test of the reading
* `G`: the form
* `σ`: the state policy
* `r`: the AI player
* `see`: the sensor
* `dec`: the decoding
* `b`, `b'`: the two beliefs
* `c`: the factor
* `h`: as measures, `b` is `c • b'`
* `o`: the readings

The result is that the filter from `b` is `c •` the filter from `b'`, as measures. -/
theorem fwdFree_smul [Semiring K] [DecidableEq Ω] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (r : S.M) (see : Sensor S X Ω) (dec : Ω → Option (S.Label × S.A))
    {b b' : FinDist K X} {c : K} (h : b.toFinsupp = c • b'.toFinsupp) (o : List Ω) :
    (fwdFree G σ r see dec b o).toFinsupp = c • (fwdFree G σ r see dec b' o).toFinsupp := by
  induction o generalizing b b' with
  | nil => exact h
  | cons ω o ih => exact ih (bayesStepFree_smul G σ r see dec h ω)

/-! ## The factorisation -/

/-- **factorisation** (task 5.2): if the sensor shows `r` its own play, the memory is
written from the readings, `r`'s policy reads the state through the memory and its information
only (in the form `pol (mem y) e (info r y)`), and the start belief lies within the memory `μ₀`,
then the filter is the filter with the own actions as inputs times the product of the weights
that `pol` gives to the actions shown.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `Mem`: the memories
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`: the test of the reading
* `G`: the form
* `σ`: the state policy
* `r`: the AI player
* `see`: the sensor
* `dec`: the decoding
* `mem`: the memory read in each state
* `upd`: the update of the memory
* `pol`: the decision procedure
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws
* `hsee`: the sensor shows `r` its own play
* `hmem`: `mem` is a memory with the update `upd`
* `hpol`: σ is `pol` at the moves of `r`
* `b`: the start belief
* `μ₀`: the start memory
* `hb`: every state charged by `b` has the memory `μ₀`
* `o`: the readings

The result is `fwd G σ see b o = ownWeight pol upd dec μ₀ o • fwdFree G σ r see dec b o`,
as measures. -/
theorem fwd_factor [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] [DecidableEq Ω]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M) (see : Sensor S X Ω)
    (dec : Ω → Option (S.Label × S.A)) (mem : X → Mem) (upd : Mem → Ω → Mem)
    (pol : Mem → S.E → S.B → FinDist K S.A) (hG : G.WF) (hσ : σ.IsPolicyAtDraws G)
    (hsee : SeesOwnPlay G r see dec) (hmem : MemoryOf G see mem upd)
    (hpol : ∀ e, S.owner e = r → ∀ y, σ e y = pol (mem y) e (G.info r y))
    (b : FinDist K X) (μ₀ : Mem) (hb : ∀ x, b.Charges x → mem x = μ₀) (o : List Ω) :
    (fwd G σ see b o).toFinsupp
      = ownWeight pol upd dec μ₀ o • (fwdFree G σ r see dec b o).toFinsupp := by
  induction o generalizing b μ₀ with
  | nil =>
    rw [ownWeight, one_smul]
    rfl
  | cons ω o ih =>
    have h2 := ih (bayesStep G σ see b ω) (upd μ₀ ω) fun y hy => by
      obtain ⟨m, hm, hmv, hω, rfl⟩ := bayesStep_charges G σ see hσ.onMenu hy
      rw [(hmem m hmv).2, (hmem m hmv).1, hb m.src hm, hω]
    rw [fwd_cons, h2]
    show _ = _ • (fwdFree G σ r see dec (bayesStepFree G σ r see dec b ω) o).toFinsupp
    rcases hd : dec ω with _ | ⟨l, a⟩
    · have h1 : bayesStepFree G σ r see dec b ω = bayesStep G σ see b ω := by
        simp only [bayesStepFree, hd]
      rw [h1]
      simp only [ownWeight, hd, one_mul]
    · have h1 : (bayesStep G σ see b ω).toFinsupp = (pol μ₀ l.1 l.2).weight a •
          (bayesStepFree G σ r see dec b ω).toFinsupp := by
        rw [bayesStep_factor G σ r see dec mem upd pol hG hsee hmem hpol b μ₀ hb ω l a hd]
        simp only [bayesStepFree, hd]
      rw [fwdFree_smul G σ r see dec h1 o, smul_smul]
      simp only [ownWeight, hd]
      rw [mul_comm]

/-- **the posterior does not depend on the own policy** (from `fwd_factor` and
`fwdFree_update`): for two policies that differ at the moves of `r` only, both of the form of
`fwd_factor`, the normalised filters have the same denotation wherever both give the readings a
non-zero mass.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `Mem`: the memories
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`: the test of the reading
* `G`: the form
* `σ₁`, `σ₂`: the two state policies
* `r`: the AI player
* `see`: the sensor
* `dec`: the decoding
* `mem`: the memory read in each state
* `upd`: the update of the memory
* `pol₁`, `pol₂`: the two decision procedures
* `hG`: `G` is well formed
* `hσ₁`, `hσ₂`: σ₁ and σ₂ are policies at the draws
* `h₁₂`: σ₂ is σ₁ at the moves of the other movers
* `hsee`: the sensor shows `r` its own play
* `hmem`: `mem` is a memory with the update `upd`
* `hpol₁`, `hpol₂`: σ₁ is `pol₁` and σ₂ is `pol₂` at the moves of `r`
* `b`: the start belief
* `μ₀`: the start memory
* `hb`: every state charged by `b` has the memory `μ₀`
* `o`: the readings
* `hm₁`, `hm₂`: the two filters have non-zero mass

The result is the equation of the denotations of the two normalised filters. -/
theorem posterior_update [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    [DecidableEq Ω] (G : EventGameForm S X K D) (σ₁ σ₂ : StatePolicy S X K) (r : S.M)
    (see : Sensor S X Ω) (dec : Ω → Option (S.Label × S.A)) (mem : X → Mem) (upd : Mem → Ω → Mem)
    (pol₁ pol₂ : Mem → S.E → S.B → FinDist K S.A) (hG : G.WF) (hσ₁ : σ₁.IsPolicyAtDraws G)
    (hσ₂ : σ₂.IsPolicyAtDraws G) (h₁₂ : ∀ e, S.owner e ≠ r → σ₂ e = σ₁ e)
    (hsee : SeesOwnPlay G r see dec) (hmem : MemoryOf G see mem upd)
    (hpol₁ : ∀ e, S.owner e = r → ∀ y, σ₁ e y = pol₁ (mem y) e (G.info r y))
    (hpol₂ : ∀ e, S.owner e = r → ∀ y, σ₂ e y = pol₂ (mem y) e (G.info r y))
    (b : FinDist K X) (μ₀ : Mem) (hb : ∀ x, b.Charges x → mem x = μ₀) (o : List Ω)
    (hm₁ : (fwd G σ₁ see b o).mass ≠ 0) (hm₂ : (fwd G σ₂ see b o).mass ≠ 0) :
    (normalise (fwd G σ₁ see b o)).toFinsupp = (normalise (fwd G σ₂ see b o)).toFinsupp := by
  have he : σ₂ = σ₁.update r σ₂ := by
    funext e
    simp only [StatePolicy.update]
    split_ifs with h
    · rfl
    · exact h₁₂ e h
  have hf : fwdFree G σ₂ r see dec b o = fwdFree G σ₁ r see dec b o := by
    conv_lhs => rw [he]
    exact fwdFree_update G σ₁ σ₂ r see dec hsee b o
  rw [normalise_toFinsupp_of_smul
      (fwd_factor G σ₁ r see dec mem upd pol₁ hG hσ₁ hsee hmem hpol₁ b μ₀ hb o) hm₁,
    normalise_toFinsupp_of_smul
      (fwd_factor G σ₂ r see dec mem upd pol₂ hG hσ₂ hsee hmem hpol₂ b μ₀ hb o) hm₂, hf]

/-- **on the form with a memory, the posterior does not depend on the own decision procedure** (the
instance of `posterior_update` for `withMind` and `mindPolicy`; the hypotheses on the memory and
the policies hold there by construction).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `Mem`: the memories
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`: the test of the reading
* `G`: the form
* `σ`: the state policy of the other movers
* `r`: the AI player
* `see`: the sensor
* `dec`: the decoding
* `upd`: the update of the memory
* `pol₁`, `pol₂`: two decision procedures of `r`
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws
* `hpol₁`, `hpol₂`: at every memory, `pol₁` and `pol₂` are policies
* `hsee`: the sensor shows `r` its own play
* `x₀`: the start state
* `μ₀`: the start memory
* `o`: the readings
* `hm₁`, `hm₂`: under both procedures the readings have a non-zero mass

The result is the equation of the denotations of the two normalised filters on states and memories,
from `(x₀, μ₀)`. -/
theorem posterior_update_withMind [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    [DecidableEq Ω] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M)
    (see : Sensor S X Ω) (dec : Ω → Option (S.Label × S.A)) (upd : Mem → Ω → Mem)
    (pol₁ pol₂ : Mem → S.E → S.B → FinDist K S.A) (hG : G.WF) (hσ : σ.IsPolicyAtDraws G)
    (hpol₁ : ∀ μ, Profile.IsPolicy (pol₁ μ)) (hpol₂ : ∀ μ, Profile.IsPolicy (pol₂ μ))
    (hsee : SeesOwnPlay G r see dec) (x₀ : X) (μ₀ : Mem) (o : List Ω)
    (hm₁ : (fwd (withMind G see upd) (mindPolicy G r pol₁ σ) (see.comap Prod.fst)
      (FinDist.pure (x₀, μ₀)) o).mass ≠ 0)
    (hm₂ : (fwd (withMind G see upd) (mindPolicy G r pol₂ σ) (see.comap Prod.fst)
      (FinDist.pure (x₀, μ₀)) o).mass ≠ 0) :
    (normalise (fwd (withMind G see upd) (mindPolicy G r pol₁ σ) (see.comap Prod.fst)
        (FinDist.pure (x₀, μ₀)) o)).toFinsupp
      = (normalise (fwd (withMind G see upd) (mindPolicy G r pol₂ σ) (see.comap Prod.fst)
        (FinDist.pure (x₀, μ₀)) o)).toFinsupp := by
  have hread : ∀ pol : Mem → S.E → S.B → FinDist K S.A, ∀ e, S.owner e = r → ∀ z : X × Mem,
      mindPolicy G r pol σ e z = pol z.2 e ((withMind G see upd).info r z) := by
    intro pol e he z
    simp only [mindPolicy, he, ↓reduceIte]
    rfl
  exact posterior_update (withMind G see upd) (mindPolicy G r pol₁ σ) (mindPolicy G r pol₂ σ) r
    (see.comap Prod.fst) dec Prod.snd upd pol₁ pol₂ (withMind_wf G see upd hG)
    (mindPolicy_isPolicyAtDraws G see upd r pol₁ σ hpol₁ hσ)
    (mindPolicy_isPolicyAtDraws G see upd r pol₂ σ hpol₂ hσ)
    (fun e he => by funext z; simp only [mindPolicy, he, ↓reduceIte])
    (fun e z a z' => hsee e z.1 a z'.1) (withMind_memoryOf G see upd) (hread pol₁) (hread pol₂)
    _ μ₀ (fun z hz => by rw [FinDist.Charges.of_pure hz]) o hm₁ hm₂

end Mind
end SafeAgents

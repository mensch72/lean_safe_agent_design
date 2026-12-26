import SafeAgents.Mind.BeliefMarkov
import SafeAgents.Mind.BeliefOcc

/-!
# A Bayes filter is a belief given the memory (plan tasks 5.1 and 5.2)

* `Filter.exact`: on the form with the memory of a Bayes filter, the meaning of this memory is the
  belief given the memory, in the sense of `IsBeliefAt` (convention L9).
* `Filter.history_exact`: **the Bayes filter is the posterior**: the normalised filter, read as
  the meaning of the list of readings, is the belief given this list.

The proof (`agreesOnFibres_mix`).  Let `occ'` be the occupation measure of the form with the
memory.  For a belief `b` and a memory `μ₁` that means `b` up to normalisation, the mixture
`Σ_y b(y) occ'(y, μ₁)` is the sum of the point masses at the `(y, μ₁)` and, over the readings `ω`,
of the mixtures for the step of `b` at `ω` and the memory `upd μ₁ ω`; this memory again means that
step up to normalisation, because the filter is a Bayes filter and the step is linear in the
belief.  The property `AgreesOnFibres` (on every fibre, the measure is its mass times the meaning
of the memory) is closed under sums, so the claim follows by induction on a bound of the ranks.

Only the rank law, a policy on the menus and a commutative semiring of weights are used; the memory
need not tick, so states of different ranks may share a memory.
-/

namespace SafeAgents
namespace Mind

open EventGameForm

variable {S : GameSig} {X K D Ω Mem : Type}

/-! ## Sums over the values of a key -/

/-- a mean of finite sums is the sum of the means.

* `K`: the scalars, the weights
* `α`: the points
* `ι`: the indices
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: values with weights in `K`
* `d`: the law
* `s`: the finite set of indices
* `g`: the functions

The result is `(d.expect fun a => ∑ i ∈ s, g i a) = ∑ i ∈ s, d.expect (g i)`. -/
theorem FD.expect_finset_sum [Semiring K] {α ι V : Type} [AddCommMonoid V] [Module K V]
    (d : FinDist K α) (s : Finset ι) (g : ι → α → V) :
    (d.expect fun a => ∑ i ∈ s, g i a) = ∑ i ∈ s, d.expect (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [FinDist.expect]
  | insert i s hi ih => simp only [Finset.sum_insert hi, FinDist.expect_add_fun, ih]

/-- a mean is the sum, over the values of a key, of the means over the points with this value.

* `K`: the scalars, the weights
* `α`: the points
* `ι`: the values of the key
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: values with weights in `K`
* `[DecidableEq ι]`: the comparison of the values of the key
* `d`: the law
* `key`: the key of each point
* `f`: the function

The result is the equation of `d.expect f` and the sum, over the keys of the entries of `d`. -/
theorem FD.expect_eq_sum_key [Semiring K] {α ι V : Type} [DecidableEq ι] [AddCommMonoid V]
    [Module K V] (d : FinDist K α) (key : α → ι) (f : α → V) :
    d.expect f = ∑ i ∈ (d.entries.map fun q => key q.1).toFinset,
      d.expect fun a => if key a = i then f a else 0 := by
  rw [← FD.expect_finset_sum]
  refine FinDist.expect_congr _ _ _ fun q hq _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (List.mem_toFinset.2 (List.mem_map_of_mem hq))]

/-! ## The form with the memory of the filter -/

/-- the occupation measure of the form with a memory, by the first move of the form.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `Mem`: the memories
* `[Semiring K]`: weights are added and multiplied
* `G`: the form
* `σ`: the state policy (it does not read the memory)
* `see`: the sensor
* `upd`: the update of the memory
* `hG`: `G` satisfies the rank law
* `hσ`: σ plays actions of the menus only
* `x`: the start state
* `μ`: the start memory

The result is: the point mass at `(x, μ)`, plus the mean over the moves of `G` from `x` of the
occupation measures at the landing state with the updated memory. -/
theorem occ_withMind_eq [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (see : Sensor S X Ω) (upd : Mem → Ω → Mem) (hG : G.RankLaw) (hσ : σ.OnMenu G) (x : X)
    (μ : Mem) :
    occ (withMind G see upd) (fun e z => σ e z.1) (x, μ)
      = Meas.pure (x, μ) + (G.moveLaw σ x).expect fun m =>
          occ (withMind G see upd) (fun e z => σ e z.1) (m.dst, upd μ (see.ofMove m)) := by
  rw [occ_eq _ _ (withMind_rankLaw G see upd hG) (fun e z a h => hσ e z.1 a h) (x, μ),
    moveLaw_withMind, FinDist.expect_map]
  rfl

/-! ## Measures that agree with a meaning of the memory on every fibre -/

/-- a measure on states and memories **agrees with** the meaning `bel` of the memory: on the fibre
of every memory `μ` it is the mass of this fibre times `bel μ` (a device of the proof of
`Filter.exact`; the property is linear in the measure).

* `X`: the states
* `K`: the scalars, the weights
* `Mem`: the memories
* `[Semiring K]`: weights are added and multiplied
* `[DecidableEq Mem]`: the fibres
* `bel`: the meaning of each memory, a measure on states
* `J`: the measure on states and memories -/
def AgreesOnFibres [Semiring K] [DecidableEq Mem] (bel : Mem → Meas K X) (J : Meas K (X × Mem)) :
    Prop :=
  ∀ μ x, bel μ x * Meas.mass (fibre Prod.snd J μ) = J (x, μ)

/-- the measure 0 agrees with every meaning.

* `X`: the states
* `K`: the scalars, the weights
* `Mem`: the memories
* `[Semiring K]`: weights are added and multiplied
* `[DecidableEq Mem]`: the fibres
* `bel`: the meaning of each memory

The result is `AgreesOnFibres bel 0`. -/
theorem AgreesOnFibres.zero [Semiring K] [DecidableEq Mem] (bel : Mem → Meas K X) :
    AgreesOnFibres bel (0 : Meas K (X × Mem)) := by
  intro μ x
  simp [mass_fibre_eq_expect]

/-- the sum of two measures that agree with a meaning agrees with it.

* `X`: the states
* `K`: the scalars, the weights
* `Mem`: the memories
* `[Semiring K]`: weights are added and multiplied
* `[DecidableEq Mem]`: the fibres
* `bel`: the meaning of each memory
* `J`, `J'`: the two measures
* `h`, `h'`: they agree with `bel`

The result is `AgreesOnFibres bel (J + J')`. -/
theorem AgreesOnFibres.add [Semiring K] [DecidableEq Mem] {bel : Mem → Meas K X}
    {J J' : Meas K (X × Mem)} (h : AgreesOnFibres bel J) (h' : AgreesOnFibres bel J') :
    AgreesOnFibres bel (J + J') := by
  intro μ x
  rw [mass_fibre_eq_expect, Meas.expect_add, mul_add, ← mass_fibre_eq_expect,
    ← mass_fibre_eq_expect, h μ x, h' μ x]
  rfl

/-- a belief put on one memory agrees with a meaning under which this memory means the belief, up
to normalisation.

* `X`: the states
* `K`: the scalars, the weights
* `Mem`: the memories
* `[Semiring K]`: weights are added and multiplied
* `[DecidableEq Mem]`: the fibres
* `bel`: the meaning of each memory
* `b`: the belief
* `μ₁`: the memory
* `h`: `bel μ₁` is a posterior of `b`

The result is `AgreesOnFibres bel (b.expect fun y => Meas.pure (y, μ₁))`. -/
theorem AgreesOnFibres.start [Semiring K] [DecidableEq Mem] {bel : Mem → Meas K X}
    {b : FinDist K X} {μ₁ : Mem} (h : IsPosteriorOf (bel μ₁) b.toFinsupp) :
    AgreesOnFibres bel (b.expect fun y => Meas.pure (y, μ₁)) := by
  classical
  intro μ x
  rw [mass_fibre_eq_expect, Meas.expect_eq_linearCombination, FD.map_expect, FD.expect_apply]
  simp only [← Meas.expect_eq_linearCombination, Meas.expect_pure]
  by_cases hμ : μ₁ = μ
  · subst hμ
    have h1 : (b.expect fun y => (Meas.pure (y, μ₁) : Meas K (X × Mem)) (x, μ₁))
        = b.toFinsupp x := by
      rw [FinDist.toFinsupp, FD.expect_apply]
      refine congrArg b.expect (funext fun y => ?_)
      simp [Meas.pure, Finsupp.single_apply]
    rw [h1, ← h x, FinDist.mass_toFinsupp, FinDist.mass_eq_expect]
    simp only [ite_true]
  · simp [hμ, Meas.pure, FinDist.expect]

/-- a step of a Bayes filter from a memory that means `b` up to normalisation leads to a memory
that means the step of `b` up to normalisation.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[CommSemiring K]`: weights are added and multiplied, in any order
* `[DecidableEq Ω]`: the test of the reading
* `G`: the form
* `σ`: the state policy
* `see`: the sensor
* `b`: the belief
* `β`: the meaning of the memory
* `β'`: the meaning of the updated memory
* `ω`: the reading
* `h`: β is a posterior of `b`
* `h'`: β' is a posterior of the step of β at `ω`

The result is that β' is a posterior of the step of `b` at `ω`. -/
theorem isPosteriorOf_bayesStep [CommSemiring K] [DecidableEq Ω] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) {b β : FinDist K X} {β' : Meas K X} {ω : Ω}
    (h : IsPosteriorOf β.toFinsupp b.toFinsupp)
    (h' : IsPosteriorOf β' (bayesStep G σ see β ω).toFinsupp) :
    IsPosteriorOf β' (bayesStep G σ see b ω).toFinsupp := by
  have hb : b.toFinsupp = Meas.mass b.toFinsupp • β.toFinsupp := by
    ext x
    rw [Finsupp.smul_apply, smul_eq_mul, mul_comm, h x]
  intro x
  rw [bayesStep_smul G σ see hb ω, mass_smul, Finsupp.smul_apply, smul_eq_mul, ← h' x,
    mul_left_comm]

/-- **the mixture of the occupation measures agrees with a Bayes filter**: for a belief `b` and a
memory `μ₁` that means `b` up to normalisation, the mixture over `b` of the occupation measures on
the form with the memory of the filter, started at `μ₁`, agrees with the meaning of the filter.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `Mem`: the memories
* `[CommSemiring K]`: weights are added and multiplied, in any order
* `[DecidableEq Ω]`, `[DecidableEq Mem]`: the test of the reading and the fibres
* `F`: the filter
* `G`: the form
* `σ`: the state policy
* `see`: the sensor
* `hG`: `G` satisfies the rank law
* `hσ`: σ plays actions of the menus only
* `hF`: `F` is a Bayes filter
* `n`: a bound of the ranks
* `b`: the belief
* `μ₁`: the memory

With the unnamed hypotheses that the states charged by `b` have a rank below `n` and that the
meaning of `μ₁` is a posterior of `b`, the result is that the mixture agrees with `F.bel`. -/
theorem agreesOnFibres_mix [CommSemiring K] [DecidableEq Ω] [DecidableEq Mem]
    (F : Filter Ω Mem K X) (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (see : Sensor S X Ω) (hG : G.RankLaw) (hσ : σ.OnMenu G) (hF : F.IsBayes G σ see) (n : ℕ) :
    ∀ (b : FinDist K X) (μ₁ : Mem), (∀ y, b.Charges y → G.rank y < n) →
      IsPosteriorOf (F.bel μ₁).toFinsupp b.toFinsupp →
      AgreesOnFibres (fun μ => (F.bel μ).toFinsupp)
        (b.expect fun y => occ (withMind G see F.upd) (fun e z => σ e z.1) (y, μ₁)) := by
  induction n with
  | zero =>
    intro b μ₁ hb _
    rw [FD.expect_eq_zero b _ fun y hy => absurd (hb y hy) (Nat.not_lt_zero _)]
    exact AgreesOnFibres.zero _
  | succ n ih =>
    intro b μ₁ hb hpost
    have hocc : (fun y => occ (withMind G see F.upd) (fun e z => σ e z.1) (y, μ₁))
        = fun y => Meas.pure (y, μ₁) + (G.moveLaw σ y).expect fun m =>
            occ (withMind G see F.upd) (fun e z => σ e z.1) (m.dst, F.upd μ₁ (see.ofMove m)) :=
      funext fun y => occ_withMind_eq G σ see F.upd hG hσ y μ₁
    rw [hocc, FinDist.expect_add_fun]
    refine AgreesOnFibres.add (AgreesOnFibres.start hpost) ?_
    rw [← FinDist.expect_bind, FD.expect_eq_sum_key _ see.ofMove]
    refine Finset.sum_induction _ _ (fun _ _ => AgreesOnFibres.add) (AgreesOnFibres.zero _)
      fun ω _ => ?_
    have hstep : ((b.bind (G.moveLaw σ)).expect fun m => if see.ofMove m = ω then
          occ (withMind G see F.upd) (fun e z => σ e z.1) (m.dst, F.upd μ₁ (see.ofMove m)) else 0)
        = (bayesStep G σ see b ω).expect fun y =>
            occ (withMind G see F.upd) (fun e z => σ e z.1) (y, F.upd μ₁ ω) := by
      rw [bayesStep_expect, FinDist.expect_bind]
      refine congrArg b.expect (funext fun y => congrArg (G.moveLaw σ y).expect
        (funext fun m => ?_))
      split_ifs with hm
      · rw [hm]
      · rfl
    rw [hstep]
    refine ih _ _ (fun y hy => ?_) (isPosteriorOf_bayesStep G σ see hpost (hF μ₁ ω))
    obtain ⟨m, hm, hmv, -, rfl⟩ := bayesStep_charges G σ see hσ hy
    have h1 := hb m.src hm
    have h2 := hG m hmv
    omega

/-- the image on the states of the fibre of a measure on states and memories, read at a state.

* `X`: the states
* `K`: the scalars, the weights
* `Mem`: the memories
* `[Semiring K]`: weights are added and multiplied
* `[DecidableEq Mem]`: the fibres
* `J`: the measure on states and memories
* `μ`: the memory
* `x`: the state

The result is `Meas.map Prod.fst (fibre Prod.snd J μ) x = J (x, μ)`. -/
theorem map_fst_fibre_apply [Semiring K] [DecidableEq Mem] (J : Meas K (X × Mem)) (μ : Mem)
    (x : X) : Meas.map Prod.fst (fibre Prod.snd J μ) x = J (x, μ) := by
  classical
  induction J using Finsupp.induction_linear with
  | zero => simp [fibre, Meas.map, Finsupp.filter_zero]
  | add J J' h h' =>
    have : fibre Prod.snd (J + J') μ = fibre Prod.snd J μ + fibre Prod.snd J' μ :=
      Finsupp.filter_add
    rw [this, Meas.map, Finsupp.mapDomain_add, Finsupp.add_apply, Finsupp.add_apply, ← h, ← h']
    rfl
  | single z w =>
    obtain ⟨y, ν⟩ := z
    by_cases hν : ν = μ
    · subst hν
      rw [fibre, Finsupp.filter_single_of_pos (fun z : X × Mem => z.2 = ν) rfl, Meas.map,
        Finsupp.mapDomain_single]
      simp [Finsupp.single_apply]
    · rw [fibre, Finsupp.filter_single_of_neg (fun z : X × Mem => z.2 = μ) hν]
      simp [Meas.map, hν]

/-- a Bayes filter whose first meaning is the point mass at the start state is the belief given
the memory on the form with this memory, under the policy that does not read the memory (task
5.2).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `Mem`: the memories
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`, `[DecidableEq Mem]`: the test of the reading and the fibres
* `F`: the filter
* `G`: the form
* `σ`: the state policy
* `see`: the sensor
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws
* `hF`: `F` is a Bayes filter
* `x₀`: the start state
* `μ₀`: the start memory
* `h₀`: the meaning of `μ₀` is a posterior of the point mass at `x₀`

The result is `IsBeliefAt` on `withMind G see F.upd` from `(x₀, μ₀)`, about the first component,
with the meaning `F.bel`. -/
theorem Filter.exact [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    [DecidableEq Ω] [DecidableEq Mem] (F : Filter Ω Mem K X) (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) (hG : G.WF) (hσ : σ.IsPolicyAtDraws G)
    (hF : F.IsBayes G σ see) (x₀ : X) (μ₀ : Mem)
    (h₀ : IsPosteriorOf (F.bel μ₀).toFinsupp (Meas.pure x₀)) :
    IsBeliefAt (withMind G see F.upd) (fun e z => σ e z.1) (x₀, μ₀) Prod.snd Prod.fst F.bel := by
  have h := agreesOnFibres_mix F G σ see hG.rank_lt hσ.onMenu hF (G.rank x₀ + 1)
    (FinDist.pure x₀) μ₀
    (fun y hy => by rw [FinDist.Charges.of_pure hy]; exact Nat.lt_succ_self _)
    (by rw [FinDist.toFinsupp_pure]; exact h₀)
  rw [FinDist.expect_pure] at h
  intro μ x
  rw [Meas.mass_map, map_fst_fibre_apply]
  exact h μ x

/-- **the Bayes filter is the posterior** (task 5.2): on the form whose memory is the list of the
readings, the normalised filter from the start state is the belief given the memory (the instance
of `Filter.exact` for `Filter.history`; so the hypotheses of `Filter.exact` can be met on every
well-formed form).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`: the test of the reading and the fibres
* `G`: the form
* `σ`: the state policy
* `see`: the sensor
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws
* `x₀`: the start state

The result is `IsBeliefAt` on the form with the list of the readings from `(x₀, [])`, about the
first component, with the meaning `fun o => normalise (fwd G σ see (FinDist.pure x₀) o)`. -/
theorem Filter.history_exact [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    [DecidableEq Ω] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)
    (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (x₀ : X) :
    IsBeliefAt (withMind G see fun μ ω => μ ++ [ω]) (fun e z => σ e z.1) (x₀, []) Prod.snd
      Prod.fst fun o => normalise (fwd G σ see (FinDist.pure x₀) o) := by
  have hm := moveLaw_nonNeg G σ hG hσ
  have hp : (FinDist.pure x₀ : FinDist K X).NonNeg := (FinDist.isProb_pure _).1
  have h₀ := normalise_isPosteriorOf hp
  rw [FinDist.toFinsupp_pure] at h₀
  exact Filter.exact (Filter.history G σ see (FinDist.pure x₀)) G σ see hG hσ
    (Filter.history_isBayes G σ see hm hp) x₀ [] h₀

end Mind
end SafeAgents

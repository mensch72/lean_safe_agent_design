import Trial.Power.CountInfoLinear

/-!
# Trial: Observed states as events: the recursion of the count on beliefs about the hidden state

`Trial/Power/CountInfoRec.lean` shows that for `ζ ≠ 1` the count of the observed sequences breaks
REC on the world states. Here is the recursion that it meets, for every `ζ`: on the laws `μ` of the
hidden state given the past observations.

* `RoundModel.obsStep`: from `μ`, while the human aims at the observation `g`, the law of the next
  state on `g`, not normalised; its mass is the probability `q(μ, g)` that `g` is observed.
* `RoundModel.beliefCount a ζ μ`: the count `Σ (a^k P_μ(g₁ … g_k))^ζ` of the sequences of
  observations from `μ`; at a known state it is `seqCount a ζ` (`beliefCount_pure`).
* `beliefCount_rec`: for a probability law `μ`,
  `V(μ) = 1 + Σ_g (a q(μ, g))^ζ V(μ | g)`, with `μ | g` the law of the next state given `g`. This is
  the recursion of N2, with the laws of the hidden state in place of the world states and the
  observations in place of the successors.

**Status**: proved in Lean, with the standard axioms only; the definitions are for review.
-/

namespace SafeAgents

/-- the expectation under a measure restricted to a set.

* `St`: the points (implicit)
* `d`: the measure
* `p`: the set, as a predicate
* `[DecidablePred p]`: membership is decidable
* `f`: the integrand

The result is `E_{d on p}[f] = E_d[f if p, else 0]`. -/
theorem meas_expect_filter {St : Type} (d : Meas ℝ St) (p : St → Prop) [DecidablePred p]
    (f : St → ℝ) :
    Meas.expect (d.filter p) f = Meas.expect d fun c => if p c then f c else 0 := by
  unfold Meas.expect
  rw [Finsupp.sum_filter_index, Finsupp.support_filter, Finset.sum_filter]
  exact Finset.sum_congr rfl fun c _ => by by_cases hp : p c <;> simp [hp]

namespace RoundModel

variable {n : ℕ} {St Ar Ah Γ : Type}

/-- **One observation from a law of the hidden state**: the state is drawn from `μ`, the human aims
at the goal `g` for one round, and only the next states that lie in `g` are kept. The result is not
normalised: its mass is the probability `q(μ, g)` that `g` is observed. A terminal state has no next
observation.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model
* `πr`: the robot's policy
* `h`: the human
* `g`: the goal, an observation
* `μ`: the law of the state

The result is a finite measure on the states. -/
noncomputable def obsStep (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar) (h : Fin n)
    (g : Γ) (μ : Meas ℝ St) : Meas ℝ St :=
  Finsupp.filter (fun c => M.target g c = true)
    (Meas.bind μ fun s => if M.terminal s then 0 else (M.stepLaw πr (M.cond h g) s).toFinsupp)

/-- **The count of the sequences of observations from a law of the hidden state**:
`Σ (a^k P_μ(g₁ … g_k))^ζ`, with `P_μ` the mean of the probabilities from the states. The sum is over
the sequences whose length is at most the greatest rank of a state that `μ` charges.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model
* `πr`: the robot's policy
* `h`: the human
* `a`, `ζ`: the discount per step and the exponent
* `μ`: the law of the state

The result is a real. -/
noncomputable def beliefCount (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar) (h : Fin n)
    (a ζ : ℝ) (μ : Meas ℝ St) : ℝ :=
  ((listsUpTo (M.goals h) (μ.support.sup M.rank)).map fun gs =>
    (a ^ gs.length * Meas.expect μ (M.seqProb πr h gs)) ^ ζ).sum

/-- the probability of a sequence from a law of the hidden state, after its first observation.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model
* `πr`: the robot's policy
* `h`: the human
* `g`: the first observation
* `gs`: the others
* `μ`: the law of the state

The result is `P_μ(g :: gs) = P_{obsStep g μ}(gs)`. -/
theorem expect_seqProb_cons (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar) (h : Fin n)
    (g : Γ) (gs : List Γ) (μ : Meas ℝ St) : Meas.expect μ (M.seqProb πr h (g :: gs)) =
      Meas.expect (M.obsStep πr h g μ) (M.seqProb πr h gs) := by
  unfold obsStep
  rw [meas_expect_filter, Meas.expect_bind]
  refine Meas.expect_congr fun s _ => ?_
  rw [seqProb]
  split_ifs with hs
  · rw [Meas.expect_zero]
  · rw [FinDist.expect_toFinsupp]

section Step

variable {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF) {πr : St → FinDist ℝ Ar}
  (hπ : IsPolicy M.robotMenu πr) {h : Fin n}
include hM hπ

/-- the measure after an observation is non-negative.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `hM`: `M.WF`
* `πr`: the robot's policy (implicit)
* `hπ`: it is a policy on the robot's menus
* `h`: the human (implicit)
* `g`: the observation (implicit)
* `hg`: it is a listed goal
* `μ`: the law of the state (implicit)
* `hμ`: `μ` is non-negative

The result is that `M.obsStep πr h g μ` is non-negative. -/
theorem obsStep_nonNeg {g : Γ} (hg : g ∈ M.goals h) {μ : Meas ℝ St} (hμ : Meas.NonNeg μ) :
    Meas.NonNeg (M.obsStep πr h g μ) := by
  have h1 : Meas.NonNeg (Meas.bind μ fun s =>
      if M.terminal s then 0 else (M.stepLaw πr (M.cond h g) s).toFinsupp) := by
    refine (Meas.nonNeg_iff _).2 fun c => ?_
    rw [Meas.bind_apply]
    refine Meas.expect_nonneg hμ fun s _ => ?_
    split_ifs with hs
    · exact le_rfl
    · exact (stepLaw_isProb hM hπ (hM.cond_joint h g hg) (Bool.eq_false_iff.2 hs)).1.toFinsupp c
  refine (Meas.nonNeg_iff _).2 fun c => ?_
  unfold obsStep
  rw [Finsupp.filter_apply]
  split_ifs
  · exact h1 c
  · exact le_rfl

/-- a state that is charged after an observation is a successor of a charged state, so its rank is
smaller than any bound on the ranks before.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `hM`: `M.WF`
* `πr`: the robot's policy (implicit)
* `hπ`: it is a policy on the robot's menus
* `h`: the human (implicit)
* `g`: the observation (implicit)
* `hg`: it is a listed goal
* `μ`: the law of the state (implicit)
* `c`: the state after the observation (implicit)
* `hc`: it is charged

The result is that some charged state `s` of `μ` has a greater rank. -/
theorem obsStep_support {g : Γ} (hg : g ∈ M.goals h) {μ : Meas ℝ St} {c : St}
    (hc : c ∈ (M.obsStep πr h g μ).support) : ∃ s ∈ μ.support, M.rank c < M.rank s := by
  unfold obsStep at hc
  rw [Finsupp.support_filter, Finset.mem_filter, Finsupp.mem_support_iff, Meas.bind_apply] at hc
  obtain ⟨s, hs, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc.1
  refine ⟨s, hs, ?_⟩
  by_cases ht : M.terminal s = true
  · simp [ht] at hne
  · have ht' : M.terminal s = false := Bool.eq_false_iff.2 ht
    simp only [ht', Bool.false_eq_true, ite_false] at hne
    have h1 : (M.stepLaw πr (M.cond h g) s).toFinsupp c ≠ 0 := fun e => hne (by
      show μ s • _ = (0 : ℝ)
      rw [e, smul_zero])
    exact rank_lt_of_isChild hM.form (isChild_of_stepLaw hπ (hM.cond_joint h g hg) ht'
      (FinDist.charges_of_mem_support (Finsupp.mem_support_iff.2 h1)))

/-- the probability of a sequence of listed goals from a non-negative measure is at least 0.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `hM`: `M.WF`
* `πr`: the robot's policy (implicit)
* `hπ`: it is a policy on the robot's menus
* `h`: the human (implicit)
* `μ`: the law of the state (implicit)
* `hμ`: `μ` is non-negative
* `gs`: the sequence (implicit)
* `hgs`: its goals are listed

The result is `0 ≤ P_μ(gs)`. -/
theorem expect_seqProb_nonneg {μ : Meas ℝ St} (hμ : Meas.NonNeg μ) {gs : List Γ}
    (hgs : ∀ g ∈ gs, g ∈ M.goals h) : 0 ≤ Meas.expect μ (M.seqProb πr h gs) :=
  Meas.expect_nonneg hμ fun s _ => seqProb_nonneg hM hπ h gs hgs s

/-- one step of the sum over the sequences of a bounded length from a law of the hidden state.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `hM`: `M.WF`
* `πr`: the robot's policy (implicit)
* `hπ`: it is a policy on the robot's menus
* `h`: the human (implicit)
* `a`, `ζ`: the discount per step and the exponent (implicit)
* `ha`: `0 ≤ a`
* `k`: the bound on the length
* `μ`: the law of the state (implicit)
* `hμ`: `μ` is non-negative

The result is `W_{k+1}(μ) = |μ|^ζ + Σ_g a^ζ W_k(obsStep g μ)`. -/
theorem beliefSum_succ {a ζ : ℝ} (ha : 0 ≤ a) (k : ℕ) {μ : Meas ℝ St} (hμ : Meas.NonNeg μ) :
    ((listsUpTo (M.goals h) (k + 1)).map fun gs =>
        (a ^ gs.length * Meas.expect μ (M.seqProb πr h gs)) ^ ζ).sum =
      Meas.mass μ ^ ζ + ((M.goals h).map fun g => a ^ ζ * ((listsUpTo (M.goals h) k).map fun gs =>
        (a ^ gs.length * Meas.expect (M.obsStep πr h g μ) (M.seqProb πr h gs)) ^ ζ).sum).sum := by
  have hterm : ∀ g ∈ M.goals h, ((listsUpTo (M.goals h) k).map fun gs =>
      (a ^ (gs.length + 1) * Meas.expect μ (M.seqProb πr h (g :: gs))) ^ ζ).sum =
      a ^ ζ * ((listsUpTo (M.goals h) k).map fun gs =>
        (a ^ gs.length * Meas.expect (M.obsStep πr h g μ) (M.seqProb πr h gs)) ^ ζ).sum := by
    intro g hg
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun gs hgs => ?_)
    have h0 := expect_seqProb_nonneg hM hπ (obsStep_nonNeg hM hπ hg hμ) (mem_listsUpTo.1 hgs).2
    rw [expect_seqProb_cons, ← Real.mul_rpow ha (mul_nonneg (pow_nonneg ha _) h0)]
    congr 1
    ring
  have hflat : ∀ L : List Γ, ((L.flatMap fun g => (listsUpTo (M.goals h) k).map (g :: ·)).map
      fun gs => (a ^ gs.length * Meas.expect μ (M.seqProb πr h gs)) ^ ζ).sum =
      (L.map fun g => ((listsUpTo (M.goals h) k).map fun gs =>
        (a ^ (gs.length + 1) * Meas.expect μ (M.seqProb πr h (g :: gs))) ^ ζ).sum).sum := by
    intro L
    induction L with
    | nil => rfl
    | cons g L ihL =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ihL, List.map_cons, List.sum_cons,
        List.map_map]
      rfl
  show (([] :: (M.goals h).flatMap fun g => (listsUpTo (M.goals h) k).map (g :: ·)).map
    fun gs => (a ^ gs.length * Meas.expect μ (M.seqProb πr h gs)) ^ ζ).sum = _
  rw [List.map_cons, List.sum_cons, hflat]
  congr 1
  · have h1 : M.seqProb πr h [] = fun _ => 1 := funext fun s => seqProb_nil M πr h s
    rw [h1, ← Meas.mass_eq_expect]
    simp
  · exact congrArg List.sum (List.map_congr_left hterm)

/-- the sum over the sequences from a law of the hidden state does not change once the bound is
that of the ranks of the charged states.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `hM`: `M.WF`
* `πr`: the robot's policy (implicit)
* `hπ`: it is a policy on the robot's menus
* `h`: the human (implicit)
* `a`, `ζ`: the discount per step and the exponent (implicit)
* `ha`: `0 ≤ a`
* `hζ`: `ζ ≠ 0`
* `k`: the bound on the length (implicit)
* `μ`: the law of the state (implicit)
* `hμ`: `μ` is non-negative
* `hk`: every state that `μ` charges has a rank of at most `k`

The result is that the sum with the bound `k` is `M.beliefCount πr h a ζ μ`. -/
theorem beliefSum_eq {a ζ : ℝ} (ha : 0 ≤ a) (hζ : ζ ≠ 0) {k : ℕ} {μ : Meas ℝ St}
    (hμ : Meas.NonNeg μ) (hk : μ.support.sup M.rank ≤ k) :
    ((listsUpTo (M.goals h) k).map fun gs =>
        (a ^ gs.length * Meas.expect μ (M.seqProb πr h gs)) ^ ζ).sum =
      M.beliefCount πr h a ζ μ := by
  have step : ∀ (k : ℕ) (μ : Meas ℝ St), Meas.NonNeg μ → μ.support.sup M.rank ≤ k →
      ((listsUpTo (M.goals h) (k + 1)).map fun gs =>
        (a ^ gs.length * Meas.expect μ (M.seqProb πr h gs)) ^ ζ).sum =
      ((listsUpTo (M.goals h) k).map fun gs =>
        (a ^ gs.length * Meas.expect μ (M.seqProb πr h gs)) ^ ζ).sum := by
    intro k
    induction k with
    | zero =>
      intro μ hμ hk
      -- nothing can follow a state of rank 0
      have h0 : ∀ g ∈ M.goals h, M.obsStep πr h g μ = 0 := fun g hg => by
        refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun c hc => ?_)
        obtain ⟨s, hs, hlt⟩ := obsStep_support hM hπ hg hc
        have := Finset.le_sup (f := M.rank) hs
        omega
      have h1 : M.seqProb πr h [] = fun _ => 1 := funext fun s => seqProb_nil M πr h s
      rw [beliefSum_succ hM hπ ha 0 hμ, List.sum_eq_zero fun x hx => ?_]
      · simp [listsUpTo, h1, ← Meas.mass_eq_expect]
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
        rw [h0 g hg]
        simp [Real.zero_rpow hζ]
    | succ k ih =>
      intro μ hμ hk
      rw [beliefSum_succ hM hπ ha (k + 1) hμ, beliefSum_succ hM hπ ha k hμ]
      refine congrArg (Meas.mass μ ^ ζ + ·)
        (congrArg List.sum (List.map_congr_left fun g hg => ?_))
      refine congrArg (a ^ ζ * ·) (ih _ (obsStep_nonNeg hM hπ hg hμ) ?_)
      refine Finset.sup_le fun c hc => ?_
      obtain ⟨s, hs, hlt⟩ := obsStep_support hM hπ hg hc
      have := Finset.le_sup (f := M.rank) hs
      omega
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [step k μ hμ hk, ih]

/-- **the recursion on the laws of the hidden state, not normalised**:
`V(μ) = |μ|^ζ + Σ_g a^ζ V(obsStep g μ)`.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `hM`: `M.WF`
* `πr`: the robot's policy (implicit)
* `hπ`: it is a policy on the robot's menus
* `h`: the human (implicit)
* `a`, `ζ`: the discount per step and the exponent (implicit)
* `ha`: `0 ≤ a`
* `hζ`: `ζ ≠ 0`
* `μ`: the law of the state (implicit)
* `hμ`: `μ` is non-negative

The result is that equation for `V = M.beliefCount πr h a ζ`. -/
theorem beliefCount_step {a ζ : ℝ} (ha : 0 ≤ a) (hζ : ζ ≠ 0) {μ : Meas ℝ St}
    (hμ : Meas.NonNeg μ) : M.beliefCount πr h a ζ μ = Meas.mass μ ^ ζ +
      ((M.goals h).map fun g => a ^ ζ * M.beliefCount πr h a ζ (M.obsStep πr h g μ)).sum := by
  rw [← beliefSum_eq hM hπ ha hζ hμ (Nat.le_succ _), beliefSum_succ hM hπ ha _ hμ]
  refine congrArg (Meas.mass μ ^ ζ + ·) (congrArg List.sum (List.map_congr_left fun g hg => ?_))
  refine congrArg (a ^ ζ * ·) (beliefSum_eq hM hπ ha hζ (obsStep_nonNeg hM hπ hg hμ) ?_)
  refine Finset.sup_le fun c hc => ?_
  obtain ⟨s, hs, hlt⟩ := obsStep_support hM hπ hg hc
  exact hlt.le.trans (Finset.le_sup (f := M.rank) hs)

/-- the count is homogeneous of degree `ζ` in the law of the hidden state.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `hM`: `M.WF`
* `πr`: the robot's policy (implicit)
* `hπ`: it is a policy on the robot's menus
* `h`: the human (implicit)
* `a`, `ζ`: the discount per step and the exponent (implicit)
* `ha`: `0 ≤ a`
* `c`: the factor (implicit)
* `hc`: `0 < c`
* `μ`: the law of the state (implicit)
* `hμ`: `μ` is non-negative

The result is `V(c μ) = c^ζ V(μ)`. -/
theorem beliefCount_smul {a ζ : ℝ} (ha : 0 ≤ a) {c : ℝ} (hc : 0 < c) {μ : Meas ℝ St}
    (hμ : Meas.NonNeg μ) : M.beliefCount πr h a ζ (c • μ) = c ^ ζ * M.beliefCount πr h a ζ μ := by
  unfold beliefCount
  rw [Finsupp.support_smul_eq hc.ne', ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun gs hgs => ?_)
  have h0 := expect_seqProb_nonneg hM hπ hμ (mem_listsUpTo.1 hgs).2
  rw [Meas.expect_smul, smul_eq_mul, ← Real.mul_rpow hc.le (mul_nonneg (pow_nonneg ha _) h0)]
  congr 1
  ring

/-- **REC on beliefs**: the count of the sequences of observations meets the recursion of N2 on the
laws of the hidden state, `V(μ) = 1 + Σ_g (a q(μ, g))^ζ V(μ | g)`, for every `ζ > 0`: `q(μ, g)`, the
mass of `obsStep g μ`, is the probability that `g` is observed next while the human aims at it, and
`μ | g` is the law of the next state given `g`.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `hM`: `M.WF`
* `πr`: the robot's policy (implicit)
* `hπ`: it is a policy on the robot's menus
* `h`: the human (implicit)
* `a`, `ζ`: the discount per step and the exponent (implicit)
* `ha`: `0 ≤ a`
* `hζ`: `ζ ≠ 0`
* `μ`: the law of the state (implicit)
* `hμ`: `μ` is a probability law

The result is that equation for `V = M.beliefCount πr h a ζ`. -/
theorem beliefCount_rec {a ζ : ℝ} (ha : 0 ≤ a) (hζ : ζ ≠ 0) {μ : Meas ℝ St}
    (hμ : Meas.IsProb μ) : M.beliefCount πr h a ζ μ = 1 + ((M.goals h).map fun g =>
      (a * Meas.mass (M.obsStep πr h g μ)) ^ ζ * M.beliefCount πr h a ζ
        ((Meas.mass (M.obsStep πr h g μ))⁻¹ • M.obsStep πr h g μ)).sum := by
  rw [beliefCount_step hM hπ ha hζ hμ.1, hμ.2, Real.one_rpow]
  refine congrArg (1 + ·) (congrArg List.sum (List.map_congr_left fun g hg => ?_))
  have hN := obsStep_nonNeg hM hπ hg hμ.1
  have hq : 0 ≤ Meas.mass (M.obsStep πr h g μ) := by
    rw [Meas.mass_eq_expect]
    exact Meas.expect_nonneg hN fun _ _ => zero_le_one
  rcases hq.eq_or_lt with h0 | h0
  · -- `g` is not observed: the measure is 0
    have hz : M.obsStep πr h g μ = 0 := by
      ext c
      refine le_antisymm ?_ ((Meas.nonNeg_iff _).1 hN c)
      by_cases hc : c ∈ (M.obsStep πr h g μ).support
      · refine le_of_le_of_eq ?_ h0.symm
        exact Finset.single_le_sum (f := fun c => M.obsStep πr h g μ c)
          (fun c _ => (Meas.nonNeg_iff _).1 hN c) hc
      · exact (Finsupp.notMem_support_iff.1 hc).le
    have h1 : M.beliefCount πr h a ζ 0 = 0 := by
      simp [beliefCount, listsUpTo, Real.zero_rpow hζ]
    rw [← h0, mul_zero, Real.zero_rpow hζ, zero_mul, hz, h1, mul_zero]
  · rw [beliefCount_smul hM hπ ha (inv_pos.2 h0) hN, ← mul_assoc,
      ← Real.mul_rpow (mul_nonneg ha hq) (inv_nonneg.2 hq), mul_assoc,
      mul_inv_cancel₀ h0.ne', mul_one]

end Step

/-- at a known state the count of a belief is the count of the observed sequences.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `O`: the information states (implicit)
* `M`: the model
* `b`, `bR`: the information maps
* `πr`: the robot's policy
* `h`: the human
* `a`: the discount per step
* `ζ`: the exponent (implicit)
* `hζ`: `ζ ≠ 0`
* `s`: the state

The result is `M.beliefCount πr h a ζ (δ_s) = seqCount a ζ` at `s`. -/
theorem beliefCount_pure {O : Type} (M : RoundModel n St Ar Ah Γ ℝ) (b : Fin n → St → O)
    (bR : St → O) (πr : St → FinDist ℝ Ar) (h : Fin n) (a : ℝ) {ζ : ℝ} (hζ : ζ ≠ 0) (s : St) :
    M.beliefCount πr h a ζ (Meas.pure s) =
      (seqCount a ζ).val (InfoModel.ofDur M (fun _ => 1) b bR) πr h s := by
  show _ = ((M.seqGoals πr h s).map fun kp => (a ^ kp.1 * kp.2) ^ ζ).sum
  rw [seqGoals, sum_filter_depthProbs hζ, Multiset.map_coe, Multiset.sum_coe, List.map_map]
  have hs : (Meas.pure s : Meas ℝ St).support = {s} := Finsupp.support_single s one_ne_zero
  unfold beliefCount
  rw [hs, Finset.sup_singleton]
  refine congrArg List.sum (List.map_congr_left fun gs _ => ?_)
  rw [Meas.expect_pure]
  rfl

end RoundModel

end SafeAgents

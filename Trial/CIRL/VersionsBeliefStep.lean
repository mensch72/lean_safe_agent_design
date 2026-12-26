import Trial.CIRL.VersionsBelief

/-!
# One step of the values that are read from the plain belief

An AI player may read values from its plain belief about the labels, too.  This file has the exact
step of such a value, for any utilities.

* `expect_labels`: at a move, the mean over the labels of what the move brings is the mean over the
  *predicted* moves of what they bring under the belief after the move.
* `IsPlain`: a memory follows the plain rule; `plain_after`: its belief after a move.
* `labelMean`: the value that is right, the mean over the labels of their values;
  `labelMean_step`: its step.
* `beliefValue_step_plain`: the step of the value that is read from the plain belief.

The two steps differ in one place only: after a move the right one has the mean of the *product* of
what the move leaves for later (`onWeight`) and the later value, the other one the product of the
two means.
-/

namespace SafeAgents

/-! ### Means that read a weighted list through its total weights -/

variable {S : GameSig} {X K D Γ Mem : Type} [Field K]

/-- Two integrands that agree at each point with a total weight other than 0 have the same mean.

* `K`: the scalars
* `[Field K]`: their arithmetic
* `α`: the points
* `[DecidableEq α]`: points are compared
* `d`: the weighted list
* `f`, `g`: the integrands
* `h`: the hypothesis that they agree at each point with a total weight other than 0

The result is an equation of scalars. -/
theorem FinDist.expect_congr_weight {α : Type} [DecidableEq α] (d : FinDist K α) {f g : α → K}
    (h : ∀ a, d.weight a ≠ 0 → f a = g a) : d.expect f = d.expect g := by
  rw [← FinDist.expect_toFinsupp, ← FinDist.expect_toFinsupp]
  refine Meas.expect_congr fun a ha => h a ?_
  rw [← FinDist.toFinsupp_apply]
  exact Finsupp.mem_support_iff.1 ha

/-- The mean of an integrand that is 0 but for one point.

* `K`: the scalars
* `[Field K]`: their arithmetic
* `α`: the points
* `[DecidableEq α]`: points are compared
* `d`: the weighted list
* `a₀`: the point
* `f`: the integrand
* `h`: the hypothesis that it is 0 at each other point with a total weight other than 0

The result is the total weight of the point times the integrand there. -/
theorem FinDist.expect_single {α : Type} [DecidableEq α] (d : FinDist K α) (a₀ : α) {f : α → K}
    (h : ∀ a, a ≠ a₀ → d.weight a ≠ 0 → f a = 0) : d.expect f = d.weight a₀ * f a₀ := by
  have h1 : d.expect f = d.expect fun a => (if a = a₀ then (1 : K) else 0) * f a₀ := by
    refine FinDist.expect_congr_weight d fun a ha => ?_
    split_ifs with h2
    · rw [h2, one_mul]
    · rw [h a h2 ha, zero_mul]
  rw [h1, FinDist.expect_mul_const, FinDist.weight_eq_expect]

namespace CIRL

open EventGameForm

variable (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ) (own : S.M → Bool)
  (F : Mind.Filter (Move S X) Mem K Γ) (σ : Γ → StatePolicy S X K)
  (rule : Mem → S.E → S.B → FinDist K S.A)

/-! ### The predicted moves -/

/-- **The mean over the labels as a mean over the predicted moves**: a label is drawn from the
belief and the next move is made as for this label; or the next move is drawn from the prediction
and then the label from the belief after this move.

* `S`, `X`, `K`, `D`, `Γ`, `Mem`: the signature, the states, the scalars, the laws of waiting times,
  the labels and the memories
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the arithmetic and the order of the
  scalars
* `G`: the event game form
* `own`: the AI player's own movers
* `F`: the filter, read for the belief of a memory
* `σ`: the behaviour given each label
* `rule`: the AI player's rule
* `hσn`: the hypothesis that no behaviour has a negative weight
* `x`: the state before the move
* `μ`: the memory
* `hμ`: the hypothesis that its belief is a measure without negative weights
* `e`, `y`: the kind of the event and the state in which it happens
* `f`: what the move brings, for each label, action and landing state

The result is the equation of the two means; the second reads the belief after the move as a ratio
of two means under the belief before it. -/
theorem expect_labels [LinearOrder K] [IsStrictOrderedRing K]
    (hσn : ∀ θ e y, (σ θ e y).NonNeg) (x : X) {μ : Mem} (hμ : Meas.NonNeg (F.bel μ).toFinsupp)
    (e : S.E) (y : X) (f : Γ → S.A → X → K) :
    ((Mind.normalise (F.bel μ)).expect fun θ =>
        (memPolicy G own σ rule θ e (y, (μ, x))).expect fun a =>
          (G.land e y a).expect fun x' => f θ a x')
      = (beliefPolicy G own F σ rule e (y, (μ, x))).expect fun a =>
          (G.land e y a).expect fun x' =>
            ((Mind.normalise (F.bel μ)).expect fun θ => lik own σ ⟨x, e, y, a, x'⟩ θ * f θ a x')
              / (Mind.normalise (F.bel μ)).expect (lik own σ ⟨x, e, y, a, x'⟩) := by
  classical
  have hB := nonNeg_normalise hμ
  set B := Mind.normalise (F.bel μ) with hBdef
  by_cases ho : own (S.owner e) = true
  · simp only [beliefPolicy, memPolicy, ite_eq_left ho]
    rw [expect_comm]
    refine FinDist.expect_congr _ _ _ fun p _ _ => ?_
    rw [expect_comm]
    refine FinDist.expect_congr _ _ _ fun q _ _ => ?_
    have h1 : lik own σ ⟨x, e, y, p.1, q.1⟩ = fun _ => (1 : K) := funext fun θ => ite_eq_left ho
    simp only [h1, one_mul]
    rw [← FinDist.mass_eq_expect, hBdef, Mind.normalise_mass]
    by_cases hM : (F.bel μ).mass = 0
    · rw [expect_normalise, hM, inv_zero, zero_mul, zero_div]
    · rw [mul_inv_cancel₀ hM, div_one]
  · simp only [beliefPolicy, memPolicy, ite_eq_right ho]
    have hT : ∀ θ ∈ B.toFinsupp.support, (σ θ e y).toFinsupp.support
        ⊆ B.toFinsupp.support.biUnion fun θ => (σ θ e y).toFinsupp.support :=
      fun θ hθ => Finset.subset_biUnion_of_mem (fun θ => (σ θ e y).toFinsupp.support) hθ
    rw [FinDist.expect_bind, expect_expect_eq_sum _ _ _ _ hT, expect_expect_eq_sum _ _ _ _ hT]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hl : ∀ x', lik own σ ⟨x, e, y, a, x'⟩ = fun θ => (σ θ e y).weight a :=
      fun x' => funext fun θ => ite_eq_right ho
    simp only [hl, smul_eq_mul, ← FinDist.expect_const_mul]
    rw [expect_comm B (G.land e y a), expect_comm B (G.land e y a)]
    refine FinDist.expect_congr _ _ _ fun q _ _ => ?_
    rw [FinDist.expect_mul_const]
    have hl0 : ∀ θ, 0 ≤ (σ θ e y).weight a := fun θ => weight_nonneg (hσn θ e y) a
    by_cases h0 : (B.expect fun θ => (σ θ e y).weight a) = 0
    · rw [h0, zero_mul]
      exact expect_mul_eq_zero hB hl0 h0 _
    · rw [mul_div_cancel₀ _ h0]

/-! ### Memories that follow the plain rule -/

/-- **A memory follows the plain rule**: the belief of the updated memory is the belief of the
memory, updated by Bayes' rule.

* `S`, `X`, `K`, `Γ`, `Mem`: the signature, the states, the scalars, the labels and the memories
* `[Field K]`: the arithmetic of the scalars
* `own`: the AI player's own movers
* `F`: the filter: the belief of a memory, and its update
* `σ`: the behaviour given each label

The result is a proposition: the two beliefs are the same measure, for each memory and move. -/
def IsPlain : Prop :=
  ∀ μ m, (F.bel (F.upd μ m)).toFinsupp = (cirlStep own σ (F.bel μ) m).toFinsupp

/-- The memory that is the plain belief itself follows the plain rule.

* `S`, `X`, `K`, `Γ`: the signature, the states, the scalars and the labels
* `[Field K]`: the arithmetic of the scalars
* `own`: the AI player's own movers
* `σ`: the behaviour given each label

The result is `IsPlain own (postFilter own σ) σ`. -/
theorem postFilter_isPlain : IsPlain own (postFilter own σ) σ := fun _ _ => rfl

variable {own F σ}

/-- **The plain belief after a move** is a ratio of two means under the belief before it.

* `S`, `X`, `K`, `Γ`, `Mem`: the signature, the states, the scalars, the labels and the memories
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the arithmetic and the order of the
  scalars
* `own`: the AI player's own movers
* `F`: the filter
* `σ`: the behaviour given each label
* `hF`: the hypothesis that the filter follows the plain rule
* `μ`: the memory before the move
* `hμ`: the hypothesis that its belief is a measure without negative weights
* `m`: the move
* `f`: a function of the label

The result is the equation for the mean of `f` under the belief after the move. -/
theorem plain_after [LinearOrder K] [IsStrictOrderedRing K] (hF : IsPlain own F σ) {μ : Mem}
    (hμ : Meas.NonNeg (F.bel μ).toFinsupp) (m : Move S X) (f : Γ → K) :
    (Mind.normalise (F.bel (F.upd μ m))).expect f
      = ((Mind.normalise (F.bel μ)).expect fun θ => lik own σ m θ * f θ)
        / (Mind.normalise (F.bel μ)).expect (lik own σ m) := by
  set b := F.bel μ with hb
  set l := lik own σ m with hl
  have h1 : ∀ g : Γ → K, (F.bel (F.upd μ m)).expect g
      = (b.reweight l).mass⁻¹ * b.expect fun θ => l θ * g θ := fun g => by
    rw [expect_eq_of_toFinsupp (hF μ m) g, cirlStep, expect_normalise, FinDist.expect_reweight]
    simp only [smul_eq_mul]
    rfl
  have ht : (b.reweight l).mass = b.expect l := by
    rw [FinDist.mass_eq_expect, FinDist.expect_reweight]
    simp only [smul_eq_mul, mul_one]
  have hm : (F.bel (F.upd μ m)).mass = (b.reweight l).mass⁻¹ * b.expect l := by
    rw [FinDist.mass_eq_expect, h1]
    simp only [mul_one]
  rw [expect_normalise, hm, h1, expect_normalise, expect_normalise, ht]
  by_cases h0 : b.expect l = 0
  · rw [h0]
    simp
  · have hM : b.mass ≠ 0 := by
      intro hM
      apply h0
      have h3 : b.toFinsupp = 0 := by
        have h4 : Meas.mass b.toFinsupp = 0 := by rw [FinDist.mass_toFinsupp, hM]
        have h5 : ∑ θ ∈ b.toFinsupp.support, b.toFinsupp θ = 0 := h4
        ext θ
        by_cases hθ : θ ∈ b.toFinsupp.support
        · exact (Finset.sum_eq_zero_iff_of_nonneg fun θ _ => (Meas.nonNeg_iff _).1 hμ θ).1 h5 θ hθ
        · exact Finsupp.notMem_support_iff.1 hθ
      rw [← FinDist.expect_toFinsupp, h3]
      simp [Meas.expect]
    field_simp

/-! ### The two values -/

variable (own F σ)

/-- **The right value**: the mean, over the belief of the memory, of the values of the labels.

* `S`, `X`, `K`, `D`, `Γ`, `Mem`: the signature, the states, the scalars, the laws of waiting times,
  the labels and the memories
* `[Field K]`: the arithmetic of the scalars
* `G`: the event game form
* `𝒰`: the utilities of the labels
* `own`: the AI player's own movers
* `F`: the filter
* `σ`: the behaviour given each label
* `rule`: the AI player's rule
* `z`: the state, with the memory

The result is a scalar. -/
noncomputable def labelMean (z : X × (Mem × X)) : K :=
  (Mind.normalise (F.bel z.2.1)).expect fun θ => memValue G 𝒰 own F σ rule θ z

variable {own F σ rule}

/-- **One step of the right value**, under a memory that follows the plain rule.

* `S`, `X`, `K`, `D`, `Γ`, `Mem`: the signature, the states, the scalars, the laws of waiting times,
  the labels and the memories
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the arithmetic and the order of the
  scalars
* `G`: the event game form
* `𝒰`: the utilities of the labels
* `own`: the AI player's own movers
* `F`: the filter
* `σ`: the behaviour given each label
* `rule`: the AI player's rule
* `hG`: the hypothesis that every move lowers the rank
* `hσ`: the hypothesis that each behaviour chooses from the menus
* `hσn`: the hypothesis that no behaviour has a negative weight
* `hr`: the hypothesis that the rule chooses from the menus
* `hF`: the hypothesis that the filter follows the plain rule
* `x`: the state
* `μ`: the memory
* `s`: the source of the last move, which is not read
* `hμ`: the hypothesis that the belief of the memory is a measure without negative weights

The result is the equation: the value of an end, or the mean over the predicted moves; a move
brings the mean, under the belief after it, of its reward and of the later value. -/
theorem labelMean_step [LinearOrder K] [IsStrictOrderedRing K] (hG : G.RankLaw)
    (hσ : ∀ θ, (σ θ).OnMenu G) (hσn : ∀ θ e y, (σ θ e y).NonNeg) (hr : RuleOnMenu rule)
    (hF : IsPlain own F σ) (x : X) {μ : Mem} (s : X) (hμ : Meas.NonNeg (F.bel μ).toFinsupp) :
    labelMean G 𝒰 own F σ rule (x, (μ, s))
      = (if G.isTerminal x then tiltFinal 𝒰 (Mind.normalise (F.bel μ)) x else 0)
        + (G.pre x).expect fun p =>
          (beliefPolicy G own F σ rule p.1 (p.2, (μ, x))).expect fun a =>
            (G.land p.1 p.2 a).expect fun x' =>
              (Mind.normalise (F.bel (F.upd μ ⟨x, p.1, p.2, a, x'⟩))).expect fun θ =>
                (𝒰.meaning θ).disc (G.hold ⟨x, p.1, p.2, a, x'⟩)
                    * (𝒰.meaning θ).reward ⟨x, p.1, p.2, a, x'⟩
                  + onWeight G 𝒰 ⟨x, p.1, p.2, a, x'⟩ θ
                    * memValue G 𝒰 own F σ rule θ (x', (F.upd μ ⟨x, p.1, p.2, a, x'⟩, x)) := by
  have h1 := funext fun θ => memValue_step G hG 𝒰 own F hσ hr θ x μ s
  rw [labelMean]
  simp only
  rw [h1, FinDist.expect_add_fun]
  congr 1
  · by_cases ht : G.isTerminal x = true
    · simp only [ite_eq_left ht]
      rfl
    · simp only [ite_eq_right ht]
      exact expect_zero_fun _
  · rw [expect_comm]
    refine FinDist.expect_congr _ _ _ fun p _ _ => ?_
    rw [expect_labels G own F σ rule hσn x hμ p.1.1 p.1.2]
    simp only [plain_after hF hμ]
    rfl

/-- **One step of the value that is read from the plain belief.**

* `S`, `X`, `K`, `D`, `Γ`, `Mem`: the signature, the states, the scalars, the laws of waiting times,
  the labels and the memories
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the arithmetic and the order of the
  scalars
* `G`: the event game form
* `𝒰`: the utilities of the labels
* `own`: the AI player's own movers
* `F`: the filter
* `σ`: the behaviour given each label
* `rule`: the AI player's rule
* `hG`: the hypothesis that every move lowers the rank
* `hσ`: the hypothesis that each behaviour chooses from the menus
* `hr`: the hypothesis that the rule chooses from the menus
* `hF`: the hypothesis that the filter follows the plain rule
* `x`: the state
* `μ`: the memory
* `s`: the source of the last move, which is not read
* `hμ`: the hypothesis that the belief of the memory is a measure without negative weights

The result is the equation: the value of an end, or the mean over the predicted moves; a move
brings the mean reward under the belief after it, and the later value times the mean of what the
move leaves for later. -/
theorem beliefValue_step_plain [LinearOrder K] [IsStrictOrderedRing K] (hG : G.RankLaw)
    (hσ : ∀ θ, (σ θ).OnMenu G) (hr : RuleOnMenu rule) (hF : IsPlain own F σ) (x : X) {μ : Mem}
    (s : X) (hμ : Meas.NonNeg (F.bel μ).toFinsupp) :
    beliefValue G 𝒰 own F σ rule (x, (μ, s))
      = (if G.isTerminal x then tiltFinal 𝒰 (Mind.normalise (F.bel μ)) x else 0)
        + (G.pre x).expect fun p =>
          (beliefPolicy G own F σ rule p.1 (p.2, (μ, x))).expect fun a =>
            (G.land p.1 p.2 a).expect fun x' =>
              ((Mind.normalise (F.bel (F.upd μ ⟨x, p.1, p.2, a, x'⟩))).expect fun θ =>
                  (𝒰.meaning θ).disc (G.hold ⟨x, p.1, p.2, a, x'⟩)
                    * (𝒰.meaning θ).reward ⟨x, p.1, p.2, a, x'⟩)
                + (Mind.normalise (F.bel (F.upd μ ⟨x, p.1, p.2, a, x'⟩))).expect
                    (onWeight G 𝒰 ⟨x, p.1, p.2, a, x'⟩)
                  * beliefValue G 𝒰 own F σ rule (x', (F.upd μ ⟨x, p.1, p.2, a, x'⟩, x)) := by
  rw [beliefValue_step G hG 𝒰 own F hσ hr x μ s]
  simp only [plain_after hF hμ, tiltReward, tiltFactor, ← tilt_eq G 𝒰 own σ, ← mul_assoc]

end CIRL
end SafeAgents

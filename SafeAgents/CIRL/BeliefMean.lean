import SafeAgents.CIRL.BeliefAlg

/-!
# The value of the belief form is the mean of the values of the labels (plan task 5.3)

The reduction of `notes/assistance-games.md`, Section 4.2, proved: `beliefValue_eq_mean`.  If the
filter follows the tilted rule, the value of the belief form at a state is the mean of the values
of the labels over the normalised meaning of its memory, for non-negative data.

* **One step of the two recursions.**  `beliefValue_step`, `memValue_step`.
* **One pending move.**  `pending_own` (an own move: the rule does not depend on the label) and
  `pending_other` (a move of another mover: the predictive law, regrouped by actions); both use
  the cancellation of `SafeAgents/CIRL/BeliefAlg.lean` at every landing.
* **The reduction.**  `beliefValue_eq_mean_of_meas` (the hypothesis on the memory is about the
  denotation of its meaning, the form that the induction on the rank keeps, and the weights of
  the two kernels are free) and `beliefValue_eq_mean`.
-/

namespace SafeAgents
namespace CIRL

open EventGameForm

variable {S : GameSig} {X K D Γ Mem : Type}

/-! ### One step of the two recursions -/

/-- **one step of the value of the belief form**: the final value at a terminal state, plus the
mean over the draws, the actions of the policy and the landings of the tilted reward plus the
tilted factor times the value at the landing, where the memory is updated by the move

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `Mem`: the memories
* `[Field K]`: the field of the scalars
* `G`: the event game form of the world
* `hG`: the rank law of `G`
* `𝒰`: the utility family
* `own`: the AI player's own movers
* `F`: the filter
* `σ`: the behaviour given each label
* `hσ`: each `σ θ` charges only menu actions of `G`
* `rule`: the AI player's rule
* `hr`: the rule charges only menu actions
* `x`: the world state
* `μ`: the memory
* `s`: the source of the last move (not read)

The result is the defining equation of `beliefValue` at `(x, (μ, s))`, read on the world. -/
theorem beliefValue_step [Field K] (G : EventGameForm S X K D) (hG : G.RankLaw)
    (𝒰 : UtilFamily S X K D Γ) (own : S.M → Bool) (F : Mind.Filter (Move S X) Mem K Γ)
    {σ : Γ → StatePolicy S X K} (hσ : ∀ θ, (σ θ).OnMenu G)
    {rule : Mem → S.E → S.B → FinDist K S.A} (hr : RuleOnMenu rule) (x : X) (μ : Mem) (s : X) :
    beliefValue G 𝒰 own F σ rule (x, (μ, s))
      = (if G.isTerminal x then tiltFinal 𝒰 (Mind.normalise (F.bel μ)) x else 0)
        + (G.pre x).expect fun p =>
          (beliefPolicy G own F σ rule p.1 (p.2, (μ, x))).expect fun a =>
            (G.land p.1 p.2 a).expect fun x' =>
              tiltReward G 𝒰 own σ (Mind.normalise (F.bel μ)) ⟨x, p.1, p.2, a, x'⟩
                + tiltFactor G 𝒰 own σ (Mind.normalise (F.bel μ)) ⟨x, p.1, p.2, a, x'⟩
                  * beliefValue G 𝒰 own F σ rule (x', (F.upd μ ⟨x, p.1, p.2, a, x'⟩, x)) := by
  set T := Staged.linear (beliefForm G F) (beliefPolicy G own F σ rule)
    (fun m => (1 : K) • tiltReward G 𝒰 own σ (Mind.normalise (F.bel m.src.2.1)) m.forget)
    (fun m => (1 : K) * tiltFactor G 𝒰 own σ (Mind.normalise (F.bel m.src.2.1)) m.forget)
    (fun z => tiltFinal 𝒰 (Mind.normalise (F.bel z.2.1)) z.1) with hT
  have hv : beliefValue G 𝒰 own F σ rule = T.value 0 := (Staged.linear_value _ _ _ _ _ _).symm
  have hloc : T.Local := Staged.linear_local _ _ (beliefPolicy_onMenu G own F hσ hr) _ _ _
  have hrk : (beliefForm G F).RankLaw := G.augment_rankLaw _ _ hG
  rw [hv, Staged.value_eq hrk hloc 0 (x, (μ, s))]
  generalize T.value 0 = V
  simp only [hT, Staged.step, Staged.linear, beliefForm, augment_isTerminal]
  simp only [EventGameForm.augment, FinDist.expect_map, one_mul, smul_eq_mul, Move.forget]

/-- **one step of the value of a label on the belief form**: the final value of the label at a
terminal state, plus the mean over the draws, the actions of the label's policy and the landings
of `δ r + δ κ v`, with the discount `δ`, the reward `r` and the factor `κ` of the label at the
move and its value `v` at the landing, where the memory is updated by the move

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `Mem`: the memories
* `[Field K]`: the field of the scalars
* `G`: the event game form of the world
* `hG`: the rank law of `G`
* `𝒰`: the utility family
* `own`: the AI player's own movers
* `F`: the filter
* `σ`: the behaviour given each label
* `hσ`: each `σ θ` charges only menu actions of `G`
* `rule`: the AI player's rule
* `hr`: the rule charges only menu actions
* `θ`: the label
* `x`: the world state
* `μ`: the memory
* `s`: the source of the last move (not read)

The result is the defining equation of `memValue` at `(x, (μ, s))`, read on the world. -/
theorem memValue_step [Field K] (G : EventGameForm S X K D) (hG : G.RankLaw)
    (𝒰 : UtilFamily S X K D Γ) (own : S.M → Bool) (F : Mind.Filter (Move S X) Mem K Γ)
    {σ : Γ → StatePolicy S X K} (hσ : ∀ θ, (σ θ).OnMenu G)
    {rule : Mem → S.E → S.B → FinDist K S.A} (hr : RuleOnMenu rule) (θ : Γ) (x : X) (μ : Mem)
    (s : X) :
    memValue G 𝒰 own F σ rule θ (x, (μ, s))
      = (if G.isTerminal x then (𝒰.meaning θ).final x else 0)
        + (G.pre x).expect fun p =>
          (memPolicy G own σ rule θ p.1 (p.2, (μ, x))).expect fun a =>
            (G.land p.1 p.2 a).expect fun x' =>
              (𝒰.meaning θ).disc (G.hold ⟨x, p.1, p.2, a, x'⟩)
                  * (𝒰.meaning θ).reward ⟨x, p.1, p.2, a, x'⟩
                + (𝒰.meaning θ).disc (G.hold ⟨x, p.1, p.2, a, x'⟩)
                  * (𝒰.meaning θ).factor ⟨x, p.1, p.2, a, x'⟩
                  * memValue G 𝒰 own F σ rule θ (x', (F.upd μ ⟨x, p.1, p.2, a, x'⟩, x)) := by
  set T := Staged.linear (beliefForm G F) (memPolicy G own σ rule θ)
    (fun m => (beliefForm G F).weight ((𝒰.meaning θ).pull).disc m • ((𝒰.meaning θ).pull).reward m)
    (fun m => (beliefForm G F).weight ((𝒰.meaning θ).pull).disc m * ((𝒰.meaning θ).pull).factor m)
    ((𝒰.meaning θ).pull).final with hT
  have hv : memValue G 𝒰 own F σ rule θ = T.value 0 := (Staged.linear_value _ _ _ _ _ _).symm
  have hloc : T.Local := Staged.linear_local _ _ (memPolicy_onMenu G own F hσ hr θ) _ _ _
  have hrk : (beliefForm G F).RankLaw := G.augment_rankLaw _ _ hG
  rw [hv, Staged.value_eq hrk hloc 0 (x, (μ, s))]
  generalize T.value 0 = V
  simp only [hT, Staged.step, Staged.linear, beliefForm, augment_isTerminal]
  simp only [EventGameForm.augment, FinDist.expect_map, smul_eq_mul, Move.forget,
    EventGameForm.weight, UtilMeaning.pull]

/-! ### Non-negative likelihoods and tilts -/

/-- the likelihood of a move is non-negative for a behaviour without negative weights

* `S`, `X`, `K`: the signature, the states and the scalars
* `Γ`: the labels
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `own`: the AI player's own movers
* `σ`: the behaviour given each label
* `hσn`: each `σ θ` has no negative weight
* `m`: the move
* `θ`: the label

The result is `0 ≤ lik own σ m θ`. -/
theorem lik_nonneg [Field K] [LinearOrder K] [IsStrictOrderedRing K] (own : S.M → Bool)
    {σ : Γ → StatePolicy S X K} (hσn : ∀ θ e y, (σ θ e y).NonNeg) (m : Move S X) (θ : Γ) :
    0 ≤ lik own σ m θ := by
  unfold lik
  split_ifs
  · exact zero_le_one
  · exact weight_nonneg (hσn θ _ _) _

/-- the tilt of a move is non-negative for non-negative data

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `G`: the event game form
* `𝒰`: the utility family
* `own`: the AI player's own movers
* `σ`: the behaviour given each label
* `hσn`: each `σ θ` has no negative weight
* `hdisc`: every discount of a wait is `≥ 0`, under every label
* `hfac`: every stopping factor is `≥ 0`, under every label
* `m`: the move
* `θ`: the label

The result is `0 ≤ tilt G 𝒰 own σ m θ`. -/
theorem tilt_nonneg [Field K] [LinearOrder K] [IsStrictOrderedRing K] (G : EventGameForm S X K D)
    (𝒰 : UtilFamily S X K D Γ) (own : S.M → Bool) {σ : Γ → StatePolicy S X K}
    (hσn : ∀ θ e y, (σ θ e y).NonNeg) (hdisc : ∀ θ m, 0 ≤ (𝒰.meaning θ).disc (G.hold m))
    (hfac : ∀ θ m, 0 ≤ (𝒰.meaning θ).factor m) (m : Move S X) (θ : Γ) :
    0 ≤ tilt G 𝒰 own σ m θ :=
  mul_nonneg (mul_nonneg (lik_nonneg own hσn m θ) (hdisc θ m)) (hfac θ m)

/-! ### One pending move -/

/-- **an own pending move**: under a law `d` of the action that does not depend on the label, the
mean of the tilted reward plus the tilted factor times the next value is the mean over the
normalised belief of the values of the labels, if the next value is the mean of the next values
of the labels over the next normalised belief

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `G`: the event game form
* `𝒰`: the utility family
* `own`: the AI player's own movers
* `σ`: the behaviour given each label
* `hg`: the tilts are non-negative
* `B`: the belief at the source
* `hB`: the denotation of `B` is non-negative
* `x`, `e`, `y`: the source, the event type and the pre-event state of the pending move
* `ho`: the owner of `e` is an own mover
* `B'`: the belief after the move, for each action and landing state
* `hB'`: `B'` denotes the tilted update of `B`
* `V`: the value after the move, for each action and landing state
* `W`: the value of each label after the move, for each action and landing state
* `hV`: at the menu actions and their charged landings, `V` is the mean of `W` over the
  normalised `B'`
* `d`: the law of the action
* `hd`: `d` charges only menu actions

The result is the equation of the two means. -/
theorem pending_own [Field K] [LinearOrder K] [IsStrictOrderedRing K] (G : EventGameForm S X K D)
    (𝒰 : UtilFamily S X K D Γ) (own : S.M → Bool) {σ : Γ → StatePolicy S X K}
    (hg : ∀ m θ, 0 ≤ tilt G 𝒰 own σ m θ) {B : FinDist K Γ} (hB : Meas.NonNeg B.toFinsupp)
    {x : X} {e : S.E} {y : X} (ho : own (S.owner e) = true) (B' : S.A → X → FinDist K Γ)
    (hB' : ∀ a x', (B' a x').toFinsupp = (tiltStep G 𝒰 own σ B ⟨x, e, y, a, x'⟩).toFinsupp)
    (V : S.A → X → K) (W : Γ → S.A → X → K)
    (hV : ∀ a ∈ G.menuAt e y, ∀ x', (G.land e y a).Charges x' →
      V a x' = (Mind.normalise (B' a x')).expect fun θ => W θ a x')
    (d : FinDist K S.A) (hd : ∀ a, d.Charges a → a ∈ G.menuAt e y) :
    (d.expect fun a => (G.land e y a).expect fun x' =>
        tiltReward G 𝒰 own σ (Mind.normalise B) ⟨x, e, y, a, x'⟩
          + tiltFactor G 𝒰 own σ (Mind.normalise B) ⟨x, e, y, a, x'⟩ * V a x')
      = (Mind.normalise B).expect fun θ => d.expect fun a => (G.land e y a).expect fun x' =>
          (𝒰.meaning θ).disc (G.hold ⟨x, e, y, a, x'⟩) * (𝒰.meaning θ).reward ⟨x, e, y, a, x'⟩
            + (𝒰.meaning θ).disc (G.hold ⟨x, e, y, a, x'⟩)
              * (𝒰.meaning θ).factor ⟨x, e, y, a, x'⟩ * W θ a x' := by
  rw [expect_comm]
  refine FinDist.expect_congr _ _ _ fun p hp hw => ?_
  rw [expect_comm]
  refine FinDist.expect_congr _ _ _ fun q hq hwq => ?_
  rw [hV p.1 (hd p.1 ⟨p.2, hp, hw⟩) q.1 ⟨q.2, hq, hwq⟩]
  exact tilt_cancel_own hB (lik own σ ⟨x, e, y, p.1, q.1⟩)
    (fun θ => (𝒰.meaning θ).disc (G.hold ⟨x, e, y, p.1, q.1⟩))
    (fun θ => (𝒰.meaning θ).reward ⟨x, e, y, p.1, q.1⟩)
    (fun θ => (𝒰.meaning θ).factor ⟨x, e, y, p.1, q.1⟩)
    (fun θ => W θ p.1 q.1) (fun θ => ite_eq_left ho) (hg _) (hB' p.1 q.1)

/-- **a pending move of another mover**: under the predictive law of the action, the mean of the
tilted reward plus the tilted factor times the next value is the mean over the normalised belief
of the values of the labels, each under its own behaviour, if the next value is the mean of the
next values of the labels over the next normalised belief.  The predictive law is regrouped by
actions; at each action its weight cancels against the two ratios.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `G`: the event game form
* `𝒰`: the utility family
* `own`: the AI player's own movers
* `σ`: the behaviour given each label
* `hσ`: each `σ θ` charges only menu actions of `G`
* `hσn`: each `σ θ` has no negative weight
* `hg`: the tilts are non-negative
* `B`: the belief at the source
* `hB`: the denotation of `B` is non-negative
* `x`, `e`, `y`: the source, the event type and the pre-event state of the pending move
* `ho`: the owner of `e` is not an own mover
* `B'`: the belief after the move, for each action and landing state
* `hB'`: `B'` denotes the tilted update of `B`
* `V`: the value after the move, for each action and landing state
* `W`: the value of each label after the move, for each action and landing state
* `hV`: at the menu actions and their charged landings, `V` is the mean of `W` over the
  normalised `B'`

The result is the equation of the two means. -/
theorem pending_other [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ) (own : S.M → Bool)
    {σ : Γ → StatePolicy S X K} (hσ : ∀ θ, (σ θ).OnMenu G) (hσn : ∀ θ e y, (σ θ e y).NonNeg)
    (hg : ∀ m θ, 0 ≤ tilt G 𝒰 own σ m θ) {B : FinDist K Γ} (hB : Meas.NonNeg B.toFinsupp)
    {x : X} {e : S.E} {y : X} (ho : ¬ own (S.owner e) = true) (B' : S.A → X → FinDist K Γ)
    (hB' : ∀ a x', (B' a x').toFinsupp = (tiltStep G 𝒰 own σ B ⟨x, e, y, a, x'⟩).toFinsupp)
    (V : S.A → X → K) (W : Γ → S.A → X → K)
    (hV : ∀ a ∈ G.menuAt e y, ∀ x', (G.land e y a).Charges x' →
      V a x' = (Mind.normalise (B' a x')).expect fun θ => W θ a x') :
    (((Mind.normalise B).bind fun θ => σ θ e y).expect fun a => (G.land e y a).expect fun x' =>
        tiltReward G 𝒰 own σ (Mind.normalise B) ⟨x, e, y, a, x'⟩
          + tiltFactor G 𝒰 own σ (Mind.normalise B) ⟨x, e, y, a, x'⟩ * V a x')
      = (Mind.normalise B).expect fun θ => (σ θ e y).expect fun a =>
          (G.land e y a).expect fun x' =>
            (𝒰.meaning θ).disc (G.hold ⟨x, e, y, a, x'⟩) * (𝒰.meaning θ).reward ⟨x, e, y, a, x'⟩
              + (𝒰.meaning θ).disc (G.hold ⟨x, e, y, a, x'⟩)
                * (𝒰.meaning θ).factor ⟨x, e, y, a, x'⟩ * W θ a x' := by
  classical
  have hT : ∀ θ ∈ (Mind.normalise B).toFinsupp.support, (σ θ e y).toFinsupp.support
      ⊆ (Mind.normalise B).toFinsupp.support.biUnion fun θ => (σ θ e y).toFinsupp.support :=
    fun θ hθ => Finset.subset_biUnion_of_mem (fun θ => (σ θ e y).toFinsupp.support) hθ
  rw [FinDist.expect_bind, expect_expect_eq_sum _ _ _ _ hT, expect_expect_eq_sum _ _ _ _ hT]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨θ₀, -, hθ₀⟩ := Finset.mem_biUnion.1 ha
  have hmenu : a ∈ G.menuAt e y := by
    refine hσ θ₀ e y a (by_contra fun hc => ?_)
    rw [Finsupp.mem_support_iff, FinDist.toFinsupp_apply] at hθ₀
    exact hθ₀ (FinDist.weight_eq_zero_of_not_charges _ _ hc)
  have hl : ∀ x' θ, lik own σ ⟨x, e, y, a, x'⟩ θ = (σ θ e y).weight a := fun x' θ => ite_eq_right ho
  simp only [smul_eq_mul]
  rw [FinDist.expect_mul_const, ← FinDist.expect_const_mul]
  simp only [← FinDist.expect_const_mul]
  rw [expect_comm]
  refine FinDist.expect_congr _ _ _ fun q hq hwq => ?_
  rw [hV a hmenu q.1 ⟨q.2, hq, hwq⟩]
  have h := tilt_cancel hB (lik own σ ⟨x, e, y, a, q.1⟩)
    (fun θ => (𝒰.meaning θ).disc (G.hold ⟨x, e, y, a, q.1⟩))
    (fun θ => (𝒰.meaning θ).reward ⟨x, e, y, a, q.1⟩)
    (fun θ => (𝒰.meaning θ).factor ⟨x, e, y, a, q.1⟩)
    (fun θ => W θ a q.1) (lik_nonneg own hσn _) (hg _) (hB' a q.1)
  have e1 : (fun θ => (σ θ e y).weight a) = lik own σ ⟨x, e, y, a, q.1⟩ :=
    (funext (hl q.1)).symm
  rw [e1]
  simp only [← hl q.1]
  exact h

/-! ### The reduction -/

/-- **the reduction, for a memory whose meaning denotes a non-negative measure**: if the filter
follows the tilted rule, the value of the belief form at a state is the mean of the values of the
labels over the normalised meaning of its memory.  Nothing is asked of the signs of the draws and
of the landings.  Proof by induction on the rank: the tilted rule keeps non-negative denotations.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `Mem`: the memories
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `G`: the event game form of the world
* `hG`: the rank law of `G`
* `𝒰`: the utility family
* `own`: the AI player's own movers
* `F`: the filter
* `σ`: the behaviour given each label
* `hσ`: each `σ θ` charges only menu actions of `G`
* `hσn`: each `σ θ` has no negative weight
* `rule`: the AI player's rule
* `hr`: the rule charges only menu actions
* `hdisc`: every discount of a wait is `≥ 0`, under every label
* `hfac`: every stopping factor is `≥ 0`, under every label
* `hF`: `F` follows the tilted rule
* `x`: the world state
* `μ`: the memory
* `s`: the source of the last move
* `hμ`: the denotation of the meaning of `μ` is non-negative

The result is `beliefValue … (x, (μ, s)) = ∑_θ b̂(θ) memValue … θ (x, (μ, s))`, with `b̂` the
normalised meaning of `μ`. -/
theorem beliefValue_eq_mean_of_meas [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (G : EventGameForm S X K D) (hG : G.RankLaw) (𝒰 : UtilFamily S X K D Γ) (own : S.M → Bool)
    (F : Mind.Filter (Move S X) Mem K Γ) (σ : Γ → StatePolicy S X K) (hσ : ∀ θ, (σ θ).OnMenu G)
    (hσn : ∀ θ e y, (σ θ e y).NonNeg) (rule : Mem → S.E → S.B → FinDist K S.A)
    (hr : RuleOnMenu rule) (hdisc : ∀ θ m, 0 ≤ (𝒰.meaning θ).disc (G.hold m))
    (hfac : ∀ θ m, 0 ≤ (𝒰.meaning θ).factor m) (hF : IsTilted G 𝒰 own σ F)
    (x : X) (μ : Mem) (s : X) (hμ : Meas.NonNeg (F.bel μ).toFinsupp) :
    beliefValue G 𝒰 own F σ rule (x, (μ, s))
      = (Mind.normalise (F.bel μ)).expect fun θ => memValue G 𝒰 own F σ rule θ (x, (μ, s)) := by
  have hg := tilt_nonneg G 𝒰 own hσn hdisc hfac
  induction hn : G.rank x using Nat.strong_induction_on generalizing x μ s with
  | _ n ih =>
  have hmem := funext fun θ => memValue_step G hG 𝒰 own F hσ hr θ x μ s
  rw [beliefValue_step G hG 𝒰 own F hσ hr x μ s, hmem, FinDist.expect_add_fun]
  congr 1
  · by_cases ht : G.isTerminal x = true
    · simp only [ite_eq_left ht]
      rfl
    · simp only [ite_eq_right ht]
      exact (expect_zero_fun _).symm
  rw [expect_comm]
  refine FinDist.expect_congr _ _ _ fun p hp hw => ?_
  have hV : ∀ a ∈ G.menuAt p.1.1 p.1.2, ∀ x', (G.land p.1.1 p.1.2 a).Charges x' →
      beliefValue G 𝒰 own F σ rule (x', (F.upd μ ⟨x, p.1.1, p.1.2, a, x'⟩, x))
        = (Mind.normalise (F.bel (F.upd μ ⟨x, p.1.1, p.1.2, a, x'⟩))).expect fun θ =>
          memValue G 𝒰 own F σ rule θ (x', (F.upd μ ⟨x, p.1.1, p.1.2, a, x'⟩, x)) := by
    intro a ha x' hx'
    have hmove : G.IsMove ⟨x, p.1.1, p.1.2, a, x'⟩ := ⟨⟨p.2, hp, hw⟩, ha, hx'⟩
    exact ih (G.rank x') (hn ▸ hG _ hmove) x' _ x (nonNeg_of_tilted hμ (hg _) (hF μ _)) rfl
  by_cases ho : own (S.owner p.1.1) = true
  · simp only [beliefPolicy, memPolicy, ite_eq_left ho]
    exact pending_own G 𝒰 own hg hμ ho
      (fun a x' => F.bel (F.upd μ ⟨x, p.1.1, p.1.2, a, x'⟩)) (fun a x' => hF μ _)
      (fun a x' => beliefValue G 𝒰 own F σ rule (x', (F.upd μ ⟨x, p.1.1, p.1.2, a, x'⟩, x)))
      (fun θ a x' => memValue G 𝒰 own F σ rule θ (x', (F.upd μ ⟨x, p.1.1, p.1.2, a, x'⟩, x)))
      hV _ (hr μ p.1.1 _)
  · simp only [beliefPolicy, memPolicy, ite_eq_right ho]
    exact pending_other G 𝒰 own hσ hσn hg hμ ho
      (fun a x' => F.bel (F.upd μ ⟨x, p.1.1, p.1.2, a, x'⟩)) (fun a x' => hF μ _)
      (fun a x' => beliefValue G 𝒰 own F σ rule (x', (F.upd μ ⟨x, p.1.1, p.1.2, a, x'⟩, x)))
      (fun θ a x' => memValue G 𝒰 own F σ rule θ (x', (F.upd μ ⟨x, p.1.1, p.1.2, a, x'⟩, x)))
      hV

/-- **the reduction** (Section 4.2): if the filter follows the tilted rule, the value of the
belief form at a state is the mean of the values of the labels over the normalised meaning of
its memory, for non-negative data; at the start, with the prior as the first meaning, this is
the value of the assistance game for the rule

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `Mem`: the memories
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `G`: the event game form of the world
* `hG`: the rank law of `G`
* `𝒰`: the utility family
* `own`: the AI player's own movers
* `F`: the filter
* `σ`: the behaviour given each label
* `hσ`: each `σ θ` charges only menu actions of `G`
* `hσn`: each `σ θ` has no negative weight
* `rule`: the AI player's rule
* `hr`: the rule charges only menu actions
* `hpre`: the pre-event kernel of `G` has no negative weight
* `hland`: the landing kernel of `G` has no negative weight
* `hdisc`: every discount of a wait is `≥ 0`, under every label
* `hfac`: every stopping factor is `≥ 0`, under every label
* `hF`: `F` follows the tilted rule
* `z`: the state of the belief form
* `hz`: the meaning of the memory of `z` has no negative weight

The result is `beliefValue … z = ∑_θ b̂(θ) memValue … θ z`, with `b̂` the normalised meaning of
the memory of `z` (proved; `hpre` and `hland` are not needed: `beliefValue_eq_mean_of_meas`). -/
theorem beliefValue_eq_mean [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (G : EventGameForm S X K D) (hG : G.RankLaw) (𝒰 : UtilFamily S X K D Γ) (own : S.M → Bool)
    (F : Mind.Filter (Move S X) Mem K Γ) (σ : Γ → StatePolicy S X K) (hσ : ∀ θ, (σ θ).OnMenu G)
    (hσn : ∀ θ e y, (σ θ e y).NonNeg) (rule : Mem → S.E → S.B → FinDist K S.A)
    (hr : RuleOnMenu rule) (hpre : ∀ x, (G.pre x).NonNeg) (hland : ∀ e y a, (G.land e y a).NonNeg)
    (hdisc : ∀ θ m, 0 ≤ (𝒰.meaning θ).disc (G.hold m))
    (hfac : ∀ θ m, 0 ≤ (𝒰.meaning θ).factor m) (hF : IsTilted G 𝒰 own σ F)
    (z : X × (Mem × X)) (hz : (F.bel z.2.1).NonNeg) :
    beliefValue G 𝒰 own F σ rule z
      = (Mind.normalise (F.bel z.2.1)).expect fun θ => memValue G 𝒰 own F σ rule θ z := by
  have _ := hpre
  have _ := hland
  exact beliefValue_eq_mean_of_meas G hG 𝒰 own F σ hσ hσn rule hr hdisc hfac hF z.1 z.2.1 z.2.2
    hz.toFinsupp

end CIRL
end SafeAgents

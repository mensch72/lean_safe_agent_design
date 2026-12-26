import SafeAgents.CIRL.BeliefDefect

/-!
# The posterior rule is exact (plan task 5.3)

`cirlStep_exact` of `notes/assistance-games.md`, Section 2, proved.  On the form with the label
and the memory written by the posterior rule `cirlStep` from the prior, under the behaviour of
the label of the state, every memory is a posterior of the label on the states with that memory.

* **The policies.**  `PlaysLabel` (a state policy of the form with the label and the memory under
  which the others behave as the label says and the own movers do not read the label; they may
  read the memory), `cirlPolicy` (the AI player's rule on its memory at the own moves).
* **One move.**  `expect_occ_cirlForm` (the mean of a test function under the occupation measure,
  one move at a time), `pending_post` (a pending move).
* **The induction on the rank.**  `mean_postDefect_eq_zero` (from every world state and every
  belief of mass 1, the mean of the defects of `SafeAgents/CIRL/BeliefDefect.lean` is 0; not only
  from the start and the prior), `cirlStep_exact_of` (exactness for
  every policy with `PlaysLabel`) and its two cases: `cirlStep_exact` (the own movers do not read
  the memory) and `cirlStep_exact_rule` (they play a rule on the memory, as in the game).
-/

namespace SafeAgents
namespace CIRL

open EventGameForm

variable {S : GameSig} {X K D Γ : Type}

/-! ### The policies -/

/-- **a policy under which the others play their label**: a state policy of the form with the
label and the memory under which every move of another mover follows the behaviour given the
label of the state, and no own move reads the label; an own move may read the memory (the belief)
and the world state

* `S`, `X`, `K`: the signature, the world states and the scalars
* `Γ`: the labels
* `own`: the AI player's own movers
* `σ`: the behaviour given each label
* `τ`: the state policy on the states (world, label, memory)

The result is a proposition with the two fields. -/
structure PlaysLabel (own : S.M → Bool) (σ : Γ → StatePolicy S X K)
    (τ : StatePolicy S ((X × Γ) × FinDist K Γ) K) : Prop where
  /-- at a move of another mover the law of the action is that of the behaviour given the label

  * `S`, `X`, `K`, `Γ`, `own`, `σ`, `τ`: as in `PlaysLabel`
  * `self`: the proof that `τ` plays the label
  * `e`: the event type
  * `y`, `θ`, `b`: the world state, the label and the memory -/
  other : ∀ e y θ b, ¬ own (S.owner e) = true → τ e ((y, θ), b) = σ θ e y
  /-- at an own move the law of the action does not depend on the label

  * `S`, `X`, `K`, `Γ`, `own`, `σ`, `τ`: as in `PlaysLabel`
  * `self`: the proof that `τ` plays the label
  * `e`: the event type
  * `y`, `b`: the world state and the memory
  * `θ`, `θ'`: two labels -/
  own_free : ∀ e y θ θ' b, own (S.owner e) = true → τ e ((y, θ), b) = τ e ((y, θ'), b)

/-- **the policy of the assistance game on the form with the label and the memory**: the AI
player's rule on its memory (the belief) and its information state at the own moves, the
behaviour given the label of the state elsewhere

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `G`: the event game form of the world, read for the information states
* `own`: the AI player's own movers
* `σ`: the behaviour given each label
* `rule`: the AI player's rule: a weighted list of actions for each belief, event type and
  information state

The result is a state policy on the states (world, label, memory). -/
def cirlPolicy (G : EventGameForm S X K D) (own : S.M → Bool) (σ : Γ → StatePolicy S X K)
    (rule : FinDist K Γ → S.E → S.B → FinDist K S.A) :
    StatePolicy S ((X × Γ) × FinDist K Γ) K :=
  fun e z => if own (S.owner e) then rule z.2 e (G.infoAt e z.1.1) else σ z.1.2 e z.1.1

/-- the policy of the assistance game plays the label

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `G`: the event game form of the world
* `own`: the AI player's own movers
* `σ`: the behaviour given each label
* `rule`: the AI player's rule on beliefs

The result is `PlaysLabel own σ (cirlPolicy G own σ rule)`. -/
theorem cirlPolicy_playsLabel (G : EventGameForm S X K D) (own : S.M → Bool)
    (σ : Γ → StatePolicy S X K) (rule : FinDist K Γ → S.E → S.B → FinDist K S.A) :
    PlaysLabel own σ (cirlPolicy G own σ rule) where
  other _ _ _ _ ho := ite_eq_right ho
  own_free _ _ _ _ _ ho := (ite_eq_left ho).trans (ite_eq_left ho).symm

/-! ### One move -/

/-- **the mean of a test function under the occupation measure of the form with the label and the
memory, one move at a time**: the value at the state plus the mean, over the draws of the world,
the actions of the policy and the landings, of the mean from the next state, where the memory is
updated by the posterior rule

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Field K]`: the division of the posterior rule
* `G`: the event game form of the world
* `hG`: the rank law of `G`
* `own`: the AI player's own movers
* `σ`: the behaviour given each label
* `τ`: the state policy on the states (world, label, memory)
* `hτ`: `τ` charges only menu actions
* `f`: the test function on the states (world, label, memory)
* `x`: the world state
* `θ`: the label
* `b`: the memory, a belief

The result is the equation of the means. -/
theorem expect_occ_cirlForm [Field K] (G : EventGameForm S X K D) (hG : G.RankLaw)
    (own : S.M → Bool) {σ : Γ → StatePolicy S X K} {τ : StatePolicy S ((X × Γ) × FinDist K Γ) K}
    (hτ : τ.OnMenu (cirlForm G own σ)) (f : (X × Γ) × FinDist K Γ → K) (x : X) (θ : Γ)
    (b : FinDist K Γ) :
    Meas.expect (Mind.occ (cirlForm G own σ) τ ((x, θ), b)) f
      = f ((x, θ), b) + (G.pre x).expect fun p => (τ p.1 ((p.2, θ), b)).expect fun a =>
          (G.land p.1 p.2 a).expect fun x' =>
            Meas.expect (Mind.occ (cirlForm G own σ) τ
              ((x', θ), cirlStep own σ b ⟨p.2, p.1, p.2, a, x'⟩)) f := by
  have hrk : (cirlForm G own σ).RankLaw :=
    Mind.withMind_rankLaw (withLabel G Γ) worldSensor (cirlStep own σ) (G.augment_rankLaw _ _ hG)
  rw [Mind.occ_eq _ _ hrk hτ, Meas.expect_add, Meas.expect_pure,
    Meas.expect_eq_linearCombination, Mind.FD.map_expect]
  simp only [← Meas.expect_eq_linearCombination]
  generalize Mind.occ (cirlForm G own σ) τ = O
  simp only [EventGameForm.moveLaw, FinDist.expect_bind, FinDist.expect_map, cirlForm,
    Mind.withMind, withLabel, EventGameForm.augment, worldSensor]

/-- **a pending move**: if after every action of the menu and every charged landing the mean of
the next values over the updated belief is 0 (whenever the updated belief has mass 1), then the
mean over the belief of the means under the law of the action given each label is 0.  The laws are
regrouped by actions; the weight of an action is the likelihood, times a factor that does not
depend on the label at the own moves.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `G`: the event game form of the world
* `own`: the AI player's own movers
* `σ`: the behaviour given each label
* `b`: the belief at the source
* `hb`: the denotation of `b` is non-negative
* `e`, `y`: the event type and the pre-event state of the pending move
* `k`: the law of the action at the pending move given each label
* `hk`: `k` charges only menu actions
* `hother`: at a move of another mover `k` is the behaviour given the label
* `hown`: at an own move `k` does not depend on the label
* `hn`: at a move of another mover the weights of the behaviours are non-negative
* `u`: the next value, for each action, landing state and label
* `hu`: the hypothesis on the next values

The result is the equation of the mean with 0. -/
theorem pending_post [Field K] [LinearOrder K] [IsStrictOrderedRing K] (G : EventGameForm S X K D)
    (own : S.M → Bool) {σ : Γ → StatePolicy S X K} {b : FinDist K Γ}
    (hb : Meas.NonNeg b.toFinsupp) {e : S.E} {y : X} (k : Γ → FinDist K S.A)
    (hk : ∀ θ a, (k θ).Charges a → a ∈ G.menuAt e y)
    (hother : ¬ own (S.owner e) = true → ∀ θ, k θ = σ θ e y)
    (hown : own (S.owner e) = true → ∀ θ θ', k θ = k θ')
    (hn : ¬ own (S.owner e) = true → ∀ θ a, 0 ≤ (σ θ e y).weight a) (u : S.A → X → Γ → K)
    (hu : ∀ a ∈ G.menuAt e y, ∀ x', (G.land e y a).Charges x' →
      (cirlStep own σ b ⟨y, e, y, a, x'⟩).mass = 1 →
        (cirlStep own σ b ⟨y, e, y, a, x'⟩).expect (u a x') = 0) :
    (b.expect fun θ => (k θ).expect fun a => (G.land e y a).expect fun x' => u a x' θ) = 0 := by
  classical
  have hT : ∀ θ ∈ b.toFinsupp.support, (k θ).toFinsupp.support
      ⊆ b.toFinsupp.support.biUnion fun θ => (k θ).toFinsupp.support :=
    fun θ hθ => Finset.subset_biUnion_of_mem (fun θ => (k θ).toFinsupp.support) hθ
  rw [expect_expect_eq_sum _ _ _ _ hT]
  refine Finset.sum_eq_zero fun a ha => ?_
  obtain ⟨θ₀, -, hθ₀⟩ := Finset.mem_biUnion.1 ha
  have hmenu : a ∈ G.menuAt e y := by
    refine hk θ₀ a (by_contra fun hc => ?_)
    rw [Finsupp.mem_support_iff, FinDist.toFinsupp_apply] at hθ₀
    exact hθ₀ (FinDist.weight_eq_zero_of_not_charges _ _ hc)
  -- the weight of the action is a factor without the label times the likelihood, which is `≥ 0`
  obtain ⟨c, hc, hl⟩ : ∃ c : K,
      (∀ x' θ, (k θ).weight a = c * lik own σ ⟨y, e, y, a, x'⟩ θ) ∧
        ∀ x' θ, 0 ≤ lik own σ ⟨y, e, y, a, x'⟩ θ := by
    by_cases ho : own (S.owner e) = true
    · refine ⟨(k θ₀).weight a, fun x' θ => ?_, fun x' θ => ?_⟩
      · rw [lik, ite_eq_left ho, mul_one, hown ho θ θ₀]
      · rw [lik, ite_eq_left ho]
        exact zero_le_one
    · refine ⟨1, fun x' θ => ?_, fun x' θ => ?_⟩
      · rw [lik, ite_eq_right ho, one_mul, hother ho θ]
      · rw [lik, ite_eq_right ho]
        exact hn ho θ a
  simp only [smul_eq_mul, ← FinDist.expect_const_mul]
  rw [expect_comm]
  refine (FinDist.expect_congr _ _ _ fun q hq hwq => ?_).trans (expect_zero_fun _)
  simp only [hc q.1, mul_assoc]
  rw [FinDist.expect_const_mul,
    expect_mul_eq_zero_of_next hb (hl q.1) (u a q.1) (hu a hmenu q.1 ⟨q.2, hq, hwq⟩), mul_zero]

/-! ### The induction on the rank -/

/-- **from every world state and every belief of mass 1, the mean of the defects is 0**: mixed
over the labels by the belief `b` that is also the memory, the occupation measure of the form
with the label and the memory gives every defect the mean 0

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `[DecidableEq K]`, `[DecidableEq Γ]`: weights and labels are compared (beliefs as memories)
* `G`: the event game form of the world
* `hG`: the rank law of `G`
* `own`: the AI player's own movers
* `σ`: the behaviour given each label
* `hn`: at the charged draws the weights of the others' behaviours are non-negative
* `τ`: the state policy on the states (world, label, memory)
* `hτ`: `τ` charges only menu actions
* `hp`: the others play their label under `τ`, and no own move reads it
* `μ`: the memory whose defect is read
* `θ₀`: the label at which it is read
* `x`: the world state
* `b`: the belief, also the memory at the start
* `hb`: the denotation of `b` is non-negative
* `hb1`: `b` has mass 1

The result is `E_{θ ∼ b} E_{occ ((x, θ), b)}[postDefect μ θ₀] = 0`. -/
theorem mean_postDefect_eq_zero [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    [DecidableEq Γ] (G : EventGameForm S X K D) (hG : G.RankLaw) (own : S.M → Bool)
    {σ : Γ → StatePolicy S X K}
    (hn : ∀ x p, (G.pre x).Charges p → ¬ own (S.owner p.1) = true →
      ∀ θ a, 0 ≤ (σ θ p.1 p.2).weight a)
    {τ : StatePolicy S ((X × Γ) × FinDist K Γ) K} (hτ : τ.OnMenu (cirlForm G own σ))
    (hp : PlaysLabel own σ τ) (μ : FinDist K Γ) (θ₀ : Γ)
    (x : X) (b : FinDist K Γ) (hb : Meas.NonNeg b.toFinsupp) (hb1 : b.mass = 1) :
    (b.expect fun θ => Meas.expect (Mind.occ (cirlForm G own σ) τ ((x, θ), b))
      (postDefect μ θ₀)) = 0 := by
  induction hr : G.rank x using Nat.strong_induction_on generalizing x b with
  | _ n ih =>
  rw [funext fun θ => expect_occ_cirlForm G hG own hτ (postDefect μ θ₀) x θ b,
    FinDist.expect_add_fun, expect_postDefect μ θ₀ x hb1, zero_add, expect_comm]
  refine (FinDist.expect_congr _ _ _ fun p hq hw => ?_).trans (expect_zero_fun _)
  have hnp := hn x p.1 ⟨p.2, hq, hw⟩
  refine pending_post G own hb (fun θ => τ p.1.1 ((p.1.2, θ), b))
    (fun θ a ha => hτ p.1.1 ((p.1.2, θ), b) a ha) (fun ho θ => hp.other _ _ _ _ ho)
    (fun ho θ θ' => hp.own_free _ _ _ _ _ ho) hnp
    (fun a x' θ => Meas.expect (Mind.occ (cirlForm G own σ) τ
      ((x', θ), cirlStep own σ b ⟨p.1.2, p.1.1, p.1.2, a, x'⟩)) (postDefect μ θ₀))
    fun a ha x' hx' hm => ?_
  have hmove : G.IsMove ⟨x, p.1.1, p.1.2, a, x'⟩ := ⟨⟨p.2, hq, hw⟩, ha, hx'⟩
  refine ih (G.rank x') (hr ▸ hG _ hmove) x' _ (nonNeg_normalise (nonNeg_reweight hb ?_)) hm rfl
  intro θ
  unfold lik
  split_ifs with ho
  · exact zero_le_one
  · exact hnp ho θ a

/-- **the posterior rule is exact under every policy that plays the label**: on the form with the
label and the memory written by `cirlStep` from the prior, every memory is a posterior of the
law of the label on the states with that memory, whatever the own movers do, as long as they do
not read the label

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `[DecidableEq K]`, `[DecidableEq Γ]`: weights and labels are compared (beliefs as memories)
* `G`: the event game form of the world
* `hG`: the rank law of `G`
* `own`: the AI player's own movers
* `σ`: the behaviour given each label
* `hn`: at the charged draws the weights of the others' behaviours are non-negative
* `τ`: the state policy on the states (world, label, memory)
* `hτ`: `τ` charges only menu actions
* `hp`: the others play their label under `τ`, and no own move reads it
* `prior`: the prior on the labels, also the first memory
* `hprior`: the prior is a probability
* `x₀`: the start state of the world
* `μ`: a memory (a belief)

The result is that `μ` is a posterior (`Mind.IsPosteriorOf`) of the law of the label on the
states with memory `μ`. -/
theorem cirlStep_exact_of [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    [DecidableEq Γ] (G : EventGameForm S X K D) (hG : G.RankLaw) (own : S.M → Bool)
    {σ : Γ → StatePolicy S X K}
    (hn : ∀ x p, (G.pre x).Charges p → ¬ own (S.owner p.1) = true →
      ∀ θ a, 0 ≤ (σ θ p.1 p.2).weight a)
    {τ : StatePolicy S ((X × Γ) × FinDist K Γ) K} (hτ : τ.OnMenu (cirlForm G own σ))
    (hp : PlaysLabel own σ τ) (prior : FinDist K Γ) (hprior : prior.IsProb) (x₀ : X)
    (μ : FinDist K Γ) :
    Mind.IsPosteriorOf μ.toFinsupp
      (Meas.map (fun z => z.1.2) (Mind.fibre Prod.snd
        (prior.expect fun θ => Mind.occ (cirlForm G own σ) τ ((x₀, θ), prior)) μ)) := by
  refine isPosteriorOf_of_postDefect μ _ fun θ₀ => ?_
  rw [Meas.expect_eq_linearCombination, Mind.FD.map_expect]
  simp only [← Meas.expect_eq_linearCombination]
  exact mean_postDefect_eq_zero G hG own hn hτ hp μ θ₀ x₀ prior hprior.1.toFinsupp hprior.2

/-- **the posterior rule is exact** (task 5.3).  On the form with the label and the
memory written by `cirlStep` from the prior, under the behaviour of the label of the state, the
memory is a posterior of the label: of the image of the occupation measure restricted to the
states with that memory, mixed over the prior.  The own movers behave alike under every label.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `[DecidableEq K]`, `[DecidableEq Γ]`: weights and labels are compared (beliefs as memories)
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form of the world
* `hG`: `G` is well formed
* `own`: the AI player's own movers
* `σ`: the behaviour given each label
* `hσ`: every `σ θ` is a policy at the draws of `G`
* `hown`: the own movers' behaviour does not depend on the label
* `prior`: the prior on the labels, also the first memory
* `hprior`: the prior is a probability
* `x₀`: the start state of the world
* `μ`: a memory (a belief)

The result is that `μ` is a posterior (`Mind.IsPosteriorOf`) of the law of the label on the
states with memory `μ` (proved; `mean_postDefect_eq_zero`). -/
theorem cirlStep_exact [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    [DecidableEq Γ] [WaitWF D] (G : EventGameForm S X K D) (hG : G.WF) (own : S.M → Bool)
    (σ : Γ → StatePolicy S X K) (hσ : ∀ θ, (σ θ).IsPolicyAtDraws G)
    (hown : ∀ θ θ' e y, own (S.owner e) = true → σ θ e y = σ θ' e y) (prior : FinDist K Γ)
    (hprior : prior.IsProb) (x₀ : X) (μ : FinDist K Γ) :
    Mind.IsPosteriorOf μ.toFinsupp
      (Meas.map (fun z => z.1.2) (Mind.fibre Prod.snd
        (prior.expect fun θ => Mind.occ (cirlForm G own σ) (fun e z => σ z.1.2 e z.1.1)
          ((x₀, θ), prior)) μ)) := by
  exact cirlStep_exact_of G hG.rank_lt own
    (fun x p hp _ θ a => weight_nonneg_of_atDraws (hσ θ) hp a)
    (fun e z a ha => (hσ z.1.2).onMenu e z.1.1 a ha)
    ⟨fun _ _ _ _ _ => rfl, fun e y θ θ' _ ho => hown θ θ' e y ho⟩ prior hprior x₀ μ

/-- **the posterior rule is exact in the assistance game**: under every rule of the AI player on
its memory, the memory written by `cirlStep` from the prior is a posterior of the label.  The own
movers read the memory here, which `cirlStep_exact` does not allow; nothing is asked of the
weights of the rule.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `[DecidableEq K]`, `[DecidableEq Γ]`: weights and labels are compared (beliefs as memories)
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form of the world
* `hG`: `G` is well formed
* `own`: the AI player's own movers
* `σ`: the behaviour given each label
* `hσ`: every `σ θ` is a policy at the draws of `G`
* `rule`: the AI player's rule: a weighted list of actions for each belief, event type and
  information state
* `hr`: the rule charges only menu actions
* `prior`: the prior on the labels, also the first memory
* `hprior`: the prior is a probability
* `x₀`: the start state of the world
* `μ`: a memory (a belief)

The result is that `μ` is a posterior (`Mind.IsPosteriorOf`) of the law of the label on the
states with memory `μ`, under `cirlPolicy G own σ rule`. -/
theorem cirlStep_exact_rule [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    [DecidableEq Γ] [WaitWF D] (G : EventGameForm S X K D) (hG : G.WF) (own : S.M → Bool)
    (σ : Γ → StatePolicy S X K) (hσ : ∀ θ, (σ θ).IsPolicyAtDraws G)
    (rule : FinDist K Γ → S.E → S.B → FinDist K S.A) (hr : RuleOnMenu rule) (prior : FinDist K Γ)
    (hprior : prior.IsProb) (x₀ : X) (μ : FinDist K Γ) :
    Mind.IsPosteriorOf μ.toFinsupp
      (Meas.map (fun z => z.1.2) (Mind.fibre Prod.snd
        (prior.expect fun θ => Mind.occ (cirlForm G own σ) (cirlPolicy G own σ rule)
          ((x₀, θ), prior)) μ)) := by
  refine cirlStep_exact_of G hG.rank_lt own
    (fun x p hp _ θ a => weight_nonneg_of_atDraws (hσ θ) hp a) (fun e z a ha => ?_)
    (cirlPolicy_playsLabel G own σ rule) prior hprior x₀ μ
  change a ∈ G.menuAt e z.1.1
  unfold cirlPolicy at ha
  split_ifs at ha
  · exact hr _ _ _ a ha
  · exact (hσ z.1.2).onMenu e z.1.1 a ha

end CIRL
end SafeAgents

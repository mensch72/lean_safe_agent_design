import Trial.Rules.ProposalBoundsTail
import Trial.Rules.ProposalExampleKept
import Trial.Rules.ProposalPick
import Trial.Rules.ProposalDegree

/-!
# Joint certificates for the three soft-assist constraints

`JointBounds` puts the existing power, steerability and harm-reading bounds into one
proposition.  It deliberately states soft guarantees: a bounded expected drop of aggregate
long-term power, a bounded probability that some listed prevention capability falls below `δ`,
and bounds on the expected contribution-to-harm readings.  It does not claim a hard zero loss or
a uniform bound on every path's backward responsibility degree.
-/

namespace SafeAgents.Constrained.Question9

open SafeAgents
open SafeAgents.Constrained
open SafeAgents.Constrained.Proposal
open SafeAgents.Constrained.Question10

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

/-- **The three soft-assist constraints hold together with explicit bounds.**

* `power`: after `k` choices, expected aggregate long-term power has fallen by at most
  `k * (α * U + log N) / K`.
* `steerMean`: the expected unprevented deficit has risen by at most the corresponding steer
  allowance.
* `prevention`: the probability that some listed cell has optimal prevention capability below
  `δ` is at most the steer allowance divided by `B`.
* `harmReading` and `harmSum`: the expected contribution-to-harm reading is bounded at every
  choice and summed over `k` choices.
* `harmChance`: the specified harm probability obeys the usual least-harm plus budget bound.

The responsibility fields concern the rule's readings.  `Proposal.degrees_eq_sum` separately
identifies their path sums with the backward degrees; no pathwise uniform degree bound is
asserted here. -/
structure JointBounds (D : Proposal n St Ar Ah Γ Θ) (b : Strengths)
    (v : Versions St Ar) (p : St → Ar → ℝ) (U : ℝ) (N : ℕ) (K : ℝ)
    {κ : ℕ} {ε B δ : ℝ} (k : ℕ) (s : St) : Prop where
  /-- No aggregate disempowerment beyond the explicit expected power-drop allowance. -/
  power : v.lp.val D.model (D.policy p) D.who s -
      k * ((b.alpha * U + Real.log N) / K) ≤
    laterOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint)
      (v.lp.val D.model (D.policy p) D.who) k s
  /-- No decline in mean steerability beyond the explicit deficit allowance. -/
  steerMean : laterOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint)
      (v.steer (D.policy p)) k s ≤
    v.steer (D.policy p) s + k * ((b.alpha * U + Real.log N) / b.steer)
  /-- The probability of losing prevention capability below `δ` is bounded. -/
  prevention : laterOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint)
      (preventionFailure D (D.policy p) δ) k s ≤
    (D.unprevented κ ε (D.policy p) s +
      k * ((b.alpha * U + Real.log N) / b.steer)) / B
  /-- The robot's expected reading for the specified harm is bounded at every choice. -/
  harmReading : ∀ t, D.model.terminal t = false →
    (D.policy p t).expect (v.harm (D.policy p) t) ≤
      (b.alpha * U + Real.log N) / b.harm
  /-- The expected sum of the robot's harm readings over `k` choices is bounded. -/
  harmSum : sumOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint)
      (fun t => (D.policy p t).expect (v.harm (D.policy p) t)) k s ≤
    k * ((b.alpha * U + Real.log N) / b.harm)
  /-- The specified harm probability has the usual least-harm plus budget bound. -/
  harmChance : D.harmChance (D.policy p) s ≤
    D.leastHarm s + D.model.rank s * ((b.alpha * U + Real.log N) / b.harm)

/-- **One behaviour satisfying all the hypotheses has one joint soft-assist certificate.**
The proof combines the existing part-wise bounds; it adds no axiom and strengthens none of them. -/
theorem jointBounds_ofHeld {D : Proposal n St Ar Ah Γ Θ} {b : Strengths}
    {v : Versions St Ar} {p : St → Ar → ℝ} (hH : D.Held b v p)
    {U : ℝ} (hU : 0 ≤ U) {N : ℕ} (hN : 1 ≤ N)
    (hSafe : ∀ t, D.model.terminal t = false →
      ∃ a, D.KeepsAll v (D.policy p) U N t a)
    {K : ℝ} (hK : 0 < K) (hb : ∀ t, K ≤ b.power (v.ref (D.policy p) t))
    (hr : ∀ t, v.lp.val D.model (D.policy p) D.who t ≤ v.ref (D.policy p) t)
    (hS : 0 < b.steer) (hc : ∀ t, v.cap (D.policy p) t ≤ v.steer (D.policy p) t)
    {κ : ℕ} (hκ : κ ≠ 0) {ε B δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (hεδ : ε < δ) (hδB : (B + 1) * δ ^ κ ≤ 1)
    (hv : v.steer (D.policy p) = D.unprevented κ ε (D.policy p))
    (hB : 0 < B) (hR : 0 < b.harm)
    (hh : v.harm = D.harmLeast ∨ v.harm = D.harmGiven) (k : ℕ) (s : St) :
    JointBounds D b v p U N K (κ := κ) (ε := ε) (B := B) (δ := δ) k s := by
  have hread : ∀ t, D.model.terminal t = false →
      (D.policy p t).expect (v.harm (D.policy p) t) ≤
        (b.alpha * U + Real.log N) / b.harm := by
    intro t ht
    obtain ⟨a, ha⟩ := hSafe t ht
    exact hH.part_le ht ha hR fun c hc => (hH.parts ht hc).2.2.2
  refine ⟨?_, ?_, ?_, hread, ?_, ?_⟩
  · exact hH.play_power hU hN hSafe hK hb hr k s
  · exact hH.play_steer hU hN hSafe hS hc k s
  · exact _root_.SafeAgents.Constrained.Question10.Proposal.Held.play_steer_prevention_probability
      hH hU hN hSafe hS hc hκ hε hε1 hδ hεδ hδB hv hB k s
  · exact sumOf_le (fun _ ht => hH.step_isProb ht)
      (hH.budget_nonneg hU hN hR) hread k s
  · exact hH.play_harm hU hN hSafe hR hh s

/-- **The finite `homeKept` model satisfies all three soft constraints jointly, with a unique
picked behaviour.**  The power reference and steer cap are the robot's own levels; `powerFirst`
selects the unique solution.  The certificate uses two choices, assistance allowance `U = 1`,
at most five actions, prevention parameters `κ = 1`, `ε = 1/10`, `B = 1`, and `δ = 1/2`. -/
theorem homeKept_joint_satisfiable_unique
    {α bG bL bS bR : ℝ} (hα : 0 ≤ α) (hG : 0 ≤ bG)
    (hL : 0 < bL) (hS : 0 < bS) (hR : 0 < bR) :
    let b : Strengths := ⟨α, bG, fun _ => bL, bS, bR⟩
    ∃ p, homeKept.Picked b homeKeptOwn .powerFirst p ∧
      (∀ p', homeKept.Picked b homeKeptOwn .powerFirst p' →
        ∀ s, homeModel.terminal s = false → p' s = p s) ∧
      JointBounds homeKept b homeKeptOwn p 1 5 bL
        (κ := 1) (ε := 1 / 10) (B := 1) (δ := 1 / 2) 2 .start := by
  intro b
  obtain ⟨p, hp, hu⟩ := own_picked_exactly_one (D := homeKept) (b := b) (v := homeKeptOwn)
    homeKept_ok continuous_const
    (paperLP_cont (by norm_num) (by norm_num) 1 (by norm_num) 1)
    (paperLP_fits (by norm_num) (by norm_num) 1 (by norm_num) 1) rfl (by norm_num) rfl rfl
    (Or.inl rfl) picks_ok.1
  refine ⟨p, hp, hu, ?_⟩
  have hH : homeKept.Held b homeKeptOwn p :=
    homeKept_held hα hG (fun _ => hL.le) hS.le hR.le hp.1
  exact jointBounds_ofHeld hH zero_le_one (N := 5) (by norm_num)
    (fun s hs => homeKept_keeps hH.isPolicy s hs)
    hL (fun _ => le_rfl) (fun _ => le_rfl) hS (fun _ => le_rfl)
    (κ := 1) (by norm_num) (ε := 1 / 10) (B := 1) (δ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rfl (by norm_num) hR (Or.inl rfl) 2 .start

end SafeAgents.Constrained.Question9

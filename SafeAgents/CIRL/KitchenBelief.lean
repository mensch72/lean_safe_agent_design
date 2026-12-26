import SafeAgents.CIRL.BeliefMean
import SafeAgents.CIRL.BeliefPost
import SafeAgents.CIRL.Kitchen

/-!
# The kitchen as a decision process on beliefs, for any number of rounds (plan task 5.3)

The small exact example of plan task 5.3: the kitchen of `SafeAgents/CIRL/Kitchen.lean`, where the
kernel checks the reduction at the states of one round.  Here the two general theorems on the
robot's beliefs are applied to it, so that the statements hold for every number `n` of rounds and
for every rule of the robot on beliefs; the hypotheses of the theorems are met by a model.

* **The hypotheses.**  `σ_isProb`, `σ_atDraws`, `disc_nonneg`, `factor_nonneg`.
* **The tilted belief carries the value.**  `reduction_all` (at every state of the belief form
  whose memory has a non-negative meaning), `reduction_rounds` (at the start, for the history and
  for the tilted belief as the memory: the value of the belief form is the mean of the values of
  the labels over the prior).
* **The posterior belief is exact.**  `posterior_rounds` (the memory that the posterior rule
  writes is the conditional probability of the label given the memory, under every rule).
-/

namespace SafeAgents
namespace CIRL
namespace Kitchen

open EventGameForm

/-! ### The hypotheses of the two theorems -/

/-- the behaviour given each label is a probability at every event type and state

* `θ`: the label
* `e`: the event type
* `y`: the pre-event state

The result is `(σ θ e y).IsProb`. -/
theorem σ_isProb (θ : Item) (e : Ev) (y : St) : (σ θ e y).IsProb := by
  cases e
  · change (FinDist.pure Act.go : FinDist ℚ Act).IsProb
    exact FinDist.isProb_pure _
  · change (hintLaw θ y).IsProb
    unfold hintLaw
    split_ifs
    · exact FinDist.isProb_pure _
    · cases θ <;> decide +kernel
  · change yLaw.IsProb
    decide +kernel
  · change (decideOn (postOf y) .query).IsProb
    simp only [decideOn]
    split_ifs <;> exact FinDist.isProb_pure _
  · change (decideOn (postOf y) .fetch).IsProb
    simp only [decideOn]
    split_ifs <;> exact FinDist.isProb_pure _

/-- the behaviour given each label is a policy at the draws of the kitchen

* `θ`: the label

The result is `(σ θ).IsPolicyAtDraws G`. -/
theorem σ_atDraws (θ : Item) : (σ θ).IsPolicyAtDraws G :=
  ⟨σ_onMenu θ, fun _ p _ _ => σ_isProb θ p.1 p.2⟩

/-- the discounts of the waits of the kitchen are non-negative under both labels

* `θ`: the label
* `m`: the move

The result is `0 ≤ (goals.meaning θ).disc (G.hold m)`, by the kernel at every action. -/
theorem disc_nonneg (θ : Item) (m : Move sig St) :
    0 ≤ (goals.meaning θ).disc (G.hold m) := by
  obtain ⟨x, e, y, a, x'⟩ := m
  change 0 ≤ (meaning θ).disc (waitOf a)
  cases θ <;> cases a <;> decide +kernel

/-- the stopping factors of the kitchen are non-negative (they are 1)

* `θ`: the label
* `m`: the move

The result is `0 ≤ (goals.meaning θ).factor m`. -/
theorem factor_nonneg (θ : Item) (m : Move sig St) : 0 ≤ (goals.meaning θ).factor m :=
  zero_le_one

/-! ### The tilted belief carries the value -/

/-- **the reduction in the kitchen, for every number of rounds**: for every carrier whose filter
follows the tilted rule, every rule of the robot on beliefs and every state of the belief form
whose memory has a non-negative meaning, the value of the belief form is the mean of the values
of the labels over the normalised meaning of the memory

* `Mem`: the memories
* `F`: the filter
* `hF`: `F` follows the tilted rule
* `R`: the robot's rule on beliefs
* `hR`: `R` charges only menu actions
* `z`: the state of the belief form
* `hz`: the meaning of the memory of `z` has no negative weight

The result is the equation of the two values. -/
theorem reduction_all {Mem : Type} (F : Mind.Filter (Move sig St) Mem ℚ Item)
    (hF : IsTilted G goals own σ F) (R : FinDist ℚ Item → Ev → St → FinDist ℚ Act)
    (hR : ∀ μ e b a, (R μ e b).Charges a → a ∈ sig.menu e b) (z : St × (Mem × St))
    (hz : (F.bel z.2.1).NonNeg) :
    beliefValue G goals own F σ (onMem F R) z
      = (Mind.normalise (F.bel z.2.1)).expect fun θ =>
          memValue G goals own F σ (onMem F R) θ z :=
  beliefValue_eq_mean G rankLaw goals own F σ σ_onMenu (fun θ e y => (σ_isProb θ e y).1)
    (onMem F R) (fun μ e b a h => hR (F.bel μ) e b a h) wf.pre_nonneg
    (fun _ _ _ => (FinDist.isProb_pure _).1) disc_nonneg factor_nonneg hF z hz

/-- **the reduction at the start, for every number of rounds**: with the history (C0) and with
the tilted belief (C1a) as the robot's memory, the value of the belief form at the start of `n`
rounds is the mean over the prior of the values of the two labels

* `n`: the number of rounds
* `R`: the robot's rule on beliefs
* `hR`: `R` charges only menu actions

The result is the conjunction of the two equations. -/
theorem reduction_rounds (n : ℕ) (R : FinDist ℚ Item → Ev → St → FinDist ℚ Act)
    (hR : ∀ μ e b a, (R μ e b).Charges a → a ∈ sig.menu e b) :
    (beliefValue G goals own F0 σ (onMem F0 R) (z0 n)
        = prior.expect fun θ => memValue G goals own F0 σ (onMem F0 R) θ (z0 n)) ∧
      beliefValue G goals own F1a σ (onMem F1a R) (z1a n)
        = prior.expect fun θ => memValue G goals own F1a σ (onMem F1a R) θ (z1a n) := by
  have hp : prior.IsProb := by decide +kernel
  have hN : Mind.normalise prior = prior := by decide +kernel
  have h0 := reduction_all F0 (histFilter_isTilted G goals own σ prior) R hR (z0 n) hp.1
  have h1 := reduction_all F1a (tiltFilter_isTilted G goals own σ) R hR (z1a n) hp.1
  rw [show F0.bel (z0 n).2.1 = prior from rfl, hN] at h0
  rw [show F1a.bel (z1a n).2.1 = prior from rfl, hN] at h1
  exact ⟨h0, h1⟩

/-! ### The posterior belief is exact -/

/-- **the robot's posterior is the conditional probability of the label given its memory, for
every number of rounds and every rule**: on the kitchen with the label and the memory written by
the posterior rule from the prior, where the robot plays the rule `R` on its memory

* `n`: the number of rounds
* `R`: the robot's rule on beliefs
* `hR`: `R` charges only menu actions
* `μ`: a memory (a belief)

The result is that `μ` is a posterior of the law of the label on the states with memory `μ`. -/
theorem posterior_rounds (n : ℕ) (R : FinDist ℚ Item → Ev → St → FinDist ℚ Act)
    (hR : ∀ μ e b a, (R μ e b).Charges a → a ∈ sig.menu e b) (μ : FinDist ℚ Item) :
    Mind.IsPosteriorOf μ.toFinsupp
      (Meas.map (fun z => z.1.2) (Mind.fibre Prod.snd
        (prior.expect fun θ => Mind.occ (cirlForm G own σ) (cirlPolicy G own σ R)
          ((many n, θ), prior)) μ)) :=
  cirlStep_exact_rule G wf own σ σ_atDraws R hR prior (by decide +kernel) (many n) μ

end Kitchen
end CIRL
end SafeAgents

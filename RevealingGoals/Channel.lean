import RevealingGoals.Basic

/-!
# The goal channel: definitions

A state `s` and a pair of policies induce, for each goal `g`, a law `P g` on trajectories.
Sections 3 to 6 of the paper only use this family of laws and the prior, so the results
that do not mention actions are stated at this level. `Game.lean` builds `P` from a Markov game.
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RevealingGoals

variable {𝒢 Ξ : Type*} [Fintype 𝒢] [Fintype Ξ]

/-- Joint law of goal and trajectory: the goal is drawn from `prior`, then the trajectory
from the goal-conditioned law `P g`. -/
def joint (prior : FinProb 𝒢) (P : 𝒢 → FinProb Ξ) : FinProb (𝒢 × Ξ) where
  p := fun gξ => prior.p gξ.1 * (P gξ.1).p gξ.2
  nonneg := fun _ => mul_nonneg (prior.nonneg _) ((P _).nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp [← Finset.mul_sum, FinProb.sum_one]

/-- Goal revelation (Definition 2): `Rev = I(G; ξ)`. -/
def Rev (prior : FinProb 𝒢) (P : 𝒢 → FinProb Ξ) : ℝ := (joint prior P).MI Prod.fst Prod.snd

/-- Equivocation `H(G | ξ)`. -/
def equivocation (prior : FinProb 𝒢) (P : 𝒢 → FinProb Ξ) : ℝ :=
  (joint prior P).condH Prod.fst Prod.snd

/-- Probability, under pursuit of `g`, that the trajectory satisfies `g'`. -/
def satProb (P : 𝒢 → FinProb Ξ) (sat : 𝒢 → Finset Ξ) (g g' : 𝒢) : ℝ :=
  (P g).prob (fun ξ => ξ ∈ sat g')

/-- A capability read as an expected per-trajectory weight `w g ξ` under pursuit of `g`.
In the paper `w g ξ = γ^{τ_g(ξ)} 1(ξ ∈ Ξ_g)` (Equation capability-def). -/
def capW (P : 𝒢 → FinProb Ξ) (w : 𝒢 → Ξ → ℝ) (g : 𝒢) : ℝ := (P g).expect (w g)

/-- Individual power `I_h = log₂ ∑_g C(g)^ζ` (Equation individual-power). -/
def indPower (ζ : ℝ) (c : 𝒢 → ℝ) : ℝ := log2 (∑ g, c g ^ ζ)

/-- The Fano function `f(x) = h₂(x) + x log₂(N - 1)`. -/
def fanoF (N : ℝ) (x : ℝ) : ℝ := h2 x + x * log2 (N - 1)

/-- The floor as a function of the error bound:
`max(0, log₂ N - f(min(pe, (N-1)/N)))` (Equation fano-floor). -/
def floorOfErr (N : ℝ) (pe : ℝ) : ℝ := max 0 (log2 N - fanoF N (min pe ((N - 1) / N)))

/-- The error bound `P_e^max = 1 - (∑_g C(g)^ζ) / N`. The paper writes it as
`1 - 2^(I_h - log₂ N)`; the two agree when some capability is positive
(`peMax_eq_of_pos`), and the sum form is also right when every capability is zero,
where the paper's `I_h` is `-∞` and Lean's `log₂ 0` is `0`. -/
def peMax (ζ : ℝ) (c : 𝒢 → ℝ) : ℝ := 1 - (∑ g, c g ^ ζ) / (Fintype.card 𝒢 : ℝ)

/-- The floor `B(s)` of Theorem 1. -/
def floorB (ζ : ℝ) (c : 𝒢 → ℝ) : ℝ := floorOfErr (Fintype.card 𝒢 : ℝ) (peMax ζ c)

/-- The floor as a function of a real value `i` of individual power (Lemma 1). -/
def floorOfPower (N : ℝ) (i : ℝ) : ℝ := floorOfErr N (1 - (2 : ℝ) ^ (i - log2 N))

/-- Efficacy `P̄`: probability that the trajectory satisfies the goal pursued. -/
def efficacy (prior : FinProb 𝒢) (P : 𝒢 → FinProb Ξ) (sat : 𝒢 → Finset Ξ) : ℝ :=
  (joint prior P).prob (fun gξ => gξ.2 ∈ sat gξ.1)

/-- Number of goals a trajectory satisfies, `K(ξ)`. -/
def satCount (sat : 𝒢 → Finset Ξ) (ξ : Ξ) : ℕ := (Finset.univ.filter (fun g => ξ ∈ sat g)).card

/-- Specificity `K̄`: expected number of goals a trajectory satisfies. -/
def specificity (prior : FinProb 𝒢) (P : 𝒢 → FinProb Ξ) (sat : 𝒢 → Finset Ξ) : ℝ :=
  (joint prior P).expect (fun gξ => (satCount sat gξ.2 : ℝ))

end RevealingGoals

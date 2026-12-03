import Mathlib

/-!
# Finite information theory: definitions

Everything in the paper lives on finite sets, so every quantity is an explicit finite sum.
This file holds the definitions the rest of the development is stated in. It is the part a
reader has to check by eye: Lean verifies proofs, not that a definition says what the paper means.

Conventions.
* Logarithms are base 2 (`Real.logb 2`), so information is in bits.
* Lean's real logarithm is total with `Real.logb 2 0 = 0`, which gives `0 * log 0 = 0`.
* Conditional entropy and (conditional) mutual information are defined from joint entropies,
  `H(X|Y) = H(X,Y) - H(Y)` etc. `InfoBasic.lean` proves these agree with the sum forms.
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RevealingGoals

/-- A probability mass function on a finite type. -/
structure FinProb (Ω : Type*) [Fintype Ω] where
  /-- the mass of each point -/
  p : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ p ω
  sum_one : ∑ ω, p ω = 1

/-- Base-2 logarithm. -/
abbrev log2 (x : ℝ) : ℝ := Real.logb 2 x

/-- Shannon entropy, in bits, of a mass function: `- ∑ q(x) log₂ q(x)`. -/
def entropy {α : Type*} [Fintype α] (q : α → ℝ) : ℝ := ∑ x, -(q x * log2 (q x))

/-- Relative entropy (Kullback-Leibler divergence), in bits, between two mass functions:
`∑ p(x) log₂ (p(x) / q(x))`. -/
def klDiv {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ := ∑ x, p x * log2 (p x / q x)

/-- Binary entropy in bits, `h₂(x) = -x log₂ x - (1-x) log₂ (1-x)`. -/
def h2 (x : ℝ) : ℝ := -(x * log2 x) - (1 - x) * log2 (1 - x)

/-- Binary relative entropy in bits (the paper's `d(p ‖ q)`, Theorem 2). -/
def dbin (p q : ℝ) : ℝ := p * log2 (p / q) + (1 - p) * log2 ((1 - p) / (1 - q))

/-- The pair of two random variables. -/
def pair {Ω α β : Type*} (X : Ω → α) (Y : Ω → β) : Ω → α × β := fun ω => (X ω, Y ω)

namespace FinProb

variable {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]

/-- The law of a random variable `X : Ω → α`: `law X x = P(X = x)`. -/
def law (μ : FinProb Ω) (X : Ω → α) (x : α) : ℝ := ∑ ω, if X ω = x then μ.p ω else 0

/-- Probability of an event. -/
def prob (μ : FinProb Ω) (E : Ω → Prop) : ℝ := ∑ ω, if E ω then μ.p ω else 0

/-- Expectation of a real random variable. -/
def expect (μ : FinProb Ω) (f : Ω → ℝ) : ℝ := ∑ ω, μ.p ω * f ω

/-- Entropy `H(X)` of a random variable, in bits. -/
def H (μ : FinProb Ω) (X : Ω → α) : ℝ := entropy (μ.law X)

/-- Conditional entropy `H(X | Y) = H(X, Y) - H(Y)`. -/
def condH (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) : ℝ := μ.H (pair X Y) - μ.H Y

/-- Mutual information `I(X; Y) = H(X) + H(Y) - H(X, Y)`. -/
def MI (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) : ℝ := μ.H X + μ.H Y - μ.H (pair X Y)

/-- Conditional mutual information `I(X; Y | Z) = H(X, Z) + H(Y, Z) - H(X, Y, Z) - H(Z)`. -/
def condMI (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : ℝ :=
  μ.H (pair X Z) + μ.H (pair Y Z) - μ.H (pair X (pair Y Z)) - μ.H Z

theorem law_nonneg (μ : FinProb Ω) (X : Ω → α) (x : α) : 0 ≤ μ.law X x :=
  Finset.sum_nonneg fun ω _ => by split_ifs <;> simp [μ.nonneg]

theorem law_sum_one (μ : FinProb Ω) (X : Ω → α) : ∑ x, μ.law X x = 1 := by
  unfold law
  rw [Finset.sum_comm]
  simpa using μ.sum_one

/-- The law of `X`, packaged as a probability mass function on its alphabet. -/
def map (μ : FinProb Ω) (X : Ω → α) : FinProb α where
  p := μ.law X
  nonneg := μ.law_nonneg X
  sum_one := μ.law_sum_one X

/-- Change of variables: `∑ₓ P(X = x) f(x) = E[f(X)]`. -/
theorem sum_law_mul (μ : FinProb Ω) (X : Ω → α) (f : α → ℝ) :
    ∑ x, μ.law X x * f x = ∑ ω, μ.p ω * f (X ω) := by
  unfold law
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp [ite_mul]

/-- The law of `f ∘ X` is the image of the law of `X`. -/
theorem law_comp (μ : FinProb Ω) (X : Ω → α) (f : α → β) (y : β) :
    μ.law (f ∘ X) y = ∑ x, if f x = y then μ.law X x else 0 := by
  have h := μ.sum_law_mul X (fun x => if f x = y then (1 : ℝ) else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [h]
  rfl

/-- Marginalising the second coordinate of a pair. -/
theorem law_pair_sum_snd (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (x : α) :
    ∑ y, μ.law (pair X Y) (x, y) = μ.law X x := by
  have h := μ.law_comp (pair X Y) Prod.fst x
  have h' : (Prod.fst ∘ pair X Y) = X := rfl
  rw [h'] at h
  rw [h, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- Marginalising the first coordinate of a pair. -/
theorem law_pair_sum_fst (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (y : β) :
    ∑ x, μ.law (pair X Y) (x, y) = μ.law Y y := by
  have h := μ.law_comp (pair X Y) Prod.snd y
  have h' : (Prod.snd ∘ pair X Y) = Y := rfl
  rw [h'] at h
  rw [h, Fintype.sum_prod_type]
  simp

end FinProb

/-- The uniform distribution on a nonempty finite type. -/
def uniform (α : Type*) [Fintype α] [Nonempty α] : FinProb α where
  p := fun _ => 1 / (Fintype.card α : ℝ)
  nonneg := fun _ => by positivity
  sum_one := by simp

end RevealingGoals

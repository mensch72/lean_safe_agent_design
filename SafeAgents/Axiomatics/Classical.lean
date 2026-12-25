import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Established theorems as named hypotheses (plan rule 8a)

The representation results of plan task 3.8 as named hypotheses: `QuasiArithRepSeq` and
`QuasiArithRepLottery` (Q1, with the finite lotteries `finLotteries`), `InvariantGeneratorShift`
(Q2, translation) and `AdditiveOuter` (Q3). Each is a `def … : Prop` in Mathlib's types, with its
source and the result of the check against it (14 December 2026) in its docstring; a theorem that
uses one takes it as an explicit argument. The fifth statement of the trial,
`InvariantGeneratorScale`, is stronger than its sources and so is not a named hypothesis (rule 8a);
it is a theorem, `invariantGeneratorScale_holds` (`ClassicalProofsScale.lean`).

**All four are proved in Lean** (24 and 25 December 2026), with the standard axioms only:
`quasiArithRepSeq_holds` (`ClassicalProofsSeq.lean`), `quasiArithRepLottery_holds`
(`ClassicalProofsLottery.lean`), `invariantGeneratorShift_holds` (`ClassicalProofsShift.lean`) and
`additiveOuter_holds` (`ClassicalProofs.lean`). The theorems that use them keep them as arguments
(rule 8a); corollaries without them are in `SafeAgents/Power/Axioms/Uncond*.lean`.

Moved from `Trial/Power/Axioms/FirstTheorems.lean` in Phase A, step 1 (`notes/phase-a-move.md`),
with names, statements, proofs and documentation comments unchanged. Specification: plan task 2.1
(e) and rule 8a.
-/

namespace SafeAgents

/-! ### Q1: the quasi-arithmetic representation -/

/-- **Q1 for sequences** (additive separability).  A real function on `Sⁿ`, `S` an interval and
`n ≥ 3`, that is continuous, strictly increasing in each entry, and whose ordering of two points
with a common entry does not depend on that entry, has the form `F (∑ᵢ fᵢ (xᵢ))` with continuous
strictly increasing `fᵢ` and `F`.

Source: G. Debreu, "Topological methods in cardinal utility theory", in K. J. Arrow, S. Karlin
and P. Suppes (eds.), *Mathematical Methods in the Social Sciences 1959*, Stanford University
Press, 1960, Theorem 3 (for a continuous complete preorder on a product of at least three
connected separable spaces with independent factors).  Checked (14 December 2026): implied by
that theorem (seen in Cowles Foundation Discussion Paper No. 76, 1959), which asks more than two
essential factors and independence of every subset of factors; its uniqueness clause is not
stated here.  Proved in Lean: `quasiArithRepSeq_holds` (`ClassicalProofsSeq.lean`).

The claim has no parameters; inside it, for every length `n ≥ 3`, every interval `S`
(`S.OrdConnected`) and every function `Φ` on the points `x : Fin n → ℝ` with entries in `S`, the
hypotheses are: `Φ` is continuous on `Sⁿ`; replacing the entry `i` by a larger value `b > a`
raises `Φ`; and whether `Φ` ranks `x` below `y` when both have the entry `i` equal to `a` does not
depend on `a` (the independence of the coordinate `i`).  The conclusion: there are functions
`fᵢ` (`f i`), continuous and strictly increasing on `S`, and `F`, continuous and strictly
increasing on the set of the sums `∑ᵢ fᵢ (xᵢ)`, with `Φ x = F (∑ᵢ fᵢ (xᵢ))` on `Sⁿ`. -/
def QuasiArithRepSeq : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (S : Set ℝ), S.OrdConnected → ∀ (Φ : (Fin n → ℝ) → ℝ),
    ContinuousOn Φ {x | ∀ i, x i ∈ S} →
    (∀ (i : Fin n) (x : Fin n → ℝ) (a b : ℝ), (∀ j, x j ∈ S) → a ∈ S → b ∈ S → a < b →
      Φ (Function.update x i a) < Φ (Function.update x i b)) →
    (∀ (i : Fin n) (x y : Fin n → ℝ) (a b : ℝ), (∀ j, x j ∈ S) → (∀ j, y j ∈ S) →
      a ∈ S → b ∈ S →
      (Φ (Function.update x i a) < Φ (Function.update y i a) ↔
        Φ (Function.update x i b) < Φ (Function.update y i b))) →
    ∃ (f : Fin n → ℝ → ℝ) (F : ℝ → ℝ),
      (∀ i, ContinuousOn (f i) S ∧ StrictMonoOn (f i) S) ∧
      ContinuousOn F ((fun x : Fin n → ℝ => Finset.univ.sum fun i => f i (x i)) ''
        {x | ∀ i, x i ∈ S}) ∧
      StrictMonoOn F ((fun x : Fin n → ℝ => Finset.univ.sum fun i => f i (x i)) ''
        {x | ∀ i, x i ∈ S}) ∧
      ∀ x : Fin n → ℝ, (∀ i, x i ∈ S) → Φ x = F (Finset.univ.sum fun i => f i (x i))

/-- the lotteries with finite support on the set `S`: non-negative weights of total 1.
Mathematically the finitely supported probability distributions `ℓ = ∑_x ℓ(x) δ_x` on the real
line with every outcome of positive weight in `S`.

* `S`: the set of real outcomes (in Q1, an interval) on which the lotteries live

The result is the set of such lotteries, as finitely supported functions `ℝ →₀ ℝ`. -/
def finLotteries (S : Set ℝ) : Set (ℝ →₀ ℝ) :=
  {ℓ | (∀ x, 0 ≤ ℓ x) ∧ (ℓ.sum fun _ w => w) = 1 ∧ ∀ x ∈ ℓ.support, x ∈ S}

/-- **Q1 for lotteries** (expected utility).  A real function `Φ` on the lotteries with finite
support on an interval `S` that is strictly increasing and continuous on the sure outcomes,
continuous along every mixture, and independent (mixing both sides with a common lottery keeps
the ordering) has the form `Φ ℓ = F (E_ℓ f)` with continuous strictly increasing `f` and `F`.

Source: J. von Neumann and O. Morgenstern, *Theory of Games and Economic Behavior*, 2nd edition,
Princeton University Press, 1947, Appendix; in the form for mixture sets, I. N. Herstein and
J. Milnor, "An axiomatic approach to measurable utility", *Econometrica* 21 (1953), Theorem 8.
Checked (14 December 2026; the source seen in secondary accounts only): implied by Theorem 8;
`S.OrdConnected` is not needed, and the uniqueness clause is not stated here.  Proved in Lean:
`quasiArithRepLottery_holds` (`ClassicalProofsLottery.lean`).

The claim has no parameters; inside it, for every interval `S` and every function `Φ` on the
finitely supported real functions (read on `finLotteries S`), the hypotheses are: on the sure
outcomes `δ_x` (`Finsupp.single x 1`), `Φ` is strictly increasing and continuous in `x ∈ S`; for
two lotteries `ℓ₁`, `ℓ₂` on `S`, `α ↦ Φ (α ℓ₁ + (1 - α) ℓ₂)` is continuous on `[0, 1]`; and for
lotteries `ℓ₁`, `ℓ₂`, `ρ` on `S` and `α ∈ (0, 1)`, `Φ ℓ₁ ≤ Φ ℓ₂` exactly when
`Φ (α ℓ₁ + (1 - α) ρ) ≤ Φ (α ℓ₂ + (1 - α) ρ)` (independence).  The conclusion: there are `f`,
continuous and strictly increasing on `S`, and `F`, continuous and strictly increasing on the set
of the expectations `E_ℓ f = ∑_x ℓ(x) f(x)`, with `Φ ℓ = F (E_ℓ f)` for every lottery on `S`. -/
def QuasiArithRepLottery : Prop :=
  ∀ (S : Set ℝ), S.OrdConnected → ∀ (Φ : (ℝ →₀ ℝ) → ℝ),
    (∀ x ∈ S, ∀ y ∈ S, x < y → Φ (Finsupp.single x 1) < Φ (Finsupp.single y 1)) →
    ContinuousOn (fun x : ℝ => Φ (Finsupp.single x 1)) S →
    (∀ ℓ₁ ∈ finLotteries S, ∀ ℓ₂ ∈ finLotteries S,
      ContinuousOn (fun α : ℝ => Φ (α • ℓ₁ + (1 - α) • ℓ₂)) (Set.Icc 0 1)) →
    (∀ ℓ₁ ∈ finLotteries S, ∀ ℓ₂ ∈ finLotteries S, ∀ ρ ∈ finLotteries S,
      ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      (Φ ℓ₁ ≤ Φ ℓ₂ ↔ Φ (α • ℓ₁ + (1 - α) • ρ) ≤ Φ (α • ℓ₂ + (1 - α) • ρ))) →
    ∃ f F : ℝ → ℝ, ContinuousOn f S ∧ StrictMonoOn f S ∧
      ContinuousOn F ((fun ℓ : ℝ →₀ ℝ => ℓ.sum fun x w => w * f x) '' finLotteries S) ∧
      StrictMonoOn F ((fun ℓ : ℝ →₀ ℝ => ℓ.sum fun x w => w * f x) '' finLotteries S) ∧
      ∀ ℓ ∈ finLotteries S, Φ ℓ = F (ℓ.sum fun x w => w * f x)

/-! ### Q2: invariance forces the generator -/

/-- **Q2, translation**.  A continuous strictly increasing `f` on the real line for which
adding a negative number to all entries keeps the ordering of the sums `∑ f (xᵢ)` is affine or
an exponential function, up to an affine change.

Source: J. Pfanzagl, "A general theory of measurement: applications to utility", *Naval
Research Logistics Quarterly* 6 (1959), as cited by the EMPO paper (not seen).  Checked (14
December 2026): implied by Nagumo (1930), §6, "Satz", on the same domain.  Proved in Lean:
`invariantGeneratorShift_holds` (`ClassicalProofsShift.lean`).

The claim has no parameters; inside it, for every continuous strictly increasing `f : ℝ → ℝ`,
the hypothesis is: for every `n`, all points `x`, `y` of `ℝⁿ` and every `d < 0`, if
`∑ᵢ f (xᵢ) < ∑ᵢ f (yᵢ)` then `∑ᵢ f (xᵢ + d) < ∑ᵢ f (yᵢ + d)` (a shift of all entries by `d`
keeps the strict ordering).  The conclusion: for some `a > 0`, `b` and `r > 0`, `f` is `a x + b`,
or `a e^{r x} + b`, or `-a e^{-r x} + b`. -/
def InvariantGeneratorShift : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → StrictMono f →
    (∀ (n : ℕ) (x y : Fin n → ℝ) (d : ℝ), d < 0 →
      (Finset.univ.sum fun i => f (x i)) < (Finset.univ.sum fun i => f (y i)) →
      (Finset.univ.sum fun i => f (x i + d)) < (Finset.univ.sum fun i => f (y i + d))) →
    (∃ a b : ℝ, 0 < a ∧ ∀ x, f x = a * x + b) ∨
    (∃ a b r : ℝ, 0 < a ∧ 0 < r ∧ ∀ x, f x = a * Real.exp (r * x) + b) ∨
    (∃ a b r : ℝ, 0 < a ∧ 0 < r ∧ ∀ x, f x = -a * Real.exp (-(r * x)) + b)

/-! ### Q3: additivity forces the outer function -/

/-- **Q3**.  A strictly increasing function on the positive reals that turns products into
sums is a positive multiple of the logarithm to the base 2.

Source: Cauchy's logarithmic equation under monotonicity; J. Aczél, *Lectures on Functional
Equations and Their Applications*, Academic Press, 1966, Section 2.1 (not seen).  Checked (14
December 2026): follows from Cauchy, *Cours d'analyse* (1821), Chapter V, §1, by an elementary
step (a monotone additive map is linear).  Proved in Lean: `additiveOuter_holds`
(`ClassicalProofs.lean`).

The claim has no parameters; inside it, for every `G : ℝ → ℝ`, the hypotheses are: `G` is
strictly increasing on the positive reals, and `G (x y) = G x + G y` for all `x, y > 0`.  The
conclusion: there is `λ > 0` (`lam`) with `G x = λ log₂ x` for every `x > 0`. -/
def AdditiveOuter : Prop :=
  ∀ G : ℝ → ℝ, StrictMonoOn G (Set.Ioi 0) →
    (∀ x y : ℝ, 0 < x → 0 < y → G (x * y) = G x + G y) →
    ∃ lam : ℝ, 0 < lam ∧ ∀ x : ℝ, 0 < x → G x = lam * Real.logb 2 x

end SafeAgents

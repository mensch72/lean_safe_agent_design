import Mathlib

/-!
# Finite measures: the reference layer (choice L1)

`Meas K α` is a reducible name for Mathlib's finitely supported functions `α →₀ K`; a kernel is
`Kern K α β := α → Meas K β`.  This is the **reference** of the library: every statement about
measures and kernels is made here, and equality of measures and of kernels is true equality
(`Finsupp.ext`, `funext`), so `rw` and `simp` work on them (C36).  The operations are Mathlib's:
`expect` and `bind` are both `Finsupp.linearCombination`, `map` is `Finsupp.mapDomain`, so the
proofs use Mathlib's lemmas on `Finsupp.sum` (C37).  No instance on `α` is needed: `α` need not be
a `Fintype` and need not have decidable equality (C35).

One carrier serves probability, sub-probability and count kernels (C11); the laws are the
separate predicates `NonNeg`, `IsProb`, `IsSubProb` (F8), in the form of
`Convexity.StdSimplex.nonneg` and `.total`, so the bridge to `StdSimplex` is `⟨d, h.1, h.2⟩`.

Nothing here evaluates.  The computing form is the weighted list `FinDist K α` of
`SafeAgents/Core/Dist/FinDist.lean`; its denotation `FinDist.toFinsupp` commutes with every
operation.
-/

namespace SafeAgents

/-- **A finite measure** on the outcomes `α` with weights in `K`: each outcome `a : α` gets a
weight `μ a : K`, and only finitely many outcomes get a weight other than 0.  Mathematically it is
a finite combination of point masses, `μ = ∑_{a ∈ supp μ} μ(a) δ_a`, and the measure of a set
`A ⊆ α` is the finite sum `μ(A) = ∑_{a ∈ A} μ(a)`.  "Finite" means finitely supported, not merely
of finite total mass.  The weights may be negative and need not sum to 1: a probability
distribution is a `Meas K α` with `IsProb` (weights `≥ 0`, total mass 1), a sub-probability
distribution one with `IsSubProb`.

* `K`: the scalars, the type the weights are taken from (ℝ for probabilities, ℚ, or any ordered
  field; the operations below need a semiring)
* `α`: the outcomes, the set on which the measure lives (any type; it need not be finite)
* `[Zero K]`: `K` has a 0, which "weight 0 outside a finite set" needs; Lean supplies it

The result is a type, that of the finite measures on `α` with weights in `K`; it is Mathlib's
type of finitely supported functions `α →₀ K` (`Finsupp`), so `μ a` is the weight of `a`. -/
abbrev Meas (K α : Type) [Zero K] : Type := α →₀ K

/-- **A finite kernel** from `α` to `β`: for each input `a : α`, a finite measure `κ a` on the
outcomes `β`.  Mathematically a transition kernel `κ(a, B) = ∑_{b ∈ B} κ a b`; a Markov kernel
when every `κ a` is a probability distribution (`IsProb`).

* `K`: the scalars, the type of the weights (as in `Meas`)
* `α`: the inputs (for example the current state)
* `β`: the outcomes (for example the next state)
* `[Zero K]`: `K` has a 0, as `Meas` needs

The result is the type of such kernels, the functions `α → Meas K β`. -/
abbrev Kern (K α β : Type) [Zero K] : Type := α → Meas K β

namespace Meas

variable {K L α β γ V W : Type}

noncomputable section

section Semiring

variable [Semiring K] [AddCommMonoid V] [Module K V]

/-- **The point mass** `δ_a`: weight 1 at `a`, 0 elsewhere (a sure outcome).

* `K`: the scalars (as in `Meas`)
* `α`: the outcomes
* `[Semiring K]`: the weight 1 (the operations of this section need a semiring)
* `a`: the outcome that gets all the weight

The result is a finite measure on `α`. -/
def pure (a : α) : Meas K α := Finsupp.single a 1

/-- **The image measure** `f_* d`: the weight of each outcome `a` moves to `f a`, so
`(map f d)(B) = d(f⁻¹(B))`.

* `K`: the scalars (as in `Meas`)
* `α`, `β`: the old and the new outcomes
* `[Semiring K]`: the scalars form a semiring (weights moved to the same outcome are added)
* `f`: the map from the old outcomes `α` to the new outcomes `β`
* `d`: the finite measure on `α` that is moved

The result is a finite measure on `β`. -/
def map (f : α → β) (d : Meas K α) : Meas K β := Finsupp.mapDomain f d

/-- **The expectation** of `f` under `d`: `∑_a d(a) • f(a)`, a finite sum over the outcomes
with nonzero weight (C14).  For a probability distribution and `V = K` this is the expected value
`E_d[f]`; `V` may be any module over `K`, so vectors of values are averaged too.

* `K`: the scalars (as in `Meas`)
* `α`: the outcomes
* `V`: the values of the integrand
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`, so
  values are added and multiplied by weights
* `d`: the finite measure that weights the outcomes
* `f`: the function whose values are averaged, from the outcomes `α` to `V`

The result is the weighted sum, an element of `V`. -/
def expect (d : Meas K α) (f : α → V) : V := d.sum fun a w => w • f a

/-- **Composition**: draw `a` from `d`, then draw from `k a`.  Mathematically the measure
`d >>= k = ∑_a d(a) • k(a)` on `β`, with weights `(d >>= k)(b) = ∑_a d(a) k(a)(b)` (`bind_apply`);
for a probability distribution and a Markov kernel, the law of the second draw.

* `K`: the scalars (as in `Meas`)
* `α`: the outcomes of the first draw
* `β`: the outcomes of the second draw
* `[Semiring K]`: weights are added and multiplied
* `d`: the finite measure of the first draw
* `k`: the kernel (`Kern K α β`): `k a` is the measure of the second draw after `a`

The result is a finite measure on `β`. -/
def bind (d : Meas K α) (k : α → Meas K β) : Meas K β := d.sum fun a w => w • k a

/-- **The total mass** `d(α) = ∑_a d(a)`, the sum of all the weights (the form used by
`StdSimplex.total`); it is 1 for a probability distribution.

* `K`: the scalars (as in `Meas`)
* `α`: the outcomes
* `[Semiring K]`: weights are added
* `d`: the finite measure

The result is the sum of the weights of `d`, an element of `K`. -/
def mass (d : Meas K α) : K := d.sum fun _ w => w

/-- **Reweighting by a density**: multiply the weight of every point `a` by `g a` (a density;
discounting and killing).  Mathematically the measure `∑_a d(a) g(a) δ_a`, with weight
`d(a) g(a)` at `a`; it is written as `bind d fun a => g(a) δ_a`.

* `K`: the scalars (as in `Meas`)
* `α`: the outcomes
* `[Semiring K]`: weights are multiplied
* `g`: the density, the factor `g a` for each outcome (for example a discount factor, or 0 to
  kill)
* `d`: the finite measure that is reweighted

The result is a finite measure on `α`. -/
def reweight (g : α → K) (d : Meas K α) : Meas K α := bind d fun a => Finsupp.single a (g a)

/-- The expectation is Mathlib's `Finsupp.linearCombination` (by definition).

* `K`: the scalars
* `α`: the outcomes
* `V`: the values of the integrand
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `d`: the finite measure
* `f`: the integrand, from `α` to `V`

The result is `expect d f = Finsupp.linearCombination K f d`. -/
theorem expect_eq_linearCombination (d : Meas K α) (f : α → V) :
    expect d f = Finsupp.linearCombination K f d := rfl

/-- Composition is the expectation of the kernel, taken in the module `Meas K β` (by
definition): `d >>= k = ∑_a d(a) • k(a)`.

* `K`: the scalars
* `α`, `β`: the outcomes of the first and of the second draw
* `[Semiring K]`: the scalars form a semiring
* `d`: the finite measure of the first draw
* `k`: the kernel of the second draw

The result is `bind d k = expect d k`. -/
theorem bind_eq_expect (d : Meas K α) (k : α → Meas K β) : bind d k = expect d k := rfl

/-- The image measure is a composition with point masses: `f_* d = d >>= (δ ∘ f)`.

* `K`: the scalars
* `α`, `β`: the old and the new outcomes
* `[Semiring K]`: the scalars form a semiring
* `f`: the map from `α` to `β`
* `d`: the finite measure on `α`

The result is `map f d = bind d fun a => pure (f a)`. -/
theorem map_eq_bind (f : α → β) (d : Meas K α) : map f d = bind d fun a => pure (f a) := by
  simp [map, bind, pure, Finsupp.mapDomain, Finsupp.smul_single]

/-- The total mass is the expectation of the constant 1: `d(α) = E_d[1]`.

* `K`: the scalars
* `α`: the outcomes
* `[Semiring K]`: the scalars form a semiring
* `d`: the finite measure

The result is `mass d = expect d fun _ => 1`. -/
theorem mass_eq_expect (d : Meas K α) : mass d = expect d fun _ => (1 : K) := by
  simp [mass, expect]

/-- The expectation under a point mass is the value at the point: `E_{δ_a}[f] = f(a)`.

* `K`: the scalars
* `α`: the outcomes
* `V`: the values of the integrand
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `a`: the point that carries the mass
* `f`: the integrand, from `α` to `V`

The result is `expect (pure a) f = f a`. -/
@[simp] theorem expect_pure (a : α) (f : α → V) : expect (pure a : Meas K α) f = f a := by
  simp [expect, pure, Finsupp.sum_single_index]

/-- The expectation under the zero measure is 0.

* `K`: the scalars
* `α`: the outcomes
* `V`: the values of the integrand
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `f`: the integrand, from `α` to `V`

The result is `expect 0 f = 0`. -/
@[simp] theorem expect_zero (f : α → V) : expect (0 : Meas K α) f = 0 := Finsupp.sum_zero_index

/-- the expectation reads the integrand on the support only: two integrands that agree on
`supp d` have the same expectation under `d`.

* `K`: the scalars
* `α`: the outcomes
* `V`: the values of the integrands
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `d`: the finite measure
* `f`, `g`: the two integrands, from `α` to `V`
* `h`: `f a = g a` for every `a` with nonzero weight under `d`

The result is `expect d f = expect d g`. -/
theorem expect_congr {d : Meas K α} {f g : α → V} (h : ∀ a ∈ d.support, f a = g a) :
    expect d f = expect d g :=
  Finsupp.sum_congr fun a ha => by rw [h a ha]

/-- Change of variables: the expectation under an image measure is the expectation of the
composed integrand, `E_{p_* d}[f] = E_d[f ∘ p]`.

* `K`: the scalars
* `α`, `β`: the old and the new outcomes
* `V`: the values of the integrand
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `p`: the map from `α` to `β` that moves the measure
* `d`: the finite measure on `α`
* `f`: the integrand on the new outcomes, from `β` to `V`

The result is `expect (map p d) f = expect d fun a => f (p a)`. -/
theorem expect_map (p : α → β) (d : Meas K α) (f : β → V) :
    expect (map p d) f = expect d fun a => f (p a) :=
  Finsupp.sum_mapDomain_index (fun _ => zero_smul K _) fun _ _ _ => add_smul _ _ _

/-! ### Expectation is additive and homogeneous in the integrand; Fubini -/

/-- Additivity in the integrand: `E_d[f + g] = E_d[f] + E_d[g]`.

* `K`: the scalars
* `α`: the outcomes
* `V`: the values of the integrands
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `d`: the finite measure
* `f`, `g`: the two integrands, from `α` to `V`

The result is `expect d (f + g) = expect d f + expect d g` (pointwise sum). -/
theorem expect_add_fun (d : Meas K α) (f g : α → V) :
    expect d (fun a => f a + g a) = expect d f + expect d g := by
  simp only [expect, smul_add, Finsupp.sum_add]

/-- homogeneity, for every scalar action that commutes with that of `K` (in particular `K`
itself when `K` is commutative): `E_d[s • f] = s • E_d[f]`.

* `K`: the scalars of the measure
* `α`: the outcomes
* `V`: the values of the integrand
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `S`: the factors that act on the values
* `[Monoid S]`, `[DistribMulAction S V]`: `S` acts on `V`, distributing over addition
* `[SMulCommClass S K V]`: the actions of `S` and of `K` on `V` commute
* `d`: the finite measure
* `s`: the factor
* `f`: the integrand, from `α` to `V`

The result is `expect d (fun a => s • f a) = s • expect d f`. -/
theorem expect_smul_fun {S : Type} [Monoid S] [DistribMulAction S V] [SMulCommClass S K V]
    (d : Meas K α) (s : S) (f : α → V) : expect d (fun a => s • f a) = s • expect d f := by
  simp only [expect, Finsupp.smul_sum, smul_comm s]

/-- Fubini: the expectation of a composition is the iterated expectation,
`E_{d >>= k}[f] = E_{a ∼ d}[E_{k(a)}[f]]`.

* `K`: the scalars
* `α`, `β`: the outcomes of the first and of the second draw
* `V`: the values of the integrand
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `d`: the finite measure of the first draw
* `k`: the kernel of the second draw
* `f`: the integrand on the second outcomes, from `β` to `V`

The result is `expect (bind d k) f = expect d fun a => expect (k a) f`. -/
theorem expect_bind (d : Meas K α) (k : α → Meas K β) (f : β → V) :
    expect (bind d k) f = expect d fun a => expect (k a) f :=
  Finsupp.linearCombination_linearCombination K f k d

/-- expectation is additive in the measure: `E_{d + d'}[f] = E_d[f] + E_{d'}[f]`.

* `K`: the scalars
* `α`: the outcomes
* `V`: the values of the integrand
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `d`, `d'`: the two finite measures that are added
* `f`: the integrand, from `α` to `V`

The result is `expect (d + d') f = expect d f + expect d' f`. -/
theorem expect_add (d d' : Meas K α) (f : α → V) :
    expect (d + d') f = expect d f + expect d' f :=
  map_add (Finsupp.linearCombination K f) d d'

/-- expectation is homogeneous in the measure: `E_{c • d}[f] = c • E_d[f]`.

* `K`: the scalars
* `α`: the outcomes
* `V`: the values of the integrand
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `c`: the factor of the measure
* `d`: the finite measure
* `f`: the integrand, from `α` to `V`

The result is `expect (c • d) f = c • expect d f`. -/
theorem expect_smul (c : K) (d : Meas K α) (f : α → V) : expect (c • d) f = c • expect d f :=
  map_smul (Finsupp.linearCombination K f) c d

/-- The expectation under a reweighted measure is the expectation of the density times the
integrand: `E_{g · d}[f] = E_d[g • f]`.

* `K`: the scalars
* `α`: the outcomes
* `V`: the values of the integrand
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `g`: the density, a factor in `K` for each outcome
* `d`: the finite measure that is reweighted
* `f`: the integrand, from `α` to `V`

The result is `expect (reweight g d) f = expect d fun a => g a • f a`. -/
theorem expect_reweight (g : α → K) (d : Meas K α) (f : α → V) :
    expect (reweight g d) f = expect d fun a => g a • f a := by
  rw [reweight, expect_bind]
  congr 1
  funext a
  simp [expect, Finsupp.sum_single_index]

/-! ### Monad laws, as equations between measures -/

/-- First monad law: drawing from a point mass and then from `k` is drawing from `k a`.

* `K`: the scalars
* `α`, `β`: the outcomes of the first and of the second draw
* `[Semiring K]`: the scalars form a semiring
* `a`: the sure first outcome
* `k`: the kernel of the second draw

The result is `bind (pure a) k = k a`. -/
theorem pure_bind (a : α) (k : α → Meas K β) : bind (pure a) k = k a := expect_pure a k

/-- Second monad law: composing with the point masses changes nothing, `d >>= δ = d`.

* `K`: the scalars
* `α`: the outcomes
* `[Semiring K]`: the scalars form a semiring
* `d`: the finite measure

The result is `bind d pure = d`. -/
theorem bind_pure (d : Meas K α) : bind d pure = d := by
  simp [bind, pure, Finsupp.smul_single, Finsupp.sum_single]

/-- Third monad law (associativity; the Chapman–Kolmogorov equation for kernels):
`(d >>= k) >>= g = d >>= (a ↦ k(a) >>= g)`.

* `K`: the scalars
* `α`, `β`, `γ`: the outcomes of the first, second and third draws
* `[Semiring K]`: the scalars form a semiring
* `d`: the finite measure of the first draw
* `k`: the kernel from `α` to `β` of the second draw
* `g`: the kernel from `β` to `γ` of the third draw

The result is `bind (bind d k) g = bind d fun a => bind (k a) g`. -/
theorem bind_assoc (d : Meas K α) (k : α → Meas K β) (g : β → Meas K γ) :
    bind (bind d k) g = bind d fun a => bind (k a) g := expect_bind d k g

/-- Image measures compose: `g_* (f_* d) = (g ∘ f)_* d`.

* `K`: the scalars
* `α`, `β`, `γ`: the outcomes before, between and after the two maps
* `[Semiring K]`: the scalars form a semiring
* `f`: the first map, from `α` to `β`
* `g`: the second map, from `β` to `γ`
* `d`: the finite measure on `α`

The result is `map g (map f d) = map (g ∘ f) d`. -/
theorem map_map (f : α → β) (g : β → γ) (d : Meas K α) : map g (map f d) = map (g ∘ f) d :=
  (Finsupp.mapDomain_comp).symm

/-- the weight of a point under a composition: `(d >>= k)(b) = ∑_a d(a) k(a)(b)`.

* `K`: the scalars
* `α`, `β`: the outcomes of the first and of the second draw
* `[Semiring K]`: the scalars form a semiring
* `d`: the finite measure of the first draw
* `k`: the kernel of the second draw
* `b`: the second outcome whose weight is read

The result is `bind d k b = expect d fun a => k a b`. -/
theorem bind_apply (d : Meas K α) (k : α → Meas K β) (b : β) :
    bind d k b = expect d fun a => k a b := by
  simp [bind, expect, Finsupp.sum_apply]

/-- A point mass has total mass 1.

* `K`: the scalars
* `α`: the outcomes
* `[Semiring K]`: the scalars form a semiring
* `a`: the point that carries the mass

The result is `mass (pure a) = 1`. -/
theorem mass_pure (a : α) : mass (pure a : Meas K α) = 1 := by
  rw [mass_eq_expect, expect_pure]

/-- The total mass of a composition is the expected total mass of the kernel:
`(d >>= k)(β) = E_{a ∼ d}[k(a)(β)]`.

* `K`: the scalars
* `α`, `β`: the outcomes of the first and of the second draw
* `[Semiring K]`: the scalars form a semiring
* `d`: the finite measure of the first draw
* `k`: the kernel of the second draw

The result is `mass (bind d k) = expect d fun a => mass (k a)`. -/
theorem mass_bind (d : Meas K α) (k : α → Meas K β) :
    mass (bind d k) = expect d fun a => mass (k a) := by
  simp only [mass_eq_expect, expect_bind]

/-- An image measure has the same total mass: `(p_* d)(β) = d(α)`.

* `K`: the scalars
* `α`, `β`: the old and the new outcomes
* `[Semiring K]`: the scalars form a semiring
* `p`: the map from `α` to `β`
* `d`: the finite measure on `α`

The result is `mass (map p d) = mass d`. -/
theorem mass_map (p : α → β) (d : Meas K α) : mass (map p d) = mass d := by
  simp only [mass_eq_expect, expect_map]

end Semiring

/-! ### Laws as predicates (F8) -/

/-- non-negative weights (the form used by `StdSimplex.nonneg`): `d(a) ≥ 0` for every `a`,
that is `0 ≤ d` in the pointwise order of `α →₀ K` (`nonNeg_iff`).

* `K`: the scalars
* `α`: the outcomes
* `[Zero K]`: the 0 of the weights
* `[LE K]`: the order on the weights
* `d`: the finite measure

The result is the proposition that every weight of `d` is `≥ 0`. -/
def NonNeg [Zero K] [LE K] (d : Meas K α) : Prop := 0 ≤ d

/-- Non-negativity is pointwise (by definition).

* `K`: the scalars
* `α`: the outcomes
* `[Zero K]`: the 0 of the weights
* `[LE K]`: the order on the weights
* `d`: the finite measure

The result is `NonNeg d ↔ ∀ a, 0 ≤ d a`. -/
theorem nonNeg_iff [Zero K] [LE K] (d : Meas K α) : NonNeg d ↔ ∀ a, 0 ≤ d a := Iff.rfl

/-- a probability measure: non-negative weights with total mass 1, `d(a) ≥ 0` and
`∑_a d(a) = 1`.

* `K`: the scalars
* `α`: the outcomes
* `[Semiring K]`: the weights are added (for the mass)
* `[LE K]`: the order on the weights
* `d`: the finite measure

The result is the proposition `NonNeg d ∧ mass d = 1`. -/
def IsProb [Semiring K] [LE K] (d : Meas K α) : Prop := NonNeg d ∧ mass d = 1

/-- a sub-probability measure: non-negative weights with total mass at most 1, `d(a) ≥ 0`
and `∑_a d(a) ≤ 1` (the missing mass is that of killing or discounting).

* `K`: the scalars
* `α`: the outcomes
* `[Semiring K]`: the weights are added (for the mass)
* `[LE K]`: the order on the weights
* `d`: the finite measure

The result is the proposition `NonNeg d ∧ mass d ≤ 1`. -/
def IsSubProb [Semiring K] [LE K] (d : Meas K α) : Prop := NonNeg d ∧ mass d ≤ 1

section Order

variable [Semiring K] [PartialOrder K] [IsOrderedRing K]

/-- A point mass is a probability measure.

* `K`: the scalars
* `α`: the outcomes
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring
  (so `0 ≤ 1`)
* `a`: the point that carries the mass

The result is `IsProb (pure a)`. -/
theorem isProb_pure (a : α) : IsProb (pure a : Meas K α) := by
  refine ⟨(nonNeg_iff _).2 fun b => ?_, mass_pure a⟩
  classical
  rw [pure, Finsupp.single_apply]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

/-- composition preserves non-negativity; the kernel is read on the support only.

* `K`: the scalars
* `α`, `β`: the outcomes of the first and of the second draw
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring
  (products of non-negative weights are non-negative)
* `d`: the finite measure of the first draw
* `k`: the kernel of the second draw
* `hd`: `d` has non-negative weights
* `hk`: `k a` has non-negative weights for every `a` with nonzero weight under `d`

The result is `NonNeg (bind d k)`. -/
theorem NonNeg.bind {d : Meas K α} {k : α → Meas K β} (hd : NonNeg d)
    (hk : ∀ a ∈ d.support, NonNeg (k a)) : NonNeg (bind d k) := by
  refine (nonNeg_iff _).2 fun b => ?_
  rw [bind_apply, expect, Finsupp.sum]
  exact Finset.sum_nonneg fun a ha =>
    mul_nonneg ((nonNeg_iff d).1 hd a) ((nonNeg_iff _).1 (hk a ha) b)

/-- composition preserves the probability law: a probability distribution followed by a Markov
kernel is a probability distribution.

* `K`: the scalars
* `α`, `β`: the outcomes of the first and of the second draw
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring
* `d`: the finite measure of the first draw
* `k`: the kernel of the second draw
* `hd`: `d` is a probability measure
* `hk`: `k a` is a probability measure for every `a` with nonzero weight under `d`

The result is `IsProb (bind d k)`. -/
theorem IsProb.bind {d : Meas K α} {k : α → Meas K β} (hd : IsProb d)
    (hk : ∀ a ∈ d.support, IsProb (k a)) : IsProb (bind d k) := by
  refine ⟨hd.1.bind fun a ha => (hk a ha).1, ?_⟩
  rw [mass_bind, ← hd.2, mass_eq_expect]
  exact expect_congr fun a ha => (hk a ha).2

/-- composition preserves the sub-probability law (discounted and killed kernels).

* `K`: the scalars
* `α`, `β`: the outcomes of the first and of the second draw
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring
* `d`: the finite measure of the first draw
* `k`: the kernel of the second draw
* `hd`: `d` is a sub-probability measure
* `hk`: `k a` is a sub-probability measure for every `a` with nonzero weight under `d`

The result is `IsSubProb (bind d k)`. -/
theorem IsSubProb.bind {d : Meas K α} {k : α → Meas K β} (hd : IsSubProb d)
    (hk : ∀ a ∈ d.support, IsSubProb (k a)) : IsSubProb (bind d k) := by
  refine ⟨hd.1.bind fun a ha => (hk a ha).1, le_trans ?_ hd.2⟩
  rw [mass_bind, mass_eq_expect, expect, expect, Finsupp.sum, Finsupp.sum]
  exact Finset.sum_le_sum fun a ha =>
    mul_le_mul_of_nonneg_left (hk a ha).2 ((nonNeg_iff d).1 hd.1 a)

/-- the image of a probability measure is a probability measure.

* `K`: the scalars
* `α`, `β`: the old and the new outcomes
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring
* `d`: the finite measure on `α`
* `hd`: `d` is a probability measure
* `p`: the map from `α` to `β`

The result is `IsProb (map p d)`. -/
theorem IsProb.map {d : Meas K α} (hd : IsProb d) (p : α → β) : IsProb (map p d) := by
  rw [map_eq_bind]
  exact hd.bind fun a _ => isProb_pure (p a)

end Order

/-- expectation is monotone in the integrand for a non-negative measure (values in an ordered
module): `f ≤ g` on `supp d` gives `E_d[f] ≤ E_d[g]`.

* `K`: the scalars
* `α`: the outcomes
* `V`: the values of the integrands
* `[Semiring K]`, `[PartialOrder K]`: the scalars, ordered
* `[AddCommMonoid V]`, `[PartialOrder V]`, `[IsOrderedAddMonoid V]`: the values, an ordered
  additive monoid
* `[Module K V]`: `V` is a module over `K`
* `[PosSMulMono K V]`: a non-negative weight preserves the order: `0 ≤ c`, `v ≤ w` give
  `c • v ≤ c • w`
* `d`: the finite measure
* `hd`: `d` has non-negative weights
* `f`, `g`: the two integrands, from `α` to `V`
* `h`: `f a ≤ g a` for every `a` with nonzero weight under `d`

The result is `expect d f ≤ expect d g`. -/
theorem expect_mono [Semiring K] [PartialOrder K] [AddCommMonoid V] [PartialOrder V]
    [IsOrderedAddMonoid V] [Module K V] [PosSMulMono K V] {d : Meas K α} (hd : NonNeg d)
    {f g : α → V} (h : ∀ a ∈ d.support, f a ≤ g a) : expect d f ≤ expect d g :=
  Finset.sum_le_sum fun a ha => smul_le_smul_of_nonneg_left (h a ha) ((nonNeg_iff d).1 hd a)

/-- a non-negative measure gives a non-negative expectation of a function non-negative on its
support.

* `K`: the scalars
* `α`: the outcomes
* `V`: the values of the integrand
* `[Semiring K]`, `[PartialOrder K]`: the scalars, ordered
* `[AddCommMonoid V]`, `[PartialOrder V]`, `[IsOrderedAddMonoid V]`: the values, an ordered
  additive monoid
* `[Module K V]`: `V` is a module over `K`
* `[PosSMulMono K V]`: a non-negative weight preserves the order: `0 ≤ c`, `v ≤ w` give
  `c • v ≤ c • w`
* `d`: the finite measure
* `hd`: `d` has non-negative weights
* `f`: the integrand, from `α` to `V`
* `h`: `0 ≤ f a` for every `a` with nonzero weight under `d`

The result is `0 ≤ expect d f`. -/
theorem expect_nonneg [Semiring K] [PartialOrder K] [AddCommMonoid V] [PartialOrder V]
    [IsOrderedAddMonoid V] [Module K V] [PosSMulMono K V] {d : Meas K α} (hd : NonNeg d)
    {f : α → V} (h : ∀ a ∈ d.support, 0 ≤ f a) : 0 ≤ expect d f :=
  Finset.sum_nonneg fun a ha => smul_nonneg ((nonNeg_iff d).1 hd a) (h a ha)

/-- the expectation of a non-negative function is monotone in the measure; `K` need only be a
semiring, so the two sums are compared over the union of the supports.  Neither measure need be
non-negative.

* `K`: the scalars
* `α`: the outcomes
* `V`: the values of the integrand
* `[Semiring K]`, `[PartialOrder K]`: the scalars, ordered
* `[AddCommMonoid V]`, `[PartialOrder V]`, `[IsOrderedAddMonoid V]`: the values, an ordered
  additive monoid
* `[Module K V]`: `V` is a module over `K`
* `[SMulPosMono K V]`: a non-negative value preserves the order of weights: `0 ≤ v`, `c ≤ c'`
  give `c • v ≤ c' • v`
* `d`, `d'`: the smaller and the larger finite measure
* `h`: `d ≤ d'`, weight by weight
* `f`: the integrand, from `α` to `V`
* `hf`: `0 ≤ f a` for every outcome `a`

The result is `expect d f ≤ expect d' f`. -/
theorem expect_mono_measure [Semiring K] [PartialOrder K] [AddCommMonoid V] [PartialOrder V]
    [IsOrderedAddMonoid V] [Module K V] [SMulPosMono K V] {d d' : Meas K α} (h : d ≤ d')
    {f : α → V} (hf : ∀ a, 0 ≤ f a) : expect d f ≤ expect d' f := by
  classical
  unfold expect
  rw [Finsupp.sum_of_support_subset d Finset.subset_union_left _ fun a _ => zero_smul K (f a),
    Finsupp.sum_of_support_subset d' Finset.subset_union_right _ fun a _ => zero_smul K (f a)]
  exact Finset.sum_le_sum fun a _ => smul_le_smul_of_nonneg_right (h a) (hf a)

/-! ### Change of scalars -/

section Transfer

variable [Semiring K] [Semiring L]

/-- map all weights by a ring homomorphism: the measure `∑_a φ(d(a)) δ_a` over the scalars `L`
(for example from ℚ to ℝ).

* `K`: the old scalars
* `L`: the new scalars
* `α`: the outcomes
* `[Semiring K]`, `[Semiring L]`: both scalar types are semirings
* `φ`: the ring homomorphism from `K` to `L` applied to each weight
* `d`: the finite measure with weights in `K`

The result is a finite measure on `α` with weights in `L`. -/
def mapK (φ : K →+* L) (d : Meas K α) : Meas L α := Finsupp.mapRange φ (map_zero φ) d

/-- The weight of a point after the change of scalars is the image of its weight.

* `K`, `L`: the old and the new scalars
* `α`: the outcomes
* `[Semiring K]`, `[Semiring L]`: both scalar types are semirings
* `φ`: the ring homomorphism from `K` to `L`
* `d`: the finite measure with weights in `K`
* `a`: the outcome whose weight is read

The result is `mapK φ d a = φ (d a)`. -/
@[simp] theorem mapK_apply (φ : K →+* L) (d : Meas K α) (a : α) : mapK φ d a = φ (d a) := rfl

/-- expectation commutes with a change of scalars along a semilinear map:
`E_{φ_* d}[ψ ∘ f] = ψ(E_d[f])`.

* `K`, `L`: the old and the new scalars
* `α`: the outcomes
* `V`, `W`: the old and the new values of the integrand
* `[Semiring K]`, `[Semiring L]`: both scalar types are semirings
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `[AddCommMonoid W]`, `[Module L W]`: `W` is a module over `L`
* `φ`: the ring homomorphism from `K` to `L` applied to the weights
* `ψ`: the map from `V` to `W`, semilinear along `φ` (`ψ (c • v) = φ c • ψ v`)
* `d`: the finite measure with weights in `K`
* `f`: the integrand, from `α` to `V`

The result is `expect (mapK φ d) (ψ ∘ f) = ψ (expect d f)`. -/
theorem expect_mapK [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module L W] (φ : K →+* L)
    (ψ : V →ₛₗ[φ] W) (d : Meas K α) (f : α → V) :
    expect (mapK φ d) (fun a => ψ (f a)) = ψ (expect d f) := by
  unfold expect mapK
  rw [Finsupp.sum_mapRange_index (fun a => zero_smul L (ψ (f a))), map_finsuppSum]
  simp

/-- the scalar case: `E_{φ_* d}[φ ∘ f] = φ(E_d[f])`.

* `K`, `L`: the old and the new scalars
* `α`: the outcomes
* `[Semiring K]`, `[Semiring L]`: both scalar types are semirings
* `φ`: the ring homomorphism from `K` to `L`
* `d`: the finite measure with weights in `K`
* `f`: the integrand, from `α` to `K`

The result is `expect (mapK φ d) (φ ∘ f) = φ (expect d f)`. -/
theorem expect_mapK_scalar (φ : K →+* L) (d : Meas K α) (f : α → K) :
    expect (mapK φ d) (fun a => φ (f a)) = φ (expect d f) :=
  expect_mapK φ φ.toSemilinearMap d f

/-- The total mass after a change of scalars is the image of the total mass.

* `K`, `L`: the old and the new scalars
* `α`: the outcomes
* `[Semiring K]`, `[Semiring L]`: both scalar types are semirings
* `φ`: the ring homomorphism from `K` to `L`
* `d`: the finite measure with weights in `K`

The result is `mass (mapK φ d) = φ (mass d)`. -/
theorem mass_mapK (φ : K →+* L) (d : Meas K α) : mass (mapK φ d) = φ (mass d) := by
  rw [mass, mapK, Finsupp.sum_mapRange_index (fun _ => rfl), mass, map_finsuppSum]

/-- A change of scalars commutes with composition.

* `K`, `L`: the old and the new scalars
* `α`, `β`: the outcomes of the first and of the second draw
* `[Semiring K]`, `[Semiring L]`: both scalar types are semirings
* `φ`: the ring homomorphism from `K` to `L`
* `d`: the finite measure of the first draw, weights in `K`
* `k`: the kernel of the second draw, weights in `K`

The result is `mapK φ (bind d k) = bind (mapK φ d) fun a => mapK φ (k a)`. -/
theorem mapK_bind (φ : K →+* L) (d : Meas K α) (k : α → Meas K β) :
    mapK φ (bind d k) = bind (mapK φ d) fun a => mapK φ (k a) := by
  ext b
  rw [mapK_apply, bind_apply, bind_apply, ← expect_mapK_scalar]
  rfl

end Transfer

/-- **Transfer lemma for the laws**: the probability law is preserved and reflected by a strictly
monotone ring homomorphism (for example `ℚ → ℝ`).

* `K`, `L`: the old and the new scalars
* `α`: the outcomes
* `[Semiring K]`, `[LinearOrder K]`: `K` is a linearly ordered semiring
* `[Semiring L]`, `[PartialOrder L]`: `L` is a partially ordered semiring
* `φ`: the ring homomorphism from `K` to `L`
* `hφ`: `φ` is strictly monotone
* `d`: the finite measure with weights in `K`

The result is `IsProb (mapK φ d) ↔ IsProb d`. -/
theorem isProb_mapK_iff [Semiring K] [LinearOrder K] [Semiring L] [PartialOrder L]
    (φ : K →+* L) (hφ : StrictMono φ) (d : Meas K α) : IsProb (mapK φ d) ↔ IsProb d := by
  have h0 : ∀ w : K, 0 ≤ φ w ↔ 0 ≤ w := fun w => by rw [← map_zero φ]; exact hφ.le_iff_le
  have h1 : mass (mapK φ d) = 1 ↔ mass d = 1 := by
    rw [mass_mapK, ← map_one φ]; exact hφ.injective.eq_iff
  exact and_congr (forall_congr' fun a => h0 (d a)) h1

end

end Meas

end SafeAgents

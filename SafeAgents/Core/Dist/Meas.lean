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

/-- a finite measure: a finitely supported weight function -/
abbrev Meas (K α : Type) [Zero K] : Type := α →₀ K

/-- a finite kernel -/
abbrev Kern (K α β : Type) [Zero K] : Type := α → Meas K β

namespace Meas

variable {K L α β γ V W : Type}

noncomputable section

section Semiring

variable [Semiring K] [AddCommMonoid V] [Module K V]

/-- the point mass -/
def pure (a : α) : Meas K α := Finsupp.single a 1

/-- the image measure -/
def map (f : α → β) (d : Meas K α) : Meas K β := Finsupp.mapDomain f d

/-- module-valued expectation `∑ a, d a • f a` (C14) -/
def expect (d : Meas K α) (f : α → V) : V := d.sum fun a w => w • f a

/-- composition: draw `a` from `d`, then draw from `k a` -/
def bind (d : Meas K α) (k : α → Meas K β) : Meas K β := d.sum fun a w => w • k a

/-- total mass (the form used by `StdSimplex.total`) -/
def mass (d : Meas K α) : K := d.sum fun _ w => w

/-- multiply the weight of every point `a` by `g a` (a density; discounting and killing) -/
def reweight (g : α → K) (d : Meas K α) : Meas K α := bind d fun a => Finsupp.single a (g a)

theorem expect_eq_linearCombination (d : Meas K α) (f : α → V) :
    expect d f = Finsupp.linearCombination K f d := rfl

theorem bind_eq_expect (d : Meas K α) (k : α → Meas K β) : bind d k = expect d k := rfl

theorem map_eq_bind (f : α → β) (d : Meas K α) : map f d = bind d fun a => pure (f a) := by
  simp [map, bind, pure, Finsupp.mapDomain, Finsupp.smul_single]

theorem mass_eq_expect (d : Meas K α) : mass d = expect d fun _ => (1 : K) := by
  simp [mass, expect]

@[simp] theorem expect_pure (a : α) (f : α → V) : expect (pure a : Meas K α) f = f a := by
  simp [expect, pure, Finsupp.sum_single_index]

@[simp] theorem expect_zero (f : α → V) : expect (0 : Meas K α) f = 0 := Finsupp.sum_zero_index

/-- the expectation reads the integrand on the support only -/
theorem expect_congr {d : Meas K α} {f g : α → V} (h : ∀ a ∈ d.support, f a = g a) :
    expect d f = expect d g :=
  Finsupp.sum_congr fun a ha => by rw [h a ha]

theorem expect_map (p : α → β) (d : Meas K α) (f : β → V) :
    expect (map p d) f = expect d fun a => f (p a) :=
  Finsupp.sum_mapDomain_index (fun _ => zero_smul K _) fun _ _ _ => add_smul _ _ _

/-! ### Expectation is additive and homogeneous in the integrand; Fubini -/

theorem expect_add_fun (d : Meas K α) (f g : α → V) :
    expect d (fun a => f a + g a) = expect d f + expect d g := by
  simp only [expect, smul_add, Finsupp.sum_add]

/-- homogeneity, for every scalar action that commutes with that of `K` (in particular `K`
itself when `K` is commutative) -/
theorem expect_smul_fun {S : Type} [Monoid S] [DistribMulAction S V] [SMulCommClass S K V]
    (d : Meas K α) (s : S) (f : α → V) : expect d (fun a => s • f a) = s • expect d f := by
  simp only [expect, Finsupp.smul_sum, smul_comm s]

/-- Fubini: the expectation of a composition is the iterated expectation -/
theorem expect_bind (d : Meas K α) (k : α → Meas K β) (f : β → V) :
    expect (bind d k) f = expect d fun a => expect (k a) f :=
  Finsupp.linearCombination_linearCombination K f k d

/-- expectation is additive in the measure -/
theorem expect_add (d d' : Meas K α) (f : α → V) :
    expect (d + d') f = expect d f + expect d' f :=
  map_add (Finsupp.linearCombination K f) d d'

/-- expectation is homogeneous in the measure -/
theorem expect_smul (c : K) (d : Meas K α) (f : α → V) : expect (c • d) f = c • expect d f :=
  map_smul (Finsupp.linearCombination K f) c d

theorem expect_reweight (g : α → K) (d : Meas K α) (f : α → V) :
    expect (reweight g d) f = expect d fun a => g a • f a := by
  rw [reweight, expect_bind]
  congr 1
  funext a
  simp [expect, Finsupp.sum_single_index]

/-! ### Monad laws, as equations between measures -/

theorem pure_bind (a : α) (k : α → Meas K β) : bind (pure a) k = k a := expect_pure a k

theorem bind_pure (d : Meas K α) : bind d pure = d := by
  simp [bind, pure, Finsupp.smul_single, Finsupp.sum_single]

theorem bind_assoc (d : Meas K α) (k : α → Meas K β) (g : β → Meas K γ) :
    bind (bind d k) g = bind d fun a => bind (k a) g := expect_bind d k g

theorem map_map (f : α → β) (g : β → γ) (d : Meas K α) : map g (map f d) = map (g ∘ f) d :=
  (Finsupp.mapDomain_comp).symm

/-- the weight of a point under a composition -/
theorem bind_apply (d : Meas K α) (k : α → Meas K β) (b : β) :
    bind d k b = expect d fun a => k a b := by
  simp [bind, expect, Finsupp.sum_apply]

theorem mass_pure (a : α) : mass (pure a : Meas K α) = 1 := by
  rw [mass_eq_expect, expect_pure]

theorem mass_bind (d : Meas K α) (k : α → Meas K β) :
    mass (bind d k) = expect d fun a => mass (k a) := by
  simp only [mass_eq_expect, expect_bind]

theorem mass_map (p : α → β) (d : Meas K α) : mass (map p d) = mass d := by
  simp only [mass_eq_expect, expect_map]

end Semiring

/-! ### Laws as predicates (F8) -/

/-- non-negative weights (the form used by `StdSimplex.nonneg`) -/
def NonNeg [Zero K] [LE K] (d : Meas K α) : Prop := 0 ≤ d

theorem nonNeg_iff [Zero K] [LE K] (d : Meas K α) : NonNeg d ↔ ∀ a, 0 ≤ d a := Iff.rfl

/-- a probability measure -/
def IsProb [Semiring K] [LE K] (d : Meas K α) : Prop := NonNeg d ∧ mass d = 1

/-- a sub-probability measure -/
def IsSubProb [Semiring K] [LE K] (d : Meas K α) : Prop := NonNeg d ∧ mass d ≤ 1

section Order

variable [Semiring K] [PartialOrder K] [IsOrderedRing K]

theorem isProb_pure (a : α) : IsProb (pure a : Meas K α) := by
  refine ⟨(nonNeg_iff _).2 fun b => ?_, mass_pure a⟩
  classical
  rw [pure, Finsupp.single_apply]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

/-- composition preserves non-negativity; the kernel is read on the support only -/
theorem NonNeg.bind {d : Meas K α} {k : α → Meas K β} (hd : NonNeg d)
    (hk : ∀ a ∈ d.support, NonNeg (k a)) : NonNeg (bind d k) := by
  refine (nonNeg_iff _).2 fun b => ?_
  rw [bind_apply, expect, Finsupp.sum]
  exact Finset.sum_nonneg fun a ha =>
    mul_nonneg ((nonNeg_iff d).1 hd a) ((nonNeg_iff _).1 (hk a ha) b)

/-- composition preserves the probability law -/
theorem IsProb.bind {d : Meas K α} {k : α → Meas K β} (hd : IsProb d)
    (hk : ∀ a ∈ d.support, IsProb (k a)) : IsProb (bind d k) := by
  refine ⟨hd.1.bind fun a ha => (hk a ha).1, ?_⟩
  rw [mass_bind, ← hd.2, mass_eq_expect]
  exact expect_congr fun a ha => (hk a ha).2

/-- composition preserves the sub-probability law (discounted and killed kernels) -/
theorem IsSubProb.bind {d : Meas K α} {k : α → Meas K β} (hd : IsSubProb d)
    (hk : ∀ a ∈ d.support, IsSubProb (k a)) : IsSubProb (bind d k) := by
  refine ⟨hd.1.bind fun a ha => (hk a ha).1, le_trans ?_ hd.2⟩
  rw [mass_bind, mass_eq_expect, expect, expect, Finsupp.sum, Finsupp.sum]
  exact Finset.sum_le_sum fun a ha =>
    mul_le_mul_of_nonneg_left (hk a ha).2 ((nonNeg_iff d).1 hd.1 a)

/-- the image of a probability measure is a probability measure -/
theorem IsProb.map {d : Meas K α} (hd : IsProb d) (p : α → β) : IsProb (map p d) := by
  rw [map_eq_bind]
  exact hd.bind fun a _ => isProb_pure (p a)

end Order

/-- expectation is monotone in the integrand for a non-negative measure (values in an ordered
module) -/
theorem expect_mono [Semiring K] [PartialOrder K] [AddCommMonoid V] [PartialOrder V]
    [IsOrderedAddMonoid V] [Module K V] [PosSMulMono K V] {d : Meas K α} (hd : NonNeg d)
    {f g : α → V} (h : ∀ a ∈ d.support, f a ≤ g a) : expect d f ≤ expect d g :=
  Finset.sum_le_sum fun a ha => smul_le_smul_of_nonneg_left (h a ha) ((nonNeg_iff d).1 hd a)

/-- a non-negative measure gives a non-negative expectation of a function non-negative on its
support -/
theorem expect_nonneg [Semiring K] [PartialOrder K] [AddCommMonoid V] [PartialOrder V]
    [IsOrderedAddMonoid V] [Module K V] [PosSMulMono K V] {d : Meas K α} (hd : NonNeg d)
    {f : α → V} (h : ∀ a ∈ d.support, 0 ≤ f a) : 0 ≤ expect d f :=
  Finset.sum_nonneg fun a ha => smul_nonneg ((nonNeg_iff d).1 hd a) (h a ha)

/-- the expectation of a non-negative function is monotone in the measure; `K` need only be a
semiring, so the two sums are compared over the union of the supports -/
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

/-- map all weights by a ring homomorphism -/
def mapK (φ : K →+* L) (d : Meas K α) : Meas L α := Finsupp.mapRange φ (map_zero φ) d

@[simp] theorem mapK_apply (φ : K →+* L) (d : Meas K α) (a : α) : mapK φ d a = φ (d a) := rfl

/-- expectation commutes with a change of scalars along a semilinear map -/
theorem expect_mapK [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module L W] (φ : K →+* L)
    (ψ : V →ₛₗ[φ] W) (d : Meas K α) (f : α → V) :
    expect (mapK φ d) (fun a => ψ (f a)) = ψ (expect d f) := by
  unfold expect mapK
  rw [Finsupp.sum_mapRange_index (fun a => zero_smul L (ψ (f a))), map_finsuppSum]
  simp

/-- the scalar case -/
theorem expect_mapK_scalar (φ : K →+* L) (d : Meas K α) (f : α → K) :
    expect (mapK φ d) (fun a => φ (f a)) = φ (expect d f) :=
  expect_mapK φ φ.toSemilinearMap d f

theorem mass_mapK (φ : K →+* L) (d : Meas K α) : mass (mapK φ d) = φ (mass d) := by
  rw [mass, mapK, Finsupp.sum_mapRange_index (fun _ => rfl), mass, map_finsuppSum]

theorem mapK_bind (φ : K →+* L) (d : Meas K α) (k : α → Meas K β) :
    mapK φ (bind d k) = bind (mapK φ d) fun a => mapK φ (k a) := by
  ext b
  rw [mapK_apply, bind_apply, bind_apply, ← expect_mapK_scalar]
  rfl

end Transfer

/-- **Transfer lemma for the laws**: the probability law is preserved and reflected by a strictly
monotone ring homomorphism -/
theorem isProb_mapK_iff [Semiring K] [LinearOrder K] [Semiring L] [PartialOrder L]
    (φ : K →+* L) (hφ : StrictMono φ) (d : Meas K α) : IsProb (mapK φ d) ↔ IsProb d := by
  have h0 : ∀ w : K, 0 ≤ φ w ↔ 0 ≤ w := fun w => by rw [← map_zero φ]; exact hφ.le_iff_le
  have h1 : mass (mapK φ d) = 1 ↔ mass d = 1 := by
    rw [mass_mapK, ← map_one φ]; exact hφ.injective.eq_iff
  exact and_congr (forall_congr' fun a => h0 (d a)) h1

end

end Meas

end SafeAgents

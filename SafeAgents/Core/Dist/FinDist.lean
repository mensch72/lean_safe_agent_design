import SafeAgents.Core.Dist.Meas

/-!
# Weighted lists: the data and computing form of finite measures (choice L1)

`FinDist K α` is a finite list of weighted points.  It is what the fields of a model hold (C35:
explicit finite supports, no `Fintype`, nothing is enumerated) and what the kernel evaluates: the
cost of an operation is the number of listed points.  The listed order is the ordered data that
the tree view needs (C15, C16).

It is **not** the reference.  Two lists can denote the same measure (`[(a, 1/2), (a, 1/2)]` and
`[(a, 1)]`).  The reference is `Meas K α = α →₀ K` (`SafeAgents/Core/Dist/Meas.lean`), and

* `FinDist.toFinsupp : FinDist K α → Meas K α` is the denotation;
* every operation has one agreement lemma `toFinsupp (op d) = Meas.op (toFinsupp d)`
  (`toFinsupp_pure`, `_bind`, `_map`, `_reweight`, `_filter`, `_add`, `_mapK`), and
  `expect_toFinsupp`, `mass_toFinsupp` say that expectation and mass are those of the denotation;
* statements about measures and kernels are equations between denotations, never between lists;
  `equivB` decides such an equation on the listed points (`equivB_iff`).

Laws of the data are entry-level and checkable (`NonNeg`, `IsProb`, `IsSubProb`, each with a
Boolean checker and an agreement lemma).  They imply the laws of the denotation
(`IsProb.toFinsupp`); the converse fails when listed weights of opposite sign cancel.
`Charges d a` (`a` is listed with a non-zero weight) is the '≠ 0' proposition behind the
computable `support`; for non-negative weights it is the support of the denotation
(`mem_support_toFinsupp_iff`).
-/

namespace SafeAgents

/-- A complete enumeration of a type, in a fixed order and without repetitions (as Mathlib's
`FinEnum`, but a plain list, so that the kernel evaluates checks over it).  Only Boolean checkers
ask for it; no definition of the theory does.  Mathematically a listing `α = {a₁, …, aₙ}` of a
finite type with the `aᵢ` distinct.

* `α`: the type that is enumerated

An instance is the list `elems` with the two facts below. -/
class Enum (α : Type) where
  /-- all elements, in a fixed order -/
  elems : List α
  /-- the enumeration is complete -/
  complete : ∀ a, a ∈ elems
  /-- no element is listed twice, so sums over `elems` do not depend on the instance -/
  nodup : elems.Nodup

/-- A property holds for every listed element iff it holds for every element.

* `α`: the enumerated type
* `[Enum α]`: its enumeration
* `p`: the property of the elements of `α`

The result is `(∀ a ∈ elems, p a) ↔ ∀ a, p a`. -/
theorem Enum.forall_mem {α : Type} [Enum α] {p : α → Prop} :
    (∀ a ∈ (Enum.elems : List α), p a) ↔ ∀ a, p a :=
  ⟨fun h a => h a (Enum.complete a), fun h a _ => h a⟩

/-- The enumeration `[()]` of `Unit`. -/
instance : Enum Unit := ⟨[()], fun _ => List.mem_singleton.2 rfl, List.nodup_singleton _⟩

/-- The enumeration `[false, true]` of `Bool`. -/
instance : Enum Bool := ⟨[false, true], fun b => by cases b <;> decide, by decide⟩

/-- The enumeration `[0, 1, …, n - 1]` of `Fin n` (`List.finRange`).

* `n`: the number of elements -/
instance (n : ℕ) : Enum (Fin n) := ⟨List.finRange n, List.mem_finRange, List.nodup_finRange n⟩

/-- The enumeration of a product, in lexicographic order (`List.product`).

* `α`, `β`: the two factors
* `[Enum α]`, `[Enum β]`: their enumerations -/
instance {α β : Type} [Enum α] [Enum β] : Enum (α × β) :=
  ⟨(Enum.elems : List α).product Enum.elems,
    fun p => List.mem_product.2 ⟨Enum.complete p.1, Enum.complete p.2⟩,
    Enum.nodup.product Enum.nodup⟩

/-- every `FinEnum` of Mathlib is an `Enum` (not an instance: the two classes would give two
enumerations of `Bool` and `Fin n`)

* `α`: the type
* `[FinEnum α]`: Mathlib's enumeration of it

The result is the enumeration `FinEnum.toList α`. -/
@[reducible] def Enum.ofFinEnum (α : Type) [FinEnum α] : Enum α :=
  ⟨FinEnum.toList α, FinEnum.mem_toList, FinEnum.nodup_toList⟩

/-- A finite weighted list of points of `α` with weights in `K`: the list
`[(a₁, w₁), …, (aₙ, wₙ)]`, which denotes the finite measure `∑ᵢ wᵢ δ_{aᵢ}` (`toFinsupp`).  A
point may be listed several times (its weights then add up) and with weight 0.

* `K`: the scalars, the type of the weights (as in `Meas`)
* `α`: the points, the outcomes

The result is the type of such lists; `FinDist.mk` makes one from its `entries`. -/
@[ext] structure FinDist (K : Type) (α : Type) where
  /-- the listed points with their weights, in a fixed order -/
  entries : List (α × K)

/-- A finite kernel given by data: one weighted list per source point, the data form of
`Kern K α β` (`FinKernel.toKern`).

* `K`: the scalars, the type of the weights
* `α`: the source points (for example the current state)
* `β`: the outcomes (for example the next state)

The result is the type of the functions `α → FinDist K β`. -/
abbrev FinKernel (K : Type) (α β : Type) : Type := α → FinDist K β

namespace FinDist

variable {K L α β γ V W : Type}

/-! ### Operations -/

/-- the zero measure (no listed point): the empty list, denoting `0`.

* `K`: the scalars
* `α`: the points

The result is the weighted list `[]`. -/
def zero : FinDist K α := ⟨[]⟩

/-- the point mass at `a`: the list `[(a, 1)]`, denoting `δ_a`.

* `K`: the scalars
* `α`: the points
* `[One K]`: the weight 1
* `a`: the point that gets all the weight

The result is a weighted list on `α`. -/
def pure [One K] (a : α) : FinDist K α := ⟨[(a, 1)]⟩

/-- sequential composition: draw `a` from `d`, then draw from `f a`; weights multiply.  For each
entry `(a, w)` of `d` and each entry `(b, v)` of `f a`, in this order, the entry `(b, w * v)`;
it denotes `∑_a d(a) • f(a)` (`toFinsupp_bind`).

* `K`: the scalars
* `α`, `β`: the points of the first and of the second draw
* `[Mul K]`: weights are multiplied
* `d`: the weighted list of the first draw
* `f`: the kernel given by data (`FinKernel K α β`) of the second draw

The result is a weighted list on `β`. -/
def bind [Mul K] (d : FinDist K α) (f : α → FinDist K β) : FinDist K β :=
  ⟨d.entries.flatMap fun p => (f p.1).entries.map fun q => (q.1, p.2 * q.2)⟩

/-- the image under a function: each entry `(a, w)` becomes `(f a, w)`; it denotes the image
measure `f_* d`.

* `K`: the scalars
* `α`, `β`: the old and the new points
* `f`: the map from `α` to `β`
* `d`: the weighted list that is moved

The result is a weighted list on `β`. -/
def map (f : α → β) (d : FinDist K α) : FinDist K β :=
  ⟨d.entries.map fun p => (f p.1, p.2)⟩

/-- multiply the weight of every listed point `a` by `g a` (a density; used for discounting and
killing): each entry `(a, w)` becomes `(a, w * g a)`.

* `K`: the scalars
* `α`: the points
* `[Mul K]`: weights are multiplied
* `g`: the density, the factor `g a` for each point
* `d`: the weighted list that is reweighted

The result is a weighted list on `α`. -/
def reweight [Mul K] (g : α → K) (d : FinDist K α) : FinDist K α :=
  ⟨d.entries.map fun p => (p.1, p.2 * g p.1)⟩

/-- keep the listed points that satisfy `p`: it denotes the restriction of `d` to the set
`{a | p a}`.

* `K`: the scalars
* `α`: the points
* `p`: the test on the points, as a Boolean function
* `d`: the weighted list

The result is the sublist of the entries of `d` whose point passes `p`. -/
def filter (p : α → Bool) (d : FinDist K α) : FinDist K α :=
  ⟨d.entries.filter fun q => p q.1⟩

/-- the sum of two measures: the concatenation of the two lists, denoting `d + d'`.

* `K`: the scalars
* `α`: the points
* `d`, `d'`: the two weighted lists

The result is the list of the entries of `d` followed by those of `d'`. -/
def add (d d' : FinDist K α) : FinDist K α := ⟨d.entries ++ d'.entries⟩

/-- the weighted list of a weight function on a list of points: `[(a, f a) | a ∈ xs]`, denoting
`∑_{a ∈ xs} f(a) δ_a` (a point listed twice in `xs` counts twice).

* `K`: the scalars
* `α`: the points
* `xs`: the points to list, in order
* `f`: the weight of each point

The result is a weighted list on `α`. -/
def ofFn (xs : List α) (f : α → K) : FinDist K α := ⟨xs.map fun a => (a, f a)⟩

/-- change of scalars along `φ`: each entry `(a, w)` becomes `(a, φ w)`.

* `K`: the old scalars
* `L`: the new scalars
* `α`: the points
* `φ`: the function applied to each weight (any function; the agreement lemma
  `toFinsupp_mapK` asks for a ring homomorphism)
* `d`: the weighted list with weights in `K`

The result is a weighted list on `α` with weights in `L`. -/
def mapK (φ : K → L) (d : FinDist K α) : FinDist L α :=
  ⟨d.entries.map fun p => (p.1, φ p.2)⟩

/-- the total mass: the sum `∑ᵢ wᵢ` of the listed weights.

* `K`: the scalars
* `α`: the points
* `[AddMonoid K]`: weights are added
* `d`: the weighted list

The result is an element of `K`. -/
def mass [AddMonoid K] (d : FinDist K α) : K := (d.entries.map Prod.snd).sum

/-- module-valued expectation `∑ a, d a • f a` (C14): the sum `∑ᵢ wᵢ • f(aᵢ)` over the
entries; it is the expectation of the denotation (`expect_toFinsupp`).

* `K`: the scalars
* `α`: the points
* `V`: the values of the integrand
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `d`: the weighted list
* `f`: the integrand, from `α` to `V`

The result is the weighted sum, an element of `V`. -/
def expect [Semiring K] [AddCommMonoid V] [Module K V] (d : FinDist K α) (f : α → V) : V :=
  (d.entries.map fun p => p.2 • f p.1).sum

/-- the total weight of the point `a`, computed (the denotation at `a`: `toFinsupp_apply`): the
sum of the weights of the entries of `d` at `a`.

* `K`: the scalars
* `α`: the points
* `[DecidableEq α]`: points are compared, to find the entries at `a`
* `[AddMonoid K]`: weights are added
* `d`: the weighted list
* `a`: the point

The result is an element of `K`. -/
def weight [DecidableEq α] [AddMonoid K] (d : FinDist K α) (a : α) : K :=
  ((d.entries.filter fun p => p.1 = a).map Prod.snd).sum

/-- the listed points, in order, with repetitions and with the points of weight 0.

* `K`: the scalars
* `α`: the points
* `d`: the weighted list

The result is a list of points. -/
def points (d : FinDist K α) : List α := d.entries.map Prod.fst

/-- `a` is listed with a non-zero weight.  This is the '≠ 0' proposition in which the laws of a
model are stated; it needs no decidable equality.  It says that some entry `(a, w)` of `d` has
`w ≠ 0` (other entries at `a` may cancel it in the denotation).

* `K`: the scalars
* `α`: the points
* `[Zero K]`: the weight 0
* `d`: the weighted list
* `a`: the point

The result is the proposition `∃ w, (a, w) ∈ d.entries ∧ w ≠ 0`. -/
def Charges [Zero K] (d : FinDist K α) (a : α) : Prop := ∃ w, (a, w) ∈ d.entries ∧ w ≠ 0

/-- the computable support: the listed points of non-zero weight, in listed order (C15, C26),
with repetitions; `a ∈ d.support ↔ d.Charges a` (`mem_support_iff`).

* `K`: the scalars
* `α`: the points
* `[Zero K]`: the weight 0
* `[DecidableEq K]`: weights are compared with 0
* `d`: the weighted list

The result is a list of points. -/
def support [Zero K] [DecidableEq K] (d : FinDist K α) : List α :=
  (d.entries.filter fun p => p.2 ≠ 0).map Prod.fst

/-- the canonical form: each point of the support once, with its total weight, in the order of
`List.dedup` (which keeps the *last* occurrence of each point).  This is what the tree view
lists.  The total weight of a listed point can be 0, when its listed weights cancel.

* `K`: the scalars
* `α`: the points
* `[DecidableEq α]`: points are compared, to merge their entries
* `[AddMonoid K]`: weights are added
* `[DecidableEq K]`: weights are compared with 0
* `d`: the weighted list

The result is a weighted list denoting the same measure (`toFinsupp_normal`). -/
def normal [DecidableEq α] [AddMonoid K] [DecidableEq K] (d : FinDist K α) : FinDist K α :=
  ⟨d.support.dedup.map fun a => (a, d.weight a)⟩

/-! ### Laws of the data, with Boolean checkers (F8, L7) -/

/-- all listed weights are non-negative: `0 ≤ w` for every entry `(a, w)`.

* `K`: the scalars
* `α`: the points
* `[Zero K]`, `[LE K]`: the weight 0 and the order on weights
* `d`: the weighted list

The result is a proposition. -/
def NonNeg [Zero K] [LE K] (d : FinDist K α) : Prop := ∀ p ∈ d.entries, 0 ≤ p.2

/-- a probability distribution: non-negative listed weights of total mass one.

* `K`: the scalars
* `α`: the points
* `[AddMonoid K]`, `[One K]`, `[LE K]`: weights are added, compared, and the mass with 1
* `d`: the weighted list

The result is the proposition `d.NonNeg ∧ d.mass = 1`. -/
def IsProb [AddMonoid K] [One K] [LE K] (d : FinDist K α) : Prop := d.NonNeg ∧ d.mass = 1

/-- a sub-probability distribution: non-negative listed weights of total mass at most one.

* `K`: the scalars
* `α`: the points
* `[AddMonoid K]`, `[One K]`, `[LE K]`: weights are added, compared, and the mass with 1
* `d`: the weighted list

The result is the proposition `d.NonNeg ∧ d.mass ≤ 1`. -/
def IsSubProb [AddMonoid K] [One K] [LE K] (d : FinDist K α) : Prop := d.NonNeg ∧ d.mass ≤ 1

/-- Boolean checker for `NonNeg`.

* `K`: the scalars
* `α`: the points
* `[Zero K]`, `[LinearOrder K]`: the weight 0 and a decidable order on weights
* `d`: the weighted list

The result is `true` iff every listed weight is `≥ 0` (`nonNegB_iff`). -/
def nonNegB [Zero K] [LinearOrder K] (d : FinDist K α) : Bool :=
  d.entries.all fun p => decide (0 ≤ p.2)

/-- Boolean checker for `IsProb`.

* `K`: the scalars
* `α`: the points
* `[AddMonoid K]`, `[One K]`, `[LinearOrder K]`: weights are added and decidably compared
* `d`: the weighted list

The result is `true` iff `d` is a probability distribution (`isProbB_iff`). -/
def isProbB [AddMonoid K] [One K] [LinearOrder K] (d : FinDist K α) : Bool :=
  d.nonNegB && decide (d.mass = 1)

/-- Boolean checker for `IsSubProb`.

* `K`: the scalars
* `α`: the points
* `[AddMonoid K]`, `[One K]`, `[LinearOrder K]`: weights are added and decidably compared
* `d`: the weighted list

The result is `true` iff `d` is a sub-probability distribution (`isSubProbB_iff`). -/
def isSubProbB [AddMonoid K] [One K] [LinearOrder K] (d : FinDist K α) : Bool :=
  d.nonNegB && decide (d.mass ≤ 1)

/-- The checker `nonNegB` decides `NonNeg`.

* `K`: the scalars
* `α`: the points
* `[Zero K]`, `[LinearOrder K]`: the weight 0 and a decidable order on weights
* `d`: the weighted list

The result is `d.nonNegB = true ↔ d.NonNeg`. -/
theorem nonNegB_iff [Zero K] [LinearOrder K] (d : FinDist K α) : d.nonNegB = true ↔ d.NonNeg := by
  simp [nonNegB, NonNeg, List.all_eq_true]

/-- The checker `isProbB` decides `IsProb`.

* `K`: the scalars
* `α`: the points
* `[AddMonoid K]`, `[One K]`, `[LinearOrder K]`: weights are added and decidably compared
* `d`: the weighted list

The result is `d.isProbB = true ↔ d.IsProb`. -/
theorem isProbB_iff [AddMonoid K] [One K] [LinearOrder K] (d : FinDist K α) :
    d.isProbB = true ↔ d.IsProb := by
  simp [isProbB, IsProb, nonNegB_iff]

/-- The checker `isSubProbB` decides `IsSubProb`.

* `K`: the scalars
* `α`: the points
* `[AddMonoid K]`, `[One K]`, `[LinearOrder K]`: weights are added and decidably compared
* `d`: the weighted list

The result is `d.isSubProbB = true ↔ d.IsSubProb`. -/
theorem isSubProbB_iff [AddMonoid K] [One K] [LinearOrder K] (d : FinDist K α) :
    d.isSubProbB = true ↔ d.IsSubProb := by
  simp [isSubProbB, IsSubProb, nonNegB_iff]

/-- `IsProb` is decided by its checker `isProbB` (so `decide` proves it for concrete data).

* `K`: the scalars
* `α`: the points
* `[AddMonoid K]`, `[One K]`, `[LinearOrder K]`: weights are added and decidably compared
* `d`: the weighted list -/
instance [AddMonoid K] [One K] [LinearOrder K] (d : FinDist K α) : Decidable d.IsProb :=
  decidable_of_iff _ d.isProbB_iff

/-- agreement of the computable support with the proposition.

* `K`: the scalars
* `α`: the points
* `[Zero K]`, `[DecidableEq K]`: weights are compared with 0
* `d`: the weighted list
* `a`: the point

The result is `a ∈ d.support ↔ d.Charges a`. -/
theorem mem_support_iff [Zero K] [DecidableEq K] (d : FinDist K α) (a : α) :
    a ∈ d.support ↔ d.Charges a := by
  simp [support, Charges]

/-- `Charges` is decided by membership in the computable support (`mem_support_iff`).

* `K`: the scalars
* `α`: the points
* `[Zero K]`, `[DecidableEq K]`: weights are compared with 0
* `[DecidableEq α]`: points are compared, for the membership
* `d`: the weighted list
* `a`: the point -/
instance [Zero K] [DecidableEq K] [DecidableEq α] (d : FinDist K α) (a : α) :
    Decidable (d.Charges a) :=
  decidable_of_iff _ (d.mem_support_iff a)

/-! ### Lemmas on the computing form (used by the agreement lemmas and by checkers) -/

section Semiring

variable [Semiring K] [AddCommMonoid V] [Module K V]

@[simp] theorem expect_zero (f : α → V) : (zero : FinDist K α).expect f = 0 := rfl

@[simp] theorem expect_pure (a : α) (f : α → V) : (pure a : FinDist K α).expect f = f a := by
  simp [expect, pure]

theorem expect_map (g : α → β) (d : FinDist K α) (f : β → V) :
    (d.map g).expect f = d.expect fun a => f (g a) := by
  simp [expect, map, List.map_map, Function.comp_def]

theorem expect_add (d d' : FinDist K α) (f : α → V) :
    (d.add d').expect f = d.expect f + d'.expect f := by
  simp [expect, add]

theorem expect_reweight (g : α → K) (d : FinDist K α) (f : α → V) :
    (d.reweight g).expect f = d.expect fun a => g a • f a := by
  simp [expect, reweight, List.map_map, Function.comp_def, mul_smul]

/-- the expectation of a composition is the iterated expectation -/
theorem expect_bind (d : FinDist K α) (g : α → FinDist K β) (f : β → V) :
    (d.bind g).expect f = d.expect fun a => (g a).expect f := by
  obtain ⟨l⟩ := d
  simp only [expect, bind]
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      ih]
    congr 1
    rw [List.smul_sum]
    simp [List.map_map, Function.comp_def, mul_smul]

theorem mass_eq_expect (d : FinDist K α) : d.mass = d.expect fun _ => (1 : K) := by
  simp [mass, expect]

/-- expectation is additive in the integrand -/
theorem expect_add_fun (d : FinDist K α) (f g : α → V) :
    (d.expect fun a => f a + g a) = d.expect f + d.expect g := by
  simp only [expect, smul_add, List.sum_map_add]

/-- the expectation reads the integrand only at points listed with a non-zero weight -/
theorem expect_congr (d : FinDist K α) (f g : α → V)
    (h : ∀ p ∈ d.entries, p.2 ≠ 0 → f p.1 = g p.1) : d.expect f = d.expect g := by
  unfold expect
  congr 1
  apply List.map_congr_left
  intro p hp
  by_cases hw : p.2 = 0
  · simp [hw]
  · rw [h p hp hw]

theorem mass_pure (a : α) : (pure a : FinDist K α).mass = 1 := by simp [mass, pure]

theorem mass_bind (d : FinDist K α) (f : α → FinDist K β) :
    (d.bind f).mass = d.expect fun a => (f a).mass := by
  rw [mass_eq_expect, expect_bind]; simp [mass_eq_expect]

/-- the computed weight of a point is an expectation -/
theorem weight_eq_expect [DecidableEq α] (d : FinDist K α) (a : α) :
    d.weight a = d.expect fun b => if b = a then (1 : K) else 0 := by
  obtain ⟨l⟩ := d
  induction l with
  | nil => simp [weight, expect]
  | cons p l ih =>
    simp only [weight, expect, List.map_cons, List.sum_cons] at ih ⊢
    by_cases h : p.1 = a
    · simp [h, ih]
    · simp [h, ih]

end Semiring

/-- For non-negative weights the computable support is the set of points of non-zero total
weight. -/
theorem mem_support_iff_weight [DecidableEq α] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (d : FinDist K α) (h : d.NonNeg) (a : α) : a ∈ d.support ↔ d.weight a ≠ 0 := by
  obtain ⟨l⟩ := d
  simp only [support, weight, NonNeg] at *
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp : 0 ≤ p.2 := h p (by simp)
    have hl : ∀ q ∈ l, 0 ≤ q.2 := fun q hq => h q (by simp [hq])
    have ih' := ih hl
    have hs : 0 ≤ ((l.filter fun q => q.1 = a).map Prod.snd).sum := by
      apply List.sum_nonneg
      intro w hw
      simp only [List.mem_map, List.mem_filter] at hw
      obtain ⟨q, ⟨hq, -⟩, rfl⟩ := hw
      exact hl q hq
    by_cases hpa : p.1 = a
    · by_cases hp0 : p.2 = 0
      · simpa [List.filter_cons, hpa, hp0] using ih'
      · have hpos : 0 < p.2 := lt_of_le_of_ne hp (Ne.symm hp0)
        have : p.2 + ((l.filter fun q => q.1 = a).map Prod.snd).sum ≠ 0 :=
          ne_of_gt (add_pos_of_pos_of_nonneg hpos hs)
        simp [hpa, hp0, this]
    · have hpa' : ¬ a = p.1 := fun h => hpa h.symm
      by_cases hp0 : p.2 = 0
      · simpa [List.filter_cons, hpa, hp0] using ih'
      · have hne : ∀ x, (a, x) ≠ p := fun x hx => hpa' (by rw [← hx])
        simpa [List.filter_cons, hpa, hpa', hp0, hne] using ih'

theorem isProb_pure [Semiring K] [PartialOrder K] [IsOrderedRing K] (a : α) :
    (pure a : FinDist K α).IsProb := by
  refine ⟨?_, mass_pure a⟩
  intro p hp
  simp only [pure, List.mem_singleton] at hp
  subst hp
  exact zero_le_one

/-- composition preserves the probability law of the data -/
theorem IsProb.bind [Semiring K] [PartialOrder K] [IsOrderedRing K] {d : FinDist K α}
    {f : α → FinDist K β} (hd : d.IsProb) (hf : ∀ p ∈ d.entries, p.2 ≠ 0 → (f p.1).IsProb) :
    (d.bind f).IsProb := by
  classical
  constructor
  · intro q hq
    simp only [FinDist.bind, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨p, hp, r, hr, rfl⟩ := hq
    by_cases hw : p.2 = 0
    · simp [hw]
    · exact mul_nonneg (hd.1 p hp) ((hf p hp hw).1 r hr)
  · have h1 : d.mass = d.expect fun _ => (1 : K) := mass_eq_expect d
    rw [mass_bind, ← hd.2, h1]
    exact expect_congr _ _ _ fun p hp hw => (hf p hp hw).2

/-! Membership in the entries of the operations. -/

theorem mem_entries_bind [Mul K] {d : FinDist K α} {f : α → FinDist K β} {q : β × K} :
    q ∈ (d.bind f).entries ↔ ∃ p ∈ d.entries, ∃ r ∈ (f p.1).entries, q = (r.1, p.2 * r.2) := by
  simp only [FinDist.bind, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨p, hp, r, hr, rfl⟩; exact ⟨p, hp, r, hr, rfl⟩
  · rintro ⟨p, hp, r, hr, rfl⟩; exact ⟨p, hp, r, hr, rfl⟩

theorem mem_entries_map {g : α → β} {d : FinDist K α} {q : β × K} :
    q ∈ (d.map g).entries ↔ ∃ p ∈ d.entries, q = (g p.1, p.2) := by
  simp only [FinDist.map, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩

theorem mem_entries_reweight [Mul K] {g : α → K} {d : FinDist K α} {q : α × K} :
    q ∈ (d.reweight g).entries ↔ ∃ p ∈ d.entries, q = (p.1, p.2 * g p.1) := by
  simp only [FinDist.reweight, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩

/-- a point charged by a composition is charged by a continuation at a charged point -/
theorem Charges.of_bind [MulZeroClass K] {d : FinDist K α} {f : α → FinDist K β} {b : β}
    (h : (d.bind f).Charges b) : ∃ a, d.Charges a ∧ (f a).Charges b := by
  obtain ⟨w, hw, hne⟩ := h
  obtain ⟨p, hp, r, hr, hq⟩ := mem_entries_bind.1 hw
  simp only [Prod.mk.injEq] at hq
  obtain ⟨rfl, rfl⟩ := hq
  exact ⟨p.1, ⟨p.2, hp, left_ne_zero_of_mul hne⟩, ⟨r.2, hr, right_ne_zero_of_mul hne⟩⟩

/-- without zero divisors, charged points compose -/
theorem charges_bind [MulZeroClass K] [NoZeroDivisors K] {d : FinDist K α} {f : α → FinDist K β}
    {a : α} {b : β} (ha : d.Charges a) (hb : (f a).Charges b) : (d.bind f).Charges b := by
  obtain ⟨w, hw, hw0⟩ := ha
  obtain ⟨v, hv, hv0⟩ := hb
  exact ⟨w * v, mem_entries_bind.2 ⟨(a, w), hw, (b, v), hv, rfl⟩, mul_ne_zero hw0 hv0⟩

theorem charges_map_iff [Zero K] {g : α → β} {d : FinDist K α} {b : β} :
    (d.map g).Charges b ↔ ∃ a, d.Charges a ∧ g a = b := by
  constructor
  · rintro ⟨w, hw, hne⟩
    obtain ⟨p, hp, hq⟩ := mem_entries_map.1 hw
    simp only [Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    exact ⟨p.1, ⟨p.2, hp, hne⟩, rfl⟩
  · rintro ⟨a, ⟨w, hw, hne⟩, rfl⟩
    exact ⟨w, mem_entries_map.2 ⟨(a, w), hw, rfl⟩, hne⟩

theorem Charges.of_pure [Zero K] [One K] {a b : α} (h : (pure a : FinDist K α).Charges b) :
    b = a := by
  obtain ⟨w, hw, -⟩ := h
  simp only [pure, List.mem_singleton, Prod.mk.injEq] at hw
  exact hw.1

theorem charges_pure [Zero K] [One K] [NeZero (1 : K)] (a : α) : (pure a : FinDist K α).Charges a :=
  ⟨1, List.mem_singleton.2 rfl, one_ne_zero⟩

/-- a point charged after reweighting was charged before -/
theorem charges_reweight [MulZeroClass K] {g : α → K} {d : FinDist K α} {a : α}
    (h : (d.reweight g).Charges a) : d.Charges a := by
  obtain ⟨w, hw, hne⟩ := h
  obtain ⟨p, hp, hq⟩ := mem_entries_reweight.1 hw
  simp only [Prod.mk.injEq] at hq
  obtain ⟨rfl, rfl⟩ := hq
  exact ⟨p.2, hp, fun h0 => hne (by rw [h0, zero_mul])⟩

/-- the image of a probability is a probability -/
theorem IsProb.map [AddMonoid K] [One K] [LE K] {d : FinDist K α} (h : d.IsProb) (g : α → β) :
    (d.map g).IsProb := by
  refine ⟨?_, ?_⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_entries_map.1 hq
    exact h.1 p hp
  · have : (d.map g).mass = d.mass := by
      simp [mass, FinDist.map, List.map_map, Function.comp_def]
    rw [this]; exact h.2

theorem IsProb.isSubProb [AddMonoid K] [One K] [Preorder K] {d : FinDist K α} (h : d.IsProb) :
    d.IsSubProb :=
  ⟨h.1, h.2.le⟩

/-- the image of a sub-probability is a sub-probability -/
theorem IsSubProb.map [AddMonoid K] [One K] [LE K] {d : FinDist K α} (h : d.IsSubProb)
    (g : α → β) : (d.map g).IsSubProb := by
  refine ⟨fun q hq => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := mem_entries_map.1 hq
    exact h.1 p hp
  · have : (d.map g).mass = d.mass := by
      simp [mass, FinDist.map, List.map_map, Function.comp_def]
    rw [this]; exact h.2

/-- composition preserves the sub-probability law -/
theorem IsSubProb.bind [Semiring K] [PartialOrder K] [IsOrderedRing K] {d : FinDist K α}
    {f : α → FinDist K β} (hd : d.IsSubProb)
    (hf : ∀ p ∈ d.entries, p.2 ≠ 0 → (f p.1).IsSubProb) : (d.bind f).IsSubProb := by
  constructor
  · intro q hq
    obtain ⟨p, hp, r, hr, rfl⟩ := mem_entries_bind.1 hq
    by_cases hw : p.2 = 0
    · simp [hw]
    · exact mul_nonneg (hd.1 p hp) ((hf p hp hw).1 r hr)
  · refine le_trans ?_ hd.2
    rw [mass_bind, mass_eq_expect]
    refine List.sum_le_sum fun p hp => ?_
    by_cases hw : p.2 = 0
    · simp [hw]
    · simpa [smul_eq_mul] using mul_le_mul_of_nonneg_left (hf p hp hw).2 (hd.1 p hp)

/-- reweighting by a density in `[0, 1]` (discounting, killing) preserves the sub-probability
law -/
theorem IsSubProb.reweight [Semiring K] [PartialOrder K] [IsOrderedRing K] {d : FinDist K α}
    {g : α → K} (hd : d.IsSubProb) (hg : ∀ p ∈ d.entries, p.2 ≠ 0 → 0 ≤ g p.1 ∧ g p.1 ≤ 1) :
    (d.reweight g).IsSubProb := by
  constructor
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_entries_reweight.1 hq
    by_cases hw : p.2 = 0
    · simp [hw]
    · exact mul_nonneg (hd.1 p hp) (hg p hp hw).1
  · calc (d.reweight g).mass = (d.entries.map fun p => p.2 * g p.1).sum := by
          simp [mass, FinDist.reweight, List.map_map, Function.comp_def]
      _ ≤ (d.entries.map fun p => p.2).sum := List.sum_le_sum fun p hp => by
          by_cases hw : p.2 = 0
          · simp [hw]
          · exact mul_le_of_le_one_right (hd.1 p hp) (hg p hp hw).2
      _ ≤ 1 := hd.2

/-! ### Change of scalars on the computing form

The three identities `mapK_bind`, `mapK_map`, `mapK_reweight` hold between lists.  They are tools
for moving `mapK` through a construction; statements of the theory use `toFinsupp_mapK`. -/

section Transfer

theorem expect_mapK_scalar [Semiring K] [Semiring L] (φ : K →+* L) (d : FinDist K α)
    (f : α → K) : (d.mapK φ).expect (fun a => φ (f a)) = φ (d.expect f) := by
  simp [expect, mapK, map_list_sum, List.map_map, Function.comp_def]

theorem mapK_bind [Semiring K] [Semiring L] (φ : K →+* L) (d : FinDist K α)
    (f : α → FinDist K β) : (d.bind f).mapK φ = (d.mapK φ).bind fun a => (f a).mapK φ := by
  ext1
  simp [bind, mapK, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]

theorem mapK_map (φ : K → L) (g : α → β) (d : FinDist K α) :
    (d.map g).mapK φ = (d.mapK φ).map g := by
  ext1; simp [map, mapK, List.map_map, Function.comp_def]

theorem mapK_pure [One K] [One L] (φ : K → L) (h1 : φ 1 = 1) (a : α) :
    (pure a : FinDist K α).mapK φ = pure a := by
  ext1; simp [pure, mapK, h1]

theorem mapK_filter (φ : K → L) (p : α → Bool) (d : FinDist K α) :
    (d.filter p).mapK φ = (d.mapK φ).filter p := by
  ext1; simp [filter, mapK, List.filter_map, Function.comp_def]

theorem weight_mapK [DecidableEq α] [Semiring K] [Semiring L] (φ : K →+* L) (d : FinDist K α)
    (a : α) : (d.mapK φ).weight a = φ (d.weight a) := by
  simp [weight, mapK, map_list_sum, List.map_map, List.filter_map, Function.comp_def]

theorem mapK_reweight [Semiring K] [Semiring L] (φ : K →+* L) (g : α → K) (d : FinDist K α) :
    (d.reweight g).mapK φ = (d.mapK φ).reweight fun a => φ (g a) := by
  ext1; simp [reweight, mapK, List.map_map, Function.comp_def]

theorem mass_mapK [Semiring K] [Semiring L] (φ : K →+* L) (d : FinDist K α) :
    (d.mapK φ).mass = φ d.mass := by
  simp [mass, mapK, map_list_sum, List.map_map, Function.comp_def]

/-- along an injective map fixing zero, the charged points are unchanged -/
theorem charges_mapK_iff [Zero K] [Zero L] (φ : K → L) (h0 : φ 0 = 0)
    (hφ : Function.Injective φ) (d : FinDist K α) (a : α) : (d.mapK φ).Charges a ↔ d.Charges a := by
  constructor
  · rintro ⟨w, hw, hne⟩
    obtain ⟨p, hp, hq⟩ := List.mem_map.1 hw
    simp only [Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    exact ⟨p.2, hp, fun h => hne (by rw [h, h0])⟩
  · rintro ⟨w, hw, hne⟩
    exact ⟨φ w, List.mem_map.2 ⟨(a, w), hw, rfl⟩, fun h => hne (hφ (h.trans h0.symm))⟩

theorem nonNeg_mapK_iff [Semiring K] [LinearOrder K] [Semiring L] [PartialOrder L] (φ : K →+* L)
    (hφ : StrictMono φ) (d : FinDist K α) : (d.mapK φ).NonNeg ↔ d.NonNeg := by
  have h0 : ∀ w : K, 0 ≤ φ w ↔ 0 ≤ w := fun w => by
    rw [← map_zero φ]; exact hφ.le_iff_le
  constructor
  · exact fun hn p hp => (h0 p.2).1 (hn (p.1, φ p.2) (List.mem_map.2 ⟨p, hp, rfl⟩))
  · intro hn q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact (h0 p.2).2 (hn p hp)

/-- **Transfer lemma for the laws of the data.**  Along a strictly monotone ring homomorphism a
weighted list is a probability distribution iff its image is. -/
theorem isProb_mapK_iff [Semiring K] [LinearOrder K] [Semiring L] [PartialOrder L] (φ : K →+* L)
    (hφ : StrictMono φ) (d : FinDist K α) : (d.mapK φ).IsProb ↔ d.IsProb := by
  have h0 : ∀ w : K, 0 ≤ φ w ↔ 0 ≤ w := fun w => by
    rw [← map_zero φ]; exact hφ.le_iff_le
  constructor
  · rintro ⟨hn, hm⟩
    refine ⟨fun p hp => (h0 p.2).1 (hn (p.1, φ p.2) ?_), ?_⟩
    · exact List.mem_map.2 ⟨p, hp, rfl⟩
    · rw [mass_mapK] at hm
      exact hφ.injective (by rw [hm, map_one])
  · rintro ⟨hn, hm⟩
    refine ⟨?_, by rw [mass_mapK, hm, map_one]⟩
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact (h0 p.2).2 (hn p hp)

end Transfer

/-! ### The denotation and the agreement lemmas -/

noncomputable section Denotation

section Semiring

variable [Semiring K] [AddCommMonoid V] [Module K V]

/-- **the denotation** of a weighted list: its finitely supported weight function -/
def toFinsupp (d : FinDist K α) : Meas K α := d.expect fun a => Finsupp.single a (1 : K)

/-- **agreement: expectation** -/
theorem expect_toFinsupp (d : FinDist K α) (f : α → V) :
    Meas.expect d.toFinsupp f = d.expect f := by
  rw [Meas.expect_eq_linearCombination, toFinsupp, expect, map_list_sum, List.map_map]
  simp [expect, Function.comp_def, Finsupp.linearCombination_single]

@[simp] theorem toFinsupp_zero : (zero : FinDist K α).toFinsupp = 0 := rfl

/-- **agreement: point mass** -/
theorem toFinsupp_pure (a : α) : (pure a : FinDist K α).toFinsupp = Meas.pure a := expect_pure a _

/-- **agreement: composition** -/
theorem toFinsupp_bind (d : FinDist K α) (k : α → FinDist K β) :
    (d.bind k).toFinsupp = Meas.bind d.toFinsupp fun a => (k a).toFinsupp := by
  rw [toFinsupp, expect_bind, Meas.bind_eq_expect, expect_toFinsupp]; rfl

/-- **agreement: image** -/
theorem toFinsupp_map (f : α → β) (d : FinDist K α) :
    (d.map f).toFinsupp = Meas.map f d.toFinsupp := by
  rw [toFinsupp, expect_map, Meas.map_eq_bind, Meas.bind_eq_expect, expect_toFinsupp]; rfl

/-- **agreement: density** -/
theorem toFinsupp_reweight (g : α → K) (d : FinDist K α) :
    (d.reweight g).toFinsupp = Meas.reweight g d.toFinsupp := by
  rw [toFinsupp, expect_reweight, Meas.reweight, Meas.bind_eq_expect, expect_toFinsupp]
  congr 1
  funext a
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

/-- **agreement: sum** -/
theorem toFinsupp_add (d d' : FinDist K α) :
    (d.add d').toFinsupp = d.toFinsupp + d'.toFinsupp := expect_add d d' _

/-- **agreement: restriction** -/
theorem toFinsupp_filter (p : α → Bool) (d : FinDist K α) :
    (d.filter p).toFinsupp = d.toFinsupp.filter fun a => p a = true := by
  obtain ⟨l⟩ := d
  simp only [toFinsupp, filter, expect]
  induction l with
  | nil => simp [Finsupp.filter_zero]
  | cons q l ih =>
    simp only [Finsupp.smul_single, smul_eq_mul, mul_one] at ih
    by_cases h : p q.1 = true <;> simp [h, ih, Finsupp.filter_add]

/-- **agreement: total mass** -/
theorem mass_toFinsupp (d : FinDist K α) : Meas.mass d.toFinsupp = d.mass := by
  rw [Meas.mass_eq_expect, expect_toFinsupp, mass_eq_expect]

/-- **agreement: weight of a point** -/
theorem toFinsupp_apply [DecidableEq α] (d : FinDist K α) (a : α) :
    d.toFinsupp a = d.weight a := by
  rw [weight_eq_expect, toFinsupp, expect, expect, ← Finsupp.applyAddHom_apply a,
    map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  simp [Finsupp.single_apply]

/-- a point of the support of the denotation is listed with a non-zero weight -/
theorem charges_of_mem_support {d : FinDist K α} {a : α} (h : a ∈ d.toFinsupp.support) :
    d.Charges a := by
  classical
  by_contra hne
  rw [Finsupp.mem_support_iff, toFinsupp_apply, weight] at h
  apply h
  apply List.sum_eq_zero
  intro w hw
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
  obtain ⟨hp1, hp2⟩ := List.mem_filter.1 hp
  have hpa : p.1 = a := by simpa using hp2
  by_contra hw0
  exact hne ⟨p.2, hpa ▸ hp1, hw0⟩

/-- composition, denoted, depends only on the continuations at charged points -/
theorem toFinsupp_bind_congr (d : FinDist K α) {f g : α → FinDist K β}
    (h : ∀ a, d.Charges a → (f a).toFinsupp = (g a).toFinsupp) :
    (d.bind f).toFinsupp = (d.bind g).toFinsupp := by
  rw [toFinsupp_bind, toFinsupp_bind, Meas.bind_eq_expect, Meas.bind_eq_expect]
  exact Meas.expect_congr fun a ha => h a (charges_of_mem_support ha)

/-- **agreement: change of scalars** -/
theorem toFinsupp_mapK [Semiring L] (φ : K →+* L) (d : FinDist K α) :
    (d.mapK φ).toFinsupp = Meas.mapK φ d.toFinsupp := by
  ext a
  classical
  rw [Meas.mapK_apply, toFinsupp_apply, toFinsupp_apply, weight_eq_expect, weight_eq_expect,
    ← expect_mapK_scalar]
  congr 1
  funext b
  split_ifs <;> simp

end Semiring

/-! Laws: the laws of the data imply the laws of the denotation. -/

theorem NonNeg.toFinsupp [Semiring K] [PartialOrder K] [IsOrderedRing K] {d : FinDist K α}
    (h : d.NonNeg) : Meas.NonNeg d.toFinsupp := by
  classical
  refine (Meas.nonNeg_iff _).2 fun a => ?_
  rw [toFinsupp_apply, weight]
  apply List.sum_nonneg
  intro w hw
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
  exact h p (List.mem_filter.1 hp).1

theorem IsProb.toFinsupp [Semiring K] [PartialOrder K] [IsOrderedRing K] {d : FinDist K α}
    (h : d.IsProb) : Meas.IsProb d.toFinsupp :=
  ⟨h.1.toFinsupp, by rw [mass_toFinsupp]; exact h.2⟩

theorem IsSubProb.toFinsupp [Semiring K] [PartialOrder K] [IsOrderedRing K] {d : FinDist K α}
    (h : d.IsSubProb) : Meas.IsSubProb d.toFinsupp :=
  ⟨h.1.toFinsupp, by rw [mass_toFinsupp]; exact h.2⟩

/-- the converse of `IsProb.toFinsupp` for non-negative weights (without them, weights of
opposite sign can cancel in the denotation) -/
theorem isProb_iff_toFinsupp [Semiring K] [PartialOrder K] [IsOrderedRing K] {d : FinDist K α}
    (hd : d.NonNeg) : d.IsProb ↔ Meas.IsProb d.toFinsupp :=
  ⟨IsProb.toFinsupp, fun h => ⟨hd, by rw [← mass_toFinsupp]; exact h.2⟩⟩

theorem isSubProb_iff_toFinsupp [Semiring K] [PartialOrder K] [IsOrderedRing K]
    {d : FinDist K α} (hd : d.NonNeg) : d.IsSubProb ↔ Meas.IsSubProb d.toFinsupp :=
  ⟨IsSubProb.toFinsupp, fun h => ⟨hd, by rw [← mass_toFinsupp]; exact h.2⟩⟩

/-- for non-negative weights, `Charges` is the support of the denotation -/
theorem mem_support_toFinsupp_iff [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (d : FinDist K α) (h : d.NonNeg) (a : α) : a ∈ d.toFinsupp.support ↔ d.Charges a := by
  classical
  rw [Finsupp.mem_support_iff, toFinsupp_apply, ← mem_support_iff_weight d h, mem_support_iff]

end Denotation

/-! ### Deciding equality of denotations -/

section EqCheck

variable [Semiring K] [DecidableEq α]

theorem weight_eq_zero_of_not_mem_points (d : FinDist K α) (a : α) (h : a ∉ d.points) :
    d.weight a = 0 := by
  have : d.entries.filter (fun p => p.1 = a) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp
    simp only [decide_eq_true_eq]
    rintro rfl
    exact h (List.mem_map.2 ⟨p, hp, rfl⟩)
  simp [weight, this]

/-- Boolean checker: two weighted lists denote the same measure (compares the weights at the
listed points only; no enumeration of `α`) -/
def equivB [DecidableEq K] (d d' : FinDist K α) : Bool :=
  (d.points ++ d'.points).all fun a => decide (d.weight a = d'.weight a)

/-- **agreement: equality of denotations is decided on the listed points** -/
theorem equivB_iff [DecidableEq K] (d d' : FinDist K α) :
    equivB d d' = true ↔ d.toFinsupp = d'.toFinsupp := by
  rw [Finsupp.ext_iff]
  simp only [equivB, List.all_eq_true, decide_eq_true_eq, toFinsupp_apply]
  constructor
  · intro h a
    by_cases ha : a ∈ d.points ++ d'.points
    · exact h a ha
    · rw [List.mem_append, not_or] at ha
      rw [weight_eq_zero_of_not_mem_points d a ha.1, weight_eq_zero_of_not_mem_points d' a ha.2]
  · intro h a _
    exact h a

end EqCheck

/-! ### The canonical form denotes the same measure -/

section Normal

variable [Semiring K] [DecidableEq α]

theorem weight_eq_zero_of_not_charges (d : FinDist K α) (a : α) (h : ¬ d.Charges a) :
    d.weight a = 0 := by
  unfold weight
  apply List.sum_eq_zero
  intro w hw
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
  obtain ⟨hp1, hp2⟩ := List.mem_filter.1 hp
  have hpa : p.1 = a := by simpa using hp2
  by_contra hw0
  exact h ⟨p.2, hpa ▸ hp1, hw0⟩

theorem weight_ofFn_nodup (l : List α) (hl : l.Nodup) (f : α → K) (a : α) :
    (ofFn l f).weight a = if a ∈ l then f a else 0 := by
  induction l with
  | nil => simp [ofFn, weight]
  | cons b l ih =>
    have hb : b ∉ l := (List.nodup_cons.1 hl).1
    have ih' := ih (List.nodup_cons.1 hl).2
    simp only [ofFn, weight] at ih' ⊢
    by_cases hba : b = a
    · subst hba
      simp only [hb, ite_false] at ih'
      simp [ih']
    · have hab : ¬ a = b := fun h => hba h.symm
      simp [hba, hab, ih']

/-- **agreement: canonical form**: `normal` lists the same measure, so the tree view, which
reads `normal`, shows the denotation of the data -/
theorem toFinsupp_normal [DecidableEq K] (d : FinDist K α) :
    d.normal.toFinsupp = d.toFinsupp := by
  ext a
  rw [toFinsupp_apply, toFinsupp_apply]
  show (ofFn d.support.dedup d.weight).weight a = d.weight a
  rw [weight_ofFn_nodup _ (List.nodup_dedup _)]
  split_ifs with h
  · rfl
  · rw [List.mem_dedup, mem_support_iff] at h
    exact (weight_eq_zero_of_not_charges d a h).symm

end Normal

end FinDist

/-- the denotation of a kernel given by data -/
noncomputable def FinKernel.toKern {K α β : Type} [Semiring K] (k : FinKernel K α β) :
    Kern K α β := fun x => (k x).toFinsupp

end SafeAgents

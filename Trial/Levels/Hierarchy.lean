import SafeAgents.Core.Fin
import Trial.Models.Inputs

/-!
# Trial: two-level models, the hierarchy (plan task 2.9)

The specification is `notes/two-level-models.md`, Sections 1.1 and 2.  The file changes nothing
in the core and nothing in the other trial files.  It tests the core (L1, L7) and the macro view
(plan Section 5.8) on one fine model and its reductions; it builds no type of a hierarchy, a level
or a link (rulings 11, 13 to 16; Stage 6).

* **Elimination in two orders** (reference layer): `elimKernel_union`, `elimKernel_comm`,
  `elimConst_union`, `elimConst_comm`, `elimination_comm`.
* **The commuting square** of elimination and exact lumping, for a saturated eliminated set:
  `restrictTo_lump`, `elimKernel_lump`, `elimConst_lump`, `elim_lump_value`; with weights,
  `aggregation_ge`, `Unresolvable.elimKernel`, `aggregation_elim`.
* **List copies** (the measurement of L1): `restrictToL`, `elimConstTable`, `exitKernelL`,
  `elimDurL`, `aggKernelL`, each with its agreement lemma.
* **Laws of waiting times of a stretch** (ruling 48): the class `WaitSummary` (concatenation and
  mixture), with the finite family `WaitLaw K` as an instance.
* **The eliminated model as an event game form**: `EventGameForm.macroForm`, `condHold`,
  `macroForm_step`, `EventGameForm.Summarises`, `macroForm_summarises`, `macroForm_weight`.
* **Well-formedness of the macro form** (the test of L7): `macroForm_wf` (general statement),
  `EventGameForm.wf_of_wfNoHoldB` and `macroForm_hold_wf` (the check by evaluation, split).
* **The two paths at the level of forms**: `EventGameForm.lumpForm`, `OptionsReadCells`,
  `lumpForm_step`, `macro_lump_comm`.
* **Exactness through the inputs** (ruling 16): `macroInputs`, `linValueRepl_macro`.
* **Example** `BldgExample`: three rooms with two positions each and two rounds, 54 fine states
  over ℚ (the specification's example has four rounds and 102 states; see the note, Section 9).
* **Example** `LiveExample`: without its hypothesis `hlive`, `macroForm_wf` fails.
-/

namespace SafeAgents

variable {X Y : Type}

/-! ### Elimination in two orders -/

section TwoOrders

variable {K V : Type} [Semiring K] [AddCommMonoid V] [Module K V] {rank : X → ℕ} {k : Kern K X X}

/-- the first-arrival kernel depends on the eliminated set only, not on the decision procedure.

* `X`: the states
* `K`: the scalars, the weights of the kernel
* `[Semiring K]`: the sums and products of the kernels
* `rank`: the rank of each state, the order of the recursion
* `k`: the kernel
* `Z`, `Z'`: the two sets
* `[DecidablePred (· ∈ Z)]`, `[DecidablePred (· ∈ Z')]`: membership is decidable
* `hZ`: `Z` and `Z'` have the same elements

The result is `elimKernel rank k Z = elimKernel rank k Z'`. -/
theorem elimKernel_congr (Z Z' : Set X) [DecidablePred (· ∈ Z)] [DecidablePred (· ∈ Z')]
    (hZ : ∀ x, x ∈ Z ↔ x ∈ Z') : elimKernel rank k Z = elimKernel rank k Z' := by
  obtain rfl : Z = Z' := Set.ext hZ
  congr

/-- the same for the eliminated constant.

* `X`: the states
* `K`: the scalars, the weights of the kernel
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `rank`: the rank of each state, the order of the recursion
* `k`: the kernel
* `c`: the constant
* `Z`, `Z'`: the two sets
* `[DecidablePred (· ∈ Z)]`, `[DecidablePred (· ∈ Z')]`: membership is decidable
* `hZ`: `Z` and `Z'` have the same elements

The result is `elimConst rank c k Z = elimConst rank c k Z'`. -/
theorem elimConst_congr (c : X → V) (Z Z' : Set X) [DecidablePred (· ∈ Z)]
    [DecidablePred (· ∈ Z')] (hZ : ∀ x, x ∈ Z ↔ x ∈ Z') :
    elimConst rank c k Z = elimConst rank c k Z' := by
  obtain rfl : Z = Z' := Set.ext hZ
  congr

/-- **eliminating `Z₁` and then `Z₂`** gives the kernel of eliminating `Z₁ ∪ Z₂` at once, for any
two sets: the first elimination never charges `Z₁`.

* `X`: the states
* `K`: the scalars, the weights of the kernel
* `[Semiring K]`: the sums and products of the kernels
* `rank`: the rank of each state, the order of the recursion
* `k`: the kernel
* `h`: `k` lowers the rank (`RankDecreasing`)
* `Z₁`, `Z₂`: the two eliminated sets
* `[DecidablePred (· ∈ Z₁)]`, `[DecidablePred (· ∈ Z₂)]`: membership is decidable

The result is `elimKernel rank (elimKernel rank k Z₁) Z₂ = elimKernel rank k (Z₁ ∪ Z₂)`. -/
theorem elimKernel_union (h : RankDecreasing rank k) (Z₁ Z₂ : Set X) [DecidablePred (· ∈ Z₁)]
    [DecidablePred (· ∈ Z₂)] :
    elimKernel rank (elimKernel rank k Z₁) Z₂ = elimKernel rank k (Z₁ ∪ Z₂) := by
  have h1 := elimKernel_rankDecreasing Z₁ h
  rw [← elimKernel_trans h Z₁ (Z₁ ∪ Z₂) Set.subset_union_left]
  funext x
  induction hn : rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [elimKernel_eq Z₂ h1 x, elimKernel_eq (Z₁ ∪ Z₂) h1 x]
    refine Meas.expect_congr fun y hy => ?_
    have hlt : rank y < n := hn ▸ h1 x y hy
    have hy1 : y ∉ Z₁ := (elimKernel_support Z₁ h x y hy).1
    by_cases hz2 : y ∈ Z₂
    · simp only [hz2, Set.mem_union, or_true, ↓reduceIte]
      exact ih (rank y) hlt y rfl
    · simp [hz2, hy1]

/-- **elimination in either order** gives the same kernel.

* `X`: the states
* `K`: the scalars, the weights of the kernel
* `[Semiring K]`: the sums and products of the kernels
* `rank`: the rank of each state, the order of the recursion
* `k`: the kernel
* `h`: `k` lowers the rank (`RankDecreasing`)
* `Z₁`, `Z₂`: the two eliminated sets
* `[DecidablePred (· ∈ Z₁)]`, `[DecidablePred (· ∈ Z₂)]`: membership is decidable

The result is the equation of the kernels of eliminating `Z₁` then `Z₂` and `Z₂` then `Z₁`. -/
theorem elimKernel_comm (h : RankDecreasing rank k) (Z₁ Z₂ : Set X) [DecidablePred (· ∈ Z₁)]
    [DecidablePred (· ∈ Z₂)] :
    elimKernel rank (elimKernel rank k Z₁) Z₂ = elimKernel rank (elimKernel rank k Z₂) Z₁ := by
  rw [elimKernel_union h, elimKernel_union h]
  exact elimKernel_congr _ _ fun x => by rw [Set.union_comm]

/-- restricting the eliminated kernel to `Z₂` or to `Z₁ ∪ Z₂` is the same: it never charges
`Z₁`.

* `X`: the states
* `K`: the scalars, the weights of the kernel
* `[Semiring K]`: the sums and products of the kernels
* `rank`: the rank of each state, the order of the recursion
* `k`: the kernel
* `h`: `k` lowers the rank (`RankDecreasing`)
* `Z₁`, `Z₂`: the two eliminated sets
* `[DecidablePred (· ∈ Z₁)]`, `[DecidablePred (· ∈ Z₂)]`: membership is decidable

The result is `restrictTo (elimKernel rank k Z₁) Z₂ = restrictTo (elimKernel rank k Z₁) (Z₁ ∪ Z₂)`.
-/
theorem restrictTo_elimKernel_union (h : RankDecreasing rank k) (Z₁ Z₂ : Set X)
    [DecidablePred (· ∈ Z₁)] [DecidablePred (· ∈ Z₂)] :
    restrictTo (elimKernel rank k Z₁) Z₂ = restrictTo (elimKernel rank k Z₁) (Z₁ ∪ Z₂) := by
  funext x
  ext b
  simp only [restrictTo, Finsupp.filter_apply]
  by_cases hb : elimKernel rank k Z₁ x b = 0
  · simp [hb]
  · have hb1 := (elimKernel_support Z₁ h x b (Finsupp.mem_support_iff.2 hb)).1
    by_cases hz : b ∈ Z₂ <;> simp [hz, hb1]

/-- **the constant of the two-step elimination** is the constant of eliminating `Z₁ ∪ Z₂`.

* `X`: the states
* `K`: the scalars, the weights of the kernel
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `rank`: the rank of each state, the order of the recursion
* `k`: the kernel
* `h`: `k` lowers the rank (`RankDecreasing`)
* `Z₁`, `Z₂`: the two eliminated sets
* `[DecidablePred (· ∈ Z₁)]`, `[DecidablePred (· ∈ Z₂)]`: membership is decidable
* `c`: the constant

The result is the equation of the two eliminated constants. -/
theorem elimConst_union (h : RankDecreasing rank k) (Z₁ Z₂ : Set X) [DecidablePred (· ∈ Z₁)]
    [DecidablePred (· ∈ Z₂)] (c : X → V) :
    elimConst rank (elimConst rank c k Z₁) (elimKernel rank k Z₁) Z₂
      = elimConst rank c k (Z₁ ∪ Z₂) := by
  rw [← elimConst_trans h Z₁ (Z₁ ∪ Z₂) Set.subset_union_left c, elimConst, elimConst,
    restrictTo_elimKernel_union h Z₁ Z₂]
  rfl

/-- the constant of elimination in either order is the same.

* `X`: the states
* `K`: the scalars, the weights of the kernel
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `rank`: the rank of each state, the order of the recursion
* `k`: the kernel
* `h`: `k` lowers the rank (`RankDecreasing`)
* `Z₁`, `Z₂`: the two eliminated sets
* `[DecidablePred (· ∈ Z₁)]`, `[DecidablePred (· ∈ Z₂)]`: membership is decidable
* `c`: the constant

The result is the equation of the constants of eliminating `Z₁` then `Z₂` and `Z₂` then `Z₁`. -/
theorem elimConst_comm (h : RankDecreasing rank k) (Z₁ Z₂ : Set X) [DecidablePred (· ∈ Z₁)]
    [DecidablePred (· ∈ Z₂)] (c : X → V) :
    elimConst rank (elimConst rank c k Z₁) (elimKernel rank k Z₁) Z₂
      = elimConst rank (elimConst rank c k Z₂) (elimKernel rank k Z₂) Z₁ := by
  rw [elimConst_union h, elimConst_union h]
  exact elimConst_congr c _ _ fun x => by rw [Set.union_comm]

/-- **the two-step eliminated system has the full solution**, in either order.

* `X`: the states
* `K`: the scalars, the weights of the kernel
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `rank`: the rank of each state, the order of the recursion
* `k`: the kernel
* `h`: `k` lowers the rank (`RankDecreasing`)
* `Z₁`, `Z₂`: the two eliminated sets
* `[DecidablePred (· ∈ Z₁)]`, `[DecidablePred (· ∈ Z₂)]`: membership is decidable
* `c`: the constant

The result is the equation: the solution of the system eliminated in two steps is
`linSolve rank c k`. -/
theorem elimination_comm (h : RankDecreasing rank k) (Z₁ Z₂ : Set X) [DecidablePred (· ∈ Z₁)]
    [DecidablePred (· ∈ Z₂)] (c : X → V) :
    linSolve rank (elimConst rank (elimConst rank c k Z₁) (elimKernel rank k Z₁) Z₂)
        (elimKernel rank (elimKernel rank k Z₁) Z₂)
      = linSolve rank c k := by
  rw [elimination Z₂ (elimKernel_rankDecreasing Z₁ h), elimination Z₁ h]

end TwoOrders

/-! ### The commuting square of elimination and lumping -/

section Square

variable {K V : Type} [Semiring K] [AddCommMonoid V] [Module K V]

/-- the eliminated set is a union of cells of `p`: membership is read through `p`, `Z = p⁻¹(Z′)`.

* `X`, `Y`: the fine states and the cells
* `p`: the lumping, the cell of each state
* `Z`: the set of states
* `Z'`: the set of cells

The result is the proposition `∀ x, x ∈ Z ↔ p x ∈ Z'`. -/
def Saturated (p : X → Y) (Z : Set X) (Z' : Set Y) : Prop := ∀ x, x ∈ Z ↔ p x ∈ Z'

/-- binding an image measure is binding the measure with the composed kernel.

* `K`: the scalars
* `[Semiring K]`: the arithmetic of the measures
* `α`, `β`, `γ`: the outcomes of `d`, of its image and of the kernel
* `f`: the map
* `d`: the measure
* `g`: the kernel

The result is `(f_* d) >>= g = d >>= (g ∘ f)`. -/
theorem Meas.bind_map {α β γ : Type} (f : α → β) (d : Meas K α) (g : β → Meas K γ) :
    Meas.bind (Meas.map f d) g = Meas.bind d fun a => g (f a) := by
  rw [Meas.map_eq_bind, Meas.bind_assoc]
  simp only [Meas.pure_bind]

/-- the image of a bind is the bind of the images.

* `K`: the scalars
* `[Semiring K]`: the arithmetic of the measures
* `α`, `β`, `γ`: the outcomes of `d`, of the kernel and of the image
* `f`: the map
* `d`: the measure
* `g`: the kernel

The result is `f_* (d >>= g) = d >>= (f_* ∘ g)`. -/
theorem Meas.map_bind {α β γ : Type} (f : β → γ) (d : Meas K α) (g : α → Meas K β) :
    Meas.map f (Meas.bind d g) = Meas.bind d fun a => Meas.map f (g a) := by
  rw [Meas.map_eq_bind, Meas.bind_assoc]
  simp only [← Meas.map_eq_bind]

/-- restriction as a composition: `restrictTo k Z x = k x >>= (y ↦ [y ∈ Z] δ_y)`.

* `X`: the states
* `K`: the scalars, the weights of the kernel
* `[Semiring K]`: the sums and products of the kernels
* `k`: the kernel
* `Z`: the set into which the transitions are kept
* `[DecidablePred (· ∈ Z)]`: membership is decidable
* `x`: the state

The result is the equation of the two measures. -/
theorem restrictTo_eq_bind (k : Kern K X X) (Z : Set X) [DecidablePred (· ∈ Z)] (x : X) :
    restrictTo k Z x = Meas.bind (k x) fun y => if y ∈ Z then Meas.pure y else 0 := by
  classical
  ext b
  rw [Meas.bind_apply, restrictTo, Finsupp.filter_apply, Meas.expect, Finsupp.sum]
  by_cases hb : b ∈ Z
  · simp only [hb, ↓reduceIte]
    rw [Finset.sum_eq_single b]
    · simp [hb, Meas.pure]
    · intro y _ hyb
      by_cases hy : y ∈ Z <;> simp [hy, Meas.pure, hyb]
    · intro hb'
      simp [Finsupp.notMem_support_iff.1 hb']
  · simp only [hb, ↓reduceIte]
    refine (Finset.sum_eq_zero fun y _ => ?_).symm
    by_cases hy : y ∈ Z
    · have hyb : y ≠ b := fun e => hb (e ▸ hy)
      simp [hy, Meas.pure, hyb]
    · simp [hy]

/-- **lumping commutes with restriction** to a saturated set.

* `X`, `Y`: the fine states and the cells
* `K`: the scalars
* `[Semiring K]`: the sums and products of the kernels
* `p`: the lumping
* `k`, `k'`: the fine and the coarse kernel
* `hp`: the lumping is exact, `p_* (k x) = k' (p x)`
* `Z`, `Z'`: the fine and the coarse set
* `[DecidablePred (· ∈ Z)]`, `[DecidablePred (· ∈ Z')]`: membership is decidable
* `hZ`: `Z` is saturated, `Z = p⁻¹(Z′)`
* `x`: the fine state

The result is `p_* (restrictTo k Z x) = restrictTo k' Z' (p x)`. -/
theorem restrictTo_lump (p : X → Y) {k : Kern K X X} {k' : Kern K Y Y}
    (hp : ∀ x, Meas.map p (k x) = k' (p x)) (Z : Set X) (Z' : Set Y) [DecidablePred (· ∈ Z)]
    [DecidablePred (· ∈ Z')] (hZ : Saturated p Z Z') (x : X) :
    Meas.map p (restrictTo k Z x) = restrictTo k' Z' (p x) := by
  rw [restrictTo_eq_bind, restrictTo_eq_bind, ← hp x, Meas.map_eq_bind, Meas.bind_assoc,
    Meas.map_eq_bind, Meas.bind_assoc]
  refine Meas.expect_congr fun y _ => ?_
  rw [Meas.pure_bind]
  by_cases hz : y ∈ Z
  · simp [hz, (hZ y).1 hz, Meas.pure_bind]
  · simp only [hz, (hZ y).not.1 hz, ↓reduceIte]
    simp [Meas.bind]

/-- **the commuting square**: under exact lumping and a saturated eliminated set, eliminating on
the fine states and then lumping gives the kernel of lumping and then eliminating on the coarse
states.

* `X`, `Y`: the fine states and the cells
* `K`: the scalars
* `[Semiring K]`: the sums and products of the kernels
* `p`: the lumping, the cell of each fine state
* `rank`, `rank'`: the fine and the coarse rank
* `k`, `k'`: the fine and the coarse kernel
* `hk`, `hk'`: both kernels lower their rank
* `hp`: the lumping is exact, `p_* (k x) = k' (p x)` at every `x`
* `Z`, `Z'`: the eliminated fine and coarse states
* `[DecidablePred (· ∈ Z)]`, `[DecidablePred (· ∈ Z')]`: membership is decidable
* `hZ`: `Z` is saturated, `Z = p⁻¹(Z′)`
* `x`: the fine state

The result is `p_* (elimKernel rank k Z x) = elimKernel rank' k' Z' (p x)`. -/
theorem elimKernel_lump (p : X → Y) {rank : X → ℕ} {rank' : Y → ℕ} {k : Kern K X X}
    {k' : Kern K Y Y} (hk : RankDecreasing rank k) (hk' : RankDecreasing rank' k')
    (hp : ∀ x, Meas.map p (k x) = k' (p x)) (Z : Set X) (Z' : Set Y)
    [DecidablePred (· ∈ Z)] [DecidablePred (· ∈ Z')] (hZ : Saturated p Z Z') (x : X) :
    Meas.map p (elimKernel rank k Z x) = elimKernel rank' k' Z' (p x) := by
  induction hn : rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [elimKernel_eq Z hk x, elimKernel_eq Z' hk' (p x), ← hp x, Meas.map_eq_bind,
      Meas.bind_assoc, Meas.map_eq_bind, Meas.bind_assoc]
    refine Meas.expect_congr fun y hy => ?_
    have hlt : rank y < n := hn ▸ hk x y hy
    rw [Meas.pure_bind]
    by_cases hz : y ∈ Z
    · simp only [hz, (hZ y).1 hz, ↓reduceIte]
      rw [← Meas.map_eq_bind]
      exact ih (rank y) hlt y rfl
    · simp only [hz, (hZ y).not.1 hz, ↓reduceIte, Meas.pure_bind]

/-- the square for the constants: the eliminated constant of `c' ∘ p` is the coarse eliminated
constant composed with `p`.

* `X`, `Y`: the fine states and the cells
* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `p`: the lumping, the cell of each fine state
* `rank`, `rank'`: the fine and the coarse rank
* `k`, `k'`: the fine and the coarse kernel
* `hk`, `hk'`: both kernels lower their rank
* `hp`: the lumping is exact, `p_* (k x) = k' (p x)` at every `x`
* `Z`, `Z'`: the eliminated fine and coarse states
* `[DecidablePred (· ∈ Z)]`, `[DecidablePred (· ∈ Z')]`: membership is decidable
* `hZ`: `Z` is saturated
* `c'`: the constant on the cells

The result is `elimConst rank (c' ∘ p) k Z = elimConst rank' c' k' Z' ∘ p`. -/
theorem elimConst_lump (p : X → Y) {rank : X → ℕ} {rank' : Y → ℕ} {k : Kern K X X}
    {k' : Kern K Y Y} (hk : RankDecreasing rank k) (hk' : RankDecreasing rank' k')
    (hp : ∀ x, Meas.map p (k x) = k' (p x)) (Z : Set X) (Z' : Set Y)
    [DecidablePred (· ∈ Z)] [DecidablePred (· ∈ Z')] (hZ : Saturated p Z Z') (c' : Y → V) :
    elimConst rank (c' ∘ p) k Z = elimConst rank' c' k' Z' ∘ p :=
  linSolve_lump p (restrictTo_rankDecreasing Z hk) (restrictTo_rankDecreasing Z' hk') c'
    (restrictTo_lump p hp Z Z' hZ)

/-- the square for values: the solution of the eliminated coarse system at `p x` is the fine
solution at `x` (both paths give the full solution).  No saturation is needed.

* `X`, `Y`: the fine states and the cells
* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `p`: the lumping, the cell of each fine state
* `rank`, `rank'`: the fine and the coarse rank
* `k`, `k'`: the fine and the coarse kernel
* `hk`, `hk'`: both kernels lower their rank
* `hp`: the lumping is exact, `p_* (k x) = k' (p x)` at every `x`
* `Z`, `Z'`: the eliminated fine and coarse states
* `[DecidablePred (· ∈ Z)]`, `[DecidablePred (· ∈ Z')]`: membership is decidable
* `c'`: the constant on the cells
* `x`: the fine state

The result is the equation of the coarse eliminated solution at `p x` and the fine eliminated
solution of `c' ∘ p` at `x`. -/
theorem elim_lump_value (p : X → Y) {rank : X → ℕ} {rank' : Y → ℕ} {k : Kern K X X}
    {k' : Kern K Y Y} (hk : RankDecreasing rank k) (hk' : RankDecreasing rank' k')
    (hp : ∀ x, Meas.map p (k x) = k' (p x)) (Z : Set X) (Z' : Set Y)
    [DecidablePred (· ∈ Z)] [DecidablePred (· ∈ Z')] (c' : Y → V) (x : X) :
    linSolve rank' (elimConst rank' c' k' Z') (elimKernel rank' k' Z') (p x)
      = linSolve rank (elimConst rank (c' ∘ p) k Z) (elimKernel rank k Z) x := by
  rw [elimination Z' hk', elimination Z hk, linSolve_lump p hk hk' c' hp]
  rfl

end Square

/-! ### Aggregation after elimination -/

section Aggregation

/-- **one-sided bound of aggregation from above**: if a larger kernel `ku ≥ k` is unresolvable,
its aggregated system bounds the cell averages of the solution of `k` from above (the mirror of
`aggregation_le`).  In a formula, `E_{μ s}[V_k] ≤ V^{agg}_{ku}(s)`.

* `X`, `Y`: the fine states and the cells
* `K`, `V`: the scalars and the values
* `[Semiring K]`, `[PartialOrder K]`, `[AddCommMonoid V]`, `[PartialOrder V]`,
  `[IsOrderedAddMonoid V]`, `[Module K V]`, `[PosSMulMono K V]`, `[SMulPosMono K V]`: ordered
  scalars and an ordered module, products with non-negative factors keeping the order
* `p`: the lumping
* `μ`: the cell weights, a measure on the states of each cell
* `hμ`: the cell weights have no negative weight
* `k`, `ku`: the kernel and the larger kernel
* `rank`: the fine rank
* `hku`: `ku` lowers the rank
* `hn`: `k` has no negative weight
* `hle`: `k x ≤ ku x` at every `x`
* `hU`: `ku` is unresolvable for `p` and `μ`
* `rank'`: the rank of the cells
* `hagg`: the aggregated kernel of `ku` lowers `rank'`
* `c`: the constant
* `hc`: `c` is not negative
* `s`: the cell

The result is the inequality between the cell average of the solution of `k` and the aggregated
solution of `ku` at `s`. -/
theorem aggregation_ge {K V : Type} [Semiring K] [PartialOrder K] [AddCommMonoid V]
    [PartialOrder V] [IsOrderedAddMonoid V] [Module K V] [PosSMulMono K V] [SMulPosMono K V]
    (p : X → Y) (μ : Y → Meas K X) (hμ : ∀ s, Meas.NonNeg (μ s)) {k ku : Kern K X X}
    {rank : X → ℕ} (hku : RankDecreasing rank ku) (hn : ∀ x, Meas.NonNeg (k x))
    (hle : ∀ x, k x ≤ ku x) (hU : Unresolvable p μ ku) {rank' : Y → ℕ}
    (hagg : RankDecreasing rank' (aggKernel p μ ku)) (c : X → V) (hc : ∀ x, 0 ≤ c x) (s : Y) :
    Meas.expect (μ s) (linSolve rank c k) ≤ linSolve rank' (aggConst μ c) (aggKernel p μ ku) s := by
  rw [← aggregation p μ hU hku hagg c]
  exact Meas.expect_mono (hμ s) fun x _ => linSolve_mono_kernel rank k ku hn hle c hc x

variable {K V : Type} [Semiring K] [AddCommMonoid V] [Module K V]

/-- **elimination keeps unresolvability**, for cell weights supported on their cells with image
the point mass, a saturated eliminated set and a rank constant on cells.

* `X`, `Y`: the fine states and the cells
* `K`: the scalars
* `[Semiring K]`: the sums and products of the kernels
* `p`: the lumping
* `μ`: the cell weights
* `rank`: the fine rank
* `k`: the kernel
* `hk`: `k` lowers the rank
* `hU`: `k` is unresolvable (`k x = (p_* k x) >>= μ`)
* `hμ`: the image of each cell weight is the point mass at its cell
* `hsupp`: each cell weight charges only states of its cell
* `hr`: the rank is constant on cells
* `Z`, `Z'`: the eliminated fine and coarse states
* `[DecidablePred (· ∈ Z)]`, `[DecidablePred (· ∈ Z')]`: membership is decidable
* `hZ`: `Z` is saturated

The result is that the first-arrival kernel `elimKernel rank k Z` is unresolvable. -/
theorem Unresolvable.elimKernel (p : X → Y) (μ : Y → Meas K X) {rank : X → ℕ} {k : Kern K X X}
    (hk : RankDecreasing rank k) (hU : Unresolvable p μ k)
    (hμ : ∀ s, Meas.map p (μ s) = Meas.pure s) (hsupp : ∀ s, ∀ y ∈ (μ s).support, p y = s)
    (hr : ∀ y y', p y = p y' → rank y = rank y') (Z : Set X) (Z' : Set Y)
    [DecidablePred (· ∈ Z)] [DecidablePred (· ∈ Z')] (hZ : Saturated p Z Z') :
    Unresolvable p μ (SafeAgents.elimKernel rank k Z) := by
  obtain ⟨G, hG⟩ : ∃ G : Y → Meas K X, ∀ s,
      G s = Meas.bind (μ s) fun y => if y ∈ Z then SafeAgents.elimKernel rank k Z y
        else Meas.pure y := ⟨_, fun _ => rfl⟩
  intro x
  induction hn : rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    have hE : SafeAgents.elimKernel rank k Z x = Meas.bind (Meas.map p (k x)) G := by
      rw [elimKernel_eq Z hk x]
      conv_lhs => rw [hU x]
      rw [Meas.bind_assoc]
      exact congrArg _ (funext fun s => (hG s).symm)
    -- the continuation from a cell that the kernel reaches spreads its mass by the weights
    have hF : ∀ s ∈ (Meas.map p (k x)).support, G s = Meas.bind (Meas.map p (G s)) μ := by
      intro s hs
      classical
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hs)
      by_cases hz : p x' ∈ Z'
      · have hin : ∀ y ∈ (μ (p x')).support, y ∈ Z := fun y hy => (hZ y).2 (hsupp _ y hy ▸ hz)
        have hG' : G (p x') = Meas.bind (μ (p x')) (SafeAgents.elimKernel rank k Z) := by
          rw [hG]
          exact Meas.expect_congr fun y hy => by simp [hin y hy]
        rw [hG']
        conv_lhs => rw [Meas.bind_eq_expect]
        rw [Meas.expect_congr (g := fun y => Meas.bind (Meas.map p
          (SafeAgents.elimKernel rank k Z y)) μ) fun y hy => ih (rank y)
            (hn ▸ (hr y x' (hsupp _ y hy) ▸ hk x x' hx')) y rfl,
          ← Meas.bind_eq_expect, ← Meas.bind_assoc, ← Meas.map_bind]
      · have hout : ∀ y ∈ (μ (p x')).support, y ∉ Z := fun y hy h =>
          hz (hsupp _ y hy ▸ (hZ y).1 h)
        have hG' : G (p x') = μ (p x') := by
          rw [hG]
          exact (Meas.expect_congr fun y hy => by simp [hout y hy]).trans (Meas.bind_pure _)
        rw [hG', hμ, Meas.pure_bind]
    calc SafeAgents.elimKernel rank k Z x = Meas.bind (Meas.map p (k x)) G := hE
      _ = Meas.bind (Meas.map p (k x)) fun s => Meas.bind (Meas.map p (G s)) μ :=
          Meas.expect_congr fun s hs => hF s hs
      _ = Meas.bind (Meas.map p (Meas.bind (Meas.map p (k x)) G)) μ := by
          rw [Meas.map_bind, Meas.bind_assoc]
      _ = _ := by rw [← hE]

/-- **aggregation after elimination** (Lemma 14 after elimination): under these hypotheses the
cell averages of the fine solution solve the aggregated eliminated system.

* `X`, `Y`: the fine states and the cells
* `K`, `V`: the scalars and the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `p`: the lumping
* `μ`: the cell weights
* `rank`: the fine rank
* `k`: the kernel
* `hk`: `k` lowers the rank
* `hU`: `k` is unresolvable
* `hμ`: the image of each cell weight is the point mass at its cell
* `hsupp`: each cell weight charges only states of its cell
* `hr`: the rank is constant on cells
* `Z`, `Z'`: the eliminated fine and coarse states
* `[DecidablePred (· ∈ Z)]`, `[DecidablePred (· ∈ Z')]`: membership is decidable
* `hZ`: `Z` is saturated
* `rank'`: the rank of the cells
* `hagg`: the aggregated eliminated kernel lowers `rank'`
* `c`: the constant

The result is the equation `s ↦ E_{μ s}[linSolve rank c k]` `=` the solution of the aggregated
eliminated system. -/
theorem aggregation_elim (p : X → Y) (μ : Y → Meas K X) {rank : X → ℕ} {k : Kern K X X}
    (hk : RankDecreasing rank k) (hU : Unresolvable p μ k)
    (hμ : ∀ s, Meas.map p (μ s) = Meas.pure s) (hsupp : ∀ s, ∀ y ∈ (μ s).support, p y = s)
    (hr : ∀ y y', p y = p y' → rank y = rank y') (Z : Set X) (Z' : Set Y)
    [DecidablePred (· ∈ Z)] [DecidablePred (· ∈ Z')] (hZ : Saturated p Z Z') {rank' : Y → ℕ}
    (hagg : RankDecreasing rank' (aggKernel p μ (SafeAgents.elimKernel rank k Z))) (c : X → V) :
    (fun s => Meas.expect (μ s) (linSolve rank c k))
      = linSolve rank' (aggConst μ (elimConst rank c k Z))
          (aggKernel p μ (SafeAgents.elimKernel rank k Z)) := by
  rw [← elimination Z hk c]
  exact aggregation p μ (hU.elimKernel p μ hk hμ hsupp hr Z Z' hZ)
    (elimKernel_rankDecreasing Z hk) hagg _

end Aggregation

/-! ### List copies (the measurement of L1)

Each list copy carries its agreement lemma with the reference object; the number of proof lines
and the hypotheses are recorded in `notes/two-level-models.md`, Section 9. -/

section Lists

variable {K V : Type} [Semiring K] [AddCommMonoid V] [Module K V]

/-- restriction depends on the set only, not on the decision procedure.

* `X`: the states
* `K`: the scalars, the weights of the kernel
* `[Semiring K]`: the sums and products of the kernels
* `k`: the kernel
* `Z`, `Z'`: the two sets
* `[DecidablePred (· ∈ Z)]`, `[DecidablePred (· ∈ Z')]`: membership is decidable
* `hZ`: `Z` and `Z'` have the same elements

The result is `restrictTo k Z = restrictTo k Z'`. -/
theorem restrictTo_congr (k : Kern K X X) (Z Z' : Set X) [DecidablePred (· ∈ Z)]
    [DecidablePred (· ∈ Z')] (hZ : ∀ x, x ∈ Z ↔ x ∈ Z') : restrictTo k Z = restrictTo k Z' := by
  obtain rfl : Z = Z' := Set.ext hZ
  congr

/-- list copy of `restrictTo`: keep the listed transitions into the states `keep`.

* `X`: the states
* `K`: the scalars, the weights of the kernel
* `[Semiring K]`: the sums and products of the kernels
* `k`: the kernel given by data
* `keep`: the states into which the transitions are kept

The result is a kernel given by data. -/
def restrictToL (k : FinKernel K X X) (keep : X → Bool) : FinKernel K X X :=
  fun x => (k x).filter keep

/-- **agreement: restriction** (no law).

* `X`: the states
* `K`: the scalars, the weights of the kernel
* `[Semiring K]`: the sums and products of the kernels
* `k`: the kernel given by data
* `keep`: the states into which the transitions are kept

The result is `(restrictToL k keep).toKern = restrictTo k.toKern {y | keep y = true}`. -/
theorem restrictToL_toKern (k : FinKernel K X X) (keep : X → Bool) :
    (restrictToL k keep).toKern = restrictTo k.toKern {y | keep y = true} := by
  funext x
  ext b
  simp [FinKernel.toKern, restrictToL, FinDist.toFinsupp_filter, restrictTo, Finsupp.filter_apply]

/-- the eliminated constant, evaluated by the table on the restricted list kernel; `keep` marks
the retained states.

* `X`: the states
* `K`: the scalars, the weights of the kernel
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `[DecidableEq X]`: the lookup in the table
* `c`: the constant
* `k`: the kernel given by data
* `keep`: the retained states
* `xs`: the states of the table, in decreasing rank
* `x`: the state

The result is the eliminated constant at `x`, an element of `V`. -/
def elimConstTable [DecidableEq X] (c : X → V) (k : FinKernel K X X) (keep : X → Bool)
    (xs : List X) (x : X) : V :=
  linTable c (restrictToL k fun y => !keep y) xs x

/-- **agreement: eliminated constant**, after the check `linClosedB` (no law).

* `X`: the states
* `K`: the scalars, the weights of the kernel
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `[DecidableEq X]`, `[DecidableEq K]`: the table and the check
* `rank`: the rank
* `c`: the constant
* `k`: the kernel given by data
* `keep`: the retained states
* `xs`: the states of the table
* `h`: the restricted kernel is closed on `xs` and lowers the rank (`linClosedB`)
* `x`: the state
* `hx`: `x ∈ xs`

The result is `elimConstTable c k keep xs x = elimConst rank c k.toKern {y | keep y = false} x`. -/
theorem elimConstTable_eq [DecidableEq X] [DecidableEq K] {rank : X → ℕ} (c : X → V)
    (k : FinKernel K X X) (keep : X → Bool) (xs : List X)
    (h : linClosedB rank (restrictToL k fun y => !keep y) xs = true) (x : X) (hx : x ∈ xs) :
    elimConstTable c k keep xs x = elimConst rank c k.toKern {y | keep y = false} x := by
  rw [elimConstTable, linTable_eq c xs h x hx, restrictToL_toKern, elimConst,
    restrictTo_congr _ _ {y | keep y = false} fun y => by simp]

/-- the states of the cell of `x` that are not terminal: what an option starting at `x`
eliminates (`cellOf` ignores the time, ruling 48).

* `X`: the states
* `C`: the cells
* `[DecidableEq C]`: equality of cells
* `cellOf`: the cell of each state
* `term`: the terminal states
* `x`: the start state of the option

The result is the set `{y | cellOf y = cellOf x ∧ term y = false}`. -/
def exitSet {C : Type} [DecidableEq C] (cellOf : X → C) (term : X → Bool) (x : X) : Set X :=
  {y | cellOf y = cellOf x ∧ term y = false}

/-- membership in `exitSet` is decidable.

* `X`: the states
* `C`: the cells
* `[DecidableEq C]`: equality of cells
* `cellOf`: the cell of each state
* `term`: the terminal states
* `x`: the start state of the option

The result is a decision procedure for `· ∈ exitSet cellOf term x`. -/
instance {C : Type} [DecidableEq C] (cellOf : X → C) (term : X → Bool) (x : X) :
    DecidablePred (· ∈ exitSet cellOf term x) :=
  fun y => inferInstanceAs (Decidable (cellOf y = cellOf x ∧ term y = false))

/-- **the termination of an option**: the law of the first arrival at a state of another cell or
at a terminal state, from `x` (a set that depends on the source):
`exitKernel x = elimKernel rank k (exitSet cellOf term x) x`.

* `X`: the states
* `K`: the scalars, the weights of the kernel
* `[Semiring K]`: the sums and products of the kernels
* `C`: the cells
* `[DecidableEq C]`: equality of cells
* `rank`: the rank
* `k`: the kernel
* `cellOf`: the cell of each state
* `term`: the terminal states

The result is a kernel on `X`. -/
noncomputable def exitKernel {C : Type} [DecidableEq C] (rank : X → ℕ) (k : Kern K X X)
    (cellOf : X → C) (term : X → Bool) : Kern K X X :=
  fun x => elimKernel rank k (exitSet cellOf term x) x

/-- the retained states of an option that starts at `x`: another cell, or terminal.

* `X`: the states
* `C`: the cells
* `[DecidableEq C]`: equality of cells
* `cellOf`: the cell of each state
* `term`: the terminal states
* `x`: the start state of the option
* `y`: the state tested

The result is `true` iff `y` is retained. -/
def exitKeep {C : Type} [DecidableEq C] (cellOf : X → C) (term : X → Bool) (x : X) (y : X) :
    Bool :=
  !decide (cellOf y = cellOf x) || term y

/-- list copy of `exitKernel`, by the existing fuel recursion `elimKernelL`.

* `X`: the states
* `K`: the scalars, the weights of the kernel
* `[Semiring K]`: the sums and products of the kernels
* `C`: the cells
* `[DecidableEq C]`: equality of cells
* `rank`: the rank
* `k`: the kernel given by data
* `cellOf`: the cell of each state
* `term`: the terminal states

The result is a kernel given by data. -/
def exitKernelL {C : Type} [DecidableEq C] (rank : X → ℕ) (k : FinKernel K X X)
    (cellOf : X → C) (term : X → Bool) : FinKernel K X X :=
  fun x => elimKernelL rank k (exitKeep cellOf term x) x

/-- **agreement: termination of an option** (no law; from `elimKernelL_toFinsupp`).

* `X`: the states
* `K`: the scalars, the weights of the kernel
* `[Semiring K]`: the sums and products of the kernels
* `C`: the cells
* `[DecidableEq C]`: equality of cells
* `rank`: the rank
* `k`: the kernel given by data
* `cellOf`: the cell of each state
* `term`: the terminal states
* `x`: the start state

The result is the equation
`(exitKernelL rank k cellOf term x).toFinsupp = exitKernel rank k.toKern cellOf term x`. -/
theorem exitKernelL_toFinsupp {C : Type} [DecidableEq C] (rank : X → ℕ) (k : FinKernel K X X)
    (cellOf : X → C) (term : X → Bool) (x : X) :
    (exitKernelL rank k cellOf term x).toFinsupp = exitKernel rank k.toKern cellOf term x := by
  rw [exitKernelL, elimKernelL_toFinsupp, exitKernel]
  exact congrFun (elimKernel_congr _ _ fun y => by simp [exitKeep, exitSet]) x

/-- list copy of `aggKernel`: the cell weights bound with the image of the kernel,
`s ↦ μ s >>= (x ↦ p_* k x)`.

* `X`, `Y`: the fine states and the cells
* `K`: the scalars
* `[Semiring K]`: the sums and products of the kernels
* `p`: the lumping
* `μ`: the cell weights, as weighted lists
* `k`: the kernel given by data

The result is a kernel on the cells given by data. -/
def aggKernelL (p : X → Y) (μ : Y → FinDist K X) (k : FinKernel K X X) : FinKernel K Y Y :=
  fun s => (μ s).bind fun x => (k x).map p

/-- **agreement: aggregated kernel** (no law).

* `X`, `Y`: the fine states and the cells
* `K`: the scalars
* `[Semiring K]`: the sums and products of the kernels
* `p`: the lumping
* `μ`: the cell weights
* `k`: the kernel given by data

The result is `(aggKernelL p μ k).toKern = aggKernel p (μ ·).toFinsupp k.toKern`. -/
theorem aggKernelL_toKern (p : X → Y) (μ : Y → FinDist K X) (k : FinKernel K X X) :
    (aggKernelL p μ k).toKern = aggKernel p (fun s => (μ s).toFinsupp) k.toKern := by
  funext s
  simp only [aggKernelL, FinKernel.toKern, aggKernel, FinDist.toFinsupp_bind,
    FinDist.toFinsupp_map]

end Lists

/-! ### Laws of waiting times of a stretch (ruling 48)

The summary of a stretch needs two operations on the type `D` of laws: the concatenation of two
waits (the waiting times add, independently) and the mixture of listed laws with listed weights.
The class asks for exactly these, as data; the laws they obey are hypotheses of the statements
that use them.  The finite family `WaitLaw K` is an instance (`seq` and `mix`); probability
measures on `[0, ∞)` carry the same operations (convolution and mixture). -/

/-- the operations on laws of waiting times that the summary of a stretch needs.

* `K`: the scalars, the weights of a mixture
* `D`: the laws of waiting times

The result is the class of the two operations. -/
class WaitSummary (K : Type) (D : Type) where
  /-- the two waits one after another, independently -/
  cat : D → D → D
  /-- the mixture of the listed laws with the listed weights -/
  mix : FinDist K D → D

/-- the finite family: concatenation is `WaitLaw.seq`, mixture is `WaitLaw.mix`.

* `K`: the scalars
* `[Mul K]`: the products of probabilities in `seq` and `mix`

The result is the instance for `WaitLaw K`. -/
instance {K : Type} [Mul K] : WaitSummary K (WaitLaw K) :=
  ⟨WaitLaw.seq, fun d => WaitLaw.mix d id⟩

section WeightLaws

variable {K : Type} [CommSemiring K]

/-- a multiplicative weight of the finite family is multiplicative under concatenation.

* `K`: the scalars
* `[CommSemiring K]`: commutative products
* `w`: the weight of a law of waiting times of the finite family on each piece
* `a`, `b`: the two laws

The result is `weightOf w (cat a b) = weightOf w a * weightOf w b`. -/
theorem WaitLaw.weightOf_cat (w : WaitPiece K → K) (a b : WaitLaw K) :
    WaitLaw.weightOf w (WaitSummary.cat (K := K) a b)
      = WaitLaw.weightOf w a * WaitLaw.weightOf w b := by
  show (a.bind fun ps => b.map fun qs => ps ++ qs).expect _ = _
  rw [FinDist.expect_bind, WaitLaw.weightOf, WaitLaw.weightOf, ← FinDist.expect_mul_const]
  refine FinDist.expect_congr _ _ _ fun p _ _ => ?_
  rw [FinDist.expect_map, ← FinDist.expect_const_mul]
  simp [List.map_append, List.prod_append]

/-- a multiplicative weight of the finite family is linear under mixtures.

* `K`: the scalars
* `[CommSemiring K]`: commutative products
* `w`: the weight of a law of waiting times of the finite family on each piece
* `d`: the weighted list of laws

The result is `weightOf w (mix d) = E_d[weightOf w]`. -/
theorem WaitLaw.weightOf_summaryMix (w : WaitPiece K → K) (d : FinDist K (WaitLaw K)) :
    WaitLaw.weightOf w (WaitSummary.mix d) = d.expect (WaitLaw.weightOf w) := by
  show (d.bind id).expect _ = _
  rw [FinDist.expect_bind]
  rfl

/-- a multiplicative weight of the finite family gives no wait the weight one.

* `K`: the scalars
* `[CommSemiring K]`: commutative products
* `w`: the weight of a law of waiting times of the finite family on each piece

The result is `weightOf w noWait = 1`. -/
theorem WaitLaw.weightOf_noWait (w : WaitPiece K → K) :
    WaitLaw.weightOf w (NoWait.noWait : WaitLaw K) = 1 := by
  simp [WaitLaw.weightOf, WaitLaw.none]

end WeightLaws

/-! ### The joint law of landing and waits along a stretch -/

section Dur

variable {K D : Type} [Semiring K] [WaitSummary K D]

/-- one step of the joint first-arrival law: go to the landing state with its law; continue if it
is eliminated, concatenating the laws, else stop.

* `X`: the states
* `K`: the scalars
* `D`: the laws of waiting times
* `[Semiring K]`, `[WaitSummary K D]`: the arithmetic, and the concatenation of laws
* `k1`: the one-step law of the landing state and the law of the waiting time of the move
* `Z`: the eliminated states
* `[DecidablePred (· ∈ Z)]`: membership is decidable
* `x`: the state
* `v`: the joint first-arrival law from each state, used at the eliminated landing states

The result is a measure on the pairs (state, law of waiting time). -/
noncomputable def elimDurStep (k1 : X → Meas K (X × D)) (Z : Set X) [DecidablePred (· ∈ Z)]
    (x : X) (v : X → Meas K (X × D)) : Meas K (X × D) :=
  Meas.bind (k1 x) fun q =>
    if q.1 ∈ Z then Meas.map (fun r => (r.1, WaitSummary.cat (K := K) q.2 r.2)) (v q.1)
    else Meas.pure q

/-- **the joint first-arrival law** of the landing state and the law of the waiting time along
the stretch, for a one-step kernel `k1` of landing states with the laws of their moves: the
fixed point of `elimDurStep` by recursion on the rank.

* `X`: the states
* `K`: the scalars
* `D`: the laws of waiting times
* `[Semiring K]`, `[WaitSummary K D]`: the arithmetic, and the concatenation of laws
* `rank`: the rank
* `k1`: the one-step law of the landing state and the law of the move
* `Z`: the eliminated states
* `[DecidablePred (· ∈ Z)]`: membership is decidable

The result is, from each state, a measure on the pairs (first retained state, law of the waiting
time of the stretch). -/
noncomputable def elimDur (rank : X → ℕ) (k1 : X → Meas K (X × D)) (Z : Set X)
    [DecidablePred (· ∈ Z)] : X → Meas K (X × D) :=
  rankFix rank (elimDurStep k1 Z) fun _ => 0

/-- list form of one step of the joint first-arrival law.

* `X`: the states
* `K`: the scalars
* `D`: the laws of waiting times
* `[Semiring K]`, `[WaitSummary K D]`: the arithmetic, and the concatenation of laws
* `k1`: the one-step law given by data
* `keep`: the retained states
* `x`: the state
* `v`: the joint law from each state, used at the states not retained

The result is a weighted list of pairs (state, law of waiting time). -/
def elimDurStepL (k1 : FinKernel K X (X × D)) (keep : X → Bool) (x : X)
    (v : FinKernel K X (X × D)) : FinDist K (X × D) :=
  (k1 x).bind fun q =>
    if keep q.1 then FinDist.pure q
    else (v q.1).map fun r => (r.1, WaitSummary.cat (K := K) q.2 r.2)

/-- list copy of the joint first-arrival law, by the fuel recursion.

* `X`: the states
* `K`: the scalars
* `D`: the laws of waiting times
* `[Semiring K]`, `[WaitSummary K D]`: the arithmetic, and the concatenation of laws
* `rank`: the rank
* `k1`: the one-step law given by data
* `keep`: the retained states

The result is a kernel given by data from the states to the pairs (state, law). -/
def elimDurL (rank : X → ℕ) (k1 : FinKernel K X (X × D)) (keep : X → Bool) :
    FinKernel K X (X × D) :=
  rankFix rank (elimDurStepL k1 keep) fun _ => FinDist.zero

/-- **agreement: joint first-arrival law** (no law; through `rankFix_rel`).

* `X`: the states
* `K`: the scalars
* `D`: the laws of waiting times
* `[Semiring K]`, `[WaitSummary K D]`: the arithmetic, and the concatenation of laws
* `rank`: the rank
* `k1`: the one-step law given by data
* `keep`: the retained states
* `x`: the state

The result is `(elimDurL rank k1 keep x).toFinsupp = elimDur rank k1 {y | keep y = false} x`. -/
theorem elimDurL_toFinsupp (rank : X → ℕ) (k1 : FinKernel K X (X × D)) (keep : X → Bool)
    (x : X) :
    (elimDurL rank k1 keep x).toFinsupp
      = elimDur rank (fun x => (k1 x).toFinsupp) {y | keep y = false} x :=
  rankFix_rel (fun (l : FinDist K (X × D)) (m : Meas K (X × D)) => l.toFinsupp = m) rank
    (fun _ => rfl) (fun x v v' hv => by
      rw [elimDurStepL, elimDurStep, FinDist.toFinsupp_bind]
      congr 1
      funext q
      by_cases hq : keep q.1 = true
      · simp [hq, FinDist.toFinsupp_pure]
      · simp [hq, FinDist.toFinsupp_map, hv]) x

/-- the one-step kernel of landing states with the laws of their moves, of a closed form:
the image of `G.moveLaw σ x` under `m ↦ (m.dst, G.hold m)`.

* `X`: the states
* `K`: the scalars
* `D`: the laws of waiting times
* `[Semiring K]`, `[WaitSummary K D]`: the arithmetic, and the concatenation of laws
* `S`: the signature
* `G`: the form
* `σ`: the state policy that closes it

The result is a kernel given by data from the states to the pairs (state, law). -/
def EventGameForm.stepHold {S : GameSig} (G : EventGameForm S X K D) (σ : StatePolicy S X K) :
    FinKernel K X (X × D) :=
  fun x => (G.moveLaw σ x).map fun m => (m.dst, G.hold m)

/-- the joint law of the exit of an option and its waits, by the fuel recursion
(`elimDurL` with the retained states `exitKeep`).

* `X`: the states
* `K`: the scalars
* `D`: the laws of waiting times
* `[Semiring K]`, `[WaitSummary K D]`: the arithmetic, and the concatenation of laws
* `C`: the cells
* `[DecidableEq C]`: equality of cells
* `rank`: the rank
* `k1`: the one-step law given by data
* `cellOf`: the cell of each state
* `term`: the terminal states

The result is a kernel given by data from the states to the pairs (exit state, law). -/
def exitDurL {C : Type} [DecidableEq C] (rank : X → ℕ) (k1 : FinKernel K X (X × D))
    (cellOf : X → C) (term : X → Bool) : FinKernel K X (X × D) :=
  fun x => elimDurL rank k1 (exitKeep cellOf term x) x

end Dur

/-! ### The eliminated model as an event game form -/

section Macro

variable {S : GameSig} {K D : Type}

/-- the law of the waits given the landing `y`, for a joint law of landing and waits: the
mixture of the listed laws landing at `y`, with their conditional weights; no wait where the
weight of `y` is zero (model-design Section 2.10).  In a formula, with `l` the listed laws of
the entries `(y, ·)` of `d`, the result is `mix (l / mass l)`, or `noWait` if `mass l = 0`.

* `Y`: the landing states
* `K`: the scalars
* `D`: the laws of waiting times
* `[Field K]`, `[DecidableEq K]`: the division and the test of mass 0
* `[DecidableEq Y]`: the filter of the entries at `y`
* `[NoWait D]`, `[WaitSummary K D]`: the law of no wait and the mixture
* `d`: the joint law of landing and waits
* `y`: the landing state given

The result is a law of waiting time. -/
def condHold [Field K] [DecidableEq K] [DecidableEq Y] [NoWait D] [WaitSummary K D]
    (d : FinDist K (Y × D)) (y : Y) : D :=
  let l := (d.filter fun q => decide (q.1 = y)).map Prod.snd
  if l.mass = 0 then NoWait.noWait else WaitSummary.mix (l.reweight fun _ => l.mass⁻¹)

/-- the signature of the macro form: the movers of `S` with their kinds, one event type owned by
`who`, information states `Bc`, the options `O` as actions, the menu `opts` at every label.

* `S`: the fine signature, whose movers and kinds are kept
* `who`: the owner of the single event type (the deciding player)
* `Bc`: the coarse information states
* `O`: the options
* `[DecidableEq Bc]`, `[DecidableEq O]`: as a signature asks
* `opts`: the menu of options

The result is a signature. -/
def macroSig (S : GameSig) (who : S.M) (Bc O : Type) [DecidableEq Bc] [DecidableEq O]
    (opts : List O) : GameSig where
  M := S.M
  E := Unit
  B := Bc
  A := O
  kind := S.kind
  owner := fun _ => who
  menu := fun _ _ => opts

/-- the data of an elimination of a form into a macro form: the deciding player, its options and
their refinements, the cells that end an option, the terminal fine states, the state map, the
cell weights, the coarse information, terminal states and rank.

* `S`: the fine signature
* `X`: the fine states
* `K`: the scalars
* `Xc`: the coarse states
* `C`: the cells that end an option
* `Bc`: the coarse information states
* `O`: the options

The result is the type of such data. -/
structure MacroSpec (S : GameSig) (X K Xc C Bc O : Type) where
  /-- the player who chooses the option -/
  who : S.M
  /-- the options, in a fixed order -/
  opts : List O
  /-- the refinement of an option: a state policy of the fine form -/
  refine : O → StatePolicy S X K
  /-- the cell of a fine state that ends an option (the time ignored) -/
  cellOf : X → C
  /-- the terminal fine states -/
  term : X → Bool
  /-- the state map -/
  p : X → Xc
  /-- the cell weights -/
  μ : Xc → FinDist K X
  /-- the information of the movers at coarse states -/
  infoC : S.M → Xc → Bc
  /-- the terminal coarse states -/
  termC : Xc → Bool
  /-- the rank of coarse states -/
  rankC : Xc → ℕ

variable {X Xc C Bc O : Type} [Field K] [DecidableEq K] [DecidableEq C] [DecidableEq Xc]
  [DecidableEq Bc] [DecidableEq O] [NoWait D] [WaitSummary K D]

/-- **the eliminated model as an event game form**: at a coarse state that is not terminal one
draw of the single event type; the landing law of the option `o` is the mixture by the cell
weights of the images under `p` of the exit law of the fine form closed under `refine o`; the
waiting-time law of a coarse move is the conditional mixture of the concatenated laws along the
stretch, given the coarse landing state; every coarse move is a waypoint move.

* `S`: the fine signature
* `X`, `Xc`: the fine and the coarse states
* `K`: the scalars
* `D`: the laws of waiting times
* `C`, `Bc`, `O`: the cells that end an option, the coarse information states and the options
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq C]`, `[DecidableEq Xc]`, `[DecidableEq Bc]`,
  `[DecidableEq O]`: the division of the conditional laws, and the comparisons of the list copies
* `[NoWait D]`, `[WaitSummary K D]`: the law of no wait, and the concatenation and mixture of laws
* `G`: the fine form
* `M`: the data of the elimination

The result is a form over `macroSig S M.who Bc O M.opts` on the coarse states. -/
def EventGameForm.macroForm (G : EventGameForm S X K D) (M : MacroSpec S X K Xc C Bc O) :
    EventGameForm (macroSig S M.who Bc O M.opts) Xc K D where
  info := M.infoC
  pre xc := if M.termC xc then FinDist.zero else FinDist.pure ((), xc)
  land _ xc o := (M.μ xc).bind fun y =>
    (exitKernelL G.rank (G.step (M.refine o)) M.cellOf M.term y).map M.p
  hold m := condHold ((M.μ m.y).bind fun y =>
    (exitDurL G.rank (G.stepHold (M.refine m.a)) M.cellOf M.term y).map
      fun q => (M.p q.1, q.2)) m.dst
  wp _ _ := true
  rank := M.rankC

/-- the reference kernel of the macro form under a law over options, given by the fine form:
0 at a terminal coarse state, else `law xc >>= (o ↦ μ xc >>= (y ↦ p_* exitKernel_o y))`.

* `S`: the fine signature
* `X`, `Xc`: the fine and the coarse states
* `K`: the scalars
* `D`: the laws of waiting times
* `C`, `Bc`, `O`: the cells that end an option, the coarse information states and the options
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq C]`, `[DecidableEq Xc]`, `[DecidableEq Bc]`,
  `[DecidableEq O]`: the division of the conditional laws, and the comparisons of the list copies
* `[NoWait D]`, `[WaitSummary K D]`: the law of no wait, and the concatenation and mixture of laws
* `G`: the fine form
* `M`: the data of the elimination
* `law`: the law over options at each coarse state

The result is a kernel on the coarse states. -/
noncomputable def macroKernel (G : EventGameForm S X K D) (M : MacroSpec S X K Xc C Bc O)
    (law : Xc → Meas K (macroSig S M.who Bc O M.opts).A) : Kern K Xc Xc := fun xc =>
  if M.termC xc then 0 else
    Meas.bind (law xc) fun o => Meas.bind (M.μ xc).toFinsupp fun y =>
      Meas.map M.p (exitKernel G.rank (G.step (M.refine o)).toKern M.cellOf M.term y)

/-- **the closed kernel of the macro form** is the mixture, by the law over options, of the
options' mixed and lumped exit kernels of the fine form (denotations).

* `S`: the fine signature
* `X`, `Xc`: the fine and the coarse states
* `K`: the scalars
* `D`: the laws of waiting times
* `C`, `Bc`, `O`: the cells that end an option, the coarse information states and the options
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq C]`, `[DecidableEq Xc]`, `[DecidableEq Bc]`,
  `[DecidableEq O]`: the division of the conditional laws, and the comparisons of the list copies
* `[NoWait D]`, `[WaitSummary K D]`: the law of no wait, and the concatenation and mixture of laws
* `G`: the fine form
* `M`: the data of the elimination
* `σc`: the coarse state policy, a law over options
* `xc`: the coarse state

The result is the equation of the closed kernel of the macro form at `xc` and `macroKernel`. -/
theorem macroForm_step (G : EventGameForm S X K D) (M : MacroSpec S X K Xc C Bc O)
    (σc : StatePolicy (macroSig S M.who Bc O M.opts) Xc K) (xc : Xc) :
    ((G.macroForm M).step σc xc).toFinsupp
      = macroKernel G M (fun xc => (σc () xc).toFinsupp) xc := by
  rw [EventGameForm.step_toFinsupp]
  unfold macroKernel
  by_cases ht : M.termC xc = true
  · simp [EventGameForm.macroForm, ht, Meas.bind, Meas.map]
  · simp only [EventGameForm.macroForm, ht, Bool.false_eq_true, ↓reduceIte,
      FinDist.toFinsupp_pure, Meas.pure_bind]
    rw [Meas.map_eq_bind, Meas.bind_assoc]
    refine Meas.expect_congr fun o _ => ?_
    simp only [FinDist.toFinsupp_bind, FinDist.toFinsupp_map, exitKernelL_toFinsupp,
      Meas.map_eq_bind, Meas.bind_assoc, Meas.pure_bind]

end Macro

/-! ### Summaries -/

section Summary

variable {S Sc : GameSig} {K D Xc : Type} [Semiring K]

/-- **a coarse form summarises a fine first-arrival kernel** at the listed retained fine states
(named property, the consistent case of ruling 15): the image under `p` of the fine first-arrival
kernel is the coarse closed kernel at `p y` (denotations).

* `X`, `Xc`: the fine and the coarse states
* `Sc`: the coarse signature
* `K`: the scalars
* `D`: the laws of waiting times of the coarse form
* `[Semiring K]`: the arithmetic of the kernels
* `Gc`: the coarse form
* `kf`: the fine first-arrival kernel
* `p`: the state map
* `σc`: the coarse state policy
* `ys`: the retained fine states at which the summary is asked

The result is the proposition `∀ y ∈ ys, p_* (kf y) = Gc.step σc (p y)`. -/
def EventGameForm.Summarises (Gc : EventGameForm Sc Xc K D) (kf : Kern K X X) (p : X → Xc)
    (σc : StatePolicy Sc Xc K) (ys : List X) : Prop :=
  ∀ y ∈ ys, Meas.map p (kf y) = (Gc.step σc (p y)).toFinsupp

/-- binding with a constant kernel scales it by the mass.

* `K`: the scalars
* `[Semiring K]`: the arithmetic of the measures
* `α`, `β`: the outcomes of `d` and of `m`
* `d`: the measure
* `m`: the constant kernel's measure

The result is `d >>= (fun _ => m) = mass d • m`. -/
theorem Meas.bind_const {α β : Type} (d : Meas K α) (m : Meas K β) :
    Meas.bind d (fun _ => m) = Meas.mass d • m := by
  simp [Meas.bind, Meas.mass, Finsupp.sum, Finset.sum_smul]

end Summary

section MacroSummary

variable {S : GameSig} {K D : Type}
variable {X Xc C Bc O : Type} [Field K] [DecidableEq K] [DecidableEq C] [DecidableEq Xc]
  [DecidableEq Bc] [DecidableEq O] [NoWait D] [WaitSummary K D]

/-- **the macro form summarises the fine form** for an option at the listed fine states, where
the images of the option's exit laws agree at the states that the cell weights charge, the cell
weights have mass one, and the listed states are not terminal in the coarse form.

* `S`: the fine signature
* `X`, `Xc`: the fine and the coarse states
* `K`: the scalars
* `D`: the laws of waiting times
* `C`, `Bc`, `O`: the cells that end an option, the coarse information states and the options
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq C]`, `[DecidableEq Xc]`, `[DecidableEq Bc]`,
  `[DecidableEq O]`: the division of the conditional laws, and the comparisons of the list copies
* `[NoWait D]`, `[WaitSummary K D]`: the law of no wait, and the concatenation and mixture of laws
* `G`: the fine form
* `M`: the data of the elimination
* `o`: the option
* `ys`: the listed fine states
* `hlump`: at every `y ∈ ys`, the image of the exit law of `o` is the same from every state that
  the cell weight of `p y` charges as from `y`
* `hmass`: the cell weight of `p y` has mass 1
* `hnt`: `p y` is not terminal in the coarse form

The result is `Summarises` for the macro form, the exit kernel of `o`, `p`, the policy that
always chooses `o`, and `ys`. -/
theorem macroForm_summarises (G : EventGameForm S X K D) (M : MacroSpec S X K Xc C Bc O) (o : O)
    (ys : List X)
    (hlump : ∀ y ∈ ys, ∀ y' ∈ (M.μ (M.p y)).toFinsupp.support,
      Meas.map M.p (exitKernel G.rank (G.step (M.refine o)).toKern M.cellOf M.term y')
        = Meas.map M.p (exitKernel G.rank (G.step (M.refine o)).toKern M.cellOf M.term y))
    (hmass : ∀ y ∈ ys, Meas.mass (M.μ (M.p y)).toFinsupp = 1)
    (hnt : ∀ y ∈ ys, M.termC (M.p y) = false) :
    (G.macroForm M).Summarises (exitKernel G.rank (G.step (M.refine o)).toKern M.cellOf M.term)
      M.p (fun _ _ => FinDist.pure (α := (macroSig S M.who Bc O M.opts).A) o) ys := by
  intro y hy
  rw [macroForm_step]
  unfold macroKernel
  rw [hnt y hy]
  simp only [Bool.false_eq_true, ↓reduceIte]
  erw [FinDist.toFinsupp_pure, Meas.pure_bind]
  rw [Meas.bind_eq_expect, Meas.expect_congr (g := fun _ => Meas.map M.p
      (exitKernel G.rank (G.step (M.refine o)).toKern M.cellOf M.term y))
      fun y' hy' => hlump y hy y' hy', ← Meas.bind_eq_expect, Meas.bind_const, hmass y hy,
    one_smul]

/-- **the weighted macro form**: for a weight of laws that is multiplicative under concatenation,
linear under mixtures and one at no wait, and non-negative fine weights, the weighted closed
kernel of the macro form is the mixture of the lumped exit kernels of the weighted fine kernel.

* `S`: the fine signature
* `X`, `Xc`: the fine and the coarse states
* `K`: the scalars
* `D`: the laws of waiting times
* `C`, `Bc`, `O`: the cells that end an option, the coarse information states and the options
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq C]`, `[DecidableEq Xc]`, `[DecidableEq Bc]`,
  `[DecidableEq O]`: the division of the conditional laws, and the comparisons of the list copies
* `[NoWait D]`, `[WaitSummary K D]`: the law of no wait, and the concatenation and mixture of laws
* `G`: the fine form
* `M`: the data of the elimination
* `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `δ`: the weight of a law of waiting time (the metric's discount)
* `hcat`: `δ` is multiplicative under concatenation
* `hmix`: `δ` is linear under mixtures
* `hnone`: `δ noWait = 1`
* `hnn`: the fine closed kernels of the options have no negative weight
* `hμ`: the cell weights have no negative weight
* `σc`: the coarse state policy
* `xc`: the coarse state

The result is the equation of the weighted closed kernel of the macro form at `xc` and the
mixture of the lumped exit kernels of the weighted fine kernels. -/
theorem macroForm_weight [LinearOrder K] [IsStrictOrderedRing K] (G : EventGameForm S X K D)
    (M : MacroSpec S X K Xc C Bc O) (δ : D → K)
    (hcat : ∀ a b, δ (WaitSummary.cat (K := K) a b) = δ a * δ b)
    (hmix : ∀ d : FinDist K D, δ (WaitSummary.mix d) = d.expect δ)
    (hnone : δ NoWait.noWait = 1)
    (hnn : ∀ o x, (G.step (M.refine o) x).NonNeg) (hμ : ∀ xc, (M.μ xc).NonNeg)
    (σc : StatePolicy (macroSig S M.who Bc O M.opts) Xc K) (xc : Xc) :
    ((G.macroForm M).stepAt ((G.macroForm M).weight δ) σc xc).toFinsupp
      = if M.termC xc then 0 else
          Meas.bind (σc () xc).toFinsupp fun o => Meas.bind (M.μ xc).toFinsupp fun y =>
            Meas.map M.p (exitKernel G.rank (G.stepAt (G.weight δ) (M.refine o)).toKern
              M.cellOf M.term y) := by
  sorry

end MacroSummary

/-! ### Well-formedness of the macro form by evaluation (the test of L7)

`wfB` evaluates the law of the waiting time of every listed move, with the landing state of the
move as an unevaluated entry of the landing list; for the macro form, whose laws are conditional
mixtures, the kernel then runs out of memory even on small examples.  The two statements below
split the check: the clauses without the laws of waiting times, and the laws of the macro form at
every enumerated triple of a coarse state, an option and a landing state. -/

section WFChecks

variable {S : GameSig} {X K D : Type}

/-- the clauses of `wfB` except the last one (the laws of waiting times).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Semiring K]`, `[LinearOrder K]`: the arithmetic and the order of the checks
* `[Enum X]`: the states, enumerated
* `G`: the form

The result is `true` iff the clauses pass at every enumerated state. -/
def EventGameForm.wfNoHoldB [Semiring K] [LinearOrder K] [Enum X] (G : EventGameForm S X K D) :
    Bool :=
  ((Enum.elems (α := X)).all fun x => (G.pre x).nonNegB) &&
  ((Enum.elems (α := X)).all fun x => G.isTerminal x || decide ((G.pre x).mass = 1)) &&
  ((Enum.elems (α := X)).all fun x => (G.pre x).support.all fun p =>
    decide (G.menuAt p.1 p.2 ≠ []) && decide (G.menuAt p.1 p.2).Nodup) &&
  ((Enum.elems (α := X)).all fun x => (G.pre x).support.all fun p =>
    decide (S.kind (S.owner p.1) = Kind.chance → (G.menuAt p.1 p.2).length = 1)) &&
  ((Enum.elems (α := X)).all fun x => (G.pre x).support.all fun p =>
    (G.menuAt p.1 p.2).all fun a => (G.land p.1 p.2 a).isProbB) &&
  ((Enum.elems (α := X)).all fun x => (G.moves x).all fun m =>
    decide (G.rank m.dst < G.rank m.src))

/-- well-formedness from the check without the laws of waiting times and a proof for these.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Semiring K]`, `[LinearOrder K]`: as in `wfNoHoldB`
* `[Enum X]`: the states, enumerated
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the form
* `h`: the check `wfNoHoldB` passes
* `hh`: the law of waiting time of every move is well formed

The result is `G.WF`. -/
theorem EventGameForm.wf_of_wfNoHoldB [Semiring K] [LinearOrder K] [Enum X] [WaitWF D]
    (G : EventGameForm S X K D) (h : G.wfNoHoldB = true)
    (hh : ∀ m, G.IsMove m → WaitWF.WF (G.hold m)) : G.WF := by
  simp only [EventGameForm.wfNoHoldB, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, FinDist.nonNegB_iff, FinDist.isProbB_iff, Enum.forall_mem,
    FinDist.mem_support_iff] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, fun m hm => h6 m.src m ((G.mem_moves m).2 hm), hh⟩

variable {Xc C Bc O : Type} [Field K] [LinearOrder K] [DecidableEq C] [DecidableEq Xc]
  [DecidableEq Bc] [DecidableEq O] [NoWait D] [WaitSummary K D] [WaitWF D]
  [DecidablePred (WaitWF.WF : D → Prop)]

/-- the laws of waiting times of the macro form are well-formed at its moves, if they are at
every enumerated triple of a coarse state, an option of the menu and a landing state.

* `S`: the fine signature
* `X`, `Xc`: the fine and the coarse states
* `K`: the scalars
* `D`: the laws of waiting times
* `C`, `Bc`, `O`: the cells that end an option, the coarse information states and the options
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq C]`, `[DecidableEq Xc]`, `[DecidableEq Bc]`,
  `[DecidableEq O]`: as in `macroForm`
* `[LinearOrder K]`: the order of the weights
* `[NoWait D]`, `[WaitSummary K D]`: the law of no wait, and the concatenation and mixture
* `[WaitWF D]`, `[DecidablePred WaitWF.WF]`: the well-formedness of laws, decidable
* `[Enum Xc]`: the coarse states, enumerated
* `G`: the fine form
* `M`: the data of the elimination
* `h`: the check of the laws at every enumerated triple passes
* `m`: the coarse move
* `hm`: `m` is a move of the macro form

The result is that the law of waiting time of `m` is well formed. -/
theorem macroForm_hold_wf [Enum Xc] (G : EventGameForm S X K D) (M : MacroSpec S X K Xc C Bc O)
    (h : ((Enum.elems (α := Xc)).all fun y => M.opts.all fun o => (Enum.elems (α := Xc)).all
      fun d => decide (WaitWF.WF ((G.macroForm M).hold ⟨y, (), y, o, d⟩))) = true)
    (m : Move (macroSig S M.who Bc O M.opts) Xc) (hm : (G.macroForm M).IsMove m) :
    WaitWF.WF ((G.macroForm M).hold m) := by
  simp only [List.all_eq_true, decide_eq_true_eq, Enum.forall_mem] at h
  exact h m.y m.a hm.2.1 m.dst

/-- **the macro form is well-formed** (the general statement of the test of L7): the fine form
is well-formed, every refinement is a policy at its draws, every terminal fine state is retained,
the cell weights of the coarse states that are not terminal are probabilities that charge only
fine states that are not terminal, the menu of options is non-empty without repetitions, the
deciding mover is a player, the coarse rank falls along the images of the charged exits, and
the laws of waiting times are closed under concatenation and mixtures.  Without `hlive` the
statement fails (`LiveExample.not_wf`).

* `S`: the fine signature
* `X`, `Xc`: the fine and the coarse states
* `K`: the scalars
* `D`: the laws of waiting times
* `C`, `Bc`, `O`: the cells that end an option, the coarse information states and the options
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq C]`, `[DecidableEq Xc]`, `[DecidableEq Bc]`,
  `[DecidableEq O]`: as in `macroForm`
* `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `[NoWait D]`, `[WaitSummary K D]`: the law of no wait, and the concatenation and mixture
* `[WaitWF D]`, `[DecidablePred WaitWF.WF]`: the well-formedness of laws, decidable
* `G`: the fine form
* `M`: the data of the elimination
* `hG`: `G` is well formed
* `hσ`: every refinement of a listed option is a policy at the draws of `G`
* `hterm`: every terminal fine state ends an option (`M.term`)
* `hμ`: the cell weight of every coarse state that is not terminal is a probability
* `hlive`: those cell weights charge only fine states that are not terminal
* `hopts`: the menu of options is not empty and has no repetitions
* `hwho`: the deciding mover is a player
* `hrank`: the coarse rank falls along the images of the charged exits
* `hnone`: no wait is a well-formed law
* `hcat`: concatenation keeps well-formedness
* `hmix`: a mixture with probability weights of well-formed laws is well formed

The result is `(G.macroForm M).WF`. -/
theorem macroForm_wf [IsStrictOrderedRing K] (G : EventGameForm S X K D)
    (M : MacroSpec S X K Xc C Bc O) (hG : G.WF)
    (hσ : ∀ o ∈ M.opts, (M.refine o).IsPolicyAtDraws G)
    (hterm : ∀ x, G.isTerminal x = true → M.term x = true)
    (hμ : ∀ xc, M.termC xc = false → (M.μ xc).IsProb)
    (hlive : ∀ xc y, M.termC xc = false → (M.μ xc).Charges y → G.isTerminal y = false)
    (hopts : M.opts ≠ [] ∧ M.opts.Nodup) (hwho : S.kind M.who = Kind.player)
    (hrank : ∀ xc o y x', M.termC xc = false → o ∈ M.opts → (M.μ xc).Charges y →
      (exitKernelL G.rank (G.step (M.refine o)) M.cellOf M.term y).Charges x' →
      M.rankC (M.p x') < M.rankC xc)
    (hnone : WaitWF.WF (NoWait.noWait : D))
    (hcat : ∀ a b : D, WaitWF.WF a → WaitWF.WF b → WaitWF.WF (WaitSummary.cat (K := K) a b))
    (hmix : ∀ d : FinDist K D, d.IsProb → (∀ a, d.Charges a → WaitWF.WF a) →
      WaitWF.WF (WaitSummary.mix d)) :
    (G.macroForm M).WF := by
  sorry

end WFChecks

/-! ### The lumped form, and the two paths at the level of forms -/

section LumpForm

variable {S : GameSig} {K D : Type}

/-- the denotation of the closed kernel without the moves: draw, action, landing.

* `X`: the states
* `S`, `K`, `D`: the signature, the scalars and the laws of waiting times
* `[Semiring K]`: the arithmetic of the kernels
* `G`: the form
* `σ`: the state policy
* `x`: the state

The result is `G.step σ x = G.pre x >>= ((e, y) ↦ σ e y >>= (a ↦ G.land e y a))`, as measures. -/
theorem EventGameForm.step_toFinsupp' [Semiring K] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (x : X) :
    (G.step σ x).toFinsupp = Meas.bind (G.pre x).toFinsupp fun p =>
      Meas.bind (σ p.1 p.2).toFinsupp fun a => (G.land p.1 p.2 a).toFinsupp := by
  rw [EventGameForm.step_toFinsupp, Meas.map_bind]
  refine congrArg _ (funext fun p => ?_)
  rw [Meas.map_bind]
  refine congrArg _ (funext fun a => ?_)
  rw [Meas.map_map]
  exact Finsupp.mapDomain_id

/-- **the lumped form** through a representative of each cell: every datum is read at the
representative; pre-event and landing states are sent to their cells.

* `X`, `Y`: the fine states and the cells
* `S`, `K`, `D`: the signature, the scalars and the laws of waiting times
* `G`: the fine form
* `q`: the lumping, the cell of each fine state
* `rep`: the representative fine state of each cell

The result is a form on the cells. -/
def EventGameForm.lumpForm (G : EventGameForm S X K D) (q : X → Y) (rep : Y → X) :
    EventGameForm S Y K D where
  info i c := G.info i (rep c)
  pre c := (G.pre (rep c)).map fun p => (p.1, q p.2)
  land e c a := (G.land e (rep c) a).map q
  hold m := G.hold ⟨rep m.src, m.e, rep m.y, m.a, rep m.dst⟩
  wp e c := G.wp e (rep c)
  rank c := G.rank (rep c)

/-- a state policy of the fine form, read at the representatives.

* `X`, `Y`: the fine states and the cells
* `S`, `K`: the signature and the scalars
* `σ`: the fine state policy
* `rep`: the representative of each cell

The result is the state policy `(e, c) ↦ σ e (rep c)` on the cells. -/
def StatePolicy.atRep (σ : StatePolicy S X K) (rep : Y → X) : StatePolicy S Y K :=
  fun e c => σ e (rep c)

/-- **the closed kernel of the lumped form is the lumped closed kernel**, where the pre-event
and landing kernels (after the cell map) and the state policy read only the cell.

* `X`, `Y`: the fine states and the cells
* `S`, `K`, `D`: the signature, the scalars and the laws of waiting times
* `[Semiring K]`: the arithmetic of the kernels
* `G`: the fine form
* `q`: the lumping
* `rep`: the representative of each cell
* `σ`: the fine state policy
* `hpre`: the image of the pre-event kernel under the cell map reads only the cell
* `hland`: the image of the landing kernel reads only the cell
* `hσ`: the state policy reads only the cell
* `x`: the fine state

The result is `q_* (G.step σ x) = (G.lumpForm q rep).step (σ.atRep rep) (q x)`, as measures. -/
theorem lumpForm_step [Semiring K] (G : EventGameForm S X K D) (q : X → Y) (rep : Y → X)
    (σ : StatePolicy S X K)
    (hpre : ∀ x, Meas.map (fun p : S.E × X => (p.1, q p.2)) (G.pre x).toFinsupp
      = Meas.map (fun p : S.E × X => (p.1, q p.2)) (G.pre (rep (q x))).toFinsupp)
    (hland : ∀ e y a, Meas.map q (G.land e y a).toFinsupp
      = Meas.map q (G.land e (rep (q y)) a).toFinsupp)
    (hσ : ∀ e y, σ e y = σ e (rep (q y))) (x : X) :
    Meas.map q (G.step σ x).toFinsupp
      = ((G.lumpForm q rep).step (σ.atRep rep) (q x)).toFinsupp := by
  rw [EventGameForm.step_toFinsupp', EventGameForm.step_toFinsupp']
  simp only [EventGameForm.lumpForm, StatePolicy.atRep, FinDist.toFinsupp_map]
  rw [← hpre x, Meas.bind_map, Meas.map_bind]
  refine congrArg _ (funext fun p => ?_)
  rw [← hσ, Meas.map_bind]
  exact congrArg _ (funext fun a => hland p.1 p.2 a)

/-- the data of the elimination for the lumped form: read at the representatives; the cell
weights sent to the cells.

* `S`: the fine signature
* `X`, `Y`: the fine states and the cells of the lumping
* `K`: the scalars
* `D`: the laws of waiting times
* `Xc`, `C`, `Bc`, `O`: the coarse states, the cells that end an option, the coarse information
  states and the options
* `M`: the data of the elimination of the fine form
* `q`: the lumping
* `rep`: the representative of each cell

The result is the data of the elimination of the lumped form. -/
def MacroSpec.lump {Xc C Bc O : Type} (M : MacroSpec S X K Xc C Bc O) (q : X → Y)
    (rep : Y → X) : MacroSpec S Y K Xc C Bc O where
  who := M.who
  opts := M.opts
  refine o := (M.refine o).atRep rep
  cellOf c := M.cellOf (rep c)
  term c := M.term (rep c)
  p c := M.p (rep c)
  μ xc := (M.μ xc).map q
  infoC := M.infoC
  termC := M.termC
  rankC := M.rankC

/-- **the refinements and the form's data read only the cell** of `q`, through the
representative `rep` of each cell: the pre-event and landing kernels (denoted, after the cell
map), the rank, the refinements of the options, the cells that end an option, the terminal
states and the state map.  (No clause on information or on the laws of waiting times: the
statements below need none.)

* `S`: the fine signature
* `X`, `Y`: the fine states and the cells of the lumping
* `K`: the scalars
* `D`: the laws of waiting times
* `Xc`, `C`, `Bc`, `O`: the coarse states, the cells that end an option, the coarse information
  states and the options
* `[Semiring K]`: the arithmetic of the kernels
* `G`: the fine form
* `M`: the data of the elimination
* `q`: the lumping
* `rep`: the representative of each cell

The result is a proposition, the conjunction of the fields. -/
structure OptionsReadCells {Xc C Bc O : Type} [Semiring K] (G : EventGameForm S X K D)
    (M : MacroSpec S X K Xc C Bc O) (q : X → Y) (rep : Y → X) : Prop where
  /-- the representative of a cell lies in it -/
  sect : ∀ c, q (rep c) = c
  /-- the image of the pre-event kernel under the cell map is that at the representative -/
  pre : ∀ x, Meas.map (fun p : S.E × X => (p.1, q p.2)) (G.pre x).toFinsupp
    = Meas.map (fun p : S.E × X => (p.1, q p.2)) (G.pre (rep (q x))).toFinsupp
  /-- the image of the landing kernel under the cell map is that at the representative -/
  land : ∀ e y a, Meas.map q (G.land e y a).toFinsupp
    = Meas.map q (G.land e (rep (q y)) a).toFinsupp
  /-- the rank is that of the representative -/
  rank : ∀ x, G.rank (rep (q x)) = G.rank x
  /-- the refinement of every option reads only the cell -/
  refine : ∀ o e y, M.refine o e y = M.refine o e (rep (q y))
  /-- the cell that ends an option is that of the representative -/
  cellOf : ∀ x, M.cellOf (rep (q x)) = M.cellOf x
  /-- being terminal is read at the representative -/
  term : ∀ x, M.term (rep (q x)) = M.term x
  /-- the state map is read at the representative -/
  p : ∀ x, M.p (rep (q x)) = M.p x

variable {Xc C Bc O : Type} [Field K] [DecidableEq K] [DecidableEq C] [DecidableEq Xc]
  [DecidableEq Bc] [DecidableEq O] [NoWait D] [WaitSummary K D]

/-- **the two paths agree** (eliminate then lump; lump then eliminate): where the refinements
and the form's data read only the cell, the macro form of the fine form and the macro form of
the lumped form have the same landing laws (denotations; from `elimKernel_lump`).

* `S`: the fine signature
* `X`, `Y`: the fine states and the cells of the lumping
* `K`: the scalars
* `D`: the laws of waiting times
* `Xc`, `C`, `Bc`, `O`: the coarse states, the cells that end an option, the coarse information
  states and the options
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq C]`, `[DecidableEq Xc]`, `[DecidableEq Bc]`,
  `[DecidableEq O]`, `[NoWait D]`, `[WaitSummary K D]`: as in `macroForm`
* `G`: the fine form
* `M`: the data of the elimination
* `q`: the lumping
* `rep`: the representative of each cell
* `h`: the refinements and the form's data read only the cell (`OptionsReadCells`)
* `o`: the option
* `hk`: the fine closed kernel of `o` lowers the rank
* `xc`: the coarse state

The result is the equation of the landing laws of `o` at `xc` of the two macro forms. -/
theorem macro_lump_comm (G : EventGameForm S X K D) (M : MacroSpec S X K Xc C Bc O)
    (q : X → Y) (rep : Y → X) (h : OptionsReadCells G M q rep) (o : O)
    (hk : RankDecreasing G.rank (G.step (M.refine o)).toKern) (xc : Xc) :
    ((G.macroForm M).land () xc o).toFinsupp
      = (((G.lumpForm q rep).macroForm (M.lump q rep)).land () xc o).toFinsupp := by
  have hp : ∀ x, Meas.map q ((G.step (M.refine o)).toKern x)
      = ((G.lumpForm q rep).step ((M.refine o).atRep rep)).toKern (q x) :=
    lumpForm_step G q rep (M.refine o) h.pre h.land (h.refine o)
  have hkL : RankDecreasing (G.lumpForm q rep).rank
      ((G.lumpForm q rep).step ((M.refine o).atRep rep)).toKern := by
    intro c d hd
    classical
    have e := hp (rep c)
    rw [h.sect] at e
    rw [← e] at hd
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hd)
    show G.rank (rep (q x')) < G.rank (rep c)
    rw [h.rank]
    exact hk (rep c) x' hx'
  simp only [EventGameForm.macroForm, MacroSpec.lump, FinDist.toFinsupp_bind,
    FinDist.toFinsupp_map, exitKernelL_toFinsupp, Meas.bind_map]
  refine congrArg _ (funext fun y => ?_)
  have hZ : Saturated q (exitSet M.cellOf M.term y)
      (exitSet (fun c => M.cellOf (rep c)) (fun c => M.term (rep c)) (q y)) := by
    intro x
    simp [exitSet, h.cellOf, h.term]
  rw [exitKernel, exitKernel, ← elimKernel_lump q hk hkL hp _ _ hZ y, Meas.map_map]
  exact congrArg (Meas.map · _) (funext fun x => (h.p x).symm)

end LumpForm

/-! ### Exactness through the inputs (ruling 16) -/

section MacroInputs

variable {S : GameSig} {K V : Type} {Xc C Bc O : Type} [Field K] [DecidableEq K]
  [DecidableEq C] [DecidableEq Xc] [DecidableEq Bc] [DecidableEq O] [AddCommMonoid V]
  [Module K V]

/-- **the inputs of the replacement candidate at the coarse steps**, computed from the fine
form for the linear metric with the weight `w`, the contributions `cm`, the factors `κ` and the
continuation `cont`: at the option `o`, what the metric collects along the stretch (the
eliminated constant) and the image of the first-arrival kernel of the weighted kernel, both
mixed by the cell weights; at the exits, the mean of the continuation.

* `S`: the fine signature
* `X`: the fine states
* `K`, `V`: the scalars and the values
* `Xc`, `C`, `Bc`, `O`: the coarse states, the cells that end an option, the coarse information
  states and the options
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq C]`, `[DecidableEq Xc]`, `[DecidableEq Bc]`,
  `[DecidableEq O]`: as in `macroForm`
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the fine form (default laws of waiting times)
* `M`: the data of the elimination
* `w`: the weight of each fine move (the metric's discounting)
* `cm`: the contribution of each fine move
* `κ`: the factor of each fine move on the value of its landing state
* `cont`: the continuation value at the terminal fine states

The result is the inputs of the replacement candidate for the macro form. -/
noncomputable def macroInputs (G : EventGameForm S X K) (M : MacroSpec S X K Xc C Bc O)
    (w : Move S X → K) (cm : Move S X → V) (κ : Move S X → K) (cont : X → V) :
    StepInputs (macroSig S M.who Bc O M.opts) Xc K V where
  step xc _ _ o := some
    ⟨(M.μ xc).expect fun y => elimConst G.rank
        (G.linConst (M.refine o) (fun m => w m • cm m) cont)
        (G.linKernel (M.refine o) fun m => w m * κ m).toKern (exitSet M.cellOf M.term y) y,
      (M.μ xc).bind fun y => (exitKernelL G.rank (G.linKernel (M.refine o) fun m => w m * κ m)
        M.cellOf M.term y).map M.p⟩
  boundary xc _ := (M.μ xc).expect cont

/-- **exactness through the inputs** (ruling 16): with the inputs `macroInputs`, the coarse
value under the option `o` (the coarse form collects nothing itself and passes the factor one)
is the fine linear value at every retained state `y` (`ret`), where the retained states are
closed under the exits, the mixed inputs at `p y` are the fine data at `y`, a retained state
with a terminal image is terminal, and the continuation there is its mean over the cell
weights.

* `S`: the fine signature
* `X`: the fine states
* `K`, `V`: the scalars and the values
* `Xc`, `C`, `Bc`, `O`: the coarse states, the cells that end an option, the coarse information
  states and the options
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq C]`, `[DecidableEq Xc]`, `[DecidableEq Bc]`,
  `[DecidableEq O]`: as in `macroForm`
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the fine form
* `M`: the data of the elimination
* `w`: the weight of each fine move (the metric's discounting)
* `cm`: the contribution of each fine move
* `κ`: the factor of each fine move on the value of its landing state
* `cont`: the continuation value at the terminal fine states
* `o`: the option
* `hG`: the rank law of `G`
* `hσ`: the refinement of `o` charges menu actions only
* `hc`: the coarse kernel with the inputs lowers the coarse rank
* `ret`: the retained fine states
* `hret`: the exits from a retained state are retained
* `hconst`: at a retained `y` with a coarse image that is not terminal, the mixed eliminated
  constant at `p y` is the one at `y`
* `hkern`: at such `y`, the mixed image of the exit kernel at `p y` is the one at `y`
* `hterm`: a retained state with a terminal image is terminal
* `hbound`: there, the mean of the continuation over the cell weight is its value at `y`
* `y`: the fine state
* `hy`: `y` is retained

The result is the equation of the coarse value with the inputs at `p y` (weight 1, nothing
collected, factor 1) and the fine linear value `G.linValue w (M.refine o) cm κ cont y`. -/
theorem linValueRepl_macro (G : EventGameForm S X K) (M : MacroSpec S X K Xc C Bc O)
    (w : Move S X → K) (cm : Move S X → V) (κ : Move S X → K) (cont : X → V) (o : O)
    (hG : G.RankLaw) (hσ : (M.refine o).OnMenu G)
    (hc : RankDecreasing M.rankC ((G.macroForm M).replKernel (fun _ => 1)
      (macroInputs G M w cm κ cont) (fun _ _ => FinDist.pure o) (fun _ => 1)).toKern)
    (ret : X → Prop)
    (hret : ∀ y, ret y → ∀ y' ∈ (exitKernel G.rank
      (G.linKernel (M.refine o) fun m => w m * κ m).toKern M.cellOf M.term y).support, ret y')
    (hconst : ∀ y, ret y → M.termC (M.p y) = false →
      (M.μ (M.p y)).expect (fun y' => elimConst G.rank
        (G.linConst (M.refine o) (fun m => w m • cm m) cont)
        (G.linKernel (M.refine o) fun m => w m * κ m).toKern (exitSet M.cellOf M.term y') y')
      = elimConst G.rank (G.linConst (M.refine o) (fun m => w m • cm m) cont)
        (G.linKernel (M.refine o) fun m => w m * κ m).toKern (exitSet M.cellOf M.term y) y)
    (hkern : ∀ y, ret y → M.termC (M.p y) = false →
      Meas.bind (M.μ (M.p y)).toFinsupp (fun y' => Meas.map M.p (exitKernel G.rank
        (G.linKernel (M.refine o) fun m => w m * κ m).toKern M.cellOf M.term y'))
      = Meas.map M.p (exitKernel G.rank (G.linKernel (M.refine o) fun m => w m * κ m).toKern
        M.cellOf M.term y))
    (hterm : ∀ y, ret y → M.termC (M.p y) = true → G.isTerminal y = true)
    (hbound : ∀ y, ret y → M.termC (M.p y) = true → (M.μ (M.p y)).expect cont = cont y)
    (y : X) (hy : ret y) :
    (G.macroForm M).linValueRepl (fun _ => 1) (macroInputs G M w cm κ cont)
        (fun _ _ => FinDist.pure o) (fun _ => 0) (fun _ => 1) (M.p y)
      = G.linValue w (M.refine o) cm κ cont y := by
  have hkF := (G.linKernel_rankDecreasing hG (M.refine o) hσ fun m => w m * κ m).toKern
  induction hn : G.rank y using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    unfold EventGameForm.linValueRepl
    rw [linSolve_eq (rank := (G.macroForm M).rank) hc]
    by_cases ht : M.termC (M.p y) = true
    · have hyT := hterm y hy ht
      have hpc : (G.macroForm M).pre (M.p y) = FinDist.zero := by
        simp [EventGameForm.macroForm, ht]
      have hcst : (G.macroForm M).replConst (fun _ => 1) (macroInputs G M w cm κ cont)
          (fun _ _ => FinDist.pure o) (fun _ => 0) (M.p y) = cont y := by
        rw [EventGameForm.replConst, EventGameForm.isTerminal, hpc]
        have hb := hbound y hy ht
        simp only [FinDist.expect] at hb
        simp [macroInputs, FinDist.zero, FinDist.expect, hb]
      have hker : ((G.macroForm M).replKernel (fun _ => 1) (macroInputs G M w cm κ cont)
          (fun _ _ => FinDist.pure o) (fun _ => 1)).toKern (M.p y) = 0 := by
        rw [FinKernel.toKern, EventGameForm.replKernel, hpc]
        rfl
      have hpre : (G.pre y).entries = [] := by simpa [EventGameForm.isTerminal] using hyT
      have hml : (G.moveLawAt w (M.refine o) y).entries = [] := by
        simp [EventGameForm.moveLawAt, EventGameForm.moveLaw, FinDist.reweight, FinDist.bind, hpre]
      rw [hcst, hker, Meas.expect_zero, add_zero, G.linValue_eq hG w (M.refine o) hσ cm κ cont y]
      simp [FinDist.expect, hml, hyT]
    · have hf : M.termC (M.p y) = false := by simpa using ht
      have hpc : (G.macroForm M).pre (M.p y)
          = FinDist.pure (α := (macroSig S M.who Bc O M.opts).E × Xc) ((), M.p y) := by
        simp [EventGameForm.macroForm, hf]
      have hcst : (G.macroForm M).replConst (fun _ => 1) (macroInputs G M w cm κ cont)
          (fun _ _ => FinDist.pure o) (fun _ => 0) (M.p y)
          = elimConst G.rank (G.linConst (M.refine o) (fun m => w m • cm m) cont)
            (G.linKernel (M.refine o) fun m => w m * κ m).toKern (exitSet M.cellOf M.term y) y := by
        rw [EventGameForm.replConst, EventGameForm.isTerminal, hpc, ← hconst y hy hf]
        simp [macroInputs, EventGameForm.stepWith, FinDist.pure, FinDist.expect]
      have hker : ((G.macroForm M).replKernel (fun _ => 1) (macroInputs G M w cm κ cont)
          (fun _ _ => FinDist.pure o) (fun _ => 1)).toKern (M.p y)
          = Meas.map M.p (exitKernel G.rank (G.linKernel (M.refine o) fun m => w m * κ m).toKern
            M.cellOf M.term y) := by
        rw [FinKernel.toKern, EventGameForm.replKernel, hpc, ← hkern y hy hf]
        simp only [FinDist.toFinsupp_bind, FinDist.toFinsupp_pure, Meas.pure_bind,
          EventGameForm.stepWith, macroInputs, Option.getD_some, FinDist.toFinsupp_reweight,
          FinDist.toFinsupp_map, exitKernelL_toFinsupp]
        erw [FinDist.toFinsupp_pure, Meas.pure_bind]
        exact Meas.bind_pure (K := K) _
      rw [hcst, hker, Meas.expect_map]
      unfold EventGameForm.linValue
      rw [elimination_step (exitSet M.cellOf M.term y) hkF _ y]
      congr 1
      refine Meas.expect_congr fun y' hy' => ?_
      exact ih _ (hn ▸ (elimKernel_support _ hkF y y' hy').2) y' (hret y hy y' hy') rfl

end MacroInputs

end SafeAgents

/-! ### Example: a building of three rooms

Three rooms in a row, two positions in each, one human and chance, two rounds: 18 round states
and 36 intermediate states.  The specification's example has four rounds (102 states); with
four rounds the kernel does not evaluate the well-formedness of the coarse form within 9 GB, so
the horizon is two rounds here (`notes/two-level-models.md`, Section 9). -/

namespace SafeAgents.BldgExample

open SafeAgents

/-- the human's three actions and chance's single action.  It has no parameters; the result is
the type of actions. -/
inductive Act
  /-- move to the room on the left -/
  | left
  /-- move to the room on the right -/
  | right
  /-- stay in the room -/
  | stay
  /-- chance's single action -/
  | go
  deriving DecidableEq, Repr

/-- the directions of the human's sub-move.  It has no parameters; the result is the type of
directions. -/
inductive Dir
  /-- to the left -/
  | left
  /-- to the right -/
  | right
  /-- no move -/
  | stay
  deriving DecidableEq, Repr

/-- the states: `round t r s`, a round state with `t` rounds left in room `r` at position `s`;
`mid t r s a`, the state after the human's sub-move `a` in a round with `t + 1` rounds left -/
inductive St
  /-- a round state

  * `t`: the number of rounds left
  * `r`: the room
  * `s`: the position in the room -/
  | round (t : Fin 3) (r : Fin 3) (s : Fin 2)
  /-- the state after the human's sub-move, before chance's move

  * `t`: the number of rounds left after this round
  * `r`: the room
  * `s`: the position
  * `a`: the direction of the sub-move -/
  | mid (t : Fin 2) (r : Fin 3) (s : Fin 2) (a : Dir)
  deriving DecidableEq, Repr

/-- the human and chance.  It has no parameters; the result is the type of movers. -/
inductive Mv
  /-- the human, who chooses a direction -/
  | human
  /-- chance, which moves the human -/
  | nature
  deriving DecidableEq, Repr

/-- the human's choice and chance's move.  It has no parameters; the result is the type of event
types. -/
inductive Ev
  /-- the human's choice of a direction -/
  | choose
  /-- chance's move, which carries out the choice -/
  | move
  deriving DecidableEq, Repr

/-- the options of the macro form; `right0` lists `stay` with weight zero.  It has no
parameters; the result is the type of options. -/
inductive Opt
  /-- always left -/
  | left
  /-- always right -/
  | right
  /-- always stay -/
  | stay
  /-- always right, with `stay` listed with weight zero -/
  | right0
  deriving DecidableEq, Repr

/-- the signature: the human reads `(t, r)`.  It has no parameters. -/
def sig : GameSig where
  M := Mv
  E := Ev
  B := Fin 3 × Fin 3
  A := Act
  kind | .human => .player | .nature => .chance
  owner | .choose => .human | .move => .nature
  menu | .choose, _ => [.left, .right, .stay] | .move, _ => [.go]

/-- the room after a successful move.
Its arguments (unnamed) are the room and the direction; the result is a room. -/
def target : Fin 3 → Dir → Fin 3
  | 0, .right => 1
  | 1, .right => 2
  | 1, .left => 0
  | 2, .left => 1
  | r, _ => r

/-- the round index of a round state with `t ≥ 1` rounds left.
Its argument (unnamed) is the number `t` of rounds left; the result is `t − 1`. -/
def down : Fin 3 → Fin 2
  | ⟨n + 1, h⟩ => ⟨n, by omega⟩
  | ⟨0, _⟩ => 0

/-- the rank: `2t` at round states, `2t + 1` after the human's sub-move.
Its argument (unnamed) is the state. -/
def rank : St → ℕ
  | .round t _ _ => 2 * t.val
  | .mid t _ _ _ => 2 * t.val + 1

/-- chance's landing law after the sub-move `a`: the move succeeds with probability 3/4; the
landing position is 0 or 1 with probability 1/2 each.

* `t`: the number of rounds left after the round
* `r`: the room
* `a`: the direction of the sub-move

The result is a weighted list of round states. -/
def landMove (t : Fin 2) (r : Fin 3) (a : Dir) : FinDist ℚ St :=
  ⟨[(.round t.castSucc (target r a) 0, 3 / 8), (.round t.castSucc (target r a) 1, 3 / 8),
    (.round t.castSucc r 0, 1 / 8), (.round t.castSucc r 1, 1 / 8)]⟩

/-- **the fine form**: a round is the human's sub-move (no waypoint, no wait) and chance's move
(a waypoint move), which takes the time 1 from position 0 and the time 2 from position 1.
It has no parameters. -/
def form : EventGameForm sig St ℚ where
  info _ x := match x with
    | .round t r _ => (t, r)
    | .mid t r _ _ => (t.succ, r)
  pre x := match x with
    | .round t r s => if t = 0 then FinDist.zero else FinDist.pure (.choose, .round t r s)
    | .mid t r s a => FinDist.pure (.move, .mid t r s a)
  land e y a := match e, y, a with
    | .choose, .round t r s, .left => FinDist.pure (.mid (down t) r s .left)
    | .choose, .round t r s, .right => FinDist.pure (.mid (down t) r s .right)
    | .choose, .round t r s, .stay => FinDist.pure (.mid (down t) r s .stay)
    | .move, .mid t r _ a, .go => landMove t r a
    | _, _, _ => FinDist.zero
  hold m := match m.e, m.y with
    | .move, .mid _ _ s _ => if s = 0 then WaitLaw.fixed 1 else WaitLaw.fixed 2
    | _, _ => WaitLaw.none
  wp e _ := match e with | .move => true | .choose => false
  rank := rank

/-- the human's law of an option.
Its argument (unnamed) is the option; the result is a weighted list of actions. -/
def actLaw : Opt → FinDist ℚ Act
  | .left => FinDist.pure .left
  | .right => FinDist.pure .right
  | .stay => FinDist.pure .stay
  | .right0 => ⟨[(.right, 1), (.stay, 0)]⟩

/-- the refinement of an option: the human follows it at every round.

* `o`: the option

The result is a fine state policy. -/
def refine (o : Opt) : StatePolicy sig St ℚ := fun e _ => match e with
  | .choose => actLaw o
  | .move => FinDist.pure .go

/-- the room, which ends an option.  Its argument (unnamed) is the state. -/
def room : St → Fin 3
  | .round _ r _ => r
  | .mid _ r _ _ => r

/-- the terminal fine states.  Its argument (unnamed) is the state. -/
def term : St → Bool
  | .round t _ _ => decide (t = 0)
  | .mid _ _ _ _ => false

/-- the state map onto the coarse states `(t, r)`.  Its argument (unnamed) is the state. -/
def cell : St → Fin 3 × Fin 3
  | .round t r _ => (t, r)
  | .mid t r _ _ => (t.succ, r)

/-- uniform cell weights on the two positions.

* `xc`: the coarse state

The result is a weighted list of fine states. -/
def wt (xc : Fin 3 × Fin 3) : FinDist ℚ St :=
  ⟨[(.round xc.1 xc.2 0, 1 / 2), (.round xc.1 xc.2 1, 1 / 2)]⟩

/-- the options, in a fixed order.  It has no parameters. -/
def opts : List Opt := [.left, .right, .stay, .right0]

/-- the data of the elimination.  It has no parameters. -/
def spec : MacroSpec sig St ℚ (Fin 3 × Fin 3) (Fin 3) (Fin 3 × Fin 3) Opt where
  who := .human
  opts := opts
  refine := refine
  cellOf := room
  term := term
  p := cell
  μ := wt
  infoC _ xc := xc
  termC xc := decide (xc.1 = 0)
  rankC xc := xc.1.val

/-- the signature of the coarse form.  It has no parameters. -/
abbrev csig : GameSig := macroSig sig .human (Fin 3 × Fin 3) Opt opts

/-- **the coarse form**: the eliminated model on the 9 coarse states.  It has no parameters. -/
def coarse : EventGameForm csig (Fin 3 × Fin 3) ℚ := form.macroForm spec

/-- the coarse state policy that always chooses the option `o`.

* `o`: the option

The result is a coarse state policy. -/
def always (o : Opt) : StatePolicy csig (Fin 3 × Fin 3) ℚ := fun _ _ => FinDist.pure o

/-- the states in decreasing rank: 18 round states and 36 intermediate states.
It has no parameters. -/
def states : List St :=
  (List.finRange 3).reverse.flatMap fun t =>
    ((List.finRange 3).flatMap fun r => (List.finRange 2).map fun s => St.round t r s) ++
    (if h : t.val = 0 then [] else
      (List.finRange 3).flatMap fun r => (List.finRange 2).flatMap fun s =>
        [Dir.left, Dir.right, Dir.stay].map fun a => St.mid ⟨t.val - 1, by omega⟩ r s a)

/-- the fine states, enumerated by `states`.  It has no parameters. -/
instance : Enum St where
  elems := states
  complete := by
    intro x
    cases x with
    | round t r s => revert t r s; decide
    | mid t r s a => revert t r s; cases a <;> decide
  nodup := by decide

/-- there are 54 fine states.  It has no parameters. -/
theorem states_length : states.length = 54 := by decide

/-- the coarse states in decreasing rank.  It has no parameters. -/
def cstates : List (Fin 3 × Fin 3) :=
  (List.finRange 3).reverse.flatMap fun t => (List.finRange 3).map fun r => (t, r)

/-! #### The lumping -/

/-- the cells of the lumping: the position is forgotten -/
inductive Cell
  /-- the cell of the round states

  * `t`: the number of rounds left
  * `r`: the room -/
  | round (t : Fin 3) (r : Fin 3)
  /-- the cell of the states after a sub-move

  * `t`: the number of rounds left after this round
  * `r`: the room
  * `a`: the direction of the sub-move -/
  | mid (t : Fin 2) (r : Fin 3) (a : Dir)
  deriving DecidableEq, Repr

/-- the lumping.  Its argument (unnamed) is the state; the result is its cell. -/
def lump : St → Cell
  | .round t r _ => .round t r
  | .mid t r _ a => .mid t r a

/-- a representative of each cell: position 0.  Its argument (unnamed) is the cell. -/
def rep : Cell → St
  | .round t r => .round t r 0
  | .mid t r a => .mid t r 0 a

/-- the rank of a cell.  Its argument (unnamed) is the cell. -/
def rankCell : Cell → ℕ
  | .round t _ => 2 * t.val
  | .mid t _ _ => 2 * t.val + 1

/-- the cells in decreasing rank: 9 and 18.  It has no parameters. -/
def cells : List Cell :=
  (List.finRange 3).reverse.flatMap fun t =>
    ((List.finRange 3).map fun r => Cell.round t r) ++
    (if h : t.val = 0 then [] else
      (List.finRange 3).flatMap fun r =>
        [Dir.left, Dir.right, Dir.stay].map fun a => Cell.mid ⟨t.val - 1, by omega⟩ r a)

/-- the cells, enumerated by `cells`.  It has no parameters. -/
instance : Enum Cell where
  elems := cells
  complete := by
    intro x
    cases x with
    | round t r => revert t r; decide
    | mid t r a => revert t r; cases a <;> decide
  nodup := by decide

/-- the cell weights of the lumping: uniform on the two positions.
Its argument (unnamed) is the cell. -/
def wtCell : Cell → FinDist ℚ St
  | .round t r => ⟨[(.round t r 0, 1 / 2), (.round t r 1, 1 / 2)]⟩
  | .mid t r a => ⟨[(.mid t r 0 a, 1 / 2), (.mid t r 1 a, 1 / 2)]⟩

/-- the closed fine kernel of an option.

* `o`: the option

The result is a kernel given by data on the fine states. -/
def kf (o : Opt) : FinKernel ℚ St St := form.step (refine o)

/-- the lumped kernel of an option, through the representatives.

* `o`: the option

The result is a kernel given by data on the cells. -/
def kc (o : Opt) : FinKernel ℚ Cell Cell := fun c => (kf o (rep c)).map lump

/-- the round states are retained.  Its argument (unnamed) is the state. -/
def isRound : St → Bool
  | .round _ _ _ => true
  | .mid _ _ _ _ => false

/-- the round cells are retained.  Its argument (unnamed) is the cell. -/
def isRoundC : Cell → Bool
  | .round _ _ => true
  | .mid _ _ _ => false

/-- retained when the room is eliminated: the states outside room 0 and the terminal states.

* `x`: the state

The result is `true` iff `x` is retained. -/
def notRoom0 (x : St) : Bool := !decide (room x = 0) || term x

/-- retained when the odd times are eliminated: the states with an even number of rounds left.
Its argument (unnamed) is the state. -/
def evenTime : St → Bool
  | .round t _ _ => decide (t ≠ 1)
  | .mid _ _ _ _ => true

/-- the goal: room 2 at the end, read at terminal states.

* `x`: the state

The result is 1 in room 2, else 0. -/
def goal (x : St) : ℚ := if room x = 2 then 1 else 0

/-- the goal on coarse states.

* `xc`: the coarse state

The result is 1 in room 2, else 0. -/
def goalC (xc : Fin 3 × Fin 3) : ℚ := if xc.2 = 2 then 1 else 0

/-- the goal on cells.  Its argument (unnamed) is the cell. -/
def goalCell : Cell → ℚ
  | .round t r => if t = 0 ∧ r = 2 then 1 else 0
  | .mid _ _ _ => 0

/-- the factor of a fixed duration: `χ 1 = 1/2`, `χ 2 = 1/4`.

* `d`: the duration

The result is `χ d`. -/
def chi (d : ℚ) : ℚ := if d = 1 then 1 / 2 else if d = 2 then 1 / 4 else 1

/-- the discounted closed kernel of an option, with the standard weight.

* `o`: the option

The result is a kernel given by data on the fine states. -/
def kw (o : Opt) : FinKernel ℚ St St :=
  form.stepAt (form.weight (WaitLaw.discount 1 chi)) (refine o)

/-- the discounted kernel at round level: the intermediate states eliminated.

* `o`: the option

The result is a kernel given by data on the fine states. -/
def kwRound (o : Opt) : FinKernel ℚ St St := elimKernelL rank (kw o) isRound

set_option maxRecDepth 100000

/-! #### Well-formedness (the test of L7) -/

/-- the fine form is well-formed.  It has no parameters. -/
theorem form_wf : form.WF := by decide +kernel

/-- the clauses of `wfB` without the laws of waiting times hold for the coarse form, by kernel
evaluation.  It has no parameters. -/
theorem coarse_wfNoHold : coarse.wfNoHoldB = true := by decide +kernel

/-- the laws of waiting times of the coarse form are well formed at its moves.  It has no
parameters. -/
theorem coarse_hold_wf : ∀ m, coarse.IsMove m → WaitWF.WF (coarse.hold m) :=
  macroForm_hold_wf form spec (by decide +kernel)

/-- **the eliminated model is a well-formed event game form** (L7), by evaluation.
It has no parameters. -/
theorem coarse_wf : coarse.WF := coarse.wf_of_wfNoHoldB coarse_wfNoHold coarse_hold_wf

/-- the listed entries of the landing laws of the coarse form with weight zero.
It has no parameters. -/
def zeroEntries : List ℕ := opts.map fun o => (cstates.map fun xc =>
  ((coarse.land () xc o).entries.filter fun p => decide (p.2 = 0)).length).sum

/-- the listed entries of the landing laws of the coarse form.  It has no parameters. -/
def allEntries : List ℕ := opts.map fun o => (cstates.map fun xc =>
  (coarse.land () xc o).entries.length).sum

/-- **zero-weight entries** (L7): 280 of the 376 listed entries of the option `right0` have the
weight zero, none of the 312 entries of the other options.  It has no parameters. -/
theorem zeroEntries_eq : zeroEntries = [0, 0, 0, 280] ∧ allEntries = [96, 96, 120, 376] := by
  decide +kernel

/-! #### The rank laws and the exact lumping -/

/-- the closed fine kernel of every option lowers the rank.

* `o`: the option

The result is `RankDecreasingL rank (kf o)`. -/
theorem kf_rank (o : Opt) : RankDecreasingL rank (kf o) := by
  cases o <;> exact (rankDecreasingB_iff rank _).1 (by decide +kernel)

/-- the lumped kernel of every option lowers the rank of the cells.

* `o`: the option

The result is `RankDecreasingL rankCell (kc o)`. -/
theorem kc_rank (o : Opt) : RankDecreasingL rankCell (kc o) := by
  cases o <;> exact (rankDecreasingB_iff rankCell _).1 (by decide +kernel)

/-- every option is listed.

* `o`: the option

The result is `o ∈ opts`. -/
theorem mem_opts (o : Opt) : o ∈ opts := by cases o <;> decide

/-- the check of exact lumping at every option and listed state, by kernel evaluation.  It has
no parameters. -/
theorem lump_exactB : (opts.all fun o => states.all fun x =>
    FinDist.equivB ((kf o x).map lump) (kc o (lump x))) = true := by decide +kernel

/-- **the lumping of every option's closed kernel is exact**.

* `o`: the option
* `x`: the fine state

The result is `lump_* (kf o x) = kc o (lump x)`, as measures. -/
theorem lump_exact (o : Opt) (x : St) :
    Meas.map lump ((kf o).toKern x) = (kc o).toKern (lump x) := by
  have h := lump_exactB
  simp only [List.all_eq_true, FinDist.equivB_iff] at h
  rw [FinKernel.toKern, FinKernel.toKern, ← FinDist.toFinsupp_map]
  exact h o (mem_opts o) x (Enum.complete x)

/-- the intermediate states are a union of cells.  It has no parameters. -/
theorem saturated_mid : Saturated lump {y | isRound y = false} {c | isRoundC c = false} := by
  intro x; cases x <;> rfl

/-- **the commuting square on the example**: eliminating the intermediate states and lumping,
in either order.

* `o`: the option
* `x`: the fine state

The result is the equation of the two kernels at `x` and at `lump x`. -/
theorem square (o : Opt) (x : St) :
    Meas.map lump (elimKernel rank (kf o).toKern {y | isRound y = false} x)
      = elimKernel rankCell (kc o).toKern {c | isRoundC c = false} (lump x) :=
  elimKernel_lump lump (kf_rank o).toKern (kc_rank o).toKern (lump_exact o) _ _ saturated_mid x

/-- the square, evaluated on the list copies at the listed states.  It has no parameters. -/
theorem square_evalB : (opts.all fun o => states.all fun x =>
    FinDist.equivB ((elimKernelL rank (kf o) isRound x).map lump)
      (elimKernelL rankCell (kc o) isRoundC (lump x))) = true := by decide +kernel

/-! #### Elimination in two orders -/

/-- eliminating the intermediate states and the room 0, in either order.

* `o`: the option

The result is the equation of the two kernels. -/
theorem two_orders (o : Opt) :
    elimKernel rank (elimKernel rank (kf o).toKern {y | isRound y = false}) {y | notRoom0 y = false}
      = elimKernel rank (elimKernel rank (kf o).toKern {y | notRoom0 y = false})
          {y | isRound y = false} :=
  elimKernel_comm (kf_rank o).toKern _ _

/-- the check of two orders at one option and one state, on the list copies: the intermediate
states and the room 0; the intermediate states and the odd times; each also against the
elimination of the union at once.

* `o`: the option
* `x`: the fine state

The result is `true` iff the four comparisons hold. -/
def twoOrdersB (o : Opt) (x : St) : Bool :=
  FinDist.equivB (elimKernelL rank (elimKernelL rank (kf o) isRound) notRoom0 x)
      (elimKernelL rank (elimKernelL rank (kf o) notRoom0) isRound x) &&
  FinDist.equivB (elimKernelL rank (elimKernelL rank (kf o) isRound) notRoom0 x)
      (elimKernelL rank (kf o) (fun y => isRound y && notRoom0 y) x) &&
  FinDist.equivB (elimKernelL rank (elimKernelL rank (kf o) isRound) evenTime x)
      (elimKernelL rank (elimKernelL rank (kf o) evenTime) isRound x) &&
  FinDist.equivB (elimKernelL rank (elimKernelL rank (kf o) isRound) evenTime x)
      (elimKernelL rank (kf o) (fun y => isRound y && evenTime y) x)

/-- the two orders, evaluated at the 18 round states for the options without zero-weight
entries (one evaluation per state: a single evaluation over the list of states exceeds 7 GB).

* `o`: the option
* `ho`: `o` is not `right0`
* `t`, `r`, `s`: the rounds left, the room and the position of the round state

The result is `twoOrdersB o (.round t r s) = true`. -/
theorem two_orders_eval (o : Opt) (ho : o ≠ .right0) (t r : Fin 3) (s : Fin 2) :
    twoOrdersB o (.round t r s) = true := by
  cases o <;> first
    | exact absurd rfl ho
    | (fin_cases t <;> fin_cases r <;> fin_cases s <;> decide +kernel)

set_option maxHeartbeats 4000000 in
/-- the two orders for the option with zero-weight entries, at the 18 round states (its lists are
longer: the evaluation exceeds the default limit of heartbeats).

* `t`, `r`, `s`: the rounds left, the room and the position of the round state

The result is `twoOrdersB .right0 (.round t r s) = true`. -/
theorem two_orders_eval_right0 (t r : Fin 3) (s : Fin 2) :
    twoOrdersB .right0 (.round t r s) = true := by
  fin_cases t <;> fin_cases r <;> fin_cases s <;> decide +kernel

/-! #### The value of the goal, fine and coarse -/

/-- **the fine value**: under `right`, room 2 is reached from room 0 in two rounds with
probability 9/16, from both positions.

* `s`: the position in room 0

The result is the equation of the fine value under `right` at `round 2 0 s` and 9/16. -/
theorem reach_fine (s : Fin 2) :
    form.linValue (fun _ => 1) (refine .right) (fun _ => 0) (fun _ => 1) goal (.round 2 0 s)
      = 9 / 16 := by
  unfold EventGameForm.linValue
  rw [← linTable_eq (rank := form.rank) _ states (by decide +kernel) _ (Enum.complete _)]
  revert s
  decide +kernel

/-- **the coarse value** at `(2, 0)` is the fine value.  It has no parameters. -/
theorem reach_coarse :
    coarse.linValue (fun _ => 1) (always .right) (fun _ => 0) (fun _ => 1) goalC (2, 0)
      = 9 / 16 := by
  unfold EventGameForm.linValue
  rw [← linTable_eq (rank := coarse.rank) _ cstates (by decide +kernel) _ (by decide)]
  decide +kernel

/-! #### The coarse form summarises the fine form -/

/-- the round states that are not terminal.  It has no parameters. -/
def decisionStates : List St :=
  (List.finRange 2).flatMap fun t => (List.finRange 3).flatMap fun r =>
    (List.finRange 2).map fun s => St.round t.succ r s

/-- the check that the exit laws of an option from the two positions of a cell have the same
image.

* `o`: the option
* `t`: the number of rounds left, minus one
* `r`: the room

The result is `true` iff the two images agree. -/
def summarisesB (o : Opt) (t : Fin 2) (r : Fin 3) : Bool :=
  FinDist.equivB ((exitKernelL rank (kf o) room term (.round t.succ r 1)).map cell)
    ((exitKernelL rank (kf o) room term (.round t.succ r 0)).map cell)

/-- the check `summarisesB` passes everywhere, by kernel evaluation.

* `o`: the option
* `t`: the number of rounds left, minus one
* `r`: the room

The result is `summarisesB o t r = true`. -/
theorem summarises_eval (o : Opt) (t : Fin 2) (r : Fin 3) : summarisesB o t r = true := by
  fin_cases t <;> fin_cases r <;> cases o <;> decide +kernel

/-- **the coarse form summarises the fine form** for every option, at the round states that
are not terminal (the consistent case of ruling 15).

* `o`: the option

The result is `Summarises` for the coarse form, the exit kernel of `o`, `cell`, `always o` and
`decisionStates`. -/
theorem coarse_summarises (o : Opt) :
    coarse.Summarises (exitKernel rank (kf o).toKern room term) cell (always o)
      decisionStates := by
  have key : ∀ t r,
      Meas.map cell (exitKernel rank (kf o).toKern room term (.round (Fin.succ t) r 1))
        = Meas.map cell (exitKernel rank (kf o).toKern room term (.round (Fin.succ t) r 0)) := by
    intro t r
    have h := summarises_eval o t r
    rw [summarisesB, FinDist.equivB_iff, FinDist.toFinsupp_map, FinDist.toFinsupp_map,
      exitKernelL_toFinsupp, exitKernelL_toFinsupp] at h
    exact h
  have mem : ∀ y ∈ decisionStates, ∃ t r s, y = St.round (Fin.succ t) r s := by
    intro y hy
    simp only [decisionStates, List.mem_flatMap, List.mem_map] at hy
    obtain ⟨t, -, r, -, s, -, rfl⟩ := hy
    exact ⟨t, r, s, rfl⟩
  refine macroForm_summarises form spec o decisionStates (fun y hy y' hy' => ?_)
    (fun y hy => ?_) (fun y hy => ?_)
  · obtain ⟨t, r, s, rfl⟩ := mem y hy
    obtain ⟨w, hw, -⟩ := FinDist.charges_of_mem_support hy'
    simp only [spec, cell, wt, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hw
    have hs : ∀ s : Fin 2, s = 0 ∨ s = 1 := by decide
    rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rcases hs s with rfl | rfl
      · rfl
      · exact (key t r).symm
    · rcases hs s with rfl | rfl
      · exact key t r
      · rfl
  · rw [FinDist.mass_toFinsupp]
    simp only [spec, wt, FinDist.mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num
  · obtain ⟨t, r, s, rfl⟩ := mem y hy
    simp [spec, cell, Fin.succ_ne_zero]

/-! #### Discounting: unresolvable at round level, not exactly lumpable -/

/-- the discounted round-level kernel of `right` lowers the rank.  It has no parameters. -/
theorem kwRound_rank : RankDecreasingL rank (kwRound .right) :=
  (rankDecreasingB_iff rank _).1 (by decide +kernel)

/-- its aggregated kernel lowers the rank of the cells.  It has no parameters. -/
theorem kwAgg_rank : RankDecreasingL rankCell (aggKernelL lump wtCell (kwRound .right)) :=
  (rankDecreasingB_iff rankCell _).1 (by decide +kernel)

/-- the check of unresolvability of the discounted round-level kernel, by kernel evaluation.
It has no parameters. -/
theorem kwRound_unresolvableB : (states.all fun x =>
    FinDist.equivB (kwRound .right x) (((kwRound .right x).map lump).bind wtCell)) = true := by
  decide +kernel

/-- **with the standard weight the round-level kernel is unresolvable** for the uniform cell
weights.  It has no parameters. -/
theorem kwRound_unresolvable :
    Unresolvable lump (fun c => (wtCell c).toFinsupp) (kwRound .right).toKern := by
  intro x
  have h := kwRound_unresolvableB
  simp only [List.all_eq_true, FinDist.equivB_iff] at h
  rw [FinKernel.toKern, ← FinDist.toFinsupp_map, ← FinDist.toFinsupp_bind]
  exact h x (Enum.complete x)

/-- before the intermediate states are eliminated the discounted kernel is not unresolvable:
from a round state the cell of the intermediate state is entered at one position only.
It has no parameters. -/
theorem kw_not_unresolvable :
    ¬ Unresolvable lump (fun c => (wtCell c).toFinsupp) (kw .right).toKern := by
  intro h
  have h1 : FinDist.equivB (kw .right (.round 2 0 0))
      (((kw .right (.round 2 0 0)).map lump).bind wtCell) = true := by
    rw [FinDist.equivB_iff, FinDist.toFinsupp_bind, FinDist.toFinsupp_map]
    exact h (.round 2 0 0)
  revert h1
  decide +kernel

/-- **the round-level kernel is not exactly lumpable**: the images from the two positions of
one cell differ.  It has no parameters. -/
theorem kwRound_not_lumpable :
    Meas.map lump ((kwRound .right).toKern (.round 2 0 0))
      ≠ Meas.map lump ((kwRound .right).toKern (.round 2 0 1)) := by
  intro h
  have h1 : FinDist.equivB ((kwRound .right (.round 2 0 0)).map lump)
      ((kwRound .right (.round 2 0 1)).map lump) = true := by
    rw [FinDist.equivB_iff, FinDist.toFinsupp_map, FinDist.toFinsupp_map]
    exact h
  revert h1
  decide +kernel

/-- the discounted constant: the goal at terminal states.

* `x`: the state

The result is the goal at `x` if `x` is terminal, else 0. -/
def goalConst (x : St) : ℚ := if term x then goal x else 0

/-- the discounted values at the two positions differ: 27/256 and 27/512.  It has no parameters. -/
theorem disc_fine :
    linSolve rank goalConst (kwRound .right).toKern (.round 2 0 0) = 27 / 256 ∧
    linSolve rank goalConst (kwRound .right).toKern (.round 2 0 1) = 27 / 512 := by
  rw [← linTable_eq _ states (by decide +kernel) _ (by decide),
    ← linTable_eq _ states (by decide +kernel) _ (by decide)]
  decide +kernel

/-- the aggregated system at the cell `(2, 0)`: 81/1024, the mean of the two values.
It has no parameters. -/
theorem disc_agg :
    linSolve rankCell (aggConst (fun c => (wtCell c).toFinsupp) goalConst)
      (aggKernel lump (fun c => (wtCell c).toFinsupp) (kwRound .right).toKern) (.round 2 0)
      = 81 / 1024 := by
  rw [← congrFun (aggregation lump _ kwRound_unresolvable kwRound_rank.toKern
    (by rw [← aggKernelL_toKern]; exact kwAgg_rank.toKern) goalConst) (.round 2 0)]
  simp only [wtCell, FinDist.expect_toFinsupp, FinDist.expect, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, disc_fine.1, disc_fine.2]
  norm_num

/-- the same number by the table on the list copy of the aggregated kernel.
It has no parameters. -/
theorem disc_agg_table :
    linTable (fun c => (wtCell c).expect goalConst) (aggKernelL lump wtCell (kwRound .right))
      cells (.round 2 0) = 81 / 1024 := by decide +kernel

/-! #### The variant with doors: neither exactly lumpable nor unresolvable -/

/-- the signature of the variant: the human also reads the position.  It has no parameters. -/
def sigObs : GameSig where
  M := Mv
  E := Ev
  B := Fin 3 × Fin 3 × Fin 2
  A := Act
  kind | .human => .player | .nature => .chance
  owner | .choose => .human | .move => .nature
  menu | .choose, _ => [.left, .right, .stay] | .move, _ => [.go]

/-- the position next to the door of a direction, and the position at which the next room is
entered.  Its argument (unnamed) is the direction. -/
def doorSide : Dir → Fin 2
  | .left => 0
  | _ => 1

/-- chance's landing law in the variant: through the door with probability 1 from the door side
and 1/2 from the far side, entering the next room at the side next to that door; otherwise the
state stays.

* `t`: the number of rounds left after the round
* `r`: the room
* `s`: the position
* `a`: the direction of the sub-move

The result is a weighted list of round states. -/
def landObs (t : Fin 2) (r : Fin 3) (s : Fin 2) (a : Dir) : FinDist ℚ St :=
  if target r a = r then FinDist.pure (.round t.castSucc r s)
  else if s = doorSide a then FinDist.pure (.round t.castSucc (target r a) (1 - doorSide a))
  else ⟨[(.round t.castSucc (target r a) (1 - doorSide a), 1 / 2),
    (.round t.castSucc r s, 1 / 2)]⟩

/-- **the variant**: the human reads the position, and the doors are at the sides.
It has no parameters. -/
def formObs : EventGameForm sigObs St ℚ where
  info _ x := match x with
    | .round t r s => (t, r, s)
    | .mid t r s _ => (t.succ, r, s)
  pre x := match x with
    | .round t r s => if t = 0 then FinDist.zero else FinDist.pure (.choose, .round t r s)
    | .mid t r s a => FinDist.pure (.move, .mid t r s a)
  land e y a := match e, y, a with
    | .choose, .round t r s, .left => FinDist.pure (.mid (down t) r s .left)
    | .choose, .round t r s, .right => FinDist.pure (.mid (down t) r s .right)
    | .choose, .round t r s, .stay => FinDist.pure (.mid (down t) r s .stay)
    | .move, .mid t r s a, .go => landObs t r s a
    | _, _, _ => FinDist.zero
  hold m := match m.e with
    | .move => WaitLaw.fixed 1
    | .choose => WaitLaw.none
  wp e _ := match e with | .move => true | .choose => false
  rank := rank

/-- the variant is well-formed.  It has no parameters. -/
theorem formObs_wf : formObs.WF := by decide +kernel

/-- the closed kernel of the variant under `right`, at round level.  It has no parameters. -/
def kObs : FinKernel ℚ St St :=
  elimKernelL rank (formObs.step fun e _ => match e with
    | .choose => FinDist.pure .right
    | .move => FinDist.pure .go) isRound

/-- the round-level kernel of the variant lowers the rank.  It has no parameters. -/
theorem kObs_rank : RankDecreasingL rank kObs :=
  (rankDecreasingB_iff rank _).1 (by decide +kernel)

/-- the variant is not unresolvable at round level: the next room is entered at one side.
It has no parameters. -/
theorem kObs_not_unresolvable :
    ¬ Unresolvable lump (fun c => (wtCell c).toFinsupp) kObs.toKern := by
  intro h
  have h1 : FinDist.equivB (kObs (.round 2 0 1))
      (((kObs (.round 2 0 1)).map lump).bind wtCell) = true := by
    rw [FinDist.equivB_iff, FinDist.toFinsupp_bind, FinDist.toFinsupp_map]
    exact h (.round 2 0 1)
  revert h1
  decide +kernel

/-- the variant is not exactly lumpable at round level.  It has no parameters. -/
theorem kObs_not_lumpable :
    Meas.map lump (kObs.toKern (.round 2 0 0)) ≠ Meas.map lump (kObs.toKern (.round 2 0 1)) := by
  intro h
  have h1 : FinDist.equivB ((kObs (.round 2 0 0)).map lump)
      ((kObs (.round 2 0 1)).map lump) = true := by
    rw [FinDist.equivB_iff, FinDist.toFinsupp_map, FinDist.toFinsupp_map]
    exact h
  revert h1
  decide +kernel

/-- the values of the goal in the variant from the two positions: 1/4 and 1/2.
It has no parameters. -/
theorem obs_fine :
    linSolve rank goalConst kObs.toKern (.round 2 0 0) = 1 / 4 ∧
    linSolve rank goalConst kObs.toKern (.round 2 0 1) = 1 / 2 := by
  rw [← linTable_eq _ states (by decide +kernel) _ (by decide),
    ← linTable_eq _ states (by decide +kernel) _ (by decide)]
  decide +kernel

/-- the aggregated system of the variant at the cell `(2, 0)`: 9/16.  It has no parameters. -/
theorem obs_agg :
    linSolve rankCell (aggConst (fun c => (wtCell c).toFinsupp) goalConst)
      (aggKernel lump (fun c => (wtCell c).toFinsupp) kObs.toKern) (.round 2 0) = 9 / 16 := by
  have hc : aggConst (fun c => (wtCell c).toFinsupp) goalConst
      = fun c => (wtCell c).expect goalConst := by
    funext c
    rw [aggConst, FinDist.expect_toFinsupp]
  rw [← aggKernelL_toKern, hc, ← linTable_eq _ cells (by decide +kernel) _ (by decide)]
  decide +kernel

/-- **in the variant the aggregated system overstates the cell average**: 3/8 against 9/16.
It has no parameters. -/
theorem obs_overstates :
    Meas.expect (wtCell (.round 2 0)).toFinsupp (linSolve rank goalConst kObs.toKern)
      < linSolve rankCell (aggConst (fun c => (wtCell c).toFinsupp) goalConst)
          (aggKernel lump (fun c => (wtCell c).toFinsupp) kObs.toKern) (.round 2 0) := by
  rw [obs_agg]
  simp only [wtCell, FinDist.expect_toFinsupp, FinDist.expect, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, obs_fine.1, obs_fine.2]
  norm_num

end SafeAgents.BldgExample

/-! ### Example: the hypothesis `hlive` of `macroForm_wf` -/

namespace SafeAgents.LiveExample

open SafeAgents

/-- one mover, one event type, one action.  It has no parameters. -/
def sig : GameSig where
  M := Unit
  E := Unit
  B := Unit
  A := Unit
  kind _ := .player
  owner _ := ()
  menu _ _ := [()]

/-- a type of laws of waiting times with a single law, well-formed.  It has no parameters; the
result is a type with one element. -/
inductive Wt
  /-- the single law -/
  | w
  deriving DecidableEq

/-- no wait is the single law.  It has no parameters. -/
instance : NoWait Wt := ⟨.w⟩

/-- concatenation and mixture give the single law.  It has no parameters. -/
instance : WaitSummary ℚ Wt := ⟨fun _ _ => .w, fun _ => .w⟩

/-- every law is well formed.  It has no parameters. -/
instance : WaitWF Wt := ⟨fun _ => True⟩

/-- well-formedness is decidable (it always holds).  It has no parameters. -/
instance : DecidablePred (WaitWF.WF : Wt → Prop) := fun _ => isTrue trivial

/-- the fine form: a single state, terminal.  It has no parameters. -/
def form : EventGameForm sig Unit ℚ Wt where
  info _ _ := ()
  pre _ := FinDist.zero
  land _ _ _ := FinDist.zero
  hold _ := .w
  wp _ _ := true
  rank _ := 0

/-- the elimination: one option, one coarse state that is not terminal, with the cell weight
at the terminal fine state.  It has no parameters. -/
def spec : MacroSpec sig Unit ℚ Unit Unit Unit Unit where
  who := ()
  opts := [()]
  refine _ _ _ := FinDist.pure ()
  cellOf _ := ()
  term _ := true
  p _ := ()
  μ _ := FinDist.pure ()
  infoC _ _ := ()
  termC _ := false
  rankC _ := 0

/-- **the hypotheses of `macroForm_wf` other than `hlive` hold** (those on the laws of waiting
times trivially: every law of `Wt` is well formed).  It has no parameters. -/
theorem hyps :
    form.WF ∧ (∀ o ∈ spec.opts, (spec.refine o).IsPolicyAtDraws form) ∧
    (∀ x, form.isTerminal x = true → spec.term x = true) ∧
    (∀ xc, spec.termC xc = false → (spec.μ xc).IsProb) ∧
    (spec.opts ≠ [] ∧ spec.opts.Nodup) ∧ sig.kind spec.who = Kind.player ∧
    (∀ xc o y x', spec.termC xc = false → o ∈ spec.opts → (spec.μ xc).Charges y →
      (exitKernelL form.rank (form.step (spec.refine o)) spec.cellOf spec.term y).Charges x' →
      spec.rankC (spec.p x') < spec.rankC xc) := by
  refine ⟨by decide, fun o _ => ⟨fun e y a _ => List.mem_singleton.2 rfl,
    fun x q hq => absurd hq (by simp [form, FinDist.Charges, FinDist.zero])⟩, fun _ _ => rfl,
    fun _ _ => FinDist.isProb_pure (), by decide, rfl, ?_⟩
  intro xc o y x' _ _ _ h
  obtain ⟨w, hw, -⟩ := h
  have he : (exitKernelL form.rank (form.step (spec.refine o)) spec.cellOf spec.term y).entries
      = [] := rfl
  rw [he] at hw
  exact absurd hw (by simp)

/-- **without `hlive` the macro form is not well formed**: the landing law of its only draw
has mass zero (the cell weight charges a terminal fine state).  It has no parameters. -/
theorem not_wf : ¬ (form.macroForm spec).WF := by decide +kernel

end SafeAgents.LiveExample

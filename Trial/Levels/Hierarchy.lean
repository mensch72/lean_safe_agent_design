import SafeAgents.Core.Fin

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
  `macroForm_step`, `EventGameForm.Summarises`, `macroForm_summarises`; the weighted statement
  `macroForm_weight`, without proof, is in `Trial/Levels/MacroWeight.lean`.
* **Example** `BldgExample`: three rooms with two positions each, three rounds, 78 fine states
  over ℚ.
* No `sorry`: the file is in the audit (`Audit/Sketch.lean`).
-/

namespace SafeAgents

variable {X Y : Type}

/-! ### Elimination in two orders -/

section TwoOrders

variable {K V : Type} [Semiring K] [AddCommMonoid V] [Module K V] {rank : X → ℕ} {k : Kern K X X}

/-- the first-arrival kernel depends on the eliminated set only, not on the decision procedure -/
theorem elimKernel_congr (Z Z' : Set X) [DecidablePred (· ∈ Z)] [DecidablePred (· ∈ Z')]
    (hZ : ∀ x, x ∈ Z ↔ x ∈ Z') : elimKernel rank k Z = elimKernel rank k Z' := by
  obtain rfl : Z = Z' := Set.ext hZ
  congr

/-- the same for the eliminated constant -/
theorem elimConst_congr (c : X → V) (Z Z' : Set X) [DecidablePred (· ∈ Z)]
    [DecidablePred (· ∈ Z')] (hZ : ∀ x, x ∈ Z ↔ x ∈ Z') :
    elimConst rank c k Z = elimConst rank c k Z' := by
  obtain rfl : Z = Z' := Set.ext hZ
  congr

/-- **eliminating `Z₁` and then `Z₂`** gives the kernel of eliminating `Z₁ ∪ Z₂` at once, for any
two sets: the first elimination never charges `Z₁` -/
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

/-- **elimination in either order** gives the same kernel -/
theorem elimKernel_comm (h : RankDecreasing rank k) (Z₁ Z₂ : Set X) [DecidablePred (· ∈ Z₁)]
    [DecidablePred (· ∈ Z₂)] :
    elimKernel rank (elimKernel rank k Z₁) Z₂ = elimKernel rank (elimKernel rank k Z₂) Z₁ := by
  rw [elimKernel_union h, elimKernel_union h]
  exact elimKernel_congr _ _ fun x => by rw [Set.union_comm]

/-- restricting the eliminated kernel to `Z₂` or to `Z₁ ∪ Z₂` is the same: it never charges
`Z₁` -/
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

/-- **the constant of the two-step elimination** is the constant of eliminating `Z₁ ∪ Z₂` -/
theorem elimConst_union (h : RankDecreasing rank k) (Z₁ Z₂ : Set X) [DecidablePred (· ∈ Z₁)]
    [DecidablePred (· ∈ Z₂)] (c : X → V) :
    elimConst rank (elimConst rank c k Z₁) (elimKernel rank k Z₁) Z₂
      = elimConst rank c k (Z₁ ∪ Z₂) := by
  rw [← elimConst_trans h Z₁ (Z₁ ∪ Z₂) Set.subset_union_left c, elimConst, elimConst,
    restrictTo_elimKernel_union h Z₁ Z₂]
  rfl

/-- the constant of elimination in either order is the same -/
theorem elimConst_comm (h : RankDecreasing rank k) (Z₁ Z₂ : Set X) [DecidablePred (· ∈ Z₁)]
    [DecidablePred (· ∈ Z₂)] (c : X → V) :
    elimConst rank (elimConst rank c k Z₁) (elimKernel rank k Z₁) Z₂
      = elimConst rank (elimConst rank c k Z₂) (elimKernel rank k Z₂) Z₁ := by
  rw [elimConst_union h, elimConst_union h]
  exact elimConst_congr c _ _ fun x => by rw [Set.union_comm]

/-- **the two-step eliminated system has the full solution**, in either order -/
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

/-- the eliminated set is a union of cells of `p`: membership is read through `p` -/
def Saturated (p : X → Y) (Z : Set X) (Z' : Set Y) : Prop := ∀ x, x ∈ Z ↔ p x ∈ Z'

/-- restriction as a composition -/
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

/-- **lumping commutes with restriction** to a saturated set -/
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
states -/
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
constant composed with `p` -/
theorem elimConst_lump (p : X → Y) {rank : X → ℕ} {rank' : Y → ℕ} {k : Kern K X X}
    {k' : Kern K Y Y} (hk : RankDecreasing rank k) (hk' : RankDecreasing rank' k')
    (hp : ∀ x, Meas.map p (k x) = k' (p x)) (Z : Set X) (Z' : Set Y)
    [DecidablePred (· ∈ Z)] [DecidablePred (· ∈ Z')] (hZ : Saturated p Z Z') (c' : Y → V) :
    elimConst rank (c' ∘ p) k Z = elimConst rank' c' k' Z' ∘ p :=
  linSolve_lump p (restrictTo_rankDecreasing Z hk) (restrictTo_rankDecreasing Z' hk') c'
    (restrictTo_lump p hp Z Z' hZ)

/-- the square for values: the solution of the eliminated coarse system at `p x` is the fine
solution at `x` (both paths give the full solution) -/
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
`aggregation_le`) -/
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
the point mass, a saturated eliminated set and a rank constant on cells -/
theorem Unresolvable.elimKernel (p : X → Y) (μ : Y → Meas K X) {rank : X → ℕ} {k : Kern K X X}
    (hk : RankDecreasing rank k) (hU : Unresolvable p μ k)
    (hμ : ∀ s, Meas.map p (μ s) = Meas.pure s) (hsupp : ∀ s, ∀ y ∈ (μ s).support, p y = s)
    (hr : ∀ y y', p y = p y' → rank y = rank y') (Z : Set X) (Z' : Set Y)
    [DecidablePred (· ∈ Z)] [DecidablePred (· ∈ Z')] (hZ : Saturated p Z Z') :
    Unresolvable p μ (SafeAgents.elimKernel rank k Z) := by
  classical
  have hmapbind : ∀ {α : Type} (d : Meas K α) (g : α → Meas K X),
      Meas.map p (Meas.bind d g) = Meas.bind d fun a => Meas.map p (g a) := fun d g => by
    rw [Meas.map_eq_bind, Meas.bind_assoc]
    simp only [← Meas.map_eq_bind]
  intro x
  induction hn : rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    have hE := elimKernel_eq Z hk x
    rw [hU x, Meas.bind_assoc] at hE
    rw [hE, hmapbind, Meas.bind_assoc]
    refine Meas.expect_congr fun s hs => ?_
    obtain ⟨y', hy', rfl⟩ : ∃ y' ∈ (k x).support, p y' = s := by
      have := Finsupp.mapDomain_support hs
      simpa using this
    have hlt : rank y' < n := hn ▸ hk x y' hy'
    by_cases hz : p y' ∈ Z'
    · have hcell : ∀ y ∈ (μ (p y')).support, y ∈ Z ∧ rank y < n := fun y hy =>
        ⟨(hZ y).2 (hsupp _ y hy ▸ hz), hr y y' (hsupp _ y hy) ▸ hlt⟩
      have key : (Meas.bind (μ (p y')) fun y =>
            if y ∈ Z then SafeAgents.elimKernel rank k Z y else Meas.pure y)
          = Meas.bind (μ (p y')) fun y => Meas.bind (Meas.map p
              (SafeAgents.elimKernel rank k Z y)) μ :=
        Meas.expect_congr fun y hy => by
          simp only [(hcell y hy).1, ↓reduceIte]
          exact ih _ (hcell y hy).2 y rfl
      have key2 : (Meas.bind (μ (p y')) fun y => SafeAgents.elimKernel rank k Z y)
          = Meas.bind (μ (p y')) fun y =>
              if y ∈ Z then SafeAgents.elimKernel rank k Z y else Meas.pure y :=
        Meas.expect_congr fun y hy => by simp only [(hcell y hy).1, ↓reduceIte]
      refine key.trans ?_
      rw [← Meas.bind_assoc, ← hmapbind, key2]
    · have hcell : ∀ y ∈ (μ (p y')).support, y ∉ Z := fun y hy =>
        fun h => hz (hsupp _ y hy ▸ (hZ y).1 h)
      have key : (Meas.bind (μ (p y')) fun y =>
            if y ∈ Z then SafeAgents.elimKernel rank k Z y else Meas.pure y) = μ (p y') := by
        refine Eq.trans (Meas.expect_congr (g := Meas.pure) fun y hy => ?_) (Meas.bind_pure _)
        simp only [hcell y hy, ↓reduceIte]
      rw [key, hμ, Meas.pure_bind]

/-- **aggregation after elimination** (Lemma 14 after elimination): under these hypotheses the
cell averages of the fine solution solve the aggregated eliminated system -/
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

/-- restriction depends on the set only, not on the decision procedure -/
theorem restrictTo_congr (k : Kern K X X) (Z Z' : Set X) [DecidablePred (· ∈ Z)]
    [DecidablePred (· ∈ Z')] (hZ : ∀ x, x ∈ Z ↔ x ∈ Z') : restrictTo k Z = restrictTo k Z' := by
  obtain rfl : Z = Z' := Set.ext hZ
  congr

/-- list copy of `restrictTo`: keep the listed transitions into the states `keep` -/
def restrictToL (k : FinKernel K X X) (keep : X → Bool) : FinKernel K X X :=
  fun x => (k x).filter keep

/-- **agreement: restriction** (no law) -/
theorem restrictToL_toKern (k : FinKernel K X X) (keep : X → Bool) :
    (restrictToL k keep).toKern = restrictTo k.toKern {y | keep y = true} := by
  funext x
  ext b
  simp [FinKernel.toKern, restrictToL, FinDist.toFinsupp_filter, restrictTo, Finsupp.filter_apply]

/-- the eliminated constant, evaluated by the table on the restricted list kernel; `keep` marks
the retained states -/
def elimConstTable [DecidableEq X] (c : X → V) (k : FinKernel K X X) (keep : X → Bool)
    (xs : List X) (x : X) : V :=
  linTable c (restrictToL k fun y => !keep y) xs x

/-- **agreement: eliminated constant**, after the check `linClosedB` (no law) -/
theorem elimConstTable_eq [DecidableEq X] [DecidableEq K] {rank : X → ℕ} (c : X → V)
    (k : FinKernel K X X) (keep : X → Bool) (xs : List X)
    (h : linClosedB rank (restrictToL k fun y => !keep y) xs = true) (x : X) (hx : x ∈ xs) :
    elimConstTable c k keep xs x = elimConst rank c k.toKern {y | keep y = false} x := by
  rw [elimConstTable, linTable_eq c xs h x hx, restrictToL_toKern, elimConst,
    restrictTo_congr _ _ {y | keep y = false} fun y => by simp]

/-- the states of the cell of `x` that are not terminal: what an option starting at `x`
eliminates (`cellOf` ignores the time, ruling 48) -/
def exitSet {C : Type} [DecidableEq C] (cellOf : X → C) (term : X → Bool) (x : X) : Set X :=
  {y | cellOf y = cellOf x ∧ term y = false}

instance {C : Type} [DecidableEq C] (cellOf : X → C) (term : X → Bool) (x : X) :
    DecidablePred (· ∈ exitSet cellOf term x) :=
  fun y => inferInstanceAs (Decidable (cellOf y = cellOf x ∧ term y = false))

/-- **the termination of an option**: the law of the first arrival at a state of another cell or
at a terminal state, from `x` (a set that depends on the source) -/
noncomputable def exitKernel {C : Type} [DecidableEq C] (rank : X → ℕ) (k : Kern K X X)
    (cellOf : X → C) (term : X → Bool) : Kern K X X :=
  fun x => elimKernel rank k (exitSet cellOf term x) x

/-- the retained states of an option that starts at `x` -/
def exitKeep {C : Type} [DecidableEq C] (cellOf : X → C) (term : X → Bool) (x : X) (y : X) :
    Bool :=
  !decide (cellOf y = cellOf x) || term y

/-- list copy of `exitKernel`, by the existing fuel recursion `elimKernelL` -/
def exitKernelL {C : Type} [DecidableEq C] (rank : X → ℕ) (k : FinKernel K X X)
    (cellOf : X → C) (term : X → Bool) : FinKernel K X X :=
  fun x => elimKernelL rank k (exitKeep cellOf term x) x

/-- **agreement: termination of an option** (no law; from `elimKernelL_toFinsupp`) -/
theorem exitKernelL_toFinsupp {C : Type} [DecidableEq C] (rank : X → ℕ) (k : FinKernel K X X)
    (cellOf : X → C) (term : X → Bool) (x : X) :
    (exitKernelL rank k cellOf term x).toFinsupp = exitKernel rank k.toKern cellOf term x := by
  rw [exitKernelL, elimKernelL_toFinsupp, exitKernel]
  exact congrFun (elimKernel_congr _ _ fun y => by simp [exitKeep, exitSet]) x

/-- list copy of `aggKernel`: the cell weights bound with the image of the kernel -/
def aggKernelL (p : X → Y) (μ : Y → FinDist K X) (k : FinKernel K X X) : FinKernel K Y Y :=
  fun s => (μ s).bind fun x => (k x).map p

/-- **agreement: aggregated kernel** (no law) -/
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

/-- the operations on laws of waiting times that the summary of a stretch needs -/
class WaitSummary (K : Type) (D : Type) where
  /-- the two waits one after another, independently -/
  cat : D → D → D
  /-- the mixture of the listed laws with the listed weights -/
  mix : FinDist K D → D

/-- the finite family: concatenation is `WaitLaw.seq`, mixture is `WaitLaw.mix` -/
instance {K : Type} [Mul K] : WaitSummary K (WaitLaw K) :=
  ⟨WaitLaw.seq, fun d => WaitLaw.mix d id⟩

section WeightLaws

variable {K : Type} [CommSemiring K]

/-- a multiplicative weight of the finite family is multiplicative under concatenation -/
theorem WaitLaw.weightOf_summaryCat (w : WaitPiece K → K) (a b : WaitLaw K) :
    WaitLaw.weightOf w (WaitSummary.cat (K := K) a b)
      = WaitLaw.weightOf w a * WaitLaw.weightOf w b := by
  show (a.bind fun ps => b.map fun qs => ps ++ qs).expect _ = _
  rw [FinDist.expect_bind, WaitLaw.weightOf, WaitLaw.weightOf, ← FinDist.expect_mul_const]
  refine FinDist.expect_congr _ _ _ fun p _ _ => ?_
  rw [FinDist.expect_map, ← FinDist.expect_const_mul]
  simp [List.map_append, List.prod_append]

/-- a multiplicative weight of the finite family is linear under mixtures -/
theorem WaitLaw.weightOf_summaryMix (w : WaitPiece K → K) (d : FinDist K (WaitLaw K)) :
    WaitLaw.weightOf w (WaitSummary.mix d) = d.expect (WaitLaw.weightOf w) := by
  show (d.bind id).expect _ = _
  rw [FinDist.expect_bind]
  rfl

/-- a multiplicative weight of the finite family gives no wait the weight one -/
theorem WaitLaw.weightOf_noWait (w : WaitPiece K → K) :
    WaitLaw.weightOf w (NoWait.noWait : WaitLaw K) = 1 := by
  simp [WaitLaw.weightOf, WaitLaw.none]

end WeightLaws

/-! ### The joint law of landing and waits along a stretch -/

section Dur

variable {K D : Type} [Semiring K] [WaitSummary K D]

/-- one step of the joint first-arrival law: go to the landing state with its law; continue if it
is eliminated, concatenating the laws, else stop -/
noncomputable def elimDurStep (k1 : X → Meas K (X × D)) (Z : Set X) [DecidablePred (· ∈ Z)]
    (x : X) (v : X → Meas K (X × D)) : Meas K (X × D) :=
  Meas.bind (k1 x) fun q =>
    if q.1 ∈ Z then Meas.map (fun r => (r.1, WaitSummary.cat (K := K) q.2 r.2)) (v q.1)
    else Meas.pure q

/-- **the joint first-arrival law** of the landing state and the law of the waiting time along
the stretch, for a one-step kernel `k1` of landing states with the laws of their moves -/
noncomputable def elimDur (rank : X → ℕ) (k1 : X → Meas K (X × D)) (Z : Set X)
    [DecidablePred (· ∈ Z)] : X → Meas K (X × D) :=
  rankFix rank (elimDurStep k1 Z) fun _ => 0

/-- list form of one step of the joint first-arrival law -/
def elimDurStepL (k1 : FinKernel K X (X × D)) (keep : X → Bool) (x : X)
    (v : FinKernel K X (X × D)) : FinDist K (X × D) :=
  (k1 x).bind fun q =>
    if keep q.1 then FinDist.pure q
    else (v q.1).map fun r => (r.1, WaitSummary.cat (K := K) q.2 r.2)

/-- list copy of the joint first-arrival law, by the fuel recursion -/
def elimDurL (rank : X → ℕ) (k1 : FinKernel K X (X × D)) (keep : X → Bool) :
    FinKernel K X (X × D) :=
  rankFix rank (elimDurStepL k1 keep) fun _ => FinDist.zero

/-- **agreement: joint first-arrival law** (no law; through `rankFix_rel`) -/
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

/-- the one-step kernel of landing states with the laws of their moves, of a closed form -/
def EventGameForm.stepHold {S : GameSig} (G : EventGameForm S X K D) (σ : StatePolicy S X K) :
    FinKernel K X (X × D) :=
  fun x => (G.moveLaw σ x).map fun m => (m.dst, G.hold m)

/-- the joint law of the exit of an option and its waits, by the fuel recursion -/
def exitDurL {C : Type} [DecidableEq C] (rank : X → ℕ) (k1 : FinKernel K X (X × D))
    (cellOf : X → C) (term : X → Bool) : FinKernel K X (X × D) :=
  fun x => elimDurL rank k1 (exitKeep cellOf term x) x

end Dur

/-! ### The eliminated model as an event game form -/

section Macro

variable {S : GameSig} {K D : Type}

/-- the law of the waits given the landing `y`, for a joint law of landing and waits: the
mixture of the listed laws landing at `y`, with their conditional weights; no wait where the
weight of `y` is zero (model-design Section 2.10) -/
def condHold [Semiring K] [Inv K] [DecidableEq K] [DecidableEq Y] [NoWait D] [WaitSummary K D]
    (d : FinDist K (Y × D)) (y : Y) : D :=
  let l := (d.filter fun q => decide (q.1 = y)).map Prod.snd
  if l.mass = 0 then NoWait.noWait else WaitSummary.mix (l.reweight fun _ => l.mass⁻¹)

/-- the signature of the macro form: the movers of `S` with their kinds, one event type owned by
`who`, information states `Bc`, the options `O` as actions, the menu `opts` at every label -/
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
cell weights, the coarse information, terminal states and rank -/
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

variable {X Xc C Bc O : Type} [Semiring K] [Inv K] [DecidableEq K] [DecidableEq C] [DecidableEq Xc]
  [DecidableEq Bc] [DecidableEq O] [NoWait D] [WaitSummary K D]

/-- **the eliminated model as an event game form**: at a coarse state that is not terminal one
draw of the single event type; the landing law of the option `o` is the mixture by the cell
weights of the images under `p` of the exit law of the fine form closed under `refine o`, listed
in canonical form (`FinDist.normal`: each coarse state once, so that the coarse moves are few); the
waiting-time law of a coarse move is the conditional mixture of the concatenated laws along the
stretch, given the coarse landing state; every coarse move is a waypoint move -/
def EventGameForm.macroForm (G : EventGameForm S X K D) (M : MacroSpec S X K Xc C Bc O) :
    EventGameForm (macroSig S M.who Bc O M.opts) Xc K D where
  info := M.infoC
  pre xc := if M.termC xc then FinDist.zero else FinDist.pure ((), xc)
  land _ xc o := ((M.μ xc).bind fun y =>
    (exitKernelL G.rank (G.step (M.refine o)) M.cellOf M.term y).map M.p).normal
  hold m := condHold ((M.μ m.y).bind fun y =>
    (exitDurL G.rank (G.stepHold (M.refine m.a)) M.cellOf M.term y).map
      fun q => (M.p q.1, q.2)) m.dst
  wp _ _ := true
  rank := M.rankC

/-- the reference kernel of the macro form under a law over options, given by the fine form -/
noncomputable def macroKernel (G : EventGameForm S X K D) (M : MacroSpec S X K Xc C Bc O)
    (law : Xc → Meas K (macroSig S M.who Bc O M.opts).A) : Kern K Xc Xc := fun xc =>
  if M.termC xc then 0 else
    Meas.bind (law xc) fun o => Meas.bind (M.μ xc).toFinsupp fun y =>
      Meas.map M.p (exitKernel G.rank (G.step (M.refine o)).toKern M.cellOf M.term y)

/-- **the closed kernel of the macro form** is the mixture, by the law over options, of the
options' mixed and lumped exit kernels of the fine form (denotations) -/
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
    simp only [FinDist.toFinsupp_normal, FinDist.toFinsupp_bind, FinDist.toFinsupp_map,
      exitKernelL_toFinsupp, Meas.map_eq_bind, Meas.bind_assoc, Meas.pure_bind]

end Macro

/-! ### Summaries -/

section Summary

variable {S Sc : GameSig} {K D Xc : Type} [Semiring K]

/-- **a coarse form summarises a fine first-arrival kernel** at the listed retained fine states
(named property, the consistent case of ruling 15): the image under `p` of the fine first-arrival
kernel is the coarse closed kernel at `p y` (denotations) -/
def EventGameForm.Summarises (Gc : EventGameForm Sc Xc K D) (kf : Kern K X X) (p : X → Xc)
    (σc : StatePolicy Sc Xc K) (ys : List X) : Prop :=
  ∀ y ∈ ys, Meas.map p (kf y) = (Gc.step σc (p y)).toFinsupp

theorem Meas.bind_const {α β : Type} (d : Meas K α) (m : Meas K β) :
    Meas.bind d (fun _ => m) = Meas.mass d • m := by
  simp [Meas.bind, Meas.mass, Finsupp.sum, Finset.sum_smul]

end Summary

section MacroSummary

variable {S : GameSig} {K D : Type}
variable {X Xc C Bc O : Type} [Semiring K] [Inv K] [DecidableEq K] [DecidableEq C] [DecidableEq Xc]
  [DecidableEq Bc] [DecidableEq O] [NoWait D] [WaitSummary K D]

/-- **the macro form summarises the fine form** for an option at the listed fine states, where
the images of the option's exit laws agree at the states that the cell weights charge, the cell
weights have mass one, and the listed states are not terminal in the coarse form -/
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

end MacroSummary

/-! ### Example: a building of three rooms (`notes/two-level-models.md`, Section 2.2)

Three rooms in a row with two positions each; one human, who sees the time and the room but not
the position, and chance.  A round: the human chooses a direction (a sub-move without waiting
time); chance moves (a waypoint move) with success `3/4`, the landing position uniform; the wait is
`fixed 1` from position 0 and `fixed 2` from position 1.  Three rounds (the plan asks for at least
30 fine states; with four rounds, 102 states, the kernel checks of the coarse form took too long,
see `notes/two-level-models.md`, Section 9): 24 round states and 54 intermediate states. -/

namespace BldgExample

/-- the number of rounds -/
abbrev T : ℕ := 3

/-- the human's three actions and chance's single action -/
inductive Act | left | right | stay | go
  deriving DecidableEq, Repr

/-- the directions of the human's sub-move -/
inductive Dir | left | right | stay
  deriving DecidableEq, Repr

/-- the states: `round t r s`, a round state with `t` rounds left in room `r` at position `s`;
`mid t r s a`, the state after the human's sub-move `a` in a round with `t + 1` rounds left -/
inductive St
  | round (t : Fin (T + 1)) (r : Fin 3) (s : Fin 2)
  | mid (t : Fin T) (r : Fin 3) (s : Fin 2) (a : Dir)
  deriving DecidableEq, Repr

/-- the human and chance -/
inductive Mv | human | nature
  deriving DecidableEq, Repr

/-- the human's choice and chance's move -/
inductive Ev | choose | move
  deriving DecidableEq, Repr

/-- the options of the macro form; `right0` lists `stay` with weight zero -/
inductive Opt | left | right | stay | right0
  deriving DecidableEq, Repr

/-- the signature: the human reads `(t, r)` -/
def sig : GameSig where
  M := Mv
  E := Ev
  B := Fin (T + 1) × Fin 3
  A := Act
  kind | .human => .player | .nature => .chance
  owner | .choose => .human | .move => .nature
  menu | .choose, _ => [.left, .right, .stay] | .move, _ => [.go]

/-- the room after a successful move -/
def target : Fin 3 → Dir → Fin 3
  | 0, .right => 1
  | 1, .right => 2
  | 1, .left => 0
  | 2, .left => 1
  | r, _ => r

/-- the round index of a round state with `t ≥ 1` rounds left -/
def down : Fin (T + 1) → Fin T
  | ⟨n + 1, h⟩ => ⟨n, by unfold T at h ⊢; omega⟩
  | ⟨0, _⟩ => 0

/-- the rank: `2t` at round states, `2t + 1` after the human's sub-move -/
def rank : St → ℕ
  | .round t _ _ => 2 * t.val
  | .mid t _ _ _ => 2 * t.val + 1

/-- chance's landing law after the sub-move `a` -/
def landMove (t : Fin T) (r : Fin 3) (a : Dir) : FinDist ℚ St :=
  ⟨[(.round t.castSucc (target r a) 0, 3 / 8), (.round t.castSucc (target r a) 1, 3 / 8),
    (.round t.castSucc r 0, 1 / 8), (.round t.castSucc r 1, 1 / 8)]⟩

/-- **the fine form** -/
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

/-- the human's law of an option -/
def actLaw : Opt → FinDist ℚ Act
  | .left => FinDist.pure .left
  | .right => FinDist.pure .right
  | .stay => FinDist.pure .stay
  | .right0 => ⟨[(.right, 1), (.stay, 0)]⟩

/-- the refinement of an option: the human follows it at every round -/
def refine (o : Opt) : StatePolicy sig St ℚ := fun e _ => match e with
  | .choose => actLaw o
  | .move => FinDist.pure .go

/-- the room, which ends an option -/
def room : St → Fin 3
  | .round _ r _ => r
  | .mid _ r _ _ => r

/-- the terminal fine states -/
def term : St → Bool
  | .round t _ _ => decide (t = 0)
  | .mid _ _ _ _ => false

/-- the state map onto `(t, r)` -/
def cell : St → Fin (T + 1) × Fin 3
  | .round t r _ => (t, r)
  | .mid t r _ _ => (t.succ, r)

/-- uniform cell weights on the two positions -/
def wt (xc : Fin (T + 1) × Fin 3) : FinDist ℚ St :=
  ⟨[(.round xc.1 xc.2 0, 1 / 2), (.round xc.1 xc.2 1, 1 / 2)]⟩

/-- the data of the elimination -/
def spec : MacroSpec sig St ℚ (Fin (T + 1) × Fin 3) (Fin 3) (Fin (T + 1) × Fin 3) Opt where
  who := .human
  opts := [.left, .right, .stay, .right0]
  refine := refine
  cellOf := room
  term := term
  p := cell
  μ := wt
  infoC _ xc := xc
  termC xc := decide (xc.1 = 0)
  rankC xc := xc.1.val

/-- **the coarse form**: the eliminated model on the 15 coarse states -/
def coarse : EventGameForm (macroSig sig .human (Fin (T + 1) × Fin 3) Opt spec.opts)
    (Fin (T + 1) × Fin 3) ℚ := form.macroForm spec

/-- the states in decreasing rank: 30 round states and 72 intermediate states -/
def states : List St :=
  (List.finRange (T + 1)).reverse.flatMap fun t =>
    ((List.finRange 3).flatMap fun r => (List.finRange 2).map fun s => St.round t r s) ++
    (if h : t.val = 0 then [] else
      (List.finRange 3).flatMap fun r => (List.finRange 2).flatMap fun s =>
        [Dir.left, Dir.right, Dir.stay].map fun a =>
          St.mid ⟨t.val - 1, by unfold T at *; omega⟩ r s a)

instance : Enum St where
  elems := states
  complete := by
    intro x
    cases x with
    | round t r s => revert t r s; decide
    | mid t r s a => revert t r s; cases a <;> decide
  nodup := by decide

theorem states_length : states.length = 78 := by decide

/-- the coarse states in decreasing rank -/
def cstates : List (Fin (T + 1) × Fin 3) :=
  (List.finRange (T + 1)).reverse.flatMap fun t => (List.finRange 3).map fun r => (t, r)

/-- the fine form is well formed (kernel) -/
theorem form_wf : form.WF := form.wfB_iff.1 (by decide +kernel)

/-- the goal: room 2 -/
def goal : St → Bool
  | .round _ r _ => decide (r = 2)
  | .mid _ _ _ _ => false

/-- the goal of the coarse form -/
def goalC (xc : Fin (T + 1) × Fin 3) : Bool := decide (xc.2 = 2)

/-- the hit indicator -/
def hit (x : St) : ℚ := if goal x then 1 else 0

/-- the coarse hit indicator -/
def hitC (xc : Fin (T + 1) × Fin 3) : ℚ := if goalC xc then 1 else 0

/-- the fine kernel stopped at the goal, with the weight `w` of every move -/
def kHit (w : Move sig St → ℚ) (o : Opt) : FinKernel ℚ St St := fun x =>
  if goal x then FinDist.zero else form.stepAt w (refine o) x

/-- the coarse policy of an option -/
def choose (o : Opt) : StatePolicy (macroSig sig .human (Fin (T + 1) × Fin 3) Opt spec.opts)
    (Fin (T + 1) × Fin 3) ℚ := fun _ _ => FinDist.pure (α := Opt) o

/-- the coarse kernel stopped at the goal, with the weight `w` of every coarse move -/
def kHitC (w : Move (macroSig sig .human (Fin (T + 1) × Fin 3) Opt spec.opts)
    (Fin (T + 1) × Fin 3) → ℚ) (o : Opt) :
    FinKernel ℚ (Fin (T + 1) × Fin 3) (Fin (T + 1) × Fin 3) :=
  fun xc => if goalC xc then FinDist.zero else coarse.stepAt w (choose o) xc

/-- the factor of a fixed duration: `1/2` for duration 1, `1/4` for duration 2 -/
def chi (d : ℚ) : ℚ := if d = 1 then 1 / 2 else if d = 2 then 1 / 4 else 1

/-- the standard weight with these factors -/
def δ : WaitLaw ℚ → ℚ := WaitLaw.discount 1 chi

/-- the fine kernel stopped at the goal -/
def kHit0 (o : Opt) : FinKernel ℚ St St := fun x =>
  if goal x then FinDist.zero else form.step (refine o) x

/-- the coarse kernel stopped at the goal -/
def kHitC0 (o : Opt) : FinKernel ℚ (Fin (T + 1) × Fin 3) (Fin (T + 1) × Fin 3) :=
  fun xc => if goalC xc then FinDist.zero else coarse.step (choose o) xc

theorem kHit0_closed : linClosedB rank (kHit0 .right) states = true := by decide +kernel

theorem kHitC0_closed : linClosedB spec.rankC (kHitC0 .right) cstates = true := by decide +kernel

/-- **the probability of reaching room 2** from room 0 at position 0 under `right`:
`1 − (1/4)³ − 3 · (3/4) · (1/4)² = 27/32` -/
theorem hit_fine_0 : linSolve rank hit (kHit0 .right).toKern (.round 3 0 0) = 27 / 32 := by
  rw [← linTable_eq hit states kHit0_closed _ (by decide)]
  decide +kernel

/-- the same from position 1 -/
theorem hit_fine_1 : linSolve rank hit (kHit0 .right).toKern (.round 3 0 1) = 27 / 32 := by
  rw [← linTable_eq hit states kHit0_closed _ (by decide)]
  decide +kernel

/-- **the coarse form gives the same probability** -/
theorem hit_coarse : linSolve spec.rankC hitC (kHitC0 .right).toKern (3, 0) = 27 / 32 := by
  rw [← linTable_eq hitC cstates kHitC0_closed _ (by decide)]
  decide +kernel

theorem kHitW_closed : linClosedB rank (kHit (form.weight δ) .right) states = true := by
  decide +kernel

theorem kHitCW_closed : linClosedB spec.rankC (kHitC (coarse.weight δ) .right) cstates = true := by
  decide +kernel

/-- the discounted probability from position 0 (first wait 1, factor `1/2`) -/
theorem hitW_fine_0 :
    linSolve rank hit (kHit (form.weight δ) .right).toKern (.round 3 0 0) = 513 / 4096 := by
  rw [← linTable_eq hit states kHitW_closed _ (by decide)]
  decide +kernel

/-- the discounted probability from position 1 (first wait 2, factor `1/4`) -/
theorem hitW_fine_1 :
    linSolve rank hit (kHit (form.weight δ) .right).toKern (.round 3 0 1) = 513 / 8192 := by
  rw [← linTable_eq hit states kHitW_closed _ (by decide)]
  decide +kernel

/-- the discounted probability of the coarse form, whose waiting laws are the conditional
mixtures of the concatenated waits -/
theorem hitW_coarse :
    linSolve spec.rankC hitC (kHitC (coarse.weight δ) .right).toKern (3, 0) = 1539 / 16384 := by
  rw [← linTable_eq hitC cstates kHitCW_closed _ (by decide)]
  decide +kernel

/-- **discounted: the cell average is the coarse value, the pointwise values differ** -/
theorem hitW_average :
    (1 / 2 : ℚ) * linSolve rank hit (kHit (form.weight δ) .right).toKern (.round 3 0 0)
        + 1 / 2 * linSolve rank hit (kHit (form.weight δ) .right).toKern (.round 3 0 1)
      = linSolve spec.rankC hitC (kHitC (coarse.weight δ) .right).toKern (3, 0)
    ∧ linSolve rank hit (kHit (form.weight δ) .right).toKern (.round 3 0 0)
      ≠ linSolve rank hit (kHit (form.weight δ) .right).toKern (.round 3 0 1) := by
  rw [hitW_fine_0, hitW_fine_1, hitW_coarse]
  norm_num

/-- the listed retained fine states that are not terminal -/
def ys : List St := states.filter fun x => match x with
  | .round t _ _ => decide (t ≠ 0)
  | .mid _ _ _ _ => false

/-- the check of exact lumping of an option's exit laws on the cells -/
def lumpB (o : Opt) : Bool :=
  ys.all fun y => (wt (cell y)).entries.all fun q =>
    FinDist.equivB ((exitKernelL rank (form.step (refine o)) room term q.1).map cell).normal
      ((exitKernelL rank (form.step (refine o)) room term y).map cell).normal

/-- the options without zero-weight entries -/
def optsL : List Opt := [.left, .right, .stay]

theorem lumpB_opts : optsL.all lumpB = true := by decide +kernel

/-- **the coarse form summarises the fine form** for every option, at the listed states -/
theorem summarises (o : Opt) (ho : o ∈ optsL) :
    coarse.Summarises (exitKernel rank (form.step (refine o)).toKern room term) cell
      (choose o) ys := by
  have hl : lumpB o = true := List.all_eq_true.1 lumpB_opts o ho
  refine macroForm_summarises form spec o ys (fun y hy y' hy' => ?_) (fun y _ => ?_)
    (fun y hy => ?_)
  · obtain ⟨w, hw, -⟩ := FinDist.charges_of_mem_support hy'
    have h := List.all_eq_true.1 (List.all_eq_true.1 hl y hy) (y', w) hw
    rw [FinDist.equivB_iff, FinDist.toFinsupp_normal, FinDist.toFinsupp_normal,
      FinDist.toFinsupp_map, FinDist.toFinsupp_map,
      exitKernelL_toFinsupp, exitKernelL_toFinsupp] at h
    exact h
  · rw [FinDist.mass_toFinsupp]
    show (1 / 2 : ℚ) + (1 / 2 + 0) = 1
    norm_num
  · revert y
    decide +kernel

/-- eliminate the intermediate states -/
def keepRound : St → Bool
  | .round _ _ _ => true
  | .mid _ _ _ _ => false

/-- eliminate the round states with an odd number of rounds left -/
def keepEven : St → Bool
  | .round t _ _ => decide (t.val % 2 = 0)
  | .mid _ _ _ _ => true

/-- **two orders of elimination agree on the lists**: intermediate states then odd rounds, odd
rounds then intermediate states, and both at once (the lists compute what `elimKernel_union`
states for the denotations) -/
theorem twoOrders :
    ([St.round 3 0 0, .round 3 1 1, .round 2 0 0].all fun x =>
      FinDist.equivB (elimKernelL rank (elimKernelL rank (form.step (refine .right)) keepRound)
          keepEven x)
        (elimKernelL rank (form.step (refine .right)) (fun y => keepRound y && keepEven y) x) &&
      FinDist.equivB (elimKernelL rank (elimKernelL rank (form.step (refine .right)) keepEven)
          keepRound x)
        (elimKernelL rank (form.step (refine .right)) (fun y => keepRound y && keepEven y) x))
      = true := by
  decide +kernel

/-- the exit list of `right0` from room 0 lists 302 entries, 280 of weight zero (L7) -/
theorem zeroEntries :
    ((exitKernelL rank (form.step (refine .right0)) room term (.round 3 0 0)).entries.filter
      fun q => q.2 = 0).length = 280 ∧
    (exitKernelL rank (form.step (refine .right0)) room term (.round 3 0 0)).entries.length
      = 302 := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- **the coarse form is well formed** (kernel; L7): the option `right0` puts zero-weight entries
into the exit lists and into the waiting laws of the coarse moves -/
theorem coarse_wf : coarse.WF := coarse.wfB_iff.1 (by decide +kernel)

end BldgExample

end SafeAgents

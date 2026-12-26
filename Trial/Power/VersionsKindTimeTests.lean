import Trial.Power.VersionsKindTimeTree

/-!
# A count that reads kinds and durations: three tests on the tree with two branches

If the goals of two trees have the same data, a count that reads only these data of a goal gives
both the same value (`branch_test`). On the trees of `Trial/Power/VersionsKindTimeTree.lean` this is
used three times, for a count with the shape `c(d) + δ(d) Σ q^ζ V(c)` for each kind.

* **One exponent** (`branch_exponent`): two kinds one after the other, with the risk in the first or
  in the second event, have the same exponent.
* **A constant own count** (`branch_own`): if a count does not read how long the event takes that
  begins at a goal, the own count of a state does not depend on it.
* **Time can be moved** (`branch_discount`): the product of the discounts of two events in a row
  depends only on what is read of their durations.
-/

namespace SafeAgents

open Set

variable {κ : Type}

/-! ### The test -/

/-- **The value of a count on the tree is that of a shape**: the count `V` agrees with the count
with the shape `c`, `δ`, `ζ` for each kind on the trees with two branches whose events are of the
kinds `k₀`, `k₁`, `k₂`.

* `κ`: the kinds (implicit)
* `V`: the count
* `c`, `δ`, `ζ`: the shape for each kind
* `k₀`, `k₁`, `k₂`: the kinds of the three events

The result is that proposition. -/
def ShapeOnBranch (V : KindTimeCountObject κ) (c δ : κ → ℝ → ℝ) (ζ : κ → ℝ) (k₀ k₁ k₂ : κ) : Prop :=
  ∀ p r : Fin 3 → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ 1) → (∀ i, 0 ≤ r i ∧ r i ≤ 1) →
    ∀ x y x' y' : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ x' → 0 ≤ y' →
      V.val (SemiMarkovModel.ofDur (branchModel p r) (branchDur x y x' y')) (branchLab k₀ k₁ k₂)
          unitPolicy 0 0 =
        (kindShapeCount c δ ζ).val (SemiMarkovModel.ofDur (branchModel p r)
          (branchDur x y x' y')) (branchLab k₀ k₁ k₂) unitPolicy 0 0

/-- two trees with two branches whose goals have the same data have the same count at the root.

* `κ`: the kinds (implicit)
* `β`: the type of what is read (implicit)
* `f`: what is read of a goal (implicit)
* `V`: the count (implicit)
* `hC`: of a goal the count reads only `f`
* `c`, `δ`, `ζ`: the shape for each kind (implicit)
* `hc1`: `c k 1 = 1` for every kind
* `hδ`: `δ k 1 ≠ 0` for every kind
* `hζ`: `0 < ζ k` for every kind
* `k₀`, `k₁`, `k₂`: the kinds of the three events (implicit)
* `hV`: `V` has this shape on these trees
* `p`, `r`, `q`, `s`: the chances on the two ways of the first and of the second tree (implicit)
* `hp`, `hr`, `hq`, `hs`: they lie in `[0, 1]`
* `x`, `y`, `x'`, `y'`: the durations, the same for both trees (implicit)
* `hx`, `hy`, `hx'`, `hy'`: they are at least 0
* `e`: the data of the goals on the two ways are the same

The result is the equality of what the two ways count together. -/
theorem branch_test {β : Type} {f : KindGoal κ → β} {V : KindTimeCountObject κ}
    (hC : ReadsOnly f V) {c δ : κ → ℝ → ℝ} {ζ : κ → ℝ} (hc1 : ∀ k, c k 1 = 1)
    (hδ : ∀ k, δ k 1 ≠ 0) (hζ : ∀ k, 0 < ζ k) {k₀ k₁ k₂ : κ}
    (hV : ShapeOnBranch V c δ ζ k₀ k₁ k₂) {p r q s : Fin 3 → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    {x y x' y' : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : 0 ≤ x') (hy' : 0 ≤ y')
    (e : (branchGoals k₀ k₁ k₂ x y p + branchGoals k₀ k₁ k₂ x' y' r).map f =
      (branchGoals k₀ k₁ k₂ x y q + branchGoals k₀ k₁ k₂ x' y' s).map f) :
    p 0 ^ ζ k₀ * branchPart c δ ζ k₁ k₂ x y (p 1) (p 2) +
        r 0 ^ ζ k₀ * branchPart c δ ζ k₁ k₂ x' y' (r 1) (r 2) =
      q 0 ^ ζ k₀ * branchPart c δ ζ k₁ k₂ x y (q 1) (q 2) +
        s 0 ^ ζ k₀ * branchPart c δ ζ k₁ k₂ x' y' (s 1) (s 2) := by
  obtain ⟨hD, hπ⟩ := branch_adm hp hr hx hy hx' hy'
  obtain ⟨hD', hπ'⟩ := branch_adm hq hs hx hy hx' hy'
  have h := hC _ _ _ _ (branchLab k₀ k₁ k₂) (branchLab k₀ k₁ k₂) _ _ 0 0 0 0 hD hD' hπ hπ'
    (by rw [branch_goals, branch_goals, Multiset.map_cons, Multiset.map_cons, e])
  rw [hV p r hp hr x y x' y' hx hy hx' hy', hV q s hq hs x y x' y' hx hy hx' hy',
    branch_value hc1 hζ k₀ k₁ k₂ hp hr hx hy hx' hy',
    branch_value hc1 hζ k₀ k₁ k₂ hq hs hx hy hx' hy'] at h
  exact mul_left_cancel₀ (hδ k₀) (add_left_cancel h)

/-- chances given as a list of three numbers in `[0, 1]`.

* `a`, `b`, `c`: the numbers (implicit)
* `ha`, `hb`, `hc`: they lie in `[0, 1]`
* `i`: which of the three

The result is that every entry `i` lies in `[0, 1]`. -/
theorem three_mem {a b c : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1) :
    ∀ i, 0 ≤ (![a, b, c] : Fin 3 → ℝ) i ∧ (![a, b, c] : Fin 3 → ℝ) i ≤ 1 := by
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

/-- the data `f` of the goals on one way, one by one.

* `κ`: the kinds (implicit)
* `β`: the type of what is read (implicit)
* `f`: what is read of a goal
* `k₀`, `k₁`, `k₂`: the kinds of the three events
* `x`, `y`: the durations of the second and the third event
* `a`, `b`, `c`: the chances

The result is the multiset of the data as a sum of five. -/
theorem branchGoals_map {β : Type} (f : KindGoal κ → β) (k₀ k₁ k₂ : κ) (x y a b c : ℝ) :
    (branchGoals k₀ k₁ k₂ x y ![a, b, c]).map f =
      {f ([(k₀, 1)], (k₁, x), a)} + ({f ([(k₀, 1), (k₁, x)], (k₂, y), a * b)} +
        ({f ([(k₀, 1), (k₁, x), (k₂, y)], (k₂, 1), a * (b * c))} +
          ({f ([(k₀, 1), (k₁, x), (k₂, y)], (k₂, 1), 0)} +
            {f ([(k₀, 1), (k₁, x)], (k₂, 1), 0)}))) := by
  simp [branchGoals, ← Multiset.singleton_add]

/-! ### Its three uses -/

/-- **One exponent for all kinds**: a count that reads of a goal the kinds and durations of its
events in their order and its probability, and nothing else, has the same exponent for two kinds.
The two trees have goals with the same data; a goal of the chance ½ has its risk in the first event
in one tree and in the second event in the other.

* `κ`: the kinds (implicit)
* `V`: the count (implicit)
* `hC`: of a goal the count reads only these data
* `c`, `δ`, `ζ`: the shape for each kind (implicit)
* `hc1`: `c k 1 = 1` for every kind
* `hδ`: `δ k 1 ≠ 0` for every kind
* `hζ`: `0 < ζ k` for every kind
* `k`, `l`: the two kinds (implicit)
* `hV`: `V` has this shape on the trees with the kinds `k`, `l`, `l`

The result is `ζ k = ζ l`. -/
theorem branch_exponent {V : KindTimeCountObject κ} (hC : ReadsOnly id V) {c δ : κ → ℝ → ℝ}
    {ζ : κ → ℝ} (hc1 : ∀ k, c k 1 = 1) (hδ : ∀ k, δ k 1 ≠ 0) (hζ : ∀ k, 0 < ζ k) {k l : κ}
    (hV : ShapeOnBranch V c δ ζ k l l) : ζ k = ζ l := by
  have h0 : (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 := by norm_num
  have h1 : (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 := by norm_num
  have h2 : (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 := by norm_num
  have h := branch_test hC hc1 hδ hζ hV (three_mem h2 h1 h0) (three_mem h1 h0 h0)
    (three_mem h2 h0 h0) (three_mem h1 h2 h0) zero_le_one zero_le_one zero_le_one zero_le_one
    (by
      simp only [Multiset.map_add, branchGoals_map, id_eq, mul_zero, mul_one, one_mul]
      abel)
  simp only [branchPart, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.zero_rpow (hζ l).ne', Real.one_rpow, hc1] at h
  have e' : δ l 1 * ((1 / 2 : ℝ) ^ ζ k - (1 / 2) ^ ζ l) = 0 := by linear_combination h
  exact half_rpow_injective (sub_eq_zero.1 ((mul_eq_zero.1 e').resolve_left (hδ l)))

/-- **The own count does not depend on the duration** if the count does not read how long the event
takes that begins at a goal: two states that are reached with the chances ½ and 1 exchange these
chances, and the chances after them are such that all later goals keep theirs.

* `κ`: the kinds (implicit)
* `V`: the count (implicit)
* `hC`: of a goal the count reads only the way to it, by kind
* `c`, `δ`, `ζ`: the shape for each kind (implicit)
* `hc1`: `c k 1 = 1` for every kind
* `hδ`: `δ k 1 ≠ 0` for every kind
* `hζ`: `0 < ζ k` for every kind
* `k`: the kind (implicit)
* `hV`: `V` has this shape on the trees with events of the kind `k`
* `x`: the duration (implicit)
* `hx`: `0 ≤ x`

The result is `c k x = 1`. -/
theorem branch_own {V : KindTimeCountObject κ} (hC : ReadsOnly arrivalByKind V)
    {c δ : κ → ℝ → ℝ} {ζ : κ → ℝ} (hc1 : ∀ k, c k 1 = 1) (hδ : ∀ k, δ k 1 ≠ 0)
    (hζ : ∀ k, 0 < ζ k) {k : κ} (hV : ShapeOnBranch V c δ ζ k k k) {x : ℝ} (hx : 0 ≤ x) :
    c k x = 1 := by
  have h0 : (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 := by norm_num
  have h1 : (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 := by norm_num
  have h2 : (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 := by norm_num
  have h := branch_test hC hc1 hδ hζ hV (three_mem h2 h1 h0) (three_mem h1 h2 h0)
    (three_mem h1 h2 h0) (three_mem h2 h1 h0) hx zero_le_one zero_le_one zero_le_one
    (by
      simp only [Multiset.map_add, branchGoals_map, arrivalByKind, mul_zero, mul_one, one_mul]
      abel)
  simp only [branchPart, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.zero_rpow (hζ k).ne', Real.one_rpow, hc1] at h
  have hne : (1 : ℝ) - (1 / 2) ^ ζ k ≠ 0 := by
    have := Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (hζ k)
    exact (sub_pos.2 this).ne'
  have e' : (1 - (1 / 2 : ℝ) ^ ζ k) * (c k x - 1) = 0 := by linear_combination -h
  exact sub_eq_zero.1 ((mul_eq_zero.1 e').resolve_left hne)

/-- **Time can be moved between two events in a row**: if what is read of a goal is the same whether
an event of the kind `k` and the next one of the kind `l` take the times `x` and `y` or `x'` and
`y'`, the products of their discounts are the same. A sure goal lies on the first way in one tree
and on the second way in the other.

* `κ`: the kinds (implicit)
* `β`: the type of what is read (implicit)
* `f`: what is read of a goal (implicit)
* `V`: the count (implicit)
* `hC`: of a goal the count reads only `f`
* `c`, `δ`, `ζ`: the shape for each kind (implicit)
* `hc1`: `c k 1 = 1` for every kind
* `hδ`: `δ k 1 ≠ 0` for every kind
* `hζ`: `0 < ζ k` for every kind
* `k`, `l`: the kinds of the two events (implicit)
* `hV`: `V` has this shape on the trees with the kinds `k`, `k`, `l`
* `x`, `y`, `x'`, `y'`: the durations (implicit)
* `hx`, `hy`, `hx'`, `hy'`: they are at least 0
* `hf`: for a goal after the two events `f` is the same for both pairs of durations

The result is the equality of the two products. -/
theorem branch_discount {β : Type} {f : KindGoal κ → β} {V : KindTimeCountObject κ}
    (hC : ReadsOnly f V) {c δ : κ → ℝ → ℝ} {ζ : κ → ℝ} (hc1 : ∀ k, c k 1 = 1)
    (hδ : ∀ k, δ k 1 ≠ 0) (hζ : ∀ k, 0 < ζ k) {k l : κ} (hV : ShapeOnBranch V c δ ζ k k l)
    {x y x' y' : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : 0 ≤ x') (hy' : 0 ≤ y')
    (hf : ∀ p : ℝ, f ([(k, 1), (k, x), (l, y)], (l, 1), p) =
      f ([(k, 1), (k, x'), (l, y')], (l, 1), p)) :
    δ k x * δ l y = δ k x' * δ l y' := by
  have h0 : (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 := by norm_num
  have h1 : (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 := by norm_num
  have h := branch_test hC hc1 hδ hζ hV (three_mem h1 h1 h1) (three_mem h1 h1 h0)
    (three_mem h1 h1 h0) (three_mem h1 h1 h1) hx hy hx' hy'
    (by
      simp only [Multiset.map_add, branchGoals_map, mul_zero, mul_one, hf]
      abel)
  simp only [branchPart, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.zero_rpow (hζ l).ne', Real.one_rpow] at h
  linear_combination h
end SafeAgents

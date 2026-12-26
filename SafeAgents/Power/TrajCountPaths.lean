import SafeAgents.Core.Eval

/-!
# The solution of `V = 1 + K V` as a sum over paths

Devices for the weighted trajectory count (plan, task 3.2 (b)); they name library objects only.

* `listsUpTo L n`: the lists over `L` of length at most `n` (`mem_listsUpTo`), without
  repetitions when `L` has none (`listsUpTo_nodup`).
* `pathWeight k x l`: the product of the kernel `k` along the path `x, l₁, l₂, …`; it is 0 when
  the path is longer than the rank of `x`, for a kernel that lowers the rank
  (`length_le_of_pathWeight_ne_zero`).
* `linSolve_one_eq_sum_pathWeight`: for the kernel listed over `L` that lowers the rank, the
  solution of `V = 1 + K V` at `x` is the sum of the path weights over the lists over `L` of
  length at most `n`, for every `n` that is at least the rank of `x`: `V = ∑ₙ Kⁿ 1`.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-- the lists over `L` of length at most `n`: the empty list, and for `n + 1` every `a :: l`
with `a` in `L` and `l` a list over `L` of length at most `n`.

* `α`: the elements
* `L`: the list of the elements that may occur
* the natural number: the bound `n` on the length

The result is the list of those lists. -/
def listsUpTo {α : Type} (L : List α) : ℕ → List (List α)
  | 0 => [[]]
  | n + 1 => [] :: L.flatMap fun a => (listsUpTo L n).map (a :: ·)

/-- membership in `listsUpTo`: the lists of length at most `n` all of whose elements are in `L`.

* `α`: the elements
* `L`: the list of the elements that may occur
* `n`: the bound on the length
* `l`: the list tested

The result is `l ∈ listsUpTo L n ↔ l.length ≤ n ∧ ∀ a ∈ l, a ∈ L`. -/
theorem mem_listsUpTo {α : Type} {L : List α} : ∀ {n : ℕ} {l : List α},
    l ∈ listsUpTo L n ↔ l.length ≤ n ∧ ∀ a ∈ l, a ∈ L
  | 0, [] => by simp [listsUpTo]
  | 0, b :: l => by simp [listsUpTo]
  | n + 1, [] => by simp [listsUpTo]
  | n + 1, b :: l => by
    have ih := mem_listsUpTo (L := L) (n := n) (l := l)
    constructor
    · intro h
      have h' : b :: l ∈ [] :: L.flatMap fun a => (listsUpTo L n).map (a :: ·) := h
      rcases List.mem_cons.1 h' with h' | h'
      · cases h'
      · obtain ⟨a, ha, h'⟩ := List.mem_flatMap.1 h'
        obtain ⟨l', hl', he⟩ := List.mem_map.1 h'
        cases he
        exact ⟨Nat.succ_le_succ (ih.1 hl').1, List.forall_mem_cons.2 ⟨ha, (ih.1 hl').2⟩⟩
    · rintro ⟨hlen, hall⟩
      have hb : b ∈ L := hall b (List.mem_cons.2 (Or.inl rfl))
      have hl : l ∈ listsUpTo L n :=
        ih.2 ⟨Nat.le_of_succ_le_succ hlen, fun a ha => hall a (List.mem_cons_of_mem _ ha)⟩
      exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨b, hb, List.mem_map.2 ⟨l, hl, rfl⟩⟩)

/-- `listsUpTo L n` has no repetitions when `L` has none.

* `n`: the bound on the length
* `α`: the elements
* `L`: the list of the elements that may occur
* `hL`: `L` has no repetitions
* the natural number: the bound `n` on the length

The result is `(listsUpTo L n).Nodup`. -/
theorem listsUpTo_nodup {α : Type} {L : List α} (hL : L.Nodup) : ∀ n, (listsUpTo L n).Nodup
  | 0 => List.nodup_singleton _
  | n + 1 => by
    have ih := listsUpTo_nodup hL n
    show ([] :: L.flatMap fun a => (listsUpTo L n).map (a :: ·)).Nodup
    refine List.nodup_cons.2 ⟨fun h => ?_, List.nodup_flatMap.2 ⟨fun a _ =>
      ih.map List.cons_injective, hL.imp fun {a b} hab l h1 h2 => ?_⟩⟩
    · obtain ⟨a, -, h⟩ := List.mem_flatMap.1 h
      obtain ⟨l', -, he⟩ := List.mem_map.1 h
      cases he
    · obtain ⟨l1, -, rfl⟩ := List.mem_map.1 h1
      obtain ⟨l2, -, he⟩ := List.mem_map.1 h2
      cases he
      exact hab rfl

/-- the weight of a path: the product of the kernel `k` along the steps from `x` through the
states of the list, 1 for the empty list.  In a formula:
`pathWeight k x [x₁, …, xₙ] = k x x₁ · k x₁ x₂ ⋯ k xₙ₋₁ xₙ`.

* `α`: the states
* `K`: the scalars
* `[Semiring K]`: the scalars form a semiring
* `k`: the kernel, `k x a` the weight of the step from `x` to `a`
* the state: the start `x` of the path
* the list: the states of the path after `x`, in order

The result is a scalar. -/
def pathWeight {α K : Type} [Semiring K] (k : α → α → K) : α → List α → K
  | _, [] => 1
  | x, a :: l => k x a * pathWeight k a l

/-- a path of nonzero weight is at most as long as the rank of its start, for a kernel that
lowers the rank.

* `l`: the list tested
* `α`: the states
* `K`: the scalars
* `[Semiring K]`: the scalars form a semiring
* `rank`: the rank of each state
* `k`: the kernel
* `hk`: every step of nonzero weight lowers the rank
* the list: the states of the path after the start
* `x`: the start of the path
* the last hypothesis: the weight of the path is not 0

The result is `l.length ≤ rank x`. -/
theorem length_le_of_pathWeight_ne_zero {α K : Type} [Semiring K] {rank : α → ℕ}
    {k : α → α → K} (hk : ∀ x a, k x a ≠ 0 → rank a < rank x) :
    ∀ (l : List α) (x : α), pathWeight k x l ≠ 0 → l.length ≤ rank x
  | [], _, _ => Nat.zero_le _
  | a :: l, x, h => by
    have h1 : k x a ≠ 0 := left_ne_zero_of_mul h
    have h2 : pathWeight k a l ≠ 0 := right_ne_zero_of_mul h
    have h3 := length_le_of_pathWeight_ne_zero hk l a h2
    have h4 := hk x a h1
    show l.length + 1 ≤ rank x
    omega

/-- the sum of the path weights over the lists of length at most `n + 1`, by the first step:
`S_{n+1}(x) = 1 + ∑_{a ∈ L} k x a · S_n(a)`.

* `α`: the states
* `K`: the scalars
* `[Semiring K]`: the scalars form a semiring
* `k`: the kernel
* `L`: the list of the states that may occur
* `n`: the bound on the length
* `x`: the start of the paths

The result is that equation. -/
theorem sum_pathWeight_listsUpTo_succ {α K : Type} [Semiring K] (k : α → α → K) (L : List α)
    (n : ℕ) (x : α) :
    ((listsUpTo L (n + 1)).map (pathWeight k x)).sum
      = 1 + (L.map fun a => k x a * ((listsUpTo L n).map (pathWeight k a)).sum).sum := by
  have hflat : ∀ M : List α,
      ((M.flatMap fun a => (listsUpTo L n).map (a :: ·)).map (pathWeight k x)).sum
        = (M.map fun a => k x a * ((listsUpTo L n).map (pathWeight k a)).sum).sum := by
    intro M
    induction M with
    | nil => rfl
    | cons a M ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons,
        List.map_map, ← List.sum_map_mul_left]
      rfl
  show (([] :: L.flatMap fun a => (listsUpTo L n).map (a :: ·)).map (pathWeight k x)).sum = _
  rw [List.map_cons, List.sum_cons, hflat]
  rfl

/-- **The solution of `V = 1 + K V` is the sum over the paths**: for the kernel listed over `L`
with the weights `k x a` that lowers the rank, the solution at `x` is the sum of the path
weights over the lists over `L` of length at most `n`, for every `n ≥ rank x`.  In a formula:
`V(x) = ∑_{m ≤ n} ∑_{x₁, …, x_m ∈ L} k x x₁ ⋯ k x_{m−1} x_m` (`V = ∑ₘ Kᵐ 1`).

* `α`: the states
* `K`: the scalars
* `[Semiring K]`: the scalars form a semiring
* `rank`: the rank of each state
* `k`: the kernel, `k x a` the weight of the step from `x` to `a`
* `L`: the list of the states that the kernel may charge
* `hk`: every step of nonzero weight to a state of `L` lowers the rank
* `n`: the bound on the length of the paths
* `x`: the start
* the last hypothesis: `rank x ≤ n`

The result is that equation for `linSolve rank (fun _ => 1)` of the kernel
`x ↦ FinDist.ofFn L (k x)`. -/
theorem linSolve_one_eq_sum_pathWeight {α K : Type} [Semiring K] (rank : α → ℕ)
    (k : α → α → K) (L : List α) (hk : ∀ x, ∀ a ∈ L, k x a ≠ 0 → rank a < rank x) :
    ∀ (n : ℕ) (x : α), rank x ≤ n →
      linSolve rank (fun _ => (1 : K)) (FinKernel.toKern fun x => FinDist.ofFn L (k x)) x
        = ((listsUpTo L n).map (pathWeight k x)).sum := by
  have hrd : RankDecreasingL rank (fun x => FinDist.ofFn L (k x)) := by
    rintro x y ⟨v, hv, hv0⟩
    obtain ⟨a, ha, he⟩ := List.mem_map.1 hv
    cases he
    exact hk x _ ha hv0
  have heq : ∀ x,
      linSolve rank (fun _ => (1 : K)) (FinKernel.toKern fun x => FinDist.ofFn L (k x)) x
        = 1 + (L.map fun a => k x a * linSolve rank (fun _ => (1 : K))
            (FinKernel.toKern fun x => FinDist.ofFn L (k x)) a).sum := by
    intro x
    rw [linSolve_eq hrd.toKern]
    congr 1
    show Meas.expect (FinDist.ofFn L (k x)).toFinsupp _ = _
    rw [FinDist.expect_toFinsupp]
    simp [FinDist.expect, FinDist.ofFn, List.map_map, Function.comp_def]
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [heq x, List.sum_eq_zero, add_zero]
    · simp [listsUpTo, pathWeight]
    · intro v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
      by_cases h0 : k x a = 0
      · rw [h0, zero_mul]
      · have := hk x a ha h0
        omega
  | succ n ih =>
    intro x hx
    rw [heq x, sum_pathWeight_listsUpTo_succ]
    congr 2
    refine List.map_congr_left fun a ha => ?_
    by_cases h0 : k x a = 0
    · rw [h0, zero_mul, zero_mul]
    · have := hk x a ha h0
      rw [ih a (by omega)]

end SafeAgents

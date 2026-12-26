import SafeAgents.Steer.Sequential

/-!
# Steerability over trajectory prevention goals, auxiliary lemmas (task 4.5 (B))

Technical lemmas for the statements of `notes/steerability.md`, Section 3, on the objects of
`SafeAgents/Steer/Sequential.lean`; nothing here carries meaning.

* **Folds**: `maxD` and `minD` of a list are values of the list and bounds of it.
* **Expectations** of a `FinDist`, read at the charged points: monotonicity, bounds under a
  probability law, positivity, sums over a list, the law given by a list of points.
* **Goal lists**: the members of `goalsUpTo`, and `sum_goalsUpTo_succ`, the sum over the goals of
  length at most `n + 1` as the empty goal plus a sum over the first cell.
-/

namespace SafeAgents

namespace Steerability

/-! ### Folds of `max` and `min` -/

section Folds

variable {K α : Type} [LinearOrder K]

/-- the maximum of a non-empty list is a member of the list.

* `l`: the list
* `K`: the values
* `[LinearOrder K]`: the order that `max` reads
* `d`: the value for the empty list (not used)

The leading ∀ binds the list `l`; the unnamed hypothesis is `l ≠ []`.  The result is
`maxD d l ∈ l`. -/
theorem maxD_mem (d : K) : ∀ l : List K, l ≠ [] → maxD d l ∈ l
  | [], h => absurd rfl h
  | a :: l, _ => by
      induction l generalizing a with
      | nil => simp [maxD]
      | cons b l ih =>
        have h := ih (max a b) (List.cons_ne_nil _ _)
        simp only [maxD, List.foldl_cons] at h ⊢
        rcases List.mem_cons.1 h with h | h
        · rw [h]
          rcases max_choice a b with h' | h' <;> simp [h']
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

/-- the minimum of a non-empty list is a member of the list.

* `l`: the list
* `K`: the values
* `[LinearOrder K]`: the order that `min` reads
* `d`: the value for the empty list (not used)

The leading ∀ binds the list `l`; the unnamed hypothesis is `l ≠ []`.  The result is
`minD d l ∈ l`. -/
theorem minD_mem (d : K) : ∀ l : List K, l ≠ [] → minD d l ∈ l
  | [], h => absurd rfl h
  | a :: l, _ => by
      induction l generalizing a with
      | nil => simp [minD]
      | cons b l ih =>
        have h := ih (min a b) (List.cons_ne_nil _ _)
        simp only [minD, List.foldl_cons] at h ⊢
        rcases List.mem_cons.1 h with h | h
        · rw [h]
          rcases min_choice a b with h' | h' <;> simp [h']
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

/-- a member of a list is at most the maximum of the list.

* `l`: the list
* `K`: the values
* `[LinearOrder K]`: the order that `max` reads
* `d`: the value for the empty list (not used)
* `x`: the member

The leading ∀ binds the list `l`; the unnamed hypothesis is `x ∈ l`.  The result is
`x ≤ maxD d l`. -/
theorem le_maxD_of_mem (d : K) {x : K} : ∀ l : List K, x ∈ l → x ≤ maxD d l
  | [], h => absurd h List.not_mem_nil
  | a :: l, h => by
      obtain ⟨h1, h2⟩ := le_foldl_max (fun y : K => y) l a
      rcases List.mem_cons.1 h with rfl | h
      · exact h1
      · exact h2 x h

/-- the fold of `min` is at most its start and every member.

* `l`: the list
* `i`: a number
* `K`: the values
* `[LinearOrder K]`: the order that `min` reads

The leading ∀ binds the list `l` and the start `i`.  The result is `l.foldl min i ≤ i` and
`l.foldl min i ≤ b` for every member `b`. -/
theorem foldl_min_le_all :
    ∀ (l : List K) (i : K), l.foldl min i ≤ i ∧ ∀ b ∈ l, l.foldl min i ≤ b
  | [], i => ⟨le_rfl, by simp⟩
  | b :: l, i => by
      obtain ⟨h1, h2⟩ := foldl_min_le_all l (min i b)
      refine ⟨h1.trans (min_le_left _ _), fun c hc => ?_⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact h1.trans (min_le_right _ _)
      · exact h2 c hc

/-- the minimum of a list is at most every member.

* `l`: the list
* `K`: the values
* `[LinearOrder K]`: the order that `min` reads
* `d`: the value for the empty list (not used)
* `x`: the member

The leading ∀ binds the list `l`; the unnamed hypothesis is `x ∈ l`.  The result is
`minD d l ≤ x`. -/
theorem minD_le_of_mem (d : K) {x : K} : ∀ l : List K, x ∈ l → minD d l ≤ x
  | [], h => absurd h List.not_mem_nil
  | a :: l, h => by
      obtain ⟨h1, h2⟩ := foldl_min_le_all l a
      rcases List.mem_cons.1 h with rfl | h
      · exact h1
      · exact h2 x h

/-- a bound of the members (and of `d` for the empty list) bounds the maximum.

* `K`: the values
* `[LinearOrder K]`: the order that `max` reads
* `d`: the value for the empty list
* `b`: the bound
* `l`: the list
* `hd`: the hypothesis `d ≤ b` if `l` is empty
* `hl`: the hypothesis that every member is at most `b`

The result is `maxD d l ≤ b`. -/
theorem maxD_le_of_forall (d b : K) (l : List K) (hd : l = [] → d ≤ b) (hl : ∀ x ∈ l, x ≤ b) :
    maxD d l ≤ b := by
  by_cases h : l = []
  · subst h
    exact hd rfl
  · exact hl _ (maxD_mem d l h)

/-- a bound of the members (and of `d` for the empty list) bounds the minimum.

* `K`: the values
* `[LinearOrder K]`: the order that `min` reads
* `d`: the value for the empty list
* `b`: the bound
* `l`: the list
* `hd`: the hypothesis `b ≤ d` if `l` is empty
* `hl`: the hypothesis that every member is at least `b`

The result is `b ≤ minD d l`. -/
theorem le_minD_of_forall (d b : K) (l : List K) (hd : l = [] → b ≤ d) (hl : ∀ x ∈ l, b ≤ x) :
    b ≤ minD d l := by
  by_cases h : l = []
  · subst h
    exact hd rfl
  · exact hl _ (minD_mem d l h)

/-- the minimum over a list is monotone in the values.

* `K`: the values
* `α`: the points of the list
* `[LinearOrder K]`: the order that `min` reads
* `d`: the value for the empty list
* `l`: the list
* `f`, `g`: the two functions
* `h`: the hypothesis `f a ≤ g a` at every member `a`

The result is `minD d (l.map f) ≤ minD d (l.map g)`. -/
theorem minD_map_mono (d : K) (l : List α) (f g : α → K) (h : ∀ a ∈ l, f a ≤ g a) :
    minD d (l.map f) ≤ minD d (l.map g) := by
  refine le_minD_of_forall _ _ _ (fun hl => ?_) fun x hx => ?_
  · rw [List.map_eq_nil_iff.1 hl]
    exact le_rfl
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact (minD_le_of_mem d _ (List.mem_map_of_mem ha)).trans (h a ha)

end Folds

/-! ### Expectations read at the charged points -/

section Expect

variable {K α β : Type}

/-- an expectation is monotone in the integrand, read at the charged points.

* `K`: the scalars
* `α`: the points
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the scalars form an ordered semiring
* `d`: the finitely supported weights
* `hd`: the hypothesis that the weights are non-negative
* `f`, `g`: the two integrands
* `h`: the hypothesis `f a ≤ g a` at every charged point `a`

The result is `E_d f ≤ E_d g`. -/
theorem expect_mono_of_charges [Semiring K] [PartialOrder K] [IsOrderedRing K] (d : FinDist K α)
    (hd : d.NonNeg) (f g : α → K) (h : ∀ a, d.Charges a → f a ≤ g a) :
    d.expect f ≤ d.expect g :=
  expect_le_of_charges d hd f g fun p hp hne => h p.1 ⟨p.2, hp, hne⟩

/-- an expectation reads its integrand at the charged points only.

* `K`: the scalars
* `α`: the points
* `[Semiring K]`: the sums and products of the weights
* `d`: the finitely supported weights
* `f`, `g`: the two integrands
* `h`: the hypothesis `f a = g a` at every charged point `a`

The result is `E_d f = E_d g`. -/
theorem expect_congr_of_charges [Semiring K] (d : FinDist K α) (f g : α → K)
    (h : ∀ a, d.Charges a → f a = g a) : d.expect f = d.expect g :=
  FinDist.expect_congr d f g fun p hp hne => h p.1 ⟨p.2, hp, hne⟩

/-- the expectation of a constant under a law of mass 1.

* `K`: the scalars
* `α`: the points
* `[Semiring K]`: the sums and products of the weights
* `d`: the finitely supported weights
* `hd`: the hypothesis that the mass of `d` is 1
* `c`: the constant

The result is `E_d c = c`. -/
theorem expect_const_of_mass [Semiring K] (d : FinDist K α) (hd : d.mass = 1) (c : K) :
    (d.expect fun _ => c) = c := by
  rw [expect_const', hd, one_mul]

/-- an upper bound of the integrand bounds the expectation under a probability law.

* `K`: the scalars
* `α`: the points
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the scalars form an ordered semiring
* `d`: the finitely supported weights
* `hd`: the hypothesis that `d` is a probability law
* `f`: the integrand
* `b`: the bound
* `h`: the hypothesis `f a ≤ b` at every charged point `a`

The result is `E_d f ≤ b`. -/
theorem expect_le_of_isProb [Semiring K] [PartialOrder K] [IsOrderedRing K] (d : FinDist K α)
    (hd : d.IsProb) (f : α → K) (b : K) (h : ∀ a, d.Charges a → f a ≤ b) : d.expect f ≤ b :=
  (expect_mono_of_charges d hd.1 f (fun _ => b) h).trans_eq (expect_const_of_mass d hd.2 b)

/-- a lower bound of the integrand bounds the expectation under a probability law.

* `K`: the scalars
* `α`: the points
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the scalars form an ordered semiring
* `d`: the finitely supported weights
* `hd`: the hypothesis that `d` is a probability law
* `f`: the integrand
* `b`: the bound
* `h`: the hypothesis `b ≤ f a` at every charged point `a`

The result is `b ≤ E_d f`. -/
theorem le_expect_of_isProb [Semiring K] [PartialOrder K] [IsOrderedRing K] (d : FinDist K α)
    (hd : d.IsProb) (f : α → K) (b : K) (h : ∀ a, d.Charges a → b ≤ f a) : b ≤ d.expect f :=
  (expect_const_of_mass d hd.2 b).symm.trans_le (expect_mono_of_charges d hd.1 (fun _ => b) f h)

/-- a function that is positive at the charged points has a positive expectation under a
probability law.

* `K`: the scalars
* `α`: the points
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `d`: the finitely supported weights
* `hd`: the hypothesis that `d` is a probability law
* `f`: the integrand
* `h`: the hypothesis `0 < f a` at every charged point `a`

The result is `0 < E_d f`. -/
theorem expect_pos_of_isProb [Field K] [LinearOrder K] [IsStrictOrderedRing K] (d : FinDist K α)
    (hd : d.IsProb) (f : α → K) (h : ∀ a, d.Charges a → 0 < f a) : 0 < d.expect f := by
  have hm : 0 < minD 1 (d.support.map f) := by
    by_cases hl : d.support.map f = []
    · rw [hl]
      exact zero_lt_one
    · obtain ⟨a, ha, hfa⟩ := List.mem_map.1 (minD_mem 1 _ hl)
      rw [← hfa]
      exact h a ((FinDist.mem_support_iff d a).1 ha)
  exact hm.trans_le (le_expect_of_isProb d hd f _ fun a ha =>
    minD_le_of_mem 1 _ (List.mem_map_of_mem ((FinDist.mem_support_iff d a).2 ha)))

/-- the expectation of a finite sum of integrands is the sum of the expectations.

* `l`: a list
* `K`: the scalars
* `α`: the points
* `β`: the indices of the sum
* `[Semiring K]`: the sums and products of the weights
* `d`: the finitely supported weights
* `F`: the integrand of each index

The leading ∀ binds the list `l` of the indices.  The result is `E_d Σ_b F b = Σ_b E_d (F b)`. -/
theorem expect_sum_map [Semiring K] (d : FinDist K α) (F : β → α → K) : ∀ l : List β,
    (d.expect fun a => (l.map fun b => F b a).sum) = (l.map fun b => d.expect (F b)).sum
  | [] => by simp only [List.map_nil, List.sum_nil, expect_const', mul_zero]
  | b :: l => by
      simp only [List.map_cons, List.sum_cons, FinDist.expect_add_fun, expect_sum_map d F l]

/-- the expectation under the law given by a list of points and a weight function.

* `K`: the scalars
* `α`: the points
* `[Semiring K]`: the sums and products of the weights
* `xs`: the points
* `w`: the weights
* `f`: the integrand

The result is `E f = Σ_a w a · f a`. -/
theorem expect_ofFn [Semiring K] (xs : List α) (w : α → K) (f : α → K) :
    (FinDist.ofFn xs w).expect f = (xs.map fun a => w a * f a).sum := by
  simp only [FinDist.ofFn, FinDist.expect, List.map_map, Function.comp_def, smul_eq_mul]

end Expect

/-! ### Goal lists -/

section Goals

variable {C V : Type}

/-- the sum over a `flatMap` is the iterated sum.

* `l`: the list
* `V`: the values
* `α`, `β`: the points of the two lists
* `[AddCommMonoid V]`: the sums of the values
* `f`: the inner list of each point
* `F`: the summand

The leading ∀ binds the outer list `l`.  The result is
`Σ_{b ∈ l.flatMap f} F b = Σ_{a ∈ l} Σ_{b ∈ f a} F b`. -/
theorem sum_map_flatMap {α β : Type} [AddCommMonoid V] (f : α → List β) (F : β → V) :
    ∀ l : List α, ((l.flatMap f).map F).sum = (l.map fun a => ((f a).map F).sum).sum
  | [] => rfl
  | a :: l => by
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, sum_map_flatMap f F l]

/-- the members of `goalsOfLength cells k` are the lists of `k` listed cells.

* `k`: the length
* `g`: the list
* `C`: the cells
* `cells`: the list of the cells

The leading ∀ binds the length `k` and the list `g`.  The result is
`g ∈ goalsOfLength cells k ↔ g.length = k ∧ ∀ c ∈ g, c ∈ cells`. -/
theorem mem_goalsOfLength (cells : List C) :
    ∀ (k : ℕ) (g : List C), g ∈ goalsOfLength cells k ↔ g.length = k ∧ ∀ c ∈ g, c ∈ cells
  | 0, [] => by simp [goalsOfLength]
  | 0, c :: g => by simp [goalsOfLength]
  | k + 1, [] => by simp [goalsOfLength]
  | k + 1, c :: g => by
      simp only [goalsOfLength, List.mem_flatMap, List.mem_map, mem_goalsOfLength cells k,
        List.length_cons, List.mem_cons, List.cons.injEq]
      constructor
      · rintro ⟨a, ha, g', ⟨hg', hc⟩, rfl, rfl⟩
        refine ⟨by rw [hg'], ?_⟩
        rintro x (rfl | hx)
        · exact ha
        · exact hc x hx
      · rintro ⟨hk, hc⟩
        exact ⟨c, hc c (Or.inl rfl), g, ⟨by omega, fun x hx => hc x (Or.inr hx)⟩, rfl, rfl⟩

/-- the members of `goalsUpTo cells n` are the lists of at most `n` listed cells.

* `C`: the cells
* `cells`: the list of the cells
* `n`: the horizon
* `g`: the list

The result is `g ∈ goalsUpTo cells n ↔ g.length ≤ n ∧ ∀ c ∈ g, c ∈ cells`. -/
theorem mem_goalsUpTo (cells : List C) (n : ℕ) (g : List C) :
    g ∈ goalsUpTo cells n ↔ g.length ≤ n ∧ ∀ c ∈ g, c ∈ cells := by
  simp only [goalsUpTo, List.mem_flatMap, List.mem_range, mem_goalsOfLength]
  constructor
  · rintro ⟨k, hk, hg, hc⟩
    exact ⟨by omega, hc⟩
  · rintro ⟨hg, hc⟩
    exact ⟨g.length, by omega, rfl, hc⟩

/-- the sum over the goals of length `k + 1`, by the first cell.

* `C`: the cells
* `V`: the values
* `[AddCommMonoid V]`: the sums of the values
* `cells`: the list of the cells
* `k`: the length
* `F`: the summand

The result is `Σ_{|g| = k + 1} F g = Σ_c Σ_{|g| = k} F (c :: g)`. -/
theorem sum_goalsOfLength_succ [AddCommMonoid V] (cells : List C) (k : ℕ) (F : List C → V) :
    ((goalsOfLength cells (k + 1)).map F).sum
      = (cells.map fun c => ((goalsOfLength cells k).map fun g => F (c :: g)).sum).sum := by
  rw [goalsOfLength, sum_map_flatMap]
  simp only [List.map_map, Function.comp_def]

/-- the goals of length at most `n + 1` are those of length at most `n` and those of length
`n + 1`.

* `C`: the cells
* `cells`: the list of the cells
* `n`: the horizon

The result is `goalsUpTo cells (n + 1) = goalsUpTo cells n ++ goalsOfLength cells (n + 1)`. -/
theorem goalsUpTo_succ (cells : List C) (n : ℕ) :
    goalsUpTo cells (n + 1) = goalsUpTo cells n ++ goalsOfLength cells (n + 1) := by
  simp only [goalsUpTo, List.range_succ (n := n + 1), List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

/-- **the sum over the goals of length at most `n + 1`**, by the first cell.

* `n`: the horizon
* `C`: the cells
* `V`: the values
* `[AddCommMonoid V]`: the sums of the values
* `cells`: the list of the cells
* `F`: the summand

The leading ∀ binds the horizon `n`.  The result is
`Σ_{|g| ≤ n + 1} F g = F [] + Σ_c Σ_{|g| ≤ n} F (c :: g)`. -/
theorem sum_goalsUpTo_succ [AddCommMonoid V] (cells : List C) (F : List C → V) : ∀ n : ℕ,
    ((goalsUpTo cells (n + 1)).map F).sum
      = F [] + (cells.map fun c => ((goalsUpTo cells n).map fun g => F (c :: g)).sum).sum
  | 0 => by
      have h0 : goalsUpTo cells 0 = goalsOfLength cells 0 := by
        simp [goalsUpTo, List.range_succ]
      rw [goalsUpTo_succ, List.map_append, List.sum_append, sum_goalsOfLength_succ, h0]
      simp [goalsOfLength]
  | n + 1 => by
      rw [goalsUpTo_succ, List.map_append, List.sum_append, sum_goalsUpTo_succ cells F n,
        sum_goalsOfLength_succ, add_assoc, ← List.sum_map_add]
      simp only [goalsUpTo_succ cells n, List.map_append, List.sum_append]

end Goals

end Steerability

end SafeAgents

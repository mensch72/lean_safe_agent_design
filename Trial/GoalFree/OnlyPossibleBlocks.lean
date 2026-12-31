import Trial.GoalFree.OnlyPossibleDiffer
import Trial.GoalFree.OnlyPossibleMixed

/-!
# The blocks of the three-outcome, three-plan example

For `threeWays`, plan `i` can reach every outcome except `i`.  Consequently a
finite set of outcomes is a block precisely when it contains at least two
outcomes.  These are standalone combinatorial lemmas; no metric comparison is
needed for their proofs.
-/

namespace SafeAgents

open Pool

namespace GoalFree

/-- The law of `threeWays`, written as a conditional. -/
theorem threeWays_law_apply (i y : Fin 3) :
    threeWays.menu.law i y = if y = i then (0 : ℝ) else 1 / 2 := by
  rfl

/-- A plan can reach an outcome exactly when the outcome is not its avoided one. -/
theorem threeWays_law_ne_zero_iff (i y : Fin 3) :
    threeWays.menu.law i y ≠ 0 ↔ y ≠ i := by
  rw [threeWays_law_apply]
  by_cases h : y = i <;> simp [h]

/-- A plan avoids exactly its corresponding outcome. -/
theorem threeWays_law_eq_zero_iff (i y : Fin 3) :
    threeWays.menu.law i y = 0 ↔ y = i := by
  rw [threeWays_law_apply]
  by_cases h : y = i <;> simp [h]

/-- Unfolding `Blocks` on `threeWays` gives a purely finite statement. -/
theorem blocks_threeWays_iff (C : Finset (Fin 3)) :
    Blocks threeWays C ↔ ∀ i, ∃ y ∈ C, y ≠ i := by
  constructor
  · intro h i
    obtain ⟨y, hyC, hy⟩ := h i
    exact ⟨y, hyC, (threeWays_law_ne_zero_iff i y).1 hy⟩
  · intro h i
    obtain ⟨y, hyC, hyi⟩ := h i
    exact ⟨y, hyC, (threeWays_law_ne_zero_iff i y).2 hyi⟩

/-- Every pair of distinct outcomes is a block, and no singleton is a block. -/
theorem blocks_threeWays_pair (i j : Fin 3) :
    Blocks threeWays ({i, j} : Finset (Fin 3)) ↔ i ≠ j := by
  rw [blocks_threeWays_iff]
  constructor
  · intro h hij
    subst j
    obtain ⟨y, hy, hyi⟩ := h i
    simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at hy
    subst y
    exact hyi rfl
  · intro hij k
    by_cases hki : i = k
    · refine ⟨j, by simp, ?_⟩
      intro hjk
      exact hij (hki.trans hjk.symm)
    · exact ⟨i, by simp, hki⟩

/-- A singleton is never a block on `threeWays`. -/
theorem not_blocks_threeWays_singleton (i : Fin 3) :
    ¬ Blocks threeWays ({i} : Finset (Fin 3)) := by
  intro h
  obtain ⟨y, hy, hyi⟩ := (blocks_threeWays_iff {i}).1 h i
  simp only [Finset.mem_singleton] at hy
  subst y
  exact hyi rfl

/-- Every block has at least two elements. -/
theorem two_le_card_of_blocks_threeWays {C : Finset (Fin 3)}
    (hC : Blocks threeWays C) : 2 ≤ C.card := by
  obtain ⟨y, hyC, -⟩ := (blocks_threeWays_iff C).1 hC 0
  obtain ⟨z, hzC, hzy⟩ := (blocks_threeWays_iff C).1 hC y
  exact Finset.one_lt_card.2 ⟨z, hzC, y, hyC, hzy⟩

/-- The exact block characterization: blocks are precisely the sets of cardinality
at least two. -/
theorem blocks_threeWays_iff_two_le_card (C : Finset (Fin 3)) :
    Blocks threeWays C ↔ 2 ≤ C.card := by
  constructor
  · exact two_le_card_of_blocks_threeWays
  · intro hC
    obtain ⟨y, hyC, z, hzC, hyz⟩ := Finset.one_lt_card.1 hC
    rw [blocks_threeWays_iff]
    intro i
    by_cases hiy : y = i
    · refine ⟨z, hzC, ?_⟩
      intro hzi
      exact hyz (hiy.trans hzi.symm)
    · exact ⟨y, hyC, hiy⟩

/-- Block weights on `threeWays` are exactly the nonnegative weights whose
pairwise sums are at least one. -/
theorem blockWeights_threeWays_iff {b : Fin 3 → ℝ} :
    BlockWeights threeWays b ↔
      (∀ y, 0 ≤ b y) ∧ ∀ i j : Fin 3, i ≠ j → 1 ≤ b i + b j := by
  constructor
  · intro hb
    refine ⟨hb.1, fun i j hij => ?_⟩
    have hB : Blocks threeWays (show Finset (Fin 3) from {i, j}) :=
      (blocks_threeWays_pair i j).2 hij
    exact (hb.2 _ hB).trans (Finset.sum_pair hij).le
  · intro hb
    refine ⟨hb.1, fun C hC => ?_⟩
    change Finset (Fin 3) at C
    have hcard : 2 ≤ C.card := (blocks_threeWays_iff_two_le_card C).1 hC
    obtain ⟨y, hyC, z, hzC, hyz⟩ := Finset.one_lt_card.1 hcard
    have hsub : ({y, z} : Finset (Fin 3)) ⊆ C := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hyC
      · exact hzC
    calc
      1 ≤ b y + b z := hb.2 y z hyz
      _ = ∑ w ∈ ({y, z} : Finset (Fin 3)), b w := by rw [Finset.sum_pair hyz]
      _ ≤ ∑ w ∈ C, b w :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => hb.1 w)

/-- Root block weights on `threeWays` are exactly the nonnegative weights whose
pairwise `q`-powers sum to at least one. -/
theorem rootWeights_block_threeWays_iff {q : ℝ} {d : Fin 3 → ℝ} :
    d ∈ RootWeights BlockWeights q threeWays ↔
      (∀ y, 0 ≤ d y) ∧ ∀ i j : Fin 3, i ≠ j → 1 ≤ d i ^ q + d j ^ q := by
  constructor
  · rintro ⟨hd0, hb⟩
    have hp := (blockWeights_threeWays_iff).1 hb
    refine ⟨hd0, fun i j hij => ?_⟩
    simpa using hp.2 i j hij
  · intro hd
    refine ⟨hd.1, (blockWeights_threeWays_iff).2 ⟨?_, ?_⟩⟩
    · exact fun y => Real.rpow_nonneg (hd.1 y) q
    · intro i j hij
      simpa using hd.2 i j hij

end GoalFree

end SafeAgents

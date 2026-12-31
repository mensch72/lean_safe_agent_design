import Trial.AxiomPool.OthersReadings

/-!
# Infinitely many options: the finite attainment theorem can fail

For a finite table, `sureShown_spec` says that some pure option of the person attains the
least-chance value.  The explicit infinite table below has least upper bound `1` for the values
that pure options guarantee, but no option guarantees `1`.  In fact, the set of guaranteed values
has no greatest element at all.
-/

namespace SafeAgents.Others

open Set

/-- The values that some pure option of the person guarantees against every option of the others. -/
def guaranteed {A B : Type} (M : A → B → ℝ) : Set ℝ :=
  {v | ∃ a, ∀ b, v ≤ M a b}

/-- The least-chance value for an arbitrary option type, when the guaranteed values have a
supremum.  As usual for `sSup` on `ℝ`, this definition is only informative for a bounded,
nonempty set; the theorems below prove those properties for the explicit example. -/
noncomputable def infiniteShown {A B : Type} (M : A → B → ℝ) : ℝ :=
  sSup (guaranteed M)

/-- An infinite table whose rows increase strictly towards `1`.  The column is irrelevant. -/
noncomputable def increasingTable : ℕ → ℕ → ℝ :=
  fun n _ => 1 - 1 / (n + 1 : ℝ)

/-- Every entry of the counterexample is a chance. -/
theorem increasingTable_chances : Chances increasingTable := by
  intro n b
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hden : (0 : ℝ) < n + 1 := by linarith
  have hdiv0 : 0 ≤ 1 / (n + 1 : ℝ) := div_nonneg zero_le_one hden.le
  have hdiv1 : 1 / (n + 1 : ℝ) ≤ 1 := by
    apply (div_le_one hden).mpr
    linarith
  dsimp [increasingTable]
  constructor <;> linarith

/-- The value in row `n` is itself guaranteed by that row. -/
theorem increasingTable_value_mem (n : ℕ) :
    increasingTable n 0 ∈ guaranteed increasingTable := by
  refine ⟨n, fun b => ?_⟩
  simp [increasingTable]

/-- Every guaranteed value is strictly below `1`. -/
theorem mem_guaranteed_increasingTable_lt_one {v : ℝ}
    (hv : v ∈ guaranteed increasingTable) : v < 1 := by
  obtain ⟨n, hn⟩ := hv
  have h := hn 0
  have hpos : 0 < 1 / (n + 1 : ℝ) := by
    have : (0 : ℝ) < n + 1 := by positivity
    positivity
  dsimp [increasingTable] at h
  linarith

/-- The guaranteed values have least upper bound `1`, although `1` is not one of them. -/
theorem isLUB_guaranteed_increasingTable :
    IsLUB (guaranteed increasingTable) 1 := by
  constructor
  · intro v hv
    exact (mem_guaranteed_increasingTable_lt_one hv).le
  · intro v hv
    by_contra! hv1
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) (sub_pos.mpr hv1)
    have hle : increasingTable n 0 ≤ v := hv (increasingTable_value_mem n)
    dsimp [increasingTable] at hle hn
    linarith

/-- The infinite least-chance value of the example is `1`. -/
theorem infiniteShown_increasingTable : infiniteShown increasingTable = 1 := by
  apply IsLUB.csSup_eq isLUB_guaranteed_increasingTable
  exact ⟨increasingTable 0 0, increasingTable_value_mem 0⟩

/-- No pure option attains the infinite least-chance value. -/
theorem infiniteShown_increasingTable_not_attained :
    ¬ ∃ a, ∀ b, infiniteShown increasingTable ≤ increasingTable a b := by
  rw [infiniteShown_increasingTable]
  rintro ⟨a, ha⟩
  exact (not_le_of_gt (mem_guaranteed_increasingTable_lt_one
    (increasingTable_value_mem a))) (ha 0)

/-- The set of guaranteed values has no greatest element. -/
theorem no_greatest_guaranteed_increasingTable :
    ¬ ∃ v, IsGreatest (guaranteed increasingTable) v := by
  rintro ⟨v, hv, hub⟩
  have h1 : 1 ≤ v := isLUB_guaranteed_increasingTable.2 hub
  have h2 : v < 1 := mem_guaranteed_increasingTable_lt_one hv
  linarith

/-- **Infinite options counterexample.**  The supremum exists and equals `1`, but the finite
attainment pattern fails: no pure option attains it, and the guaranteed set has no greatest
element. -/
theorem infinite_shown_counterexample :
    IsLUB (guaranteed increasingTable) 1 ∧
      infiniteShown increasingTable = 1 ∧
      (¬ ∃ a, ∀ b, infiniteShown increasingTable ≤ increasingTable a b) ∧
      (¬ ∃ v, IsGreatest (guaranteed increasingTable) v) := by
  exact ⟨isLUB_guaranteed_increasingTable, infiniteShown_increasingTable,
    infiniteShown_increasingTable_not_attained, no_greatest_guaranteed_increasingTable⟩

end SafeAgents.Others

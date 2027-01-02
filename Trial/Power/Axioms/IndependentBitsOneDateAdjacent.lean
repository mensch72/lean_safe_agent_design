import Trial.Power.Axioms.IndependentBitsOneDateNonlocal

/-!
# Actual infinite loss for a split across the first two stays

For exponent `0 ≤ θ ≤ 1`, an arbitrary nonnegative split `x`, `y` of the bits
between stays zero and one has no smaller loss than at least one of the two
one-date plans using all `x + y` bits.  The statement uses the actual infinite
`bitsLoss`, including its geometric baseline tail.
-/

namespace SafeAgents.TwoRates.IndependentBitsOneDateAdjacent

open Set Finset SafeAgents.TwoRates
open SafeAgents.TwoRates.IndependentBitsOneDate
open SafeAgents.TwoRates.IndependentBitsOneDateNonlocal

/-- Releases of `x` bits at stay zero and `y` bits at stay one. -/
noncomputable def adjacent (x y : ℝ) : ℕ → ℝ :=
  fun t => oneDate x 0 t + oneDate y 1 t

/-- `adjacent x y` is a plan for `x + y` bits when both releases are nonnegative. -/
lemma isBitsPlan_adjacent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IsBitsPlan (x + y) (adjacent x y) := by
  exact isBitsPlan_add (isBitsPlan_oneDate hx 0) (isBitsPlan_oneDate hy 1)

/-- The adjacent plan has no releases from stay two onwards. -/
lemma zeroAfter_adjacent (x y : ℝ) : ZeroAfter (adjacent x y) 2 := by
  intro t ht
  have h0 : t ≠ 0 := by omega
  have h1 : t ≠ 1 := by omega
  simp [adjacent, oneDate, h0, h1]

@[simp] lemma adjacent_zero (x y : ℝ) : adjacent x y 0 = x := by
  norm_num [adjacent, oneDate]

@[simp] lemma adjacent_one (x y : ℝ) : adjacent x y 1 = y := by
  norm_num [adjacent, oneDate]

/-- The count after the adjacent releases is the no-bits baseline. -/
lemma bitsCount_adjacent_two {a x y : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    bitsCount a (adjacent x y) 2 = (1 - a)⁻¹ :=
  bitsCount_eq_baseline_of_zeroAfter ha0 ha1 (zeroAfter_adjacent x y) (le_refl 2)

/-- The count in stay one is the second count in the two-stay formula. -/
lemma bitsCount_adjacent_one {a x y : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    bitsCount a (adjacent x y) 1 = secondCount a ((2 : ℝ) ^ y) ((1 - a)⁻¹) := by
  rw [bitsCount_eq ha0 ha1 (isBitsPlan_adjacent hx hy) 1]
  norm_num only [adjacent_one, show 1 + 1 = 2 by omega,
    bitsCount_adjacent_two ha0 ha1]
  rfl

/-- The count in stay zero is the first count in the two-stay formula. -/
lemma bitsCount_adjacent_zero {a x y : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    bitsCount a (adjacent x y) 0 =
      firstCount a ((2 : ℝ) ^ x) ((2 : ℝ) ^ y) ((1 - a)⁻¹) := by
  rw [bitsCount_eq ha0 ha1 (isBitsPlan_adjacent hx hy) 0]
  norm_num only [Nat.zero_add, adjacent_zero, bitsCount_adjacent_one ha0 ha1 hx hy]
  rfl

/-- The actual infinite loss of an adjacent split is its two-stay loss plus the
common geometric baseline tail. -/
lemma bitsLoss_adjacent {a g θ x y : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hg0 : 0 ≤ g) (hg1 : g < 1) (hθ : 0 ≤ θ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    bitsLoss a g θ (adjacent x y) =
      twoStayLoss a g θ ((2 : ℝ) ^ x) ((2 : ℝ) ^ y) ((1 - a)⁻¹) +
        (g ^ 2 * (1 - g)⁻¹) * ((1 - a)⁻¹) ^ (-θ) := by
  rw [bitsLoss_eq_prefix_add_tail ha0 ha1 hg0 hg1 hθ
    (isBitsPlan_adjacent hx hy) (zeroAfter_adjacent x y)]
  norm_num [Finset.sum_range_succ, bitsCount_adjacent_zero ha0 ha1 hx hy,
    bitsCount_adjacent_one ha0 ha1 hx hy, twoStayLoss]

/-- A one-date release at stay zero is the left endpoint of the adjacent splits. -/
lemma oneDate_zero_eq_adjacent (B : ℝ) : oneDate B 0 = adjacent B 0 := by
  funext t
  by_cases h0 : t = 0 <;> by_cases h1 : t = 1 <;>
    simp [adjacent, oneDate, h0, h1]

/-- A one-date release at stay one is the right endpoint of the adjacent splits. -/
lemma oneDate_one_eq_adjacent (B : ℝ) : oneDate B 1 = adjacent 0 B := by
  funext t
  by_cases h0 : t = 0 <;> by_cases h1 : t = 1 <;>
    simp [adjacent, oneDate, h0, h1]

/-- **One of the first two one-date plans is no worse than any adjacent split.**
For positive `a < 1`, nonnegative `g < 1`, exponent `0 ≤ θ ≤ 1`, and nonnegative
releases `x`, `y`, the smaller actual infinite loss of the one-date plans at stays
one and zero is at most the actual infinite loss of `adjacent x y`.  The parameters
`a`, `g`, `θ` are the two discounts and the exponent; `x + y` is the total number
of bits, and the common tail after stay one is included on both sides. -/
theorem min_bitsLoss_oneDate_le_adjacent {a g θ x y : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hg0 : 0 ≤ g) (hg1 : g < 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min (bitsLoss a g θ (oneDate (x + y) 1)) (bitsLoss a g θ (oneDate (x + y) 0)) ≤
      bitsLoss a g θ (adjacent x y) := by
  have ha0 : 0 ≤ a := ha.le
  have hB : 0 ≤ x + y := add_nonneg hx hy
  have hC : 0 < (1 - a)⁻¹ := inv_pos.mpr (sub_pos.mpr ha1)
  have hc : 1 ≤ (2 : ℝ) ^ (x + y) := Real.one_le_rpow one_le_two hB
  have hX : (2 : ℝ) ^ x ∈ Icc (1 : ℝ) ((2 : ℝ) ^ (x + y)) := by
    constructor
    · exact Real.one_le_rpow one_le_two hx
    · exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hdiv : (2 : ℝ) ^ (x + y) / (2 : ℝ) ^ x = (2 : ℝ) ^ y := by
    rw [Real.rpow_add two_pos]
    field_simp
  have h := min_twoStayLoss_endpoints_le (a := a) (g := g) (θ := θ)
    (c := (2 : ℝ) ^ (x + y)) (V := (1 - a)⁻¹) (x := (2 : ℝ) ^ x)
    ha hg0 hθ0 hθ1 hc hC hX
  rw [hdiv] at h
  have hloss₀ : bitsLoss a g θ (adjacent (x + y) 0) =
      twoStayLoss a g θ ((2 : ℝ) ^ (x + y)) 1 ((1 - a)⁻¹) +
        (g ^ 2 * (1 - g)⁻¹) * ((1 - a)⁻¹) ^ (-θ) := by
    simpa using bitsLoss_adjacent (a := a) (g := g) (θ := θ)
      (x := x + y) (y := 0) ha0 ha1 hg0 hg1 hθ0 hB (le_refl 0)
  have hloss₁ : bitsLoss a g θ (adjacent 0 (x + y)) =
      twoStayLoss a g θ 1 ((2 : ℝ) ^ (x + y)) ((1 - a)⁻¹) +
        (g ^ 2 * (1 - g)⁻¹) * ((1 - a)⁻¹) ^ (-θ) := by
    simpa using bitsLoss_adjacent (a := a) (g := g) (θ := θ)
      (x := 0) (y := x + y) ha0 ha1 hg0 hg1 hθ0 (le_refl 0) hB
  have hloss : bitsLoss a g θ (adjacent x y) =
      twoStayLoss a g θ ((2 : ℝ) ^ x) ((2 : ℝ) ^ y) ((1 - a)⁻¹) +
        (g ^ 2 * (1 - g)⁻¹) * ((1 - a)⁻¹) ^ (-θ) :=
    bitsLoss_adjacent ha0 ha1 hg0 hg1 hθ0 hx hy
  rw [oneDate_one_eq_adjacent, oneDate_zero_eq_adjacent, hloss₁, hloss₀, hloss]
  rw [min_add_add_right]
  exact add_le_add_left h _

/-- **Some one date is no worse than an adjacent split.** For the discounts `a`,
`g`, exponent `θ`, and nonnegative releases `x`, `y` accepted by
`min_bitsLoss_oneDate_le_adjacent`, there is a natural release date `T` for which
the one-date plan using all `x + y` bits has actual infinite loss no greater than
that of `adjacent x y`. -/
theorem exists_oneDate_le_adjacent {a g θ x y : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hg0 : 0 ≤ g) (hg1 : g < 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ T : ℕ, bitsLoss a g θ (oneDate (x + y) T) ≤ bitsLoss a g θ (adjacent x y) := by
  rcases le_total (bitsLoss a g θ (oneDate (x + y) 1))
    (bitsLoss a g θ (oneDate (x + y) 0)) with h | h
  · refine ⟨1, ?_⟩
    have hm := min_bitsLoss_oneDate_le_adjacent ha ha1 hg0 hg1 hθ0 hθ1 hx hy
    rwa [min_eq_left h] at hm
  · refine ⟨0, ?_⟩
    have hm := min_bitsLoss_oneDate_le_adjacent ha ha1 hg0 hg1 hθ0 hθ1 hx hy
    rwa [min_eq_right h] at hm

/-- **The adjacent one-date reduction in the report's rate parameters.** For
positive `a < 1`, nonnegative `g < 1`, positive `ζ`, and `0 ≤ η ≤ ζ`, every
nonnegative adjacent split `x`, `y` has a one-date plan using all `x + y` bits
with no greater actual infinite loss at exponent `η / ζ`. -/
theorem exists_oneDate_le_adjacent_of_eta_le_zeta {a g ζ η x y : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg0 : 0 ≤ g) (hg1 : g < 1)
    (hζ : 0 < ζ) (hη : 0 ≤ η) (hηζ : η ≤ ζ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ T : ℕ, bitsLoss a g (η / ζ) (oneDate (x + y) T) ≤
      bitsLoss a g (η / ζ) (adjacent x y) :=
  exists_oneDate_le_adjacent ha ha1 hg0 hg1 (div_nonneg hη hζ.le)
    ((div_le_one hζ).mpr hηζ) hx hy

end SafeAgents.TwoRates.IndependentBitsOneDateAdjacent

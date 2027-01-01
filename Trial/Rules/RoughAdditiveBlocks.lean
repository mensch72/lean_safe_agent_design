import Trial.Rules.RoughSharpVariance

/-!
# Additive errors shared within independent blocks

For a realised block map, each part has a real-valued error function on its
block's error space.  We centre that function at the weighted mean of the
realised block.  Parts in different blocks then have zero cross-moment by the
finite-product factorisation in `RoughSharpVariance`; parts in one block may be
arbitrarily correlated because they use the same coordinate.

The main bound is `blockTotal_square_le`: if every centred part error is at
most `c` and every block fibre has at most `B` parts, the expected square of
the total discrepancy is at most `n * B * c²`.  No cross-block independence is
needed beyond the product law on the block coordinates.
-/

namespace SafeAgents.Events.AdditiveBlocks

open SafeAgents SafeAgents.Constrained Finset

variable {J β Ξ : Type} [Fintype J] [DecidableEq J] [Fintype β] [DecidableEq β]

/-- The weighted mean of part `j`'s error function under block `b`'s law. -/
def blockCenter (t : β → Finset Ξ) (w : β → Ξ → ℝ) (g : J → Ξ → ℝ)
    (j : J) (b : β) : ℝ :=
  ∑ x ∈ t b, w b x * g j x

/-- A part error centred using the law of its realised block. -/
def blockDiscrepancy (t : β → Finset Ξ) (w : β → Ξ → ℝ) (g : J → Ξ → ℝ)
    (block : J → β) (θ : β → Ξ) (j : J) : ℝ :=
  g j (θ (block j)) - blockCenter t w g j (block j)

/-- The total centred discrepancy over all parts. -/
def blockTotal (t : β → Finset Ξ) (w : β → Ξ → ℝ) (g : J → Ξ → ℝ)
    (block : J → β) (θ : β → Ξ) : ℝ :=
  ∑ j, blockDiscrepancy t w g block θ j

/-- The fibre of parts sharing part `i`'s block. -/
noncomputable def blockFiber (block : J → β) (i : J) : Finset J := by
  classical
  exact Finset.univ.filter fun j => block j = block i

@[simp] theorem mem_blockFiber {block : J → β} {i j : J} :
    j ∈ blockFiber block i ↔ block j = block i := by
  classical
  simp [blockFiber]

variable {t : β → Finset Ξ} {w : β → Ξ → ℝ} {g : J → Ξ → ℝ}
  {block : J → β}

/-- Subtraction commutes with the finite product expectation. -/
theorem drawMean_sub (F G : (β → Ξ) → ℝ) :
    drawMean t w (fun θ => F θ - G θ) = drawMean t w F - drawMean t w G := by
  unfold drawMean
  simp only [mul_sub, Finset.sum_sub_distrib]

/-- Product expectation is linear over a finite sum indexed by any finite type. -/
theorem drawMean_sum {ι : Type} [Fintype ι] (F : ι → (β → Ξ) → ℝ) :
    drawMean t w (fun θ => ∑ i, F i θ) = ∑ i, drawMean t w (F i) := by
  classical
  unfold drawMean
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

/-- A block-centred error function has weighted mean zero in that block. -/
theorem weighted_sub_blockCenter (hw : w ∈ lawsOf t) (j : J) (b : β) :
    ∑ x ∈ t b, w b x * (g j x - blockCenter t w g j b) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    lawsOf_sum hw, one_mul, blockCenter, sub_self]

/-- Every induced part discrepancy is centred under the block product. -/
theorem drawMean_blockDiscrepancy (hw : w ∈ lawsOf t) (j : J) :
    drawMean t w (fun θ => blockDiscrepancy t w g block θ j) = 0 := by
  unfold blockDiscrepancy
  rw [drawMean_sub]
  rw [BoundedDifferencesSharpness.drawMean_coord hw
    (fun _ x => g j x) (block j)]
  rw [show (∑ x ∈ t (block j), w (block j) x * g j x) =
    blockCenter t w g j (block j) from rfl]
  rw [drawMean_const hw, sub_self]

/-- The total discrepancy is centred. -/
theorem drawMean_blockTotal (hw : w ∈ lawsOf t) :
    drawMean t w (blockTotal t w g block) = 0 := by
  unfold blockTotal
  rw [drawMean_sum]
  apply Finset.sum_eq_zero
  intro j _
  exact drawMean_blockDiscrepancy hw j

/-- Cross-moments between different blocks vanish by product factorisation. -/
theorem drawMean_blockCross_of_ne (hw : w ∈ lawsOf t) {i j : J}
    (hij : block i ≠ block j) :
    drawMean t w (fun θ => blockDiscrepancy t w g block θ i *
      blockDiscrepancy t w g block θ j) = 0 := by
  unfold blockDiscrepancy
  rw [BoundedDifferencesSharpness.drawMean_pair_of_ne hw hij
    (fun _ x => g i x - blockCenter t w g i (block i))
    (fun _ x => g j x - blockCenter t w g j (block j))]
  rw [weighted_sub_blockCenter hw i (block i),
    weighted_sub_blockCenter hw j (block j), zero_mul]

/-- Any product of two centred part discrepancies has expectation at most
`c²` when both possible part errors are bounded by `c`. -/
theorem drawMean_blockCross_le (hw : w ∈ lawsOf t) {c : ℝ}
    (hbound : ∀ j b x, x ∈ t b →
      |g j x - blockCenter t w g j b| ≤ c) (i j : J) :
    drawMean t w (fun θ => blockDiscrepancy t w g block θ i *
      blockDiscrepancy t w g block θ j) ≤ c ^ 2 := by
  calc
    _ ≤ drawMean t w (fun _ => c ^ 2) := by
      apply drawMean_mono hw
      intro θ hθ
      have hi := hbound i (block i) (θ (block i)) (Fintype.mem_piFinset.1 hθ _)
      have hj := hbound j (block j) (θ (block j)) (Fintype.mem_piFinset.1 hθ _)
      have hc : 0 ≤ c := (abs_nonneg _).trans hi
      calc
        blockDiscrepancy t w g block θ i * blockDiscrepancy t w g block θ j ≤
            |blockDiscrepancy t w g block θ i * blockDiscrepancy t w g block θ j| :=
          le_abs_self _
        _ = |blockDiscrepancy t w g block θ i| *
            |blockDiscrepancy t w g block θ j| := abs_mul _ _
        _ ≤ c * c := mul_le_mul hi hj (abs_nonneg _) hc
        _ = c ^ 2 := by ring
    _ = c ^ 2 := drawMean_const hw _

/-- Expand the square of the total discrepancy into part pairs. -/
theorem blockTotal_sq_expand (θ : β → Ξ) :
    (blockTotal t w g block θ) ^ 2 =
      ∑ i, ∑ j, blockDiscrepancy t w g block θ i *
        blockDiscrepancy t w g block θ j := by
  unfold blockTotal
  rw [pow_two, Fintype.sum_mul_sum]

/-- Product expectation of the expanded square. -/
theorem drawMean_blockTotal_sq_eq (hw : w ∈ lawsOf t) :
    drawMean t w (fun θ => (blockTotal t w g block θ) ^ 2) =
      ∑ i, ∑ j, drawMean t w (fun θ => blockDiscrepancy t w g block θ i *
        blockDiscrepancy t w g block θ j) := by
  calc
    _ = drawMean t w (fun θ => ∑ i, ∑ j,
        blockDiscrepancy t w g block θ i * blockDiscrepancy t w g block θ j) := by
      apply drawMean_congr
      intro θ _
      exact blockTotal_sq_expand θ
    _ = ∑ i, drawMean t w (fun θ => ∑ j,
        blockDiscrepancy t w g block θ i * blockDiscrepancy t w g block θ j) := by
      rw [drawMean_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [drawMean_sum]

/-- Only the fibre of `i` contributes to its cross-moment row. -/
theorem sum_blockCross_eq_fiber (hw : w ∈ lawsOf t) (i : J) :
    (∑ j, drawMean t w (fun θ => blockDiscrepancy t w g block θ i *
      blockDiscrepancy t w g block θ j)) =
    ∑ j ∈ blockFiber block i, drawMean t w (fun θ =>
      blockDiscrepancy t w g block θ i * blockDiscrepancy t w g block θ j) := by
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  apply drawMean_blockCross_of_ne hw
  intro hji
  apply hj
  exact mem_blockFiber.2 hji.symm

/-- A cross-moment row is bounded by its fibre size times `c²`. -/
theorem sum_blockCross_le (hw : w ∈ lawsOf t) {B : ℕ} {c : ℝ}
    (hbound : ∀ j b x, x ∈ t b →
      |g j x - blockCenter t w g j b| ≤ c)
    (hfiber : ∀ b, (Finset.univ.filter fun j => block j = b).card ≤ B) (i : J) :
    (∑ j, drawMean t w (fun θ => blockDiscrepancy t w g block θ i *
      blockDiscrepancy t w g block θ j)) ≤ (B : ℝ) * c ^ 2 := by
  classical
  calc
    _ = ∑ j ∈ blockFiber block i, drawMean t w (fun θ =>
        blockDiscrepancy t w g block θ i * blockDiscrepancy t w g block θ j) :=
      sum_blockCross_eq_fiber hw i
    _ ≤ ∑ _j ∈ blockFiber block i, c ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      exact drawMean_blockCross_le hw hbound i j
    _ = (blockFiber block i).card * c ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ (B : ℝ) * c ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg c)
      exact_mod_cast (hfiber (block i))

/-- **Mean-square bound for independent blocks of size at most `B`.** -/
theorem blockTotal_square_le (hw : w ∈ lawsOf t) {B : ℕ} {c : ℝ}
    (hbound : ∀ j b x, x ∈ t b →
      |g j x - blockCenter t w g j b| ≤ c)
    (hfiber : ∀ b, (Finset.univ.filter fun j => block j = b).card ≤ B) :
    drawMean t w (fun θ => (blockTotal t w g block θ) ^ 2) ≤
      (Fintype.card J : ℝ) * (B : ℝ) * c ^ 2 := by
  rw [drawMean_blockTotal_sq_eq hw]
  calc
    _ ≤ ∑ _i : J, (B : ℝ) * c ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact sum_blockCross_le hw hbound hfiber i
    _ = (Fintype.card J : ℝ) * (B : ℝ) * c ^ 2 := by
      simp [nsmul_eq_mul, mul_assoc]

/-- **Rare-event bound for independent blocks of size at most `B`.** -/
theorem blockTotal_rare_le (hw : w ∈ lawsOf t) {B : ℕ} {c : ℝ}
    (hbound : ∀ j b x, x ∈ t b →
      |g j x - blockCenter t w g j b| ≤ c)
    (hfiber : ∀ b, (Finset.univ.filter fun j => block j = b).card ≤ B)
    {a : ℝ} (ha : 0 < a) :
    drawMean t w (fun θ => if a ≤ blockTotal t w g block θ then 1 else 0) ≤
      (Fintype.card J : ℝ) * (B : ℝ) * c ^ 2 / a ^ 2 := by
  have hsquare := blockTotal_square_le hw hbound hfiber
  have hpoint : drawMean t w (fun θ =>
      if a ≤ blockTotal t w g block θ then 1 else 0) ≤
      drawMean t w fun θ => (a ^ 2)⁻¹ * (blockTotal t w g block θ) ^ 2 := by
    refine drawMean_mono hw fun θ _ => ?_
    split_ifs with hθ
    · rw [← div_eq_inv_mul, one_le_div (by positivity)]
      exact pow_le_pow_left₀ ha.le hθ 2
    · positivity
  rw [drawMean_mul] at hpoint
  refine hpoint.trans ?_
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hsquare (by positivity)

/-- Since the total is centred, its mean-square bound is also a variance bound. -/
theorem blockTotal_variance_le (hw : w ∈ lawsOf t) {B : ℕ} {c : ℝ}
    (hbound : ∀ j b x, x ∈ t b →
      |g j x - blockCenter t w g j b| ≤ c)
    (hfiber : ∀ b, (Finset.univ.filter fun j => block j = b).card ≤ B) :
    drawMean t w (fun θ => (blockTotal t w g block θ -
      drawMean t w (blockTotal t w g block)) ^ 2) ≤
        (Fintype.card J : ℝ) * (B : ℝ) * c ^ 2 := by
  rw [drawMean_blockTotal hw]
  simpa only [sub_zero] using blockTotal_square_le hw hbound hfiber

/-- **Singleton-block endpoint:** fibres of size at most one recover `n * c²`. -/
theorem blockTotal_square_le_singleton (hw : w ∈ lawsOf t) {c : ℝ}
    (hbound : ∀ j b x, x ∈ t b →
      |g j x - blockCenter t w g j b| ≤ c)
    (hfiber : ∀ b, (Finset.univ.filter fun j => block j = b).card ≤ 1) :
    drawMean t w (fun θ => (blockTotal t w g block θ) ^ 2) ≤
      (Fintype.card J : ℝ) * c ^ 2 := by
  simpa using blockTotal_square_le (B := 1) hw hbound hfiber

/-- Singleton-block endpoint for the rare-event bound. -/
theorem blockTotal_rare_le_singleton (hw : w ∈ lawsOf t) {c : ℝ}
    (hbound : ∀ j b x, x ∈ t b →
      |g j x - blockCenter t w g j b| ≤ c)
    (hfiber : ∀ b, (Finset.univ.filter fun j => block j = b).card ≤ 1)
    {a : ℝ} (ha : 0 < a) :
    drawMean t w (fun θ => if a ≤ blockTotal t w g block θ then 1 else 0) ≤
      (Fintype.card J : ℝ) * c ^ 2 / a ^ 2 := by
  simpa using blockTotal_rare_le (B := 1) hw hbound hfiber ha

/-- Every fibre has at most all `n` parts; this is the common-shock-order case. -/
theorem fiber_card_le_card (block : J → β) (b : β) :
    (Finset.univ.filter fun j => block j = b).card ≤ Fintype.card J := by
  classical
  simpa using (Finset.card_le_card (Finset.subset_univ
    (Finset.univ.filter fun j => block j = b)))

/-- **Common-shock-order endpoint:** taking `B = n` gives `n² * c²`. -/
theorem blockTotal_square_le_common_order (hw : w ∈ lawsOf t) {c : ℝ}
    (hbound : ∀ j b x, x ∈ t b →
      |g j x - blockCenter t w g j b| ≤ c) :
    drawMean t w (fun θ => (blockTotal t w g block θ) ^ 2) ≤
      (Fintype.card J : ℝ) ^ 2 * c ^ 2 := by
  have h := blockTotal_square_le (B := Fintype.card J) hw hbound
    (fiber_card_le_card block)
  simpa [pow_two, mul_assoc] using h

/-- Common-shock-order endpoint for the rare-event bound. -/
theorem blockTotal_rare_le_common_order (hw : w ∈ lawsOf t) {c : ℝ}
    (hbound : ∀ j b x, x ∈ t b →
      |g j x - blockCenter t w g j b| ≤ c) {a : ℝ} (ha : 0 < a) :
    drawMean t w (fun θ => if a ≤ blockTotal t w g block θ then 1 else 0) ≤
      (Fintype.card J : ℝ) ^ 2 * c ^ 2 / a ^ 2 := by
  have h := blockTotal_rare_le (B := Fintype.card J) hw hbound
    (fiber_card_le_card block) ha
  simpa [pow_two, mul_assoc] using h

end SafeAgents.Events.AdditiveBlocks

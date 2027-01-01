import Trial.Rules.RoughDependency
import Trial.Rules.RoughRangeVariance
import Mathlib.Algebra.Order.Chebyshev

/-!
# Finite block partitions: cardinalities, influences, and dependency rows

This file isolates the combinatorial content of a block-correlated error model.
A map `block : J → β` partitions the parts `J` into its fibres.  The main
estimates are `sum_card_blockParts_sq_le`, whose constant `B * n` is sharp, and
`sum_blockInfluenceSum_sq_le`, the Cauchy--Schwarz estimate
`∑ b, (∑ j ∈ b, c j)^2 ≤ B * ∑ j, c j^2`.  We also package the same-block
relation as a `Dependency` of degree `B - 1` and telescope one-coordinate
influences over a whole block.
-/

namespace SafeAgents.Events.BlockCombinatorics

open Finset
open SafeAgents.Events.RangeBounds

variable {J β Ξ : Type} [Fintype J] [DecidableEq J]
  [Fintype β] [DecidableEq β]

/-- The parts belonging to block `b`. -/
def blockParts (block : J → β) (b : β) : Finset J :=
  Finset.univ.filter fun j => block j = b

omit [DecidableEq J] [Fintype β] in
@[simp] theorem mem_blockParts {block : J → β} {j : J} {b : β} :
    j ∈ blockParts block b ↔ block j = b := by
  simp [blockParts]

omit [DecidableEq J] [Fintype β] in
theorem mem_blockParts_self (block : J → β) (j : J) :
    j ∈ blockParts block (block j) := by
  simp

/-- The part errors induced by one error per block. -/
def inducedDraw (block : J → β) (θ : β → Ξ) : J → Ξ :=
  fun j => θ (block j)

/-- The total one-part influence in a block. -/
def blockInfluenceSum (block : J → β) (c : J → ℝ) (b : β) : ℝ :=
  ∑ j ∈ blockParts block b, c j

/-- A bound on the change in `f` when exactly one block is changed. -/
def BlockInfluence (f : (J → Ξ) → ℝ) (block : J → β) (C : β → ℝ) : Prop :=
  ∀ b θ θ', (∀ j, block j ≠ b → θ j = θ' j) → |f θ - f θ'| ≤ C b

omit [DecidableEq J] in
/-- The fibres partition `J`, including any empty fibres. -/
theorem sum_card_blockParts (block : J → β) :
    ∑ b, (blockParts block b).card = Fintype.card J := by
  symm
  simpa only [blockParts, Finset.card_univ] using
    (Finset.card_eq_sum_card_fiberwise (f := block) (s := Finset.univ)
      (t := Finset.univ) (by intro j _; exact Finset.mem_univ _))

omit [DecidableEq J] in
/-- Adding a finite quantity over all blocks is the same as adding it over all parts. -/
theorem sum_blockInfluenceSum (block : J → β) (c : J → ℝ) :
    ∑ b, blockInfluenceSum block c b = ∑ j, c j := by
  simpa only [blockInfluenceSum, blockParts] using
    (Finset.sum_fiberwise (Finset.univ : Finset J) block c)

omit [DecidableEq J] [DecidableEq β] in
/-- A surjective block map has no more blocks than parts. -/
theorem card_blocks_le_card_parts {block : J → β} (hsurj : Function.Surjective block) :
    Fintype.card β ≤ Fintype.card J :=
  Fintype.card_le_of_surjective block hsurj

omit [DecidableEq J] in
/-- If every fibre is a singleton, the sum of squared fibre sizes is `n`. -/
theorem sum_card_blockParts_sq_of_singleton (block : J → β)
    (h : ∀ b, (blockParts block b).card = 1) :
    ∑ b, (blockParts block b).card ^ 2 = Fintype.card J := by
  calc
    _ = ∑ b, (blockParts block b).card := by
      apply Finset.sum_congr rfl
      intro b _
      rw [h b]
      norm_num
    _ = Fintype.card J := sum_card_blockParts block

omit [DecidableEq J] in
/-- If every fibre is a singleton, the numbers of blocks and parts agree. -/
theorem card_blocks_eq_card_parts_of_singleton (block : J → β)
    (h : ∀ b, (blockParts block b).card = 1) :
    Fintype.card β = Fintype.card J := by
  calc
    Fintype.card β = ∑ _b : β, 1 := by simp
    _ = ∑ b, (blockParts block b).card := by
      apply Finset.sum_congr rfl
      intro b _
      rw [h b]
    _ = Fintype.card J := sum_card_blockParts block

omit [DecidableEq J] [Fintype β] in
/-- With one block, its fibre is all of `J`. -/
theorem blockParts_eq_univ [Unique β] (block : J → β) (b : β) :
    blockParts block b = Finset.univ := by
  ext j
  simp [Subsingleton.elim (block j) b]

omit [DecidableEq J] in
/-- The one-block endpoint of the sum of squared fibre sizes is `n²`. -/
theorem sum_card_blockParts_sq_of_unique [Unique β] (block : J → β) :
    ∑ b, (blockParts block b).card ^ 2 = (Fintype.card J) ^ 2 := by
  rw [Fintype.sum_unique, blockParts_eq_univ]
  simp only [Finset.card_univ]

omit [DecidableEq J] [Fintype β] in
/-- For one block, a two-sided size bound forces `B = n`. -/
theorem eq_card_parts_of_unique [Unique β] (block : J → β) {B : ℕ}
    (hB : ∀ b, (blockParts block b).card ≤ B) (hBn : B ≤ Fintype.card J) :
    B = Fintype.card J := by
  apply le_antisymm hBn
  simpa only [blockParts_eq_univ, Finset.card_univ] using hB (default : β)

omit [DecidableEq J] in
/-- **The sharp block-size inequality.**  If every block has at most `B` parts,
then the sum of their squared sizes is at most `B * n`. -/
theorem sum_card_blockParts_sq_le (block : J → β) {B : ℕ}
    (hB : ∀ b, (blockParts block b).card ≤ B) :
    ∑ b, (blockParts block b).card ^ 2 ≤ B * Fintype.card J := by
  calc
    _ = ∑ b, (blockParts block b).card * (blockParts block b).card := by
      apply Finset.sum_congr rfl
      intro b _
      rw [pow_two]
    _ ≤ ∑ b, (blockParts block b).card * B := by
      apply Finset.sum_le_sum
      intro b _
      exact Nat.mul_le_mul_left _ (hB b)
    _ = (∑ b, (blockParts block b).card) * B := by rw [Finset.sum_mul]
    _ = (Fintype.card J) * B := by rw [sum_card_blockParts]
    _ = B * Fintype.card J := Nat.mul_comm _ _

omit [DecidableEq J] in
/-- If every fibre has exactly `B` parts, then `n` is the number of blocks times `B`. -/
theorem card_parts_eq_card_blocks_mul_of_eq (block : J → β) {B : ℕ}
    (h : ∀ b, (blockParts block b).card = B) :
    Fintype.card J = Fintype.card β * B := by
  rw [← sum_card_blockParts block]
  simp [h, nsmul_eq_mul]

omit [DecidableEq J] in
/-- **Sharpness of the block-size constant:** equal fibres of size `B` attain `B * n`. -/
theorem sum_card_blockParts_sq_eq_of_eq (block : J → β) {B : ℕ}
    (h : ∀ b, (blockParts block b).card = B) :
    ∑ b, (blockParts block b).card ^ 2 = B * Fintype.card J := by
  calc
    _ = ∑ _b : β, B * B := by
      apply Finset.sum_congr rfl
      intro b _
      rw [h b, pow_two]
    _ = (∑ _b : β, B) * B := by rw [Finset.sum_mul]
    _ = (∑ b, (blockParts block b).card) * B := by
      congr 1
      apply Finset.sum_congr rfl
      intro b _
      rw [h b]
    _ = (Fintype.card J) * B := by rw [sum_card_blockParts]
    _ = B * Fintype.card J := Nat.mul_comm _ _

omit [DecidableEq J] in
/-- Real-cast form of `sum_card_blockParts_sq_le`. -/
theorem sum_card_blockParts_sq_le_real (block : J → β) {B : ℕ}
    (hB : ∀ b, (blockParts block b).card ≤ B) :
    ∑ b, ((blockParts block b).card : ℝ) ^ 2 ≤
      (B : ℝ) * (Fintype.card J : ℝ) := by
  exact_mod_cast sum_card_blockParts_sq_le block hB

omit [DecidableEq J] [Fintype β] in
/-- Cauchy--Schwarz within one block. -/
theorem blockInfluenceSum_sq_le_card_mul_sum_sq (block : J → β) (c : J → ℝ) (b : β) :
    (blockInfluenceSum block c b) ^ 2 ≤
      ((blockParts block b).card : ℝ) * ∑ j ∈ blockParts block b, c j ^ 2 := by
  simpa only [blockInfluenceSum] using
    (sq_sum_le_card_mul_sum_sq (s := blockParts block b) (f := c))

omit [DecidableEq J] in
/-- **Aggregation of influences costs at most the block-size factor `B`.** -/
theorem sum_blockInfluenceSum_sq_le (block : J → β) (c : J → ℝ) {B : ℕ}
    (hB : ∀ b, (blockParts block b).card ≤ B) :
    ∑ b, (blockInfluenceSum block c b) ^ 2 ≤ (B : ℝ) * ∑ j, c j ^ 2 := by
  calc
    _ ≤ ∑ b, ((blockParts block b).card : ℝ) *
        ∑ j ∈ blockParts block b, c j ^ 2 := by
      apply Finset.sum_le_sum
      intro b _
      exact blockInfluenceSum_sq_le_card_mul_sum_sq block c b
    _ ≤ ∑ _b : β, (B : ℝ) * ∑ j ∈ blockParts block _b, c j ^ 2 := by
      apply Finset.sum_le_sum
      intro b _
      apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun j _ => sq_nonneg (c j))
      exact_mod_cast hB b
    _ = (B : ℝ) * ∑ b, ∑ j ∈ blockParts block b, c j ^ 2 := by
      rw [Finset.mul_sum]
    _ = (B : ℝ) * ∑ j, c j ^ 2 := by
      congr 1
      simpa only [blockInfluenceSum] using sum_blockInfluenceSum block (fun j => c j ^ 2)

omit [DecidableEq J] in
/-- With `c j² ≤ C²`, aggregated squared influences are at most `n * B * C²`. -/
theorem sum_blockInfluenceSum_sq_le_card_mul (block : J → β) (c : J → ℝ)
    {B : ℕ} {C : ℝ} (hB : ∀ b, (blockParts block b).card ≤ B)
    (hc : ∀ j, c j ^ 2 ≤ C ^ 2) :
    ∑ b, (blockInfluenceSum block c b) ^ 2 ≤
      (Fintype.card J : ℝ) * (B : ℝ) * C ^ 2 := by
  calc
    _ ≤ (B : ℝ) * ∑ j, c j ^ 2 := sum_blockInfluenceSum_sq_le block c hB
    _ ≤ (B : ℝ) * ∑ _j : J, C ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg B)
      exact Finset.sum_le_sum fun j _ => hc j
    _ = (Fintype.card J : ℝ) * (B : ℝ) * C ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

omit [DecidableEq J] [Fintype β] in
/-- The influence sum for a constant per-part influence is `card b * c`. -/
theorem blockInfluenceSum_const (block : J → β) (c : ℝ) (b : β) :
    blockInfluenceSum block (fun _ => c) b = ((blockParts block b).card : ℝ) * c := by
  simp [blockInfluenceSum, nsmul_eq_mul]

omit [Fintype β] in
/-- One-coordinate influences telescope over all coordinates in one block. -/
theorem blockInfluence_of_coordinateInfluence (block : J → β)
    {f : (J → Ξ) → ℝ} {c : J → ℝ}
    (hInf : CoordinateInfluence f c) :
    BlockInfluence f block (blockInfluenceSum block c) := by
  intro b θ θ' hout
  have hchange : changeCoords (blockParts block b) θ θ' = θ' := by
    funext j
    by_cases hj : j ∈ blockParts block b
    · simp [changeCoords, hj]
    · have hne : block j ≠ b := by
        intro heq
        apply hj
        simp [heq]
      simp [changeCoords, hj, hout j hne]
  have h := abs_changeCoords_sub_le hInf θ θ' (blockParts block b)
  rw [hchange, abs_sub_comm] at h
  simpa only [blockInfluenceSum] using h

omit [Fintype β] in
/-- A uniform part influence `c` gives the whole-block influence `B * c`. -/
theorem blockInfluence_const_of_coordinateInfluence (block : J → β)
    {f : (J → Ξ) → ℝ} {c : ℝ}
    (hInf : CoordinateInfluence f (fun _ => c)) {B : ℕ}
    (hB : ∀ b, (blockParts block b).card ≤ B) (hc : 0 ≤ c) :
    BlockInfluence f block (fun _ => (B : ℝ) * c) := by
  intro b θ θ' hout
  refine (blockInfluence_of_coordinateInfluence block hInf b θ θ' hout).trans ?_
  rw [blockInfluenceSum_const]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hB b) hc

omit [Fintype β] in
/-- Pull part influences back to influences of the induced block draws. -/
theorem coordinateInfluence_inducedDraw {f : (J → Ξ) → ℝ} {c : J → ℝ}
    (block : J → β) (hInf : CoordinateInfluence f c) :
    CoordinateInfluence (fun θ : β → Ξ => f (inducedDraw block θ))
      (blockInfluenceSum block c) := by
  intro b θ θ' hout
  exact blockInfluence_of_coordinateInfluence block hInf b (inducedDraw block θ)
    (inducedDraw block θ') (fun j hj => hout (block j) hj)

/-! ### The same-block dependency graph -/

variable {Ω : Type} {μ : Meas ℝ Ω} {X : Ω → J → ℝ} {c : ℝ}

/-- Other parts in the same block as `j`; the diagonal is removed because
`Dependency` adds it separately. -/
def sameBlockRelated (block : J → β) (j : J) : Finset J :=
  (blockParts block (block j)).erase j

omit [Fintype β] in
@[simp] theorem mem_sameBlockRelated {block : J → β} {i j : J} :
    j ∈ sameBlockRelated block i ↔ j ≠ i ∧ block j = block i := by
  simp [sameBlockRelated, and_comm]

omit [Fintype β] in
/-- A same-block row has at most `B - 1` off-diagonal entries. -/
theorem card_sameBlockRelated_le (block : J → β) {B : ℕ}
    (hB : ∀ b, (blockParts block b).card ≤ B) (j : J) :
    (sameBlockRelated block j).card ≤ B - 1 := by
  rw [sameBlockRelated, Finset.card_erase_of_mem (mem_blockParts_self block j)]
  exact Nat.sub_le_sub_right (hB (block j)) 1

omit [Fintype β] in
/-- Package centred errors with vanishing cross-block moments as a bounded-degree
`Dependency`.  No independence within a block is needed. -/
theorem dependency_sameBlock (block : J → β) {B : ℕ}
    (hμ : Meas.IsProb μ) (hmean : ∀ i, Meas.expect μ (fun ω => X ω i) = 0)
    (hbound : ∀ ω i, |X ω i| ≤ c)
    (hzero : ∀ i j, block i ≠ block j →
      Meas.expect μ (fun ω => X ω i * X ω j) = 0)
    (hB : ∀ b, (blockParts block b).card ≤ B) :
    Dependency μ X (sameBlockRelated block) (B - 1) c where
  prob := hμ
  mean := hmean
  bounded := hbound
  uncorrelated := by
    intro i j hij hj
    apply hzero i j
    intro hblock
    apply hj
    exact Finset.mem_erase.mpr ⟨Ne.symm hij, by simp [hblock]⟩
  degree := card_sameBlockRelated_le block hB

omit [Fintype β] in
/-- **Block-correlated mean-square bound.**  Cross-block moments vanish, while
errors within each of the blocks of size at most `B` may be arbitrary. -/
theorem square_sum_sameBlock (block : J → β) {B : ℕ} (hBpos : 0 < B)
    (hμ : Meas.IsProb μ) (hmean : ∀ i, Meas.expect μ (fun ω => X ω i) = 0)
    (hbound : ∀ ω i, |X ω i| ≤ c)
    (hzero : ∀ i j, block i ≠ block j →
      Meas.expect μ (fun ω => X ω i * X ω j) = 0)
    (hB : ∀ b, (blockParts block b).card ≤ B) :
    Meas.expect μ (fun ω => (∑ i, X ω i) ^ 2) ≤
      (Fintype.card J : ℝ) * (B : ℝ) * c ^ 2 := by
  have h := (dependency_sameBlock block hμ hmean hbound hzero hB).square_sum
  have hB1 : 1 ≤ B := hBpos
  have hcast : (((B - 1 : ℕ) : ℝ) + 1) = (B : ℝ) := by
    rw [Nat.cast_sub hB1, Nat.cast_one]
    ring
  rwa [hcast] at h

omit [Fintype β] in
/-- **Block-correlated rare-event bound**, obtained from the same dependency row
bound and Chebyshev's inequality. -/
theorem rare_sum_sameBlock (block : J → β) {B : ℕ} (hBpos : 0 < B)
    (hμ : Meas.IsProb μ) (hmean : ∀ i, Meas.expect μ (fun ω => X ω i) = 0)
    (hbound : ∀ ω i, |X ω i| ≤ c)
    (hzero : ∀ i j, block i ≠ block j →
      Meas.expect μ (fun ω => X ω i * X ω j) = 0)
    (hB : ∀ b, (blockParts block b).card ≤ B) {a : ℝ} (ha : 0 < a) :
    Meas.expect μ (fun ω => if a ≤ ∑ i, X ω i then 1 else 0) ≤
      (Fintype.card J : ℝ) * (B : ℝ) * c ^ 2 / a ^ 2 := by
  have h := (dependency_sameBlock block hμ hmean hbound hzero hB).rare_sum ha
  have hB1 : 1 ≤ B := hBpos
  have hcast : (((B - 1 : ℕ) : ℝ) + 1) = (B : ℝ) := by
    rw [Nat.cast_sub hB1, Nat.cast_one]
    ring
  rwa [hcast] at h

end SafeAgents.Events.BlockCombinatorics

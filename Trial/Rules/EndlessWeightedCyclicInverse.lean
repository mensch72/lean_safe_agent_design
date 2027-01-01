import Trial.Rules.EndlessWeightedCyclicTheory
import Trial.Rules.EndlessWeightedCyclicOrder

/-!
# Inverse realizability for weighted cyclic rooms

For a prescribed vector of room values, the scalar room equations determine the
outside value required in each room.  This file proves that inversion and then
characterizes when row-stochastic successor weights can realize those outside
values.
-/

namespace SafeAgents.OpenHier.WeightedCyclicInverse

open Set Function
open SafeAgents
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel
open SafeAgents.OpenHier.WeightedCyclicCoupling
open SafeAgents.OpenHier.WeightedCyclicTheory
open SafeAgents.OpenHier.WeightedCyclicOrder
open SafeAgents.OpenHier.FixedPointInversion

/-- The outside value forced by one scalar room equation. -/
noncomputable def requiredOutsideValue (φ : ℝ → ℝ) (e₀ e₁ e₂ w : ℝ) : ℝ :=
  1 + (w - 1) * (2 - levelDiscount φ e₁ e₂ w) / e₀

/-- The outside values forced by a prescribed vector of cyclic room values. -/
noncomputable def requiredCyclicOutside {n : ℕ} (φ : ℝ → ℝ)
    (d₁ d₂ d₀ : Fin n → ℝ) (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  requiredOutsideValue φ (expFactor 1 (d₀ i)) (expFactor 1 (d₁ i))
    (expFactor 1 (d₂ i)) (w i)

/-- Inversion of the one-room equation when its two denominators are nonzero. -/
theorem selfRoomMap_eq_iff_requiredOutsideValue {φ : ℝ → ℝ} {e₀ e₁ e₂ v w : ℝ}
    (he₀ : e₀ ≠ 0) (hden : 2 - levelDiscount φ e₁ e₂ w ≠ 0) :
    selfRoomMap φ e₀ e₁ e₂ v w = w ↔ v = requiredOutsideValue φ e₀ e₁ e₂ w := by
  unfold selfRoomMap roomValueMap requiredOutsideValue
  constructor <;> intro h <;> field_simp [he₀, hden] at h ⊢ <;> linarith

/-- A weighted cyclic vector is fixed exactly when every row realizes the
outside value forced by the corresponding scalar room equation. -/
theorem weightedCyclicFixedPoints_iff_requiredCyclicOutside {n : ℕ}
    {φ : ℝ → ℝ} {d₁ d₂ d₀ : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {w : Fin n → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i) :
    WeightedCyclicFixedPoints φ d₁ d₂ d₀ P w ↔
      ∀ i, weightedOutside P w i = requiredCyclicOutside φ d₁ d₂ d₀ w i := by
  constructor
  · intro h i
    apply (selfRoomMap_eq_iff_requiredOutsideValue
      (expFactor_pos 1 (d₀ i)).ne'
      (two_sub_levelDiscount_ne_zero hφ (expFactor_one_le_one (hd₁ i))
        (expFactor_one_le_one (hd₂ i)))).1
    exact h i
  · intro h i
    apply (selfRoomMap_eq_iff_requiredOutsideValue
      (expFactor_pos 1 (d₀ i)).ne'
      (two_sub_levelDiscount_ne_zero hφ (expFactor_one_le_one (hd₁ i))
        (expFactor_one_le_one (hd₂ i)))).2
    exact h i

/-- A stochastic row realizing `b` exists whenever `b` lies between two values
of `w`.  The construction has support in at most those two coordinates. -/
lemma exists_stochastic_row_of_between {n : ℕ} (w : Fin n → ℝ) {b : ℝ}
    {lo hi : Fin n} (hlo : w lo ≤ b) (hhi : b ≤ w hi) :
    ∃ p : Fin n → ℝ, (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧
      (∑ j, p j * w j = b) := by
  classical
  rcases (hlo.trans hhi).eq_or_lt with heq | hlt
  · have hb : b = w lo := by linarith
    refine ⟨fun j => if j = lo then 1 else 0, ?_, ?_, ?_⟩
    · intro j
      change 0 ≤ if j = lo then (1 : ℝ) else 0
      split_ifs <;> norm_num
    · simp
    · simp [hb]
  · let t : ℝ := (b - w lo) / (w hi - w lo)
    have hden : 0 < w hi - w lo := sub_pos.mpr hlt
    have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) hden.le
    have ht₁ : t ≤ 1 := (div_le_one hden).2 (by linarith)
    refine ⟨fun j => (if j = lo then 1 - t else 0) +
      (if j = hi then t else 0), ?_, ?_, ?_⟩
    · intro j
      exact add_nonneg (by split_ifs; exact sub_nonneg.mpr ht₁; exact le_rfl)
        (by split_ifs; exact ht₀; exact le_rfl)
    · simp [Finset.sum_add_distrib]
    · simp [Finset.sum_add_distrib, add_mul]
      dsimp [t]
      field_simp [hden.ne']
      ring

/-- A successor matrix realizes the prescribed outside vector `b` at the
target values `w`. -/
def WeightedCyclicRealization {n : ℕ} (P : Fin n → Fin n → ℝ)
    (w b : Fin n → ℝ) : Prop :=
  WeightedStochastic P ∧ ∀ i, weightedOutside P w i = b i

/-- Exact finite convex-hull criterion for realization by stochastic rows. -/
theorem weightedCyclicRealization_iff {n : ℕ} {w b : Fin n → ℝ} :
    (∃ P : Fin n → Fin n → ℝ, WeightedCyclicRealization P w b) ↔
      ∀ i, (∃ lo, w lo ≤ b i) ∧ (∃ hi, b i ≤ w hi) := by
  constructor
  · rintro ⟨P, hP, hval⟩ i
    obtain ⟨lo, _, hlo⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n)) w
      ⟨i, Finset.mem_univ i⟩
    obtain ⟨hi, _, hhi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n)) w
      ⟨i, Finset.mem_univ i⟩
    have hb := weightedOutside_mem_Icc_of_weightedStochastic hP
      (fun j => ⟨hlo j (Finset.mem_univ j), hhi j (Finset.mem_univ j)⟩) i
    rw [hval i] at hb
    exact ⟨⟨lo, hb.1⟩, ⟨hi, hb.2⟩⟩
  · intro h
    classical
    have hrow (i : Fin n) : ∃ p : Fin n → ℝ, (∀ j, 0 ≤ p j) ∧
        (∑ j, p j = 1) ∧ (∑ j, p j * w j = b i) := by
      obtain ⟨⟨lo, hlo⟩, ⟨hi, hhi⟩⟩ := h i
      exact exists_stochastic_row_of_between w hlo hhi
    choose p hp₀ hpsum hpval using hrow
    refine ⟨fun i => p i, ?_⟩
    constructor
    · exact ⟨fun i j => hp₀ i j, fun i => hpsum i⟩
    · intro i
      exact hpval i

/-- A positive target vector is realizable as a weighted cyclic fixed point
exactly when every forced outside value lies in the finite convex hull of the
target coordinates.  Positivity is not needed for the algebraic criterion. -/
theorem exists_weightedCyclicFixedPoints_realization_iff {n : ℕ}
    {φ : ℝ → ℝ} {d₁ d₂ d₀ w : Fin n → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i) :
    (∃ P : Fin n → Fin n → ℝ, WeightedStochastic P ∧
      WeightedCyclicFixedPoints φ d₁ d₂ d₀ P w) ↔
      ∀ i, (∃ lo, w lo ≤ requiredCyclicOutside φ d₁ d₂ d₀ w i) ∧
        (∃ hi, requiredCyclicOutside φ d₁ d₂ d₀ w i ≤ w hi) := by
  constructor
  · rintro ⟨P, hP, hfix⟩
    apply weightedCyclicRealization_iff.1
    exact ⟨P, hP, (weightedCyclicFixedPoints_iff_requiredCyclicOutside
      hφ hd₁ hd₂).1 hfix⟩
  · intro h
    obtain ⟨P, hP, hval⟩ := weightedCyclicRealization_iff.2 h
    exact ⟨P, hP, (weightedCyclicFixedPoints_iff_requiredCyclicOutside
      hφ hd₁ hd₂).2 hval⟩

/-- The row-stochastic matrix of a deterministic successor function. -/
def deterministicCyclicWeights {n : ℕ} (next : Fin n → Fin n) :
    Fin n → Fin n → ℝ :=
  fun i j => if j = next i then 1 else 0

theorem weightedStochastic_deterministicCyclicWeights {n : ℕ}
    (next : Fin n → Fin n) : WeightedStochastic (deterministicCyclicWeights next) := by
  classical
  constructor
  · intro i j
    simp only [deterministicCyclicWeights]
    split_ifs <;> norm_num
  · intro i
    simp [deterministicCyclicWeights]

theorem weightedOutside_deterministicCyclicWeights {n : ℕ}
    (next : Fin n → Fin n) (w : Fin n → ℝ) (i : Fin n) :
    weightedOutside (deterministicCyclicWeights next) w i = w (next i) := by
  classical
  simp [weightedOutside, deterministicCyclicWeights]

/-- For a single successor per room, realizability collapses to the exact
requirement that each forced outside value be the value at that successor. -/
theorem weightedCyclicFixedPoints_deterministic_iff {n : ℕ}
    {φ : ℝ → ℝ} {d₁ d₂ d₀ w : Fin n → ℝ} (next : Fin n → Fin n)
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i) :
    WeightedCyclicFixedPoints φ d₁ d₂ d₀ (deterministicCyclicWeights next) w ↔
      ∀ i, requiredCyclicOutside φ d₁ d₂ d₀ w i = w (next i) := by
  constructor
  · intro h i
    have hi := (weightedCyclicFixedPoints_iff_requiredCyclicOutside
      hφ hd₁ hd₂).1 h i
    rw [weightedOutside_deterministicCyclicWeights] at hi
    exact hi.symm
  · intro h
    apply (weightedCyclicFixedPoints_iff_requiredCyclicOutside hφ hd₁ hd₂).2
    intro i
    rw [weightedOutside_deterministicCyclicWeights]
    exact (h i).symm

/-- No stochastic realization exists when an outside value is strictly below
every target coordinate. -/
theorem not_weightedCyclicRealization_of_lt_all {n : ℕ} {w b : Fin n → ℝ}
    (i : Fin n) (h : ∀ j, b i < w j) :
    ¬ ∃ P : Fin n → Fin n → ℝ, WeightedCyclicRealization P w b := by
  intro hreal
  obtain ⟨⟨lo, hlo⟩, _⟩ := weightedCyclicRealization_iff.1 hreal i
  exact (not_le_of_gt (h lo)) hlo

/-- No stochastic realization exists when an outside value is strictly above
every target coordinate. -/
theorem not_weightedCyclicRealization_of_all_lt {n : ℕ} {w b : Fin n → ℝ}
    (i : Fin n) (h : ∀ j, w j < b i) :
    ¬ ∃ P : Fin n → Fin n → ℝ, WeightedCyclicRealization P w b := by
  intro hreal
  obtain ⟨_, ⟨hi, hhi⟩⟩ := weightedCyclicRealization_iff.1 hreal i
  exact (not_le_of_gt (h hi)) hhi

end SafeAgents.OpenHier.WeightedCyclicInverse

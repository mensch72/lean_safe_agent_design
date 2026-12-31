import Trial.Rules.RoughApart

/-!
# Errors with a bounded dependency graph

This file gives a finite-probability second-moment bound for errors that may be
correlated, but only along a graph of bounded degree.  The random variables are
centred step discrepancies.  Off the dependency graph their cross-moments (and
hence their covariances, by centring) vanish.  No independence of the whole
collection is assumed.
-/

namespace SafeAgents.Events

open Finset

variable {Ω ι : Type} [Fintype ι] [DecidableEq ι]

/-- A finite collection of centred step discrepancies whose dependencies have
bounded degree.  `related i` lists the other indices on which row `i` may
depend; the diagonal is added separately in the proof. -/
structure Dependency (μ : Meas ℝ Ω) (X : Ω → ι → ℝ) (related : ι → Finset ι)
    (D : ℕ) (c : ℝ) : Prop where
  /-- The joint law of all the errors is a probability law. -/
  prob : Meas.IsProb μ
  /-- Every step discrepancy has mean zero. -/
  mean : ∀ i, Meas.expect μ (fun ω => X ω i) = 0
  /-- Every step discrepancy is bounded by `c` in absolute value. -/
  bounded : ∀ ω i, |X ω i| ≤ c
  /-- Distinct steps outside the dependency graph have zero cross-moment. -/
  uncorrelated : ∀ i j, i ≠ j → j ∉ related i →
    Meas.expect μ (fun ω => X ω i * X ω j) = 0
  /-- Every vertex has at most `D` other possible dependencies. -/
  degree : ∀ i, (related i).card ≤ D

namespace Dependency

variable {μ : Meas ℝ Ω} {X : Ω → ι → ℝ} {related : ι → Finset ι} {D : ℕ} {c : ℝ}

omit [Fintype ι] in
/-- Expectation commutes with a finite sum of real-valued integrands. -/
theorem expect_sum (μ : Meas ℝ Ω) (s : Finset ι) (f : ι → Ω → ℝ) :
    Meas.expect μ (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, Meas.expect μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      rw [compound_expect_const, zero_mul]
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      rw [Meas.expect_add_fun, ih]

omit [Fintype ι] [DecidableEq ι] in
/-- A product of two discrepancies bounded by `c` has expectation at most `c²`. -/
theorem expect_mul_le_sq (hμ : Meas.IsProb μ) (hbound : ∀ ω i, |X ω i| ≤ c) (i j : ι) :
    Meas.expect μ (fun ω => X ω i * X ω j) ≤ c ^ 2 := by
  calc
    Meas.expect μ (fun ω => X ω i * X ω j) ≤ Meas.expect μ (fun _ => c ^ 2) := by
      apply Meas.expect_mono hμ.1
      intro ω _
      have hc : 0 ≤ c := (abs_nonneg (X ω i)).trans (hbound ω i)
      calc
        X ω i * X ω j ≤ |X ω i * X ω j| := le_abs_self _
        _ = |X ω i| * |X ω j| := abs_mul _ _
        _ ≤ c * c := mul_le_mul (hbound ω i) (hbound ω j) (abs_nonneg _) hc
        _ = c ^ 2 := by ring
    _ = c ^ 2 := by rw [compound_expect_const, hμ.2, mul_one]

/-- Expand the expected square of a sum into its cross-moments. -/
theorem expect_sq_sum_eq (μ : Meas ℝ Ω) (X : Ω → ι → ℝ) :
    Meas.expect μ (fun ω => (∑ i, X ω i) ^ 2) =
      ∑ i, ∑ j, Meas.expect μ (fun ω => X ω i * X ω j) := by
  calc
    Meas.expect μ (fun ω => (∑ i, X ω i) ^ 2) =
        Meas.expect μ (fun ω => ∑ i, ∑ j, X ω i * X ω j) := by
      apply Meas.expect_congr
      intro ω _
      rw [pow_two, Fintype.sum_mul_sum]
    _ = ∑ i, Meas.expect μ (fun ω => ∑ j, X ω i * X ω j) := by
      simpa using expect_sum μ Finset.univ (fun i ω => ∑ j, X ω i * X ω j)
    _ = ∑ i, ∑ j, Meas.expect μ (fun ω => X ω i * X ω j) := by
      apply Finset.sum_congr rfl
      intro i _
      simpa using expect_sum μ Finset.univ (fun j ω => X ω i * X ω j)

/-- The total discrepancy is centred as well. -/
theorem mean_sum (h : Dependency μ X related D c) :
    Meas.expect μ (fun ω => ∑ i, X ω i) = 0 := by
  rw [expect_sum]
  simp only [h.mean, Finset.sum_const_zero]

/-- One row of the cross-moment matrix has at most `D + 1` possibly nonzero
entries, each at most `c²`. -/
theorem sum_cross_le (h : Dependency μ X related D c) (i : ι) :
    (∑ j, Meas.expect μ (fun ω => X ω i * X ω j)) ≤ ((D : ℝ) + 1) * c ^ 2 := by
  let C : ι → ℝ := fun j => Meas.expect μ (fun ω => X ω i * X ω j)
  have hsplit : (∑ j, C j) = ∑ j ∈ insert i (related i), C j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    apply h.uncorrelated i j
    · intro hij
      subst j
      exact hj (Finset.mem_insert_self i (related i))
    · intro hjr
      exact hj (Finset.mem_insert_of_mem hjr)
  calc
    (∑ j, Meas.expect μ (fun ω => X ω i * X ω j)) = ∑ j ∈ insert i (related i), C j := hsplit
    _ ≤ ∑ _j ∈ insert i (related i), c ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      exact expect_mul_le_sq h.prob h.bounded i j
    _ = ((insert i (related i)).card : ℝ) * c ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ ((D : ℝ) + 1) * c ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg c)
      exact_mod_cast (Finset.card_insert_le i (related i)).trans
        (Nat.add_le_add_right (h.degree i) 1)

/-- **Bounded-degree correlation costs only a factor `D + 1`.**  The expected
square of the total discrepancy is at most `n * (D + 1) * c²`, where `n` is the
number of steps.  For `D = 0` this is the independent-error bound `n * c²`. -/
theorem square_sum (h : Dependency μ X related D c) :
    Meas.expect μ (fun ω => (∑ i, X ω i) ^ 2) ≤
      (Fintype.card ι : ℝ) * ((D : ℝ) + 1) * c ^ 2 := by
  rw [expect_sq_sum_eq]
  calc
    (∑ i, ∑ j, Meas.expect μ (fun ω => X ω i * X ω j)) ≤
        ∑ _i : ι, ((D : ℝ) + 1) * c ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact h.sum_cross_le i
    _ = (Fintype.card ι : ℝ) * ((D : ℝ) + 1) * c ^ 2 := by
      simp [nsmul_eq_mul, mul_assoc]

/-- **A large total discrepancy is rare.**  For positive `a`, the probability
that the centred total is at least `a` is at most `n * (D + 1) * c² / a²`. -/
theorem rare_sum (h : Dependency μ X related D c) {a : ℝ} (ha : 0 < a) :
    Meas.expect μ (fun ω => if a ≤ ∑ i, X ω i then 1 else 0) ≤
      (Fintype.card ι : ℝ) * ((D : ℝ) + 1) * c ^ 2 / a ^ 2 := by
  have hsquare := h.square_sum
  have hpoint : Meas.expect μ (fun ω => if a ≤ ∑ i, X ω i then 1 else 0) ≤
      Meas.expect μ (fun ω => (a ^ 2)⁻¹ * (∑ i, X ω i) ^ 2) := by
    apply Meas.expect_mono h.prob.1
    intro ω _
    split_ifs with hω
    · rw [← div_eq_inv_mul, one_le_div (by positivity)]
      exact pow_le_pow_left₀ ha.le hω 2
    · positivity
  have hlinear : Meas.expect μ (fun ω => (a ^ 2)⁻¹ * (∑ i, X ω i) ^ 2) =
      (a ^ 2)⁻¹ * Meas.expect μ (fun ω => (∑ i, X ω i) ^ 2) := by
    simpa only [smul_eq_mul] using
      (Meas.expect_smul_fun μ (a ^ 2)⁻¹ (fun ω => (∑ i, X ω i) ^ 2))
  rw [hlinear] at hpoint
  refine hpoint.trans ?_
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hsquare (by positivity)

omit [Fintype ι] [DecidableEq ι] in
/-- Package a pairwise-uncorrelated family as a dependency model of degree zero. -/
theorem pairwiseUncorrelated (hμ : Meas.IsProb μ)
    (hmean : ∀ i, Meas.expect μ (fun ω => X ω i) = 0)
    (hbound : ∀ ω i, |X ω i| ≤ c)
    (hzero : ∀ i j, i ≠ j → Meas.expect μ (fun ω => X ω i * X ω j) = 0) :
    Dependency μ X (fun _ => ∅) 0 c where
  prob := hμ
  mean := hmean
  bounded := hbound
  uncorrelated := by
    intro i j hij _
    exact hzero i j hij
  degree := by simp

/-- Package an arbitrary centred family with every distinct pair allowed to
depend on one another. -/
theorem fullyCorrelated (hμ : Meas.IsProb μ)
    (hmean : ∀ i, Meas.expect μ (fun ω => X ω i) = 0)
    (hbound : ∀ ω i, |X ω i| ≤ c) :
    Dependency μ X (fun i => Finset.univ.erase i) (Fintype.card ι - 1) c where
  prob := hμ
  mean := hmean
  bounded := hbound
  uncorrelated := by
    intro i j hij hj
    exfalso
    apply hj
    exact Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
  degree := by
    intro i
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]

/-- **Independent endpoint.**  If all distinct pairs have zero cross-moment,
the second-moment bound is exactly the usual `n * c²` bound. -/
theorem square_sum_of_pairwise_uncorrelated (hμ : Meas.IsProb μ)
    (hmean : ∀ i, Meas.expect μ (fun ω => X ω i) = 0)
    (hbound : ∀ ω i, |X ω i| ≤ c)
    (hzero : ∀ i j, i ≠ j → Meas.expect μ (fun ω => X ω i * X ω j) = 0) :
    Meas.expect μ (fun ω => (∑ i, X ω i) ^ 2) ≤ (Fintype.card ι : ℝ) * c ^ 2 := by
  simpa using (pairwiseUncorrelated hμ hmean hbound hzero).square_sum

/-- **Independent endpoint for the rare-event bound.** -/
theorem rare_sum_of_pairwise_uncorrelated (hμ : Meas.IsProb μ)
    (hmean : ∀ i, Meas.expect μ (fun ω => X ω i) = 0)
    (hbound : ∀ ω i, |X ω i| ≤ c)
    (hzero : ∀ i j, i ≠ j → Meas.expect μ (fun ω => X ω i * X ω j) = 0)
    {a : ℝ} (ha : 0 < a) :
    Meas.expect μ (fun ω => if a ≤ ∑ i, X ω i then 1 else 0) ≤
      (Fintype.card ι : ℝ) * c ^ 2 / a ^ 2 := by
  simpa using (pairwiseUncorrelated hμ hmean hbound hzero).rare_sum ha

/-- **Fully correlated endpoint.**  With no cross-moment restriction at all,
centring and the uniform step bound still give the `n² * c²` bound. -/
theorem square_sum_fully_correlated [Nonempty ι] (hμ : Meas.IsProb μ)
    (hmean : ∀ i, Meas.expect μ (fun ω => X ω i) = 0)
    (hbound : ∀ ω i, |X ω i| ≤ c) :
    Meas.expect μ (fun ω => (∑ i, X ω i) ^ 2) ≤
      (Fintype.card ι : ℝ) ^ 2 * c ^ 2 := by
  have h := (fullyCorrelated hμ hmean hbound).square_sum
  have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hcast : (((Fintype.card ι - 1 : ℕ) : ℝ) + 1) = (Fintype.card ι : ℝ) := by
    rw [Nat.cast_sub hcard, Nat.cast_one]
    ring
  rw [hcast] at h
  simpa [pow_two, mul_assoc] using h

/-- **Fully correlated endpoint for the rare-event bound.** -/
theorem rare_sum_fully_correlated [Nonempty ι] (hμ : Meas.IsProb μ)
    (hmean : ∀ i, Meas.expect μ (fun ω => X ω i) = 0)
    (hbound : ∀ ω i, |X ω i| ≤ c) {a : ℝ} (ha : 0 < a) :
    Meas.expect μ (fun ω => if a ≤ ∑ i, X ω i then 1 else 0) ≤
      (Fintype.card ι : ℝ) ^ 2 * c ^ 2 / a ^ 2 := by
  have h := (fullyCorrelated hμ hmean hbound).rare_sum ha
  have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hcast : (((Fintype.card ι - 1 : ℕ) : ℝ) + 1) = (Fintype.card ι : ℝ) := by
    rw [Nat.cast_sub hcard, Nat.cast_one]
    ring
  rw [hcast] at h
  simpa [pow_two, mul_assoc] using h

end Dependency

end SafeAgents.Events

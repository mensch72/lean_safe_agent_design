import Trial.Rules.EndlessWeightedCyclicPositiveMaximum

/-!
# Dirichlet energy for symmetric weighted cyclic successor rows

A symmetric stochastic matrix is reversible with respect to the uniform
stationary distribution.  Its discrete Dirichlet energy has the exact quadratic
form `sum wᵢ² - sum wᵢ(Pw)ᵢ`.  Consequently its global minimizers are precisely
the harmonic vectors, whose equation `Pw = w` is the Euler--Lagrange equation.
At zero durations these are exactly the weighted cyclic fixed points.
-/

namespace SafeAgents.OpenHier.WeightedCyclicDirichlet

open Set Function
open SafeAgents.OpenHier.WeightedCyclicCoupling
open SafeAgents.OpenHier.WeightedCyclicTheory
open SafeAgents.OpenHier.WeightedCyclicPositiveMaximum

/-- The discrete Dirichlet energy associated with symmetric successor weights. -/
noncomputable def weightedCyclicDirichletEnergy {n : ℕ}
    (P : Fin n → Fin n → ℝ) (w : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j, P i j * (w i - w j) ^ 2

/-- Dirichlet energy is nonnegative for nonnegative successor weights. -/
theorem weightedCyclicDirichletEnergy_nonneg {n : ℕ} {P : Fin n → Fin n → ℝ}
    (hP : WeightedStochastic P) (w : Fin n → ℝ) :
    0 ≤ weightedCyclicDirichletEnergy P w := by
  unfold weightedCyclicDirichletEnergy
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (hP.1 i j) (sq_nonneg _)

/-- Symmetry and stochastic rows also make every column sum one. -/
theorem sum_eq_one_of_weightedSymmetric {n : ℕ} {P : Fin n → Fin n → ℝ}
    (hP : WeightedStochastic P) (hsymm : ∀ i j, P i j = P j i) (j : Fin n) :
    ∑ i, P i j = 1 := by
  calc
    (∑ i, P i j) = ∑ i, P j i := by
      apply Finset.sum_congr rfl
      intro i _
      exact hsymm i j
    _ = 1 := hP.2 j

/-- Exact quadratic-form identity for the Dirichlet energy of a symmetric
stochastic successor matrix. -/
theorem weightedCyclicDirichletEnergy_eq_quadraticForm {n : ℕ}
    {P : Fin n → Fin n → ℝ} (hP : WeightedStochastic P)
    (hsymm : ∀ i j, P i j = P j i) (w : Fin n → ℝ) :
    weightedCyclicDirichletEnergy P w =
      (∑ i, w i ^ 2) - ∑ i, w i * weightedOutside P w i := by
  have hcol := sum_eq_one_of_weightedSymmetric hP hsymm
  have hleft : (∑ i, ∑ j, P i j * w i ^ 2) = ∑ i, w i ^ 2 := by
    simp_rw [← Finset.sum_mul, hP.2, one_mul]
  have hright : (∑ i, ∑ j, P i j * w j ^ 2) = ∑ i, w i ^ 2 := by
    calc
      (∑ i, ∑ j, P i j * w j ^ 2) = ∑ j, ∑ i, P i j * w j ^ 2 :=
        Finset.sum_comm
      _ = ∑ j, w j ^ 2 := by
        simp_rw [← Finset.sum_mul, hcol, one_mul]
  have hcross : (∑ i, ∑ j, P i j * (w i * w j)) =
      ∑ i, w i * weightedOutside P w i := by
    simp only [weightedOutside, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hexpand : (∑ i, ∑ j, P i j * (w i - w j) ^ 2) =
      (∑ i, ∑ j, P i j * w i ^ 2) -
        2 * (∑ i, ∑ j, P i j * (w i * w j)) +
        (∑ i, ∑ j, P i j * w j ^ 2) := by
    calc
      (∑ i, ∑ j, P i j * (w i - w j) ^ 2) =
          ∑ i, ∑ j, (P i j * w i ^ 2 - 2 * (P i j * (w i * w j)) +
            P i j * w j ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = (∑ i, ∑ j, P i j * w i ^ 2) -
          2 * (∑ i, ∑ j, P i j * (w i * w j)) +
          (∑ i, ∑ j, P i j * w j ^ 2) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum]
  unfold weightedCyclicDirichletEnergy
  rw [hexpand, hleft, hcross, hright]
  ring

/-- Zero Dirichlet energy is exactly the harmonic Euler--Lagrange equation.
No irreducibility assumption is needed. -/
theorem weightedCyclicDirichletEnergy_eq_zero_iff_harmonic {n : ℕ}
    {P : Fin n → Fin n → ℝ} (hP : WeightedStochastic P)
    (hsymm : ∀ i j, P i j = P j i) (w : Fin n → ℝ) :
    weightedCyclicDirichletEnergy P w = 0 ↔
      ∀ i, weightedOutside P w i = w i := by
  constructor
  · intro henergy i
    have hsum : (∑ i, ∑ j, P i j * (w i - w j) ^ 2) = 0 := by
      unfold weightedCyclicDirichletEnergy at henergy
      exact (mul_eq_zero.mp henergy).resolve_left (by norm_num)
    have hedge : ∀ i j, P i j ≠ 0 → w i = w j := by
      intro i j hij
      have hterm' : P i j * (w i - w j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
          mul_nonneg (hP.1 i j) (sq_nonneg _))).mp
            ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
              Finset.sum_nonneg (fun j _ =>
                mul_nonneg (hP.1 i j) (sq_nonneg _)))).mp hsum i
                  (Finset.mem_univ i)) j (Finset.mem_univ j)
      have hsquare : (w i - w j) ^ 2 = 0 :=
        (mul_eq_zero.mp hterm').resolve_left hij
      have hsub : w i - w j = 0 := sq_eq_zero_iff.mp hsquare
      linarith
    unfold weightedOutside
    calc
      (∑ j, P i j * w j) = ∑ j, P i j * w i := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hij : P i j = 0
        · simp [hij]
        · rw [hedge i j hij]
      _ = w i := by rw [← Finset.sum_mul, hP.2 i, one_mul]
  · intro hharmonic
    rw [weightedCyclicDirichletEnergy_eq_quadraticForm hP hsymm]
    have hcross : (∑ i, w i * weightedOutside P w i) = ∑ i, w i ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hharmonic i]
      ring
    rw [hcross]
    ring

/-- The global minimizers of symmetric Dirichlet energy are exactly its
harmonic vectors.  The harmonic equation is the Euler--Lagrange equation. -/
theorem weightedCyclicDirichletEnergy_minimizer_iff_harmonic {n : ℕ}
    {P : Fin n → Fin n → ℝ} (hP : WeightedStochastic P)
    (hsymm : ∀ i j, P i j = P j i) (w : Fin n → ℝ) :
    (∀ u : Fin n → ℝ, weightedCyclicDirichletEnergy P w ≤
      weightedCyclicDirichletEnergy P u) ↔
      ∀ i, weightedOutside P w i = w i := by
  constructor
  · intro hmin
    apply (weightedCyclicDirichletEnergy_eq_zero_iff_harmonic hP hsymm w).mp
    have hnonneg := weightedCyclicDirichletEnergy_nonneg hP w
    have hone : weightedCyclicDirichletEnergy P (fun _ : Fin n => (1 : ℝ)) = 0 :=
      (weightedCyclicDirichletEnergy_eq_zero_iff_harmonic hP hsymm _).mpr
        (fun i => by simpa [weightedOutside] using hP.2 i)
    have hle := hmin (fun _ : Fin n => (1 : ℝ))
    rw [hone] at hle
    exact le_antisymm hle hnonneg
  · intro hharmonic u
    rw [(weightedCyclicDirichletEnergy_eq_zero_iff_harmonic hP hsymm w).mpr hharmonic]
    exact weightedCyclicDirichletEnergy_nonneg hP u

/-- Zero-duration weighted cyclic fixed points are exactly harmonic vectors. -/
theorem weightedCyclicFixedPoints_zero_durations_iff_harmonic {n : ℕ}
    (φ : ℝ → ℝ) {P : Fin n → Fin n → ℝ} {w : Fin n → ℝ} :
    WeightedCyclicFixedPoints φ (fun _ => 0) (fun _ => 0) (fun _ => 0) P w ↔
      ∀ i, weightedOutside P w i = w i := by
  constructor
  · intro hfix i
    have hi := hfix i
    rw [weightedCyclicRoomMap_zero_durations] at hi
    exact hi
  · intro hharmonic i
    rw [weightedCyclicRoomMap_zero_durations]
    exact hharmonic i

/-- Variational characterization of zero-duration weighted cyclic fixed points
for symmetric stochastic successor rows. -/
theorem weightedCyclicFixedPoints_zero_durations_iff_energy_minimizer {n : ℕ}
    (φ : ℝ → ℝ) {P : Fin n → Fin n → ℝ} (hP : WeightedStochastic P)
    (hsymm : ∀ i j, P i j = P j i) (w : Fin n → ℝ) :
    WeightedCyclicFixedPoints φ (fun _ => 0) (fun _ => 0) (fun _ => 0) P w ↔
      ∀ u : Fin n → ℝ, weightedCyclicDirichletEnergy P w ≤
        weightedCyclicDirichletEnergy P u := by
  rw [weightedCyclicFixedPoints_zero_durations_iff_harmonic]
  exact (weightedCyclicDirichletEnergy_minimizer_iff_harmonic hP hsymm w).symm

end SafeAgents.OpenHier.WeightedCyclicDirichlet

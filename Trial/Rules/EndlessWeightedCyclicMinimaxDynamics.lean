import Trial.Rules.EndlessWeightedCyclicMinimax
import Mathlib

set_option linter.deprecated false

/-!
# Finite-horizon dynamics for cyclic matrix games

The local security levels are determined for every continuation vector.  We
define the lower and upper finite-horizon values as Bellman iterates, prove
their determinacy and geometric convergence under contraction, and lift a
fixed value to a stationary mixed saddle policy.
-/

namespace SafeAgents.OpenHier.MinimaxDynamics.M8

open Set Filter Topology Function
open SafeAgents.OpenHier.MinimaxCyclic.M10
open scoped BigOperators Matrix Matrix.Norms.Operator

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {n : ℕ}

/-- Every finite local matrix game is determined, not only a game occurring at
a previously known saddle fixed point. -/
theorem lowerValue_eq_upperValue_always (A : Matrix ι κ ℝ)
    [Nonempty ι] [Nonempty κ] : lowerValue A = upperValue A := by
  obtain ⟨x, y, h⟩ := exists_mixed_saddle A
  exact lowerValue_eq_upperValue_of_saddle h

/-- The lower and upper cyclic Bellman operators coincide at every vector. -/
theorem lowerBellman_eq_upperBellman_always
    (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ) (w : Fin n → ℝ)
    [Nonempty ι] [Nonempty κ] :
    lowerBellman R a P w = upperBellman R a P w := by
  funext i
  exact lowerValue_eq_upperValue_always (cyclicGameMatrix R a P w i)

/-- The `k`-step lower finite-horizon value, starting from terminal value `z`. -/
noncomputable def lowerHorizon (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ) (z : Fin n → ℝ) (k : ℕ) : Fin n → ℝ :=
  (lowerBellman R a P)^[k] z

/-- The `k`-step upper finite-horizon value, starting from terminal value `z`. -/
noncomputable def upperHorizon (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ) (z : Fin n → ℝ) (k : ℕ) : Fin n → ℝ :=
  (upperBellman R a P)^[k] z

@[simp] theorem lowerHorizon_zero (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ) (z : Fin n → ℝ) :
    lowerHorizon R a P z 0 = z := rfl

@[simp] theorem upperHorizon_zero (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ) (z : Fin n → ℝ) :
    upperHorizon R a P z 0 = z := rfl

/-- One more lower-Bellman step extends the finite horizon by one. -/
theorem lowerHorizon_succ (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ) (z : Fin n → ℝ) (k : ℕ) :
    lowerHorizon R a P z (k + 1) = lowerBellman R a P (lowerHorizon R a P z k) := by
  exact iterate_succ_apply' (lowerBellman R a P) k z

/-- One more upper-Bellman step extends the finite horizon by one. -/
theorem upperHorizon_succ (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ) (z : Fin n → ℝ) (k : ℕ) :
    upperHorizon R a P z (k + 1) = upperBellman R a P (upperHorizon R a P z k) := by
  exact iterate_succ_apply' (upperBellman R a P) k z

/-- Finite-horizon determinacy follows by induction from local determinacy. -/
theorem lowerHorizon_eq_upperHorizon (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ) (z : Fin n → ℝ) (k : ℕ)
    [Nonempty ι] [Nonempty κ] :
    lowerHorizon R a P z k = upperHorizon R a P z k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [lowerHorizon_succ, upperHorizon_succ, ih]
      exact lowerBellman_eq_upperBellman_always R a P _

/-- A contractive lower Bellman operator has exactly one fixed value. -/
theorem exists_unique_lowerBellman_fixedPoint {ρ : ℝ} (hρ : 0 ≤ ρ)
    (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ)
    (hC : ContractingWith (⟨ρ, hρ⟩ : NNReal) (lowerBellman R a P)) :
    ∃! w, IsFixedPt (lowerBellman R a P) w := by
  refine ⟨hC.fixedPoint, hC.fixedPoint_isFixedPt, ?_⟩
  intro w hw
  exact hC.fixedPoint_unique hw

/-- Lower finite-horizon values converge to any fixed value of a contraction. -/
theorem tendsto_lowerHorizon_of_contraction {ρ : ℝ} (hρ : 0 ≤ ρ)
    (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ)
    (hC : ContractingWith (⟨ρ, hρ⟩ : NNReal) (lowerBellman R a P))
    {w : Fin n → ℝ} (hw : IsFixedPt (lowerBellman R a P) w) (z : Fin n → ℝ) :
    Tendsto (lowerHorizon R a P z) atTop (𝓝 w) := by
  have hw' : w = hC.fixedPoint := hC.fixedPoint_unique hw
  rw [hw']
  unfold lowerHorizon
  exact hC.tendsto_iterate_fixedPoint z

/-- Upper finite-horizon values converge to any fixed value of a contraction. -/
theorem tendsto_upperHorizon_of_contraction {ρ : ℝ} (hρ : 0 ≤ ρ)
    (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ)
    (hC : ContractingWith (⟨ρ, hρ⟩ : NNReal) (upperBellman R a P))
    {w : Fin n → ℝ} (hw : IsFixedPt (upperBellman R a P) w) (z : Fin n → ℝ) :
    Tendsto (upperHorizon R a P z) atTop (𝓝 w) := by
  have hw' : w = hC.fixedPoint := hC.fixedPoint_unique hw
  rw [hw']
  unfold upperHorizon
  exact hC.tendsto_iterate_fixedPoint z

/-- An explicit a-priori geometric error bound for lower horizon values. -/
theorem dist_lowerHorizon_fixedPoint_le {ρ : ℝ} (hρ : 0 ≤ ρ)
    (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ)
    (hC : ContractingWith (⟨ρ, hρ⟩ : NNReal) (lowerBellman R a P))
    {w : Fin n → ℝ} (hw : IsFixedPt (lowerBellman R a P) w)
    (z : Fin n → ℝ) (k : ℕ) :
    dist (lowerHorizon R a P z k) w ≤
      dist z (lowerBellman R a P z) * ρ ^ k / (1 - ρ) := by
  have hw' : w = hC.fixedPoint := hC.fixedPoint_unique hw
  have h := hC.apriori_dist_iterate_fixedPoint_le z k
  change dist ((lowerBellman R a P)^[k] z) hC.fixedPoint ≤
    dist z (lowerBellman R a P z) * ρ ^ k / (1 - ρ) at h
  simpa only [lowerHorizon, hw'] using h

/-- An explicit a-priori geometric error bound for upper horizon values. -/
theorem dist_upperHorizon_fixedPoint_le {ρ : ℝ} (hρ : 0 ≤ ρ)
    (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ)
    (hC : ContractingWith (⟨ρ, hρ⟩ : NNReal) (upperBellman R a P))
    {w : Fin n → ℝ} (hw : IsFixedPt (upperBellman R a P) w)
    (z : Fin n → ℝ) (k : ℕ) :
    dist (upperHorizon R a P z k) w ≤
      dist z (upperBellman R a P z) * ρ ^ k / (1 - ρ) := by
  have hw' : w = hC.fixedPoint := hC.fixedPoint_unique hw
  have h := hC.apriori_dist_iterate_fixedPoint_le z k
  change dist ((upperBellman R a P)^[k] z) hC.fixedPoint ≤
    dist z (upperBellman R a P z) * ρ ^ k / (1 - ρ) at h
  simpa only [upperHorizon, hw'] using h

/-- A lower-Bellman fixed value is realized by stationary mixed saddle policies. -/
theorem exists_cyclic_saddle_fixedPoint_of_lower_fixed
    (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ) {w : Fin n → ℝ}
    [Nonempty ι] [Nonempty κ] (hw : IsFixedPt (lowerBellman R a P) w) :
    ∃ x : Fin n → ι → ℝ, ∃ y : Fin n → κ → ℝ,
      IsCyclicSaddleFixedPoint R a P x y w := by
  have h : ∀ i, ∃ x : ι → ℝ, ∃ y : κ → ℝ,
      IsMixedSaddle (cyclicGameMatrix R a P w i) x y :=
    fun i => exists_mixed_saddle _
  choose x y hs using h
  refine ⟨x, y, hs, ?_⟩
  funext i
  change gamePayoff (cyclicGameMatrix R a P w i) (x i) (y i) = w i
  rw [← lowerValue_eq_payoff_of_saddle (hs i)]
  exact congrFun hw i

/-- Contraction makes the value component of a cyclic saddle fixed point unique. -/
theorem cyclic_saddle_fixedPoint_value_unique {ρ : ℝ} (hρ : 0 ≤ ρ)
    (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ)
    (hC : ContractingWith (⟨ρ, hρ⟩ : NNReal) (lowerBellman R a P))
    {x x' : Fin n → ι → ℝ} {y y' : Fin n → κ → ℝ} {w w' : Fin n → ℝ}
    [Nonempty ι] [Nonempty κ]
    (h : IsCyclicSaddleFixedPoint R a P x y w)
    (h' : IsCyclicSaddleFixedPoint R a P x' y' w') : w = w' := by
  exact hC.fixedPoint_unique' h.fixed_lower_and_upper.1 h'.fixed_lower_and_upper.1

/-! ### Entrywise perturbations of finite matrix games -/

/-- Mixing preserves an entrywise payoff perturbation bound: the standard
simplex weights sum to one, so no cardinality factor is lost. -/
theorem gamePayoff_dist_le_of_entryDist {A B : Matrix ι κ ℝ} {δ : ℝ}
    (hAB : ∀ r c, dist (A r c) (B r c) ≤ δ)
    {x : ι → ℝ} {y : κ → ℝ}
    (hx : x ∈ stdSimplex ℝ ι) (hy : y ∈ stdSimplex ℝ κ) :
    dist (gamePayoff A x y) (gamePayoff B x y) ≤ δ := by
  classical
  have hx0 (r : ι) : 0 ≤ x r := (mem_Icc_of_mem_stdSimplex hx r).1
  have hy0 (c : κ) : 0 ≤ y c := (mem_Icc_of_mem_stdSimplex hy c).1
  have hxsum : ∑ r, x r = 1 := hx.2
  have hysum : ∑ c, y c = 1 := hy.2
  have hinner (r : ι) : |(A *ᵥ y) r - (B *ᵥ y) r| ≤ δ := by
    rw [Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum,
      ← Finset.sum_sub_distrib]
    calc
      |∑ c, (A r c * y c - B r c * y c)| ≤
          ∑ c, |A r c * y c - B r c * y c| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ c, |A r c - B r c| * y c := by
        apply Finset.sum_congr rfl
        intro c _
        rw [show A r c * y c - B r c * y c = (A r c - B r c) * y c by ring,
          abs_mul, abs_of_nonneg (hy0 c)]
      _ ≤ ∑ c, δ * y c := by
        apply Finset.sum_le_sum
        intro c _
        apply mul_le_mul_of_nonneg_right _ (hy0 c)
        simpa only [Real.dist_eq] using hAB r c
      _ = δ := by rw [← Finset.mul_sum, hysum, mul_one]
  have hdiff : gamePayoff A x y - gamePayoff B x y =
      ∑ r, x r * ((A *ᵥ y) r - (B *ᵥ y) r) := by
    simp only [gamePayoff, dotProduct, Matrix.mulVec_apply_eq_sum]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [Real.dist_eq, hdiff]
  calc
    |∑ r, x r * ((A *ᵥ y) r - (B *ᵥ y) r)| ≤
        ∑ r, |x r * ((A *ᵥ y) r - (B *ᵥ y) r)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r, x r * |(A *ᵥ y) r - (B *ᵥ y) r| := by
      apply Finset.sum_congr rfl
      intro r _
      rw [abs_mul, abs_of_nonneg (hx0 r)]
    _ ≤ ∑ r, x r * δ := by
      apply Finset.sum_le_sum
      intro r _
      exact mul_le_mul_of_nonneg_left (hinner r) (hx0 r)
    _ = δ := by rw [← Finset.sum_mul, hxsum, one_mul]

/-- One-sided comparison of lower security levels under an entrywise bound. -/
theorem lowerValue_le_lowerValue_add_of_entryDist {A B : Matrix ι κ ℝ} {δ : ℝ}
    (hAB : ∀ r c, dist (A r c) (B r c) ≤ δ) [Nonempty ι] [Nonempty κ] :
    lowerValue A ≤ lowerValue B + δ := by
  obtain ⟨xA, yA, hA⟩ := exists_mixed_saddle A
  obtain ⟨xB, yB, hB⟩ := exists_mixed_saddle B
  rw [lowerValue_eq_payoff_of_saddle hA, lowerValue_eq_payoff_of_saddle hB]
  have hd := gamePayoff_dist_le_of_entryDist hAB hA.1 hB.2.1
    (x := xA) (y := yB)
  rw [Real.dist_eq] at hd
  have hd' := (abs_le.mp hd).2
  have h₁ : gamePayoff A xA yA ≤ gamePayoff A xA yB :=
    hA.2.2.2 yB hB.2.1
  have h₂ : gamePayoff B xA yB ≤ gamePayoff B xB yB :=
    hB.2.2.1 xA hA.1
  linarith

/-- The lower security level is nonexpansive for entrywise sup distance. -/
theorem lowerValue_dist_le_of_entryDist {A B : Matrix ι κ ℝ} {δ : ℝ}
    (hAB : ∀ r c, dist (A r c) (B r c) ≤ δ) [Nonempty ι] [Nonempty κ] :
    dist (lowerValue A) (lowerValue B) ≤ δ := by
  have hforward := lowerValue_le_lowerValue_add_of_entryDist hAB
  have hbackward : lowerValue B ≤ lowerValue A + δ := by
    apply lowerValue_le_lowerValue_add_of_entryDist (A := B) (B := A)
    intro r c
    rw [dist_comm]
    exact hAB r c
  rw [Real.dist_eq]
  apply abs_le.mpr
  constructor <;> linarith

/-- The upper security level has the same entrywise perturbation bound. -/
theorem upperValue_dist_le_of_entryDist {A B : Matrix ι κ ℝ} {δ : ℝ}
    (hAB : ∀ r c, dist (A r c) (B r c) ≤ δ) [Nonempty ι] [Nonempty κ] :
    dist (upperValue A) (upperValue B) ≤ δ := by
  rw [← lowerValue_eq_upperValue_always A, ← lowerValue_eq_upperValue_always B]
  exact lowerValue_dist_le_of_entryDist hAB

/-! ### Sup-norm contraction of the cyclic game Bellman operators -/

/-- A stochastic successor row changes each local game entry by at most the
 discount times the sup distance of the continuation vectors. -/
theorem cyclicGameMatrix_entryDist_le
    (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ)
    (ha0 : ∀ i, 0 ≤ a i)
    (hP0 : ∀ i r c j, 0 ≤ P i r c j)
    (hP1 : ∀ i r c, ∑ j, P i r c j = 1)
    (w v : Fin n → ℝ) (i : Fin n) (r : ι) (c : κ) :
    dist (cyclicGameMatrix R a P w i r c) (cyclicGameMatrix R a P v i r c) ≤
      a i * dist w v := by
  classical
  have hsum : |(∑ j, P i r c j * w j) - ∑ j, P i r c j * v j| ≤ dist w v := by
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ j, (P i r c j * w j - P i r c j * v j)| ≤
          ∑ j, |P i r c j * w j - P i r c j * v j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, P i r c j * |w j - v j| := by
        apply Finset.sum_congr rfl
        intro j _
        rw [show P i r c j * w j - P i r c j * v j =
          P i r c j * (w j - v j) by ring, abs_mul, abs_of_nonneg (hP0 i r c j)]
      _ ≤ ∑ j, P i r c j * dist w v := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ (hP0 i r c j)
        simpa only [Real.dist_eq] using dist_le_pi_dist w v j
      _ = dist w v := by rw [← Finset.sum_mul, hP1 i r c, one_mul]
  change dist (R i r c + a i * ∑ j, P i r c j * w j)
    (R i r c + a i * ∑ j, P i r c j * v j) ≤ a i * dist w v
  rw [Real.dist_eq, show R i r c + a i * (∑ j, P i r c j * w j) -
    (R i r c + a i * ∑ j, P i r c j * v j) =
      a i * ((∑ j, P i r c j * w j) - ∑ j, P i r c j * v j) by ring,
    abs_mul, abs_of_nonneg (ha0 i)]
  exact mul_le_mul_of_nonneg_left hsum (ha0 i)

/-- The lower cyclic Bellman operator has the discounted sup-norm bound. -/
theorem lowerBellman_dist_le {ρ : ℝ} (hρ : 0 ≤ ρ)
    (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (haρ : ∀ i, a i ≤ ρ)
    (hP0 : ∀ i r c j, 0 ≤ P i r c j)
    (hP1 : ∀ i r c, ∑ j, P i r c j = 1)
    (w v : Fin n → ℝ) [Nonempty ι] [Nonempty κ] :
    dist (lowerBellman R a P w) (lowerBellman R a P v) ≤ ρ * dist w v := by
  apply (dist_pi_le_iff (mul_nonneg hρ dist_nonneg)).2
  intro i
  change dist (lowerValue (cyclicGameMatrix R a P w i))
    (lowerValue (cyclicGameMatrix R a P v i)) ≤ ρ * dist w v
  calc
    _ ≤ a i * dist w v :=
      lowerValue_dist_le_of_entryDist
        (fun r c => cyclicGameMatrix_entryDist_le R a P ha0 hP0 hP1 w v i r c)
    _ ≤ ρ * dist w v := mul_le_mul_of_nonneg_right (haρ i) dist_nonneg

/-- The upper cyclic Bellman operator has the same discounted bound. -/
theorem upperBellman_dist_le {ρ : ℝ} (hρ : 0 ≤ ρ)
    (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (haρ : ∀ i, a i ≤ ρ)
    (hP0 : ∀ i r c j, 0 ≤ P i r c j)
    (hP1 : ∀ i r c, ∑ j, P i r c j = 1)
    (w v : Fin n → ℝ) [Nonempty ι] [Nonempty κ] :
    dist (upperBellman R a P w) (upperBellman R a P v) ≤ ρ * dist w v := by
  rw [← lowerBellman_eq_upperBellman_always R a P w,
    ← lowerBellman_eq_upperBellman_always R a P v]
  exact lowerBellman_dist_le hρ R a P ha0 haρ hP0 hP1 w v

/-- Nonnegative discounts bounded by `ρ < 1` and stochastic successor rows
make the lower Bellman operator a contraction. -/
theorem lowerBellmanContractingWith {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (haρ : ∀ i, a i ≤ ρ)
    (hP0 : ∀ i r c j, 0 ≤ P i r c j)
    (hP1 : ∀ i r c, ∑ j, P i r c j = 1) [Nonempty ι] [Nonempty κ] :
    ContractingWith (⟨ρ, hρ⟩ : NNReal) (lowerBellman R a P) := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
  · exact_mod_cast hρ1
  · intro w v
    exact lowerBellman_dist_le hρ R a P ha0 haρ hP0 hP1 w v

/-- Nonnegative discounts bounded by `ρ < 1` and stochastic successor rows
make the upper Bellman operator a contraction. -/
theorem upperBellmanContractingWith {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (haρ : ∀ i, a i ≤ ρ)
    (hP0 : ∀ i r c j, 0 ≤ P i r c j)
    (hP1 : ∀ i r c, ∑ j, P i r c j = 1) [Nonempty ι] [Nonempty κ] :
    ContractingWith (⟨ρ, hρ⟩ : NNReal) (upperBellman R a P) := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
  · exact_mod_cast hρ1
  · intro w v
    exact upperBellman_dist_le hρ R a P ha0 haρ hP0 hP1 w v

/-- Under contraction there is exactly one value supporting a stationary
cyclic mixed saddle fixed point. -/
theorem exists_unique_cyclic_saddle_value {ρ : ℝ} (hρ : 0 ≤ ρ)
    (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ)
    (hC : ContractingWith (⟨ρ, hρ⟩ : NNReal) (lowerBellman R a P))
    [Nonempty ι] [Nonempty κ] :
    ∃! w, ∃ x : Fin n → ι → ℝ, ∃ y : Fin n → κ → ℝ,
      IsCyclicSaddleFixedPoint R a P x y w := by
  refine ⟨hC.fixedPoint, ?_, ?_⟩
  · exact exists_cyclic_saddle_fixedPoint_of_lower_fixed R a P hC.fixedPoint_isFixedPt
  · intro w hw
    obtain ⟨x, y, hs⟩ := hw
    exact hC.fixedPoint_unique' hs.fixed_lower_and_upper.1 hC.fixedPoint_isFixedPt

/-- Adding the same constant to every payoff entry adds that constant to
every mixed payoff on the standard simplices. -/
theorem gamePayoff_add_const_matrix (A : Matrix ι κ ℝ) (c : ℝ)
    {x : ι → ℝ} {y : κ → ℝ}
    (hx : x ∈ stdSimplex ℝ ι) (hy : y ∈ stdSimplex ℝ κ) :
    gamePayoff (fun r s => A r s + c) x y = gamePayoff A x y + c := by
  classical
  have hxsum : ∑ r, x r = 1 := hx.2
  have hysum : ∑ s, y s = 1 := hy.2
  have hinner (r : ι) : (∑ s, (A r s + c) * y s) = (∑ s, A r s * y s) + c := by
    calc
      (∑ s, (A r s + c) * y s) = ∑ s, (A r s * y s + c * y s) := by
        apply Finset.sum_congr rfl
        intro s _
        ring
      _ = (∑ s, A r s * y s) + ∑ s, c * y s := Finset.sum_add_distrib
      _ = (∑ s, A r s * y s) + c := by rw [← Finset.mul_sum, hysum, mul_one]
  simp only [gamePayoff, dotProduct, Matrix.mulVec_apply_eq_sum]
  calc
    (∑ r, x r * ∑ s, (A r s + c) * y s) =
        ∑ r, x r * ((∑ s, A r s * y s) + c) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [hinner]
    _ = (∑ r, x r * (∑ s, A r s * y s)) + ∑ r, x r * c := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = (∑ r, x r * (∑ s, A r s * y s)) + c := by
      rw [← Finset.sum_mul, hxsum, one_mul]

/-- Adding a constant payoff preserves every mixed saddle. -/
theorem isMixedSaddle_add_const {A : Matrix ι κ ℝ} {x : ι → ℝ} {y : κ → ℝ}
    (h : IsMixedSaddle A x y) (c : ℝ) :
    IsMixedSaddle (fun r s => A r s + c) x y := by
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · intro x' hx'
    rw [gamePayoff_add_const_matrix _ _ hx' h.2.1,
      gamePayoff_add_const_matrix _ _ h.1 h.2.1]
    exact add_le_add_left (h.2.2.1 x' hx') c
  · intro y' hy'
    rw [gamePayoff_add_const_matrix _ _ h.1 hy',
      gamePayoff_add_const_matrix _ _ h.1 h.2.1]
    exact add_le_add_left (h.2.2.2 y' hy') c

/-- The value of matching pennies with a constant payoff shift is that shift. -/
theorem lowerValue_matchingPennies_add_const (c : ℝ) :
    lowerValue (fun (r s : Fin 2) => matchingPennies r s + c) = c := by
  rw [lowerValue_eq_payoff_of_saddle (isMixedSaddle_add_const matchingPennies_saddle c),
    gamePayoff_add_const_matrix _ _ half_mem_stdSimplex half_mem_stdSimplex,
    gamePayoff_matchingPennies_half_left, zero_add]

/-- The upper value of matching pennies with a constant payoff shift. -/
theorem upperValue_matchingPennies_add_const (c : ℝ) :
    upperValue (fun r s => matchingPennies r s + c) = c := by
  rw [← lowerValue_eq_upperValue_always (fun r s : Fin 2 => matchingPennies r s + c)]
  exact lowerValue_matchingPennies_add_const c

end

end SafeAgents.OpenHier.MinimaxDynamics.M8

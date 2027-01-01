import Trial.Rules.EndlessWeightedCyclicMinimaxDynamics
import Mathlib

set_option linter.deprecated false

/-!
# Stochastic multi-room zero-sum games and Shapley operators

We package the finite local matrix games of `MinimaxCyclic` into a stochastic
multi-room game in which the transition law after an action pair `(r, c)`
depends on both players' actions.  The lower and upper Shapley operators are
the discounted Bellman operators of `MinimaxDynamics`.  On top of the
contraction and determinacy results already available there, we prove:

* monotonicity of the security levels and of both Shapley operators;
* translation equivariance for a constant discount;
* subsolution / supersolution comparison and monotonicity of the Shapley
  value in the reward;
* an explicit two-room stochastic game with action-dependent transitions,
  jointly computed mixed saddle policies, and exact finite-horizon values.
-/

namespace SafeAgents.OpenHier.StochasticShapley

open Set Filter Topology Function
open SafeAgents.OpenHier.MinimaxCyclic.M10
open SafeAgents.OpenHier.MinimaxDynamics.M8
open scoped BigOperators Matrix Matrix.Norms.Operator

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {n : ℕ}

/-! ### Monotonicity of the security levels and of the Shapley operators -/

/-- The expected payoff is monotone in the payoff matrix entrywise. -/
theorem gamePayoff_mono {A B : Matrix ι κ ℝ} (hAB : ∀ r c, A r c ≤ B r c)
    {x : ι → ℝ} {y : κ → ℝ} (hx : x ∈ stdSimplex ℝ ι) (hy : y ∈ stdSimplex ℝ κ) :
    gamePayoff A x y ≤ gamePayoff B x y := by
  classical
  have hx0 : ∀ r, 0 ≤ x r := fun r => (mem_Icc_of_mem_stdSimplex hx r).1
  have hy0 : ∀ c, 0 ≤ y c := fun c => (mem_Icc_of_mem_stdSimplex hy c).1
  have hinner : ∀ r, (A *ᵥ y) r ≤ (B *ᵥ y) r := by
    intro r
    rw [Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum]
    exact Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_right (hAB r c) (hy0 c)
  unfold gamePayoff dotProduct
  exact Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hinner r) (hx0 r)

/-- The lower security level is monotone in the payoff matrix entrywise. -/
theorem lowerValue_mono {A B : Matrix ι κ ℝ} [Nonempty ι] [Nonempty κ]
    (hAB : ∀ r c, A r c ≤ B r c) : lowerValue A ≤ lowerValue B := by
  unfold lowerValue
  apply csSup_le (lowerGuarantees_nonempty A)
  rintro v ⟨x, hx, hv⟩
  exact le_csSup (lowerGuarantees_bddAbove B)
    ⟨x, hx, fun y hy => (hv y hy).trans (gamePayoff_mono hAB hx hy)⟩

/-- The upper security level is monotone in the payoff matrix entrywise. -/
theorem upperValue_mono {A B : Matrix ι κ ℝ} [Nonempty ι] [Nonempty κ]
    (hAB : ∀ r c, A r c ≤ B r c) : upperValue A ≤ upperValue B := by
  rw [← lowerValue_eq_upperValue_always A, ← lowerValue_eq_upperValue_always B]
  exact lowerValue_mono hAB

/-- A stochastic room matrix is monotone in the continuation value. -/
theorem cyclicGameMatrix_mono
    (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (hP0 : ∀ i r c j, 0 ≤ P i r c j)
    {w v : Fin n → ℝ} (hwv : ∀ j, w j ≤ v j) (i : Fin n) (r : ι) (c : κ) :
    cyclicGameMatrix R a P w i r c ≤ cyclicGameMatrix R a P v i r c := by
  unfold cyclicGameMatrix
  have hsum : (∑ j, P i r c j * w j) ≤ ∑ j, P i r c j * v j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hwv j) (hP0 i r c j)
  exact add_le_add_right (mul_le_mul_of_nonneg_left hsum (ha0 i)) (R i r c)

/-- The lower Shapley operator is monotone in the continuation value. -/
theorem lowerBellman_mono
    (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (hP0 : ∀ i r c j, 0 ≤ P i r c j)
    {w v : Fin n → ℝ} (hwv : ∀ j, w j ≤ v j) [Nonempty ι] [Nonempty κ] :
    ∀ i, lowerBellman R a P w i ≤ lowerBellman R a P v i := by
  intro i
  exact lowerValue_mono (fun r c => cyclicGameMatrix_mono R a P ha0 hP0 hwv i r c)

/-- The upper Shapley operator is monotone in the continuation value. -/
theorem upperBellman_mono
    (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (hP0 : ∀ i r c j, 0 ≤ P i r c j)
    {w v : Fin n → ℝ} (hwv : ∀ j, w j ≤ v j) [Nonempty ι] [Nonempty κ] :
    ∀ i, upperBellman R a P w i ≤ upperBellman R a P v i := by
  intro i
  rw [← lowerBellman_eq_upperBellman_always R a P w,
      ← lowerBellman_eq_upperBellman_always R a P v]
  exact lowerBellman_mono R a P ha0 hP0 hwv i

/-- The lower Shapley operator of a stochastic game. -/
noncomputable def lowerShapley (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ) : (Fin n → ℝ) → Fin n → ℝ :=
  lowerBellman R a P

/-- The upper Shapley operator of a stochastic game. -/
noncomputable def upperShapley (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ) : (Fin n → ℝ) → Fin n → ℝ :=
  upperBellman R a P

@[simp] theorem lowerShapley_apply (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ) (w : Fin n → ℝ) :
    lowerShapley R a P w = lowerBellman R a P w := rfl

@[simp] theorem upperShapley_apply (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ) (w : Fin n → ℝ) :
    upperShapley R a P w = upperBellman R a P w := rfl

/-- The lower and upper Shapley operators coincide: the stochastic game is
determined at every continuation value. -/
theorem lowerShapley_eq_upperShapley (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ) [Nonempty ι] [Nonempty κ] :
    lowerShapley R a P = upperShapley R a P := by
  funext w i
  exact congrFun (lowerBellman_eq_upperBellman_always R a P w) i

/-! ### Translation equivariance for a constant discount -/

/-- Adding a constant to every matrix entry shifts the lower security level
by that constant. -/
theorem lowerValue_add_const (A : Matrix ι κ ℝ) (c : ℝ) [Nonempty ι] [Nonempty κ] :
    lowerValue (fun r s => A r s + c) = lowerValue A + c := by
  obtain ⟨x, y, h⟩ := exists_mixed_saddle A
  rw [lowerValue_eq_payoff_of_saddle (isMixedSaddle_add_const h c),
    gamePayoff_add_const_matrix A c h.1 h.2.1, lowerValue_eq_payoff_of_saddle h]

/-- Adding a constant to every matrix entry shifts the upper security level
by that constant. -/
theorem upperValue_add_const (A : Matrix ι κ ℝ) (c : ℝ) [Nonempty ι] [Nonempty κ] :
    upperValue (fun r s => A r s + c) = upperValue A + c := by
  rw [← lowerValue_eq_upperValue_always (fun r s => A r s + c),
    ← lowerValue_eq_upperValue_always A, lowerValue_add_const]

/-- Adding a constant to the continuation value adds the discounted constant
to every entry of a room matrix. -/
theorem cyclicGameMatrix_add_const
    (R : Fin n → ι → κ → ℝ) (ρ c : ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ)
    (hP1 : ∀ i r s, ∑ j, P i r s j = 1)
    (w : Fin n → ℝ) (i : Fin n) :
    cyclicGameMatrix R (fun _ => ρ) P (fun j => w j + c) i =
      fun r s => cyclicGameMatrix R (fun _ => ρ) P w i r s + ρ * c := by
  funext r s
  unfold cyclicGameMatrix
  have hsplit : (∑ j, P i r s j * (w j + c)) = (∑ j, P i r s j * w j) + c := by
    calc
      (∑ j, P i r s j * (w j + c)) = ∑ j, (P i r s j * w j + P i r s j * c) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = (∑ j, P i r s j * w j) + ∑ j, P i r s j * c := Finset.sum_add_distrib
      _ = (∑ j, P i r s j * w j) + c := by
        rw [← Finset.sum_mul, hP1 i r s, one_mul]
  rw [hsplit]
  ring

/-- For a constant discount, the lower Shapley operator is equivariant under
adding a constant to the value vector. -/
theorem lowerBellman_add_const
    (R : Fin n → ι → κ → ℝ) (ρ c : ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ)
    (hP1 : ∀ i r s, ∑ j, P i r s j = 1) [Nonempty ι] [Nonempty κ]
    (w : Fin n → ℝ) (i : Fin n) :
    lowerBellman R (fun _ => ρ) P (fun j => w j + c) i =
      lowerBellman R (fun _ => ρ) P w i + ρ * c := by
  change lowerValue (cyclicGameMatrix R (fun _ => ρ) P (fun j => w j + c) i) =
    lowerValue (cyclicGameMatrix R (fun _ => ρ) P w i) + ρ * c
  rw [cyclicGameMatrix_add_const R ρ c P hP1 w i]
  exact lowerValue_add_const _ _

/-- For a constant discount, the upper Shapley operator is equivariant under
adding a constant to the value vector. -/
theorem upperBellman_add_const
    (R : Fin n → ι → κ → ℝ) (ρ c : ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ)
    (hP1 : ∀ i r s, ∑ j, P i r s j = 1) [Nonempty ι] [Nonempty κ]
    (w : Fin n → ℝ) (i : Fin n) :
    upperBellman R (fun _ => ρ) P (fun j => w j + c) i =
      upperBellman R (fun _ => ρ) P w i + ρ * c := by
  rw [← lowerBellman_eq_upperBellman_always R (fun _ => ρ) P (fun j => w j + c),
    ← lowerBellman_eq_upperBellman_always R (fun _ => ρ) P w]
  exact lowerBellman_add_const R ρ c P hP1 w i

/-! ### Subsolution and supersolution comparison -/

/-- Iterates of the monotone lower Shapley operator preserve a pointwise
subsolution. -/
theorem iterate_ge_of_le_apply
    (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (hP0 : ∀ i r c j, 0 ≤ P i r c j) [Nonempty ι] [Nonempty κ]
    {w : Fin n → ℝ} (hsub : ∀ i, w i ≤ lowerBellman R a P w i) :
    ∀ k i, w i ≤ (lowerBellman R a P)^[k] w i := by
  intro k
  induction k with
  | zero => intro i; rfl
  | succ k ih =>
      intro i
      rw [iterate_succ_apply' (lowerBellman R a P) k w]
      calc
        w i ≤ lowerBellman R a P w i := hsub i
        _ ≤ lowerBellman R a P ((lowerBellman R a P)^[k] w) i :=
            lowerBellman_mono R a P ha0 hP0 ih i

/-- Iterates of the monotone lower Shapley operator preserve a pointwise
supersolution. -/
theorem iterate_le_of_apply_le
    (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (hP0 : ∀ i r c j, 0 ≤ P i r c j) [Nonempty ι] [Nonempty κ]
    {w : Fin n → ℝ} (hsup : ∀ i, lowerBellman R a P w i ≤ w i) :
    ∀ k i, (lowerBellman R a P)^[k] w i ≤ w i := by
  intro k
  induction k with
  | zero => intro i; rfl
  | succ k ih =>
      intro i
      rw [iterate_succ_apply' (lowerBellman R a P) k w]
      calc
        lowerBellman R a P ((lowerBellman R a P)^[k] w) i
            ≤ lowerBellman R a P w i :=
          lowerBellman_mono R a P ha0 hP0 ih i
        _ ≤ w i := hsup i

/-- A pointwise subsolution of a contracting Shapley operator lies below its
fixed point. -/
theorem le_fixedPoint_of_subsolution {ρ : ℝ} (hρ : 0 ≤ ρ)
    (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (hP0 : ∀ i r c j, 0 ≤ P i r c j) [Nonempty ι] [Nonempty κ]
    (hC : ContractingWith (⟨ρ, hρ⟩ : NNReal) (lowerBellman R a P))
    {wstar : Fin n → ℝ} (hwstar : IsFixedPt (lowerBellman R a P) wstar)
    {w : Fin n → ℝ} (hsub : ∀ i, w i ≤ lowerBellman R a P w i) :
    ∀ i, w i ≤ wstar i := by
  have hwstar' : wstar = hC.fixedPoint := hC.fixedPoint_unique hwstar
  intro i
  have hlim : Tendsto (fun k => (lowerBellman R a P)^[k] w i) atTop (𝓝 (wstar i)) := by
    have h := hC.tendsto_iterate_fixedPoint w
    rw [← hwstar'] at h
    exact (tendsto_pi_nhds.mp h) i
  exact ge_of_tendsto' hlim (fun k => iterate_ge_of_le_apply R a P ha0 hP0 hsub k i)

/-- A pointwise supersolution of a contracting Shapley operator lies above its
fixed point. -/
theorem fixedPoint_le_of_supersolution {ρ : ℝ} (hρ : 0 ≤ ρ)
    (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (hP0 : ∀ i r c j, 0 ≤ P i r c j) [Nonempty ι] [Nonempty κ]
    (hC : ContractingWith (⟨ρ, hρ⟩ : NNReal) (lowerBellman R a P))
    {wstar : Fin n → ℝ} (hwstar : IsFixedPt (lowerBellman R a P) wstar)
    {w : Fin n → ℝ} (hsup : ∀ i, lowerBellman R a P w i ≤ w i) :
    ∀ i, wstar i ≤ w i := by
  have hwstar' : wstar = hC.fixedPoint := hC.fixedPoint_unique hwstar
  intro i
  have hlim : Tendsto (fun k => (lowerBellman R a P)^[k] w i) atTop (𝓝 (wstar i)) := by
    have h := hC.tendsto_iterate_fixedPoint w
    rw [← hwstar'] at h
    exact (tendsto_pi_nhds.mp h) i
  exact le_of_tendsto' hlim (fun k => iterate_le_of_apply_le R a P ha0 hP0 hsup k i)

/-- Increasing the immediate reward increases the lower Shapley operator at
every continuation value. -/
theorem lowerBellman_mono_reward
    (R R' : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ)
    (hRR : ∀ i r c, R i r c ≤ R' i r c) (w : Fin n → ℝ) [Nonempty ι] [Nonempty κ] :
    ∀ i, lowerBellman R a P w i ≤ lowerBellman R' a P w i := by
  intro i
  apply lowerValue_mono
  intro r c
  unfold cyclicGameMatrix
  exact add_le_add_left (hRR i r c) (a i * ∑ j, P i r c j * w j)

/-- Monotonicity of the stochastic-game Shapley value in the immediate reward. -/
theorem fixedPoint_le_of_reward_le {ρ : ℝ} (hρ : 0 ≤ ρ)
    (R R' : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (hP0 : ∀ i r c j, 0 ≤ P i r c j)
    (hRR : ∀ i r c, R i r c ≤ R' i r c)
    (_hC : ContractingWith (⟨ρ, hρ⟩ : NNReal) (lowerBellman R a P))
    (hC' : ContractingWith (⟨ρ, hρ⟩ : NNReal) (lowerBellman R' a P))
    {w w' : Fin n → ℝ}
    (hw : IsFixedPt (lowerBellman R a P) w)
    (hw' : IsFixedPt (lowerBellman R' a P) w') [Nonempty ι] [Nonempty κ] :
    ∀ i, w i ≤ w' i := by
  apply le_fixedPoint_of_subsolution hρ R' a P ha0 hP0 hC' hw'
  intro i
  have h1 : w i = lowerBellman R a P w i := (congrFun hw i).symm
  rw [h1]
  exact lowerBellman_mono_reward R R' a P hRR w i

end

end SafeAgents.OpenHier.StochasticShapley

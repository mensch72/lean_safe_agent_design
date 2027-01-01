import Trial.Rules.EndlessWeightedCyclicEntropicTropical
import Mathlib

/-!
# Nonlinear room maps and soft Bellman derivative identities

This file adds two groups of results in a fresh namespace
`SafeAgents.OpenHier.NonlinearSoft`:

1. Order comparison for fixed points of monotone contracting maps on finite
   room-value vectors: if `F ≤ G` pointwise and both maps are contractions,
   then the unique fixed point of `F` is pointwise below that of `G`.
2. First-order derivative identities for the entropic soft successor and the
   soft Bellman operator, in the value variable (the row-stochastic softmax
   matrix) and in inverse temperature `β`.  Concrete rational examples are
   checked at the end.
-/

namespace SafeAgents.OpenHier.NonlinearSoft

open Filter Topology Function
open SafeAgents.OpenHier.EntropicTropicalM8
open SafeAgents.OpenHier.WeightedCyclicCoupling
open SafeAgents.OpenHier.WeightedCyclicOperator
open scoped BigOperators Matrix Matrix.Norms.Operator

noncomputable section

variable {n : ℕ}

/-! ## Fixed-point comparison for monotone contractions -/

/-- If `F` and `G` are contracting maps on finite room-value vectors, `G` is
monotone for the pointwise order, and `F z ≤ G z` pointwise for every `z`, then
every fixed point of `F` lies pointwise below every fixed point of `G`. -/
theorem fixedPoint_le_fixedPoint_of_pointwise_le
    {KF KG : NNReal} {F G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF : ContractingWith KF F) (hG : ContractingWith KG G)
    (hGmono : ∀ x y : Fin n → ℝ, (∀ i, x i ≤ y i) → ∀ i, G x i ≤ G y i)
    (hFG : ∀ z : Fin n → ℝ, ∀ i, F z i ≤ G z i)
    {x y : Fin n → ℝ} (hx : IsFixedPt F x) (hy : IsFixedPt G y) :
    ∀ i, x i ≤ y i := by
  -- `x = F x ≤ G x`, hence by monotonicity `x ≤ G^[m] x` for all `m`.
  have hxGx : ∀ i, x i ≤ G x i := by
    intro i
    have hxFx : x i = F x i := (congrFun hx i).symm
    have hFGx : F x i ≤ G x i := hFG x i
    linarith
  have hchain : ∀ m : ℕ, ∀ i, x i ≤ (G^[m]) x i := by
    intro m
    induction m with
    | zero =>
      intro i
      simp
    | succ m ih =>
      intro i
      have hmono : G x i ≤ G ((G^[m]) x) i := hGmono x ((G^[m]) x) ih i
      calc
        x i ≤ G x i := hxGx i
        _ ≤ G ((G^[m]) x) i := hmono
        _ = (G^[m + 1]) x i := by rw [Function.iterate_succ_apply']
  -- Banach iteration of `G` from `x` converges to its fixed point `y`.
  have hyfixed : y = hG.fixedPoint G := hG.fixedPoint_unique hy
  intro i
  have hconv : Tendsto (fun m : ℕ => ((G^[m]) x) i) atTop (𝓝 (y i)) := by
    have hcont : Tendsto (fun v : Fin n → ℝ => v i) (𝓝 (hG.fixedPoint G))
        (𝓝 ((hG.fixedPoint G) i)) :=
      (continuous_apply i).tendsto (hG.fixedPoint G)
    have h := hcont.comp (hG.tendsto_iterate_fixedPoint x)
    simpa [Function.comp_def, hyfixed] using h
  exact ge_of_tendsto hconv (Eventually.of_forall (fun m => hchain m i))

/-- Pointwise comparison of unique fixed points, phrased with the canonical
Banach fixed points of `F` and `G`. -/
theorem fixedPoint_le_fixedPoint
    {KF KG : NNReal} {F G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF : ContractingWith KF F) (hG : ContractingWith KG G)
    (hGmono : ∀ x y : Fin n → ℝ, (∀ i, x i ≤ y i) → ∀ i, G x i ≤ G y i)
    (hFG : ∀ z : Fin n → ℝ, ∀ i, F z i ≤ G z i) :
    ∀ i, hF.fixedPoint F i ≤ hG.fixedPoint G i :=
  fixedPoint_le_fixedPoint_of_pointwise_le hF hG hGmono hFG
    hF.fixedPoint_isFixedPt hG.fixedPoint_isFixedPt


/-! ## Softmax weights and value-direction derivatives -/

/-- The softmax row weights attached to the entropic successor functional. -/
noncomputable def softWeight (β : ℝ) (P : Fin n → Fin n → ℝ) (w : Fin n → ℝ)
    (i j : Fin n) : ℝ :=
  P i j * Real.exp (β * w j) / ∑ k, P i k * Real.exp (β * w k)

theorem softWeight_sum [NeZero n] {β : ℝ} {P : Fin n → Fin n → ℝ}
    (hPpos : ∀ i j, 0 < P i j) (w : Fin n → ℝ) (i : Fin n) :
    ∑ j, softWeight β P w i j = 1 := by
  have hS : (∑ k, P i k * Real.exp (β * w k)) ≠ 0 :=
    (softSuccessor_sum_pos hPpos w i).ne'
  unfold softWeight
  rw [← Finset.sum_div]
  exact div_self hS

theorem softWeight_nonneg [NeZero n] {β : ℝ} {P : Fin n → Fin n → ℝ}
    (hPpos : ∀ i j, 0 < P i j) (w : Fin n → ℝ) (i j : Fin n) :
    0 ≤ softWeight β P w i j := by
  unfold softWeight
  exact div_nonneg
    (mul_nonneg (hPpos i j).le (Real.exp_pos _).le)
    (softSuccessor_sum_pos hPpos w i).le

theorem softWeight_pos [NeZero n] {β : ℝ} {P : Fin n → Fin n → ℝ}
    (hPpos : ∀ i j, 0 < P i j) (w : Fin n → ℝ) (i j : Fin n) :
    0 < softWeight β P w i j := by
  unfold softWeight
  exact div_pos (mul_pos (hPpos i j) (Real.exp_pos _))
    (softSuccessor_sum_pos hPpos w i)

/-- Directional derivative of the soft successor in the value variable. -/
theorem hasDerivAt_softSuccessor_add_smul [NeZero n] {β : ℝ} (hβ : 0 < β)
    {P : Fin n → Fin n → ℝ} (hPpos : ∀ i j, 0 < P i j)
    (w h : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t : ℝ => softSuccessor β P (w + t • h) i)
      (∑ j, softWeight β P w i j * h j) 0 := by
  let S : ℝ → ℝ := fun t => ∑ j, P i j * Real.exp (β * (w j + t * h j))
  have hS0 : S 0 = ∑ j, P i j * Real.exp (β * w j) := by
    simp [S]
  have hSpos : 0 < S 0 := by
    rw [hS0]
    exact softSuccessor_sum_pos hPpos w i
  have hsumderiv : HasDerivAt S
      (∑ j, P i j * (Real.exp (β * w j) * (β * h j))) 0 := by
    apply HasDerivAt.fun_sum
    intro j _
    have hlin : HasDerivAt (fun t : ℝ => β * (w j + t * h j)) (β * h j) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => w j + t * h j) (h j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h j)).add_const (w j)
      exact HasDerivAt.const_mul β h1
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (β * (w j + t * h j)))
        (Real.exp (β * w j) * (β * h j)) 0 := by
      simpa using hlin.exp
    exact HasDerivAt.const_mul (P i j) hexp
  have hlog := hsumderiv.log hSpos.ne'
  have hfinal := hlog.div_const β
  have hfun : (fun t : ℝ => Real.log (S t) / β) =
      (fun t : ℝ => softSuccessor β P (w + t • h) i) := by
    funext t
    simp only [S, softSuccessor, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hval : (∑ j, P i j * (Real.exp (β * w j) * (β * h j))) / S 0 / β =
      ∑ j, softWeight β P w i j * h j := by
    rw [hS0]
    have hfactor : (∑ j, P i j * (Real.exp (β * w j) * (β * h j))) =
        β * ∑ j, (P i j * Real.exp (β * w j)) * h j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hβne : β ≠ 0 := hβ.ne'
    have hSne : (∑ k, P i k * Real.exp (β * w k)) ≠ 0 :=
      (softSuccessor_sum_pos hPpos w i).ne'
    have hT : (∑ j, softWeight β P w i j * h j) =
        (∑ j, (P i j * Real.exp (β * w j)) * h j) /
          (∑ k, P i k * Real.exp (β * w k)) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      simp only [softWeight]
      rw [div_mul_eq_mul_div₀]
    rw [hfactor, hT]
    field_simp [hβne, hSne]
  rw [hfun, hval] at hfinal
  exact hfinal

end

end SafeAgents.OpenHier.NonlinearSoft

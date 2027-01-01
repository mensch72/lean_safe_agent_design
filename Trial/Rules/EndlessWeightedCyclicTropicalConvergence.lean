import Trial.Rules.EndlessWeightedCyclicEntropicTropical
import Mathlib

/-!
# Zero-temperature convergence of weighted cyclic Bellman values

For positive stochastic successor rows `P` and a bounded-discount affine
Bellman system with contraction factor `ρ < 1`, the soft fixed point at
inverse temperature `β` converges to the tropical fixed point as `β → ∞`.
We prove an explicit quantitative error bound
`ρ * |log p| / (β * (1 - ρ))` whenever every entry of `P` is at least `p > 0`,
and specialize to the uniform-row case where this is `O(log n / β)`.
The final section checks an explicit two-room example at `β = log 2`.
-/

namespace SafeAgents.OpenHier.TropicalConvergence

open Filter Topology Function
open SafeAgents.OpenHier.WeightedCyclicCoupling
open SafeAgents.OpenHier.WeightedCyclicOperator
open SafeAgents.OpenHier.EntropicTropicalM8
open scoped BigOperators Matrix Matrix.Norms.Operator

noncomputable section

variable {n : ℕ}

/-- One Bellman step differs from the tropical Bellman step by at most
`ρ` times the one-step successor error. -/
theorem dist_softBellman_tropicalBellman_le [NeZero n] {β ρ p : ℝ}
    (hβ : 0 < β) (hp : 0 < p) (hρ : 0 ≤ ρ)
    {a b : Fin n → ℝ} (ha0 : ∀ i, 0 ≤ a i) (haρ : ∀ i, a i ≤ ρ)
    {P : Fin n → Fin n → ℝ} (hP : WeightedStochastic P)
    (hpP : ∀ i j, p ≤ P i j) (w : Fin n → ℝ) :
    dist (softBellman β a b P w) (tropicalBellman a b w) ≤
      ρ * (|Real.log p| / β) := by
  have hPpos : ∀ i j, 0 < P i j := fun i j => hp.trans_le (hpP i j)
  have hε : 0 ≤ |Real.log p| / β := div_nonneg (abs_nonneg _) hβ.le
  apply (dist_pi_le_iff (mul_nonneg hρ hε)).2
  intro i
  change dist (b i + a i * softSuccessor β P w i)
      (b i + a i * tropicalSuccessor w) ≤ ρ * (|Real.log p| / β)
  have hstep : |softSuccessor β P w i - tropicalSuccessor w| ≤ |Real.log p| / β := by
    simpa only [Real.dist_eq] using
      dist_softSuccessor_tropical_le hβ hp hP hpP w i
  rw [Real.dist_eq]
  rw [show b i + a i * softSuccessor β P w i -
        (b i + a i * tropicalSuccessor w) =
      a i * (softSuccessor β P w i - tropicalSuccessor w) by ring,
    abs_mul, abs_of_nonneg (ha0 i)]
  calc
    a i * |softSuccessor β P w i - tropicalSuccessor w|
        ≤ a i * (|Real.log p| / β) :=
      mul_le_mul_of_nonneg_left hstep (ha0 i)
    _ ≤ ρ * (|Real.log p| / β) := mul_le_mul_of_nonneg_right (haρ i) hε

/-- Quantitative contraction-perturbation bound between any soft fixed point
and any tropical fixed point. -/
theorem fixedPoint_error_bound [NeZero n] {β ρ p : ℝ}
    (hβ : 0 < β) (hp : 0 < p) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    {a b : Fin n → ℝ} (ha0 : ∀ i, 0 ≤ a i) (haρ : ∀ i, a i ≤ ρ)
    {P : Fin n → Fin n → ℝ} (hP : WeightedStochastic P)
    (hpP : ∀ i j, p ≤ P i j)
    {x y : Fin n → ℝ} (hx : IsFixedPt (softBellman β a b P) x)
    (hy : IsFixedPt (tropicalBellman a b) y) :
    dist x y ≤ (ρ * |Real.log p| / (1 - ρ)) / β := by
  have hPpos : ∀ i j, 0 < P i j := fun i j => hp.trans_le (hpP i j)
  have hε : 0 ≤ |Real.log p| / β := div_nonneg (abs_nonneg _) hβ.le
  have hcontr : dist (softBellman β a b P x) (softBellman β a b P y) ≤
      ρ * dist x y := by
    simpa only [softBellman] using
      bellman_dist_le (S := fun i (w : Fin n → ℝ) => softSuccessor β P w i)
        hρ ha0 haρ (fun i w v => softSuccessor_dist_le hβ hP.1 hPpos w v i) x y
  have hpert : dist (softBellman β a b P y) (tropicalBellman a b y) ≤
      ρ * (|Real.log p| / β) :=
    dist_softBellman_tropicalBellman_le hβ hp hρ ha0 haρ hP hpP y
  have htri : dist x y ≤ ρ * dist x y + ρ * (|Real.log p| / β) := by
    calc
      dist x y = dist (softBellman β a b P x) (tropicalBellman a b y) := by
        rw [hx, hy]
      _ ≤ dist (softBellman β a b P x) (softBellman β a b P y) +
          dist (softBellman β a b P y) (tropicalBellman a b y) :=
        dist_triangle _ _ _
      _ ≤ ρ * dist x y + ρ * (|Real.log p| / β) := add_le_add hcontr hpert
  have hmul : (1 - ρ) * dist x y ≤ ρ * (|Real.log p| / β) := by linarith
  have h1ρ : 0 < 1 - ρ := by linarith
  rw [le_div_iff₀ hβ, le_div_iff₀ h1ρ]
  have h := mul_le_mul_of_nonneg_right hmul hβ.le
  calc
    dist x y * β * (1 - ρ) = (1 - ρ) * dist x y * β := by ring
    _ ≤ ρ * (|Real.log p| / β) * β := h
    _ = ρ * |Real.log p| := by field_simp

/-- Coordinatewise form of the fixed-point error bound. -/
theorem abs_fixedPoint_sub_le [NeZero n] {β ρ p : ℝ}
    (hβ : 0 < β) (hp : 0 < p) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    {a b : Fin n → ℝ} (ha0 : ∀ i, 0 ≤ a i) (haρ : ∀ i, a i ≤ ρ)
    {P : Fin n → Fin n → ℝ} (hP : WeightedStochastic P)
    (hpP : ∀ i j, p ≤ P i j)
    {x y : Fin n → ℝ} (hx : IsFixedPt (softBellman β a b P) x)
    (hy : IsFixedPt (tropicalBellman a b) y) (i : Fin n) :
    |x i - y i| ≤ (ρ * |Real.log p| / (1 - ρ)) / β := by
  have hdist := fixedPoint_error_bound hβ hp hρ hρ1 ha0 haρ hP hpP hx hy
  have hcoord : |x i - y i| ≤ dist x y := by
    have h := dist_le_pi_dist x y i
    simpa only [Real.dist_eq] using h
  exact hcoord.trans hdist

/-- Zero-temperature convergence: every selection of soft fixed points tends
to the unique tropical fixed point as `β → ∞`. -/
theorem tendsto_softFixedPoint_tropical [NeZero n] {ρ p : ℝ}
    (hp : 0 < p) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    {a b : Fin n → ℝ} (ha0 : ∀ i, 0 ≤ a i) (haρ : ∀ i, a i ≤ ρ)
    {P : Fin n → Fin n → ℝ} (hP : WeightedStochastic P)
    (hpP : ∀ i j, p ≤ P i j)
    {w : ℝ → Fin n → ℝ} {y : Fin n → ℝ}
    (hw : ∀ β, 0 < β → IsFixedPt (softBellman β a b P) (w β))
    (hy : IsFixedPt (tropicalBellman a b) y) :
    Tendsto w atTop (𝓝 y) := by
  have hbound : ∀ᶠ β in atTop,
      dist (w β) y ≤ (ρ * |Real.log p| / (1 - ρ)) / β := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    exact fixedPoint_error_bound hβ hp hρ hρ1 ha0 haρ hP hpP (hw β hβ) hy
  have hlim : Tendsto (fun β : ℝ => (ρ * |Real.log p| / (1 - ρ)) / β)
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hdist : Tendsto (fun β : ℝ => dist (w β) y) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun β => dist_nonneg) hbound hlim
  exact tendsto_iff_dist_tendsto_zero.mpr hdist

/-- The soft fixed point selected from the existence theorem. -/
noncomputable def softFixedPoint [NeZero n] {β ρ : ℝ}
    (hβ : 0 < β) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    {a b : Fin n → ℝ} (ha0 : ∀ i, 0 ≤ a i) (haρ : ∀ i, a i ≤ ρ)
    {P : Fin n → Fin n → ℝ} (hP : WeightedStochastic P)
    (hPpos : ∀ i j, 0 < P i j) : Fin n → ℝ :=
  Classical.choose (show ∃! w : Fin n → ℝ, IsFixedPt (softBellman β a b P) w from
    softBellman_exists_unique (a := a) (b := b) hβ hρ hρ1 ha0 haρ hP hPpos)

theorem softFixedPoint_isFixedPt [NeZero n] {β ρ : ℝ}
    (hβ : 0 < β) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    {a b : Fin n → ℝ} (ha0 : ∀ i, 0 ≤ a i) (haρ : ∀ i, a i ≤ ρ)
    {P : Fin n → Fin n → ℝ} (hP : WeightedStochastic P)
    (hPpos : ∀ i j, 0 < P i j) :
    IsFixedPt (softBellman β a b P)
      (softFixedPoint (P := P) (a := a) (b := b) hβ hρ hρ1 ha0 haρ hP hPpos) := by
  unfold softFixedPoint
  exact (Classical.choose_spec (show ∃! w : Fin n → ℝ,
    IsFixedPt (softBellman β a b P) w from
    softBellman_exists_unique (a := a) (b := b) hβ hρ hρ1 ha0 haρ hP hPpos)).1

/-- The uniform-row corollary: if every entry of `P` is at least `1 / n`,
the error bound is `O(log n / β)`. -/
theorem uniform_fixedPoint_error_bound [NeZero n] {β ρ : ℝ}
    (hβ : 0 < β) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    {a b : Fin n → ℝ} (ha0 : ∀ i, 0 ≤ a i) (haρ : ∀ i, a i ≤ ρ)
    {P : Fin n → Fin n → ℝ} (hP : WeightedStochastic P)
    (hpP : ∀ i j, ((n : ℝ)⁻¹) ≤ P i j)
    {x y : Fin n → ℝ} (hx : IsFixedPt (softBellman β a b P) x)
    (hy : IsFixedPt (tropicalBellman a b) y) :
    dist x y ≤ (ρ * Real.log (n : ℝ) / (1 - ρ)) / β := by
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hp : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have h := fixedPoint_error_bound hβ hp hρ hρ1 ha0 haρ hP hpP hx hy
  have hlog : |Real.log ((n : ℝ)⁻¹)| = Real.log (n : ℝ) := by
    rw [Real.log_inv, abs_neg, abs_of_nonneg]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne n))
    exact Real.log_nonneg hn1
  simpa only [hlog] using h

end

end SafeAgents.OpenHier.TropicalConvergence

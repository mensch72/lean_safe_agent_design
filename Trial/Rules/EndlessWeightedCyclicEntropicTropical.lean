import Trial.Rules.EndlessWeightedCyclicOperator
import Mathlib

/-!
# Entropic and tropical Bellman operators for weighted cyclic rooms

The soft successor functional is the normalized weighted log-sum-exp
`log (∑ j, P i j * exp (β * w j)) / β`.  For positive inverse temperature it
interpolates between the weighted successor average and the maximum over the
successor support.  This file proves its tropical bounds, sup-norm contraction,
and an explicit fixed-point error estimate as `β → ∞`.
-/

namespace SafeAgents.OpenHier.EntropicTropicalM8

open Filter Topology Function
open SafeAgents.OpenHier.WeightedCyclicCoupling
open SafeAgents.OpenHier.WeightedCyclicOperator
open scoped BigOperators Matrix Matrix.Norms.Operator

noncomputable section

variable {n : ℕ}

/-- The normalized weighted log-sum-exp successor functional. -/
noncomputable def softSuccessor (β : ℝ) (P : Fin n → Fin n → ℝ)
    (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.log (∑ j, P i j * Real.exp (β * w j)) / β

theorem softSuccessor_sum_pos [NeZero n] {β : ℝ} {P : Fin n → Fin n → ℝ}
    (hPpos : ∀ i j, 0 < P i j) (w : Fin n → ℝ) (i : Fin n) :
    0 < ∑ j, P i j * Real.exp (β * w j) := by
  exact Finset.sum_pos (fun j _ => mul_pos (hPpos i j) (Real.exp_pos _))
    Finset.univ_nonempty

/-- A common additive shift passes exactly through the soft successor. -/
theorem softSuccessor_add_const [NeZero n] {β : ℝ} {P : Fin n → Fin n → ℝ}
    (hβ : β ≠ 0) (hPpos : ∀ i j, 0 < P i j) (w : Fin n → ℝ) (c : ℝ) (i : Fin n) :
    softSuccessor β P (fun j => w j + c) i = softSuccessor β P w i + c := by
  have hsum : 0 < ∑ j, P i j * Real.exp (β * w j) :=
    softSuccessor_sum_pos hPpos w i
  have hfactor : (∑ j, P i j * Real.exp (β * (w j + c))) =
      Real.exp (β * c) * ∑ j, P i j * Real.exp (β * w j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    calc
      P i j * Real.exp (β * (w j + c)) =
          P i j * (Real.exp (β * c) * Real.exp (β * w j)) := by
            rw [show β * (w j + c) = β * c + β * w j by ring, Real.exp_add]
      _ = Real.exp (β * c) * (P i j * Real.exp (β * w j)) := by ring
  unfold softSuccessor
  rw [hfactor, Real.log_mul (Real.exp_ne_zero _) hsum.ne', Real.log_exp]
  field_simp [hβ]
  ring

/-- The soft successor is monotone in the continuation values. -/
theorem softSuccessor_mono [NeZero n] {β : ℝ} (hβ : 0 < β)
    {P : Fin n → Fin n → ℝ} (hPnonneg : ∀ i j, 0 ≤ P i j)
    (hPpos : ∀ i j, 0 < P i j) {w v : Fin n → ℝ}
    (hwv : ∀ j, w j ≤ v j) (i : Fin n) :
    softSuccessor β P w i ≤ softSuccessor β P v i := by
  have hsumw : 0 < ∑ j, P i j * Real.exp (β * w j) :=
    softSuccessor_sum_pos hPpos w i
  have hsum : (∑ j, P i j * Real.exp (β * w j)) ≤
      ∑ j, P i j * Real.exp (β * v j) := by
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hwv j) hβ.le)) (hPnonneg i j)
  have hlog := Real.log_le_log hsumw hsum
  exact (div_le_div_iff_of_pos_right hβ).2 hlog

/-- The normalized soft successor is nonexpansive for the finite sup metric. -/
theorem softSuccessor_dist_le [NeZero n] {β : ℝ} (hβ : 0 < β)
    {P : Fin n → Fin n → ℝ} (hPnonneg : ∀ i j, 0 ≤ P i j)
    (hPpos : ∀ i j, 0 < P i j) (w v : Fin n → ℝ) (i : Fin n) :
    dist (softSuccessor β P w i) (softSuccessor β P v i) ≤ dist w v := by
  have hwv (j : Fin n) : w j ≤ v j + dist w v := by
    have h := dist_le_pi_dist w v j
    rw [Real.dist_eq] at h
    linarith [le_abs_self (w j - v j)]
  have hvw (j : Fin n) : v j ≤ w j + dist w v := by
    have h := dist_le_pi_dist w v j
    rw [Real.dist_eq] at h
    linarith [neg_abs_le (w j - v j)]
  have h₁ := softSuccessor_mono hβ hPnonneg hPpos hwv i
  rw [softSuccessor_add_const hβ.ne' hPpos v (dist w v) i] at h₁
  have h₂ := softSuccessor_mono hβ hPnonneg hPpos hvw i
  rw [softSuccessor_add_const hβ.ne' hPpos w (dist w v) i] at h₂
  rw [Real.dist_eq]
  apply abs_le.mpr
  constructor <;> linarith

/-- The tropical successor maximum over a nonempty finite room. -/
noncomputable def tropicalSuccessor [NeZero n] (w : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty w

theorem le_tropicalSuccessor [NeZero n] (w : Fin n → ℝ) (j : Fin n) :
    w j ≤ tropicalSuccessor w := by
  exact Finset.le_sup' w (Finset.mem_univ j)

theorem tropicalSuccessor_le [NeZero n] {w : Fin n → ℝ} {c : ℝ}
    (h : ∀ j, w j ≤ c) : tropicalSuccessor w ≤ c := by
  exact Finset.sup'_le Finset.univ_nonempty w (fun j _ => h j)

/-- Normalization makes the soft successor lie below the tropical maximum. -/
theorem softSuccessor_le_tropical [NeZero n] {β : ℝ} (hβ : 0 < β)
    {P : Fin n → Fin n → ℝ} (hPnonneg : ∀ i j, 0 ≤ P i j)
    (hPsum : ∀ i, ∑ j, P i j = 1) (hPpos : ∀ i j, 0 < P i j)
    (w : Fin n → ℝ) (i : Fin n) :
    softSuccessor β P w i ≤ tropicalSuccessor w := by
  have hsumpos : 0 < ∑ j, P i j * Real.exp (β * w j) :=
    softSuccessor_sum_pos hPpos w i
  have hsum : (∑ j, P i j * Real.exp (β * w j)) ≤
      Real.exp (β * tropicalSuccessor w) := by
    calc
      (∑ j, P i j * Real.exp (β * w j)) ≤
          ∑ j, P i j * Real.exp (β * tropicalSuccessor w) := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (le_tropicalSuccessor w j) hβ.le)) (hPnonneg i j)
      _ = (∑ j, P i j) * Real.exp (β * tropicalSuccessor w) := by
        rw [Finset.sum_mul]
      _ = Real.exp (β * tropicalSuccessor w) := by rw [hPsum i, one_mul]
  rw [softSuccessor, div_le_iff₀ hβ]
  calc
    Real.log (∑ j, P i j * Real.exp (β * w j)) ≤
        Real.log (Real.exp (β * tropicalSuccessor w)) :=
      Real.log_le_log hsumpos hsum
    _ = tropicalSuccessor w * β := by rw [Real.log_exp]; ring

/-- A uniform positive lower bound on the row weights gives the other
tropical comparison bound. -/
theorem tropical_add_log_div_le_softSuccessor [NeZero n] {β p : ℝ}
    (hβ : 0 < β) (hp : 0 < p) {P : Fin n → Fin n → ℝ}
    (hpP : ∀ i j, p ≤ P i j) (w : Fin n → ℝ) (i : Fin n) :
    tropicalSuccessor w + Real.log p / β ≤ softSuccessor β P w i := by
  have hPpos : ∀ i j, 0 < P i j := fun i j => hp.trans_le (hpP i j)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset (Fin n))) Finset.univ_nonempty w
  have hsingle : P i j * Real.exp (β * w j) ≤
      ∑ k, P i k * Real.exp (β * w k) := by
    simpa using (Finset.single_le_sum (s := (Finset.univ : Finset (Fin n)))
      (f := fun k => P i k * Real.exp (β * w k))
      (fun k _ => (mul_pos (hPpos i k) (Real.exp_pos _)).le) (Finset.mem_univ j))
  have hp_le : p * Real.exp (β * tropicalSuccessor w) ≤
      P i j * Real.exp (β * w j) := by
    rw [← hj]
    exact mul_le_mul_of_nonneg_right (hpP i j) (Real.exp_pos _).le
  have hlog : Real.log (p * Real.exp (β * tropicalSuccessor w)) ≤
      Real.log (∑ k, P i k * Real.exp (β * w k)) :=
    Real.log_le_log (mul_pos hp (Real.exp_pos _)) (hp_le.trans hsingle)
  rw [Real.log_mul hp.ne' (Real.exp_ne_zero _), Real.log_exp] at hlog
  rw [softSuccessor, le_div_iff₀ hβ, add_mul, div_mul_cancel₀ _ hβ.ne']
  calc
    tropicalSuccessor w * β + Real.log p =
        Real.log p + β * tropicalSuccessor w := by ring
    _ ≤ Real.log (∑ k, P i k * Real.exp (β * w k)) := hlog

/-- The exact sup-metric error between one soft and tropical successor. -/
theorem dist_softSuccessor_tropical_le [NeZero n] {β p : ℝ}
    (hβ : 0 < β) (hp : 0 < p) {P : Fin n → Fin n → ℝ}
    (hP : WeightedStochastic P) (hpP : ∀ i j, p ≤ P i j)
    (w : Fin n → ℝ) (i : Fin n) :
    dist (softSuccessor β P w i) (tropicalSuccessor w) ≤ |Real.log p| / β := by
  have hPpos : ∀ i j, 0 < P i j := fun i j => hp.trans_le (hpP i j)
  have hlower := tropical_add_log_div_le_softSuccessor hβ hp hpP w i
  have hupper := softSuccessor_le_tropical hβ hP.1 hP.2 hPpos w i
  rw [Real.dist_eq]
  apply abs_le.mpr
  constructor
  · have hlog : -|Real.log p| ≤ Real.log p := neg_abs_le _
    have hdiv : -(|Real.log p| / β) ≤ Real.log p / β := by
      have h := (div_le_div_iff_of_pos_right hβ).2 hlog
      convert h using 1
      ring
    linarith
  · have hnonneg : 0 ≤ |Real.log p| / β := div_nonneg (abs_nonneg _) hβ.le
    linarith

/-- A discounted Bellman map built from an arbitrary successor functional. -/
noncomputable def bellman (a b : Fin n → ℝ)
    (S : Fin n → (Fin n → ℝ) → ℝ) (w : Fin n → ℝ) : Fin n → ℝ :=
  fun i => b i + a i * S i w

/-- The ordinary linear successor Bellman map. -/
noncomputable def affineBellman (a b : Fin n → ℝ) (P : Fin n → Fin n → ℝ)
    (w : Fin n → ℝ) : Fin n → ℝ :=
  bellman a b (fun i w => weightedOutside P w i) w

/-- The affine fixed-point equation is exactly the repository's discounted
harmonic equation for the discounted successor matrix. -/
theorem isFixedPt_affineBellman_iff_discountedHarmonic
    (a b : Fin n → ℝ) (P : Fin n → Fin n → ℝ) (w : Fin n → ℝ) :
    IsFixedPt (affineBellman a b P) w ↔
      DiscountedHarmonic (discountedSuccessor a P) b w := by
  have hmap : affineBellman a b P w = b + discountedSuccessor a P *ᵥ w := by
    funext i
    simp only [affineBellman, bellman, Pi.add_apply]
    rw [discountedSuccessor_mulVec]
  rw [discountedHarmonic_iff_eq_add]
  constructor
  · intro h
    have hfun : affineBellman a b P w = w := h
    rw [hmap] at hfun
    exact hfun.symm
  · intro h
    have hfun : b + discountedSuccessor a P *ᵥ w = w := h.symm
    rw [← hmap] at hfun
    exact hfun

/-- A common sup-norm estimate for all discounted Bellman maps whose
successor functional is nonexpansive. -/
theorem bellman_dist_le {ρ : ℝ} (hρ : 0 ≤ ρ) {a b : Fin n → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (haρ : ∀ i, a i ≤ ρ)
    {S : Fin n → (Fin n → ℝ) → ℝ}
    (hS : ∀ i w v, dist (S i w) (S i v) ≤ dist w v) (w v : Fin n → ℝ) :
    dist (bellman a b S w) (bellman a b S v) ≤ ρ * dist w v := by
  apply (dist_pi_le_iff (mul_nonneg hρ dist_nonneg)).2
  intro i
  change dist (b i + a i * S i w) (b i + a i * S i v) ≤ ρ * dist w v
  rw [Real.dist_eq]
  rw [show b i + a i * S i w - (b i + a i * S i v) =
    a i * (S i w - S i v) by ring, abs_mul, abs_of_nonneg (ha0 i)]
  calc
    a i * |S i w - S i v| ≤ a i * dist w v := by
      apply mul_le_mul_of_nonneg_left _ (ha0 i)
      simpa only [Real.dist_eq] using hS i w v
    _ ≤ ρ * dist w v := mul_le_mul_of_nonneg_right (haρ i) dist_nonneg

/-- The generic discounted Bellman map is a contraction when all discounts
are bounded by `ρ < 1`. -/
theorem bellmanContractingWith {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    {a b : Fin n → ℝ} (ha0 : ∀ i, 0 ≤ a i) (haρ : ∀ i, a i ≤ ρ)
    {S : Fin n → (Fin n → ℝ) → ℝ}
    (hS : ∀ i w v, dist (S i w) (S i v) ≤ dist w v) :
    ContractingWith (⟨ρ, hρ⟩ : NNReal) (bellman a b S) := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
  · exact_mod_cast hρ1
  · intro w v
    exact bellman_dist_le hρ ha0 haρ hS w v

/-- The tropical successor is nonexpansive in the sup metric. -/
theorem tropicalSuccessor_dist_le [NeZero n] (w v : Fin n → ℝ) :
    dist (tropicalSuccessor w) (tropicalSuccessor v) ≤ dist w v := by
  have hwv (j : Fin n) : w j ≤ tropicalSuccessor v + dist w v := by
    have h := dist_le_pi_dist w v j
    rw [Real.dist_eq] at h
    have hja : w j ≤ v j + dist w v := by
      linarith [le_abs_self (w j - v j)]
    linarith [le_tropicalSuccessor v j]
  have hvw (j : Fin n) : v j ≤ tropicalSuccessor w + dist w v := by
    have h := dist_le_pi_dist w v j
    rw [Real.dist_eq] at h
    have hja : v j ≤ w j + dist w v := by
      linarith [neg_abs_le (w j - v j)]
    linarith [le_tropicalSuccessor w j]
  have h₁ : tropicalSuccessor w ≤ tropicalSuccessor v + dist w v :=
    tropicalSuccessor_le hwv
  have h₂ : tropicalSuccessor v ≤ tropicalSuccessor w + dist w v :=
    tropicalSuccessor_le hvw
  rw [Real.dist_eq]
  apply abs_le.mpr
  constructor <;> linarith

/-- The entropic soft Bellman operator. -/
noncomputable def softBellman (β : ℝ) (a b : Fin n → ℝ)
    (P : Fin n → Fin n → ℝ) : (Fin n → ℝ) → (Fin n → ℝ) :=
  bellman a b (fun i w => softSuccessor β P w i)

/-- The zero-temperature, max-plus Bellman operator. -/
noncomputable def tropicalBellman [NeZero n] (a b : Fin n → ℝ) :
    (Fin n → ℝ) → (Fin n → ℝ) :=
  bellman a b (fun _ w => tropicalSuccessor w)

theorem softBellmanContractingWith [NeZero n] {β ρ : ℝ}
    (hβ : 0 < β) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) {a b : Fin n → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (haρ : ∀ i, a i ≤ ρ) {P : Fin n → Fin n → ℝ}
    (hP : WeightedStochastic P) (hPpos : ∀ i j, 0 < P i j) :
    ContractingWith (⟨ρ, hρ⟩ : NNReal) (softBellman β a b P) := by
  unfold softBellman
  apply bellmanContractingWith hρ hρ1 ha0 haρ
  intro i w v
  exact softSuccessor_dist_le hβ hP.1 hPpos w v i

theorem tropicalBellmanContractingWith [NeZero n] {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) {a b : Fin n → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (haρ : ∀ i, a i ≤ ρ) :
    ContractingWith (⟨ρ, hρ⟩ : NNReal) (tropicalBellman a b) := by
  unfold tropicalBellman
  apply bellmanContractingWith hρ hρ1 ha0 haρ
  intro i w v
  exact tropicalSuccessor_dist_le w v

/-- Existence and uniqueness of the soft value for positive `β`. -/
theorem softBellman_exists_unique [NeZero n] {β ρ : ℝ}
    (hβ : 0 < β) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) {a b : Fin n → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (haρ : ∀ i, a i ≤ ρ) {P : Fin n → Fin n → ℝ}
    (hP : WeightedStochastic P) (hPpos : ∀ i j, 0 < P i j) :
    ∃! w, IsFixedPt (softBellman β a b P) w := by
  let hcontract := softBellmanContractingWith (b := b) hβ hρ hρ1 ha0 haρ hP hPpos
  refine ⟨ContractingWith.fixedPoint _ hcontract, hcontract.fixedPoint_isFixedPt, ?_⟩
  intro w hw
  exact hcontract.fixedPoint_unique hw

/-- Existence and uniqueness of the tropical value. -/
theorem tropicalBellman_exists_unique [NeZero n] {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) {a b : Fin n → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (haρ : ∀ i, a i ≤ ρ) :
    ∃! w, IsFixedPt (tropicalBellman a b) w := by
  let hcontract := tropicalBellmanContractingWith (b := b) hρ hρ1 ha0 haρ
  refine ⟨ContractingWith.fixedPoint _ hcontract, hcontract.fixedPoint_isFixedPt, ?_⟩
  intro w hw
  exact hcontract.fixedPoint_unique hw

end

end SafeAgents.OpenHier.EntropicTropicalM8

import Trial.Rules.EndlessWeightedCyclicEntropicTropical
import Mathlib

/-!
# Variational and comparative statics for soft cyclic Bellman values

This module uses the repository's normalized weighted log-sum-exp successor.
The residual energy is a variational certificate for the soft fixed point; no
symmetry assumption on the Bellman Jacobian is needed for that certificate.
We also prove the general monotonicity in inverse temperature by the weighted
power-mean inequality.
-/

namespace SafeAgents.OpenHier.SoftVariationalM7

open Filter Topology Function
open SafeAgents.OpenHier.WeightedCyclicCoupling
open SafeAgents.OpenHier.EntropicTropicalM8
open scoped BigOperators

noncomputable section

variable {n : ℕ}

/-- The normalized soft successor is monotone in the inverse temperature.
This is the weighted power-mean inequality applied to `exp (β * w j)`. -/
theorem softSuccessor_mono_beta [NeZero n] {β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hβγ : β ≤ γ)
    {P : Fin n → Fin n → ℝ} (hP : WeightedStochastic P)
    (hPpos : ∀ i j, 0 < P i j) (w : Fin n → ℝ) (i : Fin n) :
    softSuccessor β P w i ≤ softSuccessor γ P w i := by
  let p : ℝ := γ / β
  have hp : 1 ≤ p := by
    dsimp [p]
    exact (le_div_iff₀ hβ).2 (by simpa using hβγ)
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let z : Fin n → ℝ := fun j => Real.exp (β * w j)
  have hz : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ z j := by
    intro j _
    exact (Real.exp_pos _).le
  have hmean := Real.arith_mean_le_rpow_mean (Finset.univ : Finset (Fin n))
    (P i) z (fun j _ => hP.1 i j) (hP.2 i) hz hp
  have hpow (j : Fin n) : z j ^ p = Real.exp (γ * w j) := by
    dsimp [z, p]
    rw [← Real.exp_mul]
    congr 1
    field_simp [hβ.ne']
  have hmean' : (∑ j, P i j * Real.exp (β * w j)) ≤
      (∑ j, P i j * Real.exp (γ * w j)) ^ (1 / p) := by
    simpa only [z, hpow] using hmean
  let Zβ : ℝ := ∑ j, P i j * Real.exp (β * w j)
  let Zγ : ℝ := ∑ j, P i j * Real.exp (γ * w j)
  have hZβ : 0 < Zβ := softSuccessor_sum_pos hPpos w i
  have hZγ : 0 < Zγ := softSuccessor_sum_pos hPpos w i
  have hexponent : 1 / p = β / γ := by
    dsimp [p]
    field_simp [hβ.ne', hγ.ne']
  have hmean'' : Zβ ≤ Zγ ^ (β / γ) := by
    rw [← hexponent]
    exact hmean'
  have hlog := Real.log_le_log hZβ hmean''
  rw [Real.log_rpow hZγ] at hlog
  unfold softSuccessor
  change Real.log Zβ / β ≤ Real.log Zγ / γ
  apply (div_le_div_iff₀ hβ hγ).2
  have hmul := mul_le_mul_of_nonneg_right hlog hγ.le
  calc
    Real.log Zβ * γ ≤ ((β / γ) * Real.log Zγ) * γ := hmul
    _ = Real.log Zγ * β := by
      field_simp [hγ.ne']

/-- The soft Bellman map is monotone in `β` for every fixed value vector. -/
theorem softBellman_mono_beta [NeZero n] {β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hβγ : β ≤ γ)
    {a b : Fin n → ℝ} (ha0 : ∀ i, 0 ≤ a i)
    {P : Fin n → Fin n → ℝ} (hP : WeightedStochastic P)
    (hPpos : ∀ i j, 0 < P i j) (w : Fin n → ℝ) (i : Fin n) :
    softBellman β a b P w i ≤ softBellman γ a b P w i := by
  change b i + a i * softSuccessor β P w i ≤
    b i + a i * softSuccessor γ P w i
  exact add_le_add (le_refl (b i))
    (mul_le_mul_of_nonneg_left
      (softSuccessor_mono_beta hβ hγ hβγ hP hPpos w i) (ha0 i))

/-- The soft Bellman map is monotone for the pointwise order on values. -/
theorem softBellman_monotone [NeZero n] {β : ℝ} (hβ : 0 < β)
    {a b : Fin n → ℝ} (ha0 : ∀ i, 0 ≤ a i)
    {P : Fin n → Fin n → ℝ} (hP : WeightedStochastic P)
    (hPpos : ∀ i j, 0 < P i j) : Monotone (softBellman β a b P) := by
  intro w v hwv
  rw [Pi.le_def] at hwv ⊢
  intro i
  change b i + a i * softSuccessor β P w i ≤
    b i + a i * softSuccessor β P v i
  exact add_le_add (le_refl (b i))
    (mul_le_mul_of_nonneg_left
      (softSuccessor_mono hβ hP.1 hPpos hwv i) (ha0 i))

/-- A monotone contracting operator preserves the order of fixed points when
its companion operator is pointwise smaller.  The proof iterates the larger
operator from the smaller fixed point and passes to the limit. -/
theorem fixedPoint_le_of_monotone_of_le {T U : (Fin n → ℝ) → (Fin n → ℝ)}
    {K : NNReal} (hU : ContractingWith K U) (hUmono : Monotone U)
    (hTU : ∀ w, T w ≤ U w) {x y : Fin n → ℝ}
    (hx : IsFixedPt T x) (hy : IsFixedPt U y) : x ≤ y := by
  have hstart : x ≤ U x := by
    calc
      x = T x := hx.symm
      _ ≤ U x := hTU x
  have hiter : ∀ k : ℕ, x ≤ U^[k] x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hstart.trans (hUmono ih)
  have ht := hU.tendsto_iterate_fixedPoint x
  have hy' : y = ContractingWith.fixedPoint U hU := hU.fixedPoint_unique hy
  rw [← hy'] at ht
  exact ge_of_tendsto ht (Eventually.of_forall hiter)

/-- Soft fixed points increase pointwise with the inverse temperature. -/
theorem softFixedPoint_mono_beta [NeZero n] {β γ ρ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hβγ : β ≤ γ)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) {a b : Fin n → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (haρ : ∀ i, a i ≤ ρ)
    {P : Fin n → Fin n → ℝ} (hP : WeightedStochastic P)
    (hPpos : ∀ i j, 0 < P i j) {x y : Fin n → ℝ}
    (hx : IsFixedPt (softBellman β a b P) x)
    (hy : IsFixedPt (softBellman γ a b P) y) : x ≤ y := by
  let hcontract := softBellmanContractingWith (β := γ) (ρ := ρ) (b := b)
    hγ hρ hρ1 ha0 haρ hP hPpos
  apply fixedPoint_le_of_monotone_of_le hcontract
    (softBellman_monotone hγ ha0 hP hPpos) (fun w => ?_) hx hy
  rw [Pi.le_def]
  intro i
  exact softBellman_mono_beta hβ hγ hβγ ha0 hP hPpos w i

/-- The squared soft-Bellman residual.  It is a variational certificate:
its global minimum value is zero, attained exactly at soft fixed points. -/
noncomputable def softResidualEnergy (β : ℝ) (a b : Fin n → ℝ)
    (P : Fin n → Fin n → ℝ) (w : Fin n → ℝ) : ℝ :=
  ∑ i, (w i - softBellman β a b P w i) ^ 2

theorem softResidualEnergy_nonneg (β : ℝ) (a b : Fin n → ℝ)
    (P : Fin n → Fin n → ℝ) (w : Fin n → ℝ) :
    0 ≤ softResidualEnergy β a b P w := by
  unfold softResidualEnergy
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

theorem softResidualEnergy_eq_zero_iff (β : ℝ) (a b : Fin n → ℝ)
    (P : Fin n → Fin n → ℝ) (w : Fin n → ℝ) :
    softResidualEnergy β a b P w = 0 ↔ IsFixedPt (softBellman β a b P) w := by
  constructor
  · intro h
    have hterms := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
        sq_nonneg (w i - softBellman β a b P w i))).1 h
    funext i
    have hi := hterms i (Finset.mem_univ i)
    have hzero : w i - softBellman β a b P w i = 0 := sq_eq_zero_iff.1 hi
    exact (sub_eq_zero.1 hzero).symm
  · intro hw
    unfold softResidualEnergy
    apply Finset.sum_eq_zero
    intro i _
    have hi : softBellman β a b P w i = w i := congrFun hw i
    rw [hi]
    simp

/-- Every soft fixed point is a global minimizer of the residual energy. -/
theorem softFixedPoint_isMinOn_residualEnergy (β : ℝ) (a b : Fin n → ℝ)
    (P : Fin n → Fin n → ℝ) {w : Fin n → ℝ}
    (hw : IsFixedPt (softBellman β a b P) w) :
    IsMinOn (softResidualEnergy β a b P) Set.univ w := by
  rw [isMinOn_univ_iff]
  intro v
  rw [(softResidualEnergy_eq_zero_iff β a b P w).2 hw]
  exact softResidualEnergy_nonneg β a b P v

/-- Conversely, in the presence of a soft fixed point, every global minimizer
of the residual energy is a soft fixed point. -/
theorem isMinOn_residualEnergy_iff_fixedPoint (β : ℝ) (a b : Fin n → ℝ)
    (P : Fin n → Fin n → ℝ) {x w : Fin n → ℝ}
    (hx : IsFixedPt (softBellman β a b P) x) :
    IsMinOn (softResidualEnergy β a b P) Set.univ w ↔
      IsFixedPt (softBellman β a b P) w := by
  constructor
  · intro hmin
    have hle := (isMinOn_univ_iff.1 hmin) x
    have hxzero : softResidualEnergy β a b P x = 0 :=
      (softResidualEnergy_eq_zero_iff β a b P x).2 hx
    have hwzero : softResidualEnergy β a b P w = 0 :=
      le_antisymm (hle.trans_eq hxzero) (softResidualEnergy_nonneg β a b P w)
    exact (softResidualEnergy_eq_zero_iff β a b P w).1 hwzero
  · exact softFixedPoint_isMinOn_residualEnergy β a b P

/-- Under positive rows and a contractive discount, the residual energy has a
unique global minimizer, namely the unique soft Bellman fixed point. -/
theorem softResidualEnergy_existsUnique_minimizer [NeZero n] {β ρ : ℝ}
    (hβ : 0 < β) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) {a b : Fin n → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (haρ : ∀ i, a i ≤ ρ)
    {P : Fin n → Fin n → ℝ} (hP : WeightedStochastic P)
    (hPpos : ∀ i j, 0 < P i j) :
    ∃! w, IsMinOn (softResidualEnergy β a b P) Set.univ w := by
  obtain ⟨x, hx, hunique⟩ := softBellman_exists_unique
    (β := β) (ρ := ρ) (a := a) (b := b) hβ hρ hρ1 ha0 haρ hP hPpos
  refine ⟨x, softFixedPoint_isMinOn_residualEnergy β a b P hx, ?_⟩
  intro w hw
  exact hunique w ((isMinOn_residualEnergy_iff_fixedPoint β a b P hx).1 hw)

/-! ### An explicit two-room comparison at `β = 1` and `β = 2` -/

noncomputable def m7P : Fin 2 → Fin 2 → ℝ := fun _ _ => 1 / 2
noncomputable def m7A : Fin 2 → ℝ := fun _ => 1 / 2
noncomputable def m7Base : Fin 2 → ℝ := ![0, Real.log 2]
noncomputable def m7B : Fin 2 → ℝ :=
  ![-Real.log (3 / 2) / 2, Real.log 2 - Real.log (3 / 2) / 2]
noncomputable def m7C2 : ℝ := Real.log (5 / 2) / 2 - Real.log (3 / 2)
noncomputable def m7W1 : Fin 2 → ℝ := m7Base
noncomputable def m7W2 : Fin 2 → ℝ := fun j => m7Base j + m7C2

theorem m7P_pos (i j : Fin 2) : 0 < m7P i j := by
  norm_num [m7P]

theorem m7P_stochastic : WeightedStochastic m7P := by
  constructor
  · intro i j
    exact (m7P_pos i j).le
  · intro i
    fin_cases i <;> norm_num [m7P, Fin.sum_univ_two]

theorem m7_softSuccessor_one (i : Fin 2) :
    softSuccessor 1 m7P m7W1 i = Real.log (3 / 2) := by
  have h2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  fin_cases i <;>
    norm_num [softSuccessor, m7P, m7W1, m7Base, Fin.sum_univ_two, h2]

theorem m7_exp_two_log_two : Real.exp (2 * Real.log 2) = 4 := by
  calc
    Real.exp (2 * Real.log 2) = Real.exp (Real.log 2) ^ 2 := by
      convert Real.exp_nat_mul (Real.log 2) 2 using 1
    _ = 4 := by rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num

theorem m7_softSuccessor_two_base (i : Fin 2) :
    softSuccessor 2 m7P m7Base i = Real.log (5 / 2) / 2 := by
  fin_cases i <;>
    norm_num [softSuccessor, m7P, m7Base, Fin.sum_univ_two, m7_exp_two_log_two]

theorem m7_softSuccessor_two (i : Fin 2) :
    softSuccessor 2 m7P m7W2 i = Real.log (5 / 2) - Real.log (3 / 2) := by
  change softSuccessor 2 m7P (fun j => m7Base j + m7C2) i = _
  rw [softSuccessor_add_const (by norm_num : (2 : ℝ) ≠ 0) m7P_pos]
  rw [m7_softSuccessor_two_base]
  dsimp [m7C2]
  ring

theorem m7_fixed_one : IsFixedPt (softBellman 1 m7A m7B m7P) m7W1 := by
  funext i
  change m7B i + m7A i * softSuccessor 1 m7P m7W1 i = m7W1 i
  rw [m7_softSuccessor_one]
  fin_cases i <;> norm_num [m7A, m7B, m7W1, m7Base] <;> ring

theorem m7_fixed_two : IsFixedPt (softBellman 2 m7A m7B m7P) m7W2 := by
  funext i
  change m7B i + m7A i * softSuccessor 2 m7P m7W2 i = m7W2 i
  rw [m7_softSuccessor_two]
  fin_cases i <;> norm_num [m7A, m7B, m7W2, m7Base, m7C2] <;> ring

/-- The general comparison theorem applied to the explicit example. -/
theorem m7_fixed_mono : m7W1 ≤ m7W2 := by
  apply softFixedPoint_mono_beta (β := 1) (γ := 2) (ρ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i => by norm_num [m7A]) (fun i => by norm_num [m7A])
    m7P_stochastic m7P_pos m7_fixed_one m7_fixed_two

theorem m7C2_pos : 0 < m7C2 := by
  have h := Real.log_lt_log (x := (3 / 2 : ℝ) ^ 2) (y := 5 / 2)
    (by norm_num) (by norm_num)
  rw [Real.log_pow] at h
  norm_num at h
  dsimp [m7C2]
  linarith

/-- Numeric checks: both coordinates strictly increase from `β = 1` to `β = 2`. -/
theorem m7_example_zero_strict : m7W1 0 < m7W2 0 := by
  simpa [m7W1, m7W2, m7Base] using m7C2_pos

theorem m7_example_one_strict : m7W1 1 < m7W2 1 := by
  have h : Real.log 2 < Real.log 2 + m7C2 := by linarith [m7C2_pos]
  simpa [m7W1, m7W2, m7Base] using h

theorem m7_residualEnergy_one : softResidualEnergy 1 m7A m7B m7P m7W1 = 0 :=
  (softResidualEnergy_eq_zero_iff 1 m7A m7B m7P m7W1).2 m7_fixed_one

theorem m7_residualEnergy_two : softResidualEnergy 2 m7A m7B m7P m7W2 = 0 :=
  (softResidualEnergy_eq_zero_iff 2 m7A m7B m7P m7W2).2 m7_fixed_two

end

end SafeAgents.OpenHier.SoftVariationalM7

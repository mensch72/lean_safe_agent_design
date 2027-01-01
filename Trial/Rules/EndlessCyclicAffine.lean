import Trial.Rules.EndlessChainGeneralLadder
import Mathlib.GroupTheory.Perm.Fin

/-!
# Algebraic fixed points of a uniform cyclic room system

With equal staying discounts the level-reading weight cancels.  The cyclic
scalar equations therefore become an affine recurrence around `finRotate`.
This file proves the resulting iterate formula, the uniqueness criterion, and
the degenerate constant-family case.  It is deliberately independent of the
`OpenHier` coupling wrapper.
-/

namespace SafeAgents.OpenHier.CyclicAffine

open Set Function
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.GeneralChainLadder

/-- An affine recurrence on a directed cycle (or on any directed graph). -/
def CyclicAffineFixed {ι : Type*} (next : ι → ι) (a : ℝ) (w : ι → ℝ) : Prop :=
  ∀ i, w i = 1 + a * (w (next i) - 1)

/-- The scalar fixed-point system for `n` cyclic rooms with constant reading
probability `q` and common discount `δ`.  `finRotate` is addition of one modulo
`n`, including the wrap from `Fin.last` to zero. -/
def UniformCyclicFixedPoints (n : ℕ) (q δ : ℝ) (w : Fin n → ℝ) : Prop :=
  ∀ i, selfRoomMap (constantProbability q) δ δ δ (w (finRotate n i)) (w i) = w i

/-- The common discount gives the affine slope `δ / (2 - δ)`. -/
theorem selfRoomMap_uniform_eq_affine {q δ outside value : ℝ} (hδ : δ ≤ 1) :
    selfRoomMap (constantProbability q) δ δ δ outside value =
      1 + ladderSlope δ * (outside - 1) := by
  rw [selfRoomMap_constantProbability_equal_eq]
  unfold ladderSlope
  have hden : 2 - δ ≠ 0 := (two_sub_pos hδ).ne'
  field_simp [hden]
  <;> ring

/-- The uniform scalar system is exactly the affine cyclic recurrence. -/
theorem uniformCyclicFixedPoints_iff_affine {n : ℕ} {q δ : ℝ} {w : Fin n → ℝ}
    (hδ : δ ≤ 1) :
    UniformCyclicFixedPoints n q δ w ↔
      CyclicAffineFixed (finRotate n) (ladderSlope δ) w := by
  constructor
  · intro h i
    have hi := h i
    rw [selfRoomMap_uniform_eq_affine hδ] at hi
    exact hi.symm
  · intro h i
    have hi : w i = 1 + ladderSlope δ * (w (finRotate n i) - 1) := h i
    rw [selfRoomMap_uniform_eq_affine hδ]
    exact hi.symm

/-- Iterating `finRotate` `n` times is the identity when there are at least two
coordinates.  This is the order-of-a-cycle argument, rather than a calculation
with a particular choice of representative. -/
theorem finRotate_iterate_self_add_two (m : ℕ) (i : Fin (m + 2)) :
    (finRotate (m + 2))^[m + 2] i = i := by
  let σ : Equiv.Perm (Fin (m + 2)) := finRotate (m + 2)
  have ho : orderOf σ = m + 2 := by
    dsimp [σ]
    rw [(isCycle_finRotate (n := m)).orderOf, support_finRotate]
    simp
  have hp : σ ^ (m + 2) = 1 := by
    calc
      σ ^ (m + 2) = σ ^ orderOf σ := congrArg (fun k => σ ^ k) ho.symm
      _ = 1 := pow_orderOf_eq_one σ
  have hi := congrArg (fun τ : Equiv.Perm (Fin (m + 2)) => τ i) hp
  simpa [σ, Equiv.Perm.coe_pow] using hi

/-- Every coordinate returns to itself after `n` cyclic successor steps. -/
theorem finRotate_iterate_self (n : ℕ) (i : Fin n) :
    (finRotate n)^[n] i = i := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    cases n with
    | zero =>
      change (finRotate 1)^[1] i = i
      exact Subsingleton.elim _ _
    | succ n => exact finRotate_iterate_self_add_two n i

/-- Iterating an affine fixed-point recurrence multiplies the displacement from
one by the corresponding power of its slope. -/
theorem CyclicAffineFixed.iterate_sub_one {ι : Type*} {next : ι → ι} {a : ℝ}
    {w : ι → ℝ} (h : CyclicAffineFixed next a w) (k : ℕ) (i : ι) :
    w i - 1 = a ^ k * (w (next^[k] i) - 1) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply, h i, ih (next i), pow_succ]
      ring

/-- A cycle with slope power different from one has only the unit displacement
zero, hence only the constant unit fixed point. -/
theorem CyclicAffineFixed.eq_one_of_iterate {ι : Type*} {next : ι → ι} {a : ℝ}
    {w : ι → ℝ} (h : CyclicAffineFixed next a w) {n : ℕ}
    (hcycle : ∀ i, next^[n] i = i) (ha : a ^ n ≠ 1) (i : ι) : w i = 1 := by
  have hi := h.iterate_sub_one n i
  rw [hcycle i] at hi
  have hfactor : (1 - a ^ n) * (w i - 1) = 0 := by
    linear_combination hi
  have hzero : w i - 1 = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr (Ne.symm ha))
  linarith

/-- Uniqueness for an affine recurrence on a cycle when the slope power is not
one. -/
theorem cyclicAffineFixed_unique_of_iterate {ι : Type*} {next : ι → ι} {a : ℝ}
    {n : ℕ} (hcycle : ∀ i, next^[n] i = i) (ha : a ^ n ≠ 1)
    {w w' : ι → ℝ} (hw : CyclicAffineFixed next a w)
    (hw' : CyclicAffineFixed next a w') : w = w' := by
  funext i
  rw [hw.eq_one_of_iterate hcycle ha i, hw'.eq_one_of_iterate hcycle ha i]

/-- The constant unit vector is always an affine fixed point. -/
theorem cyclicAffineFixed_one {ι : Type*} (next : ι → ι) (a : ℝ) :
    CyclicAffineFixed next a (fun _ => 1) := by
  intro i
  simp [CyclicAffineFixed]

/-- At slope one, every constant vector is an affine fixed point. -/
theorem cyclicAffineFixed_const_of_slope_one {ι : Type*} (next : ι → ι) (c : ℝ) :
    CyclicAffineFixed next 1 (fun _ => c) := by
  intro i
  simp [CyclicAffineFixed]

/-- The slope is nonnegative and strictly below one for `0 ≤ δ < 1`. -/
theorem ladderSlope_mem_of_nonneg_lt_one {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    0 ≤ ladderSlope δ ∧ ladderSlope δ < 1 := by
  have hden : 0 < 2 - δ := by linarith
  constructor
  · exact div_nonneg hδ0 hden.le
  · exact (div_lt_one hden).2 (by linarith)

/-- For positive `n` and `0 ≤ δ < 1`, the uniform cyclic scalar system has only
 the constant unit solution. -/
theorem uniformCyclicFixedPoints_eq_one {n : ℕ} {q δ : ℝ} {w : Fin n → ℝ}
    (hn : 0 < n) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (h : UniformCyclicFixedPoints n q δ w) : w = fun _ => 1 := by
  obtain ⟨ha0, ha1⟩ := ladderSlope_mem_of_nonneg_lt_one hδ0 hδ1
  have hpow : ladderSlope δ ^ n ≠ 1 :=
    ne_of_lt (pow_lt_one₀ ha0 ha1 (Nat.ne_of_gt hn))
  have ha := (uniformCyclicFixedPoints_iff_affine hδ1.le).1 h
  funext i
  exact ha.eq_one_of_iterate (finRotate_iterate_self n) hpow i

/-- Uniqueness of the uniform cyclic scalar system in the nondegenerate discount
range. -/
theorem uniformCyclicFixedPoints_unique {n : ℕ} {q δ : ℝ} {w w' : Fin n → ℝ}
    (hn : 0 < n) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (h : UniformCyclicFixedPoints n q δ w)
    (h' : UniformCyclicFixedPoints n q δ w') : w = w' := by
  rw [uniformCyclicFixedPoints_eq_one hn hδ0 hδ1 h,
    uniformCyclicFixedPoints_eq_one hn hδ0 hδ1 h']

/-- At discount one the slope is one and every constant vector solves the
uniform cyclic scalar system. -/
theorem uniformCyclicFixedPoints_const_at_one {n : ℕ} (q c : ℝ) :
    UniformCyclicFixedPoints n q 1 (fun _ => c) := by
  rw [uniformCyclicFixedPoints_iff_affine (by norm_num : (1 : ℝ) ≤ 1)]
  have hs : ladderSlope (1 : ℝ) = 1 := by norm_num [ladderSlope]
  rw [hs]
  exact cyclicAffineFixed_const_of_slope_one (finRotate n) c

/-- At discount one, positive constant vectors give distinct positive cyclic
fixed points whenever there is at least one room. -/
theorem uniformCyclicFixedPoints_not_unique_at_one {n : ℕ} (hn : 0 < n) (q : ℝ) :
    ∃ w w' : Fin n → ℝ,
      UniformCyclicFixedPoints n q 1 w ∧ UniformCyclicFixedPoints n q 1 w' ∧
        (∀ i, 0 < w i) ∧ (∀ i, 0 < w' i) ∧ w ≠ w' := by
  let i₀ : Fin n := ⟨0, hn⟩
  refine ⟨fun _ => 1, fun _ => 2,
    uniformCyclicFixedPoints_const_at_one (n := n) q 1,
    uniformCyclicFixedPoints_const_at_one (n := n) q 2, ?_, ?_, ?_⟩
  · intro i; norm_num
  · intro i; norm_num
  · intro h
    have hi := congrFun h i₀
    norm_num at hi

end SafeAgents.OpenHier.CyclicAffine

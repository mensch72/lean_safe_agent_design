import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Trial: two Markov models with finitely many states, compared step by step (task 6.3)

Throughout, `S` is the type of the states, with finitely many elements, and a matrix has a row and
a column for each state.

* `rowTV A B s`: the total variation distance of the laws of the next state from `s`, for two
  matrices of transition probabilities. `rowTV_le_of_common`: if both contain a common part of the
  mass at least `1 - ε`, it is at most `ε`. `rowTV_pow_le`: over `k` steps it is at most `k ε`.
  `abs_mulVec_sub_le`: expected values of a function with values in `[lo, hi]` differ by at most
  `hi - lo` times the distance.
* `IsGenerator Λ Q`: `Q` is the matrix of the rates of a model in continuous time, whose states are
  left at a rate of at most `Λ`. The law of the state at the time `t` is the row of `exp (t • Q)`
  (`exp_generator_mem`: these are probabilities).
* `exp_generator_ge`: no event and exactly one event: within the time `δ` the model keeps at least
  `e^(-Λ δ) (1 + δ Q + Λ δ)`, entry by entry.
* `rowTV_exp_le`: every step law `B` that also has this part, with a factor `C ≤ e^(-Λ δ)`, is at
  most `1 - C (1 + Λ δ)` away from the model in continuous time; `rowTV_exp_pow_le`: over `k` steps
  at most `k` times as much.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents.Discretise

open Matrix NormedSpace Finset
open scoped Nat

variable {S : Type} [Fintype S] [DecidableEq S]

/-! ### Total variation of the rows -/

/-- **The total variation distance of the laws of the next state.**

* `[Fintype S]`: `S` is finite
* `S`: the states, finitely many
* `A`, `B`: two matrices of transition probabilities
* `s`: the present state

The result is half the sum of the differences `|A s t - B s t|` over the next states `t`. -/
noncomputable def rowTV (A B : Matrix S S ℝ) (s : S) : ℝ := (∑ t, |A s t - B s t|) / 2

/-- **A common part bounds the distance.**

* `S`: the states (implicit)
* `[Fintype S]`, `[DecidableEq S]`: `S` is finite; equality in `S` can be decided
* `s`: the state (implicit)
* `hA`, `hB`, `h1`, `h2`: `A ∈ Matrix.rowStochastic ℝ S`; `B ∈ Matrix.rowStochastic ℝ S`; `∀ (s t :
  S), M s t ≤ A s t`; `∀ (s t : S), M s t ≤ B s t`
* `hM`: `1 - ε ≤ ∑ t, M s t`
* `A`, `B`: two matrices of transition probabilities (implicit), with `hA`, `hB`: they are
  stochastic
* `M`: the common part (implicit), with `h1`, `h2`: entry by entry it is at most `A` and at most
  `B`
* `ε`: the rest (implicit); `s`: the state (implicit), with `hM`: the row of `M` has the mass
  `1 - ε` at least

The result is `rowTV A B s ≤ ε`. -/
theorem rowTV_le_of_common {A B M : Matrix S S ℝ} (hA : A ∈ rowStochastic ℝ S)
    (hB : B ∈ rowStochastic ℝ S) (h1 : ∀ s t, M s t ≤ A s t) (h2 : ∀ s t, M s t ≤ B s t) {ε : ℝ}
    {s : S} (hM : 1 - ε ≤ ∑ t, M s t) : rowTV A B s ≤ ε := by
  have h : ∑ t, |A s t - B s t| ≤ ∑ t, (A s t + B s t - 2 * M s t) := sum_le_sum fun t _ =>
    abs_le.2 ⟨by linarith [h1 s t], by linarith [h2 s t]⟩
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_row_of_mem_rowStochastic hA,
    sum_row_of_mem_rowStochastic hB] at h
  unfold rowTV
  linarith

/-- **One step after another**: the distances of the steps add up.

* `S`: the states (implicit)
* `[Fintype S]`, `[DecidableEq S]`: `S` is finite; equality in `S` can be decided
* `hB`, `hA'`, `h`: `B ∈ Matrix.rowStochastic ℝ S`; `A' ∈ Matrix.rowStochastic ℝ S`; `∀ (u : S),
  Discretise.rowTV A' B' u ≤ ε`
* `A`, `B`: the first steps of the two models (implicit), with `hB`: `B` is stochastic
* `A'`, `B'`: the later steps (implicit), with `hA'`: `A'` is stochastic
* `ε`: a bound (implicit), with `h`: `rowTV A' B' u ≤ ε` for every `u`
* `s`: the state

The result is `rowTV (A * A') (B * B') s ≤ rowTV A B s + ε`. -/
theorem rowTV_mul_le {A B A' B' : Matrix S S ℝ} (hB : B ∈ rowStochastic ℝ S)
    (hA' : A' ∈ rowStochastic ℝ S) {ε : ℝ} (h : ∀ u, rowTV A' B' u ≤ ε) (s : S) :
    rowTV (A * A') (B * B') s ≤ rowTV A B s + ε := by
  have h1 : ∀ t, |(A * A') s t - (B * B') s t|
      ≤ ∑ u, (|A s u - B s u| * A' u t + B s u * |A' u t - B' u t|) := fun t => by
    rw [Matrix.mul_apply, Matrix.mul_apply, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
    have e : A s u * A' u t - B s u * B' u t
        = (A s u - B s u) * A' u t + B s u * (A' u t - B' u t) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (nonneg_of_mem_rowStochastic hA'),
      abs_of_nonneg (nonneg_of_mem_rowStochastic hB)]
  have h2 : ∑ t, |(A * A') s t - (B * B') s t|
      ≤ ∑ u, |A s u - B s u| + ∑ u, B s u * (2 * ε) := by
    refine (sum_le_sum fun t _ => h1 t).trans ?_
    rw [sum_comm, ← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_row_of_mem_rowStochastic hA', mul_one]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (nonneg_of_mem_rowStochastic hB))
    have := h u
    unfold rowTV at this
    linarith
  rw [← sum_mul, sum_row_of_mem_rowStochastic hB] at h2
  unfold rowTV
  linarith

/-- **`k` steps**: the distance is at most `k` times that of one step.

* `S`: the states (implicit)
* `[Fintype S]`, `[DecidableEq S]`: `S` is finite; equality in `S` can be decided
* `s`: the state
* `hA`, `hB`, `h`: `A ∈ Matrix.rowStochastic ℝ S`; `B ∈ Matrix.rowStochastic ℝ S`; `∀ (u : S),
  Discretise.rowTV A B u ≤ ε`
* `A`, `B`: the steps of the two models (implicit), with `hA`, `hB`: they are stochastic
* `ε`: a bound for one step (implicit), with `h`: `rowTV A B u ≤ ε` for every `u`
* `k`: the number of steps; `s`: the state

The result is `rowTV (A ^ k) (B ^ k) s ≤ k * ε`. -/
theorem rowTV_pow_le {A B : Matrix S S ℝ} (hA : A ∈ rowStochastic ℝ S)
    (hB : B ∈ rowStochastic ℝ S) {ε : ℝ} (h : ∀ u, rowTV A B u ≤ ε) :
    ∀ (k : ℕ) (s : S), rowTV (A ^ k) (B ^ k) s ≤ k * ε
  | 0, s => by simp [rowTV]
  | k + 1, s => by
    rw [pow_succ', pow_succ']
    have := rowTV_mul_le (A := A) hB (pow_mem hA k) (rowTV_pow_le hA hB h k) s
    push_cast
    linarith [h s]

/-- **Expected values**: they differ by at most the range times the distance.

* `S`: the states (implicit)
* `[Fintype S]`, `[DecidableEq S]`: `S` is finite; equality in `S` can be decided
* `lo`, `hi`: a number (implicit)
* `hA`, `hB`, `hf`: `A ∈ Matrix.rowStochastic ℝ S`; `B ∈ Matrix.rowStochastic ℝ S`; `∀ (t : S), lo ≤
  f t ∧ f t ≤ hi`
* `A`, `B`: the laws of the next state (implicit), with `hA`, `hB`: they are stochastic
* `f`: the function of the state (implicit), with `hf`: its values lie in `[lo, hi]`
* `s`: the state

The result is `|E_A f - E_B f| ≤ (hi - lo) * rowTV A B s`. -/
theorem abs_mulVec_sub_le {A B : Matrix S S ℝ} (hA : A ∈ rowStochastic ℝ S)
    (hB : B ∈ rowStochastic ℝ S) {f : S → ℝ} {lo hi : ℝ} (hf : ∀ t, lo ≤ f t ∧ f t ≤ hi) (s : S) :
    |(A *ᵥ f) s - (B *ᵥ f) s| ≤ (hi - lo) * rowTV A B s := by
  have e : (A *ᵥ f) s - (B *ᵥ f) s = ∑ t, (A s t - B s t) * (f t - (lo + hi) / 2) := by
    have h0 : ∑ t, (A s t - B s t) = 0 := by
      rw [sum_sub_distrib, sum_row_of_mem_rowStochastic hA, sum_row_of_mem_rowStochastic hB,
        sub_self]
    have h1 : ∑ t, (A s t - B s t) * (f t - (lo + hi) / 2)
        = ∑ t, (A s t - B s t) * f t - (∑ t, (A s t - B s t)) * ((lo + hi) / 2) := by
      rw [sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun t _ => by ring
    rw [h1, h0, zero_mul, sub_zero]
    simp only [mulVec, dotProduct, sub_mul, sum_sub_distrib]
  rw [e, rowTV]
  calc _ ≤ ∑ t, |A s t - B s t| * ((hi - lo) / 2) := (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun t _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (abs_le.2 ⟨by linarith [(hf t).1], by linarith [(hf t).2]⟩) (abs_nonneg _))
    _ = _ := by
        rw [← sum_mul]
        ring

/-! ### The exponential of a matrix of rates -/

set_option backward.isDefEq.respectTransparency false in
open scoped Norms.Operator in
/-- the exponential of a matrix as a sum, entry by entry.

* `S`: the states (implicit)
* `[Fintype S]`, `[DecidableEq S]`: `S` is finite; equality in `S` can be decided
* `s`: the state
* `t`: a situation
* `M`: the matrix; `s`, `t`: the row and the column

The result is that `(n !)⁻¹ * (M ^ n) s t` adds up to `exp M s t`. -/
theorem hasSum_exp_entry (M : Matrix S S ℝ) (s t : S) :
    HasSum (fun n : ℕ => (n ! : ℝ)⁻¹ * (M ^ n) s t) (exp M s t) := by
  have h := exp_series_hasSum_exp' (𝕂 := ℝ) M
  exact Pi.hasSum.1 (Pi.hasSum.1 h s) t

/-- **Eigenvectors**: if `M v = μ v`, then `exp M v = e^μ v`.

* `S`: the states (implicit)
* `[Fintype S]`, `[DecidableEq S]`: `S` is finite; equality in `S` can be decided
* `v`: a number for each situation (implicit)
* `μ`: a number (implicit)
* `M`: the matrix (implicit); `v`: the vector (implicit); `μ`: the eigenvalue (implicit)
* `h`: `M *ᵥ v = μ • v`

The result is `exp M *ᵥ v = Real.exp μ • v`. -/
theorem exp_mulVec_of_eigen {M : Matrix S S ℝ} {v : S → ℝ} {μ : ℝ} (h : M *ᵥ v = μ • v) :
    exp M *ᵥ v = Real.exp μ • v := by
  have hpow : ∀ n : ℕ, M ^ n *ᵥ v = μ ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']
  funext s
  have h1 : HasSum (fun n : ℕ => ∑ t, (n ! : ℝ)⁻¹ * (M ^ n) s t * v t) (∑ t, exp M s t * v t) :=
    hasSum_sum fun t _ => (hasSum_exp_entry M s t).mul_right (v t)
  have h2 : HasSum (fun n : ℕ => μ ^ n / n ! * v s) (Real.exp μ * v s) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (expSeries_div_hasSum_exp μ).mul_right (v s)
  refine h1.unique (h2.congr_fun fun n => ?_)
  have h3 := congrFun (hpow n) s
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h3
  simp only [mul_assoc, ← mul_sum, h3]
  ring

/-- **The rates of a model in continuous time**, whose states are left at a rate of at most `Λ`.

* `S`: the states (implicit)
* `[Fintype S]`: `S` is finite
* `Λ`: the bound of the rates
* `Q`: the matrix: `Q s t` is the rate at which `s` changes into `t`, and `-Q s s` the rate at which
  `s` is left

The result is a proposition, the conjunction of the fields. -/
structure IsGenerator (Λ : ℝ) (Q : Matrix S S ℝ) : Prop where
  /-- the rates of the changes are not negative -/
  off : ∀ s t, s ≠ t → 0 ≤ Q s t
  /-- the rate at which a state is left is the sum of the rates of its changes -/
  row : ∀ s, ∑ t, Q s t = 0
  /-- no state is left at a rate of more than `Λ` -/
  exit : ∀ s, -Q s s ≤ Λ

variable {Λ δ : ℝ} {Q : Matrix S S ℝ}

/-- the rates times `δ`, made non-negative by adding `Λ δ` on the diagonal: the entries of
`(Λ δ) • 1 + δ • Q`.

* `S`: the states (implicit)
* `[Fintype S]`, `[DecidableEq S]`: `S` is finite; equality in `S` can be decided
* `Λ`: the bound of the rates (implicit)
* `δ`: a number (implicit)
* `Q`: an element of `Matrix S S ℝ`
* `hδ`: `0 ≤ δ`
* `hQ`: `Q` is a matrix of rates of at most `Λ`; `hδ`: `0 ≤ δ`
* `s`, `t`: the states

The result is that the entry is not negative. -/
theorem IsGenerator.shift_nonneg (hQ : IsGenerator Λ Q) (hδ : 0 ≤ δ) (s t : S) :
    0 ≤ ((Λ * δ) • (1 : Matrix S S ℝ) + δ • Q) s t := by
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    Matrix.one_apply]
  split_ifs with h
  · subst h
    nlinarith [mul_nonneg hδ (sub_nonneg.2 (hQ.exit s))]
  · rw [mul_zero, zero_add]
    exact mul_nonneg hδ (hQ.off s t h)

/-- **No event and exactly one event within the time `δ`**: the law of the model in continuous time
has at least this part.

* `S`: the states (implicit)
* `[Fintype S]`, `[DecidableEq S]`: `S` is finite; equality in `S` can be decided
* `Λ`: the bound of the rates (implicit)
* `δ`: a number (implicit)
* `Q`: an element of `Matrix S S ℝ`
* `hδ`: `0 ≤ δ`
* `hQ`: `Q` is a matrix of rates of at most `Λ`; `hδ`: `0 ≤ δ`
* `s`, `t`: the states

The result is `e^(-Λ δ) ((1 + Λ δ) [s = t] + δ Q s t) ≤ exp (δ • Q) s t`, together with `0 ≤` the
right-hand side. -/
theorem exp_generator_ge (hQ : IsGenerator Λ Q) (hδ : 0 ≤ δ) (s t : S) :
    Real.exp (-(Λ * δ)) * ((1 + Λ * δ) * (1 : Matrix S S ℝ) s t + δ * Q s t) ≤ exp (δ • Q) s t ∧
      0 ≤ exp (δ • Q) s t := by
  set N : Matrix S S ℝ := (Λ * δ) • 1 + δ • Q with hN
  have hN0 : ∀ s t, 0 ≤ N s t := hQ.shift_nonneg hδ
  have hpow : ∀ (n : ℕ) (s t : S), 0 ≤ (N ^ n) s t := by
    intro n
    induction n with
    | zero => intro s t; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ n ih =>
      intro s t
      rw [pow_succ, Matrix.mul_apply]
      exact sum_nonneg fun u _ => mul_nonneg (ih s u) (hN0 u t)
  have e : exp (δ • Q) = Real.exp (-(Λ * δ)) • exp N := by
    have h1 : δ • Q = N + (-(Λ * δ)) • (1 : Matrix S S ℝ) := by
      rw [hN, neg_smul]
      abel
    have h2 : ∀ v : S → ℝ, exp ((-(Λ * δ)) • (1 : Matrix S S ℝ)) *ᵥ v
        = (Real.exp (-(Λ * δ)) • (1 : Matrix S S ℝ)) *ᵥ v := fun v => by
      rw [exp_mulVec_of_eigen (μ := -(Λ * δ)) (by rw [smul_mulVec, one_mulVec]), smul_mulVec,
        one_mulVec]
    have h3 : exp ((-(Λ * δ)) • (1 : Matrix S S ℝ)) = Real.exp (-(Λ * δ)) • (1 : Matrix S S ℝ) :=
      Matrix.mulVec_injective (funext h2)
    rw [h1, Matrix.exp_add_of_commute _ _ ((Commute.one_right N).smul_right _), h3, mul_smul_comm,
      mul_one]
  have hs := hasSum_exp_entry N s t
  have h0 : ∀ n : ℕ, 0 ≤ (n ! : ℝ)⁻¹ * (N ^ n) s t := fun n =>
    mul_nonneg (by positivity) (hpow n s t)
  have h2 := sum_le_hasSum (range 2) (fun n _ => h0 n) hs
  have h3 : ∑ n ∈ range 2, (n ! : ℝ)⁻¹ * (N ^ n) s t
      = (1 + Λ * δ) * (1 : Matrix S S ℝ) s t + δ * Q s t := by
    simp only [sum_range_succ, range_zero, sum_empty, pow_zero, pow_one, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_one, inv_one, one_mul, zero_add]
    rw [hN, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  rw [h3] at h2
  rw [e, Matrix.smul_apply, smul_eq_mul]
  exact ⟨mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le,
    mul_nonneg (Real.exp_pos _).le (hs.nonneg h0)⟩

/-- **The model in continuous time has laws of the state**: the rows of `exp (δ • Q)` are
probabilities.

* `S`: the states (implicit)
* `[Fintype S]`, `[DecidableEq S]`: `S` is finite; equality in `S` can be decided
* `Λ`: the bound of the rates (implicit)
* `δ`: a number (implicit)
* `Q`: an element of `Matrix S S ℝ`
* `hδ`: `0 ≤ δ`
* `hQ`: `Q` is a matrix of rates of at most `Λ`; `hδ`: `0 ≤ δ`

The result is `exp (δ • Q) ∈ rowStochastic ℝ S`. -/
theorem exp_generator_mem (hQ : IsGenerator Λ Q) (hδ : 0 ≤ δ) :
    exp (δ • Q) ∈ rowStochastic ℝ S := by
  refine mem_rowStochastic.2 ⟨fun s t => (exp_generator_ge hQ hδ s t).2, ?_⟩
  have h : (δ • Q) *ᵥ (1 : S → ℝ) = (0 : ℝ) • (1 : S → ℝ) := by
    funext s
    simp [mulVec, dotProduct, ← mul_sum, hQ.row s]
  rw [exp_mulVec_of_eigen h, Real.exp_zero, one_smul]

/-- **One step compared with the model in continuous time.**

* `S`: the states (implicit)
* `[Fintype S]`, `[DecidableEq S]`: `S` is finite; equality in `S` can be decided
* `Λ`: the bound of the rates (implicit)
* `δ`: a number (implicit)
* `Q`: an element of `Matrix S S ℝ`
* `hδ`, `hB`, `hC`: `0 ≤ δ`; `B ∈ Matrix.rowStochastic ℝ S`; `C ≤ Real.exp (-(Λ * δ))`
* `hQ`: `Q` is a matrix of rates of at most `Λ`; `hδ`: `0 ≤ δ`
* `B`: the law of a step (implicit), with `hB`: it is stochastic
* `C`: a factor (implicit), with `hC`: `C ≤ e^(-Λ δ)`
* `h`: the step has at least the part `C ((1 + Λ δ) [s = t] + δ Q s t)`: `C` times the chances of no
  event and of exactly one event, to first order
* `s`: the state

The result is `rowTV (exp (δ • Q)) B s ≤ 1 - C (1 + Λ δ)`. -/
theorem rowTV_exp_le (hQ : IsGenerator Λ Q) (hδ : 0 ≤ δ) {B : Matrix S S ℝ}
    (hB : B ∈ rowStochastic ℝ S) {C : ℝ} (hC : C ≤ Real.exp (-(Λ * δ)))
    (h : ∀ s t, C * ((1 + Λ * δ) * (1 : Matrix S S ℝ) s t + δ * Q s t) ≤ B s t) (s : S) :
    rowTV (exp (δ • Q)) B s ≤ 1 - C * (1 + Λ * δ) := by
  refine rowTV_le_of_common (M := fun s t => C * ((1 + Λ * δ) * (1 : Matrix S S ℝ) s t + δ * Q s t))
    (exp_generator_mem hQ hδ) hB (fun s t => ?_) h (le_of_eq ?_)
  · refine le_trans (mul_le_mul_of_nonneg_right hC ?_) (exp_generator_ge hQ hδ s t).1
    have h1 := hQ.shift_nonneg hδ s t
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul] at h1
    have h2 : (0 : ℝ) ≤ (1 : Matrix S S ℝ) s t := by rw [Matrix.one_apply]; split_ifs <;> norm_num
    linarith
  · rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, hQ.row s]
    simp [Matrix.one_apply]

/-- **`k` steps compared with the model in continuous time** at the time `k δ`.

* `S`: the states (implicit)
* `[Fintype S]`, `[DecidableEq S]`: `S` is finite; equality in `S` can be decided
* `Λ`: the bound of the rates (implicit)
* `δ`: a number (implicit)
* `Q`: an element of `Matrix S S ℝ`
* `s`: the state
* `hδ`, `hB`, `hC`: `0 ≤ δ`; `B ∈ Matrix.rowStochastic ℝ S`; `C ≤ Real.exp (-(Λ * δ))`
* `hQ`: `Q` is a matrix of rates of at most `Λ`; `hδ`: `0 ≤ δ`
* `B`: the law of a step (implicit), with `hB`: it is stochastic
* `C`: a factor (implicit), with `hC`: `C ≤ e^(-Λ δ)`
* `h`: the step has at least the part `C ((1 + Λ δ) [s = t] + δ Q s t)`
* `k`: the number of steps; `s`: the state

The result is `rowTV (exp ((k δ) • Q)) (B ^ k) s ≤ k (1 - C (1 + Λ δ))`. -/
theorem rowTV_exp_pow_le (hQ : IsGenerator Λ Q) (hδ : 0 ≤ δ) {B : Matrix S S ℝ}
    (hB : B ∈ rowStochastic ℝ S) {C : ℝ} (hC : C ≤ Real.exp (-(Λ * δ)))
    (h : ∀ s t, C * ((1 + Λ * δ) * (1 : Matrix S S ℝ) s t + δ * Q s t) ≤ B s t) (k : ℕ) (s : S) :
    rowTV (exp ((k * δ) • Q)) (B ^ k) s ≤ k * (1 - C * (1 + Λ * δ)) := by
  have e : exp ((k * δ) • Q) = exp (δ • Q) ^ k := by
    rw [← Matrix.exp_nsmul, mul_smul, Nat.cast_smul_eq_nsmul]
  rw [e]
  exact rowTV_pow_le (exp_generator_mem hQ hδ) hB (rowTV_exp_le hQ hδ hB hC h) k s

end SafeAgents.Discretise

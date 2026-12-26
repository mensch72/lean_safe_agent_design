import Trial.Levels.DiscreteTV
import Trial.Measurable.TruncatePoisson

/-!
# Trial: several clocks, and events that coincide in one step (task 6.3)

A world has finitely many parts, each with its own clock; the rates may depend on the state of the
whole world (`PartRates`). In the *asynchronous* model, in continuous time, two parts never change
at the same time. In the *synchronous* model, with the step `δ`, all parts draw their changes at
once, with the rates at the beginning of the step, so several can change in one step.

Throughout, `ι` is the type of the parts and `Y i` that of the states of part `i`, both with
finitely many elements; a state of the world is a function `s` with `s i : Y i`.

* `PartRates.gen`: the matrix of the rates of the asynchronous model, in which one part changes at a
  time; the law of its state at the time `t` is a row of `exp (t • gen)`.
* `PartRates.syncStep δ`: the synchronous step in which part `i` changes with the exact probability
  `1 - e^(-λ_i δ)` of an event of its clock. `PartRates.eulerStep δ`: with the probability `λ_i δ`.
* `rowTV_sync_le`: **if the total rate is at most `Λ`, the laws of the state after `k` steps have
  the total variation distance at most `k P(Poisson(Λ δ) ≥ 2) ≤ k (Λ δ)² / 2`.**
* `value_sync_le`: so the expected value of a function of the state at the horizon `T = k δ` errs by
  at most its range times `T Λ² δ / 2`.
* `rowTV_euler_le`, `value_euler_le`: for the Euler step the bounds are `k (Λ δ)²` and the range
  times `T Λ² δ`. The constant 1/2 is false for it
  (`Trial/Levels/DiscreteClocksEx.lean`, with an example that attains the order `δ`).

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents.Discretise

open Matrix NormedSpace Finset Truncate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Y : ι → Type} [∀ i, Fintype (Y i)]
  [∀ i, DecidableEq (Y i)]

/-! ### A world of parts -/

/-- **A world of parts with clocks**: a state of the world is a state of every part.

* `ι`: the parts
* `Y`: the states of each part -/
structure PartRates (Y : ι → Type) where
  /-- the rate at which part `i` changes to `y`, in the state `s` of the whole world -/
  rate : ∀ i, (∀ j, Y j) → Y i → ℝ
  /-- no rate is negative -/
  nonneg : ∀ i s y, 0 ≤ rate i s y
  /-- a change is a change: no rate for staying as it is -/
  self : ∀ i s, rate i s (s i) = 0

/-- **The product of laws of the parts is a law of the world**: every part draws its next state
independently of the others, given the present state of the world.

* `ι`, `Y`: the parts, the states of each part (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[(i : ι) → Fintype (Y i)]`, `[(i : ι) → DecidableEq (Y i)]`:
  `ι` is finite; equality in `ι` can be decided; each `Y i` is finite; equality in each `Y i` can be
  decided
* `h0`, `h1`: `∀ (i : ι) (s : (j : ι) → Y j) (y : Y i), 0 ≤ P i s y`; `∀ (i : ι) (s : (j : ι) → Y
  j), ∑ y, P i s y = 1`
* `P`: for each part and each state of the world the law of the part's next state (implicit), with
  `h0`: it is not negative, and `h1`: it adds up to 1

The result is that the matrix `∏ i, P i s (t i)` is stochastic. -/
theorem prod_mem_rowStochastic {P : ∀ i, (∀ j, Y j) → Y i → ℝ} (h0 : ∀ i s y, 0 ≤ P i s y)
    (h1 : ∀ i s, ∑ y, P i s y = 1) :
    (fun s t => ∏ i, P i s (t i) : Matrix (∀ i, Y i) (∀ i, Y i) ℝ)
      ∈ rowStochastic ℝ (∀ i, Y i) := by
  refine mem_rowStochastic_iff_sum.2 ⟨fun s t => prod_nonneg fun i _ => h0 i s (t i), fun s => ?_⟩
  have h := prod_univ_sum (fun i => (univ : Finset (Y i))) fun i y => P i s y
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  exact prod_eq_one fun i _ => h1 i s

namespace PartRates

variable (R : PartRates Y)

/-- the rate at which part `i` changes at all.

* `ι`, `Y`: the parts, the states of each part (implicit)
* `[(i : ι) → Fintype (Y i)]`: each `Y i` is finite
* `i`: an index
* `s`: the state at the beginning
* `R`: the world; `i`: the part; `s`: the state of the world

The result is the sum of the rates of its changes. -/
def out (i : ι) (s : ∀ j, Y j) : ℝ := ∑ y, R.rate i s y

/-- the total rate of all parts.

* `ι`, `Y`: the parts, the states of each part (implicit)
* `[Fintype ι]`, `[(i : ι) → Fintype (Y i)]`: `ι` is finite; each `Y i` is finite
* `s`: the state at the beginning
* `R`: the world; `s`: the state of the world

The result is the rate at which some part changes. -/
def total (s : ∀ j, Y j) : ℝ := ∑ i, R.out i s

/-- **The rates of the asynchronous model**: one part changes at a time.

* `ι`, `Y`: the parts, the states of each part (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[(i : ι) → Fintype (Y i)]`, `[(i : ι) → DecidableEq (Y i)]`:
  `ι` is finite; equality in `ι` can be decided; each `Y i` is finite; equality in each `Y i` can be
  decided
* `R`: the world

The result is the matrix whose entry for `s ≠ t` is the sum, over the parts `i` such that `t`
differs from `s` in the part `i` only, of the rate at which `i` changes to `t i`; on the diagonal it
is minus the total rate. -/
def gen : Matrix (∀ i, Y i) (∀ i, Y i) ℝ := fun s t =>
  (∑ i, if ∀ j, j ≠ i → t j = s j then R.rate i s (t i) else 0) - if s = t then R.total s else 0

/-- **The synchronous step**: in the time `δ` the clock of part `i` rings with the probability
`1 - e^(-λ_i δ)`, and then the part changes according to its rates, all rates taken at the state `s`
at the beginning of the step. Several parts can change in the same step; one part changes at most
once.

* `ι`, `Y`: the parts, the states of each part (implicit)
* `[(i : ι) → Fintype (Y i)]`, `[(i : ι) → DecidableEq (Y i)]`: each `Y i` is finite; equality in
  each `Y i` can be decided
* `δ`: a number
* `i`: an index
* `s`: the state at the beginning
* `y`: an element of `Y i`
* `R`: the world; `δ`: the step; `i`: the part; `s`: the state of the world at the beginning; `y`:
  the state of the part at the end

The result is the probability of `y`. -/
noncomputable def partStep (δ : ℝ) (i : ι) (s : ∀ j, Y j) (y : Y i) : ℝ :=
  if y = s i then Real.exp (-(R.out i s * δ))
    else (1 - Real.exp (-(R.out i s * δ))) * (R.rate i s y / R.out i s)

/-- **The synchronous model**: one step of all parts, independently given the present state.

* `ι`, `Y`: the parts, the states of each part (implicit)
* `[Fintype ι]`, `[(i : ι) → Fintype (Y i)]`, `[(i : ι) → DecidableEq (Y i)]`: `ι` is finite; each
  `Y i` is finite; equality in each `Y i` can be decided
* `δ`: a number
* `R`: the world; `δ`: the step

The result is the matrix of the probabilities of the next state of the world. -/
noncomputable def syncStep (δ : ℝ) : Matrix (∀ i, Y i) (∀ i, Y i) ℝ :=
  fun s t => ∏ i, R.partStep δ i s (t i)

/-- the step of one part in the Euler variant: it changes to `y` with the probability `rate δ`.

* `ι`, `Y`: the parts, the states of each part (implicit)
* `[(i : ι) → Fintype (Y i)]`, `[(i : ι) → DecidableEq (Y i)]`: each `Y i` is finite; equality in
  each `Y i` can be decided
* `δ`: a number
* `i`: an index
* `s`: the state at the beginning
* `y`: an element of `Y i`
* `R`: the world; `δ`: the step; `i`: the part; `s`: the state of the world at the beginning; `y`:
  the state of the part at the end

The result is the probability of `y` (if `λ_i δ ≤ 1`). -/
def eulerPart (δ : ℝ) (i : ι) (s : ∀ j, Y j) (y : Y i) : ℝ :=
  if y = s i then 1 - R.out i s * δ else R.rate i s y * δ

/-- **The synchronous model, Euler variant.**

* `ι`, `Y`: the parts, the states of each part (implicit)
* `[Fintype ι]`, `[(i : ι) → Fintype (Y i)]`, `[(i : ι) → DecidableEq (Y i)]`: `ι` is finite; each
  `Y i` is finite; equality in each `Y i` can be decided
* `δ`: a number
* `R`: the world; `δ`: the step

The result is the matrix of the probabilities of the next state of the world. -/
def eulerStep (δ : ℝ) : Matrix (∀ i, Y i) (∀ i, Y i) ℝ :=
  fun s t => ∏ i, R.eulerPart δ i s (t i)

variable {R} {Λ δ : ℝ}

omit [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (Y i)] in
/-- the rates of a part are not negative, so neither is their sum.

* `ι`, `Y`: the parts, the states of each part (implicit)
* `[(i : ι) → Fintype (Y i)]`: each `Y i` is finite
* `i`: an index
* `s`: the state at the beginning
* `R`: the world (implicit); `i`: the part; `s`: the state of the world

The result is `0 ≤ R.out i s`. -/
theorem out_nonneg (i : ι) (s : ∀ j, Y j) : 0 ≤ R.out i s := sum_nonneg fun y _ => R.nonneg i s y

omit [DecidableEq ι] [∀ i, DecidableEq (Y i)] in
/-- the total rate is not negative.

* `ι`, `Y`: the parts, the states of each part (implicit)
* `[Fintype ι]`, `[(i : ι) → Fintype (Y i)]`: `ι` is finite; each `Y i` is finite
* `s`: the state at the beginning
* `R`: the world (implicit); `s`: the state of the world

The result is `0 ≤ R.total s`. -/
theorem total_nonneg (s : ∀ j, Y j) : 0 ≤ R.total s := sum_nonneg fun i _ => out_nonneg i s

omit [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (Y i)] in
/-- one rate is at most the rate of the part.

* `ι`, `Y`: the parts, the states of each part (implicit)
* `[(i : ι) → Fintype (Y i)]`: each `Y i` is finite
* `i`: an index
* `s`: the state at the beginning
* `y`: an element of `Y i`
* `R`: the world (implicit); `i`: the part; `s`: the state of the world; `y`: the next state

The result is `R.rate i s y ≤ R.out i s`. -/
theorem rate_le_out (i : ι) (s : ∀ j, Y j) (y : Y i) : R.rate i s y ≤ R.out i s :=
  single_le_sum (f := fun y => R.rate i s y) (fun y _ => R.nonneg i s y) (mem_univ y)

/-- the states that differ from `s` in the part `i` only are the states of this part.

* `ι`, `Y`: the parts, the states of each part (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[(i : ι) → Fintype (Y i)]`, `[(i : ι) → DecidableEq (Y i)]`:
  `ι` is finite; equality in `ι` can be decided; each `Y i` is finite; equality in each `Y i` can be
  decided
* `s`: the state at the beginning
* `f`: an element of `Y i → ℝ`
* `i`: the part; `s`: the state of the world; `f`: a function of the state of the part

The result is that the sum over these states of the world is the sum over the states of `i`. -/
theorem sum_one_part (i : ι) (s : ∀ j, Y j) (f : Y i → ℝ) :
    ∑ t : ∀ j, Y j, (if ∀ j, j ≠ i → t j = s j then f (t i) else 0) = ∑ y, f y := by
  rw [← sum_filter]
  refine sum_nbij' (fun t => t i) (fun y => Function.update s i y) (fun _ _ => mem_univ _)
    (fun y _ => mem_filter.2 ⟨mem_univ _, fun j hj => Function.update_of_ne hj _ _⟩)
    (fun t ht => ?_) (fun y _ => Function.update_self _ _ _) fun _ _ => rfl
  funext j
  by_cases hj : j = i
  · subst hj
    exact Function.update_self _ _ _
  · rw [Function.update_of_ne hj]
    exact ((mem_filter.1 ht).2 j hj).symm

/-- the diagonal of the rates.

* `ι`, `Y`: the parts, the states of each part (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[(i : ι) → Fintype (Y i)]`, `[(i : ι) → DecidableEq (Y i)]`:
  `ι` is finite; equality in `ι` can be decided; each `Y i` is finite; equality in each `Y i` can be
  decided
* `s`: the state at the beginning
* `R`: the world (implicit); `s`: the state of the world

The result is `R.gen s s = -R.total s`. -/
theorem gen_self (s : ∀ j, Y j) : R.gen s s = -R.total s := by
  simp [gen, R.self]

/-- **The rates of the asynchronous model are rates** of at most `Λ`, if the total rate is.

* `ι`, `Y`: the parts, the states of each part (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[(i : ι) → Fintype (Y i)]`, `[(i : ι) → DecidableEq (Y i)]`:
  `ι` is finite; equality in `ι` can be decided; each `Y i` is finite; equality in each `Y i` can be
  decided
* `hΛ`: `∀ (s : (j : ι) → Y j), R.total s ≤ Λ`
* `R`: the world (implicit)
* `Λ`: the bound (implicit), with `hΛ`: `R.total s ≤ Λ` at every state

The result is `IsGenerator Λ R.gen`. -/
theorem isGenerator_gen (hΛ : ∀ s, R.total s ≤ Λ) : IsGenerator Λ R.gen where
  off s t h := by
    rw [gen, ite_eq_right h, sub_zero]
    exact sum_nonneg fun i _ => by split_ifs <;> [exact R.nonneg _ _ _; exact le_rfl]
  row s := by
    simp only [gen]
    rw [sum_sub_distrib, sum_comm, sum_congr rfl fun i _ => sum_one_part i s fun y => R.rate i s y]
    simp [total, out]
  exit s := by
    rw [gen_self, neg_neg]
    exact hΛ s

/-- **The criterion for a synchronous step**: it is enough to compare the chance that no part
changes, and for each part the chance that this part alone changes.

* `ι`, `Y`: the parts, the states of each part (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[(i : ι) → Fintype (Y i)]`, `[(i : ι) → DecidableEq (Y i)]`:
  `ι` is finite; equality in `ι` can be decided; each `Y i` is finite; equality in each `Y i` can be
  decided
* `Λ`, `δ`, `C`: a number (implicit)
* `h0`: `∀ (i : ι) (y : Y i), 0 ≤ P i y`
* `R`: the world (implicit); `Λ`, `δ`: the bound of the rates and the step (implicit)
* `P`: for each part the law of its next state (implicit), with `h0`: it is not negative
* `s`: the state of the world (implicit); `C`: a factor (implicit)
* `hstay`: `C (1 + Λ δ - δ total) ≤ ∏ i, P i (s i)`
* `hone`: `C (δ rate) ≤ P i y ∏_{j ≠ i} P j (s j)` for `y ≠ s i`
* `t`: the next state of the world

The result is the hypothesis of `rowTV_exp_le` at `s` and `t`. -/
theorem common_le_prod {P : ∀ i, Y i → ℝ} (h0 : ∀ i y, 0 ≤ P i y) {s : ∀ j, Y j} {C : ℝ}
    (hstay : C * (1 + Λ * δ - δ * R.total s) ≤ ∏ i, P i (s i))
    (hone : ∀ i y, y ≠ s i → C * (δ * R.rate i s y) ≤ P i y * ∏ j ∈ univ.erase i, P j (s j))
    (t : ∀ j, Y j) :
    C * ((1 + Λ * δ) * (1 : Matrix (∀ i, Y i) (∀ i, Y i) ℝ) s t + δ * R.gen s t)
      ≤ ∏ i, P i (t i) := by
  by_cases h : s = t
  · subst h
    rw [Matrix.one_apply_eq, gen_self]
    linarith
  rw [Matrix.one_apply_ne h, mul_zero, zero_add, gen, ite_eq_right h, sub_zero]
  by_cases hi : ∃ i, ∀ j, j ≠ i → t j = s j
  · obtain ⟨i, hi⟩ := hi
    have hti : t i ≠ s i := fun hti => h (funext fun j => by
      by_cases hj : j = i
      · subst hj
        exact hti.symm
      · exact (hi j hj).symm)
    rw [sum_eq_single i (fun i' _ hne => ite_eq_right fun h' => hti (h' i (Ne.symm hne)))
      (fun h' => absurd (mem_univ i) h'), ite_eq_left hi, ← mul_prod_erase univ _ (mem_univ i)]
    refine (hone i (t i) hti).trans (le_of_eq ?_)
    congr 1
    exact prod_congr rfl fun j hj => by rw [hi j (ne_of_mem_erase hj)]
  · rw [sum_eq_zero fun i _ => ite_eq_right fun h' => hi ⟨i, h'⟩, mul_zero, mul_zero]
    exact prod_nonneg fun i _ => h0 i (t i)

/-! ### The step with exact probabilities -/

omit [Fintype ι] [DecidableEq ι] in
/-- the step of a part is a law.

* `ι`, `Y`: the parts, the states of each part (implicit)
* `[(i : ι) → Fintype (Y i)]`, `[(i : ι) → DecidableEq (Y i)]`: each `Y i` is finite; equality in
  each `Y i` can be decided
* `δ`: a number (implicit)
* `s`: the state at the beginning
* `hδ`: `0 ≤ δ`
* `R`: the world (implicit); `δ`: the step (implicit), with `hδ`: `0 ≤ δ`
* `i`: the part; `s`: the state of the world

The result is that the probabilities are not negative and add up to 1. -/
theorem partStep_law (hδ : 0 ≤ δ) (i : ι) (s : ∀ j, Y j) :
    (∀ y, 0 ≤ R.partStep δ i s y) ∧ ∑ y, R.partStep δ i s y = 1 := by
  have h1 : Real.exp (-(R.out i s * δ)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (out_nonneg i s) hδ))
  refine ⟨fun y => ?_, ?_⟩
  · rw [partStep]
    split_ifs
    · exact (Real.exp_pos _).le
    · exact mul_nonneg (sub_nonneg.2 h1) (div_nonneg (R.nonneg _ _ _) (out_nonneg i s))
  · have h2 : ∀ y, R.partStep δ i s y = (if y = s i then Real.exp (-(R.out i s * δ)) else 0)
        + (1 - Real.exp (-(R.out i s * δ))) * (R.rate i s y / R.out i s) := fun y => by
      rw [partStep]
      split_ifs with h
      · subst h
        rw [R.self, zero_div, mul_zero, add_zero]
      · rw [zero_add]
    rw [sum_congr rfl fun y _ => h2 y, sum_add_distrib, ← mul_sum, ← sum_div,
      sum_ite_eq' univ (s i), ite_eq_left (mem_univ _)]
    change _ + _ * (R.out i s / R.out i s) = 1
    by_cases h0 : R.out i s = 0
    · simp [h0]
    · rw [div_self h0]
      ring

/-- **The synchronous step has the common part** with the factor `e^(-Λ δ)`.

* `ι`, `Y`: the parts, the states of each part (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[(i : ι) → Fintype (Y i)]`, `[(i : ι) → DecidableEq (Y i)]`:
  `ι` is finite; equality in `ι` can be decided; each `Y i` is finite; equality in each `Y i` can be
  decided
* `hΛ`, `hδ`: `∀ (s : (j : ι) → Y j), R.total s ≤ Λ`; `0 ≤ δ`
* `R`: the world (implicit)
* `Λ`: a bound of the total rate (implicit), with `hΛ`
* `δ`: the step (implicit), with `hδ`: `0 ≤ δ`
* `s`, `t`: the states of the world before and after the step

The result is the hypothesis of `rowTV_exp_le`. -/
theorem common_le_sync (hΛ : ∀ s, R.total s ≤ Λ) (hδ : 0 ≤ δ) (s t : ∀ j, Y j) :
    Real.exp (-(Λ * δ)) * ((1 + Λ * δ) * (1 : Matrix (∀ i, Y i) (∀ i, Y i) ℝ) s t + δ * R.gen s t)
      ≤ R.syncStep δ s t := by
  have hstay : ∀ i, R.partStep δ i s (s i) = Real.exp (-(R.out i s * δ)) := fun i => by
    rw [partStep, ite_eq_left rfl]
  have htot : R.total s * δ ≤ Λ * δ := mul_le_mul_of_nonneg_right (hΛ s) hδ
  refine common_le_prod (fun i y => (partStep_law hδ i s).1 y) ?_ (fun i y hy => ?_) t
  · rw [prod_congr rfl fun i _ => hstay i, ← Real.exp_sum, sum_neg_distrib, ← sum_mul]
    change _ ≤ Real.exp (-(R.total s * δ))
    have h1 : 1 + Λ * δ - δ * R.total s ≤ Real.exp (Λ * δ - R.total s * δ) := by
      linarith [Real.add_one_le_exp (Λ * δ - R.total s * δ)]
    refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add]
    ring_nf
  · have hr := R.nonneg i s y
    have ho := out_nonneg (R := R) i s
    -- the clock of `i` rings, and the part changes to `y`
    have h1 : δ * R.rate i s y * Real.exp (-(R.out i s * δ)) ≤ R.partStep δ i s y := by
      rw [partStep, ite_eq_right hy]
      rcases ho.eq_or_lt with h0 | h0
      · have : R.rate i s y = 0 := le_antisymm (h0 ▸ rate_le_out i s y) hr
        simp [this]
      · have h2 : R.out i s * δ * Real.exp (-(R.out i s * δ))
            ≤ 1 - Real.exp (-(R.out i s * δ)) := by
          have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (R.out i s * δ))
            (Real.exp_pos (-(R.out i s * δ))).le
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h3
          linarith
        have h4 := mul_le_mul_of_nonneg_right h2 (div_nonneg hr ho)
        refine le_trans (le_of_eq ?_) h4
        field_simp
    have h5 : ∏ j ∈ univ.erase i, R.partStep δ j s (s j)
        = Real.exp (-(R.total s * δ) + R.out i s * δ) := by
      rw [prod_congr rfl fun j _ => hstay j, ← Real.exp_sum, sum_neg_distrib, ← sum_mul]
      have h6 := add_sum_erase univ (fun j => R.out j s) (mem_univ i)
      change _ = R.total s at h6
      rw [← h6]
      ring_nf
    rw [h5]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
    rw [mul_assoc, ← Real.exp_add, mul_comm (Real.exp _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mul_nonneg hδ hr)
    linarith

/-- the synchronous model has laws of the next state.

* `ι`, `Y`: the parts, the states of each part (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[(i : ι) → Fintype (Y i)]`, `[(i : ι) → DecidableEq (Y i)]`:
  `ι` is finite; equality in `ι` can be decided; each `Y i` is finite; equality in each `Y i` can be
  decided
* `δ`: a number (implicit)
* `hδ`: `0 ≤ δ`
* `R`: the world (implicit); `δ`: the step (implicit), with `hδ`: `0 ≤ δ`

The result is `R.syncStep δ ∈ rowStochastic ℝ _`. -/
theorem syncStep_mem (hδ : 0 ≤ δ) : R.syncStep δ ∈ rowStochastic ℝ (∀ i, Y i) :=
  prod_mem_rowStochastic (P := R.partStep δ) (fun i s y => (partStep_law hδ i s).1 y)
    fun i s => (partStep_law hδ i s).2

/-- **Events that coincide in one step**: the laws of the state of the synchronous and of the
asynchronous model after `k` steps.

* `ι`, `Y`: the parts, the states of each part (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[(i : ι) → Fintype (Y i)]`, `[(i : ι) → DecidableEq (Y i)]`:
  `ι` is finite; equality in `ι` can be decided; each `Y i` is finite; equality in each `Y i` can be
  decided
* `s`: the state at the beginning
* `hΛ`, `hδ`: `∀ (s : (j : ι) → Y j), R.total s ≤ Λ`; `0 ≤ δ`
* `R`: the world, its rates depending on the state of the whole world (implicit)
* `Λ`: a bound of the total rate of all parts (implicit), with `hΛ`
* `δ`: the step (implicit), with `hδ`: `0 ≤ δ`
* `k`: the number of steps; `s`: the state at the beginning

The result is that the total variation distance is at most `k` times the probability of at least two
events of a clock of the rate `Λ` in one step, and this is at most `k (Λ δ)² / 2`. -/
theorem rowTV_sync_le (hΛ : ∀ s, R.total s ≤ Λ) (hδ : 0 ≤ δ) (k : ℕ) (s : ∀ j, Y j) :
    rowTV (exp ((k * δ) • R.gen)) (R.syncStep δ ^ k) s ≤ k * poissonTail (Λ * δ) 2 ∧
      k * poissonTail (Λ * δ) 2 ≤ k * ((Λ * δ) ^ 2 / 2) := by
  have h0 : 0 ≤ Λ * δ := mul_nonneg ((total_nonneg s).trans (hΛ s)) hδ
  constructor
  · rw [poissonTail_two]
    exact rowTV_exp_pow_le (isGenerator_gen hΛ) hδ (syncStep_mem hδ) le_rfl
      (common_le_sync hΛ hδ) k s
  · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)
    simpa using poissonTail_le h0 2

/-- **The error of an expected value over a horizon** `T = k δ`.

* `ι`, `Y`: the parts, the states of each part (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[(i : ι) → Fintype (Y i)]`, `[(i : ι) → DecidableEq (Y i)]`:
  `ι` is finite; equality in `ι` can be decided; each `Y i` is finite; equality in each `Y i` can be
  decided
* `lo`, `hi`: a number (implicit)
* `k`: a natural number (implicit)
* `hΛ`, `hδ`, `hf`, `hT`: `∀ (s : (j : ι) → Y j), R.total s ≤ Λ`; `0 ≤ δ`; `∀ (t : (i : ι) → Y i),
  lo ≤ f t ∧ f t ≤ hi`; `T = ↑k * δ`
* `R`: the world (implicit)
* `Λ`: a bound of the total rate of all parts (implicit), with `hΛ`
* `δ`: the step (implicit), with `hδ`: `0 ≤ δ`
* `f`: a function of the state at the horizon (implicit), with `hf`: its values lie in `[lo, hi]`
* `T`: the horizon (implicit); `k`: the number of steps (implicit), with `hT`: `T = k δ`
* `s`: the state at the beginning

The result is that the expected values of `f` in the asynchronous and in the synchronous model
differ by at most `(hi - lo) * (T Λ² δ / 2)`. -/
theorem value_sync_le (hΛ : ∀ s, R.total s ≤ Λ) (hδ : 0 ≤ δ) {f : (∀ i, Y i) → ℝ} {lo hi : ℝ}
    (hf : ∀ t, lo ≤ f t ∧ f t ≤ hi) {T : ℝ} {k : ℕ} (hT : T = k * δ) (s : ∀ j, Y j) :
    |(exp (T • R.gen) *ᵥ f) s - (R.syncStep δ ^ k *ᵥ f) s|
      ≤ (hi - lo) * (T * Λ ^ 2 * δ / 2) := by
  have h1 := rowTV_sync_le hΛ hδ k s
  have h2 := abs_mulVec_sub_le (exp_generator_mem (isGenerator_gen hΛ)
    (mul_nonneg (Nat.cast_nonneg k) hδ)) (pow_mem (syncStep_mem (R := R) hδ) k) hf s
  have h3 : 0 ≤ hi - lo := sub_nonneg.2 ((hf s).1.trans (hf s).2)
  rw [hT]
  refine h2.trans ((mul_le_mul_of_nonneg_left (h1.1.trans h1.2) h3).trans (le_of_eq ?_))
  ring

/-! ### The Euler step -/

omit [Fintype ι] [DecidableEq ι] in
/-- the step of a part in the Euler variant is a law, if the probabilities are.

* `ι`, `Y`: the parts, the states of each part (implicit)
* `[(i : ι) → Fintype (Y i)]`, `[(i : ι) → DecidableEq (Y i)]`: each `Y i` is finite; equality in
  each `Y i` can be decided
* `δ`: a number (implicit)
* `s`: the state at the beginning
* `hδ`, `h1`: `0 ≤ δ`; `R.out i s * δ ≤ 1`
* `R`: the world (implicit); `δ`: the step (implicit), with `hδ`: `0 ≤ δ`
* `i`: the part; `s`: the state of the world, with `h1`: `λ_i δ ≤ 1`

The result is that the probabilities are not negative and add up to 1. -/
theorem eulerPart_law (hδ : 0 ≤ δ) (i : ι) (s : ∀ j, Y j) (h1 : R.out i s * δ ≤ 1) :
    (∀ y, 0 ≤ R.eulerPart δ i s y) ∧ ∑ y, R.eulerPart δ i s y = 1 := by
  refine ⟨fun y => ?_, ?_⟩
  · rw [eulerPart]
    split_ifs
    · linarith
    · exact mul_nonneg (R.nonneg _ _ _) hδ
  · have h2 : ∀ y, R.eulerPart δ i s y
        = (if y = s i then 1 - R.out i s * δ else 0) + R.rate i s y * δ := fun y => by
      rw [eulerPart]
      split_ifs with h
      · subst h
        rw [R.self, zero_mul, add_zero]
      · rw [zero_add]
    rw [sum_congr rfl fun y _ => h2 y, sum_add_distrib, ← sum_mul, sum_ite_eq' univ (s i),
      ite_eq_left (mem_univ _)]
    change _ + R.out i s * δ = 1
    ring

omit [Fintype ι] in
/-- a product of numbers `1 - x_i` with `0 ≤ x_i ≤ 1` is at least `1 - ∑ x_i`.

* `ι`: the parts (implicit)
* `[DecidableEq ι]`: equality in `ι` can be decided
* `h0`, `h1`: `∀ (i : ι), 0 ≤ x i`; `∀ (i : ι), x i ≤ 1`
* `x`: the numbers (implicit), with `h0`: `0 ≤ x i` and `h1`: `x i ≤ 1`
* `A`: the finite set of indices

The result is `1 - ∑ i ∈ A, x i ≤ ∏ i ∈ A, (1 - x i)`. -/
theorem one_sub_sum_le_prod {x : ι → ℝ} (h0 : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i ≤ 1) (A : Finset ι) :
    1 - ∑ i ∈ A, x i ≤ ∏ i ∈ A, (1 - x i) := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert i A hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have h2 := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 (h1 i))
    have h3 : 0 ≤ x i * ∑ j ∈ A, x j := mul_nonneg (h0 i) (sum_nonneg fun j _ => h0 j)
    linarith

/-- **The Euler step has the common part** with the factor `1 - Λ δ`.

* `ι`, `Y`: the parts, the states of each part (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[(i : ι) → Fintype (Y i)]`, `[(i : ι) → DecidableEq (Y i)]`:
  `ι` is finite; equality in `ι` can be decided; each `Y i` is finite; equality in each `Y i` can be
  decided
* `hΛ`, `hδ`, `h1`: `∀ (s : (j : ι) → Y j), R.total s ≤ Λ`; `0 ≤ δ`; `Λ * δ ≤ 1`
* `R`: the world (implicit)
* `Λ`: a bound of the total rate (implicit), with `hΛ`
* `δ`: the step (implicit), with `hδ`: `0 ≤ δ` and `h1`: `Λ δ ≤ 1`
* `s`, `t`: the states of the world before and after the step

The result is the hypothesis of `rowTV_exp_le`. -/
theorem common_le_euler (hΛ : ∀ s, R.total s ≤ Λ) (hδ : 0 ≤ δ) (h1 : Λ * δ ≤ 1) (s t : ∀ j, Y j) :
    (1 - Λ * δ) * ((1 + Λ * δ) * (1 : Matrix (∀ i, Y i) (∀ i, Y i) ℝ) s t + δ * R.gen s t)
      ≤ R.eulerStep δ s t := by
  have hle : ∀ i, R.out i s ≤ R.total s := fun i =>
    single_le_sum (f := fun i => R.out i s) (fun i _ => out_nonneg i s) (mem_univ i)
  have htot : R.total s * δ ≤ Λ * δ := mul_le_mul_of_nonneg_right (hΛ s) hδ
  have hx0 : ∀ i, 0 ≤ R.out i s * δ := fun i => mul_nonneg (out_nonneg i s) hδ
  have hx1 : ∀ i, R.out i s * δ ≤ 1 := fun i =>
    ((mul_le_mul_of_nonneg_right (hle i) hδ).trans htot).trans h1
  have hstay : ∀ i, R.eulerPart δ i s (s i) = 1 - R.out i s * δ := fun i => by
    rw [eulerPart, ite_eq_left rfl]
  refine common_le_prod (fun i y => (eulerPart_law hδ i s (hx1 i)).1 y) ?_ (fun i y hy => ?_) t
  · rw [prod_congr rfl fun i _ => hstay i]
    refine le_trans ?_ (one_sub_sum_le_prod hx0 hx1 univ)
    rw [← sum_mul]
    change _ ≤ 1 - R.total s * δ
    have h2 : 0 ≤ Λ * δ := (mul_nonneg (total_nonneg s) hδ).trans htot
    nlinarith [mul_nonneg h2 (sub_nonneg.2 htot)]
  · rw [prod_congr rfl fun j _ => hstay j, eulerPart, ite_eq_right hy]
    have h3 := one_sub_sum_le_prod hx0 hx1 (univ.erase i)
    have h4 : ∑ j ∈ univ.erase i, R.out j s * δ ≤ R.total s * δ := by
      rw [total, sum_mul]
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ => hx0 j
    have h5 := mul_le_mul_of_nonneg_left (show 1 - Λ * δ ≤ _ by linarith)
      (mul_nonneg (R.nonneg i s y) hδ)
    linarith

/-- the Euler model has laws of the next state, if the step is short enough.

* `ι`, `Y`: the parts, the states of each part (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[(i : ι) → Fintype (Y i)]`, `[(i : ι) → DecidableEq (Y i)]`:
  `ι` is finite; equality in `ι` can be decided; each `Y i` is finite; equality in each `Y i` can be
  decided
* `hΛ`, `hδ`, `h1`: `∀ (s : (j : ι) → Y j), R.total s ≤ Λ`; `0 ≤ δ`; `Λ * δ ≤ 1`
* `R`: the world (implicit)
* `Λ`: a bound of the total rate of all parts (implicit), with `hΛ`
* `δ`: the step (implicit), with `hδ`: `0 ≤ δ` and `h1`: `Λ δ ≤ 1`

The result is `R.eulerStep δ ∈ rowStochastic ℝ _`. -/
theorem eulerStep_mem (hΛ : ∀ s, R.total s ≤ Λ) (hδ : 0 ≤ δ) (h1 : Λ * δ ≤ 1) :
    R.eulerStep δ ∈ rowStochastic ℝ (∀ i, Y i) := by
  have hx1 : ∀ i s, R.out i s * δ ≤ 1 := fun i s =>
    ((mul_le_mul_of_nonneg_right ((single_le_sum (f := fun i => R.out i s)
      (fun i _ => out_nonneg i s) (mem_univ i)).trans (hΛ s)) hδ)).trans h1
  exact prod_mem_rowStochastic (P := R.eulerPart δ)
    (fun i s y => (eulerPart_law hδ i s (hx1 i s)).1 y)
    fun i s => (eulerPart_law hδ i s (hx1 i s)).2

/-- **The Euler variant**: twice the bound, to first order.

* `ι`, `Y`: the parts, the states of each part (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[(i : ι) → Fintype (Y i)]`, `[(i : ι) → DecidableEq (Y i)]`:
  `ι` is finite; equality in `ι` can be decided; each `Y i` is finite; equality in each `Y i` can be
  decided
* `s`: the state at the beginning
* `hΛ`, `hδ`, `h1`: `∀ (s : (j : ι) → Y j), R.total s ≤ Λ`; `0 ≤ δ`; `Λ * δ ≤ 1`
* `R`: the world (implicit)
* `Λ`: a bound of the total rate of all parts (implicit), with `hΛ`
* `δ`: the step (implicit), with `hδ`: `0 ≤ δ` and `h1`: `Λ δ ≤ 1`
* `k`: the number of steps; `s`: the state at the beginning

The result is that the total variation distance after `k` steps is at most `k (Λ δ)²`. -/
theorem rowTV_euler_le (hΛ : ∀ s, R.total s ≤ Λ) (hδ : 0 ≤ δ) (h1 : Λ * δ ≤ 1) (k : ℕ)
    (s : ∀ j, Y j) :
    rowTV (exp ((k * δ) • R.gen)) (R.eulerStep δ ^ k) s ≤ k * (Λ * δ) ^ 2 := by
  refine (rowTV_exp_pow_le (isGenerator_gen hΛ) hδ (eulerStep_mem hΛ hδ h1) (C := 1 - Λ * δ)
    (Real.one_sub_le_exp_neg _) (common_le_euler hΛ hδ h1) k s).trans (le_of_eq ?_)
  ring

/-- **The error of an expected value over a horizon**, Euler variant.

* `ι`, `Y`: the parts, the states of each part (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[(i : ι) → Fintype (Y i)]`, `[(i : ι) → DecidableEq (Y i)]`:
  `ι` is finite; equality in `ι` can be decided; each `Y i` is finite; equality in each `Y i` can be
  decided
* `lo`, `hi`: a number (implicit)
* `k`: a natural number (implicit)
* `hΛ`, `hδ`, `h1`, `hf`: `∀ (s : (j : ι) → Y j), R.total s ≤ Λ`; `0 ≤ δ`; `Λ * δ ≤ 1`; `∀ (t : (i :
  ι) → Y i), lo ≤ f t ∧ f t ≤ hi`
* `hT`: `T = ↑k * δ`
* `R`: the world (implicit)
* `Λ`: a bound of the total rate of all parts (implicit), with `hΛ`
* `δ`: the step (implicit), with `hδ`: `0 ≤ δ` and `h1`: `Λ δ ≤ 1`
* `f`: a function of the state at the horizon (implicit), with `hf`: its values lie in `[lo, hi]`
* `T`: the horizon (implicit); `k`: the number of steps (implicit), with `hT`: `T = k δ`
* `s`: the state at the beginning

The result is that the expected values of `f` in the asynchronous and in the Euler model differ by
at most `(hi - lo) * (T Λ² δ)`. -/
theorem value_euler_le (hΛ : ∀ s, R.total s ≤ Λ) (hδ : 0 ≤ δ) (h1 : Λ * δ ≤ 1)
    {f : (∀ i, Y i) → ℝ} {lo hi : ℝ} (hf : ∀ t, lo ≤ f t ∧ f t ≤ hi) {T : ℝ} {k : ℕ}
    (hT : T = k * δ) (s : ∀ j, Y j) :
    |(exp (T • R.gen) *ᵥ f) s - (R.eulerStep δ ^ k *ᵥ f) s| ≤ (hi - lo) * (T * Λ ^ 2 * δ) := by
  have h2 := abs_mulVec_sub_le (exp_generator_mem (isGenerator_gen hΛ)
    (mul_nonneg (Nat.cast_nonneg k) hδ)) (pow_mem (eulerStep_mem hΛ hδ h1) k) hf s
  have h3 : 0 ≤ hi - lo := sub_nonneg.2 ((hf s).1.trans (hf s).2)
  rw [hT]
  refine h2.trans ((mul_le_mul_of_nonneg_left (rowTV_euler_le hΛ hδ h1 k s) h3).trans
    (le_of_eq ?_))
  ring

end PartRates

end SafeAgents.Discretise

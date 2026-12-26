import Mathlib.Analysis.Complex.ExponentialBounds
import Trial.Levels.DiscreteClocks

/-!
# Trial: examples for several clocks (task 6.3)

* **The last seat** (`seat`): two people reach for one seat, each at the rate 1 as long as it is
  free. In the asynchronous model they never both have it (`seat_async`). In the synchronous model
  both take it in one step with a probability of order `δ`: at the horizon `T = k δ` it is exactly
  `(1 - e^(-δ))/(1 + e^(-δ)) (1 - e^(-2 T))` (`seat_sync`), at least `δ/4 (1 - e^(-2 T))` for
  `δ ≤ 1`. So **the order `δ` of the bound `T Λ² δ / 2` is attained** (`seat_order`), here with
  `Λ = 2`: the error lies between `δ/4 (1 - e^(-2 T))` and `2 T δ`.
* **The switch** (`switch`): one part that flips at the rate 1. For the Euler step the bound
  `(Λ δ)² / 2` per step is false (`EulerHalfBound`, `not_eulerHalfBound`): with `δ = 1/2` the
  distance is `1/(2 e) > 1/8`. The bound `(Λ δ)²` holds (`PartRates.rowTV_euler_le`).

**Status**: examples; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents.Discretise

open Matrix NormedSpace Finset

/-! ### The last seat -/

/-- **The last seat**: the parts are two people (`Bool`); the state of a person is whether they have
the seat. A person takes it at the rate 1 if nobody has it.

The result is the world of the two people. -/
def seat : PartRates (fun _ : Bool => Bool) where
  rate i s y := if s i = false ∧ s (!i) = false ∧ y = true then 1 else 0
  nonneg i s y := by split_ifs <;> norm_num
  self i s := by
    rw [ite_eq_right]
    rintro ⟨h1, -, h2⟩
    rw [h1] at h2
    exact Bool.false_ne_true h2

/-- a state of the two people.

* `a`: whether the person `false` has the seat
* `b`: whether the person `true` has the seat

The result is the state. -/
def two (a b : Bool) : Bool → Bool := fun i => cond i b a

/-- the four states.

* `f`: a function of the state

The result is its sum over the four states. -/
theorem sum_two (f : (Bool → Bool) → ℝ) : ∑ s, f s
    = f (two true true) + f (two true false) + (f (two false true) + f (two false false)) := by
  have h : ∀ p : Bool × Bool, (Equiv.boolArrowEquivProd Bool).symm p = two p.1 p.2 := fun p => by
    funext i
    cases i <;> rfl
  rw [← (Equiv.boolArrowEquivProd Bool).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.sum_bool, Fintype.sum_bool]
  simp only [h]

/-- every state is one of the four.

* `s`: the state

The result is `s = two (s false) (s true)`. -/
theorem eq_two (s : Bool → Bool) : s = two (s false) (s true) := by
  funext i
  cases i <;> rfl

/-- the rate of a person: 1 if the seat is free, else 0.

* `a`, `b`: one of two cases
* `i`: the person; `a`, `b`: who has the seat

The result is the rate. -/
theorem seat_out (i a b : Bool) :
    seat.out i (two a b) = if a = false ∧ b = false then 1 else 0 := by
  cases i <;> cases a <;> cases b <;> simp [PartRates.out, seat, two]

/-- the total rate is 2 if the seat is free, else 0, so at most 2.

* `s`: the state

The result is `seat.total s ≤ 2`. -/
theorem seat_total (s : Bool → Bool) : seat.total s ≤ 2 := by
  rw [eq_two s, PartRates.total, Fintype.sum_bool, seat_out, seat_out]
  split_ifs <;> norm_num

/-- the indicator of "both have the seat".

* `s`: the state

The result is 1 or 0. -/
def both (s : Bool → Bool) : ℝ := if s false = true ∧ s true = true then 1 else 0

/-- **In the asynchronous model they never both have the seat.**

* `T`: the time

The result is that the probability is 0, if nobody has the seat at the beginning. -/
theorem seat_async (T : ℝ) : (exp (T • seat.gen) *ᵥ both) (two false false) = 0 := by
  have h : (T • seat.gen) *ᵥ both = (0 : ℝ) • both := by
    rw [zero_smul]
    funext s
    rw [eq_two s, mulVec, dotProduct, sum_two]
    cases s false <;> cases s true <;>
      simp [both, two, PartRates.gen, PartRates.total, seat, PartRates.out]
    exact fun h => absurd (congrFun h true) (by simp [two])
  rw [exp_mulVec_of_eigen h]
  simp [both, two]

/-- the synchronous step from the free seat and from the other states, on the functions that matter.

* `v`: an element of `(Bool → Bool) → ℝ`
* `δ`: the step; `v`: a function of the state (implicit)
* `h1`, `h2`: it is 0 if exactly one person has the seat

The result is the expected value of `v` after one step, at the four states. -/
theorem seat_step (δ : ℝ) {v : (Bool → Bool) → ℝ} (h1 : v (two true false) = 0)
    (h2 : v (two false true) = 0) :
    (seat.syncStep δ *ᵥ v) (two false false)
        = (1 - Real.exp (-δ)) ^ 2 * v (two true true) + Real.exp (-δ) ^ 2 * v (two false false) ∧
      (seat.syncStep δ *ᵥ v) (two true true) = v (two true true) ∧
      (seat.syncStep δ *ᵥ v) (two true false) = 0 ∧
      (seat.syncStep δ *ᵥ v) (two false true) = 0 := by
  have hp : ∀ i a b y, seat.partStep δ i (two a b) y
      = if y = two a b i then (if a = false ∧ b = false then Real.exp (-δ) else 1)
        else if a = false ∧ b = false then 1 - Real.exp (-δ) else 0 := fun i a b y => by
    rw [PartRates.partStep, seat_out]
    cases i <;> cases a <;> cases b <;> cases y <;> simp [seat, two]
  have hs : ∀ a b a' b', seat.syncStep δ (two a b) (two a' b')
      = seat.partStep δ true (two a b) b' * seat.partStep δ false (two a b) a' :=
    fun a b a' b' => Fintype.prod_bool _
  simp only [mulVec, dotProduct, sum_two, h1, h2, hs, hp, mul_zero, add_zero, zero_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [two]
    ring
  all_goals simp [two]

/-- **In the synchronous model both can take the seat in one step.**

* `δ`: the step
* `k`: the number of steps

The result is the probability that both have the seat after `k` steps:
`(1 - e^(-δ))/(1 + e^(-δ)) (1 - e^(-2 k δ))`. -/
theorem seat_sync (δ : ℝ) (k : ℕ) :
    (seat.syncStep δ ^ k *ᵥ both) (two false false)
      = (1 - Real.exp (-δ)) / (1 + Real.exp (-δ)) * (1 - Real.exp (-(2 * (k * δ)))) := by
  have hq := Real.exp_pos (-δ)
  have key : ∀ k : ℕ, (seat.syncStep δ ^ k *ᵥ both) (two false false)
        = (1 - Real.exp (-δ)) / (1 + Real.exp (-δ)) * (1 - (Real.exp (-δ) ^ 2) ^ k) ∧
      (seat.syncStep δ ^ k *ᵥ both) (two true true) = 1 ∧
      (seat.syncStep δ ^ k *ᵥ both) (two true false) = 0 ∧
      (seat.syncStep δ ^ k *ᵥ both) (two false true) = 0 := by
    intro k
    induction k with
    | zero => simp [both, two]
    | succ k ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      obtain ⟨g1, g2, g3, g4⟩ := seat_step δ h3 h4
      rw [pow_succ', ← mulVec_mulVec]
      refine ⟨?_, g2.trans h2, g3, g4⟩
      rw [g1, h1, h2]
      field_simp
      ring
  rw [(key k).1]
  congr 2
  rw [← pow_mul, ← Real.exp_nat_mul]
  push_cast
  ring_nf

/-- **The order `δ` of the bound is attained**: for a step `δ ≤ 1` and the horizon `T = k δ` the
probability that both have the seat errs by at least `δ/4 (1 - e^(-2 T))` and by at most
`T Λ² δ / 2 = 2 T δ`, with the total rate `Λ = 2`.

* `k`: the number of steps (implicit)
* `hδ`, `h1`, `hT`: `0 < δ`; `δ ≤ 1`; `T = ↑k * δ`
* `δ`: the step (implicit), with `hδ`: `0 < δ` and `h1`: `δ ≤ 1`
* `T`: the horizon (implicit); `k`: the number of steps (implicit), with `hT`: `T = k δ`

The result is the two inequalities for the difference of the expected values of `both`. -/
theorem seat_order {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) {T : ℝ} {k : ℕ} (hT : T = k * δ) :
    δ / 4 * (1 - Real.exp (-(2 * T))) ≤ |(exp (T • seat.gen) *ᵥ both) (two false false)
        - (seat.syncStep δ ^ k *ᵥ both) (two false false)| ∧
      |(exp (T • seat.gen) *ᵥ both) (two false false)
        - (seat.syncStep δ ^ k *ᵥ both) (two false false)| ≤ 2 * T * δ := by
  constructor
  · have hq := Real.exp_pos (-δ)
    have hT0 : 0 ≤ T := by
      rw [hT]
      positivity
    have h2 : Real.exp (-(2 * T)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h3 : Real.exp (-δ) * (1 + δ) ≤ 1 := by
      have h4 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp δ) hq.le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h4
      linarith
    have h5 : δ / 4 ≤ (1 - Real.exp (-δ)) / (1 + Real.exp (-δ)) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [mul_nonneg hδ.le hq.le, mul_nonneg (mul_nonneg hδ.le hq.le) (sub_nonneg.2 h1)]
    rw [seat_async, seat_sync δ, zero_sub, abs_neg, ← hT, abs_of_nonneg
      (mul_nonneg (le_trans (by positivity) h5) (by linarith))]
    exact mul_le_mul_of_nonneg_right h5 (by linarith)
  · have h := PartRates.value_sync_le (R := seat) seat_total hδ.le (f := both) (lo := 0) (hi := 1)
      (fun t => by unfold both; split_ifs <;> norm_num) hT (two false false)
    linarith

/-! ### The switch -/

/-- **The switch**: one part with two states, which changes at the rate 1 from each to the other.

The result is the world with this part. -/
def switch : PartRates (fun _ : Unit => Bool) where
  rate i s y := if y = s i then 0 else 1
  nonneg i s y := by split_ifs <;> norm_num
  self i s := by simp

/-- the two states of the switch.

* `f`: a function of the state

The result is its sum over the two states. -/
theorem sum_switch (f : (Unit → Bool) → ℝ) :
    ∑ s, f s = f (fun _ => true) + f fun _ => false := by
  rw [← (Equiv.funUnique Unit Bool).symm.sum_comp, Fintype.sum_bool]
  rfl

/-- every state of the switch is one of the two.

* `s`: the state

The result is `s = fun _ => s ()`. -/
theorem eq_switch (s : Unit → Bool) : s = fun _ => s () := rfl

/-- the total rate of the switch is 1.

* `s`: the state

The result is `switch.total s = 1`. -/
theorem switch_total (s : Unit → Bool) : switch.total s = 1 := by
  rw [eq_switch s]
  cases s () <;> simp [PartRates.total, PartRates.out, switch]

/-- **The switch in continuous time**: after the time `δ` it is in the other state with the
probability `(1 - e^(-2 δ))/2`.

* `hδ`: `0 ≤ δ`
* `δ`: the time (implicit), with `hδ`: `0 ≤ δ`

The result is the entry of `exp (δ • switch.gen)`. -/
theorem switch_async {δ : ℝ} (hδ : 0 ≤ δ) :
    exp (δ • switch.gen) (fun _ => false) (fun _ => true) = (1 - Real.exp (-(2 * δ))) / 2 := by
  have hg : ∀ a b : Bool, switch.gen (fun _ => a) (fun _ => b) = if a = b then -1 else 1 := by
    intro a b
    have hne : (fun _ : Unit => a) = (fun _ => b) ↔ a = b := ⟨fun h => congrFun h (), fun h => by
      rw [h]⟩
    rw [PartRates.gen, switch_total]
    cases a <;> cases b <;> simp [switch, hne]
  have h : (δ • switch.gen) *ᵥ (fun s => if s () then 1 else -1)
      = (-(2 * δ)) • fun s : Unit → Bool => if s () then (1 : ℝ) else -1 := by
    funext s
    rw [eq_switch s]
    cases s () <;>
      simp only [mulVec, dotProduct, sum_switch, Matrix.smul_apply, hg, Pi.smul_apply,
        smul_eq_mul] <;> norm_num <;> ring
  have h1 := congrFun (exp_mulVec_of_eigen h) fun _ => false
  have h2 := sum_row_of_mem_rowStochastic (exp_generator_mem
    (PartRates.isGenerator_gen (R := switch) fun s => (switch_total s).le) hδ) fun _ => false
  simp only [mulVec, dotProduct, sum_switch, Pi.smul_apply, smul_eq_mul] at h1
  rw [sum_switch] at h2
  norm_num at h1
  linarith

/-- **A false claim**: the bound `(Λ δ)² / 2` for one step also holds for the Euler step, whose
probabilities are `rate * δ`. -/
def EulerHalfBound : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : ι → Type) [∀ i, Fintype (Y i)]
    [∀ i, DecidableEq (Y i)] (R : PartRates Y) (Λ δ : ℝ), (∀ s, R.total s ≤ Λ) → 0 ≤ δ →
    Λ * δ ≤ 1 → ∀ s, rowTV (exp (δ • R.gen)) (R.eulerStep δ) s ≤ (Λ * δ) ^ 2 / 2

/-- **The Euler step needs the larger constant**: for the switch with `δ = 1/2` the distance is
`1/(2 e)`, more than `1/8`.

The result is `¬ EulerHalfBound`. -/
theorem not_eulerHalfBound : ¬ EulerHalfBound := by
  intro h
  have h1 := h Unit (fun _ => Bool) switch 1 (1 / 2) (fun s => (switch_total s).le) (by norm_num)
    (by norm_num) fun _ => false
  have hA := exp_generator_mem (PartRates.isGenerator_gen (R := switch)
    fun s => (switch_total s).le) (δ := 1 / 2) (by norm_num)
  have h2 := sum_row_of_mem_rowStochastic hA fun _ => false
  have h3 := switch_async (δ := 1 / 2) (by norm_num)
  have hB : ∀ b : Bool, switch.eulerStep (1 / 2) (fun _ => false) (fun _ => b) = 1 / 2 := by
    intro b
    rw [PartRates.eulerStep, Fintype.prod_unique]
    have ho : switch.out default (fun _ => false) = 1 := by simp [PartRates.out, switch]
    rw [PartRates.eulerPart, ho]
    cases b <;> norm_num [switch]
  rw [sum_switch] at h2
  rw [rowTV, sum_switch, hB, hB] at h1
  have h4 := neg_abs_le (exp ((1 / 2 : ℝ) • switch.gen) (fun _ => false) (fun _ => true) - 1 / 2)
  have h5 := le_abs_self (exp ((1 / 2 : ℝ) • switch.gen) (fun _ => false) (fun _ => false) - 1 / 2)
  have h6 : (1 / 4 : ℝ) < Real.exp (-(2 * (1 / 2))) := by
    rw [show -(2 * (1 / 2) : ℝ) = -1 by norm_num, Real.exp_neg, one_div]
    exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)).2 (by linarith [Real.exp_one_lt_d9])
  rw [h3] at h1 h2 h4
  linarith

end SafeAgents.Discretise

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import SafeAgents.Core.Linear

/-!
# Trial: If time is cut into steps, the empty steps change the power count

One event is to come, after the wait of a clock. A discretisation adds a state at the end of every
step in which nothing has happened. For the expected discounted payments this changes nothing, but
if such an *empty step* counts as a waypoint, it changes the power count.

* The states are `none` (the event has happened) and `some k` (`k` more steps are looked at one by
  one, and then the clock runs without a grid). `emptyKern W r` is the discounted kernel: `W` is the
  discounted probability of the event, and `r` the discounted probability that a step is empty.
  The event within a step then has the weight `(1 - r) W`. This covers the clock itself, with
  `r = e^(-(Λ + ω) δ)` (`integral_clock_step`), and the Euler step with the discount `1/(1 + ω δ)`
  (`euler_step`).
* `emptyValue_eq`: the expected discounted payment is the same for every `k`.
* The count of a person who cannot act solves `C = 1 + K^ζ C`, with the `ζ`-th powers of the
  entries of the kernel (`powKern`), as in the design examples of the project.
  `emptyCount_ex_one`: with `W = 1/2`, `r = 1/4`, `ζ = 1` one empty step raises it from 3/2 to 7/4;
  `emptyCount_ex_two`: with `ζ = 2` it lowers it from 5/4 to 39/32.
* `emptyCount_ge`: over a fixed horizon the count grows at least like `1/δ`. So there is no bound
  for its error of the order `δ`, and no bound at all (`CountStepError`, `not_countStepError`).
* `count_without_empty`: if only the event is a waypoint, the count does not depend on the steps.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents.Discretise

/-! ### The model with empty steps -/

/-- the rank of a state: the number of moves that can still come.

The result is a function of the state. -/
def emptyRank : Option ℕ → ℕ
  | none => 0
  | some k => k + 1

/-- **The discounted kernel of a wait looked at step by step.**

* `W`: the discounted probability of the event
* `r`: the discounted probability that nothing happens in a step

The result is the kernel: from `some 0` the event has the weight `W`; from `some (k + 1)` it has the
weight `(1 - r) W` within the next step, and the empty step to `some k` has the weight `r`. -/
noncomputable def emptyKern (W r : ℝ) : Kern ℝ (Option ℕ) (Option ℕ)
  | none => 0
  | some 0 => Finsupp.single none W
  | some (k + 1) => Finsupp.single none ((1 - r) * W) + Finsupp.single (some k) r

/-- the `ζ`-th powers of the entries of a kernel.

* `X`: the states
* `ζ`: the exponent
* `k`: the kernel

The result is the kernel with the entries `k x y ^ ζ`, and 0 where `k x y = 0`. -/
noncomputable def powKern {X : Type} (ζ : ℝ) (k : Kern ℝ X X) : Kern ℝ X X := fun x =>
  (k x).mapRange (fun v => if v = 0 then 0 else v ^ ζ) (by simp)

/-- **The count of a person who cannot act**, every event and every empty step being a waypoint: the
solution of `C x = 1 + ∑ y, (k x y) ^ ζ * C y`.

* `ζ`: the exponent
* `W`, `r`: the discounted probabilities of the event and of an empty step

The result is the count at each state. -/
noncomputable def emptyCount (ζ W r : ℝ) : Option ℕ → ℝ :=
  linSolve emptyRank (fun _ => 1) (powKern ζ (emptyKern W r))

/-- the expected discounted payment, if `c` is paid at the event.

* `W`, `r`: the discounted probabilities of the event and of an empty step
* `c`: the payment

The result is the value of each state. -/
noncomputable def emptyValue (W r c : ℝ) : Option ℕ → ℝ :=
  linSolve emptyRank (fun x => if x = none then c else 0) (emptyKern W r)

/-- the moves lower the rank.

* `W`, `r`: the discounted probabilities of the event and of an empty step

The result is `RankDecreasing emptyRank (emptyKern W r)`. -/
theorem emptyKern_rank (W r : ℝ) : RankDecreasing emptyRank (emptyKern W r) := by
  intro x y hy
  match x, hy with
  | none, hy => simp [emptyKern] at hy
  | some 0, hy =>
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hy)]
    simp [emptyRank]
  | some (k + 1), hy =>
    classical
    rcases Finset.mem_union.1 (Finsupp.support_add hy) with h | h
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
      simp [emptyRank]
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
      simp [emptyRank]

/-- powers of the entries do not add moves.

* `ζ`: the exponent
* `W`, `r`: the discounted probabilities of the event and of an empty step

The result is `RankDecreasing emptyRank (powKern ζ (emptyKern W r))`. -/
theorem powKern_rank (ζ W r : ℝ) : RankDecreasing emptyRank (powKern ζ (emptyKern W r)) :=
  fun x y hy => emptyKern_rank W r x y (Finsupp.support_mapRange hy)

/-- the expected value under a mass at one point.

* `y`: a state (implicit)
* `a`: a number
* `X`: the type of the points (implicit); `y`: the point (implicit); `a`: its weight
* `f`: the function

The result is `a * f y`. -/
theorem expect_one_point {X : Type} {y : X} (a : ℝ) (f : X → ℝ) :
    Meas.expect (Finsupp.single y a) f = a * f y := by
  rw [Meas.expect, Finsupp.sum_single_index (by simp), smul_eq_mul]

/-- **Expected discounted payments do not see the empty steps.**

* `W`, `r`: the discounted probabilities of the event and of an empty step
* `c`: the payment at the event
* `k`: the number of steps looked at one by one

The result is `emptyValue W r c (some k) = W * c`. -/
theorem emptyValue_eq (W r c : ℝ) (k : ℕ) : emptyValue W r c (some k) = W * c := by
  have h0 : emptyValue W r c none = c := by
    rw [emptyValue, linSolve_eq (emptyKern_rank W r)]
    simp [emptyKern, Meas.expect]
  induction k with
  | zero =>
    rw [emptyValue, linSolve_eq (emptyKern_rank W r)]
    change (if (some 0 : Option ℕ) = none then c else 0)
      + Meas.expect (Finsupp.single none W) (emptyValue W r c) = W * c
    rw [expect_one_point, h0, ite_eq_right (Option.some_ne_none 0), zero_add]
  | succ k ih =>
    rw [emptyValue, linSolve_eq (emptyKern_rank W r)]
    change (if (some (k + 1) : Option ℕ) = none then c else 0) + Meas.expect
      (Finsupp.single none ((1 - r) * W) + Finsupp.single (some k) r) (emptyValue W r c) = W * c
    rw [Meas.expect_add, expect_one_point, expect_one_point, h0, ih,
      ite_eq_right (Option.some_ne_none _)]
    ring

/-! ### The count -/

/-- a function of the entries of a measure at two points.

* `h`, `hf`: `x ≠ y`; `f 0 = 0`
* `X`: the type of the points (implicit)
* `x`, `y`: the points (implicit), with `h`: they differ
* `f`: the function, with `hf`: `f 0 = 0`
* `a`, `b`: the weights of the points

The result is the measure with the weights `f a` and `f b`. -/
theorem mapRange_two {X : Type} {x y : X} (h : x ≠ y) (f : ℝ → ℝ) (hf : f 0 = 0) (a b : ℝ) :
    (Finsupp.single x a + Finsupp.single y b).mapRange f hf
      = Finsupp.single x (f a) + Finsupp.single y (f b) := by
  classical
  ext z
  rw [Finsupp.mapRange_apply, Finsupp.add_apply, Finsupp.add_apply]
  by_cases hx : z = x
  · subst hx
    simp [Finsupp.single_eq_of_ne h]
  · by_cases hy : z = y
    · subst hy
      simp [Finsupp.single_eq_of_ne hx]
    · simp [Finsupp.single_eq_of_ne hx, Finsupp.single_eq_of_ne hy, hf]

/-- the count after the event, and while the clock runs without a grid.

* `hW`: `0 < W`
* `ζ`: the exponent
* `W`: the discounted probability of the event (implicit), with `hW`: it is positive
* `r`: the discounted probability of an empty step

The result is `C none = 1` and `C (some 0) = 1 + W ^ ζ`. -/
theorem emptyCount_zero (ζ : ℝ) {W : ℝ} (hW : 0 < W) (r : ℝ) :
    emptyCount ζ W r none = 1 ∧ emptyCount ζ W r (some 0) = 1 + W ^ ζ := by
  have h0 : emptyCount ζ W r none = 1 := by
    rw [emptyCount, linSolve_eq (powKern_rank ζ W r)]
    simp [powKern, emptyKern, Meas.expect]
  refine ⟨h0, ?_⟩
  rw [emptyCount, linSolve_eq (powKern_rank ζ W r)]
  change 1 + Meas.expect ((Finsupp.single none W).mapRange _ _) (emptyCount ζ W r) = _
  rw [Finsupp.mapRange_single]
  simp [Meas.expect, h0, hW.ne']

/-- the count with one more step looked at.

* `hW`, `h0`, `h1`: `0 < W`; `0 < r`; `r < 1`
* `ζ`: the exponent
* `W`: the discounted probability of the event (implicit), with `hW`: it is positive
* `r`: the discounted probability of an empty step (implicit), with `h0`: `0 < r` and `h1`: `r < 1`
* `k`: the number of the further steps

The result is `C (some (k + 1)) = 1 + ((1 - r) W) ^ ζ + r ^ ζ * C (some k)`. -/
theorem emptyCount_succ (ζ : ℝ) {W r : ℝ} (hW : 0 < W) (h0 : 0 < r) (h1 : r < 1) (k : ℕ) :
    emptyCount ζ W r (some (k + 1))
      = 1 + ((1 - r) * W) ^ ζ + r ^ ζ * emptyCount ζ W r (some k) := by
  have hne : (1 - r) * W ≠ 0 := (mul_pos (sub_pos.2 h1) hW).ne'
  conv_lhs => rw [emptyCount, linSolve_eq (powKern_rank ζ W r)]
  change 1 + Meas.expect ((Finsupp.single none ((1 - r) * W) + Finsupp.single (some k) r).mapRange
    _ _) (emptyCount ζ W r) = _
  rw [mapRange_two (Option.some_ne_none k).symm, Meas.expect_add, expect_one_point,
    expect_one_point, (emptyCount_zero ζ hW r).1, ite_eq_right hne, ite_eq_right h0.ne']
  ring

/-- **One empty step raises the count**: `ζ = 1`, the discounted probability of the event 1/2 (a
clock whose rate is the discount rate), that of an empty step 1/4.

The result is the count 3/2 without a grid and 7/4 with one step looked at. -/
theorem emptyCount_ex_one :
    emptyCount 1 (1 / 2) (1 / 4) (some 0) = 3 / 2 ∧
      emptyCount 1 (1 / 2) (1 / 4) (some 1) = 7 / 4 := by
  have h0 := (emptyCount_zero 1 (W := 1 / 2) (by norm_num) (1 / 4)).2
  have h1 := emptyCount_succ 1 (W := 1 / 2) (r := 1 / 4) (by norm_num) (by norm_num) (by norm_num) 0
  rw [Real.rpow_one] at h0
  rw [h0, Real.rpow_one, Real.rpow_one] at h1
  exact ⟨by rw [h0]; norm_num, by rw [h1]; norm_num⟩

/-- **One empty step lowers the count**: the same model with `ζ = 2`.

The result is the count 5/4 without a grid and 39/32 with one step looked at. -/
theorem emptyCount_ex_two :
    emptyCount 2 (1 / 2) (1 / 4) (some 0) = 5 / 4 ∧
      emptyCount 2 (1 / 2) (1 / 4) (some 1) = 39 / 32 := by
  have h0 := (emptyCount_zero 2 (W := 1 / 2) (by norm_num) (1 / 4)).2
  have h1 := emptyCount_succ 2 (W := 1 / 2) (r := 1 / 4) (by norm_num) (by norm_num) (by norm_num) 0
  rw [Real.rpow_two] at h0
  rw [h0, Real.rpow_two, Real.rpow_two] at h1
  exact ⟨by rw [h0]; norm_num, by rw [h1]; norm_num⟩

/-- **The count grows with the number of the empty steps**: every step adds its own waypoint.

* `hζ`, `hW`, `h0`, `h1`: `0 ≤ ζ`; `0 < W`; `0 < r`; `r < 1`
* `ζ`: the exponent (implicit), with `hζ`: `0 ≤ ζ`
* `W`: the discounted probability of the event (implicit), with `hW`: it is positive
* `r`: the discounted probability of an empty step (implicit), with `h0`: `0 < r` and `h1`: `r < 1`
* `k`: the number of steps looked at one by one

The result is `(k + 1) (r ^ ζ) ^ k ≤ C (some k)`. -/
theorem emptyCount_ge {ζ W r : ℝ} (hζ : 0 ≤ ζ) (hW : 0 < W) (h0 : 0 < r) (h1 : r < 1) (k : ℕ) :
    (k + 1) * (r ^ ζ) ^ k ≤ emptyCount ζ W r (some k) := by
  have hq0 : 0 ≤ r ^ ζ := Real.rpow_nonneg h0.le ζ
  have hq1 : r ^ ζ ≤ 1 := Real.rpow_le_one h0.le h1.le hζ
  induction k with
  | zero =>
    rw [(emptyCount_zero ζ hW r).2]
    have := Real.rpow_nonneg hW.le ζ
    simp
    linarith
  | succ k ih =>
    rw [emptyCount_succ ζ hW h0 h1]
    have h2 := mul_le_mul_of_nonneg_left ih hq0
    have h3 : 0 ≤ ((1 - r) * W) ^ ζ := Real.rpow_nonneg (mul_nonneg (by linarith) hW.le) ζ
    have h4 : (r ^ ζ) ^ (k + 1) ≤ 1 := pow_le_one₀ hq0 hq1
    rw [pow_succ'] at h4 ⊢
    push_cast
    nlinarith

/-! ### Clocks -/

/-- **A clock looked at for one step**: the discounted probability that it rings within the time
`δ`.

* `hΛ`, `hω`: `0 < Λ`; `0 ≤ ω`
* `Λ`: the rate (implicit), with `hΛ`: it is positive
* `ω`: the discount rate (implicit), with `hω`: `0 ≤ ω`
* `δ`: the time

The result is `∫_0^δ Λ e^(-Λ t) e^(-ω t) dt = (1 - r) Λ/(Λ + ω)` with `r = e^(-(Λ + ω) δ)`. -/
theorem integral_clock_step {Λ ω : ℝ} (hΛ : 0 < Λ) (hω : 0 ≤ ω) (δ : ℝ) :
    ∫ t in (0 : ℝ)..δ, Λ * Real.exp (-(Λ * t)) * Real.exp (-(ω * t))
      = (1 - Real.exp (-((Λ + ω) * δ))) * (Λ / (Λ + ω)) := by
  have hs : Λ + ω ≠ 0 := by positivity
  have hd : ∀ t ∈ Set.uIcc 0 δ, HasDerivAt (fun t => -(Λ / (Λ + ω)) * Real.exp (-((Λ + ω) * t)))
      (Λ * Real.exp (-(Λ * t)) * Real.exp (-(ω * t))) t := by
    intro t _
    convert (((hasDerivAt_id' t).const_mul (Λ + ω)).fun_neg.exp).const_mul (-(Λ / (Λ + ω))) using 1
    have e : Real.exp (-((Λ + ω) * t)) = Real.exp (-(Λ * t)) * Real.exp (-(ω * t)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [e]
    field_simp
  have hc : Continuous fun t => Λ * Real.exp (-(Λ * t)) * Real.exp (-(ω * t)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  simp
  ring

/-- **The Euler step** with the probability `Λ δ` and the discount `1/(1 + ω δ)` belongs to the same
family.

* `hΛ`, `hω`, `hδ`: `0 < Λ`; `0 ≤ ω`; `0 < δ`
* `Λ`: the rate (implicit), with `hΛ`: it is positive
* `ω`: the discount rate (implicit), with `hω`: `0 ≤ ω`
* `δ`: the step (implicit), with `hδ`: it is positive

The result is `Λ δ g = (1 - r) Λ/(Λ + ω)` with `g = 1/(1 + ω δ)` and `r = (1 - Λ δ) g`. -/
theorem euler_step {Λ ω δ : ℝ} (hΛ : 0 < Λ) (hω : 0 ≤ ω) (hδ : 0 < δ) :
    Λ * δ * (1 / (1 + ω * δ)) = (1 - (1 - Λ * δ) * (1 / (1 + ω * δ))) * (Λ / (Λ + ω)) := by
  have h1 : 1 + ω * δ ≠ 0 := by positivity
  have h2 : Λ + ω ≠ 0 := by positivity
  field_simp
  ring

/-- **A false claim**: over the horizon `T` the count of the model with `k` steps of the length `δ`,
`k δ ≤ T`, differs from the count without a grid by at most a constant times `δ`. The waits are
those of a clock of the rate `Λ`, discounted at the rate `ω`, and `ζ` is the exponent. -/
def CountStepError : Prop :=
  ∀ Λ ω ζ T : ℝ, 0 < Λ → 0 < ω → 0 < ζ → 0 < T → ∃ A : ℝ, ∀ (δ : ℝ) (k : ℕ), 0 < δ → k * δ ≤ T →
    |emptyCount ζ (Λ / (Λ + ω)) (Real.exp (-((Λ + ω) * δ))) (some k)
      - emptyCount ζ (Λ / (Λ + ω)) (Real.exp (-((Λ + ω) * δ))) (some 0)| ≤ A * δ

/-- **The count of a fixed horizon grows without bound as the steps get short.**

* `k`: the number of steps looked at one by one (implicit)
* `hs`, `hζ`, `hW`, `hδ`: `0 < s`; `0 ≤ ζ`; `0 < W`; `0 < δ`
* `hk`: `↑k * δ ≤ T`
* `s`: the sum of the rate and the discount rate (implicit), with `hs`: it is positive
* `ζ`: the exponent (implicit), with `hζ`: `0 ≤ ζ`
* `W`: the discounted probability of the event (implicit), with `hW`: it is positive
* `δ`: the step (implicit), with `hδ`: it is positive
* `T`: the horizon (implicit); `k`: the number of steps (implicit), with `hk`: `k δ ≤ T`

The result is that the count is at least `(k + 1) e^(-ζ s T)`, where `k` can be `T/δ`. -/
theorem emptyCount_horizon {s ζ W δ T : ℝ} (hs : 0 < s) (hζ : 0 ≤ ζ) (hW : 0 < W) (hδ : 0 < δ)
    {k : ℕ} (hk : k * δ ≤ T) :
    (k + 1) * Real.exp (-(ζ * s * T)) ≤ emptyCount ζ W (Real.exp (-(s * δ))) (some k) := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (emptyCount_ge hζ hW
    (Real.exp_pos _) (Real.exp_lt_one_iff.2 (by nlinarith)) k)
  rw [← Real.exp_mul, ← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_left hk (mul_nonneg hζ hs.le)
  linarith

/-- **There is no such bound**: with steps of the length `1/(n + 1)` over the horizon 1 the count is
at least `(n + 2)` times a positive constant.

The result is `¬ CountStepError`. -/
theorem not_countStepError : ¬ CountStepError := by
  intro h
  obtain ⟨A, hA⟩ := h 1 1 1 1 one_pos one_pos one_pos one_pos
  have he := Real.exp_pos (-(1 * (1 + 1) * 1 : ℝ))
  obtain ⟨n, hn⟩ := exists_nat_gt ((|A| + 3 / 2) / Real.exp (-(1 * (1 + 1) * 1 : ℝ)))
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hk : ((n + 1 : ℕ) : ℝ) * (1 / (n + 1)) ≤ 1 := by
    push_cast
    exact (mul_one_div_cancel hn1.ne').le
  have h1 := hA (1 / (n + 1)) (n + 1) (by positivity) hk
  have h2 := emptyCount_horizon (s := 1 + 1) (ζ := 1) (W := 1 / (1 + 1)) (δ := 1 / (n + 1)) (T := 1)
    (by norm_num) zero_le_one (by norm_num) (by positivity) hk
  rw [(emptyCount_zero 1 (W := 1 / (1 + 1)) (by norm_num) _).2, Real.rpow_one,
    show (1 : ℝ) + 1 / (1 + 1) = 3 / 2 by norm_num] at h1
  have h3 : A * (1 / (n + 1)) ≤ |A| := by
    refine (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)).trans ?_
    refine mul_le_of_le_one_right (abs_nonneg A) ?_
    rw [div_le_one hn1]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h4 := (le_abs_self _).trans h1
  rw [div_lt_iff₀ he] at hn
  push_cast at h2
  have h5 := lt_of_mul_lt_mul_right
    ((h2.trans (sub_le_iff_le_add.1 (h4.trans h3))).trans_lt hn) he.le
  linarith

/-- **If only the event is a waypoint, the count does not depend on the steps**: the only goal after
the start is then to reach the event, whose discounted probability is the value of the payment 1.

* `ζ`: the exponent
* `W`, `r`: the discounted probabilities of the event and of an empty step
* `k`: the number of steps looked at one by one

The result is `1 + (emptyValue W r 1 (some k)) ^ ζ = 1 + W ^ ζ`. -/
theorem count_without_empty (ζ W r : ℝ) (k : ℕ) :
    1 + emptyValue W r 1 (some k) ^ ζ = 1 + W ^ ζ := by rw [emptyValue_eq, mul_one]

end SafeAgents.Discretise

import SafeAgents.Core.Linear
import Trial.Levels.DiscreteWait

/-!
# Trial: a whole acyclic model in discretised time (task 6.3, one event per step)

An acyclic model with payments `c x ≥ 0` on entering a state, the probability `p x y` of the move
from `x` to `y`, and for each move a wait with its own law. With the discounted probability
`w x y = E[e^(-ω T)]` of the wait the expected discounted payment solves `V = c + K V` with the
kernel `K x y = w x y * p x y` (`waitValue`). Discretisation changes the weights only.

* `waitValue_between`: weights that shrink by a factor between `g` and 1 give a value that shrinks
  by a factor between `g ^ n` and 1, if at most `n` events are to come.
* `waitValue_roundUp_mem`: every wait rounded up to the grid, **for every law of the waits**:
  `e^(-n ω δ) V ≤ V_δ ≤ V`, so the error is at most `n ω δ V`; `waitValue_clock_mem`: for clocks,
  with the closed form of the weight.
* `chain_ratio_tendsto`: on the chain of `n` events the factor `e^(-n ω δ)` is approached.
* `waitValue_euler_mem`: the Euler variant, `(1 - ω δ/2) ^ n V ≤ V_E ≤ V`, error at most
  `n ω δ/2 V`; `waitValue_euler_implicit`: no error with the discount `1/(1 + ω δ)` per step.
* `waitValue_flow_mem`: with payments *while waiting*, too, the discretised value can be larger
  than `V`, because the waits are longer; it is at most `V + δ U`, where `U` is the expected
  discounted sum of the rates of payment at the states visited. `flow_larger` is the example.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents.Discretise

open MeasureTheory ProbabilityTheory Filter Topology

variable {X : Type} {rank : X → ℕ} {ω δ : ℝ}

/-! ### Two linear systems -/

/-- **Smaller weights, from below**: if every weight and every constant keeps at least the share
`g`, the value keeps at least the share `g ^ rank x`.

* `rank`: the rank of each state, a bound for the number of events to come (implicit)
* `h`, `h'`, `hg0`, `hg1`: `RankDecreasing rank k`; `RankDecreasing rank k'`; `0 ≤ g`; `g ≤ 1`
* `hc`: `∀ (x : X), 0 ≤ c x`
* `X`: the states; `rank`: the rank, a bound for the number of events to come (implicit)
* `k`, `k'`: the two kernels (implicit), with `h`, `h'`: both lower the rank
* `hk`: the weights of `k` are not negative
* `g`: the share (implicit), with `hg0`: `0 ≤ g` and `hg1`: `g ≤ 1`
* `hge`: `g * k x y ≤ k' x y`
* `c`, `c'`: the two constants (implicit), with `hc`: `0 ≤ c x`
* `hc'`: `g * c x ≤ c' x`, and `c x ≤ c' x` at the states of rank 0
* `x`: the state

The result is `g ^ rank x * linSolve rank c k x ≤ linSolve rank c' k' x`. -/
theorem linSolve_ge_share {k k' : Kern ℝ X X} (h : RankDecreasing rank k)
    (h' : RankDecreasing rank k') (hk : ∀ x, Meas.NonNeg (k x)) {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (hge : ∀ x, g • k x ≤ k' x) {c c' : X → ℝ} (hc : ∀ x, 0 ≤ c x)
    (hc' : ∀ x, (if rank x = 0 then 1 else g) * c x ≤ c' x) (x : X) :
    g ^ rank x * linSolve rank c k x ≤ linSolve rank c' k' x := by
  have hgk : ∀ x, Meas.NonNeg (g • k x) := fun x y => mul_nonneg hg0 (hk x y)
  have hc0 : ∀ x, 0 ≤ c' x := fun x => le_trans (mul_nonneg (by split_ifs <;> simp [hg0]) (hc x))
    (hc' x)
  have hV := linSolve_nonneg rank k hk c hc
  have hV' := linSolve_nonneg rank k' (fun x => (hgk x).trans (hge x)) c' hc0
  induction hn : rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [linSolve_eq h, linSolve_eq h']
    have h1 : Meas.expect (g • k x) (linSolve rank c' k')
        ≤ Meas.expect (k' x) (linSolve rank c' k') := Meas.expect_mono_measure (hge x) hV'
    rw [Meas.expect_smul, smul_eq_mul] at h1
    have h2 := hc' x
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have h0 : Meas.expect (k x) (linSolve rank c k)
          = Meas.expect (k x) (fun _ => (0 : ℝ)) := Meas.expect_congr fun y hy => by
        have := h x y hy
        omega
      have h3 : Meas.expect (k x) (fun _ => (0 : ℝ)) = 0 := by simp [Meas.expect]
      have h4 : 0 ≤ Meas.expect (k x) (linSolve rank c' k') :=
        Meas.expect_nonneg (hk x) fun y _ => hV' y
      rw [ite_eq_left hn, one_mul] at h2
      rw [h0, h3, pow_zero]
      nlinarith [mul_nonneg hg0 h4]
    · have h3 : g ^ (n - 1) * Meas.expect (k x) (linSolve rank c k)
          ≤ Meas.expect (k x) (linSolve rank c' k') := by
        rw [← expect_mul_left]
        refine Meas.expect_mono (hk x) fun y hy => ?_
        have hy' := h x y hy
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hg0 hg1 (by omega)) (hV y)).trans
          (ih (rank y) (hn ▸ hy') y rfl)
      have h4 : g ^ n = g * g ^ (n - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [ite_eq_right (by omega)] at h2
      have h5 : g ^ n * c x ≤ g * c x :=
        mul_le_mul_of_nonneg_right (pow_le_of_le_one hg0 hg1 hpos.ne') (hc x)
      rw [mul_add, h4]
      rw [h4] at h5
      nlinarith [mul_le_mul_of_nonneg_left h3 hg0]

/-! ### The value of a model with waits -/

/-- a weight per target, at one target.

* `g`: the weight of each target
* `d`: the finite measure
* `a`: the target

The result is `(Meas.reweight g d) a = d a * g a`. -/
theorem reweight_apply (g : X → ℝ) (d : Meas ℝ X) (a : X) : Meas.reweight g d a = d a * g a := by
  classical
  simp [Meas.reweight, Meas.bind, Finsupp.single_apply, Finsupp.sum]
  intro h
  simp [h]

/-- **The expected discounted payments of an acyclic model with waits**: the solution of
`V x = c x + ∑ y, p x y * w x y * V y`.

* `X`: the states
* `rank`: the rank of each state, a bound for the number of events to come
* `c`: the payment on entering a state
* `p`: the probabilities of the moves
* `w`: for each move the discounted probability `E[e^(-ω T)]` of its wait `T`

The result is the value of each state. -/
noncomputable def waitValue (rank : X → ℕ) (c : X → ℝ) (p : Kern ℝ X X) (w : X → X → ℝ) : X → ℝ :=
  linSolve rank c fun x => Meas.reweight (w x) (p x)

/-- weights do not add moves.

* `rank`: the rank of each state, a bound for the number of events to come (implicit)
* `h`: `RankDecreasing rank p`
* `p`: the probabilities of the moves (implicit), with `h`: they lower the rank
* `w`: the weights

The result is that the kernel of `waitValue` lowers the rank. -/
theorem rankDecreasing_reweight {p : Kern ℝ X X} (h : RankDecreasing rank p) (w : X → X → ℝ) :
    RankDecreasing rank fun x => Meas.reweight (w x) (p x) := fun x y hy =>
  h x y (Finsupp.mem_support_iff.2 fun h0 => Finsupp.mem_support_iff.1 hy (by
    rw [reweight_apply, h0, zero_mul]))

/-- **Weights that shrink by a factor between `g` and 1**: the value shrinks by a factor between
`g ^ n` and 1, if at most `n` events are to come.

* `rank`: the rank of each state, a bound for the number of events to come (implicit)
* `x`: the state (implicit)
* `h`, `hp`, `hc`, `hw`: `RankDecreasing rank p`; `∀ (x : X), (p x).NonNeg`; `∀ (x : X), 0 ≤ c x`;
  `∀ (x y : X), 0 ≤ w x y`
* `hg0`, `hg1`, `hhi`, `hn`: `0 ≤ g`; `g ≤ 1`; `∀ (x y : X), w' x y ≤ w x y`; `rank x ≤ n`
* `X`: the states; `rank`: their ranks (implicit)
* `p`: the probabilities of the moves (implicit), with `h`: they lower the rank and `hp`: they are
  not negative
* `c`: the payments (implicit), with `hc`: they are not negative
* `w`, `w'`: the weights of the moves in the two models (implicit), with `hw`: `0 ≤ w x y`
* `g`: the least factor (implicit), with `hg0`: `0 ≤ g` and `hg1`: `g ≤ 1`
* `hlo`: `g * w x y ≤ w' x y`; `hhi`: `w' x y ≤ w x y`
* `n`: the number of events (implicit); `x`: the state (implicit), with `hn`: `rank x ≤ n`

The result is `g ^ n * V ≤ V' ≤ V` for the values `V`, `V'` of `x` in the two models. -/
theorem waitValue_between {p : Kern ℝ X X} (h : RankDecreasing rank p)
    (hp : ∀ x, Meas.NonNeg (p x)) {c : X → ℝ} (hc : ∀ x, 0 ≤ c x) {w w' : X → X → ℝ}
    (hw : ∀ x y, 0 ≤ w x y) {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hlo : ∀ x y, g * w x y ≤ w' x y)
    (hhi : ∀ x y, w' x y ≤ w x y) {n : ℕ} {x : X} (hn : rank x ≤ n) :
    g ^ n * waitValue rank c p w x ≤ waitValue rank c p w' x ∧
      waitValue rank c p w' x ≤ waitValue rank c p w x := by
  have hw' : ∀ x y, 0 ≤ w' x y := fun x y => (mul_nonneg hg0 (hw x y)).trans (hlo x y)
  have hk : ∀ x, Meas.NonNeg (Meas.reweight (w x) (p x)) := fun x y => by
    rw [reweight_apply]
    exact mul_nonneg (hp x y) (hw x y)
  have hk' : ∀ x, Meas.NonNeg (Meas.reweight (w' x) (p x)) := fun x y => by
    rw [reweight_apply]
    exact mul_nonneg (hp x y) (hw' x y)
  constructor
  · refine (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hg0 hg1 hn)
      (linSolve_nonneg rank _ hk c hc x)).trans ?_
    refine linSolve_ge_share (rankDecreasing_reweight h w) (rankDecreasing_reweight h w') hk hg0 hg1
      (fun x y => ?_) hc (fun x => ?_) x
    · rw [Finsupp.smul_apply, smul_eq_mul, reweight_apply, reweight_apply]
      nlinarith [mul_le_mul_of_nonneg_left (hlo x y) (hp x y)]
    · split_ifs
      · rw [one_mul]
      · exact mul_le_of_le_one_left (hc x) hg1
  · refine linSolve_mono_kernel rank _ _ hk' (fun x y => ?_) c hc x
    rw [reweight_apply, reweight_apply]
    exact mul_le_mul_of_nonneg_left (hhi x y) (hp x y)

/-- **A whole model in discretised time, for every law of the waits**: every wait is rounded up to
the grid with the step `δ`.

* `rank`: the rank of each state, a bound for the number of events to come (implicit)
* `x`: the state (implicit)
* `h`, `hp`, `hc`, `hm`: `RankDecreasing rank p`; `∀ (x : X), (p x).NonNeg`; `∀ (x : X), 0 ≤ c x`;
  `∀ (x y : X), IsTimeLaw (m x y)`
* `hω`, `hδ`, `hn`: `0 ≤ ω`; `0 < δ`; `rank x ≤ n`
* `X`: the states; `rank`: their ranks (implicit)
* `p`: the probabilities of the moves (implicit), with `h`: they lower the rank and `hp`: they are
  not negative
* `c`: the payments on entering a state (implicit), with `hc`: they are not negative
* `m`: the law of the wait of each move (implicit), with `hm`: it is the law of a wait
* `ω`: the discount rate (implicit), with `hω`: `0 ≤ ω`
* `δ`: the step (implicit), with `hδ`: it is positive
* `n`: the number of events (implicit); `x`: the state (implicit), with `hn`: `rank x ≤ n`

The result is `e^(-n ω δ) V ≤ V_δ ≤ V` and `V - V_δ ≤ n ω δ V` for the exact value `V` and the
discretised value `V_δ` of `x`. -/
theorem waitValue_roundUp_mem {p : Kern ℝ X X} (h : RankDecreasing rank p)
    (hp : ∀ x, Meas.NonNeg (p x)) {c : X → ℝ} (hc : ∀ x, 0 ≤ c x) {m : X → X → Measure ℝ}
    (hm : ∀ x y, IsTimeLaw (m x y)) (hω : 0 ≤ ω) (hδ : 0 < δ) {n : ℕ} {x : X} (hn : rank x ≤ n) :
    let V := waitValue rank c p (fun x y => laplace ω (m x y)) x
    let Vδ := waitValue rank c p (fun x y => laplace ω ((m x y).map (roundUp δ))) x
    Real.exp (-(n * ω * δ)) * V ≤ Vδ ∧ Vδ ≤ V ∧ V - Vδ ≤ n * ω * δ * V := by
  intro V Vδ
  have hg : expFactor ω δ ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  obtain ⟨h1, h2⟩ := waitValue_between (w' := fun x y => laplace ω ((m x y).map (roundUp δ)))
    h hp hc (fun x y => (laplace_mem hω (hm x y)).1) (Real.exp_pos _).le hg
    (fun x y => (laplace_roundUp_mem hω hδ (hm x y)).1)
    (fun x y => (laplace_roundUp_mem hω hδ (hm x y)).2) hn
  have e : Real.exp (-(ω * δ)) ^ n = Real.exp (-(n * ω * δ)) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  rw [e] at h1
  refine ⟨h1, h2, ?_⟩
  have hV : 0 ≤ V := linSolve_nonneg rank _ (fun x y => by
    rw [reweight_apply]
    exact mul_nonneg (hp x y) (laplace_mem hω (hm x y)).1) c hc x
  have h3 := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg (n * ω * δ)) hV
  linarith

/-- **A whole model with clocks in discretised time**, one event per step: the wait of each move is
a clock, whose rate may depend on the move.

* `rank`: the rank of each state, a bound for the number of events to come (implicit)
* `x`: the state (implicit)
* `h`, `hp`, `hc`, `hΛ`: `RankDecreasing rank p`; `∀ (x : X), (p x).NonNeg`; `∀ (x : X), 0 ≤ c x`;
  `∀ (x y : X), 0 < Λ x y`
* `hω`, `hδ`, `hn`: `0 ≤ ω`; `0 < δ`; `rank x ≤ n`
* `X`: the states; `rank`: their ranks (implicit)
* `p`: the probabilities of the moves (implicit), with `h`: they lower the rank and `hp`: they are
  not negative
* `c`: the payments on entering a state (implicit), with `hc`: they are not negative
* `Λ`: the rate of each move (implicit), with `hΛ`: it is positive
* `ω`: the discount rate (implicit), with `hω`: `0 ≤ ω`
* `δ`: the step (implicit), with `hδ`: it is positive
* `n`: the number of events (implicit); `x`: the state (implicit), with `hn`: `rank x ≤ n`

The result is `e^(-n ω δ) V ≤ V_δ ≤ V` and `V - V_δ ≤ n ω δ V`, where the weights are
`Λ/(Λ + ω)` for `V` and `p g/(1 - (1 - p) g)`, `p = 1 - e^(-Λ δ)`, `g = e^(-ω δ)`, for `V_δ`. -/
theorem waitValue_clock_mem {p : Kern ℝ X X} (h : RankDecreasing rank p)
    (hp : ∀ x, Meas.NonNeg (p x)) {c : X → ℝ} (hc : ∀ x, 0 ≤ c x) {Λ : X → X → ℝ}
    (hΛ : ∀ x y, 0 < Λ x y) (hω : 0 ≤ ω) (hδ : 0 < δ) {n : ℕ} {x : X} (hn : rank x ≤ n) :
    let V := waitValue rank c p (fun x y => Λ x y / (Λ x y + ω)) x
    let Vδ := waitValue rank c p
      (fun x y => gridWeight (1 - Real.exp (-(Λ x y * δ))) (Real.exp (-(ω * δ)))) x
    Real.exp (-(n * ω * δ)) * V ≤ Vδ ∧ Vδ ≤ V ∧ V - Vδ ≤ n * ω * δ * V := by
  have key := waitValue_roundUp_mem h hp hc (fun x y => isTimeLaw_expMeasure (hΛ x y)) hω hδ hn
  simpa only [laplace_expMeasure (hΛ _ _) hω, laplace_roundUp_exp (hΛ _ _) hω hδ] using key

/-- **The Euler variant of a whole model**: in each step the event of the current move happens with
the probability `Λ δ`, and a step is discounted by `e^(-ω δ)`.

* `rank`: the rank of each state, a bound for the number of events to come (implicit)
* `x`: the state (implicit)
* `h`, `hp`, `hc`, `hΛ`: `RankDecreasing rank p`; `∀ (x : X), (p x).NonNeg`; `∀ (x : X), 0 ≤ c x`;
  `∀ (x y : X), 0 < Λ x y`
* `hω`, `hδ`, `h2`, `hn`: `0 ≤ ω`; `0 < δ`; `ω * δ ≤ 2`; `rank x ≤ n`
* `X`: the states; `rank`: their ranks (implicit)
* `p`: the probabilities of the moves (implicit), with `h`: they lower the rank and `hp`: they are
  not negative
* `c`: the payments on entering a state (implicit), with `hc`: they are not negative
* `Λ`: the rate of each move (implicit), with `hΛ`: it is positive
* `ω`: the discount rate (implicit), with `hω`: `0 ≤ ω`
* `δ`: the step (implicit), with `hδ`: it is positive
* `h1`: `Λ x y * δ ≤ 1`, so that it is a probability; `h2`: `ω δ ≤ 2`
* `n`: the number of events (implicit); `x`: the state (implicit), with `hn`: `rank x ≤ n`

The result is `(1 - ω δ/2) ^ n V ≤ V_E ≤ V` and `V - V_E ≤ n (ω δ/2) V`. -/
theorem waitValue_euler_mem {p : Kern ℝ X X} (h : RankDecreasing rank p)
    (hp : ∀ x, Meas.NonNeg (p x)) {c : X → ℝ} (hc : ∀ x, 0 ≤ c x) {Λ : X → X → ℝ}
    (hΛ : ∀ x y, 0 < Λ x y) (hω : 0 ≤ ω) (hδ : 0 < δ) (h1 : ∀ x y, Λ x y * δ ≤ 1) (h2 : ω * δ ≤ 2)
    {n : ℕ} {x : X} (hn : rank x ≤ n) :
    let V := waitValue rank c p (fun x y => Λ x y / (Λ x y + ω)) x
    let Vδ := waitValue rank c p (fun x y => gridWeight (Λ x y * δ) (Real.exp (-(ω * δ)))) x
    (1 - ω * δ / 2) ^ n * V ≤ Vδ ∧ Vδ ≤ V ∧ V - Vδ ≤ n * (ω * δ / 2) * V := by
  intro V Vδ
  have hw : ∀ x y, 0 ≤ Λ x y / (Λ x y + ω) := fun x y => by
    have := hΛ x y
    positivity
  have hx : 0 ≤ ω * δ := by positivity
  obtain ⟨h3, h4⟩ := waitValue_between (w' := fun x y => gridWeight (Λ x y * δ)
      (Real.exp (-(ω * δ)))) h hp hc hw (g := 1 - ω * δ / 2) (by linarith) (by linarith)
    (fun x y => (gridWeight_euler_half (hΛ x y) hω hδ (h1 x y)).1)
    (fun x y => (gridWeight_euler_half (hΛ x y) hω hδ (h1 x y)).2) hn
  refine ⟨h3, h4, ?_⟩
  have hV : 0 ≤ V := linSolve_nonneg rank _ (fun x y => by
    rw [reweight_apply]
    exact mul_nonneg (hp x y) (hw x y)) c hc x
  have h5 : 1 + (n : ℝ) * (-(ω * δ / 2)) ≤ (1 + -(ω * δ / 2)) ^ n :=
    one_add_mul_le_pow (by linarith) n
  have h6 := mul_le_mul_of_nonneg_right h5 hV
  rw [← sub_eq_add_neg] at h6
  linarith

/-- **No error at all** for expected discounted payments, with the probability `Λ δ` and the
discount `1/(1 + ω δ)` per step.

* `rank`: the rank of each state, a bound for the number of events to come
* `p`: an element of `Kern ℝ X X`
* `hΛ`, `hω`, `hδ`: `∀ (x y : X), 0 < Λ x y`; `0 ≤ ω`; `0 < δ`
* `X`: the states; `rank`: their ranks
* `c`: the payments; `p`: the probabilities of the moves
* `Λ`: the rate of each move (implicit), with `hΛ`: it is positive
* `ω`: the discount rate (implicit), with `hω`: `0 ≤ ω`
* `δ`: the step (implicit), with `hδ`: it is positive

The result is that the two values agree at every state. -/
theorem waitValue_euler_implicit (rank : X → ℕ) (c : X → ℝ) (p : Kern ℝ X X) {Λ : X → X → ℝ}
    (hΛ : ∀ x y, 0 < Λ x y) (hω : 0 ≤ ω) (hδ : 0 < δ) :
    waitValue rank c p (fun x y => gridWeight (Λ x y * δ) (1 / (1 + ω * δ)))
      = waitValue rank c p (fun x y => Λ x y / (Λ x y + ω)) := by
  simp only [gridWeight_euler_implicit (hΛ _ _) hω hδ]

/-! ### The bound is approached -/

/-- the moves of the chain: from `k + 1` events to come to `k`; 0 is the end.

The result is the kernel on ℕ. -/
noncomputable def chainKern : Kern ℝ ℕ ℕ
  | 0 => 0
  | k + 1 => Meas.pure k

/-- the payment of the chain: 1 at the end.

The result is the payment at each state. -/
def chainPay : ℕ → ℝ
  | 0 => 1
  | _ + 1 => 0

/-- the value of the chain with the same weight at every event.

* `w`: the weight of an event
* `n`: the number of events to come

The result is `w ^ n`. -/
theorem waitValue_chain (w : ℝ) (n : ℕ) :
    waitValue (fun k => k) chainPay chainKern (fun _ _ => w) n = w ^ n := by
  have h : RankDecreasing (fun k : ℕ => k) chainKern := by
    rintro (_ | k) y hy
    · simp [chainKern] at hy
    · have := Finset.mem_singleton.1 (Finsupp.support_single_subset hy)
      show y < k + 1
      omega
  induction n with
  | zero =>
    rw [waitValue, linSolve_eq (rankDecreasing_reweight h _)]
    simp [chainKern, chainPay, Meas.reweight, Meas.bind, Meas.expect]
  | succ k ih =>
    rw [waitValue, linSolve_eq (rankDecreasing_reweight h _), Meas.expect_reweight]
    change chainPay (k + 1) + Meas.expect (Meas.pure k)
      (fun y => w • waitValue (fun k => k) chainPay chainKern (fun _ _ => w) y) = w ^ (k + 1)
    simp [chainPay, Meas.pure, Meas.expect, ih, pow_succ, mul_comm]

/-- **The factor `e^(-n ω δ)` is approached** on the chain of `n` events with fast clocks.

* `hω`, `hδ`: `0 ≤ ω`; `0 < δ`
* `ω`: the discount rate (implicit), with `hω`: `0 ≤ ω`
* `δ`: the step (implicit), with `hδ`: it is positive
* `n`: the number of events

The result is that the ratio of the discretised to the exact value of the chain tends to
`e^(-n ω δ)` as the rate `Λ` of the clocks grows. -/
theorem chain_ratio_tendsto (hω : 0 ≤ ω) (hδ : 0 < δ) (n : ℕ) :
    Tendsto (fun Λ => waitValue (fun k => k) chainPay chainKern
        (fun _ _ => gridWeight (1 - Real.exp (-(Λ * δ))) (Real.exp (-(ω * δ)))) n
      / waitValue (fun k => k) chainPay chainKern (fun _ _ => Λ / (Λ + ω)) n) atTop
      (𝓝 (Real.exp (-(n * ω * δ)))) := by
  have h := (tendsto_gridWeight_ratio hω hδ).pow n
  have e : Real.exp (-(ω * δ)) ^ n = Real.exp (-(n * ω * δ)) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  rw [e] at h
  simpa only [waitValue_chain, div_pow] using h

/-! ### Payments while waiting -/

/-- **Payments while waiting**: besides `c x` on entering the state `x` a payment at the rate `r x`
flows until the next event. The waits get longer by the discretisation, so this part can grow.

* `rank`: the rank of each state, a bound for the number of events to come (implicit)
* `x`: the state (implicit)
* `h`, `hp`, `hp1`, `hc`: `RankDecreasing rank p`; `∀ (x : X), (p x).NonNeg`; `∀ (x : X), (p x).mass
  ≤ 1`; `∀ (x : X), 0 ≤ c x`
* `hr`, `hm`, `hω`, `hδ`: `∀ (x : X), 0 ≤ r x`; `∀ (x y : X), IsTimeLaw (m x y)`; `0 < ω`; `0 < δ`
* `hn`: `rank x ≤ n`
* `X`: the states; `rank`: their ranks (implicit)
* `p`: the probabilities of the moves (implicit), with `h`: they lower the rank, `hp`: they are not
  negative, and `hp1`: they add up to at most 1
* `c`: the payments on entering a state (implicit), with `hc`: they are not negative
* `r`: the rates of payment while waiting (implicit), with `hr`: they are not negative
* `m`: the law of the wait of each move (implicit), with `hm`: it is the law of a wait
* `ω`: the discount rate (implicit), with `hω`: it is positive
* `δ`: the step (implicit), with `hδ`: it is positive
* `n`: the number of events (implicit); `x`: the state (implicit), with `hn`: `rank x ≤ n`

The present value of a unit flow until the time `T` is `(1 - e^(-ω T))/ω`. The result is
`e^(-n ω δ) V ≤ V_δ ≤ V + δ U`, where `U` is the expected discounted sum of the rates `r` at the
states visited. -/
theorem waitValue_flow_mem {p : Kern ℝ X X} (h : RankDecreasing rank p)
    (hp : ∀ x, Meas.NonNeg (p x)) (hp1 : ∀ x, Meas.mass (p x) ≤ 1) {c r : X → ℝ}
    (hc : ∀ x, 0 ≤ c x) (hr : ∀ x, 0 ≤ r x) {m : X → X → Measure ℝ}
    (hm : ∀ x y, IsTimeLaw (m x y)) (hω : 0 < ω) (hδ : 0 < δ) {n : ℕ} {x : X} (hn : rank x ≤ n) :
    let w := fun x y => laplace ω (m x y)
    let w' := fun x y => laplace ω ((m x y).map (roundUp δ))
    let V := waitValue rank (fun x => c x + r x * Meas.expect (p x) fun y => (1 - w x y) / ω) p w x
    let Vδ := waitValue rank (fun x => c x + r x * Meas.expect (p x) fun y => (1 - w' x y) / ω)
      p w' x
    Real.exp (-(n * ω * δ)) * V ≤ Vδ ∧ Vδ ≤ V + δ * waitValue rank r p w x := by
  intro w w' V Vδ
  have hg : expFactor ω δ ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hg0 : 0 ≤ expFactor ω δ := (Real.exp_pos _).le
  have hw : ∀ x y, 0 ≤ w x y ∧ w x y ≤ 1 := fun x y =>
    ⟨(laplace_mem hω.le (hm x y)).1, (laplace_mem hω.le (hm x y)).2.trans
      (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (hm x y).le_one))⟩
  have hlo : ∀ x y, expFactor ω δ * w x y ≤ w' x y := fun x y =>
    (laplace_roundUp_mem hω.le hδ (hm x y)).1
  have hhi : ∀ x y, w' x y ≤ w x y := fun x y => (laplace_roundUp_mem hω.le hδ (hm x y)).2
  have hk : ∀ x, Meas.NonNeg (Meas.reweight (w x) (p x)) := fun x y => by
    rw [reweight_apply]
    exact mul_nonneg (hp x y) (hw x y).1
  have hk' : ∀ x, Meas.NonNeg (Meas.reweight (w' x) (p x)) := fun x y => by
    rw [reweight_apply]
    exact mul_nonneg (hp x y) ((mul_nonneg hg0 (hw x y).1).trans (hlo x y))
  -- the flow of one wait grows by at most `δ`
  have hstay : ∀ x, Meas.expect (p x) (fun y => (1 - w x y) / ω)
      ≤ Meas.expect (p x) (fun y => (1 - w' x y) / ω) := fun x =>
    Meas.expect_mono (hp x) fun y _ => div_le_div_of_nonneg_right (by linarith [hhi x y]) hω.le
  have hstay0 : ∀ x, 0 ≤ Meas.expect (p x) (fun y => (1 - w x y) / ω) := fun x =>
    Meas.expect_nonneg (hp x) fun y _ => div_nonneg (by linarith [(hw x y).2]) hω.le
  have hstay1 : ∀ x, Meas.expect (p x) (fun y => (1 - w' x y) / ω)
      ≤ Meas.expect (p x) (fun y => (1 - w x y) / ω) + δ := fun x => by
    have h1 : Meas.expect (p x) (fun y => (1 - w' x y) / ω)
        ≤ Meas.expect (p x) (fun y => (1 - w x y) / ω + δ) := by
      refine Meas.expect_mono (hp x) fun y _ => ?_
      rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ hω]
      have h2 : 1 - ω * δ ≤ expFactor ω δ := Real.one_sub_le_exp_neg _
      have h3 := mul_le_mul_of_nonneg_right h2 (hw x y).1
      have h4 : ω * δ * w x y ≤ ω * δ := mul_le_of_le_one_right (by positivity) (hw x y).2
      nlinarith [hlo x y]
    rw [Meas.expect_add_fun, expect_const] at h1
    nlinarith [hp1 x]
  constructor
  · have e : expFactor ω δ ^ n = Real.exp (-(n * ω * δ)) := by
      rw [expFactor, ← Real.exp_nat_mul]
      ring_nf
    have hc0 : ∀ x, 0 ≤ c x + r x * Meas.expect (p x) (fun y => (1 - w x y) / ω) := fun x =>
      add_nonneg (hc x) (mul_nonneg (hr x) (hstay0 x))
    rw [← e]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hg0 hg hn)
      (linSolve_nonneg rank _ hk _ hc0 x)).trans ?_
    refine linSolve_ge_share (rankDecreasing_reweight h w) (rankDecreasing_reweight h w') hk hg0 hg
      (fun x y => ?_) hc0 (fun x => ?_) x
    · rw [Finsupp.smul_apply, smul_eq_mul, reweight_apply, reweight_apply]
      nlinarith [mul_le_mul_of_nonneg_left (hlo x y) (hp x y)]
    · refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left (hstay x) (hr x)) _)
      split_ifs
      · rw [one_mul]
      · exact mul_le_of_le_one_left (hc0 x) hg
  · have h1 : Vδ ≤ linSolve rank (fun x => (c x + r x * Meas.expect (p x) fun y => (1 - w x y) / ω)
        + δ * r x) (fun x => Meas.reweight (w x) (p x)) x := by
      refine (linSolve_mono rank _ hk' _ _ (fun x => ?_) x).trans
        (linSolve_mono_kernel rank _ _ hk' (fun x y => ?_) _ (fun x => ?_) x)
      · nlinarith [mul_le_mul_of_nonneg_left (hstay1 x) (hr x)]
      · rw [reweight_apply, reweight_apply]
        exact mul_le_mul_of_nonneg_left (hhi x y) (hp x y)
      · have := mul_nonneg (hr x) (hstay0 x)
        have := mul_nonneg hδ.le (hr x)
        linarith [hc x]
    rw [linSolve_add (rankDecreasing_reweight h w)] at h1
    have h2 := linSolve_smul (S := ℝ) δ rank r (fun x => Meas.reweight (w x) (p x)) x
    simp only [smul_eq_mul] at h2
    beta_reduce at h1
    rw [h2] at h1
    exact h1

/-- **The value can grow**: one clock, no payment on entering a state, a unit flow while waiting.
The discretised value `(1 - w')/ω` is larger than the exact value `(1 - w)/ω = 1/(Λ + ω)`, for every
step.

* `hΛ`, `hω`, `hδ`: `0 < Λ`; `0 < ω`; `0 < δ`
* `Λ`: the rate (implicit), with `hΛ`: it is positive
* `ω`: the discount rate (implicit), with `hω`: it is positive
* `δ`: the step (implicit), with `hδ`: it is positive

The result is the strict inequality. -/
theorem flow_larger {Λ : ℝ} (hΛ : 0 < Λ) (hω : 0 < ω) (hδ : 0 < δ) :
    (1 - Λ / (Λ + ω)) / ω
      < (1 - gridWeight (1 - Real.exp (-(Λ * δ))) (Real.exp (-(ω * δ)))) / ω := by
  refine div_lt_div_of_pos_right (sub_lt_sub_left ?_ 1) hω
  have h1 : 1 + ω * δ < Real.exp (ω * δ) := by
    have := Real.add_one_lt_exp (x := ω * δ) (by positivity)
    linarith
  have h2 : 1 - Λ * δ ≤ Real.exp (-(Λ * δ)) := Real.one_sub_le_exp_neg _
  have hg := Real.exp_pos (-(ω * δ))
  have hq := Real.exp_pos (-(Λ * δ))
  have hq1 : Real.exp (-(Λ * δ)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hg1 : Real.exp (-(ω * δ)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have h3 : Real.exp (-(ω * δ)) * Real.exp (ω * δ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h4 : Real.exp (-(ω * δ)) * (1 + ω * δ) < 1 :=
    (mul_lt_mul_of_pos_left h1 hg).trans_eq h3
  set g := Real.exp (-(ω * δ))
  set q := Real.exp (-(Λ * δ))
  have hden : 0 < 1 - (1 - (1 - q)) * g := by nlinarith
  rw [gridWeight, div_lt_div_iff₀ hden (by linarith)]
  have h5 : (1 - q) * ω ≤ Λ * (δ * ω) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h5 hg.le, mul_lt_mul_of_pos_left h4 hΛ]

end SafeAgents.Discretise

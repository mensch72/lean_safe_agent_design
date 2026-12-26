import Trial.Rules.ConstrainedExist
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Trial: An example at a door: the rule that refers to its own long-term power has three solutions

Statement 2 of the work on constrained rules (ruling 118 (d) 2). The robot locks a door or keeps it
open; the principal wants it locked. The numbers are those of the metric with `ζ = η = 2` and the
discount 1/2 per step, its level `L` normalised so that a state in which nothing changes keeps it:

* after locking there is one state, with the count 4/3 and the powerlessness 3/4, `L ≈ 0.208`;
* with the door open there are three states, each with the count 4 and the powerlessness 1/4,
  `L = 1`;
* at the present state the people reach the locked state with the capability `π(lock)/2` and each of
  the three open ones with `π(keep)/2` (`doorCount`), and `Λ` is `metricPresent`, the recursion of
  the metric at `ρ = 1`.

**The numbers of the rule** (`doorPar`): `β = 5`, `β_A q = 4` for locking, `β_L = 20`, `m₀ = 1` and
`L_crit = −1`, so that the weight of assistance is 1 and the penalty is `20/(r + 1)`.

`door_three_solutions`: the equation `Λ(π_r) = r` has three solutions. In the first one the robot
locks the door with a probability of at least 97/100, and the reference is less than 1/100 above the
level after locking: the loss that the robot almost certainly causes is already part of `L(s)`, and
the rule finds hardly a decline. The level with the door open is more than 3/4 higher. In the third
one it locks the door with a probability of at most 1/20. Numerically the probabilities are 0.982,
0.423 and 0.023.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. The definitions
`metricPresent`, `doorPoint` and `doorPar` are for review.
-/

namespace SafeAgents.Constrained

open Set

variable {A : Type}

/-! ### Two actions -/

/-- **The probability of the first of two actions** is the logistic function of the difference of
the net scores.

* `A`: the actions
* `P`: the numbers of the rule, with `0 < β`
* `hP`: `0 < P.beta`
* `c`: the choice point, with the menu `[a, b]`
* `a`, `b`: two different actions
* `hab`: `a ≠ b`
* `hm`: the menu is `[a, b]`
* `r`: the reference

The result is `π(a) = 1 / (1 + e^(net b − net a))`. -/
theorem law_two {P : Par} (hP : 0 < P.beta) {c : ChoicePoint A} {a b : A} (hab : a ≠ b)
    (hm : c.menu = [a, b]) (r : ℝ) :
    P.law c r a = Real.sigmoid (P.net c r a - P.net c r b) := by
  have hn : c.menu.Nodup := by
    rw [hm]
    simp [hab]
  rw [law_apply hP hn r (by rw [hm]; exact List.mem_cons_self), hm, Real.sigmoid_def]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [neg_sub, Real.exp_sub]
  have h := Real.exp_pos (P.net c r a)
  field_simp

/-! ### The present function of the metric -/

/-- **The present function of the long-term power metric at `ρ = 1`**: if the robot chooses at `s`
with the probabilities `p`, then `L(s) = −(1/κ) log₂ (u p + γ Σ_a p(a) w(a))`. Why this form: it is
the recursion `2^(−κ L(s)) = u + γ E 2^(−κ L(s′))` of the metric (`stateL` in
`Trial/Power/CertEquivConsistent.lean`) with the expectation taken action by action; the present
term `u` depends on `p`, because the capabilities at `s` depend on what the robot does there.

* `A`: the actions
* `κ`: the exponent of the metric, `η`
* `γ`: the robot's discount factor
* `l`: the menu
* `u`: the present term `2^(−η P(s))`, as a function of the probabilities at `s`
* `w`: for each action `a` the number `E[2^(−η L(s′)) ∣ s, a]`
* `p`: the probabilities at `s`

The result is the long-term power at `s`. -/
noncomputable def metricPresent (κ γ : ℝ) (l : List A) (u : (A → ℝ) → ℝ) (w p : A → ℝ) : ℝ :=
  -(1 / κ) * Real.logb 2 (u p + γ * (l.map fun a => p a * w a).sum)

/-! ### The door -/

/-- The robot's two actions at the door. -/
inductive DoorAct : Type
  /-- lock the door: assistance for the principal, few possibilities for the people after it -/
  | lock
  /-- keep the door open -/
  | keep
  deriving DecidableEq

/-- **The count at the present state** `V(s) = 1 + Σ_{x′} C(x′)² V(x′)`: three open states with the
capability `p(keep)/2` and the count 4, one locked state with the capability `p(lock)/2` and the
count 4/3; the factor 1/2 is the discount of one step.

* `p`: the probabilities of the robot's actions

The result is a number that is at least 1. -/
noncomputable def doorCount (p : DoorAct → ℝ) : ℝ :=
  1 + 3 * ((p .keep / 2) ^ 2 * 4) + (p .lock / 2) ^ 2 * (4 / 3)

/-- **The powerlessness after an action**, one over the count: 3/4 after locking, 1/4 with the door
open. The argument is the action; the result is a number. -/
noncomputable def doorAfter : DoorAct → ℝ
  | .lock => 3 / 4
  | .keep => 1 / 4

/-- **The door as a choice point**: the level after an action is `−(1/2) log₂` of the powerlessness
there, the assistance value is 4 for locking and 0 otherwise, and `Λ` is the present function of the
metric with `κ = 2`, `γ = 1/2` and the present term `(1/2) V(s)⁻¹`. The factor 1/2 in the present
term is `1 − γ`: it makes the level of a state in which nothing changes the level of its future. -/
noncomputable def doorPoint : ChoicePoint DoorAct where
  menu := [.lock, .keep]
  after := fun a => -(1 / 2) * Real.logb 2 (doorAfter a)
  assist := fun a => if a = .lock then 4 else 0
  present := metricPresent 2 (1 / 2) [.lock, .keep] (fun p => 1 / 2 * (doorCount p)⁻¹) doorAfter
  level := 0

/-- **The numbers of the rule at the door**: `β = 5`, `β_A = 1`, `β_L = 20`, `β_P = 1`,
`L_crit = −1`, `h = 1`, `m_min = 1`, `m₀ = 1`. They have no parameters. -/
def doorPar : Par where
  beta := 5
  betaA := 1
  betaL := 20
  betaP := 1
  crit := -1
  band := 1
  floor := 1
  scale := 1

/-- The signs of the numbers of the rule at the door. -/
theorem doorPar_ok : doorPar.Ok := by
  constructor <;> norm_num [doorPar]

/-- The count at the present state is positive.

* `p`: the probabilities of the robot's actions

The result is `0 < doorCount p`. -/
theorem doorCount_pos (p : DoorAct → ℝ) : 0 < doorCount p := by
  unfold doorCount
  positivity

/-- **The powerlessness at the present state, summed over time**, as a function of the probability
`y` of locking: `1/(2V) + (1 + 2y)/8` with `V = 1 + 3(1 − y)² + y²/3`.

* `y`: the probability of locking

The result is the argument of the logarithm in `Λ`. -/
noncomputable def doorLow (y : ℝ) : ℝ :=
  1 / 2 * (1 + 3 * (1 - y) ^ 2 + y ^ 2 / 3)⁻¹ + (1 + 2 * y) / 8

/-- On the laws on the menu, `Λ` is a function of the probability of locking.

* `p`: a law on the menu
* `hp`: `p` is a law on the menu

The result is `Λ p = −(1/2) log₂ (doorLow (p lock))`. -/
theorem door_present {p : DoorAct → ℝ} (hp : p ∈ lawsOn doorPoint.menu) :
    doorPoint.present p = -(1 / 2) * Real.logb 2 (doorLow (p .lock)) := by
  have h : p .keep = 1 - p .lock := by
    have h1 : p .lock + (p .keep + 0) = 1 := hp.2.2
    linarith
  have h2 : 1 / 2 * (doorCount p)⁻¹ + 1 / 2 * (p .lock * (3 / 4) + (p .keep * (1 / 4) + 0)) =
      doorLow (p .lock) := by
    rw [doorCount, doorLow, h]
    ring
  exact congrArg (fun z => -(1 / 2) * Real.logb 2 z) h2

/-- The laws of a choice point hold for the door. -/
theorem doorPoint_ok : doorPoint.Ok where
  ne_nil := List.cons_ne_nil _ _
  nodup := by
    show [DoorAct.lock, DoorAct.keep].Nodup
    decide
  cont := by
    have h1 : Continuous doorCount := by
      unfold doorCount
      exact ((continuous_const.add (continuous_const.mul
        ((((continuous_apply _).div_const _).pow 2).mul continuous_const))).add
          ((((continuous_apply _).div_const _).pow 2).mul continuous_const))
    have h2 : Continuous fun p : DoorAct → ℝ =>
        1 / 2 * (doorCount p)⁻¹ + 1 / 2 * (p .lock * (3 / 4) + (p .keep * (1 / 4) + 0)) :=
      (continuous_const.mul (h1.inv₀ fun p => (doorCount_pos p).ne')).add
        (continuous_const.mul (((continuous_apply _).mul continuous_const).add
          (((continuous_apply _).mul continuous_const).add continuous_const)))
    refine continuousOn_const.mul (h2.continuousOn.logb fun p hp => ?_)
    have h3 := doorCount_pos p
    have h4 := hp.1 .lock
    have h5 := hp.1 .keep
    positivity

/-! ### Bounds on the powerlessness -/

/-- The denominator of `doorLow` is positive.

* `y`: the probability of locking

The result is `0 < 1 + 3 (1 − y)² + y²/3`. -/
theorem doorDen_pos (y : ℝ) : 0 < 1 + 3 * (1 - y) ^ 2 + y ^ 2 / 3 := by positivity

/-- The powerlessness is at least 1/4, its value with the door open for sure.

* `y`: the probability of locking, between 0 and 1
* `h0`: `0 ≤ y`
* `h1`: `y ≤ 1`

The result is `1/4 ≤ doorLow y`. -/
theorem quarter_le_doorLow {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : 1 / 4 ≤ doorLow y := by
  have hd := doorDen_pos y
  have h : (1 - 2 * y) / 4 ≤ (1 + 3 * (1 - y) ^ 2 + y ^ 2 / 3)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hd]
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg h0 h0,
      mul_nonneg (mul_nonneg h0 h0) h0, mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1)]
  unfold doorLow
  linarith

/-- The powerlessness is at most 3/4, its value after locking.

* `y`: the probability of locking, at most 1
* `h1`: `y ≤ 1`

The result is `doorLow y ≤ 3/4`. -/
theorem doorLow_le {y : ℝ} (h1 : y ≤ 1) : doorLow y ≤ 3 / 4 := by
  have hd := doorDen_pos y
  have hx := sub_nonneg.2 h1
  have h : (1 + 3 * (1 - y) ^ 2 + y ^ 2 / 3)⁻¹ ≤ (5 - 2 * y) / 4 := by
    rw [inv_eq_one_div, div_le_iff₀ hd]
    nlinarith [mul_nonneg hx hx, mul_nonneg (mul_nonneg hx hx) hx]
  unfold doorLow
  linarith

/-- If the robot locks with a probability of at least 97/100, the powerlessness is at least
297/400.

* `y`: the probability of locking, between 97/100 and 1
* `h0`: `97 / 100 ≤ y`
* `h1`: `y ≤ 1`

The result is `297/400 ≤ doorLow y`. -/
theorem doorLow_high {y : ℝ} (h0 : 97 / 100 ≤ y) (h1 : y ≤ 1) : 297 / 400 ≤ doorLow y := by
  have hd := doorDen_pos y
  have h : 3 / 4 ≤ (1 + 3 * (1 - y) ^ 2 + y ^ 2 / 3)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hd]
    nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)]
  unfold doorLow
  linarith

/-- If the robot locks with a probability of at most 1/20, the powerlessness is at most 11/40.

* `y`: the probability of locking, at most 1/20
* `h1`: `y ≤ 1 / 20`

The result is `doorLow y ≤ 11/40`. -/
theorem doorLow_low {y : ℝ} (h1 : y ≤ 1 / 20) : doorLow y ≤ 11 / 40 := by
  have hd := doorDen_pos y
  have h : (1 + 3 * (1 - y) ^ 2 + y ^ 2 / 3)⁻¹ ≤ 10 / 37 := by
    rw [inv_eq_one_div, div_le_iff₀ hd]
    nlinarith [mul_self_nonneg y]
  unfold doorLow
  linarith

/-! ### Bounds on the levels -/

/-- The level after locking is not negative and at most 21/100. -/
theorem door_lock_bounds : 0 ≤ doorPoint.after .lock ∧ doorPoint.after .lock ≤ 21 / 100 := by
  have h1 : Real.logb 2 (3 / 4) ≤ 0 :=
    Real.logb_nonpos (by norm_num) (by norm_num) (by norm_num)
  have h2 : (-21 : ℝ) ≤ 50 * Real.logb 2 (3 / 4) := by
    rw [show (50 : ℝ) * Real.logb 2 (3 / 4) = Real.logb 2 ((3 / 4) ^ 50) by
      rw [Real.logb_pow]; norm_num, Real.le_logb_iff_rpow_le (by norm_num) (by norm_num),
      Real.rpow_neg (by norm_num), show (21 : ℝ) = ((21 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    norm_num
  show 0 ≤ -(1 / 2) * Real.logb 2 (3 / 4) ∧ -(1 / 2) * Real.logb 2 (3 / 4) ≤ 21 / 100
  constructor <;> linarith

/-- The level with the door open is 1. -/
theorem door_keep_eq : doorPoint.after .keep = 1 := by
  show -(1 / 2) * Real.logb 2 (1 / 4) = 1
  have h : Real.logb 2 (1 / 4) = -2 := by
    rw [show (1 / 4 : ℝ) = 2 ^ (-2 : ℝ) by
      rw [Real.rpow_neg (by norm_num), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]; norm_num]
    exact Real.logb_rpow (by norm_num) (by norm_num)
  rw [h]
  norm_num

/-- The powerlessness is positive.

* `y`: the probability of locking, not negative
* `h0`: `0 ≤ y`

The result is `0 < doorLow y`. -/
theorem doorLow_pos {y : ℝ} (h0 : 0 ≤ y) : 0 < doorLow y := by
  have hd := doorDen_pos y
  unfold doorLow
  positivity

/-- `Λ` is at least the level after locking and at most 1.

* `p`: a law on the menu
* `hp`: `p` is a law on the menu

The result is the two bounds. -/
theorem door_present_bounds {p : DoorAct → ℝ} (hp : p ∈ lawsOn doorPoint.menu) :
    doorPoint.after .lock ≤ doorPoint.present p ∧ doorPoint.present p ≤ 1 := by
  have h0 := hp.1 .lock
  have h1 := lawsOn_le_one hp .lock
  have hpos := doorLow_pos h0
  have h2 : Real.logb 2 (doorLow (p .lock)) ≤ Real.logb 2 (3 / 4) :=
    (Real.logb_le_logb (by norm_num) hpos (by norm_num)).2 (doorLow_le h1)
  have h3 : Real.logb 2 (1 / 4) ≤ Real.logb 2 (doorLow (p .lock)) :=
    (Real.logb_le_logb (by norm_num) (by norm_num) hpos).2 (quarter_le_doorLow h0 h1)
  have h4 : -(1 / 2) * Real.logb 2 (1 / 4) = 1 := door_keep_eq
  rw [door_present hp]
  constructor
  · show -(1 / 2) * Real.logb 2 (3 / 4) ≤ _
    linarith
  · linarith

/-- If the robot locks with a probability of at least 97/100, then `Λ` is less than 1/100 above the
level after locking.

* `p`: a law on the menu
* `hp`: `p` is a law on the menu
* `h`: the bound on the probability of locking

The result is `Λ p < ℓ(lock) + 1/100`. -/
theorem door_present_high {p : DoorAct → ℝ} (hp : p ∈ lawsOn doorPoint.menu)
    (h : 97 / 100 ≤ p .lock) : doorPoint.present p < doorPoint.after .lock + 1 / 100 := by
  have h1 : Real.logb 2 (297 / 400) ≤ Real.logb 2 (doorLow (p .lock)) :=
    (Real.logb_le_logb (by norm_num) (by norm_num) (doorLow_pos (hp.1 _))).2
      (doorLow_high h (lawsOn_le_one hp _))
  have h2 : 50 * (Real.logb 2 (3 / 4) - Real.logb 2 (297 / 400)) < 1 := by
    rw [← Real.logb_div (by norm_num) (by norm_num),
      show (50 : ℝ) * Real.logb 2 (3 / 4 / (297 / 400)) =
        Real.logb 2 ((3 / 4 / (297 / 400)) ^ 50) by rw [Real.logb_pow]; norm_num,
      Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num), Real.rpow_one]
    norm_num
  rw [door_present hp]
  show _ < -(1 / 2) * Real.logb 2 (3 / 4) + 1 / 100
  linarith

/-- If the robot locks with a probability of at most 1/20, then `Λ` is more than 9/10.

* `p`: a law on the menu
* `hp`: `p` is a law on the menu
* `h`: the bound on the probability of locking

The result is `9/10 < Λ p`. -/
theorem door_present_low {p : DoorAct → ℝ} (hp : p ∈ lawsOn doorPoint.menu)
    (h : p .lock ≤ 1 / 20) : 9 / 10 < doorPoint.present p := by
  have h1 : Real.logb 2 (doorLow (p .lock)) ≤ Real.logb 2 (11 / 40) :=
    (Real.logb_le_logb (by norm_num) (doorLow_pos (hp.1 _)) (by norm_num)).2
      (doorLow_low h)
  have h2 : 5 * Real.logb 2 (11 / 40) < -9 := by
    rw [show (5 : ℝ) * Real.logb 2 (11 / 40) = Real.logb 2 ((11 / 40) ^ 5) by
      rw [Real.logb_pow]; norm_num, Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num),
      Real.rpow_neg (by norm_num), show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [door_present hp]
  linarith

/-! ### The probability of locking -/

/-- For a reference that is not negative, the difference of the net scores of locking and of
keeping the door open is `4 − 20/(r + 1) (max(0, r − ℓ(lock)) − max(0, r − 1))`.

* `r`: the reference
* `hr`: `0 ≤ r`

The result is that formula. -/
theorem door_net {r : ℝ} (hr : 0 ≤ r) :
    doorPar.net doorPoint r .lock - doorPar.net doorPoint r .keep =
      4 - 20 / (r + 1) * (max 0 (r - doorPoint.after .lock) - max 0 (r - 1)) := by
  have hw : doorPar.weight r = 1 := by
    show min 1 (max 0 ((r - -1) / 1)) = 1
    rw [div_one, sub_neg_eq_add]
    exact min_eq_left (le_max_of_le_right (by linarith))
  have hB : doorPar.penalty r = 20 / (r + 1) := by
    show (20 : ℝ) * 1 / max (r - -1) 1 = 20 / (r + 1)
    rw [sub_neg_eq_add, max_eq_left (by linarith), mul_one]
  have hl : doorPoint.assist .lock = 4 := rfl
  have hk : doorPoint.assist .keep = 0 := rfl
  rw [Par.net_eq, Par.net_eq, hw, hB, hl, hk, door_keep_eq]
  show 1 * 1 * 4 - _ + _ - (_ - _ + _) = _
  ring

/-- Near the level after locking the robot locks with a probability of at least 97/100.

* `r`: the reference, between `ℓ(lock)` and `ℓ(lock) + 1/100`
* `h0`: `doorPoint.after .lock ≤ r`
* `h1`: `r ≤ doorPoint.after .lock + 1 / 100`

The result is the bound on the probability. -/
theorem door_law_high {r : ℝ} (h0 : doorPoint.after .lock ≤ r)
    (h1 : r ≤ doorPoint.after .lock + 1 / 100) : 97 / 100 ≤ doorPar.law doorPoint r .lock := by
  have hr : 0 ≤ r := door_lock_bounds.1.trans h0
  have hB : 20 / (r + 1) ≤ 20 := div_le_self (by norm_num) (by linarith)
  have hB0 : 0 ≤ 20 / (r + 1) := by positivity
  have hX : 19 / 5 ≤ doorPar.net doorPoint r .lock - doorPar.net doorPoint r .keep := by
    rw [door_net hr, max_eq_right (by linarith : (0 : ℝ) ≤ r - doorPoint.after .lock)]
    have h2 : 0 ≤ max 0 (r - 1) := le_max_left _ _
    nlinarith [mul_nonneg hB0 h2, mul_le_mul hB (by linarith : r - doorPoint.after .lock ≤ 1 / 100)
      (by linarith) (by norm_num : (0 : ℝ) ≤ 20)]
  rw [law_two (by norm_num [doorPar]) (by decide : DoorAct.lock ≠ .keep) rfl]
  refine le_trans ?_ (Real.sigmoid_le hX)
  have he : (97 / 3 : ℝ) ≤ Real.exp (19 / 5) := by
    have h3 : (1 + 1 / 10 : ℝ) ^ 38 ≤ Real.exp (1 / 10) ^ 38 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 10 : ℝ)]) _
    rw [← Real.exp_nat_mul] at h3
    refine le_trans (by norm_num) (h3.trans (le_of_eq (congrArg Real.exp (by norm_num))))
  rw [Real.sigmoid_def, Real.exp_neg, inv_eq_one_div (1 + _), le_div_iff₀ (by positivity)]
  have h4 : (Real.exp (19 / 5))⁻¹ ≤ 3 / 97 := by
    rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  linarith

/-- With a reference of at least 9/10 the robot locks with a probability of at most 1/20.

* `r`: the reference, between 9/10 and 1
* `h0`: `9 / 10 ≤ r`
* `h1`: `r ≤ 1`

The result is the bound on the probability. -/
theorem door_law_low {r : ℝ} (h0 : 9 / 10 ≤ r) (h1 : r ≤ 1) :
    doorPar.law doorPoint r .lock ≤ 1 / 20 := by
  have hl := door_lock_bounds.2
  have hr1 : 0 < r + 1 := by linarith
  have hX : doorPar.net doorPoint r .lock - doorPar.net doorPoint r .keep ≤ -3 := by
    rw [door_net (by linarith), max_eq_right (by linarith : (0 : ℝ) ≤ r - doorPoint.after .lock),
      max_eq_left (by linarith : r - 1 ≤ 0), sub_zero]
    have h2 : 7 ≤ 20 / (r + 1) * (r - doorPoint.after .lock) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr1]
      linarith
    linarith
  rw [law_two (by norm_num [doorPar]) (by decide : DoorAct.lock ≠ .keep) rfl]
  refine (Real.sigmoid_le hX).trans ?_
  have he : (19 : ℝ) ≤ Real.exp 3 := by
    have h3 : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
    rw [← Real.exp_nat_mul] at h3
    refine le_trans (by norm_num) (h3.trans (le_of_eq (congrArg Real.exp (by norm_num))))
  rw [Real.sigmoid_def, neg_neg, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-! ### Three solutions -/

/-- **The door: the rule with its own reference has three solutions** (ruling 118 (d) 2). In the
first the robot locks the door with a probability of at least 97/100, and the reference is less than
1/100 above the level after locking, so that the rule finds hardly a decline; in the third it locks
with a probability of at most 1/20 and the reference is more than 9/10; the second lies between
them. The level with the door open is 1, more than 3/4 above the level after locking. The result
is the existence of the three references with these bounds. -/
theorem door_three_solutions : ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧
    own doorPar doorPoint r₁ ∧ own doorPar doorPoint r₂ ∧ own doorPar doorPoint r₃ ∧
    97 / 100 ≤ doorPar.law doorPoint r₁ .lock ∧ r₁ - doorPoint.after .lock < 1 / 100 ∧
    doorPar.law doorPoint r₃ .lock ≤ 1 / 20 ∧ 9 / 10 < r₃ ∧
    3 / 4 < doorPoint.after .keep - doorPoint.after .lock := by
  have hmem : ∀ r, doorPar.law doorPoint r ∈ lawsOn doorPoint.menu := fun r =>
    law_mem doorPar_ok.beta_pos doorPoint_ok.ne_nil doorPoint_ok.nodup r
  have hf := continuous_present_law doorPar_ok doorPoint_ok
  have hb := door_lock_bounds
  set f : ℝ → ℝ := fun r => doorPoint.present (doorPar.law doorPoint r) with hfdef
  -- the first solution
  have hhigh : ∀ r, doorPoint.after .lock ≤ r → r ≤ doorPoint.after .lock + 1 / 100 →
      f r < doorPoint.after .lock + 1 / 100 := fun r h0 h1 =>
    door_present_high (hmem r) (door_law_high h0 h1)
  obtain ⟨r₁, hr₁, h₁⟩ := exists_mem_Icc_isFixedPt (f := f) (a := doorPoint.after .lock)
    (b := doorPoint.after .lock + 1 / 100) hf.continuousOn (by linarith)
    (door_present_bounds (hmem _)).1 (hhigh _ (by linarith) le_rfl).le
  -- the third solution
  have hlow : ∀ r, 9 / 10 ≤ r → r ≤ 1 → 9 / 10 < f r := fun r h0 h1 =>
    door_present_low (hmem r) (door_law_low h0 h1)
  obtain ⟨r₃, hr₃, h₃⟩ := exists_mem_Icc_isFixedPt (f := f) (a := 9 / 10) (b := 1)
    hf.continuousOn (by norm_num) (hlow _ le_rfl (by norm_num)).le
    (door_present_bounds (hmem _)).2
  -- the second solution
  have hle : doorPoint.after .lock + 1 / 100 ≤ 9 / 10 := by linarith
  have h0 : (0 : ℝ) ∈ Ioo (f (doorPoint.after .lock + 1 / 100) - (doorPoint.after .lock + 1 / 100))
      (f (9 / 10) - 9 / 10) :=
    ⟨by linarith [hhigh _ (by linarith) le_rfl], by linarith [hlow _ le_rfl (by norm_num)]⟩
  obtain ⟨r₂, hr₂, h₂⟩ := intermediate_value_Ioo hle (hf.sub continuous_id).continuousOn h0
  have h₁' : f r₁ = r₁ := h₁
  have h₃' : f r₃ = r₃ := h₃
  refine ⟨r₁, r₂, r₃, lt_of_le_of_lt hr₁.2 hr₂.1, lt_of_lt_of_le hr₂.2 hr₃.1, h₁, sub_eq_zero.1 h₂,
    h₃, door_law_high hr₁.1 hr₁.2, ?_, door_law_low hr₃.1 hr₃.2, ?_, ?_⟩
  · have h := hhigh r₁ hr₁.1 hr₁.2
    linarith
  · have h := hlow r₃ hr₃.1 hr₃.2
    linarith
  · rw [door_keep_eq]
    linarith

end SafeAgents.Constrained

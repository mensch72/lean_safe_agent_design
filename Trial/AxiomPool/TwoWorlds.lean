import Trial.AxiomPool.Agree

/-!
# Two small worlds in which the orders can be told apart (trial, for review)

Two worlds with the situations `false` and `true`:

* `clock r`: first `false`, for the time after which half of the discounted weight is left, then
  `true` for ever. So both situations have the same weight, and there is no chance.
* `coin`: a fair coin decides which of the two situations lasts for ever. So both have the same
  chance, and time plays no role.

In these worlds each of the three metrics is of one of two kinds, with an exponent `ζ`:

* `ByMoments L ξ ζ μ`: `2^(−ζ L) = k (Z(false)^(ζ/ξ) + Z(true)^(ζ/ξ))`, where the sum
  `Z(s) = ∑ ω 2^(−ξ x(s))` is the powerlessness of all humans in the situation `s`;
* `ByLives L ξ ζ μ`: `2^(−ξ L) = k ∑ ω ((2^(−ζ x(false)) + 2^(−ζ x(true)))/2)^(ξ/ζ)`, a sum over the
  lives.

| | `clock` (`ζ = η`) | `coin` (`ζ = θ`) |
|---|---|---|
| `humansTimeChance` | by moments, `htc_clock` | by moments, `htc_coin` |
| `timeHumansChance` | by lives, `thc_livesSure` with `LivesSure.clock` | by moments, `thc_coin` |
| `timeChanceHumans` | by lives, `tch_livesSure` with `LivesSure.clock` | by lives, `tch_coin` |

For `ζ = ξ` the two kinds are the same. For `ζ ≠ ξ` they are told apart by two humans:

* **by moments** it matters whether two humans have the same life or mirrored lives, although each
  has the same long-term power in both cases (`eq_of_mirror`);
* **by lives** it matters whether one human has the high and the other the low power at both times,
  or each has one of them once, although the powers in each situation are the same in both cases
  (`steady_lt`, `lt_steady`).

Nearly all "only if" parts of the verdicts on the axioms across humans come from these facts.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. The definitions
`two`, `clock`, `coin`, `ByMoments`, `ByLives` are technical.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births

namespace Pool

/-! ### The two worlds -/

/-- a life in a world with the situations `false` and `true`.

* `u`, `v`: the power in `false` and in `true`

The result is the life. -/
def two (u v : ℝ) : Bool → ℝ := fun s => bif s then v else u

/-- the power in `false`.

* `u`, `v`: the power in `false` and in `true`

The result is `u`. -/
theorem two_false (u v : ℝ) : two u v false = u := rfl

/-- the power in `true`.

* `u`, `v`: the power in `false` and in `true`

The result is `v`. -/
theorem two_true (u v : ℝ) : two u v true = v := rfl

/-- **First one situation, then the other, with equal weight.** The first lasts for the time
`ln 2 / r`, after which half of the discounted weight is left.

* `r`: the rate of discounting

The result is a course of events. -/
noncomputable def clock (r : ℝ) : Course Bool := .move (Real.log 2 / r) false (.stay true)

/-- **A fair coin decides which situation lasts for ever.** The result is a prospect. -/
noncomputable def coin : Prospect Bool :=
  (1 / 2 : ℝ) • Meas.pure (.stay false) + (1 / 2 : ℝ) • Meas.pure (.stay true)

/-- the first situation of `clock` lasts for a positive time.

* `hr`: `0 < r`
* `r`: the rate (implicit), `hr`: positive

The result is `0 < ln 2 / r`. -/
theorem clock_time {r : ℝ} (hr : 0 < r) : 0 < Real.log 2 / r := div_pos (Real.log_pos one_lt_two) hr

/-- no time of `clock` is negative.

* `hr`: `0 < r`
* `r`: the rate (implicit), `hr`: positive

The result is `Course.Ok`. -/
theorem clock_ok {r : ℝ} (hr : 0 < r) : (clock r).Ok := ⟨(clock_time hr).le, trivial⟩

/-- in `clock` both situations have half of the weight.

* `hr`: `0 < r`
* `r`: the rate (implicit), `hr`: positive
* `κ`, `y`: the unit and the numbers

The result is the total. -/
theorem total_clock {r : ℝ} (hr : 0 < r) (κ : ℝ) (y : Bool → ℝ) :
    (clock r).total r κ y = κ * ((y false + y true) / 2) := by
  have e : expFactor r (Real.log 2 / r) = 1 / 2 := by
    rw [expFactor, mul_div_cancel₀ _ hr.ne', Real.exp_neg, Real.exp_log two_pos, one_div]
  simp only [clock, Course.total, e]
  ring

/-- the expectation over the fair coin.

* `f`: a number for each course

The result is the mean of the two values. -/
theorem expect_coin (f : Course Bool → ℝ) :
    Meas.expect coin f = (f (.stay false) + f (.stay true)) / 2 := by
  rw [coin, Meas.expect_add, Meas.expect_smul, Meas.expect_smul, Meas.expect_pure,
    Meas.expect_pure, smul_eq_mul, smul_eq_mul]
  ring

/-- the fair coin is a probability law without negative times. The result is `Prospect.Ok`. -/
theorem coin_ok : Prospect.Ok coin := by
  classical
  refine ⟨⟨(Meas.nonNeg_iff _).2 fun a => ?_, ?_⟩, fun c hc => ?_⟩
  · simp only [coin, Finsupp.add_apply, Finsupp.smul_apply, Meas.pure, Finsupp.single_apply,
      smul_eq_mul]
    split_ifs <;> norm_num
  · rw [Meas.mass_eq_expect, expect_coin]
    norm_num
  · cases c with
    | stay s => trivial
    | move d s c =>
      refine absurd ?_ (Finsupp.mem_support_iff.1 hc)
      simp [coin, Meas.pure]

/-- the step over time on a situation that lasts for ever.

* `S`: the situations (implicit)
* `p`: the numbers
* `x`, `s`: the powers and the situation

The result is `x s − (1/η) log₂ κ`. -/
theorem overTime_stay {S : Type} (p : Exps) (x : S → ℝ) (s : S) :
    overTime p.η p.r p.κ x (.stay s) = x s + levelL p.η p.κ := by
  show levelL p.η (p.κ * lowOf p.η (x s)) = _
  rw [levelL_mul _ p.κ_pos (lowOf_pos _ _), levelL_lowOf p.η_pos.ne', add_comm]

/-- a common shift of all powers passes through the step over the humans.

* `hξ`, `hn`: `ξ ≠ 0`; `Pool.Peopled n`
* `X`: what a human can have (implicit)
* `ξ`: the exponent (implicit), `hξ`: not 0
* `n`: the population (implicit), `hn`: somebody is there, with positive numbers
* `f`, `a`: a power for each `X`, and the shift

The result is `overHumans (f + a) = overHumans f + a`. -/
theorem overHumans_shift {X : Type} {ξ : ℝ} (hξ : ξ ≠ 0) {n : Population X} (hn : Peopled n)
    (f : X → ℝ) (a : ℝ) : overHumans ξ (n.map fun q => (q.1, f q.2 + a)) =
      overHumans ξ (n.map fun q => (q.1, f q.2)) + a := by
  have h1 := hn.map f
  have e : (n.map fun q => (q.1, f q.2 + a)) = raise a (n.map fun q => (q.1, f q.2)) := by
    rw [raise, Multiset.map_map]
    rfl
  rw [e, overHumans, aggOf, aggLow_raise, levelL_mul ξ (lowOf_pos _ _) (aggLow_pos ξ h1.ne h1.pos),
    levelL_lowOf hξ, add_comm]
  rfl

/-- the powerlessness of all humans, seen with another exponent.

* `hm`: `Pool.Peopled m`
* `ζ`: the other exponent
* `ξ`: the exponent over the humans (implicit)
* `m`: the powers (implicit), `hm`: somebody is there

The result is `2^(−ζ P) = Z^(ζ/ξ)` for `P = overHumans ξ m` and `Z = aggLow ξ m`. -/
theorem lowOf_overHumans_rpow (ζ : ℝ) {ξ : ℝ} {m : Population ℝ} (hm : Peopled m) :
    lowOf ζ (overHumans ξ m) = aggLow ξ m ^ (ζ / ξ) :=
  lowOf_levelL_rpow ζ ξ (aggLow_pos ξ hm.ne hm.pos)

/-! ### The two kinds -/

/-- **By moments**: first over the humans in each situation, then over the two situations with the
exponent `ζ`.

* `L`: the metric
* `ξ`, `ζ`: the exponent over the humans and the one over the situations
* `μ`: the world

The result is a proposition. -/
def ByMoments (L : LongMetric) (ξ ζ : ℝ) (μ : Prospect Bool) : Prop :=
  ∃ k, 0 < k ∧ ∀ m : Population (Bool → ℝ), Peopled m → lowOf ζ (L Bool μ m) =
    k * (aggLow ξ (profile m false) ^ (ζ / ξ) + aggLow ξ (profile m true) ^ (ζ / ξ))

/-- **By lives**: first over the two situations with the exponent `ζ`, for each life, then over the
humans.

* `L`: the metric
* `ξ`, `ζ`: the exponent over the humans and the one over the situations
* `μ`: the world

The result is a proposition. -/
def ByLives (L : LongMetric) (ξ ζ : ℝ) (μ : Prospect Bool) : Prop :=
  ∃ k, 0 < k ∧ ∀ m : Population (Bool → ℝ), Peopled m → lowOf ξ (L Bool μ m) =
    k * (m.map fun q => q.1 * ((lowOf ζ (q.2 false) + lowOf ζ (q.2 true)) / 2) ^ (ξ / ζ)).sum

/-- first over the humans, in the world with a clock: by moments, with the exponent over time.

* `p`: the numbers

The result is `ByMoments`. -/
theorem htc_clock (p : Exps) :
    ByMoments (humansTimeChance p) p.ξ p.η (Meas.pure (clock p.r)) :=
  ⟨p.κ / 2, half_pos p.κ_pos, fun m hm => by
    rw [humansTimeChance, overChance_pure p.θ_pos.ne', lowOf_overTime p _ (clock_ok p.r_pos),
      total_clock p.r_pos, lowOf_overHumans_rpow _ (hm.at _), lowOf_overHumans_rpow _ (hm.at _)]
    ring⟩

/-- first over the humans, in the world with a coin: by moments, with the exponent over chance.

* `p`: the numbers

The result is `ByMoments`. -/
theorem htc_coin (p : Exps) : ByMoments (humansTimeChance p) p.ξ p.θ coin :=
  ⟨lowOf p.θ (levelL p.η p.κ) / 2, half_pos (lowOf_pos _ _), fun m hm => by
    rw [humansTimeChance, lowOf_overChance p.θ_pos.ne' coin_ok.prob, expect_coin, overTime_stay,
      overTime_stay, lowOf_add, lowOf_add, lowOf_overHumans_rpow _ (hm.at _),
      lowOf_overHumans_rpow _ (hm.at _)]
    ring⟩

/-- first over time, then over the humans, in the world with a coin: by moments, since time plays no
role there.

* `p`: the numbers

The result is `ByMoments`. -/
theorem thc_coin (p : Exps) : ByMoments (timeHumansChance p) p.ξ p.θ coin :=
  ⟨lowOf p.θ (levelL p.η p.κ) / 2, half_pos (lowOf_pos _ _), fun m hm => by
    have e : ∀ s, overHumans p.ξ (m.map fun q => (q.1, overTime p.η p.r p.κ q.2 (.stay s))) =
        overHumans p.ξ (profile m s) + levelL p.η p.κ := fun s => by
      simp only [overTime_stay]
      exact overHumans_shift p.ξ_pos.ne' hm (fun x : Bool → ℝ => x s) _
    rw [timeHumansChance, lowOf_overChance p.θ_pos.ne' coin_ok.prob, expect_coin, e, e, lowOf_add,
      lowOf_add, lowOf_overHumans_rpow _ (hm.at _), lowOf_overHumans_rpow _ (hm.at _)]
    ring⟩

/-- a metric that goes through the lives, in the world with a clock: by lives, with the exponent
over time.

* `p`, `L`: the numbers and the metric (implicit)
* `h`: without chance it goes through the lives

The result is `ByLives`. -/
theorem LivesSure.clock {p : Exps} {L : LongMetric} (h : LivesSure p L) :
    ByLives L p.ξ p.η (Meas.pure (clock p.r)) :=
  ⟨p.κ ^ (p.ξ / p.η), Real.rpow_pos_of_pos p.κ_pos _, fun m hm => by
    have hc := clock_ok p.r_pos
    rw [h _ _ m hc hm, lowOf_overHumans p.ξ_pos.ne'
      (hm.map fun x : Bool → ℝ => overTime p.η p.r p.κ x (Pool.clock p.r)), aggLow,
      Multiset.map_map, ← Multiset.sum_map_mul_left]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun q _ => ?_)
    show q.1 * lowOf p.ξ (overTime p.η p.r p.κ q.2 (Pool.clock p.r)) = _
    have h0 := half_pos (add_pos (lowOf_pos p.η (q.2 false)) (lowOf_pos p.η (q.2 true)))
    rw [overTime, total_clock p.r_pos, lowOf_levelL_rpow _ _ (mul_pos p.κ_pos h0),
      Real.mul_rpow p.κ_pos.le h0.le]
    ring⟩

/-- first over time, then over chance, in the world with a coin: by lives, with the exponent over
chance.

* `p`: the numbers

The result is `ByLives`. -/
theorem tch_coin (p : Exps) : ByLives (timeChanceHumans p) p.ξ p.θ coin :=
  ⟨lowOf p.θ (levelL p.η p.κ) ^ (p.ξ / p.θ), Real.rpow_pos_of_pos (lowOf_pos _ _) _,
    fun m hm => by
    rw [timeChanceHumans, lowOf_overHumans p.ξ_pos.ne'
      (hm.map fun x : Bool → ℝ => overChance p.θ coin (overTime p.η p.r p.κ x)), aggLow,
      Multiset.map_map, ← Multiset.sum_map_mul_left]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun q _ => ?_)
    show q.1 * lowOf p.ξ (overChance p.θ coin (overTime p.η p.r p.κ q.2)) = _
    have h0 := half_pos (add_pos (lowOf_pos p.θ (q.2 false)) (lowOf_pos p.θ (q.2 true)))
    have e : Meas.expect coin (fun c => lowOf p.θ (overTime p.η p.r p.κ q.2 c)) =
        lowOf p.θ (levelL p.η p.κ) * ((lowOf p.θ (q.2 false) + lowOf p.θ (q.2 true)) / 2) := by
      rw [expect_coin, overTime_stay, overTime_stay, lowOf_add, lowOf_add]
      ring
    rw [overChance, e, lowOf_levelL_rpow _ _ (mul_pos (lowOf_pos _ _) h0),
      Real.mul_rpow (lowOf_pos _ _).le h0.le]
    ring⟩

/-! ### Two humans tell the kinds apart -/

/-- the power of a mean is below the mean of the powers, for an exponent above 1.

* `he`, `ha`, `hb`, `hab`: `1 < e`; `0 < a`; `0 < b`; `a ≠ b`
* `e`: the exponent (implicit), `he`: above 1
* `a`, `b`: two positive numbers (implicit), `ha`, `hb`; `hab`: they differ

The result is `2 (a + b)^e < (2a)^e + (2b)^e`. -/
theorem mean_lt {e a b : ℝ} (he : 1 < e) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    (a + b) ^ e + (a + b) ^ e < (a + a) ^ e + (b + b) ^ e := by
  have h := (strictConvexOn_rpow he).2 (Set.mem_Ici.2 (add_pos ha ha).le)
    (Set.mem_Ici.2 (add_pos hb hb).le) (fun h => hab (by linarith)) one_half_pos one_half_pos
    (add_halves (1 : ℝ))
  simp only [smul_eq_mul] at h
  rw [show 1 / 2 * (a + a) + 1 / 2 * (b + b) = a + b by ring] at h
  linarith

/-- the power of a mean is above the mean of the powers, for an exponent below 1.

* `h0`, `h1`: `0 < e`; `e < 1`
* `e`: the exponent (implicit), `h0`, `h1`: between 0 and 1
* `a`, `b`, `ha`, `hb`, `hab`: as in `mean_lt`

The result is `(2a)^e + (2b)^e < 2 (a + b)^e`. -/
theorem lt_mean {e a b : ℝ} (h0 : 0 < e) (h1 : e < 1) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    (a + a) ^ e + (b + b) ^ e < (a + b) ^ e + (a + b) ^ e := by
  have h := (Real.strictConcaveOn_rpow h0 h1).2 (Set.mem_Ici.2 (add_pos ha ha).le)
    (Set.mem_Ici.2 (add_pos hb hb).le) (fun h => hab (by linarith)) one_half_pos one_half_pos
    (add_halves (1 : ℝ))
  simp only [smul_eq_mul] at h
  rw [show 1 / 2 * (a + a) + 1 / 2 * (b + b) = a + b by ring] at h
  linarith

/-- the two sides of `mean_lt` agree for no exponent but 1.

* `h0`: `0 < e`
* `e`: the exponent (implicit), `h0`: positive
* `a`, `b`, `ha`, `hb`, `hab`: as in `mean_lt`
* `h`: the two sides agree

The result is `e = 1`. -/
theorem eq_one_of_mean {e a b : ℝ} (h0 : 0 < e) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (h : (a + b) ^ e + (a + b) ^ e = (a + a) ^ e + (b + b) ^ e) : e = 1 := by
  rcases lt_trichotomy e 1 with h1 | h1 | h1
  · exact absurd h (lt_mean h0 h1 ha hb hab).ne'
  · exact h1
  · exact absurd h (mean_lt h1 ha hb hab).ne

/-- the powerlessness of two humans in one situation.

* `S`: the situations (implicit)
* `ξ`: the exponent
* `x`, `y`: the two lives
* `s`: the situation

The result is the sum of the two terms. -/
theorem aggLow_two {S : Type} (ξ : ℝ) (x y : S → ℝ) (s : S) :
    aggLow ξ (profile ((1, x) ::ₘ (1, y) ::ₘ 0) s) = lowOf ξ (x s) + lowOf ξ (y s) := by
  rw [aggLow_pair, one_mul, one_mul]
  exact congrArg _ (add_zero _)

/-- **By moments, mirrored lives do not count as equal lives.** If two humans with the same life
`(u, v)` count as much as two humans with the lives `(v, u)` and `(u, v)`, the two exponents agree.

* `huv`: `u ≠ v`
* `L`, `ξ`, `ζ`, `μ`: the metric, the exponents and the world (implicit)
* `h`: the metric is by moments there
* `hξ`, `hζ`: the exponents are positive
* `u`, `v`: two powers (implicit), `huv`: they differ
* `he`: the two populations have the same value

The result is `ξ = ζ`. -/
theorem eq_of_mirror {L : LongMetric} {ξ ζ : ℝ} {μ : Prospect Bool} (h : ByMoments L ξ ζ μ)
    (hξ : 0 < ξ) (hζ : 0 < ζ) {u v : ℝ} (huv : u ≠ v)
    (he : L Bool μ ((1, two u v) ::ₘ (1, two u v) ::ₘ 0) =
      L Bool μ ((1, two v u) ::ₘ (1, two u v) ::ₘ 0)) : ξ = ζ := by
  obtain ⟨k, hk, h⟩ := h
  have hP := fun x y : Bool → ℝ => peopled_cons (one_pos : (0 : ℝ) < 1) x
    (peopled_cons (one_pos : (0 : ℝ) < 1) y posNumbers_zero).pos
  have h1 := (h _ (hP _ _)).symm.trans ((congrArg (lowOf ζ) he).trans (h _ (hP _ _)))
  have h2 := mul_left_cancel₀ hk.ne' h1
  simp only [aggLow_two, two_false, two_true] at h2
  have h3 := eq_one_of_mean (div_pos hζ hξ) (lowOf_pos ξ u) (lowOf_pos ξ v)
    (fun e => huv (lowOf_inj hξ.ne' e)) (by rw [h2, add_comm (lowOf ξ v)])
  exact ((div_eq_one_iff_eq hξ.ne').1 h3).symm

/-- the value by lives of two humans, each with one of two lives.

* `L`, `ξ`, `ζ`, `μ`, `k`: the metric, the exponents, the world and the factor (implicit)
* `h`: the formula of `ByLives`
* `x`, `y`: the two lives

The result is the formula for these two lives. -/
theorem byLives_pair {L : LongMetric} {ξ ζ k : ℝ} {μ : Prospect Bool}
    (h : ∀ m : Population (Bool → ℝ), Peopled m → lowOf ξ (L Bool μ m) =
      k * (m.map fun q => q.1 * ((lowOf ζ (q.2 false) + lowOf ζ (q.2 true)) / 2) ^ (ξ / ζ)).sum)
    (x y : Bool → ℝ) : lowOf ξ (L Bool μ ((1, x) ::ₘ (1, y) ::ₘ 0)) =
      k * ((lowOf ζ (x false) / 2 + lowOf ζ (x true) / 2) ^ (ξ / ζ) +
        (lowOf ζ (y false) / 2 + lowOf ζ (y true) / 2) ^ (ξ / ζ)) := by
  rw [h _ (peopled_cons one_pos x (peopled_cons one_pos y posNumbers_zero).pos)]
  simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_zero, Multiset.sum_zero, one_mul,
    add_zero, add_div]

/-- **By lives, for `ζ < ξ`, steady lives are worse than mixed ones**: one human with always the
power `u` and one with always `v` count less than two humans who have each power once.

* `hlt`, `huv`: `ζ < ξ`; `u ≠ v`
* `L`, `ξ`, `ζ`, `μ`: the metric, the exponents and the world (implicit)
* `h`: the metric is by lives there
* `hζ`: `ζ` is positive, `hlt`: and below `ξ`
* `u`, `v`: two powers (implicit), `huv`: they differ

The result is the strict inequality. -/
theorem steady_lt {L : LongMetric} {ξ ζ : ℝ} {μ : Prospect Bool} (h : ByLives L ξ ζ μ)
    (hζ : 0 < ζ) (hlt : ζ < ξ) {u v : ℝ} (huv : u ≠ v) :
    L Bool μ ((1, two u u) ::ₘ (1, two v v) ::ₘ 0) <
      L Bool μ ((1, two u v) ::ₘ (1, two v u) ::ₘ 0) := by
  obtain ⟨k, hk, h⟩ := h
  refine (lowOf_lt_iff (hζ.trans hlt)).1 ?_
  rw [byLives_pair h, byLives_pair h]
  simp only [two_false, two_true]
  rw [add_comm (lowOf ζ v / 2) (lowOf ζ u / 2)]
  exact mul_lt_mul_of_pos_left (mean_lt ((one_lt_div hζ).2 hlt) (half_pos (lowOf_pos ζ u))
    (half_pos (lowOf_pos ζ v)) fun e => huv (lowOf_inj hζ.ne' (by linarith))) hk

/-- **By lives, for `ξ < ζ`, steady lives are better than mixed ones.**

* `hlt`, `huv`: `ξ < ζ`; `u ≠ v`
* `L`, `ξ`, `ζ`, `μ`, `h`: as in `steady_lt`
* `hξ`: `ξ` is positive, `hlt`: and below `ζ`
* `u`, `v`: two powers (implicit), `huv`: they differ

The result is the strict inequality in the other direction. -/
theorem lt_steady {L : LongMetric} {ξ ζ : ℝ} {μ : Prospect Bool} (h : ByLives L ξ ζ μ)
    (hξ : 0 < ξ) (hlt : ξ < ζ) {u v : ℝ} (huv : u ≠ v) :
    L Bool μ ((1, two u v) ::ₘ (1, two v u) ::ₘ 0) <
      L Bool μ ((1, two u u) ::ₘ (1, two v v) ::ₘ 0) := by
  obtain ⟨k, hk, h⟩ := h
  have hζ := hξ.trans hlt
  refine (lowOf_lt_iff hξ).1 ?_
  rw [byLives_pair h, byLives_pair h]
  simp only [two_false, two_true]
  rw [add_comm (lowOf ζ v / 2) (lowOf ζ u / 2)]
  exact mul_lt_mul_of_pos_left (lt_mean (div_pos hξ hζ) ((div_lt_one hζ).2 hlt)
    (half_pos (lowOf_pos ζ u)) (half_pos (lowOf_pos ζ v))
      fun e => huv (lowOf_inj hζ.ne' (by linarith))) hk

/-- **By lives, only for `ξ = ζ` do steady lives count as mixed ones.**

* `huv`: `u ≠ v`
* `L`, `ξ`, `ζ`, `μ`, `h`: as in `steady_lt`
* `hξ`, `hζ`: the exponents are positive
* `u`, `v`: two powers (implicit), `huv`: they differ
* `he`: the two populations have the same value

The result is `ξ = ζ`. -/
theorem eq_of_steady {L : LongMetric} {ξ ζ : ℝ} {μ : Prospect Bool} (h : ByLives L ξ ζ μ)
    (hξ : 0 < ξ) (hζ : 0 < ζ) {u v : ℝ} (huv : u ≠ v)
    (he : L Bool μ ((1, two u u) ::ₘ (1, two v v) ::ₘ 0) =
      L Bool μ ((1, two u v) ::ₘ (1, two v u) ::ₘ 0)) : ξ = ζ := by
  rcases lt_trichotomy ξ ζ with h1 | h1 | h1
  · exact absurd he (lt_steady h hξ h1 huv).ne'
  · exact h1
  · exact absurd he (steady_lt h hζ h1 huv).ne

end Pool

end SafeAgents

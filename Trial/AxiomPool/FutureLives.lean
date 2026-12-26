import Trial.AxiomPool.Agree
import Trial.AxiomPool.FutureRates
import Trial.AxiomPool.OrdersCompared

/-!
# The pool of axioms: equity for the future, for the orders that begin with lives (trial, for
review)

`FutureRates.lean` gives the exact conditions of `AxiomFutureEquity` for the metric of the published
note. Here they are for the two orders that first add up over the time of each life,
`timeHumansChance` and `timeChanceHumans` (`LivesSure`). The present gives up power, every later
time gains, and the present stays the stronger; `D` is the longest present stay.

| Which trades count | the two orders |
|---|---|
| at most the gain is given up | `ξ = η`: exactly if `1/2 ≤ e^(−r D)`; `ξ ≠ η`: exactly if `D = 0` |
| every later time gains `δ ≥ 0` bits or more, `η ≤ ξ` | exactly if `e^(r D) ≤ 2^(η δ)` |
| the same, `ξ ≤ η` | exactly if `1 + (e^(r D) − 1)^(ξ/η) ≤ 2^(ξ δ)` |
| every later time gains anything | fails for `D > 0` (`OneLife.future_only`) |

In `LivesSure.future_gain_iff` both sides of the third condition are multiplied by `e^(−(ξ/η) r D)`.

The reason for the difference: these orders also look at who is weak when. For `η < ξ` it is worse
if the same humans are weak at both times, so a trade that keeps the power of every time can lower
the value; for `ξ < η` it is the other way round.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definition for
review: `mean2`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births

namespace Pool

variable {S : Type} {L : LongMetric}

/-! ### Means of two numbers -/

/-- **The mean of two numbers with the exponent `ρ`.**

* `ρ`: the exponent
* `w`: the weight of the second number; the first has the weight `1 − w`
* `a`, `b`: the two numbers

The result is `((1 − w) a^ρ + w b^ρ)^(1/ρ)`. -/
noncomputable def mean2 (ρ w a b : ℝ) : ℝ := ((1 - w) * a ^ ρ + w * b ^ ρ) ^ (1 / ρ)

variable {ρ w a b : ℝ}

/-- the root of a power. The arguments: the exponent `ρ`, which is not 0, and a number that is not
negative; the result is the number.

* `ρ`: the exponent (implicit)
* `a`: a number (implicit)
* `hρ`, `ha`: `ρ ≠ 0`; `0 ≤ a` -/
theorem root_pow (hρ : ρ ≠ 0) (ha : 0 ≤ a) : (a ^ ρ) ^ (1 / ρ) = a := by
  rw [← Real.rpow_mul ha, mul_one_div_cancel hρ, Real.rpow_one]

/-- each number counts at least with the root of its weight.

* `hρ`, `h0`, `h1`, `ha`: `0 < ρ`; `0 ≤ w`; `w ≤ 1`; `0 ≤ a`
* `hb`: `0 ≤ b`
* `ρ`, `w`, `a`, `b`: as in `mean2` (implicit); `hρ`: the exponent is positive; `h0`, `h1`: `0 ≤ w ≤
  1`; `ha`, `hb`: the numbers are not negative

The result is the pair of the two bounds from below. -/
theorem le_mean2 (hρ : 0 < ρ) (h0 : 0 ≤ w) (h1 : w ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1 - w) ^ (1 / ρ) * a ≤ mean2 ρ w a b ∧ w ^ (1 / ρ) * b ≤ mean2 ρ w a b := by
  have h2 : 0 ≤ 1 - w := sub_nonneg.2 h1
  have pa := Real.rpow_nonneg ha ρ
  have pb := Real.rpow_nonneg hb ρ
  have hi : 0 ≤ 1 / ρ := (one_div_pos.2 hρ).le
  constructor
  · calc (1 - w) ^ (1 / ρ) * a = ((1 - w) * a ^ ρ) ^ (1 / ρ) := by
          rw [Real.mul_rpow h2 pa, root_pow hρ.ne' ha]
      _ ≤ _ := Real.rpow_le_rpow (mul_nonneg h2 pa) (le_add_of_nonneg_right (mul_nonneg h0 pb)) hi
  · calc w ^ (1 / ρ) * b = (w * b ^ ρ) ^ (1 / ρ) := by
          rw [Real.mul_rpow h0 pb, root_pow hρ.ne' hb]
      _ ≤ _ := Real.rpow_le_rpow (mul_nonneg h0 pb) (le_add_of_nonneg_left (mul_nonneg h2 pa)) hi

/-- for `ρ ≥ 1` the mean is at most the sum of the numbers with the roots of their weights.

* the arguments are those of `le_mean2`, with `hρ`: the exponent is at least 1

* `ρ`: the exponent (implicit)
* `w`, `a`, `b`: a number (implicit)
* `hρ`, `h0`, `h1`, `ha`: `1 ≤ ρ`; `0 ≤ w`; `w ≤ 1`; `0 ≤ a`
* `hb`: `0 ≤ b`

The result is the bound from above. -/
theorem mean2_le (hρ : 1 ≤ ρ) (h0 : 0 ≤ w) (h1 : w ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    mean2 ρ w a b ≤ (1 - w) ^ (1 / ρ) * a + w ^ (1 / ρ) * b := by
  have h2 : 0 ≤ 1 - w := sub_nonneg.2 h1
  have hρ' : 0 < ρ := one_pos.trans_le hρ
  have pa := Real.rpow_nonneg ha ρ
  have pb := Real.rpow_nonneg hb ρ
  refine (Real.rpow_add_le_add_rpow (mul_nonneg h2 pa) (mul_nonneg h0 pb) (one_div_pos.2 hρ').le
    ((div_le_one hρ').2 hρ)).trans (le_of_eq ?_)
  rw [Real.mul_rpow h2 pa, root_pow hρ'.ne' ha, Real.mul_rpow h0 pb, root_pow hρ'.ne' hb]

/-- for `ρ ≤ 1` the mean is at most the ordinary one.

* the arguments are those of `le_mean2`, with `hρ'`: the exponent is at most 1

* `ρ`: the exponent (implicit)
* `w`, `a`, `b`: a number (implicit)
* `hρ`, `hρ'`, `h0`, `h1`: `0 < ρ`; `ρ ≤ 1`; `0 ≤ w`; `w ≤ 1`
* `ha`, `hb`: `0 ≤ a`; `0 ≤ b`

The result is the bound from above. -/
theorem mean2_le_mean (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (h0 : 0 ≤ w) (h1 : w ≤ 1) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : mean2 ρ w a b ≤ (1 - w) * a + w * b := by
  have h2 : 0 ≤ 1 - w := sub_nonneg.2 h1
  have hm : 0 ≤ (1 - w) * a + w * b := add_nonneg (mul_nonneg h2 ha) (mul_nonneg h0 hb)
  have h := (Real.concaveOn_rpow hρ.le hρ').2 ha hb h2 h0 (sub_add_cancel 1 w)
  simp only [smul_eq_mul] at h
  calc mean2 ρ w a b ≤ (((1 - w) * a + w * b) ^ ρ) ^ (1 / ρ) := Real.rpow_le_rpow
        (add_nonneg (mul_nonneg h2 (Real.rpow_nonneg ha _)) (mul_nonneg h0 (Real.rpow_nonneg hb _)))
        h (one_div_pos.2 hρ).le
    _ = _ := root_pow hρ.ne' hm

/-- the mean differs from the ordinary one: it is less for `ρ < 1` and more for `1 < ρ`.

* `hρ`, `h0`, `h1`, `ha`: `0 < ρ`; `0 < w`; `w < 1`; `0 ≤ a`
* `hb`, `hab`: `0 ≤ b`; `a ≠ b`
* `ρ`, `w`, `a`, `b`: as in `mean2` (implicit); `hρ`: the exponent is positive; `h0`, `h1`: `0 < w <
  1`; `ha`, `hb`: the numbers are not negative; `hab`: they differ

The result is the pair of the two strict inequalities. -/
theorem mean2_ne (hρ : 0 < ρ) (h0 : 0 < w) (h1 : w < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b) :
    (ρ < 1 → mean2 ρ w a b < (1 - w) * a + w * b) ∧
      (1 < ρ → (1 - w) * a + w * b < mean2 ρ w a b) := by
  have h2 : 0 < 1 - w := sub_pos.2 h1
  have hm : 0 ≤ (1 - w) * a + w * b := add_nonneg (mul_nonneg h2.le ha) (mul_nonneg h0.le hb)
  have hi : 0 < 1 / ρ := one_div_pos.2 hρ
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have k := (Real.strictConcaveOn_rpow hρ h).2 ha hb hab h2 h0 (sub_add_cancel 1 w)
    simp only [smul_eq_mul] at k
    calc mean2 ρ w a b < (((1 - w) * a + w * b) ^ ρ) ^ (1 / ρ) := Real.rpow_lt_rpow
          (add_nonneg (mul_nonneg h2.le (Real.rpow_nonneg ha _))
            (mul_nonneg h0.le (Real.rpow_nonneg hb _))) k hi
      _ = _ := root_pow hρ.ne' hm
  · have k := (strictConvexOn_rpow h).2 ha hb hab h2 h0 (sub_add_cancel 1 w)
    simp only [smul_eq_mul] at k
    calc (1 - w) * a + w * b = (((1 - w) * a + w * b) ^ ρ) ^ (1 / ρ) := (root_pow hρ.ne' hm).symm
      _ < _ := Real.rpow_lt_rpow (Real.rpow_nonneg hm _) k hi

/-- the mean of a number with itself. The arguments are those of `mean2`, with `hρ`: the exponent is
not 0, and `ha`: the number is not negative; the result is the number.

* `ρ`: the exponent (implicit)
* `w`, `a`: a number (implicit)
* `hρ`, `ha`: `ρ ≠ 0`; `0 ≤ a` -/
theorem mean2_self (hρ : ρ ≠ 0) (ha : 0 ≤ a) : mean2 ρ w a a = a := by
  rw [mean2, ← add_mul, sub_add_cancel, one_mul, root_pow hρ ha]

/-! ### Two situations, one after the other -/

/-- **A stay and what follows, through the lives.**

* `S`: the situations (implicit)
* `hL`, `hm`, `hd`: `Pool.LivesSure p L`; `Pool.Peopled m`; `0 ≤ d`
* `p`, `L`: the numbers and the metric (implicit), with `hL`: without chance it goes through the
  lives
* `m`: the population (implicit), with `hm`: somebody is there, with positive numbers
* `s`, `u`: the present and the later situation
* `d`: the duration (implicit), with `hd`: not negative

The result: with `A(q, s)` for the powerlessness of the player `q` in `s` for ever, the
powerlessness of `s` for ever is `∑ ω A(q, s)`, and that of `s` for the time `d` and then `u` is `∑
ω` times the mean of `A(q, s)` and `A(q, u)` with the exponent `η/ξ`. -/
theorem LivesSure.two {p : Exps} (hL : LivesSure p L) {m : Population (S → ℝ)} (hm : Peopled m)
    (s u : S) {d : ℝ} (hd : 0 ≤ d) :
    lowOf p.ξ (L S (Meas.pure (.stay s)) m) =
        (m.map fun q => q.1 * lowOf p.ξ (overTime p.η p.r p.κ q.2 (.stay s))).sum ∧
      lowOf p.ξ (L S (Meas.pure (.move d s (.stay u))) m) =
        (m.map fun q => q.1 * mean2 (p.η / p.ξ) (expFactor p.r d)
          (lowOf p.ξ (overTime p.η p.r p.κ q.2 (.stay s)))
          (lowOf p.ξ (overTime p.η p.r p.κ q.2 (.stay u)))).sum := by
  have ok : (Course.move d s (.stay u)).Ok := ⟨hd, trivial⟩
  rw [hL S (.stay s) m trivial hm, hL S _ m ok hm,
    low_humans p.ξ_pos.ne' hm fun x => overTime p.η p.r p.κ x (.stay s),
    low_humans p.ξ_pos.ne' hm fun x => overTime p.η p.r p.κ x (.move d s (.stay u))]
  refine ⟨rfl, congrArg Multiset.sum (Multiset.map_congr rfl fun q _ => congrArg (q.1 * ·) ?_)⟩
  rw [mean2, lowOf_rpow p.ξ_pos.ne', lowOf_rpow p.ξ_pos.ne', one_div_div,
    ← lowOf_rpow p.η_pos.ne' p.ξ, lowOf_overTime p q.2 ok,
    lowOf_overTime p q.2 (c := .stay s) trivial, lowOf_overTime p q.2 (c := .stay u) trivial]
  refine congrArg (· ^ (p.ξ / p.η)) ?_
  simp only [Course.total]
  ring

/-- **Two humans with any powerlessness in four situations.**

* `hL`, `hf`, `hg`: `Pool.LivesSure p L`; `∀ (s : Pool.Spot), 0 < f s`; `∀ (s : Pool.Spot), 0 < g s`
* `p`, `L`: the numbers and the metric (implicit), with `hL`: without chance it goes through the
  lives
* `f`, `g`: the powerlessness of the one and of the other human in each situation, with `hf`, `hg`:
  positive

The result is a population that has it. -/
theorem LivesSure.exists_two {p : Exps} (hL : LivesSure p L) (f g : Spot → ℝ) (hf : ∀ s, 0 < f s)
    (hg : ∀ s, 0 < g s) : ∃ m : Population (Spot → ℝ), Peopled m ∧
      (∀ s, lowOf p.ξ (L Spot (Meas.pure (.stay s)) m) = f s + g s) ∧
      ∀ (s u : Spot) (d : ℝ), 0 ≤ d → lowOf p.ξ (L Spot (Meas.pure (.move d s (.stay u))) m) =
        mean2 (p.η / p.ξ) (expFactor p.r d) (f s) (f u) +
          mean2 (p.η / p.ξ) (expFactor p.r d) (g s) (g u) := by
  -- the life with the given powerlessness
  have life : ∀ h : Spot → ℝ, (∀ s, 0 < h s) → ∀ s, lowOf p.ξ (overTime p.η p.r p.κ
      (fun s => levelL p.η (h s ^ (p.η / p.ξ) / p.κ)) (.stay s)) = h s := fun h hh s => by
    have h1 : 0 < h s ^ (p.η / p.ξ) := Real.rpow_pos_of_pos (hh s) _
    rw [← lowOf_rpow p.η_pos.ne' p.ξ, lowOf_overTime p _ (c := .stay s) trivial, Course.total,
      lowOf_levelL p.η_pos.ne' (div_pos h1 p.κ_pos), mul_div_cancel₀ _ p.κ_pos.ne',
      ← Real.rpow_mul (hh s).le, div_mul_div_cancel₀ p.ξ_pos.ne', div_self p.η_pos.ne',
      Real.rpow_one]
  have hm := pair_peopled (one_pos (α := ℝ)) one_pos
    (fun s => levelL p.η (f s ^ (p.η / p.ξ) / p.κ)) fun s => levelL p.η (g s ^ (p.η / p.ξ) / p.κ)
  refine ⟨_, hm, fun s => ?_, fun s u d hd => ?_⟩
  · rw [(hL.two hm s s le_rfl).1]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, life f hf, life g hg, one_mul]
  · rw [(hL.two hm s u hd).2]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, life f hf, life g hg, one_mul]

/-! ### The exact conditions -/

/-- the root of the weight and the exponents over the humans and over time. The arguments: the
numbers `p`, the weight `w` and the gain `δ`, with `hw`: the weight is positive; the result says
that the root of the weight times `2^(ξ δ)` is the root of `w 2^(η δ)`.

* `p`: the exponents
* `w`: a number (implicit)
* `δ`: a number
* `hw`: `0 < w` -/
theorem root_gain (p : Exps) {w : ℝ} (hw : 0 < w) (δ : ℝ) :
    w ^ (1 / (p.η / p.ξ)) * (2 : ℝ) ^ (p.ξ * δ) = (w * 2 ^ (p.η * δ)) ^ (1 / (p.η / p.ξ)) := by
  rw [Real.mul_rpow hw.le (Real.rpow_nonneg zero_le_two _), ← Real.rpow_mul zero_le_two,
    show p.η * δ * (1 / (p.η / p.ξ)) = p.ξ * δ by have := p.η_pos.ne'; field_simp]

/-- **Bounds for a stay and what follows, by the powers of the two situations.**

* `S`: the situations (implicit)
* `hL`, `hm`, `hd`: `Pool.LivesSure p L`; `Pool.Peopled m`; `0 ≤ d`
* `p`, `L`: the numbers and the metric (implicit), with `hL`: without chance it goes through the
  lives
* `m`: the population (implicit), with `hm`: somebody is there, with positive numbers
* `s`, `u`: the present and the later situation
* `d`: the duration (implicit), with `hd`: not negative

The result: with the powerlessness `A` of a situation for ever and the weight `w` of the later time,
that of the course is at least the root of `w` times `A(u)`; it is at most `(1 − w) A(s) + w A(u)`
for `η ≤ ξ`, and at most the same sum with the roots of the weights for `ξ ≤ η`. -/
theorem LivesSure.bounds {p : Exps} (hL : LivesSure p L) {m : Population (S → ℝ)} (hm : Peopled m)
    (s u : S) {d : ℝ} (hd : 0 ≤ d) :
    expFactor p.r d ^ (1 / (p.η / p.ξ)) * lowOf p.ξ (L S (Meas.pure (.stay u)) m) ≤
        lowOf p.ξ (L S (Meas.pure (.move d s (.stay u))) m) ∧
      (p.η ≤ p.ξ → lowOf p.ξ (L S (Meas.pure (.move d s (.stay u))) m) ≤
        (1 - expFactor p.r d) * lowOf p.ξ (L S (Meas.pure (.stay s)) m) +
          expFactor p.r d * lowOf p.ξ (L S (Meas.pure (.stay u)) m)) ∧
      (p.ξ ≤ p.η → lowOf p.ξ (L S (Meas.pure (.move d s (.stay u))) m) ≤
        (1 - expFactor p.r d) ^ (1 / (p.η / p.ξ)) * lowOf p.ξ (L S (Meas.pure (.stay s)) m) +
          expFactor p.r d ^ (1 / (p.η / p.ξ)) * lowOf p.ξ (L S (Meas.pure (.stay u)) m)) := by
  have w0 : 0 ≤ expFactor p.r d := (Real.exp_pos _).le
  have w1 := expFactor_le_one p.r_pos.le hd
  have hρ : 0 < p.η / p.ξ := div_pos p.η_pos p.ξ_pos
  have h := hL.two hm s u hd
  have k := (hL.two hm u u hd).1
  rw [h.1, h.2, k]
  -- sums of bounds
  have up : ∀ (c c' : ℝ) (F G H : ℝ × (S → ℝ) → ℝ), (∀ q ∈ m, F q ≤ c * G q + c' * H q) →
      (m.map fun q => q.1 * F q).sum ≤ c * (m.map fun q => q.1 * G q).sum +
        c' * (m.map fun q => q.1 * H q).sum := fun c c' F G H hF => by
    rw [← Multiset.sum_map_mul_left, ← Multiset.sum_map_mul_left, ← Multiset.sum_map_add]
    refine Multiset.sum_map_le_sum_map _ _ fun q hq => ?_
    have := mul_le_mul_of_nonneg_left (hF q hq) (hm.pos q hq).le
    linarith
  have a0 : ∀ (q : ℝ × (S → ℝ)) (z : S), 0 ≤ lowOf p.ξ (overTime p.η p.r p.κ q.2 (.stay z)) :=
    fun q z => (lowOf_pos _ _).le
  refine ⟨?_, fun hx => up _ _ _ _ _ fun q _ =>
    mean2_le_mean hρ ((div_le_one p.ξ_pos).2 hx) w0 w1 (a0 q s) (a0 q u), fun hx =>
      up _ _ _ _ _ fun q _ => mean2_le ((one_le_div p.ξ_pos).2 hx) w0 w1 (a0 q s) (a0 q u)⟩
  rw [← Multiset.sum_map_mul_left]
  refine Multiset.sum_map_le_sum_map _ _ fun q hq => ?_
  have := mul_le_mul_of_nonneg_left (le_mean2 hρ w0 w1 (a0 q s) (a0 q u)).2 (hm.pos q hq).le
  linarith

/-- **What the axiom needs, if every later time gains `δ` bits or more.**

* `hL`, `h`, `hx`, `hy`: `Pool.LivesSure p L`; `Pool.AxiomFutureEquity D (fun x g ↦ δ ≤ g) L`; `0 ≤
  x`; `0 ≤ y`
* `p`, `L`: the numbers and the metric (implicit), with `hL`: without chance it goes through the
  lives
* `D`, `hD`: the longest present stay (implicit), not negative
* `δ`, `hδ`: the gain (implicit), not negative; `h`: the axiom
* `x`, `y`: two numbers that are not negative: after the trade the one human has the powerlessness
  `x` now and `y` later, the other `y` now and `x` later

The result: the means of `x`, `y` and of `y`, `x` add up to at most `2^(ξ δ)` times the root of the
weight of the later time times `x + y`. -/
theorem LivesSure.future_needs {p : Exps} (hL : LivesSure p L) {D : ℝ} (hD : 0 ≤ D) {δ : ℝ}
    (hδ : 0 ≤ δ) (h : AxiomFutureEquity D (fun _ g => δ ≤ g) L) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) :
    mean2 (p.η / p.ξ) (expFactor p.r D) x y + mean2 (p.η / p.ξ) (expFactor p.r D) y x ≤
      expFactor p.r D ^ (1 / (p.η / p.ξ)) * ((2 : ℝ) ^ (p.ξ * δ) * (x + y)) := by
  have hξ := p.ξ_pos
  have hρ : 0 < p.η / p.ξ := div_pos p.η_pos hξ
  have w0 : 0 < expFactor p.r D := Real.exp_pos _
  have eT : lowOf p.ξ (-δ) = (2 : ℝ) ^ (p.ξ * δ) := by rw [lowOf]; congr 1; ring
  have T1 : 1 ≤ (2 : ℝ) ^ (p.ξ * δ) := Real.one_le_rpow one_le_two (mul_nonneg hξ.le hδ)
  obtain ⟨T, hT⟩ : ∃ T, T = (2 : ℝ) ^ (p.ξ * δ) := ⟨_, rfl⟩
  rw [← hT] at eT T1 ⊢
  have T0 : 0 < T := one_pos.trans_le T1
  -- the inequality for positive numbers, with all of them a little greater
  have key : ∀ ε : ℝ, 0 < ε → mean2 (p.η / p.ξ) (expFactor p.r D) (x + ε) (y + ε) +
      mean2 (p.η / p.ξ) (expFactor p.r D) (y + ε) (x + ε) ≤
        mean2 (p.η / p.ξ) (expFactor p.r D) ε (T * (x + y + 2 * ε) / 2) +
          mean2 (p.η / p.ξ) (expFactor p.r D) ε (T * (x + y + 2 * ε) / 2) := fun ε hε => by
    have hxe : 0 < x + ε := by linarith
    have hye : 0 < y + ε := by linarith
    have hs : 0 < T * (x + y + 2 * ε) / 2 := by
      have : 0 < x + y + 2 * ε := by linarith
      positivity
    obtain ⟨m, hm, h1, h2⟩ := hL.exists_two (fun s => match s with
        | .start => ε
        | .mid => x + ε
        | .fin true => T * (x + y + 2 * ε) / 2
        | .fin false => y + ε) (fun s => match s with
        | .start => ε
        | .mid => y + ε
        | .fin true => T * (x + y + 2 * ε) / 2
        | .fin false => x + ε)
      (fun s => match s with
        | .start => hε
        | .mid => hxe
        | .fin true => hs
        | .fin false => hye) (fun s => match s with
        | .start => hε
        | .mid => hye
        | .fin true => hs
        | .fin false => hxe)
    have a1 := h1 .mid
    have a2 := h1 (.fin true)
    have a3 := h1 (.fin false)
    beta_reduce at a1 a2 a3
    have g : L Spot (Meas.pure (.stay (.fin true))) m ≤
        L Spot (Meas.pure (.stay (.fin false))) m + -δ := by
      rw [← low_le_iff hξ, lowOf_add, eT, a2, a3]
      linarith
    have k := h Spot m D .start .mid (.fin true) (.fin false) hm hD le_rfl (by linarith)
      (by rw [← low_le_iff hξ, a1, a3]; linarith) (by beta_reduce; linarith)
    rw [← low_le_iff hξ, h2 _ _ D hD, h2 _ _ D hD] at k
    exact k
  -- and the limit
  have cont : ∀ f g : ℝ → ℝ, Continuous f → Continuous g →
      Continuous fun ε => mean2 (p.η / p.ξ) (expFactor p.r D) (f ε) (g ε) := fun f g hf hg => by
    unfold mean2
    exact ((continuous_const.mul (hf.rpow_const fun _ => .inr hρ.le)).add (continuous_const.mul
      (hg.rpow_const fun _ => .inr hρ.le))).rpow_const fun _ => .inr (one_div_pos.2 hρ).le
  have cx : Continuous fun ε : ℝ => x + ε := by fun_prop
  have cy : Continuous fun ε : ℝ => y + ε := by fun_prop
  have cT : Continuous fun ε : ℝ => T * (x + y + 2 * ε) / 2 := by fun_prop
  have lim := le_of_tendsto_of_tendsto
    ((((cont _ _ cx cy).add (cont _ _ cy cx)).tendsto 0).mono_left nhdsWithin_le_nhds)
    ((((cont _ _ continuous_id cT).add (cont _ _ continuous_id cT)).tendsto 0).mono_left
      nhdsWithin_le_nhds) (Filter.eventually_of_mem (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))
        fun ε hε => key ε hε)
  have e0 : ∀ b : ℝ, 0 ≤ b → mean2 (p.η / p.ξ) (expFactor p.r D) 0 b =
      expFactor p.r D ^ (1 / (p.η / p.ξ)) * b := fun b hb => by
    rw [mean2, Real.zero_rpow hρ.ne', mul_zero, zero_add,
      Real.mul_rpow w0.le (Real.rpow_nonneg hb _), root_pow hρ.ne' hb]
  simp only [Pi.add_apply, add_zero, id_eq, mul_zero] at lim
  rw [e0 (T * (x + y) / 2) (by positivity)] at lim
  linarith

/-- **Every later time gains `δ` bits or more, for the orders that begin with lives.**

* `hL`: `Pool.LivesSure p L`
* `p`, `L`: the numbers and the metric (implicit), with `hL`: without chance it goes through the
  lives
* `D`, `hD`: the longest present stay (implicit), not negative
* `δ`, `hδ`: the gain (implicit), not negative

The result: for `η ≤ ξ` the axiom holds exactly if `1 ≤ e^(−r D) 2^(η δ)`, as for the metric of the
published note; for `ξ ≤ η` exactly if the roots of the two weights, with the exponent `ξ/η`, add up
to at most `2^(ξ δ)` times the root of the weight of the later time. -/
theorem LivesSure.future_gain_iff {p : Exps} (hL : LivesSure p L) {D : ℝ} (hD : 0 ≤ D) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    (p.η ≤ p.ξ → (AxiomFutureEquity D (fun _ g => δ ≤ g) L ↔
      1 ≤ expFactor p.r D * (2 : ℝ) ^ (p.η * δ))) ∧
    (p.ξ ≤ p.η → (AxiomFutureEquity D (fun _ g => δ ≤ g) L ↔
      (1 - expFactor p.r D) ^ (p.ξ / p.η) + expFactor p.r D ^ (p.ξ / p.η) ≤
        expFactor p.r D ^ (p.ξ / p.η) * (2 : ℝ) ^ (p.ξ * δ))) := by
  have hξ := p.ξ_pos
  have hη := p.η_pos
  have hρ : 0 < p.η / p.ξ := div_pos hη hξ
  have hi : 0 < 1 / (p.η / p.ξ) := one_div_pos.2 hρ
  have hk : p.ξ / p.η = 1 / (p.η / p.ξ) := (one_div_div _ _).symm
  have w0 : 0 < expFactor p.r D := Real.exp_pos _
  have w1 := expFactor_le_one p.r_pos.le hD
  have T1 : 1 ≤ (2 : ℝ) ^ (p.ξ * δ) := Real.one_le_rpow one_le_two (mul_nonneg hξ.le hδ)
  have eT : lowOf p.ξ (-δ) = (2 : ℝ) ^ (p.ξ * δ) := by rw [lowOf]; congr 1; ring
  have mono : ∀ d, d ≤ D → expFactor p.r D ≤ expFactor p.r d := fun d h =>
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h p.r_pos.le))
  -- if a bound by the later powerlessness is small enough, the axiom holds
  have enough : (∀ d, 0 ≤ d → d ≤ D → ∀ a b, 0 ≤ a → a ≤ b → ∃ c, (p.η ≤ p.ξ ∧
      c = (1 - expFactor p.r d) * a + expFactor p.r d * b ∨ p.ξ ≤ p.η ∧ c = (1 - expFactor p.r d) ^
        (1 / (p.η / p.ξ)) * a + expFactor p.r d ^ (1 / (p.η / p.ξ)) * b) ∧
      c ≤ expFactor p.r d ^ (1 / (p.η / p.ξ)) * (b * (2 : ℝ) ^ (p.ξ * δ))) →
      AxiomFutureEquity D (fun _ g => δ ≤ g) L := fun H S m d s s' u u' hm h0 hd _ h2 h3 => by
    beta_reduce at h3
    rw [← low_le_iff hξ]
    obtain ⟨c, hc, hc'⟩ := H d h0 hd _ _ (lowOf_pos p.ξ (L S (Meas.pure (.stay s')) m)).le
      ((low_le_iff hξ).2 h2)
    have k := (low_le_iff hξ (x := L S (Meas.pure (.stay u)) m)
      (y := L S (Meas.pure (.stay u')) m + -δ)).2 (by linarith)
    rw [lowOf_add, eT] at k
    have B' := hL.bounds hm s' u' h0
    have B := (hL.bounds hm s u h0).1
    have hw : 0 ≤ expFactor p.r d ^ (1 / (p.η / p.ξ)) := Real.rpow_nonneg (Real.exp_pos _).le _
    refine le_trans ?_ (hc'.trans ((mul_le_mul_of_nonneg_left k hw).trans B))
    rcases hc with ⟨hx, e⟩ | ⟨hx, e⟩
    · rw [e]; exact B'.2.1 hx
    · rw [e]; exact B'.2.2 hx
  refine ⟨fun hx => ⟨fun h => ?_, fun h => enough fun d h0 hd a b ha hab =>
    ⟨_, .inl ⟨hx, rfl⟩, ?_⟩⟩, fun hx => ⟨fun h => ?_, fun h => enough fun d h0 hd a b ha hab =>
      ⟨_, .inr ⟨hx, rfl⟩, ?_⟩⟩⟩
  · have k := hL.future_needs hD hδ h zero_le_one zero_le_one
    rw [mean2_self hρ.ne' zero_le_one, ← mul_assoc, root_gain p w0] at k
    by_contra hw
    have := Real.rpow_lt_one (mul_pos w0 (Real.rpow_pos_of_pos two_pos _)).le (not_le.1 hw) hi
    linarith
  · have v0 : 0 < expFactor p.r d := Real.exp_pos _
    have v1 := expFactor_le_one p.r_pos.le h0
    have k : 1 ≤ expFactor p.r d ^ (1 / (p.η / p.ξ)) * (2 : ℝ) ^ (p.ξ * δ) := by
      rw [root_gain p v0]
      exact Real.one_le_rpow (h.trans (mul_le_mul_of_nonneg_right (mono d hd)
        (Real.rpow_nonneg zero_le_two _))) hi.le
    nlinarith [mul_nonneg (sub_nonneg.2 v1) (sub_nonneg.2 hab),
      mul_nonneg (sub_nonneg.2 k) (ha.trans hab)]
  · have k := hL.future_needs hD hδ h zero_le_one le_rfl
    rw [hk]
    have e1 : mean2 (p.η / p.ξ) (expFactor p.r D) 1 0
        = (1 - expFactor p.r D) ^ (1 / (p.η / p.ξ)) := by
      rw [mean2, Real.one_rpow, Real.zero_rpow hρ.ne', mul_one, mul_zero, add_zero]
    have e2 : mean2 (p.η / p.ξ) (expFactor p.r D) 0 1 = expFactor p.r D ^ (1 / (p.η / p.ξ)) := by
      rw [mean2, Real.one_rpow, Real.zero_rpow hρ.ne', mul_one, mul_zero, zero_add]
    rwa [e1, e2, add_zero, mul_one] at k
  · rw [hk] at h
    have v0 : 0 < expFactor p.r d := Real.exp_pos _
    have v1 := expFactor_le_one p.r_pos.le h0
    have hv := mono d hd
    have k1 := Real.rpow_le_rpow (sub_nonneg.2 v1) (sub_le_sub_left hv 1) hi.le
    have k2 := Real.rpow_le_rpow w0.le hv hi.le
    have k3 := mul_le_mul_of_nonneg_right k2 (sub_nonneg.2 T1)
    have k4 : (1 - expFactor p.r d) ^ (1 / (p.η / p.ξ)) + expFactor p.r d ^ (1 / (p.η / p.ξ)) ≤
        expFactor p.r d ^ (1 / (p.η / p.ξ)) * (2 : ℝ) ^ (p.ξ * δ) := by linarith
    have k5 := mul_le_mul_of_nonneg_left hab (Real.rpow_nonneg (sub_nonneg.2 v1)
      (1 / (p.η / p.ξ)))
    have k6 := mul_le_mul_of_nonneg_right k4 (ha.trans hab)
    linarith

/-- **At most the gain is given up: with other exponents over the humans than over time the axiom
holds only for a present stay of no length.**

* `hL`: `Pool.LivesSure p L`
* `p`, `L`: the numbers and the metric (implicit), with `hL`: without chance it goes through the
  lives
* `hne`: the exponents over the humans and over time differ
* `D`, `hD`: the longest present stay (implicit), not negative

The result: the axiom holds exactly if `D = 0`. -/
theorem LivesSure.future_fair_iff {p : Exps} (hL : LivesSure p L) (hne : p.ξ ≠ p.η) {D : ℝ}
    (hD : 0 ≤ D) : AxiomFutureEquity D (· ≤ ·) L ↔ D = 0 := by
  have hξ := p.ξ_pos
  have hρ : 0 < p.η / p.ξ := div_pos p.η_pos hξ
  constructor
  · intro h
    by_contra h0
    have hD' : 0 < D := lt_of_le_of_ne hD (Ne.symm h0)
    have w0 : 0 < expFactor p.r D := Real.exp_pos _
    have w1 : expFactor p.r D < 1 := by
      rw [expFactor, ← Real.exp_zero]
      exact Real.exp_lt_exp.2 (by have := mul_pos p.r_pos hD'; linarith)
    have n1 := mean2_ne hρ w0 w1 (zero_le_one (α := ℝ)) (by norm_num : (0 : ℝ) ≤ 3) (by norm_num)
    have n2 := mean2_ne hρ w0 w1 (by norm_num : (0 : ℝ) ≤ 3) (zero_le_one (α := ℝ)) (by norm_num)
    have e2 := mean2_self (w := expFactor p.r D) hρ.ne' (zero_le_two (α := ℝ))
    -- one human is weak now and one later, or both are equally weak at all times
    have go : ∀ f g : Spot → ℝ, (∀ s, 0 < f s) → (∀ s, 0 < g s) → (∀ s, f s + g s = 4) →
        mean2 (p.η / p.ξ) (expFactor p.r D) (f .mid) (f (.fin false)) +
          mean2 (p.η / p.ξ) (expFactor p.r D) (g .mid) (g (.fin false)) ≤
        mean2 (p.η / p.ξ) (expFactor p.r D) (f .start) (f (.fin true)) +
          mean2 (p.η / p.ξ) (expFactor p.r D) (g .start) (g (.fin true)) := fun f g hf hg hs => by
      obtain ⟨m, hm, h1, h2⟩ := hL.exists_two f g hf hg
      have same : ∀ s u, L Spot (Meas.pure (.stay s)) m ≤ L Spot (Meas.pure (.stay u)) m :=
        fun s u => by rw [← low_le_iff hξ, h1, h1, hs, hs]
      have k := h Spot m D .start .mid (.fin true) (.fin false) hm hD le_rfl (same _ _) (same _ _)
        (by linarith [same .start .mid, same (.fin true) (.fin false)])
      rwa [← low_le_iff hξ, h2 _ _ D hD, h2 _ _ D hD] at k
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hρ1 : 1 < p.η / p.ξ := (one_lt_div hξ).2 hlt
      have k := go (fun s => match s with
          | .mid => 1
          | .fin false => 3
          | _ => 2) (fun s => match s with
          | .mid => 3
          | .fin false => 1
          | _ => 2) (by rintro (_ | _ | _ | _) <;> norm_num)
        (by rintro (_ | _ | _ | _) <;> norm_num) (by rintro (_ | _ | _ | _) <;> norm_num)
      beta_reduce at k
      rw [e2] at k
      linarith [n1.2 hρ1, n2.2 hρ1]
    · have hρ1 : p.η / p.ξ < 1 := (div_lt_one hξ).2 hgt
      have k := go (fun s => match s with
          | .start => 1
          | .fin true => 3
          | _ => 2) (fun s => match s with
          | .start => 3
          | .fin true => 1
          | _ => 2) (by rintro (_ | _ | _ | _) <;> norm_num)
        (by rintro (_ | _ | _ | _) <;> norm_num) (by rintro (_ | _ | _ | _) <;> norm_num)
      beta_reduce at k
      rw [e2] at k
      linarith [n1.1 hρ1, n2.1 hρ1]
  · rintro rfl S m d s s' u u' hm h0 hd h1 _ _
    obtain rfl : d = 0 := le_antisymm hd h0
    have e : ∀ v z : S, lowOf p.ξ (L S (Meas.pure (.move 0 v (.stay z))) m) =
        lowOf p.ξ (L S (Meas.pure (.stay z)) m) := fun v z => by
      rw [(hL.two hm v z le_rfl).2, (hL.two hm z z le_rfl).1]
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun q _ => congrArg (q.1 * ·) ?_)
      rw [mean2, show expFactor p.r 0 = 1 by rw [expFactor, mul_zero, neg_zero, Real.exp_zero],
        sub_self, zero_mul, zero_add, one_mul, root_pow hρ.ne' (lowOf_pos _ _).le]
    rw [← low_le_iff hξ, e, e, low_le_iff hξ]
    exact h1

/-- **With the same exponent over the humans and over time** the orders that begin with lives meet
the axiom under the same conditions as `humansTimeChance`.

* `hL`: `Pool.LivesSure p L`
* `p`, `L`: the numbers and the metric (implicit), with `hL`: without chance it goes through the
  lives
* `h`: the two exponents agree
* `D`, `fair`: the longest present stay, and which trades count

The result is an equivalence; the conditions are in `htc_future_iff`. -/
theorem LivesSure.future_same {p : Exps} (hL : LivesSure p L) (h : p.ξ = p.η) (D : ℝ)
    (fair : ℝ → ℝ → Prop) :
    AxiomFutureEquity D fair L ↔ AxiomFutureEquity D fair (humansTimeChance p) := by
  have e : ∀ {S : Type} (c : Course S) {m : Population (S → ℝ)}, c.Ok → Peopled m →
      L S (Meas.pure c) m = humansTimeChance p S (Meas.pure c) m := fun c m hc hm =>
    (hL _ c m hc hm).trans (htc_livesSure h _ c m hc hm).symm
  have stay : ∀ {S : Type} (s : S), (Course.stay s).Ok := fun _ => trivial
  refine forall_congr' fun S => forall_congr' fun m => forall_congr' fun d => forall_congr' fun s =>
    forall_congr' fun s' => forall_congr' fun u => forall_congr' fun u' => forall_congr' fun hm =>
      forall_congr' fun h0 => forall_congr' fun _ => ?_
  rw [e _ (stay s) hm, e _ (stay s') hm, e _ (stay u) hm, e _ (stay u') hm,
    e (.move d s (.stay u)) ⟨h0, trivial⟩ hm, e (.move d s' (.stay u')) ⟨h0, trivial⟩ hm]

end Pool

end SafeAgents

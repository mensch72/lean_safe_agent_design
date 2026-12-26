import Trial.AxiomPool.Orders

/-!
# Trial: Tools on the three orders: one human alone, and more power in one situation

Tools for the axioms of this folder that concern several humans.

* `alone L μ x`: the long-term power that a metric `L` gives to one human with the life `x`, alone
  in the world. Axioms that speak of "a human's own long-term power" are read with it, so that every
  metric is held to its own summary of a life. For the three orders it is `ownPower`.
* `Prospect.Meets μ s`: with positive chance some time is spent in the situation `s`. Axioms that
  say "raises" for a change in one situation need this.
* `htc_le`, `htc_lt`, `htc_congr`: **first over the humans** the metric reads only the powerlessness
  `∑ ω 2^(−ξ x(s))` of each situation `s`; if it falls in some situation that is met, and rises
  nowhere, the metric rises.

When the orders agree with each other is in `Agree.lean`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `alone`, `Course.Spends`, `Prospect.Meets`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births

namespace Pool

variable {S : Type}

/-! ### One human alone, and small facts on populations -/

/-- **A human's own long-term power, as the metric `L` itself sees it**: the value of the world with
this one human.

* `S`: the situations (implicit)
* `L`: the metric
* `μ`: the prospect
* `x`: the life

The result is a power in bits. For the three orders it is `ownPower` (`single_htc`, `single_tch`,
`single_thc`). -/
noncomputable def alone (L : LongMetric) (μ : Prospect S) (x : S → ℝ) : ℝ := L S μ {(1, x)}

/-- in the empty population all numbers of humans are positive.

* `X`: what a human can have (implicit)

The result is `PosNumbers 0`. -/
theorem posNumbers_zero {X : Type} : PosNumbers (0 : Population X) :=
  fun q hq => absurd hq (Multiset.notMem_zero q)

/-- a population with a further player has somebody in it.

* `hω`, `hm`: `0 < ω`; `Lives.PosNumbers m`
* `X`: what a human can have (implicit)
* `ω`: the number of humans of the player (implicit), `hω`: positive
* `x`: what these humans have
* `m`: the others (implicit), `hm`: positive numbers; there may be none

The result is `Peopled`. -/
theorem peopled_cons {X : Type} {ω : ℝ} (hω : 0 < ω) (x : X) {m : Population X}
    (hm : PosNumbers m) : Peopled ((ω, x) ::ₘ m) :=
  ⟨Multiset.cons_ne_zero, posNumbers_cons.2 ⟨hω, hm⟩⟩

/-- two populations together have somebody in them if the first has.

* `X`: what a human can have (implicit)
* `m`, `m'`: the populations (implicit)
* `h`, `h'`: the first has somebody in it, the second has positive numbers

The result is `Peopled`. -/
theorem Peopled.add {X : Type} {m m' : Population X} (h : Peopled m) (h' : PosNumbers m') :
    Peopled (m + m') :=
  ⟨fun e => h.ne (Multiset.le_zero.1 (e ▸ Multiset.le_add_right m m')),
    fun q hq => (Multiset.mem_add.1 hq).elim (h.pos q) (h' q)⟩

/-- the powers in one situation form a population with somebody in it.

* `S`: the situations (implicit)
* `hm`: `Pool.Peopled m`
* `m`: the lives (implicit), `hm`: somebody is there, with positive numbers
* `s`: the situation

The result is `Peopled (profile m s)`. -/
theorem Peopled.at {m : Population (S → ℝ)} (hm : Peopled m) (s : S) : Peopled (profile m s) :=
  hm.map fun x : S → ℝ => x s

/-- the powerlessness of two populations together.

* `ξ`: the exponent
* `m`, `m'`: the populations

The result: it is the sum. -/
theorem aggLow_add (ξ : ℝ) (m m' : Population ℝ) :
    aggLow ξ (m + m') = aggLow ξ m + aggLow ξ m' := by
  rw [aggLow, Multiset.map_add, Multiset.sum_add]
  rfl

/-- the powerlessness in one situation, with two players written out.

* `S`: the situations (implicit)
* `ξ`: the exponent
* `a`, `b`: the numbers of humans of the two players
* `x`, `y`: their lives
* `m`: the others
* `s`: the situation

The result is the sum of the three parts. -/
theorem aggLow_pair (ξ a b : ℝ) (x y : S → ℝ) (m : Population (S → ℝ)) (s : S) :
    aggLow ξ (profile ((a, x) ::ₘ (b, y) ::ₘ m) s) =
      a * lowOf ξ (x s) + (b * lowOf ξ (y s) + aggLow ξ (profile m s)) := by
  rw [profile, Multiset.map_cons, Multiset.map_cons, aggLow_cons, aggLow_cons]
  rfl

/-! ### Worlds without chance -/

/-- a course for sure is a prospect.

* `S`: the situations (implicit)
* `hc`: `c.Ok`
* `c`: the course (implicit), `hc`: no time is negative

The result is `Prospect.Ok`. -/
theorem pure_ok {c : Course S} (hc : c.Ok) : Prospect.Ok (Meas.pure c) :=
  ⟨Meas.isProb_pure (K := ℝ) _, fun c' hc' => by rw [eq_of_mem_support_pure hc']; exact hc⟩

/-- without chance the step over chance changes nothing.

* `hθ`: `θ ≠ 0`
* `Ω`: the outcomes (implicit)
* `θ`: the exponent (implicit), `hθ`: not 0
* `c`, `y`: the outcome and the powers

The result is `y c`. -/
theorem overChance_pure {Ω : Type} {θ : ℝ} (hθ : θ ≠ 0) (c : Ω) (y : Ω → ℝ) :
    overChance θ (Meas.pure c) y = y c := by rw [overChance, Meas.expect_pure, levelL_lowOf hθ]

/-- **The course spends time in the situation `s`.**

* `S`: the situations (implicit)
* `s`: the situation
* the last argument: the course

The result is a proposition. -/
def Course.Spends (s : S) : Course S → Prop
  | .stay u => u = s
  | .move d u c => (u = s ∧ 0 < d) ∨ c.Spends s

/-- **With positive chance some time is spent in the situation `s`.**

* `S`: the situations (implicit)
* `μ`: the prospect
* `s`: the situation

The result is a proposition. -/
def Prospect.Meets (μ : Prospect S) (s : S) : Prop := ∃ c ∈ μ.support, c.Spends s

/-- without chance, the situations that are met are those in which the course spends time.

* `S`: the situations (implicit)
* `hs`: `Pool.Course.Spends s c`
* `c`: the course (implicit)
* `s`: the situation (implicit), `hs`: time is spent there

The result is `Prospect.Meets`. -/
theorem meets_pure {c : Course S} {s : S} (hs : c.Spends s) : Prospect.Meets (Meas.pure c) s :=
  ⟨c, Finsupp.mem_support_iff.2 (by simp [Meas.pure]), hs⟩

/-- every course spends time somewhere: in its last situation.

* `S`: the situations (implicit)
* `c`: the course

The result is the existence. -/
theorem exists_spends (c : Course S) : ∃ s, c.Spends s := by
  induction c with
  | stay s => exact ⟨s, rfl⟩
  | move d u c ih => exact ih.imp fun _ h => Or.inr h

/-! ### The steps rise with the powers -/

/-- for a positive exponent, more power is less powerlessness.

* `hζ`: `0 < ζ`
* `ζ`: the exponent (implicit), `hζ`: positive
* `x`, `y`: two powers (implicit)

The result is the equivalence. -/
theorem lowOf_le {ζ : ℝ} (hζ : 0 < ζ) {x y : ℝ} : lowOf ζ y ≤ lowOf ζ x ↔ x ≤ y :=
  le_iff_le_iff_lt_iff_lt.2 (lowOf_lt_iff hζ)

/-- for a positive exponent, more powerlessness is strictly less power.

* `hζ`, `hx`, `hy`: `0 < ζ`; `0 < x`; `0 < y`
* `ζ`: the exponent (implicit), `hζ`: positive
* `x`, `y`: two numbers (implicit), `hx`, `hy`: positive

The result is the equivalence. -/
theorem levelL_lt_iff {ζ : ℝ} (hζ : 0 < ζ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    levelL ζ x < levelL ζ y ↔ y < x := lt_iff_lt_of_le_iff_le (levelL_le_iff hζ hy hx)

/-- a total rises strictly with a number that is met.

* `S`: the situations (implicit)
* `hr`, `hκ`, `hc`, `hs`: `0 < r`; `0 < κ`; `c.Ok`; `Pool.Course.Spends s c`
* `r`, `κ`: the rate and the unit (implicit), `hr`, `hκ`: positive
* `y`, `z`: the numbers (implicit)
* `c`: the course (implicit), `hc`: no time is negative
* `h`: `y` is nowhere above `z`
* `s`: a situation (implicit), `hs`: time is spent there
* `h1`: `y` is below `z` there

The result is the strict inequality of the totals. -/
theorem total_lt {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ) {y z : S → ℝ} {c : Course S} (hc : c.Ok)
    (h : ∀ s, y s ≤ z s) {s : S} (hs : c.Spends s) (h1 : y s < z s) :
    c.total r κ y < c.total r κ z := by
  induction c with
  | stay u =>
    obtain rfl : u = s := hs
    exact mul_lt_mul_of_pos_left h1 hκ
  | move d u c ih =>
    simp only [Course.total]
    rcases hs with ⟨rfl, hd⟩ | hs
    · have h2 : 0 < κ * (1 - expFactor r d) :=
        mul_pos hκ (sub_pos.2 (Real.exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos hr hd))))
      exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 h2) (mul_le_mul_of_nonneg_left
        (total_mono hr.le hκ.le hc.2 fun s _ => h s) (Real.exp_pos _).le)
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (h u) (mul_nonneg hκ.le
        (sub_nonneg.2 (expFactor_le_one hr.le hc.1)))) (mul_lt_mul_of_pos_left (ih hc.2 hs)
          (Real.exp_pos _))

/-- the step over time rises with the powers.

* `S`: the situations (implicit)
* `hc`: `c.Ok`
* `p`: the numbers
* `x`, `y`: the powers (implicit)
* `c`: the course (implicit), `hc`: no time is negative
* `h`: `x` is nowhere above `y`

The result is the inequality. -/
theorem overTime_le (p : Exps) {x y : S → ℝ} {c : Course S} (hc : c.Ok) (h : ∀ s, x s ≤ y s) :
    overTime p.η p.r p.κ x c ≤ overTime p.η p.r p.κ y c :=
  (levelL_le_iff p.η_pos (time_pos p x hc) (time_pos p y hc)).2
    (total_mono p.r_pos.le p.κ_pos.le hc fun s _ => (lowOf_le p.η_pos).2 (h s))

/-- the step over time rises strictly with a power that is met.

* `S`: the situations (implicit)
* `hs`: `Pool.Course.Spends s c`
* `p`: the numbers
* `x`, `y`, `c`, `hc`, `h`: as in `overTime_le`
* `s`: a situation (implicit), `hs`: time is spent there
* `h1`: `x` is below `y` there

The result is the strict inequality. -/
theorem overTime_lt (p : Exps) {x y : S → ℝ} {c : Course S} (hc : c.Ok) (h : ∀ s, x s ≤ y s)
    {s : S} (hs : c.Spends s) (h1 : x s < y s) :
    overTime p.η p.r p.κ x c < overTime p.η p.r p.κ y c :=
  (levelL_lt_iff p.η_pos (time_pos p x hc) (time_pos p y hc)).2
    (total_lt p.r_pos p.κ_pos hc (fun s => (lowOf_le p.η_pos).2 (h s)) hs
      ((lowOf_lt_iff p.η_pos).2 h1))

/-- the step over chance rises with the powers.

* `hθ`, `hμ`: `0 < θ`; `μ.IsProb`
* `Ω`: the outcomes (implicit)
* `θ`: the exponent (implicit), `hθ`: positive
* `μ`: the law (implicit), `hμ`: a probability law
* `x`, `y`: the powers (implicit)
* `h`: `x` is at no charged outcome above `y`

The result is the inequality. -/
theorem overChance_le {Ω : Type} {θ : ℝ} (hθ : 0 < θ) {μ : Meas ℝ Ω} (hμ : μ.IsProb) {x y : Ω → ℝ}
    (h : ∀ c ∈ μ.support, x c ≤ y c) : overChance θ μ x ≤ overChance θ μ y :=
  (levelL_le_iff hθ (expect_pos hμ fun _ _ => lowOf_pos _ _)
    (expect_pos hμ fun _ _ => lowOf_pos _ _)).2 (Finset.sum_le_sum fun c hc =>
      mul_le_mul_of_nonneg_left ((lowOf_le hθ).2 (h c hc)) ((Meas.nonNeg_iff μ).1 hμ.1 c))

/-- the step over chance rises strictly with a power at a charged outcome.

* `hc`: `c ∈ μ.support`
* `Ω`, `θ`, `hθ`, `μ`, `hμ`, `x`, `y`, `h`: as in `overChance_le`
* `c`: an outcome (implicit), `hc`: charged
* `h1`: `x` is below `y` there

The result is the strict inequality. -/
theorem overChance_lt {Ω : Type} {θ : ℝ} (hθ : 0 < θ) {μ : Meas ℝ Ω} (hμ : μ.IsProb) {x y : Ω → ℝ}
    (h : ∀ c ∈ μ.support, x c ≤ y c) {c : Ω} (hc : c ∈ μ.support) (h1 : x c < y c) :
    overChance θ μ x < overChance θ μ y := by
  have h0 := (Meas.nonNeg_iff μ).1 hμ.1
  exact (levelL_lt_iff hθ (expect_pos hμ fun _ _ => lowOf_pos _ _)
    (expect_pos hμ fun _ _ => lowOf_pos _ _)).2 (Finset.sum_lt_sum (fun c hc =>
      mul_le_mul_of_nonneg_left ((lowOf_le hθ).2 (h c hc)) (h0 c))
        ⟨c, hc, mul_lt_mul_of_pos_left ((lowOf_lt_iff hθ).2 h1)
          (lt_of_le_of_ne (h0 c) (Finsupp.mem_support_iff.1 hc).symm)⟩)

/-- the step over the humans falls when powerlessness rises.

* `hξ`, `hm`, `hm'`: `0 < ξ`; `Pool.Peopled m`; `Pool.Peopled m'`
* `ξ`: the exponent (implicit), `hξ`: positive
* `m`, `m'`: two populations of powers (implicit), `hm`, `hm'`: somebody is in each

The result is the equivalence. -/
theorem overHumans_le {ξ : ℝ} (hξ : 0 < ξ) {m m' : Population ℝ} (hm : Peopled m)
    (hm' : Peopled m') : overHumans ξ m ≤ overHumans ξ m' ↔ aggLow ξ m' ≤ aggLow ξ m :=
  levelL_le_iff hξ (aggLow_pos ξ hm.ne hm.pos) (aggLow_pos ξ hm'.ne hm'.pos)

/-- the strict form of `overHumans_le`.

* `ξ`, `hξ`, `m`, `m'`, `hm`, `hm'`: as in `overHumans_le`

The result is the equivalence of the strict inequalities. -/
theorem overHumans_lt {ξ : ℝ} (hξ : 0 < ξ) {m m' : Population ℝ} (hm : Peopled m)
    (hm' : Peopled m') : overHumans ξ m < overHumans ξ m' ↔ aggLow ξ m' < aggLow ξ m :=
  lt_iff_lt_of_le_iff_le (overHumans_le hξ hm' hm)

/-! ### First over the humans: only the powerlessness of each situation counts -/

/-- first over the humans, less powerlessness in every situation is not worse.

* `S`: the situations (implicit)
* `hμ`, `hm`, `hm'`: `μ.Ok`; `Pool.Peopled m`; `Pool.Peopled m'`
* `p`: the numbers
* `μ`: the prospect (implicit), `hμ`: a probability law without negative times
* `m`, `m'`: two populations of lives (implicit), `hm`, `hm'`: somebody is in each
* `h`: in every situation the second has at most the powerlessness of the first

The result is `L(m) ≤ L(m')`. -/
theorem htc_le (p : Exps) {μ : Prospect S} (hμ : μ.Ok) {m m' : Population (S → ℝ)}
    (hm : Peopled m) (hm' : Peopled m')
    (h : ∀ s, aggLow p.ξ (profile m' s) ≤ aggLow p.ξ (profile m s)) :
    humansTimeChance p S μ m ≤ humansTimeChance p S μ m' :=
  overChance_le p.θ_pos hμ.prob fun c hc => overTime_le p (hμ.timed c hc) fun s =>
    (overHumans_le p.ξ_pos (hm.at s) (hm'.at s)).2 (h s)

/-- first over the humans, less powerlessness in a situation that is met is better.

* `S`: the situations (implicit)
* `hs`: `μ.Meets s`
* `p`, `μ`, `hμ`, `m`, `m'`, `hm`, `hm'`, `h`: as in `htc_le`
* `s`: a situation (implicit), `hs`: it is met
* `h1`: there the second population has less powerlessness

The result is `L(m) < L(m')`. -/
theorem htc_lt (p : Exps) {μ : Prospect S} (hμ : μ.Ok) {m m' : Population (S → ℝ)}
    (hm : Peopled m) (hm' : Peopled m')
    (h : ∀ s, aggLow p.ξ (profile m' s) ≤ aggLow p.ξ (profile m s)) {s : S} (hs : μ.Meets s)
    (h1 : aggLow p.ξ (profile m' s) < aggLow p.ξ (profile m s)) :
    humansTimeChance p S μ m < humansTimeChance p S μ m' := by
  obtain ⟨c, hc, hs⟩ := hs
  have h2 := fun s => (overHumans_le p.ξ_pos (hm.at s) (hm'.at s)).2 (h s)
  exact overChance_lt p.θ_pos hμ.prob (fun c hc => overTime_le p (hμ.timed c hc) h2) hc
    (overTime_lt p (hμ.timed c hc) h2 hs ((overHumans_lt p.ξ_pos (hm.at s) (hm'.at s)).2 h1))

/-- first over the humans, equal powerlessness in every situation gives equal value.

* `S`: the situations (implicit)
* `p`: the numbers
* `μ`: the prospect (implicit)
* `m`, `m'`: two populations of lives (implicit)
* `h`: they have the same powerlessness in every situation

The result is `L(m) = L(m')`. -/
theorem htc_congr (p : Exps) {μ : Prospect S} {m m' : Population (S → ℝ)}
    (h : ∀ s, aggLow p.ξ (profile m s) = aggLow p.ξ (profile m' s)) :
    humansTimeChance p S μ m = humansTimeChance p S μ m' :=
  congrArg (fun y => overChance p.θ μ (overTime p.η p.r p.κ y))
    (funext fun s => congrArg (levelL p.ξ) (h s))

end Pool

end SafeAgents

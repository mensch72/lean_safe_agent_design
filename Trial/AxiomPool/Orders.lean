import Trial.Power.BirthsTimeHier

/-!
# The pool of axioms: humans, time and chance, in three orders (trial, for review)

This folder states a larger pool of axioms on measures of human power, taken from the literature on
social choice, on time and risk, on freedom of choice and on information, and proves which of them
the metrics of this repository meet. No axiom is required. This file is the common setting of the
axioms that concern **how power is added up over humans, over time and over chance**.

**The data.**
* A **course of events** (`Course S`) is one way in which things can go, without chance: finitely
  many situations, each with the time spent there, and a last one that lasts for ever. A
  **prospect** (`Prospect S`) is a finite probability law on courses.
* A **population of lives** (`Population (S → ℝ)`) is a multiset of pairs `(ω, x)`: a player that
  stands for `ω > 0` humans, who act as one and have the power `x s` (in bits) in the situation `s`.
  So numbers of humans are part of the data of every axiom.

**A metric** (`LongMetric`) gives each prospect with each population of lives a number, the
long-term power of all humans in bits; more is better. An axiom of the pool is a property of such a
metric.

**The three orders.** Each of the three steps is the same formula, `−(1/ζ) log₂ ∑ w 2^(−ζ x)`, with
an exponent and weights of its own: over humans (`overHumans`, exponent `ξ`, weights: the numbers of
humans), over time (`overTime`, exponent `η`, weights: the discounted times `κ e^(−r t)(1 − e^(−r
d))`) and over chance (`overChance`, exponent `θ`, weights: the probabilities).
* `humansTimeChance`: first over the humans in each situation, then over time, then over chance.
  With `θ = η` this is **the metric of the published note**, `noteLong`: `noteLong_eq_recursion`
  proves that it is the recursion of that note, `V(s) = E[κ(1 − e^(−rD)) 2^(−η P(s)) + e^(−rD)
  V(s′)]` with `V = 2^(−η L)`, on every course of events with chance (`Flow`).
* `timeChanceHumans`: first over the time of each life, then over chance, then over the humans.
* `timeHumansChance`: first over the time of each life, then over the humans, then over chance.

**What is proved here.** The formulas without logarithms; for a population of one human all three
orders give that human's own long-term power (`ownPower`; `single_htc`, `single_tch`, `single_thc`);
for a group of `ω` humans with one common life they give it minus `(1/ξ) log₂ ω`; and all three read
only how many humans live which life (`htc_humans`, `tch_humans`, `thc_humans`), so a player may be
split into players with the same life.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `Course`, `Course.total`, `Prospect`, `LongMetric`, `Exps`, `overHumans`, `overTime`,
`overChance`, the three orders, `ownPower`, `noteLong`, `Flow.courses`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births

namespace Pool

variable {S : Type}

/-! ### Courses of events and prospects -/

/-- **A course of events**, one way in which things can go, without chance.

* `S`: the situations -/
inductive Course (S : Type) : Type
  /-- to be in the situation `s` for ever

  * `s`: the situation -/
  | stay (s : S)
  /-- to be in the situation `s` for the time `d`, and then to go on with the course `c`

  * `d`: a number
  * `s`: the situation
  * `c`: the course -/
  | move (d : ℝ) (s : S) (c : Course S)

/-- no time is negative.

* `S`: the situations (implicit)
* the last argument: the course

The result is a proposition. -/
def Course.Ok : Course S → Prop
  | .stay _ => True
  | .move d _ c => 0 ≤ d ∧ c.Ok

/-- the situations of a course, in their order.

* `S`: the situations (implicit)
* the last argument: the course

The result is a list that is not empty. -/
def Course.sits : Course S → List S
  | .stay s => [s]
  | .move _ s c => s :: c.sits

/-- **The discounted total along a course**: `∑ κ e^(−r t)(1 − e^(−r d)) y(s)` over the situations
`s` of the course, where `t` is the time before `s` and `d` the time in `s`; the last situation
lasts for ever and has the weight `κ e^(−r t)`. So all weights add up to `κ`.

* `S`: the situations (implicit)
* `r`: the rate of discounting
* `κ`: the unit; `κ = 1/r` gives the integral `∫ e^(−r t) y dt`
* `y`: a number for each situation
* the last argument: the course

The result is a real. -/
noncomputable def Course.total (r κ : ℝ) (y : S → ℝ) : Course S → ℝ
  | .stay s => κ * y s
  | .move d s c => κ * (1 - discExp r d) * y s + discExp r d * c.total r κ y

/-- **A prospect**: the chances of finitely many courses of events.

* `S`: the situations

The result is the type of finite measures on courses; `Prospect.Ok` asks for a probability law. -/
abbrev Prospect (S : Type) : Type := Meas ℝ (Course S)

/-- the prospect is a probability law, and no time is negative.

* `S`: the situations (implicit)
* `μ`: the prospect

The result is a proposition. -/
structure Prospect.Ok (μ : Prospect S) : Prop where
  /-- it is a probability law -/
  prob : μ.IsProb
  /-- no time is negative -/
  timed : ∀ c ∈ μ.support, c.Ok

/-- a population with at least one player, in which every player stands for a positive number of
humans.

* `X`: what a human can have (implicit)
* `m`: the population

The result is a proposition. -/
structure Peopled {X : Type} (m : Population X) : Prop where
  /-- there is somebody -/
  ne : m ≠ 0
  /-- every number of humans is positive -/
  pos : PosNumbers m

/-- the powers of all players in one situation.

* `S`: the situations (implicit)
* `m`: the population of lives
* `s`: the situation

The result is a population of powers, with the same numbers of humans. -/
def profile (m : Population (S → ℝ)) (s : S) : Population ℝ := m.map fun q => (q.1, q.2 s)

/-- **A metric of long-term power**: for every type of situations, every prospect and every
population of lives a number in bits; more is better. -/
abbrev LongMetric : Type 1 := ∀ S : Type, Prospect S → Population (S → ℝ) → ℝ

/-! ### The three steps and the three orders -/

/-- **The numbers of the family.** -/
structure Exps where
  /-- the exponent over the humans -/
  ξ : ℝ
  /-- the exponent over time -/
  η : ℝ
  /-- the exponent over chance -/
  θ : ℝ
  /-- the rate of discounting -/
  r : ℝ
  /-- the unit of discounted time -/
  κ : ℝ
  /-- `ξ` is positive -/
  ξ_pos : 0 < ξ
  /-- `η` is positive -/
  η_pos : 0 < η
  /-- `θ` is positive -/
  θ_pos : 0 < θ
  /-- `r` is positive -/
  r_pos : 0 < r
  /-- `κ` is positive -/
  κ_pos : 0 < κ

/-- **The step over the humans**: `−(1/ξ) log₂ ∑ ω 2^(−ξ x)`.

* `ξ`: the exponent
* `m`: the pairs (number of humans, power)

The result is a power in bits. -/
noncomputable def overHumans (ξ : ℝ) (m : Population ℝ) : ℝ := aggOf ξ m

/-- **The step over time**: `−(1/η) log₂` of the discounted total of `2^(−η x)`.

* `S`: the situations (implicit)
* `η`, `r`, `κ`: the exponent, the rate and the unit
* `x`: a power for each situation
* `c`: the course

The result is a power in bits. -/
noncomputable def overTime (η r κ : ℝ) (x : S → ℝ) (c : Course S) : ℝ :=
  levelL η (c.total r κ fun s => lowOf η (x s))

/-- **The step over chance**: `−(1/θ) log₂ E 2^(−θ y)`.

* `Ω`: the outcomes (implicit)
* `θ`: the exponent
* `μ`: the law of the outcome
* `y`: a power for each outcome

The result is a power in bits. -/
noncomputable def overChance {Ω : Type} (θ : ℝ) (μ : Meas ℝ Ω) (y : Ω → ℝ) : ℝ :=
  levelL θ (Meas.expect μ fun c => lowOf θ (y c))

/-- **First over the humans, then over time, then over chance.**

* `p`: the numbers

The result is a metric. For `θ = η` it is the metric of the published note. -/
noncomputable def humansTimeChance (p : Exps) : LongMetric := fun _ μ m =>
  overChance p.θ μ (overTime p.η p.r p.κ fun s => overHumans p.ξ (profile m s))

/-- **First over the time of each life, then over chance, then over the humans.**

* `p`: the numbers

The result is a metric. -/
noncomputable def timeChanceHumans (p : Exps) : LongMetric := fun _ μ m =>
  overHumans p.ξ (m.map fun q => (q.1, overChance p.θ μ (overTime p.η p.r p.κ q.2)))

/-- **First over the time of each life, then over the humans, then over chance.**

* `p`: the numbers

The result is a metric. -/
noncomputable def timeHumansChance (p : Exps) : LongMetric := fun _ μ m =>
  overChance p.θ μ fun c => overHumans p.ξ (m.map fun q => (q.1, overTime p.η p.r p.κ q.2 c))

/-- **A human's own long-term power**: first over the time of the life, then over chance.

* `S`: the situations (implicit)
* `p`: the numbers; `ξ` is not used
* `μ`: the prospect
* `x`: the life

The result is a power in bits. -/
noncomputable def ownPower (p : Exps) (μ : Prospect S) (x : S → ℝ) : ℝ :=
  overChance p.θ μ (overTime p.η p.r p.κ x)

/-- the numbers of the published note: the exponent over chance is that over time.

* `p`: the numbers over time, as in the files on births and deaths

The result is the numbers of the family with `θ = η`. -/
def noteExps (p : LongPar) : Exps where
  ξ := p.ξ
  η := p.η
  θ := p.η
  r := p.r
  κ := p.κ
  ξ_pos := p.ξ_pos
  η_pos := p.η_pos
  θ_pos := p.η_pos
  r_pos := p.r_pos
  κ_pos := p.κ_pos

/-- **The metric of the published note**, on prospects: `humansTimeChance` with `θ = η`.

* `p`: the numbers `ξ`, `η`, `κ`, `r`

The result is a metric; `noteLong_eq_recursion` gives the recursion of the note. -/
noncomputable def noteLong (p : LongPar) : LongMetric := humansTimeChance (noteExps p)

/-! ### Totals along a course -/

/-- the discount factor of a time that is not negative is at most 1.

* `r`, `d`: the rate and the time (implicit)
* `hr`, `hd`: they are not negative

The result is `discExp r d ≤ 1`. -/
theorem disc_le_one {r d : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d) : discExp r d ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hr hd))

/-- every number between 0 and 1 is the discount factor of some time.

* `hr`, `h0`, `h1`: `0 < r`; `0 < w`; `w < 1`
* `r`: the rate (implicit), `hr`: positive
* `w`: the number (implicit), `h0`, `h1`: positive and below 1

The result is such a time, which is positive. -/
theorem exists_disc {r : ℝ} (hr : 0 < r) {w : ℝ} (h0 : 0 < w) (h1 : w < 1) :
    ∃ d, 0 < d ∧ discExp r d = w := by
  refine ⟨-Real.log w / r, div_pos (neg_pos.2 (Real.log_neg h0 h1)) hr, ?_⟩
  rw [discExp, mul_div_cancel₀ _ hr.ne', neg_neg, Real.exp_log h0]

variable {r κ : ℝ}

/-- a common factor comes out of the total.

* `S`: the situations (implicit)
* `r`, `κ`: the rate and the unit (implicit)
* `a`, `y`: the factor and the numbers
* `c`: the course

The result is `total (a y) = a * total y`. -/
theorem total_mul (a : ℝ) (y : S → ℝ) (c : Course S) :
    c.total r κ (fun s => a * y s) = a * c.total r κ y := by
  induction c with
  | stay s => simp only [Course.total]; ring
  | move d s c ih => simp only [Course.total, ih]; ring

/-- totals add up.

* `S`: the situations (implicit)
* `r`, `κ`: a number (implicit)
* `y`, `z`: two families of numbers
* `c`: the course

The result is `total (y + z) = total y + total z`. -/
theorem total_add (y z : S → ℝ) (c : Course S) :
    c.total r κ (fun s => y s + z s) = c.total r κ y + c.total r κ z := by
  induction c with
  | stay s => simp only [Course.total]; ring
  | move d s c ih => simp only [Course.total, ih]; ring

/-- the total of a constant.

* `S`: the situations (implicit)
* `r`, `κ`: a number (implicit)
* `a`: the constant
* `c`: the course

The result is `κ * a`: all weights add up to `κ`. -/
theorem total_const (a : ℝ) (c : Course S) : c.total r κ (fun _ => a) = κ * a := by
  induction c with
  | stay s => rfl
  | move d s c ih => simp only [Course.total, ih]; ring

/-- the total reads only the situations of the course.

* `S`: the situations (implicit)
* `r`, `κ`: a number (implicit)
* `y`, `z`: two families of numbers (implicit)
* `c`: the course (implicit)
* `h`: they agree on the situations of the course

The result is the equality of the totals. -/
theorem total_congr {y z : S → ℝ} {c : Course S} (h : ∀ s ∈ c.sits, y s = z s) :
    c.total r κ y = c.total r κ z := by
  induction c with
  | stay s => simp only [Course.total, h s (List.mem_singleton_self s)]
  | move d s c ih =>
    simp only [Course.total, h s List.mem_cons_self,
      ih fun s' hs' => h s' (List.mem_cons_of_mem _ hs')]

/-- larger numbers have a larger total.

* `S`: the situations (implicit)
* `r`, `κ`: a number (implicit)
* `hr`, `hκ`: the rate and the unit are not negative
* `y`, `z`, `c`: the numbers and the course (implicit)
* `hc`: no time is negative
* `h`: `y` is at most `z` on the situations of the course

The result is the inequality of the totals. -/
theorem total_mono (hr : 0 ≤ r) (hκ : 0 ≤ κ) {y z : S → ℝ} {c : Course S} (hc : c.Ok)
    (h : ∀ s ∈ c.sits, y s ≤ z s) : c.total r κ y ≤ c.total r κ z := by
  induction c with
  | stay s => exact mul_le_mul_of_nonneg_left (h s (List.mem_singleton_self s)) hκ
  | move d s c ih =>
    simp only [Course.total]
    exact add_le_add (mul_le_mul_of_nonneg_left (h s List.mem_cons_self)
        (mul_nonneg hκ (sub_nonneg.2 (disc_le_one hr hc.1))))
      (mul_le_mul_of_nonneg_left (ih hc.2 fun s' hs' => h s' (List.mem_cons_of_mem _ hs'))
        (Real.exp_pos _).le)

/-- the total of positive numbers is positive.

* `S`: the situations (implicit)
* `r`, `κ`: a number (implicit)
* `hr`, `hκ`: the rate is not negative and the unit is positive
* `y`, `c`: the numbers and the course (implicit)
* `hc`: no time is negative
* `h`: `y` is positive on the situations of the course

The result is `0 < total y`. -/
theorem total_pos (hr : 0 ≤ r) (hκ : 0 < κ) {y : S → ℝ} {c : Course S} (hc : c.Ok)
    (h : ∀ s ∈ c.sits, 0 < y s) : 0 < c.total r κ y := by
  induction c with
  | stay s => exact mul_pos hκ (h s (List.mem_singleton_self s))
  | move d s c ih =>
    simp only [Course.total]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hκ.le
        (sub_nonneg.2 (disc_le_one hr hc.1))) (h s List.mem_cons_self).le)
      (mul_pos (Real.exp_pos _) (ih hc.2 fun s' hs' => h s' (List.mem_cons_of_mem _ hs')))

/-! ### The steps without logarithms -/

/-- the total behind `overTime` is positive.

* `S`: the situations (implicit)
* `p`: the numbers
* `x`, `c`: the powers and the course
* `hc`: no time is negative

The result is the inequality. -/
theorem time_pos (p : Exps) (x : S → ℝ) {c : Course S} (hc : c.Ok) :
    0 < c.total p.r p.κ fun s => lowOf p.η (x s) :=
  total_pos p.r_pos.le p.κ_pos hc fun _ _ => lowOf_pos _ _

/-- the step over time without the logarithm.

* `S`: the situations (implicit)
* `p`: the numbers
* `x`, `c`: the powers and the course
* `hc`: no time is negative

The result is `2^(−η overTime) = total 2^(−η x)`. -/
theorem lowOf_overTime (p : Exps) (x : S → ℝ) {c : Course S} (hc : c.Ok) :
    lowOf p.η (overTime p.η p.r p.κ x c) = c.total p.r p.κ fun s => lowOf p.η (x s) :=
  lowOf_levelL p.η_pos.ne' (time_pos p x hc)

/-- the expectation of positive numbers is positive.

* `hμ`, `hy`: `μ.IsProb`; `∀ c ∈ μ.support, 0 < y c`
* `Ω`: the outcomes (implicit)
* `μ`: the law (implicit), `hμ`: a probability law
* `y`: the numbers (implicit), `hy`: positive at the charged outcomes

The result is `0 < E y`. -/
theorem expect_pos {Ω : Type} {μ : Meas ℝ Ω} (hμ : μ.IsProb) {y : Ω → ℝ}
    (hy : ∀ c ∈ μ.support, 0 < y c) : 0 < Meas.expect μ y := by
  have h0 := (Meas.nonNeg_iff μ).1 hμ.1
  have hne : μ.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    rintro rfl
    have h := hμ.2
    simp [Meas.mass] at h
  exact Finset.sum_pos (fun c hc => mul_pos (lt_of_le_of_ne (h0 c)
    (Finsupp.mem_support_iff.1 hc).symm) (hy c hc)) hne

/-- the step over chance without the logarithm.

* `hθ`, `hμ`: `θ ≠ 0`; `μ.IsProb`
* `Ω`: the outcomes (implicit)
* `θ`: the exponent (implicit), `hθ`: not 0
* `μ`: the law (implicit), `hμ`: a probability law
* `y`: the powers

The result is `2^(−θ overChance) = E 2^(−θ y)`. -/
theorem lowOf_overChance {Ω : Type} {θ : ℝ} (hθ : θ ≠ 0) {μ : Meas ℝ Ω} (hμ : μ.IsProb)
    (y : Ω → ℝ) : lowOf θ (overChance θ μ y) = Meas.expect μ fun c => lowOf θ (y c) :=
  lowOf_levelL hθ (expect_pos hμ fun _ _ => lowOf_pos _ _)

/-- the step over the humans without the logarithm.

* `hξ`, `hm`: `ξ ≠ 0`; `Pool.Peopled m`
* `ξ`: the exponent (implicit), `hξ`: not 0
* `m`: the powers (implicit), `hm`: somebody is there, with positive numbers of humans

The result is `2^(−ξ overHumans) = ∑ ω 2^(−ξ x)`. -/
theorem lowOf_overHumans {ξ : ℝ} (hξ : ξ ≠ 0) {m : Population ℝ} (hm : Peopled m) :
    lowOf ξ (overHumans ξ m) = aggLow ξ m := lowOf_levelL hξ (aggLow_pos ξ hm.ne hm.pos)

/-- a population stays one when everybody's life is read by a function.

* `hm`: `Pool.Peopled m`
* `X`, `Y`: what a human can have (implicit)
* `m`: the population (implicit), `hm`: somebody is there, with positive numbers
* `f`: the function

The result is the same for the image. -/
theorem Peopled.map {X Y : Type} {m : Population X} (hm : Peopled m) (f : X → Y) :
    Peopled (m.map fun q => (q.1, f q.2)) :=
  ⟨fun h => hm.ne (Multiset.map_eq_zero.1 h), fun q hq => by
    obtain ⟨q', hq', rfl⟩ := Multiset.mem_map.1 hq
    exact hm.pos q' hq'⟩

/-- one step over chance after one over time, with one exponent for both.

* `S`: the situations (implicit)
* `hμ`: `μ.Ok`
* `p`: the numbers
* `hp`: the exponents over chance and time agree
* `μ`: the prospect (implicit), `hμ`: a probability law without negative times
* `x`: the powers

The result is `2^(−θ …) = E total 2^(−η x)`. -/
theorem lowOf_chance_time {p : Exps} (hp : p.θ = p.η) {μ : Prospect S} (hμ : μ.Ok) (x : S → ℝ) :
    lowOf p.θ (overChance p.θ μ (overTime p.η p.r p.κ x)) =
      Meas.expect μ (Course.total p.r p.κ fun s => lowOf p.η (x s)) := by
  rw [lowOf_overChance p.θ_pos.ne' hμ.prob]
  refine Meas.expect_congr fun c hc => ?_
  rw [hp]
  exact lowOf_overTime p x (hμ.timed c hc)

/-! ### Shifts, and populations with one common life -/

/-- a common shift of all powers passes through the step over time.

* `S`: the situations (implicit)
* `hc`: no time is negative
* `p`: the numbers
* `x`, `a`: the powers and the shift
* `c`: the course (implicit), `hc`: no time is negative

The result is `overTime (x + a) = overTime x + a`. -/
theorem overTime_shift (p : Exps) (x : S → ℝ) (a : ℝ) {c : Course S} (hc : c.Ok) :
    overTime p.η p.r p.κ (fun s => x s + a) c = overTime p.η p.r p.κ x c + a := by
  have e : (c.total p.r p.κ fun s => lowOf p.η (x s + a)) =
      lowOf p.η a * c.total p.r p.κ fun s => lowOf p.η (x s) := by
    rw [← total_mul]
    exact congrArg (fun y => Course.total p.r p.κ y c) (funext fun s => by rw [lowOf_add, mul_comm])
  rw [overTime, e, levelL_mul _ (lowOf_pos _ _) (time_pos p x hc), levelL_lowOf p.η_pos.ne',
    add_comm]
  rfl

/-- a common shift of all powers passes through the step over chance.

* `hθ`, `hμ`: `θ ≠ 0`; `μ.IsProb`
* `Ω`: the outcomes (implicit)
* `θ`: the exponent (implicit), `hθ`: not 0
* `μ`: the law (implicit), `hμ`: a probability law
* `y`, `a`: the powers and the shift

The result is `overChance (y + a) = overChance y + a`. -/
theorem overChance_shift {Ω : Type} {θ : ℝ} (hθ : θ ≠ 0) {μ : Meas ℝ Ω} (hμ : μ.IsProb) (y : Ω → ℝ)
    (a : ℝ) : overChance θ μ (fun c => y c + a) = overChance θ μ y + a := by
  have e : (Meas.expect μ fun c => lowOf θ (y c + a)) =
      lowOf θ a * Meas.expect μ fun c => lowOf θ (y c) := by
    rw [← smul_eq_mul, ← Meas.expect_smul_fun]
    exact Meas.expect_congr fun c _ => by rw [lowOf_add, mul_comm, smul_eq_mul]
  rw [overChance, e, levelL_mul _ (lowOf_pos _ _) (expect_pos hμ fun _ _ => lowOf_pos _ _),
    levelL_lowOf hθ, add_comm]
  rfl

/-- the step over chance reads only the charged outcomes.

* `Ω`: the outcomes (implicit)
* `θ`, `μ`: the exponent and the law (implicit)
* `y`, `z`: the powers (implicit)
* `h`: they agree at the charged outcomes

The result is the equality. -/
theorem overChance_congr {Ω : Type} {θ : ℝ} {μ : Meas ℝ Ω} {y z : Ω → ℝ}
    (h : ∀ c ∈ μ.support, y c = z c) : overChance θ μ y = overChance θ μ z :=
  congrArg (levelL θ) (Meas.expect_congr fun c hc => by rw [h c hc])

/-- **The power of `ω` humans with the same power `x`** is `x − (1/ξ) log₂ ω`.

* `hξ`, `hω`: `ξ ≠ 0`; `0 < ω`
* `ξ`: the exponent (implicit), `hξ`: not 0
* `ω`: the number of humans (implicit), `hω`: positive
* `x`: their power

The result is `overHumans {(ω, x)} = x + levelL ξ ω`, where `levelL ξ ω = −(1/ξ) log₂ ω`. -/
theorem overHumans_single {ξ : ℝ} (hξ : ξ ≠ 0) {ω : ℝ} (hω : 0 < ω) (x : ℝ) :
    overHumans ξ {(ω, x)} = x + levelL ξ ω := by
  rw [overHumans, aggOf, aggLow_singleton, levelL_mul _ hω (lowOf_pos _ _), levelL_lowOf hξ,
    add_comm]

/-- **One group with a common life, first over the humans**: the own long-term power of each of
them, minus `(1/ξ) log₂ ω`.

* `S`: the situations (implicit)
* `hμ`, `hω`: `μ.Ok`; `0 < ω`
* `p`: the numbers
* `μ`: the prospect (implicit), `hμ`: a probability law without negative times
* `ω`: the number of humans (implicit), `hω`: positive
* `x`: the common life

The result is the equality. -/
theorem group_htc (p : Exps) {μ : Prospect S} (hμ : μ.Ok) {ω : ℝ} (hω : 0 < ω) (x : S → ℝ) :
    humansTimeChance p S μ {(ω, x)} = ownPower p μ x + levelL p.ξ ω := by
  have e : ∀ s, overHumans p.ξ (profile {(ω, x)} s) = x s + levelL p.ξ ω := fun s => by
    rw [profile, Multiset.map_singleton]
    exact overHumans_single p.ξ_pos.ne' hω _
  rw [humansTimeChance, funext e, overChance_congr fun c hc =>
    overTime_shift p x (levelL p.ξ ω) (hμ.timed c hc), overChance_shift p.θ_pos.ne' hμ.prob]
  rfl

/-- **One group with a common life, first over time, then over chance**: as `group_htc`.

* `S`: the situations (implicit)
* `hω`: `0 < ω`
* `p`: the numbers
* `μ`: the prospect
* `ω`: the number of humans (implicit), `hω`: positive
* `x`: the common life

The result is the equality. -/
theorem group_tch (p : Exps) (μ : Prospect S) {ω : ℝ} (hω : 0 < ω) (x : S → ℝ) :
    timeChanceHumans p S μ {(ω, x)} = ownPower p μ x + levelL p.ξ ω := by
  rw [timeChanceHumans, Multiset.map_singleton]
  exact overHumans_single p.ξ_pos.ne' hω _

/-- **One group with a common life, first over time, then over the humans**: as `group_htc`.

* `S`: the situations (implicit)
* `hμ`, `hω`: `μ.Ok`; `0 < ω`
* `p`: the numbers
* `μ`: the prospect (implicit), `hμ`: a probability law without negative times
* `ω`: the number of humans (implicit), `hω`: positive
* `x`: the common life

The result is the equality. -/
theorem group_thc (p : Exps) {μ : Prospect S} (hμ : μ.Ok) {ω : ℝ} (hω : 0 < ω) (x : S → ℝ) :
    timeHumansChance p S μ {(ω, x)} = ownPower p μ x + levelL p.ξ ω := by
  have e : ∀ c, overHumans p.ξ (Multiset.map (fun q : ℝ × (S → ℝ) =>
      (q.1, overTime p.η p.r p.κ q.2 c)) {(ω, x)}) = overTime p.η p.r p.κ x c + levelL p.ξ ω :=
    fun c => by
      rw [Multiset.map_singleton]
      exact overHumans_single p.ξ_pos.ne' hω _
  rw [timeHumansChance, funext e, overChance_shift p.θ_pos.ne' hμ.prob]
  rfl

/-- for one human, first over the humans changes nothing.

* `S`: the situations (implicit)
* `p`: the numbers
* `μ`, `x`: the prospect and the life

The result is the human's own long-term power. -/
theorem single_htc (p : Exps) (μ : Prospect S) (x : S → ℝ) :
    humansTimeChance p S μ {(1, x)} = ownPower p μ x := by
  have e : ∀ s, overHumans p.ξ (profile {(1, x)} s) = x s := fun s => aggOf_one p.ξ_pos.ne' _
  rw [humansTimeChance, funext e]
  rfl

/-- for one human the order time, chance, humans gives the own long-term power.

* `S`: the situations (implicit)
* `p`: the numbers
* `μ`, `x`: the prospect and the life

The result is that equality. -/
theorem single_tch (p : Exps) (μ : Prospect S) (x : S → ℝ) :
    timeChanceHumans p S μ {(1, x)} = ownPower p μ x := aggOf_one p.ξ_pos.ne' _

/-- for one human the order time, humans, chance gives the own long-term power.

* `S`: the situations (implicit)
* `p`: the numbers
* `μ`, `x`: the prospect and the life

The result is that equality. -/
theorem single_thc (p : Exps) (μ : Prospect S) (x : S → ℝ) :
    timeHumansChance p S μ {(1, x)} = ownPower p μ x :=
  overChance_congr fun _ _ => aggOf_one p.ξ_pos.ne' _

/-! ### Only the number of humans who live each life counts -/

/-- a metric reads a population only through the numbers of humans who live each life. This is the
axiom "it does not matter which human lives which life", with numbers of humans.

* `L`: the metric

The result is a proposition. -/
def AxiomLives (L : LongMetric) : Prop := ∀ (S : Type) (μ : Prospect S) (m m' : Population (S → ℝ)),
  humans m = humans m' → L S μ m = L S μ m'

/-- the step over the humans reads only how many humans have which value.

* `X`: what a human can have (implicit)
* `ξ`: the exponent
* `m`, `m'`: two populations (implicit)
* `h`: equally many humans have each `x`
* `f`: a power for each `x`

The result is the equality for the powers `f x`. -/
theorem overHumans_congr {X : Type} (ξ : ℝ) {m m' : Population X} (h : humans m = humans m')
    (f : X → ℝ) : overHumans ξ (m.map fun q => (q.1, f q.2)) =
      overHumans ξ (m'.map fun q => (q.1, f q.2)) := by
  rw [overHumans, overHumans, aggOf, aggOf, aggLow_eq_expect, aggLow_eq_expect, humans_map,
    humans_map, h]

/-- first over the humans: only how many humans live which life counts.

* `p`: the numbers

The result is `AxiomLives` for this metric. -/
theorem htc_humans (p : Exps) : AxiomLives (humansTimeChance p) := fun S μ _ _ h =>
  congrArg (fun y => overChance p.θ μ (overTime p.η p.r p.κ y))
    (funext fun s => overHumans_congr p.ξ h fun x : S → ℝ => x s)

/-- first over time, then over chance: only how many humans live which life counts.

* `p`: the numbers

The result is `AxiomLives` for this metric. -/
theorem tch_humans (p : Exps) : AxiomLives (timeChanceHumans p) := fun _ μ _ _ h =>
  overHumans_congr p.ξ h fun x => overChance p.θ μ (overTime p.η p.r p.κ x)

/-- first over time, then over the humans: only how many humans live which life counts.

* `p`: the numbers

The result is `AxiomLives` for this metric. -/
theorem thc_humans (p : Exps) : AxiomLives (timeHumansChance p) := fun _ μ _ _ h =>
  congrArg (overChance p.θ μ) (funext fun c => overHumans_congr p.ξ h fun x =>
    overTime p.η p.r p.κ x c)

/-! ### Courses of events with chance -/

variable {F : Flow S}

open Classical in
/-- **The prospect of a situation**: the law of the course of events from there.

* `S`: the situations (implicit)
* `F`: from every situation the joint law of the wait and of the next situation, up to an edge

The result is a prospect for each situation (`courses_edge`, `courses_step`). The last situation of
the model lasts for ever. -/
noncomputable def _root_.SafeAgents.Births.Flow.courses (F : Flow S) : S → Prospect S :=
  rankFix F.rank (fun u v => if F.edge u then Meas.pure (.stay u) else
    Meas.bind (F.next u) fun m => Meas.map (Course.move m.1 u) (v m.2)) fun _ => 0

/-- the prospect at the edge.

* `S`: the situations (implicit)
* `F`: the course of events with chance (implicit)
* `u`: the situation (implicit)
* `h`: it is at the edge

The result: it lasts for ever. -/
theorem courses_edge {u : S} (h : F.edge u) : F.courses u = Meas.pure (.stay u) := by
  classical
  rw [Flow.courses, rankFix_eq _ _ u, ite_eq_left h]
  intro s v v' hv
  beta_reduce
  split_ifs with h
  · rfl
  · exact Finsupp.sum_congr fun a ha => by beta_reduce; rw [hv a.2 (F.lower s h a ha)]

/-- the prospect away from the edge.

* `S`: the situations (implicit)
* `F`: the course of events with chance (implicit)
* `u`: the situation (implicit)
* `h`: it is not at the edge

The result: the wait and the next situation are drawn, and the prospect goes on from there. -/
theorem courses_step {u : S} (h : ¬ F.edge u) : F.courses u =
    Meas.bind (F.next u) fun m => Meas.map (Course.move m.1 u) (F.courses m.2) := by
  classical
  rw [Flow.courses, rankFix_eq _ _ u, ite_eq_right h]
  intro s v v' hv
  beta_reduce
  split_ifs with h
  · rfl
  · exact Finsupp.sum_congr fun a ha => by beta_reduce; rw [hv a.2 (F.lower s h a ha)]

/-- the prospect of every situation is a probability law without negative times.

* `S`: the situations (implicit)
* `F`: the course of events with chance
* `s`: the situation

The result is `Prospect.Ok`. -/
theorem courses_ok (F : Flow S) (s : S) : (F.courses s).Ok := by
  classical
  induction hn : F.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hs : F.edge s
    · rw [courses_edge hs]
      refine ⟨Meas.isProb_pure (K := ℝ) _, fun c hc => ?_⟩
      rw [eq_of_mem_support_pure hc]
      trivial
    · have h1 := fun a ha => ih _ (hn ▸ F.lower s hs a ha) a.2 rfl
      rw [courses_step hs]
      refine ⟨Meas.IsProb.bind (F.prob s hs) fun a ha => (h1 a ha).prob.map _, fun c hc => ?_⟩
      obtain ⟨a, ha, hc'⟩ := exists_of_mem_support_bind hc
      obtain ⟨c', hc'', rfl⟩ := exists_of_mem_support_map hc'
      exact ⟨F.wait_nonneg s hs a ha, (h1 a ha).timed c' hc''⟩

/-- **The recursion of long-term powerlessness is the expected discounted total.**

* `S`: the situations (implicit)
* `F`: the course of events with chance
* `p`: the numbers over time
* `y`: the present powerlessness of each situation
* `s`: the situation

The result is `longLow F p y s = E total y` under the prospect of `s`. -/
theorem longLow_eq_expect (F : Flow S) (p : LongPar) (y : S → ℝ) (s : S) :
    longLow F p y s = Meas.expect (F.courses s) (Course.total p.r p.κ y) := by
  induction hn : F.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hs : F.edge s
    · rw [longLow_edge hs, courses_edge hs, Meas.expect_pure]
      rfl
    · rw [longLow_step hs, courses_step hs, Meas.expect_bind]
      refine Meas.expect_congr fun a ha => ?_
      have h1 := (courses_ok F a.2).prob.2
      rw [Meas.expect_map, ih _ (hn ▸ F.lower s hs a ha) a.2 rfl]
      show _ = Meas.expect (F.courses a.2) fun c =>
        p.κ * (1 - discExp p.r a.1) * y s + discExp p.r a.1 * c.total p.r p.κ y
      rw [Meas.expect_add_fun, expect_const, h1, one_mul]
      exact congrArg _ (Meas.expect_smul_fun (F.courses a.2) (discExp p.r a.1) _).symm

/-- **The metric of the published note on prospects is the recursion of that note.** In every
situation `s` of a course of events with chance, `2^(−η L)` for `L = noteLong p` is the solution at
`s` of `V(u) = E[κ(1 − e^(−rD)) 2^(−η P(u)) + e^(−rD) V(u′)]` with
`2^(−η P(u)) = (∑ ω 2^(−ξ x(u)))^(η/ξ)`.

* `S`: the situations (implicit)
* `hm`: `Pool.Peopled m`
* `F`: the course of events with chance
* `p`: the numbers `ξ`, `η`, `κ`, `r`
* `m`: the population of lives (implicit), `hm`: somebody is there, with positive numbers of humans
* `s`: the situation

The result is the equality. -/
theorem noteLong_eq_recursion (F : Flow S) (p : LongPar) {m : Population (S → ℝ)} (hm : Peopled m)
    (s : S) : lowOf p.η (noteLong p S (F.courses s) m) =
      longLow F p (fun u => aggLow p.ξ (profile m u) ^ (p.η / p.ξ)) s := by
  rw [longLow_eq_expect]
  refine (lowOf_chance_time (p := noteExps p) rfl (courses_ok F s) _).trans ?_
  refine congrArg (fun y => Meas.expect (F.courses s) (Course.total p.r p.κ y)) (funext fun u => ?_)
  exact lowOf_levelL_rpow p.η p.ξ (aggLow_pos p.ξ (hm.map fun x : S → ℝ => x u).ne
    (hm.map fun x : S → ℝ => x u).pos)

end Pool

end SafeAgents

import Trial.AxiomPool.Orders

/-!
# The pool of axioms: tools for the axioms on chance and time (trial)

Lemmas that `Chance.lean`, `Recursion.lean` and `OverTime.lean` share. This file states no axiom of
the pool.

* **Powers of a mean** (`pow_mean_lt`, `lt_pow_mean`, `pow_mean_ne`): for an exponent that is not 1
  the power of a mean is not the mean of the powers. Every counterexample ends here.
* **Mixtures** (`mixLaw`) of two laws, and **renaming the situations** (`relabel`, `pull`): all
  three orders read the situations only through the lives (`htc_streams`, `tch_streams`,
  `thc_streams`).
* **Exchange of two steps**: two neighbouring steps with the same exponent may change places
  (`htc_eq_thc` for `ξ = η`, `tch_eq_thc` for `ξ = θ`).
* **Labelled players** (`players`), for axioms that follow each human through two models.
**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births

namespace Pool

variable {S T Ω X H : Type}

/-! ### Powers of a mean -/

/-- two numbers inside an interval, against its ends, for a strictly convex function.

* `c`, `d`: a number (implicit)
* `hf`, `h`: `StrictConvexOn ℝ (Set.Ici 0) f`; `c + d = a + b`
* `f`: the function (implicit), `hf`: strictly convex
* `a`, `b`: the ends; `c`, `d`: the numbers inside (implicit), with the same sum (`h`)
* `ha`, `hac`, `hcb`: `0 ≤ a < c < b`

The result is `f c + f d < f a + f b`. -/
theorem convex_spread {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ici 0) f) {a b c d : ℝ} (ha : 0 ≤ a)
    (hac : a < c) (hcb : c < b) (h : c + d = a + b) : f c + f d < f a + f b := by
  have hab : 0 < b - a := by linarith
  have hb : (0 : ℝ) ≤ b := by linarith
  have h1 := div_pos (sub_pos.2 hcb) hab
  have h2 := div_pos (sub_pos.2 hac) hab
  have h3 : (b - c) / (b - a) + (c - a) / (b - a) = 1 := by field_simp; ring
  have hne : a ≠ b := fun h => by linarith
  have e1 := hf.2 ha hb hne h1 h2 h3
  have e2 := hf.2 ha hb hne h2 h1 (by rw [add_comm]; exact h3)
  have c1 : (b - c) / (b - a) * a + (c - a) / (b - a) * b = c := by field_simp; ring
  have c2 : (c - a) / (b - a) * a + (b - c) / (b - a) * b = d := by
    rw [show d = a + b - c by linarith]
    field_simp
    ring
  simp only [smul_eq_mul] at e1 e2
  rw [c1] at e1
  rw [c2] at e2
  have e3 : f a + f b = (b - c) / (b - a) * f a + (c - a) / (b - a) * f b +
      ((c - a) / (b - a) * f a + (b - c) / (b - a) * f b) := by
    calc f a + f b = ((b - c) / (b - a) + (c - a) / (b - a)) * (f a + f b) := by rw [h3, one_mul]
      _ = _ := by ring
  linarith

/-- sums of powers with an exponent above 1: the wider pair has the larger sum.

* `ha`, `hac`, `hcb`, `h`: `0 ≤ a`; `a < c`; `c < b`; `c + d = a + b`
* `q`, `a`, `b`, `c`, `d`: the exponent and the numbers (implicit)
* `hq`: `1 < q`; `ha`, `hac`, `hcb`, `h`: as in `convex_spread`

The result is `c^q + d^q < a^q + b^q`. -/
theorem pow_spread {q a b c d : ℝ} (hq : 1 < q) (ha : 0 ≤ a) (hac : a < c) (hcb : c < b)
    (h : c + d = a + b) : c ^ q + d ^ q < a ^ q + b ^ q :=
  convex_spread (strictConvexOn_rpow hq) ha hac hcb h

/-- sums of powers with an exponent below 1: the wider pair has the smaller sum.

* `ha`, `hac`, `hcb`, `h`: `0 ≤ a`; `a < c`; `c < b`; `c + d = a + b`
* `q`, `a`, `b`, `c`, `d`: the exponent and the numbers (implicit)
* `h0`, `h1`: `0 < q < 1`; `ha`, `hac`, `hcb`, `h`: as in `convex_spread`

The result is `a^q + b^q < c^q + d^q`. -/
theorem spread_pow {q a b c d : ℝ} (h0 : 0 < q) (h1 : q < 1) (ha : 0 ≤ a) (hac : a < c)
    (hcb : c < b) (h : c + d = a + b) : a ^ q + b ^ q < c ^ q + d ^ q := by
  have e := convex_spread (Real.strictConcaveOn_rpow h0 h1).neg ha hac hcb h
  simp only [Pi.neg_apply] at e
  linarith

/-- the power of a mean, for an exponent above 1.

* `ha`, `hb`, `hab`: `0 < a`; `0 < b`; `a ≠ b`
* `q`, `a`, `b`: the exponent and the numbers (implicit)
* `hq`: `1 < q`; `ha`, `hb`: the numbers are positive; `hab`: they differ

The result is `2 ((a+b)/2)^q < a^q + b^q`. -/
theorem pow_mean_lt {q a b : ℝ} (hq : 1 < q) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    2 * ((a + b) / 2) ^ q < a ^ q + b ^ q := by
  rcases lt_or_gt_of_ne hab with h | h
  · have := pow_spread hq ha.le (show a < (a + b) / 2 by linarith) (by linarith)
      (show (a + b) / 2 + (a + b) / 2 = a + b by ring)
    linarith
  · have := pow_spread hq hb.le (show b < (a + b) / 2 by linarith) (by linarith)
      (show (a + b) / 2 + (a + b) / 2 = b + a by ring)
    linarith

/-- the power of a mean, for an exponent below 1.

* `ha`, `hb`, `hab`: `0 < a`; `0 < b`; `a ≠ b`
* `q`, `a`, `b`: the exponent and the numbers (implicit)
* `h0`, `h1`: `0 < q < 1`; `ha`, `hb`: the numbers are positive; `hab`: they differ

The result is `a^q + b^q < 2 ((a+b)/2)^q`. -/
theorem lt_pow_mean {q a b : ℝ} (h0 : 0 < q) (h1 : q < 1) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    a ^ q + b ^ q < 2 * ((a + b) / 2) ^ q := by
  rcases lt_or_gt_of_ne hab with h | h
  · have := spread_pow h0 h1 ha.le (show a < (a + b) / 2 by linarith) (by linarith)
      (show (a + b) / 2 + (a + b) / 2 = a + b by ring)
    linarith
  · have := spread_pow h0 h1 hb.le (show b < (a + b) / 2 by linarith) (by linarith)
      (show (a + b) / 2 + (a + b) / 2 = b + a by ring)
    linarith

/-- the power of a mean is not the mean of the powers.

* `ha`, `hb`, `hab`: `0 < a`; `0 < b`; `a ≠ b`
* `q`, `a`, `b`: the exponent and the numbers (implicit)
* `h0`, `hq`: `0 < q`, `q ≠ 1`; `ha`, `hb`: the numbers are positive; `hab`: they differ

The result is `2 ((a+b)/2)^q ≠ a^q + b^q`. -/
theorem pow_mean_ne {q a b : ℝ} (h0 : 0 < q) (hq : q ≠ 1) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    2 * ((a + b) / 2) ^ q ≠ a ^ q + b ^ q := by
  rcases lt_or_gt_of_ne hq with h | h
  · exact (lt_pow_mean h0 h ha hb hab).ne'
  · exact (pow_mean_lt h ha hb hab).ne

/-- a change of the exponent.

* `hθ`: `θ ≠ 0`
* `θ`: the old exponent (implicit), `hθ`: not 0
* `ξ`, `y`: the new exponent and the power

The result is `(2^(−θ y))^(ξ/θ) = 2^(−ξ y)`. -/
theorem lowOf_rpow {θ : ℝ} (hθ : θ ≠ 0) (ξ y : ℝ) : lowOf θ y ^ (ξ / θ) = lowOf ξ y := by
  rw [← lowOf_levelL_rpow ξ θ (lowOf_pos θ y), levelL_lowOf hθ]

/-- more power is less powerlessness.

* `hθ`: `0 < θ`
* `θ`: the exponent (implicit), `hθ`: positive
* `x`, `y`: two powers (implicit)

The result is `lowOf θ y ≤ lowOf θ x ↔ x ≤ y`. -/
theorem low_le_iff {θ : ℝ} (hθ : 0 < θ) {x y : ℝ} : lowOf θ y ≤ lowOf θ x ↔ x ≤ y :=
  le_iff_le_iff_lt_iff_lt.2 (lowOf_lt_iff hθ)

/-! ### Mixtures -/

/-- **A mixture** of two laws: with the chance `t` the first, else the second.

* `Ω`: the outcomes (implicit)
* `t`: the chance
* `μ`, `ν`: the two laws

The result is a finite measure on the outcomes. -/
noncomputable def mixLaw (t : ℝ) (μ ν : Meas ℝ Ω) : Meas ℝ Ω := t • μ + (1 - t) • ν

/-- the expectation under a mixture.

* `Ω`: the outcomes (implicit)
* `t`, `μ`, `ν`: as in `mixLaw`
* `f`: the numbers

The result is `E f = t E_μ f + (1 − t) E_ν f`. -/
theorem expect_mix (t : ℝ) (μ ν : Meas ℝ Ω) (f : Ω → ℝ) : Meas.expect (mixLaw t μ ν) f =
    t * Meas.expect μ f + (1 - t) * Meas.expect ν f := by
  rw [mixLaw, Meas.expect_add, Meas.expect_smul, Meas.expect_smul, smul_eq_mul, smul_eq_mul]

/-- a mixture of a law with itself.

* `Ω`: the outcomes (implicit)
* `t`, `μ`: the chance and the law

The result is `mixLaw t μ μ = μ`. -/
theorem mix_self (t : ℝ) (μ : Meas ℝ Ω) : mixLaw t μ μ = μ := by
  rw [mixLaw, ← add_smul, add_sub_cancel, one_smul]

/-- the image of a mixture.

* `Ω`, `Y`: the outcomes; the waypoints, finitely many (implicit)
* `t`: a number
* `μ`, `ν`: a law on the outcomes
* `f`: the function; `t`, `μ`, `ν`: as in `mixLaw`

The result is the mixture of the images. -/
theorem map_mix {Y : Type} (f : Ω → Y) (t : ℝ) (μ ν : Meas ℝ Ω) :
    Meas.map f (mixLaw t μ ν) = mixLaw t (Meas.map f μ) (Meas.map f ν) := by
  simp only [mixLaw, Meas.map, Finsupp.mapDomain_add, Finsupp.mapDomain_smul]

/-- a mixture of two probability laws is one.

* `Ω`: the outcomes (implicit)
* `hμ`, `hν`, `h0`, `h1`: `μ.IsProb`; `ν.IsProb`; `0 ≤ t`; `t ≤ 1`
* `μ`, `ν`: the laws (implicit), `hμ`, `hν`: probability laws
* `t`: the chance (implicit), `h0`, `h1`: between 0 and 1

The result is `IsProb`. -/
theorem isProb_mix {μ ν : Meas ℝ Ω} (hμ : μ.IsProb) (hν : ν.IsProb) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : (mixLaw t μ ν).IsProb := by
  refine ⟨(Meas.nonNeg_iff _).2 fun a => ?_, ?_⟩
  · have e : mixLaw t μ ν a = t * μ a + (1 - t) * ν a := by
      simp only [mixLaw, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [e]
    exact add_nonneg (mul_nonneg h0 ((Meas.nonNeg_iff _).1 hμ.1 a))
      (mul_nonneg (sub_nonneg.2 h1) ((Meas.nonNeg_iff _).1 hν.1 a))
  · rw [Meas.mass_eq_expect, expect_mix, ← Meas.mass_eq_expect, ← Meas.mass_eq_expect, hμ.2, hν.2]
    ring

/-- a mixture of two prospects is one.

* `S`: the situations (implicit)
* `hμ`, `hν`, `h0`, `h1`: `μ.Ok`; `ν.Ok`; `0 ≤ t`; `t ≤ 1`
* `μ`, `ν`: the prospects (implicit), `hμ`, `hν`: probability laws without negative times
* `t`: the chance (implicit), `h0`, `h1`: between 0 and 1

The result is `Prospect.Ok`. -/
theorem ok_mix {μ ν : Prospect S} (hμ : μ.Ok) (hν : ν.Ok) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Prospect.Ok (mixLaw t μ ν) := by
  classical
  refine ⟨isProb_mix hμ.prob hν.prob h0 h1, fun c hc => ?_⟩
  rcases Finset.mem_union.1 (Finsupp.support_add hc) with h | h
  · exact hμ.timed c (Finsupp.support_smul h)
  · exact hν.timed c (Finsupp.support_smul h)

/-- a sure course is a prospect.

* `S`: the situations (implicit)
* `hc`: `c.Ok`
* `c`: the course (implicit), `hc`: no time is negative

The result is `Prospect.Ok`. -/
theorem ok_pure {c : Course S} (hc : c.Ok) : Prospect.Ok (Meas.pure c) :=
  ⟨Meas.isProb_pure (K := ℝ) _, fun c' h => by rw [eq_of_mem_support_pure h]; exact hc⟩

/-! ### The step over chance -/

/-- the step over chance for a sure outcome.

* `Ω`: the outcomes (implicit)
* `hθ`: `θ ≠ 0`
* `θ`: the exponent (implicit), `hθ`: not 0
* `a`, `y`: the outcome and the powers

The result is `y a`. -/
theorem overChance_sure {θ : ℝ} (hθ : θ ≠ 0) (a : Ω) (y : Ω → ℝ) :
    overChance θ (Meas.pure a) y = y a := by
  rw [overChance, Meas.expect_pure, levelL_lowOf hθ]

/-- the step over chance for the image of a law.

* `Ω`, `Y`: the outcomes; the waypoints, finitely many (implicit)
* `g`: a map of the outcomes
* `μ`: a law on the outcomes
* `y`: a number for each waypoint
* `θ`: the exponent; `g`: the function; `μ`: the law; `y`: the powers

The result is the step over chance of `y ∘ g`. -/
theorem overChance_map {Y : Type} (θ : ℝ) (g : Ω → Y) (μ : Meas ℝ Ω) (y : Y → ℝ) :
    overChance θ (Meas.map g μ) y = overChance θ μ fun a => y (g a) :=
  congrArg (levelL θ) (Meas.expect_map g μ _)

/-- more power in every outcome gives more after the step over chance.

* `Ω`: the outcomes (implicit)
* `hθ`, `hμ`, `h`: `0 < θ`; `μ.IsProb`; `∀ c ∈ μ.support, y c ≤ z c`
* `θ`: the exponent (implicit), `hθ`: positive
* `μ`: the law (implicit), `hμ`: a probability law
* `y`, `z`: the powers (implicit), `h`: `y` is at most `z` at the charged outcomes

The result is the inequality. -/
theorem overChance_mono {θ : ℝ} (hθ : 0 < θ) {μ : Meas ℝ Ω} (hμ : μ.IsProb) {y z : Ω → ℝ}
    (h : ∀ c ∈ μ.support, y c ≤ z c) : overChance θ μ y ≤ overChance θ μ z := by
  rw [← low_le_iff hθ, lowOf_overChance hθ.ne' hμ, lowOf_overChance hθ.ne' hμ]
  exact Meas.expect_mono hμ.1 fun c hc => (low_le_iff hθ).2 (h c hc)

/-- **The metric takes the step over chance last**: it is read off from its values for sure courses.

* `θ`: the exponent over chance
* `L`: the metric

The result is a proposition. -/
def ChanceLast (θ : ℝ) (L : LongMetric) : Prop := ∀ (S : Type) (μ : Prospect S)
  (m : Population (S → ℝ)), L S μ m = overChance θ μ fun c => L S (Meas.pure c) m

/-- first over the humans, then over time: chance comes last.

* `p`: the numbers

The result is `ChanceLast`. -/
theorem htc_last (p : Exps) : ChanceLast p.θ (humansTimeChance p) := fun _ μ _ =>
  congrArg (overChance p.θ μ) (funext fun c => (overChance_sure p.θ_pos.ne' c _).symm)

/-- first over time, then over the humans: chance comes last.

* `p`: the numbers

The result is `ChanceLast`. -/
theorem thc_last (p : Exps) : ChanceLast p.θ (timeHumansChance p) := fun _ μ m =>
  congrArg (overChance p.θ μ) (funext fun c => (overChance_sure p.θ_pos.ne' c fun c =>
    overHumans p.ξ (m.map fun q => (q.1, overTime p.η p.r p.κ q.2 c))).symm)

/-! ### Renaming the situations -/

/-- a course whose situations are read through a function.

* `S`, `T`: the old and the new situations (implicit)
* `f`: the function
* the last argument: the course

The result is a course with the same times. -/
def Course.map (f : S → T) : Course S → Course T
  | .stay s => .stay (f s)
  | .move d s c => .move d (f s) (c.map f)

/-- the total along a course that is read through a function.

* `S`, `T`: the situations, the situations that are read (implicit)
* `r`, `κ`: the rate and the unit (implicit)
* `f`, `y`, `c`: the function, the numbers and the course

The result is the total of `y ∘ f`. -/
theorem total_map {r κ : ℝ} (f : S → T) (y : T → ℝ) (c : Course S) :
    (c.map f).total r κ y = c.total r κ fun s => y (f s) := by
  induction c with
  | stay s => rfl
  | move d s c ih => simp only [Course.map, Course.total, ih]

/-- the times stay.

* `S`, `T`: the situations, the situations that are read (implicit)
* `f`, `c`: the function and the course (implicit)

The result: no time of `c.map f` is negative exactly if none of `c` is. -/
theorem ok_map {f : S → T} {c : Course S} : (c.map f).Ok ↔ c.Ok := by
  induction c with
  | stay s => exact Iff.rfl
  | move d s c ih => exact and_congr Iff.rfl ih

/-- a prospect whose situations are read through a function.

* `S`, `T`: the situations, the situations that are read (implicit)
* `f`: the function
* `μ`: the prospect

The result is a prospect on the new situations. -/
noncomputable def relabel (f : S → T) (μ : Prospect S) : Prospect T := Meas.map (Course.map f) μ

/-- a renamed prospect is a prospect.

* `S`, `T`: the situations, the situations that are read (implicit)
* `hμ`: `μ.Ok`
* `f`: the function
* `μ`: the prospect (implicit), `hμ`: a probability law without negative times

The result is `Prospect.Ok`. -/
theorem ok_relabel (f : S → T) {μ : Prospect S} (hμ : μ.Ok) : (relabel f μ).Ok :=
  ⟨hμ.prob.map _, fun c hc => by
    obtain ⟨c', hc', rfl⟩ := exists_of_mem_support_map hc
    exact ok_map.2 (hμ.timed c' hc')⟩

/-- the lives on the new situations, read on the old ones.

* `S`, `T`: the situations, the situations that are read (implicit)
* `f`: the function
* `m`: the population

The result is a population with the same numbers of humans. -/
def pull (f : S → T) (m : Population (T → ℝ)) : Population (S → ℝ) :=
  m.map fun q => (q.1, fun s => q.2 (f s))

/-- **The metric reads the situations only through the lives**: if situations are renamed or
doubled, nothing changes as long as the powers stay.

* `L`: the metric

The result is a proposition. -/
def ReadsStreams (L : LongMetric) : Prop := ∀ (S T : Type) (f : S → T) (μ : Prospect S)
  (m : Population (T → ℝ)), L T (relabel f μ) m = L S μ (pull f m)

/-- one life on renamed situations.

* `S`, `T`: the situations, the situations that are read (implicit)
* `p`, `f`, `μ`, `x`: the numbers, the function, the prospect and the life

The result is the own long-term power of `x ∘ f`. -/
theorem own_relabel (p : Exps) (f : S → T) (μ : Prospect S) (x : T → ℝ) :
    ownPower p (relabel f μ) x = ownPower p μ fun s => x (f s) :=
  (overChance_map _ _ _ _).trans (congrArg (overChance p.θ μ)
    (funext fun c => congrArg (levelL p.η) (total_map f _ c)))

/-- first over the humans: the situations count only through the lives.

* `p`: the numbers

The result is `ReadsStreams`. -/
theorem htc_streams (p : Exps) : ReadsStreams (humansTimeChance p) := fun S T f μ m => by
  refine (own_relabel p f μ fun t => overHumans p.ξ (profile m t)).trans ?_
  refine congrArg (ownPower p μ) (funext fun s => congrArg (overHumans p.ξ) ?_)
  rw [profile, profile, pull, Multiset.map_map]
  rfl

/-- first over time, then over chance: the situations count only through the lives.

* `p`: the numbers

The result is `ReadsStreams`. -/
theorem tch_streams (p : Exps) : ReadsStreams (timeChanceHumans p) := fun S T f μ m => by
  refine congrArg (overHumans p.ξ) ((Multiset.map_congr rfl fun q _ => ?_).trans
    (Multiset.map_map _ _ _).symm)
  exact congrArg (Prod.mk q.1) (own_relabel p f μ q.2)

/-- first over time, then over the humans: the situations count only through the lives.

* `p`: the numbers

The result is `ReadsStreams`. -/
theorem thc_streams (p : Exps) : ReadsStreams (timeHumansChance p) := fun S T f μ m => by
  refine (overChance_map _ _ _ _).trans (congrArg (overChance p.θ μ) (funext fun c => ?_))
  refine congrArg (overHumans p.ξ) ((Multiset.map_congr rfl fun q _ => ?_).trans
    (Multiset.map_map _ _ _).symm)
  exact congrArg (fun z => (q.1, levelL p.η z)) (total_map f _ c)

/-! ### Exchange of two steps -/

/-- expectations and sums over the players change places.

* `Ω`, `X`: the outcomes, what a human can have (implicit)
* `m`: an element of `Lives.Population X`
* `f`: a number for each index and outcome
* `μ`: the law; `m`: the players; `f`: a number for each player's `x` and each outcome

The result is the equality. -/
theorem expect_agg (μ : Meas ℝ Ω) (m : Population X) (f : X → Ω → ℝ) :
    (Meas.expect μ fun c => (m.map fun q => q.1 * f q.2 c).sum) =
      (m.map fun q => q.1 * Meas.expect μ (f q.2)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero, Multiset.sum_zero, expect_const, mul_zero]
  | cons q m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [Meas.expect_add_fun, ih]
    exact congrArg (· + _) (Meas.expect_smul_fun μ q.1 (f q.2))

/-- totals and sums over the players change places.

* `S`, `X`: the situations, what a human can have (implicit)
* `m`: an element of `Lives.Population X`
* `f`: a number for each index and situation
* `r`, `κ`: the rate and the unit (implicit)
* `c`: the course; `m`: the players; `f`: a number for each player's `x` and each situation

The result is the equality. -/
theorem total_agg {r κ : ℝ} (c : Course S) (m : Population X) (f : X → S → ℝ) :
    (c.total r κ fun s => (m.map fun q => q.1 * f q.2 s).sum) =
      (m.map fun q => q.1 * c.total r κ (f q.2)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero, Multiset.sum_zero, total_const, mul_zero]
  | cons q m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [total_add, ih, total_mul]

/-- the step over the humans without the logarithm, for powers that are read off by a function.

* `X`: what a human can have (implicit)
* `hξ`, `hm`: `ξ ≠ 0`; `Pool.Peopled m`
* `ξ`: the exponent (implicit), `hξ`: not 0
* `m`: the players (implicit), `hm`: somebody is there, with positive numbers
* `f`: a power for each player's `x`

The result is `2^(−ξ …) = ∑ ω 2^(−ξ f(x))`. -/
theorem low_humans {ξ : ℝ} (hξ : ξ ≠ 0) {m : Population X} (hm : Peopled m) (f : X → ℝ) :
    lowOf ξ (overHumans ξ (m.map fun q => (q.1, f q.2))) =
      (m.map fun q => q.1 * lowOf ξ (f q.2)).sum := by
  rw [lowOf_overHumans hξ (hm.map f), aggLow, Multiset.map_map]
  rfl

/-- **Chance and humans change places** if their exponents agree.

* `S`: the situations (implicit)
* `h`, `hμ`, `hm`: `p.ξ = p.θ`; `μ.Ok`; `Pool.Peopled m`
* `p`: the numbers (implicit), `h`: `ξ = θ`
* `μ`: the prospect (implicit), `hμ`: a probability law without negative times
* `m`: the population (implicit), `hm`: somebody is there, with positive numbers

The result is that two of the orders agree. -/
theorem tch_eq_thc {p : Exps} (h : p.ξ = p.θ) {μ : Prospect S} (hμ : μ.Ok)
    {m : Population (S → ℝ)} (hm : Peopled m) :
    timeChanceHumans p S μ m = timeHumansChance p S μ m := by
  refine lowOf_inj p.θ_pos.ne' ?_
  rw [timeChanceHumans, timeHumansChance, h, lowOf_overChance p.θ_pos.ne' hμ.prob,
    low_humans p.θ_pos.ne' hm fun x => overChance p.θ μ (overTime p.η p.r p.κ x)]
  rw [Multiset.map_congr rfl fun q _ => congrArg (q.1 * ·)
    (lowOf_overChance p.θ_pos.ne' hμ.prob (overTime p.η p.r p.κ q.2))]
  rw [← expect_agg μ m fun x c => lowOf p.θ (overTime p.η p.r p.κ x c)]
  exact Meas.expect_congr fun c _ =>
    (low_humans p.θ_pos.ne' hm fun x => overTime p.η p.r p.κ x c).symm

/-- **Time and humans change places** if their exponents agree.

* `S`: the situations (implicit)
* `h`, `hμ`, `hm`: `p.ξ = p.η`; `μ.Ok`; `Pool.Peopled m`
* `p`: the numbers (implicit), `h`: `ξ = η`
* `μ`: the prospect (implicit), `hμ`: a probability law without negative times
* `m`: the population (implicit), `hm`: somebody is there, with positive numbers

The result is that two of the orders agree. -/
theorem htc_eq_thc {p : Exps} (h : p.ξ = p.η) {μ : Prospect S} (hμ : μ.Ok)
    {m : Population (S → ℝ)} (hm : Peopled m) :
    humansTimeChance p S μ m = timeHumansChance p S μ m := by
  refine overChance_congr fun c hc => lowOf_inj p.η_pos.ne' ?_
  have hc := hμ.timed c hc
  rw [lowOf_overTime p _ hc, h, low_humans p.η_pos.ne' hm fun x => overTime p.η p.r p.κ x c]
  rw [Multiset.map_congr rfl fun q _ => congrArg (q.1 * ·) (lowOf_overTime p q.2 hc)]
  rw [← total_agg c m fun x s => lowOf p.η (x s)]
  exact congrArg (fun y => Course.total p.r p.κ y c)
    (funext fun s => low_humans p.η_pos.ne' hm fun x => x s)

/-! ### Labelled players -/

/-- **Labelled players**: each player with its number of humans and with what they have.

* `[Fintype H]`: `H` is finite
* `H`: the players (implicit), finitely many
* `X`: what a human can have (implicit)
* `ω`: the numbers of humans
* `x`: what they have

The result is a population. -/
def players [Fintype H] (ω : H → ℝ) (x : H → X) : Population X :=
  Finset.univ.val.map fun h => (ω h, x h)

/-- somebody is there.

* `X`, `H`: what a human can have, the players (implicit)
* `[Fintype H]`, `[Nonempty H]`: `H` is finite; `H` is not empty
* `hω`: `∀ (h : H), 0 < ω h`
* `ω`: the numbers of humans (implicit), `hω`: positive
* `x`: what they have

The result is `Peopled`. -/
theorem players_peopled [Fintype H] [Nonempty H] {ω : H → ℝ} (hω : ∀ h, 0 < ω h) (x : H → X) :
    Peopled (players ω x) :=
  ⟨fun h => Finset.univ_nonempty.ne_empty (Finset.val_eq_zero.1 (Multiset.map_eq_zero.1 h)),
    fun q hq => by
      obtain ⟨h, _, rfl⟩ := Multiset.mem_map.1 hq
      exact hω h⟩

/-- the powers of labelled players in one situation, summed up.

* `S`, `H`: the situations, the players (implicit)
* `[Fintype H]`: `H` is finite
* `ω`: a number for each player
* `x`: a number for each player and situation
* `s`: a situation
* `ξ`: the exponent; `ω`, `x`: the numbers of humans and the lives; `s`: the situation

The result is `∑ ω 2^(−ξ x(s))` over the players. -/
theorem low_players [Fintype H] (ξ : ℝ) (ω : H → ℝ) (x : H → S → ℝ) (s : S) :
    aggLow ξ (profile (players ω x) s) = ∑ h, ω h * lowOf ξ (x h s) := by
  rw [aggLow, profile, players, Multiset.map_map, Multiset.map_map]
  rfl

/-- two players.

* `a`, `b`, `x`, `y`: a number
* `ξ`: the exponent; `a`, `b`: the numbers of humans; `x`, `y`: their powers

The result is `a 2^(−ξ x) + b 2^(−ξ y)`. -/
theorem low_pair (ξ a b x y : ℝ) :
    aggLow ξ {(a, x), (b, y)} = a * lowOf ξ x + b * lowOf ξ y := by
  rw [show ({(a, x), (b, y)} : Population ℝ) = (a, x) ::ₘ {(b, y)} from rfl, aggLow_cons,
    aggLow_singleton]

/-- two players are a population.

* `X`: what a human can have (implicit)
* `ha`, `hb`: `0 < a`; `0 < b`
* `a`, `b`: the numbers of humans (implicit), `ha`, `hb`: positive
* `x`, `y`: what they have

The result is `Peopled`. -/
theorem pair_peopled {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : X) :
    Peopled ({(a, x), (b, y)} : Population X) :=
  ⟨Multiset.cons_ne_zero, posNumbers_cons.2 ⟨ha, fun q hq => by
    rw [Multiset.mem_singleton.1 hq]; exact hb⟩⟩

/-- one player is a population.

* `X`: what a human can have (implicit)
* `ha`: `0 < a`
* `a`: the number of humans (implicit), `ha`: positive
* `x`: what they have

The result is `Peopled`. -/
theorem one_peopled {a : ℝ} (ha : 0 < a) (x : X) : Peopled ({(a, x)} : Population X) :=
  ⟨Multiset.singleton_ne_zero _, fun q hq => by rw [Multiset.mem_singleton.1 hq]; exact ha⟩

end Pool

end SafeAgents

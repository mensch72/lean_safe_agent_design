import Trial.AxiomPool.Stretches

/-!
# The pool of axioms: the future and own rates of discounting (trial, for review)

Axioms on sure courses of events, for every metric of long-term power, with numbers of humans. No
axiom is required. `p` are the numbers of a metric: `ξ` over the humans, `η` over time, `r` the rate
of discounting. The exponent `θ` over chance plays no part here.

**Equity for the future** (`AxiomFutureEquity`): the present gives up power, every later time gains,
and the present stays the stronger. `D` is the longest present stay.

| Which trades count | the metric of the published note, `humansTimeChance` |
|---|---|
| at most the gain is given up | holds exactly if `1/2 ≤ e^(−r D)` |
| every later time gains `δ ≥ 0` bits or more | holds exactly if `1 ≤ e^(−r D) 2^(η δ)` |
| every later time gains anything | fails for `D > 0` |

Both orders that first look at the time of each life meet the first two only under the same
conditions, and fail the third (`OneLife.future_only`). For `ξ = η` they agree with
`humansTimeChance` on sure courses (`LivesFirst.eq_htc`); for `ξ ≠ η` the exact conditions, which
are stricter for `ξ < η` and for trades in which at most the gain is given up, are in
`FutureLives.lean`.

**Rates of discounting of one's own** (`AxiomPrefixRates`): a metric that uses one rate for all
meets the axiom whatever the own rates are, if it ignores a common first stay (`oneRate_prefix`);
so does the metric of the published note. A metric that uses the own rates over the time of each
life meets it exactly if `ξ = η` and all own rates are the same (`ownRates_iff`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. For review: the
axioms, `oneRate` and `ownRates`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births

namespace Pool

variable {S : Type} {L : LongMetric}

/-! ### Equity for the future -/

/-- **Equity for the future**: the present stay is not weaker than every later time, also after some
power is given up now and every later time gains; then the trade does not make the course worse.
Reading: the present stay is not longer than `D`; which trades count is given by `fair`; the later
time has one power for ever; and the power at a time is the value if its situation lasted for ever.

* `D`: the longest present stay
* `fair`: which trades count, by the bits given up now and the bits gained at every later time
* `L`: the metric

In the statement the present stay is `s` before the trade and `s'` after it, and the later situation
is `u` before and `u'` after. The result is a proposition; with "at most the gain is given up" it
excludes the metric of the published note if `e^(−r D) < 1/2`. -/
def AxiomFutureEquity (D : ℝ) (fair : ℝ → ℝ → Prop) (L : LongMetric) : Prop :=
  ∀ (S : Type) (m : Population (S → ℝ)) (d : ℝ) (s s' u u' : S), Peopled m → 0 ≤ d → d ≤ D →
  L S (Meas.pure (.stay u)) m ≤ L S (Meas.pure (.stay u')) m →
  L S (Meas.pure (.stay u')) m ≤ L S (Meas.pure (.stay s')) m →
  fair (L S (Meas.pure (.stay s)) m - L S (Meas.pure (.stay s')) m)
    (L S (Meas.pure (.stay u')) m - L S (Meas.pure (.stay u)) m) →
  L S (Meas.pure (.move d s (.stay u))) m ≤ L S (Meas.pure (.move d s' (.stay u'))) m

/-- a present stay and one later situation, first over the humans.

* `S`: the situations (implicit)
* `d`: a number (implicit)
* `hd`: `0 ≤ d`
* `p`, `m`: the numbers and the population; `d`, `hd`: the duration (implicit), not negative
* `s`, `u`: the present and the later situation

The result: without the logarithm, the value is a weighted mean of the values of the two
situations. -/
theorem htc_stays (p : Exps) (m : Population (S → ℝ)) {d : ℝ} (hd : 0 ≤ d) (s u : S) :
    lowOf p.η (humansTimeChance p S (Meas.pure (.move d s (.stay u))) m) =
      (1 - expFactor p.r d) * lowOf p.η (humansTimeChance p S (Meas.pure (.stay s)) m) +
        expFactor p.r d * lowOf p.η (humansTimeChance p S (Meas.pure (.stay u)) m) := by
  rw [low_htc p m (c := .move d s (.stay u)) ⟨hd, trivial⟩, low_htc p m (c := .stay s) trivial,
    low_htc p m (c := .stay u) trivial]
  simp only [Course.total]
  ring

/-- the axiom on the future for one human, in numbers.

* `L`: a long-term power metric (implicit)
* `D`: the longest present stay (implicit)
* `hL`, `hD`, `ha`, `ha'`: `Pool.OneLife p L`; `0 ≤ D`; `0 < a`; `0 < a'`
* `h1`, `h2`: `a' ≤ b'`; `b' ≤ b`
* `p`: the numbers (implicit); `hL`: `OneLife`; `D`, `hD`: the duration (implicit), not negative
* `fair`, `h`: the trades that count (implicit), and the axiom
* `a`, `a'`, `b`, `b'`: `2^(−η x)` for the present and the later power `x`, before and after the
  trade (implicit), with `ha` to `h2`: they are positive, and the present is not weaker
* `hf`: the trade counts

The result is the inequality of the two weighted means. -/
theorem OneLife.future {p : Exps} (hL : OneLife p L) {D : ℝ} (hD : 0 ≤ D) {fair : ℝ → ℝ → Prop}
    (h : AxiomFutureEquity D fair L) {a a' b b' : ℝ} (ha : 0 < a) (ha' : 0 < a') (h1 : a' ≤ b')
    (h2 : b' ≤ b) (hf : fair (levelL p.η a - levelL p.η a') (levelL p.η b' - levelL p.η b)) :
    (1 - expFactor p.r D) * a' + expFactor p.r D * b' ≤
      (1 - expFactor p.r D) * a + expFactor p.r D * b := by
  have hb' := ha'.trans_le h1
  have hb := hb'.trans_le h2
  have hκ := p.κ_pos
  obtain ⟨x, e1, e2, e3, e4⟩ : ∃ x : Spot → ℝ, p.κ * lowOf p.η (x .start) = a ∧
      p.κ * lowOf p.η (x .mid) = a' ∧ p.κ * lowOf p.η (x (.fin true)) = b ∧
      p.κ * lowOf p.η (x (.fin false)) = b' := by
    have k : ∀ n, 0 < n → p.κ * lowOf p.η (levelL p.η (n / p.κ)) = n := fun n hn => by
      rw [lowOf_levelL p.η_pos.ne' (div_pos hn hκ), mul_div_cancel₀ _ hκ.ne']
    exact ⟨fun s => match s with
      | .start => levelL p.η (a / p.κ)
      | .mid => levelL p.η (a' / p.κ)
      | .fin true => levelL p.η (b / p.κ)
      | .fin false => levelL p.η (b' / p.κ), k a ha, k a' ha', k b hb, k b' hb'⟩
  have v : ∀ s, L Spot (Meas.pure (.stay s)) {(1, x)} =
      levelL p.η (p.κ * lowOf p.η (x s)) := fun s => hL Spot (.stay s) x
  have v1 := v .start
  have v2 := v .mid
  have v3 := v (.fin true)
  have v4 := v (.fin false)
  rw [e1] at v1
  rw [e2] at v2
  rw [e3] at v3
  rw [e4] at v4
  have k := h Spot {(1, x)} D .start .mid (.fin true) (.fin false) (one_peopled one_pos x) hD le_rfl
  rw [v1, v2, v3, v4] at k
  have k := k ((levelL_le_iff p.η_pos hb hb').2 h2) ((levelL_le_iff p.η_pos hb' ha').2 h1) hf
  have o : ∀ s u : Spot, (Course.move D s (.stay u)).Ok := fun _ _ => ⟨hD, trivial⟩
  rw [hL, hL, ← low_le_iff p.η_pos, lowOf_overTime p x (o _ _), lowOf_overTime p x (o _ _)] at k
  simp only [Course.total] at k
  rw [e3, e4] at k
  linear_combination k + (1 - expFactor p.r D) * e1 - (1 - expFactor p.r D) * e2

/-- **When no order can meet the axioms on the future.** For one human all three orders agree, and
the axiom needs a present stay that is short enough.

* `L`: a long-term power metric (implicit)
* `hL`: `Pool.OneLife p L`
* `p`: the numbers (implicit); `hL`: `OneLife`, which holds for all three orders
* `D`, `hD`: the longest present stay (implicit), not negative

The result: with "at most the gain is given up" the axiom needs `1/2 ≤ e^(−r D)`; with a gain of `δ`
bits or more, for `δ ≥ 0`, it needs `1 ≤ e^(−r D) 2^(η δ)`; with any gain it fails for `D > 0`. -/
theorem OneLife.future_only {p : Exps} (hL : OneLife p L) {D : ℝ} (hD : 0 ≤ D) :
    (AxiomFutureEquity D (· ≤ ·) L → 1 / 2 ≤ expFactor p.r D) ∧
    (∀ δ : ℝ, 0 ≤ δ → AxiomFutureEquity D (fun _ g => δ ≤ g) L →
      1 ≤ expFactor p.r D * (2 : ℝ) ^ (p.η * δ)) ∧
    (0 < D → ¬ AxiomFutureEquity D (fun _ g => 0 < g) L) := by
  have w0 : 0 < expFactor p.r D := Real.exp_pos _
  have w1 := expFactor_le_one p.r_pos.le hD
  have hη := p.η_pos
  have l1 : levelL p.η 1 = 0 := by
    have := levelL_mul p.η one_pos one_pos
    rw [mul_one] at this
    linarith
  refine ⟨fun h => not_lt.1 fun hw => ?_, fun δ hδ h => not_lt.1 fun hw => ?_, fun hD' h => ?_⟩
  · have u0 : 0 < 1 - expFactor p.r D := by linarith
    obtain ⟨t, ht⟩ : ∃ t, t = 1 / (2 * (1 - expFactor p.r D)) := ⟨_, rfl⟩
    have t0 : 0 < t := by rw [ht]; positivity
    have t2 : (1 - expFactor p.r D) * t = 1 / 2 := by rw [ht]; field_simp
    have t1 : t < 1 := lt_of_not_ge fun h' => by nlinarith
    have k := hL.future hD h (mul_pos t0 t0) t0 le_rfl t1.le (by
      rw [levelL_mul p.η t0 t0, l1]
      linarith)
    nlinarith [mul_pos (sub_pos.2 hw) (sub_pos.2 hw)]
  · have eT : lowOf p.η (-δ) = (2 : ℝ) ^ (p.η * δ) := by
      rw [lowOf]
      congr 1
      ring
    rw [← eT] at hw
    have T1 : 1 ≤ lowOf p.η (-δ) := by
      rw [eT]
      exact Real.one_le_rpow one_le_two (mul_nonneg hη.le hδ)
    have k := hL.future hD h (half_pos (sub_pos.2 hw)) one_pos le_rfl T1 (by
      rw [levelL_lowOf hη.ne', l1]
      linarith)
    have := mul_nonneg w0.le (half_pos (sub_pos.2 hw)).le
    linarith
  · have w2 : expFactor p.r D < 1 := by
      rw [expFactor, ← Real.exp_zero]
      exact Real.exp_lt_exp.2 (by have := mul_pos p.r_pos hD'; linarith)
    obtain ⟨t, ht⟩ : ∃ t, t = (1 + 1 / expFactor p.r D) / 2 := ⟨_, rfl⟩
    have t2 : expFactor p.r D * t = (expFactor p.r D + 1) / 2 := by rw [ht]; field_simp
    have t1 : 1 < t := lt_of_not_ge fun h' => by nlinarith
    have k := hL.future hD h (div_pos (sub_pos.2 w2) four_pos) one_pos le_rfl t1.le (by
      rw [l1]
      have := lt_of_not_ge fun h' => t1.not_ge ((levelL_le_iff hη one_pos (one_pos.trans t1)).1 h')
      linarith)
    nlinarith [mul_pos w0 (sub_pos.2 w2)]

/-- **The metric of the published note, and `humansTimeChance` with any `θ`, and equity for the
future**: the bounds are exact.

* `D`: the longest present stay (implicit)
* `hD`: `0 ≤ D`
* `p`: the numbers; `D`, `hD`: the longest present stay (implicit), not negative

The result: with "at most the gain is given up" the axiom holds exactly if `1/2 ≤ e^(−r D)`; with a
gain of `δ` bits or more, for `δ ≥ 0`, exactly if `1 ≤ e^(−r D) 2^(η δ)`. -/
theorem htc_future_iff (p : Exps) {D : ℝ} (hD : 0 ≤ D) :
    (AxiomFutureEquity D (· ≤ ·) (humansTimeChance p) ↔ 1 / 2 ≤ expFactor p.r D) ∧
    (∀ δ : ℝ, 0 ≤ δ → (AxiomFutureEquity D (fun _ g => δ ≤ g) (humansTimeChance p) ↔
      1 ≤ expFactor p.r D * (2 : ℝ) ^ (p.η * δ))) := by
  have o := (oneLife p).1.future_only hD
  have hη := p.η_pos
  have mono : ∀ d, d ≤ D → expFactor p.r D ≤ expFactor p.r d := fun d h =>
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h p.r_pos.le))
  refine ⟨⟨o.1, fun h S m d s s' u u' _ h0 hd h1 h2 h3 => ?_⟩, fun δ hδ => ⟨o.2.1 δ hδ,
    fun h S m d s s' u u' _ h0 hd h1 h2 h3 => ?_⟩⟩
  all_goals
    beta_reduce at h3
    rw [← low_le_iff hη, htc_stays p m h0, htc_stays p m h0]
    have w := mono d hd
    have w1 := expFactor_le_one p.r_pos.le h0
    have b1 := (low_le_iff hη).2 h1
    have b2 := (low_le_iff hη).2 h2
    have a0 := lowOf_pos p.η (humansTimeChance p S (Meas.pure (.stay s)) m)
    have a1 := lowOf_pos p.η (humansTimeChance p S (Meas.pure (.stay s')) m)
  · have k := (low_le_iff hη (x := humansTimeChance p S (Meas.pure (.stay s)) m +
      humansTimeChance p S (Meas.pure (.stay u)) m)
      (y := humansTimeChance p S (Meas.pure (.stay s')) m +
        humansTimeChance p S (Meas.pure (.stay u')) m)).2 (by linarith)
    rw [lowOf_add, lowOf_add] at k
    generalize lowOf p.η (humansTimeChance p S (Meas.pure (.stay s)) m) = a at *
    generalize lowOf p.η (humansTimeChance p S (Meas.pure (.stay s')) m) = a' at *
    generalize lowOf p.η (humansTimeChance p S (Meas.pure (.stay u)) m) = b at *
    generalize lowOf p.η (humansTimeChance p S (Meas.pure (.stay u')) m) = b' at *
    have hb : 0 < b := a1.trans_le (b2.trans b1)
    have g : a' - a ≤ b - b' := by
      refine le_of_mul_le_mul_left ?_ hb
      nlinarith [mul_nonneg (sub_nonneg.2 (b2.trans b1)) (sub_nonneg.2 b1)]
    nlinarith [mul_nonneg (sub_nonneg.2 w1) (sub_nonneg.2 g),
      mul_nonneg (sub_nonneg.2 (h.trans w)) (sub_nonneg.2 b1)]
  · have k := (low_le_iff hη (x := humansTimeChance p S (Meas.pure (.stay u)) m)
      (y := humansTimeChance p S (Meas.pure (.stay u')) m + -δ)).2 (by linarith)
    rw [lowOf_add, show lowOf p.η (-δ) = (2 : ℝ) ^ (p.η * δ) by rw [lowOf]; congr 1; ring] at k
    have T0 : 0 < (2 : ℝ) ^ (p.η * δ) := Real.rpow_pos_of_pos two_pos _
    generalize (2 : ℝ) ^ (p.η * δ) = T at *
    generalize lowOf p.η (humansTimeChance p S (Meas.pure (.stay s)) m) = a at *
    generalize lowOf p.η (humansTimeChance p S (Meas.pure (.stay s')) m) = a' at *
    generalize lowOf p.η (humansTimeChance p S (Meas.pure (.stay u)) m) = b at *
    generalize lowOf p.η (humansTimeChance p S (Meas.pure (.stay u')) m) = b' at *
    have hw : 0 < expFactor p.r d := Real.exp_pos _
    have g1 : b' ≤ expFactor p.r d * (b' * T) := by
      have := mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right w T0.le))
        (a1.trans_le b2).le
      linarith
    have g2 := mul_le_mul_of_nonneg_left k hw.le
    nlinarith [mul_nonneg (sub_nonneg.2 w1) a0.le,
      mul_nonneg (sub_nonneg.2 w1) (sub_nonneg.2 b2)]

/-! ### Rates of discounting of one's own -/

/-- **A metric for lives with a rate of one's own**: for every prospect and every population of
players with a number of humans, a rate of discounting and a life, a number in bits. -/
abbrev RatedMetric : Type 1 := ∀ S : Type, Prospect S → Population (ℝ × (S → ℝ)) → ℝ

/-- **A common first stay does not matter, also if the humans discount at different rates.**

* `R`: the rates that occur
* `K`: the metric

The result is a proposition; it excludes `ownRates` if two rates occur. -/
def AxiomPrefixRates (R : Set ℝ) (K : RatedMetric) : Prop := ∀ (S : Type)
  (m : Population (ℝ × (S → ℝ))) (d : ℝ) (s : S) (c c' : Course S), Peopled m →
  (∀ q ∈ m, q.2.1 ∈ R) → 0 ≤ d → c.Ok → c'.Ok →
  (K S (Meas.pure (.move d s c)) m ≤ K S (Meas.pure (.move d s c')) m ↔
    K S (Meas.pure c) m ≤ K S (Meas.pure c') m)

/-- a metric that uses one rate for all, and not the own rates.

* `L`: the metric without own rates

The result is a metric for lives with own rates. -/
def oneRate (L : LongMetric) : RatedMetric := fun S μ m => L S μ (m.map fun q => (q.1, q.2.2))

/-- the order time, chance, humans in which each life is discounted at its own rate.

* `p`: the numbers; its rate is not used

The result is a metric for lives with own rates. -/
noncomputable def ownRates (p : Exps) : RatedMetric := fun _ μ m =>
  overHumans p.ξ (m.map fun q => (q.1, overChance p.θ μ (overTime p.η q.2.1 p.κ q.2.2)))

/-- **One rate for all**: whatever the own rates are, a common first stay does not matter if it does
not matter without them. So the metric of the published note meets the axiom for every set of rates
(`htc_prefix_times`).

* `L`: a long-term power metric (implicit)
* `R`: the rates that occur
* `hL`: `AxiomPrefix L`; `R`: the rates that occur

The result is the axiom. -/
theorem oneRate_prefix (hL : AxiomPrefix L) (R : Set ℝ) : AxiomPrefixRates R (oneRate L) :=
  fun S _ d s c c' hm _ => hL S _ d s c c' (hm.map fun q : ℝ × (S → ℝ) => q.2)

/-- the numbers with another rate.

* `r`: a number
* `hr`: `0 < r`
* `p`: the numbers; `r`, `hr`: the new rate, positive

The result is the numbers with this rate. -/
def Exps.withRate (p : Exps) (r : ℝ) (hr : 0 < r) : Exps := { p with r := r, r_pos := hr }

/-- **Own rates over the time of each life: a common first stay does not matter exactly if `ξ = η`
and all humans discount at the same rate.**

* `p`: the numbers
* `R`, `hR`, `hne`: the rates that occur (implicit): positive, and at least one

The result is the equivalence. -/
theorem ownRates_iff (p : Exps) {R : Set ℝ} (hR : ∀ r ∈ R, 0 < r) (hne : R.Nonempty) :
    AxiomPrefixRates R (ownRates p) ↔ p.ξ = p.η ∧ R.Subsingleton := by
  have back : ∀ (r : ℝ) (hr : 0 < r) (S : Type) (μ : Prospect S) (m : Population (S → ℝ)),
      ownRates p S μ (m.map fun q => (q.1, (r, q.2))) = timeChanceHumans (p.withRate r hr) S μ m :=
    fun r hr S μ m => by
      rw [ownRates, Multiset.map_map]
      rfl
  refine ⟨fun h => ?_, fun h S m d s c c' hm hmR hd hc hc' => ?_⟩
  · have h1 : p.ξ = p.η := by
      obtain ⟨r, hr⟩ := hne
      refine (livesFirst (p.withRate r (hR r hr))).1.prefix_times_iff.1.1
        fun S m d s c c' hm hd hc hc' => ?_
      rw [← back, ← back, ← back, ← back]
      refine h S _ d s c c' (hm.map fun x : S → ℝ => (r, x)) (fun q hq => ?_) hd hc hc'
      obtain ⟨q', _, rfl⟩ := Multiset.mem_map.1 hq
      exact hr
    refine ⟨h1, fun r hr r' hr' => ?_⟩
    have hη := p.η_pos.ne'
    let x : Spot → ℝ := twoStage p 1 1
    let y : Spot → ℝ := twoStage p 1 2
    have x1 : lowOf p.η (x .start) = 1 := lowOf_levelL hη one_pos
    have y1 : lowOf p.η (y .start) = 1 := lowOf_levelL hη one_pos
    have x2 : lowOf p.η (x (.fin true)) = 1 := lowOf_levelL hη one_pos
    have y2 : lowOf p.η (y (.fin true)) = 2 := lowOf_levelL hη two_pos
    have x3 : lowOf p.η (x (.fin false)) = 2 := by
      rw [show x (.fin false) = levelL p.η (3 - 1) from rfl, lowOf_levelL hη (by norm_num)]
      norm_num
    have y3 : lowOf p.η (y (.fin false)) = 1 := by
      rw [show y (.fin false) = levelL p.η (3 - 2) from rfl, lowOf_levelL hη (by norm_num)]
      norm_num
    have low : ∀ c : Course Spot, c.Ok → lowOf p.ξ (ownRates p Spot (Meas.pure c)
        {(1, (r, x)), (1, (r', y))}) = (c.total r p.κ fun s => lowOf p.η (x s)) +
          c.total r' p.κ fun s => lowOf p.η (y s) := fun c hc => by
      show lowOf p.ξ (overHumans p.ξ {(1, overChance p.θ (Meas.pure c) (overTime p.η r p.κ x)),
        (1, overChance p.θ (Meas.pure c) (overTime p.η r' p.κ y))}) = _
      rw [lowOf_overHumans p.ξ_pos.ne' (pair_peopled one_pos one_pos _ _), low_pair, one_mul,
        one_mul, overChance_sure p.θ_pos.ne', overChance_sure p.θ_pos.ne', h1]
      exact congrArg₂ (· + ·) (lowOf_overTime (p.withRate r (hR r hr)) x hc)
        (lowOf_overTime (p.withRate r' (hR r' hr')) y hc)
    have hP := pair_peopled one_pos one_pos (r, x) (r', y)
    have hm : ∀ q ∈ ({(1, (r, x)), (1, (r', y))} : Population (ℝ × (Spot → ℝ))), q.2.1 ∈ R := by
      intro q hq
      rcases Multiset.mem_cons.1 hq with rfl | hq
      · exact hr
      · rw [Multiset.mem_singleton.1 hq]
        exact hr'
    have o0 : ∀ s : Spot, (Course.stay s).Ok := fun _ => trivial
    have o1 : ∀ s : Spot, (Course.move 1 .start (.stay s)).Ok := fun _ => ⟨zero_le_one, trivial⟩
    have k := fun b b' => h Spot _ 1 .start (.stay (.fin b)) (.stay (.fin b')) hP hm zero_le_one
      (o0 _) (o0 _)
    have e : ownRates p Spot (Meas.pure (.stay (.fin true))) {(1, (r, x)), (1, (r', y))} =
        ownRates p Spot (Meas.pure (.stay (.fin false))) {(1, (r, x)), (1, (r', y))} := by
      refine lowOf_inj p.ξ_pos.ne' ?_
      rw [low _ (o0 _), low _ (o0 _)]
      simp only [Course.total, x2, x3, y2, y3]
      ring
    have e' := congrArg (lowOf p.ξ) (le_antisymm ((k _ _).2 e.le) ((k _ _).2 e.ge))
    rw [low _ (o1 _), low _ (o1 _)] at e'
    simp only [Course.total, x1, x2, x3, y1, y2, y3] at e'
    have e2 : expFactor r 1 = expFactor r' 1 := by
      refine mul_left_cancel₀ p.κ_pos.ne' ?_
      linear_combination -e'
    have := Real.exp_injective e2
    linarith
  · obtain ⟨r, hr⟩ := hne
    have e : ∀ c : Course S, ownRates p S (Meas.pure c) m =
        timeChanceHumans (p.withRate r (hR r hr)) S (Meas.pure c)
          (m.map fun q => (q.1, q.2.2)) := fun c => by
      rw [← back, Multiset.map_map]
      refine congrArg (ownRates p S (Meas.pure c)) (Eq.trans (Multiset.map_id m).symm
        (Multiset.map_congr rfl fun q hq => ?_))
      show q = (q.1, (r, q.2.2))
      rw [← h.2 (hmR q hq) hr]
    rw [e, e, e, e]
    exact (livesFirst (p.withRate r (hR r hr))).1.prefix_times_iff.1.2 h.1 S _ d s c c'
      (hm.map fun q : ℝ × (S → ℝ) => q.2) hd hc hc'

end Pool

end SafeAgents

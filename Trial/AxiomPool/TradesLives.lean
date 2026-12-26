import Trial.AxiomPool.Trades

/-!
# Trades, for the orders that go through the lives (trial, for review)

The verdicts of `timeHumansChance` and `timeChanceHumans` on the axioms of `Trades.lean`. Without
chance both go through the lives: first the long-term power of each life, then the step over the
humans (`LivesSure`). So what counts is **whose life becomes the worse one**, not who made the
trade.

* From equal lives the cross trade leaves the two lives further apart than the own trade. For `ξ >
  η` this is worse (`LivesSure.cross_lt`), for `ξ < η` better (`LivesSure.lt_cross`), for `ξ = η`
  the same (`LivesSure.trade_eq`).
* From unequal lives it can turn: if the traders have the worse life also after their gain, then for
  `ξ > η` the cross trade is the better one. Hence `AxiomCrossNeverBetter` needs `ξ = η`.

The verdicts of `timeChanceHumans` in the case `ξ = η ≠ θ`, where only chance can make a difference,
are in `TradesChance.lean`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Technical definition:
`lowTotal`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births

namespace Pool

variable {S : Type}

/-! ### Two groups change their lives -/

/-- the discounted powerlessness of a life on a course.

* `S`: the situations (implicit)
* `p`: the numbers
* `c`: the course
* `x`: the life

The result is the total of `2^(−η x)`; a human's own long-term power is `−(1/η) log₂` of it. -/
noncomputable def lowTotal (p : Exps) (c : Course S) (x : S → ℝ) : ℝ :=
  c.total p.r p.κ fun s => lowOf p.η (x s)

/-- two groups of the same size change their lives: how a metric that goes through the lives
compares.

* `S`: the situations (implicit)
* `hc`, `hω`, `hm`: `c.Ok`; `0 < ω`; `Lives.PosNumbers m`
* `p`, `L`: the numbers and the metric (implicit)
* `h`: without chance it goes through the lives
* `c`: the course (implicit), `hc`: no time is negative
* `ω`: the number of humans in each group (implicit), `hω`: positive
* `m`: the others (implicit), `hm`: positive numbers
* `u`, `v`: the lives of the two groups before
* `u'`, `v'`: their lives afterwards

The result: the change is an improvement exactly if the sum of the two totals, each to the power
`ξ/η`, falls. -/
theorem LivesSure.pair_lt {p : Exps} {L : LongMetric} (h : LivesSure p L) {c : Course S}
    (hc : c.Ok) {ω : ℝ} (hω : 0 < ω) {m : Population (S → ℝ)} (hm : PosNumbers m)
    (u v u' v' : S → ℝ) :
    L S (Meas.pure c) ((ω, u) ::ₘ (ω, v) ::ₘ m) < L S (Meas.pure c) ((ω, u') ::ₘ (ω, v') ::ₘ m) ↔
      lowTotal p c u' ^ (p.ξ / p.η) + lowTotal p c v' ^ (p.ξ / p.η) <
        lowTotal p c u ^ (p.ξ / p.η) + lowTotal p c v ^ (p.ξ / p.η) := by
  have e : ∀ z : S → ℝ, lowOf p.ξ (overTime p.η p.r p.κ z c) = lowTotal p c z ^ (p.ξ / p.η) :=
    fun z => lowOf_levelL_rpow p.ξ p.η (time_pos p z hc)
  rw [h.lt hc (peopled_cons hω u (peopled_cons hω v hm).pos)
    (peopled_cons hω u' (peopled_cons hω v' hm).pos), Multiset.map_cons, Multiset.map_cons,
    Multiset.map_cons, Multiset.map_cons, aggLow_cons, aggLow_cons, aggLow_cons, aggLow_cons,
    ← add_assoc, ← add_assoc, add_lt_add_iff_right, ← mul_add, ← mul_add,
    mul_lt_mul_iff_right₀ hω, e, e, e, e]

/-- the totals of the lives in a trade from equal lives.

* `S`: the situations (implicit)
* `hc`, `he`: `c.Ok`; `T.x = T.y`
* `p`: the numbers
* `c`: the course (implicit), `hc`: no time is negative
* `T`: the trade, `he`: without it both groups have the same life

The result: among the four totals of `cross` and `own`, the traders of `cross` have the smallest,
and the two versions have the same sum. -/
theorem Trade.totals (p : Exps) {c : Course S} (hc : c.Ok) (T : Trade (Meas.pure c))
    (he : T.x = T.y) :
    lowTotal p c (fun s => T.x s + T.gain s) <
        lowTotal p c (fun s => T.x s + T.gain s - T.loss s) ∧
      lowTotal p c (fun s => T.x s + T.gain s) < lowTotal p c T.y ∧
      lowTotal p c (fun s => T.x s + T.gain s) + lowTotal p c (fun s => T.y s - T.loss s) =
        lowTotal p c (fun s => T.x s + T.gain s - T.loss s) + lowTotal p c T.y := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨s, ⟨c', hc', hs⟩, hl⟩ := T.loss_met
    rw [eq_of_mem_support_pure hc'] at hs
    exact total_lt p.r_pos p.κ_pos hc
      (fun s => (lowOf_le p.η_pos).2 (sub_le_self _ (T.loss_nonneg s))) hs
      ((lowOf_lt_iff p.η_pos).2 (sub_lt_self _ hl))
  · obtain ⟨d, c', hd, e, -⟩ := T.first c (Finsupp.mem_support_iff.2 (by simp [Meas.pure]))
    have hs : c.Spends T.now := (congrArg (Course.Spends T.now) e).mpr (Or.inl ⟨rfl, hd⟩)
    refine total_lt p.r_pos p.κ_pos hc (fun s => (lowOf_le p.η_pos).2 ?_) hs
      ((lowOf_lt_iff p.η_pos).2 ?_)
    · rw [← he]
      by_cases h : s = T.now
      · rw [h]; exact le_add_of_nonneg_right T.gain_now.le
      · show T.x s ≤ T.x s + T.gain s
        rw [T.gain_later s h, add_zero]
    · rw [← he]; exact lt_add_of_pos_right _ T.gain_now
  · rw [lowTotal, lowTotal, lowTotal, lowTotal, ← total_add, ← total_add]
    refine total_congr fun s _ => ?_
    by_cases h : s = T.now
    · rw [h, T.loss_now, sub_zero, sub_zero]
    · rw [T.gain_later s h, ← he, add_zero, add_comm]

/-- **Through the lives, for `ξ > η`, the version against others is worse**, from equal lives.

* `S`: the situations (implicit)
* `hc`, `he`: `c.Ok`; `T.x = T.y`
* `p`, `L`: the numbers and the metric (implicit)
* `h`: without chance it goes through the lives
* `hlt`: the exponent over the humans is above that over time
* `c`: the course (implicit), `hc`: no time is negative
* `T`: the trade, `he`: without it both groups have the same life

The result is `L(cross) < L(own)`. -/
theorem LivesSure.cross_lt {p : Exps} {L : LongMetric} (h : LivesSure p L) (hlt : p.η < p.ξ)
    {c : Course S} (hc : c.Ok) (T : Trade (Meas.pure c)) (he : T.x = T.y) :
    L S (Meas.pure c) T.cross < L S (Meas.pure c) T.own := by
  obtain ⟨h1, h2, h3⟩ := T.totals p hc he
  exact (h.pair_lt hc T.ω_pos T.rest_pos _ _ _ _).2 (spread_lt
    (strictConvexOn_rpow ((one_lt_div p.η_pos).2 hlt)) (time_pos p _ hc).le h1 h2 h3)

/-- **Through the lives, for `ξ < η`, the version against others is better**, from equal lives.

* `S`: the situations (implicit)
* `p`, `L`, `h`, `c`, `hc`, `T`, `he`: as in `LivesSure.cross_lt`
* `hlt`: the exponent over the humans is below that over time

The result is `L(own) < L(cross)`. -/
theorem LivesSure.lt_cross {p : Exps} {L : LongMetric} (h : LivesSure p L) (hlt : p.ξ < p.η)
    {c : Course S} (hc : c.Ok) (T : Trade (Meas.pure c)) (he : T.x = T.y) :
    L S (Meas.pure c) T.own < L S (Meas.pure c) T.cross := by
  obtain ⟨h1, h2, h3⟩ := T.totals p hc he
  have h4 := spread_lt (Real.strictConcaveOn_rpow (div_pos p.ξ_pos p.η_pos)
    ((div_lt_one p.η_pos).2 hlt)).neg (time_pos p _ hc).le h1 h2 h3
  refine (h.pair_lt hc T.ω_pos T.rest_pos _ _ _ _).2 ?_
  simp only [Pi.neg_apply] at h4
  unfold lowTotal at h4 ⊢
  linarith

/-- through the lives, for `ξ = η`, the two versions have the same value.

* `S`: the situations (implicit)
* `hT`: `T.Level`
* `p`, `L`, `h`, `c`, `hc`: as in `LivesSure.cross_lt`
* `e`: the exponents over humans and over time agree
* `T`: the trade, `hT`: without it the two groups have the same later power

The result is `L(own) = L(cross)`. -/
theorem LivesSure.trade_eq {p : Exps} {L : LongMetric} (h : LivesSure p L) (e : p.ξ = p.η)
    {c : Course S} (hc : c.Ok) (T : Trade (Meas.pure c)) (hT : T.Level) :
    L S (Meas.pure c) T.own = L S (Meas.pure c) T.cross := by
  rw [h S c _ hc T.own_peopled, h S c _ hc T.cross_peopled,
    ← htc_livesSure e S c _ hc T.own_peopled, ← htc_livesSure e S c _ hc T.cross_peopled]
  exact (htc_moments p).trade (pure_ok hc) T hT

/-- **Through the lives, the sign of `ξ − η` decides each trade from equal lives**: strict form.

* `S`: the situations (implicit)
* `p`, `L`, `h`, `c`, `hc`, `T`, `he`: as in `LivesSure.cross_lt`

The result: the version against others is worse exactly for `ξ > η`. -/
theorem LivesSure.cross_lt_iff {p : Exps} {L : LongMetric} (h : LivesSure p L) {c : Course S}
    (hc : c.Ok) (T : Trade (Meas.pure c)) (he : T.x = T.y) :
    L S (Meas.pure c) T.cross < L S (Meas.pure c) T.own ↔ p.η < p.ξ := by
  refine ⟨fun h1 => ?_, fun hlt => h.cross_lt hlt hc T he⟩
  rcases lt_trichotomy p.ξ p.η with h2 | h2 | h2
  · exact absurd h1 (h.lt_cross h2 hc T he).asymm
  · exact absurd (h.trade_eq h2 hc T fun s _ => congrFun he s) h1.ne'
  · exact h2

/-- the weak form of `LivesSure.cross_lt_iff`.

* `S`: the situations (implicit)
* `p`, `L`, `h`, `c`, `hc`, `T`, `he`: as in `LivesSure.cross_lt`

The result: the version against others is not better exactly for `ξ ≥ η`. -/
theorem LivesSure.cross_le_iff {p : Exps} {L : LongMetric} (h : LivesSure p L) {c : Course S}
    (hc : c.Ok) (T : Trade (Meas.pure c)) (he : T.x = T.y) :
    L S (Meas.pure c) T.cross ≤ L S (Meas.pure c) T.own ↔ p.η ≤ p.ξ := by
  refine ⟨fun h1 => not_lt.1 fun hlt => absurd h1 (h.lt_cross hlt hc T he).not_ge, fun hle => ?_⟩
  rcases hle.lt_or_eq with h1 | h1
  · exact (h.cross_lt h1 hc T he).le
  · exact (h.trade_eq h1.symm hc T fun s _ => congrFun he s).ge

/-- **Through the lives, `AxiomCrossWorse` holds exactly for `ξ > η`.** This covers
`timeHumansChance` and `timeChanceHumans` (`thc_livesSure`, `tch_livesSure`).

* `p`, `L`: the numbers and the metric (implicit)
* `h`: without chance it goes through the lives

The result is the equivalence. -/
theorem LivesSure.crossWorse_iff {p : Exps} {L : LongMetric} (h : LivesSure p L) :
    AxiomCrossWorse L ↔ p.η < p.ξ :=
  ⟨fun hA => (h.cross_lt_iff (clock_ok p.r_pos) (clockTrade p.r_pos 0 1 0 1) rfl).1
    (hA Bool _ _ (clock_ok p.r_pos) rfl), fun hlt _ _ T hc he => h.cross_lt hlt hc T he⟩

/-- **Through the lives, `AxiomCrossNotBetter` holds exactly for `ξ ≥ η`.**

* `p`, `L`, `h`: as in `LivesSure.crossWorse_iff`

The result is the equivalence. -/
theorem LivesSure.crossNotBetter_iff {p : Exps} {L : LongMetric} (h : LivesSure p L) :
    AxiomCrossNotBetter L ↔ p.η ≤ p.ξ :=
  ⟨fun hA => (h.cross_le_iff (clock_ok p.r_pos) (clockTrade p.r_pos 0 1 0 1) rfl).1
    (hA Bool _ _ (clock_ok p.r_pos) rfl), fun hle _ _ T hc he => (h.cross_le_iff hc T he).2 hle⟩

/-- **Through the lives, `AxiomCrossNeverBetter` needs `ξ = η`.** For `ξ > η` the version against
others is the better one if the traders have the worse lives also after their gain.

* `p`, `L`, `h`: as in `LivesSure.crossWorse_iff`
* `hA`: the axiom

The result is `ξ = η`. -/
theorem LivesSure.eq_of_crossNeverBetter {p : Exps} {L : LongMetric} (h : LivesSure p L)
    (hA : AxiomCrossNeverBetter L) : p.ξ = p.η := by
  have hc := clock_ok p.r_pos
  refine le_antisymm (not_lt.1 fun hlt => ?_) (h.crossNotBetter_iff.1 fun S c T hc he =>
    hA S _ T (pure_ok hc) fun s _ => congrFun he s)
  have h1 := hA Bool _ (clockTrade p.r_pos (-1) 1 1 1) (pure_ok hc) fun s hs => by
    cases s
    exacts [absurd rfl hs, rfl]
  rw [clockTrade_own, clockTrade_cross, neg_add_cancel, sub_self] at h1
  exact absurd h1 (steady_lt h.clock p.η_pos hlt zero_ne_one).not_ge

/-- **Through the lives, the metric can tell the two versions apart, for `ξ ≠ η`.**

* `p`, `L`, `h`: as in `LivesSure.crossWorse_iff`
* `hne`: the exponents over humans and over time differ

The result is `AxiomTellsTrades`. -/
theorem LivesSure.tellsTrades {p : Exps} {L : LongMetric} (h : LivesSure p L) (hne : p.ξ ≠ p.η) :
    AxiomTellsTrades L := by
  have hc := clock_ok p.r_pos
  refine ⟨Bool, _, clockTrade p.r_pos 0 1 0 1, pure_ok hc, fun _ _ => rfl, ?_⟩
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact (h.lt_cross h1 hc _ rfl).ne
  · exact (h.cross_lt h1 hc _ rfl).ne'

/-- **First over time, then over the humans, the two versions can be told apart exactly for
`ξ ≠ η`.**

* `p`: the numbers

The result is the equivalence. -/
theorem thc_tellsTrades_iff (p : Exps) : AxiomTellsTrades (timeHumansChance p) ↔ p.ξ ≠ p.η :=
  ⟨fun h e => ((thc_moments_iff p).2 e).not_tellsTrades h, (thc_livesSure p).tellsTrades⟩

/-- **First over time, then over the humans, the version against others is never better exactly for
`ξ = η`.**

* `p`: the numbers

The result is the equivalence. -/
theorem thc_crossNeverBetter_iff (p : Exps) :
    AxiomCrossNeverBetter (timeHumansChance p) ↔ p.ξ = p.η :=
  ⟨(thc_livesSure p).eq_of_crossNeverBetter, fun h => ((thc_moments_iff p).2 h).crossNeverBetter⟩

end Pool

end SafeAgents

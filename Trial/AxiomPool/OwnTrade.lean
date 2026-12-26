import Trial.AxiomPool.TradesLives

/-!
# Moving power within one's own life (trial, for review)

May humans move their own power between times without any effect on the metric, as long as their own
long-term power stays the same? "Own long-term power" is read as the metric itself sees it: its
value for the world with one such human (`alone`).

* `AxiomOwnTrade`: if a group changes its own life and keeps its own long-term power, the metric
  does not change. `AxiomOwnTradeSure`: the same, if its own long-term power stays the same on
  every course of events, so that chance plays no role in the comparison.
* `AxiomNeutralCostly`: such a trade with oneself changes nothing, and the same trade against
  equally many others, who had the same life, makes things worse. `AxiomNeutralNoGain`: the same
  with "does not make things better" for "makes things worse".

**Verdicts** (`note`: the metric of the published note, which is `humansTimeChance` with `θ = η`):

| | `note` | `humansTimeChance` | `timeHumansChance` | `timeChanceHumans` |
|---|---|---|---|---|
| `AxiomOwnTrade` | iff `ξ = η` | iff `ξ = η = θ` | iff `ξ = θ` | holds |
| `AxiomOwnTradeSure` | iff `ξ = η` | iff `ξ = η` | holds | holds |
| `AxiomNeutralCostly` | fails | fails | iff `ξ > η` | iff `ξ > η` |
| `AxiomNeutralNoGain` | iff `ξ = η` | iff `ξ = η` | iff `ξ ≥ η` | iff `ξ ≥ η` |

The failures of `humansTimeChance` come from two humans: whether they have the same life, or the one
life is the mirror image of the other, matters for it (`eq_of_mirror`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: the four axioms.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births

namespace Pool

variable {S : Type}

/-! ### Losses and gains within one life -/

/-- **Losses and gains within one life can make up for each other.** If a group of humans changes
its own life, and its own long-term power stays the same, then the value for all humans stays the
same.

* `L`: the metric; it also says what a human's own long-term power is (`alone`)

The result is a proposition. -/
def AxiomOwnTrade (L : LongMetric) : Prop :=
  ∀ (S : Type) (μ : Prospect S) (ω : ℝ) (x x' : S → ℝ) (m : Population (S → ℝ)), μ.Ok → 0 < ω →
    PosNumbers m → alone L μ x = alone L μ x' → L S μ ((ω, x) ::ₘ m) = L S μ ((ω, x') ::ₘ m)

/-- **The same, if the group keeps its own long-term power on every course of events**, and not only
on average.

* `L`: the metric; it also says what a human's own long-term power is (`alone`)

The result is a proposition. -/
def AxiomOwnTradeSure (L : LongMetric) : Prop :=
  ∀ (S : Type) (μ : Prospect S) (ω : ℝ) (x x' : S → ℝ) (m : Population (S → ℝ)), μ.Ok → 0 < ω →
    PosNumbers m → (∀ c ∈ μ.support, alone L (Meas.pure c) x = alone L (Meas.pure c) x') →
      L S μ ((ω, x) ::ₘ m) = L S μ ((ω, x') ::ₘ m)

/-- two metrics that agree give each human the same own long-term power.

* `S`: the situations (implicit)
* `hμ`: the world is a probability law without negative times
* `hs`: `Pool.Same L' L`
* `L`, `L'`: the metrics (implicit), `hs`: they agree
* `μ`: the prospect (implicit), `hμ`: a probability law without negative times
* `x`: the life

The result is the equality. -/
theorem Same.alone {L L' : LongMetric} (hs : Same L' L) {μ : Prospect S} (hμ : μ.Ok)
    (x : S → ℝ) : alone L' μ x = alone L μ x :=
  hs S μ _ hμ (peopled_cons one_pos x posNumbers_zero)

/-- a metric that agrees with one that has `AxiomOwnTrade` has it.

* `L`, `L'`: the metrics (implicit)
* `h`: the axiom for `L`
* `hs`: `L'` agrees with `L`

The result is the axiom for `L'`. -/
theorem AxiomOwnTrade.same {L L' : LongMetric} (h : AxiomOwnTrade L) (hs : Same L' L) :
    AxiomOwnTrade L' := fun S μ ω x x' m hμ hω hm e => by
  rw [hs S μ _ hμ (peopled_cons hω x hm), hs S μ _ hμ (peopled_cons hω x' hm)]
  exact h S μ ω x x' m hμ hω hm (by rw [← hs.alone hμ, ← hs.alone hμ, e])

/-- a metric that agrees with one that has `AxiomOwnTradeSure` has it.

* `L`, `L'`, `h`, `hs`: as in `AxiomOwnTrade.same`

The result is the axiom for `L'`. -/
theorem AxiomOwnTradeSure.same {L L' : LongMetric} (h : AxiomOwnTradeSure L) (hs : Same L' L) :
    AxiomOwnTradeSure L' := fun S μ ω x x' m hμ hω hm e => by
  rw [hs S μ _ hμ (peopled_cons hω x hm), hs S μ _ hμ (peopled_cons hω x' hm)]
  refine h S μ ω x x' m hμ hω hm fun c hc => ?_
  rw [← hs.alone (pure_ok (hμ.timed c hc)), ← hs.alone (pure_ok (hμ.timed c hc)), e c hc]

/-- **First over time, then over chance, then over the humans: `AxiomOwnTrade` holds**, for all
numbers of the family, since only each human's own long-term power counts.

* `p`: the numbers

The result is the axiom. -/
theorem tch_ownTrade (p : Exps) : AxiomOwnTrade (timeChanceHumans p) :=
  fun S μ ω x x' m _ _ _ h => by
    have h1 : ownPower p μ x = ownPower p μ x' := by
      rwa [alone, alone, single_tch, single_tch] at h
    show overHumans p.ξ (((ω, x) ::ₘ m).map fun q => (q.1, ownPower p μ q.2)) =
      overHumans p.ξ (((ω, x') ::ₘ m).map fun q => (q.1, ownPower p μ q.2))
    rw [Multiset.map_cons, Multiset.map_cons, h1]

/-- first over time, then over chance: `AxiomOwnTradeSure` holds.

* `p`: the numbers

The result is the axiom. -/
theorem tch_ownTradeSure (p : Exps) : AxiomOwnTradeSure (timeChanceHumans p) :=
  fun S μ ω x x' m hμ hω hm h => by
    refine tch_ownTrade p S μ ω x x' m hμ hω hm ?_
    rw [alone, alone, single_tch, single_tch]
    refine overChance_congr fun c hc => ?_
    have h1 := h c hc
    rwa [(tch_livesSure p).alone (hμ.timed c hc), (tch_livesSure p).alone (hμ.timed c hc)] at h1

/-- **First over time, then over the humans: `AxiomOwnTradeSure` holds**, for all numbers of the
family.

* `p`: the numbers

The result is the axiom. -/
theorem thc_ownTradeSure (p : Exps) : AxiomOwnTradeSure (timeHumansChance p) :=
  fun S μ ω x x' m hμ _ _ h => overChance_congr fun c hc => by
    have h1 := h c hc
    rw [(thc_livesSure p).alone (hμ.timed c hc), (thc_livesSure p).alone (hμ.timed c hc)] at h1
    rw [Multiset.map_cons, Multiset.map_cons, h1]

/-- by moments, one human's life and its mirror image give the same own long-term power.

* `L`, `ξ`, `ζ`, `μ`: the metric, the exponents and the world (implicit)
* `h`: the metric is by moments there
* `hζ`: `ζ` is not 0
* `u`, `v`: the two powers

The result is the equality. -/
theorem ByMoments.alone_swap {L : LongMetric} {ξ ζ : ℝ} {μ : Prospect Bool}
    (h : ByMoments L ξ ζ μ) (hζ : ζ ≠ 0) (u v : ℝ) :
    alone L μ (two u v) = alone L μ (two v u) := by
  obtain ⟨k, -, h⟩ := h
  have hP := fun x : Bool → ℝ => peopled_cons (one_pos : (0 : ℝ) < 1) x posNumbers_zero
  refine lowOf_inj hζ ((h _ (hP _)).trans (Eq.trans ?_ (h _ (hP _)).symm))
  show k * (aggLow ξ {((1 : ℝ), u)} ^ (ζ / ξ) + aggLow ξ {((1 : ℝ), v)} ^ (ζ / ξ)) =
    k * (aggLow ξ {((1 : ℝ), v)} ^ (ζ / ξ) + aggLow ξ {((1 : ℝ), u)} ^ (ζ / ξ))
  rw [add_comm]

/-- **By moments, `AxiomOwnTrade` needs that the two exponents agree.**

* `L`, `ξ`, `ζ`, `μ`: the metric, the exponents and the world (implicit)
* `h`: the axiom
* `hL`: the metric is by moments in this world
* `hμ`: the world is a probability law without negative times
* `hξ`, `hζ`: the exponents are positive

The result is `ξ = ζ`. -/
theorem AxiomOwnTrade.eq_of_byMoments {L : LongMetric} {ξ ζ : ℝ} {μ : Prospect Bool}
    (h : AxiomOwnTrade L) (hL : ByMoments L ξ ζ μ) (hμ : μ.Ok) (hξ : 0 < ξ) (hζ : 0 < ζ) : ξ = ζ :=
  eq_of_mirror hL hξ hζ zero_ne_one (h Bool μ 1 (two 0 1) (two 1 0) ((1, two 0 1) ::ₘ 0) hμ one_pos
    (peopled_cons one_pos _ posNumbers_zero).pos (hL.alone_swap hζ.ne' 0 1))

/-- **First over the humans: `AxiomOwnTrade` holds exactly for `ξ = η = θ`.**

* `p`: the numbers

The result is the equivalence. -/
theorem htc_ownTrade_iff (p : Exps) :
    AxiomOwnTrade (humansTimeChance p) ↔ p.ξ = p.η ∧ p.ξ = p.θ :=
  ⟨fun h => ⟨h.eq_of_byMoments (htc_clock p) (pure_ok (clock_ok p.r_pos)) p.ξ_pos p.η_pos,
    h.eq_of_byMoments (htc_coin p) coin_ok p.ξ_pos p.θ_pos⟩,
    fun h => (tch_ownTrade p).same (tch_same_htc h.1 h.2).symm⟩

/-- **First over time, then over the humans: `AxiomOwnTrade` holds exactly for `ξ = θ`.**

* `p`: the numbers

The result is the equivalence. -/
theorem thc_ownTrade_iff (p : Exps) : AxiomOwnTrade (timeHumansChance p) ↔ p.ξ = p.θ :=
  ⟨fun h => h.eq_of_byMoments (thc_coin p) coin_ok p.ξ_pos p.θ_pos,
    fun h => (tch_ownTrade p).same (thc_same_tch h)⟩

/-- **First over the humans: `AxiomOwnTradeSure` holds exactly for `ξ = η`**, whatever `θ` is.

* `p`: the numbers

The result is the equivalence. -/
theorem htc_ownTradeSure_iff (p : Exps) :
    AxiomOwnTradeSure (humansTimeChance p) ↔ p.ξ = p.η := by
  refine ⟨fun h => eq_of_mirror (htc_clock p) p.ξ_pos p.η_pos zero_ne_one (h Bool _ 1 (two 0 1)
    (two 1 0) ((1, two 0 1) ::ₘ 0) (pure_ok (clock_ok p.r_pos)) one_pos
    (peopled_cons one_pos _ posNumbers_zero).pos fun c hc => ?_),
    fun h => (thc_ownTradeSure p).same (thc_same_htc h).symm⟩
  rw [eq_of_mem_support_pure hc]
  exact (htc_clock p).alone_swap p.η_pos.ne' 0 1

/-- **The metric of the published note: both axioms hold exactly for `ξ = η`.**

* `p`: the numbers `ξ`, `η`, `κ`, `r`

The result is the two equivalences. -/
theorem noteLong_ownTrade_iff (p : LongPar) : (AxiomOwnTrade (noteLong p) ↔ p.ξ = p.η) ∧
    (AxiomOwnTradeSure (noteLong p) ↔ p.ξ = p.η) :=
  ⟨(htc_ownTrade_iff (noteExps p)).trans ⟨And.left, fun h => ⟨h, h⟩⟩,
    htc_ownTradeSure_iff (noteExps p)⟩

/-! ### Neutral with oneself, costly with others -/

/-- **A trade with oneself costs nothing, the same trade against others does.** There is no chance,
and two equally large groups have the same life. If the first group gives up own later power for
present power, so that its own long-term power stays the same, the value stays the same; if the same
later loss is put on the second group, the value falls.

* `L`: the metric; it also says what a human's own long-term power is (`alone`)

The result is a proposition. -/
def AxiomNeutralCostly (L : LongMetric) : Prop :=
  ∀ (S : Type) (c : Course S) (T : Trade (Meas.pure c)), c.Ok → T.x = T.y →
    alone L (Meas.pure c) (fun s => T.x s + T.gain s - T.loss s) = alone L (Meas.pure c) T.x →
      L S (Meas.pure c) T.own = L S (Meas.pure c) T.base ∧
        L S (Meas.pure c) T.cross < L S (Meas.pure c) T.base

/-- **A trade with oneself costs nothing, the same trade against others is no gain.** The weaker
reading of `AxiomNeutralCostly`: the value does not rise if the loss is put on the others.

* `L`: the metric; it also says what a human's own long-term power is (`alone`)

The result is a proposition. -/
def AxiomNeutralNoGain (L : LongMetric) : Prop :=
  ∀ (S : Type) (c : Course S) (T : Trade (Meas.pure c)), c.Ok → T.x = T.y →
    alone L (Meas.pure c) (fun s => T.x s + T.gain s - T.loss s) = alone L (Meas.pure c) T.x →
      L S (Meas.pure c) T.own = L S (Meas.pure c) T.base ∧
        L S (Meas.pure c) T.cross ≤ L S (Meas.pure c) T.base

/-- through the lives, a trade with oneself that keeps one's own long-term power changes nothing.

* `S`: the situations (implicit)
* `hc`: `c.Ok`
* `p`, `L`: the numbers and the metric (implicit)
* `h`: without chance it goes through the lives
* `c`: the course (implicit), `hc`: no time is negative
* `T`: the trade
* `e`: the traders' own long-term power stays the same

The result is `L(own) = L(base)`. -/
theorem LivesSure.own_eq_base {p : Exps} {L : LongMetric} (h : LivesSure p L) {c : Course S}
    (hc : c.Ok) (T : Trade (Meas.pure c))
    (e : Pool.alone L (Meas.pure c) (fun s => T.x s + T.gain s - T.loss s) =
      Pool.alone L (Meas.pure c) T.x) : L S (Meas.pure c) T.own = L S (Meas.pure c) T.base := by
  rw [h.alone hc, h.alone hc] at e
  rw [h S c _ hc T.own_peopled, h S c _ hc T.base_peopled, Trade.own, Trade.base,
    Multiset.map_cons, Multiset.map_cons, e, Multiset.map_cons, Multiset.map_cons]

/-- the trade in the world with a clock, from the powers 0 now and 1 later, keeps the traders' own
long-term power, for a metric that gives one human the step over time.

* `p`: the numbers
* `L`: the metric (implicit)
* `h`: it gives each human the step over time

The result is the equality. -/
theorem clockTrade_neutral (p : Exps) {L : LongMetric} (h : ∀ x : Bool → ℝ,
    alone L (Meas.pure (clock p.r)) x = overTime p.η p.r p.κ x (clock p.r)) :
    alone L (Meas.pure (clock p.r)) (fun s => (clockTrade p.r_pos 0 1 0 1).x s +
      (clockTrade p.r_pos 0 1 0 1).gain s - (clockTrade p.r_pos 0 1 0 1).loss s) =
        alone L (Meas.pure (clock p.r)) (clockTrade p.r_pos 0 1 0 1).x := by
  rw [h, h, overTime, overTime, total_clock p.r_pos, total_clock p.r_pos]
  simp only [clockTrade, two_false, two_true, zero_add, sub_zero, add_zero, sub_self]
  rw [add_comm]

/-- **Through the lives, `AxiomNeutralCostly` holds exactly for `ξ > η`.** This covers
`timeHumansChance` and `timeChanceHumans`.

* `p`, `L`: the numbers and the metric (implicit)
* `h`: without chance it goes through the lives

The result is the equivalence. -/
theorem LivesSure.neutralCostly_iff {p : Exps} {L : LongMetric} (h : LivesSure p L) :
    AxiomNeutralCostly L ↔ p.η < p.ξ := by
  have hc := clock_ok p.r_pos
  refine ⟨fun hA => ?_, fun hlt S c T hc he e =>
    ⟨h.own_eq_base hc T e, (h.cross_lt hlt hc T he).trans_eq (h.own_eq_base hc T e)⟩⟩
  obtain ⟨h1, h2⟩ := hA Bool _ _ hc rfl (clockTrade_neutral p fun x => h.alone hc x)
  exact (h.cross_lt_iff hc _ rfl).1 (h2.trans_eq h1.symm)

/-- **Through the lives, `AxiomNeutralNoGain` holds exactly for `ξ ≥ η`.**

* `p`, `L`, `h`: as in `LivesSure.neutralCostly_iff`

The result is the equivalence. -/
theorem LivesSure.neutralNoGain_iff {p : Exps} {L : LongMetric} (h : LivesSure p L) :
    AxiomNeutralNoGain L ↔ p.η ≤ p.ξ := by
  have hc := clock_ok p.r_pos
  refine ⟨fun hA => ?_, fun hle S c T hc he e => ⟨h.own_eq_base hc T e,
    ((h.cross_le_iff hc T he).2 hle).trans_eq (h.own_eq_base hc T e)⟩⟩
  obtain ⟨h1, h2⟩ := hA Bool _ _ hc rfl (clockTrade_neutral p fun x => h.alone hc x)
  exact (h.cross_le_iff hc _ rfl).1 (h2.trans_eq h1.symm)

/-- **First over the humans, `AxiomNeutralCostly` fails for all numbers**: the two versions of the
trade have the same value, so it cannot be equal to and below that without the trade.

* `p`: the numbers

The result is the negation of the axiom. -/
theorem htc_not_neutralCostly (p : Exps) : ¬ AxiomNeutralCostly (humansTimeChance p) := fun hA => by
  have hc := clock_ok p.r_pos
  obtain ⟨h1, h2⟩ := hA Bool _ _ hc rfl (clockTrade_neutral p fun x => alone_htc_sure p _ x)
  exact h2.ne (((htc_moments p).trade (pure_ok hc) _ fun _ _ => rfl).symm.trans h1)

/-- **First over the humans, `AxiomNeutralNoGain` holds exactly for `ξ = η`**, whatever `θ` is.

* `p`: the numbers

The result is the equivalence. -/
theorem htc_neutralNoGain_iff (p : Exps) :
    AxiomNeutralNoGain (humansTimeChance p) ↔ p.ξ = p.η := by
  refine ⟨fun hA => ?_, fun h => (htc_livesSure h).neutralNoGain_iff.2 h.ge⟩
  have h1 := (hA Bool _ _ (clock_ok p.r_pos) rfl
    (clockTrade_neutral p fun x => alone_htc_sure p _ x)).1
  rw [clockTrade_own, zero_add, sub_self] at h1
  exact eq_of_mirror (htc_clock p) p.ξ_pos p.η_pos zero_ne_one h1.symm

/-- **The metric of the published note**: `AxiomNeutralCostly` fails for all its numbers, and
`AxiomNeutralNoGain` holds exactly for `ξ = η`.

* `p`: the numbers `ξ`, `η`, `κ`, `r`

The result is the two verdicts. -/
theorem noteLong_neutral (p : LongPar) : ¬ AxiomNeutralCostly (noteLong p) ∧
    (AxiomNeutralNoGain (noteLong p) ↔ p.ξ = p.η) :=
  ⟨htc_not_neutralCostly (noteExps p), htc_neutralNoGain_iff (noteExps p)⟩

end Pool

end SafeAgents

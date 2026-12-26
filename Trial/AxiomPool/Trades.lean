import Trial.AxiomPool.TwoWorlds

/-!
# Trades: who pays with later power for present power (trial, for review)

Some humans gain power now, and power is lost later. Is it the same for the metric whether they lose
**their own** later power or that of **others**? The axioms of this file ask this in several ways.
Here and in the other files of this folder "better" and "worse" say what the metric in question
does: its value is greater or smaller.
All of them compare two versions of one trade (`Trade`): in both, `ω` humans gain the same now; in
`own` these humans lose later, in `cross` as many other humans lose the same.

* `AxiomMoments`: in each situation only the number of humans with each power counts, not who they
  are. It decides all that follows: a metric with it has `L(own) = L(cross)` for every trade in
  which the two groups have the same later power without the trade (`AxiomMoments.trade`).
* `AxiomTellsTrades`: the metric can tell the two versions apart. `AxiomTellsLosers`: the same
  without the condition that both groups have the same later power without the trade.
* `AxiomCrossWorse`, `AxiomCrossNotBetter`: from equal lives the cross trade is worse, or not
  better.
* `AxiomCrossNeverBetter`: the cross trade is not better, from any lives.

**Verdicts** (`note`: the metric of the published note, for all its numbers; it is
`humansTimeChance` with `θ = η`, and the first column holds for every `θ`):

The verdicts of the other two orders are in `TradesLives.lean` and `TradesChance.lean`, those on
`AxiomMoments` here.

| | `note`, `humansTimeChance` | `timeHumansChance` | `timeChanceHumans` |
|---|---|---|---|
| `AxiomMoments` | holds | exactly for `ξ = η` | exactly for `ξ = η = θ` |
| `AxiomTellsTrades` | fails | exactly for `ξ ≠ η` | exactly if not `ξ = η = θ` |
| `AxiomTellsLosers` | holds | holds | holds |
| `AxiomCrossWorse` | fails, with equality | exactly for `ξ > η` | exactly for `ξ > η` |
| `AxiomCrossNotBetter` | holds, with equality | exactly for `ξ ≥ η` | exactly for `ξ ≥ η` |
| `AxiomCrossNeverBetter` | holds, with equality | exactly for `ξ = η` | exactly for `ξ = η = θ` |

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `Trade`, `Trade.Level` and the axioms above.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births

namespace Pool

variable {S : Type}

/-! ### In each situation only the numbers of humans count -/

/-- **In each situation it only matters how many humans have which power.** If two populations have
in every situation equally many humans with each power, they have the same value. So two groups of
equally many humans may exchange their powers in one situation, whatever their lives are otherwise.
This says more than `AxiomLives`, which allows only the exchange of whole lives.

* `L`: the metric

The result is a proposition. -/
def AxiomMoments (L : LongMetric) : Prop :=
  ∀ (S : Type) (μ : Prospect S) (m m' : Population (S → ℝ)), μ.Ok → Peopled m → Peopled m' →
    (∀ s, humans (profile m s) = humans (profile m' s)) → L S μ m = L S μ m'

/-- **First over the humans, only the numbers of humans count in each situation**, for all numbers
of the family.

* `p`: the numbers

The result is `AxiomMoments`. -/
theorem htc_moments (p : Exps) : AxiomMoments (humansTimeChance p) := fun _ _ _ _ _ _ _ h =>
  htc_congr p fun s => by rw [aggLow_eq_expect, aggLow_eq_expect, h s]

/-- a metric that agrees with one that has `AxiomMoments` has it.

* `L`, `L'`: the metrics (implicit)
* `h`: the axiom for `L`
* `hs`: `L'` agrees with `L`

The result is the axiom for `L'`. -/
theorem AxiomMoments.same {L L' : LongMetric} (h : AxiomMoments L) (hs : Same L' L) :
    AxiomMoments L' := fun S μ m m' hμ hm hm' e =>
  (hs S μ m hμ hm).trans ((h S μ m m' hμ hm hm' e).trans (hs S μ m' hμ hm').symm)

/-- with `AxiomMoments`, steady lives count as mixed ones: in the situation `true` two humans
exchange their powers.

* `h`, `hμ`: `Pool.AxiomMoments L`; `μ.Ok`
* `L`: the metric (implicit), `h`: the axiom
* `μ`: a world with two situations (implicit), `hμ`: a probability law without negative times
* `u`, `v`: two powers

The result is the equality of the two values. -/
theorem AxiomMoments.steady {L : LongMetric} (h : AxiomMoments L) {μ : Prospect Bool} (hμ : μ.Ok)
    (u v : ℝ) : L Bool μ ((1, two u u) ::ₘ (1, two v v) ::ₘ 0) =
      L Bool μ ((1, two u v) ::ₘ (1, two v u) ::ₘ 0) := by
  have hP := fun x y : Bool → ℝ => peopled_cons (one_pos : (0 : ℝ) < 1) x
    (peopled_cons (one_pos : (0 : ℝ) < 1) y posNumbers_zero).pos
  refine h Bool μ _ _ hμ (hP _ _) (hP _ _) fun s => congrArg humans ?_
  cases s
  · rfl
  · exact Multiset.cons_swap ((1 : ℝ), u) (1, v) 0

/-- **First over time, then over the humans: `AxiomMoments` holds exactly for `ξ = η`.** The
failure is already one for an exchange of powers between two humans in one situation.

* `p`: the numbers

The result is the equivalence. -/
theorem thc_moments_iff (p : Exps) : AxiomMoments (timeHumansChance p) ↔ p.ξ = p.η :=
  ⟨fun h => eq_of_steady (thc_livesSure p).clock p.ξ_pos p.η_pos zero_ne_one
    (h.steady (pure_ok (clock_ok p.r_pos)) 0 1), fun h => (htc_moments p).same (thc_same_htc h)⟩

/-- **First over time, then over chance: `AxiomMoments` holds exactly for `ξ = η = θ`.**

* `p`: the numbers

The result is the equivalence. -/
theorem tch_moments_iff (p : Exps) :
    AxiomMoments (timeChanceHumans p) ↔ p.ξ = p.η ∧ p.ξ = p.θ :=
  ⟨fun h => ⟨eq_of_steady (tch_livesSure p).clock p.ξ_pos p.η_pos zero_ne_one
    (h.steady (pure_ok (clock_ok p.r_pos)) 0 1),
      eq_of_steady (tch_coin p) p.ξ_pos p.θ_pos zero_ne_one (h.steady coin_ok 0 1)⟩,
    fun h => (htc_moments p).same (tch_same_htc h.1 h.2)⟩

/-! ### The trade -/

/-- **A trade of later power for present power**, in a given prospect. A group of `ω` humans, the
traders, gains power in the first situation. Later power is lost: by the traders themselves in the
version `Trade.own`, by a second group of `ω` humans in the version `Trade.cross`. The two groups
are equally large, so that the versions differ only in who loses.

* `S`: the situations (implicit)
* `μ`: the prospect -/
structure Trade (μ : Prospect S) where
  /-- the first situation -/
  now : S
  /-- the number of the traders, and also of the others -/
  ω : ℝ
  /-- the life of the traders without the trade -/
  x : S → ℝ
  /-- the life of the others without the trade -/
  y : S → ℝ
  /-- how many bits the traders gain, in each situation -/
  gain : S → ℝ
  /-- how many bits are lost, in each situation -/
  loss : S → ℝ
  /-- everybody else, not touched by the trade; there may be nobody -/
  rest : Population (S → ℝ)
  /-- there are traders -/
  ω_pos : 0 < ω
  /-- the numbers of humans of everybody else are positive -/
  rest_pos : PosNumbers rest
  /-- every course begins with `now`, for some time, and does not come back to it -/
  first : ∀ c ∈ μ.support, ∃ d c', 0 < d ∧ c = Course.move d now c' ∧ now ∉ c'.sits
  /-- something is gained now -/
  gain_now : 0 < gain now
  /-- nothing is gained later -/
  gain_later : ∀ s, s ≠ now → gain s = 0
  /-- nothing is lost now -/
  loss_now : loss now = 0
  /-- nobody gains by the loss -/
  loss_nonneg : ∀ s, 0 ≤ loss s
  /-- something is lost in a situation that is met -/
  loss_met : ∃ s, μ.Meets s ∧ 0 < loss s

namespace Trade

variable {μ : Prospect S} (T : Trade μ)

/-- everybody without the trade.

* `S`, `μ`: the situations and the prospect (implicit)
* `T`: the trade

The result is a population of lives. -/
def base : Population (S → ℝ) := (T.ω, T.x) ::ₘ (T.ω, T.y) ::ₘ T.rest

/-- **Everybody, if the traders give up their own later power.**

* `S`, `μ`: the situations and the prospect (implicit)
* `T`: the trade

The result is a population of lives. -/
def own : Population (S → ℝ) :=
  (T.ω, fun s => T.x s + T.gain s - T.loss s) ::ₘ (T.ω, T.y) ::ₘ T.rest

/-- **Everybody, if the traders take the later power of the others.**

* `S`, `μ`: the situations and the prospect (implicit)
* `T`: the trade

The result is a population of lives. -/
def cross : Population (S → ℝ) :=
  (T.ω, fun s => T.x s + T.gain s) ::ₘ (T.ω, fun s => T.y s - T.loss s) ::ₘ T.rest

/-- **Without the trade the two groups have the same later power**, so that the losers lose the same
power from the same level in both versions.

* `S`, `μ`: the situations and the prospect (implicit)
* `T`: the trade

The result is a proposition. -/
def Level : Prop := ∀ s, s ≠ T.now → T.x s = T.y s

/-- there is somebody without the trade. The argument is the trade `T`; the result is `Peopled`.

* `S`: the situations (implicit)
* `μ`: an element of `Pool.Prospect S`
* `T`: the trade -/
theorem base_peopled : Peopled T.base :=
  peopled_cons T.ω_pos _ (peopled_cons T.ω_pos _ T.rest_pos).pos

/-- there is somebody in the first version. The argument is the trade `T`; the result is `Peopled`.
* `S`: the situations (implicit)
* `μ`: an element of `Pool.Prospect S`
* `T`: the trade -/
theorem own_peopled : Peopled T.own :=
  peopled_cons T.ω_pos _ (peopled_cons T.ω_pos _ T.rest_pos).pos

/-- there is somebody in the second version. The argument is the trade `T`; the result is
`Peopled`.

* `S`: the situations (implicit)
* `μ`: an element of `Pool.Prospect S`
* `T`: the trade -/
theorem cross_peopled : Peopled T.cross :=
  peopled_cons T.ω_pos _ (peopled_cons T.ω_pos _ T.rest_pos).pos

/-- **In each situation the two versions have the same powers**, only for other humans.

* `S`: the situations (implicit)
* `μ`: an element of `Pool.Prospect S`
* `T`: the trade
* `h`: without the trade the two groups have the same later power
* `s`: the situation

The result is the equality of the two populations of powers. -/
theorem profile_eq (h : T.Level) (s : S) : profile T.own s = profile T.cross s := by
  rw [own, cross, profile, profile, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons,
    Multiset.map_cons]
  show (T.ω, T.x s + T.gain s - T.loss s) ::ₘ (T.ω, T.y s) ::ₘ _ =
    (T.ω, T.x s + T.gain s) ::ₘ (T.ω, T.y s - T.loss s) ::ₘ _
  by_cases hs : s = T.now
  · rw [hs, T.loss_now, sub_zero, sub_zero]
  · rw [T.gain_later s hs, h s hs, add_zero]
    exact Multiset.cons_swap _ _ _

end Trade

/-- **With `AxiomMoments` it is the same who loses.**

* `S`: the situations (implicit)
* `h`, `hμ`, `hT`: `Pool.AxiomMoments L`; `μ.Ok`; `T.Level`
* `L`: the metric (implicit), `h`: the axiom
* `μ`: the prospect (implicit), `hμ`: a probability law without negative times
* `T`: the trade, `hT`: without it the two groups have the same later power

The result is `L(own) = L(cross)`. -/
theorem AxiomMoments.trade {L : LongMetric} (h : AxiomMoments L) {μ : Prospect S} (hμ : μ.Ok)
    (T : Trade μ) (hT : T.Level) : L S μ T.own = L S μ T.cross :=
  h S μ _ _ hμ T.own_peopled T.cross_peopled fun s => congrArg humans (T.profile_eq hT s)

/-- a trade in the world with a clock: the first group gains one bit now, and one bit is lost later.

* `hr`: `0 < r`
* `r`: the rate (implicit), `hr`: positive
* `a`, `a'`: the power of the traders now and later, without the trade
* `b`, `b'`: the same for the others

The result is a trade between two humans, with nobody else. -/
noncomputable def clockTrade {r : ℝ} (hr : 0 < r) (a a' b b' : ℝ) :
    Trade (Meas.pure (clock r)) where
  now := false
  ω := 1
  x := two a a'
  y := two b b'
  gain := two 1 0
  loss := two 0 1
  rest := 0
  ω_pos := one_pos
  rest_pos := posNumbers_zero
  first c hc := ⟨Real.log 2 / r, .stay true, clock_time hr, eq_of_mem_support_pure hc,
    fun h => absurd (List.mem_singleton.1 h) Bool.false_ne_true⟩
  gain_now := one_pos
  gain_later s hs := by cases s; exacts [absurd rfl hs, rfl]
  loss_now := rfl
  loss_nonneg s := by cases s; exacts [le_rfl, zero_le_one]
  loss_met := ⟨true, meets_pure (Or.inr rfl), one_pos⟩

/-- the trade in the world with a clock, if the traders lose.

* `r`, `hr`, `a`, `a'`, `b`, `b'`: as in `clockTrade` (`r` implicit)

The result is the population. -/
theorem clockTrade_own {r : ℝ} (hr : 0 < r) (a a' b b' : ℝ) : (clockTrade hr a a' b b').own =
    (1, two (a + 1) (a' - 1)) ::ₘ (1, two b b') ::ₘ 0 := by
  have e : (fun s => two a a' s + two 1 0 s - two 0 1 s) = two (a + 1) (a' - 1) :=
    funext fun s => by cases s <;> simp [two]
  exact congrArg (fun z => ((1 : ℝ), z) ::ₘ (1, two b b') ::ₘ 0) e

/-- the trade in the world with a clock, if the others lose.

* `r`, `hr`, `a`, `a'`, `b`, `b'`: as in `clockTrade` (`r` implicit)

The result is the population. -/
theorem clockTrade_cross {r : ℝ} (hr : 0 < r) (a a' b b' : ℝ) :
    (clockTrade hr a a' b b').cross =
      (1, two (a + 1) a') ::ₘ (1, two b (b' - 1)) ::ₘ 0 := by
  have e : (fun s => two a a' s + two 1 0 s) = two (a + 1) a' := funext fun s => by
    cases s <;> simp [two]
  have e' : (fun s => two b b' s - two 0 1 s) = two b (b' - 1) := funext fun s => by
    cases s <;> simp [two]
  exact congrArg₂ (fun z z' => ((1 : ℝ), z) ::ₘ (1, z') ::ₘ 0) e e'

/-! ### Can the metric tell the two versions apart? -/

/-- **The metric can tell a trade against one's own later power from the same trade against
others**, who are equally many and would have the same later power: for some such trade the values
differ.

* `L`: the metric

The result is a proposition. -/
def AxiomTellsTrades (L : LongMetric) : Prop :=
  ∃ (S : Type) (μ : Prospect S) (T : Trade μ), μ.Ok ∧ T.Level ∧ L S μ T.own ≠ L S μ T.cross

/-- **The metric can tell who loses**, if the two groups may have different later powers. This is a
weaker demand than `AxiomTellsTrades`: the values may differ only because a loss of the weaker
counts more than a loss of the stronger. A metric that adds up bits fails it.

* `L`: the metric

The result is a proposition. -/
def AxiomTellsLosers (L : LongMetric) : Prop :=
  ∃ (S : Type) (μ : Prospect S) (T : Trade μ), μ.Ok ∧ L S μ T.own ≠ L S μ T.cross

/-- with `AxiomMoments` the metric cannot tell the two versions apart.

* `h`: `Pool.AxiomMoments L`
* `L`: the metric (implicit), `h`: the axiom

The result is `¬ AxiomTellsTrades L`. -/
theorem AxiomMoments.not_tellsTrades {L : LongMetric} (h : AxiomMoments L) : ¬ AxiomTellsTrades L :=
  fun ⟨_, _, T, hμ, hT, hne⟩ => hne (h.trade hμ T hT)

/-- first over the humans, the metric can tell who loses, for all numbers of the family.

* `p`: the numbers

The result is `AxiomTellsLosers`. -/
theorem htc_tellsLosers (p : Exps) : AxiomTellsLosers (humansTimeChance p) := by
  have hμ := pure_ok (clock_ok p.r_pos)
  refine ⟨Bool, _, clockTrade p.r_pos 0 1 0 2, hμ, ?_⟩
  have hP := (clockTrade p.r_pos 0 1 0 2).own_peopled
  have hP' := (clockTrade p.r_pos 0 1 0 2).cross_peopled
  rw [clockTrade_own] at hP ⊢
  rw [clockTrade_cross] at hP' ⊢
  have key : lowOf p.ξ 1 + lowOf p.ξ (2 - 1) < lowOf p.ξ (1 - 1) + lowOf p.ξ 2 := by
    have h := transfer_lt p.ξ_pos one_pos one_pos one_pos one_pos rfl
      (by norm_num : (0 : ℝ) + 1 ≤ 2 - 1)
    rw [one_mul, one_mul, one_mul, one_mul, zero_add] at h
    rw [sub_self]
    linarith
  refine (htc_lt p hμ hP hP' (fun s => ?_) (meets_pure (Or.inr rfl)) (s := true) ?_).ne
  · rw [aggLow_two, aggLow_two]
    cases s
    exacts [le_rfl, key.le]
  · rw [aggLow_two, aggLow_two]
    exact key

/-! ### Is the version against others the worse one? -/

/-- **From equal lives, to take the later power of others is worse than to give up one's own.**
There is no chance, and without the trade both groups have the same life.

* `L`: the metric

The result is a proposition. -/
def AxiomCrossWorse (L : LongMetric) : Prop :=
  ∀ (S : Type) (c : Course S) (T : Trade (Meas.pure c)), c.Ok → T.x = T.y →
    L S (Meas.pure c) T.cross < L S (Meas.pure c) T.own

/-- **From equal lives, to take the later power of others is not better than to give up one's own.**
This is the weaker reading of `AxiomCrossWorse`; the metric of the published note has it, with
equality (`AxiomMoments.crossNotBetter`), and not the strict one (`AxiomMoments.not_crossWorse`).

* `L`: the metric

The result is a proposition. -/
def AxiomCrossNotBetter (L : LongMetric) : Prop :=
  ∀ (S : Type) (c : Course S) (T : Trade (Meas.pure c)), c.Ok → T.x = T.y →
    L S (Meas.pure c) T.cross ≤ L S (Meas.pure c) T.own

/-- **To take the later power of others is never better than to give up one's own**, whatever the
lives are before and with chance; the later power without the trade is the same in both groups.

* `L`: the metric

The result is a proposition. -/
def AxiomCrossNeverBetter (L : LongMetric) : Prop :=
  ∀ (S : Type) (μ : Prospect S) (T : Trade μ), μ.Ok → T.Level → L S μ T.cross ≤ L S μ T.own

/-- with `AxiomMoments` the version against others is not worse, since both have the same value.

* `h`: `Pool.AxiomMoments L`
* `L`: the metric (implicit), `h`: the axiom

The result is `¬ AxiomCrossWorse L`. -/
theorem AxiomMoments.not_crossWorse {L : LongMetric} (h : AxiomMoments L) : ¬ AxiomCrossWorse L :=
  fun hA => (hA Bool _ (clockTrade one_pos 0 1 0 1) (clock_ok one_pos) rfl).ne'
    (h.trade (pure_ok (clock_ok one_pos)) _ fun _ _ => rfl)

/-- with `AxiomMoments` the version against others is never better.

* `h`: `Pool.AxiomMoments L`
* `L`: the metric (implicit), `h`: the axiom

The result is `AxiomCrossNeverBetter L`. -/
theorem AxiomMoments.crossNeverBetter {L : LongMetric} (h : AxiomMoments L) :
    AxiomCrossNeverBetter L := fun _ _ T hμ hT => (h.trade hμ T hT).ge

/-- with `AxiomMoments` the version against others is not better from equal lives.

* `h`: `Pool.AxiomMoments L`
* `L`: the metric (implicit), `h`: the axiom

The result is `AxiomCrossNotBetter L`. -/
theorem AxiomMoments.crossNotBetter {L : LongMetric} (h : AxiomMoments L) :
    AxiomCrossNotBetter L :=
  fun _ _ T hc he => (h.trade (pure_ok hc) T fun s _ => congrFun he s).ge

/-! ### The metric of the published note -/

/-- **The metric of the published note, for all its numbers**: in each situation only the numbers of
humans count; so it cannot tell the two versions of a trade apart; it can tell a loss of stronger
from a loss of weaker humans; and the version against others is not worse, and never better.

* `p`: the numbers `ξ`, `η`, `κ`, `r`

The result is the conjunction of the verdicts. -/
theorem noteLong_trades (p : LongPar) : AxiomMoments (noteLong p) ∧
    ¬ AxiomTellsTrades (noteLong p) ∧ AxiomTellsLosers (noteLong p) ∧
    ¬ AxiomCrossWorse (noteLong p) ∧ AxiomCrossNotBetter (noteLong p) ∧
    AxiomCrossNeverBetter (noteLong p) :=
  have h := htc_moments (noteExps p)
  ⟨h, h.not_tellsTrades, htc_tellsLosers (noteExps p), h.not_crossWorse, h.crossNotBetter,
    h.crossNeverBetter⟩

end Pool

end SafeAgents

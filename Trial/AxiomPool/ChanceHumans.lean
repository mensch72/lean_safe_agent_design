import Trial.AxiomPool.Chance

/-!
# The pool of axioms: chance and several humans (trial, for review)

Axioms on the fates of several humans under chance, for every metric of long-term power, with
numbers of humans; and the verdicts of the order `timeChanceHumans` for the axioms of `Chance.lean`.
No axiom is required. `p` are the numbers of a metric: `ξ` over the humans, `η` over time, `θ` over
chance; the metric of the published note is `humansTimeChance` with `θ = η`.

| Axiom | the note's metric | `timeChanceHumans` | `timeHumansChance` |
|---|---|---|---|
| `AxiomStatewise`: dominance outcome by outcome | holds | exactly if `ξ = θ` | holds |
| `AxiomMixing`: a common part of two lotteries | holds | exactly if `ξ = θ` | holds |
| `AxiomFairCoin`: a fair coin is not worse | holds | exactly if `θ ≤ ξ` | holds |
| `AxiomFairCoinBetter`: it is better | fails | exactly if `θ < ξ` | fails |
| `AxiomCommonFate`: a common fate is not worse | exactly if `η ≤ ξ` | holds | exactly if `θ ≤ ξ` |
| `AxiomNoCatastrophe`: it is not better | exactly if `ξ ≤ η` | holds | exactly if `ξ ≤ θ` |
| `AxiomEqualWorlds`: equal worlds | holds | holds | holds |
| `AxiomGroups`: two groups fix the whole | exactly if `ξ = η` | holds | exactly if `ξ = θ` |

`humansTimeChance` with any `θ` has the verdicts of the first column for the first four axioms and
for `AxiomEqualWorlds`; it meets `AxiomGroups` exactly if `ξ = η = θ` (`htc_groups_iff`), and
`AxiomCommonFate` only if `θ ≤ ξ`, `AxiomNoCatastrophe` only if `ξ ≤ θ`. The strict readings
`AxiomCommonFateBetter` and `AxiomNoCatastropheBetter` hold for the note's metric exactly if `η < ξ`
and exactly if `ξ < η`. The proofs of the last four rows are in `ChanceFates.lean`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. For review: the
axioms, that is every definition whose name begins with `Axiom`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births

namespace Pool

variable {S T Ω X H : Type} {L : LongMetric}

/-! ### First over time, then over chance, then over the humans -/

/-- one life with a coin beside the prospect.

* `S`: the situations (implicit)
* `hμ`: `μ.Ok`
* `p`: the numbers
* `μ`: the prospect (implicit), `hμ`: a probability law without negative times
* `z`: the life on pairs of the coin and the situation

The result is the mean of the two values without logarithms. -/
theorem own_toss (p : Exps) {μ : Prospect S} (hμ : μ.Ok) (z : Bool × S → ℝ) :
    lowOf p.θ (ownPower p (coinBeside μ) z) = (lowOf p.θ (ownPower p μ fun s => z (true, s)) +
      lowOf p.θ (ownPower p μ fun s => z (false, s))) / 2 := by
  rw [← own_relabel p (Prod.mk true), ← own_relabel p (Prod.mk false), ownPower, ownPower, ownPower,
    lowOf_overChance p.θ_pos.ne' (ok_toss hμ).prob, coinBeside, expect_mix,
    lowOf_overChance p.θ_pos.ne' (ok_relabel _ hμ).prob,
    lowOf_overChance p.θ_pos.ne' (ok_relabel _ hμ).prob]
  ring

/-- the order time, chance, humans without the logarithm.

* `S`: the situations (implicit)
* `hm`: `Pool.Peopled m`
* `p`, `μ`: the numbers and the prospect
* `m`: the population (implicit), `hm`: somebody is there, with positive numbers

The result is the sum of `ω 2^(−ξ own)` over the players. -/
theorem low_tch (p : Exps) (μ : Prospect S) {m : Population (S → ℝ)} (hm : Peopled m) :
    lowOf p.ξ (timeChanceHumans p S μ m) =
      (m.map fun q => q.1 * lowOf p.ξ (ownPower p μ q.2)).sum :=
  low_humans p.ξ_pos.ne' hm (ownPower p μ)

/-- **The coin in the order time, chance, humans.** With `X`, `Y` for `2^(−θ own)` of the two lives
and `q = ξ/θ`, fixing who gives `X^q + Y^q` where the coin gives `2 ((X+Y)/2)^q`.

* `S`: the situations (implicit)
* `hμ`, `hω`, `hm`: `μ.Ok`; `0 < ω`; `Lives.PosNumbers m`
* `p`: the numbers
* `μ`: the prospect (implicit), `hμ`: a probability law without negative times
* `ω`: the number of humans of each group (implicit), `hω`: positive
* `x`, `y`: the lives
* `m`: the others (implicit), `hm`: positive numbers

The result: the difference of the two values without logarithms is `ω` times the difference of these
numbers. -/
theorem tch_toss (p : Exps) {μ : Prospect S} (hμ : μ.Ok) {ω : ℝ} (hω : 0 < ω) (x y : S → ℝ)
    {m : Population (S → ℝ)} (hm : PosNumbers m) :
    lowOf p.ξ (timeChanceHumans p S μ (duo ω x y m)) - lowOf p.ξ (timeChanceHumans p (Bool × S)
      (coinBeside μ) (duo ω (turn x y) (turn y x) (pull Prod.snd m))) =
    ω * (lowOf p.θ (ownPower p μ x) ^ (p.ξ / p.θ) + lowOf p.θ (ownPower p μ y) ^ (p.ξ / p.θ) -
      2 * ((lowOf p.θ (ownPower p μ x) + lowOf p.θ (ownPower p μ y)) / 2) ^ (p.ξ / p.θ)) := by
  have hθ := p.θ_pos.ne'
  have e1 : lowOf p.ξ (ownPower p (coinBeside μ) (turn x y)) =
      ((lowOf p.θ (ownPower p μ x) + lowOf p.θ (ownPower p μ y)) / 2) ^ (p.ξ / p.θ) := by
    rw [← lowOf_rpow hθ, own_toss p hμ]
    rfl
  have e2 : lowOf p.ξ (ownPower p (coinBeside μ) (turn y x)) =
      ((lowOf p.θ (ownPower p μ x) + lowOf p.θ (ownPower p μ y)) / 2) ^ (p.ξ / p.θ) := by
    rw [← lowOf_rpow hθ, own_toss p hμ, add_comm (lowOf p.θ (ownPower p μ x))]
    rfl
  have e3 : ∀ z : S → ℝ, ownPower p (coinBeside μ) (fun a => z a.2) = ownPower p μ z := fun z =>
    lowOf_inj hθ (by rw [own_toss p hμ]; ring)
  rw [low_tch p μ (duo_peopled hω x y hm), low_tch p _ (duo_peopled hω _ _ (pull_pos _ hm)), duo,
    duo, pull, lowOf_rpow hθ, lowOf_rpow hθ]
  simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_map, Function.comp_def, e1, e2, e3]
  ring

/-- the smallest case of `tch_toss`: one situation for ever, one human in each group, powers 0, 1.

* `p`: the numbers

The result: two numbers `X ≠ Y`, both positive, and the lives for which `tch_toss` compares them. -/
theorem tch_toss_example (p : Exps) : ∃ X Y : ℝ, 0 < X ∧ 0 < Y ∧ X ≠ Y ∧
    timeChanceHumans p Unit (Meas.pure (.stay ())) {(1, fun _ => 0)} <
      timeChanceHumans p Unit (Meas.pure (.stay ())) {(1, fun _ => 1)} ∧
    lowOf p.ξ (timeChanceHumans p Unit (Meas.pure (.stay ())) (duo 1 (fun _ => 0) (fun _ => 1) 0)) -
      lowOf p.ξ (timeChanceHumans p (Bool × Unit) (coinBeside (Meas.pure (.stay ())))
        (duo 1 (turn (fun _ => 0) fun _ => 1) (turn (fun _ => 1) fun _ => 0) (pull Prod.snd 0))) =
      1 * (X ^ (p.ξ / p.θ) + Y ^ (p.ξ / p.θ) - 2 * ((X + Y) / 2) ^ (p.ξ / p.θ)) := by
  refine ⟨_, _, lowOf_pos _ _, lowOf_pos _ _, fun h => ?_, ?_, tch_toss p (ok_stay ()) one_pos
    (fun _ => 0) (fun _ => 1) fun q hq => absurd hq (Multiset.notMem_zero q)⟩
  · have := lowOf_inj p.θ_pos.ne' h
    rw [own_stay, own_stay] at this
    linarith
  · rw [single_tch, single_tch, own_stay, own_stay]
    linarith

/-- the empty population has positive numbers of humans.

* `X`: what a human can have (implicit)

The result is `PosNumbers 0`. -/
theorem pos_zero : PosNumbers (0 : Population X) := fun q hq => absurd hq (Multiset.notMem_zero q)

/-- **First over time, then over chance, then over the humans ignores a common part of two lotteries
exactly if `ξ = θ`.**

* `p`: the numbers

The result is the equivalence. -/
theorem tch_mixing_iff (p : Exps) : AxiomMixing (timeChanceHumans p) ↔ p.ξ = p.θ := by
  refine ⟨fun h => ?_, fun h S m μ ν lam t hm hμ hν hl h0 h1 => ?_⟩
  · obtain ⟨X, Y, hX, hY, hne, -, e⟩ := tch_toss_example p
    rw [mixing_toss h (tch_streams p) (ok_stay ()) one_pos _ _ pos_zero, sub_self, one_mul] at e
    by_contra hq
    exact pow_mean_ne (div_pos p.ξ_pos p.θ_pos)
      (fun hq' => hq ((div_eq_one_iff_eq p.θ_pos.ne').1 hq')) hX hY hne (by linarith)
  · rw [tch_eq_thc h (ok_mix hν hl h0.le h1) hm, tch_eq_thc h (ok_mix hμ hl h0.le h1) hm,
      tch_eq_thc h hμ hm, tch_eq_thc h hν hm]
    exact thc_mixing p S m μ ν lam t hm hμ hν hl h0 h1

/-- **First over time, then over chance, then over the humans meets dominance outcome by outcome
exactly if `ξ = θ`.**

* `p`: the numbers

The result is the equivalence. -/
theorem tch_statewise_iff (p : Exps) : AxiomStatewise (timeChanceHumans p) ↔ p.ξ = p.θ := by
  refine ⟨fun h => ?_, fun h Ω S T ν f g m n hν hO hm hn hd => ?_⟩
  · obtain ⟨X, Y, hX, hY, hne, -, e⟩ := tch_toss_example p
    rw [statewise_toss h (tch_streams p) (ok_stay ()) one_pos _ _ pos_zero, sub_self,
      one_mul] at e
    by_contra hq
    exact pow_mean_ne (div_pos p.ξ_pos p.θ_pos)
      (fun hq' => hq ((div_eq_one_iff_eq p.θ_pos.ne').1 hq')) hX hY hne (by linarith)
  · have ok : ∀ {U : Type} (k : Ω → Course U), (∀ a ∈ ν.support, (k a).Ok) →
        Prospect.Ok (Meas.map k ν) := fun k hk => ⟨hν.map k, fun c hc => by
      obtain ⟨a, ha, rfl⟩ := exists_of_mem_support_map hc
      exact hk a ha⟩
    rw [tch_eq_thc h (ok g fun a ha => (hO a ha).2) hn,
      tch_eq_thc h (ok f fun a ha => (hO a ha).1) hm]
    refine thc_statewise p Ω S T ν f g m n hν hO hm hn fun a ha => ?_
    obtain ⟨n', hn', e, h'⟩ := hd a ha
    rw [tch_eq_thc h (ok_pure (hO a ha).2) hn', tch_eq_thc h (ok_pure (hO a ha).1) hm] at h'
    exact ⟨n', hn', e, h'⟩

/-- **First over time, then over chance, then over the humans: the coin is not worse exactly if
`θ ≤ ξ`.**

* `p`: the numbers

The result is the equivalence. -/
theorem tch_fairCoin_iff (p : Exps) : AxiomFairCoin (timeChanceHumans p) ↔ p.θ ≤ p.ξ := by
  refine ⟨fun h => ?_, fun h S μ ω x y m hμ hω hm hxy => ?_⟩
  · obtain ⟨X, Y, hX, hY, hne, h1, e⟩ := tch_toss_example p
    have h2 := (low_le_iff p.ξ_pos).2 (h Unit _ 1 _ _ 0 (ok_stay ()) one_pos pos_zero h1)
    by_contra hq
    have := lt_pow_mean (div_pos p.ξ_pos p.θ_pos) ((div_lt_one p.θ_pos).2 (not_le.1 hq)) hX hY hne
    linarith
  · have e := tch_toss p hμ hω x y hm
    rw [single_tch, single_tch] at hxy
    rw [← low_le_iff p.ξ_pos, ← sub_nonneg, e]
    refine mul_nonneg hω.le (sub_nonneg.2 ?_)
    rcases h.eq_or_lt with h | h
    · rw [h, div_self p.ξ_pos.ne', Real.rpow_one, Real.rpow_one, Real.rpow_one]
      linarith
    · exact (pow_mean_lt ((one_lt_div p.θ_pos).2 h) (lowOf_pos _ _) (lowOf_pos _ _)
        fun h' => hxy.ne (lowOf_inj p.θ_pos.ne' h')).le

/-- **First over time, then over chance, then over the humans: the coin is better exactly if
`θ < ξ`.**

* `p`: the numbers

The result is the equivalence. -/
theorem tch_fairCoinBetter_iff (p : Exps) :
    AxiomFairCoinBetter (timeChanceHumans p) ↔ p.θ < p.ξ := by
  refine ⟨fun h => ?_, fun h S μ ω x y m hμ hω hm hxy => ?_⟩
  · obtain ⟨X, Y, hX, hY, hne, h1, e⟩ := tch_toss_example p
    have h2 := (lowOf_lt_iff p.ξ_pos).2 (h Unit _ 1 _ _ 0 (ok_stay ()) one_pos pos_zero h1)
    by_contra hq
    rcases (not_lt.1 hq).eq_or_lt with h' | h'
    · rw [h', div_self p.θ_pos.ne', Real.rpow_one, Real.rpow_one, Real.rpow_one] at e
      rw [h'] at h2
      linarith
    · have := lt_pow_mean (div_pos p.ξ_pos p.θ_pos) ((div_lt_one p.θ_pos).2 h') hX hY hne
      linarith
  · have e := tch_toss p hμ hω x y hm
    rw [single_tch, single_tch] at hxy
    rw [← lowOf_lt_iff p.ξ_pos, ← sub_pos, e]
    exact mul_pos hω (sub_pos.2 (pow_mean_lt ((one_lt_div p.θ_pos).2 h) (lowOf_pos _ _)
      (lowOf_pos _ _) fun h' => hxy.ne (lowOf_inj p.θ_pos.ne' h')))

/-! ### Two prospects that give every human the same chances -/

/-- **A common fate is not worse**: of two prospects that give every human the same chances, the one
in which all fare alike is not worse. Reading: "not worse"; "the same chances" means the same law of
the course of the human's powers; every player keeps its number of humans.

* `L`: the metric

In the statement `x h` is the life of player `h` in the first world and `y` everybody's life in the
second one. The result is a proposition; it excludes `timeHumansChance` with `ξ < θ`. The strict
reading for the simplest model is `AxiomCommonFateBetter`. -/
def AxiomCommonFate (L : LongMetric) : Prop := ∀ (S T H : Type) [Fintype H] [Nonempty H]
  (μ : Prospect S) (ν : Prospect T) (ω : H → ℝ) (x : H → S → ℝ) (y : T → ℝ), μ.Ok → ν.Ok →
  (∀ h, 0 < ω h) → (∀ h, relabel (x h) μ = relabel y ν) →
  L S μ (players ω x) ≤ L T ν (players ω fun _ => y)

/-- **A chance that all are weak together is not better**: of two prospects that give every human
the same chances, the one in which all fare alike, so that all are weak together if one is, is not
better than the other. Readings as in `AxiomCommonFate`.

* `L`: the metric

The result is a proposition; it excludes `timeHumansChance` with `θ < ξ`. The strict reading for the
simplest model is `AxiomNoCatastropheBetter`. -/
def AxiomNoCatastrophe (L : LongMetric) : Prop := ∀ (S T H : Type) [Fintype H] [Nonempty H]
  (μ : Prospect S) (ν : Prospect T) (ω : H → ℝ) (x : H → S → ℝ) (y : T → ℝ), μ.Ok → ν.Ok →
  (∀ h, 0 < ω h) → (∀ h, relabel (x h) μ = relabel y ν) →
  L T ν (players ω fun _ => y) ≤ L S μ (players ω x)

/-- the life with the power `u` after heads and `v` after tails.

* `u`, `v`: the powers
* `b`: how the coin fell

The result is a power. -/
def headTail (u v : ℝ) (b : Bool) : ℝ := bif b then u else v

/-- a fair coin, after which everything stays as it is for ever.

The result is a prospect on the two outcomes of the coin. -/
noncomputable def evenCoin : Prospect Bool :=
  mixLaw (1 / 2) (Meas.pure (.stay true)) (Meas.pure (.stay false))

/-- **A common fate is better**, for the simplest model: a fair coin decides whether the first
player has the power `u` or `v`; it is better if the second player has the same than if it has the
other one of the two powers.

* `L`: the metric

In the statement `a` and `b` are the numbers of humans of the two players. The result is a
proposition. -/
def AxiomCommonFateBetter (L : LongMetric) : Prop := ∀ a b u v : ℝ, 0 < a → 0 < b → u ≠ v →
  L Bool evenCoin {(a, headTail u v), (b, headTail v u)} <
    L Bool evenCoin {(a, headTail u v), (b, headTail u v)}

/-- **A chance that all are weak together is worse**, for the simplest model: as
`AxiomCommonFateBetter`, with the other order.

* `L`: the metric

The result is a proposition. -/
def AxiomNoCatastropheBetter (L : LongMetric) : Prop := ∀ a b u v : ℝ, 0 < a → 0 < b → u ≠ v →
  L Bool evenCoin {(a, headTail u v), (b, headTail u v)} <
    L Bool evenCoin {(a, headTail u v), (b, headTail v u)}

/-- the coin is a prospect.

The result is `Prospect.Ok`. -/
theorem ok_evenCoin : evenCoin.Ok := ok_mix (ok_stay _) (ok_stay _) (by norm_num) (by norm_num)

/-- **The metric adds up powers of two sums over the humans**, on a prospect with two situations.

* `L`, `μ`: the metric and the prospect
* `θ`, `ξ`, `k`: the exponents over the sum and over the humans, and a factor

The result is a proposition: `2^(−θ L) = k (Z₁^(θ/ξ) + Z₂^(θ/ξ))` with `Z = ∑ ω 2^(−ξ x)`. -/
def TwoPoint (L : LongMetric) (μ : Prospect Bool) (θ ξ k : ℝ) : Prop :=
  ∀ m : Population (Bool → ℝ), Peopled m → lowOf θ (L Bool μ m) =
    k * (aggLow ξ (profile m true) ^ (θ / ξ) + aggLow ξ (profile m false) ^ (θ / ξ))

/-- the coin, for a metric that takes the step over chance last.

* `L`: the metric (implicit)
* `hθ`: `0 < θ`
* `θ`, `ξ`, `c`: the exponents and a constant (implicit), `hθ`: `θ` is positive
* `hL`: chance comes last
* `h`: in a situation that lasts for ever the metric is the power of the humans, plus `c`

The result is `TwoPoint`. -/
theorem ChanceLast.twoPoint {θ ξ c : ℝ} (hθ : 0 < θ) (hL : ChanceLast θ L)
    (h : ∀ (s : Bool) (m : Population (Bool → ℝ)), Peopled m →
      L Bool (Meas.pure (.stay s)) m = overHumans ξ (profile m s) + c) :
    TwoPoint L evenCoin θ ξ (lowOf θ c / 2) := fun m hm => by
  have e : ∀ s, lowOf θ (overHumans ξ (profile m s)) = aggLow ξ (profile m s) ^ (θ / ξ) :=
    fun s => lowOf_levelL_rpow _ _ (aggLow_pos ξ (hm.map fun x : Bool → ℝ => x s).ne
      (hm.map fun x : Bool → ℝ => x s).pos)
  rw [hL, lowOf_overChance hθ.ne' ok_evenCoin.prob, evenCoin, expect_mix, Meas.expect_pure,
    Meas.expect_pure, h _ _ hm, h _ _ hm, lowOf_add, lowOf_add, e, e]
  ring

/-- the step over time in a situation that lasts for ever.

* `S`: the situations (implicit)
* `p`, `x`, `s`: the numbers, the powers and the situation

The result is the power there, plus the constant `levelL η κ`. -/
theorem time_stay (p : Exps) (x : S → ℝ) (s : S) :
    overTime p.η p.r p.κ x (.stay s) = x s + levelL p.η p.κ := by
  rw [overTime, Course.total, levelL_mul _ p.κ_pos (lowOf_pos _ _), levelL_lowOf p.η_pos.ne',
    add_comm]

/-- the coin, first over the humans.

* `p`: the numbers

The result is `TwoPoint` with the exponents `θ` and `ξ`. -/
theorem htc_twoPoint (p : Exps) :
    TwoPoint (humansTimeChance p) evenCoin p.θ p.ξ (lowOf p.θ (levelL p.η p.κ) / 2) :=
  (htc_last p).twoPoint p.θ_pos fun s m _ => (htc_pure p _ m).trans (time_stay p _ s)

/-- the coin, first over time, then over the humans.

* `p`: the numbers

The result is `TwoPoint` with the exponents `θ` and `ξ`. -/
theorem thc_twoPoint (p : Exps) :
    TwoPoint (timeHumansChance p) evenCoin p.θ p.ξ (lowOf p.θ (levelL p.η p.κ) / 2) :=
  (thc_last p).twoPoint p.θ_pos fun s m hm => by
    have hs : Peopled (profile m s) := hm.map fun x : Bool → ℝ => x s
    have e : (m.map fun q => (q.1, overTime p.η p.r p.κ q.2 (.stay s))) =
        raise (levelL p.η p.κ) (profile m s) := by
      rw [raise, profile, Multiset.map_map]
      exact Multiset.map_congr rfl fun q _ => congrArg (Prod.mk q.1) (time_stay p q.2 s)
    rw [thc_pure, e, overHumans, aggOf, aggLow_raise,
      levelL_mul _ (lowOf_pos _ _) (aggLow_pos p.ξ hs.ne hs.pos), levelL_lowOf p.ξ_pos.ne',
      add_comm]
    rfl

/-- the two worlds of the coin, for a metric as in `TwoPoint`.

* `L`: the metric (implicit)
* `a`, `b`: a number (implicit)
* `u`, `v`: a number
* `ha`, `hb`: `0 < a`; `0 < b`
* `μ`, `θ`, `ξ`, `k`: the prospect, the exponents and the factor (implicit)
* `h`: `TwoPoint`; `a`, `b`, `ha`, `hb`: the numbers of humans, positive; `u`, `v`: the powers

The result: `2^(−θ L)` of the world with different fates, and of the one with a common fate. -/
theorem TwoPoint.fates {μ : Prospect Bool} {θ ξ k : ℝ} (h : TwoPoint L μ θ ξ k) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (u v : ℝ) :
    lowOf θ (L Bool μ {(a, headTail u v), (b, headTail v u)}) =
        k * ((a * lowOf ξ u + b * lowOf ξ v) ^ (θ / ξ) +
          (a * lowOf ξ v + b * lowOf ξ u) ^ (θ / ξ)) ∧
      lowOf θ (L Bool μ {(a, headTail u v), (b, headTail u v)}) =
        k * (((a + b) * lowOf ξ u) ^ (θ / ξ) + ((a + b) * lowOf ξ v) ^ (θ / ξ)) := by
  have e : ∀ (x y : Bool → ℝ) (s : Bool), profile {(a, x), (b, y)} s = {(a, x s), (b, y s)} :=
    fun _ _ _ => rfl
  rw [h _ (pair_peopled ha hb _ _), h _ (pair_peopled ha hb _ _), e, e, e, e, low_pair, low_pair,
    low_pair, low_pair, add_mul, add_mul]
  exact ⟨rfl, rfl⟩

/-- which of the two worlds of the coin is better depends on the sign of `θ − ξ`.

* `L`: the metric (implicit)
* `hθ`, `hξ`, `hk`: `0 < θ`; `0 < ξ`; `0 < k`
* `θ`, `ξ`, `k`: the exponents and the factor (implicit); `hθ`, `hξ`, `hk`: positive
* `h`: `TwoPoint` for the coin

The result: a common fate is better exactly if `θ < ξ`, and worse exactly if `ξ < θ`. -/
theorem TwoPoint.better {θ ξ k : ℝ} (hθ : 0 < θ) (hξ : 0 < ξ) (hk : 0 < k)
    (h : TwoPoint L evenCoin θ ξ k) :
    (AxiomCommonFateBetter L ↔ θ < ξ) ∧ (AxiomNoCatastropheBetter L ↔ ξ < θ) := by
  have key : ∀ a b u v : ℝ, 0 < a → 0 < b → u ≠ v →
      (θ < ξ → L Bool evenCoin {(a, headTail u v), (b, headTail v u)} <
        L Bool evenCoin {(a, headTail u v), (b, headTail u v)}) ∧
      (ξ < θ → L Bool evenCoin {(a, headTail u v), (b, headTail u v)} <
        L Bool evenCoin {(a, headTail u v), (b, headTail v u)}) := fun a b u v ha hb huv => by
    obtain ⟨e1, e2⟩ := h.fates ha hb u v
    have hA := lowOf_pos ξ u
    have hB := lowOf_pos ξ v
    have h0 := div_pos hθ hξ
    have hne : lowOf ξ u ≠ lowOf ξ v := fun h' => huv (lowOf_inj hξ.ne' h')
    generalize lowOf ξ u = A at *
    generalize lowOf ξ v = B at *
    have ha' : 0 < a + b := add_pos ha hb
    refine ⟨fun hq => (lowOf_lt_iff hθ).1 ?_, fun hq => (lowOf_lt_iff hθ).1 ?_⟩ <;>
    rw [e1, e2] <;> refine mul_lt_mul_of_pos_left ?_ hk
    · have hq := (div_lt_one hξ).2 hq
      rcases lt_or_gt_of_ne hne with hAB | hAB
      · exact spread_pow h0 hq (by positivity) (by nlinarith) (by nlinarith) (by ring)
      · rw [add_comm (((a + b) * A) ^ (θ / ξ))]
        exact spread_pow h0 hq (by positivity) (by nlinarith) (by nlinarith) (by ring)
    · have hq := (one_lt_div hξ).2 hq
      rcases lt_or_gt_of_ne hne with hAB | hAB
      · exact pow_spread hq (by positivity) (by nlinarith) (by nlinarith) (by ring)
      · rw [add_comm (((a + b) * A) ^ (θ / ξ))]
        exact pow_spread hq (by positivity) (by nlinarith) (by nlinarith) (by ring)
  have eq : θ = ξ → L Bool evenCoin {(1, headTail 0 1), (1, headTail 1 0)} =
      L Bool evenCoin {(1, headTail 0 1), (1, headTail 0 1)} := fun hq => by
    obtain ⟨e1, e2⟩ := h.fates one_pos one_pos 0 1
    refine lowOf_inj hθ.ne' ?_
    rw [e1, e2, hq, div_self hξ.ne', Real.rpow_one, Real.rpow_one, Real.rpow_one, Real.rpow_one]
    ring
  refine ⟨⟨fun h' => ?_, fun hq a b u v ha hb huv => (key a b u v ha hb huv).1 hq⟩,
    ⟨fun h' => ?_, fun hq a b u v ha hb huv => (key a b u v ha hb huv).2 hq⟩⟩
  · have h1 := h' 1 1 0 1 one_pos one_pos zero_ne_one
    rcases lt_trichotomy θ ξ with hq | hq | hq
    · exact hq
    · exact absurd (eq hq) h1.ne
    · exact absurd ((key 1 1 0 1 one_pos one_pos zero_ne_one).2 hq) h1.not_gt
  · have h1 := h' 1 1 0 1 one_pos one_pos zero_ne_one
    rcases lt_trichotomy θ ξ with hq | hq | hq
    · exact absurd ((key 1 1 0 1 one_pos one_pos zero_ne_one).1 hq) h1.not_gt
    · exact absurd (eq hq) h1.ne'
    · exact hq

/-- **For the metric of the published note a common fate is better exactly if `η < ξ`, and worse
exactly if `ξ < η`**, in the simplest model.

* `p`: the numbers

The result is the two equivalences. -/
theorem note_fateBetter_iff (p : LongPar) : (AxiomCommonFateBetter (noteLong p) ↔ p.η < p.ξ) ∧
    (AxiomNoCatastropheBetter (noteLong p) ↔ p.ξ < p.η) :=
  (htc_twoPoint (noteExps p)).better p.η_pos p.ξ_pos (half_pos (lowOf_pos _ _))

end Pool

end SafeAgents

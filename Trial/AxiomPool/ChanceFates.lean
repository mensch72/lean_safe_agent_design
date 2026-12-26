import Trial.AxiomPool.ChanceHumans

/-!
# The pool of axioms: common fates, equal worlds, groups side by side (trial, for review)

This file proves the verdicts on `AxiomCommonFate` and `AxiomNoCatastrophe` of `ChanceHumans.lean`,
and states two axioms on several humans, for every metric of long-term power, with numbers of
humans:

* `AxiomEqualWorlds`: where all humans live the same life, the metric ranks as it does for one of
  them alone. All three orders meet it, for all numbers.
* `AxiomGroups`: the values of two groups in one world fix the value of the whole. The metric of the
  published note meets it exactly if `ξ = η` (`note_groups_iff`).

The table of all verdicts is in `ChanceHumans.lean`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. For review: the two
axioms.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births

namespace Pool

variable {S T Ω X H : Type} {L : LongMetric}

/-! ### A common fate -/

/-- the power of a weighted sum against the weighted sum of the powers.

* `[Fintype H]`, `[Nonempty H]`: `H` is finite; `H` is not empty
* `hω`, `hl`, `h0`: `∀ (h : H), 0 < ω h`; `∀ (h : H), 0 < l h`; `0 < q`
* `H`: the players (implicit)
* `ω`: the numbers of humans (implicit), `hω`: positive
* `l`: a number for each player (implicit), `hl`: positive
* `q`: the exponent (implicit), `h0`: positive

The result: with `O = ∑ ω`, `O^q ∑ (ω/O) l^q` is at most `(∑ ω l)^q` for `q ≤ 1`, and at least that
for `1 ≤ q`. -/
theorem weighted_pow [Fintype H] [Nonempty H] {ω : H → ℝ} (hω : ∀ h, 0 < ω h) {l : H → ℝ}
    (hl : ∀ h, 0 < l h) {q : ℝ} (h0 : 0 < q) :
    (q ≤ 1 → ∑ h, (∑ h, ω h) ^ q * (ω h / ∑ h, ω h) * l h ^ q ≤ (∑ h, ω h * l h) ^ q) ∧
      (1 ≤ q → (∑ h, ω h * l h) ^ q ≤ ∑ h, (∑ h, ω h) ^ q * (ω h / ∑ h, ω h) * l h ^ q) := by
  have hO : 0 < ∑ h, ω h := Finset.sum_pos (fun h _ => hω h) Finset.univ_nonempty
  have hw : ∀ h ∈ Finset.univ, 0 ≤ ω h / ∑ h, ω h := fun h _ => (div_pos (hω h) hO).le
  have h1 : ∑ h, ω h / ∑ h, ω h = 1 := by rw [← Finset.sum_div, div_self hO.ne']
  have hm : ∀ h ∈ Finset.univ, l h ∈ Set.Ici (0 : ℝ) := fun h _ => (hl h).le
  have e1 : (∑ h, ω h * l h) ^ q = (∑ h, ω h) ^ q * (∑ h, ω h / (∑ h, ω h) * l h) ^ q := by
    rw [← Real.mul_rpow hO.le (Finset.sum_nonneg fun h hh => mul_nonneg (hw h hh) (hl h).le),
      Finset.mul_sum]
    refine congrArg (· ^ q) (Finset.sum_congr rfl fun h _ => ?_)
    rw [← mul_assoc, mul_div_cancel₀ _ hO.ne']
  have e2 : ∑ h, (∑ h, ω h) ^ q * (ω h / ∑ h, ω h) * l h ^ q =
      (∑ h, ω h) ^ q * ∑ h, ω h / (∑ h, ω h) * l h ^ q := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => mul_assoc _ _ _
  rw [e1, e2]
  exact ⟨fun hq => mul_le_mul_of_nonneg_left
      ((Real.concaveOn_rpow h0.le hq).le_map_sum hw h1 hm) (Real.rpow_nonneg hO.le _),
    fun hq => mul_le_mul_of_nonneg_left
      ((convexOn_rpow hq).map_sum_le hw h1 hm) (Real.rpow_nonneg hO.le _)⟩

/-- **Different fates against a common one**, for any way `Λ` of adding up over time and chance.

* `H`: the players (implicit)
* `[Fintype H]`, `[Nonempty H]`: `H` is finite; `H` is not empty
* `Λ`: a function of a table of numbers (implicit)
* `W`: a number (implicit)
* `hθ`, `hξ`, `hω`: `0 < θ`; `0 < ξ`; `∀ (h : H), 0 < ω h`
* `Y`: what is added up over (implicit); `Λ`: the sum (implicit)
* `hmono`, `hsum`: `Λ` is monotone, and linear for finite sums over the players
* `θ`, `ξ`: the exponents (implicit), `hθ`, `hξ`: positive
* `ω`: the numbers of humans (implicit), `hω`: positive
* `z`: the power of each player at each place; `W`: a number (implicit)
* `hW`: for every player alone the sum of `2^(−θ z)` is `W`

The result: `(∑ ω)^(θ/ξ) W`, the value of a common fate, is at most the value of different fates for
`θ ≤ ξ`, and at least that for `ξ ≤ θ`. -/
theorem fates_of {Y : Type} [Fintype H] [Nonempty H] {Λ : (Y → ℝ) → ℝ}
    (hmono : ∀ f g : Y → ℝ, (∀ u, f u ≤ g u) → Λ f ≤ Λ g)
    (hsum : ∀ (a : H → ℝ) (f : H → Y → ℝ), Λ (fun u => ∑ h, a h * f h u) = ∑ h, a h * Λ (f h))
    {θ ξ W : ℝ} (hθ : 0 < θ) (hξ : 0 < ξ) {ω : H → ℝ} (hω : ∀ h, 0 < ω h) (z : H → Y → ℝ)
    (hW : ∀ h, Λ (fun u => lowOf θ (z h u)) = W) :
    (θ ≤ ξ → (∑ h, ω h) ^ (θ / ξ) * W ≤ Λ fun u => (∑ h, ω h * lowOf ξ (z h u)) ^ (θ / ξ)) ∧
      (ξ ≤ θ → Λ (fun u => (∑ h, ω h * lowOf ξ (z h u)) ^ (θ / ξ)) ≤
        (∑ h, ω h) ^ (θ / ξ) * W) := by
  have hO : 0 < ∑ h, ω h := Finset.sum_pos (fun h _ => hω h) Finset.univ_nonempty
  have e : (∑ h, ω h) ^ (θ / ξ) * W = Λ fun u => ∑ h, (∑ h, ω h) ^ (θ / ξ) * (ω h / ∑ h, ω h) *
      lowOf ξ (z h u) ^ (θ / ξ) := by
    simp only [lowOf_rpow hξ.ne']
    rw [hsum _ fun h u => lowOf θ (z h u)]
    simp only [hW]
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div, div_self hO.ne', mul_one]
  have k := fun u => weighted_pow hω (fun h => lowOf_pos ξ (z h u)) (div_pos hθ hξ)
  rw [e]
  exact ⟨fun hq => hmono _ _ fun u => (k u).1 ((div_le_one hξ).2 hq),
    fun hq => hmono _ _ fun u => (k u).2 ((one_le_div hξ).2 hq)⟩

/-- the sum over the players of a common value.

* `H`: the players (implicit)
* `[Fintype H]`: `H` is finite
* `hω`, `hξ`: `∀ (h : H), 0 < ω h`; `ξ ≠ 0`
* `ω`: the numbers of humans, `hω`: positive
* `θ`, `ξ`: the exponents (implicit), `hξ`: not 0
* `y`: the common power

The result is `(∑ ω 2^(−ξ y))^(θ/ξ) = (∑ ω)^(θ/ξ) 2^(−θ y)`. -/
theorem common_pow [Fintype H] {ω : H → ℝ} (hω : ∀ h, 0 < ω h) {θ ξ : ℝ} (hξ : ξ ≠ 0) (y : ℝ) :
    (∑ h, ω h * lowOf ξ y) ^ (θ / ξ) = (∑ h, ω h) ^ (θ / ξ) * lowOf θ y := by
  rw [← Finset.sum_mul, Real.mul_rpow (Finset.sum_nonneg fun h _ => (hω h).le) (lowOf_pos _ _).le,
    lowOf_rpow hξ]

/-- the metric of the published note without the logarithm.

* `S`: the situations (implicit)
* `hμ`, `hm`: `μ.Ok`; `Pool.Peopled m`
* `p`: the numbers
* `μ`: the prospect (implicit), `hμ`: a probability law without negative times
* `m`: the population (implicit), `hm`: somebody is there, with positive numbers

The result is `2^(−η L) = E total (∑ ω 2^(−ξ x))^(η/ξ)`. -/
theorem low_note (p : LongPar) {μ : Prospect S} (hμ : μ.Ok) {m : Population (S → ℝ)}
    (hm : Peopled m) : lowOf p.η (noteLong p S μ m) = Meas.expect μ
      (Course.total p.r p.κ fun s => aggLow p.ξ (profile m s) ^ (p.η / p.ξ)) := by
  refine (lowOf_chance_time (p := noteExps p) rfl hμ _).trans ?_
  refine congrArg (fun y => Meas.expect μ (Course.total p.r p.κ y)) (funext fun s => ?_)
  exact lowOf_levelL_rpow p.η p.ξ (aggLow_pos p.ξ (hm.map fun x : S → ℝ => x s).ne
    (hm.map fun x : S → ℝ => x s).pos)

/-- expectations and finite sums over the players change places.

* `Ω`, `H`: the outcomes, finitely many; the players (implicit)
* `[Fintype H]`: `H` is finite
* `a`: a number for each player
* `f`: a number for each player and outcome
* `μ`: the law; `a`: a factor for each player; `f`: a number for each player and outcome

The result is the equality. -/
theorem expect_players [Fintype H] (μ : Meas ℝ Ω) (a : H → ℝ) (f : H → Ω → ℝ) :
    Meas.expect μ (fun c => ∑ h, a h * f h c) = ∑ h, a h * Meas.expect μ (f h) := by
  have e := expect_agg μ (players a fun h => h) f
  simp only [players, Multiset.map_map] at e
  exact e

/-- totals and finite sums over the players change places.

* `S`, `H`: the situations, the players (implicit)
* `[Fintype H]`: `H` is finite
* `a`: a number for each player
* `f`: a number for each player and situation
* `r`, `κ`: the rate and the unit (implicit)
* `c`: the course; `a`: a factor for each player; `f`: a number for each player and situation

The result is the equality. -/
theorem total_players [Fintype H] {r κ : ℝ} (c : Course S) (a : H → ℝ) (f : H → S → ℝ) :
    c.total r κ (fun s => ∑ h, a h * f h s) = ∑ h, a h * c.total r κ (f h) := by
  have e := total_agg (r := r) (κ := κ) c (players a fun h => h) f
  simp only [players, Multiset.map_map] at e
  exact e

/-- expected totals read a prospect only through the courses of the powers.

* `S`, `T`: the situations, the situations that are read (implicit)
* `x`: a number for each situation (implicit)
* `y`: a number for each point (implicit)
* `f`: a function of a number
* `r`, `κ`: the rate and the unit (implicit)
* `μ`, `ν`: two prospects (implicit); `x`, `y`: a life in each (implicit)
* `h`: the courses of the powers have the same law; `f`: a function of a power

The result is the equality of the expected totals of `f x` and `f y`. -/
theorem expect_total_congr {r κ : ℝ} {μ : Prospect S} {ν : Prospect T} {x : S → ℝ} {y : T → ℝ}
    (h : relabel x μ = relabel y ν) (f : ℝ → ℝ) :
    (Meas.expect μ fun c => c.total r κ fun s => f (x s)) =
      Meas.expect ν fun c => c.total r κ fun t => f (y t) := by
  have e := congrArg (fun μ => Meas.expect μ (Course.total r κ f)) h
  simpa only [relabel, Meas.expect_map, total_map] using e

/-- a fair coin does not care which side is which.

* `u`, `v`: the powers after heads and after tails

The result: both lives with these two powers have the same chances. -/
theorem relabel_evenCoin (u v : ℝ) :
    relabel (headTail v u) evenCoin = relabel (headTail u v) evenCoin := by
  have e : ∀ a b : ℝ, relabel (headTail a b) evenCoin =
      mixLaw (1 / 2) (Meas.pure (.stay a)) (Meas.pure (.stay b)) := fun a b => by
    rw [relabel, evenCoin, map_mix]
    exact congrArg₂ (mixLaw (1 / 2)) Finsupp.mapDomain_single Finsupp.mapDomain_single
  rw [e, e, mixLaw, mixLaw, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, add_comm]

/-- the axioms on a common fate, for the coin.

* `L`: the metric (implicit)

The result: `AxiomCommonFate` forbids that a common fate is strictly worse for the coin, and
`AxiomNoCatastrophe` that it is strictly better. -/
theorem fate_coin : (AxiomCommonFate L → L Bool evenCoin {(1, headTail 0 1), (1, headTail 1 0)} ≤
      L Bool evenCoin {(1, headTail 0 1), (1, headTail 0 1)}) ∧
    (AxiomNoCatastrophe L → L Bool evenCoin {(1, headTail 0 1), (1, headTail 0 1)} ≤
      L Bool evenCoin {(1, headTail 0 1), (1, headTail 1 0)}) := by
  have e : ∀ x : Bool → Bool → ℝ, players (fun _ : Bool => (1 : ℝ)) x =
      {(1, x true), (1, x false)} := fun _ => rfl
  have k : ∀ h : Bool, relabel (bif h then headTail 0 1 else headTail 1 0) evenCoin =
      relabel (headTail 0 1) evenCoin := fun h => by
    cases h
    · exact relabel_evenCoin 0 1
    · rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h Bool Bool Bool evenCoin evenCoin (fun _ => 1) _ _ ok_evenCoin ok_evenCoin
      (fun _ => one_pos) k
    rwa [e, e] at this
  · have := h Bool Bool Bool evenCoin evenCoin (fun _ => 1) _ _ ok_evenCoin ok_evenCoin
      (fun _ => one_pos) k
    rwa [e, e] at this

/-- **For the metric of the published note a common fate is not worse exactly if `η ≤ ξ`, and not
better exactly if `ξ ≤ η`.**

* `p`: the numbers

The result is the two equivalences. -/
theorem note_fate_iff (p : LongPar) : (AxiomCommonFate (noteLong p) ↔ p.η ≤ p.ξ) ∧
    (AxiomNoCatastrophe (noteLong p) ↔ p.ξ ≤ p.η) := by
  have key : ∀ (S T H : Type) [Fintype H] [Nonempty H] (μ : Prospect S) (ν : Prospect T)
      (ω : H → ℝ) (x : H → S → ℝ) (y : T → ℝ), μ.Ok → ν.Ok → (∀ h, 0 < ω h) →
      (∀ h, relabel (x h) μ = relabel y ν) →
      (p.η ≤ p.ξ → noteLong p S μ (players ω x) ≤ noteLong p T ν (players ω fun _ => y)) ∧
      (p.ξ ≤ p.η → noteLong p T ν (players ω fun _ => y) ≤ noteLong p S μ (players ω x)) := by
    intro S T H _ _ μ ν ω x y hμ hν hω hx
    have e : lowOf p.η (noteLong p T ν (players ω fun _ => y)) = (∑ h, ω h) ^ (p.η / p.ξ) *
        Meas.expect ν fun c => c.total p.r p.κ fun t => lowOf p.η (y t) := by
      rw [low_note p hν (players_peopled hω _)]
      simp only [low_players, common_pow hω p.ξ_pos.ne']
      rw [← smul_eq_mul, ← Meas.expect_smul_fun]
      exact Meas.expect_congr fun c _ => total_mul _ _ c
    have k := fates_of (Λ := fun f => Meas.expect μ (Course.total p.r p.κ f)) (θ := p.η) (ξ := p.ξ)
      (ω := ω) (H := H) (W := Meas.expect ν fun c => c.total p.r p.κ fun t => lowOf p.η (y t))
      (fun f g h => Meas.expect_mono hμ.prob.1 fun c hc => total_mono p.r_pos.le p.κ_pos.le
        (hμ.timed c hc) fun s _ => h s)
      (fun a f => by
        show Meas.expect μ (fun c => c.total p.r p.κ fun u => ∑ h, a h * f h u) = _
        simp only [total_players, expect_players]) p.η_pos p.ξ_pos hω x
      (fun h => expect_total_congr (hx h) (lowOf p.η))
    rw [← low_le_iff p.η_pos (x := noteLong p S μ _),
      ← low_le_iff p.η_pos (x := noteLong p T ν _), e,
      low_note p hμ (players_peopled hω _)]
    simp only [low_players]
    exact k
  have b := note_fateBetter_iff p
  exact ⟨⟨fun h => not_lt.1 fun hq => (b.2.2 hq 1 1 0 1 one_pos one_pos zero_ne_one).not_ge
      (fate_coin.1 h), fun hq S T H _ _ μ ν ω x y h1 h2 h3 h4 =>
        (key S T H μ ν ω x y h1 h2 h3 h4).1 hq⟩,
    ⟨fun h => not_lt.1 fun hq => (b.1.2 hq 1 1 0 1 one_pos one_pos zero_ne_one).not_ge
      (fate_coin.2 h), fun hq S T H _ _ μ ν ω x y h1 h2 h3 h4 =>
        (key S T H μ ν ω x y h1 h2 h3 h4).2 hq⟩⟩

/-- first over the humans, then over time, then over chance: a common fate is not worse only if
`θ ≤ ξ`, and not better only if `ξ ≤ θ`.

* `p`: the numbers

The result is the two implications. -/
theorem htc_fate_only (p : Exps) : (AxiomCommonFate (humansTimeChance p) → p.θ ≤ p.ξ) ∧
    (AxiomNoCatastrophe (humansTimeChance p) → p.ξ ≤ p.θ) := by
  have b := (htc_twoPoint p).better p.θ_pos p.ξ_pos (half_pos (lowOf_pos _ _))
  exact ⟨fun h => not_lt.1 fun hq => (b.2.2 hq 1 1 0 1 one_pos one_pos zero_ne_one).not_ge
      (fate_coin.1 h), fun h => not_lt.1 fun hq =>
        (b.1.2 hq 1 1 0 1 one_pos one_pos zero_ne_one).not_ge (fate_coin.2 h)⟩

/-- the own long-term power reads only the law of the course of the powers.

* `S`, `T`: the situations, the situations that are read (implicit)
* `x`: a number for each situation (implicit)
* `y`: a number for each point (implicit)
* `p`: the numbers
* `μ`, `ν`: two prospects (implicit); `x`, `y`: a life in each (implicit)
* `h`: the courses of the powers have the same law

The result is the equality of the two values. -/
theorem own_congr (p : Exps) {μ : Prospect S} {ν : Prospect T} {x : S → ℝ} {y : T → ℝ}
    (h : relabel x μ = relabel y ν) : ownPower p μ x = ownPower p ν y :=
  (own_relabel p x μ fun z => z).symm.trans
    ((congrArg (fun μ => ownPower p μ fun z => z) h).trans (own_relabel p y ν fun z => z))

/-- **First over time, then over chance, then over the humans finds all prospects with the same
chances for every human equal**, for all numbers.

* `p`: the numbers

The result is both axioms. -/
theorem tch_fate (p : Exps) :
    AxiomCommonFate (timeChanceHumans p) ∧ AxiomNoCatastrophe (timeChanceHumans p) := by
  have key : ∀ (S T H : Type) [Fintype H] (μ : Prospect S) (ν : Prospect T) (ω : H → ℝ)
      (x : H → S → ℝ) (y : T → ℝ), (∀ h, relabel (x h) μ = relabel y ν) →
      timeChanceHumans p S μ (players ω x) = timeChanceHumans p T ν (players ω fun _ => y) := by
    intro S T H _ μ ν ω x y hx
    refine congrArg (overHumans p.ξ) ?_
    rw [players, players, Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun h _ => congrArg (Prod.mk (ω h)) (own_congr p (hx h))
  exact ⟨fun S T H _ _ μ ν ω x y _ _ _ hx => (key S T H μ ν ω x y hx).le,
    fun S T H _ _ μ ν ω x y _ _ _ hx => (key S T H μ ν ω x y hx).ge⟩

/-- **First over time, then over the humans, then over chance: a common fate is not worse exactly if
`θ ≤ ξ`, and not better exactly if `ξ ≤ θ`.**

* `p`: the numbers

The result is the two equivalences. -/
theorem thc_fate_iff (p : Exps) : (AxiomCommonFate (timeHumansChance p) ↔ p.θ ≤ p.ξ) ∧
    (AxiomNoCatastrophe (timeHumansChance p) ↔ p.ξ ≤ p.θ) := by
  have low : ∀ {S H : Type} [Fintype H] [Nonempty H] {μ : Prospect S} {ω : H → ℝ} (x : H → S → ℝ),
      μ.Ok → (∀ h, 0 < ω h) → lowOf p.θ (timeHumansChance p S μ (players ω x)) =
        Meas.expect μ fun c => (∑ h, ω h * lowOf p.ξ (overTime p.η p.r p.κ (x h) c)) ^
          (p.θ / p.ξ) := by
    intro S H _ _ μ ω x hμ hω
    rw [timeHumansChance, lowOf_overChance p.θ_pos.ne' hμ.prob]
    refine Meas.expect_congr fun c _ => ?_
    have hP := (players_peopled hω x).map fun x : S → ℝ => overTime p.η p.r p.κ x c
    rw [overHumans, aggOf, lowOf_levelL_rpow _ _ (aggLow_pos p.ξ hP.ne hP.pos), aggLow, players,
      Multiset.map_map, Multiset.map_map]
    rfl
  have key : ∀ (S T H : Type) [Fintype H] [Nonempty H] (μ : Prospect S) (ν : Prospect T)
      (ω : H → ℝ) (x : H → S → ℝ) (y : T → ℝ), μ.Ok → ν.Ok → (∀ h, 0 < ω h) →
      (∀ h, relabel (x h) μ = relabel y ν) →
      (p.θ ≤ p.ξ → timeHumansChance p S μ (players ω x) ≤
        timeHumansChance p T ν (players ω fun _ => y)) ∧
      (p.ξ ≤ p.θ → timeHumansChance p T ν (players ω fun _ => y) ≤
        timeHumansChance p S μ (players ω x)) := by
    intro S T H _ _ μ ν ω x y hμ hν hω hx
    have e : lowOf p.θ (timeHumansChance p T ν (players ω fun _ => y)) =
        (∑ h, ω h) ^ (p.θ / p.ξ) * lowOf p.θ (ownPower p ν y) := by
      rw [low _ hν hω, ownPower, lowOf_overChance p.θ_pos.ne' hν.prob, ← smul_eq_mul,
        ← Meas.expect_smul_fun]
      exact Meas.expect_congr fun c _ => common_pow hω p.ξ_pos.ne' _
    have k := fates_of (Λ := Meas.expect μ) (θ := p.θ) (ξ := p.ξ) (ω := ω) (H := H)
      (W := lowOf p.θ (ownPower p ν y)) (fun f g h => Meas.expect_mono hμ.prob.1 fun c _ => h c)
      (expect_players μ) p.θ_pos p.ξ_pos hω (fun h c => overTime p.η p.r p.κ (x h) c)
      (fun h => by rw [← own_congr p (hx h), ownPower, lowOf_overChance p.θ_pos.ne' hμ.prob])
    rw [← low_le_iff p.θ_pos (x := timeHumansChance p S μ _),
      ← low_le_iff p.θ_pos (x := timeHumansChance p T ν _), e, low x hμ hω]
    exact k
  have b := (thc_twoPoint p).better p.θ_pos p.ξ_pos (half_pos (lowOf_pos _ _))
  exact ⟨⟨fun h => not_lt.1 fun hq => (b.2.2 hq 1 1 0 1 one_pos one_pos zero_ne_one).not_ge
      (fate_coin.1 h), fun hq S T H _ _ μ ν ω x y h1 h2 h3 h4 =>
        (key S T H μ ν ω x y h1 h2 h3 h4).1 hq⟩,
    ⟨fun h => not_lt.1 fun hq => (b.1.2 hq 1 1 0 1 one_pos one_pos zero_ne_one).not_ge
      (fate_coin.2 h), fun hq S T H _ _ μ ν ω x y h1 h2 h3 h4 =>
        (key S T H μ ν ω x y h1 h2 h3 h4).2 hq⟩⟩

/-! ### Equal worlds -/

/-- **Equal worlds rank as one human's life**: where all humans live the same life, the metric ranks
two worlds as it does for one of these humans alone. Reading: a human's own long-term power is the
metric of the world with this human alone; the numbers of humans are the same in both worlds.

* `L`: the metric

The result is a proposition; it excludes a metric whose discounting depends on how many humans there
are. -/
def AxiomEqualWorlds (L : LongMetric) : Prop := ∀ (S T H : Type) [Fintype H] [Nonempty H]
  (μ : Prospect S) (ν : Prospect T) (ω : H → ℝ) (x : S → ℝ) (y : T → ℝ), μ.Ok → ν.Ok →
  (∀ h, 0 < ω h) → (L S μ (players ω fun _ => x) ≤ L T ν (players ω fun _ => y) ↔
    L S μ {(1, x)} ≤ L T ν {(1, y)})

/-- a metric that gives `ω` humans with one life the own power of each, plus a number that depends
on `ω` only, meets `AxiomEqualWorlds`.

* `L`: the metric (implicit)
* `p`: the numbers
* `hl`: only how many humans live which life counts
* `hg`: the value of a group of `ω` humans with one life

The result is the axiom. -/
theorem equalWorlds_of (p : Exps) (hl : AxiomLives L) (hg : ∀ (S : Type) (μ : Prospect S) (ω : ℝ)
    (x : S → ℝ), μ.Ok → 0 < ω → L S μ {(ω, x)} = ownPower p μ x + levelL p.ξ ω) :
    AxiomEqualWorlds L := fun S T H _ _ μ ν ω x y hμ hν hω => by
  have hO : 0 < ∑ h, ω h := Finset.sum_pos (fun h _ => hω h) Finset.univ_nonempty
  have e : ∀ {X : Type} (x : X), humans (players ω fun _ : H => x) = humans {(∑ h, ω h, x)} :=
    fun {X} x => by
      rw [humans, humans, players, Multiset.map_map, Multiset.map_singleton, Multiset.sum_singleton]
      exact (Finset.sum_smul (s := Finset.univ) (f := ω) (x := (Meas.pure x : Meas ℝ X))).symm
  rw [hl S μ _ _ (e x), hl T ν _ _ (e y), hg S μ _ x hμ hO, hg T ν _ y hν hO, hg S μ 1 x hμ one_pos,
    hg T ν 1 y hν one_pos, add_le_add_iff_right, add_le_add_iff_right]

/-- **All three orders, and so the metric of the published note, rank equal worlds as one human's
life**, for all numbers.

* `p`: the numbers

The result is the axiom for the three orders. -/
theorem equalWorlds (p : Exps) : AxiomEqualWorlds (humansTimeChance p) ∧
    AxiomEqualWorlds (timeChanceHumans p) ∧ AxiomEqualWorlds (timeHumansChance p) :=
  ⟨equalWorlds_of p (htc_humans p) fun _ _ _ x hμ hω => group_htc p hμ hω x,
    equalWorlds_of p (tch_humans p) fun _ μ _ x _ hω => group_tch p μ hω x,
    equalWorlds_of p (thc_humans p) fun _ _ _ x hμ hω => group_thc p hμ hω x⟩

/-- the metric of the published note ranks equal worlds as one human's life.

* `p`: the numbers

The result is the axiom. -/
theorem note_equalWorlds (p : LongPar) : AxiomEqualWorlds (noteLong p) :=
  (equalWorlds (noteExps p)).1

/-! ### Groups side by side -/

/-- **Two groups fix the whole**: if two groups of humans live side by side in one world, the values
of the two fix the value of all of them. Reading: the groups do not change the course of events,
which is given; it is the same chance for both.

* `L`: the metric

The result is a proposition; it excludes `timeHumansChance` with `ξ ≠ θ`. The metric of the
published note fails it for `ξ ≠ η` already on a sure course, where no chance links the groups. -/
def AxiomGroups (L : LongMetric) : Prop := ∃ G : ℝ → ℝ → ℝ, ∀ (S : Type) (μ : Prospect S)
  (m m' : Population (S → ℝ)), μ.Ok → Peopled m → Peopled m' →
  L S μ (m + m') = G (L S μ m) (L S μ m')

/-- a metric that agrees with one that meets `AxiomGroups` meets it.

* `L`: the metric (implicit)
* `h'`: `Pool.AxiomGroups L'`
* `L'`: the other metric (implicit), `h'`: it meets the axiom
* `h`: the two agree on prospects and on populations with somebody in them

The result is the axiom for `L`. -/
theorem groups_congr {L' : LongMetric} (h' : AxiomGroups L') (h : ∀ (S : Type) (μ : Prospect S)
    (m : Population (S → ℝ)), μ.Ok → Peopled m → L S μ m = L' S μ m) : AxiomGroups L := by
  obtain ⟨G, hG⟩ := h'
  refine ⟨G, fun S μ m m' hμ hm hm' => ?_⟩
  have hs : Peopled (m + m') := ⟨fun e => hm.ne (add_eq_zero.1 e).1, fun q hq =>
    (Multiset.mem_add.1 hq).elim (hm.pos q) (hm'.pos q)⟩
  rw [h S μ _ hμ hs, h S μ _ hμ hm, h S μ _ hμ hm', hG S μ m m' hμ hm hm']

/-- **First over time, then over chance, then over the humans: two groups fix the whole**, for all
numbers; the two values `a`, `b` give `−(1/ξ) log₂ (2^(−ξ a) + 2^(−ξ b))`.

* `p`: the numbers

The result is the axiom. -/
theorem tch_groups (p : Exps) : AxiomGroups (timeChanceHumans p) := by
  refine ⟨fun a b => overHumans p.ξ {(1, a), (1, b)}, fun S μ m m' _ hm hm' => ?_⟩
  have hs : Peopled (m + m') := ⟨fun e => hm.ne (add_eq_zero.1 e).1, fun q hq =>
    (Multiset.mem_add.1 hq).elim (hm.pos q) (hm'.pos q)⟩
  refine lowOf_inj p.ξ_pos.ne' ?_
  rw [low_tch p μ hs, lowOf_overHumans p.ξ_pos.ne' (pair_peopled one_pos one_pos _ _), low_pair,
    low_tch p μ hm, low_tch p μ hm', one_mul, one_mul, Multiset.map_add, Multiset.sum_add]

/-- two groups can fix the whole only if the exponents over the sum and over the humans agree.

* `L`: the metric (implicit)
* `hμ`, `hθ`, `hξ`, `hk`: `μ.Ok`; `0 < θ`; `0 < ξ`; `0 < k`
* `μ`, `θ`, `ξ`, `k`: the prospect, the exponents and the factor (implicit)
* `h`: `TwoPoint`; `hμ`: `μ` is a prospect; `hθ`, `hξ`, `hk`: the numbers are positive
* `hL`: the axiom

The result is `θ = ξ`. -/
theorem TwoPoint.groups {μ : Prospect Bool} {θ ξ k : ℝ} (h : TwoPoint L μ θ ξ k) (hμ : μ.Ok)
    (hθ : 0 < θ) (hξ : 0 < ξ) (hk : 0 < k) (hL : AxiomGroups L) : θ = ξ := by
  obtain ⟨G, hG⟩ := hL
  have e : L Bool μ {(1, headTail 1 0)} = L Bool μ {(1, headTail 0 1)} := by
    refine lowOf_inj hθ.ne' ?_
    rw [h _ (one_peopled one_pos _), h _ (one_peopled one_pos _), add_comm]
    rfl
  have e1 := hG Bool μ {(1, headTail 1 0)} {(1, headTail 0 1)} hμ (one_peopled one_pos _)
    (one_peopled one_pos _)
  have e2 := hG Bool μ {(1, headTail 0 1)} {(1, headTail 0 1)} hμ (one_peopled one_pos _)
    (one_peopled one_pos _)
  rw [e, ← e2, Multiset.singleton_add, Multiset.singleton_add] at e1
  have f1 := (h.fates one_pos one_pos 1 0).1
  have f2 := (h.fates one_pos one_pos 0 1).2
  have f3 := f1.symm.trans ((congrArg (lowOf θ) e1).trans f2)
  have hA := lowOf_pos ξ 0
  have hB := lowOf_pos ξ 1
  have hne : lowOf ξ 0 ≠ lowOf ξ 1 := fun h' => zero_ne_one (lowOf_inj hξ.ne' h')
  generalize lowOf ξ 0 = A at *
  generalize lowOf ξ 1 = B at *
  by_contra hq
  have := pow_mean_ne (div_pos hθ hξ) (fun h' => hq ((div_eq_one_iff_eq hξ.ne').1 h'))
    (show 0 < (1 + 1) * A by positivity) (show 0 < (1 + 1) * B by positivity)
    (fun h' => hne (by linarith))
  rw [show ((1 + 1) * A + (1 + 1) * B) / 2 = 1 * A + 1 * B by ring] at this
  have f4 := mul_left_cancel₀ hk.ne' f3
  rw [add_comm (1 * B)] at f4
  exact this (by rw [← f4]; ring)

/-- a sure course with two halves of the same weight, first over the humans.

* `hd`, `e`: `0 ≤ d`; `expFactor p.r d = 1 / 2`
* `p`: the numbers
* `d`: the time in the first situation (implicit), `hd`: not negative, `e`: its discount factor is
  one half

The result is `TwoPoint` with the exponents `η` and `ξ`. -/
theorem htc_half (p : Exps) {d : ℝ} (hd : 0 ≤ d) (e : expFactor p.r d = 1 / 2) :
    TwoPoint (humansTimeChance p) (Meas.pure (.move d true (.stay false))) p.η p.ξ (p.κ / 2) :=
  fun m hm => by
  have k : ∀ s, lowOf p.η (overHumans p.ξ (profile m s)) =
      aggLow p.ξ (profile m s) ^ (p.η / p.ξ) := fun s =>
    lowOf_levelL_rpow _ _ (aggLow_pos p.ξ (hm.map fun x : Bool → ℝ => x s).ne
      (hm.map fun x : Bool → ℝ => x s).pos)
  have ok : (Course.move d true (.stay false)).Ok := ⟨hd, trivial⟩
  rw [htc_pure, lowOf_overTime p _ ok, Course.total, Course.total, e, k, k]
  ring

/-- `AxiomGroups` for `humansTimeChance` needs `η = ξ`.

* `h`: `Pool.AxiomGroups (Pool.humansTimeChance p)`
* `p`: the numbers; `h`: the axiom

The result is the equality. The two groups live on a sure course. -/
theorem htc_groups_only (p : Exps) (h : AxiomGroups (humansTimeChance p)) : p.η = p.ξ := by
  obtain ⟨d, hd, e⟩ := exists_disc p.r_pos (w := 1 / 2) (by norm_num) (by norm_num)
  exact (htc_half p hd.le e).groups (ok_pure ⟨hd.le, trivial⟩) p.η_pos p.ξ_pos (half_pos p.κ_pos) h

/-- **For the metric of the published note two groups fix the whole exactly if `ξ = η`.**

* `p`: the numbers

The result is the equivalence. -/
theorem note_groups_iff (p : LongPar) : AxiomGroups (noteLong p) ↔ p.ξ = p.η :=
  ⟨fun h => (htc_groups_only (noteExps p) h).symm, fun h => groups_congr (tch_groups (noteExps p))
    fun _ _ _ hμ hm => (htc_eq_thc (p := noteExps p) h hμ hm).trans
      (tch_eq_thc (p := noteExps p) h hμ hm).symm⟩

/-- **First over the humans, then over time, then over chance: two groups fix the whole exactly if
all three exponents agree.**

* `p`: the numbers

The result is the equivalence. -/
theorem htc_groups_iff (p : Exps) :
    AxiomGroups (humansTimeChance p) ↔ p.ξ = p.η ∧ p.ξ = p.θ :=
  ⟨fun h => ⟨(htc_groups_only p h).symm, ((htc_twoPoint p).groups ok_evenCoin p.θ_pos p.ξ_pos
    (half_pos (lowOf_pos _ _)) h).symm⟩, fun h => groups_congr (tch_groups p)
      fun _ _ _ hμ hm => (htc_eq_thc h.1 hμ hm).trans (tch_eq_thc h.2 hμ hm).symm⟩

/-- **First over time, then over the humans, then over chance: two groups fix the whole exactly if
`ξ = θ`.**

* `p`: the numbers

The result is the equivalence. -/
theorem thc_groups_iff (p : Exps) : AxiomGroups (timeHumansChance p) ↔ p.ξ = p.θ :=
  ⟨fun h => ((thc_twoPoint p).groups ok_evenCoin p.θ_pos p.ξ_pos (half_pos (lowOf_pos _ _)) h).symm,
    fun h => groups_congr (tch_groups p) fun _ _ _ hμ hm => (tch_eq_thc h hμ hm).symm⟩

end Pool

end SafeAgents

import Trial.AxiomPool.ChanceFates

/-!
# The three orders of adding up, compared (trial, for review)

The three orders of `Orders.lean` add up over the humans, over time and over chance, each with an
exponent of its own: `ξ`, `η`, `θ`. For equal exponents they agree. Here is which of them gives more
power when the exponents differ.

* `humansTimeChance`, the order of the published note, never gives more than `timeHumansChance`
  exactly if `η ≤ ξ`, and never less exactly if `ξ ≤ η` (`htc_atMost_iff`).
* `timeHumansChance` never gives more than `timeChanceHumans` exactly if `θ ≤ ξ`, and never less
  exactly if `ξ ≤ θ` (`thc_atMost_iff`).

So with `η < ξ` and `θ < ξ` the value is the lower the earlier the step over the humans comes. The
reason is the inequality of Minkowski for the exponent `η/ξ` or `θ/ξ` (`roots_sum`).

**What this closes.** For `humansTimeChance` with any three exponents a common fate is not worse
exactly if `θ ≤ ξ` and `η ≤ ξ`, and not better exactly if `ξ ≤ θ` and `ξ ≤ η` (`htc_fate_iff`). The
condition on `η` comes from two humans who are weak at different times: a coin decides who is weak
first, so both have the same chances, but they are never weak together.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definition for
review: `coinTurn`, `AtMost`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births

namespace Pool

variable {S H Y : Type} {L : LongMetric}

/-! ### The inequality -/

/-- **every population with somebody in it is a family of players**.

* `hm`: `Pool.Peopled m`
* `X`: what a human can have (implicit)
* `m`: the population (implicit), with `hm`: somebody is there, with positive numbers

The result: numbers of humans, positive, and what they have, for finitely many players. -/
theorem exists_players {X : Type} {m : Population X} (hm : Peopled m) :
    ∃ (n : ℕ) (ω : Fin (n + 1) → ℝ) (x : Fin (n + 1) → X), (∀ h, 0 < ω h) ∧ m = players ω x := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep m
  obtain ⟨k, f, rfl⟩ : ∃ (k : ℕ) (f : Fin k → ℝ × X), l = List.ofFn f :=
    ⟨l.length, l.get, (List.ofFn_get l).symm⟩
  cases k with
  | zero => exact absurd (by rw [List.ofFn_zero]; rfl) hm.ne
  | succ n =>
    exact ⟨n, fun h => (f h).1, fun h => (f h).2,
      fun h => hm.pos _ (List.mem_ofFn.2 ⟨h, rfl⟩), (Fin.univ_val_map f).symm⟩

/-- **The inequality of Minkowski**, for any way `Λ` of adding up over time or chance.

* `H`: the players (implicit)
* `[Fintype H]`, `[Nonempty H]`: `H` is finite; `H` is not empty
* `Λ`: a function of a table of numbers (implicit)
* `hq`, `hω`, `hf`: `0 < q`; `∀ (h : H), 0 < ω h`; `∀ (h : H) (u : Y), 0 < f h u`
* `Y`: what is added up over (implicit); `Λ`: the sum (implicit)
* `hmono`, `hsum`, `hpos`: `Λ` is monotone, linear for finite sums over the players, and positive
  for positive numbers
* `q`: the exponent (implicit), with `hq`: positive
* `ω`: the numbers of humans (implicit), with `hω`: positive
* `f`: a number for each player at each place (implicit), with `hf`: positive

The result: the `q`-th power of the sum of the players' own roots is at most `Λ (∑ ω f)^q` for `q ≤
1`, and at least that for `1 ≤ q`. -/
theorem roots_sum [Fintype H] [Nonempty H] {Λ : (Y → ℝ) → ℝ}
    (hmono : ∀ f g : Y → ℝ, (∀ u, f u ≤ g u) → Λ f ≤ Λ g)
    (hsum : ∀ (a : H → ℝ) (f : H → Y → ℝ), Λ (fun u => ∑ h, a h * f h u) = ∑ h, a h * Λ (f h))
    (hpos : ∀ f : Y → ℝ, (∀ u, 0 < f u) → 0 < Λ f)
    {q : ℝ} (hq : 0 < q) {ω : H → ℝ} (hω : ∀ h, 0 < ω h) {f : H → Y → ℝ} (hf : ∀ h u, 0 < f h u) :
    (q ≤ 1 → (∑ h, ω h * Λ (fun u => f h u ^ q) ^ (1 / q)) ^ q ≤
        Λ fun u => (∑ h, ω h * f h u) ^ q) ∧
      (1 ≤ q → Λ (fun u => (∑ h, ω h * f h u) ^ q) ≤
        (∑ h, ω h * Λ (fun u => f h u ^ q) ^ (1 / q)) ^ q) := by
  have hB : ∀ h, 0 < Λ fun u => f h u ^ q := fun h =>
    hpos _ fun u => Real.rpow_pos_of_pos (hf h u) _
  -- the root of a player, and its share
  obtain ⟨A, hA⟩ : ∃ A : H → ℝ, ∀ h, A h = Λ (fun u => f h u ^ q) ^ (1 / q) := ⟨_, fun _ => rfl⟩
  have hA0 : ∀ h, 0 < A h := fun h => by rw [hA]; exact Real.rpow_pos_of_pos (hB h) _
  have hAq : ∀ h, A h ^ q = Λ fun u => f h u ^ q := fun h => by
    rw [hA, ← Real.rpow_mul (hB h).le, one_div_mul_cancel hq.ne', Real.rpow_one]
  have hw : ∀ h, 0 < ω h * A h := fun h => mul_pos (hω h) (hA0 h)
  have hT : 0 < ∑ h, ω h * A h := Finset.sum_pos (fun h _ => hw h) Finset.univ_nonempty
  have k := fun u => weighted_pow hw (fun h => div_pos (hf h u) (hA0 h)) hq
  have e1 : ∀ u, ∑ h, ω h * A h * (f h u / A h) = ∑ h, ω h * f h u := fun u =>
    Finset.sum_congr rfl fun h _ => by rw [mul_assoc, mul_div_cancel₀ _ (hA0 h).ne']
  have e2 : (Λ fun u => ∑ h, (∑ h, ω h * A h) ^ q * (ω h * A h / ∑ h, ω h * A h) *
      (f h u / A h) ^ q) = (∑ h, ω h * A h) ^ q := by
    have e3 : (fun u => ∑ h, (∑ h, ω h * A h) ^ q * (ω h * A h / ∑ h, ω h * A h) *
        (f h u / A h) ^ q) = fun u => ∑ h, ((∑ h, ω h * A h) ^ q *
          (ω h * A h / ∑ h, ω h * A h) / A h ^ q) * f h u ^ q := funext fun u =>
      Finset.sum_congr rfl fun h _ => by
        rw [Real.div_rpow (hf h u).le (hA0 h).le]
        ring
    rw [e3, hsum _ fun h u => f h u ^ q]
    have e4 : ∀ h, (∑ h, ω h * A h) ^ q * (ω h * A h / ∑ h, ω h * A h) / A h ^ q *
        Λ (fun u => f h u ^ q) = (∑ h, ω h * A h) ^ q * (ω h * A h / ∑ h, ω h * A h) := fun h => by
      rw [← hAq, div_mul_cancel₀ _ (Real.rpow_pos_of_pos (hA0 h) q).ne']
    rw [Finset.sum_congr rfl fun h _ => e4 h, ← Finset.mul_sum, ← Finset.sum_div,
      div_self hT.ne', mul_one]
  simp only [← hA]
  simp only [e1] at k
  exact ⟨fun h1 => by rw [← e2]; exact hmono _ _ fun u => (k u).1 h1,
    fun h1 => by rw [← e2]; exact hmono _ _ fun u => (k u).2 h1⟩

/-! ### Humans and time -/

/-- **One course, first over the humans or first over time.**

* `S`: the situations (implicit)
* `hc`, `hm`: `c.Ok`; `Pool.Peopled m`
* `p`: the numbers
* `c`: the course (implicit), with `hc`: no time is negative
* `m`: the population (implicit), with `hm`: somebody is there, with positive numbers

The result: first over the humans gives at most as much for `η ≤ ξ`, and at least as much for `ξ ≤
η`. -/
theorem time_humans (p : Exps) {c : Course S} (hc : c.Ok) {m : Population (S → ℝ)}
    (hm : Peopled m) :
    (p.η ≤ p.ξ → overTime p.η p.r p.κ (fun s => overHumans p.ξ (profile m s)) c ≤
        overHumans p.ξ (m.map fun q => (q.1, overTime p.η p.r p.κ q.2 c))) ∧
      (p.ξ ≤ p.η → overHumans p.ξ (m.map fun q => (q.1, overTime p.η p.r p.κ q.2 c)) ≤
        overTime p.η p.r p.κ (fun s => overHumans p.ξ (profile m s)) c) := by
  obtain ⟨n, ω, x, hω, rfl⟩ := exists_players hm
  have k := roots_sum (Λ := c.total p.r p.κ) (H := Fin (n + 1))
    (fun f g h => total_mono p.r_pos.le p.κ_pos.le hc fun s _ => h s) (total_players c)
    (fun f h => total_pos p.r_pos.le p.κ_pos hc fun s _ => h s) (div_pos p.η_pos p.ξ_pos) hω
    (f := fun h s => lowOf p.ξ (x h s)) fun h s => lowOf_pos _ _
  have e1 : lowOf p.η (overTime p.η p.r p.κ (fun s => overHumans p.ξ (profile (players ω x) s)) c) =
      c.total p.r p.κ fun s => (∑ h, ω h * lowOf p.ξ (x h s)) ^ (p.η / p.ξ) := by
    rw [lowOf_overTime p _ hc]
    refine congrArg (fun y => c.total p.r p.κ y) (funext fun s => ?_)
    have hP := (players_peopled hω x).map fun x : S → ℝ => x s
    have hv : 0 < aggLow p.ξ (profile (players ω x) s) := aggLow_pos p.ξ hP.ne hP.pos
    rw [overHumans, aggOf, lowOf_levelL_rpow _ _ hv, low_players]
  have e2 : lowOf p.η (overHumans p.ξ ((players ω x).map fun q =>
      (q.1, overTime p.η p.r p.κ q.2 c))) = (∑ h, ω h * (c.total p.r p.κ fun s =>
        lowOf p.ξ (x h s) ^ (p.η / p.ξ)) ^ (1 / (p.η / p.ξ))) ^ (p.η / p.ξ) := by
    have hP := (players_peopled hω x).map fun x : S → ℝ => overTime p.η p.r p.κ x c
    rw [overHumans, aggOf, lowOf_levelL_rpow _ _ (aggLow_pos p.ξ hP.ne hP.pos), aggLow, players,
      Multiset.map_map, Multiset.map_map]
    refine congrArg (· ^ (p.η / p.ξ)) (Finset.sum_congr rfl fun h _ => ?_)
    simp only [Function.comp, lowOf_rpow p.ξ_pos.ne']
    rw [← lowOf_overTime p _ hc, one_div_div, lowOf_rpow p.η_pos.ne']
  rw [← e1, ← e2, low_le_iff p.η_pos, low_le_iff p.η_pos] at k
  exact ⟨fun h => k.1 ((div_le_one p.ξ_pos).2 h), fun h => k.2 ((one_le_div p.ξ_pos).2 h)⟩

/-- **The note's order against the one that adds up over time first.**

* `S`: the situations (implicit)
* `hμ`, `hm`: `μ.Ok`; `Pool.Peopled m`
* `p`: the numbers
* `μ`: the prospect (implicit), with `hμ`: a probability law without negative times
* `m`: the population (implicit), with `hm`: somebody is there, with positive numbers

The result: `humansTimeChance` gives at most as much as `timeHumansChance` for `η ≤ ξ`, and at least
as much for `ξ ≤ η`. -/
theorem htc_thc (p : Exps) {μ : Prospect S} (hμ : μ.Ok) {m : Population (S → ℝ)}
    (hm : Peopled m) : (p.η ≤ p.ξ → humansTimeChance p S μ m ≤ timeHumansChance p S μ m) ∧
      (p.ξ ≤ p.η → timeHumansChance p S μ m ≤ humansTimeChance p S μ m) :=
  ⟨fun h => overChance_mono p.θ_pos hμ.prob fun c hc => (time_humans p (hμ.timed c hc) hm).1 h,
    fun h => overChance_mono p.θ_pos hμ.prob fun c hc => (time_humans p (hμ.timed c hc) hm).2 h⟩

/-- **Humans before chance, or chance before the humans**, where time comes first.

* `S`: the situations (implicit)
* `hμ`, `hm`: `μ.Ok`; `Pool.Peopled m`
* `p`: the numbers
* `μ`: the prospect (implicit), with `hμ`: a probability law without negative times
* `m`: the population (implicit), with `hm`: somebody is there, with positive numbers

The result: `timeHumansChance` gives at most as much as `timeChanceHumans` for `θ ≤ ξ`, and at least
as much for `ξ ≤ θ`. -/
theorem thc_tch (p : Exps) {μ : Prospect S} (hμ : μ.Ok) {m : Population (S → ℝ)}
    (hm : Peopled m) : (p.θ ≤ p.ξ → timeHumansChance p S μ m ≤ timeChanceHumans p S μ m) ∧
      (p.ξ ≤ p.θ → timeChanceHumans p S μ m ≤ timeHumansChance p S μ m) := by
  obtain ⟨n, ω, x, hω, rfl⟩ := exists_players hm
  -- outside the support any positive number will do
  have k := roots_sum (Λ := Meas.expect μ) (H := Fin (n + 1))
    (fun f g h => Meas.expect_mono hμ.prob.1 fun c _ => h c) (expect_players μ)
    (fun f h => expect_pos hμ.prob fun c _ => h c) (div_pos p.θ_pos p.ξ_pos) hω
    (f := fun h c => lowOf p.ξ (overTime p.η p.r p.κ (x h) c)) fun h c => lowOf_pos _ _
  have e1 : lowOf p.θ (timeHumansChance p S μ (players ω x)) = Meas.expect μ fun c =>
      (∑ h, ω h * lowOf p.ξ (overTime p.η p.r p.κ (x h) c)) ^ (p.θ / p.ξ) := by
    rw [timeHumansChance, lowOf_overChance p.θ_pos.ne' hμ.prob]
    refine Meas.expect_congr fun c _ => ?_
    have hP := (players_peopled hω x).map fun x : S → ℝ => overTime p.η p.r p.κ x c
    rw [overHumans, aggOf, lowOf_levelL_rpow _ _ (aggLow_pos p.ξ hP.ne hP.pos), aggLow, players,
      Multiset.map_map, Multiset.map_map]
    rfl
  have e2 : lowOf p.θ (timeChanceHumans p S μ (players ω x)) = (∑ h, ω h * (Meas.expect μ fun c =>
      lowOf p.ξ (overTime p.η p.r p.κ (x h) c) ^ (p.θ / p.ξ)) ^ (1 / (p.θ / p.ξ))) ^
        (p.θ / p.ξ) := by
    rw [← lowOf_rpow p.ξ_pos.ne' p.θ, low_tch p μ (players_peopled hω x), players, Multiset.map_map]
    refine congrArg (· ^ (p.θ / p.ξ)) (Finset.sum_congr rfl fun h _ => ?_)
    simp only [Function.comp, lowOf_rpow p.ξ_pos.ne']
    rw [ownPower, ← lowOf_overChance p.θ_pos.ne' hμ.prob, one_div_div, lowOf_rpow p.θ_pos.ne']
  rw [← e1, ← e2, low_le_iff p.θ_pos, low_le_iff p.θ_pos] at k
  exact ⟨fun h => k.1 ((div_le_one p.ξ_pos).2 h), fun h => k.2 ((one_le_div p.ξ_pos).2 h)⟩

/-! ### Where all lead one life -/

/-- **Where all lead one life, the two orders agree.**

* `S`, `H`: the situations, the players (implicit)
* `[Fintype H]`, `[Nonempty H]`: `H` is finite; `H` is not empty
* `hμ`, `hω`: `μ.Ok`; `∀ (h : H), 0 < ω h`
* `p`: the numbers
* `μ`: the prospect (implicit), with `hμ`: a probability law without negative times
* `ω`: the numbers of humans (implicit), with `hω`: positive
* `x`: the common life

The result is the equality of `humansTimeChance` and `timeHumansChance`. -/
theorem common_life [Fintype H] [Nonempty H] (p : Exps) {μ : Prospect S} (hμ : μ.Ok) {ω : H → ℝ}
    (hω : ∀ h, 0 < ω h) (x : S → ℝ) : humansTimeChance p S μ (players ω fun _ => x) =
      timeHumansChance p S μ (players ω fun _ => x) := by
  have hO : 0 < ∑ h, ω h := Finset.sum_pos (fun h _ => hω h) Finset.univ_nonempty
  have e : humans (players ω fun _ : H => x) = humans {(∑ h, ω h, x)} := by
    rw [humans, humans, players, Multiset.map_map, Multiset.map_singleton, Multiset.sum_singleton]
    exact (Finset.sum_smul (s := Finset.univ) (f := ω) (x := (Meas.pure x : Meas ℝ _))).symm
  rw [htc_humans p S μ _ _ e, thc_humans p S μ _ _ e, group_htc p hμ hO, group_thc p hμ hO]

/-! ### Two humans who are weak at different times -/

/-- **A coin decides which of two situations comes first**; the other one then lasts for ever.

* `d`: the time in the first situation

The result is a prospect on two situations. -/
noncomputable def coinTurn (d : ℝ) : Prospect Bool := mixLaw (1 / 2)
  (Meas.pure (.move d true (.stay false))) (Meas.pure (.move d false (.stay true)))

/-- it is a prospect.

* `hd`: `0 ≤ d`
* `d`: the time (implicit), with `hd`: not negative

The result is `Prospect.Ok`. -/
theorem ok_coinTurn {d : ℝ} (hd : 0 ≤ d) : (coinTurn d).Ok :=
  ok_mix (ok_pure (c := .move d true (.stay false)) ⟨hd, trivial⟩)
    (ok_pure (c := .move d false (.stay true)) ⟨hd, trivial⟩) (by norm_num) (by norm_num)

/-- whoever is weak in the one situation and whoever is weak in the other have the same chances.

* `d`: the time in the first situation
* `u`, `v`: the powers in the two situations

The result is the equality of the two laws. -/
theorem relabel_coinTurn (d u v : ℝ) :
    relabel (headTail v u) (coinTurn d) = relabel (headTail u v) (coinTurn d) := by
  have e : ∀ a b : ℝ, relabel (headTail a b) (coinTurn d) =
      mixLaw (1 / 2) (Meas.pure (.move d a (.stay b))) (Meas.pure (.move d b (.stay a))) :=
    fun a b => by
      rw [relabel, coinTurn, map_mix]
      exact congrArg₂ (mixLaw (1 / 2)) Finsupp.mapDomain_single Finsupp.mapDomain_single
  rw [e, e, mixLaw, mixLaw, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, add_comm]

/-- **In the note's order the coin does not matter if both situations have the same discounted
time.**

* `hd`, `e`: `0 ≤ d`; `expFactor p.r d = 1 / 2`
* `p`: the numbers
* `d`: the time in the first situation (implicit), with `hd`: not negative, and `e`: its discount
  factor is one half

The result is `TwoPoint` with the exponents `η` and `ξ`. -/
theorem htc_coinTurn (p : Exps) {d : ℝ} (hd : 0 ≤ d) (e : expFactor p.r d = 1 / 2) :
    TwoPoint (humansTimeChance p) (coinTurn d) p.η p.ξ (p.κ / 2) := fun m hm => by
  have k : ∀ s, lowOf p.η (overHumans p.ξ (profile m s)) =
      aggLow p.ξ (profile m s) ^ (p.η / p.ξ) := fun s =>
    lowOf_levelL_rpow _ _ (aggLow_pos p.ξ (hm.map fun x : Bool → ℝ => x s).ne
      (hm.map fun x : Bool → ℝ => x s).pos)
  have ok : (Course.move d false (.stay true)).Ok := ⟨hd, trivial⟩
  have h1 := htc_half p hd e m hm
  have h2 : lowOf p.η (humansTimeChance p Bool (Meas.pure (.move d false (.stay true))) m) =
      p.κ / 2 * (aggLow p.ξ (profile m true) ^ (p.η / p.ξ) +
        aggLow p.ξ (profile m false) ^ (p.η / p.ξ)) := by
    rw [htc_pure, lowOf_overTime p _ ok, Course.total, Course.total, e, k, k]
    ring
  have h3 := lowOf_inj p.η_pos.ne' (h1.trans h2.symm)
  rw [← h1]
  refine congrArg (lowOf p.η) (lowOf_inj p.θ_pos.ne' ?_)
  rw [htc_last p _ _ m, lowOf_overChance p.θ_pos.ne' (ok_coinTurn hd).prob, coinTurn, expect_mix,
    Meas.expect_pure, Meas.expect_pure, ← h3]
  ring

/-- **two humans who are weak in different situations against two who are weak in the same one**,
for a metric as in `TwoPoint`.

* `L`: a long-term power metric (implicit)
* `hθ`, `hξ`, `hk`, `huv`: `0 < θ`; `0 < ξ`; `0 < k`; `u ≠ v`
* `μ`, `θ`, `ξ`, `k`: the prospect, the exponents and the factor (implicit), with `hθ`, `hξ`, `hk`:
  positive
* `h`: `TwoPoint`
* `u`, `v`: the two powers (implicit), with `huv`: they differ

The result: for `θ < ξ` the different fates have less power, for `ξ < θ` more. -/
theorem TwoPoint.strict {μ : Prospect Bool} {θ ξ k : ℝ} (hθ : 0 < θ) (hξ : 0 < ξ) (hk : 0 < k)
    (h : TwoPoint L μ θ ξ k) {u v : ℝ} (huv : u ≠ v) :
    (θ < ξ → L Bool μ {(1, headTail u v), (1, headTail v u)} <
        L Bool μ {(1, headTail u v), (1, headTail u v)}) ∧
      (ξ < θ → L Bool μ {(1, headTail u v), (1, headTail u v)} <
        L Bool μ {(1, headTail u v), (1, headTail v u)}) := by
  obtain ⟨e1, e2⟩ := h.fates one_pos one_pos u v
  have hA := lowOf_pos ξ u
  have hB := lowOf_pos ξ v
  have hne : lowOf ξ u ≠ lowOf ξ v := fun h' => huv (lowOf_inj hξ.ne' h')
  generalize lowOf ξ u = A at *
  generalize lowOf ξ v = B at *
  have two : (0 : ℝ) < 1 + 1 := by norm_num
  have hne' : (1 + 1) * A ≠ (1 + 1) * B := fun h' => hne (mul_left_cancel₀ two.ne' h')
  have e3 : 1 * A + 1 * B = ((1 + 1) * A + (1 + 1) * B) / 2 := by ring
  have e4 : 1 * B + 1 * A = ((1 + 1) * A + (1 + 1) * B) / 2 := by ring
  rw [e3, e4] at e1
  refine ⟨fun hq => (lowOf_lt_iff hθ).1 ?_, fun hq => (lowOf_lt_iff hθ).1 ?_⟩ <;>
  rw [e1, e2] <;> refine mul_lt_mul_of_pos_left ?_ hk
  · have := lt_pow_mean (div_pos hθ hξ) ((div_lt_one hξ).2 hq) (mul_pos two hA) (mul_pos two hB)
      hne'
    linarith
  · have := pow_mean_lt ((one_lt_div hξ).2 hq) (mul_pos two hA) (mul_pos two hB) hne'
    linarith

/-- the axioms on a common fate, for two humans and any prospect in which the two lives have the
same chances.

* `hμ`: `μ.Ok`
* `L`, `μ`: the metric and the prospect (implicit), with `hμ`: a probability law without negative
  times
* `h`: the lives `0, 1` and `1, 0` have the same law

The result: `AxiomCommonFate` forbids that the common fate is strictly worse, `AxiomNoCatastrophe`
that it is strictly better. -/
theorem fate_two {μ : Prospect Bool} (hμ : μ.Ok)
    (h : relabel (headTail 1 0) μ = relabel (headTail 0 1) μ) :
    (AxiomCommonFate L → L Bool μ {(1, headTail 0 1), (1, headTail 1 0)} ≤
        L Bool μ {(1, headTail 0 1), (1, headTail 0 1)}) ∧
      (AxiomNoCatastrophe L → L Bool μ {(1, headTail 0 1), (1, headTail 0 1)} ≤
        L Bool μ {(1, headTail 0 1), (1, headTail 1 0)}) := by
  have e : ∀ x : Bool → Bool → ℝ, players (fun _ : Bool => (1 : ℝ)) x =
      {(1, x true), (1, x false)} := fun _ => rfl
  have k : ∀ b : Bool, relabel (bif b then headTail 0 1 else headTail 1 0) μ =
      relabel (headTail 0 1) μ := fun b => by
    cases b
    · exact h
    · rfl
  refine ⟨fun H => ?_, fun H => ?_⟩
  · have := H Bool Bool Bool μ μ (fun _ => 1) _ _ hμ hμ (fun _ => one_pos) k
    rwa [e, e] at this
  · have := H Bool Bool Bool μ μ (fun _ => 1) _ _ hμ hμ (fun _ => one_pos) k
    rwa [e, e] at this

/-! ### The exact conditions -/

/-- **First over the humans, then over time, then over chance: a common fate is not worse exactly if
`θ ≤ ξ` and `η ≤ ξ`, and not better exactly if `ξ ≤ θ` and `ξ ≤ η`.** For `θ = η` this is
`note_fate_iff`.

* `p`: the numbers

The result is the two equivalences. -/
theorem htc_fate_iff (p : Exps) :
    (AxiomCommonFate (humansTimeChance p) ↔ p.θ ≤ p.ξ ∧ p.η ≤ p.ξ) ∧
      (AxiomNoCatastrophe (humansTimeChance p) ↔ p.ξ ≤ p.θ ∧ p.ξ ≤ p.η) := by
  obtain ⟨d, hd, e⟩ := exists_disc p.r_pos (w := 1 / 2) (by norm_num) (by norm_num)
  have s := (htc_coinTurn p hd.le e).strict p.η_pos p.ξ_pos (half_pos p.κ_pos) (zero_ne_one' ℝ)
  have f := fate_two (L := humansTimeChance p) (ok_coinTurn hd.le) (relabel_coinTurn d 0 1)
  have k := thc_fate_iff p
  refine ⟨⟨fun h => ⟨(htc_fate_only p).1 h, not_lt.1 fun hq => (s.2 hq).not_ge (f.1 h)⟩, ?_⟩,
    ⟨fun h => ⟨(htc_fate_only p).2 h, not_lt.1 fun hq => (s.1 hq).not_ge (f.2 h)⟩, ?_⟩⟩
  · rintro ⟨h1, h2⟩ S T H _ _ μ ν ω x y hμ hν hω hx
    exact ((htc_thc p hμ (players_peopled hω x)).1 h2).trans
      ((k.1.2 h1 S T H μ ν ω x y hμ hν hω hx).trans (common_life p hν hω y).ge)
  · rintro ⟨h1, h2⟩ S T H _ _ μ ν ω x y hμ hν hω hx
    exact (common_life p hν hω y).le.trans ((k.2.2 h1 S T H μ ν ω x y hμ hν hω hx).trans
      ((htc_thc p hμ (players_peopled hω x)).2 h2))

/-- `L` never gives more than `L'`, whatever the prospect and the humans.

* `L`, `L'`: the two metrics

The result is a proposition. -/
def AtMost (L L' : LongMetric) : Prop := ∀ (S : Type) (μ : Prospect S) (m : Population (S → ℝ)),
  μ.Ok → Peopled m → L S μ m ≤ L' S μ m

/-- a world with one course and two humans in which the two orders differ.

* `hd`, `e`: `0 ≤ d`; `expFactor p.r d = 1 / 2`
* `p`: the numbers
* `d`: the time in the first situation (implicit), with `hd`: not negative, and `e`: its discount
  factor is one half

The result: `timeHumansChance` finds different fates and a common one equal, and gives the common
one what `humansTimeChance` gives. -/
theorem turn_example (p : Exps) {d : ℝ} (hd : 0 ≤ d) (e : expFactor p.r d = 1 / 2) :
    timeHumansChance p Bool (Meas.pure (.move d true (.stay false)))
        {(1, headTail 0 1), (1, headTail 1 0)} =
      humansTimeChance p Bool (Meas.pure (.move d true (.stay false)))
        {(1, headTail 0 1), (1, headTail 0 1)} := by
  have ok : (Course.move d true (.stay false)).Ok := ⟨hd, trivial⟩
  have h1 : overTime p.η p.r p.κ (headTail 1 0) (.move d true (.stay false)) =
      overTime p.η p.r p.κ (headTail 0 1) (.move d true (.stay false)) := by
    refine lowOf_inj p.η_pos.ne' ?_
    rw [lowOf_overTime p _ ok, lowOf_overTime p _ ok]
    simp only [Course.total, e, headTail, Bool.cond_true, Bool.cond_false]
    ring
  have h2 := common_life p (ok_pure ok) (ω := fun _ : Bool => (1 : ℝ)) (fun _ => one_pos)
    (headTail 0 1)
  refine Eq.trans ?_ h2.symm
  rw [thc_pure, thc_pure]
  refine congrArg (overHumans p.ξ) ?_
  show ({(1, overTime p.η p.r p.κ (headTail 0 1) (.move d true (.stay false))),
      (1, overTime p.η p.r p.κ (headTail 1 0) (.move d true (.stay false)))} : Multiset (ℝ × ℝ)) =
    {(1, overTime p.η p.r p.κ (headTail 0 1) (.move d true (.stay false))),
      (1, overTime p.η p.r p.κ (headTail 0 1) (.move d true (.stay false)))}
  rw [h1]

/-- **The note's order never gives more than the one with time first exactly if `η ≤ ξ`, and never
less exactly if `ξ ≤ η`.**

* `p`: the numbers

The result is the two equivalences. -/
theorem htc_atMost_iff (p : Exps) :
    (AtMost (humansTimeChance p) (timeHumansChance p) ↔ p.η ≤ p.ξ) ∧
      (AtMost (timeHumansChance p) (humansTimeChance p) ↔ p.ξ ≤ p.η) := by
  obtain ⟨d, hd, e⟩ := exists_disc p.r_pos (w := 1 / 2) (by norm_num) (by norm_num)
  have s := (htc_half p hd.le e).strict p.η_pos p.ξ_pos (half_pos p.κ_pos) (zero_ne_one' ℝ)
  have x := turn_example p hd.le e
  have ok : Prospect.Ok (Meas.pure (Course.move d true (.stay false))) := ok_pure ⟨hd.le, trivial⟩
  have hm := pair_peopled (one_pos (α := ℝ)) one_pos (headTail 0 1) (headTail 1 0)
  exact ⟨⟨fun h => not_lt.1 fun hq => ((s.2 hq).trans_le ((h Bool _ _ ok hm).trans x.le)).false,
      fun h S μ m hμ hm => (htc_thc p hμ hm).1 h⟩,
    ⟨fun h => not_lt.1 fun hq => ((s.1 hq).trans_le (x.ge.trans (h Bool _ _ ok hm))).false,
      fun h S μ m hμ hm => (htc_thc p hμ hm).2 h⟩⟩

/-- **With time first: humans before chance never gives more than chance before humans exactly if
`θ ≤ ξ`, and never less exactly if `ξ ≤ θ`.**

* `p`: the numbers

The result is the two equivalences. -/
theorem thc_atMost_iff (p : Exps) :
    (AtMost (timeHumansChance p) (timeChanceHumans p) ↔ p.θ ≤ p.ξ) ∧
      (AtMost (timeChanceHumans p) (timeHumansChance p) ↔ p.ξ ≤ p.θ) := by
  have s := (thc_twoPoint p).strict p.θ_pos p.ξ_pos (half_pos (lowOf_pos _ _)) (zero_ne_one' ℝ)
  have hm := pair_peopled (one_pos (α := ℝ)) one_pos (headTail 0 1) (headTail 1 0)
  -- with chance before the humans both worlds have the value of the common fate
  have x : timeChanceHumans p Bool evenCoin {(1, headTail 0 1), (1, headTail 1 0)} =
      timeHumansChance p Bool evenCoin {(1, headTail 0 1), (1, headTail 0 1)} := by
    have h1 := (fate_coin (L := timeChanceHumans p)).1 (tch_fate p).1
    have h2 := (fate_coin (L := timeChanceHumans p)).2 (tch_fate p).2
    refine (le_antisymm h1 h2).trans ?_
    have e : humans ({(1, headTail 0 1), (1, headTail 0 1)} : Population (Bool → ℝ)) =
        humans {(1 + 1, headTail 0 1)} := by
      simp only [humans, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.sum_cons, Multiset.sum_singleton, add_smul]
    rw [tch_humans p Bool _ _ _ e, thc_humans p Bool _ _ _ e, group_tch p _ (by norm_num),
      group_thc p ok_evenCoin (by norm_num)]
  exact ⟨⟨fun h => not_lt.1 fun hq =>
        ((s.2 hq).trans_le ((h Bool _ _ ok_evenCoin hm).trans x.le)).false,
      fun h S μ m hμ hm => (thc_tch p hμ hm).1 h⟩,
    ⟨fun h => not_lt.1 fun hq => ((s.1 hq).trans_le (x.ge.trans (h Bool _ _ ok_evenCoin hm))).false,
      fun h S μ m hμ hm => (thc_tch p hμ hm).2 h⟩⟩

end Pool

end SafeAgents

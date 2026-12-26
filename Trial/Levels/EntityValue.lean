import Trial.AxiomPool.TransfersLives

/-!
# A player that stands for many humans: which one value of power it gets (trial, for review)

Plan task 6.6. A coarse model has one player where a finer one has several, each with a number of
humans and a power. The formula of the note takes one power per player. This file proves which one
is right.

* **`onePlayer_iff`**: at one time, the player that stands for all humans of `m` leaves the
  aggregate as it is, whoever else lives, exactly if it gets
  `oneValue ξ m = −(1/ξ) log₂ (∑ (ω/N) 2^(−ξ x))`, where `N` is the number of these humans. The
  powers of the members enter through their mean powerlessness.
* `overHumans_coarsen`, `oneValue_coarsen`: so it is for any number of such players, and it does not
  matter in how many levels one groups the humans.
* **`htc_standsFor_iff`** (`note_standsFor_iff`): in the metric of the note, which adds up first
  over the humans, one stream of values is right for every prospect and all others: `oneStream`, the
  value above in every situation, and no other stream.
* `thc_onePlayer`, `tch_onePlayer`: in the two orders that begin with the time of each life, the
  right input is one number for each course of events, or one for the whole prospect: `oneValue` of
  the members' own long-term powers.
  `EntityStream.lean` says when one stream suffices there too.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `number`, `oneValue`, `coarsen`, `oneStream`, `StandsFor`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births Pool

namespace Entity

variable {S X Y : Type}

/-! ### The number of humans -/

/-- **The number of humans** for whom the players of `m` stand together.

* `X`: what a human can have (implicit)
* `m`: the pairs (number of humans, what each of them has)

The result is a real. -/
noncomputable def number (m : Population X) : ℝ := (m.map Prod.fst).sum

/-- the number of humans does not depend on what they have.

* `X`, `Y`: what a human can have (implicit)
* `m`: the population
* `f`: what is read off

The result is the equality of the two numbers. -/
theorem number_map (m : Population X) (f : X → Y) :
    number (m.map fun q => (q.1, f q.2)) = number m := by
  rw [number, Multiset.map_map]
  rfl

/-- two populations together have the sum of the numbers.

* `X`: what a human can have (implicit)
* `m`, `m'`: the populations

The result is the equation. -/
theorem number_add (m m' : Population X) : number (m + m') = number m + number m' := by
  rw [number, Multiset.map_add, Multiset.sum_add]
  rfl

/-- one further player.

* `m`: an element of `Lives.Population X`
* `X`: what a human can have (implicit)
* `q`: the player, `m`: the others

The result is the equation. -/
theorem number_cons (q : ℝ × X) (m : Population X) : number (q ::ₘ m) = q.1 + number m := by
  rw [number, Multiset.map_cons, Multiset.sum_cons]
  rfl

/-- where somebody lives, the number of humans is positive.

* `hm`: `Pool.Peopled m`
* `X`: what a human can have (implicit)
* `m`: the population (implicit), `hm`: somebody is there, with positive numbers

The result is `0 < number m`. -/
theorem number_pos {m : Population X} (hm : Peopled m) : 0 < number m := by
  obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero hm.ne
  have h := Multiset.sum_lt_sum (f := fun _ : ℝ × X => (0 : ℝ)) (g := Prod.fst)
    (fun q hq => (hm.pos q hq).le) ⟨q, hq, hm.pos q hq⟩
  rwa [Multiset.map_const', Multiset.sum_replicate, nsmul_zero] at h

/-! ### The one value at one time -/

/-- **The one value of power for a player that stands for all humans of `m`**:
`−(1/ξ) log₂ (∑ (ω/N) 2^(−ξ x))`, the power whose powerlessness is the mean powerlessness of these
humans.

* `ξ`: the exponent over the humans
* `m`: the pairs (number of humans, power)

The result is a power in bits. -/
noncomputable def oneValue (ξ : ℝ) (m : Population ℝ) : ℝ := levelL ξ (aggLow ξ m / number m)

/-- the one value has the mean powerlessness.

* `hξ`, `hm`: `ξ ≠ 0`; `Pool.Peopled m`
* `ξ`: the exponent (implicit), `hξ`: not 0
* `m`: the population (implicit), `hm`: somebody is there, with positive numbers

The result is the equation, without a fraction. -/
theorem number_mul_lowOf {ξ : ℝ} (hξ : ξ ≠ 0) {m : Population ℝ} (hm : Peopled m) :
    number m * lowOf ξ (oneValue ξ m) = aggLow ξ m := by
  rw [oneValue, lowOf_levelL hξ (div_pos (aggLow_pos ξ hm.ne hm.pos) (number_pos hm)),
    mul_div_cancel₀ _ (number_pos hm).ne']

/-- no other power has it.

* `hξ`, `hm`: `ξ ≠ 0`; `Pool.Peopled m`
* `ξ`: the exponent (implicit), `hξ`: not 0
* `m`: the population (implicit), `hm`: somebody is there, with positive numbers
* `v`: a power

The result: `v` has the mean powerlessness exactly if it is `oneValue ξ m`. -/
theorem eq_oneValue_iff {ξ : ℝ} (hξ : ξ ≠ 0) {m : Population ℝ} (hm : Peopled m) (v : ℝ) :
    number m * lowOf ξ v = aggLow ξ m ↔ v = oneValue ξ m := by
  refine ⟨fun h => ?_, fun h => by rw [h, number_mul_lowOf hξ hm]⟩
  rw [← number_mul_lowOf hξ hm] at h
  exact lowOf_inj hξ (mul_left_cancel₀ (number_pos hm).ne' h)

/-- the one value and the aggregate power of these humans differ by a term in their number.

* `hm`: `Pool.Peopled m`
* `ξ`: the exponent
* `m`: the population (implicit), `hm`: somebody is there, with positive numbers

The result is `oneValue ξ m = P(m) + (1/ξ) log₂ N`, with `N` the number of humans. -/
theorem oneValue_eq (ξ : ℝ) {m : Population ℝ} (hm : Peopled m) :
    oneValue ξ m = overHumans ξ m + 1 / ξ * Real.logb 2 (number m) := by
  rw [oneValue, overHumans, aggOf, levelL, levelL,
    Real.logb_div (aggLow_pos ξ hm.ne hm.pos).ne' (number_pos hm).ne']
  ring

/-- two populations have the same aggregate exactly if they have the same powerlessness.

* `hξ`, `hm`, `hm'`: `0 < ξ`; `Pool.Peopled m`; `Pool.Peopled m'`
* `ξ`: the exponent (implicit), `hξ`: positive
* `m`, `m'`: the populations (implicit), `hm`, `hm'`: somebody is in each

The result is the equivalence. -/
theorem overHumans_inj {ξ : ℝ} (hξ : 0 < ξ) {m m' : Population ℝ} (hm : Peopled m)
    (hm' : Peopled m') : overHumans ξ m = overHumans ξ m' ↔ aggLow ξ m = aggLow ξ m' := by
  rw [le_antisymm_iff, le_antisymm_iff, overHumans_le hξ hm hm', overHumans_le hξ hm' hm, and_comm]

/-- **One player for many humans, at one time.** The player that stands for all humans of `m` leaves
the aggregate as it is exactly if it gets `oneValue ξ m`; it does not matter who else lives.

* `hξ`, `hm`, `hn`: `0 < ξ`; `Pool.Peopled m`; `Lives.PosNumbers n`
* `ξ`: the exponent (implicit), `hξ`: positive
* `m`: the humans (implicit), `hm`: somebody is there, with positive numbers
* `n`: the others (implicit), `hn`: positive numbers; there may be none
* `v`: the value of the player

The result is the equivalence. -/
theorem onePlayer_iff {ξ : ℝ} (hξ : 0 < ξ) {m : Population ℝ} (hm : Peopled m) {n : Population ℝ}
    (hn : PosNumbers n) (v : ℝ) :
    overHumans ξ ((number m, v) ::ₘ n) = overHumans ξ (m + n) ↔ v = oneValue ξ m := by
  rw [overHumans_inj hξ (peopled_cons (number_pos hm) v hn) (hm.add hn), aggLow_cons, aggLow_add,
    add_left_inj]
  exact eq_oneValue_iff hξ.ne' hm v

/-! ### Several such players, and several levels -/

/-- **The coarse population**: every group of players becomes one player.

* `ξ`: the exponent
* `k`: the groups

The result: for each group its number of humans and its one value. -/
noncomputable def coarsen (ξ : ℝ) (k : Multiset (Population ℝ)) : Population ℝ :=
  k.map fun m => (number m, oneValue ξ m)

/-- the coarse population has the same number of humans and the same powerlessness.

* `hξ`, `hk`: `ξ ≠ 0`; `∀ m ∈ k, Pool.Peopled m`
* `ξ`: the exponent (implicit), `hξ`: not 0
* `k`: the groups, `hk`: somebody is in each

The result is the pair of equations; `k.sum` are the players of all groups together. -/
theorem coarsen_eq {ξ : ℝ} (hξ : ξ ≠ 0) (k : Multiset (Population ℝ)) (hk : ∀ m ∈ k, Peopled m) :
    number (coarsen ξ k) = number k.sum ∧ aggLow ξ (coarsen ξ k) = aggLow ξ k.sum := by
  induction k using Multiset.induction_on with
  | empty => exact ⟨rfl, rfl⟩
  | cons m k ih =>
    obtain ⟨h1, h2⟩ := ih fun m' h' => hk m' (Multiset.mem_cons_of_mem h')
    have e : coarsen ξ (m ::ₘ k) = (number m, oneValue ξ m) ::ₘ coarsen ξ k :=
      Multiset.map_cons _ _ _
    rw [e, Multiset.sum_cons, number_cons, number_add, aggLow_cons, aggLow_add, h1, h2]
    exact ⟨rfl, congrArg (· + aggLow ξ k.sum) (number_mul_lowOf hξ (hk m (k.mem_cons_self m)))⟩

/-- **Any number of players may stand for many humans each.**

* `hξ`, `hk`: `ξ ≠ 0`; `∀ m ∈ k, Pool.Peopled m`
* `ξ`: the exponent (implicit), `hξ`: not 0
* `k`: the groups, `hk`: somebody is in each

The result: the coarse population has the aggregate of the fine one. -/
theorem overHumans_coarsen {ξ : ℝ} (hξ : ξ ≠ 0) (k : Multiset (Population ℝ))
    (hk : ∀ m ∈ k, Peopled m) : overHumans ξ (coarsen ξ k) = overHumans ξ k.sum :=
  congrArg (levelL ξ) (coarsen_eq hξ k hk).2

/-- **It does not matter in how many levels one groups the humans.**

* `hξ`, `hk`: `ξ ≠ 0`; `∀ m ∈ k, Pool.Peopled m`
* `ξ`: the exponent (implicit), `hξ`: not 0
* `k`: the groups, `hk`: somebody is in each

The result: the one value of the players for the groups is the one value of all humans. -/
theorem oneValue_coarsen {ξ : ℝ} (hξ : ξ ≠ 0) (k : Multiset (Population ℝ))
    (hk : ∀ m ∈ k, Peopled m) : oneValue ξ (coarsen ξ k) = oneValue ξ k.sum := by
  rw [oneValue, oneValue, (coarsen_eq hξ k hk).1, (coarsen_eq hξ k hk).2]

/-! ### Whole lives: one stream of values -/

/-- **The one stream of values** for a player that stands for all humans of `m`: in every situation
the one value of the powers that they have there.

* `S`: the situations (implicit)
* `ξ`: the exponent
* `m`: the pairs (number of humans, life)

The result is a life. -/
noncomputable def oneStream (ξ : ℝ) (m : Population (S → ℝ)) : S → ℝ :=
  fun s => oneValue ξ (profile m s)

/-- **One stream of values stands for all humans of `m`** in the metric `L`: one player with the
number of these humans and the life `z` can take their place, in every prospect and whoever else
lives.

* `S`: the situations (implicit)
* `L`: the metric
* `m`: the pairs (number of humans, life)
* `z`: the stream of values

The result is a proposition. -/
def StandsFor (L : LongMetric) (m : Population (S → ℝ)) (z : S → ℝ) : Prop :=
  ∀ (μ : Prospect S) (n : Population (S → ℝ)), μ.Ok → PosNumbers n →
    L S μ ((number m, z) ::ₘ n) = L S μ (m + n)

/-- the powers in one situation, of two populations together.

* `s`: a situation
* `S`: the situations (implicit)
* `m`, `n`: the populations, `s`: the situation

The result is the equation. -/
theorem profile_add (m n : Population (S → ℝ)) (s : S) :
    profile (m + n) s = profile m s + profile n s := Multiset.map_add _ _ _

/-- a stream that stands for `m` has the one value in every situation, for each of the three orders:
let the situation last for ever.

* `S`: the situations (implicit)
* `hm`: `Pool.Peopled m`
* `p`: the numbers
* `m`: the humans (implicit), `hm`: somebody is there, with positive numbers
* `z`: the stream (implicit)
* `L`: the metric (implicit)
* `hL`: where one situation lasts for ever, `L` is the step over the humans up to a constant
* `h`: `z` stands for `m`

The result is `z = oneStream p.ξ m`. -/
theorem StandsFor.eq (p : Exps) {m : Population (S → ℝ)} (hm : Peopled m) {z : S → ℝ}
    {L : LongMetric} (hL : ∀ (s : S) (m : Population (S → ℝ)), Peopled m →
      L S (Meas.pure (.stay s)) m = overHumans p.ξ (profile m s) + levelL p.η p.κ)
    (h : StandsFor L m z) : z = oneStream p.ξ m := funext fun s => by
  have h1 := h (Meas.pure (.stay s)) 0 (pure_ok trivial) posNumbers_zero
  rw [hL s _ (peopled_cons (number_pos hm) z posNumbers_zero), hL s _ (hm.add posNumbers_zero),
    add_left_inj, profile_add, profile, Multiset.map_cons,
    ← number_map m fun x : S → ℝ => x s] at h1
  exact (onePlayer_iff p.ξ_pos (hm.at s) posNumbers_zero _).1 h1

/-- **First over the humans: one stream of values is right for every prospect and all others.**

* `S`: the situations (implicit)
* `hm`: `Pool.Peopled m`
* `p`: the numbers
* `m`: the humans (implicit), `hm`: somebody is there, with positive numbers
* `z`: a stream of values

The result: `z` stands for `m` exactly if it is `oneStream p.ξ m`. -/
theorem htc_standsFor_iff (p : Exps) {m : Population (S → ℝ)} (hm : Peopled m) (z : S → ℝ) :
    StandsFor (humansTimeChance p) m z ↔ z = oneStream p.ξ m := by
  refine ⟨fun h => h.eq p hm fun s m hm => (orders_stay p s hm).1, ?_⟩
  rintro rfl μ n _ _
  refine htc_congr p fun s => ?_
  rw [profile_add, aggLow_add, profile, Multiset.map_cons, aggLow_cons,
    ← number_mul_lowOf p.ξ_pos.ne' (hm.at s), profile, number_map m fun x : S → ℝ => x s]
  rfl

/-- **The metric of the published note.** One stream of values is right for every prospect and all
others: in every situation the one value of the powers there.

* `S`: the situations (implicit)
* `hm`: `Pool.Peopled m`
* `p`: the numbers of the note
* `m`: the humans (implicit), `hm`: somebody is there, with positive numbers
* `z`: a stream of values

The result is the equivalence. -/
theorem note_standsFor_iff (p : LongPar) {m : Population (S → ℝ)} (hm : Peopled m) (z : S → ℝ) :
    StandsFor (noteLong p) m z ↔ z = oneStream p.ξ m := htc_standsFor_iff (noteExps p) hm z

/-! ### The two orders that begin with the time of each life -/

/-- **First over time, then over the humans, then over chance: one number for each course of
events**, the one value of the members' powers over that course.

* `S`: the situations (implicit)
* `hm`, `hn`: `Pool.Peopled m`; `Lives.PosNumbers n`
* `p`: the numbers
* `μ`: the prospect
* `m`: the humans (implicit), `hm`: somebody is there, with positive numbers
* `n`: the others (implicit), `hn`: positive numbers; there may be none

The result: the metric is that of the coarse population, in which the player has this number at
every course. -/
theorem thc_onePlayer (p : Exps) (μ : Prospect S) {m n : Population (S → ℝ)} (hm : Peopled m)
    (hn : PosNumbers n) : timeHumansChance p S μ (m + n) = overChance p.θ μ fun c =>
      overHumans p.ξ
        ((number m, oneValue p.ξ (m.map fun q => (q.1, overTime p.η p.r p.κ q.2 c))) ::ₘ
          n.map fun q => (q.1, overTime p.η p.r p.κ q.2 c)) := by
  refine congrArg (overChance p.θ μ) (funext fun c => ?_)
  rw [Multiset.map_add, ← number_map m fun x : S → ℝ => overTime p.η p.r p.κ x c]
  refine ((onePlayer_iff p.ξ_pos (hm.map fun x : S → ℝ => overTime p.η p.r p.κ x c) ?_ _).2
    rfl).symm
  exact fun q hq => by obtain ⟨q', h, rfl⟩ := Multiset.mem_map.1 hq; exact hn q' h

/-- **First over the whole life, then over the humans: one number for the whole prospect**, the one
value of the members' own long-term powers.

* `S`: the situations (implicit)
* `hm`, `hn`: `Pool.Peopled m`; `Lives.PosNumbers n`
* `p`: the numbers
* `μ`: the prospect
* `m`: the humans (implicit), `hm`: somebody is there, with positive numbers
* `n`: the others (implicit), `hn`: positive numbers; there may be none
* `v`: a number

The result: the player with the own long-term power `v` leaves the metric as it is exactly if `v` is
that value. -/
theorem tch_onePlayer (p : Exps) (μ : Prospect S) {m n : Population (S → ℝ)} (hm : Peopled m)
    (hn : PosNumbers n) (v : ℝ) :
    overHumans p.ξ ((number m, v) ::ₘ n.map fun q => (q.1, ownPower p μ q.2)) =
        timeChanceHumans p S μ (m + n) ↔
      v = oneValue p.ξ (m.map fun q => (q.1, ownPower p μ q.2)) := by
  have e : timeChanceHumans p S μ (m + n) = overHumans p.ξ
      ((m.map fun q => (q.1, ownPower p μ q.2)) + n.map fun q => (q.1, ownPower p μ q.2)) :=
    congrArg (overHumans p.ξ) (Multiset.map_add _ _ _)
  rw [e, ← number_map m (ownPower p μ)]
  refine onePlayer_iff p.ξ_pos (hm.map (ownPower p μ)) ?_ v
  exact fun q hq => by obtain ⟨q', h, rfl⟩ := Multiset.mem_map.1 hq; exact hn q' h

end Entity

end SafeAgents

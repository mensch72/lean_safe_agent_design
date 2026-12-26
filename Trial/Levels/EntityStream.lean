import Trial.Levels.EntityValue
import Trial.AxiomPool.ChanceLemmas

/-!
# A player that stands for many humans: when one stream of values suffices (trial, for review)

Plan task 6.6. In the two orders that begin with the time of each life, the right input for the
player that stands for several humans depends on the course of events or on the whole prospect
(`thc_onePlayer`, `tch_onePlayer` in `EntityValue.lean`). Here: when is one stream of values, one
number for each situation, right for every prospect and whoever else lives?

* `ParallelLives m`: the powers of the members differ from each other by the same numbers in all
  situations.
* **`thc_standsFor_iff`**: first over time, then over the humans, then over chance: exactly if the
  exponents over the humans and over time are the same, or the lives are parallel.
* **`tch_standsFor_iff`**: first over the whole life, then over the humans: exactly if all three
  exponents are the same, or the lives are parallel.
* In both cases the stream is `oneStream`, the same as for the metric of the note.

The proof of "only if" lets the members meet two situations, one after the other or by a coin; then
the sum over the members of two powers mixed with another exponent has no equality in Minkowski's
inequality, except for parallel lives (`parallel_of_two`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definition for
review: `ParallelLives`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births Pool

namespace Entity

variable {S : Type}

/-- **The lives of `m` run in parallel**: every one of them is the same life `x` plus a number that
belongs to the player and does not depend on the situation.

* `S`: the situations (implicit)
* `m`: the pairs (number of humans, life)

The result is a proposition. -/
def ParallelLives (m : Population (S → ℝ)) : Prop :=
  ∃ x : S → ℝ, ∀ q ∈ m, ∃ c : ℝ, ∀ s, q.2 s = x s + c

/-! ### Parallel lives: one stream suffices -/

/-- a common shift passes through the one value.

* `a`: a number
* `hξ`, `hm`: `ξ ≠ 0`; `Pool.Peopled m`
* `X`: what a human can have (implicit)
* `ξ`: the exponent (implicit), `hξ`: not 0
* `m`: the population (implicit), `hm`: somebody is there, with positive numbers
* `f`: the power that is read off, `a`: the shift

The result is the equation. -/
theorem oneValue_shift {X : Type} {ξ : ℝ} (hξ : ξ ≠ 0) {m : Population X} (hm : Peopled m)
    (f : X → ℝ) (a : ℝ) : oneValue ξ (m.map fun q => (q.1, f q.2 + a)) =
      oneValue ξ (m.map fun q => (q.1, f q.2)) + a := by
  rw [oneValue_eq ξ (hm.map fun x => f x + a), oneValue_eq ξ (hm.map f), overHumans_shift hξ hm,
    number_map m fun x => f x + a, number_map m f]
  ring

/-- for parallel lives, any way of reading one power off a life that passes on common shifts can be
applied to the one stream instead of to the members.

* `S`: the situations (implicit)
* `hξ`, `hm`, `h`, `hΛ`: `ξ ≠ 0`; `Pool.Peopled m`; `Entity.ParallelLives m`; `∀ (x : S → ℝ) (a :
  ℝ), (Λ fun s ↦ x s + a) = Λ x + a`
* `ξ`: the exponent (implicit), `hξ`: not 0
* `m`: the humans (implicit), `hm`: somebody is there; `h`: their lives are parallel
* `s₀`: a situation
* `Λ`: the reading, `hΛ`: it passes on common shifts

The result: the reading of the one stream is the one value of the readings of the members. -/
theorem ParallelLives.read {ξ : ℝ} (hξ : ξ ≠ 0) {m : Population (S → ℝ)} (hm : Peopled m)
    (h : ParallelLives m) (s₀ : S) (Λ : (S → ℝ) → ℝ)
    (hΛ : ∀ (x : S → ℝ) (a : ℝ), Λ (fun s => x s + a) = Λ x + a) :
    Λ (oneStream ξ m) = oneValue ξ (m.map fun q => (q.1, Λ q.2)) := by
  obtain ⟨x, hx⟩ := h
  -- the number that belongs to a member
  have hc : ∀ q ∈ m, ∀ s, q.2 s = (q.2 s₀ - x s₀) + x s := fun q hq s => by
    obtain ⟨c, hc⟩ := hx q hq
    rw [hc s, hc s₀]
    ring
  have e1 : oneStream ξ m = fun s => x s + oneValue ξ (m.map fun q => (q.1, q.2 s₀ - x s₀)) :=
    funext fun s => by
      rw [oneStream, profile, Multiset.map_congr rfl fun q hq => congrArg (Prod.mk q.1) (hc q hq s),
        oneValue_shift hξ hm fun y : S → ℝ => y s₀ - x s₀, add_comm]
  have e2 : ∀ q ∈ m, Λ q.2 = (q.2 s₀ - x s₀) + Λ x := fun q hq => by
    rw [add_comm, ← hΛ]
    exact congrArg Λ (funext fun s => (hc q hq s).trans (add_comm _ _))
  rw [e1, hΛ, Multiset.map_congr rfl fun q hq => congrArg (Prod.mk q.1) (e2 q hq),
    oneValue_shift hξ hm fun y : S → ℝ => y s₀ - x s₀, add_comm]

/-! ### Two situations: only parallel lives -/

/-- a mixture with an exponent other than 1 is not the mean, unless there is nothing to mix.

* `he`, `ha`, `hb`, `hab`: `0 < e`; `0 < a`; `0 < b`; `a + b = 1`
* `hu`, `hv`: `0 < u`; `0 < v`
* `e`: the exponent (implicit), `he`: positive
* `a`, `b`: the weights (implicit), `ha`, `hb`: positive; `hab`: they add up to 1
* `u`, `v`: the numbers (implicit), `hu`, `hv`: positive

The result: for `e < 1` the mixture is at most the mean, for `1 < e` at least; in both cases there
is a strict inequality if `u ≠ v`. -/
theorem mix_two {e a b u v : ℝ} (he : 0 < e) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hu : 0 < u) (hv : 0 < v) :
    (e < 1 → (a * u ^ e + b * v ^ e) ^ (1 / e) ≤ a * u + b * v ∧
        (u ≠ v → (a * u ^ e + b * v ^ e) ^ (1 / e) < a * u + b * v)) ∧
      (1 < e → a * u + b * v ≤ (a * u ^ e + b * v ^ e) ^ (1 / e) ∧
        (u ≠ v → a * u + b * v < (a * u ^ e + b * v ^ e) ^ (1 / e))) := by
  have h0 : 0 < a * u + b * v := by positivity
  have h1 : 0 < a * u ^ e + b * v ^ e := by positivity
  have e1 : ((a * u + b * v) ^ e) ^ (1 / e) = a * u + b * v := by
    rw [← Real.rpow_mul h0.le, mul_one_div_cancel he.ne', Real.rpow_one]
  have hsame : u = v → (a * u ^ e + b * v ^ e) ^ (1 / e) = a * u + b * v := by
    rintro rfl
    rw [← add_mul, ← add_mul, hab, one_mul, one_mul, ← Real.rpow_mul hu.le,
      mul_one_div_cancel he.ne', Real.rpow_one]
  constructor <;> intro h
  · have k : u ≠ v → (a * u ^ e + b * v ^ e) ^ (1 / e) < a * u + b * v := fun huv => by
      have := (Real.strictConcaveOn_rpow he h).2 (Set.mem_Ici.2 hu.le) (Set.mem_Ici.2 hv.le) huv
        ha hb hab
      calc _ < ((a * u + b * v) ^ e) ^ (1 / e) :=
            Real.rpow_lt_rpow h1.le this (one_div_pos.2 he)
        _ = _ := e1
    exact ⟨(eq_or_ne u v).elim (fun h => (hsame h).le) fun h => (k h).le, k⟩
  · have k : u ≠ v → a * u + b * v < (a * u ^ e + b * v ^ e) ^ (1 / e) := fun huv => by
      have := (strictConvexOn_rpow h).2 (Set.mem_Ici.2 hu.le) (Set.mem_Ici.2 hv.le) huv ha hb hab
      calc _ = ((a * u + b * v) ^ e) ^ (1 / e) := e1.symm
        _ < _ := Real.rpow_lt_rpow (by positivity) this (one_div_pos.2 he)
    exact ⟨(eq_or_ne u v).elim (fun h => (hsame h).ge) fun h => (k h).le, k⟩

/-- **Two situations that are mixed with another exponent than that over the humans.** If the
mixture of the one stream is the one value of the members' mixtures, the members' powers differ from
the one stream by the same number in both situations.

* `S`: the situations (implicit)
* `hξ`, `hγ`, `hne`, `ha`: `0 < ξ`; `0 < γ`; `ξ ≠ γ`; `0 < a`
* `hb`, `hm`, `hq`: `0 < b`; `Pool.Peopled m`; `q ∈ m`
* `hΛ`: `∀ (x : S → ℝ), WholeLow.lowOf γ (Λ x) = a * WholeLow.lowOf γ (x s) + b * WholeLow.lowOf γ
  (x t)`
* `ξ`: the exponent over the humans (implicit), `hξ`: positive
* `γ`: the other exponent (implicit), `hγ`: positive; `hne`: it is another one
* `a`, `b`: the weights of the two situations (implicit), `ha`, `hb`: positive
* `s`, `t`: the two situations (implicit)
* `Λ`: the mixture (implicit), `hΛ`: its powerlessness is that of the two situations, weighted
* `m`: the humans (implicit), `hm`: somebody is there, with positive numbers
* `h`: the mixture of the one stream is the one value of the members' mixtures
* `q`: a member (implicit), `hq`: it belongs to `m`

The result is the equality of the two differences. -/
theorem parallel_of_two {ξ γ : ℝ} (hξ : 0 < ξ) (hγ : 0 < γ) (hne : ξ ≠ γ) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) {s t : S} {Λ : (S → ℝ) → ℝ}
    (hΛ : ∀ x : S → ℝ, lowOf γ (Λ x) = a * lowOf γ (x s) + b * lowOf γ (x t))
    {m : Population (S → ℝ)} (hm : Peopled m)
    (h : Λ (oneStream ξ m) = oneValue ξ (m.map fun q => (q.1, Λ q.2)))
    {q : ℝ × (S → ℝ)} (hq : q ∈ m) :
    q.2 s - oneStream ξ m s = q.2 t - oneStream ξ m t := by
  obtain ⟨z, hz⟩ : ∃ z, z = oneStream ξ m := ⟨_, rfl⟩
  rw [← hz] at h ⊢
  obtain ⟨e, he⟩ : ∃ e, e = γ / ξ := ⟨_, rfl⟩
  have he0 : 0 < e := he ▸ div_pos hγ hξ
  have he1 : e ≠ 1 := fun h => hne ((div_eq_one_iff_eq hξ.ne').1 (he ▸ h)).symm
  -- the shares of the two situations in the mixture of the stream
  obtain ⟨D, hD⟩ : ∃ D, D = a * lowOf γ (z s) + b * lowOf γ (z t) := ⟨_, rfl⟩
  have hD0 : 0 < D := hD ▸ add_pos (mul_pos ha (lowOf_pos _ _)) (mul_pos hb (lowOf_pos _ _))
  obtain ⟨α, hα⟩ : ∃ α, α = a * lowOf γ (z s) / D := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = b * lowOf γ (z t) / D := ⟨_, rfl⟩
  have hα0 : 0 < α := hα ▸ div_pos (mul_pos ha (lowOf_pos _ _)) hD0
  have hβ0 : 0 < β := hβ ▸ div_pos (mul_pos hb (lowOf_pos _ _)) hD0
  have hαβ : α + β = 1 := by rw [hα, hβ, ← add_div, ← hD, div_self hD0.ne']
  -- the powerlessness of a member relative to the stream, in the two situations
  obtain ⟨U, hU⟩ : ∃ U : (S → ℝ) → S → ℝ, ∀ x u, U x u = lowOf ξ (x u - z u) := ⟨_, fun _ _ => rfl⟩
  have hU0 : ∀ x u, 0 < U x u := fun x u => hU x u ▸ lowOf_pos _ _
  have hUe : ∀ x u, U x u ^ e = lowOf γ (x u - z u) := fun x u => by
    rw [hU, he, lowOf_rpow hξ.ne']
  have split : ∀ (x : S → ℝ) (u : S), lowOf γ (x u) = lowOf γ (z u) * lowOf γ (x u - z u) :=
    fun x u => by rw [← lowOf_add, add_sub_cancel]
  have e1 : ∀ x : S → ℝ, lowOf ξ (Λ x) =
      D ^ (1 / e) * (α * U x s ^ e + β * U x t ^ e) ^ (1 / e) := fun x => by
    have h1 : lowOf γ (Λ x) = D * (α * U x s ^ e + β * U x t ^ e) := by
      rw [hΛ, hUe, hUe, hα, hβ, split x s, split x t]
      field_simp
    rw [← Real.mul_rpow hD0.le (add_pos (mul_pos hα0 (Real.rpow_pos_of_pos (hU0 _ _) _))
      (mul_pos hβ0 (Real.rpow_pos_of_pos (hU0 _ _) _))).le, ← h1, he, one_div_div,
      lowOf_rpow hγ.ne']
  have ez : lowOf ξ (Λ z) = D ^ (1 / e) := by
    have : ∀ u, U z u = 1 := fun u => by rw [hU, sub_self, lowOf_zero]
    rw [e1, this, this, Real.one_rpow, mul_one, mul_one, hαβ, Real.one_rpow, mul_one]
  -- both sums over the members give the number of humans
  have sumU : ∀ u, (m.map fun q => q.1 * U q.2 u).sum = number m := fun u => by
    have h1 := number_mul_lowOf hξ.ne' (hm.at u)
    have h2 : oneValue ξ (profile m u) = z u := by rw [hz]; rfl
    rw [h2, aggLow, profile, Multiset.map_map, number_map m fun x : S → ℝ => x u] at h1
    have h3 : (m.map ((fun q => q.1 * lowOf ξ q.2) ∘ fun q => (q.1, q.2 u))).sum =
        lowOf ξ (z u) * (m.map fun q => q.1 * U q.2 u).sum := by
      rw [← Multiset.sum_map_mul_left]
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun q _ => ?_)
      show q.1 * lowOf ξ (q.2 u) = _
      rw [hU, show q.2 u = z u + (q.2 u - z u) by ring, lowOf_add, add_sub_cancel]
      ring
    rw [h3, mul_comm] at h1
    exact (mul_left_cancel₀ (lowOf_pos ξ (z u)).ne' h1).symm
  have sumG : (m.map fun q => q.1 * (α * U q.2 s + β * U q.2 t)).sum = number m := by
    have : (fun q : ℝ × (S → ℝ) => q.1 * (α * U q.2 s + β * U q.2 t)) =
        fun q => α * (q.1 * U q.2 s) + β * (q.1 * U q.2 t) := funext fun q => by ring
    rw [this, Multiset.sum_map_add, Multiset.sum_map_mul_left, Multiset.sum_map_mul_left, sumU,
      sumU, ← add_mul, hαβ, one_mul]
  have sumF : (m.map fun q => q.1 * (α * U q.2 s ^ e + β * U q.2 t ^ e) ^ (1 / e)).sum =
      number m := by
    have h1 := number_mul_lowOf hξ.ne' (hm.map Λ)
    rw [← h, number_map m Λ, ez, aggLow, Multiset.map_map] at h1
    have h3 : (m.map ((fun q => q.1 * lowOf ξ q.2) ∘ fun q => (q.1, Λ q.2))).sum =
        D ^ (1 / e) * (m.map fun q =>
          q.1 * (α * U q.2 s ^ e + β * U q.2 t ^ e) ^ (1 / e)).sum := by
      rw [← Multiset.sum_map_mul_left]
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun q _ => ?_)
      show q.1 * lowOf ξ (Λ q.2) = _
      rw [e1]
      ring
    rw [h3, mul_comm] at h1
    exact (mul_left_cancel₀ (Real.rpow_pos_of_pos hD0 _).ne' h1).symm
  -- so there is no strict inequality for any member
  have hUeq : U q.2 s = U q.2 t := by
    by_contra hcon
    rcases lt_or_gt_of_ne he1 with h1 | h1
    · have k := fun q : ℝ × (S → ℝ) =>
        (mix_two he0 hα0 hβ0 hαβ (hU0 q.2 s) (hU0 q.2 t)).1 h1
      have := Multiset.sum_lt_sum
        (fun q hq => mul_le_mul_of_nonneg_left (k q).1 (hm.pos q hq).le)
        ⟨q, hq, mul_lt_mul_of_pos_left ((k q).2 hcon) (hm.pos q hq)⟩
      rw [sumF, sumG] at this
      exact this.false
    · have k := fun q : ℝ × (S → ℝ) =>
        (mix_two he0 hα0 hβ0 hαβ (hU0 q.2 s) (hU0 q.2 t)).2 h1
      have := Multiset.sum_lt_sum
        (fun q hq => mul_le_mul_of_nonneg_left (k q).1 (hm.pos q hq).le)
        ⟨q, hq, mul_lt_mul_of_pos_left ((k q).2 hcon) (hm.pos q hq)⟩
      rw [sumF, sumG] at this
      exact this.false
  rw [hU, hU] at hUeq
  exact lowOf_inj hξ.ne' hUeq

/-- if every member differs from the one stream by the same number in any two situations, the lives
are parallel.

* `S`: the situations (implicit)
* `ξ`: the exponent (implicit)
* `m`: the humans (implicit)
* `h`: the premise

The result is `ParallelLives m`. -/
theorem parallelLives_of {ξ : ℝ} {m : Population (S → ℝ)}
    (h : ∀ s t : S, ∀ q ∈ m, q.2 s - oneStream ξ m s = q.2 t - oneStream ξ m t) :
    ParallelLives m := by
  refine ⟨oneStream ξ m, fun q hq => ?_⟩
  rcases isEmpty_or_nonempty S with hS | ⟨⟨s₀⟩⟩
  · exact ⟨0, fun s => (hS.false s).elim⟩
  · exact ⟨q.2 s₀ - oneStream ξ m s₀, fun s => by rw [h s₀ s q hq]; ring⟩

/-! ### The two orders -/

/-- first over time, a stream that stands for `m` fits every course of events.

* `S`: the situations (implicit)
* `hL`, `hm`, `hc`: `Pool.LivesSure p L`; `Pool.Peopled m`; `c.Ok`
* `p`: the numbers
* `L`: the metric (implicit), `hL`: without chance it adds up each life over time first
* `m`: the humans (implicit), `hm`: somebody is there, with positive numbers
* `h`: the one stream stands for `m`
* `c`: the course (implicit), `hc`: no time is negative

The result: the power of the one stream over the course is the one value of the members' powers. -/
theorem StandsFor.course (p : Exps) {L : LongMetric} (hL : LivesSure p L)
    {m : Population (S → ℝ)} (hm : Peopled m) (h : StandsFor L m (oneStream p.ξ m)) {c : Course S}
    (hc : c.Ok) : overTime p.η p.r p.κ (oneStream p.ξ m) c =
      oneValue p.ξ (m.map fun q => (q.1, overTime p.η p.r p.κ q.2 c)) := by
  have h1 := h (Meas.pure c) 0 (pure_ok hc) posNumbers_zero
  rw [hL S c _ hc (peopled_cons (number_pos hm) _ posNumbers_zero),
    hL S c _ hc (hm.add posNumbers_zero), Multiset.map_cons, Multiset.map_add,
    ← number_map m fun x : S → ℝ => overTime p.η p.r p.κ x c] at h1
  exact (onePlayer_iff p.ξ_pos (hm.map fun x : S → ℝ => overTime p.η p.r p.κ x c)
    posNumbers_zero _).1 h1

/-- first over time, if one stream stands for `m` and the exponents over the humans and over time
differ, the lives are parallel: let two situations follow each other.

* `S`: the situations (implicit)
* `p`: the numbers
* `L`, `hL`, `m`, `hm`, `h`: as in `StandsFor.course`
* `hne`: the exponents over the humans and over time differ

The result is `ParallelLives m`. -/
theorem StandsFor.parallel_time (p : Exps) {L : LongMetric} (hL : LivesSure p L)
    {m : Population (S → ℝ)} (hm : Peopled m) (h : StandsFor L m (oneStream p.ξ m))
    (hne : p.ξ ≠ p.η) : ParallelLives m := by
  obtain ⟨d, hd, hd2⟩ := exists_disc p.r_pos (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  refine parallelLives_of (ξ := p.ξ) fun s t q hq => ?_
  have hc : (Course.move d s (.stay t)).Ok := ⟨hd.le, trivial⟩
  refine parallel_of_two p.ξ_pos p.η_pos hne (a := p.κ * (1 / 2)) (b := 1 / 2 * p.κ)
    (by have := p.κ_pos; positivity) (by have := p.κ_pos; positivity)
    (Λ := fun x => overTime p.η p.r p.κ x (.move d s (.stay t))) (fun x => ?_) hm
    (h.course p hL hm hc) hq
  rw [lowOf_overTime p x hc, Course.total, Course.total, hd2]
  ring

/-- **First over time, then over the humans, then over chance: when one stream of values suffices.**

* `S`: the situations (implicit)
* `hm`: `Pool.Peopled m`
* `p`: the numbers
* `m`: the humans (implicit), `hm`: somebody is there, with positive numbers
* `z`: a stream of values

The result: `z` stands for `m` exactly if it is `oneStream p.ξ m`, and the exponents over the humans
and over time are the same or the lives are parallel. -/
theorem thc_standsFor_iff (p : Exps) {m : Population (S → ℝ)} (hm : Peopled m) (z : S → ℝ) :
    StandsFor (timeHumansChance p) m z ↔
      z = oneStream p.ξ m ∧ (p.ξ = p.η ∨ ParallelLives m) := by
  constructor
  · intro h
    obtain rfl := h.eq p hm fun s m hm => (orders_stay p s hm).2.1
    exact ⟨rfl, or_iff_not_imp_left.2 fun hne => h.parallel_time p (thc_livesSure p) hm hne⟩
  · rintro ⟨rfl, h | h⟩ μ n hμ hn
    · rw [thc_same_htc h S μ _ hμ (peopled_cons (number_pos hm) _ hn),
        thc_same_htc h S μ _ hμ (hm.add hn)]
      exact (htc_standsFor_iff p hm _).2 rfl μ n hμ hn
    · rw [thc_onePlayer p μ hm hn]
      refine overChance_congr fun c hc => ?_
      obtain ⟨s₀, -⟩ := exists_spends c
      rw [Multiset.map_cons, ← h.read p.ξ_pos.ne' hm s₀ (fun x => overTime p.η p.r p.κ x c)
        fun x a => overTime_shift p x a (hμ.timed c hc)]

/-- the own long-term power passes on common shifts.

* `S`: the situations (implicit)
* `a`: a number
* `hμ`: `μ.Ok`
* `p`: the numbers
* `μ`: the prospect (implicit), `hμ`: a probability law without negative times
* `x`: the life, `a`: the shift

The result is the equation. -/
theorem ownPower_shift (p : Exps) {μ : Prospect S} (hμ : μ.Ok) (x : S → ℝ) (a : ℝ) :
    ownPower p μ (fun s => x s + a) = ownPower p μ x + a :=
  (overChance_congr fun c hc => overTime_shift p x a (hμ.timed c hc)).trans
    (overChance_shift p.θ_pos.ne' hμ.prob _ a)

/-- **First over the whole life, then over the humans: when one stream of values suffices.**

* `S`: the situations (implicit)
* `hm`: `Pool.Peopled m`
* `p`: the numbers
* `m`: the humans (implicit), `hm`: somebody is there, with positive numbers
* `z`: a stream of values

The result: `z` stands for `m` exactly if it is `oneStream p.ξ m`, and all three exponents are the
same or the lives are parallel. -/
theorem tch_standsFor_iff (p : Exps) {m : Population (S → ℝ)} (hm : Peopled m) (z : S → ℝ) :
    StandsFor (timeChanceHumans p) m z ↔
      z = oneStream p.ξ m ∧ (p.ξ = p.η ∧ p.ξ = p.θ ∨ ParallelLives m) := by
  constructor
  · intro h
    obtain rfl := h.eq p hm fun s m hm => (orders_stay p s hm).2.2
    refine ⟨rfl, or_iff_not_imp_right.2 fun hpar => ⟨?_, ?_⟩⟩
    · by_contra hne
      exact hpar (h.parallel_time p (tch_livesSure p) hm hne)
    · by_contra hne
      refine hpar (parallelLives_of (ξ := p.ξ) fun s t q hq => ?_)
      -- a coin between two situations, each of which lasts for ever
      have hμ : Prospect.Ok (mixLaw (1 / 2) (Meas.pure (.stay s)) (Meas.pure (.stay t)) :
          Prospect S) := ok_mix (pure_ok (c := .stay s) trivial) (pure_ok (c := .stay t) trivial)
        (by norm_num) (by norm_num)
      have hl := lowOf_pos p.θ (levelL p.η p.κ)
      refine parallel_of_two p.ξ_pos p.θ_pos hne
        (a := 1 / 2 * lowOf p.θ (levelL p.η p.κ)) (b := 1 / 2 * lowOf p.θ (levelL p.η p.κ))
        (by positivity) (by positivity)
        (Λ := ownPower p (mixLaw (1 / 2) (Meas.pure (.stay s)) (Meas.pure (.stay t))))
        (fun x => ?_) hm ?_ hq
      · rw [ownPower, lowOf_overChance p.θ_pos.ne' hμ.prob, Pool.expect_mix, Meas.expect_pure,
          Meas.expect_pure, overTime_stay, overTime_stay, lowOf_add, lowOf_add]
        ring
      · refine (tch_onePlayer p _ hm posNumbers_zero _).1 ?_
        rw [← h _ 0 hμ posNumbers_zero, timeChanceHumans, Multiset.map_cons]
        rfl
  · rintro ⟨rfl, h | h⟩ μ n hμ hn
    · rw [tch_same_htc h.1 h.2 S μ _ hμ (peopled_cons (number_pos hm) _ hn),
        tch_same_htc h.1 h.2 S μ _ hμ (hm.add hn)]
      exact (htc_standsFor_iff p hm _).2 rfl μ n hμ hn
    · obtain ⟨c, -⟩ := Finsupp.support_nonempty_iff.2 (show μ ≠ 0 from fun h0 => by
        have := hμ.prob.2
        rw [h0, Meas.mass, Finsupp.sum_zero_index] at this
        exact zero_ne_one this)
      obtain ⟨s₀, -⟩ := exists_spends c
      refine Eq.trans ?_ ((tch_onePlayer p μ hm hn _).2
        (h.read p.ξ_pos.ne' hm s₀ (ownPower p μ) (ownPower_shift p hμ)))
      rw [timeChanceHumans, Multiset.map_cons]
      rfl

end Entity

end SafeAgents

import Trial.AxiomPool.OverTime

/-!
# The pool of axioms: stretches of time (trial, for review)

Axioms on sure courses of events, for every metric of long-term power, with numbers of humans. No
axiom is required. `p` are the numbers of a metric: `ξ` over the humans, `η` over time, `r` the rate
of discounting. The exponent `θ` over chance plays no part here. "The two orders" are those that
first look at the time of each life, `timeChanceHumans` and `timeHumansChance`.

| Axiom | the note's metric, `humansTimeChance` | the two orders |
|---|---|---|
| `AxiomExchangeTimes`, stays of the same discounted length | holds | holds |
| `AxiomExchangeTimes`, stays of the same duration | fails | fails |
| `AxiomStretch`: a stretch that no human alone can tell apart | exactly if `ξ = η` | holds |

**Status**: every theorem is proved with the standard axioms only; no `sorry`. For review: the
axioms, `after`, `duration` and `discLength`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births

namespace Pool

variable {S : Type} {L : LongMetric}

/-! ### Exchanging two stays -/

/-- a list of stays, and then a course.

* `S`: the situations (implicit)
* `l`: the stays: pairs of a time and a situation
* `c`: what follows

The result is a course. -/
def after (l : List (ℝ × S)) (c : Course S) : Course S := l.foldr (fun q c => .move q.1 q.2 c) c

/-- the duration of a list of stays.

* `S`: the situations (implicit)
* `l`: the stays

The result is the sum of the times. -/
def duration (l : List (ℝ × S)) : ℝ := (l.map Prod.fst).sum

/-- the discounted length of a stay that starts at `t` and lasts for `d`, times the rate.

* `t`, `d`: a number
* `r`: the rate; `t`, `d`: the start and the duration

The result is `e^(−r t) (1 − e^(−r d))`. -/
noncomputable def discLength (r t d : ℝ) : ℝ := expFactor r t * (1 - expFactor r d)

/-- **Two stays of the same length may be exchanged**: if what happens during two stays changes
places, the value stays.

* `len`: how long a stay is that starts at `t` and lasts for `d`: its duration `d`, or its
  discounted length `discLength r t d`
* `L`: the metric

Reading: the length is measured as the metric discounts time (`exchange_disc`); with the plain
duration as the length the axiom fails for the metric of the published note (`not_exchange_plain`).
The result is a proposition; with `discLength r` it excludes metrics that discount in another
way. -/
def AxiomExchangeTimes (len : ℝ → ℝ → ℝ) (L : LongMetric) : Prop := ∀ (S : Type)
  (m : Population (S → ℝ)) (l l' : List (ℝ × S)) (d d' : ℝ) (s s' : S) (c : Course S), Peopled m →
  (after l (.move d s (after l' (.move d' s' c)))).Ok →
  len (duration l) d = len (duration l + d + duration l') d' →
  L S (Meas.pure (after l (.move d s (after l' (.move d' s' c))))) m =
    L S (Meas.pure (after l (.move d s' (after l' (.move d' s c))))) m

/-- the total of a list of stays and of what follows.

* `S`: the situations (implicit)
* `r`, `κ`, `y`: the rate, the unit and a number for each situation
* `l`: the stays

The result: a number for the stays, plus the total of what follows, discounted by the duration of
the stays. -/
theorem total_after (r κ : ℝ) (y : S → ℝ) (l : List (ℝ × S)) : ∃ a, ∀ c : Course S,
    (after l c).total r κ y = a + expFactor r (duration l) * c.total r κ y := by
  induction l with
  | nil => exact ⟨0, fun c => by simp [after, duration, expFactor]⟩
  | cons q l ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨κ * (1 - expFactor r q.1) * y q.2 + expFactor r q.1 * a, fun c => ?_⟩
    have e : expFactor r (duration (q :: l)) = expFactor r q.1 * expFactor r (duration l) := by
      simp only [duration, List.map_cons, List.sum_cons, expFactor]
      rw [← Real.exp_add]
      congr 1
      ring
    show (Course.move q.1 q.2 (after l c)).total r κ y = _
    rw [Course.total, ha, e]
    ring

/-- two stays of the same discounted length may be exchanged in a discounted total.

* `S`: the situations (implicit)
* `h`: `Pool.discLength r (Pool.duration l) d = Pool.discLength r (Pool.duration l + d +
  Pool.duration l') d'`
* `r`, `κ`, `y`: the rate, the unit and a number for each situation
* `l`, `d`, `s`, `l'`, `d'`, `s'`, `c`: the course; `h`: the two lengths are the same

The result is the equality of the totals. -/
theorem total_exchange (r κ : ℝ) (y : S → ℝ) (l l' : List (ℝ × S)) (d d' : ℝ) (s s' : S)
    (c : Course S)
    (h : discLength r (duration l) d = discLength r (duration l + d + duration l') d') :
    (after l (.move d s (after l' (.move d' s' c)))).total r κ y =
      (after l (.move d s' (after l' (.move d' s c)))).total r κ y := by
  obtain ⟨a, ha⟩ := total_after r κ y l
  obtain ⟨a', ha'⟩ := total_after r κ y l'
  have e : expFactor r (duration l + d + duration l') =
      expFactor r (duration l) * expFactor r d * expFactor r (duration l') := by
    simp only [expFactor, ← Real.exp_add]
    congr 1
    ring
  rw [discLength, discLength, e] at h
  simp only [ha, ha', Course.total]
  linear_combination κ * (y s - y s') * h

/-- **All three orders allow to exchange two stays of the same discounted length**, for all numbers.
The metric of the published note is the case `θ = η` of the first.

* `p`: the numbers

The result is the axiom, with the length measured by the rate of the metric. -/
theorem exchange_disc (p : Exps) : AxiomExchangeTimes (discLength p.r) (humansTimeChance p) ∧
    AxiomExchangeTimes (discLength p.r) (timeChanceHumans p) ∧
    AxiomExchangeTimes (discLength p.r) (timeHumansChance p) := by
  refine ⟨fun S m l l' d d' s s' c _ _ h => ?_, fun S m l l' d d' s s' c _ _ h => ?_,
    fun S m l l' d d' s s' c _ _ h => ?_⟩
  · rw [htc_pure, htc_pure, overTime, overTime, total_exchange p.r p.κ _ l l' d d' s s' c h]
  · rw [tch_pure, tch_pure]
    simp only [overTime, total_exchange p.r p.κ _ l l' d d' s s' c h]
  · rw [thc_pure, thc_pure]
    simp only [overTime, total_exchange p.r p.κ _ l l' d d' s s' c h]

/-- **For one human on a sure course the metric is the step over time**, as for all three orders.

* `L`: the metric
* `p`: the numbers; `L`: the metric

The result is a proposition (`oneLife`). -/
def OneLife (p : Exps) (L : LongMetric) : Prop := ∀ (S : Type) (c : Course S) (x : S → ℝ),
  L S (Meas.pure c) {(1, x)} = overTime p.η p.r p.κ x c

/-- all three orders are `OneLife`; the metric of the published note is the case `θ = η` of the
first.

* `p`: the numbers

The result is the three facts. -/
theorem oneLife (p : Exps) : OneLife p (humansTimeChance p) ∧ OneLife p (timeChanceHumans p) ∧
    OneLife p (timeHumansChance p) :=
  ⟨fun _ _ x => (single_htc p _ x).trans (overChance_sure p.θ_pos.ne' _ _),
    fun _ _ x => (single_tch p _ x).trans (overChance_sure p.θ_pos.ne' _ _),
    fun _ _ x => (single_thc p _ x).trans (overChance_sure p.θ_pos.ne' _ _)⟩

/-- **With the plain duration as the length, two stays may not be exchanged**, in none of the three
orders: what comes earlier has more weight.

* `L`: the metric (implicit)
* `hL`: `Pool.OneLife p L`
* `p`: the numbers (implicit); `hL`: `OneLife`, which holds for all three orders

The result: the axiom with the duration as the length is false. -/
theorem OneLife.not_exchange_plain {p : Exps} (hL : OneLife p L) :
    ¬ AxiomExchangeTimes (fun _ d => d) L := fun h => by
  obtain ⟨d, hd, e⟩ := exists_disc p.r_pos (w := 1 / 2) (by norm_num) (by norm_num)
  let x : Bool → ℝ := fun b => bif b then 1 else 0
  have ok : ∀ b b', (Course.move d b (.move d b' (.stay true))).Ok :=
    fun _ _ => ⟨hd.le, hd.le, trivial⟩
  have k : L Bool (Meas.pure (.move d true (.move d false (.stay true)))) {(1, x)} =
      L Bool (Meas.pure (.move d false (.move d true (.stay true)))) {(1, x)} :=
    h Bool {(1, x)} [] [] d d true false (.stay true) (one_peopled one_pos x) (ok _ _) rfl
  rw [hL, hL] at k
  have k' := congrArg (lowOf p.η) k
  rw [lowOf_overTime p x (ok _ _), lowOf_overTime p x (ok _ _)] at k'
  simp only [Course.total, e] at k'
  have hne : lowOf p.η (x true) ≠ lowOf p.η (x false) := fun h' =>
    one_ne_zero (lowOf_inj p.η_pos.ne' h')
  refine hne (mul_left_cancel₀ p.κ_pos.ne' ?_)
  linear_combination 4 * k'

/-! ### A stretch that no human alone can tell apart -/

/-- **A stretch of time may be replaced if no human alone sees a difference**: two lists of stays of
the same duration have, for every human alone, the same value whatever follows; then they have the
same value for all humans together, whatever comes before and after. Reading: the stretch is sure,
and "a human alone sees no difference" is said with the metric for this human alone.

* `L`: the metric

The result is a proposition; it excludes the metric of the published note for `ξ ≠ η`. -/
def AxiomStretch (L : LongMetric) : Prop := ∀ (S : Type) (m : Population (S → ℝ))
  (l l' : List (ℝ × S)), Peopled m → (∀ q ∈ l, 0 ≤ q.1) → (∀ q ∈ l', 0 ≤ q.1) →
  duration l = duration l' → (∀ q ∈ m, ∀ c : Course S, c.Ok →
    L S (Meas.pure (after l c)) {(1, q.2)} = L S (Meas.pure (after l' c)) {(1, q.2)}) →
  ∀ (k : List (ℝ × S)) (c : Course S), (∀ q ∈ k, 0 ≤ q.1) → c.Ok →
    L S (Meas.pure (after k (after l c))) m = L S (Meas.pure (after k (after l' c))) m

/-- stays without negative times, and then a course without negative times.

* `S`: the situations (implicit)
* `hl`, `hc`: `∀ q ∈ l, 0 ≤ q.1`; `c.Ok`
* `l`, `c`: the stays and the course (implicit); `hl`, `hc`: no negative time

The result: the whole has no negative time. -/
theorem ok_after {l : List (ℝ × S)} {c : Course S} (hl : ∀ q ∈ l, 0 ≤ q.1) (hc : c.Ok) :
    (after l c).Ok := by
  induction l with
  | nil => exact hc
  | cons q l ih =>
    exact ⟨hl q List.mem_cons_self, ih fun q hq => hl q (List.mem_cons_of_mem _ hq)⟩

/-- a metric that is first over the time of each life is the step over time for one human.

* `L`: the metric (implicit)
* `hL`: `Pool.LivesFirst p L`
* `p`: the numbers (implicit); `hL`: `LivesFirst`

The result is `OneLife`. -/
theorem LivesFirst.one {p : Exps} (hL : LivesFirst p L) : OneLife p L := fun S c x =>
  (hL S c {(1, x)}).trans (aggOf_one p.ξ_pos.ne' _)

/-- **Both orders over the time of lives need no more than what every human alone sees**, for all
numbers.

* `L`: the metric (implicit)
* `hL`: `Pool.LivesFirst p L`
* `p`: the numbers (implicit); `hL`: `LivesFirst`, which holds for both orders

The result is the axiom. -/
theorem LivesFirst.stretch {p : Exps} (hL : LivesFirst p L) : AxiomStretch L :=
  fun S m l l' _ hl hl' _ h k c _ hc => by
    rw [hL, hL]
    refine congrArg (overHumans p.ξ) (Multiset.map_congr rfl fun q hq =>
      congrArg (Prod.mk q.1) ?_)
    have e := congrArg (lowOf p.η) (h q hq c hc)
    rw [hL.one, hL.one, lowOf_overTime p _ (ok_after hl hc),
      lowOf_overTime p _ (ok_after hl' hc)] at e
    obtain ⟨a, ha⟩ := total_after p.r p.κ (fun s => lowOf p.η (q.2 s)) k
    rw [overTime, overTime, ha, ha, e]

/-- **For the metric of the published note, and for `humansTimeChance` with any `θ`, what every
human alone sees of a stretch suffices exactly if `ξ = η`.**

* `p`: the numbers

The result is the equivalence. -/
theorem htc_stretch_iff (p : Exps) : AxiomStretch (humansTimeChance p) ↔ p.ξ = p.η := by
  refine ⟨fun h => by_contra fun hne => ?_, fun h S m l l' hm hl hl' hd hs k c hk hc => ?_⟩
  · obtain ⟨d, hd, e⟩ := exists_disc p.r_pos (w := 2 / 3) (by norm_num) (by norm_num)
    obtain ⟨d', hd', e'⟩ := exists_disc p.r_pos (w := 1 / 2) (by norm_num) (by norm_num)
    let x : Spot → ℝ := fun s => match s with
      | .start => 0 | .mid => 1 | .fin b => bif b then 0 else 1
    let y : Spot → ℝ := fun s => match s with
      | .start => 1 | .mid => 0 | .fin b => bif b then 0 else 1
    have t : ∀ (z : Spot → ℝ) (s s' : Spot) (c : Course Spot),
        (after [(d, s), (d', s')] c).total p.r p.κ z =
          p.κ / 3 * (z s + z s') + 1 / 3 * c.total p.r p.κ z := fun z s s' c => by
      simp only [after, List.foldr, Course.total, e, e']
      ring
    have o : ∀ s s' : Spot, ∀ q ∈ [(d, s), (d', s')], (0 : ℝ) ≤ q.1 := fun s s' q hq => by
      rcases List.mem_pair.1 hq with rfl | rfl
      · exact hd.le
      · exact hd'.le
    have hP := pair_peopled one_pos one_pos x y
    have k := h Spot {(1, x), (1, y)} [(d, .start), (d', .mid)] [(d, .fin true), (d', .fin false)]
      hP (o _ _) (o _ _) rfl (fun q hq c hc => by
        rw [(oneLife p).1, (oneLife p).1, overTime, overTime, t, t]
        rcases Multiset.mem_cons.1 hq with rfl | hq
        · rfl
        · rw [Multiset.mem_singleton.1 hq]
          simp only [y, Bool.cond_true, Bool.cond_false]
          rw [add_comm (lowOf p.η 1)]) [] (.stay .start) (fun q hq => absurd hq List.not_mem_nil)
      trivial
    have k' := congrArg (lowOf p.η) k
    simp only [after, List.foldr] at k'
    have ok : ∀ s s' : Spot, (Course.move d s (.move d' s' (.stay .start))).Ok :=
      fun _ _ => ⟨hd.le, hd'.le, trivial⟩
    have t' := fun (z : Spot → ℝ) (s s' : Spot) => t z s s' (.stay .start)
    simp only [after, List.foldr] at t'
    rw [low_htc p _ (ok _ _), low_htc p _ (ok _ _), t', t'] at k'
    have v : ∀ s, lowOf p.η (overHumans p.ξ (profile {(1, x), (1, y)} s)) =
        (lowOf p.ξ (x s) + lowOf p.ξ (y s)) ^ (p.η / p.ξ) := fun s => by
      have hs : 0 < aggLow p.ξ (profile {(1, x), (1, y)} s) :=
        aggLow_pos p.ξ (hP.map fun f : Spot → ℝ => f s).ne (hP.map fun f : Spot → ℝ => f s).pos
      rw [overHumans, aggOf, lowOf_levelL_rpow _ _ hs]
      show (aggLow p.ξ {(1, x s), (1, y s)}) ^ _ = _
      rw [low_pair, one_mul, one_mul]
    simp only [v, x, y, Bool.cond_true, Bool.cond_false] at k'
    have hA := lowOf_pos p.ξ 0
    have hB := lowOf_pos p.ξ 1
    have hAB : lowOf p.ξ 0 ≠ lowOf p.ξ 1 := fun h' => zero_ne_one (lowOf_inj p.ξ_pos.ne' h')
    generalize lowOf p.ξ 0 = A at *
    generalize lowOf p.ξ 1 = B at *
    refine pow_mean_ne (div_pos p.η_pos p.ξ_pos)
      (fun h' => hne ((div_eq_one_iff_eq p.ξ_pos.ne').1 h').symm) (a := A + A) (b := B + B)
      (by positivity) (by positivity) (fun h' => hAB (by linarith)) ?_
    rw [show (A + A + (B + B)) / 2 = A + B by ring]
    rw [add_comm B A] at k'
    refine mul_left_cancel₀ p.κ_pos.ne' ?_
    linear_combination 3 * k'
  · have hL := (livesFirst p).2
    have o := fun {l : List (ℝ × S)} (hl : ∀ q ∈ l, 0 ≤ q.1) =>
      ok_after (l := l) hl hc
    rw [← hL.eq_htc h hm (ok_after hk (o hl)), ← hL.eq_htc h hm (ok_after hk (o hl'))]
    refine hL.stretch S m l l' hm hl hl' hd (fun q hq c hc => ?_) k c hk hc
    rw [hL.one, hL.one, ← (oneLife p).1, ← (oneLife p).1]
    exact hs q hq c hc

end Pool

end SafeAgents

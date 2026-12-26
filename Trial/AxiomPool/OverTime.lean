import Trial.AxiomPool.RecursionVerdicts

/-!
# Trial: The pool of axioms: a common past, and times at which two worlds agree

Axioms on sure courses of events, for every metric of long-term power, with numbers of humans. No
axiom is required. `p` are the numbers of a metric: `ξ` over the humans, `η` over time, `r` the rate
of discounting. The exponent `θ` over chance plays no part here.

| Axiom | the note's metric, `humansTimeChance` | the two orders over the time of lives |
|---|---|---|
| `AxiomPrefix`: a common first stay does not matter | holds | exactly if `ξ = η` |
| `AxiomTimes`: times at which two worlds agree do not matter | holds | exactly if `ξ = η` |
| `AxiomWeakPast`: who had less before does not count for less now | holds | exactly if `η ≤ ξ` |
| `AxiomWeakPastMore`: who had less before counts for more now | fails | exactly if `η < ξ` |

The axioms on two exchanged stays, on stretches of time, on the future and on rates of one's own are
in `Stretches.lean` and `FutureRates.lean`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. For review: the
axioms.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births

namespace Pool

variable {S T H X : Type} {L : LongMetric}

/-! ### The axioms -/

/-- **A common first stay does not matter**: two sure courses compare in the same way after the same
first stay is put before both.

* `L`: the metric

The result is a proposition; it excludes both orders over the time of lives for `ξ ≠ η`. -/
def AxiomPrefix (L : LongMetric) : Prop := ∀ (S : Type) (m : Population (S → ℝ)) (d : ℝ) (s : S)
  (c c' : Course S), Peopled m → 0 ≤ d → c.Ok → c'.Ok →
  (L S (Meas.pure (.move d s c)) m ≤ L S (Meas.pure (.move d s c')) m ↔
    L S (Meas.pure c) m ≤ L S (Meas.pure c') m)

/-- **Times at which two worlds agree do not matter**: two worlds share a sure course and agree in
the situations of a set `A`; their comparison stays the same if what they share there is replaced by
something else that they share. Every player keeps its number of humans.

* `L`: the metric

In the statement `x`, `x'` are the lives in the two worlds, and `y`, `y'` those after the change.
The result is a proposition; it excludes both orders over the time of lives for `ξ ≠ η`. -/
def AxiomTimes (L : LongMetric) : Prop := ∀ (S H : Type) [Fintype H] [Nonempty H] (c : Course S)
  (ω : H → ℝ) (x x' y y' : H → S → ℝ) (A : S → Prop), c.Ok → (∀ h, 0 < ω h) →
  (∀ s, A s → ∀ h, x h s = x' h s ∧ y h s = y' h s) →
  (∀ s, ¬ A s → ∀ h, x h s = y h s ∧ x' h s = y' h s) →
  (L S (Meas.pure c) (players ω x) ≤ L S (Meas.pure c) (players ω x') ↔
    L S (Meas.pure c) (players ω y) ≤ L S (Meas.pure c) (players ω y'))

/-- **Who had less before does not count for less now**: of two groups of equally many humans the
first has had less power in the past `s`; now, for ever, one of them has the larger and the other
the smaller of two powers: in `u` the first group has the larger one, in `v` the second. Then `u` is
not worse. Reading: the metric is applied to the whole course, with the past `s` as its first stay;
and "does not count for less" stands for "counts for more", see `AxiomWeakPastMore`.

* `L`: the metric

The result is a proposition; it excludes both orders over the time of lives for `ξ < η`. -/
def AxiomWeakPast (L : LongMetric) : Prop := ∀ (S : Type) (m : Population (S → ℝ)) (ω d : ℝ)
  (x y : S → ℝ) (s u v : S), PosNumbers m → 0 < ω → 0 < d → x s < y s → y u < x u → x v = y u →
  y v = x u → (∀ q ∈ m, q.2 u = q.2 v) → L S (Meas.pure (.move d s (.stay v))) (duo ω x y m) ≤
    L S (Meas.pure (.move d s (.stay u))) (duo ω x y m)

/-- **Who had less before counts for more now**: the strict reading of `AxiomWeakPast`.

* `L`: the metric

The result is a proposition. -/
def AxiomWeakPastMore (L : LongMetric) : Prop := ∀ (S : Type) (m : Population (S → ℝ)) (ω d : ℝ)
  (x y : S → ℝ) (s u v : S), PosNumbers m → 0 < ω → 0 < d → x s < y s → y u < x u → x v = y u →
  y v = x u → (∀ q ∈ m, q.2 u = q.2 v) → L S (Meas.pure (.move d s (.stay v))) (duo ω x y m) <
    L S (Meas.pure (.move d s (.stay u))) (duo ω x y m)

/-! ### First over the humans -/

/-- first over the humans, on a sure course, without the logarithm.

* `S`: the situations (implicit)
* `c`: the course of the situations (implicit)
* `hc`: `c.Ok`
* `p`, `m`: the numbers and the population; `c`, `hc`: the course (implicit), no negative time

The result is a discounted total of a number for each situation. -/
theorem low_htc (p : Exps) (m : Population (S → ℝ)) {c : Course S} (hc : c.Ok) :
    lowOf p.η (humansTimeChance p S (Meas.pure c) m) =
      c.total p.r p.κ fun s => lowOf p.η (overHumans p.ξ (profile m s)) := by
  rw [htc_pure, lowOf_overTime p _ hc]

/-- **The metric of the published note, and `humansTimeChance` with any `θ`, ignore a common first
stay and times at which two worlds agree**, for all numbers.

* `p`: the numbers

The result is both axioms. -/
theorem htc_prefix_times (p : Exps) :
    AxiomPrefix (humansTimeChance p) ∧ AxiomTimes (humansTimeChance p) := by
  refine ⟨fun S m d s c c' _ hd hc hc' => ?_, fun S H _ _ c ω x x' y y' A hc _ h1 h2 => ?_⟩
  · have o1 : (Course.move d s c).Ok := ⟨hd, hc⟩
    have o2 : (Course.move d s c').Ok := ⟨hd, hc'⟩
    have h0 : 0 < expFactor p.r d := Real.exp_pos _
    rw [← low_le_iff p.η_pos, low_htc p m o1, low_htc p m o2, Course.total, Course.total,
      ← low_htc p m hc, ← low_htc p m hc', add_le_add_iff_left, mul_le_mul_iff_right₀ h0,
      low_le_iff p.η_pos]
  · have e : ∀ {a b : H → S → ℝ} (s : S), (∀ h, a h s = b h s) →
        overHumans p.ξ (profile (players ω a) s) = overHumans p.ξ (profile (players ω b) s) :=
      fun {a b} s h => by
        rw [overHumans, overHumans, aggOf, aggOf, low_players, low_players]
        simp [h]
    have k := total_add (r := p.r) (κ := p.κ)
      (fun s => lowOf p.η (overHumans p.ξ (profile (players ω x) s)))
      (fun s => lowOf p.η (overHumans p.ξ (profile (players ω y') s))) c
    have k' := total_add (r := p.r) (κ := p.κ)
      (fun s => lowOf p.η (overHumans p.ξ (profile (players ω x') s)))
      (fun s => lowOf p.η (overHumans p.ξ (profile (players ω y) s))) c
    rw [show (fun s => lowOf p.η (overHumans p.ξ (profile (players ω x) s)) +
        lowOf p.η (overHumans p.ξ (profile (players ω y') s))) = fun s =>
        lowOf p.η (overHumans p.ξ (profile (players ω x') s)) +
        lowOf p.η (overHumans p.ξ (profile (players ω y) s)) from funext fun s => by
      by_cases hs : A s
      · rw [e s fun h => (h1 s hs h).1, e s fun h => (h1 s hs h).2.symm]
      · rw [e s fun h => (h2 s hs h).1, e s fun h => (h2 s hs h).2.symm, add_comm], k'] at k
    rw [← low_htc p _ hc, ← low_htc p _ hc, ← low_htc p _ hc, ← low_htc p _ hc] at k
    rw [← low_le_iff p.η_pos, ← low_le_iff p.η_pos (x := humansTimeChance p S _ (players ω y))]
    constructor <;> intro h <;> linarith

/-- **For the metric of the published note, and for `humansTimeChance` with any `θ`, the past does
not count now**: neither less nor more.

* `p`: the numbers

The result: `AxiomWeakPast` holds, `AxiomWeakPastMore` is false. -/
theorem htc_weakPast (p : Exps) :
    AxiomWeakPast (humansTimeChance p) ∧ ¬ AxiomWeakPastMore (humansTimeChance p) := by
  have key : ∀ (S : Type) (m : Population (S → ℝ)) (ω d : ℝ) (x y : S → ℝ) (s u v : S),
      x v = y u → y v = x u → (∀ q ∈ m, q.2 u = q.2 v) →
      humansTimeChance p S (Meas.pure (.move d s (.stay v))) (duo ω x y m) =
        humansTimeChance p S (Meas.pure (.move d s (.stay u))) (duo ω x y m) := by
    intro S m ω d x y s u v h1 h2 h3
    have e : profile (duo ω x y m) v = profile (duo ω x y m) u := by
      simp only [profile, duo, Multiset.map_cons, h1, h2]
      rw [Multiset.cons_swap]
      exact congrArg (fun n => (ω, x u) ::ₘ (ω, y u) ::ₘ n)
        (Multiset.map_congr rfl fun q hq => by rw [h3 q hq])
    simp only [htc_pure, overTime, Course.total, e]
  refine ⟨fun S m ω d x y s u v _ _ _ _ _ h1 h2 h3 => (key S m ω d x y s u v h1 h2 h3).le,
    fun h => ?_⟩
  refine (h Spot 0 1 1
    (fun a => match a with | .mid => 0 | .start => 0 | .fin b => bif b then 1 else 0)
    (fun a => match a with | .mid => 0 | .start => 1 | .fin b => bif b then 0 else 1) .start
    (.fin true) (.fin false) pos_zero one_pos one_pos zero_lt_one zero_lt_one rfl rfl
    fun q hq => absurd hq (Multiset.notMem_zero q)).ne (key _ _ _ _ _ _ _ _ _ rfl rfl
      fun q hq => absurd hq (Multiset.notMem_zero q))

/-! ### First over the time of each life -/

/-- **The metric of a sure course is the step over the humans of the step over time**, as for both
orders over the time of lives.

* `L`: the metric
* `p`: the numbers; `L`: the metric

The result is a proposition (`tch_pure`, `thc_pure`). -/
def LivesFirst (p : Exps) (L : LongMetric) : Prop := ∀ (S : Type) (c : Course S)
  (m : Population (S → ℝ)), L S (Meas.pure c) m =
    overHumans p.ξ (m.map fun q => (q.1, overTime p.η p.r p.κ q.2 c))

/-- a sure course, first over the time of each life, without the logarithm.

* `S`: the situations (implicit)
* `L`: the metric (implicit)
* `c`: the course of the situations (implicit)
* `hL`, `hc`: `Pool.LivesFirst p L`; `c.Ok`
* `p`: the numbers (implicit); `hL`: `LivesFirst`
* `m`, `hm`: the population (implicit), with somebody in it; `c`, `hc`: the course (implicit)

The result is `∑ ω (total 2^(−η x))^(ξ/η)`. -/
theorem LivesFirst.low {p : Exps} (hL : LivesFirst p L) {m : Population (S → ℝ)} (hm : Peopled m)
    {c : Course S} (hc : c.Ok) : lowOf p.ξ (L S (Meas.pure c) m) =
      (m.map fun q => q.1 * (c.total p.r p.κ fun s => lowOf p.η (q.2 s)) ^ (p.ξ / p.η)).sum := by
  rw [hL, low_humans p.ξ_pos.ne' hm fun x => overTime p.η p.r p.κ x c]
  exact congrArg _ (Multiset.map_congr rfl fun q _ =>
    congrArg (q.1 * ·) (lowOf_levelL_rpow _ _ (time_pos p q.2 hc)))

/-- the powers of the two humans of the examples.

* `a`, `b`: a number
* `p`: the numbers; `a`, `b`: `2^(−η x)` in the first situation and in `mid`
* the last argument: the situation

The result is a power. -/
noncomputable def twoStage (p : Exps) (a b : ℝ) : Spot → ℝ
  | .start => levelL p.η a
  | .mid => levelL p.η b
  | .fin t => levelL p.η (bif t then b else 3 - b)

/-- **For `ξ ≠ η` both orders over the time of lives remember a common first stay, and times at
which two worlds agree.**

* `L`: the metric (implicit)
* `hL`, `h`: `Pool.LivesFirst p L`; `p.ξ ≠ p.η`
* `p`: the numbers (implicit); `hL`: `LivesFirst`; `h`: `ξ ≠ η`

The result: both axioms are false. -/
theorem LivesFirst.not_prefix_times {p : Exps} (hL : LivesFirst p L) (h : p.ξ ≠ p.η) :
    ¬ AxiomPrefix L ∧ ¬ AxiomTimes L := by
  obtain ⟨d, hd, e⟩ := exists_disc p.r_pos (w := 1 / 2) (by norm_num) (by norm_num)
  have hκ := p.κ_pos
  have hη := p.η_pos.ne'
  have ne := pow_mean_ne (div_pos p.ξ_pos p.η_pos) (fun h' => h ((div_eq_one_iff_eq hη).1 h'))
    (a := p.κ / 2 * (2 + 2)) (b := p.κ / 2 * (1 + 1)) (by positivity) (by positivity)
    (fun h' => by linarith)
  rw [show (p.κ / 2 * (2 + 2) + p.κ / 2 * (1 + 1)) / 2 = p.κ / 2 * 3 by ring] at ne
  have hP : ∀ x y : Spot → ℝ, Peopled ({(1, x), (1, y)} : Population (Spot → ℝ)) :=
    pair_peopled one_pos one_pos
  have low : ∀ (x y : Spot → ℝ) {c : Course Spot}, c.Ok → lowOf p.ξ (L Spot (Meas.pure c)
      {(1, x), (1, y)}) = (c.total p.r p.κ fun s => lowOf p.η (x s)) ^ (p.ξ / p.η) +
        (c.total p.r p.κ fun s => lowOf p.η (y s)) ^ (p.ξ / p.η) := fun x y c hc => by
    rw [hL.low (hP x y) hc]
    simp
  have o1 : ∀ s, (Course.stay s : Course Spot).Ok := fun _ => trivial
  have o2 : ∀ s, (Course.move d Spot.start (.stay s)).Ok := fun _ => ⟨hd.le, trivial⟩
  have t : ∀ (y : Spot → ℝ) s, (Course.move d Spot.start (.stay s)).total p.r p.κ y =
      p.κ / 2 * (y .start + y s) := fun y s => by simp only [Course.total, e]; ring
  have h1 := lowOf_levelL hη one_pos
  have h2 := lowOf_levelL hη two_pos
  refine ⟨fun hA => ne ?_, fun hA => ne ?_⟩
  · have k := fun s s' => hA Spot {(1, twoStage p 2 1), (1, twoStage p 1 2)} d .start (.stay s)
      (.stay s') (hP _ _) hd.le (o1 _) (o1 _)
    have e1 : L Spot (Meas.pure (.stay (.fin true))) {(1, twoStage p 2 1), (1, twoStage p 1 2)} =
        L Spot (Meas.pure (.stay (.fin false))) {(1, twoStage p 2 1), (1, twoStage p 1 2)} := by
      refine lowOf_inj p.ξ_pos.ne' ?_
      rw [low _ _ (o1 _), low _ _ (o1 _)]
      simp only [Course.total, twoStage, Bool.cond_true, Bool.cond_false]
      norm_num
      ring
    have e2 := congrArg (lowOf p.ξ) (le_antisymm ((k _ _).2 e1.le) ((k _ _).2 e1.ge))
    rw [low _ _ (o2 _), low _ _ (o2 _), t, t, t, t] at e2
    simp only [twoStage, Bool.cond_true, Bool.cond_false] at e2
    norm_num [h1, h2] at e2 ⊢
    linarith
  · have k := hA Spot Bool (.move d .start (.stay .mid)) (fun _ => 1)
      (fun i => bif i then twoStage p 2 1 else twoStage p 1 2)
      (fun i => bif i then twoStage p 2 2 else twoStage p 1 1)
      (fun i => bif i then twoStage p 1 1 else twoStage p 2 2)
      (fun i => bif i then twoStage p 1 2 else twoStage p 2 1) (· = .start) (o2 _)
      (fun _ => one_pos) (fun s hs i => by subst hs; cases i <;> exact ⟨rfl, rfl⟩)
      (fun s hs i => by
        cases s with
        | start => exact absurd rfl hs
        | mid => cases i <;> exact ⟨rfl, rfl⟩
        | fin b => cases i <;> exact ⟨rfl, rfl⟩)
    change L Spot _ {(1, twoStage p 2 1), (1, twoStage p 1 2)} ≤
      L Spot _ {(1, twoStage p 2 2), (1, twoStage p 1 1)} ↔
      L Spot _ {(1, twoStage p 1 1), (1, twoStage p 2 2)} ≤
      L Spot _ {(1, twoStage p 1 2), (1, twoStage p 2 1)} at k
    rw [Multiset.pair_comm (1, twoStage p 1 1), Multiset.pair_comm (1, twoStage p 1 2)] at k
    have e1 := le_antisymm ((le_total _ _).elim id k.2) ((le_total _ _).elim id k.1)
    have e2 := congrArg (lowOf p.ξ) e1
    rw [low _ _ (o2 _), low _ _ (o2 _), t, t, t, t] at e2
    simp only [twoStage] at e2
    norm_num [h1, h2] at e2 ⊢
    linarith

/-- on sure courses the orders over the time of lives agree with `humansTimeChance` for `ξ = η`.

* `S`: the situations (implicit)
* `L`: the metric (implicit)
* `c`: the course of the situations (implicit)
* `hL`, `h`, `hc`: `Pool.LivesFirst p L`; `p.ξ = p.η`; `c.Ok`
* `p`: the numbers (implicit); `hL`: `LivesFirst`; `h`: `ξ = η`
* `m`, `hm`: the population (implicit), with somebody in it; `c`, `hc`: the course (implicit)

The result is the equality of the values. -/
theorem LivesFirst.eq_htc {p : Exps} (hL : LivesFirst p L) (h : p.ξ = p.η)
    {m : Population (S → ℝ)} (hm : Peopled m) {c : Course S} (hc : c.Ok) :
    L S (Meas.pure c) m = humansTimeChance p S (Meas.pure c) m := by
  rw [hL, htc_eq_thc h (ok_pure hc) hm, thc_pure]

/-- **Both orders over the time of lives ignore a common first stay, and times at which two worlds
agree, exactly if `ξ = η`.**

* `L`: the metric (implicit)
* `hL`: `Pool.LivesFirst p L`
* `p`: the numbers (implicit); `hL`: `LivesFirst`, which holds for both orders

The result is the two equivalences. -/
theorem LivesFirst.prefix_times_iff {p : Exps} (hL : LivesFirst p L) :
    (AxiomPrefix L ↔ p.ξ = p.η) ∧ (AxiomTimes L ↔ p.ξ = p.η) := by
  refine ⟨⟨fun h => by_contra fun h' => (hL.not_prefix_times h').1 h,
      fun h S m d s c c' hm hd hc hc' => ?_⟩, ⟨fun h => by_contra fun h' =>
        (hL.not_prefix_times h').2 h, fun h S H _ _ c ω x x' y y' A hc hω h1 h2 => ?_⟩⟩
  · have o1 : (Course.move d s c).Ok := ⟨hd, hc⟩
    have o2 : (Course.move d s c').Ok := ⟨hd, hc'⟩
    rw [hL.eq_htc h hm o1, hL.eq_htc h hm o2, hL.eq_htc h hm hc, hL.eq_htc h hm hc']
    exact (htc_prefix_times p).1 S m d s c c' hm hd hc hc'
  · have k := fun z : H → S → ℝ => hL.eq_htc h (players_peopled hω z) hc
    rw [k, k, k, k]
    exact (htc_prefix_times p).2 S H c ω x x' y y' A hc hω h1 h2

/-- **What a common past does to two groups, first over the time of each life.**

* `S`: the situations (implicit)
* `L`: the metric (implicit)
* `ω`: a number (implicit)
* `x`, `y`: a number for each situation (implicit)
* `s`, `u`, `v`: a situation (implicit)
* `hL`, `hω`, `h1`, `h2`: `Pool.LivesFirst p L`; `0 < ω`; `x s < y s`; `y u < x u`
* `h3`, `h4`, `h5`: `x v = y u`; `y v = x u`; `∀ q ∈ m, q.2 u = q.2 v`
* `p`: the numbers (implicit); `hL`: `LivesFirst`
* `m`, `hm`: the other humans (implicit); `ω`, `hω`: how many live in each group
* `d`, `hd`: the duration of the past; `x`, `y`: the two lives; `s`, `u`, `v`: the situations
* `h1` to `h5`: the premises of `AxiomWeakPast`

The result: `v` is worse than `u` for `η < ξ`, as good for `η = ξ`, and better for `ξ < η`. -/
theorem LivesFirst.past {p : Exps} (hL : LivesFirst p L) {m : Population (S → ℝ)}
    (hm : PosNumbers m) {ω d : ℝ} (hω : 0 < ω) (hd : 0 < d) {x y : S → ℝ} {s u v : S}
    (h1 : x s < y s) (h2 : y u < x u) (h3 : x v = y u) (h4 : y v = x u)
    (h5 : ∀ q ∈ m, q.2 u = q.2 v) :
    (p.η < p.ξ → L S (Meas.pure (.move d s (.stay v))) (duo ω x y m) <
      L S (Meas.pure (.move d s (.stay u))) (duo ω x y m)) ∧
    (p.η = p.ξ → L S (Meas.pure (.move d s (.stay v))) (duo ω x y m) =
      L S (Meas.pure (.move d s (.stay u))) (duo ω x y m)) ∧
    (p.ξ < p.η → L S (Meas.pure (.move d s (.stay u))) (duo ω x y m) <
      L S (Meas.pure (.move d s (.stay v))) (duo ω x y m)) := by
  have hP := duo_peopled hω x y hm
  have hκ := p.κ_pos
  have w0 : 0 < expFactor p.r d := Real.exp_pos _
  have w1 : expFactor p.r d < 1 := by
    rw [expFactor, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by have := mul_pos p.r_pos hd; linarith)
  have low : ∀ z, lowOf p.ξ (L S (Meas.pure (.move d s (.stay z))) (duo ω x y m)) =
      ω * (p.κ * (1 - expFactor p.r d) * lowOf p.η (x s)
        + expFactor p.r d * (p.κ * lowOf p.η (x z))) ^
        (p.ξ / p.η) + (ω * (p.κ * (1 - expFactor p.r d) * lowOf p.η (y s) +
          expFactor p.r d * (p.κ * lowOf p.η (y z))) ^ (p.ξ / p.η) +
      (m.map fun q => q.1 * (p.κ * (1 - expFactor p.r d) * lowOf p.η (q.2 s) +
        expFactor p.r d * (p.κ * lowOf p.η (q.2 z))) ^ (p.ξ / p.η)).sum) := fun z => by
    rw [hL.low hP (c := .move d s (.stay z)) ⟨hd.le, trivial⟩]
    simp only [duo, Multiset.map_cons, Multiset.sum_cons, Course.total]
  have eu := low u
  have ev := low v
  rw [show (m.map fun q => q.1 * (p.κ * (1 - expFactor p.r d) * lowOf p.η (q.2 s) +
      expFactor p.r d * (p.κ * lowOf p.η (q.2 v))) ^ (p.ξ / p.η)) = m.map fun q => q.1 *
      (p.κ * (1 - expFactor p.r d) * lowOf p.η (q.2 s) + expFactor p.r d *
      (p.κ * lowOf p.η (q.2 u))) ^ (p.ξ / p.η) from
      Multiset.map_congr rfl fun q hq => by rw [h5 q hq], h3, h4] at ev
  have g1 := mul_lt_mul_of_pos_left ((lowOf_lt_iff p.η_pos).2 h1)
    (mul_pos hκ (sub_pos.2 w1))
  have g2 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left ((lowOf_lt_iff p.η_pos).2 h2) hκ) w0
  have g0 : 0 ≤ p.κ * (1 - expFactor p.r d) * lowOf p.η (y s) +
      expFactor p.r d * (p.κ * lowOf p.η (x u)) := by
    have := lowOf_pos p.η (y s)
    have := lowOf_pos p.η (x u)
    have := sub_pos.2 w1
    positivity
  have q0 := div_pos p.ξ_pos p.η_pos
  have c1 := add_lt_add_of_lt_of_le g1 (le_refl (expFactor p.r d * (p.κ * lowOf p.η (x u))))
  have c2 := add_lt_add_of_le_of_lt (le_refl (p.κ * (1 - expFactor p.r d) * lowOf p.η (x s))) g2
  have c3 : p.κ * (1 - expFactor p.r d) * lowOf p.η (x s)
      + expFactor p.r d * (p.κ * lowOf p.η (x u)) +
      (p.κ * (1 - expFactor p.r d) * lowOf p.η (y s) + expFactor p.r d * (p.κ * lowOf p.η (y u))) =
      p.κ * (1 - expFactor p.r d) * lowOf p.η (y s) + expFactor p.r d * (p.κ * lowOf p.η (x u)) +
      (p.κ * (1 - expFactor p.r d) * lowOf p.η (x s)
        + expFactor p.r d * (p.κ * lowOf p.η (y u))) := by
    ring
  refine ⟨fun h => (lowOf_lt_iff p.ξ_pos).1 ?_, fun h => lowOf_inj p.ξ_pos.ne' ?_,
    fun h => (lowOf_lt_iff p.ξ_pos).1 ?_⟩
  · have k := mul_lt_mul_of_pos_left (pow_spread ((one_lt_div p.η_pos).2 h) g0 c1 c2 c3) hω
    rw [eu, ev]
    linarith
  · rw [eu, ev, h, div_self p.ξ_pos.ne']
    simp only [Real.rpow_one]
    ring
  · have k := mul_lt_mul_of_pos_left (spread_pow q0 ((div_lt_one p.η_pos).2 h) g0 c1 c2 c3) hω
    rw [eu, ev]
    linarith

/-- **Both orders over the time of lives do not count less for a weak past exactly if `η ≤ ξ`, and
count more for it exactly if `η < ξ`.**

* `L`: the metric (implicit)
* `hL`: `Pool.LivesFirst p L`
* `p`: the numbers (implicit); `hL`: `LivesFirst`, which holds for both orders

The result is the two equivalences. -/
theorem LivesFirst.weakPast_iff {p : Exps} (hL : LivesFirst p L) :
    (AxiomWeakPast L ↔ p.η ≤ p.ξ) ∧ (AxiomWeakPastMore L ↔ p.η < p.ξ) := by
  let x : Spot → ℝ := fun a => match a with
    | .mid => 0 | .start => 0 | .fin b => bif b then 1 else 0
  let y : Spot → ℝ := fun a => match a with
    | .mid => 0 | .start => 1 | .fin b => bif b then 0 else 1
  have ex := hL.past (m := 0) pos_zero one_pos one_pos (x := x) (y := y) (s := .start)
    (u := .fin true) (v := .fin false) zero_lt_one zero_lt_one rfl rfl
    fun q hq => absurd hq (Multiset.notMem_zero q)
  refine ⟨⟨fun h => not_lt.1 fun h' => (ex.2.2 h').not_ge ?_, fun h S m ω d x y s u v hm hω hd
      h1 h2 h3 h4 h5 => ?_⟩, ⟨fun h => lt_of_not_ge fun h' => ?_, fun h S m ω d x y s u v hm hω hd
        h1 h2 h3 h4 h5 => (hL.past hm hω hd h1 h2 h3 h4 h5).1 h⟩⟩
  · exact h Spot 0 1 1 x y .start (.fin true) (.fin false) pos_zero one_pos one_pos zero_lt_one
      zero_lt_one rfl rfl fun q hq => absurd hq (Multiset.notMem_zero q)
  · rcases h.lt_or_eq with h | h
    · exact ((hL.past hm hω hd h1 h2 h3 h4 h5).1 h).le
    · exact ((hL.past hm hω hd h1 h2 h3 h4 h5).2.1 h).le
  · have k := h Spot 0 1 1 x y .start (.fin true) (.fin false) pos_zero one_pos one_pos zero_lt_one
      zero_lt_one rfl rfl fun q hq => absurd hq (Multiset.notMem_zero q)
    rcases h'.lt_or_eq with h' | h'
    · exact lt_asymm k (ex.2.2 h')
    · exact k.ne (ex.2.1 h'.symm)

/-- both orders over the time of lives are `LivesFirst`.

* `p`: the numbers

The result is the two facts. -/
theorem livesFirst (p : Exps) :
    LivesFirst p (timeChanceHumans p) ∧ LivesFirst p (timeHumansChance p) :=
  ⟨fun _ => tch_pure p, fun _ => thc_pure p⟩

end Pool

end SafeAgents

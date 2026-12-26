import Trial.AxiomPool.Agree
import Trial.AxiomPool.FutureRates

/-!
# The pool of axioms in general: stretches of time and the future, with chance (trial, for review)

Three more axioms of this folder on time were stated for sure courses of events. Here they are
stated for every prospect, with numbers of humans; the old ones follow.

* `AxiomExchangeTimesChance`: on every course two stays of the same length may change places.
* `AxiomStretchChance`: on every course a stretch may be replaced by one that no human alone can
  tell apart from it.
* `AxiomFutureEquityChance`: **equity for the future**: if the present, which ends after at most
  `D`, gives up power, every situation that may come later gains, and the present stays the
  stronger, then the value is not lower. Two versions say which trades count (table).

**Verdicts**. The metric of the published note is `humansTimeChance` with `θ = η`; the entries of
this column do not depend on `θ`.

| | `humansTimeChance` | `timeHumansChance` | `timeChanceHumans` |
|---|---|---|---|
| exchange, lengths discounted at the rate `r'` | iff `r' = r` | iff `r' = r` | iff `r' = r` |
| stretch | iff `ξ = η` | holds | holds |
| future, at most the gain is given up | iff `1/2 ≤ e^(−r D)` | only if so | only if so |
| future, a gain of `δ ≥ 0` bits or more | iff `1 ≤ e^(−r D) 2^(η δ)` | only if so | only if so |

The entries "only if so" follow from `AxiomFutureEquityChance.sure` and `OneLife.future_only`. The
exact conditions without chance (`FutureLives.lean`) are needed too: for `ξ ≠ η` the version where
at most the gain is given up holds for these two orders at most for `D = 0`
(`LivesSure.future_fair_iff`). Whether they are enough with chance is not proved.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: the three axioms, `StaysExchanged` and `StretchReplaced`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births

namespace Pool

variable {S : Type} {L : LongMetric}

/-! ### Courses that are changed one by one -/

/-- **Both orders over the time of lives read a prospect through the single lives**: if every course
is replaced by one that gives every human the same value, the value stays.

* `S`: the situations (implicit)
* `p`: the numbers
* `μ`, `φ`, `m`: the prospect, the new course for each course, and the population (implicit)
* `h`: the step over time gives the same for every life, on every course

The result is the equality for `timeChanceHumans` and for `timeHumansChance`. -/
theorem same_lives (p : Exps) {μ : Prospect S} {φ : Course S → Course S} {m : Population (S → ℝ)}
    (h : ∀ c ∈ μ.support, ∀ q ∈ m,
      overTime p.η p.r p.κ q.2 (φ c) = overTime p.η p.r p.κ q.2 c) :
    timeChanceHumans p S (Meas.map φ μ) m = timeChanceHumans p S μ m ∧
      timeHumansChance p S (Meas.map φ μ) m = timeHumansChance p S μ m :=
  ⟨congrArg (overHumans p.ξ) (Multiset.map_congr rfl fun q hq => congrArg (Prod.mk q.1)
      ((overChance_map _ _ _ _).trans (overChance_congr fun c hc => h c hc q hq))),
    (overChance_map _ _ _ _).trans (overChance_congr fun c hc => congrArg (overHumans p.ξ)
      (Multiset.map_congr rfl fun q hq => congrArg (Prod.mk q.1) (h c hc q hq)))⟩

/-- **two stays of the same length change places** on a course.

* `S`: the situations (implicit)
* `len`: how long a stay is that starts at `t` and lasts for `d`, as in `AxiomExchangeTimes`
* `c`, `c'`: the course before and after

The result is a proposition. -/
def StaysExchanged (len : ℝ → ℝ → ℝ) (c c' : Course S) : Prop :=
  ∃ (l l' : List (ℝ × S)) (d d' : ℝ) (s s' : S) (e : Course S),
    c = after l (.move d s (after l' (.move d' s' e))) ∧
    c' = after l (.move d s' (after l' (.move d' s e))) ∧
    len (duration l) d = len (duration l + d + duration l') d'

/-- **Two stays of the same length may be exchanged**, also with chance: on every course, or only on
some, two stays of the same length change places; which ones may depend on the course. Then the
value stays.

* `len`: how long a stay is that starts at `t` and lasts for `d`
* `L`: the metric

In the statement `φ c` is the new course in the place of `c`. The result is a proposition; with the
length discounted at a rate it excludes the metrics with another rate. -/
def AxiomExchangeTimesChance (len : ℝ → ℝ → ℝ) (L : LongMetric) : Prop := ∀ (S : Type)
  (m : Population (S → ℝ)) (μ : Prospect S) (φ : Course S → Course S), Peopled m → μ.Ok →
  (∀ c ∈ μ.support, φ c = c ∨ StaysExchanged len c (φ c)) → L S (Meas.map φ μ) m = L S μ m

/-- the axiom with chance implies the one without.

* `h`: `Pool.AxiomExchangeTimesChance len L`
* `len`, `L`: the length and the metric (implicit), `h`: the axiom with chance

The result is `AxiomExchangeTimes len L`. So with the plain duration as the length the axiom is
false for all three orders (`OneLife.not_exchange_plain`). -/
theorem AxiomExchangeTimesChance.sure {len : ℝ → ℝ → ℝ} (h : AxiomExchangeTimesChance len L) :
    AxiomExchangeTimes len L := fun S m l l' d d' s s' c hm hc e => by
  have k := h S m (Meas.pure (after l (.move d s (after l' (.move d' s' c)))))
    (fun _ => after l (.move d s' (after l' (.move d' s c)))) hm (pure_ok hc) fun c' hc' => Or.inr
      (by rw [eq_of_mem_support_pure hc']; exact ⟨l, l', d, d', s, s', c, rfl, rfl, e⟩)
  rw [map_sure] at k
  exact k.symm

/-- **Two stays may be exchanged only if their lengths are discounted at the rate of the metric.**

* `hL`: `Pool.OneLife p L`
* `p`, `L`: the numbers and the metric (implicit), `hL`: `OneLife`, which holds for all three orders
* `r`, `hr`: a rate (implicit), positive
* `h`: the axiom without chance, for lengths discounted at this rate

The result: it is the rate of the metric. -/
theorem OneLife.rate_of_exchange {p : Exps} (hL : OneLife p L) {r : ℝ} (hr : 0 < r)
    (h : AxiomExchangeTimes (discLength r) L) : p.r = r := by
  obtain ⟨d, hd, e⟩ := exists_disc hr (w := 2 / 3) (by norm_num) (by norm_num)
  obtain ⟨d', hd', e'⟩ := exists_disc hr (w := 1 / 2) (by norm_num) (by norm_num)
  let x : Bool → ℝ := fun b => bif b then 1 else 0
  have ok : ∀ b b', (Course.move d b (.move d' b' (.stay true))).Ok :=
    fun _ _ => ⟨hd.le, hd'.le, trivial⟩
  have k : L Bool (Meas.pure (.move d true (.move d' false (.stay true)))) {(1, x)} =
      L Bool (Meas.pure (.move d false (.move d' true (.stay true)))) {(1, x)} :=
    h Bool {(1, x)} [] [] d d' true false (.stay true) (one_peopled one_pos x) (ok _ _) (by
      have e0 : expFactor r 0 = 1 := by rw [expFactor, mul_zero, neg_zero, Real.exp_zero]
      simp only [discLength, duration, List.map_nil, List.sum_nil, zero_add, add_zero, e, e', e0]
      norm_num)
  rw [hL, hL] at k
  have k' := congrArg (lowOf p.η) k
  rw [lowOf_overTime p x (ok _ _), lowOf_overTime p x (ok _ _)] at k'
  simp only [Course.total] at k'
  have hne : lowOf p.η (x true) - lowOf p.η (x false) ≠ 0 := sub_ne_zero.2 fun h' =>
    one_ne_zero (lowOf_inj p.η_pos.ne' h')
  have k2 : 1 - expFactor p.r d = expFactor p.r d * (1 - expFactor p.r d') := by
    refine mul_left_cancel₀ (mul_ne_zero p.κ_pos.ne' hne) ?_
    linear_combination k'
  have pw : ∀ d, expFactor p.r d = expFactor r d ^ (p.r / r) := fun d => by
    rw [expFactor, expFactor, ← Real.exp_mul]
    congr 1
    field_simp
  by_contra hr'
  refine pow_mean_ne (div_pos p.r_pos hr) (fun h' => hr' ((div_eq_one_iff_eq hr.ne').1 h'))
    (a := 3 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num) ?_
  have i : (2 / 3 : ℝ) ^ (p.r / r) * (3 / 2) ^ (p.r / r) = 1 := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num), show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num,
      Real.one_rpow]
  rw [pw, pw, e, e'] at k2
  rw [show ((3 / 2 : ℝ) + 1 / 2) / 2 = 1 by norm_num, Real.one_rpow]
  linear_combination (-(3 / 2 : ℝ) ^ (p.r / r)) * k2 + (-2 + (1 / 2 : ℝ) ^ (p.r / r)) * i

/-- **All three orders allow to exchange two stays, with chance, exactly if the lengths are
discounted at the rate of the metric**, for all their other numbers. The metric of the published
note is the case `θ = η` of the first.

* `r`: a number (implicit)
* `hr`: `0 < r`
* `p`: the numbers; `r`, `hr`: the rate for the lengths (implicit), positive

The result is the three equivalences. -/
theorem exchangeChance_iff (p : Exps) {r : ℝ} (hr : 0 < r) :
    (AxiomExchangeTimesChance (discLength r) (humansTimeChance p) ↔ p.r = r) ∧
    (AxiomExchangeTimesChance (discLength r) (timeChanceHumans p) ↔ p.r = r) ∧
    (AxiomExchangeTimesChance (discLength r) (timeHumansChance p) ↔ p.r = r) := by
  have tot : ∀ {S : Type} {c c' : Course S}, c' = c ∨ StaysExchanged (discLength p.r) c c' →
      ∀ x : S → ℝ, overTime p.η p.r p.κ x c' = overTime p.η p.r p.κ x c := by
    rintro S c c' (rfl | ⟨l, l', d, d', s, s', e, rfl, rfl, h⟩) x
    · rfl
    · rw [overTime, overTime, total_exchange p.r p.κ _ l l' d d' s s' e h]
  obtain ⟨o1, o2, o3⟩ := oneLife p
  refine ⟨⟨fun h => o1.rate_of_exchange hr h.sure, ?_⟩,
    ⟨fun h => o2.rate_of_exchange hr h.sure, ?_⟩,
    ⟨fun h => o3.rate_of_exchange hr h.sure, ?_⟩⟩ <;> rintro rfl S m μ φ _ _ h
  · exact (overChance_map _ _ _ _).trans (overChance_congr fun c hc => tot (h c hc) _)
  · exact (same_lives p fun c hc q _ => tot (h c hc) q.2).1
  · exact (same_lives p fun c hc q _ => tot (h c hc) q.2).2

/-! ### Stretches that no human alone can tell apart -/

/-- **a stretch of a course is replaced** by one of the same duration that no human alone can tell
apart from it.

* `S`: the situations (implicit)
* `L`: the metric, for one human alone
* `m`: the population
* `c`, `c'`: the course before and after

In the statement `k` comes before the stretch, `l` is the stretch, `l'` the new one, and `e` comes
after it. The result is a proposition. -/
def StretchReplaced (L : LongMetric) (m : Population (S → ℝ)) (c c' : Course S) : Prop :=
  ∃ (k l l' : List (ℝ × S)) (e : Course S), c = after k (after l e) ∧ c' = after k (after l' e) ∧
    (∀ q ∈ k, 0 ≤ q.1) ∧ (∀ q ∈ l, 0 ≤ q.1) ∧ (∀ q ∈ l', 0 ≤ q.1) ∧ e.Ok ∧
    duration l = duration l' ∧ ∀ q ∈ m, ∀ e : Course S, e.Ok →
      L S (Meas.pure (after l e)) {(1, q.2)} = L S (Meas.pure (after l' e)) {(1, q.2)}

/-- **Stretches of time may be replaced if no human alone sees a difference**, also with chance: on
every course, or only on some, one stretch is replaced; which one may depend on the course. Then the
value stays. Reading: a single stretch is sure; chance is before it and after it.

* `L`: the metric

In the statement `φ c` is the new course in the place of `c`. The result is a proposition; it
excludes the metric of the published note for `ξ ≠ η`. -/
def AxiomStretchChance (L : LongMetric) : Prop := ∀ (S : Type) (m : Population (S → ℝ))
  (μ : Prospect S) (φ : Course S → Course S), Peopled m → μ.Ok →
  (∀ c ∈ μ.support, φ c = c ∨ StretchReplaced L m c (φ c)) → L S (Meas.map φ μ) m = L S μ m

/-- the axiom with chance implies the one without.

* `h`: `Pool.AxiomStretchChance L`
* `L`: the metric (implicit), `h`: the axiom with chance

The result is `AxiomStretch L`. -/
theorem AxiomStretchChance.sure (h : AxiomStretchChance L) : AxiomStretch L :=
  fun S m l l' hm hl hl' hd hs k c hk hc => by
    have k' := h S m (Meas.pure (after k (after l c))) (fun _ => after k (after l' c)) hm
      (pure_ok (ok_after hk (ok_after hl hc))) fun c' hc' => Or.inr (by
        rw [eq_of_mem_support_pure hc']; exact ⟨k, l, l', c, rfl, rfl, hk, hl, hl', hc, hd, hs⟩)
    rw [map_sure] at k'
    exact k'.symm

/-- **The verdicts on stretches**: both orders over the time of lives need no more than what every
human alone sees, for all numbers; for `humansTimeChance`, and so for the metric of the published
note, this suffices exactly if `ξ = η`.

* `p`: the numbers

The result is the conjunction. -/
theorem stretchChance_verdicts (p : Exps) : AxiomStretchChance (timeChanceHumans p) ∧
    AxiomStretchChance (timeHumansChance p) ∧
    (AxiomStretchChance (humansTimeChance p) ↔ p.ξ = p.η) := by
  have life : ∀ {L : LongMetric}, LivesFirst p L → ∀ {S : Type} {m : Population (S → ℝ)}
      {c c' : Course S}, c' = c ∨ StretchReplaced L m c c' → ∀ q ∈ m,
        overTime p.η p.r p.κ q.2 c' = overTime p.η p.r p.κ q.2 c := by
    rintro L hL S m c c' (rfl | ⟨k, l, l', e, rfl, rfl, hk, hl, hl', he, hd, h⟩) q hq
    · rfl
    · have k := hL.stretch S {(1, q.2)} l l' (one_peopled one_pos _) hl hl' hd (fun q' hq' => by
        rw [Multiset.mem_singleton.1 hq']; exact h q hq) k e hk he
      rw [hL.one, hL.one] at k
      exact k.symm
  have hT : AxiomStretchChance (timeHumansChance p) := fun S m μ φ _ _ h =>
    (same_lives p fun c hc => life (livesFirst p).2 (h c hc)).2
  refine ⟨fun S m μ φ _ _ h => (same_lives p fun c hc => life (livesFirst p).1 (h c hc)).1, hT,
    fun h => (htc_stretch_iff p).1 h.sure, fun hξ S m μ φ hm hμ h => ?_⟩
  have ok : Prospect.Ok (Meas.map φ μ) := ⟨hμ.prob.map _, fun c hc => by
    obtain ⟨c', hc', rfl⟩ := exists_of_mem_support_map hc
    rcases h c' hc' with e | ⟨k, l, l', e, -, e2, hk, -, hl', he, -⟩
    · rw [e]; exact hμ.timed c' hc'
    · rw [e2]; exact ok_after hk (ok_after hl' he)⟩
  rw [htc_eq_thc hξ ok hm, htc_eq_thc hξ hμ hm]
  refine hT S m μ φ hm hμ fun c hc => (h c hc).imp_right ?_
  rintro ⟨k, l, l', e, h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨k, l, l', e, h1, h2, h3, h4, h5, h6, h7, fun q hq e he => ?_⟩
  rw [single_thc, single_thc, ← single_htc, ← single_htc]
  exact h8 q hq e he

/-! ### Equity for the future -/

/-- **Equity for the future**, with chance: the present stay ends at a time and with a future that
may depend on chance; it is not weaker than any situation that may come later, also after some power
is given up now and every later situation gains. Then the trade does not make the prospect worse.
Reading: the present stay is not longer than `D`; which trades count is given by `fair`; and the
power in a situation is the value if it lasted for ever.

* `D`: the longest present stay
* `fair`: which trades count, by the bits given up now and the bits gained in a later situation
* `L`: the metric

In the statement `ν` is the law of the present duration and of the course that follows; the present
stay is `s` before the trade and `s'` after it, and a later situation `u` becomes `φ u`. The result
is a proposition; with "at most the gain is given up" it excludes the metric of the published note
if `e^(−r D) < 1/2`. -/
def AxiomFutureEquityChance (D : ℝ) (fair : ℝ → ℝ → Prop) (L : LongMetric) : Prop :=
  ∀ (S : Type) (m : Population (S → ℝ)) (ν : Meas ℝ (ℝ × Course S)) (s s' : S) (φ : S → S),
  Peopled m → ν.IsProb → (∀ a ∈ ν.support, 0 ≤ a.1 ∧ a.1 ≤ D ∧ a.2.Ok) →
  (∀ a ∈ ν.support, ∀ u ∈ a.2.sits,
    L S (Meas.pure (.stay u)) m ≤ L S (Meas.pure (.stay (φ u))) m ∧
    L S (Meas.pure (.stay (φ u))) m ≤ L S (Meas.pure (.stay s')) m ∧
    fair (L S (Meas.pure (.stay s)) m - L S (Meas.pure (.stay s')) m)
      (L S (Meas.pure (.stay (φ u))) m - L S (Meas.pure (.stay u)) m)) →
  L S (Meas.map (fun a => .move a.1 s a.2) ν) m ≤
    L S (Meas.map (fun a => .move a.1 s' (a.2.map φ)) ν) m

/-- the axiom with chance implies the one without.

* `h`: `Pool.AxiomFutureEquityChance D fair L`
* `D`, `fair`, `L`: as in the axiom (implicit), `h`: the axiom with chance

The result is `AxiomFutureEquity D fair L`. So the bounds of `OneLife.future_only` are needed for
all three orders. -/
theorem AxiomFutureEquityChance.sure {D : ℝ} {fair : ℝ → ℝ → Prop}
    (h : AxiomFutureEquityChance D fair L) : AxiomFutureEquity D fair L :=
  fun S m d s s' u u' hm h0 hd h1 h2 h3 => by
    have k := h S m (Meas.pure (d, .stay u)) s s' (fun _ => u') hm (Meas.isProb_pure (K := ℝ) _)
      (fun a ha => by rw [eq_of_mem_support_pure ha]; exact ⟨h0, hd, trivial⟩) fun a ha v hv => by
        rw [eq_of_mem_support_pure ha] at hv
        rw [List.mem_singleton.1 hv]
        exact ⟨h1, h2, h3⟩
    rw [map_sure, map_sure] at k
    exact k

/-- first over the humans, equity for the future follows from its form on every single course.

* `D`: the longest present stay (implicit)
* `fair`: which trades count, by the bits given up now and the bits gained in a later situation
  (implicit)
* `p`: the numbers; `D`, `fair`: as in the axiom (implicit)
* `h`: the inequality of the totals on every course, for every power `P` in the situations

The result is the axiom. -/
theorem htc_future_of (p : Exps) {D : ℝ} {fair : ℝ → ℝ → Prop} (h : ∀ (S : Type) (P : S → ℝ)
    (d : ℝ) (c : Course S) (s s' : S) (φ : S → S), 0 ≤ d → d ≤ D → c.Ok →
    (∀ u ∈ c.sits, P u ≤ P (φ u) ∧ P (φ u) ≤ P s' ∧ fair (P s - P s') (P (φ u) - P u)) →
    p.κ * (1 - expFactor p.r d) * lowOf p.η (P s') +
        expFactor p.r d * c.total p.r p.κ (fun u => lowOf p.η (P (φ u))) ≤
      p.κ * (1 - expFactor p.r d) * lowOf p.η (P s) +
        expFactor p.r d * c.total p.r p.κ fun u => lowOf p.η (P u)) :
    AxiomFutureEquityChance D fair (humansTimeChance p) := by
  intro S m ν s s' φ _ hν ht hu
  have e : ∀ u, humansTimeChance p S (Meas.pure (.stay u)) m =
      overHumans p.ξ (profile m u) + levelL p.η p.κ := fun u => by
    rw [htc_pure, overTime, Course.total, levelL_mul p.η p.κ_pos (lowOf_pos _ _),
      levelL_lowOf p.η_pos.ne', add_comm]
  rw [humansTimeChance, humansTimeChance, overChance_map, overChance_map]
  refine overChance_le p.θ_pos hν fun a ha => (low_le_iff p.η_pos).1 ?_
  obtain ⟨h0, h1, h2⟩ := ht a ha
  rw [lowOf_overTime p _ (c := .move a.1 s' (a.2.map φ)) ⟨h0, ok_map.2 h2⟩,
    lowOf_overTime p _ (c := .move a.1 s a.2) ⟨h0, h2⟩, Course.total, Course.total, total_map]
  refine h S (fun u => overHumans p.ξ (profile m u)) a.1 a.2 s s' φ h0 h1 h2 fun u hc => ?_
  have k := hu a ha u hc
  simp only [e, add_le_add_iff_right, add_sub_add_right_eq_sub] at k
  exact k

/-- **The metric of the published note, and `humansTimeChance` with any `θ`, and equity for the
future, with chance**: the bounds are those without chance, and they are exact.

* `D`: the longest present stay (implicit)
* `hD`: `0 ≤ D`
* `p`: the numbers; `D`, `hD`: the longest present stay (implicit), not negative

The result: with "at most the gain is given up" the axiom holds exactly if `1/2 ≤ e^(−r D)`; with a
gain of `δ` bits or more, for `δ ≥ 0`, exactly if `1 ≤ e^(−r D) 2^(η δ)`. -/
theorem futureChance_iff (p : Exps) {D : ℝ} (hD : 0 ≤ D) :
    (AxiomFutureEquityChance D (· ≤ ·) (humansTimeChance p) ↔ 1 / 2 ≤ expFactor p.r D) ∧
    (∀ δ : ℝ, 0 ≤ δ → (AxiomFutureEquityChance D (fun _ g => δ ≤ g) (humansTimeChance p) ↔
      1 ≤ expFactor p.r D * (2 : ℝ) ^ (p.η * δ))) := by
  have o := htc_future_iff p hD
  have hη := p.η_pos
  have hκ := p.κ_pos
  have mono : ∀ d, d ≤ D → expFactor p.r D ≤ expFactor p.r d := fun d h =>
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h p.r_pos.le))
  refine ⟨⟨fun h => o.1.1 h.sure, fun h => htc_future_of p fun S P d c s s' φ h0 hd hc hu => ?_⟩,
    fun δ hδ => ⟨fun h => (o.2 δ hδ).1 h.sure, fun h => htc_future_of p
      fun S P d c s s' φ h0 hd hc hu => ?_⟩⟩
  all_goals
    have w := mono d hd
    have w1 := expFactor_le_one p.r_pos.le h0
  · have t1 : c.total p.r p.κ (fun u => lowOf p.η (P (φ u))) ≤
        c.total p.r p.κ fun u => lowOf p.η (P u) :=
      total_mono p.r_pos.le hκ.le hc fun u hc' => (lowOf_le hη).2 (hu u hc').1
    have t2 : c.total p.r p.κ (fun u => lowOf p.η (P (φ u))) +
        p.κ * (lowOf p.η (P s') - lowOf p.η (P s)) ≤ c.total p.r p.κ fun u => lowOf p.η (P u) := by
      rw [← total_const, ← total_add]
      refine total_mono p.r_pos.le hκ.le hc fun u hc' => ?_
      obtain ⟨h1, h2, h3⟩ := hu u hc'
      have a1 := (lowOf_le hη).2 h1
      have a2 := (lowOf_le hη).2 h2
      have a3 := (lowOf_le hη).2 (show P s + P u ≤ P s' + P (φ u) by linarith)
      rw [lowOf_add, lowOf_add] at a3
      have b0 := lowOf_pos p.η (P u)
      refine le_of_mul_le_mul_left ?_ b0
      nlinarith [mul_nonneg (sub_nonneg.2 (a2.trans a1)) (sub_nonneg.2 a1)]
    nlinarith [mul_nonneg (sub_nonneg.2 w1) (sub_nonneg.2 t2),
      mul_nonneg (sub_nonneg.2 (h.trans w)) (sub_nonneg.2 t1)]
  · have T0 : 0 < (2 : ℝ) ^ (p.η * δ) := Real.rpow_pos_of_pos two_pos _
    have t1 : (2 : ℝ) ^ (p.η * δ) * c.total p.r p.κ (fun u => lowOf p.η (P (φ u))) ≤
        c.total p.r p.κ fun u => lowOf p.η (P u) := by
      rw [← total_mul]
      refine total_mono p.r_pos.le hκ.le hc fun u hc' => ?_
      have a1 := (lowOf_le hη).2 (show P u ≤ P (φ u) + -δ by linarith [(hu u hc').2.2])
      rw [lowOf_add, show lowOf p.η (-δ) = (2 : ℝ) ^ (p.η * δ) by rw [lowOf]; congr 1; ring] at a1
      exact (mul_comm _ _).trans_le a1
    have t2 : p.κ * lowOf p.η (P s') ≤ c.total p.r p.κ fun u => lowOf p.η (P (φ u)) := by
      rw [← total_const (r := p.r) (lowOf p.η (P s')) c]
      exact total_mono p.r_pos.le hκ.le hc fun u hc' => (lowOf_le hη).2 (hu u hc').2.1
    have a0 := mul_pos hκ (lowOf_pos p.η (P s'))
    have a1 := mul_pos hκ (lowOf_pos p.η (P s))
    have w0 : 0 < expFactor p.r d := Real.exp_pos _
    have t3 := mul_le_mul_of_nonneg_left t1 w0.le
    have t4 := mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_right w T0.le))
      (a0.trans_le t2).le
    nlinarith [mul_nonneg (sub_nonneg.2 w1) (sub_nonneg.2 t2), mul_nonneg (sub_nonneg.2 w1) a1.le]

/-! ### The metric of the published note -/

/-- **The metric of the published note**: with chance, two stays whose lengths are discounted at its
rate may be exchanged, for all its numbers; stretches that no human alone can tell apart may be
replaced exactly for `ξ = η`; and equity for the future, where at most the gain is given up, holds
exactly for a present stay with `1/2 ≤ e^(−r D)`.

* `D`: the longest present stay (implicit)
* `hD`: `0 ≤ D`
* `p`: the numbers `ξ`, `η`, `κ`, `r`; `D`, `hD`: the longest present stay (implicit), not negative

The result is the conjunction of the verdicts. -/
theorem noteLong_generalStretches (p : LongPar) {D : ℝ} (hD : 0 ≤ D) :
    AxiomExchangeTimesChance (discLength p.r) (noteLong p) ∧
    (AxiomStretchChance (noteLong p) ↔ p.ξ = p.η) ∧
    (AxiomFutureEquityChance D (· ≤ ·) (noteLong p) ↔ 1 / 2 ≤ expFactor p.r D) :=
  ⟨(exchangeChance_iff (noteExps p) p.r_pos).1.2 rfl, (stretchChance_verdicts (noteExps p)).2.2,
    (futureChance_iff (noteExps p) hD).1⟩

end Pool

end SafeAgents

import Trial.AxiomPool.Agree
import Trial.AxiomPool.FutureRates
import Trial.AxiomPool.GeneralStretches

/-!
# The pool of axioms in general: stretches of time by chance (trial, for review)

`AxiomStretch` and `AxiomStretchChance` replace a sure stretch of time by another one that no human
alone can tell apart from it. Here the stretch itself is a matter of chance: a law of lists of
stays, whose durations may be random, too. A coarse model with one step in the place of a fine
model of the stretch is the case in which the new law has one stay on every course.

* `AxiomStretchLaws`: if every human alone gives the same value to two laws of the stretch,
  whatever comes after it, then one may replace the other in every world. What comes before and
  after the stretch may depend on chance, and the law of the stretch may depend on both.

**Verdicts** (`note`: the metric of the published note, `humansTimeChance` with `θ = η`):

| | `note` | `humansTimeChance` | `timeHumansChance` | `timeChanceHumans` |
|---|---|---|---|---|
| `AxiomStretchLaws` | iff `ξ = η` | iff `ξ = η = θ` | iff `ξ = η = θ` | iff `θ = η` |

The condition `θ = η` is needed already for one human (`AxiomStretchLaws.linear`): with another
exponent over chance than over time, whether two random stretches are equally good depends on what
came before them. With one sure stretch on every course the two orders on the right need no
condition (`stretchChance_verdicts`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `IsStretch`, `withStretch`, `AxiomStretchLaws`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births

namespace Pool

variable {S : Type} {L : LongMetric}

/-- **a stretch of time by chance**: a law of lists of stays, none of them with a negative time.

* `S`: the situations (implicit)
* `σ`: the law

The result is a proposition. -/
structure IsStretch (σ : Meas ℝ (List (ℝ × S))) : Prop where
  /-- it is a probability law -/
  prob : σ.IsProb
  /-- no time is negative -/
  timed : ∀ l ∈ σ.support, ∀ q ∈ l, 0 ≤ q.1

/-- a stretch before a course is a prospect.

* `S`: the situations (implicit)
* `e`: the course of the situations (implicit)
* `he`: `e.Ok`
* `σ`, `h`: the stretch (implicit); `e`, `he`: the course (implicit), without negative times

The result is `Prospect.Ok`. -/
theorem IsStretch.ok {σ : Meas ℝ (List (ℝ × S))} (h : IsStretch σ) {e : Course S} (he : e.Ok) :
    Prospect.Ok (Meas.map (after · e) σ) :=
  ⟨h.prob.map _, fun c hc => by
    obtain ⟨l, hl, rfl⟩ := exists_of_mem_support_map hc
    exact ok_after (h.timed l hl) he⟩

/-- **the prospect with a stretch in the middle**: chance decides what comes before the stretch and
after it, and then it decides the stretch, in a way that may depend on both.

* `S`: the situations (implicit)
* `ν`: the law of the stays before the stretch and of the course after it
* `σ`: the law of the stretch, for each of these

The result is a prospect. -/
noncomputable def withStretch (ν : Meas ℝ (List (ℝ × S) × Course S))
    (σ : List (ℝ × S) × Course S → Meas ℝ (List (ℝ × S))) : Prospect S :=
  Meas.bind ν fun f => Meas.map (fun l => after f.1 (after l f.2)) (σ f)

/-- **A stretch of time may be replaced if no human alone sees a difference**, also with chance
before it, within it and after it: two laws of the stretch give every human alone the same value,
whatever comes after the stretch. Then the value of the whole is the same for both. The durations
may be a matter of chance, too.

* `L`: the metric

In the statement `ν` is the law of what comes before and after the stretch, and `σ`, `σ'` are the
two laws of the stretch, for each of these. The result is a proposition; it excludes the metric of
the published note for `ξ ≠ η`. -/
def AxiomStretchLaws (L : LongMetric) : Prop := ∀ (S : Type) (m : Population (S → ℝ))
  (ν : Meas ℝ (List (ℝ × S) × Course S))
  (σ σ' : List (ℝ × S) × Course S → Meas ℝ (List (ℝ × S))), Peopled m → ν.IsProb →
  (∀ f ∈ ν.support, (∀ q ∈ f.1, 0 ≤ q.1) ∧ f.2.Ok ∧ IsStretch (σ f) ∧ IsStretch (σ' f) ∧
    ∀ q ∈ m, ∀ e : Course S, e.Ok → L S (Meas.map (after · e) (σ f)) {(1, q.2)} =
      L S (Meas.map (after · e) (σ' f)) {(1, q.2)}) →
  L S (withStretch ν σ) m = L S (withStretch ν σ') m

/-- the axiom with chance implies the one without.

* `h`: `Pool.AxiomStretchLaws L`
* `L`: the metric (implicit), `h`: the axiom with chance

The result is `AxiomStretch L`. -/
theorem AxiomStretchLaws.sure (h : AxiomStretchLaws L) : AxiomStretch L :=
  fun S m l l' hm hl hl' _ hs k c hk hc => by
    have one : ∀ {l : List (ℝ × S)}, (∀ q ∈ l, 0 ≤ q.1) → IsStretch (Meas.pure l) := fun hl =>
      ⟨Meas.isProb_pure (K := ℝ) _, fun l' hl' => by rw [eq_of_mem_support_pure hl']; exact hl⟩
    have k' := h S m (Meas.pure (k, c)) (fun _ => Meas.pure l) (fun _ => Meas.pure l') hm
      (Meas.isProb_pure (K := ℝ) _) fun f hf => by
        rw [eq_of_mem_support_pure hf]
        refine ⟨hk, hc, one hl, one hl', fun q hq e he => ?_⟩
        rw [map_sure, map_sure]
        exact hs q hq e he
    rw [withStretch, withStretch, Meas.pure_bind, Meas.pure_bind, map_sure, map_sure] at k'
    exact k'

/-- a stretch in the middle of a prospect gives a prospect.

* `S`: the situations (implicit)
* `ν`, `hν`: the law of what comes before and after (implicit), a probability law
* `σ`: the law of the stretch, for each of these (implicit)
* `h`: no time is negative, and the stretches are stretches

The result is `Prospect.Ok`. -/
theorem ok_withStretch {ν : Meas ℝ (List (ℝ × S) × Course S)} (hν : ν.IsProb)
    {σ : List (ℝ × S) × Course S → Meas ℝ (List (ℝ × S))}
    (h : ∀ f ∈ ν.support, (∀ q ∈ f.1, 0 ≤ q.1) ∧ f.2.Ok ∧ IsStretch (σ f)) :
    (withStretch ν σ).Ok :=
  ⟨hν.bind fun f hf => (h f hf).2.2.prob.map _, fun c hc => by
    obtain ⟨f, hf, hc⟩ := exists_of_mem_support_bind hc
    obtain ⟨l, hl, rfl⟩ := exists_of_mem_support_map hc
    exact ok_after (h f hf).1 (ok_after ((h f hf).2.2.timed l hl) (h f hf).2.1)⟩

/-- a metric that agrees with one that has the axiom has it.

* `hs`: `Pool.Same L' L`
* `L`, `L'`: the metrics (implicit)
* `h`: the axiom for `L`; `hs`: `L'` agrees with `L`

The result is the axiom for `L'`. -/
theorem AxiomStretchLaws.same {L' : LongMetric} (h : AxiomStretchLaws L) (hs : Same L' L) :
    AxiomStretchLaws L' := fun S m ν σ σ' hm hν hf => by
  rw [hs S _ m (ok_withStretch hν fun f h' => ⟨(hf f h').1, (hf f h').2.1, (hf f h').2.2.1⟩) hm,
    hs S _ m (ok_withStretch hν fun f h' => ⟨(hf f h').1, (hf f h').2.1, (hf f h').2.2.2.1⟩) hm]
  refine h S m ν σ σ' hm hν fun f h' => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf f h'
  refine ⟨h1, h2, h3, h4, fun q hq e he => ?_⟩
  rw [← hs S _ _ (h3.ok he) (one_peopled one_pos q.2),
    ← hs S _ _ (h4.ok he) (one_peopled one_pos q.2)]
  exact h5 q hq e he

/-- **First over the time of each life, then over chance, then over the humans: for `θ = η` a
stretch may be replaced if no human alone sees a difference.** The own long-term power is then an
expectation of discounted totals, and what comes before the stretch enters it as a sum and a factor.

* `h`: `p.θ = p.η`
* `p`: the numbers; `h`: `θ = η`

The result is the axiom. -/
theorem tch_stretchLaws (p : Exps) (h : p.θ = p.η) : AxiomStretchLaws (timeChanceHumans p) := by
  intro S m ν σ σ' _ hν hf
  refine congrArg (overHumans p.ξ) (Multiset.map_congr rfl fun q hq => congrArg (Prod.mk q.1) ?_)
  have lin : ∀ {μ : Prospect S}, μ.Ok → lowOf p.θ (ownPower p μ q.2) =
      Meas.expect μ fun c => c.total p.r p.κ fun s => lowOf p.η (q.2 s) := fun hμ => by
    rw [low_own p hμ]
    simp only [h, div_self p.η_pos.ne', Real.rpow_one]
  refine lowOf_inj p.θ_pos.ne' ((lin (ok_withStretch hν fun f h' => ⟨(hf f h').1, (hf f h').2.1,
    (hf f h').2.2.1⟩)).trans (Eq.trans ?_ (lin (ok_withStretch hν fun f h' => ⟨(hf f h').1,
      (hf f h').2.1, (hf f h').2.2.2.1⟩)).symm))
  rw [withStretch, withStretch, Meas.expect_bind, Meas.expect_bind]
  refine Meas.expect_congr fun f h' => ?_
  obtain ⟨-, he, h3, h4, h5⟩ := hf f h'
  obtain ⟨a, ha⟩ := total_after p.r p.κ (fun s => lowOf p.η (q.2 s)) f.1
  have e : ∀ {τ : Meas ℝ (List (ℝ × S))}, IsStretch τ →
      (Meas.expect (Meas.map (fun l => after f.1 (after l f.2)) τ) fun c =>
        c.total p.r p.κ fun s => lowOf p.η (q.2 s)) =
      a + expFactor p.r (duration f.1) * lowOf p.θ (ownPower p (Meas.map (after · f.2) τ) q.2) :=
    fun hτ => by
      rw [lin (hτ.ok he), Meas.expect_map, Meas.expect_map, ← expect_const_add hτ.prob]
      exact Meas.expect_congr fun l _ => ha _
  have k := h5 q hq f.2 he
  rw [single_tch, single_tch] at k
  rw [e h3, e h4, k]

/-- **One human, for `θ ≠ η`**: two laws of a stretch that lasts for a random time can have the same
value whatever comes after them, and different values after a common first stay.

* `L`: a long-term power metric (implicit)
* `p`: the numbers
* `h1`: the metric for one human is its own long-term power
* `h`: the axiom

The result is `θ = η`. In the proof a situation is a number, the term `2^(−η x)` of its power. -/
theorem AxiomStretchLaws.linear (p : Exps) (h1 : ∀ (S : Type) (μ : Prospect S) (x : S → ℝ),
    L S μ {(1, x)} = ownPower p μ x) (h : AxiomStretchLaws L) : p.θ = p.η := by
  by_contra hne
  obtain ⟨q, hqd⟩ : ∃ q, q = p.θ / p.η := ⟨_, rfl⟩
  have hq : q ≠ 1 := fun h' => hne ((div_eq_one_iff_eq p.η_pos.ne').1 (hqd.symm.trans h'))
  have q0 : 0 < q := hqd ▸ div_pos p.θ_pos p.η_pos
  obtain ⟨c, hc, hcne⟩ := shift_mean_ne q0 hq two_pos (four_pos (α := ℝ)) (by norm_num)
  obtain ⟨t, ht⟩ : ∃ t, t = (((2 : ℝ) ^ q + 4 ^ q) / 2) ^ (1 / q) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have tq : t ^ q = (2 ^ q + 4 ^ q) / 2 := by
    rw [ht, ← Real.rpow_mul (by positivity), one_div_mul_cancel q0.ne', Real.rpow_one]
  have t5 : t < 5 := by
    refine (Real.rpow_lt_rpow_iff t0.le (by norm_num) q0).1 ?_
    have h2 := Real.rpow_lt_rpow two_pos.le (show (2 : ℝ) < 5 by norm_num) q0
    have h4 := Real.rpow_lt_rpow four_pos.le (show (4 : ℝ) < 5 by norm_num) q0
    rw [tq]
    linarith
  have hκ := p.κ_pos
  have five : (0 : ℝ) < 5 := by norm_num
  obtain ⟨d, hd, e⟩ := exists_disc p.r_pos (w := 1 / 2) (by norm_num) (by norm_num)
  have D : ∀ a : ℝ, 0 < a → a < 5 → ∃ d, 0 < d ∧ expFactor p.r d = a / 5 := fun a h h' =>
    exists_disc p.r_pos (div_pos h five) ((div_lt_one five).2 h')
  obtain ⟨d1, hd1, e1⟩ := D 2 two_pos (by norm_num)
  obtain ⟨d2, hd2, e2⟩ := D 4 four_pos (by norm_num)
  obtain ⟨d3, hd3, e3⟩ := D t t0 t5
  let one : ℝ → ℝ → List (ℝ × ℝ) := fun a d => [(d, a / (5 - a))]
  have hP : ∀ {a d : ℝ}, 0 < d → ∀ q ∈ one a d, 0 ≤ q.1 := fun hd q hq => by
    rw [List.mem_singleton.1 hq]; exact hd.le
  have T : ∀ {a d : ℝ} (b : Course ℝ), 0 < a → a < 5 → expFactor p.r d = a / 5 →
      (after (one a d) b).total p.r p.κ (fun s => lowOf p.η (levelL p.η s)) =
        a / 5 * (p.κ + b.total p.r p.κ fun s => lowOf p.η (levelL p.η s)) := fun b h0 h5 e => by
    have h5' : (0 : ℝ) < 5 - _ := sub_pos.2 h5
    simp only [one, after, List.foldr, Course.total]
    rw [e, lowOf_levelL p.η_pos.ne' (div_pos h0 h5')]
    field_simp
  have hσ : IsStretch (mixLaw (1 / 2) (Meas.pure (one 2 d1)) (Meas.pure (one 4 d2))) :=
    ⟨isProb_mix (Meas.isProb_pure _) (Meas.isProb_pure _) (by norm_num) (by norm_num),
      fun l hl => by
        classical
        rcases Finset.mem_union.1 (Finsupp.support_add hl) with h | h
        · rw [eq_of_mem_support_pure (Finsupp.support_smul h)]; exact hP hd1
        · rw [eq_of_mem_support_pure (Finsupp.support_smul h)]; exact hP hd2⟩
  have hσ' : IsStretch (Meas.pure (one t d3) : Meas ℝ (List (ℝ × ℝ))) :=
    ⟨Meas.isProb_pure _, fun l hl => by rw [eq_of_mem_support_pure hl]; exact hP hd3⟩
  have hf : ∀ f ∈ (Meas.pure ([(d, 2 * c / 5)], .stay 1) :
      Meas ℝ (List (ℝ × ℝ) × Course ℝ)).support, (∀ q ∈ f.1, 0 ≤ q.1) ∧ f.2.Ok := fun f hf => by
    rw [eq_of_mem_support_pure hf]
    exact ⟨fun q hq => by rw [List.mem_singleton.1 hq]; exact hd.le, trivial⟩
  have k := congrArg (lowOf p.θ) (h ℝ {(1, levelL p.η)} (Meas.pure ([(d, 2 * c / 5)], .stay 1))
    (fun _ => mixLaw (1 / 2) (Meas.pure (one 2 d1)) (Meas.pure (one 4 d2)))
    (fun _ => Meas.pure (one t d3)) (one_peopled one_pos _) (Meas.isProb_pure _) fun f h' =>
      ⟨(hf f h').1, (hf f h').2, hσ, hσ', fun q hq b hb => by
        rw [Multiset.mem_singleton.1 hq, h1, h1]
        refine lowOf_inj p.θ_pos.ne' ?_
        have hs := (add_pos hκ (time_pos p (levelL p.η) hb)).le
        rw [low_own p (hσ.ok hb), low_own p (hσ'.ok hb), map_mix, map_sure, map_sure, map_sure,
          expect_mix, Meas.expect_pure, Meas.expect_pure, Meas.expect_pure, ← hqd,
          T b two_pos (by norm_num) e1, T b four_pos (by norm_num) e2, T b t0 t5 e3,
          Real.mul_rpow (by norm_num) hs, Real.mul_rpow (by norm_num) hs,
          Real.mul_rpow (div_pos t0 five).le hs, Real.div_rpow t0.le five.le, tq,
          Real.div_rpow two_pos.le five.le, Real.div_rpow four_pos.le five.le]
        ring⟩)
  have T2 : ∀ {a d' : ℝ}, 0 < a → a < 5 → expFactor p.r d' = a / 5 →
      (after [(d, 2 * c / 5)] (after (one a d') (.stay 1))).total p.r p.κ
        (fun s => lowOf p.η (levelL p.η s)) = p.κ / 5 * (c + a) := fun {a d'} h0 h5 e' => by
    have hA : 0 < 2 * c / 5 := by positivity
    show p.κ * (1 - expFactor p.r d) * lowOf p.η (levelL p.η (2 * c / 5)) + expFactor p.r d *
      (after (one a d') (.stay 1)).total p.r p.κ (fun s => lowOf p.η (levelL p.η s)) = _
    rw [T _ h0 h5 e', e, lowOf_levelL p.η_pos.ne' hA, Course.total,
      lowOf_levelL p.η_pos.ne' one_pos]
    ring
  rw [h1, h1, low_own p (ok_withStretch (Meas.isProb_pure _) fun f h' => ⟨(hf f h').1, (hf f h').2,
    hσ⟩), low_own p (ok_withStretch (Meas.isProb_pure _) fun f h' => ⟨(hf f h').1, (hf f h').2,
    hσ'⟩), withStretch, withStretch, Meas.pure_bind, Meas.pure_bind, map_mix, map_sure, map_sure,
    map_sure, expect_mix, Meas.expect_pure, Meas.expect_pure, Meas.expect_pure, ← hqd,
    T2 two_pos (by norm_num) e1, T2 four_pos (by norm_num) e2, T2 t0 t5 e3,
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity)] at k
  rw [← ht] at hcne
  refine hcne (mul_left_cancel₀ (Real.rpow_pos_of_pos (div_pos hκ five) q).ne' ?_)
  linear_combination 2 * k

/-- the power over the time of one life, if one stay comes first.

* `S`: the situations (implicit)
* `x`: a number for each situation
* `c`: the course of the situations
* `p`: the numbers; `x`: the life
* `d`, `s`: the stay, its time and its situation; `c`: the course after it

The result is the equation. -/
theorem overTime_first (p : Exps) (x : S → ℝ) (d : ℝ) (s : S) (c : Course S) :
    overTime p.η p.r p.κ x (after [(d, s)] c) = levelL p.η (p.κ * (1 - expFactor p.r d) *
      lowOf p.η (x s) + expFactor p.r d * c.total p.r p.κ fun s => lowOf p.η (x s)) := rfl

/-- a coin decides between two courses: the value for the order lives, humans, chance.

* `S`: the situations (implicit)
* `m`: a population: numbers of humans with their lives (implicit)
* `hm`: `Pool.Peopled m`
* `p`: the numbers; `m`, `hm`: the population (implicit), with somebody in it
* `a`, `b`: the two courses

The result is the equation, for the terms `2^(−θ x)` of the value. -/
theorem low_thc_coin (p : Exps) {m : Population (S → ℝ)} (hm : Peopled m) (a b : Course S) :
    lowOf p.θ (timeHumansChance p S (mixLaw (1 / 2) (Meas.pure a) (Meas.pure b)) m) =
      (aggLow p.ξ (m.map fun q => (q.1, overTime p.η p.r p.κ q.2 a)) ^ (p.θ / p.ξ) +
        aggLow p.ξ (m.map fun q => (q.1, overTime p.η p.r p.κ q.2 b)) ^ (p.θ / p.ξ)) / 2 := by
  have pw : ∀ c, lowOf p.θ (timeHumansChance p _ (Meas.pure c) m) =
      aggLow p.ξ (m.map fun q => (q.1, overTime p.η p.r p.κ q.2 c)) ^ (p.θ / p.ξ) := fun c => by
    rw [thc_pure]
    have hP := hm.map fun z => overTime p.η p.r p.κ z c
    exact lowOf_levelL_rpow _ _ (aggLow_pos _ hP.ne hP.pos)
  rw [thc_last p _ (mixLaw _ _ _), lowOf_overChance p.θ_pos.ne' (isProb_mix (Meas.isProb_pure _)
    (Meas.isProb_pure _) (by norm_num) (by norm_num)), expect_mix, Meas.expect_pure,
    Meas.expect_pure, pw, pw]
  ring

/-- the sum over two humans.

* `a`, `b`: a number
* `ξ`: the exponent over humans; `a`, `b`: the powers of the two

The result is the equation. -/
theorem aggLow_both (ξ a b : ℝ) :
    aggLow ξ ((1, a) ::ₘ {(1, b)}) = lowOf ξ a + lowOf ξ b := by
  rw [aggLow_cons, one_mul, ← Multiset.cons_zero, aggLow_cons, one_mul]
  exact congrArg _ (add_zero _)

/-- **Two humans and a coin within the stretch**: either both have power or nobody has, or exactly
one of them has. Every human alone sees a coin.

* `h`: `Pool.AxiomStretchLaws (Pool.timeHumansChance p)`
* `p`: the numbers; `h`: the axiom for `timeHumansChance`

The result is `ξ = θ`. -/
theorem thc_stretch_coin (p : Exps) (h : AxiomStretchLaws (timeHumansChance p)) : p.ξ = p.θ := by
  by_contra hne
  obtain ⟨d, hd, e⟩ := exists_disc p.r_pos (w := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨u, u1, u0⟩ : ∃ u : Bool → ℝ, u true = 1 ∧ u false = 0 :=
    ⟨fun i => bif i then 1 else 0, rfl, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Bool × Bool → ℝ, ∀ s, x s = u s.1 := ⟨_, fun _ => rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Bool × Bool → ℝ, ∀ s, y s = u s.2 := ⟨_, fun _ => rfl⟩
  have law : ∀ a b : Bool × Bool, IsStretch (mixLaw (1 / 2) (Meas.pure [(d, a)])
      (Meas.pure [(d, b)]) : Meas ℝ (List (ℝ × (Bool × Bool)))) := fun a b =>
    ⟨isProb_mix (Meas.isProb_pure _) (Meas.isProb_pure _) (by norm_num) (by norm_num),
      fun l hl q hq => by
        classical
        rcases Finset.mem_union.1 (Finsupp.support_add hl) with h | h
        all_goals
          rw [eq_of_mem_support_pure (Finsupp.support_smul h)] at hq
          rw [List.mem_singleton.1 hq]
          exact hd.le⟩
  have hm : Peopled ((1, x) ::ₘ {(1, y)}) := peopled_cons one_pos x (one_peopled one_pos y).pos
  have k := congrArg (lowOf p.θ) (h _ ((1, x) ::ₘ {(1, y)}) (Meas.pure ([], .stay (true, true)))
    (fun _ => mixLaw (1 / 2) (Meas.pure [(d, (true, true))]) (Meas.pure [(d, (false, false))]))
    (fun _ => mixLaw (1 / 2) (Meas.pure [(d, (true, false))]) (Meas.pure [(d, (false, true))])) hm
    (Meas.isProb_pure _) fun f hf => by
      rw [eq_of_mem_support_pure hf]
      refine ⟨fun q hq => absurd hq List.not_mem_nil, trivial, law _ _, law _ _, fun q hq c _ => ?_⟩
      refine lowOf_inj p.θ_pos.ne' ?_
      rw [map_mix, map_mix, map_sure, map_sure, map_sure, map_sure,
        low_thc_coin p (one_peopled one_pos _), low_thc_coin p (one_peopled one_pos _)]
      simp only [Multiset.map_singleton, aggLow_singleton, one_mul, overTime_first]
      rcases Multiset.mem_cons.1 hq with hq | hq
      · simp only [hq, hx]
      · simp only [Multiset.mem_singleton.1 hq, hy]
        rw [add_comm])
  rw [withStretch, withStretch, Meas.pure_bind, Meas.pure_bind, map_mix, map_mix, map_sure,
    map_sure, map_sure, map_sure, low_thc_coin p hm, low_thc_coin p hm] at k
  obtain ⟨V, hV⟩ : ∃ V : Bool → ℝ, ∀ i, V i = levelL p.η (p.κ * (1 - expFactor p.r d) *
      lowOf p.η (u i) + expFactor p.r d * (p.κ * lowOf p.η 1)) := ⟨_, fun _ => rfl⟩
  have none : ∀ c : Course (Bool × Bool), after [] c = c := fun _ => rfl
  have vx : ∀ i j, overTime p.η p.r p.κ x (after [] (after [(d, (i, j))] (.stay (true, true)))) =
      V i := fun i j => by
    rw [none, overTime_first, hV, Course.total, hx, hx, u1]
  have vy : ∀ i j, overTime p.η p.r p.κ y (after [] (after [(d, (i, j))] (.stay (true, true)))) =
      V j := fun i j => by
    rw [none, overTime_first, hV, Course.total, hy, hy, u1]
  simp only [Multiset.map_cons, Multiset.map_singleton, vx, vy, aggLow_both] at k
  obtain ⟨A, hA⟩ : ∃ A, A = lowOf p.ξ (V true) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = lowOf p.ξ (V false) := ⟨_, rfl⟩
  have A0 : 0 < A := hA ▸ lowOf_pos _ _
  have B0 : 0 < B := hB ▸ lowOf_pos _ _
  rw [← hA, ← hB] at k
  refine pow_mean_ne (a := A + A) (b := B + B) (div_pos p.θ_pos p.ξ_pos)
    (fun h' => hne ((div_eq_one_iff_eq p.ξ_pos.ne').1 h').symm) (add_pos A0 A0) (add_pos B0 B0)
    (fun h' => ?_) ?_
  · have hd2 : 0 < 1 - expFactor p.r d := by rw [e]; norm_num
    have pos : ∀ i, 0 < p.κ * (1 - expFactor p.r d) * lowOf p.η (u i) +
        expFactor p.r d * (p.κ * lowOf p.η 1) := fun i =>
      add_pos (mul_pos (mul_pos p.κ_pos hd2) (lowOf_pos _ _))
        (mul_pos (Real.exp_pos _) (mul_pos p.κ_pos (lowOf_pos _ _)))
    have h1 : A = B := by linarith
    rw [hA, hB] at h1
    have h2 := congrArg (lowOf p.η) (lowOf_inj p.ξ_pos.ne' h1)
    rw [hV, hV, lowOf_levelL p.η_pos.ne' (pos true), lowOf_levelL p.η_pos.ne' (pos false)] at h2
    have h3 := lowOf_inj p.η_pos.ne' (mul_left_cancel₀ (mul_pos p.κ_pos hd2).ne'
      (add_right_cancel h2))
    rw [u1, u0] at h3
    exact one_ne_zero h3
  · rw [show (A + A + (B + B)) / 2 = A + B by ring]
    rw [add_comm B A] at k
    linarith

/-- **The verdicts on random stretches.** The order lives, chance, humans needs one exponent for
time and chance; the other two need one exponent for all three steps.

* `p`: the numbers

The result is the three equivalences. -/
theorem stretchLaws_iff (p : Exps) :
    (AxiomStretchLaws (humansTimeChance p) ↔ p.ξ = p.η ∧ p.θ = p.η) ∧
    (AxiomStretchLaws (timeHumansChance p) ↔ p.ξ = p.η ∧ p.θ = p.η) ∧
    (AxiomStretchLaws (timeChanceHumans p) ↔ p.θ = p.η) := by
  have o1 := fun S (μ : Prospect S) (x : S → ℝ) => single_htc p μ x
  have o2 := fun S (μ : Prospect S) (x : S → ℝ) => single_thc p μ x
  have o3 := fun S (μ : Prospect S) (x : S → ℝ) => single_tch p μ x
  refine ⟨⟨fun h => ⟨(htc_stretch_iff p).1 h.sure, h.linear p o1⟩, fun h => ?_⟩,
    ⟨fun h => ⟨(thc_stretch_coin p h).trans (h.linear p o2), h.linear p o2⟩, fun h => ?_⟩,
    ⟨fun h => h.linear p o3, tch_stretchLaws p⟩⟩
  · exact (tch_stretchLaws p h.2).same (tch_same_htc h.1 (h.1.trans h.2.symm)).symm
  · exact (tch_stretchLaws p h.2).same (thc_same_tch (h.1.trans h.2.symm))

/-- **The metric of the published note, for random stretches**: exactly for one exponent over humans
and over time.

* `p`: the numbers of the metric

The result is the equivalence. -/
theorem noteLong_stretchLaws (p : LongPar) : AxiomStretchLaws (noteLong p) ↔ p.ξ = p.η :=
  (stretchLaws_iff (noteExps p)).1.trans (and_iff_left rfl)

end Pool
end SafeAgents

import Trial.AxiomPool.Agree
import Trial.AxiomPool.OverTime

/-!
# The pool of axioms in general: time, with chance (trial, for review)

Four axioms of this folder on time were stated for worlds without chance, or for a sure next
situation. Here they are stated for every prospect and for every law of the next situation and of
the wait until it, with numbers of humans; the old ones follow.

* `AxiomPrefixChance`: a common first stay does not matter for the ranking of two prospects.
* `AxiomTimesChance`: situations in which two worlds agree do not matter, whatever the chances are.
* `AxiomSameLaterChance`: two plans that differ only in what they do if the world gets to `u` rank
  before as they rank in `u`.
* `AxiomRecursionWaits`: a recursion with one number that sums up the next values and their waits.

**Verdicts**: the metric of the published note meets all four, for all its numbers. It is
`humansTimeChance` with `θ = η`; here `p` are the numbers of an order.

| | `note` | `humansTimeChance` | `timeChanceHumans`, `timeHumansChance` |
|---|---|---|---|
| each of the four axioms | holds | iff `θ = η` | iff `ξ = η = θ` |

Without chance `humansTimeChance` meets the first two for every `θ`, and the two orders over the
time of lives for `ξ = η`; so with chance the axioms say more.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: the four axioms and `IsWaitMean`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births Relation

namespace Pool

variable {S : Type} {L : LongMetric} {K : FlowMetric}

/-! ### A common first stay -/

/-- **A common first stay does not matter**, also with chance: two prospects compare in the same way
after the same first stay is put before every course of both.

* `L`: the metric

The result is a proposition; it excludes `humansTimeChance` for `θ ≠ η`. -/
def AxiomPrefixChance (L : LongMetric) : Prop := ∀ (S : Type) (m : Population (S → ℝ)) (d : ℝ)
  (s : S) (μ μ' : Prospect S), Peopled m → 0 ≤ d → μ.Ok → μ'.Ok →
  (L S (Meas.map (Course.move d s) μ) m ≤ L S (Meas.map (Course.move d s) μ') m ↔
    L S μ m ≤ L S μ' m)

/-- a prospect with a first stay before it is a prospect.

* `S`: the situations (implicit)
* `s`: a situation
* `d`, `hd`: the time (implicit), not negative; `s`: the first situation
* `μ`, `hμ`: the prospect (implicit), a probability law without negative times

The result: the new law is one, too. -/
theorem ok_first {d : ℝ} (hd : 0 ≤ d) (s : S) {μ : Prospect S} (hμ : μ.Ok) :
    Prospect.Ok (Meas.map (Course.move d s) μ) :=
  ⟨hμ.prob.map _, fun c hc => by
    obtain ⟨c', hc', rfl⟩ := exists_of_mem_support_map hc
    exact ⟨hd, hμ.timed c' hc'⟩⟩

/-- the axiom with chance implies the one without.

* `h`: `Pool.AxiomPrefixChance L`
* `L`: the metric (implicit), `h`: the axiom with chance

The result is `AxiomPrefix L`. -/
theorem AxiomPrefixChance.sure (h : AxiomPrefixChance L) : AxiomPrefix L :=
  fun S m d s c c' hm hd hc hc' => by
    have k := h S m d s _ _ hm hd (pure_ok hc) (pure_ok hc')
    rwa [map_sure, map_sure] at k

/-- a metric that agrees with one that has the axiom has it.

* `hs`: `Pool.Same L' L`
* `L`, `L'`: the metrics (implicit)
* `h`: the axiom for `L`; `hs`: `L'` agrees with `L`

The result is the axiom for `L'`. -/
theorem AxiomPrefixChance.same {L' : LongMetric} (h : AxiomPrefixChance L) (hs : Same L' L) :
    AxiomPrefixChance L' := fun S m d s μ μ' hm hd hμ hμ' => by
  rw [hs S _ m (ok_first hd s hμ) hm, hs S _ m (ok_first hd s hμ') hm, hs S μ m hμ hm,
    hs S μ' m hμ' hm]
  exact h S m d s μ μ' hm hd hμ hμ'

/-- **If a common first stay does not matter, the ranking stays the same over time**: with a sure
next situation the prospect of now is the prospect of then, with a first stay before it.

* `L`: the metric (implicit)
* `h`: a common first stay does not matter
* `hL`: the metric reads the situations only through the lives

The result is `AxiomSameLater` for the metric on courses of events. -/
theorem AxiomPrefixChance.sameLater (h : AxiomPrefixChance L) (hL : ReadsStreams L) :
    AxiomSameLater (onFlow L) := by
  intro S H _ _ F F' ω x x' d s u hω he he' hn hn' hx
  have hd : 0 ≤ d := F.wait_nonneg s he (d, u) (by
    rw [hn, Finsupp.mem_support_iff, Meas.pure, Finsupp.single_eq_same]; exact one_ne_zero)
  have e : ∀ (μ : Prospect S) (x : H → S → ℝ), L S μ (players ω x) =
      L (H → ℝ) (relabel (fun u h => x h u) μ) (players ω fun h v => v h) := fun μ x => by
    rw [hL, pull, players, players, Multiset.map_map]
    rfl
  have k : ∀ (F : Flow S) (x : H → S → ℝ), ¬ F.edge s → F.next s = Meas.pure (d, u) →
      relabel (fun u h => x h u) (F.courses s) = Meas.map (Course.move d fun h => x h s)
        (relabel (fun u h => x h u) (F.courses u)) := fun F x he hn => by
    rw [courses_step he, hn, Meas.pure_bind, relabel, relabel, Meas.map_map, Meas.map_map]
    rfl
  rw [onFlow, onFlow, onFlow, onFlow, e, e, e, e, k F x he hn, k F' x' he' hn',
    show (fun h => x h s) = fun h => x' h s from funext hx]
  exact h _ _ d _ _ _ (players_peopled hω _) hd (ok_relabel _ (courses_ok F u))
    (ok_relabel _ (courses_ok F' u))

/-- **For the metric of the published note a common first stay does not matter**, for all numbers.

* `p`: the numbers

The result is the axiom. -/
theorem note_prefixChance (p : LongPar) : AxiomPrefixChance (noteLong p) :=
  fun S m d s μ μ' hm hd hμ hμ' => by
    have e : ∀ {μ : Prospect S}, μ.Ok →
        lowOf p.η (noteLong p S (Meas.map (Course.move d s) μ) m) =
          p.κ * (1 - expFactor p.r d) * aggLow p.ξ (profile m s) ^ (p.η / p.ξ) +
            expFactor p.r d * lowOf p.η (noteLong p S μ m) := fun {μ} hμ => by
      rw [low_note p (ok_first hd s hμ) hm, low_note p hμ hm, Meas.expect_map]
      simp only [Course.total]
      rw [Meas.expect_add_fun, expect_const, hμ.prob.2, one_mul, ← smul_eq_mul (expFactor p.r d),
        ← Meas.expect_smul_fun]
      rfl
    have h0 : 0 < expFactor p.r d := Real.exp_pos _
    rw [← low_le_iff p.η_pos, e hμ, e hμ', add_le_add_iff_left, mul_le_mul_iff_right₀ h0,
      low_le_iff p.η_pos]

/-! ### Situations in which two worlds agree -/

/-- **Times at which two worlds agree do not matter**, also with chance: two worlds share a prospect
and agree in the situations of a set `A`; their comparison stays the same if what they share there
is replaced by something else that they share. Every player keeps its number of humans.

* `L`: the metric

In the statement `x`, `x'` are the lives in the two worlds, and `y`, `y'` those after the change.
The result is a proposition; it excludes `humansTimeChance` for `θ ≠ η`. -/
def AxiomTimesChance (L : LongMetric) : Prop := ∀ (S H : Type) [Fintype H] [Nonempty H]
  (μ : Prospect S) (ω : H → ℝ) (x x' y y' : H → S → ℝ) (A : S → Prop), μ.Ok → (∀ h, 0 < ω h) →
  (∀ s, A s → ∀ h, x h s = x' h s ∧ y h s = y' h s) →
  (∀ s, ¬ A s → ∀ h, x h s = y h s ∧ x' h s = y' h s) →
  (L S μ (players ω x) ≤ L S μ (players ω x') ↔ L S μ (players ω y) ≤ L S μ (players ω y'))

/-- the axiom with chance implies the one without.

* `h`: `Pool.AxiomTimesChance L`
* `L`: the metric (implicit), `h`: the axiom with chance

The result is `AxiomTimes L`. -/
theorem AxiomTimesChance.sure (h : AxiomTimesChance L) : AxiomTimes L :=
  fun S H _ _ _ ω x x' y y' A hc => h S H _ ω x x' y y' A (pure_ok hc)

/-- **For the metric of the published note situations in which two worlds agree do not matter**, for
all numbers.

* `p`: the numbers

The result is the axiom. -/
theorem note_timesChance (p : LongPar) : AxiomTimesChance (noteLong p) :=
  fun S H _ _ μ ω x x' y y' A hμ hω h1 h2 => by
    have e : ∀ z : H → S → ℝ, lowOf p.η (noteLong p S μ (players ω z)) = Meas.expect μ
        (Course.total p.r p.κ fun s => (∑ h, ω h * lowOf p.ξ (z h s)) ^ (p.η / p.ξ)) := fun z => by
      rw [low_note p hμ (players_peopled hω z)]
      simp only [low_players]
    have k : lowOf p.η (noteLong p S μ (players ω x)) + lowOf p.η (noteLong p S μ (players ω y')) =
        lowOf p.η (noteLong p S μ (players ω x')) + lowOf p.η (noteLong p S μ (players ω y)) := by
      rw [e, e, e, e, ← Meas.expect_add_fun, ← Meas.expect_add_fun]
      refine Meas.expect_congr fun c _ => ?_
      rw [← total_add, ← total_add]
      refine total_congr fun s _ => ?_
      by_cases hs : A s
      · simp only [fun h => (h1 s hs h).1, fun h => (h1 s hs h).2]
      · simp only [fun h => (h2 s hs h).1, fun h => (h2 s hs h).2]
        exact add_comm _ _
    rw [← low_le_iff p.η_pos, ← low_le_iff p.η_pos (x := noteLong p S μ (players ω y))]
    constructor <;> intro h <;> linarith

/-- one human in the model `coinFlow`, from the first situation, without the logarithm.

* `p`: the numbers
* `d`, `hd`: the time in the first situation (implicit), not negative
* `e`: the first stay has the weight one half
* `z`: the life

The result is `2^(−θ own)`, by the fair coin. -/
theorem coin_own (p : Exps) {d : ℝ} (hd : 0 ≤ d) (e : expFactor p.r d = 1 / 2) (z : Spot → ℝ) :
    lowOf p.θ (ownPower p ((coinFlow d hd true).courses .start) z) =
      ((p.κ / 2 * (lowOf p.η (z .start) + lowOf p.η (z (.fin true)))) ^ (p.θ / p.η) +
        (p.κ / 2 * (lowOf p.η (z .start) + lowOf p.η (z (.fin false)))) ^ (p.θ / p.η)) / 2 := by
  have T := coin_totals (κ := p.κ) e fun s => lowOf p.η (z s)
  rw [low_own p (courses_ok _ _), coin_start, coin_mid, map_mix, map_sure, map_sure, expect_mix,
    Meas.expect_pure, Meas.expect_pure, (T true).2.1, (T false).2.1]
  ring

/-- **One human, for `θ ≠ η`**: what two worlds share before a coin falls matters for their
comparison. In the first world the coin decides on the power afterwards, in the second it does not.

* `L`: a long-term power metric (implicit)
* `h`: `p.θ ≠ p.η`
* `p`: the numbers; `h`: `θ ≠ η`
* `h1`: the metric for one human is its own long-term power

The result: `AxiomTimesChance` is false. -/
theorem not_timesChance (p : Exps) (h : p.θ ≠ p.η) (h1 : ∀ (S : Type) (μ : Prospect S)
    (x : S → ℝ), L S μ {(1, x)} = ownPower p μ x) : ¬ AxiomTimesChance L := fun hA => by
  obtain ⟨d, hd, e⟩ := exists_disc p.r_pos (w := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨q, hqd⟩ : ∃ q, q = p.θ / p.η := ⟨_, rfl⟩
  have hq : q ≠ 1 := fun h' => h ((div_eq_one_iff_eq p.η_pos.ne').1 (hqd.symm.trans h'))
  have q0 : 0 < q := hqd ▸ div_pos p.θ_pos p.η_pos
  obtain ⟨c, hc, hne⟩ := shift_mean_ne q0 hq two_pos (four_pos (α := ℝ)) (by norm_num)
  obtain ⟨t, ht⟩ : ∃ t, t = (((2 : ℝ) ^ q + 4 ^ q) / 2) ^ (1 / q) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have tq : t ^ q = (2 ^ q + 4 ^ q) / 2 := by
    rw [ht, ← Real.rpow_mul (by positivity), one_div_mul_cancel q0.ne', Real.rpow_one]
  have t1 : 0 < t - 1 := by
    have h2 := Real.one_lt_rpow (one_lt_two (α := ℝ)) q0
    have h4 := Real.one_lt_rpow (show (1 : ℝ) < 4 by norm_num) q0
    refine sub_pos.2 ((Real.rpow_lt_rpow_iff zero_le_one t0.le q0).1 ?_)
    rw [Real.one_rpow, tq]
    linarith
  let l : ℝ → ℝ → ℝ → Spot → ℝ := fun a b b' s => match s with
    | .start => levelL p.η a
    | .mid => levelL p.η 1
    | .fin i => levelL p.η (bif i then b else b')
  have low : ∀ a b b', 0 < a → 0 < b → 0 < b' →
      lowOf p.θ (L Spot ((coinFlow d hd.le true).courses .start) {(1, l a b b')}) =
        (p.κ / 2) ^ q * (((a + b) ^ q + (a + b') ^ q) / 2) := fun a b b' ha hb hb' => by
    have hκ := p.κ_pos
    rw [h1, coin_own p hd.le e, ← hqd, show lowOf p.η (l a b b' .start) = a from
      lowOf_levelL p.η_pos.ne' ha, show lowOf p.η (l a b b' (.fin true)) = b from
      lowOf_levelL p.η_pos.ne' hb, show lowOf p.η (l a b b' (.fin false)) = b' from
      lowOf_levelL p.η_pos.ne' hb', Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
    ring
  have k := fun x x' y y' h h' => hA Spot Unit ((coinFlow d hd.le true).courses .start) (fun _ => 1)
    (fun _ => x) (fun _ => x') (fun _ => y) (fun _ => y') (· = .start) (courses_ok _ _)
    (fun _ => one_pos) h h'
  have c1 : 0 < 1 + c := by linarith
  have e1 : L Spot ((coinFlow d hd.le true).courses .start) {(1, l 1 1 3)} =
      L Spot ((coinFlow d hd.le true).courses .start) {(1, l 1 (t - 1) (t - 1))} := by
    refine lowOf_inj p.θ_pos.ne' ?_
    rw [low _ _ _ one_pos one_pos three_pos, low _ _ _ one_pos t1 t1, add_sub_cancel, tq]
    norm_num
  have e2 := le_antisymm
    ((k (l 1 1 3) (l 1 (t - 1) (t - 1)) (l (1 + c) 1 3) (l (1 + c) (t - 1) (t - 1))
      (fun s hs _ => by subst hs; exact ⟨rfl, rfl⟩)
      (fun s hs _ => by cases s <;> first | exact absurd rfl hs | exact ⟨rfl, rfl⟩)).1 e1.le)
    ((k (l 1 (t - 1) (t - 1)) (l 1 1 3) (l (1 + c) (t - 1) (t - 1)) (l (1 + c) 1 3)
      (fun s hs _ => by subst hs; exact ⟨rfl, rfl⟩)
      (fun s hs _ => by cases s <;> first | exact absurd rfl hs | exact ⟨rfl, rfl⟩)).1 e1.ge)
  have e3 := congrArg (lowOf p.θ) (show L Spot _ {(1, l (1 + c) 1 3)} =
    L Spot _ {(1, l (1 + c) (t - 1) (t - 1))} from e2)
  rw [low _ _ _ c1 one_pos three_pos, low _ _ _ c1 t1 t1] at e3
  have hκ : (p.κ / 2) ^ q ≠ 0 := (Real.rpow_pos_of_pos (half_pos p.κ_pos) _).ne'
  have e4 := mul_left_cancel₀ hκ e3
  rw [show 1 + c + 1 = c + 2 by ring, show 1 + c + 3 = c + 4 by ring,
    show 1 + c + (t - 1) = c + t by ring] at e4
  rw [← ht] at hne
  exact hne (by linarith)

/-- **When situations in which two worlds agree do not matter, with chance.**

* `p`: the numbers

The result: first over the humans exactly for `θ = η`; for both orders over the time of lives
exactly for `ξ = η = θ`. -/
theorem timesChance_iff (p : Exps) :
    (AxiomTimesChance (humansTimeChance p) ↔ p.θ = p.η) ∧
    (AxiomTimesChance (timeChanceHumans p) ↔ p.ξ = p.η ∧ p.θ = p.η) ∧
    (AxiomTimesChance (timeHumansChance p) ↔ p.ξ = p.η ∧ p.θ = p.η) := by
  have b : ∀ {L : LongMetric}, Same L (noteLong p.long) → AxiomTimesChance L :=
    fun hs S H _ _ μ ω x x' y y' A hμ hω => by
      have e := fun z : H → S → ℝ => hs S μ _ hμ (players_peopled hω z)
      rw [e, e, e, e]
      exact note_timesChance p.long S H μ ω x x' y y' A hμ hω
  exact ⟨⟨fun h => by_contra fun h' => not_timesChance p h' (fun _ => single_htc p) h,
      fun h => htc_eq_note h ▸ note_timesChance p.long⟩,
    ⟨fun h => ⟨(livesFirst p).1.prefix_times_iff.2.1 h.sure,
        by_contra fun h' => not_timesChance p h' (fun _ => single_tch p) h⟩,
      fun h => b fun _ _ _ hμ hm => (linear_agree h.1 h.2 hμ hm).1⟩,
    ⟨fun h => ⟨(livesFirst p).2.prefix_times_iff.2.1 h.sure,
        by_contra fun h' => not_timesChance p h' (fun _ => single_thc p) h⟩,
      fun h => b fun _ _ _ hμ hm => (linear_agree h.1 h.2 hμ hm).2⟩⟩

/-! ### The ranking stays the same, whatever comes next -/

/-- **The ranking stays the same over time, whatever may come next**: two futures have the same
chances for the next situation and the wait until it; they differ only in what follows if the world
gets to `u`, which has a chance. Then they rank in `s` as they rank in `u`.

* `K`: the metric

In the statement `F` and `F'` are the models, `x` and `x'` the lives in them, and `d` is a wait
after which the world may get to `u`. The result is a proposition; it excludes `humansTimeChance`
for `θ ≠ η`. -/
def AxiomSameLaterChance (K : FlowMetric) : Prop := ∀ (S H : Type) [Fintype H] [Nonempty H]
  (F F' : Flow S) (ω : H → ℝ) (x x' : H → S → ℝ) (d : ℝ) (s u : S), (∀ h, 0 < ω h) →
  ¬ F.edge s → ¬ F'.edge s → F'.next s = F.next s → (d, u) ∈ (F.next s).support →
  (∀ h, x h s = x' h s) →
  (∀ a ∈ (F.next s).support, a.2 ≠ u → ∀ v, F.Reach a.2 v →
    (F.edge v ↔ F'.edge v) ∧ F.next v = F'.next v ∧ ∀ h, x h v = x' h v) →
  (K S F (players ω x) s ≤ K S F' (players ω x') s ↔
    K S F (players ω x) u ≤ K S F' (players ω x') u)

/-- the general axiom implies the one with a sure next situation.

* `h`: `Pool.AxiomSameLaterChance K`
* `K`: the metric (implicit), `h`: the general axiom

The result is `AxiomSameLater K`. -/
theorem AxiomSameLaterChance.sameLater (h : AxiomSameLaterChance K) : AxiomSameLater K :=
  fun S H _ _ F F' ω x x' d s u hω he he' hn hn' hx =>
    h S H F F' ω x x' d s u hω he he' (hn'.trans hn.symm)
      (by rw [hn, Finsupp.mem_support_iff, Meas.pure, Finsupp.single_eq_same]; exact one_ne_zero)
      hx fun _ ha hne => absurd (congrArg Prod.snd (eq_of_mem_support_pure (hn ▸ ha))) hne

/-- **The metric of the published note keeps the ranking over time, whatever may come next**, for
all its numbers. In the proof: on the scale `2^(−η X)` of the values `X`, the difference between
the two futures in `s` is their difference in `u`, times the expected discount factor of the ways
to `u`.

* `p`: the numbers

The result is the axiom. -/
theorem note_sameLaterChance (p : LongPar) : AxiomSameLaterChance (onFlow (noteLong p)) := by
  classical
  intro S H _ _ F F' ω x x' d s u hω he he' hn hu hx ho
  obtain ⟨y, hy⟩ : ∃ y : (H → S → ℝ) → S → ℝ, y = fun z v =>
    aggLow p.ξ (profile (players ω z) v) ^ (p.η / p.ξ) := ⟨_, rfl⟩
  have e : ∀ (F : Flow S) (z : H → S → ℝ) (v : S),
      lowOf p.η (onFlow (noteLong p) S F (players ω z) v) = longLow F p (y z) v := fun F z v => by
    rw [hy]
    exact noteLong_eq_recursion F p (players_peopled hω z) v
  have ey : y x s = y x' s := by simp only [hy, low_players, hx]
  have eo : ∀ a ∈ (F.next s).support, a.2 ≠ u →
      longLow F p (y x) a.2 = longLow F' p (y x') a.2 := fun a ha hne => by
    rw [← e, ← e]
    exact congrArg _ ((timing_past (noteExps p)).1.2 S H F F' ω x x' a.2 (ho a ha hne))
  obtain ⟨q, hq⟩ : ∃ q, q = Meas.expect (F.next s) fun a =>
    if a.2 = u then expFactor p.r a.1 else 0 := ⟨_, rfl⟩
  have h0 := (Meas.nonNeg_iff _).1 (F.prob s he).1
  have q0 : 0 < q := by
    rw [hq]
    refine Finset.sum_pos' (fun a _ => mul_nonneg (h0 a) ?_) ⟨(d, u), hu, mul_pos
      ((h0 _).lt_of_ne (Finsupp.mem_support_iff.1 hu).symm) ?_⟩
    · beta_reduce
      split_ifs
      exacts [(Real.exp_pos _).le, le_rfl]
    · beta_reduce
      rw [ite_eq_left rfl]
      exact Real.exp_pos _
  have key : longLow F p (y x) s + q * longLow F' p (y x') u =
      longLow F' p (y x') s + q * longLow F p (y x) u := by
    have m : ∀ t : ℝ, q * t = Meas.expect (F.next s) fun a =>
        t * if a.2 = u then expFactor p.r a.1 else 0 := fun t => by
      rw [hq, mul_comm, ← smul_eq_mul, ← Meas.expect_smul_fun]
      rfl
    rw [longLow_step he, longLow_step he', hn, m, m, ← Meas.expect_add_fun, ← Meas.expect_add_fun]
    refine Meas.expect_congr fun a ha => ?_
    by_cases hau : a.2 = u
    · rw [ite_eq_left hau, hau, ey]
      ring
    · rw [ite_eq_right hau, eo a ha hau, ey]
      ring
  rw [← low_le_iff p.η_pos, ← low_le_iff p.η_pos (x := onFlow (noteLong p) S F (players ω x) u),
    e, e, e, e]
  constructor <;> intro h
  · exact le_of_mul_le_mul_left (by linarith) q0
  · have := mul_le_mul_of_nonneg_left h q0.le
    linarith

/-! ### A recursion with a wait by chance -/

/-- **A certainty equivalent for waits and later values**: a number that sums up a law of pairs of a
wait and a value.

* `M`: the summary

The result is a proposition. -/
structure IsWaitMean (M : Meas ℝ (ℝ × ℝ) → ℝ) : Prop where
  /-- a sure value is its own summary, whatever the wait is -/
  sure : ∀ (ν : Meas ℝ ℝ) (a : ℝ), ν.IsProb → M (Meas.map (fun d => (d, a)) ν) = a
  /-- larger values in every outcome, after the same waits, have no smaller summary -/
  mono : ∀ (Ω : Type) (ν : Meas ℝ Ω) (t f g : Ω → ℝ), ν.IsProb → (∀ a ∈ ν.support, f a ≤ g a) →
    M (Meas.map (fun a => (t a, f a)) ν) ≤ M (Meas.map (fun a => (t a, g a)) ν)
  /-- a wait that is sure does not change the summary -/
  wait : ∀ (d : ℝ) (ν : Meas ℝ ℝ), ν.IsProb → 0 ≤ d →
    M (Meas.map (Prod.mk d) ν) = M (Meas.map (Prod.mk 0) ν)

/-- **A recursion with a certainty equivalent, also if the wait is a matter of chance**: the value
of a situation is a function of the power there, of the law of the wait, and of one number that sums
up the values of the next situations and the waits until them; it grows strictly with this number.
Reading: "the power there" is the value if the situation lasted for ever.

* `K`: the metric

The result is a proposition; it excludes `humansTimeChance` for `θ ≠ η`. -/
def AxiomRecursionWaits (K : FlowMetric) : Prop :=
  ∃ (W : Meas ℝ ℝ → ℝ → ℝ → ℝ) (M : Meas ℝ (ℝ × ℝ) → ℝ), IsWaitMean M ∧
  (∀ (ν : Meas ℝ ℝ) (a : ℝ), ν.IsProb → (∀ d ∈ ν.support, 0 ≤ d) → StrictMono (W ν a)) ∧
  ∀ (S : Type) (F : Flow S) (m : Population (S → ℝ)) (s : S), Peopled m → ¬ F.edge s →
    K S F m s = W (Meas.map Prod.fst (F.next s)) (K S stays m s)
      (M (Meas.map (fun a => (a.1, K S F m a.2)) (F.next s)))

/-- **The recursion with waits by chance implies the one with sure waits.**

* `h`: `Pool.AxiomRecursionWaits K`
* `K`: the metric (implicit), `h`: the general axiom

The result is `AxiomRecursion K`. -/
theorem AxiomRecursionWaits.recursion (h : AxiomRecursionWaits K) : AxiomRecursion K := by
  obtain ⟨W, M, hM, hW, h⟩ := h
  refine ⟨fun d => W (Meas.pure d), fun ν => M (Meas.map (Prod.mk 0) ν), ⟨fun a => ?_,
    fun Ω ν f g hν hfg => ?_⟩, fun d a hd => hW _ a (Meas.isProb_pure (K := ℝ) d) fun e he => ?_,
    fun S F m s d ν hm hν he hd hn => ?_⟩
  · have k := hM.sure (Meas.pure 0) a (Meas.isProb_pure (K := ℝ) _)
    rw [map_sure] at k ⊢
    exact k
  · rw [Meas.map_map, Meas.map_map]
    exact hM.mono Ω ν (fun _ => 0) f g hν hfg
  · rw [eq_of_mem_support_pure he]
    exact hd
  · have e : Meas.map Prod.fst (Meas.map (Prod.mk d) ν) = (Meas.pure d : Meas ℝ ℝ) := by
      rw [Meas.map_map, Meas.map_eq_bind]
      show Meas.bind ν (fun _ => Meas.pure d) = _
      rw [Meas.bind, Finsupp.sum, ← Finset.sum_smul]
      exact (congrArg (· • (Meas.pure d : Meas ℝ ℝ)) hν.2).trans (one_smul _ _)
    beta_reduce
    rw [h S F m s hm he, hn, e, ← hM.wait d _ (hν.map _) hd, Meas.map_map, Meas.map_map]
    rfl

/-- **The metric of the published note is a recursion with a certainty equivalent, also if the wait
is a matter of chance**, for all its numbers: each next value counts with its probability times the
discount factor of its wait.

* `p`: the numbers

The result is the axiom. -/
theorem note_recursionWaits (p : LongPar) : AxiomRecursionWaits (onFlow (noteLong p)) := by
  have hη := p.η_pos.ne'
  have D0 : ∀ {Ω : Type} {ν : Meas ℝ Ω} (t : Ω → ℝ), ν.IsProb →
      0 < Meas.expect ν fun a => expFactor p.r (t a) := fun t hν =>
    expect_pos hν fun _ _ => Real.exp_pos _
  have V0 : ∀ {Ω : Type} {ν : Meas ℝ Ω} (t f : Ω → ℝ), ν.IsProb →
      0 < Meas.expect ν fun a => expFactor p.r (t a) * lowOf p.η (f a) := fun t f hν =>
    expect_pos hν fun _ _ => mul_pos (Real.exp_pos _) (lowOf_pos _ _)
  refine ⟨fun ν a b => levelL p.η ((1 - Meas.expect ν (expFactor p.r)) * lowOf p.η a +
      Meas.expect ν (expFactor p.r) * lowOf p.η b),
    fun ρ => levelL p.η ((Meas.expect ρ fun a => expFactor p.r a.1 * lowOf p.η a.2) /
      Meas.expect ρ fun a => expFactor p.r a.1),
    ⟨fun ν a hν => ?_, fun Ω ν t f g hν h => ?_, fun d ν hν hd => ?_⟩,
    fun ν a hν hd b c hbc => ?_, fun S F m s hm he => ?_⟩
  · rw [Meas.expect_map, Meas.expect_map]
    refine lowOf_inj hη ?_
    rw [lowOf_levelL hη (div_pos (V0 _ _ hν) (D0 _ hν)), div_eq_iff (D0 _ hν).ne', ← smul_eq_mul,
      ← Meas.expect_smul_fun]
    exact Meas.expect_congr fun d _ => mul_comm _ _
  · rw [Meas.expect_map, Meas.expect_map, Meas.expect_map, Meas.expect_map]
    refine (levelL_le_iff p.η_pos (div_pos (V0 _ _ hν) (D0 _ hν))
      (div_pos (V0 _ _ hν) (D0 _ hν))).2 (div_le_div_of_nonneg_right ?_ (D0 _ hν).le)
    exact Meas.expect_mono hν.1 fun a ha =>
      mul_le_mul_of_nonneg_left ((lowOf_le p.η_pos).2 (h a ha)) (Real.exp_pos _).le
  · have k : ∀ d : ℝ, (Meas.expect ν fun b => expFactor p.r d * lowOf p.η b) /
        (Meas.expect ν fun _ => expFactor p.r d) = Meas.expect ν (lowOf p.η) := fun d => by
      have hd : expFactor p.r d ≠ 0 := (Real.exp_pos _).ne'
      rw [expect_const, hν.2, one_mul, div_eq_iff hd, mul_comm, ← smul_eq_mul,
        ← Meas.expect_smul_fun]
      rfl
    rw [Meas.expect_map, Meas.expect_map, Meas.expect_map, Meas.expect_map]
    exact congrArg (levelL p.η) ((k d).trans (k 0).symm)
  · have h1 : Meas.expect ν (expFactor p.r) ≤ 1 := by
      have := Meas.expect_mono hν.1 fun d hd' => expFactor_le_one p.r_pos.le (hd d hd')
      rwa [expect_const, hν.2, one_mul] at this
    have h0 : 0 < Meas.expect ν (expFactor p.r) := D0 id hν
    have hb : ∀ b, 0 < (1 - Meas.expect ν (expFactor p.r)) * lowOf p.η a +
        Meas.expect ν (expFactor p.r) * lowOf p.η b := fun b => add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.2 h1) (lowOf_pos _ _).le) (mul_pos h0 (lowOf_pos _ _))
    refine lt_of_not_ge fun hle => ?_
    have h2 := (levelL_le_iff p.η_pos (hb c) (hb b)).1 hle
    have h3 := mul_lt_mul_of_pos_left ((lowOf_lt_iff p.η_pos).2 hbc) h0
    linarith
  · have hP := F.prob s he
    have h0 : 0 < Meas.expect (F.next s) fun a => expFactor p.r a.1 := D0 Prod.fst hP
    have h1 : (Meas.expect (F.next s) fun a => expFactor p.r a.1) ≤ 1 := by
      have := Meas.expect_mono hP.1 fun a ha => expFactor_le_one p.r_pos.le
        (F.wait_nonneg s he a ha)
      rwa [expect_const, hP.2, one_mul] at this
    refine lowOf_inj hη ?_
    beta_reduce
    rw [Meas.expect_map, Meas.expect_map, Meas.expect_map,
      lowOf_levelL hη (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h1) (lowOf_pos _ _).le)
        (mul_pos h0 (lowOf_pos _ _))),
      lowOf_levelL hη (div_pos (V0 _ _ hP) h0), mul_div_cancel₀ _ h0.ne']
    simp only [onFlow, noteLong_eq_recursion _ p hm]
    rw [longLow_step he, longLow_edge (F := stays) trivial, Meas.expect_add_fun]
    obtain ⟨y, hy⟩ : ∃ y, y = aggLow p.ξ (profile m s) ^ (p.η / p.ξ) := ⟨_, rfl⟩
    have k := Meas.expect_add_fun (F.next s) (fun a => p.κ * (1 - expFactor p.r a.1) * y)
      fun a => (p.κ * y) • expFactor p.r a.1
    rw [Meas.expect_smul_fun, show (fun a : ℝ × S => p.κ * (1 - expFactor p.r a.1) * y +
      (p.κ * y) • expFactor p.r a.1) = fun _ => p.κ * y from funext fun a => by
        rw [smul_eq_mul]; ring, expect_const, hP.2, one_mul, smul_eq_mul] at k
    rw [← hy]
    linear_combination -k

/-! ### The exact conditions -/

/-- **One pattern for three axioms.** An axiom that the metric of the published note meets, that
passes to every metric that agrees with it, and that implies `AxiomSameLater`, has the exact
conditions of `AxiomSameLater`.

* `A`: the axiom, as a property of metrics on prospects (implicit)
* `hn`: the metric of the published note meets it, for all numbers
* `hs`: it passes to metrics that agree
* `hA`: for metrics that read the situations only through the lives it implies `AxiomSameLater`
* `p`: the numbers

The result: `humansTimeChance` meets it exactly for `θ = η`, and both orders over the time of lives
exactly for `ξ = η = θ`. -/
theorem iff_of_sameLater {A : LongMetric → Prop} (hn : ∀ p, A (noteLong p))
    (hs : ∀ {L L' : LongMetric}, A L → Same L' L → A L')
    (hA : ∀ {L : LongMetric}, ReadsStreams L → A L → AxiomSameLater (onFlow L)) (p : Exps) :
    (A (humansTimeChance p) ↔ p.θ = p.η) ∧ (A (timeChanceHumans p) ↔ p.ξ = p.η ∧ p.θ = p.η) ∧
    (A (timeHumansChance p) ↔ p.ξ = p.η ∧ p.θ = p.η) :=
  ⟨⟨fun h => (htc_sameLater_iff p).1.1 (hA (htc_streams p) h), fun h => htc_eq_note h ▸ hn p.long⟩,
    ⟨fun h => (tch_sameLater_iff p).1.1 (hA (tch_streams p) h),
      fun h => hs (hn p.long) fun _ _ _ hμ hm => (linear_agree h.1 h.2 hμ hm).1⟩,
    ⟨fun h => (thc_sameLater_iff p).1.1 (hA (thc_streams p) h),
      fun h => hs (hn p.long) fun _ _ _ hμ hm => (linear_agree h.1 h.2 hμ hm).2⟩⟩

/-- **When a common first stay does not matter, with chance.**

* `p`: the numbers

The result: first over the humans exactly for `θ = η`; for both orders over the time of lives
exactly for `ξ = η = θ`. -/
theorem prefixChance_iff (p : Exps) :
    (AxiomPrefixChance (humansTimeChance p) ↔ p.θ = p.η) ∧
    (AxiomPrefixChance (timeChanceHumans p) ↔ p.ξ = p.η ∧ p.θ = p.η) ∧
    (AxiomPrefixChance (timeHumansChance p) ↔ p.ξ = p.η ∧ p.θ = p.η) :=
  iff_of_sameLater note_prefixChance (fun h hs => h.same hs) (fun hL h => h.sameLater hL) p

/-- **When the ranking stays the same over time, whatever may come next.**

* `p`: the numbers

The result: first over the humans exactly for `θ = η`; for both orders over the time of lives
exactly for `ξ = η = θ`. -/
theorem sameLaterChance_iff (p : Exps) :
    (AxiomSameLaterChance (onFlow (humansTimeChance p)) ↔ p.θ = p.η) ∧
    (AxiomSameLaterChance (onFlow (timeChanceHumans p)) ↔ p.ξ = p.η ∧ p.θ = p.η) ∧
    (AxiomSameLaterChance (onFlow (timeHumansChance p)) ↔ p.ξ = p.η ∧ p.θ = p.η) :=
  iff_of_sameLater (A := fun L => AxiomSameLaterChance (onFlow L)) note_sameLaterChance
    (fun {L L'} h hs S H _ _ F F' ω x x' d s u hω he he' hn hu hx ho => by
      have e : ∀ (F : Flow S) (z : H → S → ℝ) v, onFlow L' S F (players ω z) v =
        onFlow L S F (players ω z) v := fun F z v =>
          hs S _ _ (courses_ok F v) (players_peopled hω z)
      rw [e, e, e, e]
      exact h S H F F' ω x x' d s u hω he he' hn hu hx ho) (fun _ h => h.sameLater) p

/-- **When the metric is a recursion with a certainty equivalent, with waits by chance.**

* `p`: the numbers

The result: first over the humans exactly for `θ = η`; for both orders over the time of lives
exactly for `ξ = η = θ`. -/
theorem recursionWaits_iff (p : Exps) :
    (AxiomRecursionWaits (onFlow (humansTimeChance p)) ↔ p.θ = p.η) ∧
    (AxiomRecursionWaits (onFlow (timeChanceHumans p)) ↔ p.ξ = p.η ∧ p.θ = p.η) ∧
    (AxiomRecursionWaits (onFlow (timeHumansChance p)) ↔ p.ξ = p.η ∧ p.θ = p.η) :=
  iff_of_sameLater (A := fun L => AxiomRecursionWaits (onFlow L)) note_recursionWaits
    (fun {L L'} ⟨W, M, hM, hW, h⟩ hs => ⟨W, M, hM, hW, fun S F m s hm he => by
      have e : ∀ F : Flow S, onFlow L' S F m = onFlow L S F m := fun F =>
        funext fun v => hs S _ m (courses_ok F v) hm
      rw [e, e]
      exact h S F m s hm he⟩)
    (fun hL h => h.recursion.sameLater (timing_of hL).past) p

/-- **The metric of the published note**: with chance, and with numbers of humans, a common first
stay does not matter; situations in which two worlds agree do not matter; the ranking stays the same
over time, whatever may come next; and the metric is a recursion with a certainty equivalent, also
if the wait is a matter of chance. All this holds for all its numbers.

* `p`: the numbers `ξ`, `η`, `κ`, `r`

The result is the conjunction of the four axioms. -/
theorem noteLong_generalTimes (p : LongPar) :
    AxiomPrefixChance (noteLong p) ∧ AxiomTimesChance (noteLong p) ∧
    AxiomSameLaterChance (onFlow (noteLong p)) ∧ AxiomRecursionWaits (onFlow (noteLong p)) :=
  ⟨note_prefixChance p, note_timesChance p, note_sameLaterChance p, note_recursionWaits p⟩

end Pool

end SafeAgents

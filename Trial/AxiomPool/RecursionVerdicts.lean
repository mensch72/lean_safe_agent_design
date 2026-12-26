import Trial.AxiomPool.Recursion

/-!
# The pool of axioms: courses of events with chance, verdicts (trial, for review)

This file proves the table of `Recursion.lean`. The examples are three models of the same form
(`coinFlow`): for `θ ≠ η` one human and a coin (`chance_example`); for `ξ ≠ η` two humans without
chance, whose powers are exchanged (`not_sameLater_lives`); and for `ξ ≠ η` in the metric of the
published note and in `timeHumansChance` two humans with a common or with different fates
(`note_cut_only`, `thc_cut_only`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births Relation

namespace Pool

variable {S T H : Type} {L : LongMetric} {K : FlowMetric}

/-! ### One human and a coin -/

/-- **One human, for `θ ≠ η`**: two futures that are equal at the second situation, one with a coin
and one without, are not equal at the first.

* `h`: `p.θ ≠ p.η`
* `p`: the numbers; `h`: `θ ≠ η`

The result: the time and the life of such an example in `coinFlow`. -/
theorem chance_example (p : Exps) (h : p.θ ≠ p.η) : ∃ (d : ℝ) (hd : 0 ≤ d) (x : Spot → ℝ),
    ownPower p ((coinFlow d hd true).courses .mid) x =
      ownPower p ((coinFlow d hd false).courses .mid) x ∧
    ownPower p ((coinFlow d hd true).courses .start) x ≠
      ownPower p ((coinFlow d hd false).courses .start) x := by
  obtain ⟨d, hd, e⟩ := exists_disc p.r_pos (w := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨q, hqd⟩ : ∃ q, q = p.θ / p.η := ⟨_, rfl⟩
  have hq : q ≠ 1 := fun h' => h ((div_eq_one_iff_eq p.η_pos.ne').1 (hqd.symm.trans h'))
  have q0 : 0 < q := hqd ▸ div_pos p.θ_pos p.η_pos
  obtain ⟨c, hc, hne⟩ := shift_mean_ne q0 hq one_pos two_pos (by norm_num)
  obtain ⟨t, ht⟩ : ∃ t, t = (((1 : ℝ) ^ q + 2 ^ q) / 2) ^ (1 / q) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have tq : t ^ q = (1 ^ q + 2 ^ q) / 2 := by
    rw [ht, ← Real.rpow_mul (by positivity), one_div_mul_cancel q0.ne', Real.rpow_one]
  have hκ := p.κ_pos
  let x : Spot → ℝ := fun s => match s with
    | .start => levelL p.η c
    | .mid => levelL p.η t
    | .fin b => levelL p.η (bif b then 1 else 2)
  have x1 : lowOf p.η (x .start) = c := lowOf_levelL p.η_pos.ne' hc
  have x2 : lowOf p.η (x .mid) = t := lowOf_levelL p.η_pos.ne' t0
  have x3 : lowOf p.η (x (.fin true)) = 1 := lowOf_levelL p.η_pos.ne' one_pos
  have x4 : lowOf p.η (x (.fin false)) = 2 := lowOf_levelL p.η_pos.ne' two_pos
  have T := coin_totals (κ := p.κ) e fun s => lowOf p.η (x s)
  refine ⟨d, hd.le, x, lowOf_inj p.θ_pos.ne' ?_, fun h' => hne ?_⟩
  · rw [low_own p (courses_ok _ _), low_own p (courses_ok _ _), coin_mid, coin_mid_sure, expect_mix,
      Meas.expect_pure, Meas.expect_pure, Meas.expect_pure, (T true).2.2.2, (T false).2.2.2,
      (T true).2.2.1, x2, x3, x4, ← hqd, Real.mul_rpow hκ.le t0.le, tq,
      Real.mul_rpow hκ.le zero_le_one, Real.mul_rpow hκ.le zero_le_two]
    ring
  · have h1 := congrArg (lowOf p.θ) h'
    rw [low_own p (courses_ok _ _), low_own p (courses_ok _ _), coin_start, coin_start, coin_mid,
      coin_mid_sure, map_mix, map_sure, map_sure, map_sure, expect_mix, Meas.expect_pure,
      Meas.expect_pure, Meas.expect_pure, (T true).2.1, (T false).2.1, (T true).1, x1, x2, x3, x4,
      ← hqd, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)] at h1
    have k0 : 0 < (p.κ / 2) ^ q := by positivity
    have h2 : (p.κ / 2) ^ q * ((c + 1) ^ q + (c + 2) ^ q - 2 * (c + t) ^ q) = 0 := by
      linear_combination 2 * h1
    rw [← ht]
    linarith [(mul_eq_zero.1 h2).resolve_left k0.ne']

/-- a metric that is the own long-term power for one human fails two axioms for `θ ≠ η`.

* `L`: a long-term power metric (implicit)
* `h`: `p.θ ≠ p.η`
* `p`: the numbers; `h`: `θ ≠ η`
* `h1`: the metric for one human

The result: `AxiomSameLater` and `AxiomCutHumans` are false. -/
theorem not_of_chance (p : Exps) (h : p.θ ≠ p.η) (h1 : ∀ (S : Type) (μ : Prospect S) (x : S → ℝ),
    L S μ {(1, x)} = ownPower p μ x) :
    ¬ AxiomSameLater (onFlow L) ∧ ¬ AxiomCutHumans (onFlow L) := by
  obtain ⟨d, hd, x, e, hne⟩ := chance_example p h
  have k : ∀ (σ : Bool) (s : Spot), onFlow L Spot (coinFlow d hd σ) (players (fun _ : Unit => 1)
      fun _ => x) s = ownPower p ((coinFlow d hd σ).courses s) x := fun σ s => h1 _ _ x
  refine ⟨fun hL => hne ?_, fun hL => hne ?_⟩
  · have a := fun σ τ => hL Spot Unit (coinFlow d hd σ) (coinFlow d hd τ) (fun _ => 1) (fun _ => x)
      (fun _ => x) d .start .mid (fun _ => one_pos) (fun h => h) (fun h => h) rfl rfl fun _ => rfl
    simp only [k] at a
    exact le_antisymm ((a true false).2 e.le) ((a false true).2 e.ge)
  · have a := hL Spot Unit (coinFlow d hd true) (coinFlow d hd false) (fun _ => 1) (fun _ => x)
      (fun _ => x) (· = .start) (fun _ => one_pos) (fun s hs => by subst hs; exact
        ⟨Iff.rfl, rfl, fun _ => rfl⟩) (fun s hs _ a ha _ _ => by
          subst hs
          rw [eq_of_mem_support_pure (show a ∈ (Meas.pure (d, Spot.mid)).support from ha)]
          exact (h1 _ _ x).trans (e.trans (h1 _ _ x).symm)) .start rfl
    simpa only [k] using a

/-! ### Two humans whose powers are exchanged -/

/-- **Without chance both orders over the time of lives fail to keep the ranking for `ξ ≠ η`.**

* `L`: a long-term power metric (implicit)
* `h`: `p.ξ ≠ p.η`
* `p`: the numbers; `h`: `ξ ≠ η`
* `hs`: on a sure course the metric is the step over the humans of the step over time

The result: `AxiomSameLater` is false. -/
theorem not_sameLater_lives (p : Exps) (h : p.ξ ≠ p.η) (hs : ∀ (S : Type) (c : Course S)
    (m : Population (S → ℝ)), L S (Meas.pure c) m =
      overHumans p.ξ (m.map fun q => (q.1, overTime p.η p.r p.κ q.2 c))) :
    ¬ AxiomSameLater (onFlow L) := fun hL => by
  obtain ⟨d, hd, e⟩ := exists_disc p.r_pos (w := 1 / 2) (by norm_num) (by norm_num)
  have low : ∀ (c : Course Spot) (x : Bool → Spot → ℝ), c.Ok →
      lowOf p.ξ (L Spot (Meas.pure c) (players (fun _ => 1) x)) =
        (c.total p.r p.κ fun s => lowOf p.η (x true s)) ^ (p.ξ / p.η) +
        (c.total p.r p.κ fun s => lowOf p.η (x false s)) ^ (p.ξ / p.η) := fun c x hc => by
    rw [hs]
    show lowOf p.ξ (overHumans p.ξ {(1, overTime p.η p.r p.κ (x true) c),
      (1, overTime p.η p.r p.κ (x false) c)}) = _
    rw [lowOf_overHumans p.ξ_pos.ne' (pair_peopled one_pos one_pos _ _), low_pair, one_mul, one_mul,
      overTime, overTime, lowOf_levelL_rpow _ _ (time_pos p _ hc),
      lowOf_levelL_rpow _ _ (time_pos p _ hc)]
  let l : ℝ → ℝ → Spot → ℝ := fun a b s => match s with
    | .start => levelL p.η a
    | _ => levelL p.η b
  have l1 : ∀ a b, 0 < a → lowOf p.η (l a b .start) = a := fun a b ha => lowOf_levelL p.η_pos.ne' ha
  have l2 : ∀ a b, 0 < b → lowOf p.η (l a b .mid) = b := fun a b hb => lowOf_levelL p.η_pos.ne' hb
  let x : Bool → Spot → ℝ := fun h => bif h then l 2 1 else l 1 2
  let y : Bool → Spot → ℝ := fun h => bif h then l 2 2 else l 1 1
  have T := fun z : Spot → ℝ => coin_totals (κ := p.κ) e (fun s => lowOf p.η (z s)) true
  have ok0 : (Course.stay Spot.mid).Ok := trivial
  have e1 : onFlow L Spot (coinFlow d hd.le false) (players (fun _ => 1) x) .mid =
      onFlow L Spot (coinFlow d hd.le false) (players (fun _ => 1) y) .mid := by
    refine lowOf_inj p.ξ_pos.ne' ?_
    rw [onFlow, onFlow, coin_mid_sure, low _ x ok0, low _ y ok0, (T _).2.2.1, (T _).2.2.1,
      (T _).2.2.1, (T _).2.2.1]
    simp only [x, y, Bool.cond_true, Bool.cond_false, l2 _ _ one_pos, l2 _ _ two_pos]
    ring
  have a := fun x y (h : ∀ i : Bool, x i Spot.start = y i Spot.start) =>
    hL Spot Bool (coinFlow d hd.le false) (coinFlow d hd.le false) (fun _ => 1) x y d .start .mid
      (fun _ => one_pos) (fun h => h) (fun h => h) rfl rfl h
  have e2 := le_antisymm ((a x y fun i => by cases i <;> rfl).2 e1.le)
    ((a y x fun i => by cases i <;> rfl).2 e1.ge)
  have ok : (Course.move d Spot.start (.stay .mid)).Ok := ⟨hd.le, trivial⟩
  have e3 := congrArg (lowOf p.ξ) e2
  have hκ := p.κ_pos
  rw [onFlow, onFlow, coin_start, coin_mid_sure, map_sure, low _ x ok, low _ y ok, (T _).1, (T _).1,
    (T _).1, (T _).1] at e3
  simp only [x, y, Bool.cond_true, Bool.cond_false, l1 _ _ one_pos, l1 _ _ two_pos, l2 _ _ one_pos,
    l2 _ _ two_pos] at e3
  refine pow_mean_ne (div_pos p.ξ_pos p.η_pos)
    (fun h' => h ((div_eq_one_iff_eq p.η_pos.ne').1 h')) (a := p.κ / 2 * (2 + 2))
    (b := p.κ / 2 * (1 + 1)) (by positivity) (by positivity) (fun h' => by linarith) ?_
  rw [← e3, show (p.κ / 2 * (2 + 2) + p.κ / 2 * (1 + 1)) / 2 = p.κ / 2 * (2 + 1) by ring,
    show p.κ / 2 * (1 + 2) = p.κ / 2 * (2 + 1) by ring]
  ring

/-- first over time, then over chance, then over the humans, on a sure course.

* `S`: the situations (implicit)
* `p`, `c`, `m`: the numbers, the course and the population

The result is the step over the humans of the step over time. -/
theorem tch_pure (p : Exps) (c : Course S) (m : Population (S → ℝ)) :
    timeChanceHumans p S (Meas.pure c) m =
      overHumans p.ξ (m.map fun q => (q.1, overTime p.η p.r p.κ q.2 c)) := by
  rw [timeChanceHumans]
  simp only [overChance_sure p.θ_pos.ne']

/-! ### The ranking stays, and recursions: when -/

/-- **First over the humans, then over time, then over chance keeps the ranking over time, and is a
recursion with a certainty equivalent, exactly if `θ = η`.**

* `p`: the numbers

The result is the two equivalences. -/
theorem htc_sameLater_iff (p : Exps) :
    (AxiomSameLater (onFlow (humansTimeChance p)) ↔ p.θ = p.η) ∧
    (AxiomRecursion (onFlow (humansTimeChance p)) ↔ p.θ = p.η) := by
  have a : AxiomSameLater (onFlow (humansTimeChance p)) → p.θ = p.η := fun h =>
    by_contra fun h' => (not_of_chance p h' fun _ => single_htc p).1 h
  exact ⟨⟨a, fun h => htc_eq_note h ▸ note_sameLater p.long⟩,
    ⟨fun h => a (h.sameLater (timing_past p).1.2), fun h => htc_eq_note h ▸ note_recursion p.long⟩⟩

/-- **First over time, then over chance, then over the humans keeps the ranking over time, and is a
recursion with a certainty equivalent, exactly if all three exponents agree.**

* `p`: the numbers

The result is the two equivalences. -/
theorem tch_sameLater_iff (p : Exps) :
    (AxiomSameLater (onFlow (timeChanceHumans p)) ↔ p.ξ = p.η ∧ p.θ = p.η) ∧
    (AxiomRecursion (onFlow (timeChanceHumans p)) ↔ p.ξ = p.η ∧ p.θ = p.η) := by
  have a : AxiomSameLater (onFlow (timeChanceHumans p)) → p.ξ = p.η ∧ p.θ = p.η := fun h =>
    ⟨by_contra fun h' => not_sameLater_lives p h' (fun _ => tch_pure p) h,
      by_contra fun h' => (not_of_chance p h' fun _ => single_tch p).1 h⟩
  have b : p.ξ = p.η ∧ p.θ = p.η → AxiomRecursion (onFlow (timeChanceHumans p)) := fun h =>
    recursion_congr p.long fun _ _ _ hμ hm => (linear_agree h.1 h.2 hμ hm).1
  exact ⟨⟨a, fun h => (b h).sameLater (timing_past p).2.1.2⟩,
    ⟨fun h => a (h.sameLater (timing_past p).2.1.2), b⟩⟩

/-- **First over time, then over the humans, then over chance keeps the ranking over time, and is a
recursion with a certainty equivalent, exactly if all three exponents agree.**

* `p`: the numbers

The result is the two equivalences. -/
theorem thc_sameLater_iff (p : Exps) :
    (AxiomSameLater (onFlow (timeHumansChance p)) ↔ p.ξ = p.η ∧ p.θ = p.η) ∧
    (AxiomRecursion (onFlow (timeHumansChance p)) ↔ p.ξ = p.η ∧ p.θ = p.η) := by
  have a : AxiomSameLater (onFlow (timeHumansChance p)) → p.ξ = p.η ∧ p.θ = p.η := fun h =>
    ⟨by_contra fun h' => not_sameLater_lives p h' (fun _ => thc_pure p) h,
      by_contra fun h' => (not_of_chance p h' fun _ => single_thc p).1 h⟩
  have b : p.ξ = p.η ∧ p.θ = p.η → AxiomRecursion (onFlow (timeHumansChance p)) := fun h =>
    recursion_congr p.long fun _ _ _ hμ hm => (linear_agree h.1 h.2 hμ hm).2
  exact ⟨⟨a, fun h => (b h).sameLater (timing_past p).2.2.2⟩,
    ⟨fun h => a (h.sameLater (timing_past p).2.2.2), b⟩⟩

/-! ### Cuts with one value per human -/

/-- **First over time, then over chance, then over the humans: one value per human suffices at a cut
exactly if `θ = η`**, for every `ξ`.

* `p`: the numbers

The result is the equivalence. -/
theorem tch_cut_iff (p : Exps) : AxiomCutHumans (onFlow (timeChanceHumans p)) ↔ p.θ = p.η := by
  refine ⟨fun h => by_contra fun h' => (not_of_chance p h' fun _ => single_tch p).2 h, fun hp => ?_⟩
  intro S H _ _ F F' ω x x' A _ hA hC s hs
  have own : ∀ h, ownPower p (F.courses s) (x h) = ownPower p (F'.courses s) (x' h) := fun h => by
    refine lowOf_inj p.η_pos.ne' ?_
    rw [low_own_flow hp, low_own_flow hp]
    refine longLow_cut p.long (A := A) (fun s hs => ⟨(hA s hs).1, (hA s hs).2.1, by
      rw [(hA s hs).2.2 h]⟩) (fun s hs he a ha hb => ?_) s hs
    have := hC s hs he a ha hb h
    rw [onFlow, onFlow, single_tch, single_tch] at this
    rw [← low_own_flow hp, ← low_own_flow hp, this]
  refine congrArg (overHumans p.ξ) ?_
  rw [players, players, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun h _ => congrArg (Prod.mk (ω h)) (own h)

/-- a metric that agrees with one that needs one value per human at a cut needs no more.

* `L`: a long-term power metric (implicit)
* `h'`: `Pool.AxiomCutHumans (Pool.onFlow L')`
* `L'`: the other metric (implicit), `h'`: it meets the axiom
* `h`: the two agree on prospects and on populations with somebody in them

The result is the axiom for `L`. -/
theorem cut_congr {L' : LongMetric} (h' : AxiomCutHumans (onFlow L')) (h : ∀ (S : Type)
    (μ : Prospect S) (m : Population (S → ℝ)), μ.Ok → Peopled m → L S μ m = L' S μ m) :
    AxiomCutHumans (onFlow L) := by
  have e : ∀ {S : Type} (F : Flow S) {m : Population (S → ℝ)} (s : S), Peopled m →
      onFlow L S F m s = onFlow L' S F m s := fun F _ s hm => h _ _ _ (courses_ok F s) hm
  intro S H _ _ F F' ω x x' A hω hA hC s hs
  rw [e F s (players_peopled hω x), e F' s (players_peopled hω x')]
  refine h' S H F F' ω x x' A hω hA (fun s hs he a ha hb h => ?_) s hs
  rw [← e F _ (one_peopled one_pos _), ← e F' _ (one_peopled one_pos _)]
  exact hC s hs he a ha hb h

/-- **For the metric of the published note one value per human suffices at a cut only if `ξ = η`.**
The example: two humans with a common fate, or with different fates, after the cut.

* `hL`: `Pool.AxiomCutHumans (Pool.onFlow (Pool.noteLong p))`
* `p`: the numbers; `hL`: the axiom

The result is `ξ = η`. -/
theorem note_cut_only (p : LongPar) (hL : AxiomCutHumans (onFlow (noteLong p))) : p.ξ = p.η := by
  let f : (Bool → ℝ) → Spot → ℝ := fun w s => match s with
    | .fin b => w b
    | _ => 0
  let x : Bool → Spot → ℝ := fun h => f (bif h then headTail 0 1 else headTail 1 0)
  let y : Bool → Spot → ℝ := fun _ => f (headTail 0 1)
  obtain ⟨d, hd, e⟩ := exists_disc p.r_pos (w := 1 / 2) (by norm_num) (by norm_num)
  let F := coinFlow d hd.le true
  have own : ∀ h, onFlow (noteLong p) Spot F {(1, x h)} .mid =
      onFlow (noteLong p) Spot F {(1, y h)} .mid := fun h => by
    cases h
    · refine (single_htc (noteExps p) _ _).trans (Eq.trans (lowOf_inj p.η_pos.ne' ?_)
        (single_htc (noteExps p) _ _).symm)
      have T := fun z : Spot → ℝ => coin_totals (κ := p.κ) e fun s => lowOf p.η (z s)
      refine (low_own (noteExps p) (courses_ok F _) _).trans (Eq.trans ?_
        (low_own (noteExps p) (courses_ok F _) _).symm)
      rw [show F.courses .mid = _ from coin_mid hd.le, expect_mix, expect_mix, Meas.expect_pure,
        Meas.expect_pure, Meas.expect_pure, Meas.expect_pure]
      simp only [noteExps, (T _ _).2.2.2, x, y, f, headTail, Bool.cond_true, Bool.cond_false]
      ring
    · rfl
  have a := hL Spot Bool F F (fun _ => 1) x y (· = .start) (fun _ => one_pos) (fun s hs => by
    subst hs; exact ⟨Iff.rfl, rfl, fun i => by cases i <;> rfl⟩) (fun s hs _ a ha _ h => by
      subst hs
      rw [eq_of_mem_support_pure (show a ∈ (Meas.pure (d, Spot.mid)).support from ha)]
      exact own h) .start rfl
  have b := fun x y (h : ∀ i : Bool, x i Spot.start = y i Spot.start) =>
    note_sameLater p Spot Bool F F (fun _ => 1) x y d .start .mid (fun _ => one_pos) (fun h => h)
      (fun h => h) rfl rfl h
  have c := le_antisymm ((b x y fun i => by cases i <;> rfl).1 a.le)
    ((b y x fun i => by cases i <;> rfl).1 a.ge)
  have c' := congrArg (lowOf p.η) c
  have T := fun z : Spot → ℝ => coin_totals (κ := p.κ) e z
  rw [onFlow, onFlow, low_note p (courses_ok F _) (players_peopled (fun _ => one_pos) _),
    low_note p (courses_ok F _) (players_peopled (fun _ => one_pos) _),
    show F.courses .mid = _ from coin_mid hd.le, expect_mix, expect_mix, Meas.expect_pure,
    Meas.expect_pure, Meas.expect_pure, Meas.expect_pure, (T _ _).2.2.2, (T _ _).2.2.2,
    (T _ _).2.2.2, (T _ _).2.2.2] at c'
  simp only [low_players, Fintype.sum_bool, one_mul, x, y, f, headTail, Bool.cond_true,
    Bool.cond_false] at c'
  have hA := lowOf_pos p.ξ 0
  have hB := lowOf_pos p.ξ 1
  have hne : lowOf p.ξ 0 ≠ lowOf p.ξ 1 := fun h' => zero_ne_one (lowOf_inj p.ξ_pos.ne' h')
  generalize lowOf p.ξ 0 = A at *
  generalize lowOf p.ξ 1 = B at *
  by_contra h
  refine pow_mean_ne (div_pos p.η_pos p.ξ_pos)
    (fun h' => h ((div_eq_one_iff_eq p.ξ_pos.ne').1 h').symm) (a := A + A) (b := B + B)
    (by positivity) (by positivity) (fun h' => hne (by linarith)) ?_
  rw [show (A + A + (B + B)) / 2 = A + B by ring]
  rw [add_comm B A] at c'
  refine mul_left_cancel₀ p.κ_pos.ne' ?_
  linear_combination 2 * c'

/-- **For the metric of the published note one value per human suffices at a cut exactly if
`ξ = η`.**

* `p`: the numbers

The result is the equivalence. -/
theorem note_cut_iff (p : LongPar) : AxiomCutHumans (onFlow (noteLong p)) ↔ p.ξ = p.η :=
  ⟨note_cut_only p, fun h => cut_congr ((tch_cut_iff (noteExps p)).2 rfl) fun _ _ _ hμ hm =>
    (htc_eq_thc (p := noteExps p) h hμ hm).trans (tch_eq_thc (p := noteExps p) h hμ hm).symm⟩

/-- **First over the humans, then over time, then over chance: one value per human suffices at a cut
exactly if all three exponents agree.**

* `p`: the numbers

The result is the equivalence. -/
theorem htc_cut_iff (p : Exps) :
    AxiomCutHumans (onFlow (humansTimeChance p)) ↔ p.ξ = p.η ∧ p.θ = p.η := by
  refine ⟨fun h => ?_, fun h => htc_eq_note h.2 ▸ (note_cut_iff p.long).2 h.1⟩
  have h' : p.θ = p.η := by_contra fun h' => (not_of_chance p h' fun _ => single_htc p).2 h
  exact ⟨(note_cut_iff p.long).1 (htc_eq_note h' ▸ h), h'⟩

/-- **First over time, then over the humans, then over chance: one value per human suffices at a cut
only if all three exponents agree.** The examples: one human and a coin, for `θ ≠ η`; two humans
with a common fate or with different fates after the cut, for `ξ ≠ η`.

* `hL`: `Pool.AxiomCutHumans (Pool.onFlow (Pool.timeHumansChance p))`
* `p`: the numbers; `hL`: the axiom

The result is `ξ = η` and `θ = η`. -/
theorem thc_cut_only (p : Exps) (hL : AxiomCutHumans (onFlow (timeHumansChance p))) :
    p.ξ = p.η ∧ p.θ = p.η := by
  have hp : p.θ = p.η := by_contra fun h' => (not_of_chance p h' fun _ => single_thc p).2 hL
  refine ⟨by_contra fun hne => ?_, hp⟩
  let f : (Bool → ℝ) → Spot → ℝ := fun w s => match s with
    | .fin b => w b
    | _ => 0
  let x : Bool → Spot → ℝ := fun h => f (bif h then headTail 0 1 else headTail 1 0)
  let y : Bool → Spot → ℝ := fun _ => f (headTail 0 1)
  obtain ⟨d, hd, e⟩ := exists_disc p.r_pos (w := 1 / 2) (by norm_num) (by norm_num)
  let F := coinFlow d hd.le true
  have T := fun z : Spot → ℝ => coin_totals (κ := p.κ) e fun s => lowOf p.η (z s)
  have own : ∀ h, onFlow (timeHumansChance p) Spot F {(1, x h)} .mid =
      onFlow (timeHumansChance p) Spot F {(1, y h)} .mid := fun h => by
    cases h
    · refine (single_thc p _ _).trans (Eq.trans (lowOf_inj p.θ_pos.ne' ?_)
        (single_thc p _ _).symm)
      rw [low_own p (courses_ok F _), low_own p (courses_ok F _),
        show F.courses .mid = _ from coin_mid hd.le, expect_mix, expect_mix, Meas.expect_pure,
        Meas.expect_pure, Meas.expect_pure, Meas.expect_pure]
      simp only [(T _ _).2.2.2, x, y, f, headTail, Bool.cond_true, Bool.cond_false]
      ring
    · rfl
  have a := hL Spot Bool F F (fun _ => 1) x y (· = .start) (fun _ => one_pos) (fun s hs => by
    subst hs; exact ⟨Iff.rfl, rfl, fun i => by cases i <;> rfl⟩) (fun s hs _ a ha _ h => by
      subst hs
      rw [eq_of_mem_support_pure (show a ∈ (Meas.pure (d, Spot.mid)).support from ha)]
      exact own h) .start rfl
  have step : ∀ (c : Course Spot) (z : Bool → Spot → ℝ), c.Ok →
      lowOf p.θ (overHumans p.ξ ((players (fun _ => (1 : ℝ)) z).map fun q =>
        (q.1, overTime p.η p.r p.κ q.2 c))) =
      ((c.total p.r p.κ fun s => lowOf p.η (z true s)) ^ (p.ξ / p.η) +
        (c.total p.r p.κ fun s => lowOf p.η (z false s)) ^ (p.ξ / p.η)) ^ (p.θ / p.ξ) :=
    fun c z hc => by
      show lowOf p.θ (overHumans p.ξ {(1, overTime p.η p.r p.κ (z true) c),
        (1, overTime p.η p.r p.κ (z false) c)}) = _
      have hP := pair_peopled one_pos one_pos (overTime p.η p.r p.κ (z true) c)
        (overTime p.η p.r p.κ (z false) c)
      rw [overHumans, aggOf, lowOf_levelL_rpow _ _ (aggLow_pos p.ξ hP.ne hP.pos), low_pair, one_mul,
        one_mul, overTime, overTime, lowOf_levelL_rpow _ _ (time_pos p _ hc),
        lowOf_levelL_rpow _ _ (time_pos p _ hc)]
  have ok : ∀ b, (Course.move d Spot.start (.move 0 .mid (.stay (.fin b)))).Ok :=
    fun _ => ⟨hd.le, le_rfl, trivial⟩
  have a' := congrArg (lowOf p.θ) a
  rw [onFlow, onFlow, timeHumansChance, timeHumansChance,
    lowOf_overChance p.θ_pos.ne' (courses_ok F _).prob,
    lowOf_overChance p.θ_pos.ne' (courses_ok F _).prob,
    show F.courses .start = _ from coin_start hd.le true, coin_mid, map_mix, map_sure, map_sure,
    expect_mix, expect_mix, Meas.expect_pure, Meas.expect_pure, Meas.expect_pure, Meas.expect_pure,
    step _ _ (ok _), step _ _ (ok _), step _ _ (ok _), step _ _ (ok _)] at a'
  simp only [(T _ _).2.1, x, y, f, headTail, Bool.cond_true, Bool.cond_false] at a'
  have hκ := p.κ_pos
  have g0 := lowOf_pos p.η 0
  have g1 := lowOf_pos p.η 1
  have hG : 0 < p.κ / 2 * (lowOf p.η 0 + lowOf p.η 0) := by positivity
  have hH : 0 < p.κ / 2 * (lowOf p.η 0 + lowOf p.η 1) := by positivity
  have hGH : p.κ / 2 * (lowOf p.η 0 + lowOf p.η 0) ≠ p.κ / 2 * (lowOf p.η 0 + lowOf p.η 1) :=
    fun h' => zero_ne_one (lowOf_inj p.η_pos.ne'
      (add_left_cancel (mul_left_cancel₀ (half_pos hκ).ne' h')))
  have q0 : 0 < p.ξ / p.η := div_pos p.ξ_pos p.η_pos
  rw [show p.θ / p.ξ = (p.ξ / p.η)⁻¹ by rw [hp, inv_div]] at a'
  have hq : p.ξ / p.η ≠ 1 := fun h' => hne ((div_eq_one_iff_eq p.η_pos.ne').1 h')
  generalize p.κ / 2 * (lowOf p.η 0 + lowOf p.η 0) = G at *
  generalize p.κ / 2 * (lowOf p.η 0 + lowOf p.η 1) = B at *
  generalize p.ξ / p.η = q at *
  have pw : ∀ z : ℝ, 0 < z → (z ^ q + z ^ q) ^ q⁻¹ = 2 ^ q⁻¹ * z := fun z hz => by
    rw [← two_mul, Real.mul_rpow two_pos.le (Real.rpow_pos_of_pos hz _).le,
      Real.rpow_rpow_inv hz.le q0.ne']
  rw [add_comm (B ^ q) (G ^ q), pw G hG, pw B hH] at a'
  have k : (G ^ q + B ^ q) ^ q⁻¹ = 2 ^ q⁻¹ * ((G + B) / 2) := by linear_combination a'
  have k' := congrArg (fun z : ℝ => z ^ q) k
  beta_reduce at k'
  rw [Real.rpow_inv_rpow (add_pos (Real.rpow_pos_of_pos hG _) (Real.rpow_pos_of_pos hH _)).le
    q0.ne', Real.mul_rpow (Real.rpow_pos_of_pos two_pos _).le (by positivity),
    Real.rpow_inv_rpow two_pos.le q0.ne'] at k'
  exact pow_mean_ne q0 hq hG hH hGH k'.symm

/-- **First over time, then over the humans, then over chance: one value per human suffices at a cut
exactly if all three exponents agree.**

* `p`: the numbers

The result is the equivalence. -/
theorem thc_cut_iff (p : Exps) :
    AxiomCutHumans (onFlow (timeHumansChance p)) ↔ p.ξ = p.η ∧ p.θ = p.η :=
  ⟨thc_cut_only p, fun h => cut_congr ((note_cut_iff p.long).2 h.1) fun _ _ _ hμ hm =>
    (linear_agree h.1 h.2 hμ hm).2⟩

end Pool

end SafeAgents

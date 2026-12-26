import Trial.AxiomPool.AcrossHumans
import Trial.AxiomPool.TransfersLives
import Trial.AxiomPool.OverTime
import Trial.Power.BirthsMoment

/-!
# The pool of axioms in general: whole lives with chance (trial, for review)

Four axioms of this folder on several humans were stated for worlds without chance, or for one
moment. Here they are stated for every prospect, with numbers of humans. The old ones follow;
`AxiomWeakPast` does so for metrics that read the situations only through the lives
(`ReadsStreams`), as the three orders do.

* `AxiomTransferLivesChance`: own long-term power is taken from `a` humans and given to `b` humans
  who have less of it, in whatever situations and on whatever courses the powers change;
  `a δa = b δb`. Without chance it is `AxiomTransferLives`.
* `AxiomWeakPastChance`: **who had less before does not count for less later.** Without chance, with
  one past and one later stay, it is `AxiomWeakPast`.
* `AxiomCrossNotBetterChance`: from equal lives, to take the later power of others is not better
  than to give up as much of one's own. Without chance it is `AxiomCrossNotBetter`. It follows from
  `AxiomWeakPastChance`, for every metric.
* `AxiomExistenceLives`: humans whose lives are the same in two versions of a world do not matter
  for the comparison: neither what lives they have nor whether they exist. It implies
  `AxiomUnconcerned` and, for one moment, `AxiomExistence`.

**Verdicts** (`note`: the metric of the published note, `humansTimeChance` with `θ = η`):

| | `note` | `humansTimeChance` | `timeHumansChance` | `timeChanceHumans` |
|---|---|---|---|---|
| `AxiomTransferLivesChance` | iff `ξ = η` | iff `ξ = η = θ` | iff `ξ = θ` | holds |
| `AxiomWeakPastChance` | holds, equal | holds, equal | iff `η ≤ ξ` | holds if `η ≤ θ ≤ ξ` |
| `AxiomCrossNotBetterChance` | holds, equal | holds, equal | iff `η ≤ ξ` | holds if `η ≤ θ ≤ ξ` |
| `AxiomExistenceLives` | iff `ξ = η` | iff `ξ = η = θ` | iff `ξ = θ` | holds |

With chance the exponent `θ` matters: on sure courses `timeHumansChance` adds up over the humans
last, so there it meets the first (`LivesSure.transferLives`) and the last axiom [by hand] for all
numbers; with chance it meets them only for `ξ = θ`. For `timeChanceHumans` the two axioms in the
middle need `η ≤ ξ` in any case; whether they need `η ≤ θ ≤ ξ` is not proved here.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: the four axioms and `momentOf`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births

namespace Pool

variable {S : Type} {L : LongMetric}

/-! ### Transfers of own long-term power -/

/-- **A transfer of own long-term power from humans with more to humans with less raises the
metric**, also with chance, whichever situations and courses it touches.

* `L`: the metric; it also says what a human's own long-term power is (`alone`)

The result is a proposition: for every prospect, groups of `a` and `b` humans with the lives `x`
and `y`, new lives `x'` and `y'`, amounts `δa`, `δb` with `a δa = b δb`, and others `m`: if the own
long-term power falls by `δa` in the first group and rises by `δb` in the second, and the first is
not below the second afterwards, the value rises. It excludes `humansTimeChance` unless
`ξ = η = θ`. -/
def AxiomTransferLivesChance (L : LongMetric) : Prop :=
  ∀ (S : Type) (μ : Prospect S) (a b δa δb : ℝ) (x x' y y' : S → ℝ) (m : Population (S → ℝ)),
    μ.Ok → 0 < a → 0 < b → 0 < δa → 0 < δb → a * δa = b * δb → PosNumbers m →
    alone L μ x' = alone L μ x - δa → alone L μ y' = alone L μ y + δb →
    alone L μ y + δb ≤ alone L μ x - δa →
      L S μ ((a, x) ::ₘ (b, y) ::ₘ m) < L S μ ((a, x') ::ₘ (b, y') ::ₘ m)

/-- the axiom with chance implies the one without.

* `h`: `Pool.AxiomTransferLivesChance L`
* `L`: the metric (implicit), `h`: the axiom with chance

The result is `AxiomTransferLives L`. -/
theorem AxiomTransferLivesChance.sure (h : AxiomTransferLivesChance L) : AxiomTransferLives L :=
  fun S _ a b δa δb x x' y y' m hc => h S _ a b δa δb x x' y y' m (pure_ok hc)

/-- a metric that agrees with one that has the axiom has it.

* `L`, `L'`: the metrics (implicit)
* `h`: the axiom for `L`
* `hs`: `L'` agrees with `L`

The result is the axiom for `L'`. -/
theorem AxiomTransferLivesChance.same {L' : LongMetric} (h : AxiomTransferLivesChance L)
    (hs : Same L' L) : AxiomTransferLivesChance L' :=
  fun S μ a b δa δb x x' y y' m hμ ha hb hδa hδb e hm h1 h2 h3 => by
    rw [hs.alone hμ, hs.alone hμ] at h1 h2 h3
    rw [hs S μ _ hμ (peopled_cons ha x (peopled_cons hb y hm).pos),
      hs S μ _ hμ (peopled_cons ha x' (peopled_cons hb y' hm).pos)]
    exact h S μ a b δa δb x x' y y' m hμ ha hb hδa hδb e hm h1 h2 h3

/-- **First over the time of each life, then over chance, then over the humans: transfers of own
long-term power raise the value**, for all numbers of the family.

* `p`: the numbers

The result is the axiom. -/
theorem tch_transferLivesChance (p : Exps) : AxiomTransferLivesChance (timeChanceHumans p) :=
  fun S μ a b δa δb x x' y y' m _ ha hb hδa hδb e hm h1 h2 h3 => by
    simp only [alone, single_tch] at h1 h2 h3
    have hP := fun u v : S → ℝ => (peopled_cons ha u (peopled_cons hb v hm).pos).map
      fun z => ownPower p μ z
    refine (overHumans_lt p.ξ_pos (hP x y) (hP x' y')).2 ?_
    simp only [Multiset.map_cons, aggLow_cons]
    rw [← add_assoc, ← add_assoc, add_lt_add_iff_right, h1, h2]
    exact transfer_lt p.ξ_pos ha hb hδa hδb e h3

/-- a common shift of all lives passes through a metric that is by moments.

* `hm`: `Pool.Peopled m`
* `L`, `ξ`, `ζ`, `μ`: the metric, the exponents and the world (implicit)
* `h`: the metric is by moments there
* `hξ`, `hζ`: the exponents are positive
* `m`: the population (implicit), `hm`: somebody is there, with positive numbers
* `t`: the shift

The result: the value is shifted by `t`. -/
theorem ByMoments.shift {ξ ζ : ℝ} {μ : Prospect Bool} (h : ByMoments L ξ ζ μ) (hξ : 0 < ξ)
    (hζ : 0 < ζ) {m : Population (Bool → ℝ)} (hm : Peopled m) (t : ℝ) :
    L Bool μ (m.map fun q => (q.1, fun s => q.2 s + t)) = L Bool μ m + t := by
  obtain ⟨k, -, hk⟩ := h
  have e : ∀ s, aggLow ξ (profile (m.map fun q => (q.1, fun s => q.2 s + t)) s) =
      lowOf ξ t * aggLow ξ (profile m s) := fun s => by
    rw [← aggLow_raise, raise, profile, profile, Multiset.map_map, Multiset.map_map]
    rfl
  have hZ : ∀ s, 0 ≤ aggLow ξ (profile m s) := fun s => (aggLow_pos ξ (hm.at s).ne (hm.at s).pos).le
  refine lowOf_inj hζ.ne' ?_
  rw [hk _ (hm.map fun (x : Bool → ℝ) s => x s + t), lowOf_add, hk _ hm, e, e,
    Real.mul_rpow (lowOf_pos _ _).le (hZ _), Real.mul_rpow (lowOf_pos _ _).le (hZ _),
    lowOf_rpow hξ.ne']
  ring

/-- **By moments, transfers of own long-term power raise the value only if the two exponents
agree.** For, let two humans have the lives `(0, 1)` and `(1, 0)`, which have the same own long-term
power. If the first life beside a life `x` were better than the second beside `x`, a small transfer
from the slightly raised first life to `x` could be made in such a way that the first life becomes
the second, and it would lower the value. So mirrored lives count as equal ones (`eq_of_mirror`).

* `L`, `ξ`, `ζ`, `μ`: the metric, the exponents and the world (implicit)
* `hA`: the axiom
* `h`: the metric is by moments in this world
* `hμ`: the world is a probability law without negative times
* `hξ`, `hζ`: the exponents are positive

The result is `ξ = ζ`. -/
theorem AxiomTransferLivesChance.eq_of_byMoments {ξ ζ : ℝ} {μ : Prospect Bool}
    (hA : AxiomTransferLivesChance L) (h : ByMoments L ξ ζ μ) (hμ : μ.Ok) (hξ : 0 < ξ)
    (hζ : 0 < ζ) : ξ = ζ := by
  have h1 := fun x : Bool → ℝ => peopled_cons (one_pos : (0 : ℝ) < 1) x posNumbers_zero
  have hP := fun x y : Bool → ℝ => peopled_cons (one_pos : (0 : ℝ) < 1) x (h1 y).pos
  have own : ∀ (u : Bool → ℝ) (t : ℝ), alone L μ (fun s => u s + t) = alone L μ u + t :=
    fun u t => h.shift hξ hζ (h1 u) t
  have both : ∀ (u v : Bool → ℝ) (t : ℝ), L Bool μ ((1, fun s => u s + t) ::ₘ
      (1, fun s => v s + t) ::ₘ 0) = L Bool μ ((1, u) ::ₘ (1, v) ::ₘ 0) + t :=
    fun u v t => h.shift hξ hζ (hP u v) t
  have rise : ∀ (u v : Bool → ℝ) (t : ℝ), 0 ≤ t → L Bool μ ((1, u) ::ₘ (1, v) ::ₘ 0) ≤
      L Bool μ ((1, fun s => u s + t) ::ₘ (1, v) ::ₘ 0) := fun u v t ht => by
    obtain ⟨k, hk, hL⟩ := h
    refine (lowOf_le hζ).1 ?_
    have e : ∀ s, (lowOf ξ (u s + t) + lowOf ξ (v s)) ^ (ζ / ξ) ≤
        (lowOf ξ (u s) + lowOf ξ (v s)) ^ (ζ / ξ) := fun s =>
      Real.rpow_le_rpow (add_pos (lowOf_pos _ _) (lowOf_pos _ _)).le
        (add_le_add ((lowOf_le hξ).2 (le_add_of_nonneg_right ht)) le_rfl) (div_pos hζ hξ).le
    rw [hL _ (hP _ _), hL _ (hP _ _)]
    simp only [aggLow_two]
    exact mul_le_mul_of_nonneg_left (add_le_add (e _) (e _)) hk.le
  have key : ∀ x z w : Bool → ℝ, alone L μ z = alone L μ x → alone L μ w = alone L μ x →
      L Bool μ ((1, z) ::ₘ (1, x) ::ₘ 0) ≤ L Bool μ ((1, w) ::ₘ (1, x) ::ₘ 0) :=
    fun x z w hz hw => by
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨δ, hδ, hd⟩ := exists_between (sub_pos.2 hlt)
      have h2 := hA Bool μ 1 1 δ δ (fun s => z s + 2 * δ) (fun s => w s + δ) x (fun s => x s + δ) 0
        hμ one_pos one_pos hδ hδ rfl posNumbers_zero (by rw [own, own, hz, hw]; ring) (own x δ)
        (by rw [own, hz]; linarith)
      have h3 := rise z x (2 * δ) (by linarith)
      rw [both] at h2
      linarith
  have e := h.alone_swap hζ.ne' 1 0
  exact eq_of_mirror h hξ hζ zero_ne_one (le_antisymm (key _ _ _ rfl e) (key _ _ _ e rfl))

/-- **When transfers of own long-term power raise the value**: first over the humans exactly for
`ξ = η = θ`; first over the time of each life, then over the humans, exactly for `ξ = θ`.

* `p`: the numbers

The result is the two equivalences. -/
theorem transferLivesChance_iff (p : Exps) :
    (AxiomTransferLivesChance (humansTimeChance p) ↔ p.ξ = p.η ∧ p.ξ = p.θ) ∧
      (AxiomTransferLivesChance (timeHumansChance p) ↔ p.ξ = p.θ) :=
  ⟨⟨fun h => ⟨h.eq_of_byMoments (htc_clock p) (pure_ok (clock_ok p.r_pos)) p.ξ_pos p.η_pos,
      h.eq_of_byMoments (htc_coin p) coin_ok p.ξ_pos p.θ_pos⟩,
    fun h => (tch_transferLivesChance p).same (tch_same_htc h.1 h.2).symm⟩,
    ⟨fun h => h.eq_of_byMoments (thc_coin p) coin_ok p.ξ_pos p.θ_pos,
      fun h => (tch_transferLivesChance p).same (thc_same_tch h)⟩⟩

/-! ### A weak past, and trades from equal lives -/

/-- **Who had less before does not count for less later**, also with chance: two groups of equally
many humans; in the past the first had at most the power of the second; later one of the groups has
a life with at least the power of the other. It is not worse if this is the first group.

* `L`: the metric

In the statement `μ` is the prospect, `A` holds the situations of the past, which come first on
every course, `ω` is the number of humans of each group, `x` and `y` are the lives of the groups if
the first has the stronger later life, `x'` and `y'` those with the later lives exchanged, and `m`
the others. Reading: the metric is applied to the whole course with its past. The result is a
proposition; it excludes `timeHumansChance` for `ξ < η`. -/
def AxiomWeakPastChance (L : LongMetric) : Prop := ∀ (S : Type) (μ : Prospect S)
  (m : Population (S → ℝ)) (ω : ℝ) (x y x' y' : S → ℝ) (A : S → Prop), μ.Ok → PosNumbers m → 0 < ω →
  (∀ c ∈ μ.support, c.sits.Pairwise fun s t => A t → A s) →
  (∀ s, A s → x s ≤ y s ∧ x' s = x s ∧ y' s = y s) →
  (∀ s, ¬ A s → y s ≤ x s ∧ x' s = y s ∧ y' s = x s) →
  L S μ (duo ω x' y' m) ≤ L S μ (duo ω x y m)

/-- the axiom with chance implies the one without.

* `h`: `Pool.AxiomWeakPastChance L`
* `L`: the metric (implicit), `h`: the axiom with chance
* `hL`: the metric reads the situations only through the lives

The result is `AxiomWeakPast L`. -/
theorem AxiomWeakPastChance.sure (h : AxiomWeakPastChance L) (hL : ReadsStreams L) :
    AxiomWeakPast L := fun S m ω d x y s u v hm hω hd h1 h2 h3 h4 h5 => by
  let f : S → Bool → S := fun w b => bif b then s else w
  have e : ∀ w, L S (Meas.pure (.move d s (.stay w))) (duo ω x y m) =
      L Bool (Meas.pure (.move d true (.stay false)))
        (duo ω (fun b => x (f w b)) (fun b => y (f w b)) (pull (f w) m)) := fun w => by
    have k := hL Bool S (f w) (Meas.pure (.move d true (.stay false))) (duo ω x y m)
    rw [relabel, map_sure, pull, duo, Multiset.map_cons, Multiset.map_cons] at k
    exact k
  have em : pull (f v) m = pull (f u) m := Multiset.map_congr rfl fun q hq =>
    congrArg (Prod.mk q.1) (funext fun b => by cases b; exacts [(h5 q hq).symm, rfl])
  rw [e v, e u, em]
  refine h Bool _ _ ω _ _ _ _ (· = true) (pure_ok ⟨hd.le, trivial⟩) (pull_pos _ hm) hω
    (fun c hc => ?_) (fun b hb => by subst hb; exact ⟨h1.le, rfl, rfl⟩) fun b hb => ?_
  · rw [eq_of_mem_support_pure hc]
    simp [Course.sits]
  · cases b
    · exact ⟨h2.le, h3, h4⟩
    · exact absurd rfl hb

/-- **From equal lives, to take the later power of others is not better than to give up one's own**,
also with chance: the loss may come on some courses only, and the time in the first situation may be
different on every course.

* `L`: the metric

The result is a proposition on every trade (`Trade`) in every prospect. It excludes
`timeHumansChance` for `ξ < η`. -/
def AxiomCrossNotBetterChance (L : LongMetric) : Prop :=
  ∀ (S : Type) (μ : Prospect S) (T : Trade μ), μ.Ok → T.x = T.y → L S μ T.cross ≤ L S μ T.own

/-- the axiom with chance implies the one without.

* `h`: `Pool.AxiomCrossNotBetterChance L`
* `L`: the metric (implicit), `h`: the axiom with chance

The result is `AxiomCrossNotBetter L`. -/
theorem AxiomCrossNotBetterChance.sure (h : AxiomCrossNotBetterChance L) : AxiomCrossNotBetter L :=
  fun S _ T hc => h S _ T (pure_ok hc)

/-- the order of two groups of the same size does not matter.

* `S`: the situations (implicit)
* `ω`, `x`, `y`, `m`: the size, the lives of the two groups, and the others

The result is the equation. -/
theorem duo_swap (ω : ℝ) (x y : S → ℝ) (m : Population (S → ℝ)) : duo ω x y m = duo ω y x m :=
  Multiset.cons_swap _ _ _

/-- **The axiom on a weak past implies the one on trades from equal lives**: after the gain the
traders have the stronger past, and the others the weaker one; the trade against others gives the
stronger later life to the traders, the trade against their own future gives it to the others.

* `h`: `Pool.AxiomWeakPastChance L`
* `L`: the metric (implicit), `h`: the axiom on a weak past

The result is `AxiomCrossNotBetterChance L`. -/
theorem AxiomWeakPastChance.crossNotBetter (h : AxiomWeakPastChance L) :
    AxiomCrossNotBetterChance L := fun S μ T hμ he => by
  have k := h S μ T.rest T.ω T.y (fun s => T.x s + T.gain s - T.loss s) (fun s => T.y s - T.loss s)
    (fun s => T.x s + T.gain s) (· = T.now) hμ T.rest_pos T.ω_pos (fun c hc => ?_) (fun s hs => ?_)
    fun s hs => ?_
  · rw [duo_swap, duo_swap T.ω T.y] at k
    exact k
  · obtain ⟨d, c', -, rfl, hn⟩ := T.first c hc
    exact List.pairwise_cons.2 ⟨fun _ _ _ => rfl,
      List.pairwise_of_forall_mem_list fun _ _ _ ht e => absurd (e ▸ ht) hn⟩
  · rw [hs, T.loss_now, he, sub_zero, sub_zero]
    exact ⟨le_add_of_nonneg_right T.gain_now.le, rfl, rfl⟩
  · rw [T.gain_later s hs, he, add_zero]
    exact ⟨sub_le_self _ (T.loss_nonneg s), rfl, rfl⟩

/-- **Further apart is not less, for a power with an exponent of at least 1**; the outer pair may
also have the larger sum.

* `b`, `c`: a number (implicit)
* `hq`: `1 ≤ q`
* `q`: the exponent (implicit), `hq`: at least 1
* `a`, `d`: the outer pair, `b`, `c`: the inner pair (implicit)
* `ha`: `a` is not negative
* `hb`, `hc`: `b` and `c` are at least `a`
* `h`: the inner pair has at most the sum of the outer one

The result is `b^q + c^q ≤ a^q + d^q`. -/
theorem rpow_spread_le {q a b c d : ℝ} (hq : 1 ≤ q) (ha : 0 ≤ a) (hb : a ≤ b) (hc : a ≤ c)
    (h : b + c ≤ a + d) : b ^ q + c ^ q ≤ a ^ q + d ^ q := by
  have h0 : 0 ≤ q := zero_le_one.trans hq
  rcases hb.eq_or_lt with rfl | hb'
  · exact add_le_add le_rfl (Real.rpow_le_rpow (ha.trans hc) (by linarith) h0)
  rcases hc.eq_or_lt with rfl | hc'
  · rw [add_comm]
    exact add_le_add le_rfl (Real.rpow_le_rpow (ha.trans hb) (by linarith) h0)
  rcases hq.eq_or_lt with rfl | hq'
  · simpa only [Real.rpow_one] using h
  · have h1 := spread_lt (strictConvexOn_rpow hq') ha hb' hc'
      (show a + (b + c - a) = b + c by ring)
    exact h1.le.trans (add_le_add le_rfl (Real.rpow_le_rpow (by linarith) (by linarith) h0))

/-- **Two pairs of lives, one further apart.** The groups of the second pair, `x'` and `y'`, have
together the same discounted powerlessness as those of the first, `x` and `y`, on every course, and
`x'` has the least of all four. Then both orders over the time of lives do not rank the second pair
higher if their exponents rise.

* `S`: the situations (implicit)
* `p`: the numbers
* `μ`, `hμ`: the prospect (implicit), a probability law without negative times
* `ω`, `hω`: how many live in each group (implicit), a positive number
* `m`, `hm`: the other humans (implicit), with positive numbers
* `x`, `y`, `x'`, `y'`: the lives (implicit)
* `h`: the conditions on every course

The result: the inequality for `timeHumansChance` if `η ≤ ξ`, and for `timeChanceHumans` if
`η ≤ θ ≤ ξ`. -/
theorem spread_lives (p : Exps) {μ : Prospect S} (hμ : μ.Ok) {ω : ℝ} (hω : 0 < ω)
    {m : Population (S → ℝ)} (hm : PosNumbers m) {x y x' y' : S → ℝ}
    (h : ∀ c ∈ μ.support, lowTotal p c x' ≤ lowTotal p c x ∧ lowTotal p c x' ≤ lowTotal p c y ∧
      lowTotal p c x + lowTotal p c y = lowTotal p c x' + lowTotal p c y') :
    (p.η ≤ p.ξ →
      timeHumansChance p S μ (duo ω x' y' m) ≤ timeHumansChance p S μ (duo ω x y m)) ∧
    (p.η ≤ p.θ → p.θ ≤ p.ξ →
      timeChanceHumans p S μ (duo ω x' y' m) ≤ timeChanceHumans p S μ (duo ω x y m)) := by
  have two : ∀ v : (S → ℝ) → ℝ, lowOf p.ξ (v x) + lowOf p.ξ (v y) ≤
      lowOf p.ξ (v x') + lowOf p.ξ (v y') →
      overHumans p.ξ ((duo ω x' y' m).map fun q => (q.1, v q.2)) ≤
        overHumans p.ξ ((duo ω x y m).map fun q => (q.1, v q.2)) := fun v hv => by
    refine (overHumans_le p.ξ_pos ((duo_peopled hω x' y' hm).map v)
      ((duo_peopled hω x y hm).map v)).2 ?_
    simp only [duo, Multiset.map_cons, aggLow_cons]
    linarith [mul_le_mul_of_nonneg_left hv hω.le]
  have h0 := (Meas.nonNeg_iff μ).1 hμ.prob.1
  have hz := fun (z : S → ℝ) c hc => (time_pos p z (hμ.timed c hc)).le
  refine ⟨fun hξ => overChance_le p.θ_pos hμ.prob fun c hc => two (overTime p.η p.r p.κ · c) ?_,
    fun hθ hξ => two (ownPower p μ) ?_⟩
  · have e : ∀ z : S → ℝ, lowOf p.ξ (overTime p.η p.r p.κ z c) = lowTotal p c z ^ (p.ξ / p.η) :=
      fun z => lowOf_levelL_rpow p.ξ p.η (time_pos p z (hμ.timed c hc))
    obtain ⟨h1, h2, h3⟩ := h c hc
    rw [e, e, e, e]
    exact rpow_spread_le ((one_le_div p.η_pos).2 hξ) (hz _ c hc) h1 h2 h3.le
  · have e : ∀ z : S → ℝ, lowOf p.ξ (ownPower p μ z) =
        (Meas.expect μ fun c => lowTotal p c z ^ (p.θ / p.η)) ^ (p.ξ / p.θ) := fun z => by
      rw [← lowOf_rpow p.θ_pos.ne' p.ξ, low_own p hμ]
      rfl
    have hq := (one_le_div p.η_pos).2 hθ
    have q0 := zero_le_one.trans hq
    rw [e, e, e, e]
    refine rpow_spread_le ((one_le_div p.θ_pos).2 hξ)
      (Finset.sum_nonneg fun c hc => mul_nonneg (h0 c) (Real.rpow_nonneg (hz _ c hc) _))
      (Meas.expect_mono hμ.prob.1 fun c hc => Real.rpow_le_rpow (hz _ c hc) (h c hc).1 q0)
      (Meas.expect_mono hμ.prob.1 fun c hc => Real.rpow_le_rpow (hz _ c hc) (h c hc).2.1 q0) ?_
    rw [← Meas.expect_add_fun, ← Meas.expect_add_fun]
    exact Meas.expect_mono hμ.prob.1 fun c hc =>
      rpow_spread_le hq (hz _ c hc) (h c hc).1 (h c hc).2.1 (h c hc).2.2.le

/-- **The verdicts on a weak past.** First over the humans the past does not matter, for all
numbers; this covers the metric of the published note. First over the time of each life, then over
the humans, the axiom holds exactly for `η ≤ ξ`; first over time, then over chance, then over the
humans it holds if `η ≤ θ ≤ ξ`, and only if `η ≤ ξ`.

* `p`: the numbers

The result is the conjunction: first the equality of the two values, in the notation of the
axiom. -/
theorem weakPastChance_verdicts (p : Exps) :
    (∀ (S : Type) (μ : Prospect S) (m : Population (S → ℝ)) (ω : ℝ) (x y x' y' : S → ℝ)
      (A : S → Prop), (∀ s, A s → x' s = x s ∧ y' s = y s) →
      (∀ s, ¬ A s → x' s = y s ∧ y' s = x s) →
      humansTimeChance p S μ (duo ω x' y' m) = humansTimeChance p S μ (duo ω x y m)) ∧
    (AxiomWeakPastChance (timeHumansChance p) ↔ p.η ≤ p.ξ) ∧
    (p.η ≤ p.θ → p.θ ≤ p.ξ → AxiomWeakPastChance (timeChanceHumans p)) ∧
    (AxiomWeakPastChance (timeChanceHumans p) → p.η ≤ p.ξ) := by
  have k := fun {S : Type} {μ : Prospect S} {m : Population (S → ℝ)} {ω : ℝ} {x y x' y' : S → ℝ}
      {A : S → Prop} (hμ : μ.Ok) (hm : PosNumbers m) (hω : 0 < ω)
      (h1 : ∀ s, A s → x s ≤ y s ∧ x' s = x s ∧ y' s = y s)
      (h2 : ∀ s, ¬ A s → y s ≤ x s ∧ x' s = y s ∧ y' s = x s) =>
    spread_lives p hμ hω hm (x := x) (y := y) (x' := y') (y' := x') fun c hc => by
      have mono := fun {a b : S → ℝ} (h : ∀ s, b s ≤ a s) =>
        total_mono (y := fun s => lowOf p.η (a s)) p.r_pos.le p.κ_pos.le (hμ.timed c hc)
          fun s _ => (lowOf_le p.η_pos).2 (h s)
      refine ⟨mono fun s => ?_, mono fun s => ?_, ?_⟩
      · by_cases hs : A s
        · exact (h1 s hs).1.trans_eq (h1 s hs).2.2.symm
        · exact (h2 s hs).2.2.ge
      · by_cases hs : A s
        · exact (h1 s hs).2.2.ge
        · exact (h2 s hs).1.trans_eq (h2 s hs).2.2.symm
      · rw [lowTotal, lowTotal, lowTotal, lowTotal, ← total_add, ← total_add]
        refine total_congr fun s _ => ?_
        by_cases hs : A s
        · rw [(h1 s hs).2.1, (h1 s hs).2.2, add_comm]
        · rw [(h2 s hs).2.1, (h2 s hs).2.2]
  refine ⟨fun S μ m ω x y x' y' A h1 h2 => htc_congr p fun s => ?_,
    ⟨fun h => (livesFirst p).2.weakPast_iff.1.1 (h.sure (thc_streams p)),
      fun h S μ m ω x y x' y' A hμ hm hω _ h1 h2 => duo_swap ω x' y' m ▸ (k hμ hm hω h1 h2).1 h⟩,
    fun h h' S μ m ω x y x' y' A hμ hm hω _ h1 h2 => duo_swap ω x' y' m ▸ (k hμ hm hω h1 h2).2 h h',
    fun h => (livesFirst p).1.weakPast_iff.1.1 (h.sure (tch_streams p))⟩
  simp only [profile, duo, Multiset.map_cons, aggLow_cons]
  by_cases hs : A s
  · rw [(h1 s hs).1, (h1 s hs).2]
  · rw [(h2 s hs).1, (h2 s hs).2]
    ring

/-- **Trades from equal lives, with chance.** First over the humans the two versions have the same
value, for all numbers; this covers the metric of the published note. First over the time of each
life, then over the humans, the version against others is not better exactly for `η ≤ ξ`. First over
time, then over chance, then over the humans it is not better if `η ≤ θ ≤ ξ`, and only if `η ≤ ξ`.

* `p`: the numbers

The result is the conjunction of these facts. -/
theorem crossNotBetterChance_verdicts (p : Exps) :
    (∀ (S : Type) (μ : Prospect S) (T : Trade μ), μ.Ok → T.x = T.y →
      humansTimeChance p S μ T.cross = humansTimeChance p S μ T.own) ∧
    (AxiomCrossNotBetterChance (timeHumansChance p) ↔ p.η ≤ p.ξ) ∧
    (p.η ≤ p.θ → p.θ ≤ p.ξ → AxiomCrossNotBetterChance (timeChanceHumans p)) ∧
    (AxiomCrossNotBetterChance (timeChanceHumans p) → p.η ≤ p.ξ) := by
  have w := weakPastChance_verdicts p
  exact ⟨fun S μ T hμ he => ((htc_moments p).trade hμ T fun s _ => congrFun he s).symm,
    ⟨fun h => (thc_livesSure p).crossNotBetter_iff.1 h.sure, fun h => (w.2.1.2 h).crossNotBetter⟩,
    fun h h' => (w.2.2.1 h h').crossNotBetter,
    fun h => (tch_livesSure p).crossNotBetter_iff.1 h.sure⟩

/-! ### Humans who are the same in both versions -/

/-- **Existence independence for whole lives**: humans who have the same life in two versions of a
world do not matter for the comparison, whatever their lives are, and whether they exist or not.

* `L`: the metric

The result is a proposition: for every prospect, two versions `m` and `m'` of the humans who are
concerned, and others `n` who are not, with any numbers of humans; there may be no others. It
excludes `humansTimeChance` unless `ξ = η = θ`. -/
def AxiomExistenceLives (L : LongMetric) : Prop :=
  ∀ (S : Type) (μ : Prospect S) (m m' n : Population (S → ℝ)), μ.Ok → Peopled m → Peopled m' →
    PosNumbers n → (L S μ (m + n) ≤ L S μ (m' + n) ↔ L S μ m ≤ L S μ m')

/-- a metric that agrees with one that has the axiom has it.

* `L`, `L'`: the metrics (implicit)
* `h`: the axiom for `L`
* `hs`: `L'` agrees with `L`

The result is the axiom for `L'`. -/
theorem AxiomExistenceLives.same {L' : LongMetric} (h : AxiomExistenceLives L) (hs : Same L' L) :
    AxiomExistenceLives L' := fun S μ m m' n hμ hm hm' hn => by
  rw [hs S μ _ hμ (hm.add hn), hs S μ _ hμ (hm'.add hn), hs S μ _ hμ hm, hs S μ _ hμ hm']
  exact h S μ m m' n hμ hm hm' hn

/-- **Whether the others exist does not matter; so it does not matter which lives they have**: the
comparison beside `f` and the one beside `f'` are both the comparison without the others.

* `h`: `Pool.AxiomExistenceLives L`
* `L`: the metric (implicit), `h`: existence independence for whole lives

The result is `AxiomUnconcerned L`. -/
theorem AxiomExistenceLives.unconcerned (h : AxiomExistenceLives L) : AxiomUnconcerned L :=
  fun _ S μ m m' _ f f' hμ hm hm' hn => (h S μ m m' _ hμ hm hm' (posNumbers_map hn f)).trans
    (h S μ m m' _ hμ hm hm' (posNumbers_map hn f')).symm

/-- **A metric of whole lives, read at one moment**: the value of the world in which everybody keeps
the present power for ever.

* `L`: the metric

The result is a version for one moment (`Births.Version`); it does not read the number of all
humans. -/
noncomputable def momentOf (L : LongMetric) : Version :=
  fun _ m => L Unit (Meas.pure (.stay ())) (m.map fun q => (q.1, fun _ => q.2))

/-- **Existence independence for whole lives implies the axiom for one moment.**

* `h`: `Pool.AxiomExistenceLives L`
* `L`: the metric (implicit), `h`: existence independence for whole lives

The result is `AxiomExistence` for the metric read at one moment. -/
theorem AxiomExistenceLives.moment (h : AxiomExistenceLives L) : AxiomExistence (momentOf L) :=
  fun N m m' n hm hm' hF hF' => by
    have hP := fun {k : Population ℝ} (hk : IsProfile k) =>
      Peopled.map (m := k) ⟨hk.ne_zero, hk.weight_pos⟩ fun (x : ℝ) (_ : Unit) => x
    have hn : PosNumbers n := fun q hq => hF.profile.weight_pos q (Multiset.mem_add.2 (Or.inr hq))
    simp only [momentOf, Multiset.map_add]
    exact h Unit _ _ _ _ (pure_ok trivial) (hP (hF.left hm).profile) (hP (hF'.left hm').profile)
      (posNumbers_map hn fun (x : ℝ) (_ : Unit) => x)

/-- **First over the time of each life, then over chance, then over the humans: humans who are the
same in both versions do not matter**, for all numbers of the family.

* `p`: the numbers

The result is the axiom. -/
theorem tch_existenceLives (p : Exps) : AxiomExistenceLives (timeChanceHumans p) :=
  fun S μ m m' n _ hm hm' hn => by
    have hP := fun {k : Population (S → ℝ)} (hk : Peopled k) => hk.map fun z => ownPower p μ z
    refine (overHumans_le p.ξ_pos (hP (hm.add hn)) (hP (hm'.add hn))).trans ?_
    rw [Multiset.map_add, Multiset.map_add, aggLow_add, aggLow_add, add_le_add_iff_right]
    exact (overHumans_le p.ξ_pos (hP hm) (hP hm')).symm

/-- **When humans who are the same in both versions do not matter**: first over the humans exactly
for `ξ = η = θ`; first over the time of each life, then over the humans, exactly for `ξ = θ`. These
are the conditions of `AxiomUnconcerned`.

* `p`: the numbers

The result is the two equivalences. -/
theorem existenceLives_iff (p : Exps) :
    (AxiomExistenceLives (humansTimeChance p) ↔ p.ξ = p.η ∧ p.ξ = p.θ) ∧
      (AxiomExistenceLives (timeHumansChance p) ↔ p.ξ = p.θ) :=
  ⟨⟨fun h => (htc_unconcerned_iff p).1 h.unconcerned,
      fun h => (tch_existenceLives p).same (tch_same_htc h.1 h.2).symm⟩,
    ⟨fun h => (thc_unconcerned_iff p).1 h.unconcerned,
      fun h => (tch_existenceLives p).same (thc_same_tch h)⟩⟩

/-! ### The metric of the published note -/

/-- **The metric of the published note**: with chance, transfers of own long-term power raise it
exactly for `ξ = η`; who had less before does not count for less later, for all numbers, since the
two values are equal; from equal lives, a trade against others has the same value as one against
the own future, for all numbers, so it is not better; and humans who are the same in both versions
do not matter exactly for `ξ = η`.

* `p`: the numbers `ξ`, `η`, `κ`, `r`

The result is the conjunction of the verdicts. -/
theorem noteLong_generalLives (p : LongPar) :
    (AxiomTransferLivesChance (noteLong p) ↔ p.ξ = p.η) ∧
    AxiomWeakPastChance (noteLong p) ∧ AxiomCrossNotBetterChance (noteLong p) ∧
    (AxiomExistenceLives (noteLong p) ↔ p.ξ = p.η) := by
  have w : AxiomWeakPastChance (noteLong p) := fun S μ m ω x y x' y' A _ _ _ _ h1 h2 =>
    ((weakPastChance_verdicts (noteExps p)).1 S μ m ω x y x' y' A (fun s hs => (h1 s hs).2)
      fun s hs => (h2 s hs).2).le
  exact ⟨(transferLivesChance_iff (noteExps p)).1.trans (and_self_iff (a := p.ξ = p.η)), w,
    w.crossNotBetter, (existenceLives_iff (noteExps p)).1.trans (and_self_iff (a := p.ξ = p.η))⟩

end Pool

end SafeAgents

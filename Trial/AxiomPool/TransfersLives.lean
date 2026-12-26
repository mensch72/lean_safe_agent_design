import Trial.AxiomPool.Transfers

/-!
# Transfers of own long-term power (trial, for review)

As `Transfers.lean`, but now with a human's **own long-term power** in the place of the power in one
situation. It is read as the metric itself sees it (`alone`).

* `AxiomTransferLives`: without chance, own long-term power is taken from `a` humans and given to
  `b` humans who have less of it, in whatever situations the powers change; `a δa = b δb`.
* `AxiomTransferEvenly`: the special case that the same is taken and given in every situation, and
  those who give have more power in every situation; chance is allowed.
* `AxiomWeakerFirstLives g`: without chance, a gain of at least `g` bits of own long-term power for
  humans who have less of it outweighs every loss of equally many who have more.

**Verdicts** (`note`: the metric of the published note, which is `humansTimeChance` with `θ = η`):

| | `note`, `humansTimeChance` | `timeHumansChance` | `timeChanceHumans` |
|---|---|---|---|
| `AxiomTransferLives` | iff `ξ = η` | holds | holds |
| `AxiomTransferEvenly` | holds | holds | holds |
| `AxiomWeakerFirstLives g` | iff `ξ = η` and `g ≥ 1/ξ` | iff `g ≥ 1/ξ` | iff `g ≥ 1/ξ` |

For `ξ ≠ η` the metric of the note does not read lives only through their own long-term power, so a
transfer that raises it in one form lowers it in another.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: the three axioms.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births

namespace Pool

variable {S : Type}

/-! ### The axioms -/

/-- **A transfer of own long-term power from humans with more to humans with less raises the
metric**, whichever situations it touches.

* `L`: the metric; it also says what a human's own long-term power is (`alone`)

The result is a proposition: for every course without chance, groups of `a` and `b` humans with the
lives `x` and `y`, new lives `x'` and `y'`, and amounts `δa`, `δb` with `a δa = b δb`: if the own
long-term power falls by `δa` in the first group and rises by `δb` in the second, and the first is
not below the second afterwards, the value rises. -/
def AxiomTransferLives (L : LongMetric) : Prop :=
  ∀ (S : Type) (c : Course S) (a b δa δb : ℝ) (x x' y y' : S → ℝ) (m : Population (S → ℝ)),
    c.Ok → 0 < a → 0 < b → 0 < δa → 0 < δb → a * δa = b * δb → PosNumbers m →
    alone L (Meas.pure c) x' = alone L (Meas.pure c) x - δa →
    alone L (Meas.pure c) y' = alone L (Meas.pure c) y + δb →
    alone L (Meas.pure c) y + δb ≤ alone L (Meas.pure c) x - δa →
      L S (Meas.pure c) ((a, x) ::ₘ (b, y) ::ₘ m) < L S (Meas.pure c) ((a, x') ::ₘ (b, y') ::ₘ m)

/-- **An even transfer raises the metric**: in every situation `δa` bits are taken from each of `a`
humans and `δb` bits are given to each of `b` humans, `a δa = b δb`, and in every situation the
first have at least the power of the second also afterwards. A metric that adds up bits fails this
axiom.

* `L`: the metric

The result is a proposition on every prospect. -/
def AxiomTransferEvenly (L : LongMetric) : Prop :=
  ∀ (S : Type) (μ : Prospect S) (a b δa δb : ℝ) (x y : S → ℝ) (m : Population (S → ℝ)),
    μ.Ok → 0 < a → 0 < b → 0 < δa → 0 < δb → a * δa = b * δb → PosNumbers m →
    (∀ s, y s + δb ≤ x s - δa) →
      L S μ ((a, x) ::ₘ (b, y) ::ₘ m) <
        L S μ ((a, fun s => x s - δa) ::ₘ (b, fun s => y s + δb) ::ₘ m)

/-- **A gain of at least `g` bits of own long-term power for those who have less outweighs every
loss of equally many who have more**, if the first do not end above the second.

* `g`: the size from which on a gain outweighs every loss, in bits
* `L`: the metric; it also says what a human's own long-term power is (`alone`)

The result is a proposition on every course without chance, two groups of `ω` humans with the lives
`x` and `y`, and new lives `x'` and `y'`. -/
def AxiomWeakerFirstLives (g : ℝ) (L : LongMetric) : Prop :=
  ∀ (S : Type) (c : Course S) (ω : ℝ) (x x' y y' : S → ℝ) (m : Population (S → ℝ)),
    c.Ok → 0 < ω → PosNumbers m → alone L (Meas.pure c) y < alone L (Meas.pure c) y' →
    alone L (Meas.pure c) y + g ≤ alone L (Meas.pure c) y' →
    alone L (Meas.pure c) y' ≤ alone L (Meas.pure c) x' →
    alone L (Meas.pure c) x' < alone L (Meas.pure c) x →
      L S (Meas.pure c) ((ω, x) ::ₘ (ω, y) ::ₘ m) < L S (Meas.pure c) ((ω, x') ::ₘ (ω, y') ::ₘ m)

/-! ### The orders that go through the lives -/

/-- two groups change their lives: a metric that goes through the lives reads only their own
long-term powers.

* `S`: the situations (implicit)
* `hc`, `ha`, `hb`, `hm`: `c.Ok`; `0 < a`; `0 < b`; `Lives.PosNumbers m`
* `p`, `L`: the numbers and the metric (implicit)
* `h`: without chance it goes through the lives
* `c`: the course (implicit), `hc`: no time is negative
* `a`, `b`: the numbers of humans (implicit), `ha`, `hb`: positive
* `m`: the others (implicit), `hm`: positive numbers
* `u`, `v`, `u'`, `v'`: the lives of the two groups before and after

The result: the change is an improvement exactly if `a 2^(−ξ L_u) + b 2^(−ξ L_v)` falls. -/
theorem LivesSure.pair_own {p : Exps} {L : LongMetric} (h : LivesSure p L) {c : Course S}
    (hc : c.Ok) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {m : Population (S → ℝ)} (hm : PosNumbers m)
    (u v u' v' : S → ℝ) :
    L S (Meas.pure c) ((a, u) ::ₘ (b, v) ::ₘ m) < L S (Meas.pure c) ((a, u') ::ₘ (b, v') ::ₘ m) ↔
      a * lowOf p.ξ (Pool.alone L (Meas.pure c) u') +
          b * lowOf p.ξ (Pool.alone L (Meas.pure c) v') <
        a * lowOf p.ξ (Pool.alone L (Meas.pure c) u) +
          b * lowOf p.ξ (Pool.alone L (Meas.pure c) v) := by
  rw [h.lt hc (peopled_cons ha u (peopled_cons hb v hm).pos)
    (peopled_cons ha u' (peopled_cons hb v' hm).pos), Multiset.map_cons, Multiset.map_cons,
    Multiset.map_cons, Multiset.map_cons, aggLow_cons, aggLow_cons, aggLow_cons, aggLow_cons,
    ← add_assoc, ← add_assoc, add_lt_add_iff_right, h.alone hc, h.alone hc, h.alone hc, h.alone hc]

/-- **Through the lives, `AxiomTransferLives` holds**, for all numbers. This covers
`timeHumansChance` and `timeChanceHumans`, and `humansTimeChance` for `ξ = η`.

* `p`, `L`: the numbers and the metric (implicit)
* `h`: without chance it goes through the lives

The result is the axiom. -/
theorem LivesSure.transferLives {p : Exps} {L : LongMetric} (h : LivesSure p L) :
    AxiomTransferLives L := fun S c a b δa δb x x' y y' m hc ha hb hδa hδb e hm hx hy hxy =>
  (h.pair_own hc ha hb hm x y x' y').2 (by
    rw [hx, hy]; exact transfer_lt p.ξ_pos ha hb hδa hδb e hxy)

/-- **Through the lives, a gain of own long-term power of the weaker outweighs every loss of the
stronger exactly from `1/ξ` bits on.**

* `p`, `L`: the numbers and the metric (implicit)
* `h`: without chance it goes through the lives
* `g`: the size of the gain

The result is the equivalence. -/
theorem LivesSure.weakerFirstLives_iff {p : Exps} {L : LongMetric} (h : LivesSure p L) (g : ℝ) :
    AxiomWeakerFirstLives g L ↔ 1 ≤ p.ξ * g := by
  refine ⟨fun hA => ?_, fun hg S c ω x x' y y' m hc hω hm _ h2 h3 _ =>
    (h.pair_own hc hω hω hm x y x' y').2 (weaker_first_lt p.ξ_pos hg hω h2 h3)⟩
  have h0 : (Course.stay ()).Ok := trivial
  have hv : ∀ z : Unit → ℝ, Pool.alone L (Meas.pure (.stay ())) z = z () + levelL p.η p.κ :=
    fun z => (h.alone h0 z).trans (overTime_stay p z ())
  refine one_le_of_gain p.ξ_pos fun x x' y y' h1 h2 h3 h4 => ?_
  have h5 := (h.pair_own h0 one_pos one_pos posNumbers_zero (fun _ => x) (fun _ => y)
    (fun _ => x') fun _ => y').1 (hA Unit _ 1 (fun _ => x) (fun _ => x') (fun _ => y) (fun _ => y')
      0 h0 one_pos posNumbers_zero (by rw [hv, hv]; linarith) (by rw [hv, hv]; linarith)
      (by rw [hv, hv]; linarith) (by rw [hv, hv]; linarith))
  rw [hv, hv, hv, hv, lowOf_add, lowOf_add, lowOf_add, lowOf_add, one_mul, one_mul, one_mul,
    one_mul, ← add_mul, ← add_mul] at h5
  exact lt_of_mul_lt_mul_right h5 (lowOf_pos _ _).le

/-! ### First over the humans -/

/-- a common shift of all lives passes through `humansTimeChance`.

* `S`: the situations (implicit)
* `hμ`, `hm`: `μ.Ok`; `Pool.Peopled m`
* `p`: the numbers
* `μ`: the prospect (implicit), `hμ`: a probability law without negative times
* `m`: the population (implicit), `hm`: somebody is there
* `t`: the shift

The result: the value is shifted by `t`. -/
theorem htc_shift (p : Exps) {μ : Prospect S} (hμ : μ.Ok) {m : Population (S → ℝ)} (hm : Peopled m)
    (t : ℝ) : humansTimeChance p S μ (m.map fun q => (q.1, fun s => q.2 s + t)) =
      humansTimeChance p S μ m + t := by
  have e : ∀ s, overHumans p.ξ (profile (m.map fun q => (q.1, fun s => q.2 s + t)) s) =
      overHumans p.ξ (profile m s) + t := fun s => by
    rw [profile, Multiset.map_map]
    exact overHumans_shift p.ξ_pos.ne' hm (fun x : S → ℝ => x s) t
  rw [humansTimeChance, funext e, overChance_congr fun c hc => overTime_shift p _ t (hμ.timed c hc),
    overChance_shift p.θ_pos.ne' hμ.prob]
  rfl

/-- **With `AxiomTransferLives`, `humansTimeChance` reads a life only through the own long-term
power**, here for two humans: if `z`, `w` and `x` give the same own long-term power, then `z` beside
`x` is not better than `w` beside `x`. For, otherwise a small transfer from a slightly raised `z` to
`x` could be made in such a way that `z` becomes `w`, and it would lower the value.

* `S`: the situations (implicit)
* `hc`: `c.Ok`
* `p`: the numbers
* `hA`: the axiom
* `c`: the course (implicit), `hc`: no time is negative
* `x`, `z`, `w`: three lives (implicit)
* `hz`, `hw`: they have the same own long-term power

The result is the inequality. -/
theorem htc_le_of_transferLives (p : Exps) (hA : AxiomTransferLives (humansTimeChance p))
    {c : Course S} (hc : c.Ok) {x z w : S → ℝ}
    (hz : overTime p.η p.r p.κ z c = overTime p.η p.r p.κ x c)
    (hw : overTime p.η p.r p.κ w c = overTime p.η p.r p.κ x c) :
    humansTimeChance p S (Meas.pure c) ((1, z) ::ₘ (1, x) ::ₘ 0) ≤
      humansTimeChance p S (Meas.pure c) ((1, w) ::ₘ (1, x) ::ₘ 0) := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨δ, hδ, hd⟩ := exists_between (sub_pos.2 hlt)
  have hP := fun x y : S → ℝ => peopled_cons (one_pos : (0 : ℝ) < 1) x
    (peopled_cons (one_pos : (0 : ℝ) < 1) y posNumbers_zero).pos
  have own : ∀ (u : S → ℝ) (t : ℝ), alone (humansTimeChance p) (Meas.pure c) (fun s => u s + t) =
      overTime p.η p.r p.κ u c + t := fun u t =>
    (alone_htc_sure p c _).trans (overTime_shift p u t hc)
  have h1 := hA S c 1 1 δ δ (fun s => z s + 2 * δ) (fun s => w s + δ) x (fun s => x s + δ) 0 hc
    one_pos one_pos hδ hδ rfl posNumbers_zero (by rw [own, own, hz, hw]; ring)
    (by rw [own, alone_htc_sure]) (by rw [own, alone_htc_sure, hz]; linarith)
  have h2 : humansTimeChance p S (Meas.pure c) ((1, z) ::ₘ (1, x) ::ₘ 0) ≤
      humansTimeChance p S (Meas.pure c) ((1, fun s => z s + 2 * δ) ::ₘ (1, x) ::ₘ 0) :=
    htc_le p (pure_ok hc) (hP _ _) (hP _ _) fun s => by
      rw [aggLow_two, aggLow_two]
      have := (lowOf_le p.ξ_pos).2 (by linarith : z s ≤ z s + 2 * δ)
      linarith
  have h3 := htc_shift p (pure_ok hc) (hP w x) δ
  rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_zero] at h3
  linarith

/-- **First over the humans, `AxiomTransferLives` holds exactly for `ξ = η`**, whatever `θ` is.

* `p`: the numbers

The result is the equivalence. -/
theorem htc_transferLives_iff (p : Exps) :
    AxiomTransferLives (humansTimeChance p) ↔ p.ξ = p.η := by
  refine ⟨fun hA => ?_, fun h => (htc_livesSure h).transferLives⟩
  have hs : overTime p.η p.r p.κ (two 1 0) (clock p.r) =
      overTime p.η p.r p.κ (two 0 1) (clock p.r) := by
    rw [overTime, overTime, total_clock p.r_pos, total_clock p.r_pos, two_false, two_false,
      two_true, two_true, add_comm]
  have hc := clock_ok p.r_pos
  exact eq_of_mirror (htc_clock p) p.ξ_pos p.η_pos zero_ne_one (le_antisymm
    (htc_le_of_transferLives p hA hc rfl hs) (htc_le_of_transferLives p hA hc hs rfl))

/-- by moments, a third human `two P Q` beside two others: the value in a world with two situations.

* `ξ`: the exponent over the humans (implicit)
* `x`, `y`: the lives of the first two humans
* `P`, `Q`: the powers of the third
* `s`: the situation

The result: `∑ 2^(−ξ ·)` over the three humans in `s`. -/
theorem aggLow_three (ξ : ℝ) (x y : Bool → ℝ) (P Q : ℝ) (s : Bool) :
    aggLow ξ (profile ((1, x) ::ₘ (1, y) ::ₘ (1, two P Q) ::ₘ 0) s) =
      lowOf ξ (x s) + lowOf ξ (y s) + lowOf ξ (two P Q s) := by
  rw [aggLow_pair, profile, Multiset.map_cons, Multiset.map_zero, Multiset.cons_zero,
    aggLow_singleton, one_mul, one_mul, one_mul, add_assoc]

/-- **First over the humans, no gain of own long-term power is large enough for `ξ ≠ η`.** The
weaker human gains much in one situation and loses a little in the other, where the stronger human
loses too; a third human can be such that the metric pays more attention to the second situation.

* `p`: the numbers
* `g`: the size of the gain (implicit)
* `hA`: the axiom for `g`

The result is `ξ = η`. -/
theorem htc_eq_of_weakerFirstLives (p : Exps) {g : ℝ}
    (hA : AxiomWeakerFirstLives g (humansTimeChance p)) : p.ξ = p.η := by
  have hc := clock_ok p.r_pos
  obtain ⟨k, hk, hL⟩ := htc_clock p
  have hG : 0 < max g 1 := lt_max_of_lt_right one_pos
  set G := max g 1 + 1 / p.η with hGdef
  have hG0 : 0 < G := add_pos hG (one_div_pos.2 p.η_pos)
  have h1 : lowOf p.ξ 1 < 1 := by
    have := (lowOf_lt_iff p.ξ_pos).2 one_pos
    rwa [lowOf_zero] at this
  have h2 : 1 < lowOf p.ξ (-G) := by
    have := (lowOf_lt_iff p.ξ_pos).2 (neg_lt_zero.2 hG0)
    rwa [lowOf_zero] at this
  -- the own long-term power of the weaker human rises by at least `max g 1`
  have own : overTime p.η p.r p.κ (two 1 (-G)) (clock p.r) + max g 1 ≤
      overTime p.η p.r p.κ (two 0 0) (clock p.r) := by
    refine (lowOf_le p.η_pos).1 ?_
    rw [lowOf_add, lowOf_overTime p _ hc, lowOf_overTime p _ hc, total_clock p.r_pos,
      total_clock p.r_pos]
    simp only [two_false, two_true, lowOf_zero]
    have h3 : lowOf p.η (-G) * lowOf p.η (max g 1) = 2 := by
      rw [← lowOf_add, hGdef, lowOf, show -(p.η * (-(max g 1 + 1 / p.η) + max g 1)) = 1 by
        have := p.η_pos.ne'
        field_simp
        ring, Real.rpow_one]
    have h4 := mul_pos p.κ_pos (mul_pos (lowOf_pos p.η 1) (lowOf_pos p.η (max g 1)))
    have h5 : p.κ * ((lowOf p.η 1 + lowOf p.η (-G)) / 2) * lowOf p.η (max g 1) =
        p.κ * (lowOf p.η 1 * lowOf p.η (max g 1)) / 2 +
          p.κ * (lowOf p.η (-G) * lowOf p.η (max g 1)) / 2 := by ring
    rw [h5, h3]
    linarith
  refine ((div_eq_one_iff_eq p.ξ_pos.ne').1 (eq_one_of_steps (c := 3)
    (div_pos p.η_pos p.ξ_pos) (mul_pos two_pos (sub_pos.2 h1)) (sub_pos.2 h2) three_pos
    fun s t hs ht => ?_)).symm
  have hs' : 0 < s - 2 * lowOf p.ξ 1 := by linarith
  have ht' : 0 < t - 2 := by linarith
  have hP := fun x y z : Bool → ℝ => peopled_cons (one_pos : (0 : ℝ) < 1) x (peopled_cons
    (one_pos : (0 : ℝ) < 1) y (peopled_cons (one_pos : (0 : ℝ) < 1) z posNumbers_zero).pos).pos
  have h5 := hA Bool (clock p.r) 1 (two 1 0) (two 0 0) (two 1 (-G)) (two 0 0)
    ((1, two (levelL p.ξ (s - 2 * lowOf p.ξ 1)) (levelL p.ξ (t - 2))) ::ₘ 0) hc one_pos
    (peopled_cons one_pos _ posNumbers_zero).pos
    (by rw [alone_htc_sure, alone_htc_sure]; linarith)
    (by rw [alone_htc_sure, alone_htc_sure]; linarith [le_max_left g 1]) le_rfl
    (by
      rw [alone_htc_sure, alone_htc_sure]
      have h6 : (clock p.r).Spends false := Or.inl ⟨rfl, div_pos (Real.log_pos one_lt_two) p.r_pos⟩
      exact overTime_lt p hc (fun s => by cases s; exacts [zero_le_one, le_rfl]) h6 one_pos)
  replace h5 := (lowOf_lt_iff p.η_pos).2 h5
  rw [hL _ (hP _ _ _), hL _ (hP _ _ _), mul_lt_mul_iff_right₀ hk] at h5
  simp only [aggLow_three, two_false, two_true, lowOf_zero, lowOf_levelL p.ξ_pos.ne' hs',
    lowOf_levelL p.ξ_pos.ne' ht'] at h5
  rw [show 1 + 1 + (s - 2 * lowOf p.ξ 1) = s + 2 * (1 - lowOf p.ξ 1) by ring,
    show lowOf p.ξ 1 + lowOf p.ξ 1 + (s - 2 * lowOf p.ξ 1) = s by ring,
    show 1 + 1 + (t - 2) = t by ring,
    show 1 + lowOf p.ξ (-G) + (t - 2) = t + (lowOf p.ξ (-G) - 1) by ring] at h5
  linarith

/-- **First over the humans, a gain of own long-term power of the weaker outweighs every loss of the
stronger exactly for `ξ = η` and from `1/ξ` bits on.**

* `p`: the numbers
* `g`: the size of the gain

The result is the equivalence. -/
theorem htc_weakerFirstLives_iff (p : Exps) (g : ℝ) :
    AxiomWeakerFirstLives g (humansTimeChance p) ↔ p.ξ = p.η ∧ 1 ≤ p.ξ * g :=
  ⟨fun hA => have h := htc_eq_of_weakerFirstLives p hA
    ⟨h, ((htc_livesSure h).weakerFirstLives_iff g).1 hA⟩,
    fun h => ((htc_livesSure h.1).weakerFirstLives_iff g).2 h.2⟩

/-! ### Even transfers -/

/-- a prospect gives positive chance to some course.

* `S`: the situations (implicit)
* `hμ`: `μ.Ok`
* `μ`: the prospect (implicit), `hμ`: a probability law without negative times

The result: there is a course in the support. -/
theorem support_nonempty {μ : Prospect S} (hμ : μ.Ok) : ∃ c, c ∈ μ.support := by
  by_contra h
  have h0 : μ = 0 := Finsupp.support_eq_empty.1
    (Finset.eq_empty_of_forall_notMem fun c hc => h ⟨c, hc⟩)
  have h1 := hμ.prob.2
  rw [h0] at h1
  exact zero_ne_one ((Finsupp.sum_zero_index).symm.trans h1)

/-- a common shift of a human's life, and a comparison of two lives, pass to the own power
`ownPower`, the step over time and then over chance.

* `S`: the situations (implicit)
* `t`: the shift (implicit)
* `u`: a number (implicit)
* `hμ`: `μ.Ok`
* `p`: the numbers
* `μ`: the prospect (implicit), `hμ`: a probability law without negative times
* `x`, `y`: two lives (implicit), `t`, `u`: two shifts (implicit)
* `h`: the shifted `y` is at most the shifted `x` in every situation

The result: the two own powers are shifted by the same amounts, and compare in the same way. -/
theorem ownPower_shift_le (p : Exps) {μ : Prospect S} (hμ : μ.Ok) {x y : S → ℝ} {t u : ℝ}
    (h : ∀ s, y s + u ≤ x s + t) : ownPower p μ (fun s => x s + t) = ownPower p μ x + t ∧
      ownPower p μ (fun s => y s + u) = ownPower p μ y + u ∧
        ownPower p μ y + u ≤ ownPower p μ x + t := by
  have e : ∀ (z : S → ℝ) (v : ℝ), ownPower p μ (fun s => z s + v) = ownPower p μ z + v :=
    fun z v => (overChance_congr fun c hc => overTime_shift p z v (hμ.timed c hc)).trans
      (overChance_shift p.θ_pos.ne' hμ.prob _ v)
  refine ⟨e x t, e y u, ?_⟩
  rw [← e, ← e]
  exact overChance_le p.θ_pos hμ.prob fun c hc => overTime_le p (hμ.timed c hc) h

/-- **An even transfer raises all three orders**, for all numbers of the family.

* `p`: the numbers

The result is `AxiomTransferEvenly` for the three orders. -/
theorem orders_transferEvenly (p : Exps) : AxiomTransferEvenly (humansTimeChance p) ∧
    AxiomTransferEvenly (timeHumansChance p) ∧ AxiomTransferEvenly (timeChanceHumans p) := by
  refine ⟨fun S μ a b δa δb x y m hμ ha hb hδa hδb e hm h => ?_,
    fun S μ a b δa δb x y m hμ ha hb hδa hδb e hm h => ?_,
    fun S μ a b δa δb x y m hμ ha hb hδa hδb e hm h => ?_⟩
  · obtain ⟨c, hc⟩ := support_nonempty hμ
    obtain ⟨s, hs⟩ := exists_spends c
    have h1 : ∀ s, aggLow p.ξ (profile
        ((a, fun s => x s - δa) ::ₘ (b, fun s => y s + δb) ::ₘ m) s) <
          aggLow p.ξ (profile ((a, x) ::ₘ (b, y) ::ₘ m) s) := fun s => by
      rw [aggLow_pair, aggLow_pair]
      linarith [transfer_lt p.ξ_pos ha hb hδa hδb e (h s)]
    exact htc_lt p hμ (peopled_cons ha _ (peopled_cons hb _ hm).pos)
      (peopled_cons ha _ (peopled_cons hb _ hm).pos) (fun s => (h1 s).le) ⟨c, hc, hs⟩ (h1 s)
  · obtain ⟨c, hc⟩ := support_nonempty hμ
    have h1 : ∀ c ∈ μ.support, timeHumansChance p S (Meas.pure c) ((a, x) ::ₘ (b, y) ::ₘ m) <
        timeHumansChance p S (Meas.pure c)
          ((a, fun s => x s - δa) ::ₘ (b, fun s => y s + δb) ::ₘ m) := fun c hc => by
      have hc := hμ.timed c hc
      obtain ⟨e1, e2, e3⟩ := ownPower_shift_le p (pure_ok hc) (x := x) (t := -δa) h
      refine (thc_livesSure p).transferLives S c a b δa δb x _ y _ m hc ha hb hδa hδb e hm ?_ ?_ ?_
      · rw [alone, alone, single_thc, single_thc]; exact e1
      · rw [alone, alone, single_thc, single_thc]; exact e2
      · rw [alone, alone, single_thc, single_thc]; exact e3
    have h2 := fun c hc => (h1 c hc).le
    have h3 := h1 c hc
    simp only [timeHumansChance, overChance_pure p.θ_pos.ne'] at h2 h3
    exact overChance_lt p.θ_pos hμ.prob h2 hc h3
  · obtain ⟨e1, e2, e3⟩ := ownPower_shift_le p hμ (x := x) (t := -δa) h
    have hP := fun u v : S → ℝ => (peopled_cons ha u (peopled_cons hb v hm).pos).map
      fun z : S → ℝ => ownPower p μ z
    refine (overHumans_lt p.ξ_pos (hP _ _) (hP _ _)).2 ?_
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, aggLow_cons,
      aggLow_cons, aggLow_cons, aggLow_cons, ← add_assoc, ← add_assoc, add_lt_add_iff_right]
    show a * lowOf p.ξ (ownPower p μ fun s => x s + -δa) +
      b * lowOf p.ξ (ownPower p μ fun s => y s + δb) < _
    rw [e1, e2]
    exact transfer_lt p.ξ_pos ha hb hδa hδb e e3

/-- **The metric of the published note**: a transfer in one situation and an even transfer raise it
for all its numbers; a transfer of own long-term power raises it exactly for `ξ = η`; a gain of the
weaker outweighs every loss of the stronger exactly from `1/ξ` bits on, in one situation for all its
numbers, and for own long-term power only with `ξ = η`.

* `p`: the numbers `ξ`, `η`, `κ`, `r`
* `g`: the size of a gain

The result is the five verdicts. -/
theorem noteLong_transfers (p : LongPar) (g : ℝ) : AxiomTransferMoment (noteLong p) ∧
    AxiomTransferEvenly (noteLong p) ∧ (AxiomTransferLives (noteLong p) ↔ p.ξ = p.η) ∧
    (AxiomWeakerFirst g (noteLong p) ↔ 1 ≤ p.ξ * g) ∧
    (AxiomWeakerFirstLives g (noteLong p) ↔ p.ξ = p.η ∧ 1 ≤ p.ξ * g) :=
  ⟨htc_transferMoment (noteExps p), (orders_transferEvenly (noteExps p)).1,
    htc_transferLives_iff (noteExps p), htc_weakerFirst_iff (noteExps p) g,
    htc_weakerFirstLives_iff (noteExps p) g⟩

end Pool

end SafeAgents

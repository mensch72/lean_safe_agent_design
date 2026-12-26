import Trial.AxiomPool.OptionsRedundant

/-!
# The pool of axioms: no choice, luck, and chance before a choice (trial, for review)

**No choice.** Three axioms say that what a human gets without a choice is no power, and each has a
weaker reading. For the note's metric the three strict readings hold under the same condition:
`ζ = 1`, and all waypoints equally far in time. With `ζ > 1` reliability counts, so that a sure
outcome gives more power than a lottery although neither is a choice.

| Axiom | the note's metric | a metric that fails |
|---|---|---|
| `AxiomSameFate`: sure outcomes of equal volume and time | holds | the chance of one outcome |
| `AxiomNoChoice`: all lotteries | exactly if `ζ = 1` and equal times | |
| `AxiomLeastPower`: no choice is least power | exactly if `ζ = 1` and equal times | |
| `AxiomDissimilar`: one number of difference for pairs | exactly if `ζ = 1` and equal times | |

**Chance before a choice.** Chance decides which menu comes, and the human sees it. In the note the
result of the move of chance is a waypoint of its own (`Tree.chance`). Then the axioms hold for
every `ζ`. If the result is no waypoint, so that the capabilities for later goals are averages over
it (`Menu.mix`), they hold exactly for `ζ = 1`.

| Axiom | the note's metric | a metric that fails |
|---|---|---|
| `AxiomChanceFirst`: the same chance does not change a comparison | holds | the longest play |
| `AxiomChanceAverage`: the mean of the values, up to two constants | holds | the longest play |
| `AxiomChanceHidden`, `AxiomChanceLinear`: the same for `Menu.mix` | exactly if `ζ = 1` | |
| `AxiomFailure`: the same chance of a failure | holds if the failure is no waypoint | `surely` |

If the failure counts as a waypoint, `AxiomFailure` holds exactly for `ζ = 1`
(`failure_waypoint_iff`, for two outcomes of equal volume and time).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `Tree.chance`, `Tree.longest`, the axioms.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births

namespace Pool

variable {Ω : Type} [Fintype Ω]

/-! ### The axioms on no choice -/

/-- **without a choice, power is the same whatever the one thing is that will happen**, in the
reading on sure outcomes: the two outcomes have equal volumes and come equally late. The strict
reading, with luck, is `AxiomNoChoice`.

* `t`: a number for each outcome
* `Ω`: the outcomes (implicit), finitely many
* `w`: the volumes, `t`: the discount factors of the times of the outcomes
* `X`: the metric of menus

The axiom quantifies over two outcomes `y` and `z`. The result is a proposition. -/
def AxiomSameFate (w t : Ω → ℝ) (X : Menu Ω → ℝ) : Prop := ∀ y z, w y = w z → t y = t z →
  X (Menu.single (sureOf y)) = X (Menu.single (sureOf z))

/-- **without a choice, power is the same whatever lottery decides what will happen.**

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes (implicit), finitely many
* `X`: the metric of menus

The axiom quantifies over two laws `p` and `q`. The result is a proposition. -/
def AxiomNoChoice (X : Menu Ω → ℝ) : Prop := ∀ p q : Ω → ℝ, (Menu.single p).Ok →
  (Menu.single q).Ok → X (Menu.single p) = X (Menu.single q)

/-- **no choice is least power**: whatever happens to a human without a choice, it has at most the
power of a human with any menu on the same outcomes.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes (implicit), finitely many
* `X`: the metric of menus

The axiom quantifies over the law `p` of what happens without a choice, and the menu `M`. The
result is a proposition. -/
def AxiomLeastPower (X : Menu Ω → ℝ) : Prop := ∀ (p : Ω → ℝ) (M : Menu Ω), (Menu.single p).Ok →
  M.Ok → X (Menu.single p) ≤ X M

/-- **one number of difference decides about pairs of options**: the more two options differ, the
more power the pair gives. An option differs from itself equally little, whatever option it is.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes (implicit), finitely many
* `X`: the metric of menus

The axiom asks for a number `d p q` for all laws, with `d p p` the same for all `p`; it quantifies
over two pairs of options. The result is a proposition. -/
def AxiomDissimilar (X : Menu Ω → ℝ) : Prop := ∃ d : (Ω → ℝ) → (Ω → ℝ) → ℝ,
  (∀ p q, (Menu.single p).Ok → (Menu.single q).Ok → d p p = d q q) ∧
    ∀ p q p' q', (Menu.single p).Ok → (Menu.single q).Ok → (Menu.single p').Ok →
      (Menu.single q').Ok →
        (X ((Menu.single p).add q) ≤ X ((Menu.single p').add q') ↔ d p q ≤ d p' q')

/-- **no choice is least power exactly if all situations without a choice are equal and a choice
does not lower power**, for every metric.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `X`: the metric

The result is the equivalence. -/
theorem leastPower_iff (X : Menu Ω → ℝ) :
    AxiomLeastPower X ↔ AxiomNoChoice X ∧ AxiomChoiceHelps X :=
  ⟨fun H => ⟨fun p q hp hq => le_antisymm (H p _ hp hq) (H q _ hq hp),
      fun M i hM => H _ M (fun _ => hM i) hM⟩,
    fun ⟨H, h⟩ p M hp hM => by
      obtain ⟨i⟩ := M.ne
      exact (H p (M.law i) hp fun _ => hM i).le.trans (h M i hM)⟩

/-- if one number of difference decides about pairs, and copies add nothing, then all situations
without a choice are equal.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `H`, `hC`: `Pool.AxiomDissimilar X`; `Pool.AxiomCopy X`
* `X`: the metric, with `H`: a number of difference decides, and `hC`: copies add nothing

The result is the axiom. -/
theorem AxiomDissimilar.noChoice {X : Menu Ω → ℝ} (H : AxiomDissimilar X) (hC : AxiomCopy X) :
    AxiomNoChoice X := fun p q hp hq => by
  obtain ⟨d, h1, h2⟩ := H
  have h3 := (h2 p p q q hp hp hq hq).2 (h1 p q hp hq).le
  have h4 := (h2 q q p p hq hq hp hp).2 (h1 q p hq hp).le
  rw [← hC _ () hp, ← hC _ () hq]
  exact le_antisymm h3 h4

/-! ### The note's metric without a choice -/

/-- two chances of one half count as much as a sure goal exactly for `ζ = 1`.

* `ζ`: the exponent (implicit)

The result is the equivalence. -/
theorem two_half_iff {ζ : ℝ} : 2 * (1 / 2 : ℝ) ^ ζ = 1 ↔ ζ = 1 := by
  refine ⟨fun h => ?_, fun h => by rw [h, Real.rpow_one]; norm_num⟩
  rcases lt_trichotomy ζ 1 with h1 | h1 | h1
  · have h2 := Real.rpow_lt_rpow_of_exponent_gt (x := 1 / 2) (by norm_num) (by norm_num) h1
    rw [Real.rpow_one] at h2
    linarith
  · exact h1
  · linarith [half_rpow_lt h1]

/-- the count of a sure waypoint: 1 for to stay, and the weight of the waypoint.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `t`: a number for each outcome (implicit)
* `hζ`, `ht`: `0 < ζ`; `∀ (y : Ω), 0 ≤ t y`
* `ζ`: the exponent, with `hζ`: positive
* `w`: the volumes, `t`: the discount factors, with `ht`: not negative
* `y`: the waypoint

The result is the equation. -/
theorem count_sureOf {ζ : ℝ} (hζ : 0 < ζ) (w : Ω → ℝ) {t : Ω → ℝ} (ht : ∀ y, 0 ≤ t y) (y : Ω) :
    goalCount ζ (stepGoals w t) (Menu.single (sureOf y)) = 1 + w y ^ (1 - ζ) * t y ^ ζ := by
  rw [goalCount_step ζ w ht (ok_sureOf y), Finset.sum_eq_single y]
  · rw [reach_single, sureOf_self, mul_one]
  · intro z _ h
    rw [reach_single, sureOf_ne h, mul_zero, Real.zero_rpow hζ.ne', mul_zero]
  · exact fun h => absurd (Finset.mem_univ y) h

/-- the count for `ζ = 1`: the volumes drop out.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `t`: a number for each outcome (implicit)
* `ht`, `hM`: `∀ (y : Ω), 0 ≤ t y`; `M.Ok`
* `w`: the volumes, `t`: the discount factors, with `ht`: not negative
* `M`: the menu, with `hM`: its options are probability laws

The result is the equation. -/
theorem count_exponent_one (w : Ω → ℝ) {t : Ω → ℝ} (ht : ∀ y, 0 ≤ t y) {M : Menu Ω} (hM : M.Ok) :
    goalCount 1 (stepGoals w t) M = 1 + ∑ y, t y * M.reach y := by
  rw [goalCount_step 1 w ht hM]
  simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one]

/-- **two sure waypoints of equal volume and time give equal power.**

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hw`, `ht`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 ≤ t y ∧ t y ≤ 1`
* `ζ`: the exponent, with `hζ`: positive
* `w`: the volumes, with `hw`: positive
* `t`: the discount factors, with `ht`: between 0 and 1

The result is the axiom. -/
theorem note_sameFate {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y)
    (ht : ∀ y, 0 ≤ t y ∧ t y ≤ 1) : AxiomSameFate w t (noteMenu ζ w t) := fun y z h1 h2 =>
  (options_eq_iff hζ (stepGoals_ok hw ht) (options_stays_step w t) (ok_sureOf y)
    (ok_sureOf z)).2 (by
      rw [count_sureOf hζ w (fun y => (ht y).1), count_sureOf hζ w (fun y => (ht y).1), h1, h2])

/-- **the note's metric does not count luck exactly if `ζ = 1` and all waypoints are equally far in
time.** For every other `ζ` a sure waypoint and a lottery give unequal power.

* `[Fintype Ω]`, `[Nontrivial Ω]`: `Ω` is finite; `Ω` has at least two elements
* `hζ`, `hw`, `ht`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 < t y ∧ t y ≤ 1`
* `Ω`: the waypoints, at least two
* `ζ`: the exponent, with `hζ`: positive
* `w`: the volumes, with `hw`: positive
* `t`: the discount factors, with `ht`: positive and at most 1

The result is the equivalence. -/
theorem note_noChoice_iff [Nontrivial Ω] {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y)
    (ht : ∀ y, 0 < t y ∧ t y ≤ 1) :
    AxiomNoChoice (noteMenu ζ w t) ↔ ζ = 1 ∧ ∀ y z, t y = t z := by
  have h0 : ∀ y, 0 ≤ t y := fun y => (ht y).1.le
  have hG := stepGoals_ok hw fun y => ⟨h0 y, (ht y).2⟩
  have hS := options_stays_step w t
  constructor
  · intro H
    have hc : ∀ p q, (Menu.single p).Ok → (Menu.single q).Ok →
        goalCount ζ (stepGoals w t) (Menu.single p) = goalCount ζ (stepGoals w t) (Menu.single q) :=
      fun p q hp hq => (options_eq_iff hζ hG hS hp hq).1 (H p q hp hq)
    have ha : ∀ y z, w y ^ (1 - ζ) * t y ^ ζ = w z ^ (1 - ζ) * t z ^ ζ := fun y z => by
      have h := hc _ _ (ok_sureOf y) (ok_sureOf z)
      rw [count_sureOf hζ w h0, count_sureOf hζ w h0] at h
      exact add_left_cancel h
    obtain ⟨y, z, hn⟩ := exists_pair_ne Ω
    have hp := ok_between (ok_sureOf y) (ok_sureOf z) (c := 1 / 2) (by norm_num) (by norm_num)
    have h := hc _ _ (ok_sureOf y) hp
    rw [count_sureOf hζ w h0, goalCount_step ζ w h0 hp, Fintype.sum_eq_add y z hn] at h
    · rw [reach_single, reach_single, sureOf_self, sureOf_self, sureOf_ne hn, sureOf_ne hn.symm,
        show (1 / 2 : ℝ) * 1 + (1 - 1 / 2) * 0 = 1 / 2 by norm_num,
        show (1 / 2 : ℝ) * 0 + (1 - 1 / 2) * 1 = 1 / 2 by norm_num,
        Real.mul_rpow (h0 y) (by norm_num), Real.mul_rpow (h0 z) (by norm_num), ← mul_assoc,
        ← mul_assoc, ha z y, ← mul_add, ← two_mul] at h
      have hpos : 0 < w y ^ (1 - ζ) * t y ^ ζ :=
        mul_pos (Real.rpow_pos_of_pos (hw y) _) (Real.rpow_pos_of_pos (ht y).1 _)
      have h1 : ζ = 1 := two_half_iff.1 (mul_left_cancel₀ hpos.ne'
        ((add_left_cancel h).symm.trans (mul_one _).symm))
      refine ⟨h1, fun a b => ?_⟩
      have h2 := ha a b
      rw [h1] at h2
      simpa using h2
    · intro x hx
      rw [reach_single, sureOf_ne hx.1, sureOf_ne hx.2, mul_zero, mul_zero, add_zero, mul_zero,
        Real.zero_rpow hζ.ne', mul_zero]
  · rintro ⟨rfl, h⟩ p q hp hq
    refine (options_eq_iff hζ hG hS hp hq).2 ?_
    obtain ⟨y⟩ : Nonempty Ω := inferInstance
    have hs : ∀ l : Ω → ℝ, (Menu.single l).Ok →
        goalCount 1 (stepGoals w t) (Menu.single l) = 1 + t y := fun l hl => by
      have hl1 : ∑ z, l z = 1 := (hl ()).2
      rw [count_exponent_one w h0 hl]
      simp only [reach_single, fun z => h z y]
      rw [← Finset.mul_sum, hl1, mul_one]
    rw [hs p hp, hs q hq]

/-- **for the note's metric no choice is least power exactly if `ζ = 1` and all waypoints are
equally far in time.**

* `[Fintype Ω]`, `[Nontrivial Ω]`: `Ω` is finite; `Ω` has at least two elements
* `hζ`, `hw`, `ht`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 < t y ∧ t y ≤ 1`
* `Ω`, `ζ`, `w`, `t`: as in `note_noChoice_iff`

The result is the equivalence. -/
theorem note_leastPower_iff [Nontrivial Ω] {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y)
    (ht : ∀ y, 0 < t y ∧ t y ≤ 1) :
    AxiomLeastPower (noteMenu ζ w t) ↔ ζ = 1 ∧ ∀ y z, t y = t z := by
  rw [leastPower_iff, note_noChoice_iff hζ hw ht, and_iff_left
    (note_options hζ hw fun y => ⟨(ht y).1.le, (ht y).2⟩).2.2.2.2.2.2.1]

/-- **for the note's metric one number of difference decides about pairs of options exactly if
`ζ = 1` and all waypoints are equally far in time.** The number is then half of the sum of the
differences of the probabilities (the distance of total variation).

* `[Fintype Ω]`, `[Nontrivial Ω]`: `Ω` is finite; `Ω` has at least two elements
* `hζ`, `hw`, `ht`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 < t y ∧ t y ≤ 1`
* `Ω`, `ζ`, `w`, `t`: as in `note_noChoice_iff`

The result is the equivalence. -/
theorem note_dissimilar_iff [Nontrivial Ω] {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y)
    (ht : ∀ y, 0 < t y ∧ t y ≤ 1) :
    AxiomDissimilar (noteMenu ζ w t) ↔ ζ = 1 ∧ ∀ y z, t y = t z := by
  have h0 : ∀ y, 0 ≤ t y := fun y => (ht y).1.le
  have ht' : ∀ y, 0 ≤ t y ∧ t y ≤ 1 := fun y => ⟨h0 y, (ht y).2⟩
  refine ⟨fun H => (note_noChoice_iff hζ hw ht).1
    (H.noChoice (note_options hζ hw ht').2.2.2.2.2.1), ?_⟩
  rintro ⟨rfl, h⟩
  obtain ⟨y⟩ : Nonempty Ω := inferInstance
  have hs : ∀ p q : Ω → ℝ, (Menu.single p).Ok → (Menu.single q).Ok →
      goalCount 1 (stepGoals w t) ((Menu.single p).add q)
        = 1 + t y * (1 + (∑ z, |p z - q z|) / 2) := fun p q hp hq => by
    have hp1 : ∑ z, p z = 1 := (hp ()).2
    have hq1 : ∑ z, q z = 1 := (hq ()).2
    have hm : ∀ z, max (p z) (q z) = (p z + q z + |p z - q z|) / 2 := fun z => by
      rcases le_total (p z) (q z) with h | h
      · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]; ring
      · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]; ring
    rw [count_exponent_one w h0 (ok_add hp hq)]
    simp only [reach_add, reach_single, fun z => h z y, hm]
    rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, hp1,
      hq1]
    ring
  refine ⟨fun p q => (∑ z, |p z - q z|) / 2, fun p q _ _ => by simp,
    fun p q p' q' hp hq hp' hq' => ?_⟩
  refine (options_le_iff hζ (stepGoals_ok hw ht') (options_stays_step w t)
    (ok_add hp hq) (ok_add hp' hq')).trans ?_
  rw [hs p q hp hq, hs p' q' hp' hq', add_le_add_iff_left, mul_le_mul_iff_right₀ (ht y).1,
    add_le_add_iff_left]

/-- **a sure outcome can give more power than a choice between two different lotteries** if `ζ > 1`:
two outcomes of equal volume and time.

* `hζ`: `1 < ζ`
* `ζ`: the exponent, with `hζ`: greater than 1

The result is the existence of the two lotteries `p` and `q`. -/
theorem sure_above_choice {ζ : ℝ} (hζ : 1 < ζ) : ∃ p q : Bool → ℝ, (Menu.single p).Ok ∧
    (Menu.single q).Ok ∧ p ≠ q ∧ noteMenu ζ (fun _ => 1) (fun _ => 1) ((Menu.single p).add q)
      < noteMenu ζ (fun _ => 1) (fun _ => 1) (Menu.single (sureOf true)) := by
  have hz : 0 < ζ := zero_lt_one.trans hζ
  set x : ℝ := (1 / 2 : ℝ) ^ ζ⁻¹ with hx
  have h1 : 1 / 2 < x := by
    have h := Real.rpow_lt_rpow_of_exponent_gt (x := 1 / 2) (by norm_num) (by norm_num)
      (inv_lt_one_of_one_lt₀ hζ)
    rwa [Real.rpow_one] at h
  have h2 : x < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (inv_pos.2 hz)
  have h3 : x ^ ζ = 1 / 2 := Real.rpow_inv_rpow (by norm_num) hz.ne'
  have hp : (Menu.single fun _ : Bool => (1 / 2 : ℝ)).Ok :=
    Menu.ok_single (fun _ => by norm_num) (by norm_num)
  let q : Bool → ℝ := fun b => if b then x else 1 - x
  have q1 : q true = x := by simp [q]
  have q2 : q false = 1 - x := by simp [q]
  have hq : (Menu.single q).Ok :=
    Menu.ok_single (fun b => by cases b <;> simp only [q1, q2] <;> linarith)
      (by rw [Fintype.sum_bool, q1, q2]; ring)
  refine ⟨_, _, hp, hq, fun e => ?_, ?_⟩
  · exact h1.ne ((congrFun e true).trans q1)
  · refine (options_lt_iff hz (stepGoals_ok (fun _ => one_pos) fun _ => ⟨zero_le_one, le_rfl⟩)
      (options_stays_step _ _) (ok_add hp hq) (ok_sureOf true)).2 ?_
    rw [options_count_plain ζ (ok_add hp hq), options_count_plain ζ (ok_sureOf true)]
    have h4 : max (1 / 2 : ℝ) x = x := max_eq_right h1.le
    have h5 : max (1 / 2 : ℝ) (1 - x) = 1 / 2 := max_eq_left (by linarith)
    simp only [reach_add, reach_single, Fintype.sum_bool, sureOf_self,
      sureOf_ne Bool.false_ne_true, q1, q2, h4, h5, h3, Real.one_rpow, Real.zero_rpow hz.ne']
    linarith [half_rpow_lt hζ]

/-- **the chance of one outcome is not the same for all sure outcomes** of equal volume and time.

The result is the negation. -/
theorem oneOutcome_notSameFate :
    ¬ AxiomSameFate (fun _ => 1) (fun _ => 1) fun M : Menu Bool => M.reach true := fun H => by
  have h := H true false rfl rfl
  beta_reduce at h
  rw [reach_single, reach_single, sureOf_self, sureOf_ne (by simp)] at h
  exact one_ne_zero h

/-! ### Chance before a choice, with its result as a waypoint -/

omit [Fintype Ω] in
/-- **a move of chance whose result is a waypoint**: one round without a choice, after which the
human sees what came.

* `[Fintype Y]`: `Y` is finite
* `d`: a number for each waypoint
* `Y`: the possible results (implicit), finitely many
* `p`: the probability of each
* `w`: the volume of each, `d`: the time until each
* `next`: how it goes on after each

The result is a decision tree. -/
def Tree.chance {Y : Type} [Fintype Y] (p w d : Y → ℝ) (next : Y → Tree) : Tree :=
  .round Y (Menu.single p) w d next

/-- **the number of rounds of the longest play**: a metric that reads only how long it can go on.

* the argument: the tree

The result is a natural number. -/
def Tree.longest : Tree → ℕ
  | .stop => 0
  | @round _ _ _ _ _ next => 1 + Finset.univ.sup fun y => (next y).longest

/-- **the same move of chance before two situations does not change which gives more power.** The
result of the move is a waypoint; what comes after its other results is the same on both sides.

* `X`: the metric of trees

The axiom quantifies over the results `Y` with probabilities `p`, volumes `w` and times `d`, two
families of trees `next` and `next'` that come after them, and the result `y` of positive
probability after which they differ. The result is a proposition. -/
def AxiomChanceFirst (X : Tree → ℝ) : Prop := ∀ (Y : Type) [Fintype Y] (p w d : Y → ℝ)
  (next next' : Y → Tree) (y : Y), (Tree.chance p w d next).Ok → (Tree.chance p w d next').Ok →
    0 < p y → (∀ z, z ≠ y → next' z = next z) →
      (X (Tree.chance p w d next) ≤ X (Tree.chance p w d next') ↔ X (next y) ≤ X (next' y))

/-- **the value of a move of chance is the mean of the values that follow**, on some scale and up to
a fixed amount and a fixed factor. In this reading the results of the move share the volume of one
waypoint in proportion to their probabilities and take no time: the note splits a waypoint in this
way at a hand-over.

* `X`: the metric of trees

The axiom asks for an increasing scale `f`, an amount `a` and a factor `b > 0`; it quantifies over
the results `Y` with positive probabilities `p` and the trees `next` after them. The result is a
proposition. -/
def AxiomChanceAverage (X : Tree → ℝ) : Prop := ∃ (f : ℝ → ℝ) (a b : ℝ), StrictMono f ∧ 0 < b ∧
  ∀ (Y : Type) [Fintype Y] (p : Y → ℝ) (next : Y → Tree), (Menu.single p).Ok → (∀ y, 0 < p y) →
    (∀ y, (next y).Ok) →
      f (X (Tree.chance p p (fun _ => 0) next)) = a + b * ∑ y, p y * f (X (next y))

/-- **the note's metric keeps every comparison behind a move of chance**, for every exponent.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the discount rate

The result is the axiom. -/
theorem note_chanceFirst {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) : AxiomChanceFirst (Tree.power ζ r) := by
  classical
  intro Y _ p w d next next' y hT hT' hp h
  rw [Tree.power_le_iff hζ r hT hT', Tree.power_le_iff hζ r (hT.2.2.2 y) (hT'.2.2.2 y)]
  simp only [Tree.chance, Tree.count, reach_single]
  rw [add_le_add_iff_left, ← Finset.add_sum_erase _ _ (Finset.mem_univ y),
    ← Finset.add_sum_erase _ (fun z => w z ^ (1 - ζ) * (expFactor r (d z) * p z) ^ ζ
      * (next' z).count ζ r) (Finset.mem_univ y),
    Finset.sum_congr rfl fun z hz => by rw [← h z (Finset.ne_of_mem_erase hz)],
    add_le_add_iff_right]
  exact mul_le_mul_iff_right₀ (mul_pos (Real.rpow_pos_of_pos (hT.2.1 y) _)
    (Real.rpow_pos_of_pos (mul_pos (Real.exp_pos _) hp) _))

/-- the count of a tree is `2` to the power `ζ` times the power of the tree.

* `hζ`, `hT`: `0 < ζ`; `T.Ok`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the discount rate
* `T`: the tree, with `hT`: its data are in order

The result is the equation. -/
theorem Tree.two_rpow_power {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) {T : Tree} (hT : T.Ok) :
    (2 : ℝ) ^ (ζ * T.power ζ r) = T.count ζ r := by
  rw [Tree.power, ← mul_assoc, mul_one_div_cancel hζ.ne', one_mul,
    Real.rpow_logb two_pos (by norm_num) (Tree.count_pos ζ r hT)]

/-- **on the scale of the count the note's value of a move of chance is the mean of the values that
follow, plus 1 for to stay before the move**, for every exponent.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the discount rate

The result is the axiom, with the scale `x ↦ 2^(ζ x)`, the amount 1 and the factor 1. -/
theorem note_chanceAverage {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) : AxiomChanceAverage (Tree.power ζ r) := by
  refine ⟨fun x => (2 : ℝ) ^ (ζ * x), 1, 1, fun x y h =>
    (Real.rpow_lt_rpow_left_iff one_lt_two).2 (mul_lt_mul_of_pos_left h hζ), one_pos, ?_⟩
  intro Y _ p next hp h0 hn
  have hT : (Tree.chance p p (fun _ => 0) next).Ok := ⟨hp, h0, fun _ => le_rfl, hn⟩
  beta_reduce
  simp only [Tree.two_rpow_power hζ r hT, fun y => Tree.two_rpow_power hζ r (hn y)]
  have hd : expFactor r 0 = 1 := by simp [expFactor]
  simp only [Tree.chance, Tree.count, reach_single, hd, one_mul]
  refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
  rw [← Real.rpow_add (h0 y), sub_add_cancel, Real.rpow_one]

/-- **the longest play fails both axioms**: a long play after one result hides what follows after
the others.

The result is the conjunction of the two negations. -/
theorem longest_fails : ¬ AxiomChanceFirst (fun T => (T.longest : ℝ)) ∧
    ¬ AxiomChanceAverage fun T => (T.longest : ℝ) := by
  let one : Tree := .chance (Y := Unit) (fun _ => 1) (fun _ => 1) (fun _ => 0) fun _ => .stop
  let mixed : Bool → Tree := fun b => if b then .stop else one
  have o1 : one.longest = 1 := by simp [one, Tree.chance, Tree.longest]
  have o2 : (Tree.stop).longest = 0 := by simp [Tree.longest]
  have hone : one.Ok := ⟨Menu.ok_single (fun _ => zero_le_one) (by simp), fun _ => one_pos,
    fun _ => le_rfl, fun _ => trivial⟩
  have hmix : ∀ b, (mixed b).Ok := fun b => by cases b; exacts [hone, trivial]
  have hc : ∀ (p w d : Bool → ℝ) (n : Bool → Tree),
      (Tree.chance p w d n).longest = 1 + max (n true).longest (n false).longest :=
    fun p w d n => by simp [Tree.chance, Tree.longest]
  have hE : ∀ x : ℝ, 0 < x → x < 1 → (Menu.single fun b : Bool => if b then x else 1 - x).Ok :=
    fun x h0 h1 => Menu.ok_single (fun b => by cases b <;> simp <;> linarith) (by simp)
  constructor
  · intro H
    have hp := hE (1 / 2) (by norm_num) (by norm_num)
    have h := (H Bool _ (fun _ => 1) (fun _ => 0) (fun _ => one) mixed true
      ⟨hp, fun _ => one_pos, fun _ => le_rfl, fun _ => hone⟩
      ⟨hp, fun _ => one_pos, fun _ => le_rfl, hmix⟩ (by norm_num) fun z hz => by
        cases z
        exacts [rfl, absurd rfl hz]).1 (by beta_reduce; rw [hc, hc]; simp [mixed, o1, o2])
    simp [mixed, o1, o2] at h
    linarith
  · rintro ⟨f, a, b, hf, hb, h⟩
    have h1 : ∀ x : ℝ, 0 < x → x < 1 → f 2 = a + b * (x * f 0 + (1 - x) * f 1) :=
      fun x h0 h1 => by
        have h2 := h Bool _ mixed (hE x h0 h1) (fun b => by cases b <;> simp <;> linarith) hmix
        beta_reduce at h2
        rw [hc, Fintype.sum_bool] at h2
        simpa [mixed, o1, o2] using h2
    have h2 := h1 (1 / 2) (by norm_num) (by norm_num)
    have h3 := h1 (1 / 4) (by norm_num) (by norm_num)
    have h4 : f 0 < f 1 := hf zero_lt_one
    nlinarith [mul_pos hb (sub_pos.2 h4)]

/-! ### Chance before a choice, with its result as no waypoint -/

/-- **the same move of chance before two menus does not change which gives more power**, where the
result of the move is no waypoint: a goal reads only the final outcome.

* `X`: the metric, for all sets of outcomes

The axiom quantifies over the outcomes `Ω` with volumes `w` and discount factors `t`, the menus `M`
and `L`, the menu `K` that comes otherwise, and the probability `c` that `K` does not come. The
result is a proposition. -/
def AxiomChanceHidden (X : MenuMetric) : Prop := ∀ (Ω : Type) [Fintype Ω] (w t : Ω → ℝ)
  (M L K : Menu Ω) (c : ℝ), (∀ y, 0 < w y) → (∀ y, 0 < t y ∧ t y ≤ 1) → M.Ok → L.Ok → K.Ok →
    0 < c → c ≤ 1 → (X Ω w t (Menu.mix c M K) ≤ X Ω w t (Menu.mix c L K) ↔ X Ω w t M ≤ X Ω w t L)

/-- **the value of a move of chance is the mean of the values that follow**, on some scale, where
the result of the move is no waypoint.

* `X`: the metric, for all sets of outcomes

The axiom asks for an increasing scale `f`; it quantifies over the outcomes `Ω` with volumes `w` and
discount factors `t`, the menus `M` and `L`, and the probability `c` of the first. The result is a
proposition. -/
def AxiomChanceLinear (X : MenuMetric) : Prop := ∃ f : ℝ → ℝ, StrictMono f ∧
  ∀ (Ω : Type) [Fintype Ω] (w t : Ω → ℝ) (M L : Menu Ω) (c : ℝ), (∀ y, 0 < w y) →
    (∀ y, 0 < t y ∧ t y ≤ 1) → M.Ok → L.Ok → 0 ≤ c → c ≤ 1 →
      f (X Ω w t (Menu.mix c M L)) = c * f (X Ω w t M) + (1 - c) * f (X Ω w t L)

/-- **the same probability of a failure does not change which menu gives more power.**

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes (implicit), finitely many
* `f`: the failure
* `X`: the metric of menus

The axiom quantifies over the menus `M` and `L` and the probability `c` that the failure does not
come. The result is a proposition. -/
def AxiomFailure (f : Ω) (X : Menu Ω → ℝ) : Prop := ∀ (M L : Menu Ω) (c : ℝ), M.Ok → L.Ok →
  0 < c → c ≤ 1 → (X (Menu.mix c M (Menu.single (sureOf f)))
    ≤ X (Menu.mix c L (Menu.single (sureOf f))) ↔ X M ≤ X L)

/-- if the value is a mean on some scale, the same move of chance changes no comparison.

* `H`: `Pool.AxiomChanceLinear X`
* `X`: the metric, with `H`: its value is a mean on some scale

The result is the axiom. -/
theorem AxiomChanceLinear.hidden {X : MenuMetric} (H : AxiomChanceLinear X) :
    AxiomChanceHidden X := by
  obtain ⟨f, hf, h⟩ := H
  intro Ω _ w t M L K c hw ht hM hL hK h0 h1
  refine hf.le_iff_le.symm.trans (Iff.trans ?_ hf.le_iff_le)
  rw [h Ω w t M K c hw ht hM hK h0.le h1,
    h Ω w t L K c hw ht hL hK h0.le h1, add_le_add_iff_right, mul_le_mul_iff_right₀ h0]

/-- the example behind the conditions: two sure outcomes give equal power; if after the same move of
chance they still do, where the chance 1/2 leads to the second one, then `ζ = 1`.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive
* `H`: the move of chance changes no comparison, for two outcomes of equal volume and time

The result is the equation. -/
theorem chance_forces_one {ζ : ℝ} (hζ : 0 < ζ) (H : ∀ M L : Menu Bool, M.Ok → L.Ok →
    (noteMenu ζ (fun _ => 1) (fun _ => 1) (Menu.mix (1 / 2) M (Menu.single (sureOf false)))
      ≤ noteMenu ζ (fun _ => 1) (fun _ => 1) (Menu.mix (1 / 2) L (Menu.single (sureOf false)))
      ↔ noteMenu ζ (fun _ => 1) (fun _ => 1) M ≤ noteMenu ζ (fun _ => 1) (fun _ => 1) L)) :
    ζ = 1 := by
  have hG := stepGoals_ok (Ω := Bool) (fun _ => one_pos) fun _ => ⟨zero_le_one, le_refl (1 : ℝ)⟩
  have hS := options_stays_step (Ω := Bool) (fun _ => 1) fun _ => 1
  have hT := ok_sureOf true
  have hF := ok_sureOf false
  have e := note_sameFate (Ω := Bool) hζ (fun _ => one_pos)
    (fun _ => ⟨zero_le_one, le_refl (1 : ℝ)⟩) true false rfl rfl
  have h1 := le_antisymm ((H _ _ hT hF).2 e.le) ((H _ _ hF hT).2 e.ge)
  have hA : (Menu.mix (1 / 2) (Menu.single (sureOf true)) (Menu.single (sureOf false))).Ok :=
    hT.mix (by norm_num) (by norm_num) hF
  have hB : (Menu.mix (1 / 2) (Menu.single (sureOf false)) (Menu.single (sureOf false))).Ok :=
    hF.mix (by norm_num) (by norm_num) hF
  have h2 := (options_eq_iff hζ hG hS hA hB).1 h1
  have a1 : sureOf true true = 1 := sureOf_self true
  have a2 : sureOf true false = 0 := sureOf_ne (by simp)
  have a3 : sureOf false true = 0 := sureOf_ne (by simp)
  have a4 : sureOf false false = 1 := sureOf_self false
  have hm : ∀ (M L : Menu Bool) (y : Bool), (Menu.mix (1 / 2) M L).reach y
      = 1 / 2 * M.reach y + (1 - 1 / 2) * L.reach y := reach_mix (by norm_num) (by norm_num)
  rw [options_count_plain ζ hA, options_count_plain ζ hB, Fintype.sum_bool, Fintype.sum_bool, hm,
    hm, hm, hm, reach_single, reach_single, reach_single, reach_single, a1, a2, a3, a4,
    show (1 / 2 : ℝ) * 1 + (1 - 1 / 2) * 0 = 1 / 2 by norm_num,
    show (1 / 2 : ℝ) * 0 + (1 - 1 / 2) * 1 = 1 / 2 by norm_num,
    show (1 / 2 : ℝ) * 0 + (1 - 1 / 2) * 0 = 0 by norm_num,
    show (1 / 2 : ℝ) * 1 + (1 - 1 / 2) * 1 = 1 by norm_num, Real.one_rpow,
    Real.zero_rpow hζ.ne'] at h2
  exact two_half_iff.1 (by linarith)

/-- **where the result of the move of chance is no waypoint, the note's value is a mean exactly for
`ζ = 1`**, and then on the scale of the count.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result is the equivalence of the two axioms with `ζ = 1`. -/
theorem note_chanceHidden_iff {ζ : ℝ} (hζ : 0 < ζ) :
    (AxiomChanceHidden (noteMetric ζ) ↔ ζ = 1) ∧ (AxiomChanceLinear (noteMetric ζ) ↔ ζ = 1) := by
  have h1 : AxiomChanceHidden (noteMetric ζ) → ζ = 1 := fun H => chance_forces_one hζ
    fun M L hM hL => H Bool (fun _ => 1) (fun _ => 1) M L _ (1 / 2) (fun _ => one_pos)
      (fun _ => ⟨one_pos, le_rfl⟩) hM hL (ok_sureOf false) (by norm_num) (by norm_num)
  have h2 : ζ = 1 → AxiomChanceLinear (noteMetric ζ) := by
    rintro rfl
    refine ⟨fun x => (2 : ℝ) ^ (1 * x), fun x y h => (Real.rpow_lt_rpow_left_iff one_lt_two).2
      (by linarith), ?_⟩
    intro Ω _ w t M L c hw ht hM hL h0 hc
    have hG := stepGoals_ok hw fun y => ⟨(ht y).1.le, (ht y).2⟩
    have hS := options_stays_step w t
    have key : ∀ {K : Menu Ω}, K.Ok → (2 : ℝ) ^ (1 * noteMetric 1 Ω w t K)
        = 1 + ∑ y, t y * K.reach y := fun hK =>
      (two_rpow_goalPower one_ne_zero (options_count_pos 1 hG hS hK)).trans
        (count_exponent_one w (fun y => (ht y).1.le) hK)
    beta_reduce
    rw [key (hM.mix h0 hc hL), key hM, key hL]
    simp only [reach_mix h0 hc]
    have hs : ∑ y, t y * (c * M.reach y + (1 - c) * L.reach y)
        = c * ∑ y, t y * M.reach y + (1 - c) * ∑ y, t y * L.reach y := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [hs]
    ring
  exact ⟨⟨h1, fun h => (h2 h).hidden⟩, fun H => h1 H.hidden, h2⟩

/-- **a failure that is no waypoint changes no comparison of the note's metric**, for every
exponent: its discount factor is 0, so that the count has no term for it, and it attains no goal but
to stay.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hw`, `ht`, `hf`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 ≤ t y ∧ t y ≤ 1`; `t f = 0`
* `ζ`: the exponent, with `hζ`: positive
* `w`: the volumes, with `hw`: positive
* `t`: the discount factors, with `ht`: between 0 and 1
* `f`: the failure, with `hf`: its factor is 0

The result is the axiom. -/
theorem note_failure {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y)
    (ht : ∀ y, 0 ≤ t y ∧ t y ≤ 1) {f : Ω} (hf : t f = 0) : AxiomFailure f (noteMenu ζ w t) := by
  intro M L c hM hL h0 h1
  have hG := stepGoals_ok hw ht
  have hS := options_stays_step w t
  have hF := ok_sureOf f
  have key : ∀ {K : Menu Ω}, K.Ok →
      goalCount ζ (stepGoals w t) (Menu.mix c K (Menu.single (sureOf f)))
        = 1 + c ^ ζ * ∑ y, w y ^ (1 - ζ) * (t y * K.reach y) ^ ζ := fun {K} hK => by
    rw [goalCount_step ζ w (fun y => (ht y).1) (hK.mix h0.le h1 hF), Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
    have h2 : t y * (Menu.mix c K (Menu.single (sureOf f))).reach y = c * (t y * K.reach y) := by
      rw [reach_mix h0.le h1, reach_single]
      by_cases h : y = f
      · rw [h, hf, zero_mul, zero_mul, mul_zero]
      · rw [sureOf_ne h]; ring
    rw [h2, Real.mul_rpow h0.le (mul_nonneg (ht y).1 (K.reach_nonneg hK y))]
    ring
  refine (options_le_iff hζ hG hS (hM.mix h0.le h1 hF) (hL.mix h0.le h1 hF)).trans
    (Iff.trans ?_ (options_le_iff hζ hG hS hM hL).symm)
  rw [key hM, key hL, goalCount_step ζ w (fun y => (ht y).1) hM,
    goalCount_step ζ w (fun y => (ht y).1) hL, add_le_add_iff_left, add_le_add_iff_left,
    mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos h0 _)]

/-- **a failure that counts as a waypoint changes no comparison exactly for `ζ = 1`**, for two
outcomes of equal volume and time.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result is the equivalence. -/
theorem failure_waypoint_iff {ζ : ℝ} (hζ : 0 < ζ) :
    AxiomFailure false (noteMenu ζ (fun _ => 1) fun _ => 1) ↔ ζ = 1 :=
  ⟨fun H => chance_forces_one hζ fun M L hM hL => H M L (1 / 2) hM hL (by norm_num) (by norm_num),
    fun h M L c hM hL h0 h1 => (note_chanceHidden_iff hζ).1.2 h Bool (fun _ => 1) (fun _ => 1) M L _
      c (fun _ => one_pos) (fun _ => ⟨one_pos, le_rfl⟩) hM hL (ok_sureOf false) h0 h1⟩

/-- **the number of outcomes that can be made sure does not survive a failure**: with any chance of
a failure nothing is sure any more.

The result is the negation. -/
theorem surely_not_failure : ¬ AxiomFailure (2 : Fin 3) (surely (Ω := Fin 3)) := fun H => by
  have hL := ok_add (ok_sureOf (0 : Fin 3)) (ok_sureOf 1)
  have h := H ((Menu.single (sureOf 0)).add (sureOf 1)) (Menu.single (sureOf 0)) (1 / 2) hL
    (ok_sureOf 0) (by norm_num) (by norm_num)
  have hm : ∀ (M L : Menu (Fin 3)) (y : Fin 3), (Menu.mix (1 / 2) M L).reach y
      = 1 / 2 * M.reach y + (1 - 1 / 2) * L.reach y := reach_mix (by norm_num) (by norm_num)
  simp only [surely, Fin.sum_univ_three, hm, reach_add, reach_single, sureOf] at h
  norm_num at h

end Pool

end SafeAgents

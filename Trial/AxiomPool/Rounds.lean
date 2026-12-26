import Trial.AxiomPool.Rewriting

/-!
# The pool of axioms: several rounds, recursion and horizon (trial, for review)

Operations on the decision trees of one person (`Tree`), and two axioms that need no goals.

* `AxiomNextPowers`: **power depends only on the next round and on the powers that can come after
  it.**
* `AxiomHorizon`: **if the world goes on after some ends, power now does not fall.**

**Verdicts** for the metric of the published note over several rounds, `Tree.power ζ r` with
`ζ > 0`:

| Axiom | the note's metric | another version |
|---|---|---|
| `AxiomNextPowers` | holds | fails for a look-ahead of two rounds |
| `AxiomHorizon` | holds | fails if only complete plays count (`ζ > 1`) |

**Operations**: `Tree.attach` (after each complete play another tree follows), `Tree.delay`
(everything comes later), `Tree.pass` (a move without choice and chance in front), `Tree.cut` (the
first rounds), `Tree.hall` (a choice among doors), each with its count.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `Tree.attach`, `Tree.delay`, `Tree.pass`, `Tree.cut`, the axioms.
-/

namespace SafeAgents

open WholeAgg WholeLow

namespace Pool

/-! ### Small games -/

open Classical in
/-- **doors**: one option for each waypoint, and it leads there for sure.

* `[Fintype Y]`, `[Nonempty Y]`: `Y` is finite; `Y` is not empty
* `Y`: the waypoints, finitely many and at least one

The result is a menu. -/
noncomputable def doors (Y : Type) [Fintype Y] [Nonempty Y] : Menu Y where
  Opt := Y
  law := fun i y => if y = i then 1 else 0

/-- the options of `doors` are probability laws, and every waypoint can be reached for sure.

* `[Fintype Y]`, `[Nonempty Y]`: `Y` is finite; `Y` is not empty
* `Y`: the waypoints, finitely many and at least one

The result is the pair of the two properties. -/
theorem doors_spec (Y : Type) [Fintype Y] [Nonempty Y] :
    (doors Y).Ok ∧ ∀ y, (doors Y).reach y = 1 := by
  classical
  have h : (doors Y).Ok := fun (i : Y) => ⟨fun y => by
    show 0 ≤ if y = i then (1 : ℝ) else 0
    split_ifs <;> norm_num, by
    show ∑ y, (if y = i then (1 : ℝ) else 0) = 1
    simp⟩
  exact ⟨h, fun y => reach_eq_one h ⟨y, ite_eq_left rfl⟩⟩

/-- the menu with one sure outcome is a menu, and the outcome has the reach 1. -/
theorem only_spec : only.Ok ∧ ∀ y, only.reach y = 1 :=
  ⟨Menu.ok_single (fun _ => zero_le_one) (by simp),
    fun y => le_antisymm (Menu.reach_le fun _ => le_rfl) (only.le_reach y ())⟩

namespace Tree

/-! ### The count of a round -/

section
variable {Y : Type} [Fintype Y]

/-- **the factor of a waypoint** in the note's count: the count that comes after the waypoint is
multiplied by it.

* `Y`: the waypoints, finitely many (implicit)
* `ζ`, `r`: the exponent and the rate of discounting
* `M`: the menu of the round
* `w`, `d`: the volumes of the waypoints and the times until them
* `y`: the waypoint

The result is `w_y^(1−ζ) (e^(−r d_y) max_a P(y|a))^ζ`, a real. -/
noncomputable def factor (ζ r : ℝ) (M : Menu Y) (w d : Y → ℝ) (y : Y) : ℝ :=
  w y ^ (1 - ζ) * (expFactor r (d y) * M.reach y) ^ ζ

/-- the count of a round with the factors of its waypoints.

* `[Fintype Y]`: `Y` is finite
* `Y`: the waypoints, finitely many (implicit)
* `ζ`, `r`: the exponent and the rate of discounting
* `M`, `w`, `d`, `next`: the round

The result is the equation. -/
theorem count_round (ζ r : ℝ) (M : Menu Y) (w d : Y → ℝ) (next : Y → Tree) :
    (round Y M w d next).count ζ r = 1 + ∑ y, factor ζ r M w d y * (next y).count ζ r := rfl

/-- the factor of a waypoint is not negative.

* `[Fintype Y]`: `Y` is finite
* `hM`, `hw`: `M.Ok`; `∀ (y : Y), 0 < w y`
* `Y`: the waypoints, finitely many (implicit)
* `ζ`, `r`: the exponent and the rate of discounting
* `M`: the menu, with `hM`: probability laws
* `w`: the volumes, with `hw`: positive
* `d`: the times
* `y`: the waypoint

The result is the inequality. -/
theorem factor_nonneg (ζ r : ℝ) {M : Menu Y} (hM : M.Ok) {w : Y → ℝ} (hw : ∀ y, 0 < w y)
    (d : Y → ℝ) (y : Y) : 0 ≤ factor ζ r M w d y :=
  mul_nonneg (Real.rpow_nonneg (hw y).le _)
    (Real.rpow_nonneg (mul_nonneg (Real.exp_pos _).le (Menu.reach_nonneg hM y)) _)

/-- some waypoint of a round has a positive factor: something must happen.

* `[Fintype Y]`: `Y` is finite
* `hM`, `hw`: `M.Ok`; `∀ (y : Y), 0 < w y`
* `Y`: the waypoints, finitely many (implicit)
* `ζ`, `r`: the exponent and the rate of discounting
* `M`: the menu, with `hM`: probability laws
* `w`: the volumes, with `hw`: positive
* `d`: the times

The result is such a waypoint. -/
theorem exists_factor_pos (ζ r : ℝ) {M : Menu Y} (hM : M.Ok) {w : Y → ℝ} (hw : ∀ y, 0 < w y)
    (d : Y → ℝ) : ∃ y, 0 < factor ζ r M w d y := by
  obtain ⟨i⟩ := M.ne
  obtain ⟨y, hy⟩ : ∃ y, 0 < M.law i y := by
    by_contra h
    have h0 := Finset.sum_nonpos fun y (_ : y ∈ Finset.univ) => not_lt.1 fun hy => h ⟨y, hy⟩
    exact absurd ((hM i).2.symm.le.trans h0) (by norm_num)
  exact ⟨y, mul_pos (Real.rpow_pos_of_pos (hw y) _) (Real.rpow_pos_of_pos
    (mul_pos (Real.exp_pos _) (hy.trans_le (M.le_reach y i))) _)⟩

/-- the count of a round does not fall if none of the counts after it falls.

* `[Fintype Y]`: `Y` is finite
* `hM`, `hw`: `M.Ok`; `∀ (y : Y), 0 < w y`
* `h`: `∀ (y : Y), Pool.Tree.count ζ r (next y) ≤ Pool.Tree.count ζ r (next' y)`
* `Y`: the waypoints, finitely many (implicit)
* `ζ`, `r`: the exponent and the rate of discounting
* `M`, `w`, `d`: the round (implicit), with `hM`, `hw`: probability laws, positive volumes
* `next`, `next'`: two ways to go on, with `h`: the counts of the second are at least as large

The result is the inequality. -/
theorem count_round_mono (ζ r : ℝ) {M : Menu Y} (hM : M.Ok) {w : Y → ℝ} (hw : ∀ y, 0 < w y)
    {d : Y → ℝ} {next next' : Y → Tree} (h : ∀ y, (next y).count ζ r ≤ (next' y).count ζ r) :
    (round Y M w d next).count ζ r ≤ (round Y M w d next').count ζ r :=
  add_le_add le_rfl (Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (h y) (factor_nonneg ζ r hM hw d y))

end

/-- the count is more than 1 as soon as something comes.

* `hT`, `h`: `T.Ok`; `T ≠ Pool.Tree.stop`
* `ζ`, `r`: the exponent and the rate of discounting
* `T`: the tree, with `hT`: probability laws, positive volumes, no negative time, and `h`: it is not
  at its end

The result is the inequality. -/
theorem one_lt_count (ζ r : ℝ) {T : Tree} (hT : T.Ok) (h : T ≠ stop) : 1 < T.count ζ r := by
  cases T with
  | stop => exact absurd rfl h
  | round Y M w d next =>
    obtain ⟨y, hy⟩ := exists_factor_pos ζ r hT.1 hT.2.1 d
    exact lt_add_of_pos_right 1 (Finset.sum_pos' (fun y _ => mul_nonneg
      (factor_nonneg ζ r hT.1 hT.2.1 d y) (count_pos ζ r (hT.2.2.2 y)).le)
        ⟨y, Finset.mem_univ y, mul_pos hy (count_pos ζ r (hT.2.2.2 y))⟩)

/-- less power is a lower count.

* `hζ`, `hT`, `hT'`: `0 < ζ`; `T.Ok`; `T'.Ok`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the rate of discounting
* `T`, `T'`: the trees, with `hT`, `hT'`: probability laws, positive volumes, no negative time

The result is the equivalence. -/
theorem power_lt_iff {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) {T T' : Tree} (hT : T.Ok) (hT' : T'.Ok) :
    T.power ζ r < T'.power ζ r ↔ T.count ζ r < T'.count ζ r :=
  lt_iff_lt_of_le_iff_le (power_le_iff hζ r hT' hT)

/-! ### Operations on trees -/

/-- **the world goes on after an end**: after each complete play another tree follows.

* `T`: the tree
* the second argument: the tree that follows after each complete play

The result is a tree. -/
def attach : (T : Tree) → (T.Play → Tree) → Tree
  | .stop, f => f ()
  | @round Y _ M w d next, f => @round Y _ M w d fun y => (next y).attach fun x => f ⟨y, x⟩

/-- **everything comes later**: the time until each first waypoint grows. At the end nothing comes,
so nothing changes there.

* `δ`: by how much
* the last argument: the tree

The result is a tree. -/
def delay (δ : ℝ) : Tree → Tree
  | .stop => .stop
  | @round Y _ M w d next => @round Y _ M w (fun y => δ + d y) next

/-- **a passage in front**: a move of its own without choice and chance, which ends at a waypoint of
its own.

* `v`: the volume of this waypoint
* `δ`: the time until it
* `T`: the tree that follows

The result is a tree. -/
noncomputable def pass (v δ : ℝ) (T : Tree) : Tree :=
  round Unit only (fun _ => v) (fun _ => δ) fun _ => T

/-- **the first rounds of a tree**; what comes after them is left out.

* the first argument: the number of rounds
* the second argument: the tree

The result is a tree. -/
def cut : ℕ → Tree → Tree
  | 0, _ => .stop
  | _ + 1, .stop => .stop
  | n + 1, @round Y _ M w d next => @round Y _ M w d fun y => cut n (next y)

/-- **a hall with doors**: a choice among waypoints of volume 1, after which nothing comes.

* `[Fintype Y]`, `[Nonempty Y]`: `Y` is finite; `Y` is not empty
* `Y`: the waypoints, finitely many and at least one
* `δ`: the time until each of them

The result is a tree. -/
noncomputable def hall (Y : Type) [Fintype Y] [Nonempty Y] (δ : ℝ) : Tree :=
  oneRound (doors Y) (fun _ => 1) fun _ => δ

/-- the operations keep probability laws, positive volumes and times that are not negative.

* `hT`, `hf`: `T.Ok`; `∀ (x : T.Play), (f x).Ok`
* `T`: the tree, with `hT`: probability laws, positive volumes, no negative time
* `f`: what follows after each complete play, with `hf`: the same property

The result is the property of the longer tree. -/
theorem Ok.attach {T : Tree} (hT : T.Ok) {f : T.Play → Tree} (hf : ∀ x, (f x).Ok) :
    (T.attach f).Ok := by
  induction T with
  | stop => exact hf ()
  | round Y M w d next ih =>
    exact ⟨hT.1, hT.2.1, hT.2.2.1, fun y => ih y (hT.2.2.2 y) fun x => hf ⟨y, x⟩⟩

/-- a delayed tree keeps the property.

* `hT`, `hδ`: `T.Ok`; `0 ≤ δ`
* `T`: the tree, with `hT`: probability laws, positive volumes, no negative time
* `δ`: the delay, with `hδ`: not negative

The result is the property. -/
theorem Ok.delay {T : Tree} (hT : T.Ok) {δ : ℝ} (hδ : 0 ≤ δ) : (T.delay δ).Ok := by
  cases T with
  | stop => trivial
  | round Y M w d next => exact ⟨hT.1, hT.2.1, fun y => add_nonneg hδ (hT.2.2.1 y), hT.2.2.2⟩

/-- a tree after a passage keeps the property.

* `hT`, `hv`, `hδ`: `T.Ok`; `0 < v`; `0 ≤ δ`
* `T`: the tree, with `hT`: probability laws, positive volumes, no negative time
* `v`: the volume of the passage, with `hv`: positive
* `δ`: its time, with `hδ`: not negative

The result is the property. -/
theorem Ok.pass {T : Tree} (hT : T.Ok) {v δ : ℝ} (hv : 0 < v) (hδ : 0 ≤ δ) : (T.pass v δ).Ok :=
  ⟨only_spec.1, fun _ => hv, fun _ => hδ, fun _ => hT⟩

/-- a hall has the property.

* `[Fintype Y]`, `[Nonempty Y]`: `Y` is finite; `Y` is not empty
* `hδ`: `0 ≤ δ`
* `Y`: the waypoints, finitely many and at least one
* `δ`: the time until each, with `hδ`: not negative

The result is the property. -/
theorem ok_hall (Y : Type) [Fintype Y] [Nonempty Y] {δ : ℝ} (hδ : 0 ≤ δ) : (hall Y δ).Ok :=
  ⟨(doors_spec Y).1, fun _ => one_pos, fun _ => hδ, fun _ => trivial⟩

/-- **the count of a delayed tree**: to stay counts 1 as before, and all the rest is multiplied by
`e^(−r δ ζ)`.

* `hT`: `T.Ok`
* `ζ`, `r`: the exponent and the rate of discounting
* `δ`: the delay
* `T`: the tree, with `hT`: probability laws, positive volumes, no negative time

The result is the equation. -/
theorem count_delay (ζ r δ : ℝ) {T : Tree} (hT : T.Ok) :
    (T.delay δ).count ζ r = 1 + expFactor r δ ^ ζ * (T.count ζ r - 1) := by
  cases T with
  | stop => simp [delay, count]
  | round Y M w d next =>
    rw [delay, count_round, count_round, add_sub_cancel_left, Finset.mul_sum]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun y _ => ?_)
    have hp : ∀ a, 0 ≤ expFactor r a := fun a => (Real.exp_pos _).le
    rw [factor, factor, expFactor_add, mul_assoc (expFactor r δ),
      Real.mul_rpow (hp δ) (mul_nonneg (hp _) (Menu.reach_nonneg hT.1 y))]
    ring

/-- **the count after a passage**: the passage is a further waypoint.

* `ζ`, `r`: the exponent and the rate of discounting
* `v`, `δ`: the volume and the time of the passage
* `T`: the tree that follows

The result is the equation. -/
theorem count_pass (ζ r v δ : ℝ) (T : Tree) :
    (T.pass v δ).count ζ r = 1 + v ^ (1 - ζ) * expFactor r δ ^ ζ * T.count ζ r := by
  rw [pass, count_round, Fintype.sum_unique, factor, only_spec.2, mul_one]

/-- the count of a hall: 1 for staying, and the same for each door.

* `[Fintype Y]`, `[Nonempty Y]`: `Y` is finite; `Y` is not empty
* `ζ`, `r`: the exponent and the rate of discounting
* `Y`: the waypoints, finitely many and at least one
* `δ`: the time until each

The result is the equation. -/
theorem count_hall (ζ r : ℝ) (Y : Type) [Fintype Y] [Nonempty Y] (δ : ℝ) :
    (hall Y δ).count ζ r = 1 + Fintype.card Y * expFactor r δ ^ ζ := by
  show 1 + ∑ y : Y, factor ζ r (doors Y) (fun _ => 1) (fun _ => δ) y * 1 = _
  simp [factor, (doors_spec Y).2]

/-- the end has only the end as its first rounds.

* `n`: the number of rounds

The result is the equation. -/
theorem cut_stop (n : ℕ) : cut n stop = stop := by cases n <;> rfl

/-- **the count does not fall if the world goes on.**

* `hT`, `hf`: `T.Ok`; `∀ (x : T.Play), (f x).Ok`
* `ζ`, `r`: the exponent and the rate of discounting
* `T`: the tree, with `hT`: probability laws, positive volumes, no negative time
* `f`: what follows after each complete play, with `hf`: the same property

The result is the inequality. -/
theorem count_le_attach (ζ r : ℝ) {T : Tree} (hT : T.Ok) {f : T.Play → Tree}
    (hf : ∀ x, (f x).Ok) : T.count ζ r ≤ (T.attach f).count ζ r := by
  induction T with
  | stop => exact one_le_count ζ r (hf ())
  | round Y M w d next ih =>
    exact count_round_mono ζ r hT.1 hT.2.1 fun y => ih y (hT.2.2.2 y) fun x => hf ⟨y, x⟩

end Tree

/-! ### Recursion -/

/-- **Power depends only on the next round and on the powers that can come after it.** Two trees
with the same next round, in which every waypoint is followed by the same power, have the same
power.

* `X`: the power of a tree

The axiom quantifies over the round `Y`, `M`, `w`, `d` and two ways `next`, `next'` to go on. The
result is a proposition. -/
def AxiomNextPowers (X : Tree → ℝ) : Prop := ∀ (Y : Type) [Fintype Y] (M : Menu Y) (w d : Y → ℝ)
  (next next' : Y → Tree), (Tree.round Y M w d next).Ok → (Tree.round Y M w d next').Ok →
    (∀ y, X (next y) = X (next' y)) → X (.round Y M w d next) = X (.round Y M w d next')

/-- **the note's metric meets it**: its count is computed backwards, round by round.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the rate of discounting

The result is the axiom. -/
theorem note_nextPowers {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) : AxiomNextPowers (Tree.power ζ r) :=
  fun Y _ M w d next next' hT hT' h => by
    refine (Tree.power_eq_iff hζ r hT hT').2 ?_
    rw [Tree.count_round, Tree.count_round]
    exact congrArg (1 + ·) (Finset.sum_congr rfl fun y _ => by
      rw [(Tree.power_eq_iff hζ r (hT.2.2.2 y) (hT'.2.2.2 y)).1 (h y)])

/-- **a look-ahead of two rounds fails it.** After one sure landing comes either a hall with two
doors or two sure landings one after the other. Both have the count 3, but of the second only the
first landing lies within the look-ahead.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the rate of discounting

The result is the negation of the axiom for the note's metric on the first two rounds. -/
theorem not_lookahead_nextPowers {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) :
    ¬ AxiomNextPowers fun T => (T.cut 2).power ζ r := fun H => by
  have hs : Tree.stop.Ok := trivial
  have k1 : (Tree.stop.pass 1 0).Ok := hs.pass one_pos le_rfl
  have k2 : ((Tree.stop.pass 1 0).pass 1 0).Ok := k1.pass one_pos le_rfl
  have k3 : (Tree.hall Bool 0).Ok := Tree.ok_hall Bool le_rfl
  have c1 : (Tree.stop.pass 1 0).count ζ r = 2 := by
    rw [Tree.count_pass, Tree.count, expFactor_zero]; norm_num
  have c2 : ((Tree.stop.pass 1 0).pass 1 0).count ζ r = 3 := by
    rw [Tree.count_pass, c1, expFactor_zero]; norm_num
  have c3 : (Tree.hall Bool 0).count ζ r = 3 := by
    rw [Tree.count_hall, expFactor_zero]; norm_num
  have h := H Unit only (fun _ => 1) (fun _ => 0) (fun _ => Tree.hall Bool 0)
    (fun _ => (Tree.stop.pass 1 0).pass 1 0) (k3.pass one_pos le_rfl) (k2.pass one_pos le_rfl)
    fun _ => (Tree.power_eq_iff hζ r k3 k2).2 (c3.trans c2.symm)
  have h' := (Tree.power_eq_iff hζ r (k3.pass one_pos le_rfl) (k1.pass one_pos le_rfl)).1 h
  rw [Tree.count_pass, Tree.count_pass, c3, c1, expFactor_zero] at h'
  norm_num at h'

/-! ### The horizon -/

/-- **If the world goes on after some ends, power now does not fall.**

* `X`: the power of a tree

The axiom quantifies over the tree `T` and the trees `f x` that follow after its complete plays `x`
(`Tree.stop` where nothing follows). The result is a proposition. -/
def AxiomHorizon (X : Tree → ℝ) : Prop := ∀ (T : Tree) (f : T.Play → Tree), T.Ok →
  (∀ x, (f x).Ok) → X T ≤ X (T.attach f)

/-- **the note's metric meets it.**

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the rate of discounting

The result is the axiom. -/
theorem note_horizon {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) : AxiomHorizon (Tree.power ζ r) :=
  fun _ _ hT hf => (Tree.power_le_iff hζ r hT (hT.attach hf)).2 (Tree.count_le_attach ζ r hT hf)

/-- **the power that counts complete plays only fails it**: a sure landing of volume 1 counts 1; if
it is followed by a sure landing of volume 2, the only complete play counts `2^(1−ζ) < 1`.

* `hζ`: `1 < ζ`
* `ζ`: the exponent, with `hζ`: more than 1
* `r`: the rate of discounting

The result is the negation of the axiom. -/
theorem not_endPower_horizon {ζ : ℝ} (hζ : 1 < ζ) (r : ℝ) : ¬ AxiomHorizon (Tree.endPower ζ r) :=
  fun H => by
    have hs : Tree.stop.Ok := trivial
    have h := H (Tree.stop.pass 1 0) (fun _ => Tree.stop.pass 2 0) (hs.pass one_pos le_rfl)
      fun _ => hs.pass two_pos le_rfl
    have e : ∀ (v : ℝ) (T : Tree), (T.pass v 0).endCount ζ r = v ^ (1 - ζ) * T.endCount ζ r :=
      fun v T => by
        show ∑ y : Unit, v ^ (1 - ζ) * (expFactor r 0 * only.reach y) ^ ζ * T.endCount ζ r = _
        rw [Fintype.sum_unique, only_spec.2, expFactor_zero, mul_one, Real.one_rpow, mul_one]
    have e' : ((Tree.stop.pass 1 0).attach fun _ => Tree.stop.pass 2 0)
        = (Tree.stop.pass 2 0).pass 1 0 := rfl
    rw [e', Tree.endPower, Tree.endPower, e, e, e, Tree.endCount, Real.one_rpow, one_mul, one_mul,
      mul_one, mul_le_mul_iff_right₀ (one_div_pos.2 (one_pos.trans hζ)), Real.logb_one] at h
    exact absurd h (not_le.2 (Real.logb_neg one_lt_two (Real.rpow_pos_of_pos two_pos _)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))))

end Pool

end SafeAgents

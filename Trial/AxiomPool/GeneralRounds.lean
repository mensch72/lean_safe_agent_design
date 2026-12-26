import Trial.AxiomPool.Rounds

/-!
# The pool of axioms without goals: from one round to several (trial, for review)

Several axioms of the pool speak of a choice in one round, while their sentences speak of a person
who acts over some time. The files `GeneralRounds….lean` state them for games of several rounds.
This file holds the tools.

* `onOneRound r X`: a metric `X` on games, read on games of one round. With it each general axiom is
  shown to imply the one for one round.
* `nextRound X`: a metric on games that looks at the next round only. So a metric that fails an
  axiom for one round gives a metric that fails the general one.
* `count_worth`: for the metric of the note, a round with games after it counts as one round in
  which the discount factor of each landing is multiplied by `V^(1/ζ)`, where `V` is the count of
  the game that comes after the landing. So the verdicts for one round carry over (`worth_le_iff`).
* `Tree.Somewhere R` and `Tree.WithinReach R`: a change of a given kind is made at any number of
  places of a game, or at one place that can be reached. `Tree.Somewhere.count_le`,
  `Tree.Somewhere.count_eq` and `Tree.WithinReach.count_lt` lead back to the change at one place.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `timeFor`, `onOneRound`, `nextRound`, `worth`, `Tree.Somewhere`, `Tree.WithinReach`.
-/

namespace SafeAgents

namespace Pool

/-! ### Metrics on games and metrics on one round -/

/-- **the waiting time that has a given discount factor.**

* `r`: the discount rate
* `t`: the discount factor

The result is the time `−ln t / r`. -/
noncomputable def timeFor (r t : ℝ) : ℝ := -Real.log t / r

/-- the waiting time has this discount factor.

* `hr`, `ht`: `0 < r`; `0 < t`
* `r`: the discount rate (implicit), with `hr`: positive
* `t`: the discount factor (implicit), with `ht`: positive

The result is the equation `e^(−r d) = t` for this time `d`. -/
theorem timeFor_spec {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 < t) : expFactor r (timeFor r t) = t := by
  rw [expFactor, timeFor, mul_div_cancel₀ _ hr.ne', neg_neg, Real.exp_log ht]

/-- the waiting time is not negative.

* `hr`, `ht`: `0 ≤ r`; `0 < t ∧ t ≤ 1`
* `r`: the discount rate (implicit), with `hr`: not negative
* `t`: the discount factor (implicit), with `ht`: positive and at most 1

The result is the inequality. -/
theorem timeFor_nonneg {r : ℝ} (hr : 0 ≤ r) {t : ℝ} (ht : 0 < t ∧ t ≤ 1) : 0 ≤ timeFor r t :=
  div_nonneg (neg_nonneg.2 (Real.log_nonpos ht.1.le ht.2)) hr

/-- a smaller discount factor belongs to a longer time.

* `hr`, `h0`, `h`: `0 ≤ r`; `0 < t'`; `t' ≤ t`
* `r`: the discount rate (implicit), with `hr`: not negative
* `t`, `t'`: the discount factors (implicit), with `h0`: the second is positive, and `h`: it is at
  most the first

The result is the inequality for the times. -/
theorem timeFor_anti {r : ℝ} (hr : 0 ≤ r) {t t' : ℝ} (h0 : 0 < t') (h : t' ≤ t) :
    timeFor r t ≤ timeFor r t' :=
  div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log h0 h)) hr

/-- **a metric on games, read on games of one round.** The waiting time of each landing is the time
that has the given discount factor.

* `r`: the discount rate
* `X`: the metric on games

The result is a metric on menus with volumes and discount factors. -/
noncomputable def onOneRound (r : ℝ) (X : Tree → ℝ) : MenuMetric :=
  fun _ _ w t M => X (.oneRound M w fun y => timeFor r (t y))

/-- **on one round the metric of the note for games is the metric of the note for menus.**

* `[Fintype Ω]`: `Ω` is finite
* `hr`, `ht`, `hM`: `0 < r`; `∀ (y : Ω), 0 < t y`; `M.Ok`
* `ζ`: the exponent
* `r`: the discount rate (implicit), with `hr`: positive
* `Ω`: the outcomes, finitely many (implicit)
* `w`: the volumes
* `t`: the discount factors (implicit), with `ht`: positive
* `M`: the menu (implicit), with `hM`: its options are probability laws

The result is the equation. -/
theorem onOneRound_power (ζ : ℝ) {r : ℝ} (hr : 0 < r) {Ω : Type} [Fintype Ω] (w : Ω → ℝ)
    {t : Ω → ℝ} (ht : ∀ y, 0 < t y) {M : Menu Ω} (hM : M.Ok) :
    onOneRound r (Tree.power ζ r) Ω w t M = noteMetric ζ Ω w t M := by
  show (Tree.oneRound M w fun y => timeFor r (t y)).power ζ r = noteMenu ζ w t M
  rw [Tree.power_oneRound ζ r hM]
  congr 1
  exact funext fun y => timeFor_spec hr (ht y)

/-- **a metric that looks at the next round only**: a metric on menus, used on the menu of the next
round, with its volumes and without its times. When the game is over it is 0.

* `X`: the metric on menus
* the last argument is the game

The result is a real. -/
def nextRound (X : MenuMetric) : Tree → ℝ
  | .stop => 0
  | @Tree.round Y _ M w _ _ => X Y w (fun _ => 1) M

/-- a game of one round is in order.

* `[Fintype Ω]`: `Ω` is finite
* `hr`, `hw`, `ht`, `hM`: `0 ≤ r`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 < t y ∧ t y ≤ 1`; `M.Ok`
* `r`: the discount rate (implicit), with `hr`: not negative
* `Ω`: the outcomes, finitely many (implicit)
* `w`: the volumes, with `hw`: positive
* `t`: the discount factors, with `ht`: positive and at most 1
* `M`: the menu (implicit), with `hM`: its options are probability laws

The result is the property, for the waiting times with these discount factors. -/
theorem ok_oneRound {r : ℝ} (hr : 0 ≤ r) {Ω : Type} [Fintype Ω] {w t : Ω → ℝ} (hw : ∀ y, 0 < w y)
    (ht : ∀ y, 0 < t y ∧ t y ≤ 1) {M : Menu Ω} (hM : M.Ok) :
    (Tree.oneRound M w fun y => timeFor r (t y)).Ok :=
  ⟨hM, hw, fun y => timeFor_nonneg hr (ht y), fun _ => trivial⟩

/-- the power of a game of one round without waiting.

* `[Fintype Ω]`: `Ω` is finite
* `hM`: `M.Ok`
* `ζ`: the exponent
* `r`: the discount rate
* `Ω`: the outcomes, finitely many (implicit)
* `M`: the menu (implicit), with `hM`: its options are probability laws
* `w`: the volumes

The result: it is the metric of the note for the menu, with all discount factors 1. -/
theorem power_now (ζ r : ℝ) {Ω : Type} [Fintype Ω] {M : Menu Ω} (hM : M.Ok) (w : Ω → ℝ) :
    (Tree.oneRound M w fun _ => 0).power ζ r = noteMenu ζ w (fun _ => 1) M := by
  rw [Tree.power_oneRound ζ r hM, expFactor_zero]

/-- a smaller count is a smaller power, also if some volumes are 0.

* `hζ`: `0 < ζ`
* `h`: `1 ≤ Pool.Tree.count ζ r T' ∧ Pool.Tree.count ζ r T' ≤ Pool.Tree.count ζ r T`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `r`: the discount rate (implicit)
* `T`, `T'`: the games (implicit), with `h`: the count of the second is at least 1 and at most the
  count of the first

The result is the inequality of the powers. -/
theorem power_le_of_count {ζ : ℝ} (hζ : 0 < ζ) {r : ℝ} {T T' : Tree}
    (h : 1 ≤ T'.count ζ r ∧ T'.count ζ r ≤ T.count ζ r) : T'.power ζ r ≤ T.power ζ r :=
  mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two (one_pos.trans_le h.1) h.2)
    (one_div_pos.2 hζ).le

/-! ### A round with games after it counts as one round -/

/-- **the discount factor of a landing together with the game that comes after it.**

* `ζ`: the exponent
* `r`: the discount rate
* `c`: a factor for all landings
* `Y`: the landings (implicit)
* `d`: the waiting times
* `next`: the game after each landing
* `y`: the landing

The result is `c e^(−r d) V^(1/ζ)`, where `V` is the count of the game after the landing. -/
noncomputable def worth (ζ r c : ℝ) {Y : Type} (d : Y → ℝ) (next : Y → Tree) (y : Y) : ℝ :=
  c * (expFactor r (d y) * (next y).count ζ r ^ (1 / ζ))

/-- these discount factors are not negative.

* `hc`, `hn`: `0 ≤ c`; `∀ (y : Y), 0 ≤ Pool.Tree.count ζ r (next y)`
* `ζ`: the exponent
* `r`: the discount rate
* `c`: the factor for all landings (implicit), with `hc`: not negative
* `Y`: the landings (implicit)
* `d`: the waiting times
* `next`: the game after each landing (implicit), with `hn`: its count is not negative
* `y`: the landing

The result is the inequality. -/
theorem worth_nonneg (ζ r : ℝ) {c : ℝ} (hc : 0 ≤ c) {Y : Type} (d : Y → ℝ) {next : Y → Tree}
    (hn : ∀ y, 0 ≤ (next y).count ζ r) (y : Y) : 0 ≤ worth ζ r c d next y :=
  mul_nonneg hc (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hn y) _))

/-- **a round with games after it counts as one round** in which the discount factor of each landing
is multiplied by `V^(1/ζ)`, where `V` is the count of the game after the landing.

* `[Fintype Y]`: `Y` is finite
* `hζ`, `hc`, `hM`, `hn`: `0 < ζ`; `0 ≤ c`; `M.Ok`; `∀ (y : Y), 0 ≤ Pool.Tree.count ζ r (next y)`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `r`: the discount rate
* `c`: a factor for all landings (implicit), with `hc`: not negative
* `Y`: the landings, finitely many (implicit)
* `M`: the menu of the round (implicit), with `hM`: its options are probability laws
* `w`: the volumes
* `d`: the waiting times
* `next`: the game after each landing (implicit), with `hn`: its count is not negative

The result: the count of the one round is `1 + c^ζ (W − 1)`, where `W` is the count of the whole
game. -/
theorem count_worth {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) {c : ℝ} (hc : 0 ≤ c) {Y : Type} [Fintype Y]
    {M : Menu Y} (hM : M.Ok) (w d : Y → ℝ) {next : Y → Tree} (hn : ∀ y, 0 ≤ (next y).count ζ r) :
    goalCount ζ (stepGoals w (worth ζ r c d next)) M
      = 1 + c ^ ζ * ((Tree.round Y M w d next).count ζ r - 1) := by
  rw [goalCount_step ζ w (worth_nonneg ζ r hc d hn) hM, Tree.count_round, add_sub_cancel_left,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 : 0 ≤ expFactor r (d y) := (Real.exp_pos _).le
  have h2 := Menu.reach_nonneg hM y
  have h3 : 0 ≤ (next y).count ζ r ^ (1 / ζ) := Real.rpow_nonneg (hn y) _
  have e : worth ζ r c d next y * M.reach y
      = c * ((expFactor r (d y) * M.reach y) * (next y).count ζ r ^ (1 / ζ)) := by
    rw [worth]
    ring
  rw [e, Real.mul_rpow hc (mul_nonneg (mul_nonneg h1 h2) h3), Real.mul_rpow (mul_nonneg h1 h2) h3,
    ← Real.rpow_mul (hn y), one_div_mul_cancel hζ.ne', Real.rpow_one, Tree.factor]
  ring

/-- there is a factor for which these discount factors are at most 1.

* `[Fintype Y]`: `Y` is finite
* `hn`: `∀ (y : Y), (next y).Ok`
* `ζ`: the exponent
* `r`: the discount rate
* `Y`: the landings, finitely many (implicit)
* `d`: the waiting times
* `next`: the game after each landing (implicit), with `hn`: it is in order

The result is a positive factor for which they are positive and at most 1. -/
theorem exists_worth (ζ r : ℝ) {Y : Type} [Fintype Y] (d : Y → ℝ) {next : Y → Tree}
    (hn : ∀ y, (next y).Ok) :
    ∃ c, 0 < c ∧ ∀ y, 0 < worth ζ r c d next y ∧ worth ζ r c d next y ≤ 1 := by
  have h : ∀ y, 0 < expFactor r (d y) * (next y).count ζ r ^ (1 / ζ) := fun y =>
    mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (Tree.count_pos ζ r (hn y)) _)
  have hs : 0 < 1 + ∑ y, expFactor r (d y) * (next y).count ζ r ^ (1 / ζ) :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun y _ => (h y).le)
  refine ⟨_, inv_pos.2 hs, fun y => ⟨mul_pos (inv_pos.2 hs) (h y), ?_⟩⟩
  rw [worth, inv_mul_le_iff₀ hs, mul_one]
  exact (Finset.single_le_sum (fun y _ => (h y).le) (Finset.mem_univ y)).trans
    (le_add_of_nonneg_left zero_le_one)

/-- **with these discount factors the note's metric on menus compares the games.**

* `[Fintype Y]`, `[Fintype Y']`: `Y` is finite; `Y'` is finite
* `hζ`, `hc`: `0 < ζ`; `0 < c`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `r`: the discount rate
* `c`: the factor for all landings (implicit), with `hc`: positive
* `Y`, `Y'`: the landings of the two games, finitely many (implicit)
* `M`, `M'`: the menus of the next round (implicit)
* `w`, `w'`: its volumes (implicit)
* `d`, `d'`: its waiting times (implicit)
* `next`, `next'`: the games after the landings (implicit)
* `hT`, `hT'`: the games are in order

The result is the equivalence. -/
theorem worth_le_iff {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) {c : ℝ} (hc : 0 < c) {Y Y' : Type} [Fintype Y]
    [Fintype Y'] {M : Menu Y} {w d : Y → ℝ} {next : Y → Tree} {M' : Menu Y'} {w' d' : Y' → ℝ}
    {next' : Y' → Tree} (hT : (Tree.round Y M w d next).Ok)
    (hT' : (Tree.round Y' M' w' d' next').Ok) :
    noteMenu ζ w (worth ζ r c d next) M ≤ noteMenu ζ w' (worth ζ r c d' next') M' ↔
      (Tree.round Y M w d next).count ζ r ≤ (Tree.round Y' M' w' d' next').count ζ r := by
  have p := fun y => (Tree.count_pos ζ r (hT.2.2.2 y)).le
  have p' := fun y => (Tree.count_pos ζ r (hT'.2.2.2 y)).le
  have k : ∀ {Ω : Type} [Fintype Ω] {v s : Ω → ℝ} {L : Menu Ω}, (∀ y, 0 < v y) → (∀ y, 0 ≤ s y) →
      L.Ok → 0 < goalCount ζ (stepGoals v s) L := fun hv hs hL => by
    rw [goalCount_step ζ _ hs hL]
    exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun y _ => mul_nonneg
      (Real.rpow_nonneg (hv y).le _) (Real.rpow_nonneg (mul_nonneg (hs y)
        (Menu.reach_nonneg hL y)) _))
  rw [noteMenu, noteMenu, goalPower_le_iff hζ (k hT.2.1 (worth_nonneg ζ r hc.le d p) hT.1)
    (k hT'.2.1 (worth_nonneg ζ r hc.le d' p') hT'.1), count_worth hζ r hc.le hT.1 w d p,
    count_worth hζ r hc.le hT'.1 w' d' p', add_le_add_iff_left,
    mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hc ζ), sub_le_sub_iff_right]

/-! ### Changes at some places of a game -/

namespace Tree

/-- **one game comes from the other by changes of a given kind, at any number of places**, none of
which comes after another one in the game.

* `R`: the kind of change: which game may be put in the place of which

The result is a relation between two games. -/
inductive Somewhere (R : Tree → Tree → Prop) : Tree → Tree → Prop
  /-- nothing is changed.

  * `T`: the game -/
  | same (T : Tree) : Somewhere R T T
  /-- the change is made here, at the start of the game.

  * `h`: `R T T'`
  * `T`, `T'`: the old and the new game (implicit), with `h`: the change is of the given kind -/
  | here {T T' : Tree} (h : R T T') : Somewhere R T T'
  /-- the next round stays as it is, and changes are made after its landings.

  * `[Fintype Y]`: `Y` is finite
  * `h`: `∀ (y : Y), Pool.Tree.Somewhere R (next y) (next' y)`
  * `Y`: the landings of the next round, finitely many (implicit)
  * `M`: the menu of the next round
  * `w`: its volumes
  * `d`: its waiting times
  * `next`, `next'`: the old and the new games after its landings, with `h`: each new one comes from
    the old one by such changes -/
  | later {Y : Type} [Fintype Y] (M : Menu Y) (w d : Y → ℝ) (next next' : Y → Tree)
      (h : ∀ y, Somewhere R (next y) (next' y)) :
      Somewhere R (.round Y M w d next) (.round Y M w d next')

/-- a kind of change is a case of another kind.

* `hR`, `h`, `hT`: `∀ (T T' : Pool.Tree), T.Ok → R T T' → R' T T'`; `Pool.Tree.Somewhere R T T'`;
  `T.Ok`
* `R`, `R'`: the kinds (implicit), with `hR`: what the first allows for a game in order, the second
  allows too
* `T`, `T'`: the games (implicit), with `h`: the second comes from the first by changes of the first
  kind, and `hT`: the first is in order

The result: it comes from the first by changes of the second kind. -/
theorem Somewhere.mono {R R' : Tree → Tree → Prop} (hR : ∀ T T' : Tree, T.Ok → R T T' → R' T T')
    {T T' : Tree} (h : Somewhere R T T') (hT : T.Ok) : Somewhere R' T T' := by
  induction h with
  | same T => exact .same T
  | here h => exact .here (hR _ _ hT h)
  | later M w d next next' _ ih => exact .later M w d next next' fun y => ih y (hT.2.2.2 y)

/-- **a change that does not raise the count at its place does not raise the count of the game.**

* `h`, `hT`: `Pool.Tree.Somewhere R T T'`; `T.Ok`
* `hR`: `∀ (T T' : Pool.Tree), T.Ok → R T T' → 1 ≤ Pool.Tree.count ζ r T' ∧ Pool.Tree.count ζ r T' ≤
  Pool.Tree.count ζ r T`
* `ζ`: the exponent (implicit)
* `r`: the discount rate (implicit)
* `R`: the kind of change (implicit), with `hR`: for a game in order the new count is at least 1 and
  at most the old one
* `T`, `T'`: the games (implicit), with `h`: the second comes from the first by such changes, and
  `hT`: the first is in order

The result is the pair: the new count is at least 1, and at most the old one. -/
theorem Somewhere.count_le {ζ r : ℝ} {R : Tree → Tree → Prop}
    (hR : ∀ T T' : Tree, T.Ok → R T T' → 1 ≤ T'.count ζ r ∧ T'.count ζ r ≤ T.count ζ r)
    {T T' : Tree} (h : Somewhere R T T') (hT : T.Ok) :
    1 ≤ T'.count ζ r ∧ T'.count ζ r ≤ T.count ζ r := by
  induction h with
  | same T => exact ⟨one_le_count ζ r hT, le_rfl⟩
  | here h => exact hR _ _ hT h
  | later M w d next next' _ ih =>
    have k := fun y => ih y (hT.2.2.2 y)
    exact ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun y _ => mul_nonneg
      (factor_nonneg ζ r hT.1 hT.2.1 d y) (zero_le_one.trans (k y).1)),
      count_round_mono ζ r hT.1 hT.2.1 fun y => (k y).2⟩

/-- **a change that keeps the count at its place keeps the count of the game.**

* `h`, `hT`: `Pool.Tree.Somewhere R T T'`; `T.Ok`
* `hR`: `∀ (T T' : Pool.Tree), T.Ok → R T T' → Pool.Tree.count ζ r T' = Pool.Tree.count ζ r T`
* `ζ`: the exponent (implicit)
* `r`: the discount rate (implicit)
* `R`: the kind of change (implicit), with `hR`: for a game in order the new count is the old one
* `T`, `T'`: the games (implicit), with `h`: the second comes from the first by such changes, and
  `hT`: the first is in order

The result is the equation. -/
theorem Somewhere.count_eq {ζ r : ℝ} {R : Tree → Tree → Prop}
    (hR : ∀ T T' : Tree, T.Ok → R T T' → T'.count ζ r = T.count ζ r) {T T' : Tree}
    (h : Somewhere R T T') (hT : T.Ok) : T'.count ζ r = T.count ζ r := by
  induction h with
  | same T => rfl
  | here h => exact hR _ _ hT h
  | later M w d next next' _ ih =>
    rw [count_round, count_round]
    exact congrArg _ (Finset.sum_congr rfl fun y _ => by rw [ih y (hT.2.2.2 y)])

/-- **one game comes from the other by one change of a given kind, at a place that can be reached**:
the landings on the way there have a positive probability for some option.

* `R`: the kind of change: which game may be put in the place of which

The result is a relation between two games. -/
inductive WithinReach (R : Tree → Tree → Prop) : Tree → Tree → Prop
  /-- the change is made here, at the start of the game.

  * `h`: `R T T'`
  * `T`, `T'`: the old and the new game (implicit), with `h`: the change is of the given kind -/
  | here {T T' : Tree} (h : R T T') : WithinReach R T T'
  /-- the next round stays as it is, and the change is made after one of its landings.

  * `[Fintype Y]`: `Y` is finite
  * `pos`, `same`, `h`: `0 < M.reach y₀`; `∀ (y : Y), y ≠ y₀ → next' y = next y`;
    `Pool.Tree.WithinReach R (next y₀) (next' y₀)`
  * `Y`: the landings of the next round, finitely many (implicit)
  * `M`: the menu of the next round
  * `w`: its volumes
  * `d`: its waiting times
  * `next`, `next'`: the old and the new games after its landings
  * `y₀`: the landing, with `pos`: some option leads there with a positive probability, `same`:
    after the other landings nothing changes, and `h`: the change is made in the game after `y₀` -/
  | later {Y : Type} [Fintype Y] (M : Menu Y) (w d : Y → ℝ) (next next' : Y → Tree) (y₀ : Y)
      (pos : 0 < M.reach y₀) (same : ∀ y, y ≠ y₀ → next' y = next y)
      (h : WithinReach R (next y₀) (next' y₀)) :
      WithinReach R (.round Y M w d next) (.round Y M w d next')

/-- **a change that lowers the count at its place, which can be reached, lowers the count of the
game.**

* `h`, `hT`: `Pool.Tree.WithinReach R T T'`; `T.Ok`
* `hR`: `∀ (T T' : Pool.Tree), T.Ok → R T T' → T'.Ok ∧ Pool.Tree.count ζ r T' < Pool.Tree.count ζ r
  T`
* `ζ`: the exponent (implicit)
* `r`: the discount rate (implicit)
* `R`: the kind of change (implicit), with `hR`: for a game in order the new game is in order, and
  its count is lower
* `T`, `T'`: the games (implicit), with `h`: the second comes from the first by such a change, and
  `hT`: the first is in order

The result is the pair: the new game is in order, and its count is lower. -/
theorem WithinReach.count_lt {ζ r : ℝ} {R : Tree → Tree → Prop}
    (hR : ∀ T T' : Tree, T.Ok → R T T' → T'.Ok ∧ T'.count ζ r < T.count ζ r) {T T' : Tree}
    (h : WithinReach R T T') (hT : T.Ok) : T'.Ok ∧ T'.count ζ r < T.count ζ r := by
  induction h with
  | here h => exact hR _ _ hT h
  | later M w d next next' y₀ pos same _ ih =>
    obtain ⟨o, k⟩ := ih (hT.2.2.2 y₀)
    refine ⟨⟨hT.1, hT.2.1, hT.2.2.1, fun y => ?_⟩, add_lt_add_of_le_of_lt le_rfl
      (Finset.sum_lt_sum (fun y _ => mul_le_mul_of_nonneg_left ?_
        (factor_nonneg ζ r hT.1 hT.2.1 d y)) ⟨y₀, Finset.mem_univ _, mul_lt_mul_of_pos_left k
          (mul_pos (Real.rpow_pos_of_pos (hT.2.1 y₀) _)
            (Real.rpow_pos_of_pos (mul_pos (Real.exp_pos _) pos) _))⟩)⟩
    · by_cases hy : y = y₀
      · exact hy ▸ o
      · exact same y hy ▸ hT.2.2.2 y
    · by_cases hy : y = y₀
      · exact hy ▸ k.le
      · rw [same y hy]

end Tree

end Pool

end SafeAgents

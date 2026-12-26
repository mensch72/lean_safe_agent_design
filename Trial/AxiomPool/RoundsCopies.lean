import Trial.AxiomPool.RoundsPlans

/-!
# The pool of axioms: copies of states, and records of choices (trial, for review)

Two axioms on how finely a game of several rounds is described.

* `AxiomStateCopies`: **states that differ only by name count as one.** A waypoint is written as
  several copies, at any place of the tree. Nobody can steer between the copies: whatever the person
  does, each copy has the same share of the probability, and it has this share of the volume; the
  times agree, and it goes on in the same way (`Tree.Copies`).
* `AxiomMergeStates`: the stricter reading, in which the person may be able to steer between the
  states that are merged.
* `AxiomWritten`: **to write down a choice before its results come changes nothing.** Each option
  first leads for sure to a state of its own, and from there chance decides as before
  (`Tree.written`). No goal reads the record. `AxiomWrittenState`: the stricter reading, in which
  the record is a waypoint.

**Verdicts** for the metric of the published note over several rounds, `Tree.power ζ r` with
`ζ > 0`:

| Axiom | the note's metric | another version |
|---|---|---|
| `AxiomStateCopies` | holds | fails for `ζ ≠ 1` if every waypoint has the volume 1 |
| `AxiomMergeStates` | fails | |
| `AxiomWritten` | holds, for any goals | fails for the number of plans |
| `AxiomWrittenState` | fails | |

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `Menu.split`, `Tree.Copies`, `Tree.plain`, `Tree.written`, the axioms.
-/

namespace SafeAgents

open WholeAgg WholeLow

namespace Pool

/-! ### Copies of states -/

section
variable {Y Y' : Type} [Fintype Y] [Fintype Y']

omit [Fintype Y] in
/-- the reach of an outcome that has the same probability under every option.

* `h`: `∀ (i : M.Opt), M.law i y = c`
* `Y`: the waypoints, finitely many (implicit)
* `M`: the menu
* `y`: the outcome (implicit)
* `c`: the probability (implicit), with `h`: every option gives it

The result is the equation. -/
theorem reach_const (M : Menu Y) {y : Y} {c : ℝ} (h : ∀ i, M.law i y = c) : M.reach y = c := by
  obtain ⟨i, hi⟩ := M.exists_reach y
  rw [hi, h]

omit [Fintype Y] [Fintype Y'] in
/-- **outcomes written as copies among which nobody can steer.**

* `Y`, `Y'`: the outcomes and the copies (implicit)
* `M`: the menu
* `f`: the outcome of which each copy is a copy
* `s`: the share of each copy in the probability of its outcome

The result is the menu with the same options on the copies. -/
def Menu.split (M : Menu Y) (f : Y' → Y) (s : Y' → ℝ) : Menu Y' where
  Opt := M.Opt
  law := fun i z => M.law i (f z) * s z

open Classical in
/-- a sum over the copies, weighted with their shares, is the sum over the outcomes.

* `[Fintype Y]`, `[Fintype Y']`: `Y` is finite; `Y'` is finite
* `h1`: `∀ (y : Y), ∑ z with f z = y, s z = 1`
* `Y`, `Y'`: the two sets of waypoints, finitely many (both implicit)
* `f`: the outcome of each copy
* `s`: the shares, with `h1`: those of the copies of one outcome add up to 1
* `F`: what is added up

The result is the equation. -/
theorem sum_split {f : Y' → Y} {s : Y' → ℝ} (h1 : ∀ y, ∑ z with f z = y, s z = 1) (F : Y → ℝ) :
    ∑ z, F (f z) * s z = ∑ y, F y := by
  rw [← Finset.sum_fiberwise Finset.univ f]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.1 hz).2], ← Finset.mul_sum, h1,
    mul_one]

omit [Fintype Y] [Fintype Y'] in
/-- the reach of a copy is its share of the reach of its outcome.

* `hs`: `∀ (z : Y'), 0 < s z`
* `Y`, `Y'`: the two sets of waypoints, finitely many (both implicit)
* `M`: the menu
* `f`: the outcome of each copy
* `s`: the shares, with `hs`: positive
* `z`: the copy

The result is the equation. -/
theorem reach_split (M : Menu Y) (f : Y' → Y) {s : Y' → ℝ} (hs : ∀ z, 0 < s z) (z : Y') :
    (M.split f s).reach z = M.reach (f z) * s z := by
  refine le_antisymm (Menu.reach_le fun i => mul_le_mul_of_nonneg_right (M.le_reach _ i) (hs z).le)
    ?_
  obtain ⟨i, hi⟩ := M.exists_reach (f z)
  rw [hi]
  exact (M.split f s).le_reach z i

end

open Classical in
/-- **a tree with copies of states**: the second tree writes waypoints of the first, at any places,
as several copies among which nobody can steer. -/
inductive Tree.Copies : Tree → Tree → Prop
  /-- the end has no waypoints -/
  | stop : Tree.Copies .stop .stop
  /-- one round.

  * `[Fintype Y]`, `[Fintype Y']`: `Y` is finite; `Y'` is finite
  * `pos`, `one`, `rest`: `∀ (z : Y'), 0 < s z`; `∀ (y : Y), ∑ z with f z = y, s z = 1`; `∀ (z :
    Y'), (next (f z)).Copies (next' z)`
  * `Y`, `M`, `w`, `d`, `next`: the round of the first tree
  * `Y'`: the copies
  * `f`: the waypoint of which each copy is a copy
  * `s`: the share of each copy, with `pos`: positive, and `one`: the shares of the copies of one
    waypoint add up to 1
  * `next'`: how it goes on after each copy, with `rest`: in the same way, up to further copies

  A copy has its share of the volume and of the probability of its waypoint, and the same time. -/
  | round {Y Y' : Type} [Fintype Y] [Fintype Y'] (M : Menu Y) (w d : Y → ℝ) (next : Y → Tree)
      (f : Y' → Y) (s : Y' → ℝ) (next' : Y' → Tree) (pos : ∀ z, 0 < s z)
      (one : ∀ y, ∑ z with f z = y, s z = 1) (rest : ∀ z, Tree.Copies (next (f z)) (next' z)) :
      Tree.Copies (.round Y M w d next)
        (.round Y' (M.split f s) (fun z => w (f z) * s z) (fun z => d (f z)) next')

/-- **copies do not change the note's count.**

* `h`, `hT`: `T.Copies T'`; `T.Ok`
* `ζ`, `r`: the exponent and the rate of discounting
* `T`, `T'`: the trees, with `h`: the second is the first with copies, and `hT`: probability laws,
  positive volumes, no negative time

The result is the property of the second tree, and the equation of the counts. -/
theorem Tree.Copies.count (ζ r : ℝ) {T T' : Tree} (h : T.Copies T') (hT : T.Ok) :
    T'.Ok ∧ T'.count ζ r = T.count ζ r := by
  classical
  induction h with
  | stop => exact ⟨trivial, rfl⟩
  | @round Y Y' _ _ M w d next f s next' pos one rest ih =>
    refine ⟨⟨fun (i : M.Opt) => ⟨fun z => mul_nonneg ((hT.1 i).1 _) (pos z).le, ?_⟩,
      fun z => mul_pos (hT.2.1 _) (pos z), fun z => hT.2.2.1 _,
      fun z => (ih z (hT.2.2.2 _)).1⟩, ?_⟩
    · exact (sum_split one (M.law i)).trans (hT.1 i).2
    · rw [Tree.count_round, Tree.count_round,
        ← sum_split one fun y => Tree.factor ζ r M w d y * (next y).count ζ r]
      refine congrArg (1 + ·) (Finset.sum_congr rfl fun z _ => ?_)
      have e : s z ^ (1 - ζ) * s z ^ ζ = s z := by
        rw [← Real.rpow_add (pos z), sub_add_cancel, Real.rpow_one]
      have hq : 0 ≤ expFactor r (d (f z)) * M.reach (f z) :=
        mul_nonneg (Real.exp_pos _).le (Menu.reach_nonneg hT.1 _)
      rw [(ih z (hT.2.2.2 _)).2, Tree.factor, Tree.factor, reach_split M f pos, ← mul_assoc
        (expFactor r _), Real.mul_rpow (hT.2.1 _).le (pos z).le, Real.mul_rpow hq (pos z).le]
      linear_combination (w (f z) ^ (1 - ζ) * (expFactor r (d (f z)) * M.reach (f z)) ^ ζ
        * (next (f z)).count ζ r) * e

/-- **States that differ only by name count as one**, if nobody can steer between them.

* `X`: the power of a tree

The axiom quantifies over the tree `T` and a tree `T'` that writes some of its states as several
copies. The result is a proposition. -/
def AxiomStateCopies (X : Tree → ℝ) : Prop := ∀ T T' : Tree, T.Ok → T.Copies T' → X T' = X T

/-- **the note's metric meets it**, for all numbers.

* `ζ`, `r`: the exponent and the rate of discounting

The result is the axiom. -/
theorem note_stateCopies (ζ r : ℝ) : AxiomStateCopies (Tree.power ζ r) := fun _ _ hT h => by
  rw [Tree.power, Tree.power, (h.count ζ r hT).2]

/-- **every waypoint gets the volume 1.**

The argument is the tree; the result is a tree. -/
def Tree.plain : Tree → Tree
  | .stop => .stop
  | @Tree.round Y _ M _ d next => @Tree.round Y _ M (fun _ => 1) d fun y => (next y).plain

/-- **without volumes the axiom fails.** One sure landing is written as two copies, each with half
of the probability; they count `2 (1/2)^ζ` instead of 1.

* `hζ`, `h1`: `0 < ζ`; `ζ ≠ 1`
* `ζ`: the exponent, with `hζ`: positive, and `h1`: not 1
* `r`: the rate of discounting

The result is the negation of the axiom for the note's metric with all volumes equal to 1. -/
theorem not_plain_stateCopies {ζ : ℝ} (hζ : 0 < ζ) (h1 : ζ ≠ 1) (r : ℝ) :
    ¬ AxiomStateCopies fun T => T.plain.power ζ r := fun H => by
  classical
  have k : (Tree.stop.pass 1 0).Ok := Tree.Ok.pass (T := .stop) trivial one_pos le_rfl
  have hc : (Tree.stop.pass 1 0).Copies (.round Bool (only.split (fun _ => ()) fun _ => 1 / 2)
      (fun _ => 1 * (1 / 2)) (fun _ => 0) fun _ => .stop) :=
    .round only (fun _ => 1) (fun _ => 0) (fun _ => .stop) (fun _ => ()) (fun _ => 1 / 2)
      (fun _ => .stop) (fun _ => by norm_num) (fun y => by simp) fun _ => .stop
  have h := H _ _ k hc
  have e1 : (Tree.stop.pass 1 0).plain.count ζ r = 2 := by
    show (Tree.stop.pass 1 0).count ζ r = 2
    rw [Tree.count_pass, Tree.count, expFactor_zero]; norm_num
  have e2 : (Tree.round Bool (only.split (fun _ => ()) fun _ => 1 / 2)
      (fun _ => 1 * (1 / 2)) (fun _ => 0) fun _ => .stop).plain.count ζ r
        = 1 + 2 * (1 / 2 : ℝ) ^ ζ := by
    show 1 + ∑ z : Bool, (1 : ℝ) ^ (1 - ζ) * (expFactor r 0
      * (only.split (fun _ : Bool => ()) fun _ => 1 / 2).reach z) ^ ζ * 1 = _
    simp only [reach_split only (fun _ : Bool => ()) (s := fun _ => 1 / 2) (fun _ => by norm_num),
      only_spec.2, expFactor_zero]
    simp
  beta_reduce at h
  rw [Tree.power, Tree.power, e1, e2] at h
  have h2 : 1 + 2 * (1 / 2 : ℝ) ^ ζ = 2 := Real.logb_injOn_pos one_lt_two
    (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by norm_num))
    (mul_left_cancel₀ (one_div_ne_zero hζ.ne') h)
  have h3 : (1 / 2 : ℝ) ^ ζ = (1 / 2) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
  exact h1 ((Real.rpow_right_inj (by norm_num) (by norm_num)).1 h3)

open Classical in
/-- **the channel that merges outcomes.**

* `Y`, `Y'`: the merged outcomes and the outcomes (implicit)
* `f`: the merged outcome of each outcome

The result is the channel that leads each outcome to its merged outcome for sure. -/
noncomputable def along {Y Y' : Type} (f : Y' → Y) : Y' → Y → ℝ :=
  fun z y => if f z = y then 1 else 0

/-- **States from which it goes on in the same way count as one**, even if the person can choose
between them. The merged state has the sum of the volumes and of the probabilities.

* `X`: the power of a tree

The axiom quantifies over a round with the waypoints `Y'`, the menu `M` and the volumes `w`, in
which the time `d` and the continuation `next` depend only on the merged waypoint `f z`. The result
is a proposition. -/
def AxiomMergeStates (X : Tree → ℝ) : Prop := ∀ (Y Y' : Type) [Fintype Y] [Fintype Y'] (f : Y' → Y)
  (M : Menu Y') (w : Y' → ℝ) (d : Y → ℝ) (next : Y → Tree), Function.Surjective f →
    (Tree.round Y' M w (fun z => d (f z)) fun z => next (f z)).Ok →
      X (.round Y (M.garble (along f)) (through (along f) w) d next)
        = X (.round Y' M w (fun z => d (f z)) fun z => next (f z))

/-- **the note's metric fails it for every `ζ > 0`**: a choice between two doors counts 3, one sure
door of the volume 2 counts `1 + 2^(1−ζ)`.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the rate of discounting

The result is the negation of the axiom. -/
theorem not_note_mergeStates {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) :
    ¬ AxiomMergeStates (Tree.power ζ r) := fun H => by
  classical
  have k : (Tree.hall Bool 0).Ok := Tree.ok_hall Bool le_rfl
  have h := H Unit Bool (fun _ => ()) (doors Bool) (fun _ => 1) (fun _ => 0) (fun _ => .stop)
    (fun _ => ⟨true, rfl⟩) k
  have hv : through (along fun _ : Bool => ()) (fun _ => (1 : ℝ)) () = 2 := by
    simp [through, along]
  have hr : ((doors Bool).garble (along fun _ : Bool => ())).reach () = 1 := by
    refine reach_const _ fun (i : Bool) => ?_
    have e : ∀ z, along (fun _ : Bool => ()) z () = 1 := fun z => ite_eq_left rfl
    show ∑ z, (doors Bool).law i z * along (fun _ : Bool => ()) z () = 1
    simp only [e, mul_one]
    exact ((doors_spec Bool).1 i).2
  have e1 : (Tree.round Unit ((doors Bool).garble (along fun _ : Bool => ()))
      (through (along fun _ : Bool => ()) fun _ => 1) (fun _ => 0) fun _ => .stop).count ζ r
        = 1 + 2 ^ (1 - ζ) := by
    rw [Tree.count_round, Fintype.sum_unique, Tree.factor]
    show 1 + through (along fun _ : Bool => ()) (fun _ => (1 : ℝ)) () ^ (1 - ζ) * (expFactor r 0
      * ((doors Bool).garble (along fun _ : Bool => ())).reach ()) ^ ζ * 1 = _
    rw [hv, hr, expFactor_zero, mul_one, mul_one, Real.one_rpow, mul_one]
  have e2 : (Tree.hall Bool 0).count ζ r = 3 := by
    rw [Tree.count_hall, expFactor_zero]; norm_num
  have h' : 1 / ζ * Real.logb 2 (1 + 2 ^ (1 - ζ)) = 1 / ζ * Real.logb 2 3 := by
    rw [← e1, ← e2]; exact h
  have h2 : 1 + (2 : ℝ) ^ (1 - ζ) = 3 := Real.logb_injOn_pos one_lt_two
    (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by norm_num))
    (mul_left_cancel₀ (one_div_ne_zero hζ.ne') h')
  have h3 : (2 : ℝ) ^ (1 - ζ) = 2 ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
  have h4 := (Real.rpow_right_inj two_pos (by norm_num)).1 h3
  linarith

/-! ### A record of the choice -/

namespace Tree

/-- **the first choice is written down before its results come**: each option first leads for sure
and at once to a state of its own, of volume 1, and from there chance decides as before.

The argument is the tree; the result is a tree. -/
noncomputable def written : Tree → Tree
  | .stop => .stop
  | @round Y _ M w d next => .round M.Opt (doors M.Opt) (fun _ => 1) (fun _ => 0) fun i =>
      @round Y _ (Menu.single (M.law i)) w d next

/-- **a play without the record.**

* `T`: an element of `Pool.Tree`
* `T` and the second argument: the tree, and a play of the tree with the record

The result is a play of the tree. -/
def unwritten : (T : Tree) → T.written.Play → T.Play
  | .stop, x => x
  | @round _ _ _ _ _ _, x => x.2

/-- a tree with the record is a tree with the same properties.

* `hT`: `T.Ok`
* `T`: the tree, with `hT`: probability laws, positive volumes, no negative time

The result is the property. -/
theorem Ok.written {T : Tree} (hT : T.Ok) : T.written.Ok := by
  cases T with
  | stop => trivial
  | round Y M w d next =>
    exact ⟨(doors_spec M.Opt).1, fun _ => one_pos, fun _ => le_rfl,
      fun i => ⟨fun _ => hT.1 i, hT.2.1, hT.2.2.1, hT.2.2.2⟩⟩

/-- **goals that do not read the record are attained as well with it as without it.**

* `hT`: `T.Ok`
* `T`: the tree, with `hT`: probability laws, positive volumes, no negative time
* `u`: the goal

The result is the equation. -/
theorem best_written {T : Tree} (hT : T.Ok) (u : T.Play → ℝ) :
    T.written.menu.best (fun x => u (T.unwritten x)) = T.menu.best u := by
  classical
  cases T with
  | stop => rfl
  | round Y M w d next =>
    refine (best_round (doors_spec M.Opt).1 _).trans (Eq.trans ?_ (best_round hT.1 u).symm)
    have h : ∀ i : M.Opt, (round Y (Menu.single (M.law i)) w d next).menu.best u
        = ∑ y, M.law i y * (next y).menu.best fun x => u ⟨y, x⟩ := fun i =>
      (best_round (M := Menu.single (M.law i)) (fun _ => hT.1 i) u).trans (Menu.best_single _ _)
    have h2 : ∀ i : M.Opt, ∑ j : M.Opt, (doors M.Opt).law i j
        * (round Y (Menu.single (M.law j)) w d next).menu.best u
          = ∑ y, M.law i y * (next y).menu.best fun x => u ⟨y, x⟩ := fun i => by
      show ∑ j : M.Opt, (if j = i then (1 : ℝ) else 0) * _ = _
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [ite_eq_right hj, zero_mul])
        fun h => absurd (Finset.mem_univ i) h, ite_eq_left rfl, one_mul, h i]
    exact le_antisymm (Menu.best_le fun i => (h2 i).le.trans (M.le_best _ i))
      (Menu.best_le fun i => (h2 i).ge.trans ((doors M.Opt).le_best _ i))

end Tree

/-- **To write down a choice before its results come changes nothing**, if no goal reads the record.

* `X`: the metric

The axiom quantifies over the tree `T` and the goals `G` on its plays. The result is a proposition.
-/
def AxiomWritten (X : GoalMetric) : Prop := ∀ (T : Tree) (G : Goals T.Play), T.Ok → G.Ok →
  X T.written.Play (G.pull T.unwritten) T.written.menu = X T.Play G T.menu

/-- **To write down a choice before its results come changes nothing**, although the record is a
state like any other, which goals can read.

* `X`: the power of a tree

The axiom quantifies over the tree `T`. The result is a proposition. -/
def AxiomWrittenState (X : Tree → ℝ) : Prop := ∀ T : Tree, T.Ok → X T.written = X T

/-- **the form of the published note meets the axiom for goals that do not read the record**, for
all numbers and any goals.

* `ζ`: the exponent

The result is the axiom. -/
theorem note_written (ζ : ℝ) : AxiomWritten (goalMetric ζ) := fun T G hT _ => by
  have h : goalCount ζ (G.pull T.unwritten) T.written.menu = goalCount ζ G T.menu :=
    Finset.sum_congr rfl fun g _ => congrArg (fun c => G.vol g ^ (1 - ζ) * c ^ ζ)
      (Tree.best_written hT (G.util g))
  rw [goalMetric, goalMetric, goalPower, goalPower, h]

/-- the example of the record: two options toss the same coin; after one landing comes a choice
between two doors.

* `T`: what follows after each landing of the coin

The result is a tree. -/
noncomputable def twoTosses (T : Tree) : Tree :=
  .round Bool ⟨Bool, fun _ _ => 1 / 2⟩ (fun _ => 1) (fun _ => 0) fun _ => T

/-- the example is a tree.

* `hT`: `T.Ok`
* `T`: what follows, with `hT`: probability laws, positive volumes, no negative time

The result is the property. -/
theorem ok_twoTosses {T : Tree} (hT : T.Ok) : (twoTosses T).Ok :=
  ⟨fun _ => ⟨fun _ => by norm_num, by simp⟩, fun _ => one_pos, fun _ => le_rfl, fun _ => hT⟩

/-- **the number of plans fails it**: with the record a plan also says what to do after the option
that is not taken. In the example there are 8 plans without the record and 32 with it.

The result is the negation of the axiom. -/
theorem not_planMetric_written : ¬ AxiomWritten planMetric := fun H => by
  have k : (Tree.hall Bool 0).Ok := Tree.ok_hall Bool le_rfl
  have hG : (staying (twoTosses (Tree.hall Bool 0)).Play).Ok :=
    ⟨fun _ => one_pos, fun _ _ => ⟨zero_le_one, le_rfl⟩⟩
  have h := H (twoTosses (Tree.hall Bool 0)) (staying _) (ok_twoTosses k) hG
  have e0 : Nat.card (Tree.hall Bool 0).Plan = 2 := by
    refine (Tree.card_plan_round _ _ _ _).trans ?_
    rw [Finset.prod_congr rfl fun y _ => Tree.card_plan_stop]
    show Nat.card Bool * _ = 2
    simp
  have e1 : Nat.card (twoTosses (Tree.hall Bool 0)).Plan = 8 := by
    refine (Tree.card_plan_round _ _ _ _).trans ?_
    rw [Finset.prod_congr rfl fun y _ => e0]
    show Nat.card Bool * _ = 8
    simp
  have e2 : Nat.card (twoTosses (Tree.hall Bool 0)).written.Plan = 32 := by
    refine (Tree.card_plan_round _ _ _ _).trans ?_
    have e3 : ∀ i : Bool, Nat.card (Tree.round Bool (Menu.single fun _ => 1 / 2) (fun _ => 1)
        (fun _ => 0) fun _ => Tree.hall Bool 0).Plan = 4 := fun _ => by
      refine (Tree.card_plan_round _ _ _ _).trans ?_
      rw [Finset.prod_congr rfl fun y _ => e0]
      show Nat.card Unit * _ = 4
      simp
    refine (congrArg _ (Finset.prod_congr rfl fun i _ => e3 i)).trans ?_
    show Nat.card Bool * ∏ _i : Bool, 4 = 32
    simp
  have h' : Real.logb 2 (Nat.card (twoTosses (Tree.hall Bool 0)).written.Plan)
      = Real.logb 2 (Nat.card (twoTosses (Tree.hall Bool 0)).Plan) := h
  rw [e1, e2] at h'
  have h2 := Real.logb_injOn_pos one_lt_two (Set.mem_Ioi.2 (by norm_num : (0 : ℝ) < (32 : ℕ)))
    (Set.mem_Ioi.2 (by norm_num : (0 : ℝ) < (8 : ℕ))) h'
  norm_num at h2

/-- **if the record is a waypoint, the note's metric fails the axiom**: two options that toss the
same coin count `1 + 2 (1/2)^ζ`, and with the record `1 + 2 (1 + 2 (1/2)^ζ)`.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the rate of discounting

The result is the negation of the axiom. -/
theorem not_note_writtenState {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) :
    ¬ AxiomWrittenState (Tree.power ζ r) := fun H => by
  have k : (twoTosses .stop).Ok := ok_twoTosses trivial
  have h := (Tree.power_eq_iff hζ r k.written k).1 (H _ k)
  have e : ∀ (M : Menu Bool) (_ : ∀ y, M.reach y = 1 / 2), (Tree.round Bool M (fun _ => 1)
      (fun _ => 0) fun _ => Tree.stop).count ζ r = 1 + 2 * (1 / 2 : ℝ) ^ ζ := fun M hM => by
    show 1 + ∑ y : Bool, (1 : ℝ) ^ (1 - ζ) * (expFactor r 0 * M.reach y) ^ ζ * 1 = _
    simp [hM, expFactor_zero]
  have e1 : (twoTosses .stop).count ζ r = 1 + 2 * (1 / 2 : ℝ) ^ ζ :=
    e _ fun _ => reach_const _ fun _ => rfl
  have e2 : (twoTosses .stop).written.count ζ r = 1 + 2 * (1 + 2 * (1 / 2 : ℝ) ^ ζ) := by
    show 1 + ∑ i : Bool, (1 : ℝ) ^ (1 - ζ) * (expFactor r 0 * (doors Bool).reach i) ^ ζ
      * (Tree.round Bool (Menu.single fun _ => 1 / 2) (fun _ => 1) (fun _ => 0)
        fun _ => Tree.stop).count ζ r = _
    rw [e _ fun _ => reach_const _ fun _ => rfl]
    simp [(doors_spec Bool).2, expFactor_zero]
    ring
  rw [e1, e2] at h
  have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) ζ
  linarith

end Pool

end SafeAgents

import Trial.AxiomPool.Menus

/-!
# The pool of axioms: several decisions in a row (trial, for review)

The setting of the axioms of the pool that speak of several rounds: of time, of what is seen before
a choice, of a game that is followed by another.

**The data.** A **decision tree** (`Tree`) of one person is either at its end (`stop`: nothing comes
any more) or a round: the person takes one option of a menu, whose outcomes are the next waypoints;
each waypoint has a volume `w y` (its weight over the yardstick `p₀`) and a time `d y` until it is
reached; the person sees which waypoint came, and the tree goes on there. The behaviour of the
others, as it is believed, and chance are folded into the laws of the options, as in
`Trial/AxiomPool/Menus.lean`.

**The metric of the published note** (`Tree.count`, `Tree.power`):

`V = 1 + ∑_y w_y^(1−ζ) (e^(−r d_y) max_a P(y | a))^ζ V(next y)`, `I = (1/ζ) log₂ V`,

with `V = 1` at the end; `r` is the discount rate of the person's own goals.

**The bridge.** `count_eq_goalCount`: this count is the count of goals on **one** menu, whose
options are the plans for the whole tree (`Tree.Plan`), whose outcomes are the plays (`Tree.Play`)
and whose goals are the itineraries (`Tree.Itin`), a finite list of waypoints to be reached one
after the other. So every theorem about `goalPower` on menus holds for the note's metric in several
rounds (`power_eq_goalPower`). `power_oneRound`: a tree of one round gives `noteMenu`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `Tree`, `Tree.count`, `Tree.power`, `Tree.Plan`, `Tree.Play`, `Tree.Itin`, `Tree.menu`,
`Tree.itins`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births

namespace Pool

/-! ### Trees and the count of the published note -/

/-- **A decision tree of one person.** -/
inductive Tree : Type 1
  /-- the end: nothing comes any more -/
  | stop : Tree
  /-- one round.

  * `[Fintype Y]`: `Y` is finite
  * `Y`: the waypoints that can come next, with `[Fintype Y]`: finitely many
  * `M`: the menu: the options with their laws on the waypoints
  * `w`: the volume of each waypoint
  * `d`: the time until each waypoint
  * `next`: how it goes on after each waypoint -/
  | round (Y : Type) [Fintype Y] (M : Menu Y) (w d : Y → ℝ) (next : Y → Tree) : Tree

namespace Tree

/-- the options are probability laws, the volumes are positive and no time is negative, in every
round.

* the argument: the tree

The result is a proposition. -/
def Ok : Tree → Prop
  | .stop => True
  | @round _ _ M w d next => M.Ok ∧ (∀ y, 0 < w y) ∧ (∀ y, 0 ≤ d y) ∧ ∀ y, (next y).Ok

/-- **the count of the published note**: the number of itineraries, each counted with the power `ζ`
of its capability.

* `ζ`: the exponent of capabilities
* `r`: the discount rate of the person's goals
* the last argument: the tree

The result is a real number. -/
noncomputable def count (ζ r : ℝ) : Tree → ℝ
  | .stop => 1
  | @round _ _ M w d next =>
    1 + ∑ y, w y ^ (1 - ζ) * (expFactor r (d y) * M.reach y) ^ ζ * (next y).count ζ r

/-- **individual power in the published note**, in bits: `(1/ζ) log₂` of the count.

* `ζ`: the exponent of capabilities
* `r`: the discount rate of the person's goals
* `T`: the tree

The result is a real number. -/
noncomputable def power (ζ r : ℝ) (T : Tree) : ℝ := 1 / ζ * Real.logb 2 (T.count ζ r)

/-- the count is at least 1: to stay counts 1.

* `hT`: `T.Ok`
* `ζ`: the exponent of capabilities
* `r`: the discount rate
* `T`: the tree, with `hT`: probability laws, positive volumes, no negative time

The result is the inequality. -/
theorem one_le_count (ζ r : ℝ) {T : Tree} (hT : T.Ok) : 1 ≤ T.count ζ r := by
  induction T with
  | stop => exact le_rfl
  | round Y M w d next ih =>
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg
      (Real.rpow_nonneg (hT.2.1 y).le _) (Real.rpow_nonneg (mul_nonneg (Real.exp_pos _).le
        (Menu.reach_nonneg hT.1 y)) _)) (zero_le_one.trans (ih y (hT.2.2.2 y))))

/-- the count is positive.

* `hT`: `T.Ok`
* `ζ`: the exponent of capabilities
* `r`: the discount rate
* `T`: the tree, with `hT`: probability laws, positive volumes, no negative time

The result is the inequality. -/
theorem count_pos (ζ r : ℝ) {T : Tree} (hT : T.Ok) : 0 < T.count ζ r :=
  one_pos.trans_le (one_le_count ζ r hT)

/-- **power ranks trees as the count does.**

* `hζ`, `hT`, `hT'`: `0 < ζ`; `T.Ok`; `T'.Ok`
* `ζ`: the exponent of capabilities, with `hζ`: positive
* `r`: the discount rate
* `T`, `T'`: the trees, with `hT`, `hT'`: probability laws, positive volumes, no negative time

The result is the equivalence. -/
theorem power_le_iff {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) {T T' : Tree} (hT : T.Ok) (hT' : T'.Ok) :
    T.power ζ r ≤ T'.power ζ r ↔ T.count ζ r ≤ T'.count ζ r := by
  rw [power, power, mul_le_mul_iff_right₀ (one_div_pos.2 hζ),
    Real.logb_le_logb one_lt_two (count_pos ζ r hT) (count_pos ζ r hT')]

/-- equal power is equal count.

* `hζ`, `hT`, `hT'`: `0 < ζ`; `T.Ok`; `T'.Ok`
* `ζ`: the exponent of capabilities, with `hζ`: positive
* `r`: the discount rate
* `T`, `T'`: the trees, with `hT`, `hT'`: probability laws, positive volumes, no negative time

The result is the equivalence. -/
theorem power_eq_iff {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) {T T' : Tree} (hT : T.Ok) (hT' : T'.Ok) :
    T.power ζ r = T'.power ζ r ↔ T.count ζ r = T'.count ζ r := by
  rw [le_antisymm_iff, le_antisymm_iff, power_le_iff hζ r hT hT', power_le_iff hζ r hT' hT]

/-! ### Plays, plans and itineraries -/

/-- **a play**: the waypoints that come, one after the other, until the end.

* the argument: the tree

The result is a type. -/
def Play : Tree → Type
  | .stop => Unit
  | @round Y _ _ _ _ next => Σ y : Y, (next y).Play

/-- **an itinerary**: a list of waypoints to be reached one after the other; the empty list is to
stay.

* the argument: the tree

The result is a type. -/
def Itin : Tree → Type
  | .stop => Unit
  | @round Y _ _ _ _ next => Option (Σ y : Y, (next y).Itin)

/-- **a plan**: an option for each round, which may depend on the waypoints that came before.

* the argument: the tree

The result is a type. -/
def Plan : Tree → Type
  | .stop => Unit
  | @round Y _ M _ _ next => M.Opt × ∀ y : Y, (next y).Plan

/-- there are finitely many plays.

* the argument: the tree

* `T`: an element of `Pool.Tree`

The result is the finiteness. -/
noncomputable instance fintypePlay : (T : Tree) → Fintype T.Play
  | .stop => inferInstanceAs (Fintype Unit)
  | @round Y _ _ _ _ next =>
    haveI := fun y => fintypePlay (next y)
    inferInstanceAs (Fintype (Σ y : Y, (next y).Play))

/-- there are finitely many itineraries.

* the argument: the tree

* `T`: an element of `Pool.Tree`

The result is the finiteness. -/
noncomputable instance fintypeItin : (T : Tree) → Fintype T.Itin
  | .stop => inferInstanceAs (Fintype Unit)
  | @round Y _ _ _ _ next =>
    haveI := fun y => fintypeItin (next y)
    inferInstanceAs (Fintype (Option (Σ y : Y, (next y).Itin)))

open Classical in
/-- there are finitely many plans.

* the argument: the tree

* `T`: an element of `Pool.Tree`

The result is the finiteness. -/
noncomputable instance fintypePlan : (T : Tree) → Fintype T.Plan
  | .stop => inferInstanceAs (Fintype Unit)
  | @round Y _ M _ _ next =>
    haveI := fun y => fintypePlan (next y)
    inferInstanceAs (Fintype (M.Opt × ∀ y : Y, (next y).Plan))

/-- there is a plan.

* the argument: the tree

* `T`: an element of `Pool.Tree`

The result is the property. -/
instance nonemptyPlan : (T : Tree) → Nonempty T.Plan
  | .stop => inferInstanceAs (Nonempty Unit)
  | @round Y _ M _ _ next =>
    haveI := fun y => nonemptyPlan (next y)
    inferInstanceAs (Nonempty (M.Opt × ∀ y : Y, (next y).Plan))

/-- **the probability of a play under a plan.**

* the arguments: the tree, the plan and the play

* `T`: an element of `Pool.Tree`

The result is a real number. -/
noncomputable def playLaw : (T : Tree) → T.Plan → T.Play → ℝ
  | .stop, _, _ => 1
  | @round _ _ M _ _ next, s, x => M.law s.1 x.1 * (next x.1).playLaw (s.2 x.1) x.2

/-- **the whole tree as one menu**: the options are the plans, the outcomes are the plays.

* `T`: the tree

The result is a menu. -/
noncomputable def menu (T : Tree) : Menu T.Play where
  Opt := T.Plan
  law := T.playLaw

/-- **the volume of an itinerary**: the product of the volumes of its waypoints.

* the arguments: the tree and the itinerary

* `T`: an element of `Pool.Tree`

The result is a real number. -/
noncomputable def itinVol : (T : Tree) → T.Itin → ℝ
  | .stop, _ => 1
  | @round _ _ _ w _ next, c => Option.elim (β := ℝ) c 1 fun c => w c.1 * (next c.1).itinVol c.2

open Classical in
/-- **how far a play attains an itinerary**: 0 if it does not go through its waypoints, and
otherwise the discount factor of the time until the last of them.

* `T`: an element of `Pool.Tree`
* `r`: the discount rate
* the further arguments: the tree, the itinerary and the play

The result is a real number. -/
noncomputable def itinUtil (r : ℝ) : (T : Tree) → T.Itin → T.Play → ℝ
  | .stop, _, _ => 1
  | @round _ _ _ _ d next, c, x => Option.elim (β := ℝ) c 1 fun c =>
      if h : x.1 = c.1 then expFactor r (d c.1) * (next c.1).itinUtil r c.2 (h ▸ x.2) else 0

/-- **the goals of a tree**: its itineraries.

* `r`: the discount rate
* `T`: the tree

The result is a family of goals on the plays. -/
noncomputable def itins (r : ℝ) (T : Tree) : Goals T.Play where
  Goal := T.Itin
  vol := T.itinVol
  util := T.itinUtil r

/-! ### The bridge -/

/-- every plan gives a probability law on the plays.

* `hT`: `T.Ok`
* `T`: the tree, with `hT`: probability laws, positive volumes, no negative time

The result is the property. -/
theorem ok_menu {T : Tree} (hT : T.Ok) : T.menu.Ok := by
  induction T with
  | stop =>
    have h : ∑ _x : Unit, (1 : ℝ) = 1 := by simp
    exact fun _ => ⟨fun _ => zero_le_one, h⟩
  | round Y M w d next ih =>
    intro s
    refine ⟨fun x => mul_nonneg ((hT.1 s.1).1 x.1) ((ih x.1 (hT.2.2.2 x.1) (s.2 x.1)).1 x.2), ?_⟩
    have h : ∑ x : (Σ y : Y, (next y).Play),
        M.law s.1 x.1 * (next x.1).playLaw (s.2 x.1) x.2 = 1 := by
      rw [Fintype.sum_sigma]
      simp only [← Finset.mul_sum]
      rw [Finset.sum_congr rfl fun y _ => by
        rw [show ∑ x, (next y).playLaw (s.2 y) x = 1 from (ih y (hT.2.2.2 y) (s.2 y)).2, mul_one]]
      exact (hT.1 s.1).2
    exact h

/-- the volumes of itineraries are positive.

* `hT`: `T.Ok`
* `T`: the tree, with `hT`: probability laws, positive volumes, no negative time
* `c`: the itinerary

The result is the inequality. -/
theorem itinVol_pos {T : Tree} (hT : T.Ok) (c : T.Itin) : 0 < T.itinVol c := by
  induction T with
  | stop => exact one_pos
  | round Y M w d next ih =>
    match c with
    | none => exact one_pos
    | some c => exact mul_pos (hT.2.1 c.1) (ih c.1 (hT.2.2.2 c.1) c.2)

/-- the degree to which a play attains an itinerary lies in [0, 1].

* `hr`, `hT`: `0 ≤ r`; `T.Ok`
* `r`: the discount rate, with `hr`: not negative
* `T`: the tree, with `hT`: probability laws, positive volumes, no negative time
* `c`: the itinerary
* `x`: the play

The result is the pair of inequalities. -/
theorem itinUtil_mem {r : ℝ} (hr : 0 ≤ r) {T : Tree} (hT : T.Ok) (c : T.Itin) (x : T.Play) :
    0 ≤ T.itinUtil r c x ∧ T.itinUtil r c x ≤ 1 := by
  induction T with
  | stop => exact ⟨zero_le_one, le_rfl⟩
  | round Y M w d next ih =>
    match c with
    | none => exact ⟨zero_le_one, le_rfl⟩
    | some c =>
      by_cases h : x.1 = c.1
      · have e : (round Y M w d next).itinUtil r (some c) x
            = expFactor r (d c.1) * (next c.1).itinUtil r c.2 (h ▸ x.2) := dite_eq_left h
        have i := ih c.1 (hT.2.2.2 c.1) c.2 (h ▸ x.2)
        rw [e]
        have hd : expFactor r (d c.1) ≤ 1 :=
          Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hr (hT.2.2.1 c.1)))
        exact ⟨mul_nonneg (Real.exp_pos _).le i.1,
          (mul_le_mul hd i.2 i.1 zero_le_one).trans (one_mul 1).le⟩
      · have e : (round Y M w d next).itinUtil r (some c) x = 0 := dite_eq_right h
        rw [e]
        exact ⟨le_rfl, zero_le_one⟩

/-- the itineraries are a proper family of goals.

* `hr`, `hT`: `0 ≤ r`; `T.Ok`
* `r`: the discount rate, with `hr`: not negative
* `T`: the tree, with `hT`: probability laws, positive volumes, no negative time

The result is the property. -/
theorem ok_itins {r : ℝ} (hr : 0 ≤ r) {T : Tree} (hT : T.Ok) : (T.itins r).Ok :=
  ⟨itinVol_pos hT, itinUtil_mem hr hT⟩

/-- **the capability for an itinerary is the product of the capabilities for its steps**: to reach
the first waypoint, and from there the rest.

* `[Fintype Y]`: `Y` is finite
* `hr`, `hT`: `0 ≤ r`; `(Pool.Tree.round Y M w d next).Ok`
* `r`: the discount rate, with `hr`: not negative
* `Y`: the waypoints, finitely many
* `M`: the menu
* `w`, `d`: volumes and times
* `next`: how it goes on, with `hT`: the tree has probability laws, positive volumes, no negative
  time
* `y`: the first waypoint
* `c`: the rest of the itinerary

The result is the equation. -/
theorem best_itin {r : ℝ} (hr : 0 ≤ r) {Y : Type} [Fintype Y] {M : Menu Y} {w d : Y → ℝ}
    {next : Y → Tree} (hT : (round Y M w d next).Ok) (y : Y) (c : (next y).Itin) :
    (round Y M w d next).menu.best ((round Y M w d next).itinUtil r (some ⟨y, c⟩))
      = expFactor r (d y) * M.reach y * (next y).menu.best ((next y).itinUtil r c) := by
  classical
  have hs : ∀ s : (round Y M w d next).Plan,
      ∑ x, (round Y M w d next).playLaw s x * (round Y M w d next).itinUtil r (some ⟨y, c⟩) x
        = expFactor r (d y) * M.law s.1 y
          * ∑ x, (next y).playLaw (s.2 y) x * (next y).itinUtil r c x := fun s => by
    have h : ∑ x : (Σ y : Y, (next y).Play),
        (round Y M w d next).playLaw s x * (round Y M w d next).itinUtil r (some ⟨y, c⟩) x
          = expFactor r (d y) * M.law s.1 y
            * ∑ x, (next y).playLaw (s.2 y) x * (next y).itinUtil r c x := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single y]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have e : (round Y M w d next).itinUtil r (some ⟨y, c⟩) ⟨y, x⟩
            = expFactor r (d y) * (next y).itinUtil r c x := dite_eq_left rfl
        rw [e]
        simp only [playLaw]
        ring
      · intro y' _ hy
        refine Finset.sum_eq_zero fun x _ => ?_
        have e : (round Y M w d next).itinUtil r (some ⟨y, c⟩) ⟨y', x⟩ = 0 := dite_eq_right hy
        rw [e, mul_zero]
      · exact fun h => absurd (Finset.mem_univ y) h
    exact h
  have hd : 0 ≤ expFactor r (d y) := (Real.exp_pos _).le
  have hn := ok_menu (hT.2.2.2 y)
  have hu : ∀ x, 0 ≤ (next y).itinUtil r c x := fun x => (itinUtil_mem hr (hT.2.2.2 y) c x).1
  refine le_antisymm (Menu.best_le fun s => ?_) ?_
  · refine (hs s).le.trans (mul_le_mul (mul_le_mul_of_nonneg_left (M.le_reach y s.1) hd)
      ((next y).menu.le_best _ (s.2 y)) ?_ (mul_nonneg hd (Menu.reach_nonneg hT.1 y)))
    exact Finset.sum_nonneg fun x _ => mul_nonneg ((hn (s.2 y)).1 x) (hu x)
  · obtain ⟨i, hi⟩ := M.exists_reach y
    obtain ⟨p, hp⟩ := (next y).menu.exists_best ((next y).itinUtil r c)
    obtain ⟨f, hf⟩ : ∃ f : ∀ y' : Y, (next y').Plan, f y = p :=
      ⟨fun y' => if h : y' = y then h ▸ p else Classical.arbitrary (next y').Plan, dite_eq_left rfl⟩
    have h := (round Y M w d next).menu.le_best ((round Y M w d next).itinUtil r (some ⟨y, c⟩))
      (i, f)
    refine le_trans (le_of_eq ?_) h
    rw [hi, hp, ← hf]
    exact (hs (i, f)).symm

/-- **the bridge**: the count of the published note over several rounds is the count of goals on one
menu. The options are the plans for the whole tree, the outcomes the plays, the goals the
itineraries.

* `hr`, `hT`: `0 ≤ r`; `T.Ok`
* `ζ`: the exponent of capabilities
* `r`: the discount rate, with `hr`: not negative
* `T`: the tree, with `hT`: probability laws, positive volumes, no negative time

The result is the equation. -/
theorem count_eq_goalCount (ζ : ℝ) {r : ℝ} (hr : 0 ≤ r) {T : Tree} (hT : T.Ok) :
    T.count ζ r = goalCount ζ (T.itins r) T.menu := by
  induction T with
  | stop =>
    have h : ∑ c : Unit, stop.itinVol c ^ (1 - ζ) * stop.menu.best (stop.itinUtil r c) ^ ζ = 1 := by
      rw [Fintype.sum_unique]
      have e : stop.menu.best (stop.itinUtil r (default : Unit)) = 1 :=
        Menu.best_const (ok_menu (T := stop) trivial) 1
      have e2 : stop.itinVol (default : Unit) = 1 := rfl
      rw [e, e2, Real.one_rpow, Real.one_rpow, mul_one]
    exact h.symm
  | round Y M w d next ih =>
    let T : Tree := round Y M w d next
    have h : ∑ c : Option (Σ y : Y, (next y).Itin),
        T.itinVol c ^ (1 - ζ) * T.menu.best (T.itinUtil r c) ^ ζ = T.count ζ r := by
      rw [Fintype.sum_option, Fintype.sum_sigma]
      have e : T.menu.best (T.itinUtil r none) = 1 := Menu.best_const (ok_menu hT) 1
      have e2 : T.itinVol none = 1 := rfl
      rw [e, e2, Real.one_rpow, Real.one_rpow, mul_one]
      refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
      rw [ih y (hT.2.2.2 y), goalCount, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hq : 0 ≤ expFactor r (d y) * M.reach y :=
        mul_nonneg (Real.exp_pos _).le (Menu.reach_nonneg hT.1 y)
      have hb : 0 ≤ (next y).menu.best ((next y).itinUtil r c) :=
        Menu.best_nonneg (ok_menu (hT.2.2.2 y)) fun x => (itinUtil_mem hr (hT.2.2.2 y) c x).1
      have e3 : T.itinVol (some ⟨y, c⟩) = w y * (next y).itinVol c := rfl
      rw [best_itin hr hT y c, e3, Real.mul_rpow hq hb,
        Real.mul_rpow (hT.2.1 y).le (itinVol_pos (hT.2.2.2 y) c).le]
      simp only [itins]
      ring
    exact h.symm

/-- **the metric of the published note over several rounds is a power on one menu**, that of the
plans for the whole tree, with the itineraries as goals.

* `hr`, `hT`: `0 ≤ r`; `T.Ok`
* `ζ`: the exponent of capabilities
* `r`: the discount rate, with `hr`: not negative
* `T`: the tree, with `hT`: probability laws, positive volumes, no negative time

The result is the equation. -/
theorem power_eq_goalPower (ζ : ℝ) {r : ℝ} (hr : 0 ≤ r) {T : Tree} (hT : T.Ok) :
    T.power ζ r = goalPower ζ (T.itins r) T.menu := by
  rw [power, goalPower, count_eq_goalCount ζ hr hT]

/-! ### One round -/

/-- **a tree of one round**, after which nothing comes.

* `[Fintype Y]`: `Y` is finite
* `Y`: the waypoints, with `[Fintype Y]`: finitely many
* `M`: the menu
* `w`: the volume of each waypoint
* `d`: the time until each waypoint

The result is a tree. -/
def oneRound {Y : Type} [Fintype Y] (M : Menu Y) (w d : Y → ℝ) : Tree :=
  .round Y M w d fun _ => .stop

/-- on a tree of one round the metric is `noteMenu`.

* `[Fintype Y]`: `Y` is finite
* `hM`: `M.Ok`
* `ζ`: the exponent of capabilities
* `r`: the discount rate
* `Y`: the waypoints, finitely many
* `M`: the menu, with `hM`: its options are probability laws
* `w`: the volume of each waypoint
* `d`: the time until each waypoint

The result is the equation. -/
theorem power_oneRound (ζ r : ℝ) {Y : Type} [Fintype Y] {M : Menu Y} (hM : M.Ok) (w d : Y → ℝ) :
    (oneRound M w d).power ζ r = noteMenu ζ w (fun y => expFactor r (d y)) M := by
  have h : (oneRound M w d).count ζ r = goalCount ζ (stepGoals w fun y => expFactor r (d y)) M := by
    rw [goalCount_step ζ w (t := fun y => expFactor r (d y)) (fun y => (Real.exp_pos _).le) hM]
    simp only [oneRound, count, mul_one]
  rw [power, h, noteMenu, goalPower]

end Tree

end Pool

end SafeAgents

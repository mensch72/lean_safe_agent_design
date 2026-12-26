import Trial.AxiomPool.RoundsTime

/-!
# The pool of axioms: plans for several rounds (trial, for review)

Tools for the axioms that compare the plans of two games.

* `Tree.best_round`: the greatest mean of any goal over the plans of a tree can be computed
  backwards, round by round.
* `GoalMetric`: a metric that reads goals and options, and nothing else; `goalMetric ζ` is the form
  of the published note, and `Tree.goalMetric_itins` says that with the itineraries of a tree as
  goals it is the note's metric. `planMetric` is the number of options in bits, on trees the number
  of plans; it serves as a metric that several axioms exclude.
* `Goals.pull`: goals that read only a part of the outcome.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `GoalMetric`, `Goals.pull`, `planMetric`.
-/

namespace SafeAgents

open WholeAgg WholeLow

namespace Pool

/-- **a metric that reads goals and options**: for every finite set of outcomes, every family of
goals on it and every menu it gives a number, in bits. -/
def GoalMetric : Type 1 := ∀ (Ω : Type) [Fintype Ω], Goals Ω → Menu Ω → ℝ

/-- **the form of the published note**: `(1/ζ) log₂` of the count of goals, `goalPower`.

* `ζ`: the exponent

The result is a metric that reads goals and options. -/
noncomputable def goalMetric (ζ : ℝ) : GoalMetric := fun _ _ G M => goalPower ζ G M

/-- **the number of options** in bits, whatever the goals. On a tree the options are the plans. -/
noncomputable def planMetric : GoalMetric := fun _ _ _ M => Real.logb 2 (Nat.card M.Opt)

/-- **goals that read only a part of the outcome.**

* `Ω`, `Ω'`: the part, and the full outcomes (implicit)
* `G`: the goals on the part
* `f`: what the goals read of a full outcome

The result is the family of the same goals, with the same volumes, on the full outcomes. -/
def Goals.pull {Ω Ω' : Type} (G : Goals Ω) (f : Ω' → Ω) : Goals Ω' where
  Goal := G.Goal
  vol := G.vol
  util := fun g ω => G.util g (f ω)

/-- **the goal to stay alone**: one goal of volume 1, which is attained in any case.

* `Ω`: the outcomes

The result is a family of goals. -/
def staying (Ω : Type) : Goals Ω where
  Goal := Unit
  vol := fun _ => 1
  util := fun _ _ => 1

namespace Tree

/-- **the greatest mean of a goal over the plans of a round**: first the best plan after each
waypoint, then the best option.

* `[Fintype Y]`: `Y` is finite
* `hM`: `M.Ok`
* `Y`, `M`, `w`, `d`, `next`: the round (implicit), with `hM`: probability laws
* `u`: the goal: how far each play attains it

The result is the equation. -/
theorem best_round {Y : Type} [Fintype Y] {M : Menu Y} {w d : Y → ℝ} {next : Y → Tree} (hM : M.Ok)
    (u : (round Y M w d next).Play → ℝ) : (round Y M w d next).menu.best u
      = M.best fun y => (next y).menu.best fun x => u ⟨y, x⟩ := by
  have hs : ∀ s : (round Y M w d next).Plan, ∑ x, (round Y M w d next).playLaw s x * u x
      = ∑ y, M.law s.1 y * ∑ x, (next y).playLaw (s.2 y) x * u ⟨y, x⟩ := fun s => by
    have h : ∑ x : (Σ y : Y, (next y).Play),
        M.law s.1 x.1 * (next x.1).playLaw (s.2 x.1) x.2 * u x
          = ∑ y, M.law s.1 y * ∑ x, (next y).playLaw (s.2 y) x * u ⟨y, x⟩ := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => mul_assoc _ _ _
    exact h
  refine le_antisymm (Menu.best_le fun s => (hs s).le.trans ?_) (Menu.best_le fun i => ?_)
  · exact (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ((next y).menu.le_best _ (s.2 y))
      ((hM s.1).1 y)).trans (M.le_best _ s.1)
  · choose p hp using fun y => (next y).menu.exists_best fun x => u ⟨y, x⟩
    refine (le_of_eq ?_).trans ((round Y M w d next).menu.le_best u (i, p))
    refine Eq.trans ?_ (hs (i, p)).symm
    exact Finset.sum_congr rfl fun y _ => congrArg _ (hp y)

/-- at the end there is one play, and a goal is attained as far as this play attains it.

* `u`: the goal

The result is the equation. -/
theorem best_stop (u : Tree.stop.Play → ℝ) : Tree.stop.menu.best u = u () := by
  have h : ∑ x : Unit, (1 : ℝ) * u x = u () := by rw [Fintype.sum_unique, one_mul]
  exact le_antisymm (Menu.best_le fun _ => h.le) (h.ge.trans (Tree.stop.menu.le_best u ()))

/-- the itineraries of a tree contain the goal to stay, which is attained in any case.

* `r`: the rate of discounting
* `T`: the tree

The result is the property. -/
theorem hasSure_itins (r : ℝ) (T : Tree) : (T.itins r).HasSure := by
  cases T with
  | stop => exact ⟨(() : Unit), fun _ => rfl⟩
  | round Y M w d next => exact ⟨(none : Option (Σ y : Y, (next y).Itin)), fun _ => rfl⟩

/-- **with the itineraries as goals the form `goalMetric` is the metric of the published note.**

* `hr`, `hT`: `0 ≤ r`; `T.Ok`
* `ζ`: the exponent
* `r`: the rate of discounting, with `hr`: not negative
* `T`: the tree, with `hT`: probability laws, positive volumes, no negative time

The result is the equation. -/
theorem goalMetric_itins (ζ : ℝ) {r : ℝ} (hr : 0 ≤ r) {T : Tree} (hT : T.Ok) :
    goalMetric ζ T.Play (T.itins r) T.menu = T.power ζ r := (power_eq_goalPower ζ hr hT).symm

/-- **the number of plans of a round**: the number of options times the numbers of plans after each
waypoint.

* `[Fintype Y]`: `Y` is finite
* `Y`, `M`, `w`, `d`, `next`: the round

The result is the equation. -/
theorem card_plan_round {Y : Type} [Fintype Y] (M : Menu Y) (w d : Y → ℝ) (next : Y → Tree) :
    Nat.card (round Y M w d next).Plan = Nat.card M.Opt * ∏ y, Nat.card (next y).Plan := by
  have h : Nat.card (M.Opt × ∀ y : Y, (next y).Plan)
      = Nat.card M.Opt * ∏ y, Nat.card (next y).Plan := by rw [Nat.card_prod, Nat.card_pi]
  exact h

/-- at the end there is one plan: to do nothing. -/
theorem card_plan_stop : Nat.card Tree.stop.Plan = 1 := by
  have h : Nat.card Unit = 1 := by simp
  exact h

end Tree

end Pool

end SafeAgents

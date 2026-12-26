import Trial.AxiomPool.RoundsPlans

/-!
# The pool of axioms: two games at the same time, over several rounds (trial, for review)

A person plays two games that do not influence each other. In every round it chooses in both, and
then sees what came in both (`Tree.both`); so what it does in the one game may depend on what
happened in the other.

* `AxiomTogether`: **the power over two independent games played at the same time is the sum of the
  two powers**; to see both games gives no further power. The goals of the pair are the pairs of a
  goal for the first game and a goal for the second, attained to the product of the two degrees
  (`Goals.pair`); to stay is a goal in each game, so the goals of one game alone are among them.
* `AxiomSameGameTogether`: **the same game `n` times at the same time gives `n` times the power.**
* `AxiomTogetherTree`, `AxiomTwiceTree`: the stricter reading, in which the pair is one more tree,
  whose waypoints are the pairs of landings.

**Verdicts**

| Axiom | the note's metric | another version |
|---|---|---|
| `AxiomTogether` | holds for any goals and every exponent | fails for the number of plans |
| `AxiomSameGameTogether` | holds for any goals and every exponent | fails for the number of plans |
| `AxiomTogetherTree` | fails for `ζ ≠ 0` | holds for complete plays only, exactly if `r = 0` |
| `AxiomTwiceTree` | fails for `ζ ≠ 0` | |

The reason (`Tree.best_both`): for any two goals, one for each game, the greatest mean of the
product of the two degrees is the product of the two greatest means.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `Tree.both`, `Goals.pair`, `Tree.times`, the axioms.
-/

namespace SafeAgents

open WholeAgg WholeLow

namespace Pool

/-! ### Pairs of goals -/

section
variable {Ω Ω₁ Ω₂ : Type} [Fintype Ω] [Fintype Ω₁] [Fintype Ω₂]

omit [Fintype Ω] [Fintype Ω₁] [Fintype Ω₂] in
/-- **the pairs of goals**, one of the first family and one of the second.

* `Ω₁`, `Ω₂`: the outcomes, the outcomes (implicit)
* `Ω`: the joint outcomes, and `Ω₁`, `Ω₂`: their two parts (implicit)
* `G`, `G'`: the families on the two parts
* `a`, `b`: the two parts of a joint outcome

A pair has the product of the two volumes, and is attained to the product of the two degrees. -/
def Goals.pair (G : Goals Ω₁) (G' : Goals Ω₂) (a : Ω → Ω₁) (b : Ω → Ω₂) : Goals Ω where
  Goal := G.Goal × G'.Goal
  vol := fun g => G.vol g.1 * G'.vol g.2
  util := fun g ω => G.util g.1 (a ω) * G'.util g.2 (b ω)

omit [Fintype Ω] [Fintype Ω₁] [Fintype Ω₂] in
/-- pairs of goals are a proper family, and contain a sure goal if both families do.

* `Ω₁`, `Ω₂`: the outcomes, the outcomes (implicit)
* `hG`, `hG'`, `hs`, `hs'`: `G.Ok`; `G'.Ok`; `G.HasSure`; `G'.HasSure`
* `Ω`: the joint outcomes, and `Ω₁`, `Ω₂`: their two parts, finitely many (all implicit)
* `G`, `G'`: the families, with `hG`, `hG'`: positive volumes, degrees in [0, 1], and `hs`, `hs'`:
  a sure goal
* `a`, `b`: the two parts of a joint outcome

The result is the pair of the two properties. -/
theorem Goals.Ok.pair {G : Goals Ω₁} {G' : Goals Ω₂} (hG : G.Ok) (hG' : G'.Ok) (hs : G.HasSure)
    (hs' : G'.HasSure) (a : Ω → Ω₁) (b : Ω → Ω₂) :
    (G.pair G' a b).Ok ∧ (G.pair G' a b).HasSure := by
  refine ⟨⟨fun g => mul_pos (hG.1 g.1) (hG'.1 g.2), fun g ω =>
    ⟨mul_nonneg (hG.2 g.1 _).1 (hG'.2 g.2 _).1,
      (mul_le_of_le_one_left (hG'.2 g.2 _).1 (hG.2 g.1 _).2).trans (hG'.2 g.2 _).2⟩⟩, ?_⟩
  obtain ⟨g, hg⟩ := hs
  obtain ⟨g', hg'⟩ := hs'
  exact ⟨(g, g'), fun ω => by
    show G.util g (a ω) * G'.util g' (b ω) = 1
    rw [hg, hg', one_mul]⟩

/-- **where the greatest means multiply, the powers add up.**

* `Ω₁`, `Ω₂`: the outcomes, the outcomes (implicit)
* `[Fintype Ω]`, `[Fintype Ω₁]`, `[Fintype Ω₂]`: `Ω` is finite; `Ω₁` is finite; `Ω₂` is finite
* `hG`, `hG'`, `hs`, `hs'`: `G.Ok`; `G'.Ok`; `G.HasSure`; `G'.HasSure`
* `hM`, `hM'`: `M.Ok`; `M'.Ok`
* `Ω`: the joint outcomes, and `Ω₁`, `Ω₂`: their two parts, finitely many (all implicit)
* `ζ`: the exponent
* `G`, `G'`: the families, with `hG`, `hG'`, `hs`, `hs'`: as in `Goals.Ok.pair`
* `M`, `M'`, `L`: the menus of the two parts and of the whole, with `hM`, `hM'`: probability laws
* `a`, `b`: the two parts of a joint outcome
* `h`: for goals `u` and `v` on the two parts, not negative, the greatest means multiply

The result is the equation of the powers. -/
theorem goalPower_pair (ζ : ℝ) {G : Goals Ω₁} {G' : Goals Ω₂} (hG : G.Ok) (hG' : G'.Ok)
    (hs : G.HasSure) (hs' : G'.HasSure) {M : Menu Ω₁} {M' : Menu Ω₂} {L : Menu Ω} (hM : M.Ok)
    (hM' : M'.Ok) {a : Ω → Ω₁} {b : Ω → Ω₂} (h : ∀ (u : Ω₁ → ℝ) (v : Ω₂ → ℝ), (∀ ω, 0 ≤ u ω) →
      (∀ ω, 0 ≤ v ω) → L.best (fun ω => u (a ω) * v (b ω)) = M.best u * M'.best v) :
    goalPower ζ (G.pair G' a b) L = goalPower ζ G M + goalPower ζ G' M' := by
  have e : goalCount ζ (G.pair G' a b) L = goalCount ζ G M * goalCount ζ G' M' := by
    have e1 : ∑ g : G.Goal × G'.Goal, (G.vol g.1 * G'.vol g.2) ^ (1 - ζ)
        * L.best (fun ω => G.util g.1 (a ω) * G'.util g.2 (b ω)) ^ ζ
          = goalCount ζ G M * goalCount ζ G' M' := by
      rw [goalCount, goalCount, Finset.sum_mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun g' _ => ?_
      rw [h _ _ (fun ω => (hG.2 g ω).1) fun ω => (hG'.2 g' ω).1,
        Real.mul_rpow (hG.1 g).le (hG'.1 g').le,
        Real.mul_rpow (Menu.best_nonneg hM fun ω => (hG.2 g ω).1)
          (Menu.best_nonneg hM' fun ω => (hG'.2 g' ω).1)]
      ring
    exact e1
  rw [goalPower, goalPower, goalPower, e, Real.logb_mul (goalCount_pos ζ hG hs hM).ne'
    (goalCount_pos ζ hG' hs' hM').ne', mul_add]

end

namespace Tree

/-! ### Two games at the same time -/

/-- **two games at the same time.** In each round the person chooses in both games and then sees
what came in both; the next round begins when both rounds are over. When one game has ended, the
other goes on alone.

* the two arguments: the trees of the two games

The result is a tree, whose waypoints are the pairs of landings, with the product of the volumes. -/
noncomputable def both : Tree → Tree → Tree
  | .stop, T' => T'
  | @round Y _ M w d next, .stop => @round Y _ M w d next
  | @round Y _ M w d next, @round Y' _ M' w' d' next' =>
    .round (Y × Y') (M.prod M') (fun y => w y.1 * w' y.2) (fun y => max (d y.1) (d' y.2))
      fun y => (next y.1).both (next' y.2)

/-- **the play of the first game** in a play of both.

* `T`, `T'`: an element of `Pool.Tree`
* `T`, `T'` and the last argument: the two trees and the play of both

The result is a play of the first tree. -/
noncomputable def leftPlay : (T T' : Tree) → (T.both T').Play → T.Play
  | .stop, _, _ => (() : Unit)
  | @round _ _ _ _ _ _, .stop, x => x
  | @round _ _ _ _ _ next, @round _ _ _ _ _ next', x =>
    ⟨x.1.1, leftPlay (next x.1.1) (next' x.1.2) x.2⟩

/-- **the play of the second game** in a play of both.

* `T`, `T'`: an element of `Pool.Tree`
* `T`, `T'` and the last argument: the two trees and the play of both

The result is a play of the second tree. -/
noncomputable def rightPlay : (T T' : Tree) → (T.both T').Play → T'.Play
  | .stop, _, x => x
  | @round _ _ _ _ _ _, .stop, _ => (() : Unit)
  | @round _ _ _ _ _ next, @round _ _ _ _ _ next', x =>
    ⟨x.1.2, rightPlay (next x.1.1) (next' x.1.2) x.2⟩

/-- two games at the same time are a tree with the same properties.

* `hT`, `hT'`: `T.Ok`; `T'.Ok`
* `T`, `T'`: the trees, with `hT`, `hT'`: probability laws, positive volumes, no negative time

The result is the property. -/
theorem Ok.both {T : Tree} (hT : T.Ok) {T' : Tree} (hT' : T'.Ok) : (T.both T').Ok := by
  induction T generalizing T' with
  | stop => exact hT'
  | round Y M w d next ih =>
    cases T' with
    | stop => exact hT
    | round Y' M' w' d' next' =>
      exact ⟨hT.1.prod hT'.1, fun y => mul_pos (hT.2.1 y.1) (hT'.2.1 y.2),
        fun y => le_max_of_le_left (hT.2.2.1 y.1), fun y => ih y.1 (hT.2.2.2 y.1) (hT'.2.2.2 y.2)⟩

/-- **to see both games gives no further power over a pair of goals**: the greatest mean of the
product of two goals, one for each game, is the product of the greatest means.

* `hT`, `hT'`, `hu`, `hv`: `T.Ok`; `T'.Ok`; `∀ (x : T.Play), 0 ≤ u x`; `∀ (x : T'.Play), 0 ≤ v x`
* `T`, `T'`: the trees, with `hT`, `hT'`: probability laws, positive volumes, no negative time
* `u`, `v`: the goals for the two games, with `hu`, `hv`: not negative

The result is the equation. -/
theorem best_both {T : Tree} (hT : T.Ok) {T' : Tree} (hT' : T'.Ok) {u : T.Play → ℝ}
    {v : T'.Play → ℝ} (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) :
    (T.both T').menu.best (fun x => u (T.leftPlay T' x) * v (T.rightPlay T' x))
      = T.menu.best u * T'.menu.best v := by
  induction T generalizing T' with
  | stop =>
    rw [best_stop]
    exact T'.menu.best_smul (hu ()) v
  | round Y M w d next ih =>
    cases T' with
    | stop =>
      rw [best_stop, mul_comm]
      refine Eq.trans (congrArg _ (funext fun x => mul_comm _ _))
        ((round Y M w d next).menu.best_smul (hv ()) u)
    | round Y' M' w' d' next' =>
      have e : ∀ y : Y × Y', ((next y.1).both (next' y.2)).menu.best (fun x =>
          u ⟨y.1, (next y.1).leftPlay (next' y.2) x⟩ * v ⟨y.2, (next y.1).rightPlay (next' y.2) x⟩)
            = (next y.1).menu.best (fun x => u ⟨y.1, x⟩)
              * (next' y.2).menu.best fun x => v ⟨y.2, x⟩ := fun y =>
        ih y.1 (hT.2.2.2 y.1) (T' := next' y.2) (hT'.2.2.2 y.2) (u := fun x => u ⟨y.1, x⟩)
          (v := fun x => v ⟨y.2, x⟩) (fun x => hu ⟨y.1, x⟩) fun x => hv ⟨y.2, x⟩
      refine (best_round (hT.1.prod hT'.1) _).trans ?_
      rw [best_round hT.1 u, best_round hT'.1 v, ← Menu.best_prod hT.1 hT'.1
        (fun y => Menu.best_nonneg (ok_menu (hT.2.2.2 y)) fun x => hu ⟨y, x⟩)
        fun y => Menu.best_nonneg (ok_menu (hT'.2.2.2 y)) fun x => hv ⟨y, x⟩]
      exact congrArg _ (funext e)

/-- **the same game several times at the same time.**

* the first argument: how often
* the second argument: the tree

The result is a tree. -/
noncomputable def times : ℕ → Tree → Tree
  | 0, _ => .stop
  | n + 1, T => T.both (times n T)

/-- **one goal for each of the games.**

* `T`: the tree (implicit)
* `G`: the goals on its plays
* `n`: how often the game is played

The result is the family of the lists of one goal for each game. -/
noncomputable def timesGoals {T : Tree} (G : Goals T.Play) : (n : ℕ) → Goals (times n T).Play
  | 0 => staying _
  | n + 1 => G.pair (timesGoals G n) (T.leftPlay (times n T)) (T.rightPlay (times n T))

end Tree

/-! ### The axioms -/

/-- **The power over two independent games played at the same time is the sum of the two powers.**
The goals of the pair are the pairs of goals.

* `X`: the metric

The axiom quantifies over the trees `T`, `T'` and the families `G`, `G'` of goals on their plays,
each with a sure goal, as to stay. The result is a proposition. -/
def AxiomTogether (X : GoalMetric) : Prop := ∀ (T T' : Tree) (G : Goals T.Play)
  (G' : Goals T'.Play), T.Ok → T'.Ok → G.Ok → G'.Ok → G.HasSure → G'.HasSure →
    X _ (G.pair G' (T.leftPlay T') (T.rightPlay T')) (T.both T').menu
      = X _ G T.menu + X _ G' T'.menu

/-- **The same game `n` times at the same time gives `n` times the power.** The goals are the lists
of one goal for each of the games.

* `X`: the metric

The axiom quantifies over the number `n`, the tree `T` and the goals `G` on its plays, with a sure
goal, as to stay. The result is a proposition. -/
def AxiomSameGameTogether (X : GoalMetric) : Prop := ∀ (n : ℕ) (T : Tree) (G : Goals T.Play),
  T.Ok → G.Ok →
  G.HasSure → X _ (Tree.timesGoals G n) (T.times n).menu = n * X _ G T.menu

/-- the axiom for two games gives the one for `n` equal games, if one who can only stay has no
power.

* `H`: `Pool.AxiomTogether X`
* `h0`: `X Pool.Tree.stop.Play (Pool.staying Pool.Tree.stop.Play) Pool.Tree.stop.menu = 0`
* `X`: the metric (implicit), with `H`: the axiom for two games, and `h0`: at the end, with the one
  goal to stay, there is no power

The result is the axiom for `n` equal games. -/
theorem AxiomTogether.sameGame {X : GoalMetric} (H : AxiomTogether X)
    (h0 : X _ (staying Tree.stop.Play) Tree.stop.menu = 0) : AxiomSameGameTogether X := by
  intro n T G hT hG hs
  have h : ∀ n, (T.times n).Ok ∧ (Tree.timesGoals G n).Ok ∧ (Tree.timesGoals G n).HasSure :=
    fun n => by
      induction n with
      | zero =>
        exact ⟨trivial, ⟨fun _ => one_pos, fun _ _ => ⟨zero_le_one, le_rfl⟩⟩, (), fun _ => rfl⟩
      | succ n ih => exact ⟨hT.both ih.1, hG.pair ih.2.1 hs ih.2.2 _ _⟩
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul]; exact h0
  | succ n ih =>
    refine (H T (T.times n) G (Tree.timesGoals G n) hT (h n).1 hG (h n).2.1 hs (h n).2.2).trans ?_
    rw [ih]
    push_cast
    ring

/-- **the form of the published note meets both axioms**, for any goals and every exponent.

* `ζ`: the exponent

The result is the conjunction of the two axioms. -/
theorem note_together (ζ : ℝ) :
    AxiomTogether (goalMetric ζ) ∧ AxiomSameGameTogether (goalMetric ζ) := by
  have H : AxiomTogether (goalMetric ζ) := fun T T' G G' hT hT' hG hG' hs hs' =>
    goalPower_pair ζ hG hG' hs hs' (Tree.ok_menu hT) (Tree.ok_menu hT') fun u v hu hv =>
      Tree.best_both hT hT' hu hv
  refine ⟨H, H.sameGame ?_⟩
  have h : goalCount ζ (staying Tree.stop.Play) Tree.stop.menu = 1 := by
    show ∑ _g : Unit, (1 : ℝ) ^ (1 - ζ) * Tree.stop.menu.best (fun _ => 1) ^ ζ = 1
    rw [Tree.best_stop, Fintype.sum_unique, Real.one_rpow, Real.one_rpow, one_mul]
  rw [goalMetric, goalPower, h, Real.logb_one, mul_zero]

/-- **over the itineraries of two games the note's metric adds up**: a pair of itineraries is
attained if both are, each discounted for its own time.

* `hr`, `hT`, `hT'`: `0 ≤ r`; `T.Ok`; `T'.Ok`
* `ζ`: the exponent
* `r`: the rate of discounting, with `hr`: not negative
* `T`, `T'`: the trees, with `hT`, `hT'`: probability laws, positive volumes, no negative time

The result is the equation. -/
theorem note_together_itins (ζ : ℝ) {r : ℝ} (hr : 0 ≤ r) {T T' : Tree} (hT : T.Ok) (hT' : T'.Ok) :
    goalMetric ζ _ ((T.itins r).pair (T'.itins r) (T.leftPlay T') (T.rightPlay T')) (T.both T').menu
      = T.power ζ r + T'.power ζ r := by
  rw [(note_together ζ).1 T T' _ _ hT hT' (Tree.ok_itins hr hT) (Tree.ok_itins hr hT')
    (T.hasSure_itins r) (T'.hasSure_itins r), Tree.goalMetric_itins ζ hr hT,
    Tree.goalMetric_itins ζ hr hT']

/-- **a coin, and then a choice between two doors.** -/
noncomputable def tossThenDoors : Tree :=
  .round Bool coinMenu (fun _ => 1) (fun _ => 0) fun _ => Tree.hall Bool 0

/-- the example is a tree. -/
theorem ok_tossThenDoors : tossThenDoors.Ok :=
  ⟨coinMenu_ok, fun _ => one_pos, fun _ => le_rfl, fun _ => Tree.ok_hall Bool le_rfl⟩

/-- the numbers of plans of the example: 4 for one game, 256 for two games at the same time.

The result is the pair of equations. -/
theorem card_tossThenDoors : Nat.card tossThenDoors.Plan = 4 ∧
    Nat.card (tossThenDoors.both tossThenDoors).Plan = 256 := by
  have e : ∀ (Y : Type) [Fintype Y] (M : Menu Y) (w d : Y → ℝ),
      Nat.card (Tree.round Y M w d fun _ => Tree.stop).Plan = Nat.card M.Opt := fun Y _ M w d => by
    rw [Tree.card_plan_round, Finset.prod_congr rfl fun y _ => Tree.card_plan_stop]
    simp
  constructor
  · refine (Tree.card_plan_round _ _ _ _).trans ?_
    refine (congrArg _ (Finset.prod_congr rfl fun y _ => e Bool (doors Bool) (fun _ => 1)
      fun _ => 0)).trans ?_
    show Nat.card Unit * ∏ _y : Bool, Nat.card Bool = 4
    simp
  · refine (Tree.card_plan_round (Y := Bool × Bool) _ _ _ _).trans ?_
    refine (congrArg _ (Finset.prod_congr rfl fun y _ => e (Bool × Bool)
      ((doors Bool).prod (doors Bool)) (fun _ => 1 * 1) fun _ => max 0 0)).trans ?_
    show Nat.card (Unit × Unit) * ∏ _y : Bool × Bool, Nat.card (Bool × Bool) = 256
    simp

/-- **the number of plans fails both axioms**: a plan for two games at the same time also says how
the choice in the one depends on what came in the other. In the example, twice a coin and then a
choice, each game has 4 plans and the pair 256.

The result is the conjunction of the two negations. -/
theorem not_planMetric_together :
    ¬ AxiomTogether planMetric ∧ ¬ AxiomSameGameTogether planMetric := by
  have hG : (staying tossThenDoors.Play).Ok :=
    ⟨fun _ => one_pos, fun _ _ => ⟨zero_le_one, le_rfl⟩⟩
  have hs : (staying tossThenDoors.Play).HasSure := ⟨(), fun _ => rfl⟩
  have h0 : Real.logb 2 ((256 : ℕ) : ℝ)
      ≠ Real.logb 2 ((4 : ℕ) : ℝ) + Real.logb 2 ((4 : ℕ) : ℝ) := by
    rw [← Real.logb_mul (by norm_num) (by norm_num)]
    intro h
    have h2 := Real.logb_injOn_pos one_lt_two (Set.mem_Ioi.2 (by norm_num : (0 : ℝ) < (256 : ℕ)))
      (Set.mem_Ioi.2 (by norm_num : (0 : ℝ) < (4 : ℕ) * (4 : ℕ))) h
    norm_num at h2
  constructor
  · intro H
    have h : Real.logb 2 (Nat.card (tossThenDoors.both tossThenDoors).Plan)
        = Real.logb 2 (Nat.card tossThenDoors.Plan) + Real.logb 2 (Nat.card tossThenDoors.Plan) :=
      H tossThenDoors tossThenDoors (staying _) (staying _) ok_tossThenDoors ok_tossThenDoors hG hG
        hs hs
    rw [card_tossThenDoors.1, card_tossThenDoors.2] at h
    exact h0 h
  · intro H
    have h : Real.logb 2 (Nat.card (tossThenDoors.both tossThenDoors).Plan)
        = (2 : ℕ) * Real.logb 2 (Nat.card tossThenDoors.Plan) :=
      H 2 tossThenDoors (staying _) ok_tossThenDoors hG hs
    rw [card_tossThenDoors.1, card_tossThenDoors.2, Nat.cast_two, two_mul] at h
    exact h0 h

/-! ### The stricter reading: the pair as one more tree -/

/-- **The power over two independent games played at the same time is the sum of the two powers**,
if the pair is described as one more tree, whose waypoints are the pairs of landings.

* `X`: the power of a tree

The axiom quantifies over the two trees. The result is a proposition. -/
def AxiomTogetherTree (X : Tree → ℝ) : Prop := ∀ T T' : Tree, T.Ok → T'.Ok →
  X (T.both T') = X T + X T'

/-- **The same game twice at the same time gives twice the power**, if the pair is described as one
more tree.

* `X`: the power of a tree

The axiom quantifies over the tree. The result is a proposition. -/
def AxiomTwiceTree (X : Tree → ℝ) : Prop := ∀ T : Tree, T.Ok → X (T.both T) = 2 * X T

/-- the axiom for two games gives the one for twice the same game.

* `H`: `Pool.AxiomTogetherTree X`
* `X`: the power of a tree (implicit), with `H`: the axiom for two games

The result is the axiom. -/
theorem AxiomTogetherTree.twice {X : Tree → ℝ} (H : AxiomTogetherTree X) : AxiomTwiceTree X :=
  fun T hT => by rw [H T T hT hT, two_mul]

/-- the greatest probability of a pair of outcomes.

* `[Fintype Y]`, `[Fintype Y']`: `Y` is finite; `Y'` is finite
* `hM`, `hM'`: `M.Ok`; `M'.Ok`
* `Y`, `Y'`: the outcomes (implicit)
* `M`, `M'`: the menus, with `hM`, `hM'`: probability laws
* `y`: the pair

The result is the product of the two greatest probabilities. -/
theorem reach_pair {Y Y' : Type} [Fintype Y] [Fintype Y'] {M : Menu Y} {M' : Menu Y'} (hM : M.Ok)
    (hM' : M'.Ok) (y : Y × Y') : (M.prod M').reach y = M.reach y.1 * M'.reach y.2 := by
  refine le_antisymm (Menu.reach_le fun i => mul_le_mul (M.le_reach _ i.1) (M'.le_reach _ i.2)
    ((hM' i.2).1 _) (Menu.reach_nonneg hM _)) ?_
  obtain ⟨i, hi⟩ := M.exists_reach y.1
  obtain ⟨j, hj⟩ := M'.exists_reach y.2
  rw [hi, hj]
  exact (M.prod M').le_reach y (i, j)

/-- **the note's metric fails both axioms in the stricter reading**: with one sure landing in each
game the pair has one waypoint, so its count is 2, not 4.

* `hζ`: `ζ ≠ 0`
* `ζ`: the exponent, with `hζ`: not 0
* `r`: the rate of discounting

The result is the conjunction of the two negations. -/
theorem not_note_togetherTree {ζ : ℝ} (hζ : ζ ≠ 0) (r : ℝ) :
    ¬ AxiomTogetherTree (Tree.power ζ r) ∧ ¬ AxiomTwiceTree (Tree.power ζ r) := by
  have H : ¬ AxiomTwiceTree (Tree.power ζ r) := fun H => by
    have k : (Tree.stop.pass 1 0).Ok := Tree.Ok.pass (T := .stop) trivial one_pos le_rfl
    have h := H _ k
    have e1 : (Tree.stop.pass 1 0).count ζ r = 2 := by
      rw [Tree.count_pass, Tree.count, expFactor_zero]; norm_num
    have e2 : ((Tree.stop.pass 1 0).both (Tree.stop.pass 1 0)).count ζ r = 2 := by
      show 1 + ∑ y : Unit × Unit, ((1 : ℝ) * 1) ^ (1 - ζ)
        * (expFactor r (max 0 0) * (only.prod only).reach y) ^ ζ * 1 = 2
      simp only [reach_pair only_spec.1 only_spec.1, only_spec.2, max_self, expFactor_zero]
      norm_num
    rw [Tree.power, Tree.power, e1, e2, Real.logb_self_eq_one one_lt_two, mul_one] at h
    exact one_div_ne_zero hζ (by linarith)
  exact ⟨fun H' => H H'.twice, H⟩

namespace Tree

/-- the count of complete plays is positive.

* `hT`: `T.Ok`
* `ζ`, `r`: the exponent and the rate of discounting
* `T`: the tree, with `hT`: probability laws, positive volumes, no negative time

The result is the inequality. -/
theorem endCount_pos (ζ r : ℝ) {T : Tree} (hT : T.Ok) : 0 < T.endCount ζ r := by
  induction T with
  | stop => exact one_pos
  | round Y M w d next ih =>
    obtain ⟨y, hy⟩ := exists_factor_pos ζ r hT.1 hT.2.1 d
    exact Finset.sum_pos' (fun y _ => mul_nonneg (factor_nonneg ζ r hT.1 hT.2.1 d y)
      (ih y (hT.2.2.2 y)).le) ⟨y, Finset.mem_univ y, mul_pos hy (ih y (hT.2.2.2 y))⟩

/-- **without discounting the counts of complete plays multiply.**

* `hT`, `hT'`: `T.Ok`; `T'.Ok`
* `ζ`: the exponent
* `T`, `T'`: the trees, with `hT`, `hT'`: probability laws, positive volumes, no negative time

The result is the equation. -/
theorem endCount_both (ζ : ℝ) {T : Tree} (hT : T.Ok) {T' : Tree} (hT' : T'.Ok) :
    (T.both T').endCount ζ 0 = T.endCount ζ 0 * T'.endCount ζ 0 := by
  have h0 : ∀ d, expFactor 0 d = 1 := fun d => by simp [expFactor]
  induction T generalizing T' with
  | stop => exact (one_mul _).symm
  | round Y M w d next ih =>
    cases T' with
    | stop => exact (mul_one _).symm
    | round Y' M' w' d' next' =>
      show ∑ y : Y × Y', (w y.1 * w' y.2) ^ (1 - ζ) * (expFactor 0 (max (d y.1) (d' y.2))
        * (M.prod M').reach y) ^ ζ * ((next y.1).both (next' y.2)).endCount ζ 0 = _
      rw [endCount, endCount, Finset.sum_mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
      rw [ih y (hT.2.2.2 y) (hT'.2.2.2 y'), reach_pair hT.1 hT'.1, h0, h0, h0, one_mul, one_mul,
        one_mul, Real.mul_rpow (hT.2.1 y).le (hT'.2.1 y').le,
        Real.mul_rpow (Menu.reach_nonneg hT.1 y) (Menu.reach_nonneg hT'.1 y')]
      ring

end Tree

/-- **the power that counts complete plays only meets the stricter reading exactly without
discounting**: the time of a common round is counted once for the pair and twice in the sum.

* `hζ`: `ζ ≠ 0`
* `ζ`: the exponent, with `hζ`: not 0
* `r`: the rate of discounting

The result is the equivalence with `r = 0`. -/
theorem endPower_togetherTree_iff {ζ : ℝ} (hζ : ζ ≠ 0) (r : ℝ) :
    AxiomTogetherTree (Tree.endPower ζ r) ↔ r = 0 := by
  constructor
  · intro H
    have k : (Tree.stop.pass 1 1).Ok := Tree.Ok.pass (T := .stop) trivial one_pos zero_le_one
    have h := H _ _ k k
    have kp : 0 < expFactor r 1 ^ ζ := Real.rpow_pos_of_pos (Real.exp_pos _) _
    have e1 : (Tree.stop.pass 1 1).endCount ζ r = expFactor r 1 ^ ζ := by
      show ∑ y : Unit, (1 : ℝ) ^ (1 - ζ) * (expFactor r 1 * only.reach y) ^ ζ * 1 = _
      rw [Fintype.sum_unique, only_spec.2, Real.one_rpow, one_mul, mul_one, mul_one]
    have e2 : ((Tree.stop.pass 1 1).both (Tree.stop.pass 1 1)).endCount ζ r
        = expFactor r 1 ^ ζ := by
      show ∑ y : Unit × Unit, ((1 : ℝ) * 1) ^ (1 - ζ)
        * (expFactor r (max 1 1) * (only.prod only).reach y) ^ ζ * 1 = _
      simp [reach_pair only_spec.1 only_spec.1, only_spec.2]
    rw [Tree.endPower, Tree.endPower, e1, e2] at h
    have h1 : 1 / ζ * Real.logb 2 (expFactor r 1 ^ ζ) = 0 := by linarith
    have h2 := (mul_eq_zero.1 h1).resolve_left (one_div_ne_zero hζ)
    have h3 : expFactor r 1 ^ ζ = 1 := Real.logb_injOn_pos one_lt_two (Set.mem_Ioi.2 kp)
      (Set.mem_Ioi.2 one_pos) (h2.trans Real.logb_one.symm)
    rw [expFactor, ← Real.exp_mul, Real.exp_eq_one_iff] at h3
    exact (mul_eq_zero.1 (show r * ζ = 0 by linarith)).resolve_right hζ
  · rintro rfl T T' hT hT'
    rw [Tree.endPower, Tree.endPower, Tree.endPower, Tree.endCount_both ζ hT hT',
      Real.logb_mul (Tree.endCount_pos ζ 0 hT).ne' (Tree.endCount_pos ζ 0 hT').ne', mul_add]

end Pool

end SafeAgents

import Trial.AxiomPool.RoundsTogether

/-!
# The pool of axioms: one game after another (trial, for review)

After each complete play of a first game a second game follows (`Tree.attach`); if it is the same
after every play, it is independent of the first (`Tree.andThen`).

* `AxiomAfter`: **the power over two independent games played one after the other is the sum of the
  two powers.** The goals of the sequence are the pairs of a goal for the first game and a goal for
  the second, attained to the product of the two degrees (`Goals.pair`); each goal is discounted
  from the start of its own game. `AxiomAnyOrder`: **the order of two independent games does not
  matter.**
* `AxiomAfterTree`, `AxiomAnyOrderTree`: the stricter reading, in which the sequence is one more
  tree with its itineraries.
* `AxiomBetween`: **if the second game depends on how the first ended, power lies between that with
  the worst and that with the best second game after every end.** `AxiomSumAtMost`,
  `AxiomSumAtLeast`: the same with the sum of the power of the first game and the power of the best,
  or of the worst, second game.

**Verdicts** for the metric of the published note, `ζ > 0`:

| Axiom | the note's metric | complete plays only | another version |
|---|---|---|---|
| `AxiomAfter`, `AxiomAnyOrder` | hold for any goals | | fail for the number of plans |
| `AxiomAfterTree`, `AxiomAnyOrderTree` | fail | hold | |
| `AxiomBetween` | holds | | fails for a look-ahead of two rounds |
| `AxiomSumAtMost` | holds | holds | |
| `AxiomSumAtLeast` | fails | holds | |

**The exact formula** (`Tree.count_andThen`): with the note's count `V` and the count `B` of
complete plays, `V(T; T') = V(T) + B(T) (V(T') − 1)` and `B(T; T') = B(T) B(T')`. So the power of
the sequence is at most the sum of the two powers, and equal to it exactly if one of the games is
empty (`power_andThen`); the order does not matter exactly if `(V − 1)(1 − B') = (V' − 1)(1 − B)`
(`power_andThen_comm_iff`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `Tree.andThen`, `Tree.firstPlay`, `Tree.thenPlay`, the axioms.
-/

namespace SafeAgents

open WholeAgg WholeLow

namespace Pool

/-- some outcome of a menu has a positive reach.

* `[Fintype Ω]`: `Ω` is finite
* `hM`: `M.Ok`
* `Ω`: the outcomes, finitely many (implicit)
* `M`: the menu, with `hM`: probability laws

The result is such an outcome. -/
theorem exists_reach_pos {Ω : Type} [Fintype Ω] {M : Menu Ω} (hM : M.Ok) : ∃ y, 0 < M.reach y := by
  obtain ⟨i⟩ := M.ne
  by_contra h
  have h0 := Finset.sum_nonpos fun y (_ : y ∈ Finset.univ) =>
    (M.le_reach y i).trans (not_lt.1 fun hy => h ⟨y, hy⟩)
  exact absurd ((hM i).2.symm.le.trans h0) (by norm_num)

namespace Tree

/-! ### One game after another -/

/-- **one game after another**: the second follows after every complete play of the first.

* `T`, `T'`: the two games

The result is a tree. -/
def andThen (T T' : Tree) : Tree := T.attach fun _ => T'

/-- **the play of the first game** in a play of the sequence.

* `T`, `T'`: an element of `Pool.Tree`
* `T`, `T'` and the last argument: the two trees and the play of the sequence

The result is a play of the first tree. -/
def firstPlay : (T T' : Tree) → (T.andThen T').Play → T.Play
  | .stop, _, _ => (() : Unit)
  | @round _ _ _ _ _ next, T', x => ⟨x.1, firstPlay (next x.1) T' x.2⟩

/-- **the play of the second game** in a play of the sequence.

* `T`, `T'`: an element of `Pool.Tree`
* `T`, `T'` and the last argument: the two trees and the play of the sequence

The result is a play of the second tree. -/
def thenPlay : (T T' : Tree) → (T.andThen T').Play → T'.Play
  | .stop, _, x => x
  | @round _ _ _ _ _ next, T', x => thenPlay (next x.1) T' x.2

/-- **over pairs of goals, one for each game, the greatest means multiply.**

* `hT`, `hT'`, `hu`, `hv`: `T.Ok`; `T'.Ok`; `∀ (x : T.Play), 0 ≤ u x`; `∀ (x : T'.Play), 0 ≤ v x`
* `T`, `T'`: the trees, with `hT`: probability laws, positive volumes, no negative time, and `hT'`
* `u`, `v`: the goals for the two games, with `hu`, `hv`: not negative

The result is the equation. -/
theorem best_andThen {T : Tree} (hT : T.Ok) {T' : Tree} (hT' : T'.Ok) {u : T.Play → ℝ}
    {v : T'.Play → ℝ} (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) :
    (T.andThen T').menu.best (fun x => u (T.firstPlay T' x) * v (T.thenPlay T' x))
      = T.menu.best u * T'.menu.best v := by
  induction T with
  | stop =>
    rw [best_stop]
    exact T'.menu.best_smul (hu ()) v
  | round Y M w d next ih =>
    have e : ∀ y : Y, ((next y).andThen T').menu.best (fun x =>
        u ⟨y, (next y).firstPlay T' x⟩ * v ((next y).thenPlay T' x))
          = T'.menu.best v * (next y).menu.best fun x => u ⟨y, x⟩ := fun y =>
      (ih y (hT.2.2.2 y) (u := fun x => u ⟨y, x⟩) fun x => hu ⟨y, x⟩).trans (mul_comm _ _)
    refine (best_round (next := fun y => (next y).andThen T') hT.1 _).trans ?_
    rw [best_round hT.1 u, mul_comm, ← M.best_smul (Menu.best_nonneg (ok_menu hT') hv)]
    exact congrArg _ (funext e)

/-! ### The counts of a sequence -/

/-- **the factor of a complete play** in the note's count: the product of the factors of its
landings.

* `T`: an element of `Pool.Tree`
* `ζ`, `r`: the exponent and the rate of discounting
* `T` and the last argument: the tree and the play

The result is a real number. -/
noncomputable def playFactor (ζ r : ℝ) : (T : Tree) → T.Play → ℝ
  | .stop, _ => 1
  | @round _ _ M w d next, x => factor ζ r M w d x.1 * (next x.1).playFactor ζ r x.2

/-- the factor of a play is not negative, and it is 0 for a play that cannot be reached.

* `hζ`, `hT`: `ζ ≠ 0`; `T.Ok`
* `ζ`: the exponent, with `hζ`: not 0
* `r`: the rate of discounting
* `T`: the tree, with `hT`: probability laws, positive volumes, no negative time
* `x`: the play

The result is the pair of the two properties. -/
theorem playFactor_spec {ζ : ℝ} (hζ : ζ ≠ 0) (r : ℝ) {T : Tree} (hT : T.Ok) (x : T.Play) :
    0 ≤ T.playFactor ζ r x ∧ (¬ 0 < T.menu.reach x → T.playFactor ζ r x = 0) := by
  induction T with
  | stop =>
    exact ⟨zero_le_one, fun h => absurd ((one_pos (α := ℝ)).trans_le
      (Tree.stop.menu.le_reach x (() : Unit))) h⟩
  | round Y M w d next ih =>
    obtain ⟨y, x⟩ := x
    have i := ih y (hT.2.2.2 y) x
    refine ⟨mul_nonneg (factor_nonneg ζ r hT.1 hT.2.1 d y) i.1, fun h => ?_⟩
    show factor ζ r M w d y * (next y).playFactor ζ r x = 0
    rw [reach_play hT y x] at h
    by_cases hy : 0 < M.reach y
    · rw [i.2 fun hx => h (mul_pos hy hx), mul_zero]
    · rw [factor, le_antisymm (not_lt.1 hy) (Menu.reach_nonneg hT.1 y), mul_zero,
        Real.zero_rpow hζ, mul_zero, zero_mul]

/-- **the counts of a tree after which other trees follow.** Of the first tree only the factors of
its complete plays enter, besides its own count.

* `ζ`, `r`: the exponent and the rate of discounting
* `T`: the tree
* `f`: what follows after each complete play

The result is the pair of equations for the note's count and the count of complete plays. -/
theorem count_attach (ζ r : ℝ) (T : Tree) (f : T.Play → Tree) :
    (T.attach f).count ζ r
        = T.count ζ r + ∑ x, T.playFactor ζ r x * ((f x).count ζ r - 1) ∧
      (T.attach f).endCount ζ r = ∑ x, T.playFactor ζ r x * (f x).endCount ζ r := by
  induction T with
  | stop =>
    have h : ∀ g : Unit → ℝ, ∑ x : Unit, (1 : ℝ) * g x = g () := fun g => by
      rw [Fintype.sum_unique, one_mul]
    constructor
    · refine Eq.trans ?_ (congrArg (1 + ·) (h fun x => (f x).count ζ r - 1)).symm
      exact (add_sub_cancel 1 _).symm
    · exact (h fun x => (f x).endCount ζ r).symm
  | round Y M w d next ih =>
    have h : ∀ g : (Σ y : Y, (next y).Play) → ℝ,
        ∑ x : (Σ y : Y, (next y).Play), factor ζ r M w d x.1 * (next x.1).playFactor ζ r x.2 * g x
          = ∑ y, factor ζ r M w d y * ∑ x, (next y).playFactor ζ r x * g ⟨y, x⟩ := fun g => by
      rw [Fintype.sum_sigma]
      simp only [Finset.mul_sum, mul_assoc]
    constructor
    · refine Eq.trans ?_ (congrArg ((round Y M w d next).count ζ r + ·)
        (h fun x => (f x).count ζ r - 1)).symm
      rw [attach, count_round, count_round, add_assoc, ← Finset.sum_add_distrib]
      exact congrArg (1 + ·) (Finset.sum_congr rfl fun y _ => by
        rw [(ih y fun x => f ⟨y, x⟩).1, mul_add])
    · refine Eq.trans ?_ (h fun x => (f x).endCount ζ r).symm
      exact Finset.sum_congr rfl fun y _ => congrArg _ (ih y fun x => f ⟨y, x⟩).2

/-- the count of complete plays is the sum of their factors.

* `ζ`, `r`: the exponent and the rate of discounting
* `T`: the tree

The result is the equation. -/
theorem endCount_eq_factors (ζ r : ℝ) (T : Tree) : T.endCount ζ r = ∑ x, T.playFactor ζ r x := by
  have h : T.attach (fun _ => stop) = T := by
    induction T with
    | stop => rfl
    | round Y M w d next ih =>
      rw [attach]
      exact congrArg _ (funext fun y => ih y)
  have h2 := (count_attach ζ r T fun _ => stop).2
  rw [h] at h2
  rw [h2]
  exact Finset.sum_congr rfl fun x _ => mul_one _

/-- **the exact formulas for one game after another.**

* `ζ`, `r`: the exponent and the rate of discounting
* `T`, `T'`: the trees

The result is the pair of equations for the note's count and the count of complete plays. -/
theorem count_andThen (ζ r : ℝ) (T T' : Tree) :
    (T.andThen T').count ζ r = T.count ζ r + T.endCount ζ r * (T'.count ζ r - 1) ∧
      (T.andThen T').endCount ζ r = T.endCount ζ r * T'.endCount ζ r := by
  rw [endCount_eq_factors ζ r T, Finset.sum_mul, Finset.sum_mul]
  exact count_attach ζ r T fun _ => T'

/-- the count of complete plays is at most the note's count, and less by at least 1 if there is a
round.

* `hT`: `T.Ok`
* `ζ`, `r`: the exponent and the rate of discounting
* `T`: the tree, with `hT`: probability laws, positive volumes, no negative time

The result is the pair of the two inequalities. -/
theorem endCount_le_count (ζ r : ℝ) {T : Tree} (hT : T.Ok) : T.endCount ζ r ≤ T.count ζ r ∧
    (T ≠ stop → T.endCount ζ r + 1 ≤ T.count ζ r) := by
  induction T with
  | stop => exact ⟨le_rfl, fun h => absurd rfl h⟩
  | round Y M w d next ih =>
    have h : ∑ y, factor ζ r M w d y * (next y).endCount ζ r
        ≤ ∑ y, factor ζ r M w d y * (next y).count ζ r := Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (ih y (hT.2.2.2 y)).1 (factor_nonneg ζ r hT.1 hT.2.1 d y)
    have h1 : (round Y M w d next).endCount ζ r + 1 ≤ (round Y M w d next).count ζ r := by
      rw [count_round, add_comm]
      exact add_le_add le_rfl h
    exact ⟨by linarith, fun _ => h1⟩

/-- one game after another is a tree with the same properties.

* `hT`, `hT'`: `T.Ok`; `T'.Ok`
* `T`, `T'`: the trees, with `hT`, `hT'`: probability laws, positive volumes, no negative time

The result is the property. -/
theorem Ok.andThen {T T' : Tree} (hT : T.Ok) (hT' : T'.Ok) : (T.andThen T').Ok :=
  hT.attach fun _ => hT'

end Tree

/-! ### Pairs of goals -/

/-- **The power over two independent games played one after the other is the sum of the two
powers.** The goals of the sequence are the pairs of goals.

* `X`: the metric

The axiom quantifies over the trees `T`, `T'` and the families `G`, `G'` of goals on their plays,
each with a sure goal, as to stay. The result is a proposition. -/
def AxiomAfter (X : GoalMetric) : Prop := ∀ (T T' : Tree) (G : Goals T.Play) (G' : Goals T'.Play),
  T.Ok → T'.Ok → G.Ok → G'.Ok → G.HasSure → G'.HasSure →
    X _ (G.pair G' (T.firstPlay T') (T.thenPlay T')) (T.andThen T').menu
      = X _ G T.menu + X _ G' T'.menu

/-- **The order of two independent games does not matter.** The goals of both sequences are the
pairs of goals.

* `X`: the metric

The axiom quantifies over the same data as `AxiomAfter`. The result is a proposition. -/
def AxiomAnyOrder (X : GoalMetric) : Prop := ∀ (T T' : Tree) (G : Goals T.Play)
  (G' : Goals T'.Play), T.Ok → T'.Ok → G.Ok → G'.Ok → G.HasSure → G'.HasSure →
    X _ (G.pair G' (T.firstPlay T') (T.thenPlay T')) (T.andThen T').menu
      = X _ (G'.pair G (T'.firstPlay T) (T'.thenPlay T)) (T'.andThen T).menu

/-- where the powers add up, the order does not matter.

* `H`: `Pool.AxiomAfter X`
* `X`: the metric (implicit), with `H`: the axiom of the sum

The result is the axiom of the order. -/
theorem AxiomAfter.anyOrder {X : GoalMetric} (H : AxiomAfter X) : AxiomAnyOrder X :=
  fun T T' G G' hT hT' hG hG' hs hs' => by
    rw [H T T' G G' hT hT' hG hG' hs hs', H T' T G' G hT' hT hG' hG hs' hs, add_comm]

/-- **the form of the published note meets both axioms**, for any goals and every exponent.

* `ζ`: the exponent

The result is the conjunction of the two axioms. -/
theorem note_after (ζ : ℝ) : AxiomAfter (goalMetric ζ) ∧ AxiomAnyOrder (goalMetric ζ) := by
  have H : AxiomAfter (goalMetric ζ) := fun T T' G G' hT hT' hG hG' hs hs' =>
    goalPower_pair ζ hG hG' hs hs' (Tree.ok_menu hT) (Tree.ok_menu hT') fun u v hu hv =>
      Tree.best_andThen hT hT' hu hv
  exact ⟨H, H.anyOrder⟩

/-- **the number of plans fails both axioms**: after a coin, a plan says what to choose after each
side of it. A coin and then a choice between two doors has 4 plans, the choice and then the coin has
2, as has the choice alone.

The result is the conjunction of the two negations. -/
theorem not_planMetric_after : ¬ AxiomAfter planMetric ∧ ¬ AxiomAnyOrder planMetric := by
  have H : ¬ AxiomAnyOrder planMetric := fun H => by
    have k1 : (Tree.oneRound coinMenu (fun _ => 1) fun _ => 0).Ok :=
      ⟨coinMenu_ok, fun _ => one_pos, fun _ => le_rfl, fun _ => trivial⟩
    have k2 : (Tree.hall Bool 0).Ok := Tree.ok_hall Bool le_rfl
    have hG : ∀ Ω : Type, (staying Ω).Ok ∧ (staying Ω).HasSure := fun Ω =>
      ⟨⟨fun _ => one_pos, fun _ _ => ⟨zero_le_one, le_rfl⟩⟩, (), fun _ => rfl⟩
    have h : Real.logb 2 (Nat.card tossThenDoors.Plan) = Real.logb 2 (Nat.card
        ((Tree.hall Bool 0).andThen (Tree.oneRound coinMenu (fun _ => 1) fun _ => 0)).Plan) :=
      H (Tree.oneRound coinMenu (fun _ => 1) fun _ => 0) (Tree.hall Bool 0) (staying _) (staying _)
        k1 k2 (hG _).1 (hG _).1 (hG _).2 (hG _).2
    have e : Nat.card (Tree.oneRound coinMenu (fun _ => 1) fun _ => 0).Plan = 1 := by
      refine (Tree.card_plan_round _ _ _ _).trans ?_
      rw [Finset.prod_congr rfl fun y _ => Tree.card_plan_stop]
      show Nat.card Unit * _ = 1
      simp
    have e2 : Nat.card ((Tree.hall Bool 0).andThen
        (Tree.oneRound coinMenu (fun _ => 1) fun _ => 0)).Plan = 2 := by
      refine (Tree.card_plan_round _ _ _ _).trans ?_
      refine (congrArg _ (Finset.prod_congr rfl fun y _ => e)).trans ?_
      show Nat.card Bool * _ = 2
      simp
    rw [card_tossThenDoors.1, e2] at h
    have h2 := Real.logb_injOn_pos one_lt_two (Set.mem_Ioi.2 (by norm_num : (0 : ℝ) < (4 : ℕ)))
      (Set.mem_Ioi.2 (by norm_num : (0 : ℝ) < (2 : ℕ))) h
    norm_num at h2
  exact ⟨fun H' => H H'.anyOrder, H⟩

/-! ### The sequence as one more tree -/

/-- **The power over two independent games played one after the other is the sum of the two
powers**, if the sequence is described as one more tree.

* `X`: the power of a tree

The axiom quantifies over the two trees. The result is a proposition. -/
def AxiomAfterTree (X : Tree → ℝ) : Prop := ∀ T T' : Tree, T.Ok → T'.Ok →
  X (T.andThen T') = X T + X T'

/-- **The order of two independent games does not matter**, if the sequences are described as trees.

* `X`: the power of a tree

The axiom quantifies over the two trees. The result is a proposition. -/
def AxiomAnyOrderTree (X : Tree → ℝ) : Prop := ∀ T T' : Tree, T.Ok → T'.Ok →
  X (T.andThen T') = X (T'.andThen T)

/-- **with the note's metric the power of a sequence is at most the sum of the two powers, and equal
to it exactly if one of the games is empty**: a goal for the second game can be pursued only after a
complete play of the first.

* `hζ`, `hT`, `hT'`: `0 < ζ`; `T.Ok`; `T'.Ok`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the rate of discounting
* `T`, `T'`: the trees, with `hT`, `hT'`: probability laws, positive volumes, no negative time

The result is the pair of the inequality and the equivalence. -/
theorem power_andThen {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) {T T' : Tree} (hT : T.Ok) (hT' : T'.Ok) :
    (T.andThen T').power ζ r ≤ T.power ζ r + T'.power ζ r ∧
      ((T.andThen T').power ζ r = T.power ζ r + T'.power ζ r ↔ T = .stop ∨ T' = .stop) := by
  have p := Tree.count_pos ζ r hT
  have p' := Tree.count_pos ζ r hT'
  have q := Tree.count_pos ζ r (hT.andThen hT')
  have e : T.power ζ r + T'.power ζ r = 1 / ζ * Real.logb 2 (T.count ζ r * T'.count ζ r) := by
    rw [Tree.power, Tree.power, Real.logb_mul p.ne' p'.ne', mul_add]
  have h1 := Tree.one_le_count ζ r hT'
  have h2 := Tree.endCount_le_count ζ r hT
  have hc := (Tree.count_andThen ζ r T T').1
  have hle : (T.andThen T').count ζ r ≤ T.count ζ r * T'.count ζ r := by
    rw [hc]
    nlinarith [h2.1]
  rw [e, Tree.power]
  refine ⟨mul_le_mul_of_nonneg_left ((Real.logb_le_logb one_lt_two q (mul_pos p p')).2 hle)
    (one_div_pos.2 hζ).le, fun h => ?_, fun h => ?_⟩
  · by_contra hn
    rw [not_or] at hn
    have h3 := h2.2 hn.1
    have h4 := Tree.one_lt_count ζ r hT' hn.2
    have h5 : (T.andThen T').count ζ r = T.count ζ r * T'.count ζ r :=
      Real.logb_injOn_pos one_lt_two (Set.mem_Ioi.2 q) (Set.mem_Ioi.2 (mul_pos p p'))
        (mul_left_cancel₀ (one_div_pos.2 hζ).ne' h)
    rw [hc] at h5
    nlinarith
  · have h5 : (T.andThen T').count ζ r = T.count ζ r * T'.count ζ r := by
      rcases h with rfl | rfl
      · exact (one_mul _).symm
      · rw [hc, Tree.count]
        ring
    rw [h5]

/-- **when the order of two games does not matter for the note's metric.**

* `hζ`, `hT`, `hT'`: `0 < ζ`; `T.Ok`; `T'.Ok`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the rate of discounting
* `T`, `T'`: the trees, with `hT`, `hT'`: probability laws, positive volumes, no negative time

The result is the equivalence with an equation between the note's counts and the counts of complete
plays of the two games. -/
theorem power_andThen_comm_iff {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) {T T' : Tree} (hT : T.Ok)
    (hT' : T'.Ok) : (T.andThen T').power ζ r = (T'.andThen T).power ζ r ↔
      (T.count ζ r - 1) * (1 - T'.endCount ζ r) = (T'.count ζ r - 1) * (1 - T.endCount ζ r) := by
  rw [Tree.power_eq_iff hζ r (hT.andThen hT') (hT'.andThen hT), (Tree.count_andThen ζ r T T').1,
    (Tree.count_andThen ζ r T' T).1]
  constructor <;> intro h <;> linarith

/-- the counts of a hall with one door and of a hall with two, without waiting.

* `ζ`, `r`: the exponent and the rate of discounting

The result is the four equations for the note's count and the count of complete plays. -/
theorem counts_halls (ζ r : ℝ) : (Tree.hall Unit 0).count ζ r = 2 ∧
    (Tree.hall Unit 0).endCount ζ r = 1 ∧ (Tree.hall Bool 0).count ζ r = 3 ∧
      (Tree.hall Bool 0).endCount ζ r = 2 := by
  have h : ∀ (Y : Type) [Fintype Y] [Nonempty Y], (Tree.hall Y 0).endCount ζ r = Fintype.card Y :=
    fun Y _ _ => by
      show ∑ y : Y, Tree.factor ζ r (doors Y) (fun _ => 1) (fun _ => 0) y * 1 = _
      simp [Tree.factor, (doors_spec Y).2, expFactor_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Tree.count_hall, expFactor_zero]; norm_num
  · rw [h]; norm_num
  · rw [Tree.count_hall, expFactor_zero]; norm_num
  · rw [h]; norm_num

/-- **the note's metric fails both axioms in the stricter reading.** After a hall with one door
comes a hall with two: the count is 4; in the other order it is 5, and the product of the counts is
6.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the rate of discounting

The result is the conjunction of the two negations. -/
theorem not_note_afterTree {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) :
    ¬ AxiomAfterTree (Tree.power ζ r) ∧ ¬ AxiomAnyOrderTree (Tree.power ζ r) := by
  have k1 : (Tree.hall Unit 0).Ok := Tree.ok_hall Unit le_rfl
  have k2 : (Tree.hall Bool 0).Ok := Tree.ok_hall Bool le_rfl
  obtain ⟨c1, b1, c2, b2⟩ := counts_halls ζ r
  refine ⟨fun H => ?_, fun H => ?_⟩
  · exact ((power_andThen hζ r k1 k2).2.1 (H _ _ k1 k2)).elim (fun h => by cases h)
      fun h => by cases h
  · have h := (power_andThen_comm_iff hζ r k1 k2).1 (H _ _ k1 k2)
    rw [c1, b1, c2, b2] at h
    norm_num at h

/-- **the power that counts complete plays only meets both axioms in the stricter reading**, for all
numbers.

* `ζ`, `r`: the exponent and the rate of discounting

The result is the conjunction of the two axioms. -/
theorem endPower_afterTree (ζ r : ℝ) :
    AxiomAfterTree (Tree.endPower ζ r) ∧ AxiomAnyOrderTree (Tree.endPower ζ r) := by
  have H : AxiomAfterTree (Tree.endPower ζ r) := fun T T' hT hT' => by
    rw [Tree.endPower, Tree.endPower, Tree.endPower, (Tree.count_andThen ζ r T T').2,
      Real.logb_mul (Tree.endCount_pos ζ r hT).ne' (Tree.endCount_pos ζ r hT').ne', mul_add]
  exact ⟨H, fun T T' hT hT' => by rw [H T T' hT hT', H T' T hT' hT, add_comm]⟩

/-! ### A second game that depends on the first -/

/-- **If the second game depends on how the first ended, power lies between that with the worst and
that with the best second game after every end.**

* `X`: the power of a tree

The axiom quantifies over the first game `T`, the games `f x` that follow after its complete plays,
and a game `A`: if `A` has at most the power of every `f x` whose play `x` can be reached, then so
it is for the sequences; and the same with "at least". The result is a proposition. -/
def AxiomBetween (X : Tree → ℝ) : Prop := ∀ (T : Tree) (f : T.Play → Tree) (A : Tree), T.Ok →
  (∀ x, (f x).Ok) → A.Ok →
    ((∀ x, 0 < T.menu.reach x → X A ≤ X (f x)) → X (T.andThen A) ≤ X (T.attach f)) ∧
      ((∀ x, 0 < T.menu.reach x → X (f x) ≤ X A) → X (T.attach f) ≤ X (T.andThen A))

/-- **Power is at most the power of the first game plus that of the best second game.**

* `X`: the power of a tree

The axiom quantifies over the first game `T`, the games `f x` that follow after its complete plays,
and a bound `c` of the powers of those `f x` whose play `x` can be reached. The result is a
proposition. -/
def AxiomSumAtMost (X : Tree → ℝ) : Prop := ∀ (T : Tree) (f : T.Play → Tree) (c : ℝ), T.Ok →
  (∀ x, (f x).Ok) → (∀ x, 0 < T.menu.reach x → X (f x) ≤ c) → X (T.attach f) ≤ X T + c

/-- **Power is at least the power of the first game plus that of the worst second game.**

* `X`: the power of a tree

The axiom quantifies over the same data as `AxiomSumAtMost`, with a lower bound `c`. The result is a
proposition. -/
def AxiomSumAtLeast (X : Tree → ℝ) : Prop := ∀ (T : Tree) (f : T.Play → Tree) (c : ℝ), T.Ok →
  (∀ x, (f x).Ok) → (∀ x, 0 < T.menu.reach x → c ≤ X (f x)) → X T + c ≤ X (T.attach f)

/-- **the note's metric lies between the worst and the best second game.**

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the rate of discounting

The result is the axiom. -/
theorem note_between {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) : AxiomBetween (Tree.power ζ r) := by
  have key : ∀ (T : Tree) (f g : T.Play → Tree), T.Ok → (∀ x, (f x).Ok) → (∀ x, (g x).Ok) →
      (∀ x, 0 < T.menu.reach x → (f x).power ζ r ≤ (g x).power ζ r) →
        (T.attach f).power ζ r ≤ (T.attach g).power ζ r := fun T f g hT hf hg h => by
    rw [Tree.power_le_iff hζ r (hT.attach hf) (hT.attach hg), (Tree.count_attach ζ r T f).1,
      (Tree.count_attach ζ r T g).1]
    refine add_le_add le_rfl (Finset.sum_le_sum fun x _ => ?_)
    have hx := Tree.playFactor_spec hζ.ne' r hT x
    by_cases h0 : 0 < T.menu.reach x
    · exact mul_le_mul_of_nonneg_left (sub_le_sub_right
        ((Tree.power_le_iff hζ r (hf x) (hg x)).1 (h x h0)) 1) hx.1
    · rw [hx.2 h0, zero_mul, zero_mul]
  exact fun T f A hT hf hA => ⟨key T (fun _ => A) f hT (fun _ => hA) hf,
    key T f (fun _ => A) hT hf fun _ => hA⟩

/-- **a look-ahead of two rounds fails it**: after one sure landing come either a hall with two
doors or two sure landings one after the other. Both second games have the same power within the
look-ahead, but the two sequences do not.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the rate of discounting

The result is the negation of the axiom for the note's metric on the first two rounds. -/
theorem not_lookahead_between {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) :
    ¬ AxiomBetween fun T => (T.cut 2).power ζ r := fun H => by
  have k0 : (Tree.stop.pass 1 0).Ok := Tree.Ok.pass (T := .stop) trivial one_pos le_rfl
  have k1 : ((Tree.stop.pass 1 0).pass 1 0).Ok := k0.pass one_pos le_rfl
  have k2 : (Tree.hall Bool 0).Ok := Tree.ok_hall Bool le_rfl
  have c0 : (Tree.stop.pass 1 0).count ζ r = 2 := by
    rw [Tree.count_pass, Tree.count, expFactor_zero]; norm_num
  have c1 : ((Tree.stop.pass 1 0).pass 1 0).count ζ r = 3 := by
    rw [Tree.count_pass, c0, expFactor_zero]; norm_num
  have h : (((Tree.hall Bool 0).pass 1 0)).power ζ r ≤ ((Tree.stop.pass 1 0).pass 1 0).power ζ r :=
    (H (Tree.stop.pass 1 0) (fun _ => (Tree.stop.pass 1 0).pass 1 0) (Tree.hall Bool 0) k0
      (fun _ => k1) k2).1 fun _ _ => (Tree.power_le_iff hζ r k2 k1).2
        ((counts_halls ζ r).2.2.1.trans c1.symm).le
  rw [Tree.power_le_iff hζ r (k2.pass one_pos le_rfl) k1, c1, Tree.count_pass,
    (counts_halls ζ r).2.2.1, expFactor_zero] at h
  norm_num at h

/-- **the note's metric meets the upper bound by the sum, and fails the lower one.** The example of
the failure is a hall with two doors after a hall with one.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the rate of discounting

The result is the axiom of the upper bound and the negation of the lower one. -/
theorem note_sumBounds {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) :
    AxiomSumAtMost (Tree.power ζ r) ∧ ¬ AxiomSumAtLeast (Tree.power ζ r) := by
  constructor
  · intro T f c hT hf hc
    have hp := Tree.count_pos ζ r hT
    have hb : ∀ x, 0 < T.menu.reach x → (f x).count ζ r ≤ 2 ^ (ζ * c) := fun x hx => by
      have h1 := hc x hx
      rw [Tree.power, one_div, inv_mul_le_iff₀ hζ,
        Real.logb_le_iff_le_rpow one_lt_two (Tree.count_pos ζ r (hf x))] at h1
      exact h1
    obtain ⟨x₀, hx₀⟩ := exists_reach_pos (Tree.ok_menu hT)
    have h1 : (1 : ℝ) ≤ 2 ^ (ζ * c) := (Tree.one_le_count ζ r (hf x₀)).trans (hb x₀ hx₀)
    have h2 : (T.attach f).count ζ r ≤ T.count ζ r * 2 ^ (ζ * c) := by
      have h3 : ∑ x, T.playFactor ζ r x * ((f x).count ζ r - 1)
          ≤ T.endCount ζ r * (2 ^ (ζ * c) - 1) := by
        rw [Tree.endCount_eq_factors, Finset.sum_mul]
        refine Finset.sum_le_sum fun x _ => ?_
        have hx := Tree.playFactor_spec hζ.ne' r hT x
        by_cases h0 : 0 < T.menu.reach x
        · exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hb x h0) 1) hx.1
        · rw [hx.2 h0, zero_mul, zero_mul]
      rw [(Tree.count_attach ζ r T f).1]
      nlinarith [(Tree.endCount_le_count ζ r hT).1]
    have h4 := (Real.logb_le_logb one_lt_two (Tree.count_pos ζ r (hT.attach hf))
      (mul_pos hp (Real.rpow_pos_of_pos two_pos _))).2 h2
    rw [Real.logb_mul hp.ne' (Real.rpow_pos_of_pos two_pos _).ne', Real.logb_rpow two_pos
      (by norm_num)] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 (one_div_pos.2 hζ).le
    rw [mul_add, ← mul_assoc, one_div_mul_cancel hζ.ne', one_mul] at h5
    exact h5
  · intro H
    have k1 : (Tree.hall Unit 0).Ok := Tree.ok_hall Unit le_rfl
    have k2 : (Tree.hall Bool 0).Ok := Tree.ok_hall Bool le_rfl
    have h := H (Tree.hall Unit 0) (fun _ => Tree.hall Bool 0) _ k1 (fun _ => k2) fun _ _ => le_rfl
    have h1 := power_andThen hζ r k1 k2
    exact (h1.2.1 (le_antisymm h1.1 h)).elim (fun h => by cases h) fun h => by cases h

/-- **the power that counts complete plays only meets both bounds by the sum.**

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the rate of discounting

The result is the conjunction of the two axioms. -/
theorem endPower_sumBounds {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) :
    AxiomSumAtMost (Tree.endPower ζ r) ∧ AxiomSumAtLeast (Tree.endPower ζ r) := by
  have e : ∀ (T : Tree) (c : ℝ), T.Ok →
      T.endPower ζ r + c = 1 / ζ * Real.logb 2 (T.endCount ζ r * 2 ^ (ζ * c)) := fun T c hT => by
    rw [Real.logb_mul (Tree.endCount_pos ζ r hT).ne' (Real.rpow_pos_of_pos two_pos _).ne',
      Real.logb_rpow two_pos (by norm_num), mul_add, ← mul_assoc, one_div_mul_cancel hζ.ne',
      one_mul, Tree.endPower]
  have hp : ∀ (T : Tree) (c : ℝ), T.Ok → 0 < T.endCount ζ r * 2 ^ (ζ * c) := fun T c hT =>
    mul_pos (Tree.endCount_pos ζ r hT) (Real.rpow_pos_of_pos two_pos _)
  constructor <;> intro T f c hT hf hc
  · rw [e T c hT, Tree.endPower]
    refine mul_le_mul_of_nonneg_left ((Real.logb_le_logb one_lt_two
      (Tree.endCount_pos ζ r (hT.attach hf)) (hp T c hT)).2 ?_) (one_div_pos.2 hζ).le
    rw [(Tree.count_attach ζ r T f).2, Tree.endCount_eq_factors, Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    have hx := Tree.playFactor_spec hζ.ne' r hT x
    by_cases h0 : 0 < T.menu.reach x
    · have h1 := hc x h0
      rw [Tree.endPower, one_div, inv_mul_le_iff₀ hζ,
        Real.logb_le_iff_le_rpow one_lt_two (Tree.endCount_pos ζ r (hf x))] at h1
      exact mul_le_mul_of_nonneg_left h1 hx.1
    · rw [hx.2 h0, zero_mul, zero_mul]
  · rw [e T c hT, Tree.endPower]
    refine mul_le_mul_of_nonneg_left ((Real.logb_le_logb one_lt_two (hp T c hT)
      (Tree.endCount_pos ζ r (hT.attach hf))).2 ?_) (one_div_pos.2 hζ).le
    rw [(Tree.count_attach ζ r T f).2, Tree.endCount_eq_factors, Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    have hx := Tree.playFactor_spec hζ.ne' r hT x
    by_cases h0 : 0 < T.menu.reach x
    · have h1 := hc x h0
      rw [Tree.endPower, one_div, le_inv_mul_iff₀ hζ,
        Real.le_logb_iff_rpow_le one_lt_two (Tree.endCount_pos ζ r (hf x))] at h1
      exact mul_le_mul_of_nonneg_left h1 hx.1
    · rw [hx.2 h0, zero_mul, zero_mul]

end Pool

end SafeAgents

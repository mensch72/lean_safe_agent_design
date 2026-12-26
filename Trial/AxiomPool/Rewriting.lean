import Trial.AxiomPool.Trees
import Trial.AxiomPool.OthersGoals

/-!
# The pool of axioms: rewriting a game, and symmetric positions (trial, for review)

**Rewriting.** The same situation can be written down in several ways: options may be copied or
renamed, simultaneous moves may be listed in another order, several choices in a row may be written
as the one choice of a plan. Does the power change?

* `AxiomRewrite`: it does not, if the goals with their volumes stay the same and the plans attain
  them to the same degrees. This covers copies of options, options that one could have by tossing a
  coin, and the order in which simultaneous moves are listed (`count_round_congr`).
* `AxiomAtOnce`: it does not either, if all choices in a row are written as the one choice of a
  plan, and only the complete play counts as an outcome (`Tree.atOnce`).

**Symmetry.** `AxiomSymmetric`: two humans in symmetric positions have equal power. So players in
symmetric positions can be counted as one player who stands for the sum of their numbers of humans
(`group_symmetric`).

**Verdicts** (`Tree.power`: the metric of the published note over several rounds):

| | `Tree.power` | another version |
|---|---|---|
| `AxiomRewrite` | holds | fails for the number of options at the first choice |
| `AxiomAtOnce` | fails: it also counts what is reached on the way | holds for `Tree.endPower` |
| `AxiomSymmetric` | holds (one round) | fails for the chance of one named outcome |

`Tree.endPower` is the version of the metric that counts complete plays only: over several rounds
`count = 1 + endCount` holds after the rewriting (`count_atOnce`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `SameGoals`, `Tree.playVol`, `Tree.playTime`, `Tree.atOnce`, `Tree.endCount`, the axioms.
-/

namespace SafeAgents

open WholeAgg WholeLow

namespace Pool

variable {Ω Ω' : Type} [Fintype Ω] [Fintype Ω']

/-! ### The same goals, attained to the same degrees -/

/-- **Two situations with the same goals, attained to the same degrees.** The goals of the one
correspond to those of the other, with the same volumes, and for every option in the one there is a
mixture of options in the other that attains every goal to the same mean degree.

* `[Fintype Ω]`, `[Fintype Ω']`: `Ω` is finite; `Ω'` is finite
* `Ω`, `Ω'`: the outcomes of the two situations (implicit)
* `G`, `M`: the goals and the options of the first situation
* `G'`, `M'`: those of the second

The result is a proposition. -/
def SameGoals (G : Goals Ω) (M : Menu Ω) (G' : Goals Ω') (M' : Menu Ω') : Prop :=
  ∃ e : G.Goal ≃ G'.Goal, (∀ g, G'.vol (e g) = G.vol g) ∧
    (∀ i, ∃ ρ : M'.Opt → ℝ, (∀ j, 0 ≤ ρ j) ∧ ∑ j, ρ j = 1 ∧ ∀ g,
      ∑ ω, M.law i ω * G.util g ω = ∑ j, ρ j * ∑ ω, M'.law j ω * G'.util (e g) ω) ∧
    ∀ j, ∃ ρ : M.Opt → ℝ, (∀ i, 0 ≤ ρ i) ∧ ∑ i, ρ i = 1 ∧ ∀ g,
      ∑ ω, M'.law j ω * G'.util (e g) ω = ∑ i, ρ i * ∑ ω, M.law i ω * G.util g ω

/-- a mean of degrees under some options is at most the capability.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `h0`, `h1`: `∀ (i : M.Opt), 0 ≤ ρ i`; `∑ i, ρ i = 1`
* `M`: the menu
* `u`: the goal
* `ρ`: the weights of the options, with `h0`, `h1`: a probability law

The result is the inequality. -/
theorem mean_le_best (M : Menu Ω) (u : Ω → ℝ) {ρ : M.Opt → ℝ} (h0 : ∀ i, 0 ≤ ρ i)
    (h1 : ∑ i, ρ i = 1) : ∑ i, ρ i * ∑ ω, M.law i ω * u ω ≤ M.best u :=
  calc ∑ i, ρ i * ∑ ω, M.law i ω * u ω ≤ ∑ i, ρ i * M.best u :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (M.le_best u i) (h0 i)
    _ = M.best u := by rw [← Finset.sum_mul, h1, one_mul]

/-- **with the same goals attained to the same degrees the counts are equal.**

* `Ω`, `Ω'`: the outcomes, the outcomes (implicit)
* `[Fintype Ω]`, `[Fintype Ω']`: `Ω` is finite; `Ω'` is finite
* `h`: `Pool.SameGoals G M G' M'`
* `ζ`: the exponent
* `G`, `M`, `G'`, `M'`: the goals and options of the two situations (implicit), with `h`: they are
  the same in this sense

The result is the equation. -/
theorem SameGoals.count (ζ : ℝ) {G : Goals Ω} {M : Menu Ω} {G' : Goals Ω'} {M' : Menu Ω'}
    (h : SameGoals G M G' M') : goalCount ζ G M = goalCount ζ G' M' := by
  obtain ⟨e, hv, h1, h2⟩ := h
  refine Fintype.sum_equiv e _ _ fun g => ?_
  have hb : M.best (G.util g) = M'.best (G'.util (e g)) := by
    refine le_antisymm (Menu.best_le fun i => ?_) (Menu.best_le fun j => ?_)
    · obtain ⟨ρ, h0, hs, hρ⟩ := h1 i
      exact (hρ g).le.trans (mean_le_best M' _ h0 hs)
    · obtain ⟨ρ, h0, hs, hρ⟩ := h2 j
      exact (hρ g).le.trans (mean_le_best M _ h0 hs)
  rw [hv, hb]

/-- **Rewriting a game does not change the power**, if the goals with their volumes stay the same
and the plans attain them to the same degrees. The goals are the itineraries: what is reached, in
which order.

* `r`: the rate of discounting, which enters the degrees
* `X`: the power of a tree

The axiom quantifies over two trees. The result is a proposition. -/
def AxiomRewrite (r : ℝ) (X : Tree → ℝ) : Prop := ∀ T T' : Tree, T.Ok → T'.Ok →
  SameGoals (T.itins r) T.menu (T'.itins r) T'.menu → X T = X T'

/-- **the note's metric over several rounds meets it.**

* `hr`: `0 ≤ r`
* `ζ`: the exponent
* `r`: the rate of discounting (implicit), with `hr`: not negative

The result is the axiom. -/
theorem power_rewrite (ζ : ℝ) {r : ℝ} (hr : 0 ≤ r) : AxiomRewrite r (Tree.power ζ r) :=
  fun _ _ hT hT' h => by
    rw [Tree.power_eq_goalPower ζ hr hT, Tree.power_eq_goalPower ζ hr hT', goalPower, goalPower,
      h.count ζ]

/-- **options that one could have by tossing a coin between others, or copies of options, do not
change the count**, in any round.

* `[Fintype Y]`: `Y` is finite
* `h`, `h'`: `M.Within M'`; `M'.Within M`
* `ζ`, `r`: the exponent and the rate of discounting
* `Y`: the landings of the round (implicit)
* `M`, `M'`: two menus of the round, with `h`, `h'`: each option of the one is a mixture of options
  of the other
* `w`, `d`, `next`: the volumes, the times and what comes next

The result is the equation. -/
theorem count_round_congr (ζ r : ℝ) {Y : Type} [Fintype Y] {M M' : Menu Y} (h : M.Within M')
    (h' : M'.Within M) (w d : Y → ℝ) (next : Y → Tree) :
    (Tree.round Y M w d next).count ζ r = (Tree.round Y M' w d next).count ζ r := by
  have e : ∀ {M M' : Menu Y}, M.Within M' → ∀ y, M.reach y ≤ M'.reach y := fun {M M'} h y =>
    Menu.reach_le fun i => by
      obtain ⟨ρ, h0, h1, hρ⟩ := h i
      rw [hρ y]
      calc ∑ j, ρ j * M'.law j y ≤ ∑ j, ρ j * M'.reach y :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (M'.le_reach y j) (h0 j)
        _ = M'.reach y := by rw [← Finset.sum_mul, h1, one_mul]
  have e' : M.reach = M'.reach := funext fun y => le_antisymm (e h y) (e h' y)
  rw [Tree.count, Tree.count, e']

omit [Fintype Ω] in
/-- simultaneous moves can be listed in any order: to decide before the other's act is known is the
same as to decide at the same time.

* `Ω`: the outcomes, finitely many (implicit)
* `D`: the round with a second player
* `q`: the believed law of the other's act

The result is the equation between the two menus. -/
theorem chooseBefore_eq_against (D : Duel Ω) (q : D.Other → ℝ) :
    (chooseBefore q fun j i => D.law i j) = D.against q := rfl

/-- the menu of a sure outcome when there is only one. -/
noncomputable def only : Menu Unit := Menu.single fun _ => 1

/-- the same option twice. -/
noncomputable def twice : Menu Unit := ⟨Bool, fun _ _ => 1⟩

/-- how many options there are at the first choice.

The argument is the tree; the result is a real, 0 at the end. -/
noncomputable def firstOptions : Tree → ℝ
  | .stop => 0
  | @Tree.round _ _ M _ _ _ => Fintype.card M.Opt

/-- **the number of options at the first choice changes when an option is copied.**

* `r`: the rate of discounting

The result is the negation of the axiom. -/
theorem not_firstOptions_rewrite (r : ℝ) : ¬ AxiomRewrite r firstOptions := fun H => by
  have h1 : (Tree.oneRound only (fun _ => 1) fun _ => 0).Ok :=
    ⟨fun _ => ⟨fun _ => zero_le_one, by simp [only, Menu.single]⟩, fun _ => one_pos,
      fun _ => le_rfl,
      fun _ => trivial⟩
  have h2 : (Tree.oneRound twice (fun _ => 1) fun _ => 0).Ok :=
    ⟨fun _ => ⟨fun _ => zero_le_one, by simp [twice]⟩, fun _ => one_pos, fun _ => le_rfl,
      fun _ => trivial⟩
  have h := H _ _ h1 h2 ⟨Equiv.refl _, fun _ => rfl, fun _ => ?_, fun _ => ?_⟩
  · have e1 : firstOptions (Tree.oneRound only (fun _ => 1) fun _ => 0) = 1 := by
      show ((Fintype.card Unit : ℕ) : ℝ) = 1
      simp
    have e2 : firstOptions (Tree.oneRound twice (fun _ => 1) fun _ => 0) = 2 := by
      show ((Fintype.card Bool : ℕ) : ℝ) = 2
      simp
    rw [e1, e2] at h
    norm_num at h
  · classical
    obtain ⟨j⟩ : Nonempty (Tree.oneRound twice (fun _ => 1) fun _ => 0).menu.Opt := inferInstance
    refine ⟨Pi.single j 1, fun k => ?_, Finset.sum_pi_single' _ _ _ |>.trans (by simp), fun g => ?_⟩
    · rw [Pi.single_apply]
      split_ifs <;> norm_num
    · rw [Finset.sum_eq_single j (fun k _ hk => by rw [Pi.single_eq_of_ne hk, zero_mul])
        fun h => absurd (Finset.mem_univ j) h, Pi.single_eq_same, one_mul]
      rfl
  · classical
    obtain ⟨j⟩ : Nonempty (Tree.oneRound only (fun _ => 1) fun _ => 0).menu.Opt := inferInstance
    refine ⟨Pi.single j 1, fun k => ?_, Finset.sum_pi_single' _ _ _ |>.trans (by simp), fun g => ?_⟩
    · rw [Pi.single_apply]
      split_ifs <;> norm_num
    · rw [Finset.sum_eq_single j (fun k _ hk => by rw [Pi.single_eq_of_ne hk, zero_mul])
        fun h => absurd (Finset.mem_univ j) h, Pi.single_eq_same, one_mul]
      rfl

/-! ### All choices at once -/

/-- nothing is discounted without waiting.

The argument is the rate `r`; the result is `e^(−r 0) = 1`.

* `r`: a number -/
theorem discount_none (r : ℝ) : discExp r 0 = 1 := by simp [discExp]

/-- the discount factor of two waits after each other.

* `r`: the rate
* `a`, `b`: the two waits

The result: `e^(−r (a + b)) = e^(−r a) e^(−r b)`. -/
theorem discount_both (r a b : ℝ) : discExp r (a + b) = discExp r a * discExp r b := by
  rw [discExp, discExp, discExp, ← Real.exp_add]
  congr 1
  ring

namespace Tree

/-- **the volume of a complete play**: the product of the volumes of its landings.

The arguments are the tree and the play; the result is a real.

* `T`: an element of `Pool.Tree` -/
noncomputable def playVol : (T : Tree) → T.Play → ℝ
  | .stop, _ => 1
  | @round _ _ _ w _ next, x => w x.1 * (next x.1).playVol x.2

/-- **the length of a complete play**: the sum of the times until its landings.

The arguments are the tree and the play; the result is a real.

* `T`: an element of `Pool.Tree` -/
noncomputable def playTime : (T : Tree) → T.Play → ℝ
  | .stop, _ => 0
  | @round _ _ _ _ d next, x => d x.1 + (next x.1).playTime x.2

/-- **all choices of a tree at once**: one round, whose options are the plans and whose outcomes are
the complete plays, with their volumes and lengths.

* `T`: the tree

The result is a tree of one round. -/
noncomputable def atOnce (T : Tree) : Tree := oneRound T.menu T.playVol T.playTime

/-- **the count of complete plays**: as the note's count, but nothing counts that is reached on the
way.

* `ζ`: the exponent
* `r`: the rate of discounting
* the tree

The result is a real: 1 at the end, and `∑_y w_y^(1−ζ) (e^(−r d_y) max_a P(y|a))^ζ B(y)` for a
round. -/
noncomputable def endCount (ζ r : ℝ) : Tree → ℝ
  | .stop => 1
  | @round _ _ M w d next =>
    ∑ y, w y ^ (1 - ζ) * (discExp r (d y) * M.reach y) ^ ζ * (next y).endCount ζ r

/-- **the power that counts complete plays only**, in bits: `(1/ζ) log₂ B`.

* `ζ`: the exponent
* `r`: the rate of discounting
* `T`: the tree

The result is a real. -/
noncomputable def endPower (ζ r : ℝ) (T : Tree) : ℝ := 1 / ζ * Real.logb 2 (T.endCount ζ r)

/-- the volumes of complete plays are positive.

* `hT`: `T.Ok`
* `T`: the tree, with `hT`: probability laws, positive volumes, no negative time
* `x`: the play

The result is the inequality. -/
theorem playVol_pos {T : Tree} (hT : T.Ok) (x : T.Play) : 0 < T.playVol x := by
  induction T with
  | stop => exact one_pos
  | round Y M w d next ih => exact mul_pos (hT.2.1 x.1) (ih x.1 (hT.2.2.2 x.1) x.2)

/-- no complete play has a negative length.

* `hT`: `T.Ok`
* `T`: the tree, with `hT`: probability laws, positive volumes, no negative time
* `x`: the play

The result is the inequality. -/
theorem playTime_nonneg {T : Tree} (hT : T.Ok) (x : T.Play) : 0 ≤ T.playTime x := by
  induction T with
  | stop => exact le_rfl
  | round Y M w d next ih => exact add_nonneg (hT.2.2.1 x.1) (ih x.1 (hT.2.2.2 x.1) x.2)

/-- all choices at once is a tree with the same properties.

* `hT`: `T.Ok`
* `T`: the tree, with `hT`: probability laws, positive volumes, no negative time

The result is the property. -/
theorem atOnce_ok {T : Tree} (hT : T.Ok) : T.atOnce.Ok :=
  ⟨ok_menu hT, playVol_pos hT, playTime_nonneg hT, fun _ => trivial⟩

/-- **the greatest chance of a play is the product of the greatest chances of its landings.**

* `[Fintype Y]`: `Y` is finite
* `hT`: `(Pool.Tree.round Y M w d next).Ok`
* `Y`, `M`, `w`, `d`, `next`: the tree (implicit), with `hT`: probability laws, positive volumes, no
  negative time
* `y`, `x`: the first landing and the rest of the play

The result is the equation. -/
theorem reach_play {Y : Type} [Fintype Y] {M : Menu Y} {w d : Y → ℝ} {next : Y → Tree}
    (hT : (round Y M w d next).Ok) (y : Y) (x : (next y).Play) :
    (round Y M w d next).menu.reach ⟨y, x⟩ = M.reach y * (next y).menu.reach x := by
  classical
  have hn := ok_menu (hT.2.2.2 y)
  refine le_antisymm (Menu.reach_le fun s => ?_) ?_
  · exact mul_le_mul (M.le_reach y s.1) ((next y).menu.le_reach x (s.2 y)) ((hn (s.2 y)).1 x)
      (Menu.reach_nonneg hT.1 y)
  · obtain ⟨i, hi⟩ := M.exists_reach y
    obtain ⟨p, hp⟩ := (next y).menu.exists_reach x
    obtain ⟨f, hf⟩ : ∃ f : ∀ y' : Y, (next y').Plan, f y = p :=
      ⟨fun y' => if h : y' = y then h ▸ p else Classical.arbitrary (next y').Plan, dite_eq_left rfl⟩
    have h := (round Y M w d next).menu.le_reach ⟨y, x⟩ (i, f)
    refine le_trans (le_of_eq ?_) h
    rw [hi, hp, ← hf]
    rfl

/-- **the count of complete plays as one sum over all of them.**

* `hT`: `T.Ok`
* `ζ`, `r`: the exponent and the rate of discounting
* `T`: the tree, with `hT`: probability laws, positive volumes, no negative time

The result is the equation. -/
theorem endCount_eq_sum (ζ r : ℝ) {T : Tree} (hT : T.Ok) : T.endCount ζ r =
    ∑ x : T.Play, T.playVol x ^ (1 - ζ) * (discExp r (T.playTime x) * T.menu.reach x) ^ ζ := by
  induction T with
  | stop =>
    have h1 : Tree.stop.menu.reach () = 1 := le_antisymm (Menu.reach_le fun _ => le_rfl)
      (Tree.stop.menu.le_reach () ())
    have h : (1 : ℝ) = ∑ x : Unit, (1 : ℝ) ^ (1 - ζ) *
        (discExp r 0 * Tree.stop.menu.reach x) ^ ζ := by
      rw [Fintype.sum_unique, discount_none, show Tree.stop.menu.reach (default : Unit) = 1 from h1]
      simp
    exact h
  | round Y M w d next ih =>
    have h : ∑ y, w y ^ (1 - ζ) * (discExp r (d y) * M.reach y) ^ ζ * (next y).endCount ζ r =
        ∑ x : (Σ y : Y, (next y).Play), (w x.1 * (next x.1).playVol x.2) ^ (1 - ζ) *
          (discExp r (d x.1 + (next x.1).playTime x.2)
            * (round Y M w d next).menu.reach x) ^ ζ := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [ih y (hT.2.2.2 y), Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hd : ∀ t, 0 ≤ discExp r t := fun t => (Real.exp_pos _).le
      have hr := Menu.reach_nonneg hT.1 y
      have hr' := Menu.reach_nonneg (ok_menu (hT.2.2.2 y)) x
      have e : discExp r (d y + (next y).playTime x) * (round Y M w d next).menu.reach ⟨y, x⟩
          = (discExp r (d y) * M.reach y)
            * (discExp r ((next y).playTime x) * (next y).menu.reach x) := by
        rw [reach_play hT, discount_both]
        ring
      show _ = (w y * (next y).playVol x) ^ (1 - ζ) *
        (discExp r (d y + (next y).playTime x) * (round Y M w d next).menu.reach ⟨y, x⟩) ^ ζ
      rw [e, Real.mul_rpow (hT.2.1 y).le (playVol_pos (hT.2.2.2 y) x).le,
        Real.mul_rpow (mul_nonneg (hd _) hr) (mul_nonneg (hd _) hr')]
      ring
    exact h

/-- **after the rewriting the note's count is one more than the count of complete plays.**

* `hT`: `T.Ok`
* `ζ`, `r`: the exponent and the rate of discounting
* `T`: the tree, with `hT`: probability laws, positive volumes, no negative time

The result is the pair of equations for the two counts of the rewritten tree. -/
theorem count_atOnce (ζ r : ℝ) {T : Tree} (hT : T.Ok) :
    T.atOnce.count ζ r = 1 + T.endCount ζ r ∧ T.atOnce.endCount ζ r = T.endCount ζ r := by
  have h : ∑ x : T.Play, T.playVol x ^ (1 - ζ) * (discExp r (T.playTime x) * T.menu.reach x) ^ ζ * 1
      = T.endCount ζ r := by
    simp only [mul_one]
    exact (endCount_eq_sum ζ r hT).symm
  exact ⟨congrArg (1 + ·) h, h⟩

end Tree

/-- **Several choices in a row, written as the one choice of a plan, give the same power.** Then
only the complete play counts as an outcome.

* `X`: the power of a tree

The axiom quantifies over the trees that begin with a round. The result is a proposition. -/
def AxiomAtOnce (X : Tree → ℝ) : Prop := ∀ (Y : Type) [Fintype Y] (M : Menu Y) (w d : Y → ℝ)
  (next : Y → Tree), (Tree.round Y M w d next).Ok →
    X (Tree.round Y M w d next).atOnce = X (Tree.round Y M w d next)

/-- **the power that counts complete plays only meets it**, for all numbers.

* `ζ`, `r`: the exponent and the rate of discounting

The result is the axiom. -/
theorem endPower_atOnce (ζ r : ℝ) : AxiomAtOnce (Tree.endPower ζ r) := fun Y _ M w d next hT => by
  rw [Tree.endPower, Tree.endPower, (Tree.count_atOnce ζ r hT).2]

/-- **the note's metric fails it**: it also counts what is reached on the way. The example has two
sure landings one after the other: the count is 3 for the choices in a row and 2 for the choice of a
plan.

* `hζ`: `ζ ≠ 0`
* `ζ`, `r`: the exponent and the rate of discounting, with `hζ`: `ζ` is not zero

The result is the negation of the axiom. -/
theorem not_power_atOnce {ζ : ℝ} (hζ : ζ ≠ 0) (r : ℝ) : ¬ AxiomAtOnce (Tree.power ζ r) := by
  intro H
  have ho : only.Ok := Menu.ok_single (fun _ => zero_le_one) (by simp)
  have h1 : (Tree.oneRound only (fun _ => 1) fun _ => 0).Ok :=
    ⟨ho, fun _ => one_pos, fun _ => le_rfl, fun _ => trivial⟩
  have h2 : (Tree.round Unit only (fun _ => 1) (fun _ => 0)
      fun _ => Tree.oneRound only (fun _ => 1) fun _ => 0).Ok :=
    ⟨ho, fun _ => one_pos, fun _ => le_rfl, fun _ => h1⟩
  have hr : only.reach () = 1 := le_antisymm (Menu.reach_le fun _ => le_rfl) (only.le_reach () ())
  have e1 : (Tree.oneRound only (fun _ => 1) fun _ => 0).count ζ r = 2 := by
    show 1 + ∑ y : Unit, (1 : ℝ) ^ (1 - ζ) * (discExp r 0 * only.reach y) ^ ζ * 1 = 2
    rw [Fintype.sum_unique, show only.reach default = 1 from hr, discount_none]
    norm_num
  have e2 : (Tree.oneRound only (fun _ => 1) fun _ => 0).endCount ζ r = 1 := by
    show ∑ y : Unit, (1 : ℝ) ^ (1 - ζ) * (discExp r 0 * only.reach y) ^ ζ * 1 = 1
    rw [Fintype.sum_unique, show only.reach default = 1 from hr, discount_none]
    norm_num
  have e3 : (Tree.round Unit only (fun _ => 1) (fun _ => 0)
      fun _ => Tree.oneRound only (fun _ => 1) fun _ => 0).count ζ r = 3 := by
    show 1 + ∑ y : Unit, (1 : ℝ) ^ (1 - ζ) * (discExp r 0 * only.reach y) ^ ζ *
      (Tree.oneRound only (fun _ => 1) fun _ => 0).count ζ r = 3
    rw [Fintype.sum_unique, show only.reach default = 1 from hr, discount_none, e1]
    norm_num
  have e4 : (Tree.round Unit only (fun _ => 1) (fun _ => 0)
      fun _ => Tree.oneRound only (fun _ => 1) fun _ => 0).endCount ζ r = 1 := by
    show ∑ y : Unit, (1 : ℝ) ^ (1 - ζ) * (discExp r 0 * only.reach y) ^ ζ *
      (Tree.oneRound only (fun _ => 1) fun _ => 0).endCount ζ r = 1
    rw [Fintype.sum_unique, show only.reach default = 1 from hr, discount_none, e2]
    norm_num
  have h := H Unit only (fun _ => 1) (fun _ => 0) _ h2
  rw [Tree.power, Tree.power, (Tree.count_atOnce ζ r h2).1, e3, e4] at h
  have h3 := mul_left_cancel₀ (one_div_ne_zero hζ) h
  have h4 := Real.logb_injOn_pos (b := 2) one_lt_two (show (1 + 1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (3 : ℝ) ∈ Set.Ioi 0 by norm_num) h3
  norm_num at h4

/-! ### Symmetric positions -/

/-- **Two humans in symmetric positions have equal power.** The positions are symmetric if a
renaming of the outcomes that keeps volumes and times turns the options of the one human into those
of the other.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `w`: the volumes of the outcomes
* `t`: the discount factors of the times until they come
* `X`: the power of a menu

The axiom quantifies over the renaming `e` and the menus `M` and `M'` of the two humans. The result
is a proposition. -/
def AxiomSymmetric (w t : Ω → ℝ) (X : Menu Ω → ℝ) : Prop := ∀ (e : Ω ≃ Ω) (M M' : Menu Ω),
  M.Ok → M'.Ok → (∀ y, w (e y) = w y ∧ t (e y) = t y) →
    (∀ i, ∃ j, ∀ y, M'.law j (e y) = M.law i y) → (∀ j, ∃ i, ∀ y, M'.law j (e y) = M.law i y) →
      X M = X M'

/-- **the note's metric meets it.**

* `Ω`: the outcomes, finitely many (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `ht`: `∀ (y : Ω), 0 ≤ t y`
* `ζ`: the exponent
* `w`: the volumes
* `t`: the discount factors, with `ht`: not negative

The result is the axiom. -/
theorem note_symmetric (ζ : ℝ) (w : Ω → ℝ) {t : Ω → ℝ} (ht : ∀ y, 0 ≤ t y) :
    AxiomSymmetric w t (noteMenu ζ w t) := fun e M M' hM hM' hw h h' => by
  have hr : ∀ y, M'.reach (e y) = M.reach y := fun y => by
    refine le_antisymm (Menu.reach_le fun j => ?_) (Menu.reach_le fun i => ?_)
    · obtain ⟨i, hi⟩ := h' j
      exact (hi y).le.trans (M.le_reach y i)
    · obtain ⟨j, hj⟩ := h i
      exact (hj y).ge.trans (M'.le_reach (e y) j)
  have hc : goalCount ζ (stepGoals w t) M = goalCount ζ (stepGoals w t) M' := by
    rw [goalCount_step ζ w ht hM, goalCount_step ζ w ht hM']
    exact congrArg (1 + ·) (Fintype.sum_equiv e _ _ fun y => by rw [hr, (hw y).1, (hw y).2])
  rw [noteMenu, noteMenu, goalPower, goalPower, hc]

/-- **players in symmetric positions can be counted as one player**, who stands for the sum of their
numbers of humans.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hX`, `hM`, `hM'`, `hw`: `Pool.AxiomSymmetric w t X`; `M.Ok`; `M'.Ok`; `∀ (y : Ω), w (e y) = w y ∧
  t (e y) = t y`
* `h`, `h'`: `∀ (i : M.Opt), ∃ j, ∀ (y : Ω), M'.law j (e y) = M.law i y`; `∀ (j : M'.Opt), ∃ i, ∀ (y
  : Ω), M'.law j (e y) = M.law i y`
* `w`, `t`: the volumes and the discount factors (implicit)
* `X`: the power of a menu (implicit), with `hX`: the axiom of symmetric positions
* `ξ`: the exponent over the humans
* `ω`, `ω'`: the numbers of humans of the two players
* `e`, `M`, `M'`: the renaming and the two menus, with `hM`, `hM'`, `hw`, `h`, `h'`: the positions
  are symmetric
* `m`: the other players

The result is the equation. -/
theorem group_symmetric {w t : Ω → ℝ} {X : Menu Ω → ℝ} (hX : AxiomSymmetric w t X) (ξ ω ω' : ℝ)
    (e : Ω ≃ Ω) {M M' : Menu Ω} (hM : M.Ok) (hM' : M'.Ok)
    (hw : ∀ y, w (e y) = w y ∧ t (e y) = t y) (h : ∀ i, ∃ j, ∀ y, M'.law j (e y) = M.law i y)
    (h' : ∀ j, ∃ i, ∀ y, M'.law j (e y) = M.law i y) (m : Multiset (ℝ × Menu Ω)) :
    groupPower ξ X ((ω, M) ::ₘ (ω', M') ::ₘ m) = groupPower ξ X ((ω + ω', M) ::ₘ m) := by
  rw [groupPower, groupPower, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, aggOf, aggOf,
    aggLow_cons, aggLow_cons, aggLow_cons, ← hX e M M' hM hM' hw h h']
  congr 1
  ring

/-- **the chance of one named outcome fails it**: exchanging the names of two outcomes changes it.

The result is the negation of the axiom. -/
theorem not_reach_symmetric :
    ¬ AxiomSymmetric (fun _ : Bool => 1) (fun _ => 1) fun M => M.reach true := fun H => by
  have hF : (Menu.single fun y : Bool => if y then (0 : ℝ) else 1).Ok :=
    Menu.ok_single (fun y => by split_ifs <;> norm_num) (by simp)
  have hs : ∀ (_ : Unit) (y : Bool), (if (Equiv.boolNot y : Bool) then (0 : ℝ) else 1) =
      if y then 1 else 0 := fun _ y => by cases y <;> simp
  have h : sureTrue.reach true
      = (Menu.single fun y : Bool => if y then (0 : ℝ) else 1).reach true :=
    H Equiv.boolNot sureTrue _ sureTrue_ok hF (fun _ => ⟨rfl, rfl⟩)
      (fun _ => ⟨(), fun y => hs () y⟩) fun _ => ⟨(), fun y => hs () y⟩
  have h1 : sureTrue.reach true = 1 := le_antisymm (Menu.reach_le fun _ => le_rfl)
    (sureTrue.le_reach true ())
  have h2 : (Menu.single fun y : Bool => if y then (0 : ℝ) else 1).reach true ≤ 0 :=
    Menu.reach_le fun _ => le_rfl
  rw [h1] at h
  linarith

end Pool

end SafeAgents

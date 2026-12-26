import Trial.Levels.Entity
import Trial.Levels.EntityTeam
import Trial.AxiomPool.Rounds

/-!
# A player that acts for a group as one: the count of goals and realisability (trial, for review)

Plan task 6.6. `Entity.lean` compares a coarse model, in which one player acts for a group, with the
finer model of its members: `NoUnderstate` (every listed behaviour of the members is matched by one
of the player) and `NoOverstate` (every listed behaviour of the player is realised by one of the
members). There the best values of linear metrics are compared. Here: the note's count of goals and
its power.

* `bestOf`: the best value of a list of behaviours for one goal, as in `Entity.lean`.
* **`powerFrom_le_of_noUnderstate`**: for goals that are goals of the coarse model, the power that
  the members reach together is at most the power of the player.
* **`powerFrom_eq_of_both`**: with both readings the two are the same.
* **`coin_counts`**, `coin_power_lt`: in the example of `Entity.lean` in which only the first member
  sees the coin, the player that sees it has the count 2, and the members have `1 + 2^(−ζ)` without
  a message and 2 with it.
* `RoundsWithin`, **`RoundsWithin.count_le`**, `RoundsWithin.count_eq`: over several rounds the
  comparison of the menus in every round is enough.

If the coarse model merges outcomes that are goals of their own in the finer one, there is a second
effect in the other direction: for `ζ ≥ 1` the count does not rise where outcomes are merged and
their volumes add up (`Pool.count_channel`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `bestOf`, `RoundsWithin`.
-/

namespace SafeAgents

open Steerability Lives Pool

namespace Entity

/-! ### Listed behaviours of two models -/

section Listed

variable {Sf Sc : GameSig} {X Xc K D Γ : Type} [LinearOrder K] [Semiring K] [Fintype Γ]

/-- **The best value of a list of behaviours for one goal**, as compared in `Entity.lean`.

* `[LinearOrder K]`, `[Semiring K]`: `K` is linearly ordered; `K` is a semiring
* `Sf`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `G`: the model
* `l`: the listed behaviours of all movers
* `c`: the degree to which the goal is attained at each state, collected along the play
* `y`: the state at the start

The result is a scalar; it is 0 for the empty list. -/
noncomputable def bestOf (G : EventGameForm Sf X K D) (l : List (StatePolicy Sf X K)) (c : X → K)
    (y : X) : K :=
  maxD 0 (l.map fun σ => linSolve G.rank c (G.step σ).toKern y)

variable {Gf : EventGameForm Sf X K D} {Gc : EventGameForm Sc Xc K D} {p : X → Xc} {keep : X → Bool}
  {cs : List (StatePolicy Sc Xc K)} {fs : List (StatePolicy Sf X K)} {ys : List X}

/-- **The power that the members reach together is at most the power of the player that acts for
them**, if every listed behaviour of the members is matched by one of the player, for goals that
are goals of the coarse model.

* `[LinearOrder K]`, `[Semiring K]`, `[Fintype Γ]`: `K` is linearly ordered; `K` is a semiring; `Γ`
  is finite
* `c`: a number for each goal and state
* `c'`: a number for each goal and coarse state
* `hys`, `hr`, `hζ`, `hv`: `∀ (y : X), keep y = true → y ∈ ys`; `Monotone r`; `0 < ζ`; `∀ (g : Γ), 0
  < v g`
* `hy`: `keep y = true`
* `hpos`: `0 < Entity.countFrom ζ v fun g ↦ r (Entity.bestOf Gf fs (c g) y)`
* `Sf`, `Sc`, `X`, `Xc`, `K`, `D`: the signatures, states, scalars and laws of waiting times
* `Gf`, `Gc`: the fine and the coarse model (implicit)
* `p`, `keep`: the state map and the retained fine states (implicit)
* `cs`, `fs`: the listed behaviours of the coarse and of the fine model (implicit)
* `ys`: the listed retained states (implicit), `hys`: every retained state is listed
* `hf`, `hc`: every listed behaviour has a closed kernel that lowers the rank
* `h`: `NoUnderstate` at `ys`
* `hne`: some behaviour of the members is listed
* `Γ`: the goals (implicit), finitely many; `c`, `c'`: their payoffs in the two models
* `hcZ`, `hcY`: the fine payoff is 0 at the states not retained, and that of the coarse state at the
  retained ones: the goals are goals of the coarse model
* `r`: how a scalar is read as a real number (implicit), `hr`: monotone
* `ζ`: the exponent of capabilities (implicit), `hζ`: positive
* `v`: the volumes of the goals (implicit), `hv`: positive
* `y`: the state (implicit), `hy`: it is retained
* `h0`: no best value of the members is negative, `hpos`: their count is positive

The result is the inequality of the two powers. -/
theorem powerFrom_le_of_noUnderstate
    (hf : ∀ σf ∈ fs, RankDecreasing Gf.rank (Gf.step σf).toKern)
    (hc : ∀ σc ∈ cs, RankDecreasing Gc.rank (Gc.step σc).toKern)
    (h : NoUnderstate Gf Gc p keep cs fs ys) (hys : ∀ y, keep y = true → y ∈ ys) (hne : fs ≠ [])
    (c : Γ → X → K) (c' : Γ → Xc → K) (hcZ : ∀ g y, keep y = false → c g y = 0)
    (hcY : ∀ g y, keep y = true → c g y = c' g (p y)) {r : K → ℝ} (hr : Monotone r) {ζ : ℝ}
    (hζ : 0 < ζ) {v : Γ → ℝ} (hv : ∀ g, 0 < v g) {y : X} (hy : keep y = true)
    (h0 : ∀ g, 0 ≤ r (bestOf Gf fs (c g) y))
    (hpos : 0 < countFrom ζ v fun g => r (bestOf Gf fs (c g) y)) :
    powerFrom ζ v (fun g => r (bestOf Gf fs (c g) y)) ≤
      powerFrom ζ v fun g => r (bestOf Gc cs (c' g) (p y)) :=
  powerFrom_le hζ hv h0 (fun g => hr (value_le_of_noUnderstate hf hc h hys hne (c g) (c' g) (hcZ g)
    (hcY g) y hy)) hpos

/-- **The two powers are the same** if also every listed behaviour of the player is realised by one
of the members.

* `X`, `Xc`, `K`, `D`: the fine states, the coarse states, the scalars, the laws of waiting times
  (implicit)
* `[LinearOrder K]`, `[Semiring K]`, `[Fintype Γ]`: `K` is linearly ordered; `K` is a semiring; `Γ`
  is finite
* `Sf`, `Sc`: the signature: who moves at an event, and with which actions (implicit)
* `Gf`: the fine game form (implicit)
* `Gc`: the coarse game form (implicit)
* `p`: the map from the fine to the coarse states (implicit)
* `keep`: a test of the states (implicit)
* `cs`: policies on the coarse level (implicit)
* `fs`: policies on the fine level (implicit)
* `ys`: a list of states (implicit)
* `hne'`: `cs ≠ []`
* `hf`, `hc`, `h`, `hys`, `hne`, `c`, `c'`, `hcZ`, `hcY`, `y`, `hy`: as in
  `powerFrom_le_of_noUnderstate`
* `h'`: `NoOverstate` at `ys`, `hne'`: some behaviour of the player is listed
* `r`, `ζ`, `v`: how a scalar is read as a real number, the exponent and the volumes; no condition
  is needed

The result: the best values agree for every goal; so do the counts and the powers. -/
theorem powerFrom_eq_of_both
    (hf : ∀ σf ∈ fs, RankDecreasing Gf.rank (Gf.step σf).toKern)
    (hc : ∀ σc ∈ cs, RankDecreasing Gc.rank (Gc.step σc).toKern)
    (h : NoUnderstate Gf Gc p keep cs fs ys) (h' : NoOverstate Gf Gc p keep cs fs ys)
    (hys : ∀ y, keep y = true → y ∈ ys) (hne : fs ≠ []) (hne' : cs ≠ [])
    (c : Γ → X → K) (c' : Γ → Xc → K) (hcZ : ∀ g y, keep y = false → c g y = 0)
    (hcY : ∀ g y, keep y = true → c g y = c' g (p y)) (r : K → ℝ) (ζ : ℝ) (v : Γ → ℝ) {y : X}
    (hy : keep y = true) :
    (∀ g, bestOf Gf fs (c g) y = bestOf Gc cs (c' g) (p y)) ∧
      powerFrom ζ v (fun g => r (bestOf Gf fs (c g) y)) =
        powerFrom ζ v fun g => r (bestOf Gc cs (c' g) (p y)) := by
  have e : ∀ g, bestOf Gf fs (c g) y = bestOf Gc cs (c' g) (p y) := fun g => le_antisymm
    (value_le_of_noUnderstate hf hc h hys hne (c g) (c' g) (hcZ g) (hcY g) y hy)
    (value_ge_of_noOverstate hf hc h' hys hne' (c g) (c' g) (hcZ g) (hcY g) y hy)
  exact ⟨e, by simp only [e]⟩

end Listed

/-! ### The example of the coin -/

/-- the capabilities of a family of two goals: to stay, which is attained anyway, and one more.

* `x`: the capability for the second goal
* the last argument: the goal, `none` for to stay

The result is a real number. -/
def stayAnd (x : ℝ) : Option Unit → ℝ := fun g => g.elim 1 fun _ => x

/-- the count of these two goals with the volume 1.

* `ζ`: the exponent of capabilities
* `x`: the capability for the second goal

The result is `1 + x^ζ`. -/
theorem countFrom_stayAnd (ζ x : ℝ) : countFrom ζ (fun _ => 1) (stayAnd x) = 1 + x ^ ζ := by
  simp [countFrom, stayAnd, Fintype.sum_option]

open CoinExample in
/-- **The example of the coin in the metric of the note.** The goals are to stay and that both
members choose the side of the coin, which only the first one sees.

* `ζ`: the exponent of capabilities

The result: the count of the player that acts for both is 2; the count of the two members is
`1 + 2^(−ζ)` without a message and 2 with it. -/
theorem coin_counts (ζ : ℝ) :
    countFrom ζ (fun _ => 1) (stayAnd (bestOf coarse cs cwin .start : ℚ)) = 2 ∧
      countFrom ζ (fun _ => 1)
        (stayAnd (bestOf (fine false) (profsNoMsg.map (pol false)) win .start : ℚ)) =
          1 + 2 ^ (-ζ) ∧
      countFrom ζ (fun _ => 1)
        (stayAnd (bestOf (fine true) (profsTell.map (pol true)) win .start : ℚ)) = 2 := by
  have e1 : bestOf coarse cs cwin .start = 1 := coarse_max
  have e2 : bestOf (fine false) (profsNoMsg.map (pol false)) win .start = 1 / 2 := by
    rw [bestOf, List.map_map]
    exact noMsg_max
  have e3 : bestOf (fine true) (profsTell.map (pol true)) win .start = 1 := by
    rw [bestOf, List.map_map]
    exact tell_max
  refine ⟨?_, ?_, ?_⟩
  · rw [countFrom_stayAnd, e1, Rat.cast_one, Real.one_rpow]
    norm_num
  · rw [countFrom_stayAnd, e2, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, one_div,
      Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le]
  · rw [countFrom_stayAnd, e3, Rat.cast_one, Real.one_rpow]
    norm_num

open CoinExample in
/-- **Information that nobody can pass on makes the inequality strict.** Without a message the power
that the two members reach together is below that of the player that acts for both.

* `hζ`: `0 < ζ`
* `ζ`: the exponent of capabilities (implicit), `hζ`: positive

The result: the first is below the second, and the second is `1/ζ`. -/
theorem coin_power_lt {ζ : ℝ} (hζ : 0 < ζ) :
    powerFrom ζ (fun _ => 1)
        (stayAnd (bestOf (fine false) (profsNoMsg.map (pol false)) win .start : ℚ)) <
      powerFrom ζ (fun _ => 1) (stayAnd (bestOf coarse cs cwin .start : ℚ)) ∧
      powerFrom ζ (fun _ => 1) (stayAnd (bestOf coarse cs cwin .start : ℚ)) = 1 / ζ := by
  obtain ⟨h1, h2, -⟩ := coin_counts ζ
  have h3 : (2 : ℝ) ^ (-ζ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hζ)
  have h4 : (0 : ℝ) < 2 ^ (-ζ) := Real.rpow_pos_of_pos two_pos _
  rw [powerFrom, powerFrom, h1, h2, Real.logb_self_eq_one one_lt_two, mul_one]
  refine ⟨?_, rfl⟩
  have h5 : Real.logb 2 (1 + 2 ^ (-ζ)) < 1 := (Real.logb_lt_logb (y := 2) one_lt_two
    (by linarith) (by linarith)).trans_eq (Real.logb_self_eq_one one_lt_two)
  exact (mul_lt_mul_of_pos_left h5 (one_div_pos.2 hζ)).trans_eq (mul_one _)

/-! ### Several rounds -/

/-- **In every round the options of the first player lie within those of the second**; the outcomes,
the volumes and the times are the same.

* the two arguments: the two trees of rounds

The result is a proposition. What is seen in a round is then known to all: a member that keeps
something to itself over several rounds is covered by `Team`, whose plans may cover all rounds. -/
inductive RoundsWithin : Tree → Tree → Prop
  /-- nothing comes any more -/
  | stop : RoundsWithin .stop .stop
  /-- one round, and what comes after it.

  * `[Fintype Y]`: `Y` is finite
  * `h`, `hn`: `M.Within M'`; `∀ (y : Y), Entity.RoundsWithin (next y) (next' y)`
  * `Y`: the waypoints, finitely many (implicit)
  * `M`, `M'`: the menus of the two players (implicit), with `h`: the options of the first lie
    within those of the second
  * `w`, `d`: the volumes and the times (implicit)
  * `next`, `next'`: the rounds after each waypoint (implicit), with `hn`: the relation holds
    there -/
  | round {Y : Type} [Fintype Y] {M M' : Menu Y} {w d : Y → ℝ} {next next' : Y → Tree}
      (h : M.Within M') (hn : ∀ y, RoundsWithin (next y) (next' y)) :
      RoundsWithin (.round Y M w d next) (.round Y M' w d next')

/-- an option within another menu does not reach an outcome with a greater chance.

* `[Fintype Ω]`: `Ω` is finite
* `h`: `M.Within L`
* `Ω`: the outcomes (implicit), finitely many
* `M`, `L`: the menus (implicit), `h`: the options of the first lie within those of the second
* `y`: the outcome

The result is the inequality of the greatest chances. -/
theorem reach_le_of_within {Ω : Type} [Fintype Ω] {M L : Menu Ω} (h : M.Within L) (y : Ω) :
    M.reach y ≤ L.reach y := by
  classical
  have := h.best_le fun ω => if ω = y then 1 else 0
  rwa [M.best_point zero_le_one, L.best_point zero_le_one, one_mul, one_mul] at this

/-- **Over several rounds**: if in every round the options of the first player lie within those of
the second, the first has at most the count and at most the power.

* `hζ`, `h`, `hT`, `hT'`: `0 < ζ`; `Entity.RoundsWithin T T'`; `T.Ok`; `T'.Ok`
* `ζ`: the exponent of capabilities (implicit), `hζ`: positive
* `r`: the rate of discounting
* `T`, `T'`: the trees (implicit), `h`: the relation, `hT`, `hT'`: they are in order

The result is the pair of inequalities. -/
theorem RoundsWithin.count_le {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) {T T' : Tree} (h : RoundsWithin T T')
    (hT : T.Ok) (hT' : T'.Ok) : T.count ζ r ≤ T'.count ζ r ∧ T.power ζ r ≤ T'.power ζ r := by
  have k : T.count ζ r ≤ T'.count ζ r := by
    induction h with
    | stop => exact le_rfl
    | @round Y _ M M' w d next next' h hn ih =>
      rw [Tree.count_round, Tree.count_round]
      refine add_le_add le_rfl (Finset.sum_le_sum fun y _ => mul_le_mul ?_
        (ih y (hT.2.2.2 y) (hT'.2.2.2 y)) (Tree.count_pos ζ r (hT.2.2.2 y)).le
        (Tree.factor_nonneg ζ r hT'.1 hT'.2.1 d y))
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg (Real.exp_pos _).le
        (Menu.reach_nonneg hT.1 y)) (mul_le_mul_of_nonneg_left (reach_le_of_within h y)
          (Real.exp_pos _).le) hζ.le) (Real.rpow_nonneg (hT.2.1 y).le _)
  exact ⟨k, (Tree.power_le_iff hζ r hT hT').2 k⟩

/-- **Over several rounds, both ways**: if in every round the options of each player lie within
those of the other, the counts and the powers are the same.

* `ζ`, `hζ`, `r`, `T`, `T'`, `h`, `hT`, `hT'`: as in `RoundsWithin.count_le`
* `h'`: the relation in the other direction

The result is the pair of equations. -/
theorem RoundsWithin.count_eq {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) {T T' : Tree} (h : RoundsWithin T T')
    (h' : RoundsWithin T' T) (hT : T.Ok) (hT' : T'.Ok) :
    T.count ζ r = T'.count ζ r ∧ T.power ζ r = T'.power ζ r :=
  ⟨le_antisymm (h.count_le hζ r hT hT').1 (h'.count_le hζ r hT' hT).1,
    le_antisymm (h.count_le hζ r hT hT').2 (h'.count_le hζ r hT' hT).2⟩

end Entity

end SafeAgents

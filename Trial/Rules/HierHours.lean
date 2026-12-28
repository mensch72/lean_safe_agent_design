import Trial.Rules.HierBits
import Trial.Rules.HierPlan

/-!
# The rule within limits with the limit on power in hours

`Trial/Rules/HierBits.lean` measures the loss of long-term power in units of the present lack of
power, which gives a time (`OpenHier.timeOver`). This file adds a limit on it to the rule that
assists within limits (`notes/proposed-rule.md`, Section 9.11). The present lack `2^(−η P(s))`
depends on what the robot does now, so the rule with this limit is an equation for the behaviour.

* **`OpenHier.hours_picked`**: the limit can be added to every version of the rule that has a
  solution by the general theorem on such equations, with every reference that is a level. Then at
  least one behaviour fits. Exactly one of them has in every situation the greatest present power,
  and then the greatest values of the reference and of the numbers by which the version without this
  limit is picked. `OpenHier.limited_hours_picked` says this for the complete rule within limits.
* **`OpenHier.hours_promise`**: compared with the least lack ahead that the robot can still reach,
  one choice costs people on average at most `C/b` units of time of their present lack, with no
  condition on the situations.
* **`OpenHier.KeepsAccount.hours_le`**: with an account that is kept in units of time and compares
  with a default plan, the lack of power over the whole play exceeds the one of the plan by at most
  what the account holds, times a bound on the present lack. This holds for any number of choices.
  By `OpenHier.nowLack_le_one` the bound can be 1 if the weights of the persons add up to at most
  one.
-/

namespace SafeAgents

open Hierarchy Constrained Finset
open HierProposal (meanAct)

namespace OpenHier

variable {H A Ar ι : Type} {St : ι → Type} {N : OpenHier H A Ar ι St}

section Rule

variable [DecidableEq (Sit ι St)]

/-- A number that reads only later behaviour is a level; for several robots this is
`isLevel_of_later`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models, the parameters, and what persons aim at (implicit)
* `[DecidableEq (Sit ι St)]`: situations can be compared
* `hN`: every play ends, and there is something to choose wherever the robot moves
* `r`, `h`: the number in question; it depends only on what the robot does later

The result says that the number is a level. -/
theorem IsLevel.of_later (hN : N.Ok) {r : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ}
    (h : N.LaterOnly fun p s _ => r p s) : N.IsLevel r where
  now p p' hp hp' s hs hl _ := by
    obtain ⟨a, ha⟩ := hN.menu s hs.1 hs.2
    exact h p p' hp hp' s hs hl a ha
  cont p hp s hs := by
    obtain ⟨a, ha⟩ := hN.menu s hs.1 hs.2
    refine ContinuousOn.congr (f := fun _ => r p s) continuousOn_const fun q hq => ?_
    refine h _ p (hp.update hq) hp s hs (fun s' _ h2 => Function.update_of_ne (fun e => ?_) ..) a ha
    exact absurd (e ▸ h2) (lt_irrefl _)

/-- **The score with a limit on the loss of power in units of the present lack**, beside anything
else that speaks for or against an action.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `[Fintype H]`: finitely many humans
* `N`: the hierarchy of models, the parameters, and what persons aim at
* `rest`: what speaks for an action apart from this limit; it may read the whole behaviour
* `b`: the strength of the limit, per unit of time
* `r`: the reference: a lack of power ahead that costs nothing; it may depend on the behaviour
* `p`: what the robot does; it chooses by lotteries over its menus where this is needed
* `s`: a situation; the robot chooses there where this is needed
* `a`: an action

The result is a score for each behaviour, situation and action. -/
noncomputable def hoursScore [Fintype H] (N : OpenHier H A Ar ι St)
    (rest : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ) (b : ℝ)
    (r : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ) (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (a : Ar) : ℝ :=
  rest p s a - b * N.timeOver (r p s) p s a

omit [DecidableEq (Sit ι St)] in
/-- The loss in units of the present lack is the same for two behaviours that are the same later on
and leave people the same present power.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models, the parameters, and what persons aim at (implicit)
* `[Fintype H]`: finitely many humans
* `hN`: every play ends, and there is something to choose wherever the robot moves
* `p`, `p'`, `hl`, `hP`: two behaviours that are the same in later situations and leave people the
  same power now
* `s`, `hs`: a situation; the robot chooses there where this is needed
* `r`, `r'`, `hr`: two references that are equal
* `a`, `ha`: an available action

The result is an equation. -/
theorem timeOver_congr [Fintype H] (hN : N.Ok) {p p' : Sit ι St → Ar → ℝ} {s : Sit ι St}
    (hs : N.Moves s)
    (hl : ∀ s', N.Moves s' → N.base.rank s' < N.base.rank s → p s' = p' s')
    (hP : N.P p s = N.P p' s) {r r' : ℝ} (hr : r = r') {a : Ar} (ha : a ∈ N.base.menuAt s) :
    N.timeOver r p s a = N.timeOver r' p' s a := by
  unfold timeOver aheadLack nowLack
  rw [Q_congr hN hs hl ha, hP, hr]

/-- **The limit in hours can be added to every version of the rule that has a solution** by the
general theorem on such equations.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models, the parameters, and what persons aim at (implicit)
* `[DecidableEq (Sit ι St)]`: situations can be compared
* `[Fintype H]`: finitely many humans
* `[Nonempty H]`: at least one human
* `hN`: every play ends, and there is something to choose wherever the robot moves
* `hS`: the data fit together: chances, weights and parameters are as they should be
* `rest`: what speaks for an action apart from this limit; it may read the whole behaviour
  (implicit)
* `h`: the rule without this limit meets the conditions of the general theorem
* `b`: the strength of the limit, per unit of time
* `r`, `hr`: the reference: a lack of power ahead that costs nothing; it is a level

The result says that the rule with this limit meets the conditions of the general theorem, too. -/
theorem hours_ok [Fintype H] [Nonempty H] (hN : N.Ok) (hS : N.Sound)
    {rest : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ} (h : (N.rule rest).Ok) (b : ℝ)
    {r : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ} (hr : N.IsLevel r) :
    (N.rule (N.hoursScore rest b r)).Ok where
  ne_nil := h.ne_nil
  nodup := h.nodup
  reads p p' hp hp' s hs hl he a ha := by
    have h1 : rest p s a = rest p' s a := h.reads p p' hp hp' s hs hl he a ha
    show rest p s a - b * N.timeOver (r p s) p s a = rest p' s a - b * N.timeOver (r p' s) p' s a
    rw [h1, timeOver_congr hN hs hl (levels_now hN hs hl he).1 (hr.now p p' hp hp' s hs hl he)
      (Finset.mem_toList.1 ha)]
  cont p hp s hs a ha := by
    have ha' : a ∈ N.base.menuAt s := Finset.mem_toList.1 ha
    have e : ∀ q ∈ lawsOn (N.base.menuAt s).toList,
        N.hoursScore rest b r (Function.update p s q) s a =
          rest (Function.update p s q) s a - b * (max 0 (N.aheadLack p s a -
            r (Function.update p s q) s) / N.nowLack (Function.update p s q) s) := fun q _ => by
      have hl : ∀ s', N.Moves s' → N.base.rank s' < N.base.rank s →
          Function.update p s q s' = p s' := fun s' h1 h2 => by
        rw [update_below p s q (p s) s' h1 h2, Function.update_eq_self]
      unfold hoursScore timeOver aheadLack
      rw [Q_congr hN hs hl ha']
    have h5 : ContinuousOn (fun q => max 0 (N.aheadLack p s a - r (Function.update p s q) s))
        (lawsOn (N.base.menuAt s).toList) :=
      Continuous.comp_continuousOn (g := fun x : ℝ => max 0 x)
        (f := fun q => N.aheadLack p s a - r (Function.update p s q) s)
        (continuous_const.max continuous_id) (continuousOn_const.sub (hr.cont p hp s hs))
    have h6 : ContinuousOn (fun q => N.nowLack (Function.update p s q) s)
        (lawsOn (N.base.menuAt s).toList) :=
      ContinuousOn.rpow continuousOn_const (continuousOn_const.mul (P_cont hN hS hp hs)).neg
        fun q _ => Or.inl two_ne_zero
    refine ContinuousOn.congr ?_ e
    exact (h.cont p hp s hs a ha).sub (continuousOn_const.mul
      (h5.div h6 fun q _ => (nowLack_pos _ s).ne'))

/-- **With the limit in hours some behaviour fits, and exactly one fits with the greatest present
power**: exactly one solution has in every situation the greatest `P(s)`, then the greatest value of
the reference, then the greatest values of the numbers in `crit`, among the choices that solve the
rule there with the same later choices.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models, the parameters, and what persons aim at (implicit)
* `[DecidableEq (Sit ι St)]`: situations can be compared
* `[Fintype H]`: finitely many humans
* `[Nonempty H]`: at least one human
* `hN`: every play ends, and there is something to choose wherever the robot moves
* `hS`: the data fit together: chances, weights and parameters are as they should be
* `rest`: what speaks for an action apart from this limit; it may read the whole behaviour
  (implicit)
* `h`: the rule without this limit meets the conditions of the general theorem
* `crit`, `h1`, `h2`: the levels by which the rule without this limit is picked; together with the
  later behaviour they decide its score
* `b`: the strength of the limit, per unit of time
* `r`, `hr`: the reference: a lack of power ahead that costs nothing; it is a level

The result has two parts: such a behaviour exists, and any other one agrees with it wherever the
robot chooses. -/
theorem hours_picked [Fintype H] [Nonempty H] (hN : N.Ok) (hS : N.Sound)
    {rest : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ} (h : (N.rule rest).Ok)
    {crit : List ((Sit ι St → Ar → ℝ) → Sit ι St → ℝ)}
    (h1 : ∀ c ∈ crit, N.IsLevel c) (h2 : (N.rule rest).Separates crit) (b : ℝ)
    {r : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ} (hr : N.IsLevel r) :
    ∃ p, (N.rule (N.hoursScore rest b r)).Picked (N.P :: r :: crit) p ∧
      ∀ p', (N.rule (N.hoursScore rest b r)).Picked (N.P :: r :: crit) p' →
        ∀ s, N.Moves s → p' s = p s := by
  have h3 : ∀ c ∈ N.P :: r :: crit, N.IsLevel c := fun c hc => by
    rcases List.mem_cons.1 hc with rfl | hc
    · exact isLevel_P hN hS
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact hr
      · exact h1 c hc
  refine StepRule.picked_exactly_one (hours_ok hN hS h b hr) (fun c hc => (h3 c hc).now)
    (fun c hc => (h3 c hc).cont) ?_
  intro p p' hp hp' s hs hl he a ha
  have h4 : rest p s a = rest p' s a := h2 p p' hp hp' s hs hl
    (fun c hc => he c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))) a ha
  show rest p s a - b * N.timeOver (r p s) p s a = rest p' s a - b * N.timeOver (r p' s) p' s a
  rw [h4, timeOver_congr hN hs hl (he _ List.mem_cons_self)
    (he _ (List.mem_cons_of_mem _ List.mem_cons_self)) (Finset.mem_toList.1 ha)]

/-- **The complete rule within limits, with the limit in hours beside the others or in the place of
the one in bits**: exactly one behaviour that fits has in every situation the greatest present
power, then the greatest value of the new reference, then the greatest `r` and the least `m`, among
the choices that solve the rule there with the same later choices.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models, the parameters, and what persons aim at (implicit)
* `[DecidableEq (Sit ι St)]`: situations can be compared
* `[Fintype H]`: finitely many humans
* `[Nonempty H]`: at least one human
* `hN`: every play ends, and there is something to choose wherever the robot moves
* `hS`: the data fit together: chances, weights and parameters are as they should be
* `rest`, `hrest`: what speaks for an action apart from the limits, for example the help; it depends
  only on what the robot does later
* `b`, `hb`: the strength of the limit on the loss of power in bits; it may depend continuously on
  the reference `r`, and it is 0 if this limit is left out
* `b'`: the strength of the limit on what the overseer cannot prevent
* `r`, `hr`: the reference for the power in bits; it is a level, for example the present one
* `m`, `hm`: the reference for what the overseer cannot prevent; it is a level
* `after`, `hafter`: what the overseer cannot prevent after an action; it depends only on what the
  robot does later
* `b₀`: the strength of the limit in units of the present lack
* `r₀`, `hr₀`: its reference, a lack of power ahead that costs nothing; it is a level

The result has two parts: such a behaviour exists, and any other one agrees with it wherever the
robot chooses. -/
theorem limited_hours_picked [Fintype H] [Nonempty H] (hN : N.Ok) (hS : N.Sound)
    {rest : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ} (hrest : N.LaterOnly rest) {b : ℝ → ℝ}
    (hb : Continuous b) (b' : ℝ) {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ} (hr : N.IsLevel r)
    (hm : N.IsLevel m) {after : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ}
    (hafter : N.LaterOnly after) (b₀ : ℝ) {r₀ : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ}
    (hr₀ : N.IsLevel r₀) :
    ∃ p, (N.rule (N.hoursScore (N.limitScore rest b b' r m after) b₀ r₀)).Picked
        [N.P, r₀, r, fun p s => -m p s] p ∧
      ∀ p', (N.rule (N.hoursScore (N.limitScore rest b b' r m after) b₀ r₀)).Picked
          [N.P, r₀, r, fun p s => -m p s] p' → ∀ s, N.Moves s → p' s = p s := by
  refine hours_picked hN hS (limited_ok hN hrest hb b' hr hm hafter)
    (crit := [r, fun p s => -m p s]) (fun c hc => ?_) (fun p p' hp hp' s hs hl h a ha => ?_) b₀ hr₀
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact hr
    · rw [List.mem_singleton.1 hc]
      exact ⟨fun p p' hp hp' s hs hl h => congrArg Neg.neg (hm.now p p' hp hp' s hs hl h),
        fun p hp s hs => (hm.cont p hp s hs).neg⟩
  · have ha' : a ∈ N.base.menuAt s := Finset.mem_toList.1 ha
    have h1 : r p s = r p' s := h _ List.mem_cons_self
    have h2 : m p s = m p' s := neg_injective (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
    show N.limitScore rest b b' r m after p s a = N.limitScore rest b b' r m after p' s a
    unfold limitScore
    rw [hrest p p' hp hp' s hs hl a ha', hafter p p' hp hp' s hs hl a ha', Q_congr hN hs hl ha',
      h1, h2]

end Rule

/-! ### Compared with the least lack that the robot can still reach -/

/-- The least lack of power ahead that the robot can still reach in a situation.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `[Fintype H]`: finitely many humans
* `N`: the hierarchy of models, the parameters, and what persons aim at
* `p`: what the robot does; it chooses by lotteries over its menus where this is needed
* `s`: a situation; the robot chooses there where this is needed

The result is a number. -/
noncomputable def leastAhead [Fintype H] (N : OpenHier H A Ar ι St) (p : Sit ι St → Ar → ℝ)
    (s : Sit ι St) : ℝ :=
  Responsibility.lmin (N.aheadLack p s) (N.base.menuAt s).toList

/-- The least lack ahead that the robot can still reach depends only on what it does later.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `hN`: the hierarchy of models, well formed
* `[Fintype H]`: finitely many humans

The result says that the number reads only later behaviour. -/
theorem leastAhead_later [Fintype H] (hN : N.Ok) : N.LaterOnly fun p s _ => N.leastAhead p s :=
  fun p p' _ _ s hs hl _ _ => by
    refine Responsibility.lmin_congr _ fun a ha => ?_
    unfold aheadLack
    rw [Q_congr hN hs hl (Finset.mem_toList.1 ha)]

/-- **What the limit in hours promises in every situation**: on average one choice makes the lack
ahead exceed the least one that the robot can still reach by at most `C/b` times the present lack
per unit of time.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models, the parameters, and what persons aim at (implicit)
* `[Fintype H]`: finitely many humans
* `rest`: what speaks for an action apart from this limit; it may read the whole behaviour
  (implicit)
* `b`, `hb`: the strength of the limit, a positive number
* `U`, `hU`: no available action is liked more than another one by more than `U`, apart from this
  limit
* `C`, `hC`: a budget for `U` and `n`
* `n`, `hn`: a bound on the number of available actions
* `hN`: every play ends, and there is something to choose wherever the robot moves
* `p`, `hp`: a behaviour that follows the rule
* `s`, `hs`: a situation; the robot chooses there where this is needed

The result is an inequality. -/
theorem hours_promise [Fintype H] {rest : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ} {b U C : ℝ}
    {n : ℕ} (hC : IsBudget U n C) (hb : 0 < b) (hN : N.Ok) {p : Sit ι St → Ar → ℝ}
    (hp : (N.rule (N.hoursScore rest b N.leastAhead)).Follows p) {s : Sit ι St} (hs : N.Moves s)
    (hU : ∀ k ∈ N.base.menuAt s, ∀ a ∈ N.base.menuAt s, rest p s k - rest p s a ≤ U)
    (hn : (N.base.menuAt s).card ≤ n) :
    ∑ k ∈ N.base.menuAt s, p s k * (N.aheadLack p s k - N.leastAhead p s) ≤
      C / b * N.nowLack p s := by
  have hne : (N.base.menuAt s).toList ≠ [] :=
    Finset.toList_eq_nil.not.2 (hN.menu s hs.1 hs.2).ne_empty
  obtain ⟨a, ha, he⟩ := Responsibility.exists_lmin_eq (N.aheadLack p s) hne
  have ha' := Finset.mem_toList.1 ha
  have h1 : ∀ k ∈ N.base.menuAt s, N.leastAhead p s ≤ N.aheadLack p s k := fun k hk =>
    Responsibility.lmin_le _ (Finset.mem_toList.2 hk)
  have h2 : ∀ a ∈ N.base.menuAt s, p s a =
      Real.exp (rest p s a - b * N.timeOver (N.leastAhead p s) p s a) /
        ∑ k ∈ N.base.menuAt s, Real.exp (rest p s k - b * N.timeOver (N.leastAhead p s) p s k) :=
    fun a ha => by
      have h3 := (hp s hs).2 a (Finset.mem_toList.2 ha)
      exact h3.trans (congrArg (Real.exp _ / ·) (Finset.sum_map_toList (N.base.menuAt s)
        fun k => Real.exp (rest p s k - b * N.timeOver (N.leastAhead p s) p s k)))
  have h4 := timeOver_promise hC hb h2 ha' (show N.aheadLack p s a ≤ N.leastAhead p s from he.ge)
    (fun k hk => hU k hk a ha') hn
  refine le_of_eq_of_le (sum_congr rfl fun k hk => ?_) h4
  rw [max_eq_right (sub_nonneg.2 (h1 k hk))]

/-! ### Accounts in hours -/

section Accounts

variable {M : Type} {up : M → Sit ι St → Ar → M} {q : M → Sit ι St → Ar → ℝ}

/-- An account for one cost is an account for every cost that is at most `B` times as high, in the
units that go with it.

* `H`, `A`, `Ar`, `ι`, `St`, `M`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the hierarchy of models, the parameters, and what persons aim at (implicit)
* `up`: how the memory changes with a choice (implicit)
* `q`: what the robot does; it may depend on its memory (implicit)
* `I`, `y`, `left`, `h`: the memories that can occur, a cost, what the account holds; the account is
  kept
* `y'`, `B`, `hB`, `hy`: another cost; it is at most `B` times the first one, and `B` is not
  negative

The result says that the account is kept for the other cost, and that it then holds `B` times as
much. -/
theorem KeepsAccount.scale {I : M → Prop} {y y' : M → Sit ι St → Ar → ℝ} {left : M → ℝ}
    (h : N.KeepsAccount up q I y left) {B : ℝ} (hB : 0 ≤ B)
    (hy : ∀ m s, I m → N.Moves s → ∀ a ∈ N.base.menuAt s, y' m s a ≤ B * y m s a) :
    N.KeepsAccount up q I y' fun m => B * left m where
  laws := h.laws
  stays := h.stays
  nonneg m hm := mul_nonneg hB (h.nonneg m hm)
  pays m s hm hs := by
    calc meanAct (N.base.menuAt s) (q m s) (fun a => y' m s a + B * left (up m s a)) ≤
          ∑ a ∈ N.base.menuAt s, q m s a * (B * (y m s a + left (up m s a))) :=
          sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
            (by rw [mul_add]; linarith [hy m s hm hs a ha]) ((h.laws m s hm hs).1 a)
      _ = B * meanAct (N.base.menuAt s) (q m s) (fun a => y m s a + left (up m s a)) := by
          unfold meanAct
          rw [mul_sum]
          exact sum_congr rfl fun a _ => by ring
      _ ≤ B * left m := mul_le_mul_of_nonneg_left (h.pays m s hm hs) hB

/-- **An account in hours**: the robot pays for each action what it adds to a sum over the play,
compared with a default plan, divided by a number `u s`, for example the present lack of power. For
any number of choices the sum is at most the one of the plan plus `B` times what the account holds,
if `u s` is at most `B`.

* `H`, `A`, `Ar`, `ι`, `St`, `M`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`, `up`, `q`, `B`, `hB`, `I`, `left`: as in `scale`
* `hN`: every play ends, and there is something to choose wherever the robot moves
* `hS`: the data fit together: chances, weights and parameters are as they should be
* `c`, `hc`: what a play adds up; later parts count at most fully
* `d`: the default plan (implicit)
* `u`, `hu`: the units: positive numbers, at most `B`
* `h`: the robot pays from the account for each action what this adds to the sum of the plan, divided
  by `u s`
* `s`: a situation; the robot chooses there where this is needed
* `m`, `hm`: the memory, one that can occur

The result is an inequality. -/
theorem KeepsAccount.hours_le (hN : N.Ok) (hS : N.Sound) {c : Tally ι St Ar}
    (hc : ∀ D, 0 ≤ D → 0 ≤ c.fade D ∧ c.fade D ≤ 1) {d : Sit ι St → Ar} {u : Sit ι St → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hu : ∀ s, N.Moves s → 0 < u s ∧ u s ≤ B) {I : M → Prop} {left : M → ℝ}
    (h : N.KeepsAccount up q I (fun _ s a => N.excess c d s a / u s) left) (s : Sit ι St) (m : M)
    (hm : I m) : N.total c up q s m ≤ N.planned c d s + B * left m := by
  refine KeepsAccount.planned_le hN hS hc (I := I) (left := fun m => B * left m)
    (h.scale hB fun m s _ hs a _ => ?_) s m hm
  have h1 := (hu s hs).1
  calc N.excess c d s a = u s * (N.excess c d s a / u s) := (mul_div_cancel₀ _ h1.ne').symm
    _ ≤ B * (N.excess c d s a / u s) :=
        mul_le_mul_of_nonneg_right (hu s hs).2 (div_nonneg (excess_nonneg s a) h1.le)

/-- The present lack of power is at most one if the weights of the persons add up to at most one.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models, the parameters, and what persons aim at (implicit)
* `[Fintype H]`: finitely many humans
* `hN`: every play ends, and there is something to choose wherever the robot moves
* `hS`: the data fit together: chances, weights and parameters are as they should be
* `hξ`, `hη`: the exponent of the powers is positive, and the one of the level L is not negative
* `p`, `hp`: what the robot does; it chooses by lotteries over its menus where this is needed
* `hw`: the weights of the persons add up to at most one
* `s`: a situation; the robot chooses there where this is needed

The result is an inequality. -/
theorem nowLack_le_one [Fintype H] (hN : N.Ok) (hS : N.Sound) (hξ : 0 < N.par.ξ)
    (hη : 0 ≤ N.par.η) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p)
    (hw : ∑ h, N.base.humans h ≤ 1) (s : Sit ι St) : N.nowLack p s ≤ 1 := by
  have hζ := hS.zeta
  have h1 : 0 ≤ N.P p s := by
    show 0 ≤ levelP N.par.ξ N.base.humans fun h => levelI N.par.ζ (N.V p h s)
    have h2 : ∑ h, N.base.humans h * (2 : ℝ) ^ (-(N.par.ξ * levelI N.par.ζ (N.V p h s))) ≤ 1 := by
      refine (sum_le_sum fun h _ => ?_).trans hw
      refine mul_le_of_le_one_right (hS.humans h).le (Real.rpow_le_one_of_one_le_of_nonpos
        one_le_two (neg_nonpos.2 (mul_nonneg hξ.le (mul_nonneg (by positivity)
          (Real.logb_nonneg one_lt_two (one_le_V hN hS hp h s))))))
    have h3 : 0 ≤ ∑ h, N.base.humans h * (2 : ℝ) ^ (-(N.par.ξ * levelI N.par.ζ (N.V p h s))) :=
      sum_nonneg fun h _ => mul_nonneg (hS.humans h).le (Real.rpow_nonneg zero_le_two _)
    have h4 := Real.logb_nonpos one_lt_two h3 h2
    unfold levelP
    have h5 : 0 < 1 / N.par.ξ := by positivity
    nlinarith
  exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 (mul_nonneg hη h1))

end Accounts

end OpenHier

end SafeAgents

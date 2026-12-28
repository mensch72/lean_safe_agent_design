import Trial.Rules.HierDamage
import Trial.Rules.HierPlanRule

/-!
# Doing and allowing: what the limits charge for

A limit compares an action with something. If it compares with the least harm that can still be
reached (`OpenHier.riseEnd`, reading 1), the robot also pays for harm that it merely lets happen:
doing nothing has a price where something could be prevented. If it compares with a default plan,
for example "do nothing" (`OpenHier.excess`), doing nothing is free. This file says what follows.

* **`OpenHier.FreePlan.no_pull`**: limits that are measured from a default plan never speak for an
  action against the action of the plan. So a robot whose plan is to do nothing never acts because
  of a limit; it acts only for what it helps with. `OpenHier.Thrifty.no_pull` says the same for a
  robot with accounts.
* **`OpenHier.rise_eq_excess_iff`**: the two ways to charge agree if and only if the plan leaves the
  least harm in every situation.
* **`OpenHier.total_split`**: what a play adds up to is the value of the plan, plus what the robot
  pays, less what it saves.
* **`OpenHier.KeepsAccount.saved_le`**: what a robot with an account has saved stays saved. If
  savings are paid back into the account (`OpenHier.change`), the promise is the same, but the robot
  may use up again what it has saved (`OpenHier.KeepsAccount.refund_le`).
* **`OpenHier.KeepsAccount.mixed_le`**: harm that the robot lets happen can also count in part.

`Trial/Rules/SideEffects.lean` shows the differences in small examples from the literature on side
effects. `Trial/Rules/HierPlanOwn.lean` compares with the action of the plan, given what the robot
itself will do later.
-/

namespace SafeAgents

open Hierarchy Constrained Finset

open HierProposal (meanAct)

variable {H A Ar ι J M : Type} {St : ι → Type}

namespace OpenHier

variable {N : OpenHier H A Ar ι St} {c : Tally ι St Ar} {d : Sit ι St → Ar}
  {up : M → Sit ι St → Ar → M} {q : M → Sit ι St → Ar → ℝ}

/-! ### No limit speaks for an action against the default plan -/

/-- **The limits never speak for an action against the one of the default plan.**

* `H`, `A`, `Ar`, `ι`, `J`, `St`: the players, their actions, the robot's actions, the names of the
  models, the limits, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `d`, `hd`: the default plan; its action is on the menu
* `[Fintype J]`: finitely many limits
* `y`, `hy`: what each limit charges for an action; it is never negative, and 0 for the action of
  the plan
* `w`: what speaks for each action apart from the limits (implicit)
* `b`, `hb`: the strength of each limit, not negative
* `s`, `hs`: a situation in which the robot moves
* `p`, `hp`: the soft choice for what speaks for an action less its charges
* `a`, `ha`: an action on its menu

The result is an equation and two inequalities; the second one is strict if some limit with a
positive strength charges the action. -/
theorem FreePlan.no_pull [Fintype J] {y : J → Sit ι St → Ar → ℝ} (hy : N.FreePlan d y)
    {w : Ar → ℝ} {b : J → ℝ} (hb : ∀ j, 0 ≤ b j) {s : Sit ι St} (hs : N.Moves s)
    (hd : d s ∈ N.base.menuAt s) {p : Ar → ℝ} (hp : ∀ a ∈ N.base.menuAt s,
      p a = Real.exp (w a - ∑ j, b j * y j s a) /
        ∑ a' ∈ N.base.menuAt s, Real.exp (w a' - ∑ j, b j * y j s a'))
    {a : Ar} (ha : a ∈ N.base.menuAt s) :
    p a = Real.exp (w a - w (d s) - ∑ j, b j * y j s a) * p (d s) ∧
      p a ≤ Real.exp (w a - w (d s)) * p (d s) ∧
      ((∃ j, 0 < b j ∧ 0 < y j s a) → p a < Real.exp (w a - w (d s)) * p (d s)) := by
  have hZ : 0 < ∑ a' ∈ N.base.menuAt s, Real.exp (w a' - ∑ j, b j * y j s a') :=
    sum_pos (fun _ _ => Real.exp_pos _) ⟨a, ha⟩
  have h0 : ∑ j, b j * y j s (d s) = 0 :=
    sum_eq_zero fun j _ => by rw [(hy j s hs).2, mul_zero]
  have h1 : p a = Real.exp (w a - w (d s) - ∑ j, b j * y j s a) * p (d s) := by
    rw [hp a ha, hp (d s) hd, h0, sub_zero, mul_div_assoc', ← Real.exp_add]
    congr 2
    ring
  have h2 : 0 < p (d s) := by rw [hp _ hd]; exact div_pos (Real.exp_pos _) hZ
  have h3 : ∀ j ∈ univ, 0 ≤ b j * y j s a := fun j _ => mul_nonneg (hb j) ((hy j s hs).1 a ha)
  refine ⟨h1, ?_, fun ⟨j, hj, hj'⟩ => ?_⟩
  · rw [h1]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (sub_le_self _ (sum_nonneg h3))) h2.le
  · rw [h1]
    exact mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 (sub_lt_self _
      (sum_pos' h3 ⟨j, mem_univ j, mul_pos hj hj'⟩))) h2

/-- **The limits never speak against the default plan**, for a robot with accounts.

* `H`, `A`, `Ar`, `ι`, `J`, `St`: the players, their actions, the robot's actions, the names of the
  models, the limits, the states of each model (implicit)
* `N`, `d`, `[Fintype J]`, `y`, `hy`, `s`, `hs`, `hd`, `a`, `ha`: as in `no_pull`
* `w`, `hw`: what speaks for each action apart from the limits; here not more for the action `a`
  than for the one of the plan
* `K`, `hK`: the constant of each limit, not negative
* `q`, `h`: the behaviour of a robot with these accounts
* `m`, `hm`: what is left in each account, positive

The result is an inequality, which is strict if some limit with a positive constant charges the
action. -/
theorem Thrifty.no_pull [Fintype J] {y : J → Sit ι St → Ar → ℝ} (hy : N.FreePlan d y)
    {w : (J → ℝ) → Sit ι St → Ar → ℝ} {K : J → ℝ} (hK : ∀ j, 0 ≤ K j)
    {q : (J → ℝ) → Sit ι St → Ar → ℝ} (h : N.Thrifty w (fun j _ => y j) K q) {m : J → ℝ}
    (hm : ∀ j, 0 < m j) {s : Sit ι St} (hs : N.Moves s) (hd : d s ∈ N.base.menuAt s) {a : Ar}
    (ha : a ∈ N.base.menuAt s) (hw : w m s a ≤ w m s (d s)) :
    q m s a ≤ q m s (d s) ∧
      ((∃ j, 0 < K j ∧ 0 < y j s a) → q m s a < q m s (d s)) := by
  have h1 := hy.no_pull (w := w m s) (b := fun j => K j / m j)
    (fun j => div_nonneg (hK j) (hm j).le) hs hd ((h m s hm hs).2) ha
  have h2 : 0 ≤ q m s (d s) := (h m s hm hs).1.1 _
  have h3 : Real.exp (w m s a - w m s (d s)) * q m s (d s) ≤ q m s (d s) :=
    mul_le_of_le_one_left h2 (Real.exp_le_one_iff.2 (sub_nonpos.2 hw))
  exact ⟨h1.2.1.trans h3, fun ⟨j, hj, hj'⟩ => (h1.2.2 ⟨j, div_pos hj (hm j), hj'⟩).trans_le h3⟩

/-! ### Two ways to be free: the best action, or the one of the plan -/

variable {e : Sit ι St → ℝ}

/-- For a loss at the end of the play, one move and then the plan give the mean of the value of the
plan.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `d`, `s`, `a`: as in `no_pull`
* `e`: the loss at the end of the play (implicit)

The result is an equation. -/
theorem planned_after (s : Sit ι St) (a : Ar) :
    N.moveMean (fun D s' => (Tally.last e : Tally ι St Ar).during s a D +
      (Tally.last e : Tally ι St Ar).fade D * N.planned (.last e) d s') s a =
      N.after (N.planned (.last e) d) s a := by
  unfold moveMean after
  congr 1
  funext D s'
  show 0 + 1 * _ = _
  rw [zero_add, one_mul]

/-- **When the two ways to charge agree.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `d`, `hd`: the default plan; its action is on the menu
* `e`: the loss at the end of the play (implicit)
* `hN`: the hierarchy is well formed: every step leads to a lower rank

The result is an equivalence. -/
theorem rise_eq_excess_iff (hN : N.Ok) (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s) :
    (∀ s, N.Moves s → ∀ a ∈ N.base.menuAt s, N.riseEnd e s a = N.excess (.last e) d s a) ↔
      ∀ s, N.planned (.last e) d s = N.leastEnd e s := by
  refine ⟨fun h => ?_, fun h s hs a ha => ?_⟩
  · refine hier_induction hN (T := fun s => N.planned (.last e) d s = N.leastEnd e s)
      (fun s μ hμ ih => ?_) (fun s hs he => ?_) fun s hs ih => ?_
    · rw [planned_hand hN hμ, leastEnd, back_hand hN _ _ _ hμ]
      exact Meas.expect_congr ih
    · rw [planned_edge hs he, leastEnd, back_edge _ _ _ hs he]
      rfl
    · have h1 : N.riseEnd e s (d s) = 0 := (h s hs _ (hd s hs)).trans (excess_plan hN hs (hd s hs))
      have h2 : N.after (N.planned (.last e) d) s (d s) = N.after (N.leastEnd e) s (d s) :=
        mean_congr (leads_move hN hs (hd s hs)) fun _ s' h => ih s' h
      rw [planned_move hN hs (hd s hs), planned_after, h2]
      exact sub_eq_zero.1 h1
  · have h1 : N.planned (.last e) d = N.leastEnd e := funext h
    rw [excess, planned_after, h1]
    exact (max_eq_right (riseEnd_nonneg hN e hs ha)).symm

/-! ### What is saved -/

/-- **What an action adds to the value of the plan, with its sign.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models
* `c`: what is added up over a play
* `d`: the default plan: one action for each situation
* `s`: the situation
* `a`: the action

The result is a number. -/
noncomputable def change (N : OpenHier H A Ar ι St) (c : Tally ι St Ar) (d : Sit ι St → Ar)
    (s : Sit ι St) (a : Ar) : ℝ :=
  N.moveMean (fun D s' => c.during s a D + c.fade D * N.planned c d s') s a - N.planned c d s

/-- What is charged is the part above 0.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `c`, `d`, `s`, `a`: as in `change`

The result is an equation. -/
theorem excess_eq (s : Sit ι St) (a : Ar) : N.excess c d s a = max 0 (N.change c d s a) := rfl

/-- The action of the plan changes nothing.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `d`, `s`, `hs`, `hd`: as in `no_pull`
* `c`: what is added up over a play (implicit)
* `hN`: the hierarchy is well formed: every step leads to a lower rank

The result is an equation. -/
theorem change_plan (hN : N.Ok) {s : Sit ι St} (hs : N.Moves s) (hd : d s ∈ N.base.menuAt s) :
    N.change c d s (d s) = 0 := by
  rw [change, ← planned_move hN hs hd, sub_self]

/-- **What the robot pays over a play.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models
* `c`: what is added up over a play
* `d`: the default plan: one action for each situation

The result says how the payments are added up. -/
noncomputable def Tally.costs (N : OpenHier H A Ar ι St) (c : Tally ι St Ar)
    (d : Sit ι St → Ar) : Tally ι St Ar where
  during s a _ := N.excess c d s a
  fade := c.fade
  atEnd _ := 0

/-- **What the robot saves over a play.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models
* `c`: what is added up over a play
* `d`: the default plan: one action for each situation

The result says how the savings are added up. -/
noncomputable def Tally.savings (N : OpenHier H A Ar ι St) (c : Tally ι St Ar)
    (d : Sit ι St → Ar) : Tally ι St Ar where
  during s a _ := max 0 (-N.change c d s a)
  fade := c.fade
  atEnd _ := 0

/-- One step of the balance, for one law of the next move.

* `X`, `μ`, `hμ`: what can come next, and its law of chances
* `A`, `F`, `T`, `S`, `P`, `C`: what a move adds, the discount, and the later sum, savings, value of
  the plan and payments (implicit)
* `x`, `ch`, `sav`, `cost`: the value of the plan now, the change, what is saved and what is paid
  (implicit)
* `h1`: the balance holds later
* `h2`, `h3`: what the change is, and that savings plus change are the payment

The result is an equation. -/
theorem split_step {X : Type} {μ : Meas ℝ X} (hμ : Meas.mass μ = 1) {A F T S P C : X → ℝ}
    {x ch sav cost : ℝ} (h1 : ∀ y ∈ μ.support, T y + S y = P y + C y)
    (h2 : Meas.expect μ (fun y => A y + F y * P y) = x + ch) (h3 : sav + ch = cost) :
    Meas.expect μ (fun y => A y + F y * T y) + Meas.expect μ (fun y => sav + F y * S y) =
      x + Meas.expect μ fun y => cost + F y * C y := by
  have hc : ∀ x : ℝ, Meas.expect μ (fun _ => x) = x := fun x => by
    rw [compound_expect_const, hμ, mul_one]
  rw [← Meas.expect_add_fun, Meas.expect_congr (g := fun y => (A y + F y * P y) +
    (sav + F y * C y)) fun y hy => by linear_combination F y * h1 y hy,
    Meas.expect_add_fun, h2, Meas.expect_add_fun, hc, Meas.expect_add_fun, hc, ← h3]
  ring

/-- What is saved and the change give what is paid.

* `x`: the change

The result is an equation. -/
theorem savings_add (x : ℝ) : max 0 (-x) + x = max 0 x := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left (neg_nonpos.2 h), max_eq_right h, zero_add]
  · rw [max_eq_right (neg_nonneg.2 h), max_eq_left h, neg_add_cancel]

/-- The balance of one action.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`, `d`, `s`, `hs`, `a`, `ha`: as in `no_pull`
* `c`: what is added up over a play (implicit)
* `up`: how the memory changes after a situation and an action (implicit)
* `q`: the behaviour, which may read the memory (implicit)
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: its chances are probabilities and its durations are not negative
* `m`: the content of the memory now (implicit)
* `ih`: the balance holds in all later situations

The result is an equation. -/
theorem split_move (hN : N.Ok) (hS : N.Sound) {s : Sit ι St} (hs : N.Moves s) {a : Ar}
    (ha : a ∈ N.base.menuAt s) {m : M} (ih : ∀ s', N.base.rank s' < N.base.rank s →
      N.total c up q s' m + N.total (Tally.savings N c d) up q s' m =
        N.planned c d s' + N.total (Tally.costs N c d) up q s' m) :
    N.moveMean (fun D s' => c.during s a D + c.fade D * N.total c up q s' m) s a +
      N.moveMean (fun D s' => max 0 (-N.change c d s a) + c.fade D *
        N.total (Tally.savings N c d) up q s' m) s a =
      N.planned c d s + N.moveMean (fun D s' => N.excess c d s a + c.fade D *
        N.total (Tally.costs N c d) up q s' m) s a := by
  have h3 := savings_add (N.change c d s a)
  have h2 : N.moveMean (fun D s' => c.during s a D + c.fade D * N.planned c d s') s a =
      N.planned c d s + N.change c d s a := by unfold change; ring
  match s, hs, ha, ih, h2, h3 with
  | [], hs, _, _, _, _ => exact absurd hs.2 (by simp [atEdge])
  | ix :: past, hs, ha, ih, h2, h3 =>
    exact split_step (hS.move ix.1 ix.2 hs.2 a ha).2
      (fun y hy => ih _ (hN.act ix.1 ix.2 past hs.1 hs.2 a ha y hy)) h2 h3

/-- **The balance of a play**: what it adds up to is the value of the plan, plus what the robot
pays, less what it saves.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `c`: what is added up over a play (implicit)
* `d`: the default plan: one action for each situation (implicit)
* `up`: how the memory changes after a situation and an action (implicit)
* `q`: the behaviour, which may read the memory (implicit)
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: its chances are probabilities and its durations are not negative
* `I`: which contents of the memory are admissible (implicit)
* `hq`, `hI`: the robot chooses by lotteries over its menu, and the memory stays admissible
* `s`: the situation
* `m`: the content of the memory now, an admissible one

The result is an equation. -/
theorem total_split (hN : N.Ok) (hS : N.Sound) {I : M → Prop}
    (hq : ∀ m s, I m → N.Moves s → q m s ∈ lawsOn (N.base.menuAt s).toList)
    (hI : ∀ m s, I m → N.Moves s → ∀ a ∈ N.base.menuAt s, q m s a ≠ 0 → I (up m s a))
    (s : Sit ι St) : ∀ m, I m → N.total c up q s m + N.total (Tally.savings N c d) up q s m =
      N.planned c d s + N.total (Tally.costs N c d) up q s m := by
  refine hier_induction hN (T := fun s => ∀ m, I m →
      N.total c up q s m + N.total (Tally.savings N c d) up q s m =
        N.planned c d s + N.total (Tally.costs N c d) up q s m)
    (fun s μ hμ ih m hm => ?_) (fun s hs he m _ => ?_) (fun s hs ih m hm => ?_) s
  · rw [total_hand hN hμ, total_hand hN hμ, total_hand hN hμ, planned_hand hN hμ,
      ← Meas.expect_add_fun, ← Meas.expect_add_fun]
    exact Meas.expect_congr fun s' hs' => ih s' hs' m hm
  · rw [total_edge hs he, total_edge hs he, total_edge hs he, planned_edge hs he]
    rfl
  · have h4 : meanAct (N.base.menuAt s) (q m s) (fun _ => N.planned c d s) = N.planned c d s :=
      meanAct_const (hq m s hm hs) _
    rw [total_move hN hs, total_move hN hs, total_move hN hs, ← h4]
    unfold HierProposal.meanAct
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← mul_add, ← mul_add]
    by_cases h0 : q m s a = 0
    · rw [h0, zero_mul, zero_mul]
    · exact congrArg _ (split_move hN hS hs ha fun s' h =>
        ih s' h _ (hI m s hm hs a ha h0))

/-- What the robot saves is not negative.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`, `c`, `d`, `up`, `q`, `hN`, `hS`, `I`, `hq`, `hI`, `s`, `m`: as in `total_split`
* `hc`: what is added up over a play; the factor for what comes later is not negative

The result is an inequality. -/
theorem savings_nonneg (hN : N.Ok) (hS : N.Sound) (hc : ∀ D, 0 ≤ D → 0 ≤ c.fade D) {I : M → Prop}
    (hq : ∀ m s, I m → N.Moves s → q m s ∈ lawsOn (N.base.menuAt s).toList)
    (hI : ∀ m s, I m → N.Moves s → ∀ a ∈ N.base.menuAt s, q m s a ≠ 0 → I (up m s a))
    (s : Sit ι St) : ∀ m, I m → 0 ≤ N.total (Tally.savings N c d) up q s m := by
  refine hier_induction hN (T := fun s => ∀ m, I m → 0 ≤ N.total (Tally.savings N c d) up q s m)
    (fun s μ hμ ih m hm => ?_) (fun s hs he m _ => ?_) (fun s hs ih m hm => ?_) s
  · rw [total_hand hN hμ]
    exact Meas.expect_nonneg (hS.handed s μ hμ).1 fun s' hs' => ih s' hs' m hm
  · rw [total_edge hs he]
    exact le_rfl
  · rw [total_move hN hs]
    refine Finset.sum_nonneg fun a ha => ?_
    by_cases h0 : q m s a = 0
    · rw [h0, zero_mul]
    · refine mul_nonneg ((hq m s hm hs).1 a) ?_
      have hm' := hI m s hm hs a ha h0
      match s, hs, ih, ha, hm' with
      | [], hs, _, _, _ => exact absurd hs.2 (by simp [atEdge])
      | ix :: past, hs, ih, ha, hm' =>
        exact Meas.expect_nonneg (hS.move ix.1 ix.2 hs.2 a ha).1 fun y hy =>
          add_nonneg (le_max_left _ _) (mul_nonneg (hc _ (hS.dur ix.1 ix.2 hs.2 a ha y hy))
            (ih _ (hN.act ix.1 ix.2 past hs.1 hs.2 a ha y hy) _ hm'))

/-- **What the robot has saved stays saved.**

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `c`, `hc`: what is added up over a play; what comes later counts at most as much as what comes now
* `d`: the default plan: one action for each situation (implicit)
* `up`: how the memory changes after a situation and an action (implicit)
* `q`: the behaviour, which may read the memory (implicit)
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: its chances are probabilities and its durations are not negative
* `I`: which contents of the memory are admissible (implicit)
* `left`: what each content of the memory leaves in the account (implicit)
* `h`: the robot keeps the account
* `s`: the situation
* `m`, `hm`: the content of the memory now, an admissible one

The result is an inequality. -/
theorem KeepsAccount.saved_le (hN : N.Ok) (hS : N.Sound)
    (hc : ∀ D, 0 ≤ D → 0 ≤ c.fade D ∧ c.fade D ≤ 1) {I : M → Prop} {left : M → ℝ}
    (h : N.KeepsAccount up q I (fun _ => N.excess c d) left) (s : Sit ι St) {m : M} (hm : I m) :
    N.total c up q s m ≤
      N.planned c d s + left m - N.total (Tally.savings N c d) up q s m := by
  have h1 := total_split (c := c) (d := d) hN hS h.laws h.stays s m hm
  have h2 : N.total (Tally.costs N c d) up q s m ≤ 0 + left m := by
    refine h.total_le (c := Tally.costs N c d) (f := fun _ => 0) hN hS hc (fun _ _ _ => le_rfl)
      (fun s μ _ => by rw [compound_expect_const, zero_mul]) (fun s m _ hs a ha => ?_) s m hm
    match s, hs, ha with
    | [], hs, _ => exact absurd hs.2 (by simp [atEdge])
    | ix :: past, hs, ha =>
      show Meas.expect _ (fun y : ℝ × St ix.1 =>
        N.excess c d (ix :: past) a + c.fade y.1 * 0) ≤ _
      simp only [mul_zero, add_zero, zero_add]
      rw [compound_expect_const, (hS.move ix.1 ix.2 hs.2 a ha).2, mul_one]
  linarith

/-- **An account with refunds gives the same promise.**

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `c`, `hc`: what is added up over a play; what comes later counts at most as much as what comes now
* `d`: the default plan: one action for each situation (implicit)
* `up`: how the memory changes after a situation and an action (implicit)
* `q`: the behaviour, which may read the memory (implicit)
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: its chances are probabilities and its durations are not negative
* `I`: which contents of the memory are admissible (implicit)
* `left`: what each content of the memory leaves in the account (implicit)
* `h`: the robot keeps the account
* `s`: the situation
* `m`, `hm`: the content of the memory now, an admissible one

The result is an inequality. -/
theorem KeepsAccount.refund_le (hN : N.Ok) (hS : N.Sound)
    (hc : ∀ D, 0 ≤ D → 0 ≤ c.fade D ∧ c.fade D ≤ 1) {I : M → Prop} {left : M → ℝ}
    (h : N.KeepsAccount up q I (fun _ => N.change c d) left) (s : Sit ι St) {m : M} (hm : I m) :
    N.total c up q s m ≤ N.planned c d s + left m :=
  h.total_le hN hS hc (fun _ hs he => (planned_edge hs he).ge)
    (fun _ _ hμ => (planned_hand hN hμ).ge)
    (fun s _ _ _ a _ => by unfold change; linarith) s m hm

/-- **What the robot lets happen can count in part.**

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `d`, `hd`: the default plan; its action is on the menu
* `up`: how the memory changes after a situation and an action (implicit)
* `q`: the behaviour, which may read the memory (implicit)
* `e`: the loss at the end of the play (implicit)
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: its chances are probabilities and its durations are not negative
* `t`, `ht`: the part that counts what the robot lets happen, at most 1
* `I`: which contents of the memory are admissible (implicit)
* `left`: what each content of the memory leaves in the account (implicit)
* `h`: the robot keeps the account
* `s`: the situation
* `m`, `hm`: the content of the memory now, an admissible one

The result is an inequality. -/
theorem KeepsAccount.mixed_le (hN : N.Ok) (hS : N.Sound)
    (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s) {t : ℝ} (ht : t ≤ 1)
    {I : M → Prop} {left : M → ℝ} (h : N.KeepsAccount up q I
      (fun _ s a => t * N.riseEnd e s a + (1 - t) * N.excess (.last e) d s a) left)
    (s : Sit ι St) {m : M} (hm : I m) :
    N.endMem up q e s m ≤
      t * N.leastEnd e s + (1 - t) * N.endMean e (keepTo d) s + left m := by
  have hp : N.planned (.last e) d = N.endMean e (keepTo d) := funext fun s => planned_last hN hd e s
  rw [← hp]
  refine h.endMem_le hN hS (f := fun s _ => t * N.leastEnd e s + (1 - t) * N.planned (.last e) d s)
    (fun s m _ hs he => ?_) (fun s m μ _ hμ => ?_) (fun s m _ hs a ha => ?_) s m hm
  · rw [planned_edge hs he, leastEnd, back_edge _ _ _ hs he]
    show e s ≤ t * e s + (1 - t) * e s
    linarith
  · have h1 : ∀ x : ℝ, ∀ f : Sit ι St → ℝ,
        Meas.expect μ (fun s' => x * f s') = x * Meas.expect μ f := fun x f => by
      have h2 := Meas.expect_smul_fun μ x f
      simpa only [smul_eq_mul] using h2
    rw [Meas.expect_add_fun, h1, h1, planned_hand hN hμ, leastEnd, back_hand hN _ _ _ hμ]
  · rw [after_lin, ← sub_nonneg]
    have h1 := step_le_excess (N := N) (c := .last e) (d := d) s a
    rw [planned_after] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 ht)
    unfold riseEnd
    linarith

end OpenHier

end SafeAgents

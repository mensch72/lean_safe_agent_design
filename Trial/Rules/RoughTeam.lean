import Trial.Rules.HierTeamArranged
import Trial.Rules.RoughLimits
import Trial.Rules.TeamExcuse

/-!
# Several robots whose forecasts of each other, or whose models, are only roughly right

Several robots assist within limits, each by its own rule (`Trial/Rules/HierTeam.lean`,
`Trial/Rules/HierTeamArranged.lean`). Two things can be wrong.

**The forecasts.** Each robot expects that the others act by `p`, but they act by `Q`. For the
limits a wrong forecast is a wrong model. If the choices of robot `i` are misplaced by at most the
chance `d i`, and the model by at most `δ`, then in each step at most the chance `δ + ∑ d i` is
misplaced (`Team.close_of_forecasts`). The bounds on the harm, on long-term power and on what the
overseers can no longer prevent then have the error terms of `Trial/Rules/RoughLimits.lean` with
this chance (`Team.harm_forecast`, `Team.power_forecast`, `Team.steer_forecast`).

**The models.** The robots keep to an arrangement, and robot `i` charges itself for leaving it by
its own model `M i` and by tables of risks (`Team.chargeBy`, `Team.CarefulBy`). Still exactly one
behaviour does this (`Team.carefulBy_exactly_one`), whatever the robots expect of each other. What
the limits promise depends on whose tables they respect:

* If all respect the same tables, for instance those of all their models, the errors grow in
  proportion to the number of steps (`Team.harm_tables`).
* If each robot respects its own table only, the bound has errors that grow with the square of the
  number of steps (`Team.harm_own_tables`). They can really grow like this, and no strength of the
  limits prevents it: `Pile.own_tables_fail` in `Trial/Rules/RoughTables.lean`.

Robots with accounts and a common table: `Team.Affords.harm_world` in
`Trial/Rules/RoughAccount.lean`.
-/

namespace SafeAgents

open Hierarchy Constrained Finset
open Constrained.TeamRule (together)
open HierProposal (meanAct)

/-! ### Laws of single robots that are near each other -/

namespace Constrained

variable {Rb A : Type} [Fintype Rb] [DecidableEq Rb] [DecidableEq A] {t : Rb → Finset A}
  {q q' : Rb → A → ℝ}

omit [DecidableEq A] in
/-- **Two laws over the actions in `u` that differ by at most the chance `d`.**

* `A`: their actions (implicit)
* `u`: the menu
* `w`, `w'`: the two laws
* `d`: the chance that is misplaced at most

The result is a proposition. -/
def LawNear (u : Finset A) (w w' : A → ℝ) (d : ℝ) : Prop :=
  ∀ g : A → ℝ, (∀ x ∈ u, 0 ≤ g x ∧ g x ≤ 1) → |∑ x ∈ u, w x * g x - ∑ x ∈ u, w' x * g x| ≤ d

/-- The mean if one robot's action is given does not depend on this robot's chances.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`: the robots (implicit)
* `A`: their actions (implicit)
* `t`: the menu of each robot; not empty where this is needed (implicit)
* `q`: the choices of all robots
* `i`, `x`: the robot and its action
* `v`: another law for this robot
* `f`: the number for each joint action

The result is an equation. -/
theorem meanIf_blind (q : Rb → A → ℝ) (i : Rb) (v : A → ℝ) (x : A) (f : (Rb → A) → ℝ) :
    meanIf t (Function.update q i v) i x f = meanIf t q i x f := by
  unfold meanIf withAct
  rw [Function.update_idem]

/-- **The errors about the robots add up**: if the law of each robot `i` is off by at most `d i`,
the law of the joint actions is off by at most the sum.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`: the robots (implicit)
* `A`: their actions (implicit)
* `t`: the menu of each robot; not empty where this is needed (implicit)
* `q`, `q'`, `hq`, `hq'`: two ways in which all robots choose; they consist of probabilities on the
  menus
* `d`, `h`: how much chance is misplaced at most for each robot
* `f`, `hf`: a number for each joint action, between 0 and 1

The result is an inequality. -/
theorem joint_near (hq : q ∈ lawsOf t) (hq' : q' ∈ lawsOf t) {d : Rb → ℝ}
    (h : ∀ i, LawNear (t i) (q i) (q' i) (d i)) {f : (Rb → A) → ℝ}
    (hf : ∀ a ∈ Fintype.piFinset t, 0 ≤ f a ∧ f a ≤ 1) :
    |∑ a ∈ Fintype.piFinset t, joint q a * f a - ∑ a ∈ Fintype.piFinset t, joint q' a * f a| ≤
      ∑ i, d i := by
  let mix : Finset Rb → Rb → A → ℝ := fun S i => if i ∈ S then q i else q' i
  have hmix : ∀ S, mix S ∈ lawsOf t := fun S i => by
    show (if i ∈ S then q i else q' i) ∈ _
    split_ifs
    exacts [hq i, hq' i]
  have key : ∀ S : Finset Rb, |∑ a ∈ Fintype.piFinset t, joint (mix S) a * f a -
      ∑ a ∈ Fintype.piFinset t, joint q' a * f a| ≤ ∑ i ∈ S, d i := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h0 : mix ∅ = q' := funext fun i => ite_eq_right (Finset.notMem_empty i)
      rw [h0, sub_self, abs_zero, Finset.sum_empty]
    | insert i S hi ih =>
      have h1 : mix (insert i S) = Function.update (mix S) i (q i) := funext fun j => by
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self]
          exact ite_eq_left (Finset.mem_insert_self _ _)
        · rw [Function.update_of_ne hj]
          show (if j ∈ insert i S then q j else q' j) = if j ∈ S then q j else q' j
          simp [hj]
      have h2 : mix S i = q' i := ite_eq_right hi
      have h3 := h i (fun x => meanIf t (mix S) i x f) fun x hx => by
        have h4 := meanIf_mono (hmix S) hx (f := fun _ => 0) (g := f) fun a ha _ => (hf a ha).1
        have h5 := meanIf_mono (hmix S) hx (f := f) (g := fun _ => 1) fun a ha _ => (hf a ha).2
        rw [meanIf_const (hmix S) hx] at h4 h5
        exact ⟨h4, h5⟩
      have h4 : ∑ x ∈ t i, q i x * meanIf t (mix S) i x f =
          ∑ a ∈ Fintype.piFinset t, joint (mix (insert i S)) a * f a := by
        rw [← sum_meanIf t (mix (insert i S)) i f, h1]
        exact sum_congr rfl fun x _ => by rw [meanIf_blind, Function.update_self]
      have h5 : ∑ x ∈ t i, q' i x * meanIf t (mix S) i x f =
          ∑ a ∈ Fintype.piFinset t, joint (mix S) a * f a := by
        rw [← sum_meanIf t (mix S) i f, h2]
      rw [h4, h5] at h3
      rw [Finset.sum_insert hi]
      exact (abs_sub_le _ (∑ a ∈ Fintype.piFinset t, joint (mix S) a * f a) _).trans
        (add_le_add h3 ih)
  have h1 : mix univ = q := funext fun i => ite_eq_left (Finset.mem_univ i)
  rw [← h1]
  exact key univ

omit [DecidableEq A] in
/-- **A table that is off by at most `η`** changes the charge for not doing one's part of an
arrangement by at most `2 η`.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `Rb`, `A`, `t`, `i`, `x`: as in `meanIf_blind`
* `V`, `V'`: the two tables of risks, one number for each joint action (implicit)
* `η`, `h`, `hη`: how far they are apart at most
* `c`, `hc`: the arrangement; the part of this robot is on its menu
* `ht`: the menu of each robot; not empty where this is needed
* `hx`: the action of this robot, which is on its menu

The result is an inequality. -/
theorem chargeArranged_le_add {V V' : (Rb → A) → ℝ} {η : ℝ}
    (h : ∀ a ∈ Fintype.piFinset t, |V a - V' a| ≤ η) (hη : 0 ≤ η) {c : Rb → A}
    (ht : ∀ i, (t i).Nonempty) {i : Rb} (hc : c i ∈ t i) {x : A} (hx : x ∈ t i) :
    chargeArranged t V c i x ≤ chargeArranged t V' c i x + 2 * η := by
  have h0 := chargeArranged_nonneg V' t c i x
  have hne : (Fintype.piFinset t).toList ≠ [] := by
    obtain ⟨a, ha⟩ := Fintype.piFinset_nonempty.2 ht
    exact List.ne_nil_of_mem (Finset.mem_toList.2 ha)
  refine max_le (by linarith) (Responsibility.lmax_le _ hne fun a ha => ?_)
  have ha' := Finset.mem_toList.1 ha
  have hm : ∀ y ∈ t i, Function.update a i y ∈ Fintype.piFinset t := fun y hy =>
    Fintype.mem_piFinset.2 fun j => by
      by_cases hj : j = i
      · subst hj
        rwa [Function.update_self]
      · rw [Function.update_of_ne hj]
        exact Fintype.mem_piFinset.1 ha' j
  have h1 := (abs_le.1 (h _ (hm x hx))).2
  have h2 := (abs_le.1 (h _ (hm (c i) hc))).1
  have h3 := sub_le_chargeArranged V' ha' c i x
  linarith

omit [Fintype Rb] [DecidableEq Rb] [DecidableEq A] in
/-- **Several charges at once** for one soft choice: each of them costs on average at most the
budget divided by its strength, if some action is charged nothing.

* `A`: their actions (implicit)
* `J`: the names of the limits, one table of risks for each (implicit)
* `[Fintype J]`: finitely many limits
* `u`: the menu (implicit)
* `p`, `hp`, `h`: the law of the choice: a soft choice with this worth and these charges
* `w`: what each action is worth (implicit)
* `ch`, `hch`: what each limit charges for each action; not negative
* `b`, `hb`: the strengths of the limits; not negative
* `a`, `ha`, `h0`: an action of the menu for which nothing is charged
* `j`, `hj`: a limit that is switched on
* `U`, `hU`: how much more another action can be worth at most
* `n`, `hn`: a bound on the number of actions

The result is an inequality. -/
theorem soft_charges_le {J : Type} [Fintype J] {u : Finset A} {p w : A → ℝ} {ch : J → A → ℝ}
    {b : J → ℝ} (hp : p ∈ lawsOn u.toList) (h : ∀ x ∈ u, p x = Real.exp (w x - ∑ j, b j * ch j x) /
      ∑ y ∈ u, Real.exp (w y - ∑ j, b j * ch j y)) (hb : ∀ j, 0 ≤ b j)
    (hch : ∀ j, ∀ x ∈ u, 0 ≤ ch j x) {a : A} (ha : a ∈ u) (h0 : ∀ j, ch j a = 0) {j : J}
    (hj : 0 < b j) {U : ℝ} (hU : ∀ x ∈ u, w x - w a ≤ U) {n : ℕ} (hn : u.card ≤ n) :
    ∑ x ∈ u, p x * ch j x ≤ (U + Real.log n) / b j := by
  classical
  have hs' : ∀ x, w x - ∑ j', b j' * ch j' x =
      w x - ∑ j' ∈ univ.erase j, b j' * ch j' x - b j * ch j x := fun x => by
    rw [← Finset.add_sum_erase univ (fun j' => b j' * ch j' x) (mem_univ j)]
    ring
  refine soft_charge_le (w := fun x => w x - ∑ j' ∈ univ.erase j, b j' * ch j' x) hp hj
    (fun x hx => ?_) ha (h0 j) (fun x hx => ?_) hn
  · rw [h x hx, hs' x]
    exact congrArg _ (sum_congr rfl fun y _ => by rw [hs' y])
  · have h1 : 0 ≤ ∑ j' ∈ univ.erase j, b j' * ch j' x :=
      sum_nonneg fun j' _ => mul_nonneg (hb j') (hch j' x hx)
    have h2 : ∑ j' ∈ univ.erase j, b j' * ch j' a = 0 :=
      sum_eq_zero fun j' _ => by rw [h0, mul_zero]
    simp only [h2]
    linarith [hU x hx]

end Constrained

namespace Team

variable {H A Rb Act B Γ Θ ι : Type} {St : ι → Type} {T : Team H A Rb Act B Γ Θ ι St}
  [Fintype Rb] [DecidableEq Rb] [DecidableEq Act]

/-! ### Wrong forecasts -/

/-- **What the robots really do**, each on its own: the chances of its actions may depend on all
that has happened.

* `Rb`: the robots (implicit)
* `Act`: their actions (implicit)
* `ι`: the names of the models (implicit)
* `St`: the states of each model (implicit)
* `[Fintype Rb]`: finitely many robots
* `Q`: what the robots do, which may depend on the past; probabilities on their menus where this is
  needed

The result is the conduct of all robots together. -/
noncomputable def jointly (Q : List (Sit ι St) → Sit ι St → Rb → Act → ℝ) :
    Conduct ι St (Rb → Act) := fun past s => joint (Q past s)

variable {W : World ι St (Rb → Act)} {Q : List (Sit ι St) → Sit ι St → Rb → Act → ℝ}
  {p : Sit ι St → Rb → Act → ℝ} {E : Events ι St} {len k : Sit ι St → ℕ} {δ : ℝ}

omit [DecidableEq Act] in
/-- The joint actions are drawn with chances.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `T`, `hT`: the team; it is lawful where this is needed
* `Q`, `hQ`: what the robots do, which may depend on the past; probabilities on their menus where
  this is needed

The result says that the behaviour consists of probabilities on the menus. -/
theorem jointly_allowed (hT : T.Ok)
    (hQ : ∀ past s, T.hier.Moves s → Q past s ∈ lawsOf (T.menu s)) :
    T.hier.Allowed (jointly Q) := fun past s hs => hT.laws hs (hQ past s hs)

/-- **A wrong forecast of the other robots is a wrong model.** If the model misplaces at most the
chance `δ` after each joint action, and the forecast of robot `i` is off by at most `d i`, together
they misplace at most `δ + ∑ d i` in each step.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `T`, `hT`: the team; it is lawful where this is needed
* `W`, `δ`, `hW`: the world, and the chance that the robots' model misplaces at most in each step
* `Q`, `hQ`: what the robots do, which may depend on the past; probabilities on their menus where
  this is needed
* `p`, `hp`: what they expect of each other; probabilities on their menus
* `hS`: the laws of the team's hierarchy are laws of chances
* `d`, `hd0`, `hd`: how much chance the forecast misplaces at most for each robot; not negative

The result says how near the robots' forecast is to what happens. -/
theorem close_of_forecasts (hT : T.Ok) (hS : T.hier.Sound) (hW : W.Near T.hier δ)
    (hQ : ∀ past s, T.hier.Moves s → Q past s ∈ lawsOf (T.menu s))
    (hp : ∀ s, T.hier.Moves s → p s ∈ lawsOf (T.menu s)) {d : Rb → ℝ} (hd0 : ∀ i, 0 ≤ d i)
    (hd : ∀ past s, T.hier.Moves s → ∀ i, LawNear (T.menu s i) (Q past s i) (p s i) (d i)) :
    T.hier.Close (W.events T.hier (jointly Q)) (fun _ => together p) (δ + ∑ i, d i) := by
  refine hW.close (jointly_allowed hT hQ) hS (sum_nonneg fun i _ => hd0 i) fun past s hs g hg => ?_
  rw [hT.menu s hs] at hg ⊢
  exact joint_near (hQ past s hs) (hp s hs) (hd past s hs) hg

variable [Fintype H] {κ : ℕ} {ε : ℝ}
  {harm : (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → (Rb → Act → ℝ) → Rb → Act → ℝ}
  {r m : Rb → (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → ℝ} {U : Rb → ℝ} {n : Rb → ℕ} {i : Rb}

/-- **Harm, for a robot whose forecast of the others is only roughly right.** The chance of the harm
in the world is at most the least one by its model, plus its budgets, plus what it leaves to the
others by its forecast (`o` for each choice, 0 if it can always guard alone), plus the chance that
its model or its forecast errs.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `κ`, `ε`, `r`, `m`: the limits: the exponent and the floor in the measure of what the overseer can
  no longer prevent, and the references for long-term power and for the overseer (implicit)
* `T`, `hT`: the team; it is lawful where this is needed
* `p`, `hp`: what the robots expect of each other; probabilities on their menus
* `E`, `len`, `hE`: what really happens after each past, and how many steps are left at most
* `k`, `hk`: how many choices are left at most
* `δ`, `hδ0`, `hδ1`, `hc`: the chance that is misplaced at most in each step if the robots reckon
  with their model and with `p`; it lies between 0 and 1
* `[Fintype H]`: finitely many players
* `U`, `n`, `hU`: how much more another action can be worth to each robot at most, and a bound on
  the number of its actions
* `i`, `hv`, `hb`: the robot; it vouches for its limits in every situation with a choice, and no
  strength is negative
* `hS`: the laws of the team's hierarchy are laws of chances
* `hb0`: this limit is switched on
* `o`, `ho0`, `ho`: a bound on the harm that the others do in the robot's forecast; not negative
* `s`: the situation
* `past`: the situations before, the latest first

The result is an inequality. -/
theorem harm_forecast (hT : T.Ok) (hS : T.hier.Sound)
    (hp : ∀ s, T.hier.Moves s → p s ∈ lawsOf (T.menu s))
    (hv : ∀ s, T.hier.Moves s → T.Vouches κ ε T.harmNow r m U n p s i)
    (hb : NonnegStrengths (T.strengths i)) (hb0 : 0 < (T.strengths i).harm) (hU : 0 ≤ U i) {o : ℝ}
    (ho0 : 0 ≤ o)
    (ho : ∀ s, T.hier.Moves s → dueToOthers (T.menu s) (T.table i s) (p s) i ≤ o)
    (hE : T.hier.Runs E len) (hk : T.hier.Counts E k) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hc : T.hier.Close E (fun _ => together p) δ) (s : Sit ι St) (past : List (Sit ι St)) :
    (T.robot i).harmIn E len s past ≤ (T.robot i).leastHarm s +
      k s * (T.budget U n i / (T.strengths i).harm + o) + (1 - (1 - δ) ^ len s) := by
  have hD := hT.robot i
  have h1 := OpenHier.endIn_le_choices hS (fun _ s hs => hT.laws hs (hp s hs)) hE hk hδ0 hδ1 hc
    (f := (T.robot i).leastHarm) (e := (T.robot i).harmEnd) (D := 1)
    (C := T.budget U n i / (T.strengths i).harm + o) (HierProposal.leastHarm_range hD hS)
    (fun _ hs => (HierProposal.leastHarm_ended hs).ge)
    (add_nonneg (div_nonneg (budget_nonneg hb.alpha hU n) hb0.le) ho0)
    (fun _ _ hμ => (HierProposal.leastHarm_hand hD hμ).ge)
    (fun _ s hs => ((hv s hs).harmNow hT hp hs hb hb0).trans
      (add_le_add_right (add_le_add_right (ho s hs) _) _)) s past
  rwa [one_mul] at h1

/-- **Long-term power, for a robot whose forecast of the others is only roughly right**: the level
by its model and its forecast falls on average by at most its budgets and the errors of the steps,
if it lies between `lo` and `lo + R`.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `κ`, `ε`, `harm`, `r`, `m`: the limits: the exponent and the floor in the measure of what the
  overseer can no longer prevent, the way to count the contribution to the harm, the references for
  long-term power and for the overseer (implicit)
* `T`, `hT`: the team; it is lawful where this is needed
* `p`, `hp`: what the robots expect of each other; probabilities on their menus
* `E`, `len`, `hE`: what really happens after each past, and how many steps are left at most
* `k`, `hk`: how many choices are left at most
* `δ`, `hδ0`, `hδ1`, `hc`: the chance that is misplaced at most in each step if the robots reckon
  with their model and with `p`; it lies between 0 and 1
* `U`, `n`, `hU`: how much more another action can be worth to each robot at most, and a bound on
  the number of its actions
* `i`, `hv`, `hb`: the robot; it vouches for its limits in every situation with a choice, and no
  strength is negative
* `hS`: the laws of the team's hierarchy are laws of chances
* `hη`: the exponent of the levels of long-term power is positive
* `hρ`: the way to count the contribution to the harm; it is not negative
* `β`, `hβ0`, `hβ`: a lower bound on the strength of the limit, which is positive
* `hr`: the references for long-term power, one for each robot; that of this robot is at least the
  present level
* `lo`, `R`, `hL`: long-term power lies between `lo` and `lo + R`
* `s`: the situation
* `past`: the situations before, the latest first

The result is an inequality. -/
theorem power_forecast [Nonempty H] (hT : T.Ok) (hS : T.hier.Sound) (hη : 0 < T.hier.par.η)
    (hp : ∀ s, T.hier.Moves s → p s ∈ lawsOf (T.menu s))
    (hv : ∀ s, T.hier.Moves s → T.Vouches κ ε harm r m U n p s i)
    (hb : NonnegStrengths (T.strengths i)) (hU : 0 ≤ U i)
    (hρ : ∀ s, T.hier.Moves s → ∀ x ∈ T.menu s i, 0 ≤ harm (together p) s (p s) i x) {β : ℝ}
    (hβ0 : 0 < β) (hβ : ∀ x, β ≤ (T.strengths i).power x)
    (hr : ∀ s, T.hier.Moves s → T.hier.L (together p) s ≤ r i (together p) s)
    (hE : T.hier.Runs E len) (hk : T.hier.Counts E k) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hc : T.hier.Close E (fun _ => together p) δ) {lo R : ℝ}
    (hL : ∀ s, lo ≤ T.hier.L (together p) s ∧ T.hier.L (together p) s ≤ lo + R) (s : Sit ι St)
    (past : List (Sit ι St)) :
    T.hier.L (together p) s ≤ T.hier.endIn E len (T.hier.L (together p)) s past +
      k s * (T.budget U n i / β) + R * (1 - (1 - δ) ^ len s) := by
  have hP : T.hier.Laws (together p) := fun s hs => hT.laws hs (hp s hs)
  exact OpenHier.le_endIn_choices hS (fun _ s hs => hP s hs) hE hk hδ0 hδ1 hc
    (e := T.hier.L (together p)) hL (fun _ _ => le_rfl)
    (div_nonneg (budget_nonneg hb.alpha hU n) hβ0.le)
    (fun s μ hμ => OpenHier.L_hand_le hT.hier hS hη hP s μ hμ)
    (fun _ s hs => (hv s hs).power hT hS hη hp hs hb (hρ s hs) hβ0 (hβ _) (hr s hs)) s past

/-- **Control, for a robot whose forecast of the others is only roughly right**: what the overseer
can no longer prevent, by its model and its forecast, rises on average by at most its budgets and
the errors of the steps, times the length of the interval that the floor of the capabilities allows.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `κ`, `ε`, `harm`, `r`, `m`: the limits: the exponent and the floor in the measure of what the
  overseer can no longer prevent, the way to count the contribution to the harm, the references for
  long-term power and for the overseer (implicit)
* `T`, `hT`: the team; it is lawful where this is needed
* `p`, `hp`: what the robots expect of each other; probabilities on their menus
* `E`, `len`, `hE`: what really happens after each past, and how many steps are left at most
* `k`, `hk`: how many choices are left at most
* `δ`, `hδ0`, `hδ1`, `hc`: the chance that is misplaced at most in each step if the robots reckon
  with their model and with `p`; it lies between 0 and 1
* `[Fintype H]`: finitely many players
* `U`, `n`, `hU`: how much more another action can be worth to each robot at most, and a bound on
  the number of its actions
* `i`, `hv`, `hb`: the robot; it vouches for its limits in every situation with a choice, and no
  strength is negative
* `hS`: the laws of the team's hierarchy are laws of chances
* `hε`: the exponent and the floor in the measure of what an overseer can no longer prevent; the
  floor is positive where this is needed
* `hb0`: this limit is switched on
* `hρ`: the way to count the contribution to the harm; it is not negative
* `hm`: the references for the overseers, one for each robot; that of this robot is at most the
  present value
* `hh`: where a model is entered or left, what the overseer can no longer prevent does not grow in
  the mean
* `s`: the situation
* `past`: the situations before, the latest first

The result is an inequality. -/
theorem steer_forecast (hT : T.Ok) (hS : T.hier.Sound) (hε : 0 < ε)
    (hp : ∀ s, T.hier.Moves s → p s ∈ lawsOf (T.menu s))
    (hv : ∀ s, T.hier.Moves s → T.Vouches κ ε harm r m U n p s i)
    (hb : NonnegStrengths (T.strengths i)) (hb0 : 0 < (T.strengths i).steer) (hU : 0 ≤ U i)
    (hρ : ∀ s, T.hier.Moves s → ∀ x ∈ T.menu s i, 0 ≤ harm (together p) s (p s) i x)
    (hm : ∀ s, T.hier.Moves s → m i (together p) s ≤ (T.robot i).unprevented κ ε (together p) s)
    (hE : T.hier.Runs E len) (hk : T.hier.Counts E k) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hc : T.hier.Close E (fun _ => together p) δ)
    (hh : ∀ s μ, T.hier.base.hand s = some μ →
      Meas.expect μ ((T.robot i).unprevented κ ε (together p)) ≤
        (T.robot i).unprevented κ ε (together p) s) (s : Sit ι St) (past : List (Sit ι St)) :
    T.hier.endIn E len ((T.robot i).unprevented κ ε (together p)) s past ≤
      (T.robot i).unprevented κ ε (together p) s +
        k s * (T.budget U n i / (T.strengths i).steer) +
          (T.robot i).cells.length * ε⁻¹ ^ κ * (1 - (1 - δ) ^ len s) :=
  HierProposal.unprevented_world (D := T.robot i) hS hε (fun _ s hs => hT.laws hs (hp s hs)) hE hk
    hδ0 hδ1 hc (div_nonneg (budget_nonneg hb.alpha hU n) hb0.le) hh
    (fun _ s hs => (hv s hs).steer hT hp hs hb (hρ s hs) hb0 (hm s hs)) s past

end Team

/-! ### Different models and an arrangement -/

namespace Team

variable {H A Rb Act B Γ Θ ι J : Type} {St : ι → Type} {T : Team H A Rb Act B Γ Θ ι St}
  [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] [Fintype J]
  {M : Rb → OpenHier H A (Rb → Act) ι St} {c : Sit ι St → Rb → Act} {f : Rb → J → Sit ι St → ℝ}
  {b : Rb → J → ℝ} {w : Sit ι St → Rb → Act → ℝ} {p : Sit ι St → Rb → Act → ℝ}

/-- **What a robot is charged by its own model** for doing `x` in place of its part of the
arrangement `c`: how much this can raise the table `f`, whatever the others do.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `T`: the team; it is lawful where this is needed
* `M`: the model of each robot; they are lawful where this is needed
* `c`: the arrangement: what each robot is to do in each situation; it is on the menus where this is
  needed
* `f`: the table: a number for each situation
* `s`: the situation
* `i`, `x`: the robot and its action

The result is a real. -/
noncomputable def chargeBy (T : Team H A Rb Act B Γ Θ ι St) (M : Rb → OpenHier H A (Rb → Act) ι St)
    (c : Sit ι St → Rb → Act) (f : Sit ι St → ℝ) (s : Sit ι St) (i : Rb) (x : Act) : ℝ :=
  chargeArranged (T.menu s) ((M i).after f s) (c s) i x

/-- **Careful robots with different models**: each robot `i` chooses softly by a score `w` minus
charges, which it computes by its own model `M i` from its own versions `f i j` of the tables.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `J`: the names of the limits, one table of risks for each (implicit)
* `[Fintype J]`: finitely many limits
* `T`: the team; it is lawful where this is needed
* `M`: the model of each robot; they are lawful where this is needed
* `c`: the arrangement: what each robot is to do in each situation; it is on the menus where this is
  needed
* `f`: the tables that each robot respects, one for each limit
* `b`: the strength of each limit for each robot; not negative where this is needed
* `w`: what each action is worth to each robot
* `p`: a behaviour that respects the arrangement with these tables and strengths

The result is a proposition. -/
def CarefulBy (T : Team H A Rb Act B Γ Θ ι St) (M : Rb → OpenHier H A (Rb → Act) ι St)
    (c : Sit ι St → Rb → Act) (f : Rb → J → Sit ι St → ℝ) (b : Rb → J → ℝ)
    (w : Sit ι St → Rb → Act → ℝ) (p : Sit ι St → Rb → Act → ℝ) : Prop :=
  ∀ s, T.hier.Moves s → p s ∈ lawsOf (T.menu s) ∧ ∀ i, ∀ x ∈ T.menu s i,
    p s i x = Real.exp (w s i x - ∑ j, b i j * T.chargeBy M c (f i j) s i x) /
      ∑ y ∈ T.menu s i, Real.exp (w s i y - ∑ j, b i j * T.chargeBy M c (f i j) s i y)

omit [DecidableEq Act] in
/-- With one model and one version of each table this is the rule for careful robots.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `J`, `T`, `[Fintype J]`, `c`, `b`, `w`, `p`: as in `CarefulBy`
* `f`: the common tables, one for each limit (implicit)

The result is an equivalence. -/
theorem carefulBy_same {f : J → Sit ι St → ℝ} :
    T.CarefulBy (fun _ => T.hier) c (fun _ => f) b w p ↔ T.Careful c f b w p := Iff.rfl

omit [DecidableEq Act] in
/-- **The charges by a robot's own model** cost on average at most its budget divided by the
strength of the limit.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `J`, `T`, `[Fintype J]`, `M`, `c`, `f`, `b`, `w`, `p`: as in `CarefulBy`
* `hT`: the team; it is lawful where this is needed
* `h`: a behaviour that respects the arrangement with these tables and strengths
* `hb`: the strength of each limit for each robot; not negative where this is needed
* `i`: the robot (implicit)
* `j`, `hj`: a limit that is switched on for the robots
* `s`: the situation (implicit)
* `hs`: a choice is due in it
* `hc`: the arrangement: what each robot is to do in each situation; it is on the menus where this
  is needed
* `U`, `hU`: how much more than its part of the arrangement another action can be worth to it at
  most
* `n`, `hn`: a bound on the number of its actions

The result is an inequality. -/
theorem CarefulBy.mean_charge_le (hT : T.Ok) (h : T.CarefulBy M c f b w p) (hb : ∀ i j, 0 ≤ b i j)
    {i : Rb} {j : J} (hj : 0 < b i j) {s : Sit ι St} (hs : T.hier.Moves s)
    (hc : c s i ∈ T.menu s i) {U : ℝ} (hU : ∀ x ∈ T.menu s i, w s i x - w s i (c s i) ≤ U)
    {n : ℕ} (hn : (T.menu s i).card ≤ n) :
    ∑ x ∈ T.menu s i, p s i x * T.chargeBy M c (f i j) s i x ≤ (U + Real.log n) / b i j :=
  soft_charges_le (ch := fun j => T.chargeBy M c (f i j) s i) ((h s hs).1 i) ((h s hs).2 i) (hb i)
    (fun _ _ _ => chargeArranged_nonneg _ _ _ _ _) hc
    (fun _ => chargeArranged_self _ (fun i => hT.menu_nonempty hs i) (c s) i) hj hU hn

omit [DecidableEq Act] in
/-- **Exactly one behaviour**: careful robots with different models need no forecast of each other,
so their behaviour is determined, if the rest of the scores reads later choices only.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `J`, `T`, `[Fintype J]`, `M`, `c`, `f`, `b`: as in `CarefulBy`
* `hT`: the team; it is lawful where this is needed
* `w`, `hw`: what each action is worth to each robot; this may depend on what all robots do
  together, but only at later situations

The result says that one exists and that all others agree with it where the robots choose. -/
theorem carefulBy_exactly_one (hT : T.Ok) (M : Rb → OpenHier H A (Rb → Act) ι St)
    (c : Sit ι St → Rb → Act) (f : Rb → J → Sit ι St → ℝ) (b : Rb → J → ℝ)
    {w : (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → Rb → Act → ℝ}
    (hw : ∀ P P', T.hier.Laws P → T.hier.Laws P' → ∀ s, T.hier.Moves s →
      (∀ s', T.hier.Moves s' → T.hier.base.rank s' < T.hier.base.rank s → P s' = P' s') →
        ∀ i, ∀ x ∈ T.menu s i, w P s i x = w P' s i x) :
    ∃ p, T.CarefulBy M c f b (w (together p)) p ∧
      ∀ p', T.CarefulBy M c f b (w (together p')) p' → ∀ s, T.hier.Moves s → p' s = p s := by
  let R : TeamRule (Sit ι St) Rb Act :=
    { rank := T.hier.base.rank
      moves := T.hier.Moves
      menu := T.menu
      score := fun P s _ i x => w P s i x - ∑ j, b i j * T.chargeBy M c (f i j) s i x }
  have laws : ∀ P, R.whole.Laws P → T.hier.Laws P := fun P hP s hs => by
    rw [hT.menu s hs]
    exact hP s hs
  have hR : R.Ok := ⟨fun s hs i => hT.menu_nonempty hs i, fun P P' hP hP' s hs hl _ _ i x hx =>
    congrArg (· - _) (hw P P' (laws P hP) (laws P' hP') s hs hl i x hx),
    fun _ _ _ _ _ _ _ => continuousOn_const⟩
  exact TeamRule.exactly_one_of_blind hR fun _ _ _ _ _ _ => rfl

variable {W : World ι St (Rb → Act)} {len k : Sit ι St → ℕ}

/-- **Careful robots with different models, in the world.** Let `F` be a reference, and let the
values of robot `i`'s own version of the table after each joint action be off by at most `η i m`
from the mean of `F` in the world, with `m` steps left. If the arrangement raises `F` by at most `ρ`
in each step, `F` ends in the world at most at its present value, plus the budgets of all robots for
each choice, plus `2 ∑ η i m + ρ` for each step.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `J`: the names of the limits, one table of risks for each (implicit)
* `T`, `hT`: the team; it is lawful where this is needed
* `[Fintype J]`: finitely many limits
* `M`: the model of each robot; they are lawful where this is needed (implicit)
* `c`, `hc`: the arrangement: what each robot is to do in each situation; it is on the menus where
  this is needed
* `f`: the tables that each robot respects, one for each limit (implicit)
* `b`, `hb`: the strength of each limit for each robot; not negative where this is needed
* `w`: what each action is worth to each robot (implicit)
* `p`, `h`: a behaviour that respects the arrangement with these tables and strengths
* `W`, `hW`: the world; it consists of laws of chances, or is near the model, where this is needed
* `len`: how many steps are left at most (implicit)
* `k`, `hk`: how many choices are left at most
* `j`, `hj`: a limit that is switched on for the robots
* `F`, `e`, `h0`: the number that is followed through the play, and the one at its end, which is not
  greater there
* `η`, `hη`, `h3`: how far each robot's table after a joint action is from this number, from the
  steps that are left; not negative
* `ρ`, `hρ`, `h1`, `h2`: how much this number rises at most in a step of the world if nobody leaves
  the arrangement; not negative
* `U`, `hU0`, `hU`: how much more than its part of the arrangement another action can be worth to
  each robot at most; not negative
* `n`, `hn`: a bound on the number of actions of each robot
* `s`: the situation
* `past`: the situations before, the latest first

The result is an inequality. -/
theorem carefulBy_le (hT : T.Ok) (hW : W.Runs T.hier len) (h : T.CarefulBy M c f b w p)
    (hb : ∀ i j, 0 ≤ b i j) {j : J} (hj : ∀ i, 0 < b i j)
    (hc : ∀ s, T.hier.Moves s → ∀ i, c s i ∈ T.menu s i) {F e : Sit ι St → ℝ}
    (h0 : ∀ s, T.hier.ended s = true → e s ≤ F s) {η : Rb → ℕ → ℝ} (hη : ∀ i m, 0 ≤ η i m) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (h1 : ∀ past s μ, T.hier.base.hand s = some μ →
      Meas.expect (W.hand past s) F ≤ F s + ρ)
    (h2 : ∀ past s, T.hier.Moves s → Meas.expect (W.move past s (c s)) F ≤ F s + ρ)
    (h3 : ∀ past s, T.hier.Moves s → ∀ i, ∀ a ∈ Fintype.piFinset (T.menu s),
      |Meas.expect (W.move past s a) F - (M i).after (f i j) s a| ≤ η i (len s))
    {U : Rb → ℝ} (hU0 : ∀ i, 0 ≤ U i)
    (hU : ∀ s, T.hier.Moves s → ∀ i, ∀ x ∈ T.menu s i, w s i x - w s i (c s i) ≤ U i)
    {n : Rb → ℕ} (hn : ∀ s, T.hier.Moves s → ∀ i, (T.menu s i).card ≤ n i)
    (hk : T.hier.Counts (W.events T.hier fun _ => together p) k) (s : Sit ι St)
    (past : List (Sit ι St)) :
    T.hier.endIn (W.events T.hier fun _ => together p) len e s past ≤
      F s + k s * ∑ i, (U i + Real.log (n i)) / b i j +
        ∑ m ∈ range (len s), (2 * ∑ i, η i (m + 1) + ρ) := by
  have hC : 0 ≤ ∑ i, (U i + Real.log (n i)) / b i j := sum_nonneg fun i _ =>
    div_nonneg (add_nonneg (hU0 i) (Real.log_natCast_nonneg _)) (hj i).le
  have herr : ∀ m, 0 ≤ 2 * ∑ i, η i m + ρ := fun m =>
    add_nonneg (mul_nonneg zero_le_two (sum_nonneg fun i _ => hη i m)) hρ
  have hq : T.hier.Allowed fun _ => together p := fun _ s hs => hT.laws hs (h s hs).1
  have hE := hW.events hq
  refine (OpenHier.endIn_le_of hE (f := F)
    (c := fun s => T.hier.choiceCost (∑ i, (U i + Real.log (n i)) / b i j) s +
      (2 * ∑ i, η i (len s) + ρ))
    (B := fun s => k s * ∑ i, (U i + Real.log (n i)) / b i j +
      ∑ m ∈ range (len s), (2 * ∑ i, η i (m + 1) + ρ)) h0
    (fun s => add_nonneg (mul_nonneg (Nat.cast_nonneg _) hC) (sum_nonneg fun m _ => herr _))
    (fun past s hs s' hs' => ?_) (fun past s hs => ?_) s past).trans_eq (add_assoc _ _ _).symm
  · have h4 := hk.enough hC past hs s' hs'
    have h5 := hE.shorter past s hs s' hs'
    obtain ⟨l, hl⟩ : ∃ l, len s = l + 1 := ⟨len s - 1, by omega⟩
    have h6 : ∑ m ∈ range (len s'), (2 * ∑ i, η i (m + 1) + ρ) ≤
        ∑ m ∈ range l, (2 * ∑ i, η i (m + 1) + ρ) :=
      sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega)) fun m _ _ => herr _
    show _ + _ + (_ + _) ≤ _ + _
    rw [hl, sum_range_succ]
    linarith
  · obtain ⟨μ, hμ⟩ | hm := OpenHier.hand_or_moves hs
    · rw [World.events_hand W _ past hμ, OpenHier.choiceCost, hμ]
      simp only [Option.isNone_some, Bool.false_eq_true, ite_false]
      linarith [h1 past s μ hμ, mul_nonneg zero_le_two (sum_nonneg fun i (_ : i ∈ univ) =>
        hη i (len s))]
    · have hps := (h s hm).1
      have h4 := mean_le_arranged (fun a => Meas.expect (W.move past s a) F) hps
        (Fintype.mem_piFinset.2 (hc s hm))
      have h5 : ∀ i, ∑ x ∈ T.menu s i, p s i x * chargeArranged (T.menu s)
          (fun a => Meas.expect (W.move past s a) F) (c s) i x ≤
            (U i + Real.log (n i)) / b i j + 2 * η i (len s) := fun i => by
        have h6 : ∀ x ∈ T.menu s i, p s i x * chargeArranged (T.menu s)
            (fun a => Meas.expect (W.move past s a) F) (c s) i x ≤
              p s i x * T.chargeBy M c (f i j) s i x + p s i x * (2 * η i (len s)) := fun x hx => by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (chargeArranged_le_add (h3 past s hm i) (hη i _)
            (fun i => hT.menu_nonempty hm i) (hc s hm i) hx) ((hps i).1 x)
        refine (sum_le_sum h6).trans ?_
        rw [sum_add_distrib, ← Finset.sum_mul, lawsOf_sum hps i, one_mul]
        exact add_le_add_left
          (h.mean_charge_le hT hb (hj i) hm (hc s hm i) (hU s hm i) (hn s hm i)) _
      have h7 := sum_le_sum fun i (_ : i ∈ univ) => h5 i
      rw [sum_add_distrib, ← mul_sum] at h7
      rw [World.expect_move W _ past hm, OpenHier.choiceCost, hm.1, hT.menu s hm]
      simp only [Option.isNone_none, ite_true]
      have h8 : meanAct (Fintype.piFinset (T.menu s)) (together p s)
          (fun a => Meas.expect (W.move past s a) F) =
            ∑ a ∈ Fintype.piFinset (T.menu s), joint (p s) a *
              Meas.expect (W.move past s a) F := rfl
      rw [h8]
      linarith [h2 past s hm]

/-! ### Tables of risks -/

/-- **The table of risks by a model**: the chance of the harm, or the mean of another number `e` at
the end, if all robots keep to the arrangement `c`, by the hierarchy `N`.

* `H`, `A`, `Rb`, `Act`, `ι`, `St`: the players, their actions, the robots, their actions, the names
  of the models, the states of each model (implicit)
* `[Fintype Rb]`: finitely many robots
* `[DecidableEq Act]`: equality of actions is decided
* `N`: the hierarchy by which it is computed
* `c`: the arrangement: what each robot is to do in each situation; it is on the menus where this is
  needed
* `e`: the number at the end of the play; between 0 and 1 where this is needed

The result is a real. -/
noncomputable def riskBy (N : OpenHier H A (Rb → Act) ι St) (c : Sit ι St → Rb → Act)
    (e : Sit ι St → ℝ) : Sit ι St → ℝ := N.endMean e (arranged c)

variable {N : OpenHier H A (Rb → Act) ι St} {e : Sit ι St → ℝ}

omit [Fintype J] in
/-- The mean over an arranged action is the value at this action.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`, `Act`, `ι`, `St`, `c`, `s`: as in `chargeBy`
* `t`: the menu of each robot (implicit)
* `hc`: the arrangement: what each robot is to do in each situation; it is on the menus where this
  is needed
* `g`: the number for each joint action

The result is an equation. -/
theorem meanAct_arranged {t : Rb → Finset Act} {s : Sit ι St} (hc : ∀ i, c s i ∈ t i)
    (g : (Rb → Act) → ℝ) : meanAct (Fintype.piFinset t) (arranged c s) g = g (c s) := by
  unfold meanAct arranged
  rw [Finset.sum_eq_single_of_mem _ (Fintype.mem_piFinset.2 hc) fun a _ ha => by
    rw [joint_sure, ite_eq_right fun h => ha (funext h), zero_mul]]
  rw [joint_sure, ite_eq_left fun _ => rfl, one_mul]

omit [Fintype J] [DecidableEq Rb] in
/-- At the end the risk is the number there.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `[Fintype Rb]`, `[DecidableEq Act]`, `c`, `e`, `s`: as in `carefulBy_le`
* `N`, `hf`: the hierarchy by which the table is computed; it is lawful, with laws of chances, and
  has the frame of the team's hierarchy, where this is needed
* `h`: the play is over

The result is an equation. -/
theorem riskBy_ended (hf : SameFrame T.hier N) {s : Sit ι St} (h : T.hier.ended s = true) :
    riskBy N c e s = e s := by
  unfold riskBy OpenHier.endMean
  exact OpenHier.back_edge e _ (arranged c) ((hf.hand_none s).1 (OpenHier.ended_iff.1 h).1)
    ((hf.atEdge s).trans (OpenHier.ended_iff.1 h).2)

omit [Fintype J] [DecidableEq Rb] in
/-- Where a model is entered or left the risk is the mean of the next one.

* `H`, `A`, `Rb`, `Act`, `ι`, `St`: the players, their actions, the robots, their actions, the names
  of the models, the states of each model (implicit)
* `[Fintype Rb]`, `[DecidableEq Act]`, `c`, `e`, `s`: as in `carefulBy_le`
* `N`, `hN`: the hierarchy by which the table is computed; it is lawful, with laws of chances, and
  has the frame of the team's hierarchy, where this is needed
* `μ`, `hμ`: the law of the next situation, as a model is entered or left here

The result is an equation. -/
theorem riskBy_hand (hN : N.Ok) {s : Sit ι St} {μ : Meas ℝ (Sit ι St)}
    (hμ : N.base.hand s = some μ) : riskBy N c e s = Meas.expect μ (riskBy N c e) := by
  unfold riskBy OpenHier.endMean
  exact OpenHier.back_hand hN e _ (arranged c) hμ

omit [Fintype J] in
/-- Where the robots choose the risk is the mean after the arranged action.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `T`, `c`, `e`, `hT`, `s`: as in `carefulBy_le`
* `N`, `hN`, `hf`: the hierarchy by which the table is computed; it is lawful, with laws of chances,
  and has the frame of the team's hierarchy, where this is needed
* `hs`: a choice is due in it
* `hc`: the arrangement: what each robot is to do in each situation; it is on the menus where this
  is needed

The result is an equation. -/
theorem riskBy_move (hT : T.Ok) (hN : N.Ok) (hf : SameFrame T.hier N) {s : Sit ι St}
    (hs : T.hier.Moves s) (hc : ∀ i, c s i ∈ T.menu s i) :
    riskBy N c e s = N.after (riskBy N c e) s (c s) := by
  have hs' : N.Moves s := ⟨(hf.hand_none s).1 hs.1, (hf.atEdge s).trans hs.2⟩
  have h1 : riskBy N c e s = _ := OpenHier.endMean_move hN e (arranged c) hs'
  rw [h1, hf.menuAt s, hT.menu s hs, meanAct_arranged hc]
  rfl

omit [Fintype J] in
/-- The risk is a chance if the number at the end is one.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `T`, `c`, `e`, `hT`, `hc`, `s`: as in `carefulBy_le`
* `N`, `hN`, `hS`, `hf`: the hierarchy by which the table is computed; it is lawful, with laws of
  chances, and has the frame of the team's hierarchy, where this is needed
* `he`: the number at the end of the play; between 0 and 1 where this is needed

The result has two parts. -/
theorem riskBy_range (hT : T.Ok) (hN : N.Ok) (hS : N.Sound) (hf : SameFrame T.hier N)
    (hc : ∀ s, T.hier.Moves s → ∀ i, c s i ∈ T.menu s i) (he : ∀ s, 0 ≤ e s ∧ e s ≤ 1)
    (s : Sit ι St) : 0 ≤ riskBy N c e s ∧ riskBy N c e s ≤ 1 := by
  refine OpenHier.hier_induction hN (T := fun s => 0 ≤ riskBy N c e s ∧ riskBy N c e s ≤ 1)
    (fun s μ hμ ih => ?_) (fun s h1 h2 => ?_) (fun s hs ih => ?_) s
  · have hp := hS.handed s μ hμ
    have h1 := Meas.expect_mono hp.1 (f := fun _ => 0) (g := riskBy N c e) fun s' hs' =>
      (ih s' hs').1
    have h2 := Meas.expect_mono hp.1 (f := riskBy N c e) (g := fun _ => 1) fun s' hs' =>
      (ih s' hs').2
    rw [compound_expect_const, hp.2, mul_one] at h1 h2
    rw [riskBy_hand hN hμ]
    exact ⟨h1, h2⟩
  · rw [riskBy_ended hf (OpenHier.ended_iff.2 ⟨(hf.hand_none s).2 h1, (hf.atEdge s).symm.trans h2⟩)]
    exact he s
  · have hs' : T.hier.Moves s := ⟨(hf.hand_none s).2 hs.1, (hf.atEdge s).symm.trans hs.2⟩
    have ha : c s ∈ N.base.menuAt s := by
      rw [hf.menuAt s, hT.menu s hs']
      exact Fintype.mem_piFinset.2 (hc s hs')
    have h3 : ∀ ix up, s = ix :: up → ∀ m ∈ ((N.base.model ix.1).moveLawOf ix.2 (c s)).support,
        0 ≤ riskBy N c e ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) ∧
          riskBy N c e ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) ≤ 1 := fun ix up hsu m hm => by
      subst hsu
      exact ih _ (hN.act ix.1 ix.2 up hs.1 hs.2 _ ha m hm)
    have h4 := OpenHier.after_mono hS hs ha (f := fun _ => 0) (g := riskBy N c e)
      fun ix up hsu m hm => (h3 ix up hsu m hm).1
    have h5 := OpenHier.after_mono hS hs ha (f := riskBy N c e) (g := fun _ => 1)
      fun ix up hsu m hm => (h3 ix up hsu m hm).2
    rw [OpenHier.after_const hS hs ha] at h4 h5
    rw [riskBy_move hT hN hf hs' (hc s hs')]
    exact ⟨h4, h5⟩

omit [Fintype J] in
/-- **The error of a table of risks in one step**: if the world is within `δ` of the model, a step
from a situation, by the arranged action where the robots choose, changes the risk by at most `δ` on
average.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `T`, `c`, `W`, `e`, `hT`, `hc`, `past`, `s`: as in `carefulBy_le`
* `N`, `hN`, `hS`, `hf`: the hierarchy by which the table is computed; it is lawful, with laws of
  chances, and has the frame of the team's hierarchy, where this is needed
* `he`: the number at the end of the play; between 0 and 1 where this is needed
* `δ`: the chance that it misplaces at most in each step (implicit)
* `hW`: the world; it consists of laws of chances, or is near the model, where this is needed

The result has two parts. -/
theorem riskBy_step (hT : T.Ok) (hN : N.Ok) (hS : N.Sound) (hf : SameFrame T.hier N)
    (hc : ∀ s, T.hier.Moves s → ∀ i, c s i ∈ T.menu s i) (he : ∀ s, 0 ≤ e s ∧ e s ≤ 1) {δ : ℝ}
    (hW : W.Near N δ) (past : List (Sit ι St)) (s : Sit ι St) :
    (∀ μ, T.hier.base.hand s = some μ →
      |Meas.expect (W.hand past s) (riskBy N c e) - riskBy N c e s| ≤ δ) ∧
        (T.hier.Moves s →
          |Meas.expect (W.move past s (c s)) (riskBy N c e) - riskBy N c e s| ≤ δ) := by
  have hr := riskBy_range hT hN hS hf hc he
  refine ⟨fun μ hμ => ?_, fun hs => ?_⟩
  · obtain ⟨μ', hμ'⟩ : ∃ μ', N.base.hand s = some μ' := by
      cases h1 : N.base.hand s with
      | some μ' => exact ⟨μ', rfl⟩
      | none => rw [(hf.hand_none s).2 h1] at hμ; exact absurd hμ (by simp)
    rw [riskBy_hand hN hμ']
    exact hW.hand past s μ' hμ' _ hr
  · have hs' : N.Moves s := ⟨(hf.hand_none s).1 hs.1, (hf.atEdge s).trans hs.2⟩
    have ha : c s ∈ N.base.menuAt s := by
      rw [hf.menuAt s, hT.menu s hs]
      exact Fintype.mem_piFinset.2 (hc s hs)
    rw [riskBy_move hT hN hf hs (hc s hs)]
    exact hW.move past s hs' _ ha _ hr

/-- Two means under a law of chances differ by at most as much as the functions do.

* `α`: the possible results (implicit)
* `μ`, `hμ`: a law of chances
* `f`, `g`, `K`, `h`: two numbers for each result, which differ by at most `K` where the law has
  weight

The result is an inequality. -/
theorem abs_expect_sub_le {α : Type} {μ : Meas ℝ α} (hμ : Meas.IsProb μ) {f g : α → ℝ} {K : ℝ}
    (h : ∀ a ∈ μ.support, |f a - g a| ≤ K) : |Meas.expect μ f - Meas.expect μ g| ≤ K := by
  have h1 := Meas.expect_mono hμ.1 (f := f) (g := fun a => g a + K) fun a ha => by
    linarith [(abs_le.1 (h a ha)).2]
  have h2 := Meas.expect_mono hμ.1 (f := g) (g := fun a => f a + K) fun a ha => by
    linarith [(abs_le.1 (h a ha)).1]
  rw [Meas.expect_add_fun, compound_expect_const, hμ.2, mul_one] at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable {d : Rb → ℝ}

omit [Fintype J] in
/-- **The tables of two robots differ by at most the errors of both models in each step that is
left.**

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `T`, `hT`: the team; it is lawful where this is needed
* `M`, `hM`: the model of each robot; they are lawful where this is needed
* `c`, `hc`: the arrangement: what each robot is to do in each situation; it is on the menus where
  this is needed
* `W`, `hW`: the world; it consists of laws of chances, or is near the model, where this is needed
* `len`: how many steps are left at most (implicit)
* `e`, `he`: the number at the end of the play; between 0 and 1 where this is needed
* `d`, `hd0`, `hd`: the chance that each robot's model misplaces at most in each step; not negative
* `hS`: the laws of the robots' models are laws of chances
* `hf`: the models of the robots have the frame of the team's hierarchy
* `i`, `j`: two robots
* `s`: the situation

The result is an inequality. -/
theorem riskBy_diff (hT : T.Ok) (hM : ∀ i, (M i).Ok) (hS : ∀ i, (M i).Sound)
    (hf : ∀ i, SameFrame T.hier (M i)) (hc : ∀ s, T.hier.Moves s → ∀ i, c s i ∈ T.menu s i)
    (he : ∀ s, 0 ≤ e s ∧ e s ≤ 1) (hW : W.Runs T.hier len) (hd0 : ∀ i, 0 ≤ d i)
    (hd : ∀ i, W.Near (M i) (d i)) (i j : Rb) (s : Sit ι St) :
    |riskBy (M i) c e s - riskBy (M j) c e s| ≤ len s * (d i + d j) := by
  induction hk : len s using Nat.strong_induction_on generalizing s with
  | _ m ih =>
    have key : ∀ μ : Meas ℝ (Sit ι St), Meas.IsProb μ → (∀ s' ∈ μ.support, len s' < len s) →
        |Meas.expect μ (riskBy (M i) c e) - riskBy (M i) c e s| ≤ d i →
          |Meas.expect μ (riskBy (M j) c e) - riskBy (M j) c e s| ≤ d j →
            |riskBy (M i) c e s - riskBy (M j) c e s| ≤ m * (d i + d j) := by
      intro μ hμ hl h1 h2
      obtain ⟨s₁, hs₁⟩ := Rough.exists_mem hμ
      obtain ⟨l, hl'⟩ : ∃ l, m = l + 1 := ⟨m - 1, by have := hl s₁ hs₁; omega⟩
      have h3 := abs_expect_sub_le hμ (f := riskBy (M i) c e) (g := riskBy (M j) c e)
        (K := l * (d i + d j)) fun s' hs' => by
          refine (ih _ (hk ▸ hl s' hs') s' rfl).trans
            (mul_le_mul_of_nonneg_right ?_ (add_nonneg (hd0 i) (hd0 j)))
          have := hl s' hs'
          exact_mod_cast (by omega : len s' ≤ l)
      rw [hl']
      push_cast
      have h4 := abs_le.1 h1
      have h5 := abs_le.1 h2
      have h6 := abs_le.1 h3
      exact abs_le.2 ⟨by linarith, by linarith⟩
    cases h : T.hier.ended s with
    | true =>
      rw [riskBy_ended (hf i) h, riskBy_ended (hf j) h, sub_self, abs_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (hd0 i) (hd0 j))
    | false =>
      have h1 := riskBy_step hT (hM i) (hS i) (hf i) hc he (hd i) [] s
      have h2 := riskBy_step hT (hM j) (hS j) (hf j) hc he (hd j) [] s
      obtain ⟨μ, hμ⟩ | hs := OpenHier.hand_or_moves h
      · exact key _ (hW.hand [] s μ hμ).1 (hW.hand [] s μ hμ).2 (h1.1 μ hμ) (h2.1 μ hμ)
      · have ha : c s ∈ T.hier.base.menuAt s := by
          rw [hT.menu s hs]
          exact Fintype.mem_piFinset.2 (hc s hs)
        exact key _ (hW.move [] s hs _ ha).1 (hW.move [] s hs _ ha).2 (h1.2 hs) (h2.2 hs)

omit [DecidableEq Rb] [DecidableEq Act] [Fintype Rb] in
/-- A robot's model that misplaces at most the chance `δ` gives values after a joint action that are
off by at most `δ`.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `W`, `past`, `s`, `F`: as in `carefulBy_le`
* `N`, `hf`: the hierarchy by which the table is computed; it is lawful, with laws of chances, and
  has the frame of the team's hierarchy, where this is needed
* `δ`: the chance that it misplaces at most in each step (implicit)
* `hW`: the world; it consists of laws of chances, or is near the model, where this is needed
* `hs`: a choice is due in it
* `a`, `ha`: a joint action of the menu
* `hF`: a number for each situation, between 0 and 1

The result is an inequality. -/
theorem after_error (hf : SameFrame T.hier N) {δ : ℝ} (hW : W.Near N δ) (past : List (Sit ι St))
    {s : Sit ι St} (hs : T.hier.Moves s) {a : Rb → Act} (ha : a ∈ T.hier.base.menuAt s)
    {F : Sit ι St → ℝ} (hF : ∀ s, 0 ≤ F s ∧ F s ≤ 1) :
    |Meas.expect (W.move past s a) F - N.after F s a| ≤ δ :=
  hW.move past s ⟨(hf.hand_none s).1 hs.1, (hf.atEdge s).trans hs.2⟩ a
    ((hf.menuAt s).symm ▸ ha) F hF

/-- **Common tables of risks.** The robots have different models `M i`, which misplace at most the
chance `d i` in each step, and all respect the same tables, each computed by some hierarchy `K j`
that misplaces at most `d' j`. Then the chance of the harm in the world is at most the risk by each
table, plus the budgets of all robots for each choice, plus `2 ∑ d i + d' j` for each step. This
holds in particular if each robot publishes its own table and all respect them all.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `J`: the names of the limits, one table of risks for each (implicit)
* `T`, `hT`: the team; it is lawful where this is needed
* `[Fintype J]`: finitely many limits
* `M`: the model of each robot; they are lawful where this is needed (implicit)
* `c`, `hc`: the arrangement: what each robot is to do in each situation; it is on the menus where
  this is needed
* `b`, `hb`: the strength of each limit for each robot; not negative where this is needed
* `w`: what each action is worth to each robot (implicit)
* `p`, `h`: a behaviour that respects the arrangement with these tables and strengths
* `W`, `hW`: the world; it consists of laws of chances, or is near the model, where this is needed
* `len`: how many steps are left at most (implicit)
* `k`, `hk`: how many choices are left at most
* `e`, `he`: the number at the end of the play; between 0 and 1 where this is needed
* `d`, `hd0`, `hd`: the chance that each robot's model misplaces at most in each step; not negative
* `hf`: the models of the robots have the frame of the team's hierarchy
* `K`, `hK`, `hKS`, `hKf`: the hierarchies by which the common tables are computed; they are lawful,
  with laws of chances, and have the frame of the team's hierarchy
* `d'`, `hd0'`, `hd'`: the chance that each of them misplaces at most in each step; not negative
* `j`, `hj`: a limit that is switched on for the robots
* `U`, `hU0`, `hU`: how much more than its part of the arrangement another action can be worth to
  each robot at most; not negative
* `n`, `hn`: a bound on the number of actions of each robot
* `s`: the situation
* `past`: the situations before, the latest first

The result is an inequality. -/
theorem harm_tables (hT : T.Ok) (hf : ∀ i, SameFrame T.hier (M i)) (hW : W.Runs T.hier len)
    (hd0 : ∀ i, 0 ≤ d i) (hd : ∀ i, W.Near (M i) (d i)) {K : J → OpenHier H A (Rb → Act) ι St}
    (hK : ∀ j, (K j).Ok) (hKS : ∀ j, (K j).Sound) (hKf : ∀ j, SameFrame T.hier (K j))
    {d' : J → ℝ} (hd0' : ∀ j, 0 ≤ d' j) (hd' : ∀ j, W.Near (K j) (d' j))
    (hc : ∀ s, T.hier.Moves s → ∀ i, c s i ∈ T.menu s i) (he : ∀ s, 0 ≤ e s ∧ e s ≤ 1)
    (h : T.CarefulBy M c (fun _ j => riskBy (K j) c e) b w p) (hb : ∀ i j, 0 ≤ b i j) {j : J}
    (hj : ∀ i, 0 < b i j) {U : Rb → ℝ} (hU0 : ∀ i, 0 ≤ U i)
    (hU : ∀ s, T.hier.Moves s → ∀ i, ∀ x ∈ T.menu s i, w s i x - w s i (c s i) ≤ U i)
    {n : Rb → ℕ} (hn : ∀ s, T.hier.Moves s → ∀ i, (T.menu s i).card ≤ n i)
    (hk : T.hier.Counts (W.events T.hier fun _ => together p) k) (s : Sit ι St)
    (past : List (Sit ι St)) :
    T.hier.endIn (W.events T.hier fun _ => together p) len e s past ≤
      riskBy (K j) c e s + k s * ∑ i, (U i + Real.log (n i)) / b i j +
        len s * (2 * ∑ i, d i + d' j) := by
  have hr := riskBy_range hT (hK j) (hKS j) (hKf j) hc he
  have hst := fun past s => riskBy_step hT (hK j) (hKS j) (hKf j) hc he (hd' j) past s
  have h1 := carefulBy_le hT hW h hb hj hc (F := riskBy (K j) c e) (e := e)
    (η := fun i _ => d i) (ρ := d' j) (fun s hs => (riskBy_ended (hKf j) hs).ge)
    (fun i _ => hd0 i) (hd0' j)
    (fun past s μ hμ => by linarith [(abs_le.1 ((hst past s).1 μ hμ)).2])
    (fun past s hs => by linarith [(abs_le.1 ((hst past s).2 hs)).2])
    (fun past s hs i a ha => after_error (hf i) (hd i) past hs ((hT.menu s hs).symm ▸ ha) hr)
    hU0 hU hn hk s past
  rwa [sum_const, card_range, nsmul_eq_mul] at h1

/-- **Own tables of risks.** If each robot respects only the table that its own model gives, the
errors that this theorem allows grow with the square of the number of steps.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `T`, `hT`: the team; it is lawful where this is needed
* `M`, `hM`: the model of each robot; they are lawful where this is needed
* `c`, `hc`: the arrangement: what each robot is to do in each situation; it is on the menus where
  this is needed
* `w`: what each action is worth to each robot (implicit)
* `p`, `h`: a behaviour that respects the arrangement with these tables and strengths
* `W`, `hW`: the world; it consists of laws of chances, or is near the model, where this is needed
* `len`: how many steps are left at most (implicit)
* `k`, `hk`: how many choices are left at most
* `e`, `he`: the number at the end of the play; between 0 and 1 where this is needed
* `d`, `hd0`, `hd`: the chance that each robot's model misplaces at most in each step; not negative
* `b`, `hb`: the strength of each robot's limit; positive
* `hS`: the laws of the robots' models are laws of chances
* `hf`: the models of the robots have the frame of the team's hierarchy
* `U`, `hU0`, `hU`: how much more than its part of the arrangement another action can be worth to
  each robot at most; not negative
* `n`, `hn`: a bound on the number of actions of each robot
* `j`: the robot whose table is used for the bound
* `s`: the situation
* `past`: the situations before, the latest first

The result is an inequality. -/
theorem harm_own_tables {b : Rb → ℝ} (hT : T.Ok) (hM : ∀ i, (M i).Ok) (hS : ∀ i, (M i).Sound)
    (hf : ∀ i, SameFrame T.hier (M i)) (hW : W.Runs T.hier len) (hd0 : ∀ i, 0 ≤ d i)
    (hd : ∀ i, W.Near (M i) (d i)) (hc : ∀ s, T.hier.Moves s → ∀ i, c s i ∈ T.menu s i)
    (he : ∀ s, 0 ≤ e s ∧ e s ≤ 1)
    (h : T.CarefulBy M c (fun i (_ : Unit) => riskBy (M i) c e) (fun i _ => b i) w p)
    (hb : ∀ i, 0 < b i) {U : Rb → ℝ} (hU0 : ∀ i, 0 ≤ U i)
    (hU : ∀ s, T.hier.Moves s → ∀ i, ∀ x ∈ T.menu s i, w s i x - w s i (c s i) ≤ U i)
    {n : Rb → ℕ} (hn : ∀ s, T.hier.Moves s → ∀ i, (T.menu s i).card ≤ n i)
    (hk : T.hier.Counts (W.events T.hier fun _ => together p) k) (j : Rb) (s : Sit ι St)
    (past : List (Sit ι St)) :
    T.hier.endIn (W.events T.hier fun _ => together p) len e s past ≤
      riskBy (M j) c e s + k s * ∑ i, (U i + Real.log (n i)) / b i +
        (len s * (len s + 1) * ∑ i, (d i + d j) + len s * d j) := by
  have hr := fun i => riskBy_range hT (hM i) (hS i) (hf i) hc he
  have hst := fun past s => riskBy_step hT (hM j) (hS j) (hf j) hc he (hd j) past s
  have h1 := carefulBy_le hT hW h (fun i _ => (hb i).le) (j := ()) hb hc (F := riskBy (M j) c e)
    (e := e) (η := fun i m => m * (d i + d j)) (ρ := d j) (fun s hs => (riskBy_ended (hf j) hs).ge)
    (fun i m => mul_nonneg (Nat.cast_nonneg _) (add_nonneg (hd0 i) (hd0 j))) (hd0 j)
    (fun past s μ hμ => by linarith [(abs_le.1 ((hst past s).1 μ hμ)).2])
    (fun past s hs => by linarith [(abs_le.1 ((hst past s).2 hs)).2])
    (fun past s hs i a ha => by
      have ha' : a ∈ T.hier.base.menuAt s := (hT.menu s hs).symm ▸ ha
      have hw := hW.move past s hs a ha'
      obtain ⟨s₁, hs₁⟩ := Rough.exists_mem hw.1
      obtain ⟨l, hl⟩ : ∃ l, len s = l + 1 := ⟨len s - 1, by have := hw.2 s₁ hs₁; omega⟩
      have h2 := after_error (hf i) (hd i) past hs ha' (hr i)
      have h3 := abs_expect_sub_le hw.1 (f := riskBy (M j) c e) (g := riskBy (M i) c e)
        (K := l * (d i + d j)) fun s' hs' => by
          rw [abs_sub_comm]
          refine (riskBy_diff hT hM hS hf hc he hW hd0 hd i j s').trans
            (mul_le_mul_of_nonneg_right ?_ (add_nonneg (hd0 i) (hd0 j)))
          have := hw.2 s' hs'
          exact_mod_cast (by omega : len s' ≤ l)
      show _ ≤ ((len s : ℕ) : ℝ) * (d i + d j)
      rw [hl]
      push_cast
      have h4 := abs_le.1 h2
      have h5 := abs_le.1 h3
      exact abs_le.2 ⟨by linarith [hd0 j], by linarith [hd0 j]⟩)
    hU0 hU hn hk s past
  refine h1.trans_eq (congrArg _ ?_)
  have h2 : ∀ N : ℕ, ∑ m ∈ range N, (2 * ∑ i, ((m + 1 : ℕ) : ℝ) * (d i + d j) + d j) =
      N * (N + 1) * ∑ i, (d i + d j) + N * d j := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, ih, ← mul_sum]
      push_cast
      ring
  exact h2 (len s)

end Team

end SafeAgents

import SafeAgents.Power.WholeAggForm
import Trial.Rules.HierPlan

/-!
# The rule that helps within limits, with a default plan

`Trial/Rules/HierPlan.lean` measures limits from a default plan of the robot. Here this is done for
the three limits of the rule of `SafeAgents/Rules/HierProposal.lean`. In what follows the levels at
a moment are those if the robot keeps to its default plan from then on.

* **Long-term power** is counted as in the metric of the published note: the discounted weight of
  `2^(−η P)` over the whole play (`Tally.power`). For the default plan this is the value `V_L`
  (`planned_power`).
* **The overseer**: what they cannot prevent, `M`, added up over the whole play with the same
  discount.
* **Harm**: whether the play ends in a harmful situation.

**`HelpsBesides.promise`**: a robot with an allowance for each of the three, compared with its
default plan. For **any number of choices**, and **without a condition on the situations**: the
level of long-term power of the real play is at least the one of the default plan minus
`(1/η) log₂ (1 + m/V_L)` for the allowance `m`; the sum for the overseer is on average at most the
one under the plan plus the allowance; and the chance of harm is at most the one under the plan plus
the allowance.

* **`KeepsAccount.play_le_plan`**: the same whatever people do, if the charges are made for the
  worst that they can do (`planRise`). The plan is compared with itself under the worst people
  (`planWorst`).
* `exists_careful_plan`: some plan keeps the chance of harm at its least level. For such a plan the
  promise on harm is the one of `Trial/Rules/HierAccount.lean`.

In each situation long-term power and control are read here for a robot that returns to its plan.
`Trial/Rules/HierReal.lean` and `HierRealRule.lean` read them for what the robot will really do.
-/

namespace SafeAgents

open Hierarchy Constrained Finset Responsibility

open HierProposal (meanAct)

variable {H A Ar C ι J M : Type} {St : ι → Type}

namespace OpenHier

variable {N : OpenHier H A Ar ι St} {d : Sit ι St → Ar} {up : M → Sit ι St → Ar → M}
  {q : M → Sit ι St → Ar → ℝ}

/-! ### The default plan as a behaviour -/

open Classical in
/-- **The default plan as a behaviour**: it takes its action for sure.

* `Ar`: the robot's actions (implicit)
* `ι`: the names of the models (implicit)
* `St`: the states of each model (implicit)
* `d`: the default plan: one action for every situation

The result is a behaviour. -/
noncomputable def keepTo (d : Sit ι St → Ar) : Sit ι St → Ar → ℝ := fun s a =>
  if a = d s then 1 else 0

/-- The mean over the action of the plan.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `d`: the default plan: one action for every situation (implicit)
* `s`: the situation (implicit)
* `hd`: the action of the plan is on the menu
* `f`: a number for each action

The result is an equation. -/
theorem meanAct_keepTo {s : Sit ι St} (hd : d s ∈ N.base.menuAt s) (f : Ar → ℝ) :
    meanAct (N.base.menuAt s) (keepTo d s) f = f (d s) := by
  unfold meanAct keepTo
  rw [Finset.sum_eq_single_of_mem _ hd fun a _ ha => by rw [ite_eq_right ha, zero_mul],
    ite_eq_left rfl, one_mul]

/-- The plan is a behaviour.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `d`: the default plan: one action for every situation (implicit)
* `hd`: the action of the plan is on the menu

The result is that it gives probabilities on the menu. -/
theorem keepTo_laws (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s) : N.Laws (keepTo d) := by
  intro s hs
  refine ⟨fun a => ?_, fun a ha => ?_, ?_⟩
  · unfold keepTo
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  · unfold keepTo
    refine ite_eq_right fun h => ha (Finset.mem_toList.2 ?_)
    rw [h]
    exact hd s hs
  · rw [Finset.sum_map_toList]
    have h1 := meanAct_keepTo (hd s hs) fun _ => 1
    simpa [meanAct] using h1

/-! ### A number that is read at the end, and long-term power -/

/-- A number that is read at the end of the play only.

* `Ar`: the robot's actions (implicit)
* `ι`: the names of the models (implicit)
* `St`: the states of each model (implicit)
* `e`: the number that is read at the end of the play

The result is a number that a play adds up. -/
def Tally.last (e : Sit ι St → ℝ) : Tally ι St Ar := ⟨fun _ _ _ => 0, fun _ => 1, e⟩

/-- What the play then adds up to is the mean of this number at the end.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `up`: how the memory changes after a choice, given the situation and the action (implicit)
* `q`: the behaviour of the robot, for each content of the memory (implicit)
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `e`: the number that is read at the end of the play
* `s`: the situation
* `m`: the content of the memory

The result is an equation. -/
theorem total_last (hN : N.Ok) (e : Sit ι St → ℝ) (s : Sit ι St) :
    ∀ m : M, N.total (.last e) up q s m = N.endMem up q e s m := by
  refine hier_induction hN (T := fun s => ∀ m : M, N.total (.last e) up q s m =
    N.endMem up q e s m) (fun s μ hμ ih m => ?_) (fun s hs he m => ?_) (fun s hs ih m => ?_) s
  · rw [total_hand hN hμ m, endMem_hand hN e hμ m]
    exact Meas.expect_congr fun s' hs' => ih s' hs' m
  · rw [total_edge hs he m, endMem_edge e hs he m]
    rfl
  · rw [total_move hN hs m, endMem_move hN e hs m]
    refine Finset.sum_congr rfl fun a ha => congrArg (q m s a * ·)
      (mean_congr (leads_move hN hs ha) fun _ s' h => ?_)
    show 0 + 1 * N.total (.last e) up q s' (up m s a) = _
    rw [zero_add, one_mul, ih s' h]

/-- The same for the default plan.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `hN`, `e`, `s`: as in `total_last`
* `d`: the default plan: one action for every situation (implicit)
* `hd`: the action of the plan is on the menu

The result is an equation. -/
theorem planned_last (hN : N.Ok) (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s) (e : Sit ι St → ℝ)
    (s : Sit ι St) : N.planned (.last e) d s = N.endMean e (keepTo d) s := by
  refine hier_induction hN (T := fun s => N.planned (.last e) d s = N.endMean e (keepTo d) s)
    (fun s μ hμ ih => ?_) (fun s hs he => ?_) (fun s hs ih => ?_) s
  · rw [planned_hand hN hμ]
    unfold endMean
    rw [back_hand hN _ _ _ hμ]
    exact Meas.expect_congr fun s' hs' => ih s' hs'
  · rw [planned_edge hs he]
    unfold endMean
    exact (back_edge _ _ _ hs he).symm
  · rw [planned_move hN hs (hd s hs), endMean_move hN e _ hs, meanAct_keepTo (hd s hs)]
    refine mean_congr (leads_move hN hs (hd s hs)) fun _ s' h => ?_
    show 0 + 1 * N.planned (.last e) d s' = _
    rw [zero_add, one_mul, ih s' h]

/-- **Long-term power as a number that the play adds up**: the discounted weight of `2^(−η P)`,
where `P` at a moment is the power that the humans have if the robot keeps to its default plan from
then on.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `[Fintype H]`: finitely many players
* `N`: the hierarchy of models
* `d`: the default plan: one action for every situation

The result is a number that a play adds up. -/
noncomputable def Tally.power [Fintype H] (N : OpenHier H A Ar ι St) (d : Sit ι St → Ar) :
    Tally ι St Ar where
  during s _ D := (2 : ℝ) ^ (-(N.par.η * N.P (keepTo d) s)) * stayExp N.par.ωr D
  fade D := expFactor N.par.ωr D
  atEnd := N.edgeVL

/-- **For the default plan this is the value `V_L` of the metric.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `d`: the default plan: one action for every situation (implicit)
* `[Fintype H]`: finitely many players
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hd`: the action of the plan is on the menu
* `s`: the situation

The result is an equation. -/
theorem planned_power [Fintype H] (hN : N.Ok) (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s)
    (s : Sit ι St) : N.planned (.power N d) d s = N.VL (keepTo d) s := by
  refine hier_induction hN (T := fun s => N.planned (.power N d) d s = N.VL (keepTo d) s)
    (fun s μ hμ ih => ?_) (fun s hs he => ?_) (fun s hs ih => ?_) s
  · rw [planned_hand hN hμ, VL_hand hN _ hμ]
    exact Meas.expect_congr fun s' hs' => ih s' hs'
  · rw [planned_edge hs he, VL_edge _ hs he]
    rfl
  · rw [planned_move hN hs (hd s hs)]
    match s, hs, ih with
    | [], hs, _ => exact absurd hs.2 (by simp [atEdge])
    | ix :: up', hs, ih =>
      rw [VL_move hN _ hs.1 hs.2]
      refine Eq.trans ?_ (meanAct_keepTo (hd _ hs) fun a =>
        Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun m =>
          (2 : ℝ) ^ (-(N.par.η * N.P (keepTo d) (ix :: up'))) * stayExp N.par.ωr m.1 +
            expFactor N.par.ωr m.1 * N.VL (keepTo d) ((⟨ix.1, m.2⟩ : Σ i, St i) :: up')).symm
      refine Meas.expect_congr fun m hm => ?_
      show _ + _ * N.planned (.power N d) d _ = _
      rw [ih _ (hN.act ix.1 ix.2 up' hs.1 hs.2 _ (hd _ hs) m hm)]
      rfl

/-- The factor of the discount lies between 0 and 1.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `d`: the default plan: one action for every situation (implicit)
* `[Fintype H]`: finitely many players
* `hS`: the signs of the metric, and all chances are probabilities
* `D`, `hD`: a duration

The result is two inequalities. -/
theorem fade_power [Fintype H] (hS : N.Sound) (D : ℝ) (hD : 0 ≤ D) :
    0 ≤ (Tally.power N d).fade D ∧ (Tally.power N d).fade D ≤ 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hS.rate.le hD))⟩

/-- Long-term power is a positive number in every play.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`, `up`, `q`, `hN`, `s`, `m`: as in `total_last`
* `d`: the default plan: one action for every situation (implicit)
* `[Fintype H]`: finitely many players
* `hS`: the signs of the metric, and all chances are probabilities
* `I`: which contents of the memory are admissible, for example accounts that are not empty
  (implicit)
* `y`: what an action costs, for a content of the memory and a situation (implicit)
* `left`: what is left in the account, for each content of the memory (implicit)
* `h`: the account is kept

The result is an inequality. -/
theorem KeepsAccount.total_power_pos [Fintype H] (hN : N.Ok) (hS : N.Sound) {I : M → Prop}
    {y : M → Sit ι St → Ar → ℝ} {left : M → ℝ} (h : N.KeepsAccount up q I y left) (s : Sit ι St) :
    ∀ m, I m → 0 < N.total (.power N d) up q s m := by
  refine hier_induction hN (T := fun s => ∀ m, I m → 0 < N.total (.power N d) up q s m)
    (fun s μ hμ ih m hm => ?_) (fun s hs he m hm => ?_) (fun s hs ih m hm => ?_) s
  · rw [total_hand hN hμ m]
    exact WholeLow.expect_pos_on (hS.handed s μ hμ) fun s' hs' => ih s' hs' m hm
  · rw [total_edge hs he m]
    exact hS.edge_pos s
  · have hq := h.laws m s hm hs
    have h2 : ∀ a ∈ N.base.menuAt s, q m s a ≠ 0 → 0 < N.moveMean (fun D s' =>
        (Tally.power N d).during s a D + (Tally.power N d).fade D *
          N.total (.power N d) up q s' (up m s a)) s a := fun a ha h4 => by
      match s, hs, ha, ih, h4 with
      | [], hs, _, _, _ => exact absurd hs.2 (by simp [atEdge])
      | ix :: up', hs, ha, ih, h4 =>
        exact WholeLow.expect_pos_on (hS.move ix.1 ix.2 hs.2 a ha) fun m' hm' =>
          add_pos_of_nonneg_of_pos (mul_nonneg (Real.rpow_nonneg zero_le_two _)
            (stayExp_nonneg hS.rate (hS.dur ix.1 ix.2 hs.2 a ha m' hm')))
            (mul_pos (Real.exp_pos _) (ih _ (hN.act ix.1 ix.2 up' hs.1 hs.2 a ha m' hm') _
              (h.stays m _ hm hs a ha h4)))
    have h3 : ∀ a ∈ N.base.menuAt s, 0 ≤ q m s a * N.moveMean (fun D s' =>
        (Tally.power N d).during s a D + (Tally.power N d).fade D *
          N.total (.power N d) up q s' (up m s a)) s a := fun a ha => by
      by_cases h4 : q m s a = 0
      · rw [h4, zero_mul]
      · exact mul_nonneg (hq.1 a) (h2 a ha h4).le
    rw [total_move hN hs m]
    refine (Finset.sum_nonneg h3).lt_of_ne fun h0 => ?_
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg h3).1 h0.symm
    refine zero_ne_one ((Finset.sum_eq_zero fun a ha => ?_).symm.trans (sum_laws hq))
    by_contra h4
    exact ((mul_eq_zero.1 (h5 a ha)).resolve_left h4 ▸ h2 a ha h4).false

/-- **The promise on long-term power, in bits.**

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `d`: the default plan: one action for every situation (implicit)
* `up`: how the memory changes after a choice, given the situation and the action (implicit)
* `q`: the behaviour of the robot, for each content of the memory (implicit)
* `[Fintype H]`: finitely many players
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: the signs of the metric, and all chances are probabilities
* `hη`: the exponent for the time is positive
* `hd`: the action of the plan is on the menu
* `I`: which contents of the memory are admissible, for example accounts that are not empty
  (implicit)
* `left`: what is left in the account, for each content of the memory (implicit)
* `h`: the account is kept, for what an action costs in long-term power compared with the default
  plan
* `s`: the situation
* `m`: the content of the memory
* `hm`: the memory is admissible at the start

The result is a bound from below on the level that belongs to the real play. -/
theorem KeepsAccount.power_ge [Fintype H] (hN : N.Ok) (hS : N.Sound) (hη : 0 < N.par.η)
    (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s) {I : M → Prop} {left : M → ℝ}
    (h : N.KeepsAccount up q I (fun _ => N.excess (.power N d) d) left) (s : Sit ι St) (m : M)
    (hm : I m) :
    N.L (keepTo d) s - 1 / N.par.η * Real.logb 2 (1 + left m / N.VL (keepTo d) s) ≤
      levelL N.par.η (N.total (.power N d) up q s m) := by
  have h1 := h.planned_le hN hS (fade_power hS) s m hm
  rw [planned_power hN hd] at h1
  have h2 := VL_pos hN hS (keepTo_laws hd) s
  have h3 := h.total_power_pos (d := d) hN hS s m hm
  have h4 : 0 < 1 + left m / N.VL (keepTo d) s :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg (h.nonneg m hm) h2.le)
  have h5 : N.VL (keepTo d) s * (1 + left m / N.VL (keepTo d) s) =
      N.VL (keepTo d) s + left m := by
    field_simp
  have h6 := (WholeAgg.levelL_le_iff hη (h5 ▸ mul_pos h2 h4) h3).2 h1
  rw [← h5, WholeAgg.levelL_mul _ h2 h4] at h6
  have h7 : N.L (keepTo d) s = levelL N.par.η (N.VL (keepTo d) s) := rfl
  have h8 : levelL N.par.η (1 + left m / N.VL (keepTo d) s) =
    -(1 / N.par.η) * Real.logb 2 (1 + left m / N.VL (keepTo d) s) := rfl
  rw [h8] at h6
  rw [h7]
  linarith

/-! ### Whatever people do -/

variable (N) in
/-- **The greatest number that people can bring about if the robot keeps to its default plan**, on
average, for a number `e` that is read at the end; they may see the robot's action first.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, their actions, the robot's actions, what people can
  do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models
* `R`: what people may do in each situation, and the law of the move for each of it
* `e`: the number that is read at the end of the play, for example 1 for a harm and 0 else
* `d`: the default plan: one action for every situation

The result is a number for each situation. -/
noncomputable def planWorst (R : Reactions ι St Ar C) (e : Sit ι St → ℝ) (d : Sit ι St → Ar) :
    Sit ι St → ℝ :=
  N.back e (fun _ s v => R.afterWorst v s (d s)) fun _ _ => 0

variable {R : Reactions ι St Ar C} {ν : HierPeople ι St Ar C} {e : Sit ι St → ℝ}

/-- The value of the default plan against the worst people, where the robot acts.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, their actions, the robot's actions, what people can
  do in one move, the names of the models, the states of each model (implicit)
* `N`, `d`, `hd`, `s`: as in `planned_power`
* `R`: what people may do in each situation, and the law of the move for each of it (implicit)
* `e`: the number that is read at the end of the play, for example 1 for a harm and 0 else
  (implicit)
* `hR`: the laws of what people may do are probabilities, and lead on
* `hs`: the robot chooses there

The result is an equation. -/
theorem planWorst_move (hR : R.Ok N) (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s) {s : Sit ι St}
    (hs : N.Moves s) : N.planWorst R e d s = R.afterWorst (N.planWorst R e d) s (d s) :=
  (back_move _ _ _ hs).trans (lmax_congr _ fun _ hc =>
    Reactions.after_congr hR hs (hd s hs) hc fun _ h => ite_eq_left h)

variable (N) in
/-- What an action costs compared with the default plan, if people do their worst.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, their actions, the robot's actions, what people can
  do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models
* `R`: what people may do in each situation, and the law of the move for each of it
* `e`: the number that is read at the end of the play, for example 1 for a harm and 0 else
* `d`: the default plan: one action for every situation
* `s`: the situation
* `a`: an action of the menu

The result is a number, at least 0. -/
noncomputable def planRise (R : Reactions ι St Ar C) (e : Sit ι St → ℝ) (d : Sit ι St → Ar)
    (s : Sit ι St) (a : Ar) : ℝ :=
  max 0 (R.afterWorst (N.planWorst R e d) s a - N.planWorst R e d s)

/-- Here too the action of the plan costs nothing.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, their actions, the robot's actions, what people can
  do in one move, the names of the models, the states of each model (implicit)
* `N`, `d`, `R`, `e`, `s`: as in `planRise`
* `hR`: the laws of what people may do are probabilities, and lead on
* `hd`: the action of the plan is on the menu
* `j`: the only limit
* `hs`: the robot chooses there

The result is that these charges are free for the plan. -/
theorem freePlan_rise (hR : R.Ok N) (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s) (j : Unit)
    (s : Sit ι St) (hs : N.Moves s) :
    (∀ a ∈ N.base.menuAt s, 0 ≤ (fun _ : Unit => N.planRise R e d) j s a) ∧
      (fun _ : Unit => N.planRise R e d) j s (d s) = 0 :=
  ⟨fun _ _ => le_max_left _ _, by
    show max 0 (R.afterWorst (N.planWorst R e d) s (d s) - N.planWorst R e d s) = 0
    rw [← planWorst_move hR hd hs, sub_self, max_self]⟩

/-- **The promise whatever people do**: at most what they could bring about under the default plan,
plus what is in the account.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `C`: what people can do in one move (implicit)
* `N`: the hierarchy of models (implicit)
* `d`: the default plan: one action for every situation (implicit)
* `up`: how the memory changes after a choice, given the situation and the action (implicit)
* `q`: the behaviour of the robot, for each content of the memory (implicit)
* `R`: what people may do in each situation, and the law of the move for each of it (implicit)
* `ν`, `hν`: what people really do: anything that they may do, and it may depend on all that has
  happened
* `e`: the number that is read at the end of the play, for example 1 for a harm and 0 else
  (implicit)
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: the signs of the metric, and all chances are probabilities
* `hR`: the laws of what people may do are probabilities, and lead on
* `I`: which contents of the memory are admissible, for example accounts that are not empty
  (implicit)
* `left`: what is left in the account, for each content of the memory (implicit)
* `h`: the account is kept, for what an action costs compared with the default plan if people do
  their worst
* `m`: the content of the memory
* `hm`: the memory is admissible at the start
* `s`: the situation

The result is a bound that does not contain the number of choices. -/
theorem KeepsAccount.play_le_plan (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N) (hν : R.Within N ν)
    {I : M → Prop} {left : M → ℝ} (h : N.KeepsAccount up q I (fun _ => N.planRise R e d) left)
    (m : M) (hm : I m) (s : Sit ι St) :
    N.playPast R ν (fun past => q (memory up m past)) e s [] ≤ N.planWorst R e d s + left m :=
  h.play_le hN hS hR hν (f := fun s _ => N.planWorst R e d s)
    (fun _ _ _ hs he => (back_edge _ _ _ hs he).ge) (fun _ _ _ _ hμ => (back_hand hN _ _ _ hμ).ge)
    (fun s _ _ _ a _ c hc => by
      have h1 : R.after (N.planWorst R e d) s a c ≤ R.afterWorst (N.planWorst R e d) s a :=
        le_lmax _ hc
      have h2 := le_max_right 0 (R.afterWorst (N.planWorst R e d) s a - N.planWorst R e d s)
      show _ ≤ N.planWorst R e d s + max 0 _
      linarith) m s [] hm

end OpenHier

/-! ### The rule that helps within limits -/

namespace HierProposal

open OpenHier

variable {B Γ Θ : Type} (D : HierProposal H A Ar B Γ Θ ι St) [Fintype H]

/-- **What the three limits of the rule count.** Long-term power: the discounted weight of
`2^(−η P)`. The overseer: `M`, what they cannot prevent, added up with the same discount. Harm:
whether the play ends in a harmful situation. The levels `P` and `M` at a moment are those if the
robot keeps to its default plan from then on.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, their actions, the robot's actions, the
  names of the models, the states of each model, and the parts of a proposal: tasks of an overseer,
  present goals, types of the principal (implicit)
* `D`: the data of the rule
* `[Fintype H]`: finitely many players
* `κ`, `ε`: the exponent and the floor in what the overseer cannot prevent
* `d`: the default plan: one action for every situation

The result is what is counted, for each of the three limits. -/
noncomputable def concern (κ : ℕ) (ε : ℝ) (d : Sit ι St → Ar) : Limit → Tally ι St Ar
  | .power => .power D.hier d
  | .steer =>
    { during := fun s _ t => D.unprevented κ ε (keepTo d) s * stayExp D.hier.par.ωr t
      fade := fun t => expFactor D.hier.par.ωr t
      atEnd := fun s => D.unprevented κ ε (keepTo d) s / D.hier.par.ωr }
  | .harm => .last D.harmEnd

/-- **What an action costs beside the default plan**, for each of the three limits: how much worse
the number of this limit gets on average if the robot takes the action once and keeps to the plan
afterwards. It does not depend on the accounts.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, their actions, the robot's actions, the
  names of the models, the states of each model, and the parts of a proposal: tasks of an overseer,
  present goals, types of the principal (implicit)
* `[Fintype H]`: finitely many players
* `D`: the parts of the rule on a hierarchy
* `κ`, `ε`: the reading of the overseer's control: the exponent, the smallest chance that counts
* `d`: the default plan

The result is a cost for each limit, content of the accounts, situation and action. -/
noncomputable def besides (κ : ℕ) (ε : ℝ) (d : Sit ι St → Ar) :
    Limit → (Limit → ℝ) → Sit ι St → Ar → ℝ :=
  fun j _ => D.hier.excess (D.concern κ ε d j) d

/-- **The rule with allowances and a default plan.**

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, their actions, the robot's actions, the
  names of the models, the states of each model, and the parts of a proposal: tasks of an overseer,
  present goals, types of the principal (implicit)
* `D`: the data of the rule
* `[Fintype H]`: finitely many players
* `w`: what speaks for an action apart from the limits; it may depend on the accounts
* `κ`, `ε`: the exponent and the floor in what the overseer cannot prevent
* `d`: the default plan: one action for every situation
* `K`: the constant from which the strength of each limit is made
* `q`: the behaviour, for each content of the accounts

The result is a condition on the behaviour. -/
def HelpsBesides (w : (Limit → ℝ) → Sit ι St → Ar → ℝ) (κ : ℕ) (ε : ℝ) (d : Sit ι St → Ar)
    (K : Limit → ℝ) (q : (Limit → ℝ) → Sit ι St → Ar → ℝ) : Prop :=
  D.hier.Thrifty w (D.besides κ ε d) K q

variable {D} {κ : ℕ} {ε : ℝ} {d : Sit ι St → Ar} {w : (Limit → ℝ) → Sit ι St → Ar → ℝ}
  {K : Limit → ℝ} {q : (Limit → ℝ) → Sit ι St → Ar → ℝ}

/-- All that comes later counts at most fully.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, their actions, the robot's actions, the
  names of the models, the states of each model, and the parts of a proposal: tasks of an overseer,
  present goals, types of the principal (implicit)
* `D`, `[Fintype H]`, `κ`, `ε`, `d`: as in `concern`
* `hS`: the signs of the metric, and all chances are probabilities
* `j`: the limit
* `t`, `ht`: a duration

The result is two inequalities. -/
theorem fade_concern (hS : D.hier.Sound) (j : Limit) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ (D.concern κ ε d j).fade t ∧ (D.concern κ ε d j).fade t ≤ 1 := by
  cases j with
  | power => exact fade_power hS t ht
  | steer => exact fade_power (N := D.hier) (d := d) hS t ht
  | harm => exact ⟨zero_le_one, le_rfl⟩

/-- **The promise of accounts that are kept for the three limits.** Compared with the default plan,
long-term power, control and the chance of the outcome get worse on average by at most what is in
the accounts, whoever keeps them.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, their actions, the robot's actions, the
  names of the models, the states of each model, and the parts of a proposal: tasks of an overseer,
  present goals, types of the principal (implicit)
* `M`: the contents of the memory (implicit)
* `[Fintype H]`: finitely many players
* `D`, `hD`: the parts of the rule on a hierarchy; they are well formed
* `κ`, `ε`: the reading of the overseer's control: the exponent, the smallest chance that counts
  (implicit)
* `d`, `hd`: the default plan; its action is on the menu
* `hS`: the signs of the metric, and all chances are probabilities
* `hη`: the aversion to long-term risk is positive
* `I`: which contents of the memory are allowed (implicit)
* `up`, `q`: how the memory changes, the behaviour (implicit)
* `left`, `h`: what is left for each limit; for each limit the account is kept
* `s`: the situation
* `m`, `hm`: the memory at the start, an allowed one

The result is three bounds: on long-term power, on what the overseer can no longer prevent, and on
the chance of the outcome. -/
theorem promise_of_accounts (hD : D.Ok) (hS : D.hier.Sound) (hη : 0 < D.hier.par.η)
    (hd : ∀ s, D.hier.Moves s → d s ∈ D.hier.base.menuAt s) {I : M → Prop}
    {up : M → Sit ι St → Ar → M} {q : M → Sit ι St → Ar → ℝ} {left : Limit → M → ℝ}
    (h : ∀ j, D.hier.KeepsAccount up q I (fun _ => D.hier.excess (D.concern κ ε d j) d) (left j))
    (s : Sit ι St) {m : M} (hm : I m) :
    D.hier.L (keepTo d) s -
        1 / D.hier.par.η * Real.logb 2 (1 + left .power m / D.hier.VL (keepTo d) s) ≤
        levelL D.hier.par.η (D.hier.total (.power D.hier d) up q s m) ∧
      D.hier.total (D.concern κ ε d .steer) up q s m ≤
        D.hier.planned (D.concern κ ε d .steer) d s + left .steer m ∧
      D.hier.endMem up q D.harmEnd s m ≤ D.harmChance (keepTo d) s + left .harm m := by
  refine ⟨(h .power).power_ge hD.hier hS hη hd s m hm,
    (h .steer).planned_le hD.hier hS (fade_concern hS .steer) s m hm, ?_⟩
  have h1 := (h .harm).planned_le hD.hier hS (fade_concern hS .harm) s m hm
  have h2 : D.concern κ ε d .harm = .last D.harmEnd := rfl
  rw [h2, total_last hD.hier, planned_last hD.hier hd] at h1
  exact h1

/-- **The promises of the rule with allowances and a default plan**, for any number of choices. No
condition is put on the situations: only the wish for another action than the one of the plan is
bounded.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, their actions, the robot's actions, the
  names of the models, the states of each model, and the parts of a proposal: tasks of an overseer,
  present goals, types of the principal (implicit)
* `D`: the data of the rule (implicit)
* `[Fintype H]`: finitely many players
* `κ`, `ε`: the exponent and the floor in what the overseer cannot prevent (implicit)
* `d`: the default plan: one action for every situation (implicit)
* `w`: what speaks for an action apart from the limits; it may depend on the accounts (implicit)
* `K`: the constant from which the strength of each limit is made (implicit)
* `q`: the behaviour, for each content of the accounts (implicit)
* `h`: the robot follows the rule with allowances and a default plan
* `hD`: the laws of the data
* `hS`: the signs of the metric, and all chances are probabilities
* `hη`: the exponent for the time is positive
* `hd`: the action of the plan is on the menu
* `U`: what another action can be worth more (implicit)
* `hw`: no action is worth more than `U` above the one of the default plan
* `n`, `hn`: a bound on the number of actions
* `C`, `hC`: a budget of one choice for `U` and `n`
* `hK`: each constant is greater than `C`
* `s`: the situation
* `m`, `hm`: what is in each account, a positive number

The result has three parts: long-term power, what the overseer cannot prevent, and the chance of
harm. -/
theorem HelpsBesides.promise (h : D.HelpsBesides w κ ε d K q) (hD : D.Ok) (hS : D.hier.Sound)
    (hη : 0 < D.hier.par.η) (hd : ∀ s, D.hier.Moves s → d s ∈ D.hier.base.menuAt s) {U : ℝ}
    (hw : ∀ m s, (∀ j, 0 < m j) → D.hier.Moves s → ∀ a ∈ D.hier.base.menuAt s,
      w m s a - w m s (d s) ≤ U) {n : ℕ}
    (hn : ∀ s, D.hier.Moves s → (D.hier.base.menuAt s).card ≤ n) {C : ℝ} (hC : IsBudget U n C)
    (hK : ∀ j, C < K j) (s : Sit ι St) {m : Limit → ℝ} (hm : ∀ j, 0 < m j) :
    D.hier.L (keepTo d) s -
        1 / D.hier.par.η * Real.logb 2 (1 + m .power / D.hier.VL (keepTo d) s) ≤
        levelL D.hier.par.η
          (D.hier.total (.power D.hier d) (D.hier.pay (D.besides κ ε d) q) q s m) ∧
      D.hier.total (D.concern κ ε d .steer) (D.hier.pay (D.besides κ ε d) q) q s m ≤
        D.hier.planned (D.concern κ ε d .steer) d s + m .steer ∧
      D.hier.endMem (D.hier.pay (D.besides κ ε d) q) q D.harmEnd s m ≤
        D.harmChance (keepTo d) s + m .harm := by
  have key : ∀ j, D.hier.KeepsAccount (D.hier.pay (D.besides κ ε d) q) q (fun m => ∀ j, 0 < m j)
      (fun _ => D.hier.excess (D.concern κ ε d j) d) fun m => m j :=
    fun j => Thrifty.keeps_plan hd (freePlan_excess hD.hier hd (D.concern κ ε d)) h hw hn hC hK j
  have h1 := promise_of_accounts (κ := κ) (ε := ε) (d := d) (up := D.hier.pay (D.besides κ ε d) q)
    (q := q) (I := fun m => ∀ j, 0 < m j) (left := fun j m => m j) hD hS hη hd key s (m := m) hm
  exact h1

omit [Fintype H] in
/-- **A most careful plan exists**: under it the chance of harm is the least one that the robot can
still reach. So the promise on harm of the earlier versions is the one for such a plan.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, their actions, the robot's actions, the
  names of the models, the states of each model, and the parts of a proposal: tasks of an overseer,
  present goals, types of the principal (implicit)
* `D`: the data of the rule (implicit)
* `[Nonempty Ar]`: the robot has an action
* `hD`: the laws of the data

The result is such a plan. -/
theorem exists_careful_plan [Nonempty Ar] (hD : D.Ok) : ∃ d : Sit ι St → Ar,
    (∀ s, D.hier.Moves s → d s ∈ D.hier.base.menuAt s) ∧
      ∀ s, D.harmChance (keepTo d) s = D.leastHarm s := by
  have h1 : ∀ s, ∃ a, D.hier.Moves s → a ∈ D.hier.base.menuAt s ∧
      D.hier.after D.leastHarm s a = D.leastHarm s := fun s => by
    by_cases hs : D.hier.Moves s
    · obtain ⟨a, ha, h⟩ := exists_lmin_eq (D.hier.after D.leastHarm s)
        (fun h => Finset.nonempty_iff_ne_empty.1 (hD.hier.menu s hs.1 hs.2)
          (Finset.toList_eq_nil.1 h))
      exact ⟨a, fun _ => ⟨Finset.mem_toList.1 ha, h.symm.trans (leastHarm_move hD hs).symm⟩⟩
    · exact ⟨Classical.arbitrary Ar, fun h => absurd h hs⟩
  choose d hd using h1
  have h2 : ∀ s, D.hier.Moves s → d s ∈ D.hier.base.menuAt s := fun s hs => (hd s hs).1
  refine ⟨d, h2, hier_induction hD.hier (T := fun s => D.harmChance (keepTo d) s = D.leastHarm s)
    (fun s μ hμ ih => ?_) (fun s hs he => ?_) (fun s hs ih => ?_)⟩
  · rw [leastHarm_hand hD hμ]
    exact (back_hand hD.hier _ _ _ hμ).trans (Meas.expect_congr fun s' hs' => ih s' hs')
  · rw [leastHarm_ended (ended_iff.2 ⟨hs, he⟩)]
    exact back_edge _ _ _ hs he
  · refine (endMean_move hD.hier D.harmEnd (keepTo d) hs).trans ?_
    rw [meanAct_keepTo (h2 s hs), ← (hd s hs).2]
    exact mean_congr (leads_move hD.hier hs (h2 s hs)) fun _ s' h => ih s' h

end HierProposal

end SafeAgents

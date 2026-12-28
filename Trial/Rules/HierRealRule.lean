import SafeAgents.Rules.ProposalCont
import Trial.Rules.HierSurePlays
import Trial.Rules.OverseerPlans

/-!
# A robot that assists within limits for what it will really do

The complete rule with default plans, accounts and foresight. The robot has one account for each
person, one for long-term power, one for what the overseer can prevent, and one for the harm. In
each situation it takes a lottery over its actions and pays for it in whole units; what the lottery
costs is measured against the default plan. It takes the pair that is best for what the person who
is helped wants, read for what the robot will really do later with what is left then.

* `HierProposal.realPrevent`: the chance that the overseer can prevent an outcome, for what the
  robot will really do. **`HierProposal.prevent_ge`**: with an account it falls below the one under
  the plan by at most what is left.
* `HierProposal.lotCost`: what a lottery costs in each account. `lotCosts`: these costs are sound.
* **`HierProposal.real_promise`**: the four promises, for every situation and any number of choices:
  for each person's power, for long-term power, for the overseer and for the harm.
* `HierProposal.realWish`: assistance and the present goal for what the robot will really do.
* **`HierProposal.exists_plansAhead`**: there is always a behaviour that follows the complete rule,
  and **`PlansAhead.promise`**: it keeps all promises. No condition on the situations is left.
-/

namespace SafeAgents

open Hierarchy Constrained Finset Responsibility

open HierProposal (meanAct)

variable {H A Ar B C Γ Θ ι J M : Type} {St : ι → Type}

namespace HierProposal

open OpenHier

variable (D : HierProposal H A Ar B Γ Θ ι St)

/-! ### What the overseer can really prevent -/

/-- **One step of the chance that the overseer can prevent an outcome**: the best order, given the
robot's lottery.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, their actions, the robot's actions, the
  parts of a proposal (tasks of an overseer, present goals, types of the principal), the names of
  the models, the states of each model (implicit)
* `D`: the data
* `p`: the probabilities of the robot's actions in this situation
* `s`: the situation
* `v`: the later values

The result is a number. -/
noncomputable def orderStep (p : Ar → ℝ) (s : Sit ι St) (v : Sit ι St → ℝ) : ℝ :=
  lmax (fun x => meanAct (D.hier.base.menuAt s) p fun a =>
    OpenHier.mean (fun i y => D.ordered i y a x) (fun _ => v) s) (D.ordersAt s)

/-- **The chance that the overseer can prevent an outcome**, for what a robot with a memory will
really do.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `M`, `St`: the players, their actions, the robot's actions,
  the parts of a proposal (tasks of an overseer, present goals, types of the principal), the names
  of the models, what the memory can hold, the states of each model (implicit)
* `D`: the data
* `c`: the outcome, a set of situations at the end
* `up`: how the memory changes after a situation
* `q`: the robot's behaviour, for each content of its memory

The result is a number. -/
noncomputable def realPrevent (c : Sit ι St → Bool) (up : M → Sit ι St → M)
    (q : M → Sit ι St → Ar → ℝ) : Sit ι St → M → ℝ :=
  D.hier.along up (fun s => if c s then 0 else 1) fun m s v => D.orderStep (q m s) s v

variable {D} {up : M → Sit ι St → M} {q : M → Sit ι St → Ar → ℝ} {d : Sit ι St → Ar}
  {c : Sit ι St → Bool}

/-- One step for the overseer reads later values only.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `M`, `St`: the players, their actions, the robot's actions,
  the parts of a proposal (tasks of an overseer, present goals, types of the principal), the names
  of the models, what the memory can hold, the states of each model (implicit)
* `D`: the data (implicit)
* `q`: the robot's behaviour, for each content of its memory (implicit)
* `hO`: the orders of the overseer make sense

The result says that the step reads later values only. -/
theorem orderStep_later (hO : D.OrdersOk) :
    D.hier.ReadsLater fun (m : M) s v => D.orderStep (q m s) s v := fun m s hs _ _ hv =>
  lmax_congr _ fun x hx => Finset.sum_congr rfl fun a ha => congrArg (q m s a * ·)
    (OpenHier.mean_congr (hO.leads s hs a ha x hx) fun _ s' h => hv s' h)

/-- What the overseer can prevent, as one step.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, their actions, the robot's actions, the
  parts of a proposal (tasks of an overseer, present goals, types of the principal), the names of
  the models, the states of each model (implicit)
* `D`: the data (implicit)
* `hO`: the orders of the overseer make sense
* `c`: the outcome, a set of situations at the end
* `p`: a behaviour that does not read the memory
* `s`, `hs`: a situation where the robot chooses

The result is an equation. -/
theorem canPrevent_step (hO : D.OrdersOk) (c : Sit ι St → Bool) (p : Sit ι St → Ar → ℝ)
    {s : Sit ι St} (hs : D.hier.Moves s) :
    D.canPrevent c p s = D.orderStep (p s) s (D.canPrevent c p) :=
  (back_move _ _ p hs).trans (orderStep_later (q := fun _ : Unit => p) hO () s hs _ _
    fun _ h => ite_eq_left h)

/-- **For a robot that does not read its memory** it is the number of the rule.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `M`, `St`: the players, their actions, the robot's actions,
  the parts of a proposal (tasks of an overseer, present goals, types of the principal), the names
  of the models, what the memory can hold, the states of each model (implicit)
* `D`, `hO`, `c`, `p`, `s`: as in `canPrevent_step`
* `up`: how the memory changes after a situation (implicit)
* `hD`: the laws of the data
* `m`: the memory

The result is an equation. -/
theorem realPrevent_plain (hD : D.Ok) (hO : D.OrdersOk) (c : Sit ι St → Bool)
    (p : Sit ι St → Ar → ℝ) (s : Sit ι St) :
    ∀ m : M, D.realPrevent c up (fun _ => p) s m = D.canPrevent c p s :=
  along_plain hD.hier (orderStep_later (q := fun _ : M => p) hO) s

/-- **What a lottery takes from the overseer**: how much less likely he or she can prevent the
outcome, if the robot draws once from the lottery and then keeps to the plan.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, their actions, the robot's actions, the
  parts of a proposal (tasks of an overseer, present goals, types of the principal), the names of
  the models, the states of each model (implicit)
* `D`: the data
* `d`: the default plan
* `c`: the outcome, a set of situations at the end
* `s`: the situation
* `p`: the probabilities of the robot's actions in this situation

The result is a number. -/
noncomputable def orderLoss (D : HierProposal H A Ar B Γ Θ ι St) (d : Sit ι St → Ar)
    (c : Sit ι St → Bool) (s : Sit ι St) (p : Ar → ℝ) : ℝ :=
  max 0 (D.canPrevent c (keepTo d) s - D.orderStep p s (D.canPrevent c (keepTo d)))

/-- **The promise for the overseer.** If the robot keeps an account of what its lotteries take from
the overseer for an outcome, the chance that this outcome can be prevented is in every situation at
most by `left` lower than under the plan.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `M`, `St`: the players, their actions, the robot's actions,
  the parts of a proposal (tasks of an overseer, present goals, types of the principal), the names
  of the models, what the memory can hold, the states of each model (implicit)
* `D`: the data (implicit)
* `up`: how the memory changes after a situation (implicit)
* `q`: the robot's behaviour, for each content of its memory (implicit)
* `d`: the default plan (implicit)
* `c`: the outcome, a set of situations at the end (implicit)
* `hD`: the laws of the data
* `hS`: its laws are laws of chances
* `hO`: the orders of the overseer make sense
* `I`, `left`, `hk`: which contents of the memory are admissible, and what is left in the account of
  the overseer for this outcome: the robot keeps it
* `s`: the situation
* `m`: the memory

The result is a lower bound for what the robot will really do. -/
theorem prevent_ge (hD : D.Ok) (hS : D.hier.Sound) (hO : D.OrdersOk)
    {I : M → Prop} {left : M → ℝ} (hk : D.hier.KeepsLot up q I (D.orderLoss d c) left)
        (s : Sit ι St) :
    ∀ m, I m → D.canPrevent c (keepTo d) s - left m ≤ D.realPrevent c up q s m := by
  refine hier_induction hD.hier
    (T := fun s => ∀ m, I m → D.canPrevent c (keepTo d) s - left m ≤ D.realPrevent c up q s m)
    (fun s μ hμ ih m hm => ?_) (fun s hs he m hm => ?_) (fun s hs ih m hm => ?_) s
  · have h1 : D.canPrevent c (keepTo d) s = Meas.expect μ (D.canPrevent c (keepTo d)) :=
      back_hand hD.hier _ _ _ hμ
    rw [realPrevent, along_hand hD.hier hμ m, h1]
    have h2 := Meas.expect_mono (hS.handed s μ hμ).1 fun s' hs' => ih s' hs' m hm
    have h3 := SafeAgents.expect_sub_fun μ (D.canPrevent c (keepTo d)) fun _ => left m
    rw [compound_expect_const, (hS.handed s μ hμ).2, mul_one] at h3
    exact (h3.symm.le).trans h2
  · rw [realPrevent, along_edge hs he m]
    have h1 : D.canPrevent c (keepTo d) s = if c s then 0 else 1 := back_edge _ _ _ hs he
    rw [h1]
    exact sub_le_self _ (hk.nonneg m hm)
  · rw [realPrevent, along_move (orderStep_later hO) hs m]
    have hm' := hk.stays m s hm hs
    have hq := hk.laws m s hm hs
    obtain ⟨x, hx, h1⟩ :=
      exists_lmax_eq (f := fun x => meanAct (D.hier.base.menuAt s) (q m s) fun a =>
      OpenHier.mean (fun i y => D.ordered i y a x) (fun _ => D.canPrevent c (keepTo d)) s)
        (hO.ne_nil s hs)
    have h2 : ∀ a ∈ D.hier.base.menuAt s,
        1 * OpenHier.mean (fun i y => D.ordered i y a x) (fun _ => D.canPrevent c (keepTo d)) s +
          (-left (up m s)) * 1 ≤ OpenHier.mean (fun i y => D.ordered i y a x)
            (fun _ s' => D.realPrevent c up q s' (up m s)) s := fun a ha => by
      match s, hs, ih, hm', ha, hx with
      | [], hs, _, _, _, _ => exact absurd hs.2 (by simp [atEdge])
      | ix :: up', hs, ih, hm', ha, hx =>
        have h3 : Meas.IsProb (D.ordered ix.1 ix.2 a x) := hO.prob ix up' hs a ha x hx
        have h4 := Meas.expect_mono h3.1 fun y hy =>
          ih _ (hO.leads (ix :: up') hs a ha x hx y hy) _ hm'
        have h5 := SafeAgents.expect_sub_fun (D.ordered ix.1 ix.2 a x)
          (fun y => D.canPrevent c (keepTo d) ((⟨ix.1, y.2⟩ : Σ i, St i) :: up'))
            fun _ => left (up m (ix :: up'))
        rw [compound_expect_const, h3.2, mul_one] at h5
        show 1 * Meas.expect _ _ + _ ≤ Meas.expect _ _
        rw [one_mul, mul_one, ← sub_eq_add_neg]
        exact h5.symm.le.trans h4
    have h3 := meanAct_mono hq h2
    rw [meanAct_lin _ _ _ (fun _ => (1 : ℝ)), meanAct_const hq, one_mul, mul_one] at h3
    have h4 : meanAct (D.hier.base.menuAt s) (q m s) (fun a => OpenHier.mean
        (fun i y => D.ordered i y a x) (fun _ s' => D.realPrevent c up q s' (up m s)) s) ≤
          D.orderStep (q m s) s fun s' => D.realPrevent c up q s' (up m s) := le_lmax _ hx
    have h5 : D.orderStep (q m s) s (D.canPrevent c (keepTo d)) = _ := h1
    have h6 : D.canPrevent c (keepTo d) s - D.orderStep (q m s) s (D.canPrevent c (keepTo d)) ≤
      D.orderLoss d c s (q m s) := le_max_right _ _
    have h7 := hk.pays m s hm hs
    refine le_trans ?_ h4
    linarith

/-! ### The accounts of the complete rule -/

/-- **What a lottery costs**, in the accounts of the complete rule: one for each person, one for
long-term power, one for the overseer (for the outcome that suffers most), and one for the harm.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, their actions, the robot's actions, the
  parts of a proposal (tasks of an overseer, present goals, types of the principal), the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: finitely many players
* `D`: the data
* `d`: the default plan

The result is a number. -/
noncomputable def lotCost [Fintype H] (D : HierProposal H A Ar B Γ Θ ι St) (d : Sit ι St → Ar) :
    H ⊕ Limit → Sit ι St → (Ar → ℝ) → ℝ
  | .inl h => D.hier.personLoss d h
  | .inr .power => fun s p =>
    meanAct (D.hier.base.menuAt s) p (D.hier.excess (.power D.hier d) d s)
  | .inr .steer => fun s p => max 0 (lmax (fun c => D.orderLoss d c s p) D.cells)
  | .inr .harm => fun s p =>
    meanAct (D.hier.base.menuAt s) p (D.hier.excess (.last D.harmEnd) d s)

/-- What a lottery costs depends continuously on it.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, their actions, the robot's actions, the
  parts of a proposal (tasks of an overseer, present goals, types of the principal), the names of
  the models, the states of each model (implicit)
* `D`: the data (implicit)
* `d`: the default plan (implicit)
* `[Fintype H]`: finitely many players
* `hS`: its laws are laws of chances
* `j`: a person or a limit
* `s`, `hs`: a situation in which the robot moves

The result is that the cost is continuous. -/
theorem lotCost_cont [Fintype H] (hS : D.hier.Sound) (j : H ⊕ Limit) {s : Sit ι St}
    (hs : D.hier.Moves s) : Continuous (D.lotCost d j s) := by
  have hm : ∀ f : Ar → ℝ, Continuous fun p : Ar → ℝ => meanAct (D.hier.base.menuAt s) p f :=
    fun f => continuous_finsetSum _ fun a _ => (continuous_apply a).mul continuous_const
  match j with
  | .inl h =>
    refine continuous_const.max (continuous_const.sub (Continuous.div_const ?_ _))
    match s, hs with
    | [], hs => exact absurd hs.2 (by simp [atEdge])
    | ix :: up, hs =>
      refine continuous_const.add (continuous_finsetSum _ fun y _ => Continuous.mul
        (continuous_const.mul ((Real.continuous_rpow_const hS.zeta.le).comp ?_)) continuous_const)
      exact continuous_finsetSum _ fun a _ => (continuous_apply a).mul continuous_const
  | .inr .power => exact hm _
  | .inr .steer =>
    have h1 : ∀ c, Continuous fun p => D.orderLoss d c s p := fun c =>
      continuous_const.max (continuous_const.sub
        (continuous_lminmax (l := D.ordersAt s) fun x _ => hm _).2)
    exact continuous_const.max (continuous_lminmax (l := D.cells) fun c _ => h1 c).2
  | .inr .harm => exact hm _

/-- **The costs are sound**: what the robot can afford forms a closed set, no cost is negative, and
the plan costs nothing.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, their actions, the robot's actions, the
  parts of a proposal (tasks of an overseer, present goals, types of the principal), the names of
  the models, the states of each model (implicit)
* `D`: the data (implicit)
* `d`: the default plan (implicit)
* `[Fintype H]`: finitely many players
* `hD`: the laws of the data
* `hS`: its laws are laws of chances
* `hO`: the orders of the overseer make sense
* `hd`: its action is on the menu

The result says that the costs are sound. -/
theorem lotCosts [Fintype H] (hD : D.Ok) (hS : D.hier.Sound) (hO : D.OrdersOk)
    (hd : ∀ s, D.hier.Moves s → d s ∈ D.hier.base.menuAt s) :
    D.hier.LotCosts d (D.lotCost d) where
  closed j _ hs c _ := closed_of_cont (lotCost_cont hS j hs).continuousOn c
  nonneg j s hs p hp := by
    match j with
    | .inl h => exact le_max_left _ _
    | .inr .power => exact Finset.sum_nonneg fun a _ => mul_nonneg (hp.1 a) (excess_nonneg s a)
    | .inr .steer => exact le_max_left _ _
    | .inr .harm => exact Finset.sum_nonneg fun a _ => mul_nonneg (hp.1 a) (excess_nonneg s a)
  plan j s hs := by
    match j with
    | .inl h => exact personLoss_plan hD.hier hS hd h hs
    | .inr .power => exact (meanAct_keepTo (hd s hs) _).trans (excess_plan hD.hier hs (hd s hs))
    | .inr .steer =>
      have h1 : ∀ c, D.orderLoss d c s (keepTo d s) = 0 := fun c => by
        rw [orderLoss, ← canPrevent_step hO c (keepTo d) hs, sub_self, max_self]
      show max 0 (lmax (fun c => D.orderLoss d c s (keepTo d s)) D.cells) = 0
      simp only [h1]
      by_cases h2 : D.cells = []
      · rw [h2]
        exact max_self _
      · obtain ⟨c, _, h3⟩ := exists_lmax_eq (f := fun _ : Sit ι St → Bool => (0 : ℝ)) h2
        rw [h3, max_self]
    | .inr .harm => exact (meanAct_keepTo (hd s hs) _).trans (excess_plan hD.hier hs (hd s hs))

/-- **The four promises, for what the robot will really do.** Let the robot keep the accounts of the
complete rule, with `left j` in account `j`, and never more than the share `δ < 1` in the account of
a person. Then in every situation, for any number of choices to come:

* each person keeps at least the share `1 − left` of the number `V` that he or she would have under
  the plan;
* long-term power is lower than under the plan by at most the bits of both allowances;
* the overseer can prevent each outcome with a chance that is lower than under the plan by at most
  `left`;
* the harm is more likely than under the plan by at most `left`.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `M`, `St`: the players, their actions, the robot's actions,
  the parts of a proposal (tasks of an overseer, present goals, types of the principal), the names
  of the models, what the memory can hold, the states of each model (implicit)
* `D`: the data (implicit)
* `up`: how the memory changes after a situation (implicit)
* `q`: the robot's behaviour, for each content of its memory (implicit)
* `d`: the default plan (implicit)
* `[Fintype H]`: finitely many players
* `[Nonempty H]`: there is a person
* `hD`: the laws of the data
* `hS`: its laws are laws of chances
* `hO`: the orders of the overseer make sense
* `hξ`, `hη`: the exponents of the groups and of the time are positive
* `hd`: its action is on the menu
* `I`: which contents of the memory are admissible (implicit)
* `left`, `hk`: what is left in each account; the robot keeps the accounts
* `δ`, `hδ`, `hl`: a share below 1 that no account of a person exceeds
* `s`: the situation
* `m`, `hm`: the memory; it is admissible

The result is the four promises, one after the other. -/
theorem real_promise [Fintype H] [Nonempty H] (hD : D.Ok) (hS : D.hier.Sound) (hO : D.OrdersOk)
    (hξ : 0 < D.hier.par.ξ) (hη : 0 < D.hier.par.η)
    (hd : ∀ s, D.hier.Moves s → d s ∈ D.hier.base.menuAt s) {I : M → Prop}
        {left : H ⊕ Limit → M → ℝ}
    (hk : ∀ j, D.hier.KeepsLot up q I (D.lotCost d j) (left j)) {δ : ℝ} (hδ : δ < 1)
    (hl : ∀ h m, I m → left (.inl h) m ≤ δ) (s : Sit ι St) (m : M) (hm : I m) :
    (∀ h, (1 - left (.inl h) m) * D.hier.V (keepTo d) h s ≤ D.hier.realV up q h s m) ∧
      D.hier.L (keepTo d) s -
        1 / D.hier.par.η * Real.logb 2 (1 + left (.inr .power) m / D.hier.VL (keepTo d) s) -
          Rough.bitsLost δ / D.hier.par.ζ ≤ D.hier.realL up q s m ∧
      (∀ c ∈ D.cells, D.canPrevent c (keepTo d) s - left (.inr .steer) m ≤
        D.realPrevent c up q s m) ∧
      D.hier.endMem (fun m s _ => up m s) q D.harmEnd s m ≤
        D.harmChance (keepTo d) s + left (.inr .harm) m := by
  refine ⟨fun h => (hk (.inl h)).person_ge hD.hier hS hd
    (fun m hm => (hl h m hm).trans hδ.le) s m hm,
    KeepsLot.real_level_ge hD.hier hS hξ hη hd (fun h => hk (.inl h)) hδ hl
      (hk (.inr .power)) s m hm,
      fun c hc => ?_, ?_⟩
  · refine prevent_ge hD hS hO ⟨(hk (.inr .steer)).laws, (hk (.inr .steer)).stays,
      (hk (.inr .steer)).nonneg, fun m s hm hs => ?_⟩ s m hm
    refine le_trans (add_le_add_left ?_ _) ((hk (.inr .steer)).pays m s hm hs)
    exact (le_lmax (fun c => D.orderLoss d c s (q m s)) hc).trans (le_max_right _ _)
  · have h1 := (hk (.inr .harm)).keepsAccount.planned_le hD.hier hS
      (fun _ _ => ⟨zero_le_one, le_rfl⟩) s m hm
    rw [total_last hD.hier, planned_last hD.hier hd] at h1
    exact h1

/-! ### Assistance for what the robot will really do -/

variable (D) in
/-- What a person of the type `θ` gets from now on, for what a robot with a memory will really do.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `M`, `St`: the players, their actions, the robot's actions,
  the parts of a proposal (tasks of an overseer, present goals, types of the principal), the names
  of the models, what the memory can hold, the states of each model (implicit)
* `D`: the data
* `θ`: the type of the principal, one that the robot thinks possible
* `up`: how the memory changes after a situation
* `q`: the robot's behaviour, for each content of its memory

The result is a number. -/
noncomputable def realUtility (θ : Θ) (up : M → Sit ι St → M) (q : M → Sit ι St → Ar → ℝ) :
    Sit ι St → M → ℝ :=
  D.hier.along up (D.edgeGain θ) fun m s v => meanAct (D.hier.base.menuAt s) (q m s) fun a =>
    OpenHier.mean (fun i x => D.given θ i x a)
      (fun t s' => expFactor D.rate t * (D.gain θ s' + v s')) s

variable (D) in
/-- **How much an action assists**, for what the robot will really do later with the memory `m` that
it has then.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `M`, `St`: the players, their actions, the robot's actions,
  the parts of a proposal (tasks of an overseer, present goals, types of the principal), the names
  of the models, what the memory can hold, the states of each model (implicit)
* `D`, `up`, `q`, `m`, `s`: as in `prevent_ge`
* `a`: an action of the menu

The result is a number. -/
noncomputable def realAssist (up : M → Sit ι St → M) (q : M → Sit ι St → Ar → ℝ) (m : M)
    (s : Sit ι St) (a : Ar) : ℝ :=
  ∑ θ ∈ D.types, D.belief s θ * OpenHier.mean (fun i x => D.given θ i x a)
    (fun t s' => expFactor D.rate t * (D.gain θ s' + D.realUtility θ up q s' m)) s

variable (D) in
/-- The discounted chance that the principal reaches a goal, for what a robot with a memory will
really do.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `M`, `St`: the players, their actions, the robot's actions,
  the parts of a proposal (tasks of an overseer, present goals, types of the principal), the names
  of the models, what the memory can hold, the states of each model (implicit)
* `D`: the data
* `γ`: the goal
* `up`: how the memory changes after a situation
* `q`: the robot's behaviour, for each content of its memory

The result is a number. -/
noncomputable def realAttain (γ : Γ) (up : M → Sit ι St → M) (q : M → Sit ι St → Ar → ℝ) :
    Sit ι St → M → ℝ :=
  D.hier.along up (fun s => if D.met γ s then 1 else 0) fun m s v => if D.met γ s then 1 else
    meanAct (D.hier.base.menuAt s) (q m s) fun a => D.step γ a v s

variable (D) in
/-- The same after an action, for the present goal and with the memory `m` that the robot has then.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `M`, `St`: the players, their actions, the robot's actions,
  the parts of a proposal (tasks of an overseer, present goals, types of the principal), the names
  of the models, what the memory can hold, the states of each model (implicit)
* `D`, `up`, `q`, `m`, `s`: as in `prevent_ge`
* `a`: an action of the menu

The result is a number. -/
noncomputable def realReach (up : M → Sit ι St → M) (q : M → Sit ι St → Ar → ℝ) (m : M)
    (s : Sit ι St) (a : Ar) : ℝ :=
  D.step (D.goal s) a (fun s' => D.realAttain (D.goal s) up q s' m) s

variable (D) in
/-- **What the robot wishes for an action**: `α` times how much it assists, minus `g` times what is
missing for the present goal, both for what the robot will really do later with the memory `m`.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `M`, `St`: the players, their actions, the robot's actions,
  the parts of a proposal (tasks of an overseer, present goals, types of the principal), the names
  of the models, what the memory can hold, the states of each model (implicit)
* `D`: the data
* `α`, `g`: the strengths of the assistance and of the present goal
* `up`: how the memory changes after a situation
* `q`: the robot's behaviour, for each content of its memory
* `m`: the memory after the choice
* `s`: the situation
* `a`: an action of the menu

The result is a number. -/
noncomputable def realWish (α g : ℝ) (up : M → Sit ι St → M) (q : M → Sit ι St → Ar → ℝ) (m : M)
    (s : Sit ι St) (a : Ar) : ℝ :=
  α * D.realAssist up q m s a - g * max 0 (D.enough s - D.realReach up q m s a)

/-- One step of the utility reads later values only.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `M`, `St`: the players, their actions, the robot's actions,
  the parts of a proposal (tasks of an overseer, present goals, types of the principal), the names
  of the models, what the memory can hold, the states of each model (implicit)
* `D`: the data (implicit)
* `q`: the robot's behaviour, for each content of its memory (implicit)
* `hD`: the laws of the data
* `θ`, `hθ`: the type of the principal, one that the robot thinks possible

The result says that the step reads later values only. -/
theorem utility_later (hD : D.Ok) {θ : Θ} (hθ : θ ∈ D.types) : D.hier.ReadsLater
    fun (m : M) s v => meanAct (D.hier.base.menuAt s) (q m s) fun a =>
      OpenHier.mean (fun i x => D.given θ i x a)
        (fun t s' => expFactor D.rate t * (D.gain θ s' + v s')) s := fun m s hs _ _ hv =>
  Finset.sum_congr rfl fun a ha => congrArg (q m s a * ·)
    (OpenHier.mean_congr (hD.given θ hθ s hs a ha) fun _ s' h => by rw [hv s' h])

/-- One step of the chance to reach a goal reads later values only.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `M`, `St`: the players, their actions, the robot's actions,
  the parts of a proposal (tasks of an overseer, present goals, types of the principal), the names
  of the models, what the memory can hold, the states of each model (implicit)
* `D`: the data (implicit)
* `q`: the robot's behaviour, for each content of its memory (implicit)
* `hD`: the laws of the data
* `γ`: the goal

The result says that the step reads later values only. -/
theorem attain_later (hD : D.Ok) (γ : Γ) : D.hier.ReadsLater
    fun (m : M) s v => if D.met γ s then 1 else
      meanAct (D.hier.base.menuAt s) (q m s) fun a => D.step γ a v s := fun m s hs v v' hv => by
  have h1 : (meanAct (D.hier.base.menuAt s) (q m s) fun a => D.step γ a v s) =
      meanAct (D.hier.base.menuAt s) (q m s) fun a => D.step γ a v' s :=
    Finset.sum_congr rfl fun a _ => congrArg (q m s a * ·) (step_congr hD γ a hs hv)
  simp only [h1]

/-- **What the robot wishes reads its later choices only.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `M`, `St`: the players, their actions, the robot's actions,
  the parts of a proposal (tasks of an overseer, present goals, types of the principal), the names
  of the models, what the memory can hold, the states of each model (implicit)
* `D`: the data (implicit)
* `up`: how the memory changes after a situation (implicit)
* `q`: the robot's behaviour, for each content of its memory (implicit)
* `hD`: the laws of the data
* `α`, `g`: the strengths of the assistance and of the present goal
* `up'`, `q'`, `h`: another robot that does the same in later situations
* `s`, `hs`: a situation where the robot chooses
* `m`: the memory
* `a`, `ha`: an action of the menu

The result is an equation. -/
theorem realWish_below (hD : D.Ok) (α g : ℝ) {up' : M → Sit ι St → M} {q' : M → Sit ι St → Ar → ℝ}
    {s : Sit ι St} (hs : D.hier.Moves s) (h : ∀ m s', D.hier.Moves s' →
      D.hier.base.rank s' < D.hier.base.rank s → up m s' = up' m s' ∧ q m s' = q' m s') (m : M)
          {a : Ar}
    (ha : a ∈ D.hier.base.menuAt s) : D.realWish α g up q m s a = D.realWish α g up' q' m s a := by
  have h1 : D.realAssist up q m s a = D.realAssist up' q' m s a :=
    Finset.sum_congr rfl fun θ hθ => congrArg (D.belief s θ * ·)
      (OpenHier.mean_congr (hD.given θ hθ s hs a ha) fun _ s' hs' => by
        rw [show D.realUtility θ up q s' m = D.realUtility θ up' q' s' m from
          along_below hD.hier (utility_later hD hθ) (utility_later hD hθ)
            (fun m s'' h1 h2 => ⟨(h m s'' h1 h2).1, fun v => by rw [(h m s'' h1 h2).2]⟩) s' hs' m])
  have h2 : D.realReach up q m s a = D.realReach up' q' m s a :=
    step_congr hD (D.goal s) a hs fun s' hs' =>
      along_below hD.hier (attain_later hD _) (attain_later hD _)
        (fun m s'' h1 h2 => ⟨(h m s'' h1 h2).1, fun v => by rw [(h m s'' h1 h2).2]⟩) s' hs' m
  rw [realWish, realWish, h1, h2]

/-- For a robot that does not read its memory the utility is the one of the rule.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `M`, `St`: the players, their actions, the robot's actions,
  the parts of a proposal (tasks of an overseer, present goals, types of the principal), the names
  of the models, what the memory can hold, the states of each model (implicit)
* `D`, `up`, `hD`, `s`, `m`: as in `prevent_ge`
* `θ`, `hθ`: the type of the principal, one that the robot thinks possible
* `p`: a behaviour that does not read the memory

The result is an equation. -/
theorem realUtility_plain (hD : D.Ok) {θ : Θ} (hθ : θ ∈ D.types) (p : Sit ι St → Ar → ℝ)
    (s : Sit ι St) (m : M) : D.realUtility θ up (fun _ => p) s m = D.utility θ p s :=
  along_plain (st := fun q s v => meanAct (D.hier.base.menuAt s) q fun a =>
    OpenHier.mean (fun i x => D.given θ i x a)
      (fun t s' => expFactor D.rate t * (D.gain θ s' + v s')) s) hD.hier
        (utility_later (q := fun _ : M => p) hD hθ) s m

/-- For a robot that does not read its memory the chance to reach a goal is the one of the rule.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `M`, `St`: the players, their actions, the robot's actions,
  the parts of a proposal (tasks of an overseer, present goals, types of the principal), the names
  of the models, what the memory can hold, the states of each model (implicit)
* `D`, `up`, `hD`, `s`, `m`: as in `prevent_ge`
* `γ`: the goal
* `p`: a behaviour that does not read the memory

The result is an equation. -/
theorem realAttain_plain (hD : D.Ok) (γ : Γ) (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (m : M) :
    D.realAttain γ up (fun _ => p) s m = D.attain γ p s :=
  along_plain (st := fun q s v => if D.met γ s then 1 else
    meanAct (D.hier.base.menuAt s) q fun a => D.step γ a v s) hD.hier
      (attain_later (q := fun _ : M => p) hD γ) s m

/-- **For a robot that does not read its memory** it is the wish of the rule.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `M`, `St`: the players, their actions, the robot's actions,
  the parts of a proposal (tasks of an overseer, present goals, types of the principal), the names
  of the models, what the memory can hold, the states of each model (implicit)
* `D`, `up`, `hD`, `α`, `g`, `m`, `s`, `hs`, `a`, `ha`: as in `realWish_below`
* `[Fintype H]`: finitely many players
* `p`: a behaviour that does not read the memory

The result is an equation. -/
theorem realWish_plain [Fintype H] (hD : D.Ok) (α g : ℝ) (p : Sit ι St → Ar → ℝ) (m : M)
    {s : Sit ι St} (hs : D.hier.Moves s) {a : Ar} (ha : a ∈ D.hier.base.menuAt s) :
    D.realWish α g up (fun _ => p) m s a = D.wish α g p s a := by
  have h2 : D.realAssist up (fun _ => p) m s a = D.assist p s a :=
    Finset.sum_congr rfl fun θ hθ => congrArg (D.belief s θ * ·)
      (OpenHier.mean_congr (hD.given θ hθ s hs a ha) fun _ s' _ => by
        rw [realUtility_plain hD hθ p s' m])
  have h3 : D.realReach up (fun _ => p) m s a = D.reach p s a :=
    step_congr hD (D.goal s) a hs fun s' _ => realAttain_plain hD _ p s' m
  rw [realWish, h2, h3, wish]

/-! ### The complete rule -/

/-- **The complete rule**: the robot assists within limits, plans what it spends, and knows what it
will really do. In each situation it takes a lottery and a payment in whole units that covers what
the lottery costs in each account; and it takes the pair whose lottery has the greatest sum of the
mean wish and the entropy, where the wish reads what the robot will really do later with what is
left then. The costs `y` are given by the designer; `lotCost` lists those that the four promises
need.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the players, their actions, the robot's actions,
  the parts of a proposal (tasks of an overseer, present goals, types of the principal), the names
  of the models, the names of the accounts, the states of each model (implicit)
* `D`: the data
* `u`: what one unit of each account is worth
* `y`: what a lottery costs in each account
* `α`, `g`: the strengths of the assistance and of the present goal
* `f`: the behaviour: a lottery and a payment for what is left and a situation

The result is a proposition. -/
def PlansAhead (D : HierProposal H A Ar B Γ Θ ι St) (u : J → ℝ) (y : J → Sit ι St → (Ar → ℝ) → ℝ)
    (α g : ℝ) (f : (J → ℕ) → Sit ι St → (Ar → ℝ) × (J → ℕ)) : Prop :=
  D.hier.Plans u y (fun f m s p k => lotteryWorth (D.hier.base.menuAt s)
    (D.realWish α g (fun m s j => m j - (f m s).2 j) (fun m s => (f m s).1)
        (fun j => m j - k j) s) p) f

/-- **There is always a behaviour that follows the complete rule**, for any sound costs.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the players, their actions, the robot's actions,
  the parts of a proposal (tasks of an overseer, present goals, types of the principal), the names
  of the models, the names of the accounts, the states of each model (implicit)
* `D`: the data (implicit)
* `d`: the default plan (implicit)
* `[Fintype J]`: finitely many limits
* `hD`: the laws of the data
* `y`: what a lottery costs in each account (implicit)
* `hy`: what a lottery costs in each account; the costs are sound
* `hd`: its action is on the menu
* `u`: what one unit of each account is worth (implicit)
* `hu`: no unit has a negative worth
* `α`, `g`: the strengths of the assistance and of the present goal

The result is the existence of such a behaviour. -/
theorem exists_plansAhead [Fintype J] (hD : D.Ok) {y : J → Sit ι St → (Ar → ℝ) → ℝ}
    (hy : D.hier.LotCosts d y) (hd : ∀ s, D.hier.Moves s → d s ∈ D.hier.base.menuAt s) {u : J → ℝ}
    (hu : ∀ j, 0 ≤ u j) (α g : ℝ) : ∃ f, D.PlansAhead u y α g f :=
  exists_plans hy hd hu
    (fun _ _ _ _ _ => (lotteryWorth_cont _ _).continuousOn) fun _ _ _ _ hs h p _ =>
      Finset.sum_congr rfl fun a ha => congrArg (p a * · + _)
        (realWish_below hD α g hs (fun m s' _ h2 => ⟨funext fun j => by rw [h m s' h2],
          by rw [h m s' h2]⟩) _ ha)

variable {u : J → ℝ} {y : J → Sit ι St → (Ar → ℝ) → ℝ} {α g : ℝ}
  {f : (J → ℕ) → Sit ι St → (Ar → ℝ) × (J → ℕ)}

/-- **The four promises of the complete rule.** Let `m₀ j` units be in account `j` at the start,
each worth `u j`. Let there be accounts that charge at least what `lotCost` lists; one account can
serve several entries of the list. Let the accounts of the persons hold at most the share `δ < 1`.
Then in every situation, with whatever is left then, and for any number of choices to come, what the
robot will really do keeps the four promises of `real_promise`. Nothing has to be supposed about the
situations.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the players, their actions, the robot's actions,
  the parts of a proposal (tasks of an overseer, present goals, types of the principal), the names
  of the models, the names of the accounts, the states of each model (implicit)
* `D`: the data (implicit)
* `d`: the default plan (implicit)
* `u`: what one unit of each account is worth (implicit)
* `y`: what a lottery costs in each account (implicit)
* `α`, `g`: the strengths of the assistance and of the present goal (implicit)
* `f`: the behaviour: a lottery and a payment for what is left and a situation (implicit)
* `[Fintype H]`: finitely many players
* `[Nonempty H]`: there is a person
* `h`: the robot follows the complete rule
* `hD`: the laws of the data
* `hS`: its laws are laws of chances
* `hO`: the orders of the overseer make sense
* `hξ`, `hη`: the exponents of the groups and of the time are positive
* `hd`: its action is on the menu
* `hu`: no unit has a negative worth
* `acc`, `hy`: the account that serves each entry of `lotCost`; it charges at least as much
* `m₀`: how many units are in each account at the start (implicit)
* `δ`, `hδ`, `hm₀`: a share below 1 that the account of no person exceeds
* `s`: the situation
* `m`, `hm`: how many units are left, not more than at the start

The result is the four promises, one after the other. -/
theorem PlansAhead.promise [Fintype H] [Nonempty H] (h : D.PlansAhead u y α g f) (hD : D.Ok)
    (hS : D.hier.Sound) (hO : D.OrdersOk) (hξ : 0 < D.hier.par.ξ) (hη : 0 < D.hier.par.η)
    (hd : ∀ s, D.hier.Moves s → d s ∈ D.hier.base.menuAt s) (hu : ∀ j, 0 ≤ u j)
        {acc : H ⊕ Limit → J}
    (hy : ∀ i s, D.hier.Moves s → ∀ p ∈ lawsOn (D.hier.base.menuAt s).toList,
      D.lotCost d i s p ≤ y (acc i) s p) {m₀ : J → ℕ} {δ : ℝ} (hδ : δ < 1)
    (hm₀ : ∀ h, u (acc (.inl h)) * m₀ (acc (.inl h)) ≤ δ) (s : Sit ι St) {m : J → ℕ}
    (hm : ∀ j, m j ≤ m₀ j) :
    (∀ h, (1 - u (acc (.inl h)) * m (acc (.inl h))) * D.hier.V (keepTo d) h s ≤
        D.hier.realV (fun m s j => m j - (f m s).2 j) (fun m s => (f m s).1) h s m) ∧
      D.hier.L (keepTo d) s - 1 / D.hier.par.η *
          Real.logb 2 (1 + u (acc (.inr .power)) * m (acc (.inr .power)) / D.hier.VL (keepTo d) s) -
        Rough.bitsLost δ / D.hier.par.ζ ≤
          D.hier.realL (fun m s j => m j - (f m s).2 j) (fun m s => (f m s).1) s m ∧
      (∀ c ∈ D.cells, D.canPrevent c (keepTo d) s - u (acc (.inr .steer)) * m (acc (.inr .steer)) ≤
        D.realPrevent c (fun m s j => m j - (f m s).2 j) (fun m s => (f m s).1) s m) ∧
      D.hier.endMem (fun m s _ j => m j - (f m s).2 j) (fun m s => (f m s).1) D.harmEnd s m ≤
        D.harmChance (keepTo d) s + u (acc (.inr .harm)) * m (acc (.inr .harm)) :=
  real_promise hD hS hO hξ hη hd (fun i => (Plans.keeps hu h m₀ (acc i)).mono (hy i)) hδ
    (fun h _ hm => (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (hm (acc (.inl h)))) (hu _)).trans
      (hm₀ h))
      s m hm

/-- **Whatever people do**: if an account charges what the worst people could make of the lottery,
the chance of the outcome is at most the one under the plan with the worst people, plus what was in
the account.

* `H`, `A`, `Ar`, `B`, `C`, `Γ`, `Θ`, `ι`, `J`, `St`: the players, their actions, the robot's
  actions, the tasks of an overseer, what people can do in one move, the present goals and the types
  of the principal, the names of the models, the names of the accounts, the states of each model
  (implicit)
* `D`: the data (implicit)
* `d`: the default plan (implicit)
* `u`: what one unit of each account is worth (implicit)
* `y`: what a lottery costs in each account (implicit)
* `α`, `g`: the strengths of the assistance and of the present goal (implicit)
* `f`: the behaviour: a lottery and a payment for what is left and a situation (implicit)
* `R`: what people may do in each situation, and the law of the move for each of it (implicit)
* `ν`, `hν`: what people really do, for all that has happened; it is among what they may do
* `e`: the outcome, a number at the end of the play (implicit)
* `h`: the robot follows the complete rule
* `hD`: the laws of the data
* `hS`: its laws are laws of chances
* `hR`: the laws of what people may do are probabilities, and lead on
* `hu`: no unit has a negative worth
* `j`: the account (implicit)
* `hy`: the account charges at least the mean of what the worst people could make of each action
* `m`: how many units are left
* `s`: the situation

The result is a bound that does not contain the number of choices. -/
theorem PlansAhead.play_le {R : Reactions ι St Ar C} {ν : HierPeople ι St Ar C} {e : Sit ι St → ℝ}
    (h : D.PlansAhead u y α g f) (hD : D.Ok) (hS : D.hier.Sound) (hR : R.Ok D.hier)
    (hν : R.Within D.hier ν) (hu : ∀ j, 0 ≤ u j) {j : J}
    (hy : ∀ s, D.hier.Moves s → ∀ p ∈ lawsOn (D.hier.base.menuAt s).toList,
      meanAct (D.hier.base.menuAt s) p (D.hier.planRise R e d s) ≤ y j s p)
    (m : J → ℕ) (s : Sit ι St) :
    D.hier.playPast R ν (fun past s =>
      (f (memory (fun m s _ j => m j - (f m s).2 j) m past) s).1) e s
      [] ≤ D.hier.planWorst R e d s + u j * m j :=
  ((Plans.keeps hu h m j).mono hy).play_le_plan hD.hier hS hR hν m (fun _ => le_rfl) s

/-- **All costs in one table**: those of `lotCost`, then what the worst people could make of the
lottery on average, and then by how much the dearest action that can come out raises the risk more
than the plan does.

* `H`, `A`, `Ar`, `B`, `C`, `Γ`, `Θ`, `ι`, `St`: the players, their actions, the robot's actions,
  the tasks of an overseer, what people can do in one move, the present goals and the types of the
  principal, the names of the models, the states of each model (implicit)
* `[Fintype H]`: finitely many players
* `D`: the data
* `R`: what people may do in each situation, and the law of the move for each of it
* `d`: the default plan

The result is a number. -/
noncomputable def fullCost [Fintype H] (D : HierProposal H A Ar B Γ Θ ι St)
    (R : Reactions ι St Ar C)
    (d : Sit ι St → Ar) : (H ⊕ Limit) ⊕ Bool → Sit ι St → (Ar → ℝ) → ℝ :=
  Sum.elim (D.lotCost d) fun b => if b then D.hier.dearest (beyond (D.hier.worstRise R D.harmEnd) d)
    else fun s p => meanAct (D.hier.base.menuAt s) p (D.hier.planRise R D.harmEnd d s)

/-- **These costs are sound, too**, for any plan. So there is always a behaviour that follows the
complete rule with all these accounts (`exists_plansAhead`), and it keeps all the promises of this
file.

* `H`, `A`, `Ar`, `B`, `C`, `Γ`, `Θ`, `ι`, `St`: the players, their actions, the robot's actions,
  the tasks of an overseer, what people can do in one move, the present goals and the types of the
  principal, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `d`: the default plan (implicit)
* `[Fintype H]`: finitely many players
* `hD`: the laws of the data
* `hS`: its laws are laws of chances
* `hO`: the orders of the overseer make sense
* `R`: what people may do in each situation, and the law of the move for each of it (implicit)
* `hR`: the laws of what people may do are probabilities, and lead on
* `hd`: its action is on the menu

The result says that the costs are sound. -/
theorem fullCosts [Fintype H] (hD : D.Ok) (hS : D.hier.Sound) (hO : D.OrdersOk)
    {R : Reactions ι St Ar C} (hR : R.Ok D.hier)
        (hd : ∀ s, D.hier.Moves s → d s ∈ D.hier.base.menuAt s) :
    D.hier.LotCosts d (D.fullCost R d) := by
  refine (lotCosts hD hS hO hd).both
      ⟨fun b s hs c hc => ?_, fun b s hs p hp => ?_, fun b s hs => ?_⟩
  · cases b with
    | true => exact dearest_closed (hD.hier.menu s hs.1 hs.2) hc
    | false => exact closed_of_cont (continuous_finsetSum _ fun a _ =>
        (continuous_apply a).mul continuous_const).continuousOn c
  · cases b with
    | true => exact le_max_left _ _
    | false => exact Finset.sum_nonneg fun a _ => mul_nonneg (hp.1 a) (le_max_left _ _)
  · cases b with
    | true => exact dearest_plan (hD.hier.menu s hs.1 hs.2) (beyond_plan _ s)
    | false => exact (meanAct_keepTo (hd s hs) _).trans (freePlan_rise hR hd () s hs).2

variable [DecidableEq (Sit ι St)] {L : Type} [DecidableEq L] {F : Finset (Sit ι St)}
  {R : Reactions ι St Ar C}
  {ag : OwnerMap ((D.hier.rounds R F D.harmful).peopleSig fun x => D.hier.roundMay R.may x.1) L}
  {G : Responsibility.Group L} {IM : InfoModel L
    ((D.hier.rounds R F D.harmful).peopleSig fun x => D.hier.roundMay R.may x.1) {s // s ∈ F} ℝ}

/-- **The robot's degree of responsibility in every single play**, whatever people do: if an account
charges for the dearest action that can come out, by how much it raises the risk more than the plan
does, then the degree is at most what is due to the plan's actions in the situations of the play,
plus what was in the account. For the four readings of the `Responsibility` library, one after the
other.

* `H`, `A`, `Ar`, `B`, `C`, `Γ`, `Θ`, `ι`, `J`, `St`: the players, their actions, the robot's
  actions, the tasks of an overseer, what people can do in one move, the present goals and the types
  of the principal, the names of the models, the names of the accounts, the states of each model
  (implicit)
* `D`: the data (implicit)
* `d`: the default plan (implicit)
* `u`: what one unit of each account is worth (implicit)
* `y`: what a lottery costs in each account (implicit)
* `α`, `g`: the strengths of the assistance and of the present goal (implicit)
* `f`: the behaviour: a lottery and a payment for what is left and a situation (implicit)
* `[DecidableEq (Sit ι St)]`: equality of situations is decided
* `L`, `ag`: the names of those who act, and who takes which choice (implicit)
* `[DecidableEq L]`: two of those who act can be told apart
* `F`, `hF`: finitely many situations that contain all that can follow
* `R`: what people may do in each situation, and the law of the move for each of it (implicit)
* `G`, `hG`, `hP`: the group whose degree is measured: the robot belongs to it, the people do not
* `IM`, `hIM`: what those who act know; they can tell the situations apart
* `h`: the robot follows the complete rule
* `hD`: the laws of the data
* `hS`: its laws are laws of chances
* `hu`: no unit has a negative worth
* `j`: the account (implicit)
* `z`, `hy`: by how much an action raises the risk; the account charges at least what the dearest
  action that can come out costs beyond the plan
* `hR`: the laws of what people may do are probabilities, and lead on
* `n`, `hn`: a bound on the number of steps to come
* `x`: the situation at the start (implicit)
* `p`: a play to its end
* `m`: how many units are left (implicit)
* `hc`: the robot can choose the actions of this play

The result is four bounds, one for each reading. -/
theorem PlansAhead.degree_le (h : D.PlansAhead u y α g f) (hD : D.Ok) (hS : D.hier.Sound)
    (hu : ∀ j, 0 ≤ u j) {j : J} {z : Sit ι St → Ar → ℝ}
    (hy : ∀ s, D.hier.Moves s → ∀ p ∈ lawsOn (D.hier.base.menuAt s).toList,
      D.hier.dearest (beyond z d) s p ≤ y j s p)
    (hR : R.Ok D.hier) (hF : D.hier.Closed R F) (hG : ∀ x, ag (.inl x) ∈ G)
    (hP : ∀ x, ag (.inr x) ∉ G) (hIM : KeepsLabels IM) {n : ℕ} {x : {s // s ∈ F}}
    (hn : D.hier.base.rank x.1 ≤ n) (p : Path (D.hier.playTree R F D.harmful n x)) {m : J → ℕ}
    (hc : CanDraw (fun m s j => m j - (f m s).2 j) (fun m s => (f m s).1) m
      (D.hier.choicesTo R F D.harmful p)) :
    (z = D.hier.helpRise R (atHarm D.harmful) →
      Rb_lbods ag G (D.hier.rounds R F D.harmful).harmEvent (D.hier.playTree R F D.harmful n x) p ≤
        ((D.hier.choicesTo R F D.harmful p).map fun c => z c.1 (d c.1)).sum + u j * m j) ∧
    (z = D.hier.worstRise R (atHarm D.harmful) →
      Rb_quwods IM ag G (D.hier.rounds R F D.harmful).harmEvent
        (D.hier.playTree R F D.harmful n x) p ≤
        ((D.hier.choicesTo R F D.harmful p).map fun c => z c.1 (d c.1)).sum + u j * m j) ∧
    (z = D.hier.riskRise R (atHarm D.harmful) →
      Rb_odquws IM ag G (D.hier.rounds R F D.harmful).harmEvent
        (D.hier.playTree R F D.harmful n x) p ≤
        ((D.hier.choicesTo R F D.harmful p).map fun c => z c.1 (d c.1)).sum + u j * m j) ∧
    (z = D.hier.excessRise R (atHarm D.harmful) →
      Rb_odquwns IM ag G (D.hier.rounds R F D.harmful).harmEvent
        (D.hier.playTree R F D.harmful n x) p ≤
          ((D.hier.choicesTo R F D.harmful p).map fun c => z c.1 (d c.1)).sum + u j * m j) :=
  ((Plans.keeps hu h m j).mono hy).degree_le hD.hier hS hR hF hG hP hIM hn p (fun _ => le_rfl) hc

end HierProposal

end SafeAgents

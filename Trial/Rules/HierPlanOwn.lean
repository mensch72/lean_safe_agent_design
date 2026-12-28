import Trial.Rules.HierBudget
import Trial.Rules.HierDoing

/-!
# The action of a plan as the reference, and the robot's own behaviour later on

The limits of the rule that assists within limits need references: a level of long-term power, a
level of what the overseer cannot prevent, and a chance of harm. Here an action is compared with the
action of a default plan `d` in the same situation, for example "do nothing", and later the robot
goes on with its own behaviour in both cases.

* **`HierProposal.plan_exactly_one`**: exactly one behaviour follows the rule with these references.
  They read later choices only.
* **`HierProposal.plan_no_pull`**: the action of the plan costs nothing, and the limits never speak
  for another action against it.
* **`HierProposal.plan_harm_le`**: harm is at most as likely as under the plan, plus `C / b` for
  each choice, where `C` is a budget of one choice and `b` the strength of the limit. Nothing is
  asked of the situations.
* **`OpenHier.own_split`**: the reason. The difference between any behaviour and a plan is the sum,
  over the plays *of the plan*, of how much worse the choice of the robot is than the action of the
  plan.

The sum runs over the plays of the plan and not over those of the robot. So an account that pays for
these charges while the robot acts promises nothing for many choices (`Ladder.own_account_fails` in
`Trial/Rules/SideEffects.lean`). An account has to compare with the plan itself, as
`OpenHier.excess` does.

If the present level `L(s)` is the reference, an action is charged if and only if it is worse than
what the robot itself does on average (`HierProposal.present_charge_iff`, for moves that take no
time). So doing nothing is charged there, too, if the robot is likely to do something better.

That two behaviours differ by a sum of one-step costs is the performance-difference lemma of Kakade
and Langford (2002).
-/

namespace SafeAgents

open Hierarchy Constrained Finset
open HierProposal (meanAct)

variable {H A Ar B Γ Θ ι : Type} {St : ι → Type}

namespace OpenHier

/-! ### The difference to a plan, step by step -/

/-- **What a behaviour adds up to on average**, for a robot without a memory.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models
* `c`: what is added up over a play
* `p`: the robot's behaviour
* `s`: the situation

The result is a number. -/
noncomputable def own (N : OpenHier H A Ar ι St) (c : Tally ι St Ar) (p : Sit ι St → Ar → ℝ)
    (s : Sit ι St) : ℝ :=
  N.total c (fun _ _ _ => ()) (fun _ => p) s ()

/-- **How much worse the present choice is than the action of the plan**, given what the robot does
later.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models
* `c`: what is added up over a play
* `p`: the robot's behaviour
* `d`: the default plan: one action for each situation
* `s`: the situation

The result is a number. -/
noncomputable def ownGap (N : OpenHier H A Ar ι St) (c : Tally ι St Ar) (p : Sit ι St → Ar → ℝ)
    (d : Sit ι St → Ar) (s : Sit ι St) : ℝ :=
  N.own c p s - N.moveMean (fun D s' => c.during s (d s) D + c.fade D * N.own c p s') s (d s)

/-- The gaps as something that adds up over a play.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models
* `c`: what is added up over a play
* `p`: the robot's behaviour
* `d`: the default plan: one action for each situation

The result says how the gaps are added up. -/
noncomputable def gaps (N : OpenHier H A Ar ι St) (c : Tally ι St Ar) (p : Sit ι St → Ar → ℝ)
    (d : Sit ι St → Ar) : Tally ι St Ar where
  during s _ _ := N.ownGap c p d s
  fade := c.fade
  atEnd _ := 0

variable {N : OpenHier H A Ar ι St} {c : Tally ι St Ar} {p : Sit ι St → Ar → ℝ} {d : Sit ι St → Ar}

/-- One step of the difference, for one law of the next move.

* `X`, `μ`, `hμ`: what can come next, and its law of chances
* `A`, `F`, `W`, `P`, `G`: what a move adds, the discount, and the later sum, value of the plan and
  sum of the gaps (implicit)
* `g`: the gap now (implicit)
* `h`: the equation holds later

The result is an equation. -/
theorem gap_step {X : Type} {μ : Meas ℝ X} (hμ : Meas.mass μ = 1) {A F W P G : X → ℝ} {g : ℝ}
    (h : ∀ y ∈ μ.support, W y = P y + G y) :
    g + Meas.expect μ (fun y => A y + F y * W y) =
      Meas.expect μ (fun y => A y + F y * P y) + Meas.expect μ fun y => g + F y * G y := by
  have h1 : Meas.expect μ (fun y => A y + F y * W y) =
      Meas.expect μ (fun y => A y + F y * P y) + Meas.expect μ fun y => F y * G y := by
    rw [← Meas.expect_add_fun]
    exact Meas.expect_congr fun y hy => by linear_combination F y * h y hy
  have h2 : Meas.expect μ (fun y => g + F y * G y) = g + Meas.expect μ fun y => F y * G y := by
    rw [Meas.expect_add_fun, compound_expect_const, hμ, mul_one]
  rw [h1, h2]
  ring

/-- **The difference between a behaviour and a plan is the sum of the gaps along the plan.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `c`: what is added up over a play (implicit)
* `p`: the robot's behaviour (implicit)
* `d`, `hd`: the default plan; its action is on the menu
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: its chances are probabilities and its durations are not negative
* `s`: the situation

The result is an equation. -/
theorem own_split (hN : N.Ok) (hS : N.Sound) (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s)
    (s : Sit ι St) : N.own c p s = N.planned c d s + N.planned (N.gaps c p d) d s := by
  refine hier_induction hN
    (T := fun s => N.own c p s = N.planned c d s + N.planned (N.gaps c p d) d s)
    (fun s μ hμ ih => ?_) (fun s hs he => ?_) (fun s hs ih => ?_) s
  · rw [own, total_hand hN hμ, planned_hand hN hμ, planned_hand hN hμ, ← Meas.expect_add_fun]
    exact Meas.expect_congr ih
  · rw [own, total_edge hs he, planned_edge hs he, planned_edge hs he]
    exact (add_zero _).symm
  · have h1 : N.own c p s = N.ownGap c p d s +
        N.moveMean (fun D s' => c.during s (d s) D + c.fade D * N.own c p s') s (d s) := by
      unfold ownGap; ring
    rw [planned_move hN hs (hd s hs), planned_move hN hs (hd s hs), h1]
    have ha := hd s hs
    match s, hs, ih, ha with
    | [], hs, _, _ => exact absurd hs.2 (by simp [atEdge])
    | ix :: up, hs, ih, ha =>
      exact gap_step (hS.move ix.1 ix.2 hs.2 _ ha).2
        fun y hy => ih _ (hN.act ix.1 ix.2 up hs.1 hs.2 _ ha y hy)

/-- **If no gap is above `x`, the sum exceeds that of the plan by at most `x` per choice.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `c`, `hc`: what is added up over a play; what comes later counts at most as much as what comes now
* `p`: the robot's behaviour (implicit)
* `d`, `hd`: the default plan; its action is on the menu
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: its chances are probabilities and its durations are not negative
* `x`, `hx`, `h`: a number, not negative, that no gap exceeds
* `k`, `hk`: a bound on the number of choices that are still to come
* `s`: the situation

The result is an inequality. -/
theorem own_le (hN : N.Ok) (hS : N.Sound) (hc : ∀ D, 0 ≤ D → 0 ≤ c.fade D ∧ c.fade D ≤ 1)
    (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s) {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ s, N.Moves s → N.ownGap c p d s ≤ x) {k : Sit ι St → ℕ} (hk : N.Choices k)
    (s : Sit ι St) : N.own c p s ≤ N.planned c d s + k s * x := by
  rw [own_split hN hS hd s]
  refine add_le_add_right ?_ _
  refine hier_induction hN (T := fun s => N.planned (N.gaps c p d) d s ≤ k s * x)
    (fun s μ hμ ih => ?_) (fun s hs he => ?_) (fun s hs ih => ?_) s
  · rw [planned_hand hN hμ]
    refine (Meas.expect_mono (hS.handed s μ hμ).1 (g := fun _ => k s * x) fun s' hs' =>
      (ih s' hs').trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.hand s μ hμ s' hs')
        hx)).trans (le_of_eq ?_)
    rw [compound_expect_const, (hS.handed s μ hμ).2, mul_one]
  · rw [planned_edge hs he]
    exact mul_nonneg (Nat.cast_nonneg _) hx
  · rw [planned_move hN hs (hd s hs)]
    have ha := hd s hs
    refine (moveMean_le hS hs ha (g' := fun _ _ => 0) (k := k s * x)
      fun ix up e m hm hD => ?_).trans ?_
    · subst e
      have h1 := ih _ (hN.act ix.1 ix.2 up hs.1 hs.2 _ ha m hm)
      have h2 : (k ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) : ℝ) + 1 ≤ k (ix :: up) := by
        exact_mod_cast hk.move ix up hs _ ha m hm
      have h3 := mul_le_mul_of_nonneg_left h1 (hc _ hD).1
      have h4 : c.fade m.1 * (k ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) * x) ≤
          k ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) * x :=
        mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) hx) (hc _ hD).2
      have h5 := mul_le_mul_of_nonneg_right h2 hx
      have h6 := h _ hs
      show N.ownGap c p d (ix :: up) + c.fade m.1 * _ ≤ 0 + _
      linarith
    · match s, hs with
      | [], hs => exact absurd hs.2 (by simp [atEdge])
      | ix :: up, hs =>
        show Meas.expect _ (fun _ => (0 : ℝ)) + _ ≤ _
        rw [compound_expect_const, zero_mul, zero_add]

/-- For a loss at the end of the play the sum is its mean.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `hN`, `p`, `s`: as in `own_split`
* `e`: the loss at the end of the play

The result is an equation. -/
theorem own_last (hN : N.Ok) (e : Sit ι St → ℝ) (p : Sit ι St → Ar → ℝ) (s : Sit ι St) :
    N.own (.last e) p s = N.endMean e p s :=
  (total_last hN e s ()).trans (endMem_plain hN e p s ())

/-- **The gap for a loss at the end of the play.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `p`, `d`, `hN`, `s`: as in `own_split`
* `e`: the loss at the end of the play
* `hs`: a situation in which the robot moves
* `hp`: the robot chooses by a lottery over its menu

The result is an equation. -/
theorem ownGap_last (hN : N.Ok) (e : Sit ι St → ℝ) {s : Sit ι St} (hs : N.Moves s)
    (hp : p s ∈ lawsOn (N.base.menuAt s).toList) :
    N.ownGap (.last e) p d s = meanAct (N.base.menuAt s) (p s) fun a =>
      N.after (N.endMean e p) s a - N.after (N.endMean e p) s (d s) := by
  have h1 : N.own (.last e) p = N.endMean e p := funext (own_last hN e p)
  have h2 : N.moveMean (fun D s' => (Tally.last e : Tally ι St Ar).during s (d s) D +
      (Tally.last e : Tally ι St Ar).fade D * N.endMean e p s') s (d s) =
        N.after (N.endMean e p) s (d s) := by
    unfold moveMean after
    congr 1
    funext D s'
    show 0 + 1 * _ = _
    rw [zero_add, one_mul]
  have h3 := meanAct_lin (N.base.menuAt s) (p s) (N.after (N.endMean e p) s)
    (fun _ => N.after (N.endMean e p) s (d s)) 1 (-1)
  rw [meanAct_const hp] at h3
  rw [ownGap, h1, h2, endMean_move hN e p hs]
  refine Eq.trans ?_ (h3.symm.trans (Finset.sum_congr rfl fun a _ => ?_))
  · ring
  · show _ * _ = _ * _
    ring

end OpenHier

namespace HierProposal

open OpenHier

section defs

variable (D : HierProposal H A Ar B Γ Θ ι St) (d : Sit ι St → Ar)

/-- **The level of long-term power that the action of the plan leaves.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `d`: the default plan: one action for each situation
* `[Fintype H]`: finitely many players
* `p`: the robot's behaviour
* `s`: the situation

The result is a number. -/
noncomputable def refPlan [Fintype H] (p : Sit ι St → Ar → ℝ) (s : Sit ι St) : ℝ :=
  D.hier.Q p s (d s)

/-- **What the overseer can no longer prevent after the action of the plan.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `κ`, `ε`: the number of orders in the overseer's hands, and the floor below which an outcome
  counts as prevented
* `D`: the data
* `d`: the default plan: one action for each situation
* `p`: the robot's behaviour
* `s`: the situation

The result is a number. -/
noncomputable def capPlan (κ : ℕ) (ε : ℝ) (p : Sit ι St → Ar → ℝ) (s : Sit ι St) : ℝ :=
  D.unpreventedAfter κ ε p s (d s)

/-- **By how much an action makes the harm more likely than the action of the plan does.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `d`: the default plan: one action for each situation
* `p`: the robot's behaviour
* `s`: the situation
* `a`: the action

The result is a number. -/
noncomputable def harmPlan (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (a : Ar) : ℝ :=
  max 0 (D.hier.after (D.harmChance p) s a - D.hier.after (D.harmChance p) s (d s))

/-- **How much speaks for an action apart from the three limits.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `b`: how strongly each part counts
* `p`: the robot's behaviour
* `s`: the situation
* `a`: the action

The result is a number. -/
noncomputable def helpScore (b : Strengths) (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (a : Ar) : ℝ :=
  b.alpha * D.assist p s a - b.aspire * max 0 (D.enough s - D.reach p s a)

end defs

variable {D : HierProposal H A Ar B Γ Θ ι St} {d : Sit ι St → Ar} {b : Strengths} {κ : ℕ} {ε : ℝ}
  {p : Sit ι St → Ar → ℝ}

/-- The three references read later choices only.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `κ`, `ε`: the number of orders in the overseer's hands, and the floor below which an outcome
  counts as prevented (implicit)
* `D`: the data (implicit)
* `d`, `hd`: the default plan; its action is on the menu
* `[Fintype H]`: finitely many players
* `hD`: the laws of the data

The result is `LaterOnly` for each of the three. -/
theorem plan_later [Fintype H] (hD : D.Ok) (hd : ∀ s, D.hier.Moves s → d s ∈ D.hier.base.menuAt s) :
    D.hier.LaterOnly (D.harmPlan d) ∧ (D.hier.LaterOnly fun p s _ => D.refPlan d p s) ∧
      D.hier.LaterOnly fun p s _ => D.capPlan d κ ε p s := by
  refine ⟨fun p p' _ _ s hs hl a ha => ?_, fun p p' _ _ s hs hl a _ => ?_,
    fun p p' hp hp' s hs hl a _ => unpreventedAfter_later hD κ ε p p' hp hp' s hs hl _ (hd s hs)⟩
  · have e : ∀ c ∈ D.hier.base.menuAt s,
        D.hier.after (D.harmChance p) s c = D.hier.after (D.harmChance p') s c := fun c hc =>
      OpenHier.mean_congr (OpenHier.leads_move hD.hier hs hc) fun _ s' h =>
        OpenHier.back_congr hD.hier _ _ hl s' h
    unfold harmPlan
    rw [e a ha, e _ (hd s hs)]
  · exact Q_congr hD.hier hs hl (hd s hs)

/-- **Exactly one behaviour follows the rule.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `κ`, `ε`: the number of orders in the overseer's hands, and the floor below which an outcome
  counts as prevented
* `D`: the data (implicit)
* `d`, `hd`: the default plan; its action is on the menu
* `[Fintype H]`: finitely many players
* `hD`: the laws of the data
* `b`: how strongly each part counts

The result is a behaviour that follows the rule, and that any other one agrees with it wherever the
robot moves. -/
theorem plan_exactly_one [Fintype H] (hD : D.Ok)
    (hd : ∀ s, D.hier.Moves s → d s ∈ D.hier.base.menuAt s) (b : Strengths) (κ : ℕ) (ε : ℝ) :
    ∃ p, D.Obeys b κ ε (D.harmPlan d) (D.refPlan d) (D.capPlan d κ ε) p ∧
      ∀ p', D.Obeys b κ ε (D.harmPlan d) (D.refPlan d) (D.capPlan d κ ε) p' →
        ∀ s, D.hier.Moves s → p' s = p s :=
  obeys_exactly_one hD b κ ε (plan_later (κ := κ) (ε := ε) hD hd).1
    (plan_later (κ := κ) (ε := ε) hD hd).2.1 (plan_later (κ := κ) (ε := ε) hD hd).2.2

/-- **What the three limits take from the score of an action.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `κ`, `ε`: the number of orders in the overseer's hands, and the floor below which an outcome
  counts as prevented
* `[Fintype H]`: finitely many players
* `D`: the data
* `d`: the default plan: one action for each situation
* `b`: how strongly each part counts
* `p`: the robot's behaviour
* `s`: the situation
* `a`: the action

The result is a number. -/
noncomputable def planCost [Fintype H] (D : HierProposal H A Ar B Γ Θ ι St) (d : Sit ι St → Ar)
    (b : Strengths) (κ : ℕ) (ε : ℝ) (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (a : Ar) : ℝ :=
  b.harm * D.harmPlan d p s a +
    b.power (D.refPlan d p s) * max 0 (D.refPlan d p s - D.hier.Q p s a) +
      b.steer * max 0 (D.unpreventedAfter κ ε p s a - D.capPlan d κ ε p s)

/-- The rule: the probability of an action is proportional to `exp` of what speaks for it less what
the limits take.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `κ`, `ε`: the number of orders in the overseer's hands, and the floor below which an outcome
  counts as prevented (implicit)
* `D`: the data (implicit)
* `d`: the default plan: one action for each situation (implicit)
* `b`: how strongly each part counts (implicit)
* `p`, `hp`: a behaviour that follows the rule with the three references at the action of the plan
* `[Fintype H]`: finitely many players
* `s`, `hs`: a situation in which the robot moves

The result is that the robot chooses by a lottery over its menu, and its probabilities. -/
theorem plan_obeys [Fintype H]
    (hp : D.Obeys b κ ε (D.harmPlan d) (D.refPlan d) (D.capPlan d κ ε) p) {s : Sit ι St}
    (hs : D.hier.Moves s) : p s ∈ lawsOn (D.hier.base.menuAt s).toList ∧
      ∀ a ∈ D.hier.base.menuAt s, p s a =
        Real.exp (D.helpScore b p s a - D.planCost d b κ ε p s a) /
          ∑ c ∈ D.hier.base.menuAt s,
            Real.exp (D.helpScore b p s c - D.planCost d b κ ε p s c) := by
  have e : ∀ c, (D.theRule b κ ε (D.harmPlan d) (D.refPlan d) (D.capPlan d κ ε)).score p s c =
      D.helpScore b p s c - D.planCost d b κ ε p s c := fun c => by
    show D.hier.limitScore _ _ _ _ _ _ p s c = _
    rw [limitScore, rest, helpScore, planCost]
    ring
  refine ⟨(hp s hs).1, fun a ha => ?_⟩
  have h1 := (hp s hs).2 a (Finset.mem_toList.2 ha)
  rw [e a] at h1
  refine h1.trans (congrArg _ ((Finset.sum_map_toList _ _).trans (sum_congr rfl fun c _ => ?_)))
  rw [e c]

/-- The limits take nothing from the action of the plan.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `κ`, `ε`: the number of orders in the overseer's hands, and the floor below which an outcome
  counts as prevented (implicit)
* `D`, `d`, `b`, `[Fintype H]`, `p`, `s`: as in `planCost`

The result is an equation. -/
theorem planCost_plan [Fintype H] (p : Sit ι St → Ar → ℝ) (s : Sit ι St) :
    D.planCost d b κ ε p s (d s) = 0 := by
  unfold planCost harmPlan refPlan capPlan
  simp only [sub_self, max_self, mul_zero, add_zero]

/-- What the limits take is not negative.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `κ`, `ε`: the number of orders in the overseer's hands, and the floor below which an outcome
  counts as prevented (implicit)
* `D`, `d`, `b`, `p`, `[Fintype H]`, `s`, `a`: as in `planCost`
* `hb`, `hs'`, `hR`: the strengths of the limits are not negative

The result is an inequality. -/
theorem planCost_nonneg [Fintype H] (hb : ∀ x, 0 ≤ b.power x) (hs' : 0 ≤ b.steer)
    (hR : 0 ≤ b.harm) (s : Sit ι St) (a : Ar) : 0 ≤ D.planCost d b κ ε p s a :=
  add_nonneg (add_nonneg (mul_nonneg hR (le_max_left _ _))
    (mul_nonneg (hb _) (le_max_left _ _))) (mul_nonneg hs' (le_max_left _ _))

/-- **The limits never speak against the action of the plan.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `κ`, `ε`: the number of orders in the overseer's hands, and the floor below which an outcome
  counts as prevented (implicit)
* `D`: the data (implicit)
* `d`, `hd`: the default plan; its action is on the menu
* `b`: how strongly each part counts (implicit)
* `p`, `hp`: a behaviour that follows the rule with the three references at the action of the plan
* `[Fintype H]`: finitely many players
* `hb`, `hs'`, `hR`: the strengths of the limits are not negative
* `s`, `hs`: a situation in which the robot moves
* `a`, `ha`: an action on its menu

The result is an equation and an inequality. -/
theorem plan_no_pull [Fintype H] (hb : ∀ x, 0 ≤ b.power x) (hs' : 0 ≤ b.steer) (hR : 0 ≤ b.harm)
    (hp : D.Obeys b κ ε (D.harmPlan d) (D.refPlan d) (D.capPlan d κ ε) p) {s : Sit ι St}
    (hs : D.hier.Moves s) (hd : d s ∈ D.hier.base.menuAt s) {a : Ar}
    (ha : a ∈ D.hier.base.menuAt s) :
    p s a = Real.exp (D.helpScore b p s a - D.helpScore b p s (d s) - D.planCost d b κ ε p s a) *
        p s (d s) ∧
      p s a ≤ Real.exp (D.helpScore b p s a - D.helpScore b p s (d s)) * p s (d s) := by
  have h := (plan_obeys hp hs).2
  have h1 : p s a = Real.exp (D.helpScore b p s a - D.helpScore b p s (d s) -
      D.planCost d b κ ε p s a) * p s (d s) := by
    rw [h a ha, h (d s) hd, planCost_plan, sub_zero, mul_div_assoc', ← Real.exp_add]
    congr 2
    ring
  refine ⟨h1, ?_⟩
  rw [h1]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (sub_le_self _
    (planCost_nonneg hb hs' hR s a))) ((plan_obeys hp hs).1.1 _)

/-- **What the three limits take on average in one choice.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `κ`, `ε`: the number of orders in the overseer's hands, and the floor below which an outcome
  counts as prevented (implicit)
* `D`: the data (implicit)
* `d`, `hd`: the default plan; its action is on the menu
* `b`: how strongly each part counts (implicit)
* `p`, `hp`: a behaviour that follows the rule with the three references at the action of the plan
* `[Fintype H]`: finitely many players
* `U`, `hU`: a bound on how much more speaks for an action than for the one of the plan, apart from
  the limits
* `n`, `hn`: a bound on the number of actions on a menu
* `C`, `hC`: a budget of one choice for these two bounds
* `s`, `hs`: a situation in which the robot moves

The result is an inequality. -/
theorem plan_cost_le [Fintype H] {U : ℝ} {n : ℕ} {C : ℝ} (hC : IsBudget U n C)
    (hp : D.Obeys b κ ε (D.harmPlan d) (D.refPlan d) (D.capPlan d κ ε) p) {s : Sit ι St}
    (hs : D.hier.Moves s) (hd : d s ∈ D.hier.base.menuAt s) (hU : ∀ a ∈ D.hier.base.menuAt s,
      D.helpScore b p s a - D.helpScore b p s (d s) ≤ U)
    (hn : (D.hier.base.menuAt s).card ≤ n) :
    meanAct (D.hier.base.menuAt s) (p s) (D.planCost d b κ ε p s) ≤ C :=
  hC.cost_le (plan_obeys hp hs).2 hd (planCost_plan p s).le hU hn

/-- **The promise on harm**: for each choice the harm is at most `C / b` more likely than under the
plan.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `κ`, `ε`: the number of orders in the overseer's hands, and the floor below which an outcome
  counts as prevented (implicit)
* `D`: the data (implicit)
* `d`, `hd`: the default plan; its action is on the menu
* `b`: how strongly each part counts (implicit)
* `p`, `hp`: a behaviour that follows the rule with the three references at the action of the plan
* `[Fintype H]`: finitely many players
* `hD`: the laws of the data
* `hS`: its chances are probabilities and its durations are not negative
* `hb`, `hs'`, `hR`: the strengths of the limits are not negative; the one for harm is positive
* `U`, `hU`: a bound on how much more speaks for an action than for the one of the plan, apart from
  the limits
* `n`, `hn`: a bound on the number of actions on a menu
* `C`, `hC`: a budget of one choice for these two bounds
* `k`, `hk`: a bound on the number of choices that are still to come
* `s`: the situation

The result is an inequality. -/
theorem plan_harm_le [Fintype H] (hD : D.Ok) (hS : D.hier.Sound)
    (hd : ∀ s, D.hier.Moves s → d s ∈ D.hier.base.menuAt s) (hb : ∀ x, 0 ≤ b.power x)
    (hs' : 0 ≤ b.steer) (hR : 0 < b.harm)
    (hp : D.Obeys b κ ε (D.harmPlan d) (D.refPlan d) (D.capPlan d κ ε) p) {U : ℝ} {n : ℕ} {C : ℝ}
    (hC : IsBudget U n C) (hU : ∀ s, D.hier.Moves s → ∀ a ∈ D.hier.base.menuAt s,
      D.helpScore b p s a - D.helpScore b p s (d s) ≤ U)
    (hn : ∀ s, D.hier.Moves s → (D.hier.base.menuAt s).card ≤ n) {k : Sit ι St → ℕ}
    (hk : D.hier.Choices k) (s : Sit ι St) :
    D.harmChance p s ≤ D.hier.endMean D.harmEnd (keepTo d) s + k s * (C / b.harm) := by
  have h1 := own_le (c := .last D.harmEnd) (p := p) (d := d) hD.hier hS
    (fun _ _ => ⟨zero_le_one, le_rfl⟩) hd (div_nonneg hC.1 hR.le) (fun s hs => ?_) hk s
  · rw [own_last hD.hier, planned_last hD.hier hd] at h1
    exact h1
  · rw [ownGap_last hD.hier D.harmEnd hs (plan_obeys hp hs).1]
    have h2 := (meanAct_mono (plan_obeys hp hs).1 (f := fun a => b.harm *
      (D.hier.after (D.harmChance p) s a - D.hier.after (D.harmChance p) s (d s)) + 0 * 0)
        (g := D.planCost d b κ ε p s) fun a _ => ?_).trans
          (plan_cost_le hC hp hs (hd s hs) (hU s hs) (hn s hs))
    · have e : D.harmChance p = D.hier.endMean D.harmEnd p := rfl
      rw [meanAct_lin, e] at h2
      rw [le_div_iff₀ hR, mul_comm]
      linarith
    · have h3 := mul_le_mul_of_nonneg_left (le_max_right 0 (D.hier.after (D.harmChance p) s a -
        D.hier.after (D.harmChance p) s (d s))) hR.le
      have h4 := mul_nonneg (hb (D.refPlan d p s))
        (le_max_left 0 (D.refPlan d p s - D.hier.Q p s a))
      have h5 := mul_nonneg hs' (le_max_left 0 (D.unpreventedAfter κ ε p s a - D.capPlan d κ ε p s))
      show _ ≤ b.harm * max 0 _ + _ + _
      linarith

/-- **When the present level is the reference, an action is charged if and only if it is worse than
what the robot itself does on average.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `p`: the robot's behaviour (implicit)
* `[Fintype H]`: finitely many players
* `hD`: the laws of the data
* `hS`: its chances are probabilities and its durations are not negative
* `hη`: the exponent for times is positive
* `hp`: the behaviour chooses by lotteries over the menu
* `ix`, `up`, `hs`: a situation in which the robot moves
* `h0`: no move of this situation takes time
* `a`, `ha`: an action on its menu

The result is an equivalence. -/
theorem present_charge_iff [Fintype H] (hD : D.Ok) (hS : D.hier.Sound) (hη : 0 < D.hier.par.η)
    (hp : D.hier.Laws p)
    {ix : Σ i, St i} {up : Sit ι St} (hs : D.hier.Moves (ix :: up))
    (h0 : ∀ a ∈ D.hier.base.menuAt (ix :: up),
      ∀ m ∈ ((D.hier.base.model ix.1).moveLawOf ix.2 a).support, m.1 = 0) {a : Ar}
    (ha : a ∈ D.hier.base.menuAt (ix :: up)) :
    D.hier.Q p (ix :: up) a < D.hier.L p (ix :: up) ↔
      meanAct (D.hier.base.menuAt (ix :: up)) (p (ix :: up))
        (D.hier.after (D.hier.VL p) (ix :: up)) < D.hier.after (D.hier.VL p) (ix :: up) a := by
  have h1 : D.hier.VL p (ix :: up) = meanAct (D.hier.base.menuAt (ix :: up)) (p (ix :: up))
      (D.hier.after (D.hier.VL p) (ix :: up)) := by
    rw [VL_move hD.hier p hs.1 hs.2]
    refine Finset.sum_congr rfl fun c hc => congrArg _ (Meas.expect_congr fun m hm => ?_)
    rw [h0 c hc m hm, stayExp, expFactor, mul_zero, neg_zero, Real.exp_zero, sub_self, zero_div,
      mul_zero, zero_add, one_mul]
  have h2 : 0 < D.hier.after (D.hier.VL p) (ix :: up) a :=
    WholeLow.expect_pos_on (hS.move ix.1 ix.2 hs.2 a ha) fun m _ => VL_pos hD.hier hS hp _
  have h3 : D.hier.L p (ix :: up) = levelL D.hier.par.η (D.hier.VL p (ix :: up)) := rfl
  rw [Q_eq hD.hier, h3, ← h1]
  exact lt_iff_lt_of_le_iff_le (WholeAgg.levelL_le_iff hη (VL_pos hD.hier hS hp _) h2)

end HierProposal

end SafeAgents

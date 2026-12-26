import Trial.Rules.ProposalBoundsParts
import Trial.Rules.ProposalTree

/-!
# Contributions to harm for the worst that people may do (trial)

`Trial/Rules/Proposal.lean` has two readings of the robot's contribution to a harm. Both read the
robot's prediction of the humans: they are about what the humans will probably do. This file adds a
third reading beside them that reads no prediction. It asks what the humans **may** do.

* **`Proposal.worstHarm`**, `W(s)`: the least chance of harm that the robot can guarantee from `s`
  on. At the end it is 1 or 0; before it, the least value over the robot's actions of the greatest
  mean over what the humans may do then.
* **`Proposal.harmWorst`**: the contribution of an action, `max E[W(s')|s,a] − W(s)`: by how much it
  raises the chance of harm that the robot can guarantee. It is at least 0, and some action has 0.
* **`Proposal.harmIf`**: the chance of harm if the humans behave in a given way (`People`). The way
  may read the whole past, the present state, and even the robot's present action.

Results:

* **`harmIf_le_sum`**: **whatever the humans do**, the chance of harm is at most `W(s)` plus the
  mean of the sum of the contributions over the play. **`harmIf_le`**: so it is at most
  `W(s) + rank(s)·c` if the mean contribution of the policy is at most `c` at every state.
* **`worstHarm_guaranteed`**, **`worstHarm_reached`**: some policy keeps the chance at `W(s)` or
  below whatever the humans do; and against every policy the humans can bring about at least `W(s)`,
  if they see the robot's action before they act. So `W(s)` is the value of this game.
* **`Held.play_worst`**: for the proposed rule with this reading of the contributions: if at every
  state some action keeps everything, then whatever the humans do, the chance of harm is at most
  `W(s) + rank(s)·(α·U + log N)/b_R`. The robot's prediction of the humans may be wrong: the rule
  reads it for assistance, for the present goal, for long-term power and for the overseer's means,
  but this bound does not depend on it.
* **`leastHarm_le_worstHarm`**: `W(s)` is at least the `V(s)` of the first reading, if the humans
  are predicted to do what they may do. So this reading asks the robot to be prepared for more, and
  it starts from a higher value.

The reading is one more value of the field `harm` of `Versions`. That the rule with it leaves
exactly one behaviour is in `Trial/Rules/ProposalKnownRule.lean`, as for every reading that does not
read the policy.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `Proposal.May`, `Proposal.worstHarm`, `Proposal.harmWorst`, `People`, `Proposal.Within`,
`Proposal.harmIf`, `Proposal.sumIf`.
-/

namespace SafeAgents.Constrained

open Responsibility (lmin lmax lmin_le le_lmin exists_lmin_eq lmin_congr le_lmax lmax_le
  exists_lmax_eq)

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

/-- **A way in which the humans behave.** It may be random, and it may read the whole past.

* the first argument: the past, the list of the earlier states with the robot's actions there, the
  latest one first
* the second argument: the present state
* the third argument: the robot's present action

* `St`, `Ar`, `Ah`: the states, the robot's actions, the humans' actions

The result is a law on the joint actions of the humans. -/
abbrev People (St Ar Ah : Type) := List (St × Ar) → St → Ar → FinDist ℝ (List Ah)

namespace Proposal

variable (D : Proposal n St Ar Ah Γ Θ)

/-- **What the humans may do**: a list of joint actions for each state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `could`: the list, for each state

The result is a proposition: before the end the list is not empty, and it has joint actions only. -/
structure May (could : St → List (List Ah)) : Prop where
  /-- something may happen

  * `s`: the state -/
  ne_nil : ∀ s, D.model.terminal s = false → could s ≠ []
  /-- each entry is a joint action on the menus of the humans

  * `s`, `as`: the state and the entry -/
  joint : ∀ s, D.model.terminal s = false → ∀ as ∈ could s, D.model.toRoundForm.JointAction s as

/-- **The greatest mean after an action**, over what the humans may do.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `could`: what the humans may do
* `f`: the function of the state
* `s`, `a`: the present state and the robot's action

The result is a real number. -/
noncomputable def afterWorst (could : St → List (List Ah)) (f : St → ℝ) (s : St) (a : Ar) : ℝ :=
  lmax (fun as => (D.model.trans s a as).expect f) (could s)

/-- **`W(s)`, the least chance of harm that the robot can guarantee**, whatever the humans do.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `could`: what the humans may do

The result is a function of the state: 1 or 0 at the end, before it the least value over the robot's
actions of the greatest mean at the next state. It reads no policy and no prediction. -/
noncomputable def worstHarm (could : St → List (List Ah)) : St → ℝ :=
  below D.model.rank fun s f => if D.model.terminal s then (if D.harmful s then 1 else 0) else
    lmin (D.afterWorst could f s) (D.model.robotMenu s)

/-- **Contribution to harm, third reading**: by how much the action raises the least chance of harm
that the robot can guarantee.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `could`: what the humans may do
* the unnamed policy is not read
* `s`, `a`: the state and the action

The result is `max E[W(s')|s,a] − W(s)` with `W = D.worstHarm could`. -/
noncomputable def harmWorst (could : St → List (List Ah)) (_ : St → FinDist ℝ Ar) (s : St)
    (a : Ar) : ℝ := D.afterWorst could (D.worstHarm could) s a - D.worstHarm could s

/-- **The chance of harm if the humans behave in a given way**, within a number of steps.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `ν`: the way in which the humans behave
* `π`: the robot's policy
* the number: how many steps are still looked at; the play has ended after as many as the rank says
* the list: the past
* the last argument: the present state

The result is a number between 0 and 1. -/
noncomputable def harmIf (ν : People St Ar Ah) (π : St → FinDist ℝ Ar) :
    ℕ → List (St × Ar) → St → ℝ
  | 0, _, s => if D.harmful s then 1 else 0
  | k + 1, past, s => if D.model.terminal s then (if D.harmful s then 1 else 0) else
      (π s).expect fun a => (ν past s a).expect fun as =>
        (D.model.trans s a as).expect (harmIf ν π k ((s, a) :: past))

/-- **The mean of the sum of a number per round**, if the humans behave in a given way.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `g`: the number, for a state and an action of the robot
* `ν`: the way in which the humans behave
* `π`: the robot's policy
* the number: how many steps are still looked at
* the list: the past
* the last argument: the present state

The result is a real number; nothing is added after the end. -/
noncomputable def sumIf (g : St → Ar → ℝ) (ν : People St Ar Ah) (π : St → FinDist ℝ Ar) :
    ℕ → List (St × Ar) → St → ℝ
  | 0, _, _ => 0
  | k + 1, past, s => if D.model.terminal s then 0 else
      (π s).expect fun a => g s a + (ν past s a).expect fun as =>
        (D.model.trans s a as).expect (sumIf g ν π k ((s, a) :: past))

/-- **The humans do what they may do**: at every state before the end and for every action of the
robot, the law is a probability on the list.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `could`: what the humans may do
* `ν`: the way in which they behave

The result is a proposition. -/
def Within (could : St → List (List Ah)) (ν : People St Ar Ah) : Prop :=
  ∀ past s a, D.model.terminal s = false → a ∈ D.model.robotMenu s →
    (ν past s a).IsProb ∧ ∀ as, (ν past s a).Charges as → as ∈ could s

variable {D}

/-! ### The recursion -/

/-- The value at an end state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `could`: what the humans may do
* `s`: the state (implicit)
* `hs`: `D.model.terminal s = true` -/
theorem worstHarm_end (could : St → List (List Ah)) {s : St} (hs : D.model.terminal s = true) :
    D.worstHarm could s = if D.harmful s then 1 else 0 := by
  rw [worstHarm, below_eq]
  simp only [hs, ite_true]

/-- The mean after an action reads the function at states of lower rank only.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `could`: what the humans may do (implicit)
* `hD`, `hC`: the laws of the data and of the list
* `s`, `hs`, `a`, `ha`: a state before the end and an action of its menu
* `as`, `has`: what the humans do
* `f`, `g`, `h`: two functions that agree at states of lower rank

The result is an equation. -/
theorem trans_reads (hD : D.Ok) {could : St → List (List Ah)} (hC : D.May could) {s : St}
    (hs : D.model.terminal s = false) {a : Ar} (ha : a ∈ D.model.robotMenu s) {as : List Ah}
    (has : as ∈ could s) {f g : St → ℝ} (h : ∀ s', D.model.rank s' < D.model.rank s → f s' = g s') :
    (D.model.trans s a as).expect f = (D.model.trans s a as).expect g :=
  FinDist.expect_congr _ _ _ fun y hy h0 =>
    h _ (hD.wf.form.rank_lt s hs a ha as (hC.joint s hs as has) _ ⟨y.2, hy, h0⟩)

/-- The value before the end: the least one over the robot's actions.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `could`: what the humans may do (implicit)
* `hD`, `hC`: the laws of the data and of the list
* `s`, `hs`: a state before the end

The result is an equation. -/
theorem worstHarm_step (hD : D.Ok) {could : St → List (List Ah)} (hC : D.May could) {s : St}
    (hs : D.model.terminal s = false) :
    D.worstHarm could s =
      lmin (D.afterWorst could (D.worstHarm could) s) (D.model.robotMenu s) := by
  refine (below_eq _ _ _).trans ?_
  simp only [hs, Bool.false_eq_true, ite_false]
  refine lmin_congr _ fun a ha => ?_
  have h : ∀ as ∈ could s, (D.model.trans s a as).expect (fun s' =>
      if D.model.rank s' < D.model.rank s then D.worstHarm could s' else 0) =
        (D.model.trans s a as).expect (D.worstHarm could) := fun as has =>
    trans_reads hD hC hs ha has fun s' hs' => ite_eq_left hs'
  refine le_antisymm (lmax_le _ (hC.ne_nil s hs) fun as has => ?_)
    (lmax_le _ (hC.ne_nil s hs) fun as has => ?_)
  · exact le_lmax _ has (h as has).symm
  · exact le_lmax _ has (h as has)

/-- **No contribution is negative**, and some action has the contribution 0.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `could`: what the humans may do (implicit)
* `hD`, `hC`: the laws of the data and of the list
* `π`: the policy, not read
* `s`, `hs`: a state before the end

The result is a conjunction. -/
theorem harmWorst_nonneg (hD : D.Ok) {could : St → List (List Ah)} (hC : D.May could)
    (π : St → FinDist ℝ Ar) {s : St} (hs : D.model.terminal s = false) :
    (∀ a ∈ D.model.robotMenu s, 0 ≤ D.harmWorst could π s a) ∧
      ∃ a ∈ D.model.robotMenu s, D.harmWorst could π s a = 0 := by
  constructor
  · intro a ha
    refine sub_nonneg.2 ?_
    rw [worstHarm_step hD hC hs]
    exact lmin_le _ ha
  · obtain ⟨a, ha, e⟩ := exists_lmin_eq (D.afterWorst could (D.worstHarm could) s)
      (hD.wf.form.robotMenu_ok s hs).1
    refine ⟨a, ha, sub_eq_zero.2 ?_⟩
    rw [worstHarm_step hD hC hs]
    exact e.symm

/-! ### Whatever the humans do -/

/-- **The bound that holds whatever the humans do**: if the mean contribution of the policy is at
most `c` at every state before the end, the chance of harm is at most `W(s) + rank(s)·c`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `could`: what the humans may do (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do
* `ν`, `hν`: a way in which the humans behave; it stays within the list, and may read the whole past
  and the robot's present action
* `π`, `hπ`: the robot's policy
* `c`, `hc`, `h`: the bound of the mean contributions, not negative
* `k`, `past`, `s`, `hk`: a number of steps after which the play has ended, the past, and the state

The result is an inequality. -/
theorem harmIf_le (hD : D.Ok) {could : St → List (List Ah)} (hC : D.May could)
    {ν : People St Ar Ah} (hν : D.Within could ν) {π : St → FinDist ℝ Ar}
    (hπ : IsPolicy D.model.robotMenu π) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ s, D.model.terminal s = false → (π s).expect (D.harmWorst could π s) ≤ c) :
    ∀ (k : ℕ) (past : List (St × Ar)) (s : St), D.model.rank s ≤ k →
      D.harmIf ν π k past s ≤ D.worstHarm could s + D.model.rank s * c := by
  intro k
  induction k with
  | zero =>
    intro past s hk
    cases hs : D.model.terminal s with
    | true =>
      rw [worstHarm_end could hs]
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hc)
    | false =>
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hD.wf.form.robotMenu_ok s hs).1
      obtain ⟨as, has⟩ := List.exists_mem_of_ne_nil _ (hC.ne_nil s hs)
      obtain ⟨s', hs'⟩ := exists_charged
        (hD.wf.form.trans_prob s hs a ha as (hC.joint s hs as has))
      have := hD.wf.form.rank_lt s hs a ha as (hC.joint s hs as has) s' hs'
      omega
  | succ k ih =>
    intro past s hk
    cases hs : D.model.terminal s with
    | true =>
      simp only [harmIf, hs, ite_true]
      rw [worstHarm_end could hs]
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hc)
    | false =>
      simp only [harmIf, hs, Bool.false_eq_true, ite_false]
      have hp := (hπ s).2 (hD.wf.form.robotMenu_ok s hs).1
      -- after one action: at most the contribution, the present value and the rest of the bound
      have one : ∀ a, (π s).Charges a → ((ν past s a).expect fun as =>
          (D.model.trans s a as).expect (D.harmIf ν π k ((s, a) :: past))) ≤
            D.harmWorst could π s a + (D.worstHarm could s + (D.model.rank s - 1) * c) :=
        fun a ha' => by
          have ha := (hπ s).1 a ha'
          obtain ⟨h1, h2⟩ := hν past s a hs ha
          refine expect_le_of_charged h1 fun as has => ?_
          have hj := hC.joint s hs as (h2 as has)
          have hq := hD.wf.form.trans_prob s hs a ha as hj
          refine (FinDist.domQB_expect_mono _ hq.1 _
            (fun s' => D.worstHarm could s' + (D.model.rank s - 1) * c) fun s' hs' => ?_).trans ?_
          · have hr := hD.wf.form.rank_lt s hs a ha as hj s' hs'
            refine (ih ((s, a) :: past) s' (by omega)).trans
              (add_le_add_right (mul_le_mul_of_nonneg_right ?_ hc) _)
            have : (D.model.rank s' : ℝ) + 1 ≤ D.model.rank s := by exact_mod_cast hr
            linarith
          · rw [expect_add_const hq]
            have h3 : (D.model.trans s a as).expect (D.worstHarm could) ≤
                D.afterWorst could (D.worstHarm could) s a := le_lmax _ (h2 as has)
            rw [harmWorst]
            linarith
      refine (FinDist.domQB_expect_mono _ hp.1 _ _ one).trans ?_
      rw [expect_add_const hp]
      linarith [h s hs]

/-- **The chance of harm is at most `W(s)` plus the mean of the contributions**, whatever the humans
do. In the tree of the play the sum of the contributions is a degree of responsibility
(`Trial/Rules/ProposalWorstDegree.lean`).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `could`: what the humans may do (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do
* `ν`, `hν`: a way in which the humans behave; it stays within the list
* `π`, `hπ`: the robot's policy
* `k`, `past`, `s`, `hk`: a number of steps after which the play has ended, the past, and the state

The result is an inequality. -/
theorem harmIf_le_sum (hD : D.Ok) {could : St → List (List Ah)} (hC : D.May could)
    {ν : People St Ar Ah} (hν : D.Within could ν) {π : St → FinDist ℝ Ar}
    (hπ : IsPolicy D.model.robotMenu π) :
    ∀ (k : ℕ) (past : List (St × Ar)) (s : St), D.model.rank s ≤ k →
      D.harmIf ν π k past s ≤
        D.worstHarm could s + D.sumIf (D.harmWorst could π) ν π k past s := by
  intro k
  induction k with
  | zero =>
    intro past s hk
    rw [worstHarm_end could (terminal_of_rank hD hk)]
    exact (add_zero _).ge
  | succ k ih =>
    intro past s hk
    cases hs : D.model.terminal s with
    | true =>
      simp only [harmIf, sumIf, hs, ite_true]
      rw [worstHarm_end could hs, add_zero]
    | false =>
      simp only [harmIf, sumIf, hs, Bool.false_eq_true, ite_false]
      have hp := (hπ s).2 (hD.wf.form.robotMenu_ok s hs).1
      rw [add_comm (D.worstHarm could s), ← expect_add_const hp]
      refine FinDist.domQB_expect_mono _ hp.1 _ _ fun a ha' => ?_
      have ha := (hπ s).1 a ha'
      obtain ⟨h1, h2⟩ := hν past s a hs ha
      have e : ∀ x : ℝ, D.harmWorst could π s a + x + D.worstHarm could s =
          x + D.afterWorst could (D.worstHarm could) s a := fun x => by
        rw [harmWorst]
        ring
      rw [e, ← expect_add_const h1]
      refine FinDist.domQB_expect_mono _ h1.1 _ _ fun as has => ?_
      have hj := hC.joint s hs as (h2 as has)
      have hq := hD.wf.form.trans_prob s hs a ha as hj
      refine (FinDist.domQB_expect_mono _ hq.1 _ (fun s' => D.worstHarm could s' +
        D.sumIf (D.harmWorst could π) ν π k ((s, a) :: past) s') fun s' hs' => ih _ s' (by
          have := hD.wf.form.rank_lt s hs a ha as hj s' hs'
          omega)).trans ?_
      rw [FinDist.expect_add_fun, add_comm]
      exact add_le_add le_rfl (le_lmax _ (h2 as has))

/-- **The robot can keep the chance of harm at `W(s)` or below**, whatever the humans do.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `could`: what the humans may do (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do

The result: one policy does this against every way in which the humans may behave. -/
theorem worstHarm_guaranteed (hD : D.Ok) {could : St → List (List Ah)} (hC : D.May could) :
    ∃ π, IsPolicy D.model.robotMenu π ∧ ∀ ν : People St Ar Ah, D.Within could ν →
      ∀ (k : ℕ) (past : List (St × Ar)) (s : St), D.model.rank s ≤ k →
        D.harmIf ν π k past s ≤ D.worstHarm could s := by
  have h : ∀ s, ∃ d : FinDist ℝ Ar, ((∀ a, d.Charges a → a ∈ D.model.robotMenu s) ∧
      (D.model.robotMenu s ≠ [] → d.IsProb)) ∧ (D.model.terminal s = false →
        d.expect (D.harmWorst could (fun _ => d) s) ≤ 0) := fun s => by
    cases hs : D.model.terminal s with
    | true => exact ⟨uniformTie (D.model.robotMenu s), ⟨uniformTie_isTie.onList _,
        uniformTie_isTie.prob _⟩, fun h => Bool.noConfusion h⟩
    | false =>
      obtain ⟨a, ha, e⟩ := (harmWorst_nonneg hD hC (fun _ => uniformTie []) hs).2
      refine ⟨FinDist.pure a, ⟨fun b hb => ?_, fun _ => FinDist.isProb_pure _⟩, fun _ => ?_⟩
      · obtain rfl : b = a := FinDist.Charges.of_pure hb
        exact ha
      · rw [FinDist.expect_pure]
        exact le_of_eq e
  choose π hπ hv using h
  refine ⟨π, hπ, fun ν hν k past s hk => ?_⟩
  have h1 := harmIf_le hD hC hν hπ le_rfl (fun s hs => hv s hs) k past s hk
  rwa [mul_zero, add_zero] at h1

/-- **The humans can bring about at least `W(s)`** against every policy, if they see the robot's
action before they act.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `could`: what the humans may do (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do

The result: one way to behave does this against every policy of the robot. It reads the present
state and the present action only. -/
theorem worstHarm_reached (hD : D.Ok) {could : St → List (List Ah)} (hC : D.May could) :
    ∃ ν : People St Ar Ah, D.Within could ν ∧ (∀ past past' s a, ν past s a = ν past' s a) ∧
      ∀ π, IsPolicy D.model.robotMenu π → ∀ (k : ℕ) (past : List (St × Ar)) (s : St),
        D.model.rank s ≤ k → D.worstHarm could s ≤ D.harmIf ν π k past s := by
  have h : ∀ s a, ∃ as : List Ah, D.model.terminal s = false → as ∈ could s ∧
      D.afterWorst could (D.worstHarm could) s a =
        (D.model.trans s a as).expect (D.worstHarm could) := fun s a => by
    cases hs : D.model.terminal s with
    | true => exact ⟨[], fun h => Bool.noConfusion h⟩
    | false =>
      obtain ⟨as, has, e⟩ := exists_lmax_eq
        (f := fun as => (D.model.trans s a as).expect (D.worstHarm could)) (hC.ne_nil s hs)
      exact ⟨as, fun _ => ⟨has, e⟩⟩
  choose w hw using h
  have hν : D.Within could fun _ s a => FinDist.pure (w s a) := fun _ s a hs _ =>
    ⟨FinDist.isProb_pure _, fun as has => by
      obtain rfl : as = w s a := FinDist.Charges.of_pure has
      exact (hw s a hs).1⟩
  refine ⟨fun _ s a => FinDist.pure (w s a), hν, fun _ _ _ _ => rfl, fun π hπ k => ?_⟩
  induction k with
  | zero =>
    intro past s hk
    cases hs : D.model.terminal s with
    | true => exact le_of_eq (worstHarm_end could hs)
    | false => exact absurd (terminal_of_rank hD hk) (by rw [hs]; exact Bool.false_ne_true)
  | succ k ih =>
    intro past s hk
    cases hs : D.model.terminal s with
    | true =>
      simp only [harmIf, hs, ite_true]
      exact le_of_eq (worstHarm_end could hs)
    | false =>
      simp only [harmIf, hs, Bool.false_eq_true, ite_false]
      refine le_expect_of_charged ((hπ s).2 (hD.wf.form.robotMenu_ok s hs).1) fun a ha' => ?_
      have ha := (hπ s).1 a ha'
      have hj := hC.joint s hs _ (hw s a hs).1
      rw [FinDist.expect_pure, worstHarm_step hD hC hs]
      refine (lmin_le _ ha).trans ((hw s a hs).2.trans_le ?_)
      exact FinDist.domQB_expect_mono _ (hD.wf.form.trans_prob s hs a ha _ hj).1 _ _
        fun s' hs' => ih _ s' (by have := hD.wf.form.rank_lt s hs a ha _ hj s' hs'; omega)

/-! ### Beside the first reading -/

/-- **If the humans behave as the robot predicts**, the chance of harm is the one of
`Proposal.harmChance`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `hD`: the laws of the data
* `π`, `hπ`: the robot's policy
* `k`, `past`, `s`, `hk`: a number of steps after which the play has ended, the past, and the state

The result is an equation. -/
theorem harmIf_joint (hD : D.Ok) {π : St → FinDist ℝ Ar} (hπ : IsPolicy D.model.robotMenu π) :
    ∀ (k : ℕ) (past : List (St × Ar)) (s : St), D.model.rank s ≤ k →
      D.harmIf (fun _ s _ => D.model.joint s) π k past s = D.harmChance π s := by
  intro k
  induction k with
  | zero =>
    intro past s hk
    exact (harm_end π (terminal_of_rank hD hk)).2.symm
  | succ k ih =>
    intro past s hk
    cases hs : D.model.terminal s with
    | true =>
      simp only [harmIf, hs, ite_true]
      exact (harm_end π hs).2.symm
    | false =>
      simp only [harmIf, hs, Bool.false_eq_true, ite_false]
      rw [harmChance_step hD hπ hs]
      refine FinDist.expect_congr _ _ _ fun a ha h0 => ?_
      have ha' := (hπ s).1 a.1 ⟨a.2, ha, h0⟩
      rw [after, nextLaw, FinDist.expect_bind]
      refine FinDist.expect_congr _ _ _ fun as has h1 => ?_
      refine FinDist.expect_congr _ _ _ fun y hy h2 => ih _ _ ?_
      have := hD.wf.form.rank_lt s hs a.1 ha' as.1
        ((hD.wf.joint_joint s hs).2 as.1 ⟨as.2, has, h1⟩) y.1 ⟨y.2, hy, h2⟩
      omega

/-- **This reading starts from a higher value**: `V(s) ≤ W(s)`, if the humans may do what the robot
predicts.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `could`: what the humans may do (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do
* `hj`: at every state before the end the prediction stays within the list
* `s`: the state

The result is the inequality between the two least chances of harm. -/
theorem leastHarm_le_worstHarm (hD : D.Ok) {could : St → List (List Ah)} (hC : D.May could)
    (hj : ∀ s, D.model.terminal s = false → ∀ as, (D.model.joint s).Charges as → as ∈ could s)
    (s : St) : D.leastHarm s ≤ D.worstHarm could s := by
  obtain ⟨π, hπ, h⟩ := worstHarm_guaranteed hD hC
  refine (leastHarm_le hD hπ s).trans ?_
  rw [← harmIf_joint hD hπ (D.model.rank s) [] s le_rfl]
  exact h _ (fun _ s a hs _ => ⟨(hD.wf.joint_joint s hs).1, hj s hs⟩) _ _ _ le_rfl

/-! ### The proposed rule with this reading -/

variable {b : Strengths} {v : Versions St Ar} {p : St → Ar → ℝ}

/-- **Whatever the humans do**: if the robot follows the proposed rule with this reading of the
contributions to harm, and at every state some action keeps everything, the chance of harm is at
most `W(s) + rank(s)·(α·U + log N)/b_R`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `b`: the factors of the rule (implicit)
* `v`: the versions: reference, level and contribution to harm (implicit)
* `p`: a number for every state and action of the robot (implicit)
* `hH`: the setting: the data obey their laws, the behaviour follows the rule, no strength and no
  contribution is negative
* `U`, `hU`, `N`, `hN`: the bounds, with `0 ≤ U` and `1 ≤ N`
* `h`: at every state before the end some action keeps everything
* `hK`: the strength `b_R` for harm is positive
* `could`, `hC`, `hv`: what the humans may do, its laws, and that the rule uses this reading
* `ν`, `hν`: a way in which the humans behave; it stays within the list
* `past`, `s`: the past and the present state

The result is an inequality. The prediction of the humans in the data may be wrong. -/
theorem Held.play_worst (hH : D.Held b v p) {U : ℝ} (hU : 0 ≤ U) {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ s, D.model.terminal s = false → ∃ a, D.KeepsAll v (D.policy p) U N s a)
    (hK : 0 < b.harm) {could : St → List (List Ah)} (hC : D.May could)
    (hv : v.harm = D.harmWorst could) {ν : People St Ar Ah} (hν : D.Within could ν)
    (past : List (St × Ar)) (s : St) :
    D.harmIf ν (D.policy p) (D.model.rank s) past s ≤
      D.worstHarm could s + D.model.rank s * ((b.alpha * U + Real.log N) / b.harm) :=
  harmIf_le hH.ok hC hν hH.isPolicy (hH.budget_nonneg hU hN hK) (fun s hs => by
    obtain ⟨a, ha⟩ := h s hs
    exact hH.part_le hs ha hK fun c hc => by
      have := (hH.parts hs hc).2.2.2
      rwa [hv] at this) _ past s le_rfl

end Proposal

end SafeAgents.Constrained

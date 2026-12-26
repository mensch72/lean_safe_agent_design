import SafeAgents.Rules.ProposalWorst
import Trial.Rules.VersionsGame

/-!
# The least chance of harm that can be promised with hidden lots

`SafeAgents/Rules/ProposalWorst.lean` has `W(s)` (`Proposal.worstHarm`), the least chance of harm
that the robot can guarantee, whatever the humans do: state by state the least value over the
robot's actions of the greatest value over what the humans may do. That number is the same if only
the robot draws lots, or if only the humans do not see its action (`Proposal.worstHarm_reached`,
`Proposal.exists_answer`). This file puts beside it the version with both: the robot draws its
action by lot, and the humans may know with which probabilities, but they do not see what has been
drawn when they act.

* **`Proposal.hiddenHarm`**, `V(s)`: at the end 1 or 0; before it the value of the game in which the
  robot draws lots over its menu and the humans answer without seeing the draw (`lotsValue`).
* **`hiddenHarm_guaranteed`**: one policy keeps the chance of harm at `V(s)` or below against every
  way in which the humans may behave without seeing the present action (`Proposal.Unseen`). They may
  still know the whole past.
* **`hiddenHarm_reached`**: nothing less can be promised: one way to behave brings the chance of
  harm to at least `V(s)` against every policy, also if the policy reads the past.
  **`hiddenHarm_least`** says both in one sentence.
* **`hiddenHarm_le_worstHarm`**, **`leastHarm_le_hiddenHarm`**: `V(s)` is at most `W(s)`, and at
  least the least chance of harm for the predicted behaviour.

An example with 1/2 in the place of 1, and what the charge for an action becomes, are in
`Trial/Rules/VersionsHiddenCharge.lean`.

Definitions: `Proposal.hiddenHarm`, `Proposal.Unseen`, `Proposal.harmPast`.
-/

namespace SafeAgents.Constrained

open Responsibility (lmin lmax le_lmax)

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

namespace Proposal

variable (D : Proposal n St Ar Ah Γ Θ)

/-- **`V(s)`, the least chance of harm that the robot can promise with hidden lots.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `could`: what the humans may do

The result is a function of the state: 1 or 0 at the end; before it the value of the game in which
the robot draws lots over its menu, the humans take an entry of the list without seeing the draw,
and the loss is the mean of `V` at the next state. -/
noncomputable def hiddenHarm (could : St → List (List Ah)) : St → ℝ :=
  below D.model.rank fun s f => if D.model.terminal s then (if D.harmful s then 1 else 0) else
    lotsValue (D.model.robotMenu s) (could s) fun a as => (D.model.trans s a as).expect f

/-- **The humans do not see the robot's present action.** What they do may be random and may read
the whole past, with the robot's earlier actions, and the present state.

* `St`, `Ar`, `Ah`: the states, the robot's actions, the humans' actions (implicit)
* `ν`: the way in which the humans behave

The result is a proposition. -/
def Unseen (ν : People St Ar Ah) : Prop := ∀ past s a a', ν past s a = ν past s a'

/-- **The chance of harm if the robot's policy may read the past, too.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `ν`: the way in which the humans behave
* `σ`: the robot's policy: a law on its actions for every past and every state
* the number: how many steps are still looked at; the play has ended after as many as the rank says
* the list: the past
* the last argument: the present state

The result is a number between 0 and 1. -/
noncomputable def harmPast (ν : People St Ar Ah) (σ : List (St × Ar) → St → FinDist ℝ Ar) :
    ℕ → List (St × Ar) → St → ℝ
  | 0, _, s => if D.harmful s then 1 else 0
  | k + 1, past, s => if D.model.terminal s then (if D.harmful s then 1 else 0) else
      (σ past s).expect fun a => (ν past s a).expect fun as =>
        (D.model.trans s a as).expect (harmPast ν σ k ((s, a) :: past))

variable {D}

/-- If the policy does not read the past, this is `Proposal.harmIf`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `ν`, `π`: the way in which the humans behave, and the policy
* `k`: the number of steps

The result is an equation of functions of the past and the state. -/
theorem harmPast_const (ν : People St Ar Ah) (π : St → FinDist ℝ Ar) (k : ℕ) :
    D.harmPast ν (fun _ => π) k = D.harmIf ν π k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext past s
    simp only [harmPast, harmIf, ih]

/-! ### The recursion -/

/-- The value at an end state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `could`: what the humans may do
* `s`: the state (implicit)
* `hs`: `D.model.terminal s = true` -/
theorem hiddenHarm_end (could : St → List (List Ah)) {s : St} (hs : D.model.terminal s = true) :
    D.hiddenHarm could s = if D.harmful s then 1 else 0 := by
  rw [hiddenHarm, below_eq]
  simp only [hs, ite_true]

/-- The value before the end is the value of the game at this state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `could`: what the humans may do (implicit)
* `hD`, `hC`: the laws of the data and of the list
* `s`, `hs`: a state before the end

The result is an equation. -/
theorem hiddenHarm_step (hD : D.Ok) {could : St → List (List Ah)} (hC : D.May could) {s : St}
    (hs : D.model.terminal s = false) :
    D.hiddenHarm could s = lotsValue (D.model.robotMenu s) (could s) fun a as =>
      (D.model.trans s a as).expect (D.hiddenHarm could) := by
  refine (below_eq _ _ _).trans ?_
  simp only [hs, Bool.false_eq_true, ite_false]
  exact lotsValue_congr (hD.wf.form.robotMenu_ok s hs).1 (hC.ne_nil s hs) fun a ha as has =>
    trans_reads hD hC hs ha has fun s' hs' => ite_eq_left hs'

/-! ### The robot can guarantee it -/

/-- **The robot can keep the chance of harm at `V(s)` or below, if the humans do not see its present
action.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `could`: what the humans may do (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do

The result: one policy does this against every way in which the humans may behave without seeing the
present action. The policy reads the present state only. -/
theorem hiddenHarm_guaranteed (hD : D.Ok) {could : St → List (List Ah)} (hC : D.May could) :
    ∃ π, IsPolicy D.model.robotMenu π ∧ ∀ ν : People St Ar Ah, D.Within could ν → Unseen ν →
      ∀ (k : ℕ) (past : List (St × Ar)) (s : St), D.model.rank s ≤ k →
        D.harmIf ν π k past s ≤ D.hiddenHarm could s := by
  have h : ∀ s, ∃ d : FinDist ℝ Ar, ((∀ a, d.Charges a → a ∈ D.model.robotMenu s) ∧
      (D.model.robotMenu s ≠ [] → d.IsProb)) ∧ (D.model.terminal s = false → ∀ as ∈ could s,
        (d.expect fun a => (D.model.trans s a as).expect (D.hiddenHarm could)) ≤
          D.hiddenHarm could s) := fun s => by
    cases hs : D.model.terminal s with
    | true => exact ⟨uniformTie (D.model.robotMenu s), ⟨uniformTie_isTie.onList _,
        uniformTie_isTie.prob _⟩, fun h => Bool.noConfusion h⟩
    | false =>
      obtain ⟨p, hp, _, _, h1, _⟩ := exists_saddle (hD.wf.form.robotMenu_ok s hs).1
        (hC.ne_nil s hs) fun a as => (D.model.trans s a as).expect (D.hiddenHarm could)
      rw [← hiddenHarm_step hD hC hs] at h1
      exact ⟨FinDist.ofFn (D.model.robotMenu s) p, ⟨fun a ha => (of_charges_ofFn ha).1,
        fun _ => lawsOn_isProb hp⟩, fun _ => h1⟩
  choose π hπ hv using h
  refine ⟨π, hπ, fun ν hν hU k => ?_⟩
  induction k with
  | zero =>
    intro past s hk
    exact (hiddenHarm_end could (terminal_of_rank hD hk)).ge
  | succ k ih =>
    intro past s hk
    cases hs : D.model.terminal s with
    | true =>
      simp only [harmIf, hs, ite_true]
      exact (hiddenHarm_end could hs).ge
    | false =>
      simp only [harmIf, hs, Bool.false_eq_true, ite_false]
      have hm := (hD.wf.form.robotMenu_ok s hs).1
      obtain ⟨a₀, ha₀⟩ := List.exists_mem_of_ne_nil _ hm
      have hp := (hπ s).2 hm
      obtain ⟨h1, h2⟩ := hν past s a₀ hs ha₀
      refine (FinDist.domQB_expect_mono _ hp.1 _ (fun a => (ν past s a₀).expect fun as =>
        (D.model.trans s a as).expect (D.hiddenHarm could)) fun a ha' => ?_).trans ?_
      · have ha := (hπ s).1 a ha'
        rw [hU past s a a₀]
        refine FinDist.domQB_expect_mono _ h1.1 _ _ fun as has => ?_
        have hj := hC.joint s hs as (h2 as has)
        exact FinDist.domQB_expect_mono _ (hD.wf.form.trans_prob s hs a ha as hj).1 _ _
          fun s' hs' => ih _ s' (by have := hD.wf.form.rank_lt s hs a ha as hj s' hs'; omega)
      · rw [CIRL.expect_comm]
        exact expect_le_of_charged h1 fun as has => hv s hs as (h2 as has)

/-! ### Nothing less -/

/-- **The humans can bring about at least `V(s)` without seeing the robot's present action**,
against every policy, also against one that reads the past.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `could`: what the humans may do (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do

The result: one way to behave does this against every policy. It is random and reads the present
state only. -/
theorem hiddenHarm_reached (hD : D.Ok) {could : St → List (List Ah)} (hC : D.May could) :
    ∃ ν : People St Ar Ah, D.Within could ν ∧ (∀ past past' s a a', ν past s a = ν past' s a') ∧
      ∀ σ : List (St × Ar) → St → FinDist ℝ Ar, (∀ past, IsPolicy D.model.robotMenu (σ past)) →
        ∀ (k : ℕ) (past : List (St × Ar)) (s : St), D.model.rank s ≤ k →
          D.hiddenHarm could s ≤ D.harmPast ν σ k past s := by
  have h : ∀ s, ∃ d : FinDist ℝ (List Ah), D.model.terminal s = false →
      (d.IsProb ∧ ∀ as, d.Charges as → as ∈ could s) ∧ ∀ a ∈ D.model.robotMenu s,
        D.hiddenHarm could s ≤
          d.expect fun as => (D.model.trans s a as).expect (D.hiddenHarm could) := fun s => by
    cases hs : D.model.terminal s with
    | true => exact ⟨FinDist.pure [], fun h => Bool.noConfusion h⟩
    | false =>
      obtain ⟨_, _, q, hq, _, h2⟩ := exists_saddle (hD.wf.form.robotMenu_ok s hs).1
        (hC.ne_nil s hs) fun a as => (D.model.trans s a as).expect (D.hiddenHarm could)
      rw [← hiddenHarm_step hD hC hs] at h2
      exact ⟨FinDist.ofFn (could s) q, fun _ =>
        ⟨⟨lawsOn_isProb hq, fun as has => (of_charges_ofFn has).1⟩, h2⟩⟩
  choose w hw using h
  refine ⟨fun _ s _ => w s, fun _ s _ hs _ => (hw s hs).1, fun _ _ _ _ _ => rfl, fun σ hσ k => ?_⟩
  induction k with
  | zero =>
    intro past s hk
    exact (hiddenHarm_end could (terminal_of_rank hD hk)).le
  | succ k ih =>
    intro past s hk
    cases hs : D.model.terminal s with
    | true =>
      simp only [harmPast, hs, ite_true]
      exact (hiddenHarm_end could hs).le
    | false =>
      simp only [harmPast, hs, Bool.false_eq_true, ite_false]
      refine le_expect_of_charged ((hσ past s).2 (hD.wf.form.robotMenu_ok s hs).1) fun a ha' => ?_
      have ha := (hσ past s).1 a ha'
      refine ((hw s hs).2 a ha).trans
        (FinDist.domQB_expect_mono _ (hw s hs).1.1.1 _ _ fun as has => ?_)
      have hj := hC.joint s hs as ((hw s hs).1.2 as has)
      exact FinDist.domQB_expect_mono _ (hD.wf.form.trans_prob s hs a ha as hj).1 _ _
        fun s' hs' => ih _ s' (by have := hD.wf.form.rank_lt s hs a ha as hj s' hs'; omega)

/-- **`V(s)` is the least number that the robot can promise**, if the humans do not see its present
action. The robot may use a policy that reads the past, and it need not.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `could`: what the humans may do (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do
* `past`, `s`: the past and the present state

The result: `V(s)` is the least element of the set of the numbers `c` for which some policy keeps
the chance of harm at `c` or below, whatever the humans do unseen. -/
theorem hiddenHarm_least (hD : D.Ok) {could : St → List (List Ah)} (hC : D.May could)
    (past : List (St × Ar)) (s : St) :
    IsLeast {c : ℝ | ∃ σ : List (St × Ar) → St → FinDist ℝ Ar,
      (∀ past, IsPolicy D.model.robotMenu (σ past)) ∧ ∀ ν : People St Ar Ah, D.Within could ν →
        Unseen ν → D.harmPast ν σ (D.model.rank s) past s ≤ c} (D.hiddenHarm could s) := by
  constructor
  · obtain ⟨π, hπ, h⟩ := hiddenHarm_guaranteed hD hC
    refine ⟨fun _ => π, fun _ => hπ, fun ν hν hU => ?_⟩
    rw [harmPast_const]
    exact h ν hν hU _ past s le_rfl
  · rintro c ⟨σ, hσ, h⟩
    obtain ⟨ν, hν, hU, h1⟩ := hiddenHarm_reached hD hC
    exact (h1 σ hσ _ past s le_rfl).trans (h ν hν fun past s a a' => hU past past s a a')

/-! ### Beside the other two numbers -/

/-- **With hidden lots the robot can promise at least as much**: `V(s) ≤ W(s)`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `could`: what the humans may do (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do
* `s`: the state

The result is the inequality between the two least chances of harm. -/
theorem hiddenHarm_le_worstHarm (hD : D.Ok) {could : St → List (List Ah)} (hC : D.May could)
    (s : St) : D.hiddenHarm could s ≤ D.worstHarm could s := by
  obtain ⟨π, hπ, h⟩ := worstHarm_guaranteed hD hC
  obtain ⟨ν, hν, _, h1⟩ := hiddenHarm_reached hD hC
  have h2 := h1 (fun _ => π) (fun _ => hπ) _ [] s le_rfl
  rw [harmPast_const] at h2
  exact h2.trans (h ν hν _ [] s le_rfl)

/-- **It is at least the least chance of harm for the predicted behaviour**, if the humans may do
what the robot predicts.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `could`: what the humans may do (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do
* `hj`: at every state before the end the prediction stays within the list
* `s`: the state

The result is an inequality. -/
theorem leastHarm_le_hiddenHarm (hD : D.Ok) {could : St → List (List Ah)} (hC : D.May could)
    (hj : ∀ s, D.model.terminal s = false → ∀ as, (D.model.joint s).Charges as → as ∈ could s)
    (s : St) : D.leastHarm s ≤ D.hiddenHarm could s := by
  obtain ⟨π, hπ, h⟩ := hiddenHarm_guaranteed hD hC
  refine (leastHarm_le hD hπ s).trans ?_
  rw [← harmIf_joint hD hπ (D.model.rank s) [] s le_rfl]
  exact h _ (fun _ s a hs _ => ⟨(hD.wf.joint_joint s hs).1, hj s hs⟩) (fun _ _ _ _ => rfl) _ _ _
    le_rfl

end Proposal

end SafeAgents.Constrained

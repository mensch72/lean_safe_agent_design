import Trial.Rules.VersionsHidden

/-!
# The charge for a contribution to harm, with hidden lots

`Trial/Rules/VersionsHidden.lean` defines `V(s)` (`Proposal.hiddenHarm`), the least chance of harm
that the robot can promise if it draws lots that the humans do not see. This file asks what the
charge for a contribution to harm becomes if `V` stands in the place of `W`
(`Proposal.worstHarm`). There are two ways.

* **`Proposal.hiddenRise`**: a charge for one action, by how much it raises `V` at worst. The
  chance of harm is at most `V(s)` plus the mean sum of these charges, whatever the humans do, also
  if they see the action (`harmIf_le_rises`). But it may happen that every action is charged, also
  under the lots that keep the promise.
* **`Proposal.lotCharge`**: a charge for the lots as a whole. It is at least 0 and at most the
  mean of the charges for the actions (`lotCharge_range`), some policy has the charge 0 everywhere
  (`lotCharge_zero`), and the chance of harm is at most `V(s)` plus the mean sum of these charges if
  the humans do not see the action (`harmIf_le_lots`).

`Trial/Rules/VersionsCorridor.lean` has an example in which no charge for single actions does what
the charge for the lots does.

Definitions: `Proposal.hiddenRise`, `Proposal.lotCharge`.
-/

namespace SafeAgents.Constrained

open Responsibility (lmax lmin_le le_lmax lmax_le)

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

namespace Proposal

variable (D : Proposal n St Ar Ah Γ Θ)

/-- **The charge for one action, with hidden lots**: by how much the action raises, at worst, the
least chance of harm that the robot can promise.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `could`: what the humans may do
* the unnamed policy is not read
* `s`, `a`: the state and the action

The result is `max E[V(s')|s,a] − V(s)` with `V = D.hiddenHarm could`. -/
noncomputable def hiddenRise (could : St → List (List Ah)) (_ : St → FinDist ℝ Ar) (s : St)
    (a : Ar) : ℝ := D.afterWorst could (D.hiddenHarm could) s a - D.hiddenHarm could s

/-- **The charge for the lots as a whole**: by how much the present law of the robot raises, at
worst, the least chance of harm that it can promise. The humans do not see what is drawn.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `could`: what the humans may do
* `π`: the robot's policy; only its law at `s` is read
* `s`: the state

The result is a real number. -/
noncomputable def lotCharge (could : St → List (List Ah)) (π : St → FinDist ℝ Ar) (s : St) : ℝ :=
  lmax (fun as => (π s).expect fun a => (D.model.trans s a as).expect (D.hiddenHarm could))
    (could s) - D.hiddenHarm could s

variable {D}

/-- **The charge for an action is at least 0.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `could`: what the humans may do (implicit)
* `hD`, `hC`: the laws of the data and of the list
* `π`: the policy, not read
* `s`, `hs`, `a`, `ha`: a state before the end and an action of its menu (`s`, `a` implicit)

The result is an inequality. -/
theorem hiddenRise_nonneg (hD : D.Ok) {could : St → List (List Ah)} (hC : D.May could)
    (π : St → FinDist ℝ Ar) {s : St} (hs : D.model.terminal s = false) {a : Ar}
    (ha : a ∈ D.model.robotMenu s) : 0 ≤ D.hiddenRise could π s a := by
  refine sub_nonneg.2 ?_
  rw [hiddenHarm_step hD hC hs]
  exact (lotsValue_le_seen (hD.wf.form.robotMenu_ok s hs).1 (hC.ne_nil s hs) _).trans (lmin_le _ ha)

/-- **The charge for the lots is at least 0 and at most the mean of the charges for the actions.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `could`: what the humans may do (implicit)
* `hD`, `hC`: the laws of the data and of the list
* `π`, `hπ`: the robot's policy (`π` implicit)
* `s`, `hs`: a state before the end (`s` implicit)

The result is a conjunction. -/
theorem lotCharge_range (hD : D.Ok) {could : St → List (List Ah)} (hC : D.May could)
    {π : St → FinDist ℝ Ar} (hπ : IsPolicy D.model.robotMenu π) {s : St}
    (hs : D.model.terminal s = false) :
    0 ≤ D.lotCharge could π s ∧
      D.lotCharge could π s ≤ (π s).expect (D.hiddenRise could π s) := by
  have hm := (hD.wf.form.robotMenu_ok s hs).1
  have hp := (hπ s).2 hm
  constructor
  · obtain ⟨_, _, q, hq, _, h2⟩ := exists_saddle hm (hC.ne_nil s hs)
      fun a as => (D.model.trans s a as).expect (D.hiddenHarm could)
    rw [← hiddenHarm_step hD hC hs] at h2
    have h := le_expect_of_charged hp fun a ha => h2 a ((hπ s).1 a ha)
    rw [CIRL.expect_comm] at h
    exact sub_nonneg.2 (h.trans (expect_le_of_charged (lawsOn_isProb hq) fun as has =>
      le_lmax (fun as => (π s).expect fun a => (D.model.trans s a as).expect (D.hiddenHarm could))
        (of_charges_ofFn has).1))
  · have e : (π s).expect (D.hiddenRise could π s) =
        (π s).expect (D.afterWorst could (D.hiddenHarm could) s) - D.hiddenHarm could s := by
      simp only [sub_eq_add_neg]
      exact expect_add_const hp _ _
    rw [e]
    refine sub_le_sub_right (lmax_le _ (hC.ne_nil s hs) fun as has => ?_) _
    exact FinDist.domQB_expect_mono _ hp.1 _ _ fun a _ => le_lmax _ has

/-- **Some policy has the charge 0 everywhere.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `could`: what the humans may do (implicit)
* `hD`, `hC`: the laws of the data and of the list

The result is a policy with this property at every state before the end. -/
theorem lotCharge_zero (hD : D.Ok) {could : St → List (List Ah)} (hC : D.May could) :
    ∃ π, IsPolicy D.model.robotMenu π ∧
      ∀ s, D.model.terminal s = false → D.lotCharge could π s = 0 := by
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
  exact ⟨π, hπ, fun s hs => le_antisymm (sub_nonpos.2 (lmax_le _ (hC.ne_nil s hs) (hv s hs)))
    (lotCharge_range hD hC hπ hs).1⟩

/-! ### Summed over a play -/

/-- **Whatever the humans do, also if they see the action**: the chance of harm is at most `V(s)`
plus the mean sum of the charges for the actions.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `could`: what the humans may do (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do
* `ν`, `hν`: a way in which the humans behave; it stays within the list (`ν` implicit)
* `π`, `hπ`: the robot's policy (`π` implicit)
* `k`, `past`, `s`, `hk`: a number of steps after which the play has ended, the past, and the state

The result is an inequality. -/
theorem harmIf_le_rises (hD : D.Ok) {could : St → List (List Ah)} (hC : D.May could)
    {ν : People St Ar Ah} (hν : D.Within could ν) {π : St → FinDist ℝ Ar}
    (hπ : IsPolicy D.model.robotMenu π) :
    ∀ (k : ℕ) (past : List (St × Ar)) (s : St), D.model.rank s ≤ k →
      D.harmIf ν π k past s ≤
        D.hiddenHarm could s + D.sumIf (D.hiddenRise could π) ν π k past s := by
  intro k
  induction k with
  | zero =>
    intro past s hk
    rw [hiddenHarm_end could (terminal_of_rank hD hk)]
    exact (add_zero _).ge
  | succ k ih =>
    intro past s hk
    cases hs : D.model.terminal s with
    | true =>
      simp only [harmIf, sumIf, hs, ite_true]
      rw [hiddenHarm_end could hs, add_zero]
    | false =>
      simp only [harmIf, sumIf, hs, Bool.false_eq_true, ite_false]
      have hp := (hπ s).2 (hD.wf.form.robotMenu_ok s hs).1
      rw [add_comm (D.hiddenHarm could s), ← expect_add_const hp]
      refine FinDist.domQB_expect_mono _ hp.1 _ _ fun a ha' => ?_
      have ha := (hπ s).1 a ha'
      obtain ⟨h1, h2⟩ := hν past s a hs ha
      have e : ∀ x : ℝ, D.hiddenRise could π s a + x + D.hiddenHarm could s =
          x + D.afterWorst could (D.hiddenHarm could) s a := fun x => by
        rw [hiddenRise]
        ring
      rw [e, ← expect_add_const h1]
      refine FinDist.domQB_expect_mono _ h1.1 _ _ fun as has => ?_
      have hj := hC.joint s hs as (h2 as has)
      have hq := hD.wf.form.trans_prob s hs a ha as hj
      refine (FinDist.domQB_expect_mono _ hq.1 _ (fun s' => D.hiddenHarm could s' +
        D.sumIf (D.hiddenRise could π) ν π k ((s, a) :: past) s') fun s' hs' => ih _ s' (by
          have := hD.wf.form.rank_lt s hs a ha as hj s' hs'
          omega)).trans ?_
      rw [FinDist.expect_add_fun, add_comm]
      exact add_le_add le_rfl (le_lmax _ (h2 as has))

/-- **If the humans do not see the action**: the chance of harm is at most `V(s)` plus the mean sum
of the charges for the lots.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `could`: what the humans may do (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do
* `ν`, `hν`, `hU`: a way in which the humans behave; it stays within the list and does not read the
  present action (`ν` implicit)
* `π`, `hπ`: the robot's policy (`π` implicit)
* `k`, `past`, `s`, `hk`: a number of steps after which the play has ended, the past, and the state

The result is an inequality. -/
theorem harmIf_le_lots (hD : D.Ok) {could : St → List (List Ah)} (hC : D.May could)
    {ν : People St Ar Ah} (hν : D.Within could ν) (hU : Unseen ν) {π : St → FinDist ℝ Ar}
    (hπ : IsPolicy D.model.robotMenu π) :
    ∀ (k : ℕ) (past : List (St × Ar)) (s : St), D.model.rank s ≤ k →
      D.harmIf ν π k past s ≤
        D.hiddenHarm could s + D.sumIf (fun s _ => D.lotCharge could π s) ν π k past s := by
  intro k
  induction k with
  | zero =>
    intro past s hk
    rw [hiddenHarm_end could (terminal_of_rank hD hk)]
    exact (add_zero _).ge
  | succ k ih =>
    intro past s hk
    cases hs : D.model.terminal s with
    | true =>
      simp only [harmIf, sumIf, hs, ite_true]
      rw [hiddenHarm_end could hs, add_zero]
    | false =>
      simp only [harmIf, sumIf, hs, Bool.false_eq_true, ite_false]
      have hm := (hD.wf.form.robotMenu_ok s hs).1
      obtain ⟨a₀, ha₀⟩ := List.exists_mem_of_ne_nil _ hm
      have hp := (hπ s).2 hm
      obtain ⟨h1, h2⟩ := hν past s a₀ hs ha₀
      -- the first summand after one round: at most the present value and the charge for the lots
      have h3 : ((π s).expect fun a => (ν past s a₀).expect fun as =>
          (D.model.trans s a as).expect (D.hiddenHarm could)) ≤
            D.hiddenHarm could s + D.lotCharge could π s := by
        rw [CIRL.expect_comm, lotCharge, add_sub_cancel]
        exact expect_le_of_charged h1 fun as has => le_lmax (fun as => (π s).expect fun a =>
          (D.model.trans s a as).expect (D.hiddenHarm could)) (h2 as has)
      have h4 : ((π s).expect fun a => D.lotCharge could π s + (ν past s a).expect fun as =>
          (D.model.trans s a as).expect
            (D.sumIf (fun s _ => D.lotCharge could π s) ν π k ((s, a) :: past))) =
          ((π s).expect fun a => (ν past s a₀).expect fun as => (D.model.trans s a as).expect
            (D.sumIf (fun s _ => D.lotCharge could π s) ν π k ((s, a) :: past))) +
              D.lotCharge could π s := by
        rw [← expect_add_const hp]
        refine congrArg _ (funext fun a => ?_)
        rw [hU past s a a₀, add_comm]
      rw [h4]
      refine (FinDist.domQB_expect_mono _ hp.1 _ (fun a => ((ν past s a₀).expect fun as =>
        (D.model.trans s a as).expect (D.hiddenHarm could)) + (ν past s a₀).expect fun as =>
          (D.model.trans s a as).expect (D.sumIf (fun s _ => D.lotCharge could π s) ν π k
            ((s, a) :: past))) fun a ha' => ?_).trans ?_
      · have ha := (hπ s).1 a ha'
        rw [hU past s a a₀, ← FinDist.expect_add_fun]
        refine FinDist.domQB_expect_mono _ h1.1 _ _ fun as has => ?_
        have hj := hC.joint s hs as (h2 as has)
        rw [← FinDist.expect_add_fun]
        exact FinDist.domQB_expect_mono _ (hD.wf.form.trans_prob s hs a ha as hj).1 _ _
          fun s' hs' => ih _ s' (by have := hD.wf.form.rank_lt s hs a ha as hj s' hs'; omega)
      · rw [FinDist.expect_add_fun]
        linarith

end Proposal

end SafeAgents.Constrained

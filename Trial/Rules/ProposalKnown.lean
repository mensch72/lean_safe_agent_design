import Trial.Rules.ProposalWorst

/-!
# Trial: Contributions to harm by what people may do: with help, by risk, by negligence

`Trial/Rules/ProposalWorst.lean` has a reading of the robot's contribution to a harm that asks what
the humans *may* do, not what the robot predicts: by how much does the action raise `W(s)`, the
least chance of harm that the robot can guarantee? This file has three more readings of this kind.
In the tree in which the humans decide each of them is a degree of responsibility of the library
`Responsibility/` (`Trial/Rules/ProposalKnownDegree.lean`).

* **With help** (`Proposal.harmHelped`): by how much does the action raise `Γ(s)`, the least chance
  of harm if the humans help to avoid it? So it counts only the harm that nobody can undo later.
* **Risk** (`Proposal.harmRisk`): suppose the humans answer each state in one fixed way. If the
  robot knew this way, it could keep the chance of harm at some least value `V(s)`. How far can the
  action raise this value, for the way for which it raises it most?
* **Negligence** (`Proposal.harmNegligence`): the risk of the action, less the least risk of an
  action at this state.

**What each of them bounds.**

* Whatever the humans do, the chance of harm is **at least** `Γ` at the start plus the mean of the
  sum of the contributions of the first reading (`Proposal.helped_le_harmIf`).
* For humans who answer each state in one fixed way, the chance of harm is at most `V` at the start
  plus the mean of the sum of the risks (`Proposal.harmIf_le_risk`). This is a bound of a *regret*:
  it compares the robot with one that knows what the humans will do.
* Under the proposed rule with the risk, if at every state some action keeps everything, this regret
  is at most `rank·(α·U + log N)/b_R` (`Proposal.Held.play_risk`).

**What the risk cannot say.** The bound is for humans who answer in one fixed way. And an action can
have the risk 0 although nobody can make use of that **[by hand]**: let the robot guess left or
right, after the action and at the same time as a human, and let harm occur if the guess is wrong.
A robot that knew the human's way would guess right. So the action has the risk 0, but against a
human who takes either way with probability 1/2 every guess leads to harm with probability 1/2.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `Proposal.Answers`, `.helpedHarm`, `.harmHelped`, `.harmRisk`, `.harmNegligence`.
-/

namespace SafeAgents.Constrained

open Responsibility (lmin lmax lmin_le le_lmin exists_lmin_eq lmin_congr le_lmax lmax_le
  exists_lmax_eq)

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

namespace Proposal

variable (D : Proposal n St Ar Ah Γ Θ)

/-! ### The definitions -/

/-- **The fixed ways in which the humans may answer**: one joint action for each state, from the
list of what they may do.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `could`: what the humans may do at each state

The result is a set of functions of the state. Nothing is asked at end states. -/
def Answers (could : St → List (List Ah)) : Set (St → List Ah) :=
  {x | ∀ s, D.model.terminal s = false → x s ∈ could s}

/-- **The least mean after an action**, over what the humans may do.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `could`: what the humans may do at each state
* `f`: a function of the state
* `s`, `a`: the state and the robot's action

The result is a real number. -/
noncomputable def afterHelp (could : St → List (List Ah)) (f : St → ℝ) (s : St) (a : Ar) : ℝ :=
  lmin (fun as => (D.model.trans s a as).expect f) (could s)

/-- **`Γ(s)`, the least chance of harm if the humans help** to avoid it.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `could`: what the humans may do at each state

The result is a function of the state: 1 or 0 at the end, before it the least mean at the next state
over the robot's actions and what the humans may do. -/
noncomputable def helpedHarm (could : St → List (List Ah)) : St → ℝ :=
  below D.model.rank fun s f => if D.model.terminal s then (if D.harmful s then 1 else 0) else
    lmin (D.afterHelp could f s) (D.model.robotMenu s)

/-- **Contribution to harm with help**: by how much the action raises the least chance of harm that
the robot and the humans can still reach together.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `could`: what the humans may do at each state
* the unnamed policy is not read
* `s`, `a`: the state and the robot's action

The result is `min E[Γ(s')|s,a] − Γ(s)` with `Γ = D.helpedHarm could`. -/
noncomputable def harmHelped (could : St → List (List Ah)) (_ : St → FinDist ℝ Ar) (s : St)
    (a : Ar) : ℝ := D.afterHelp could (D.helpedHarm could) s a - D.helpedHarm could s

/-- **Contribution to harm by risk**: the greatest rise of the least chance of harm, over the fixed
ways in which the humans may answer. For one way `x` the list of what they may do has the one entry
`x(s)`, so `D.worstHarm fun s => [x s]` is the least chance of harm if the robot knows `x`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `could`: what the humans may do at each state
* `π`: a policy; it is not read
* `s`, `a`: the state and the robot's action

The result is a real number. -/
noncomputable def harmRisk (could : St → List (List Ah)) (π : St → FinDist ℝ Ar) (s : St)
    (a : Ar) : ℝ :=
  sSup ((fun x : St → List Ah => D.harmWorst (fun s => [x s]) π s a) '' D.Answers could)

/-- **Contribution to harm by negligence**: the risk of the action, less the least risk of an action
at this state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `could`: what the humans may do at each state
* `π`: a policy; it is not read
* `s`, `a`: the state and the robot's action

The result is a real number. -/
noncomputable def harmNegligence (could : St → List (List Ah)) (π : St → FinDist ℝ Ar) (s : St)
    (a : Ar) : ℝ :=
  D.harmRisk could π s a - lmin (D.harmRisk could π s) (D.model.robotMenu s)

variable {D} {could : St → List (List Ah)}

/-! ### With help -/

/-- The value at an end state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `could`, `s`, `hs`: what the humans may do, and an end state

The result is an equation. -/
theorem helpedHarm_end (could : St → List (List Ah)) {s : St} (hs : D.model.terminal s = true) :
    D.helpedHarm could s = if D.harmful s then 1 else 0 := by
  rw [helpedHarm, below_eq]
  simp only [hs, ite_true]

/-- The value before the end: the least one over the robot's actions.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `could`: what the humans may do at each state (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do
* `s`, `hs`: a state before the end

The result is an equation. -/
theorem helpedHarm_step (hD : D.Ok) (hC : D.May could) {s : St}
    (hs : D.model.terminal s = false) : D.helpedHarm could s =
      lmin (D.afterHelp could (D.helpedHarm could) s) (D.model.robotMenu s) := by
  refine (below_eq _ _ _).trans ?_
  simp only [hs, Bool.false_eq_true, ite_false]
  exact lmin_congr _ fun a ha => lmin_congr _ fun as has =>
    trans_reads hD hC hs ha has fun s' hs' => ite_eq_left hs'

/-- **No contribution with help is negative**, and some action has the contribution 0.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `could`: what the humans may do at each state (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do
* `π`: a policy; it is not read
* `s`, `hs`: a state before the end

The result is a conjunction. -/
theorem harmHelped_nonneg (hD : D.Ok) (hC : D.May could) (π : St → FinDist ℝ Ar) {s : St}
    (hs : D.model.terminal s = false) : (∀ a ∈ D.model.robotMenu s, 0 ≤ D.harmHelped could π s a) ∧
      ∃ a ∈ D.model.robotMenu s, D.harmHelped could π s a = 0 := by
  constructor
  · intro a ha
    refine sub_nonneg.2 ?_
    rw [helpedHarm_step hD hC hs]
    exact lmin_le _ ha
  · obtain ⟨a, ha, e⟩ := exists_lmin_eq (D.afterHelp could (D.helpedHarm could) s)
      (hD.wf.form.robotMenu_ok s hs).1
    refine ⟨a, ha, sub_eq_zero.2 ?_⟩
    rw [helpedHarm_step hD hC hs]
    exact e.symm

/-- **Whatever the humans do, the chance of harm is at least `Γ(s)` plus the mean of the
contributions with help.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `could`: what the humans may do at each state (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do
* `ν`, `hν`: a way in which the humans behave; it stays within the list
* `π`, `hπ`: the robot's policy
* `k`, `past`, `s`, `hk`: a number of steps after which the play has ended, the past, and the state

The result is an inequality. -/
theorem helped_le_harmIf (hD : D.Ok) (hC : D.May could) {ν : People St Ar Ah}
    (hν : D.Within could ν) {π : St → FinDist ℝ Ar} (hπ : IsPolicy D.model.robotMenu π) :
    ∀ (k : ℕ) (past : List (St × Ar)) (s : St), D.model.rank s ≤ k →
      D.helpedHarm could s + D.sumIf (D.harmHelped could π) ν π k past s ≤
        D.harmIf ν π k past s := by
  intro k
  induction k with
  | zero =>
    intro past s hk
    rw [helpedHarm_end could (terminal_of_rank hD hk)]
    exact (add_zero _).le
  | succ k ih =>
    intro past s hk
    cases hs : D.model.terminal s with
    | true =>
      simp only [harmIf, sumIf, hs, ite_true]
      rw [helpedHarm_end could hs, add_zero]
    | false =>
      simp only [harmIf, sumIf, hs, Bool.false_eq_true, ite_false]
      have hp := (hπ s).2 (hD.wf.form.robotMenu_ok s hs).1
      rw [add_comm (D.helpedHarm could s), ← expect_add_const hp]
      refine FinDist.domQB_expect_mono _ hp.1 _ _ fun a ha' => ?_
      have ha := (hπ s).1 a ha'
      obtain ⟨h1, h2⟩ := hν past s a hs ha
      have e : ∀ x : ℝ, D.harmHelped could π s a + x + D.helpedHarm could s =
          x + D.afterHelp could (D.helpedHarm could) s a := fun x => by
        rw [harmHelped]
        ring
      rw [e, ← expect_add_const h1]
      refine FinDist.domQB_expect_mono _ h1.1 _ _ fun as has => ?_
      have hj := hC.joint s hs as (h2 as has)
      have hq := hD.wf.form.trans_prob s hs a ha as hj
      refine le_trans ?_ (FinDist.domQB_expect_mono _ hq.1 (fun s' => D.helpedHarm could s' +
        D.sumIf (D.harmHelped could π) ν π k ((s, a) :: past) s') _ fun s' hs' => ih _ s' (by
          have := hD.wf.form.rank_lt s hs a ha as hj s' hs'
          omega))
      rw [FinDist.expect_add_fun, add_comm]
      exact add_le_add (lmin_le (fun as => (D.model.trans s a as).expect (D.helpedHarm could))
        (h2 as has)) le_rfl

/-! ### The risk -/

/-- One fixed way is a list with one entry for each state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `could`: what the humans may do at each state (implicit)
* `hC`: the laws of the list of what the humans may do
* `x`, `hx`: a fixed way in which the humans may answer

The result is `D.May`. -/
theorem May.single (hC : D.May could) {x : St → List Ah} (hx : x ∈ D.Answers could) :
    D.May fun s => [x s] where
  ne_nil _ _ := List.cons_ne_nil _ _
  joint s hs as has := by
    obtain rfl := List.mem_singleton.1 has
    exact hC.joint s hs _ (hx s hs)

/-- The greatest mean over a list with one entry.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `f`, `s`, `a`, `x`: a function of the state, the state, the robot's action, and the entries

The result is an equation. -/
theorem afterWorst_single (f : St → ℝ) (s : St) (a : Ar) (x : St → List Ah) :
    D.afterWorst (fun s => [x s]) f s a = (D.model.trans s a (x s)).expect f :=
  le_antisymm (lmax_le _ (List.cons_ne_nil _ _) fun as has => by
    rw [List.mem_singleton.1 has]) (le_lmax (f := fun as => (D.model.trans s a as).expect f)
      (List.mem_singleton.2 rfl))

/-- There is a fixed way.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `could`: what the humans may do at each state (implicit)
* `hC`: the laws of the list of what the humans may do

The result: the set is not empty. -/
theorem answers_nonempty (hC : D.May could) : (D.Answers could).Nonempty := by
  have h : ∀ s, ∃ as, D.model.terminal s = false → as ∈ could s := fun s => by
    cases hs : D.model.terminal s with
    | true => exact ⟨[], fun h => Bool.noConfusion h⟩
    | false =>
      obtain ⟨as, has⟩ := List.exists_mem_of_ne_nil _ (hC.ne_nil s hs)
      exact ⟨as, fun _ => has⟩
  choose x hx using h
  exact ⟨x, hx⟩

/-- `W` lies between 0 and 1.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `could`: what the humans may do at each state (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do
* `s`: the state

The result is a conjunction. -/
theorem worstHarm_unit (hD : D.Ok) (hC : D.May could) (s : St) :
    0 ≤ D.worstHarm could s ∧ D.worstHarm could s ≤ 1 := by
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    cases hs : D.model.terminal s with
    | true =>
      rw [worstHarm_end could hs]
      cases D.harmful s <;> norm_num
    | false =>
      have mean : ∀ a ∈ D.model.robotMenu s, ∀ as ∈ could s,
          0 ≤ (D.model.trans s a as).expect (D.worstHarm could) ∧
            (D.model.trans s a as).expect (D.worstHarm could) ≤ 1 := fun a ha as has => by
        have hj := hC.joint s hs as has
        have hq := hD.wf.form.trans_prob s hs a ha as hj
        exact ⟨le_expect_of_charged hq fun s' hs' =>
          (ih _ (hD.wf.form.rank_lt s hs a ha as hj s' hs') s' rfl).1,
          expect_le_of_charged hq fun s' hs' =>
            (ih _ (hD.wf.form.rank_lt s hs a ha as hj s' hs') s' rfl).2⟩
      rw [worstHarm_step hD hC hs]
      obtain ⟨as₀, has₀⟩ := List.exists_mem_of_ne_nil _ (hC.ne_nil s hs)
      constructor
      · exact le_lmin _ (hD.wf.form.robotMenu_ok s hs).1 fun a ha =>
          (mean a ha as₀ has₀).1.trans (le_lmax (f := fun as =>
            (D.model.trans s a as).expect (D.worstHarm could)) has₀)
      · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hD.wf.form.robotMenu_ok s hs).1
        exact (lmin_le _ ha).trans (lmax_le _ (hC.ne_nil s hs) fun as has => (mean a ha as has).2)

/-- The rises for the fixed ways are bounded.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `could`: what the humans may do at each state (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do
* `π`: a policy; it is not read
* `s`, `hs`, `a`, `ha`: a state before the end and an action of its menu

The result: 1 is an upper bound. -/
theorem bddAbove_risk (hD : D.Ok) (hC : D.May could) (π : St → FinDist ℝ Ar) {s : St}
    (hs : D.model.terminal s = false) {a : Ar} (ha : a ∈ D.model.robotMenu s) :
    BddAbove ((fun x : St → List Ah => D.harmWorst (fun s => [x s]) π s a) '' D.Answers could) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hC' := hC.single hx
  have h1 : D.afterWorst (fun s => [x s]) (D.worstHarm fun s => [x s]) s a ≤ 1 :=
    lmax_le _ (List.cons_ne_nil _ _) fun as has => expect_le_of_charged
      (hD.wf.form.trans_prob s hs a ha as (hC'.joint s hs as has)) fun s' _ =>
        (worstHarm_unit hD hC' s').2
  have h2 := (worstHarm_unit hD hC' s).1
  show D.afterWorst _ _ s a - D.worstHarm _ s ≤ 1
  linarith

/-- **The rise for one fixed way is at most the risk.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `could`: what the humans may do at each state (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do
* `π`: a policy; it is not read
* `x`, `hx`: a fixed way in which the humans may answer
* `s`, `hs`, `a`, `ha`: a state before the end and an action of its menu

The result is an inequality. -/
theorem le_harmRisk (hD : D.Ok) (hC : D.May could) (π : St → FinDist ℝ Ar) {x : St → List Ah}
    (hx : x ∈ D.Answers could) {s : St} (hs : D.model.terminal s = false) {a : Ar}
    (ha : a ∈ D.model.robotMenu s) :
    D.harmWorst (fun s => [x s]) π s a ≤ D.harmRisk could π s a :=
  le_csSup (bddAbove_risk hD hC π hs ha) ⟨x, hx, rfl⟩

/-- **No risk and no negligence is negative**, and some action has the negligence 0.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `could`: what the humans may do at each state (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do
* `π`: a policy; it is not read
* `s`, `hs`: a state before the end

The result is a conjunction. -/
theorem harmRisk_nonneg (hD : D.Ok) (hC : D.May could) (π : St → FinDist ℝ Ar) {s : St}
    (hs : D.model.terminal s = false) : (∀ a ∈ D.model.robotMenu s, 0 ≤ D.harmRisk could π s a) ∧
      (∀ a ∈ D.model.robotMenu s, 0 ≤ D.harmNegligence could π s a) ∧
        ∃ a ∈ D.model.robotMenu s, D.harmNegligence could π s a = 0 := by
  refine ⟨fun a ha => ?_, fun a ha => sub_nonneg.2 (lmin_le _ ha), ?_⟩
  · obtain ⟨x, hx⟩ := answers_nonempty hC
    exact ((harmWorst_nonneg hD (hC.single hx) π hs).1 a ha).trans (le_harmRisk hD hC π hx hs ha)
  · obtain ⟨a, ha, e⟩ := exists_lmin_eq (D.harmRisk could π s) (hD.wf.form.robotMenu_ok s hs).1
    exact ⟨a, ha, sub_eq_zero.2 e.symm⟩

/-! ### Humans who answer in one fixed way -/

/-- **Humans who answer each state in one fixed way.**

* `St`, `Ar`, `Ah`: the states, the robot's actions, the humans' actions (implicit)
* `x`: the joint action for each state
* the unnamed arguments, the past and the robot's action, are not read

The result is a way in which the humans behave. -/
noncomputable def answerBy (x : St → List Ah) : People St Ar Ah := fun _ s _ => FinDist.pure (x s)

/-- They stay within the list with this one entry.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `x`: the joint action for each state

The result is `D.Within`. -/
theorem answerBy_within (x : St → List Ah) :
    D.Within (fun s => [x s]) (answerBy x : People St Ar Ah) := fun _ _ _ _ _ =>
  ⟨FinDist.isProb_pure _, fun _ has => List.mem_singleton.2 (FinDist.Charges.of_pure has)⟩

/-- A greater number per round has a greater mean of the sum.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `could`: what the humans may do at each state (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do
* `ν`, `hν`: a way in which the humans behave; it stays within the list
* `π`, `hπ`: the robot's policy
* `g`, `g'`, `h`: two numbers per round, the first at most the second before the end
* `k`, `past`, `s`: a number of steps, the past and the state

The result is an inequality. -/
theorem sumIf_mono (hD : D.Ok) (hC : D.May could) {ν : People St Ar Ah} (hν : D.Within could ν)
    {π : St → FinDist ℝ Ar} (hπ : IsPolicy D.model.robotMenu π) {g g' : St → Ar → ℝ}
    (h : ∀ s, D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s, g s a ≤ g' s a) :
    ∀ (k : ℕ) (past : List (St × Ar)) (s : St), D.sumIf g ν π k past s ≤ D.sumIf g' ν π k past s
  | 0, _, _ => le_rfl
  | k + 1, past, s => by
    cases hs : D.model.terminal s with
    | true => simp only [sumIf, hs, ite_true, le_refl]
    | false =>
      simp only [sumIf, hs, Bool.false_eq_true, ite_false]
      refine FinDist.domQB_expect_mono _ ((hπ s).2 (hD.wf.form.robotMenu_ok s hs).1).1 _ _
        fun a ha' => ?_
      have ha := (hπ s).1 a ha'
      obtain ⟨h1, h2⟩ := hν past s a hs ha
      exact add_le_add (h s hs a ha) (FinDist.domQB_expect_mono _ h1.1 _ _ fun as has =>
        FinDist.domQB_expect_mono _
          (hD.wf.form.trans_prob s hs a ha as (hC.joint s hs as (h2 as has))).1 _ _
          fun s' _ => sumIf_mono hD hC hν hπ h k _ s')

/-- **The bound of the regret**: if the humans answer each state in one fixed way, the chance of
harm is at most the least one that a robot could reach that knows this way, plus the mean of the sum
of the risks.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `could`: what the humans may do at each state (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do
* `x`, `hx`: a fixed way in which the humans may answer
* `π`, `hπ`: the robot's policy
* `k`, `past`, `s`, `hk`: a number of steps after which the play has ended, the past, and the state

The result is an inequality. -/
theorem harmIf_le_risk (hD : D.Ok) (hC : D.May could) {x : St → List Ah} (hx : x ∈ D.Answers could)
    {π : St → FinDist ℝ Ar} (hπ : IsPolicy D.model.robotMenu π) (k : ℕ) (past : List (St × Ar))
    (s : St) (hk : D.model.rank s ≤ k) : D.harmIf (answerBy x) π k past s ≤
      D.worstHarm (fun s => [x s]) s + D.sumIf (D.harmRisk could π) (answerBy x) π k past s :=
  (harmIf_le_sum hD (hC.single hx) (answerBy_within x) hπ k past s hk).trans
    (add_le_add le_rfl (sumIf_mono hD (hC.single hx) (answerBy_within x) hπ
      (fun _ hs _ ha => le_harmRisk hD hC π hx hs ha) k past s))

/-- A robot that knows the humans' way does at least as well as one that has to be ready for all of
the list, and not better than with their help.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `could`: what the humans may do at each state (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do
* `x`, `hx`: a fixed way in which the humans may answer
* `s`: the state

The result is a chain of two inequalities. -/
theorem known_between (hD : D.Ok) (hC : D.May could) {x : St → List Ah} (hx : x ∈ D.Answers could)
    (s : St) : D.helpedHarm could s ≤ D.worstHarm (fun s => [x s]) s ∧
      D.worstHarm (fun s => [x s]) s ≤ D.worstHarm could s := by
  have hC' := hC.single hx
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    cases hs : D.model.terminal s with
    | true =>
      rw [helpedHarm_end could hs, worstHarm_end _ hs, worstHarm_end could hs]
      exact ⟨le_rfl, le_rfl⟩
    | false =>
      have hne := (hD.wf.form.robotMenu_ok s hs).1
      have hxs := hx s hs
      have hj := hC.joint s hs _ hxs
      rw [helpedHarm_step hD hC hs, worstHarm_step hD hC' hs, worstHarm_step hD hC hs]
      constructor
      · refine le_lmin _ hne fun a ha => (lmin_le _ ha).trans ?_
        rw [afterWorst_single]
        refine (lmin_le (fun as => (D.model.trans s a as).expect (D.helpedHarm could)) hxs).trans ?_
        exact FinDist.domQB_expect_mono _ (hD.wf.form.trans_prob s hs a ha _ hj).1 _ _
          fun s' hs' => (ih _ (hD.wf.form.rank_lt s hs a ha _ hj s' hs') s' rfl).1
      · refine le_lmin _ hne fun a ha => (lmin_le _ ha).trans ?_
        rw [afterWorst_single]
        refine le_trans ?_ (le_lmax (f := fun as => (D.model.trans s a as).expect
          (D.worstHarm could)) hxs)
        exact FinDist.domQB_expect_mono _ (hD.wf.form.trans_prob s hs a ha _ hj).1 _ _
          fun s' hs' => (ih _ (hD.wf.form.rank_lt s hs a ha _ hj s' hs') s' rfl).2

/-! ### Under the proposed rule -/

variable {b : Strengths} {v : Versions St Ar} {p : St → Ar → ℝ}

/-- **The regret under the proposed rule**: if the robot follows the rule with the risk as its
contribution to harm, and at every state some action keeps everything, then for every fixed way in
which the humans may answer the chance of harm is at most `rank(s)·(α·U + log N)/b_R` above the
least one that a robot could reach that knows this way.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `could`: what the humans may do at each state (implicit)
* `b`: the factors of the rule (implicit)
* `v`: the versions: reference, level and contribution to harm (implicit)
* `p`: a number for every state and action of the robot (implicit)
* `hH`: the setting: the data obey their laws, the behaviour follows the rule, no strength and no
  contribution is negative
* `U`, `hU`, `N`, `hN`: the bounds, with `0 ≤ U` and `1 ≤ N`
* `h`: at every state before the end some action keeps everything; so its risk is 0
* `hK`: the strength `b_R` for harm is positive
* `hC`, `hv`: the laws of what the humans may do, and that the rule uses this reading
* `x`, `hx`: a fixed way in which the humans may answer
* `past`, `s`: the past and the present state

The result is an inequality. -/
theorem Held.play_risk (hH : D.Held b v p) {U : ℝ} (hU : 0 ≤ U) {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ s, D.model.terminal s = false → ∃ a, D.KeepsAll v (D.policy p) U N s a)
    (hK : 0 < b.harm) (hC : D.May could) (hv : v.harm = D.harmRisk could) {x : St → List Ah}
    (hx : x ∈ D.Answers could) (past : List (St × Ar)) (s : St) :
    D.harmIf (answerBy x) (D.policy p) (D.model.rank s) past s ≤
      D.worstHarm (fun s => [x s]) s +
        D.model.rank s * ((b.alpha * U + Real.log N) / b.harm) :=
  harmIf_le hH.ok (hC.single hx) (answerBy_within x) hH.isPolicy (hH.budget_nonneg hU hN hK)
    (fun s hs => by
      obtain ⟨a, ha⟩ := h s hs
      refine hH.part_le hs ha hK fun c hc => ?_
      have h1 := (hH.parts hs hc).2.2.2
      rw [hv] at h1
      exact (mul_le_mul_of_nonneg_left (le_harmRisk hH.ok hC (D.policy p) hx hs hc) hK.le).trans h1)
    _ past s le_rfl

end Proposal

end SafeAgents.Constrained

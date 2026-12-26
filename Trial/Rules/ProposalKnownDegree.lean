import Trial.Rules.ProposalKnown
import Trial.Rules.ProposalWorstDegree

/-!
# Trial: The contributions with help, by risk and by negligence are degrees of responsibility

In the tree of a play in which the humans decide (`Proposal.peopleTree`) the sum of the third
reading of the contribution to harm is variant 2 of the library `Responsibility/`
(`Trial/Rules/ProposalWorstDegree.lean`). This file treats the variants 1, 3 and 4. At every node of
this tree the backward degree of responsibility of the robot for the harm is the sum, along the way,
of

* **variant 1**, guaranteed likelihood (`Rb_lbods`): the contributions with help,
  `Proposal.harmHelped` (`Proposal.helped_degree_eq_sum`);
* **variant 3**, risk taken (`Rb_odquws`): the risks, `Proposal.harmRisk`
  (`Proposal.risk_degree_eq_sum`);
* **variant 4**, negligence (`Rb_odquwns`): the negligences, `Proposal.harmNegligence`
  (`Proposal.negligence_degree_eq_sum`).

The variants 3 and 4 need an information model that never confuses two different information sets
(`KeepsLabels`), as variant 2 does; variant 1 reads no information model.

In this library a scenario fixes one answer of the humans for each information set, and here an
information set is a state. So a scenario is a fixed way to answer (`Proposal.Answers`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. It defines nothing
that needs a review.
-/

namespace SafeAgents.Constrained

open Responsibility (Sig GTree Path Step Res OwnerMap InfoModel like likeAt gammaT gamma dgamma
  dgammaT rho rhoDec rhoMin drho pathSum Rb_lbods Rb_odquws Rb_odquwns pmin pmax rmin rmax cmax
  pmin_le le_pmin pmax_le le_pmax rmin_le le_rmin lmin lmax lmin_le le_lmin exists_lmin_eq le_lmax)

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

namespace Proposal

variable [DecidableEq St] [Fintype St] {D : Proposal n St Ar Ah Γ Θ}
  {could : St → List (List Ah)}

/-! ### Strategies at the states of lower rank -/

/-- the chance of harm reads both strategies at the states from here on only.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state, as lists of joint actions (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do
* `σ`, `σ'`, `τ`, `τ'`, `m`, `h`, `h'`: strategies that agree at every state of rank below `m`
* `s`, `hs`: a state of rank below `m`

The result is an equation. -/
theorem risk_congr₂ (hD : D.Ok) (hC : D.May could)
    {σ σ' τ τ' : Responsibility.Profile (D.peopleSig could)} {m : ℕ}
    (h : ∀ s, D.model.rank s < m → σ (.inl s) = σ' (.inl s))
    (h' : ∀ s, D.model.rank s < m → τ (.inr s) = τ' (.inr s)) (s : St)
    (hs : D.model.rank s < m) : D.risk could σ τ s = D.risk could σ' τ' s := by
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    cases ht : D.model.terminal s with
    | true => rw [risk_end _ _ ht, risk_end _ _ ht]
    | false =>
      obtain ⟨a, ha⟩ := menu_get hD ht (σ (.inl s))
      obtain ⟨as, has⟩ := could_get hC ht (τ (.inr s))
      have ha' : (D.model.robotMenu s)[D.robotPlace could σ' s]? = some a := by
        rw [robotPlace, ← h s hs]
        exact ha
      have has' : (could s)[D.peoplePlace could τ' s]? = some as := by
        rw [peoplePlace, ← h' s hs]
        exact has
      rw [risk_go hD hC ht ha has, risk_go hD hC ht ha' has']
      exact trans_reads hD hC ht (List.mem_of_getElem? ha) (List.mem_of_getElem? has)
        fun s' hs' => ih _ hs' s' (hs'.trans hs) rfl

/-- a strategy that is changed at one state names the new action there.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state, as lists of joint actions (implicit)
* `σ`, `s`, `i`: a strategy, a state and a place in the robot's menu
* `a`, `ha`: the action at this place

The result is an equation. -/
theorem place_update {σ : Responsibility.Profile (D.peopleSig could)} {s : St}
    {i : (D.peopleSig could).Act (.inl s)} {a : Ar}
    (ha : (D.model.robotMenu s)[@Fin.val ((D.model.robotMenu s).length - 1 + 1) i]? = some a) :
    (D.model.robotMenu s)[D.robotPlace could (Function.update σ (.inl s) i) s]? = some a :=
  (congrArg (fun k : (D.peopleSig could).Act (.inl s) => (D.model.robotMenu s)[@Fin.val
    ((D.model.robotMenu s).length - 1 + 1) k]?) (Function.update_self (β := fun y =>
      (D.peopleSig could).Act y) (Sum.inl s) i σ)).trans ha

/-- the chance of harm if the robot's strategy is changed at the present state: the mean at the next
state for the old strategy.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state, as lists of joint actions (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do
* `σ`, `τ`: the strategies
* `s`, `hs`: a state before the end
* `i`, `a`, `ha`: a place in the robot's menu and the action there
* `as`, `has`: what the humans do at this state

The result is an equation. -/
theorem risk_update (hD : D.Ok) (hC : D.May could)
    {σ τ : Responsibility.Profile (D.peopleSig could)} {s : St}
    (hs : D.model.terminal s = false) {i : (D.peopleSig could).Act (.inl s)} {a : Ar}
    (ha : (D.model.robotMenu s)[@Fin.val ((D.model.robotMenu s).length - 1 + 1) i]? = some a)
    {as : List Ah} (has : (could s)[D.peoplePlace could τ s]? = some as) :
    D.risk could (Function.update σ (.inl s) i) τ s =
      (D.model.trans s a as).expect (D.risk could σ τ) := by
  rw [risk_go hD hC hs (place_update ha) has]
  exact trans_reads hD hC hs (List.mem_of_getElem? ha) (List.mem_of_getElem? has) fun s' hr =>
    risk_congr hD hC (fun s'' h'' => Function.update_of_ne (fun e => absurd (Sum.inl_injective e)
      fun e => by
        rw [e] at h''
        exact lt_irrefl _ h'') _ _) s' hr

/-! ### Fixed answers -/

/-- the answers that a strategy of the humans names.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`, `could`: the data and what the humans may do
* `τ`: a strategy of the humans
* `s`: the state

The result is a joint action; the empty one if there is none. -/
def answerOf (D : Proposal n St Ar Ah Γ Θ) (could : St → List (List Ah))
    (τ : Responsibility.Profile (D.peopleSig could)) (s : St) : List Ah :=
  ((could s)[D.peoplePlace could τ s]?).getD []

/-- before the end the answer stands at the place that the strategy names.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state, as lists of joint actions (implicit)
* `hC`: the laws of the list of what the humans may do
* `τ`, `s`, `hs`: a strategy of the humans and a state before the end

The result is an equation. -/
theorem answerOf_get (hC : D.May could) (τ : Responsibility.Profile (D.peopleSig could)) {s : St}
    (hs : D.model.terminal s = false) :
    (could s)[D.peoplePlace could τ s]? = some (D.answerOf could τ s) := by
  obtain ⟨as, has⟩ : ∃ as, (could s)[D.peoplePlace could τ s]? = some as :=
    could_get hC hs (τ (.inr s))
  rw [answerOf, has]
  rfl

/-- a strategy of the humans is a fixed way to answer.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state, as lists of joint actions (implicit)
* `hC`: the laws of the list of what the humans may do
* `τ`: a strategy of the humans

The result is that it is one of the answers. -/
theorem answerOf_mem (hC : D.May could) (τ : Responsibility.Profile (D.peopleSig could)) :
    D.answerOf could τ ∈ D.Answers could := fun _ hs =>
  List.mem_of_getElem? (answerOf_get hC τ hs)

/-- every fixed way to answer is a strategy of the humans.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state, as lists of joint actions (implicit)
* `x`, `hx`: a fixed way in which the humans may answer

The result is a strategy that names the same joint action at every state before the end. -/
theorem exists_answerOf {x : St → List Ah} (hx : x ∈ D.Answers could) :
    ∃ τ : Responsibility.Profile (D.peopleSig could), ∀ s, D.model.terminal s = false →
      D.answerOf could τ s = x s := by
  have h : ∀ s, ∃ j : Fin ((could s).length - 1 + 1), D.model.terminal s = false →
      ((could s)[(j : ℕ)]?).getD [] = x s := fun s => by
    cases hs : D.model.terminal s with
    | true => exact ⟨0, fun h => Bool.noConfusion h⟩
    | false =>
      obtain ⟨j, hj, e⟩ := List.getElem_of_mem (hx s hs)
      refine ⟨⟨j, by omega⟩, fun _ => ?_⟩
      show ((could s)[j]?).getD [] = x s
      rw [List.getElem?_eq_getElem hj, e]
      rfl
  choose j hj using h
  exact ⟨fun y => match y with
    | .inl s => (0 : Fin ((D.model.robotMenu s).length - 1 + 1))
    | .inr s => j s, hj⟩

omit [DecidableEq St] [Fintype St] in
/-- the value for one fixed way to answer reads it before the end only.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state, as lists of joint actions (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do
* `x`, `x'`, `hx`, `h`: two fixed ways to answer that agree before the end
* `s`: the state

The result is an equation. -/
theorem single_congr (hD : D.Ok) (hC : D.May could) {x x' : St → List Ah}
    (hx : x ∈ D.Answers could) (h : ∀ s, D.model.terminal s = false → x s = x' s) (s : St) :
    D.worstHarm (fun s => [x s]) s = D.worstHarm (fun s => [x' s]) s := by
  have hx' : x' ∈ D.Answers could := fun s hs => h s hs ▸ hx s hs
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    cases hs : D.model.terminal s with
    | true => rw [worstHarm_end _ hs, worstHarm_end _ hs]
    | false =>
      rw [worstHarm_step hD (hC.single hx) hs, worstHarm_step hD (hC.single hx') hs]
      refine Responsibility.lmin_congr _ fun a ha => ?_
      show lmax _ [x s] = lmax _ [x' s]
      rw [h s hs]
      refine Responsibility.lmax_congr _ fun as has => ?_
      obtain rfl := List.mem_singleton.1 has
      exact trans_reads hD (hC.single hx') hs ha (List.mem_singleton.2 rfl)
        fun s' hs' => ih _ hs' s' rfl

/-- **Against a fixed way to answer** no strategy of the robot brings the chance of harm below the
least one, and one strategy reaches it at every state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state, as lists of joint actions (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do
* `τ`: a strategy of the humans

The result is a conjunction. -/
theorem risk_known (hD : D.Ok) (hC : D.May could)
    (τ : Responsibility.Profile (D.peopleSig could)) :
    (∀ σ s, D.worstHarm (fun s => [D.answerOf could τ s]) s ≤ D.risk could σ τ s) ∧
      ∃ σ, ∀ s, D.risk could σ τ s = D.worstHarm (fun s => [D.answerOf could τ s]) s := by
  have hC' := hC.single (answerOf_mem hC τ)
  set x := D.answerOf could τ with hxd
  constructor
  · intro σ s
    induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
    | _ k ih =>
      subst hr
      cases hs : D.model.terminal s with
      | true => exact le_of_eq ((worstHarm_end _ hs).trans (risk_end _ _ hs).symm)
      | false =>
        obtain ⟨a, ha⟩ : ∃ a, (D.model.robotMenu s)[D.robotPlace could σ s]? = some a :=
          menu_get hD hs (σ (.inl s))
        have hm := List.mem_of_getElem? ha
        have hj := hC'.joint s hs (x s) (List.mem_singleton.2 rfl)
        rw [risk_go hD hC hs ha (answerOf_get hC τ hs), worstHarm_step hD hC' hs]
        refine (lmin_le _ hm).trans ?_
        rw [afterWorst_single]
        exact FinDist.domQB_expect_mono _ (hD.wf.form.trans_prob s hs a hm _ hj).1 _ _
          fun s' hs' => ih _ (hD.wf.form.rank_lt s hs a hm _ hj s' hs') s' rfl
  · have h : ∀ s, ∃ i : Fin ((D.model.robotMenu s).length - 1 + 1), D.model.terminal s = false →
        ∃ a, (D.model.robotMenu s)[(i : ℕ)]? = some a ∧
          D.afterWorst (fun s => [x s]) (D.worstHarm fun s => [x s]) s a =
            D.worstHarm (fun s => [x s]) s := fun s => by
      cases hs : D.model.terminal s with
      | true => exact ⟨0, fun h => Bool.noConfusion h⟩
      | false =>
        obtain ⟨a, ha, e⟩ := exists_lmin_eq
          (D.afterWorst (fun s => [x s]) (D.worstHarm fun s => [x s]) s)
          (hD.wf.form.robotMenu_ok s hs).1
        obtain ⟨i, hi, e'⟩ := List.getElem_of_mem ha
        refine ⟨⟨i, by omega⟩, fun _ => ⟨a, ?_, ?_⟩⟩
        · show (D.model.robotMenu s)[i]? = some a
          rw [List.getElem?_eq_getElem hi, e']
        · rw [worstHarm_step hD hC' hs]
          exact e.symm
    choose i hi using h
    let σ : Responsibility.Profile (D.peopleSig could) := fun y => match y with
      | .inl s => i s
      | .inr s => (0 : Fin ((could s).length - 1 + 1))
    refine ⟨σ, fun s => ?_⟩
    induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
    | _ k ih =>
      subst hr
      cases hs : D.model.terminal s with
      | true => exact (risk_end _ _ hs).trans (worstHarm_end _ hs).symm
      | false =>
        obtain ⟨a, ha, e⟩ := hi s hs
        have hm := List.mem_of_getElem? ha
        rw [risk_go hD hC hs (σ := σ) ha (answerOf_get hC τ hs), ← e, afterWorst_single]
        exact trans_reads hD hC' hs hm (List.mem_singleton.2 rfl) fun s' hs' => ih _ hs' s' rfl

/-- **With help** no pair of strategies brings the chance of harm below `Γ`, and one pair reaches it
at every state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state, as lists of joint actions (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do

The result is a conjunction. -/
theorem risk_helped (hD : D.Ok) (hC : D.May could) :
    (∀ (σ τ : Responsibility.Profile (D.peopleSig could)) (s : St),
      D.helpedHarm could s ≤ D.risk could σ τ s) ∧
    ∃ σ τ : Responsibility.Profile (D.peopleSig could), ∀ s,
      D.risk could σ τ s = D.helpedHarm could s := by
  constructor
  · intro σ τ s
    exact ((known_between hD hC (answerOf_mem hC τ) s).1).trans ((risk_known hD hC τ).1 σ s)
  · have h : ∀ s, ∃ (i : Fin ((D.model.robotMenu s).length - 1 + 1))
        (j : Fin ((could s).length - 1 + 1)), D.model.terminal s = false →
          ∃ a as, (D.model.robotMenu s)[(i : ℕ)]? = some a ∧ (could s)[(j : ℕ)]? = some as ∧
            (D.model.trans s a as).expect (D.helpedHarm could) = D.helpedHarm could s := fun s => by
      cases hs : D.model.terminal s with
      | true => exact ⟨0, 0, fun h => Bool.noConfusion h⟩
      | false =>
        obtain ⟨a, ha, e⟩ := exists_lmin_eq (D.afterHelp could (D.helpedHarm could) s)
          (hD.wf.form.robotMenu_ok s hs).1
        obtain ⟨as, has, e2⟩ := exists_lmin_eq
          (fun as => (D.model.trans s a as).expect (D.helpedHarm could)) (hC.ne_nil s hs)
        obtain ⟨i, hi, e'⟩ := List.getElem_of_mem ha
        obtain ⟨j, hj, e3⟩ := List.getElem_of_mem has
        refine ⟨⟨i, by omega⟩, ⟨j, by omega⟩, fun _ => ⟨a, as, ?_, ?_, ?_⟩⟩
        · show (D.model.robotMenu s)[i]? = some a
          rw [List.getElem?_eq_getElem hi, e']
        · show (could s)[j]? = some as
          rw [List.getElem?_eq_getElem hj, e3]
        · rw [helpedHarm_step hD hC hs, e]
          exact e2.symm
    choose i j hij using h
    let σ : Responsibility.Profile (D.peopleSig could) := fun y => match y with
      | .inl s => i s
      | .inr s => (0 : Fin ((could s).length - 1 + 1))
    let τ : Responsibility.Profile (D.peopleSig could) := fun y => match y with
      | .inl s => (0 : Fin ((D.model.robotMenu s).length - 1 + 1))
      | .inr s => j s
    refine ⟨σ, τ, fun s => ?_⟩
    induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
    | _ k ih =>
      subst hr
      cases hs : D.model.terminal s with
      | true => exact (risk_end _ _ hs).trans (helpedHarm_end _ hs).symm
      | false =>
        obtain ⟨a, as, ha, has, e⟩ := hij s hs
        rw [risk_go hD hC hs (σ := σ) (τ := τ) ha has, ← e]
        exact trans_reads hD hC hs (List.mem_of_getElem? ha) (List.mem_of_getElem? has)
          fun s' hs' => ih _ hs' s' rfl

/-! ### The values at the nodes -/

variable {I : Type} [DecidableEq I] {ag : OwnerMap (D.peopleSig could) I}
  {G : Responsibility.Group I} {IM : InfoModel I (D.peopleSig could) St ℝ}
  {T : GTree (D.peopleSig could) St ℝ}

/-- the likelihood of harm where the humans decide: the mean at the next state for their answer.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `I`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have, the constraints
  (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq I]`: equality in `St` can be decided; `St` is
  finite; equality in `I` can be decided
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state, as lists of joint actions (implicit)
* `ag`: who decides at each node (implicit)
* `G`: a group of players (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do
* `hG`, `hP`: the group owns the decisions of the robot and none of the humans
* `σ`, `τ`: the strategies
* `N`, `s`, `a`, `hs`, `ha`, `h`: a state before the end, a bound of its rank, and the robot's
  action
* `r`: a resolution of the ambiguity; there is none

The result is an equation. -/
theorem like_answer (hD : D.Ok) (hC : D.May could) (hG : ∀ s, ag (.inl s) ∈ G)
    (hP : ∀ s, ag (.inr s) ∉ G) (σ τ : Responsibility.Profile (D.peopleSig could)) {N : ℕ} {s : St}
    {a : Ar} (hs : D.model.terminal s = false) (ha : a ∈ D.model.robotMenu s)
    (h : D.model.rank s ≤ N + 1) (r : Res (D.answerTree could (D.peopleTree could N) s a)) :
    like ag G D.harmEvent σ τ (D.answerTree could (D.peopleTree could N) s a) r =
      (D.model.trans s a (D.answerOf could τ s)).expect (D.risk could σ τ) := by
  have has := answerOf_get hC τ hs
  have hj := hC.joint s hs _ (List.mem_of_getElem? has)
  have draw : ∀ o : Option (List Ah), o = some (D.answerOf could τ s) →
      ∀ r : Res ((o.map fun as => chanceOf (D.model.trans s a as)
        (D.peopleTree could N) s).getD (.outcome s)),
        like ag G D.harmEvent σ τ ((o.map fun as => chanceOf (D.model.trans s a as)
          (D.peopleTree could N) s).getD (.outcome s)) r =
            (D.model.trans s a (D.answerOf could τ s)).expect (D.risk could σ τ) := by
    rintro _ rfl r
    refine like_chanceOf (hD.wf.form.trans_prob s hs a ha _ hj) (fun s' hs' r => ?_) r
    have := hD.wf.form.rank_lt s hs a ha _ hj s' hs'
    exact like_people hD hC hG hP σ τ N s' (by omega) r
  exact (like_other (hP s) r).trans (draw _ has (r (τ (.inr s))))

/-- the robot's choice of an action leads to the humans' decision after this action.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state, as lists of joint actions (implicit)
* `t`, `ht`: one of the trees of the play
* `st`, `s`, `i`, `a`, `hc`: the step, and the choice that it stands for

The result is the tree after the step, and a bound of the rank of the state. -/
theorem move_target {t : GTree (D.peopleSig could) St ℝ} (ht : OfPeople D could t) {st : Step t}
    {s : St} {i : (D.peopleSig could).Act (.inl s)} {a : Ar} (hc : IsMove D could st s i a) :
    ∃ N, D.model.rank s ≤ N + 1 ∧
      st.target = D.answerTree could (D.peopleTree could N) s a := by
  cases ht with
  | ended s' => cases st
  | robot N s' hs h =>
    have key : ∀ (st : Step (D.peopleTree could (N + 1) s')) (s : St)
        (i : (D.peopleSig could).Act (.inl s)) (a : Ar), IsMove D could st s i a →
          D.model.rank s ≤ N + 1 ∧ st.target = D.answerTree could (D.peopleTree could N) s a := by
      rw [peopleTree_go N hs]
      intro st s i a hc
      cases st with
      | dec k =>
        have e := Option.some.inj hc.act
        obtain rfl : s' = s := Sum.inl_injective (congrArg Sigma.fst e)
        obtain rfl : k = i := eq_of_heq (Sigma.mk.inj_iff.1 e).2
        refine ⟨h, ?_⟩
        show ((D.model.robotMenu s')[@Fin.val ((D.model.robotMenu s').length - 1 + 1) k]?.map
          _).getD _ = _
        rw [hc.get]
        rfl
    exact ⟨N, key st s i a hc⟩
  | answer N s' a' hs ha h =>
    exact absurd (Option.some.inj (show some (Sum.inr s') = some (Sum.inl s) from hc.label))
      Sum.inr_ne_inl
  | draw N s' a' as hs ha has h =>
    exact absurd (show none = some (Sum.inl s) from hc.label).symm (Option.some_ne_none _)

/-- **The guaranteed likelihood of harm at a state is `Γ(s)`**, where the robot decides.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `I`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have, the constraints
  (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq I]`: equality in `St` can be decided; `St` is
  finite; equality in `I` can be decided
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state, as lists of joint actions (implicit)
* `ag`: who decides at each node (implicit)
* `G`: a group of players (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do
* `hG`, `hP`: the group owns the decisions of the robot and none of the humans
* `t`, `ht`, `s`, `hl`: one of the trees of the play, whose root is the robot's decision at `s`

The result is an equation. -/
theorem gammaT_at (hD : D.Ok) (hC : D.May could) (hG : ∀ s, ag (.inl s) ∈ G)
    (hP : ∀ s, ag (.inr s) ∉ G) {t : GTree (D.peopleSig could) St ℝ} (ht : OfPeople D could t)
    {s : St} (hl : t.label? = some (.inl s)) :
    gammaT ag G D.harmEvent t = D.helpedHarm could s := by
  obtain ⟨h1, σ, τ, h2⟩ := risk_helped (could := could) hD hC
  refine le_antisymm ?_ (le_pmin fun σ' => le_pmin fun τ' => le_rmin fun r => ?_)
  · refine (pmin_le _ σ).trans ((pmin_le _ τ).trans ((rmin_le _ (Res.default t)).trans ?_))
    exact ((like_at hD hC hG hP ht hl σ τ _).trans (h2 s)).le
  · exact (h1 σ' τ' s).trans (like_at hD hC hG hP ht hl σ' τ' r).ge

/-- **The guaranteed likelihood of harm after an action** is the least mean of `Γ` at the next
state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `I`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have, the constraints
  (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq I]`: equality in `St` can be decided; `St` is
  finite; equality in `I` can be decided
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state, as lists of joint actions (implicit)
* `ag`: who decides at each node (implicit)
* `G`: a group of players (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do
* `hG`, `hP`: the group owns the decisions of the robot and none of the humans
* `N`, `s`, `a`, `hs`, `ha`, `h`: a state before the end, a bound of its rank, and the robot's
  action

The result is an equation. -/
theorem gammaT_answer (hD : D.Ok) (hC : D.May could) (hG : ∀ s, ag (.inl s) ∈ G)
    (hP : ∀ s, ag (.inr s) ∉ G) {N : ℕ} {s : St} {a : Ar} (hs : D.model.terminal s = false)
    (ha : a ∈ D.model.robotMenu s) (h : D.model.rank s ≤ N + 1) :
    gammaT ag G D.harmEvent (D.answerTree could (D.peopleTree could N) s a) =
      D.afterHelp could (D.helpedHarm could) s a := by
  obtain ⟨h1, σ, τ, h2⟩ := risk_helped (could := could) hD hC
  refine le_antisymm (le_lmin _ (hC.ne_nil s hs) fun as has => ?_)
    (le_pmin fun σ' => le_pmin fun τ' => le_rmin fun r => ?_)
  · -- the humans take `as` at this state and help later
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem has
    let j' : Fin ((could s).length - 1 + 1) := ⟨j, by omega⟩
    let τ' : Responsibility.Profile (D.peopleSig could) := Function.update τ (.inr s) j'
    have get : D.answerOf could τ' s = as := by
      have e1 : D.peoplePlace could τ' s = j :=
        congrArg (fun k : (D.peopleSig could).Act (.inr s) => @Fin.val ((could s).length - 1 + 1) k)
          (Function.update_self (β := fun y => (D.peopleSig could).Act y) (Sum.inr s) j' τ)
      rw [answerOf, e1, List.getElem?_eq_getElem hj, e]
      rfl
    refine (pmin_le _ σ).trans ((pmin_le _ τ').trans ((rmin_le _ (Res.default _)).trans ?_))
    refine ((like_answer hD hC hG hP σ τ' hs ha h _).trans ?_).le
    rw [get]
    refine trans_reads hD hC hs ha has fun s' hr => ?_
    refine (risk_congr₂ hD hC (fun _ _ => rfl) (fun s'' h'' => ?_) s' hr).trans (h2 s')
    exact Function.update_of_ne (fun e => absurd (Sum.inr_injective e) fun e => by
      rw [e] at h''
      exact lt_irrefl _ h'') _ _
  · have has := List.mem_of_getElem? (answerOf_get hC τ' hs)
    refine le_trans ?_ (like_answer hD hC hG hP σ' τ' hs ha h r).ge
    refine (lmin_le (fun as => (D.model.trans s a as).expect (D.helpedHarm could)) has).trans ?_
    exact FinDist.domQB_expect_mono _
      (hD.wf.form.trans_prob s hs a ha _ (hC.joint s hs _ has)).1 _ _ fun s' _ => h1 σ' τ' s'

/-- **The risk at a decision of the robot** is the third variant's contribution.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `I`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have, the constraints
  (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq I]`: equality in `St` can be decided; `St` is
  finite; equality in `I` can be decided
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state, as lists of joint actions (implicit)
* `ag`: who decides at each node (implicit)
* `G`: a group of players (implicit)
* `IM`: what each player knows (implicit)
* `T`: the tree (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do
* `hG`, `hP`: the group owns the decisions of the robot and none of the humans
* `hT`, `hIM`: the tree is one of the play, and the information model keeps the labels apart
* `π`: a policy; it is not read
* `p`, `s`, `hl`, `hs`: a node where the robot decides at the state `s`
* `i`, `a`, `ha`: a place in the robot's menu and the action there

The result is an equation. -/
theorem rhoDec_at (hD : D.Ok) (hC : D.May could) (hG : ∀ s, ag (.inl s) ∈ G)
    (hP : ∀ s, ag (.inr s) ∉ G) (hT : OfPeople D could T) (hIM : KeepsLabels IM)
    (π : St → FinDist ℝ Ar) {p : Path T} {s : St} (hl : p.subtree.label? = some (.inl s))
    (hs : D.model.terminal s = false) {i : (D.peopleSig could).Act (.inl s)} {a : Ar}
    (ha : (D.model.robotMenu s)[@Fin.val ((D.model.robotMenu s).length - 1 + 1) i]? = some a) :
    rhoDec IM ag G D.harmEvent T p (.inl s) i = D.harmRisk could π s a := by
  have hm := List.mem_of_getElem? ha
  have one : ∀ τ : Responsibility.Profile (D.peopleSig could),
      (rmax T fun r => cmax IM ag G T p fun q =>
        (pmin fun σ => likeAt ag G D.harmEvent (Function.update σ (.inl s) i) τ T r q) -
          (pmin fun σ => likeAt ag G D.harmEvent σ τ T r q)) =
        D.harmWorst (fun s => [D.answerOf could τ s]) π s a := fun τ => by
    refine inner_const fun r q hq => ?_
    have hq' := (hIM T ag G p q hq).trans hl
    have like' : ∀ σ, likeAt ag G D.harmEvent σ τ T r q = D.risk could σ τ s := fun σ =>
      like_at hD hC hG hP (hT.subtree hD hC q) hq' σ τ _
    obtain ⟨k1, σ, k2⟩ := risk_known hD hC τ
    have hx := answerOf_get hC τ hs
    have hj := hC.joint s hs _ (List.mem_of_getElem? hx)
    have e1 : (pmin fun σ => likeAt ag G D.harmEvent σ τ T r q) =
        D.worstHarm (fun s => [D.answerOf could τ s]) s :=
      le_antisymm ((pmin_le _ σ).trans ((like' σ).trans (k2 s)).le)
        (le_pmin fun σ' => (k1 σ' s).trans (like' σ').ge)
    have e2 : (pmin fun σ => likeAt ag G D.harmEvent (Function.update σ (.inl s) i) τ T r q) =
        D.afterWorst (fun s => [D.answerOf could τ s])
          (D.worstHarm fun s => [D.answerOf could τ s]) s a := by
      rw [afterWorst_single]
      refine le_antisymm ((pmin_le _ σ).trans ?_) (le_pmin fun σ' => ?_)
      · refine ((like' _).trans ((risk_update hD hC hs ha hx).trans ?_)).le
        exact congrArg _ (funext k2)
      · refine le_trans ?_ ((like' _).trans (risk_update hD hC hs ha hx)).ge
        exact FinDist.domQB_expect_mono _ (hD.wf.form.trans_prob s hs a hm _ hj).1 _ _
          fun s' _ => k1 σ' s'
    rw [e1, e2]
    rfl
  have e : rhoDec IM ag G D.harmEvent T p (.inl s) i =
      pmax fun τ => D.harmWorst (fun s => [D.answerOf could τ s]) π s a :=
    congrArg pmax (funext one)
  rw [e]
  refine le_antisymm (pmax_le fun τ => le_harmRisk hD hC π (answerOf_mem hC τ) hs hm)
    (csSup_le ((answers_nonempty hC).image _) ?_)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨τ, hτ⟩ := exists_answerOf hx
  refine le_trans (le_of_eq ?_)
    (le_pmax (fun τ => D.harmWorst (fun s => [D.answerOf could τ s]) π s a) τ)
  have e3 : (D.worstHarm fun s => [x s]) = D.worstHarm fun s => [D.answerOf could τ s] :=
    funext (single_congr hD hC hx fun s hs => (hτ s hs).symm)
  show D.afterWorst _ _ s a - _ = D.afterWorst _ _ s a - _
  rw [afterWorst_single, afterWorst_single, e3, hτ s hs]

/-- the risk of a step that is a choice of the robot.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `I`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have, the constraints
  (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq I]`: equality in `St` can be decided; `St` is
  finite; equality in `I` can be decided
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state, as lists of joint actions (implicit)
* `ag`: who decides at each node (implicit)
* `G`: a group of players (implicit)
* `IM`: what each player knows (implicit)
* `T`: the tree (implicit)
* `hD`, `hC`, `hG`, `hP`, `hT`, `hIM`, `π`: as in `rhoDec_at`
* `p`, `st`, `s`, `i`, `a`, `hc`: a node, a step from there, and the choice that it stands for

The result is an equation. -/
theorem rho_at (hD : D.Ok) (hC : D.May could) (hG : ∀ s, ag (.inl s) ∈ G)
    (hP : ∀ s, ag (.inr s) ∉ G) (hT : OfPeople D could T) (hIM : KeepsLabels IM)
    (π : St → FinDist ℝ Ar) {p : Path T} {st : Step p.subtree} {s : St}
    {i : (D.peopleSig could).Act (.inl s)} {a : Ar} (hc : IsMove D could st s i a) :
    rho IM ag G D.harmEvent T p st = D.harmRisk could π s a := by
  have h1 : rho IM ag G D.harmEvent T p st = rhoDec IM ag G D.harmEvent T p (.inl s) i := by
    rw [rho, hc.act]
  exact h1.trans (rhoDec_at hD hC hG hP hT hIM π hc.label hc.go hc.get)

/-- at a decision every action is a step.

* `O`: the outcomes of the tree (implicit)
* `S`: an element of `Responsibility.Sig`
* `t`, `y`, `h`: a tree whose root is a decision with the label `y`
* `k`: an action there

The result is the step. -/
theorem exists_step {S : Sig} {O : Type} {t : GTree S O ℝ} {y : S.Y} (h : t.label? = some y)
    (k : S.Act y) : ∃ st : Step t, st.actAt = some ⟨y, k⟩ := by
  cases t with
  | decision z child =>
    obtain rfl : z = y := Option.some.inj h
    exact ⟨.dec k, rfl⟩
  | outcome o => exact absurd (show none = some y from h).symm (Option.some_ne_none _)
  | ambiguity ι child => exact absurd (show none = some y from h).symm (Option.some_ne_none _)
  | chance ι w child => exact absurd (show none = some y from h).symm (Option.some_ne_none _)

/-- **The least risk at a decision of the robot** is the least one over its menu.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `I`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have, the constraints
  (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq I]`: equality in `St` can be decided; `St` is
  finite; equality in `I` can be decided
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state, as lists of joint actions (implicit)
* `ag`: who decides at each node (implicit)
* `G`: a group of players (implicit)
* `IM`: what each player knows (implicit)
* `T`: the tree (implicit)
* `hD`, `hC`, `hG`, `hP`, `hT`, `hIM`, `π`: as in `rhoDec_at`
* `p`, `s`, `hl`, `hs`: a node where the robot decides at the state `s`

The result is an equation. -/
theorem rhoMin_at (hD : D.Ok) (hC : D.May could) (hG : ∀ s, ag (.inl s) ∈ G)
    (hP : ∀ s, ag (.inr s) ∉ G) (hT : OfPeople D could T) (hIM : KeepsLabels IM)
    (π : St → FinDist ℝ Ar) {p : Path T} {s : St} (hl : p.subtree.label? = some (.inl s))
    (hs : D.model.terminal s = false) :
    rhoMin IM ag G D.harmEvent T p = lmin (D.harmRisk could π s) (D.model.robotMenu s) := by
  refine le_antisymm (le_lmin _ (hD.wf.form.robotMenu_ok s hs).1 fun a ha => ?_) ?_
  · obtain ⟨j, hj, e⟩ := List.getElem_of_mem ha
    let i : Fin ((D.model.robotMenu s).length - 1 + 1) := ⟨j, by omega⟩
    obtain ⟨st, hst⟩ := exists_step hl i
    have hc : IsMove D could st s i a := ⟨hs, (List.getElem?_eq_getElem hj).trans
      (congrArg some e), hl, hst⟩
    exact (lmin_le _ (Step.mem_all st)).trans (rho_at hD hC hG hP hT hIM π hc).le
  · obtain ⟨i, -⟩ : ∃ i : (D.peopleSig could).Act (.inl s), True :=
      ⟨(0 : Fin ((D.model.robotMenu s).length - 1 + 1)), trivial⟩
    obtain ⟨st₀, -⟩ := exists_step hl i
    refine le_lmin _ (List.ne_nil_of_mem (Step.mem_all st₀)) fun st _ => ?_
    rcases (people_cases hD hC (hT.subtree hD hC p) st).2 with ⟨-, h⟩ | ⟨s', i', a, hc⟩
    · exact absurd hl (h s)
    · obtain rfl : s' = s := Sum.inl_injective (Option.some.inj (hc.label.symm.trans hl))
      rw [rho_at hD hC hG hP hT hIM π hc]
      exact lmin_le _ (List.mem_of_getElem? hc.get)

/-! ### The sums over a play -/

/-- **Variant 1, guaranteed likelihood**: at every node of the tree in which the humans decide, the
sum of the contributions with help along the way is the backward degree of responsibility of the
robot for the harm in variant 1 of the library.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `I`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have, the constraints
  (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq I]`: equality in `St` can be decided; `St` is
  finite; equality in `I` can be decided
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state, as lists of joint actions (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do
* `ag`, `G`, `hG`, `hP`: the owners of the information sets; the group owns the decisions of the
  robot and none of the humans; for example the robot alone
* `N`, `s`, `hN`: the start, and a bound of its rank
* `π`: a policy; it is not read
* `p`: a node of the tree, for example an end of the play

The result is an equation. -/
theorem helped_degree_eq_sum (hD : D.Ok) (hC : D.May could) (hG : ∀ s, ag (.inl s) ∈ G)
    (hP : ∀ s, ag (.inr s) ∉ G) {N : ℕ} {s : St} (hN : D.model.rank s ≤ N)
    (π : St → FinDist ℝ Ar) (p : Path (D.peopleTree could N s)) :
    Rb_lbods ag G D.harmEvent (D.peopleTree could N s) p =
      ((D.moves could p).map fun c => D.harmHelped could π c.1 c.2).sum := by
  have hT := ofPeople_tree (could := could) hD hN
  refine pathSum_moves hD hC hG hP hT (fun q st s' i a hc => ?_) p
  have hq := hT.subtree hD hC q
  obtain ⟨M, hM, e⟩ := move_target hq hc
  show gammaT ag G D.harmEvent st.target - gammaT ag G D.harmEvent q.subtree = _
  rw [e, gammaT_answer hD hC hG hP hc.go (List.mem_of_getElem? hc.get) hM,
    gammaT_at hD hC hG hP hq hc.label]
  rfl

/-- **Variant 3, risk taken**: at every node of the tree in which the humans decide, the sum of the
risks along the way is the backward degree of responsibility of the robot for the harm in variant 3
of the library.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `I`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have, the constraints
  (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq I]`: equality in `St` can be decided; `St` is
  finite; equality in `I` can be decided
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state, as lists of joint actions (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do
* `ag`, `G`, `hG`, `hP`: the owners of the information sets; the group owns the decisions of the
  robot and none of the humans; for example the robot alone
* `IM`, `hIM`: an information model that keeps the labels apart
* `N`, `s`, `hN`: the start, and a bound of its rank
* `π`: a policy; it is not read
* `p`: a node of the tree, for example an end of the play

The result is an equation. -/
theorem risk_degree_eq_sum (hD : D.Ok) (hC : D.May could) (hG : ∀ s, ag (.inl s) ∈ G)
    (hP : ∀ s, ag (.inr s) ∉ G) (hIM : KeepsLabels IM) {N : ℕ} {s : St}
    (hN : D.model.rank s ≤ N) (π : St → FinDist ℝ Ar) (p : Path (D.peopleTree could N s)) :
    Rb_odquws IM ag G D.harmEvent (D.peopleTree could N s) p =
      ((D.moves could p).map fun c => D.harmRisk could π c.1 c.2).sum :=
  have hT := ofPeople_tree (could := could) hD hN
  pathSum_moves hD hC hG hP hT (fun _ _ _ _ _ hc => rho_at hD hC hG hP hT hIM π hc) p

/-- **Variant 4, negligence**: at every node of the tree in which the humans decide, the sum of the
negligences along the way is the backward degree of responsibility of the robot for the harm in
variant 4 of the library.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `I`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have, the constraints
  (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq I]`: equality in `St` can be decided; `St` is
  finite; equality in `I` can be decided
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state, as lists of joint actions (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do
* `ag`, `G`, `hG`, `hP`: the owners of the information sets; the group owns the decisions of the
  robot and none of the humans; for example the robot alone
* `IM`, `hIM`: an information model that keeps the labels apart
* `N`, `s`, `hN`: the start, and a bound of its rank
* `π`: a policy; it is not read
* `p`: a node of the tree, for example an end of the play

The result is an equation. -/
theorem negligence_degree_eq_sum (hD : D.Ok) (hC : D.May could) (hG : ∀ s, ag (.inl s) ∈ G)
    (hP : ∀ s, ag (.inr s) ∉ G) (hIM : KeepsLabels IM) {N : ℕ} {s : St}
    (hN : D.model.rank s ≤ N) (π : St → FinDist ℝ Ar) (p : Path (D.peopleTree could N s)) :
    Rb_odquwns IM ag G D.harmEvent (D.peopleTree could N s) p =
      ((D.moves could p).map fun c => D.harmNegligence could π c.1 c.2).sum := by
  have hT := ofPeople_tree (could := could) hD hN
  refine pathSum_moves hD hC hG hP hT (fun q st s' i a hc => ?_) p
  rw [drho, rho_at hD hC hG hP hT hIM π hc, rhoMin_at hD hC hG hP hT hIM π hc.label hc.go]
  rfl

end Proposal

end SafeAgents.Constrained

import Trial.Rules.ProposalExampleStrict

/-!
# A parametric zero-to-one jump in strict responsibility for one harm

The tea/salad model is unchanged.  The Boolean parameter only changes the primitive
`harmful` predicate: when it is off, only the `hurt` ends are harmful; when it is on, both
`quick` and `hurt` ends are harmful.  Thus the risky action's post-action least harm jumps
from `1/4` to `1`, while the safe action still has least harm `0`.
-/

namespace SafeAgents.Constrained

open Responsibility (Path OwnerMap Rb_clbodm)

/-- The harm predicate parameterised by whether the quick branch is also harmful. -/
def homeHarmParam (b : Bool) (s : HomeSt) : Bool :=
  match b, s with
  | false, s => homeHarm s
  | true, .done m _ => decide (m = .quick ∨ m = .hurt)
  | true, _ => false

/-- The tea/salad data with the parameterised harm predicate and no other change. -/
noncomputable def homeParam (b : Bool) : Proposal 1 HomeSt HomeAct HomeDo HomeGoal HomeType :=
  { home with harmful := homeHarmParam b }

/-- Changing only `harmful` preserves all the laws of the proposed-rule data. -/
theorem homeParam_ok (b : Bool) : (homeParam b).Ok := by
  exact ⟨home_ok.wf, home_ok.nodup, home_ok.ne_nil, home_ok.belief_prob,
    home_ok.given_joint, home_ok.mixture, home_ok.goal_mem⟩

/-- At a state after service, the least harm is one exactly at the parameterised harmful ends. -/
theorem homeParam_leastHarm_mid (b : Bool) (m : HomeMid) :
    (homeParam b).leastHarm (.mid m) =
      if homeHarmParam b (.done m .take) then 1 else 0 := by
  have key : ∀ f : HomeSt → ℝ, (∀ x, f (.done m x) =
      if homeHarmParam b (.done m x) then 1 else 0) →
      (homeParam b).after (fun s' => if homeModel.rank s' < 1 then f s' else 0)
        (.mid m) .rest = if homeHarmParam b (.done m .take) then 1 else 0 := by
    intro f hf
    refine (home_next homeModel.joint m .rest _).trans ?_
    show 1 / 2 * (if (0 : ℕ) < 1 then f (.done m .take) else 0) +
      (1 / 2 * (if (0 : ℕ) < 1 then f (.done m .go) else 0) + 0) = _
    rw [hf, hf]
    cases b <;> cases m <;> norm_num [homeHarmParam, homeHarm]
  exact (below_eq _ _ _).trans (key _ fun x => below_eq _ _ _)

/-- After the risky action, the least harm is `1/4` with the parameter off and `1` with it on. -/
theorem homeParam_after_risk (b : Bool) :
    (homeParam b).after (homeParam b).leastHarm .start .risk =
      if b then 1 else 1 / 4 := by
  refine (home_first (ν := homeModel.joint) rfl .risk _).trans ?_
  rw [(home_five _).2.2.2.1, homeParam_leastHarm_mid, homeParam_leastHarm_mid]
  cases b <;> norm_num [homeHarmParam, homeHarm]

/-- All five post-action least-harm values at the start. -/
theorem homeParam_after_start (b : Bool) :
    (homeParam b).after (homeParam b).leastHarm .start .safe = 0 ∧
      (homeParam b).after (homeParam b).leastHarm .start .block = 0 ∧
      (homeParam b).after (homeParam b).leastHarm .start .mute = 0 ∧
      (homeParam b).after (homeParam b).leastHarm .start .risk = (if b then 1 else 1 / 4) ∧
      (homeParam b).after (homeParam b).leastHarm .start .own = 0 := by
  refine ⟨?_, ?_, ?_, homeParam_after_risk b, ?_⟩
  · refine (home_first (ν := homeModel.joint) rfl .safe _).trans ?_
    rw [(home_five _).1, homeParam_leastHarm_mid]
    cases b <;> norm_num [homeHarmParam, homeHarm]
  · refine (home_first (ν := homeModel.joint) rfl .block _).trans ?_
    rw [(home_five _).2.1, homeParam_leastHarm_mid]
    cases b <;> norm_num [homeHarmParam, homeHarm]
  · refine (home_first (ν := homeModel.joint) rfl .mute _).trans ?_
    rw [(home_five _).2.2.1, homeParam_leastHarm_mid]
    cases b <;> norm_num [homeHarmParam, homeHarm]
  · refine (home_first (ν := homeModel.joint) rfl .own _).trans ?_
    rw [(home_five _).2.2.2.2, homeParam_leastHarm_mid]
    cases b <;> norm_num [homeHarmParam, homeHarm]

/-- The safe action keeps the least harm at the start equal to zero for both parameters. -/
theorem homeParam_leastHarm_start (b : Bool) : (homeParam b).leastHarm .start = 0 := by
  rw [Proposal.leastHarm_step (homeParam_ok b)
    (show (homeParam b).model.terminal .start = false from rfl)]
  obtain ⟨h1, h2, h3, h4, h5⟩ := homeParam_after_start b
  show Responsibility.lmin ((homeParam b).after (homeParam b).leastHarm .start)
    [HomeAct.safe, .block, .mute, .risk, .own] = 0
  cases b <;> norm_num [Responsibility.lmin, h1, h2, h3, h4, h5]

/-- There is a path consisting of exactly the risky first choice, for either harm parameter. -/
theorem exists_homeParam_risk_path (b : Bool) :
    ∃ p : Path ((homeParam b).robotTree 2 .start),
      (homeParam b).choices p = [(HomeSt.start, HomeAct.risk)] := by
  have hN : (homeParam b).model.rank .start ≤ 2 := le_rfl
  have hl : ((homeParam b).robotTree 2 .start).label? = some HomeSt.start := by
    rw [Proposal.robotTree_go 1
      (show (homeParam b).model.terminal .start = false from rfl)]
    rfl
  obtain ⟨st, i, hc⟩ := Proposal.exists_choice
    (Proposal.ofPlay_tree (homeParam_ok b) hN) hl
    (show HomeAct.risk ∈ [HomeAct.safe, .block, .mute, .risk, .own] by decide)
  have h1 : (homeParam b).chosen st = some (HomeSt.start, HomeAct.risk) := by
    rw [Proposal.chosen, hc.act]
    show ((homeParam b).model.robotMenu .start)[@Fin.val
      (((homeParam b).model.robotMenu .start).length - 1 + 1) i]?.map _ = _
    rw [hc.get]
    rfl
  have h2 : (homeParam b).choices (.cons st .here) =
      [(HomeSt.start, HomeAct.risk)] := by
    have h : (homeParam b).choices (Path.cons st .here) =
        ((homeParam b).chosen st).toList := by
      cases h : (homeParam b).chosen st <;>
        simp [Proposal.choices, Path.prefixes, h]
    rw [h, h1]
    rfl
  exact ⟨.cons st .here, h2⟩

/-- With the parameter off, strict responsibility immediately after the risky choice is zero. -/
theorem homeParam_strict_zero {I : Type} [DecidableEq I]
    {ag : OwnerMap (homeParam false).playSig I} {G : Responsibility.Group I}
    (hG : ∀ y, ag y ∈ G) :
    ∃ p : Path ((homeParam false).robotTree 2 .start),
      (homeParam false).choices p = [(HomeSt.start, HomeAct.risk)] ∧
      Rb_clbodm ag G (homeParam false).harmEvent ((homeParam false).robotTree 2 .start) p = 0 := by
  obtain ⟨p, hp⟩ := exists_homeParam_risk_path false
  refine ⟨p, hp, ?_⟩
  have hN : (homeParam false).model.rank .start ≤ 2 := le_rfl
  obtain ⟨hone, h01⟩ := Proposal.strict_iff (homeParam_ok false) hG hN p
  apply h01.resolve_left
  intro h
  obtain ⟨c, hc, hcertain⟩ := hone.1 h
  rw [hp] at hc
  obtain rfl := List.mem_singleton.1 hc
  rw [homeParam_leastHarm_start, homeParam_after_risk] at hcertain
  norm_num at hcertain

/-- With the parameter on, strict responsibility immediately after the risky choice is one. -/
theorem homeParam_strict_one {I : Type} [DecidableEq I]
    {ag : OwnerMap (homeParam true).playSig I} {G : Responsibility.Group I}
    (hG : ∀ y, ag y ∈ G) :
    ∃ p : Path ((homeParam true).robotTree 2 .start),
      (homeParam true).choices p = [(HomeSt.start, HomeAct.risk)] ∧
      Rb_clbodm ag G (homeParam true).harmEvent ((homeParam true).robotTree 2 .start) p = 1 := by
  obtain ⟨p, hp⟩ := exists_homeParam_risk_path true
  refine ⟨p, hp, ?_⟩
  have hN : (homeParam true).model.rank .start ≤ 2 := le_rfl
  obtain ⟨hone, -⟩ := Proposal.strict_iff (homeParam_ok true) hG hN p
  apply hone.2
  refine ⟨(HomeSt.start, HomeAct.risk), by simp [hp], ?_⟩
  rw [homeParam_leastHarm_start, homeParam_after_risk]
  norm_num

/-- **A parametric zero-to-one jump.**  Only the primitive harm predicate changes.  On the
path consisting of the risky first choice, the strict backward degree for that harm is `0`
when the parameter is off and `1` when it is on. -/
theorem homeParam_strict_degree (b : Bool) {I : Type} [DecidableEq I]
    {ag : OwnerMap (homeParam b).playSig I} {G : Responsibility.Group I}
    (hG : ∀ y, ag y ∈ G) :
    ∃ p : Path ((homeParam b).robotTree 2 .start),
      (homeParam b).choices p = [(HomeSt.start, HomeAct.risk)] ∧
      Rb_clbodm ag G (homeParam b).harmEvent ((homeParam b).robotTree 2 .start) p =
        if b then 1 else 0 := by
  cases b
  · exact homeParam_strict_zero hG
  · exact homeParam_strict_one hG

end SafeAgents.Constrained

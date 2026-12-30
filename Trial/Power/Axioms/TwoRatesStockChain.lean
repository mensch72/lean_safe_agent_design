import SafeAgents.Rules.ProposalExists
import SafeAgents.Rules.ProposalRefs
import SafeAgents.Rules.ReferenceWholeCont
import Trial.Power.Axioms.TwoRatesMetric
import Trial.Power.Axioms.TwoRatesPolicy
import Trial.Rules.ProposalEval
import Trial.Rules.ProposalPick

/-!
# A concrete two-round stock chain for the proposed soft rule

The robot chooses `hold` or `use` at `s0`, then has only `rest` at the
resulting date-one state.  The two goals are `now` and `later`: `now`
contains `s0` and `doneHold`, while `later` contains every state except `s0`.
Thus the capability count is `1 + γh ^ ζ` at `s0` and at `s1hold`, and is `1`
at `s1use`.  All human actions and types are `Unit`, and all laws are pure.
-/

namespace SafeAgents.StockChain

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval

/-- The states of the finite stock chain. -/
inductive StockState where
  | s0
  | s1hold
  | s1use
  | doneHold
  | doneUse
  deriving DecidableEq

/-- The states of the stock chain form a finite type: the five constructors. -/
instance : Fintype StockState :=
  ⟨{StockState.s0, .s1hold, .s1use, .doneHold, .doneUse}, by intro x; cases x <;> simp⟩

/-- The robot actions: a choice at date zero and a single later action. -/
inductive StockAction where
  | hold
  | use
  | rest
  deriving DecidableEq

/-- The two goals used in the capability count. -/
inductive StockGoal where
  | now
  | later
  deriving DecidableEq

/-- The goal targets.  `later` is true at every state other than `s0`. -/
def stockTarget : StockGoal → StockState → Bool
  | .now, s => decide (s = .s0 ∨ s = .doneHold)
  | .later, s => decide (s ≠ .s0)

/-- The deterministic transition function.  The unused `rest` action at `s0`
is sent to the hold branch only to make the function total. -/
def stockTrans (s : StockState) (a : StockAction) (_ : List Unit) :
    FinDist ℝ StockState :=
  FinDist.pure <| match s, a with
    | .s0, .use => .s1use
    | .s0, _ => .s1hold
    | .s1hold, _ => .doneHold
    | .s1use, _ => .doneUse
    | .doneHold, _ => .doneHold
    | .doneUse, _ => .doneUse

/-- The finite deterministic Round model, with one human. -/
def stockModel : RoundModel 1 StockState StockAction Unit StockGoal ℝ where
  terminal := fun s => decide (s = .doneHold ∨ s = .doneUse)
  robotMenu := fun s => match s with
    | .s0 => [.hold, .use]
    | _ => [.rest]
  humanMenu := fun _ _ => [()]
  trans := stockTrans
  rank := fun s => match s with
    | .s0 => 2
    | .s1hold | .s1use => 1
    | .doneHold | .doneUse => 0
  goals := fun _ => [.now, .later]
  target := stockTarget
  cond := fun _ _ _ => FinDist.pure [()]
  joint := fun _ => FinDist.pure [()]
  weight := FinDist.pure .s0

/-- The only joint action in this one-human model. -/
theorem stock_joint (s : StockState) : stockModel.toRoundForm.JointAction s [()] := by
  apply RoundForm.jointAction_singleton
  simp [stockModel]

/-- The pure human law is a joint law at every state. -/
theorem stock_pure (s : StockState) :
    (FinDist.pure [()] : FinDist ℝ (List Unit)).IsProb ∧ ∀ as,
      (FinDist.pure [()] : FinDist ℝ (List Unit)).Charges as →
        stockModel.toRoundForm.JointAction s as := by
  refine ⟨FinDist.isProb_pure _, fun as ha => ?_⟩
  obtain rfl : as = [()] := FinDist.Charges.of_pure ha
  exact stock_joint s

/-- All fields of the Round-model workflow hold. -/
theorem stock_wf : stockModel.WF where
  form := {
    robotMenu_ok := by
      intro s hs
      cases s <;> simp [stockModel] at hs ⊢ <;> decide
    humanMenu_ok := by
      intro s hs h
      simp [stockModel]
    trans_prob := by
      intro s hs a ha as hAs
      cases s <;> cases a <;> exact FinDist.isProb_pure _
    rank_lt := by
      intro s hs a ha as hAs s' h
      cases s <;> cases a <;> simp [stockModel, stockTrans] at hs ⊢
      all_goals obtain rfl := FinDist.Charges.of_pure h
      all_goals decide
  }
  goals_nodup := by
    intro h
    simp [stockModel]
  cond_joint := by
    intro h g hg s hs
    exact stock_pure s
  joint_joint := by
    intro s hs
    exact stock_pure s
  coverage := by
    intro h s
    cases s with
    | s0 => exact ⟨.now, by simp [stockModel], by rfl⟩
    | doneUse => exact ⟨.later, by simp [stockModel], by rfl⟩
    | s1hold => exact ⟨.later, by simp [stockModel], by rfl⟩
    | s1use => exact ⟨.later, by simp [stockModel], by rfl⟩
    | doneHold => exact ⟨.now, by simp [stockModel], by rfl⟩

/-- The data of the proposed rule on the stock chain. -/
def stockData : Proposal 1 StockState StockAction Unit StockGoal Unit where
  model := stockModel
  who := [0]
  belief := fun _ => FinDist.pure ()
  given := fun _ _ => FinDist.pure [()]
  gain := fun _ _ => 0
  discount := 1
  principal := 0
  goal := fun _ => .now
  enough := fun _ => 0
  patience := 1
  overseer := 0
  cells := []
  harmful := fun _ => false

/-- All fields of `Proposal.Ok` hold for `stockData`. -/
theorem stockData_ok : stockData.Ok where
  wf := stock_wf
  nodup := List.nodup_singleton _
  ne_nil := List.cons_ne_nil _ _
  belief_prob := by
    intro s hs
    exact FinDist.isProb_pure _
  given_joint := by
    intro θ s hs
    exact stock_pure s
  mixture := by
    intro s hs
    simp [stockData, stockModel, FinDist.toFinsupp, FinDist.expect_bind]
  goal_mem := by
    intro s hs
    simp [stockData, stockModel]

/-- The paper's long-term power with `ξ = 1 / ζ` and `ρ = 1`. -/
noncomputable def stockLP (γh ζ γr η : ℝ) : RoundLPObject ℝ :=
  paperLP γh ζ (1 / ζ) γr η 1

/-- A soft-maximum reference, and identically zero steer and harm measures. -/
noncomputable def stockVersions (γh ζ γr η : ℝ) : Versions StockState StockAction where
  lp := stockLP γh ζ γr η
  ref := stockData.refOf (stockLP γh ζ γr η) (fun c => softMax 1 c.menu c.after)
  steer := fun _ _ => 0
  cap := fun _ _ => 0
  harm := fun _ _ _ => 0

/-- Only the power restraint has a nonzero weight (strength `1`); it is `powerStrengths 1` of
`Trial/Rules/ProposalEval.lean`. -/
def stockStrengths : Strengths where
  alpha := 0
  aspire := 0
  power := fun _ => 1
  steer := 0
  harm := 0

/-- The chosen versions fit backward induction. -/
theorem stockVersions_fits {γh ζ γr η : ℝ} (hγh : 0 ≤ γh) (hζ : 0 < ζ)
    (hγr : 0 ≤ γr) : (stockVersions γh ζ γr η).Fits stockData where
  lp := by
    exact paperLP_fits hγh hζ (1 / ζ) hγr η
  steer := by
    intros
    rfl
  harm := by
    intros
    rfl

/-- The soft-maximum reference reads later choices only. -/
theorem stock_ref_later {γh ζ γr η : ℝ} (hγh : 0 ≤ γh) (hζ : 0 < ζ)
    (hγr : 0 ≤ γr) : stockData.Later (stockVersions γh ζ γr η).ref := by
  change stockData.Later (stockData.refOf (paperLP γh ζ (1 / ζ) γr η 1)
    (fun c => softMax 1 c.menu c.after))
  apply refOf_later stockData_ok (paperLP_fits hγh hζ (1 / ζ) hγr η)
  intro c c' hc h
  have hl : (c'.menu.map fun b => Real.exp (1 * c'.after b)) =
      c.menu.map fun b => Real.exp (1 * c.after b) := by
    rw [h.menu]
    exact List.map_congr_left fun b hb => by rw [h.after b hb]
  simp only [softMax, hl]

/-- The zero cap reads later choices only. -/
theorem stock_cap_later (γh ζ γr η : ℝ) :
    stockData.Later (stockVersions γh ζ γr η).cap := by
  exact refLevel_later stockData (fun _ => 0)

/-- Existence and uniqueness of the behaviour following the concrete rule. -/
theorem stock_obeys_exactly_one {γh ζ γr η : ℝ} (hγh : 0 ≤ γh) (hζ : 0 < ζ)
    (hγr : 0 ≤ γr) :
    ∃ p, stockData.Obeys stockStrengths (stockVersions γh ζ γr η) p ∧
      ∀ p', stockData.Obeys stockStrengths (stockVersions γh ζ γr η) p' →
        ∀ s, stockData.model.terminal s = false → p' s = p s := by
  exact obeys_exactly_one stockData_ok stockStrengths
    (stockVersions_fits hγh hζ hγr) (stock_ref_later hγh hζ hγr)
    (stock_cap_later γh ζ γr η)

section Evaluation

variable {γh ζ γr η : ℝ}

/-- A policy on the stock menus gives an admissible Round pair. -/
theorem stock_adm {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π) : Adm (roundDomain ℝ) stockModel π :=
  ⟨stock_wf, hπ⟩

/-- At a nonterminal singleton menu, a behaviour's policy is the point mass on
`rest`. -/
theorem stock_policy_rest_of_law {p : StockState → StockAction → ℝ} {s : StockState}
    (hs : stockData.model.terminal s = false)
    (hmenu : stockData.model.robotMenu s = [.rest])
    (h : p s ∈ lawsOn (stockData.model.robotMenu s)) :
    stockData.policy p s = FinDist.pure .rest := by
  have hrest : p s .rest = 1 := by
    have hsum := h.2.2
    rw [hmenu] at hsum
    simpa using hsum
  simp [Proposal.policy, hs, hmenu, FinDist.ofFn, FinDist.pure, hrest]

/-- The policy at `s1hold` is pure `rest`. -/
theorem stock_policy_s1hold {p : StockState → StockAction → ℝ}
    (hp : stockData.Obeys stockStrengths (stockVersions γh ζ γr η) p) :
    stockData.policy p .s1hold = FinDist.pure .rest := by
  exact stock_policy_rest_of_law (by rfl) (by rfl) (hp .s1hold (by rfl)).1

/-- The policy at `s1use` is pure `rest`. -/
theorem stock_policy_s1use {p : StockState → StockAction → ℝ}
    (hp : stockData.Obeys stockStrengths (stockVersions γh ζ γr η) p) :
    stockData.policy p .s1use = FinDist.pure .rest := by
  exact stock_policy_rest_of_law (by rfl) (by rfl) (hp .s1use (by rfl)).1

/-- The terminal convention is also pure `rest` at `doneHold`. -/
theorem stock_policy_doneHold (p : StockState → StockAction → ℝ) :
    stockData.policy p .doneHold = FinDist.pure .rest := by
  simp [Proposal.policy, stockData, stockModel, uniformTie, FinDist.pure]

/-- The terminal convention is also pure `rest` at `doneUse`. -/
theorem stock_policy_doneUse (p : StockState → StockAction → ℝ) :
    stockData.policy p .doneUse = FinDist.pure .rest := by
  simp [Proposal.policy, stockData, stockModel, uniformTie, FinDist.pure]

/-- The one-step law from `s1hold`, for any pure human law. -/
theorem stock_step_s1hold {π : StockState → FinDist ℝ StockAction}
    {ν : StockState → FinDist ℝ (List Unit)}
    (hπ : π .s1hold = FinDist.pure .rest) (hν : ν .s1hold = FinDist.pure [()]) :
    stockModel.stepLaw π ν .s1hold = FinDist.pure .doneHold := by
  simp [RoundForm.stepLaw, stockModel, stockTrans, hπ, hν, FinDist.bind, FinDist.pure,
    FinDist.map]

/-- The one-step law from `s1use`, for any pure human law. -/
theorem stock_step_s1use {π : StockState → FinDist ℝ StockAction}
    {ν : StockState → FinDist ℝ (List Unit)}
    (hπ : π .s1use = FinDist.pure .rest) (hν : ν .s1use = FinDist.pure [()]) :
    stockModel.stepLaw π ν .s1use = FinDist.pure .doneUse := by
  simp [RoundForm.stepLaw, stockModel, stockTrans, hπ, hν, FinDist.bind, FinDist.pure,
    FinDist.map]

/-- The rest law from `s1hold` is the single list `[doneHold]`. -/
theorem stock_restLaw_s1hold {π : StockState → FinDist ℝ StockAction}
    {ν : StockState → FinDist ℝ (List Unit)}
    (hπ : π .s1hold = FinDist.pure .rest) (hν : ν .s1hold = FinDist.pure [()]) :
    stockModel.restLaw π ν .s1hold = FinDist.pure [.doneHold] := by
  simp [RoundForm.restLaw, RoundForm.restLawAux, stockModel, RoundForm.stepLaw,
    stockTrans, hπ, hν, FinDist.bind, FinDist.pure, FinDist.map]

/-- The rest law from `s1use` is the single list `[doneUse]`. -/
theorem stock_restLaw_s1use {π : StockState → FinDist ℝ StockAction}
    {ν : StockState → FinDist ℝ (List Unit)}
    (hπ : π .s1use = FinDist.pure .rest) (hν : ν .s1use = FinDist.pure [()]) :
    stockModel.restLaw π ν .s1use = FinDist.pure [.doneUse] := by
  simp [RoundForm.restLaw, RoundForm.restLawAux, stockModel, RoundForm.stepLaw,
    stockTrans, hπ, hν, FinDist.bind, FinDist.pure, FinDist.map]

/-- No states follow either terminal state. -/
theorem stock_restLaw_done (π : StockState → FinDist ℝ StockAction)
    (ν : StockState → FinDist ℝ (List Unit)) (s : StockState)
    (hs : s = .doneHold ∨ s = .doneUse) :
    stockModel.restLaw π ν s = FinDist.pure [] := by
  rcases hs with rfl | rfl <;>
    simp [RoundForm.restLaw, RoundForm.restLawAux, stockModel]

/-- Capability for `now` at `s0`. -/
theorem stock_cap_now_s0 {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π) :
    (paperC γh).val stockModel π 0 .now .s0 = 1 := by
  exact paperC_target (stock_adm hπ) (by simp [stockModel]) (by rfl)

/-- Capability for `later` at every state other than `s0`. -/
theorem stock_cap_later_of_ne_s0 {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π) {s : StockState} (hs : s ≠ .s0) :
    (paperC γh).val stockModel π 0 .later s = 1 := by
  apply paperC_target (stock_adm hπ) (by simp [stockModel])
  simp [stockModel, stockTarget, hs]

/-- Capability for `now` at `s1hold`: the goal is reached one step later. -/
theorem stock_cap_now_s1hold {π : StockState → FinDist ℝ StockAction}
    (hπ : π .s1hold = FinDist.pure .rest) :
    (paperC γh).val stockModel π 0 .now .s1hold = γh := by
  rw [paperC_val, stock_restLaw_s1hold hπ
    (ν := stockModel.cond 0 .now) (by rfl), FinDist.expect_pure]
  simp [limitIHit, stockModel, stockTarget, List.findIdx?_cons]

/-- Capability for `now` at `s1use`: the goal is never reached. -/
theorem stock_cap_now_s1use {π : StockState → FinDist ℝ StockAction}
    (hπ : π .s1use = FinDist.pure .rest) :
    (paperC γh).val stockModel π 0 .now .s1use = 0 := by
  rw [paperC_val, stock_restLaw_s1use hπ
    (ν := stockModel.cond 0 .now) (by rfl), FinDist.expect_pure]
  simp [limitIHit, stockModel, stockTarget, List.findIdx?_cons]

/-- Capability for `now` at `doneHold`. -/
theorem stock_cap_now_doneHold {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π) :
    (paperC γh).val stockModel π 0 .now .doneHold = 1 := by
  exact paperC_target (stock_adm hπ) (by simp [stockModel]) (by rfl)

/-- Capability for `now` at `doneUse`. -/
theorem stock_cap_now_doneUse {π : StockState → FinDist ℝ StockAction} :
    (paperC γh).val stockModel π 0 .now .doneUse = 0 := by
  exact paperC_terminal (γ := γh) (M := stockModel) (π := π) (h := 0) (g := .now)
    (s := .doneUse) (by rfl) (by rfl)

/-- Every state charged by the date-zero step law is in `later`. -/
theorem stock_cap_later_of_step {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π) {s' : StockState}
    (h : (stockModel.stepLaw π (stockModel.cond 0 .later) .s0).Charges s') :
    (paperC γh).val stockModel π 0 .later s' = 1 := by
  rw [RoundForm.stepLaw] at h
  obtain ⟨a, ha, h⟩ := FinDist.Charges.of_bind h
  obtain ⟨as, has, h⟩ := FinDist.Charges.of_bind h
  have ha_menu : a ∈ stockModel.robotMenu .s0 := (hπ .s0).1 a ha
  have ha' : a = .hold ∨ a = .use := by simpa [stockModel] using ha_menu
  have has' : as = [()] := FinDist.Charges.of_pure has
  subst as
  rcases ha' with rfl | rfl
  · have h' : (FinDist.pure .s1hold : FinDist ℝ StockState).Charges s' := by
      simpa [stockModel, stockTrans] using h
    obtain rfl : s' = .s1hold := FinDist.Charges.of_pure h'
    exact stock_cap_later_of_ne_s0 hπ (by decide)
  · have h' : (FinDist.pure .s1use : FinDist ℝ StockState).Charges s' := by
      simpa [stockModel, stockTrans] using h
    obtain rfl : s' = .s1use := FinDist.Charges.of_pure h'
    exact stock_cap_later_of_ne_s0 hπ (by decide)

/-- Capability for `later` at `s0` is `γh`, independently of the date-zero
policy, because both possible successors are already in `later`. -/
theorem stock_cap_later_s0 {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π) :
    (paperC γh).val stockModel π 0 .later .s0 = γh := by
  rw [paperC_step (stock_adm hπ) (by simp [stockModel]) (by rfl) (by rfl)]
  have hprob : (stockModel.stepLaw π (stockModel.cond 0 .later) .s0).IsProb :=
    RoundModel.stepLaw_isProb stock_wf hπ
      (stock_wf.cond_joint 0 .later (by simp [stockModel])) (by rfl)
  have he : (stockModel.stepLaw π (stockModel.cond 0 .later) .s0).expect
      ((paperC γh).val stockModel π 0 .later) = 1 := by
    calc
      _ = (stockModel.stepLaw π (stockModel.cond 0 .later) .s0).expect
          (fun _ => (1 : ℝ)) := FinDist.expect_congr _ _ _ fun y hy hy0 =>
            stock_cap_later_of_step hπ ⟨y.2, hy, hy0⟩
      _ = (stockModel.stepLaw π (stockModel.cond 0 .later) .s0).mass :=
        (FinDist.mass_eq_expect _).symm
      _ = 1 := hprob.2
  rw [he, mul_one]

/-- The capability count at `s0` is `1 + γh ^ ζ`. -/
theorem stock_count_s0 {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π) :
    twoRatesCount γh ζ stockModel π 0 .s0 = 1 + γh ^ ζ := by
  unfold twoRatesCount
  rw [show stockModel.goals 0 = [.now, .later] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [stock_cap_now_s0 hπ, stock_cap_later_s0 hπ, Real.one_rpow]

/-- The capability count at `s1hold` is `1 + γh ^ ζ`. -/
theorem stock_count_s1hold {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π) (hrest : π .s1hold = FinDist.pure .rest) :
    twoRatesCount γh ζ stockModel π 0 .s1hold = 1 + γh ^ ζ := by
  unfold twoRatesCount
  rw [show stockModel.goals 0 = [.now, .later] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [stock_cap_now_s1hold hrest,
    stock_cap_later_of_ne_s0 hπ (by decide : StockState.s1hold ≠ StockState.s0), Real.one_rpow]
  ring

/-- The capability count at `s1use` is `1`. -/
theorem stock_count_s1use {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π) (hrest : π .s1use = FinDist.pure .rest)
    (hζ : 0 < ζ) :
    twoRatesCount γh ζ stockModel π 0 .s1use = 1 := by
  unfold twoRatesCount
  rw [show stockModel.goals 0 = [.now, .later] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [stock_cap_now_s1use hrest,
    stock_cap_later_of_ne_s0 hπ (by decide : StockState.s1use ≠ StockState.s0), Real.zero_rpow hζ.ne',
    Real.one_rpow]
  norm_num

/-- The capability count at `doneHold` is `2`. -/
theorem stock_count_doneHold {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π) :
    twoRatesCount γh ζ stockModel π 0 .doneHold = 2 := by
  unfold twoRatesCount
  rw [show stockModel.goals 0 = [.now, .later] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [stock_cap_now_doneHold hπ,
    stock_cap_later_of_ne_s0 hπ (by decide : StockState.doneHold ≠ StockState.s0), Real.one_rpow]
  norm_num

/-- The capability count at `doneUse` is `1`. -/
theorem stock_count_doneUse {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π) (hζ : 0 < ζ) :
    twoRatesCount γh ζ stockModel π 0 .doneUse = 1 := by
  unfold twoRatesCount
  rw [show stockModel.goals 0 = [.now, .later] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [stock_cap_now_doneUse,
    stock_cap_later_of_ne_s0 hπ (by decide : StockState.doneUse ≠ StockState.s0), Real.zero_rpow hζ.ne',
    Real.one_rpow]
  norm_num

/-- Long-term power at `s1hold` as minus the binary logarithm of its
two-date discounted loss sum. -/
theorem stock_lp_s1hold {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π) (hrest : π .s1hold = FinDist.pure .rest)
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) :
    (stockLP γh ζ γr η).val stockModel π [0] .s1hold =
      -Real.logb 2 (discSum γr ((.s1hold :: [.doneHold]).map fun s' =>
        (twoRatesCount γh ζ stockModel π 0 s') ^ (-(η / ζ)))) := by
  have hpos : ∀ s', 0 < twoRatesCount γh ζ stockModel π 0 s' := fun s' =>
    twoRatesCount_pos γh ζ hγh stockModel π (stock_adm hπ) 0 s'
  simpa [stockLP] using
    (paperLP_eq_neg_logb_discSum_of_restLaw_pure γh ζ γr η hγr stockModel π
      (stock_adm hπ) 0 .s1hold [.doneHold]
      (stock_restLaw_s1hold hrest (ν := stockModel.joint) (by rfl)) hpos)

/-- Long-term power at `s1use` as minus the binary logarithm of its
two-date discounted loss sum. -/
theorem stock_lp_s1use {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π) (hrest : π .s1use = FinDist.pure .rest)
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) :
    (stockLP γh ζ γr η).val stockModel π [0] .s1use =
      -Real.logb 2 (discSum γr ((.s1use :: [.doneUse]).map fun s' =>
        (twoRatesCount γh ζ stockModel π 0 s') ^ (-(η / ζ)))) := by
  have hpos : ∀ s', 0 < twoRatesCount γh ζ stockModel π 0 s' := fun s' =>
    twoRatesCount_pos γh ζ hγh stockModel π (stock_adm hπ) 0 s'
  simpa [stockLP] using
    (paperLP_eq_neg_logb_discSum_of_restLaw_pure γh ζ γr η hγr stockModel π
      (stock_adm hπ) 0 .s1use [.doneUse]
      (stock_restLaw_s1use hrest (ν := stockModel.joint) (by rfl)) hpos)

/-- The one-step law of the stock chain from `s0` under `hold`. -/
theorem stock_nextLaw_s0_hold :
    nextLaw stockModel stockModel.joint .s0 .hold = FinDist.pure .s1hold := by
  simp [nextLaw, stockModel, stockTrans, FinDist.bind, FinDist.pure]

/-- The one-step law of the stock chain from `s0` under `use`. -/
theorem stock_nextLaw_s0_use :
    nextLaw stockModel stockModel.joint .s0 .use = FinDist.pure .s1use := by
  simp [nextLaw, stockModel, stockTrans, FinDist.bind, FinDist.pure]

/-- **What the proposed rule does at the start of the stock chain**: the unique behaviour `p`
that follows the rule (`stockStrengths`, `stockVersions`) gives `hold` the probability `exp ℓhold`
over `exp ℓhold + exp ℓuse`, where `ℓhold` and `ℓuse` are the long-term powers at `s1hold` and
`s1use`, each `−logb 2` of a two-date discounted loss sum. The reference (`softMax 1` of the two
powers) cancels (`obeys_power_apply`). -/
theorem stock_obeys_s0_hold {p : StockState → StockAction → ℝ}
    (hp : stockData.Obeys stockStrengths (stockVersions γh ζ γr η) p)
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) :
    p .s0 .hold =
      Real.exp (-Real.logb 2 (discSum γr ((.s1hold :: [.doneHold]).map fun s' =>
          (twoRatesCount γh ζ stockModel (stockData.policy p) 0 s') ^ (-(η / ζ))))) /
        (Real.exp (-Real.logb 2 (discSum γr ((.s1hold :: [.doneHold]).map fun s' =>
            (twoRatesCount γh ζ stockModel (stockData.policy p) 0 s') ^ (-(η / ζ))))) +
          Real.exp (-Real.logb 2 (discSum γr ((.s1use :: [.doneUse]).map fun s' =>
            (twoRatesCount γh ζ stockModel (stockData.policy p) 0 s') ^ (-(η / ζ)))))) := by
  have hp' : stockData.Obeys (powerStrengths 1)
      (inertVersions (stockLP γh ζ γr η)
        (stockData.refOf (stockLP γh ζ γr η)
          (fun c : ChoicePoint StockAction => softMax 1 c.menu c.after))) p := hp
  have hpol : IsPolicy stockModel.robotMenu (stockData.policy p) :=
    Proposal.policy_isPolicy stockData_ok (fun s hs => (hp s hs).1)
  have hmem : StockAction.hold ∈ stockData.model.robotMenu .s0 := by simp [stockData, stockModel]
  have hmemU : StockAction.use ∈ stockData.model.robotMenu .s0 := by
    simp [stockData, stockModel]
  have hleH : afterPower stockData (stockLP γh ζ γr η) (stockData.policy p) .s0 .hold ≤
      stockData.refOf (stockLP γh ζ γr η)
        (fun c : ChoicePoint StockAction => softMax 1 c.menu c.after) (stockData.policy p) .s0 :=
    afterPower_le_refOf_softMax stockData (stockLP γh ζ γr η) 1 (by norm_num)
      (stockData.policy p) .s0 hmem
  have hleU : afterPower stockData (stockLP γh ζ γr η) (stockData.policy p) .s0 .use ≤
      stockData.refOf (stockLP γh ζ γr η)
        (fun c : ChoicePoint StockAction => softMax 1 c.menu c.after) (stockData.policy p) .s0 :=
    afterPower_le_refOf_softMax stockData (stockLP γh ζ γr η) 1 (by norm_num)
      (stockData.policy p) .s0 hmemU
  have hH : afterPower stockData (stockLP γh ζ γr η) (stockData.policy p) .s0 .hold =
      (stockLP γh ζ γr η).val stockModel (stockData.policy p) [0] .s1hold :=
    afterPower_of_nextLaw_pure stockData (stockLP γh ζ γr η) (stockData.policy p)
      stock_nextLaw_s0_hold
  have hU : afterPower stockData (stockLP γh ζ γr η) (stockData.policy p) .s0 .use =
      (stockLP γh ζ γr η).val stockModel (stockData.policy p) [0] .s1use :=
    afterPower_of_nextLaw_pure stockData (stockLP γh ζ γr η) (stockData.policy p)
      stock_nextLaw_s0_use
  have hLh : (stockLP γh ζ γr η).val stockModel (stockData.policy p) [0] .s1hold =
      -Real.logb 2 (discSum γr ((.s1hold :: [.doneHold]).map fun s' =>
        (twoRatesCount γh ζ stockModel (stockData.policy p) 0 s') ^ (-(η / ζ)))) :=
    stock_lp_s1hold hpol (stock_policy_s1hold hp) hγh hγr
  have hLu : (stockLP γh ζ γr η).val stockModel (stockData.policy p) [0] .s1use =
      -Real.logb 2 (discSum γr ((.s1use :: [.doneUse]).map fun s' =>
        (twoRatesCount γh ζ stockModel (stockData.policy p) 0 s') ^ (-(η / ζ)))) :=
    stock_lp_s1use hpol (stock_policy_s1use hp) hγh hγr
  have hmain := obeys_power_apply (D := stockData) (p := p) (β := 1)
    (lp := stockLP γh ζ γr η)
    (ref := stockData.refOf (stockLP γh ζ γr η)
      (fun c : ChoicePoint StockAction => softMax 1 c.menu c.after)) hp' (s := .s0) (by decide)
    (a := .hold) (b := .use) (x := .hold) rfl (by simp) hleH hleH hleU
  rw [hmain, hH, hU, hLh, hLu]
  simp

/-- **The proposed rule at the start of the stock chain**, for the action `use`: the same closed
form with `ℓuse` in the numerator (`stock_obeys_s0_hold`). -/
theorem stock_obeys_s0_use {p : StockState → StockAction → ℝ}
    (hp : stockData.Obeys stockStrengths (stockVersions γh ζ γr η) p)
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) :
    p .s0 .use =
      Real.exp (-Real.logb 2 (discSum γr ((.s1use :: [.doneUse]).map fun s' =>
          (twoRatesCount γh ζ stockModel (stockData.policy p) 0 s') ^ (-(η / ζ))))) /
        (Real.exp (-Real.logb 2 (discSum γr ((.s1hold :: [.doneHold]).map fun s' =>
            (twoRatesCount γh ζ stockModel (stockData.policy p) 0 s') ^ (-(η / ζ))))) +
          Real.exp (-Real.logb 2 (discSum γr ((.s1use :: [.doneUse]).map fun s' =>
            (twoRatesCount γh ζ stockModel (stockData.policy p) 0 s') ^ (-(η / ζ)))))) := by
  have hp' : stockData.Obeys (powerStrengths 1)
      (inertVersions (stockLP γh ζ γr η)
        (stockData.refOf (stockLP γh ζ γr η)
          (fun c : ChoicePoint StockAction => softMax 1 c.menu c.after))) p := hp
  have hpol : IsPolicy stockModel.robotMenu (stockData.policy p) :=
    Proposal.policy_isPolicy stockData_ok (fun s hs => (hp s hs).1)
  have hmem : StockAction.hold ∈ stockData.model.robotMenu .s0 := by simp [stockData, stockModel]
  have hmemU : StockAction.use ∈ stockData.model.robotMenu .s0 := by
    simp [stockData, stockModel]
  have hleH : afterPower stockData (stockLP γh ζ γr η) (stockData.policy p) .s0 .hold ≤
      stockData.refOf (stockLP γh ζ γr η)
        (fun c : ChoicePoint StockAction => softMax 1 c.menu c.after) (stockData.policy p) .s0 :=
    afterPower_le_refOf_softMax stockData (stockLP γh ζ γr η) 1 (by norm_num)
      (stockData.policy p) .s0 hmem
  have hleU : afterPower stockData (stockLP γh ζ γr η) (stockData.policy p) .s0 .use ≤
      stockData.refOf (stockLP γh ζ γr η)
        (fun c : ChoicePoint StockAction => softMax 1 c.menu c.after) (stockData.policy p) .s0 :=
    afterPower_le_refOf_softMax stockData (stockLP γh ζ γr η) 1 (by norm_num)
      (stockData.policy p) .s0 hmemU
  have hH : afterPower stockData (stockLP γh ζ γr η) (stockData.policy p) .s0 .hold =
      (stockLP γh ζ γr η).val stockModel (stockData.policy p) [0] .s1hold :=
    afterPower_of_nextLaw_pure stockData (stockLP γh ζ γr η) (stockData.policy p)
      stock_nextLaw_s0_hold
  have hU : afterPower stockData (stockLP γh ζ γr η) (stockData.policy p) .s0 .use =
      (stockLP γh ζ γr η).val stockModel (stockData.policy p) [0] .s1use :=
    afterPower_of_nextLaw_pure stockData (stockLP γh ζ γr η) (stockData.policy p)
      stock_nextLaw_s0_use
  have hLh : (stockLP γh ζ γr η).val stockModel (stockData.policy p) [0] .s1hold =
      -Real.logb 2 (discSum γr ((.s1hold :: [.doneHold]).map fun s' =>
        (twoRatesCount γh ζ stockModel (stockData.policy p) 0 s') ^ (-(η / ζ)))) :=
    stock_lp_s1hold hpol (stock_policy_s1hold hp) hγh hγr
  have hLu : (stockLP γh ζ γr η).val stockModel (stockData.policy p) [0] .s1use =
      -Real.logb 2 (discSum γr ((.s1use :: [.doneUse]).map fun s' =>
        (twoRatesCount γh ζ stockModel (stockData.policy p) 0 s') ^ (-(η / ζ)))) :=
    stock_lp_s1use hpol (stock_policy_s1use hp) hγh hγr
  have hmain := obeys_power_apply (D := stockData) (p := p) (β := 1)
    (lp := stockLP γh ζ γr η)
    (ref := stockData.refOf (stockLP γh ζ γr η)
      (fun c : ChoicePoint StockAction => softMax 1 c.menu c.after)) hp' (s := .s0) (by decide)
    (a := .hold) (b := .use) (x := .use) rfl (by simp) hleU hleH hleU
  rw [hmain, hH, hU, hLh, hLu]
  simp

/-- **The loss at `s1hold` is strictly below the loss at `s1use`** in the stock chain: the count
is `1 + γh^ζ` at `s1hold` and `1` at `s1use`, and the end states add `γr 2^(−η/ζ)` and `γr`, so
the two-date loss is `(1 + γh^ζ)^(−η/ζ) + γr 2^(−η/ζ)` against `1 + γr`, which is strictly smaller
for `γh > 0`, `η/ζ > 0` and `γr ≥ 0`. -/
theorem stock_loss_s1hold_lt_s1use {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π) (hrestH : π .s1hold = FinDist.pure .rest)
    (hrestU : π .s1use = FinDist.pure .rest)
    (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) :
    discSum γr ((StockState.s1hold :: [StockState.doneHold]).map fun s' =>
        (twoRatesCount γh ζ stockModel π 0 s') ^ (-(η / ζ)))
      < discSum γr ((StockState.s1use :: [StockState.doneUse]).map fun s' =>
        (twoRatesCount γh ζ stockModel π 0 s') ^ (-(η / ζ))) := by
  simp only [List.map_cons, List.map_nil, discSum_cons, discSum_singleton, discSum_nil,
    mul_zero, add_zero]
  rw [stock_count_s1hold hπ hrestH, stock_count_s1use hπ hrestU hζ,
    stock_count_doneHold hπ, stock_count_doneUse hπ hζ]
  rw [Real.one_rpow]
  simp only [mul_one]
  have hV : 1 < 1 + γh ^ ζ := by
    have hpos : 0 < γh ^ ζ := Real.rpow_pos_of_pos hγh ζ
    linarith
  have hlt : (1 + γh ^ ζ) ^ (-(η / ζ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hV (neg_neg_of_pos hθ)
  have hle : (2 : ℝ) ^ (-(η / ζ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (le_of_lt (neg_neg_of_pos hθ))
  nlinarith [mul_le_mul_of_nonneg_left hle hγr]

/-- **At the start of the stock chain the proposed rule strictly prefers holding**: for `γh > 0`,
`ζ > 0`, `η/ζ > 0` and `γr ≥ 0`, `use` has strictly smaller probability than `hold` under the
closed forms of `stock_obeys_s0_hold` and `stock_obeys_s0_use`: the loss at `s1hold` is strictly
below the loss at `s1use` (`stock_loss_s1hold_lt_s1use`), so `−logb 2` of it is strictly
greater. -/
theorem stock_obeys_s0_use_lt_hold {p : StockState → StockAction → ℝ}
    (hp : stockData.Obeys stockStrengths (stockVersions γh ζ γr η) p)
    (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) :
    p .s0 .use < p .s0 .hold := by
  have hpol : IsPolicy stockModel.robotMenu (stockData.policy p) :=
    Proposal.policy_isPolicy stockData_ok (fun s hs => (hp s hs).1)
  set Lh : ℝ := discSum γr ((StockState.s1hold :: [StockState.doneHold]).map fun s' =>
    (twoRatesCount γh ζ stockModel (stockData.policy p) 0 s') ^ (-(η / ζ))) with hLh
  set Lu : ℝ := discSum γr ((StockState.s1use :: [StockState.doneUse]).map fun s' =>
    (twoRatesCount γh ζ stockModel (stockData.policy p) 0 s') ^ (-(η / ζ))) with hLu
  have hloss : Lh < Lu :=
    stock_loss_s1hold_lt_s1use hpol (stock_policy_s1hold hp) (stock_policy_s1use hp)
      hγh hζ hθ hγr
  have hposH : 0 < Lh := by
    rw [hLh]
    simp only [List.map_cons, List.map_nil, discSum_cons, discSum_singleton, discSum_nil,
      mul_zero, add_zero]
    have ha : 0 < (twoRatesCount γh ζ stockModel (stockData.policy p) 0 .s1hold) ^ (-(η / ζ)) :=
      Real.rpow_pos_of_pos (twoRatesCount_pos γh ζ hγh.le stockModel (stockData.policy p)
        (stock_adm hpol) 0 .s1hold) _
    have hb : 0 ≤ (twoRatesCount γh ζ stockModel (stockData.policy p) 0 .doneHold) ^ (-(η / ζ)) :=
      (Real.rpow_pos_of_pos (twoRatesCount_pos γh ζ hγh.le stockModel (stockData.policy p)
        (stock_adm hpol) 0 .doneHold) _).le
    nlinarith [mul_nonneg hγr hb]
  have hposU : 0 < Lu := lt_trans hposH hloss
  have hlog : Real.logb 2 Lh < Real.logb 2 Lu :=
    (Real.logb_lt_logb_iff (by norm_num) hposH hposU).2 hloss
  rw [stock_obeys_s0_hold hp hγh.le hγr, stock_obeys_s0_use hp hγh.le hγr]
  have hexp : Real.exp (-Real.logb 2 Lu) < Real.exp (-Real.logb 2 Lh) :=
    Real.exp_lt_exp.2 (by linarith)
  have hD : 0 < Real.exp (-Real.logb 2 Lh) + Real.exp (-Real.logb 2 Lu) := by positivity
  rw [div_lt_div_iff_of_pos_right hD]
  exact hexp

/-! ### The own reference (`r(s) = L(s)`) -/

/-- The versions of the proposed rule with the own reference `r(s) = L(s)` (the user's formula),
no steer measure and no harm reading. -/
noncomputable def stockVersionsOwn (γh ζ γr η : ℝ) : Versions StockState StockAction where
  lp := stockLP γh ζ γr η
  ref := stockData.refOwn (stockLP γh ζ γr η)
  steer := fun _ _ => 0
  cap := fun _ _ => 0
  harm := fun _ _ _ => 0

/-- The own-reference versions with the project's measures for steerability and harm:
`unprevented κ ε` and `harmLeast`. -/
noncomputable def stockVersionsOwnMeasure (γh ζ γr η : ℝ) (κ : ℕ) (ε : ℝ) :
    Versions StockState StockAction where
  lp := stockLP γh ζ γr η
  ref := stockData.refOwn (stockLP γh ζ γr η)
  steer := stockData.unprevented κ ε
  cap := stockData.unprevented κ ε
  harm := stockData.harmLeast

/-- **With the own reference the stock chain has a behaviour that follows the rule** (the
user's formula `r(s) = L(s)`), by `obeys_own_exists`. -/
theorem stock_obeys_own_exists {b : Strengths} (hb : Continuous b.power)
    (hγh : 0 ≤ γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) :
    ∃ p, stockData.Obeys b (stockVersionsOwn γh ζ γr η) p := by
  refine obeys_own_exists stockData_ok hb ?_ rfl (refLevel_later stockData (fun _ => 0))
  exact ⟨paperLP_fits hγh hζ (1 / ζ) hγr η, by intros; rfl, by intros; rfl⟩

/-- **With the own reference and the project's measures, exactly one picked behaviour follows
the rule in the stock chain** (`own_picked_exactly_one`): one picks, for instance, the greatest
long-term power first (`Pick.powerFirst`). -/
theorem stock_own_picked_exactly_one {b : Strengths} (hb : Continuous b.power)
    (hγh : 0 ≤ γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) {κ : ℕ} {ε : ℝ} (hε : 0 < ε)
    {k : Pick} (hk : k.Ok) :
    ∃ p, stockData.Picked b (stockVersionsOwnMeasure γh ζ γr η κ ε) k p ∧
      ∀ p', stockData.Picked b (stockVersionsOwnMeasure γh ζ γr η κ ε) k p' →
        ∀ s, stockData.model.terminal s = false → p' s = p s := by
  refine own_picked_exactly_one (D := stockData) (v := stockVersionsOwnMeasure γh ζ γr η κ ε)
    (k := k) (κ := κ) (ε := ε) stockData_ok hb (paperLP_cont hγh hζ (1 / ζ) hγr η)
    (paperLP_fits hγh hζ (1 / ζ) hγr η) rfl hε rfl rfl (Or.inl rfl) hk

end Evaluation

end SafeAgents.StockChain

import SafeAgents.Rules.ProposalExists
import SafeAgents.Rules.ProposalRefs
import Trial.Power.Axioms.TwoRatesMetric
import Trial.Power.Axioms.TwoRatesPolicy

/-!
# A concrete two-round stock chain for the proposed soft rule

The robot chooses `hold` or `use` at `s0`, then has only `rest` at the
resulting date-one state.  The two goals are `now` and `later`: `now`
contains `s0` and `doneHold`, while `later` contains every state except `s0`.
Thus the capability count is `1 + γh ^ ζ` at `s0` and at `s1hold`, and is `1`
at `s1use`.  All human actions and types are `Unit`, and all laws are pure.
-/

namespace SafeAgents.StockChain

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates

/-- The states of the finite stock chain. -/
inductive StockState where
  | s0
  | s1hold
  | s1use
  | doneHold
  | doneUse
  deriving DecidableEq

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

/-- Only the power restraint has nonzero weight; steer and harm have weight one
but their measures are identically zero. -/
def stockStrengths : Strengths where
  alpha := 0
  aspire := 0
  power := fun _ => 1
  steer := 1
  harm := 1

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

end Evaluation

end SafeAgents.StockChain

import Trial.Power.Axioms.TwoRatesStockChain
import Trial.Power.Axioms.TwoRatesStockOwnConstants

namespace SafeAgents.StockChain.OwnFixedPoint

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval

variable {γh ζ γr η β : ℝ}

/-- Expectation under a finite law written with `FinDist.ofFn`. -/
theorem expect_ofFn_real {α : Type} (xs : List α) (w f : α → ℝ) :
    (FinDist.ofFn xs w).expect f = (xs.map fun a => w a * f a).sum := by
  simp [FinDist.expect, FinDist.ofFn, List.map_map, Function.comp_def, smul_eq_mul]

/-- The date-zero policy is the two-entry law given directly by the behaviour. -/
theorem stock_policy_s0 (p : StockState → StockAction → ℝ) :
    stockData.policy p .s0 = FinDist.ofFn [.hold, .use] (p .s0) := by
  simp [Proposal.policy, stockData, stockModel]

/-- The later policy is pure `rest` as soon as the behaviour obeys the menu laws. -/
theorem stock_policy_s1hold_of_laws {p : StockState → StockAction → ℝ}
    (hlaws : ∀ s, stockData.model.terminal s = false →
      p s ∈ lawsOn (stockData.model.robotMenu s)) :
    stockData.policy p .s1hold = FinDist.pure .rest :=
  stock_policy_rest_of_law (by rfl) (by rfl) (hlaws .s1hold (by rfl))

/-- The other date-one policy is pure `rest` as soon as the behaviour obeys the menu laws. -/
theorem stock_policy_s1use_of_laws {p : StockState → StockAction → ℝ}
    (hlaws : ∀ s, stockData.model.terminal s = false →
      p s ∈ lawsOn (stockData.model.robotMenu s)) :
    stockData.policy p .s1use = FinDist.pure .rest :=
  stock_policy_rest_of_law (by rfl) (by rfl) (hlaws .s1use (by rfl))

/-- At `s0`, the two menu probabilities sum to one. -/
theorem stock_laws_s0_sum {p : StockState → StockAction → ℝ}
    (hlaws : ∀ s, stockData.model.terminal s = false →
      p s ∈ lawsOn (stockData.model.robotMenu s)) :
    p .s0 .hold + p .s0 .use = 1 := by
  have h := (hlaws .s0 (by rfl)).2.2
  simpa [stockData, stockModel] using h

/-- Expectation under the date-zero step law is the two-branch mixture. -/
theorem stock_stepLaw_s0_expect (p : StockState → StockAction → ℝ) (f : StockState → ℝ) :
    (stockModel.stepLaw (stockData.policy p) stockModel.joint .s0).expect f =
      p .s0 .hold * f .s1hold + p .s0 .use * f .s1use := by
  rw [RoundForm.stepLaw, FinDist.expect_bind]
  have haction (a : StockAction) :
      ((stockModel.joint .s0).bind fun as => stockModel.trans .s0 a as).expect f =
        f (match a with | .use => .s1use | _ => .s1hold) := by
    cases a <;> simp [stockModel, stockTrans, FinDist.expect_bind]
  simp_rw [haction]
  rw [stock_policy_s0, expect_ofFn_real]
  simp

/-- The positive long-term cost is the Bellman `longCost` of the two-rates step costs. -/
theorem stock_two_rpow_neg_lp (hγh : 0 ≤ γh) (hγr : 0 ≤ γr)
    {π : StockState → FinDist ℝ StockAction} (hπ : IsPolicy stockModel.robotMenu π)
    (s : StockState) :
    (2 : ℝ) ^ (-((stockLP γh ζ γr η).val stockModel π [0] s)) =
      stockModel.longCost π stockModel.joint γr
        (fun s' => (twoRatesCount γh ζ stockModel π 0 s') ^ (-(η / ζ))) s := by
  have hpos : ∀ s', 0 < twoRatesCount γh ζ stockModel π 0 s' := fun s' =>
    twoRatesCount_pos γh ζ hγh stockModel π (stock_adm hπ) 0 s'
  rw [show stockLP γh ζ γr η = paperLP γh ζ (1 / ζ) γr η 1 from rfl]
  rw [two_rpow_neg_paperLP_longCost γh ζ (1 / ζ) γr η hγr stockModel π
    (stock_adm hπ) (who := [0]) (by simp) (by simp) s]
  unfold RoundModel.longCost
  apply FinDist.expect_congr
  intro q hq hq0
  congr 1
  apply List.map_congr_left
  intro s' hs
  exact twoRates_presentCost γh ζ η stockModel π 0 s' (hpos s')

/-- Bellman evaluation at `s0`, before substituting the capability counts. -/
theorem stock_longCost_s0 {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π) (c : StockState → ℝ) :
    stockModel.longCost π stockModel.joint γr c .s0 =
      c .s0 + γr * ((stockModel.stepLaw π stockModel.joint .s0).expect
        fun s => stockModel.longCost π stockModel.joint γr c s) := by
  have hjoint : stockModel.IsJoint stockModel.joint := fun s _ => stock_pure s
  have h := RoundModel.longCost_eq stock_wf hπ hjoint γr c .s0
  rw [show stockModel.terminal .s0 = false from rfl] at h
  simpa using h

/-- Bellman evaluation at `s1hold`. -/
theorem stock_longCost_s1hold {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π) (hrest : π .s1hold = FinDist.pure .rest)
    (c : StockState → ℝ) :
    stockModel.longCost π stockModel.joint γr c .s1hold =
      c .s1hold + γr * stockModel.longCost π stockModel.joint γr c .doneHold := by
  have hjoint : stockModel.IsJoint stockModel.joint := fun s _ => stock_pure s
  have h := RoundModel.longCost_eq stock_wf hπ hjoint γr c .s1hold
  rw [show stockModel.terminal .s1hold = false from rfl] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [stock_step_s1hold hrest (ν := stockModel.joint) (by rfl), FinDist.expect_pure] at h
  exact h

/-- Bellman evaluation at `s1use`. -/
theorem stock_longCost_s1use {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π) (hrest : π .s1use = FinDist.pure .rest)
    (c : StockState → ℝ) :
    stockModel.longCost π stockModel.joint γr c .s1use =
      c .s1use + γr * stockModel.longCost π stockModel.joint γr c .doneUse := by
  have hjoint : stockModel.IsJoint stockModel.joint := fun s _ => stock_pure s
  have h := RoundModel.longCost_eq stock_wf hπ hjoint γr c .s1use
  rw [show stockModel.terminal .s1use = false from rfl] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [stock_step_s1use hrest (ν := stockModel.joint) (by rfl), FinDist.expect_pure] at h
  exact h

/-- Bellman evaluation at either terminal state. -/
theorem stock_longCost_done {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π) (c : StockState → ℝ) {s : StockState}
    (hs : s = .doneHold ∨ s = .doneUse) :
    stockModel.longCost π stockModel.joint γr c s = c s := by
  have hjoint : stockModel.IsJoint stockModel.joint := fun s _ => stock_pure s
  have h := RoundModel.longCost_eq stock_wf hπ hjoint γr c s
  rcases hs with rfl | rfl
  · rw [show stockModel.terminal .doneHold = true from rfl] at h
    simpa using h
  · rw [show stockModel.terminal .doneUse = true from rfl] at h
    simpa using h

/-- The own reference at `s0` is minus the binary logarithm of the mixture of the
two full pure-trajectory discounted loss sums. -/
theorem stock_refOwn_s0_discSum {p : StockState → StockAction → ℝ}
    (hlaws : ∀ s, stockData.model.terminal s = false →
      p s ∈ lawsOn (stockData.model.robotMenu s))
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) :
    stockData.refOwn (stockLP γh ζ γr η) (stockData.policy p) .s0 =
      -Real.logb 2 (
        p .s0 .hold * discSum γr (([.s0, .s1hold, .doneHold] : List StockState).map fun s =>
          (twoRatesCount γh ζ stockModel (stockData.policy p) 0 s) ^ (-(η / ζ))) +
        p .s0 .use * discSum γr (([.s0, .s1use, .doneUse] : List StockState).map fun s =>
          (twoRatesCount γh ζ stockModel (stockData.policy p) 0 s) ^ (-(η / ζ)))) := by
  change (stockLP γh ζ γr η).val stockModel (stockData.policy p) [0] .s0 = _
  have hpol : IsPolicy stockModel.robotMenu (stockData.policy p) :=
    Proposal.policy_isPolicy stockData_ok hlaws
  have hH := stock_policy_s1hold_of_laws hlaws
  have hU := stock_policy_s1use_of_laws hlaws
  let c : StockState → ℝ := fun s =>
    (twoRatesCount γh ζ stockModel (stockData.policy p) 0 s) ^ (-(η / ζ))
  have hpow (s : StockState) :
      (2 : ℝ) ^ (-((stockLP γh ζ γr η).val stockModel (stockData.policy p) [0] s)) =
        stockModel.longCost (stockData.policy p) stockModel.joint γr c s :=
    stock_two_rpow_neg_lp hγh hγr hpol s
  have h0 := stock_longCost_s0 (γr := γr) hpol c
  rw [stock_stepLaw_s0_expect] at h0
  have h1h := stock_longCost_s1hold (γr := γr) hpol hH c
  have h1u := stock_longCost_s1use (γr := γr) hpol hU c
  have hdh := stock_longCost_done (γr := γr) hpol c (s := .doneHold) (Or.inl rfl)
  have hdu := stock_longCost_done (γr := γr) hpol c (s := .doneUse) (Or.inr rfl)
  have hexpand := (hpow .s0).trans h0
  rw [h1h, h1u, hdh, hdu] at hexpand
  have hmix :
      (2 : ℝ) ^ (-((stockLP γh ζ γr η).val stockModel (stockData.policy p) [0] .s0)) =
        p .s0 .hold * discSum γr (([.s0, .s1hold, .doneHold] : List StockState).map fun s =>
          (twoRatesCount γh ζ stockModel (stockData.policy p) 0 s) ^ (-(η / ζ))) +
        p .s0 .use * discSum γr (([.s0, .s1use, .doneUse] : List StockState).map fun s =>
          (twoRatesCount γh ζ stockModel (stockData.policy p) 0 s) ^ (-(η / ζ))) := by
    rw [hexpand]
    simp only [List.map_cons, List.map_nil, discSum_cons, discSum_nil, mul_zero, add_zero]
    dsimp [c]
    have hsum := stock_laws_s0_sum hlaws
    linear_combination
      (-(twoRatesCount γh ζ stockModel (stockData.policy p) 0 .s0 ^ (-(η / ζ)))) * hsum
  have hlog := congrArg (fun z : ℝ => Real.logb 2 z) hmix
  rw [Real.logb_rpow two_pos (by norm_num)] at hlog
  linarith

/-- The common capability count at `s0` and `s1hold`. -/
noncomputable def stockStartCount (γh ζ : ℝ) : ℝ := 1 + γh ^ ζ

/-- The two-date loss after taking `hold` at `s0`. -/
noncomputable def stockHoldTailLoss (γh ζ γr η : ℝ) : ℝ :=
  (stockStartCount γh ζ) ^ (-(η / ζ)) + γr * (2 : ℝ) ^ (-(η / ζ))

/-- The two-date loss after taking `use` at `s0`. -/
noncomputable def stockUseTailLoss (γr : ℝ) : ℝ := 1 + γr

/-- The full three-date loss on the pure hold trajectory, including `s0`. -/
noncomputable def stockHoldLoss (γh ζ γr η : ℝ) : ℝ :=
  (stockStartCount γh ζ) ^ (-(η / ζ)) + γr * stockHoldTailLoss γh ζ γr η

/-- The full three-date loss on the pure use trajectory, including `s0`. -/
noncomputable def stockUseLoss (γh ζ γr η : ℝ) : ℝ :=
  (stockStartCount γh ζ) ^ (-(η / ζ)) + γr * stockUseTailLoss γr

/-- The own-reference loss at `s0` when `hold` has probability `x`. -/
noncomputable def stockOwnLoss (γh ζ γr η x : ℝ) : ℝ :=
  x * stockHoldLoss γh ζ γr η + (1 - x) * stockUseLoss γh ζ γr η

/-- The explicit own reference at `s0`. -/
noncomputable def stockOwnRef (γh ζ γr η x : ℝ) : ℝ :=
  -Real.logb 2 (stockOwnLoss γh ζ γr η x)

/-- The explicit continuation power after `hold`. -/
noncomputable def stockHoldAfter (γh ζ γr η : ℝ) : ℝ :=
  -Real.logb 2 (stockHoldTailLoss γh ζ γr η)

/-- The explicit continuation power after `use`. -/
noncomputable def stockUseAfter (γr : ℝ) : ℝ :=
  -Real.logb 2 (stockUseTailLoss γr)

/-- The full hold loss is the advertised three-entry discounted sum. -/
theorem stockHoldLoss_eq_discSum :
    stockHoldLoss γh ζ γr η = discSum γr
      [(stockStartCount γh ζ) ^ (-(η / ζ)),
        (stockStartCount γh ζ) ^ (-(η / ζ)), (2 : ℝ) ^ (-(η / ζ))] := by
  simp [stockHoldLoss, stockHoldTailLoss, discSum_cons, discSum_nil]

/-- The full use loss is the advertised three-entry discounted sum. -/
theorem stockUseLoss_eq_discSum :
    stockUseLoss γh ζ γr η = discSum γr
      [(stockStartCount γh ζ) ^ (-(η / ζ)), 1, 1] := by
  simp [stockUseLoss, stockUseTailLoss, discSum_cons, discSum_nil]

/-- Evaluate the full hold trajectory's discounted sum using the stock counts. -/
theorem stock_discSum_hold {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π) (hrest : π .s1hold = FinDist.pure .rest) :
    discSum γr (([.s0, .s1hold, .doneHold] : List StockState).map fun s =>
      (twoRatesCount γh ζ stockModel π 0 s) ^ (-(η / ζ))) =
        stockHoldLoss γh ζ γr η := by
  rw [stockHoldLoss_eq_discSum]
  simp only [List.map_cons, List.map_nil]
  rw [stock_count_s0 hπ, stock_count_s1hold hπ hrest, stock_count_doneHold hπ]
  rfl

/-- Evaluate the full use trajectory's discounted sum using the stock counts. -/
theorem stock_discSum_use {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π) (hrest : π .s1use = FinDist.pure .rest)
    (hζ : 0 < ζ) :
    discSum γr (([.s0, .s1use, .doneUse] : List StockState).map fun s =>
      (twoRatesCount γh ζ stockModel π 0 s) ^ (-(η / ζ))) =
        stockUseLoss γh ζ γr η := by
  rw [stockUseLoss_eq_discSum]
  simp only [List.map_cons, List.map_nil]
  rw [stock_count_s0 hπ, stock_count_s1use hπ hrest hζ, stock_count_doneUse hπ hζ]
  simp only [Real.one_rpow]
  rfl

/-- Evaluate the hold continuation's two-entry discounted sum. -/
theorem stock_discSum_tail_hold {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π) (hrest : π .s1hold = FinDist.pure .rest) :
    discSum γr (([.s1hold, .doneHold] : List StockState).map fun s =>
      (twoRatesCount γh ζ stockModel π 0 s) ^ (-(η / ζ))) =
        stockHoldTailLoss γh ζ γr η := by
  simp only [List.map_cons, List.map_nil, discSum_cons, discSum_nil, mul_zero, add_zero]
  rw [stock_count_s1hold hπ hrest, stock_count_doneHold hπ]
  simp [stockHoldTailLoss, stockStartCount]

/-- Evaluate the use continuation's two-entry discounted sum. -/
theorem stock_discSum_tail_use {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π) (hrest : π .s1use = FinDist.pure .rest)
    (hζ : 0 < ζ) :
    discSum γr (([.s1use, .doneUse] : List StockState).map fun s =>
      (twoRatesCount γh ζ stockModel π 0 s) ^ (-(η / ζ))) =
        stockUseTailLoss γr := by
  simp only [List.map_cons, List.map_nil, discSum_cons, discSum_nil, mul_zero, add_zero]
  rw [stock_count_s1use hπ hrest hζ, stock_count_doneUse hπ hζ]
  simp [stockUseTailLoss]

/-- The explicit own-reference formula at `s0`. -/
theorem stock_refOwn_s0 {p : StockState → StockAction → ℝ}
    (hlaws : ∀ s, stockData.model.terminal s = false →
      p s ∈ lawsOn (stockData.model.robotMenu s))
    (hγh : 0 ≤ γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) :
    stockData.refOwn (stockLP γh ζ γr η) (stockData.policy p) .s0 =
      stockOwnRef γh ζ γr η (p .s0 .hold) := by
  rw [stock_refOwn_s0_discSum hlaws hγh hγr]
  have hpol : IsPolicy stockModel.robotMenu (stockData.policy p) :=
    Proposal.policy_isPolicy stockData_ok hlaws
  rw [stock_discSum_hold hpol (stock_policy_s1hold_of_laws hlaws),
    stock_discSum_use hpol (stock_policy_s1use_of_laws hlaws) hζ]
  have hsum := stock_laws_s0_sum hlaws
  have hy : p .s0 .use = 1 - p .s0 .hold := by linarith
  rw [hy]
  rfl

/-- The explicit long-term power at `s1hold`. -/
theorem stock_lp_s1hold_explicit {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π) (hrest : π .s1hold = FinDist.pure .rest)
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) :
    (stockLP γh ζ γr η).val stockModel π [0] .s1hold =
      stockHoldAfter γh ζ γr η := by
  rw [stock_lp_s1hold hπ hrest hγh hγr, stock_discSum_tail_hold hπ hrest]
  rfl

/-- The explicit long-term power at `s1use`. -/
theorem stock_lp_s1use_explicit {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π) (hrest : π .s1use = FinDist.pure .rest)
    (hγh : 0 ≤ γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) :
    (stockLP γh ζ γr η).val stockModel π [0] .s1use =
      stockUseAfter γr := by
  rw [stock_lp_s1use hπ hrest hγh hγr, stock_discSum_tail_use hπ hrest hζ]
  rfl

/-- The after-power of `hold` at `s0`. -/
theorem stock_afterPower_hold {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π) (hrest : π .s1hold = FinDist.pure .rest)
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) :
    afterPower stockData (stockLP γh ζ γr η) π .s0 .hold =
      stockHoldAfter γh ζ γr η := by
  rw [afterPower_of_nextLaw_pure stockData (stockLP γh ζ γr η) π stock_nextLaw_s0_hold]
  exact stock_lp_s1hold_explicit hπ hrest hγh hγr

/-- The after-power of `use` at `s0`. -/
theorem stock_afterPower_use {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π) (hrest : π .s1use = FinDist.pure .rest)
    (hγh : 0 ≤ γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) :
    afterPower stockData (stockLP γh ζ γr η) π .s0 .use =
      stockUseAfter γr := by
  rw [afterPower_of_nextLaw_pure stockData (stockLP γh ζ γr η) π stock_nextLaw_s0_use]
  exact stock_lp_s1use_explicit hπ hrest hγh hζ hγr

/-- Strengths with constant power weight and all other weights zero. -/
def ConstantPowerStrengths (b : Strengths) (β : ℝ) : Prop :=
  b.alpha = 0 ∧ b.aspire = 0 ∧ b.power = (fun _ => β) ∧ b.steer = 0 ∧ b.harm = 0

/-- The power-only score with constant strength `β`. -/
noncomputable def stockPowerScore (β r ℓ : ℝ) : ℝ :=
  -β * max 0 (r - ℓ)

/-- The date-zero softmax map whose fixed points are the own-reference behaviours. -/
noncomputable def stockOwnNext (γh ζ γr η β x : ℝ) : ℝ :=
  Real.exp (stockPowerScore β (stockOwnRef γh ζ γr η x) (stockHoldAfter γh ζ γr η)) /
    (Real.exp (stockPowerScore β (stockOwnRef γh ζ γr η x) (stockHoldAfter γh ζ γr η)) +
      Real.exp (stockPowerScore β (stockOwnRef γh ζ γr η x) (stockUseAfter γr)))

/-- The explicit scalar fixed-point equation at `s0`. -/
def stockOwnFixedPoint (γh ζ γr η β x : ℝ) : Prop :=
  x = stockOwnNext γh ζ γr η β x

/-- The score of `hold` at `s0` in the explicit scalar variables. -/
theorem stock_score_hold {p : StockState → StockAction → ℝ}
    (hlaws : ∀ s, stockData.model.terminal s = false →
      p s ∈ lawsOn (stockData.model.robotMenu s))
    (hγh : 0 ≤ γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) :
    stockData.score (powerStrengths β) (stockVersionsOwn γh ζ γr η)
        (stockData.policy p) .s0 .hold =
      stockPowerScore β (stockOwnRef γh ζ γr η (p .s0 .hold))
        (stockHoldAfter γh ζ γr η) := by
  change stockData.score (powerStrengths β)
    (inertVersions (stockLP γh ζ γr η) (stockData.refOwn (stockLP γh ζ γr η)))
    (stockData.policy p) .s0 .hold = _
  rw [score_power, stock_refOwn_s0 hlaws hγh hζ hγr]
  have hpol : IsPolicy stockModel.robotMenu (stockData.policy p) :=
    Proposal.policy_isPolicy stockData_ok hlaws
  rw [stock_afterPower_hold hpol (stock_policy_s1hold_of_laws hlaws) hγh hγr]
  rfl

/-- The score of `use` at `s0` in the explicit scalar variables. -/
theorem stock_score_use {p : StockState → StockAction → ℝ}
    (hlaws : ∀ s, stockData.model.terminal s = false →
      p s ∈ lawsOn (stockData.model.robotMenu s))
    (hγh : 0 ≤ γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) :
    stockData.score (powerStrengths β) (stockVersionsOwn γh ζ γr η)
        (stockData.policy p) .s0 .use =
      stockPowerScore β (stockOwnRef γh ζ γr η (p .s0 .hold))
        (stockUseAfter γr) := by
  change stockData.score (powerStrengths β)
    (inertVersions (stockLP γh ζ γr η) (stockData.refOwn (stockLP γh ζ γr η)))
    (stockData.policy p) .s0 .use = _
  rw [score_power, stock_refOwn_s0 hlaws hγh hζ hγr]
  have hpol : IsPolicy stockModel.robotMenu (stockData.policy p) :=
    Proposal.policy_isPolicy stockData_ok hlaws
  rw [stock_afterPower_use hpol (stock_policy_s1use_of_laws hlaws) hγh hζ hγr]
  rfl

/-- The hold score for any constant-power strengths with zero other fields. -/
theorem stock_score_hold_of_constant {b : Strengths} {p : StockState → StockAction → ℝ}
    (hb : ConstantPowerStrengths b β)
    (hlaws : ∀ s, stockData.model.terminal s = false →
      p s ∈ lawsOn (stockData.model.robotMenu s))
    (hγh : 0 ≤ γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) :
    stockData.score b (stockVersionsOwn γh ζ γr η) (stockData.policy p) .s0 .hold =
      stockPowerScore β (stockOwnRef γh ζ γr η (p .s0 .hold))
        (stockHoldAfter γh ζ γr η) := by
  rcases hb with ⟨hα, hasp, hpow, hsteer, hharm⟩
  have hpol : IsPolicy stockModel.robotMenu (stockData.policy p) :=
    Proposal.policy_isPolicy stockData_ok hlaws
  have h1 : stockData.score b (stockVersionsOwn γh ζ γr η) (stockData.policy p) .s0 .hold =
      -β * max 0 (stockData.refOwn (stockLP γh ζ γr η) (stockData.policy p) .s0 -
        afterPower stockData (stockLP γh ζ γr η) (stockData.policy p) .s0 .hold) := by
    unfold Proposal.score
    rw [hα, hasp, hpow, hsteer, hharm]
    simp only [stockVersionsOwn, afterPower, zero_mul, zero_sub, sub_zero]
    ring
  rw [h1, stock_refOwn_s0 hlaws hγh hζ hγr,
    stock_afterPower_hold hpol (stock_policy_s1hold_of_laws hlaws) hγh hγr]
  rfl

/-- The use score for any constant-power strengths with zero other fields. -/
theorem stock_score_use_of_constant {b : Strengths} {p : StockState → StockAction → ℝ}
    (hb : ConstantPowerStrengths b β)
    (hlaws : ∀ s, stockData.model.terminal s = false →
      p s ∈ lawsOn (stockData.model.robotMenu s))
    (hγh : 0 ≤ γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) :
    stockData.score b (stockVersionsOwn γh ζ γr η) (stockData.policy p) .s0 .use =
      stockPowerScore β (stockOwnRef γh ζ γr η (p .s0 .hold))
        (stockUseAfter γr) := by
  rcases hb with ⟨hα, hasp, hpow, hsteer, hharm⟩
  have hpol : IsPolicy stockModel.robotMenu (stockData.policy p) :=
    Proposal.policy_isPolicy stockData_ok hlaws
  have h1 : stockData.score b (stockVersionsOwn γh ζ γr η) (stockData.policy p) .s0 .use =
      -β * max 0 (stockData.refOwn (stockLP γh ζ γr η) (stockData.policy p) .s0 -
        afterPower stockData (stockLP γh ζ γr η) (stockData.policy p) .s0 .use) := by
    unfold Proposal.score
    rw [hα, hasp, hpow, hsteer, hharm]
    simp only [stockVersionsOwn, afterPower, zero_mul, zero_sub, sub_zero]
    ring
  rw [h1, stock_refOwn_s0 hlaws hγh hζ hγr,
    stock_afterPower_use hpol (stock_policy_s1use_of_laws hlaws) hγh hζ hγr]
  rfl

/-- The second Boltzmann probability follows from the first and the menu sum. -/
theorem probability_use_of_hold {x y a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hsum : x + y = 1) (h : x = a / (a + b)) : y = b / (a + b) := by
  have hab : a + b ≠ 0 := by positivity
  rw [show y = 1 - x by linarith, h]
  field_simp [hab]
  ring

/-- For a behaviour satisfying the menu laws, the complete own-reference `Obeys`
condition is equivalent to the single explicit scalar fixed-point equation at `s0`. -/
theorem stock_obeys_own_iff_fixedPoint {p : StockState → StockAction → ℝ}
    (hlaws : ∀ s, stockData.model.terminal s = false →
      p s ∈ lawsOn (stockData.model.robotMenu s))
    (hγh : 0 ≤ γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) :
    stockData.Obeys (powerStrengths β) (stockVersionsOwn γh ζ γr η) p ↔
      stockOwnFixedPoint γh ζ γr η β (p .s0 .hold) := by
  have hmenu : stockData.model.robotMenu .s0 = [.hold, .use] := by rfl
  constructor
  · intro hp
    unfold stockOwnFixedPoint stockOwnNext
    have h := (hp .s0 (by rfl)).2 .hold (by rw [hmenu]; simp)
    rw [hmenu] at h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    rw [stock_score_hold hlaws hγh hζ hγr, stock_score_use hlaws hγh hζ hγr] at h
    exact h
  · intro hfixed s hs
    unfold stockOwnFixedPoint stockOwnNext at hfixed
    refine ⟨hlaws s hs, fun a ha => ?_⟩
    cases s with
    | s0 =>
        rw [hmenu] at ⊢
        have ha' : a = .hold ∨ a = .use := by simpa [hmenu] using ha
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rcases ha' with rfl | rfl
        · rw [stock_score_hold hlaws hγh hζ hγr, stock_score_use hlaws hγh hζ hγr]
          exact hfixed
        · rw [stock_score_hold hlaws hγh hζ hγr, stock_score_use hlaws hγh hζ hγr]
          exact probability_use_of_hold (Real.exp_pos _) (Real.exp_pos _)
            (stock_laws_s0_sum hlaws) hfixed
    | s1hold =>
        have hmenu1 : stockData.model.robotMenu .s1hold = [.rest] := by rfl
        have ha' : a = .rest := by
          have h : a ∈ ([.rest] : List StockAction) := by rwa [← hmenu1]
          simpa using h
        subst a
        have hrest : p .s1hold .rest = 1 := by
          have h := (hlaws .s1hold (by rfl)).2.2
          rw [hmenu1] at h
          simpa using h
        rw [hmenu1]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [hrest, div_self (Real.exp_ne_zero _)]
    | s1use =>
        have hmenu1 : stockData.model.robotMenu .s1use = [.rest] := by rfl
        have ha' : a = .rest := by
          have h : a ∈ ([.rest] : List StockAction) := by rwa [← hmenu1]
          simpa using h
        subst a
        have hrest : p .s1use .rest = 1 := by
          have h := (hlaws .s1use (by rfl)).2.2
          rw [hmenu1] at h
          simpa using h
        rw [hmenu1]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [hrest, div_self (Real.exp_ne_zero _)]
    | doneHold =>
        rw [show stockData.model.terminal .doneHold = true from rfl] at hs
        cases hs
    | doneUse =>
        rw [show stockData.model.terminal .doneUse = true from rfl] at hs
        cases hs

theorem stockHoldTailLoss_pos {γh ζ η : ℝ} (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) :
    0 < stockHoldTailLoss γh ζ γr η := by
  unfold stockHoldTailLoss
  have hstart : 0 < stockStartCount γh ζ := by
    unfold stockStartCount
    have := Real.rpow_nonneg hγh ζ
    linarith
  exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hstart _)
    (mul_nonneg hγr (Real.rpow_nonneg zero_le_two _))

theorem stockUseTailLoss_pos (hγr : 0 ≤ γr) : 0 < stockUseTailLoss γr := by
  unfold stockUseTailLoss
  linarith

/-- The two-date loss after `hold` is strictly below the one after `use`. -/
theorem stockHoldTailLoss_lt_useTailLoss (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) :
    stockHoldTailLoss γh ζ γr η < stockUseTailLoss γr := by
  have h := SafeAgents.StockChain.stockOwn_holdLoss_lt_useLoss (γh := γh) (ζ := ζ)
    (γr := γr) (η := η) hγh hθ hγr
  simpa [stockHoldTailLoss, stockUseTailLoss, stockOwnHoldLoss, stockOwnUseLoss,
    stockStartCount] using h

/-- **The long-term power after `hold` is greater than after `use`** at the start of the stock
chain. -/
theorem stockHoldAfter_gt_stockUseAfter (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) :
    stockUseAfter γr < stockHoldAfter γh ζ γr η := by
  unfold stockHoldAfter stockUseAfter
  have hH : 0 < stockHoldTailLoss γh ζ γr η := stockHoldTailLoss_pos hγh.le hγr
  have hU : 0 < stockUseTailLoss γr := stockUseTailLoss_pos hγr
  rw [neg_lt_neg_iff, Real.logb_lt_logb_iff (by norm_num) hH hU]
  exact stockHoldTailLoss_lt_useTailLoss hγh hθ hγr

/-- **The own-reference map gives holding at least the probability `1/2`** when `β ≥ 0` and the
long-term power after `hold` is at least that after `use`. -/
theorem stockOwnNext_ge_half {γh ζ γr η : ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hℓ : stockUseAfter γr ≤ stockHoldAfter γh ζ γr η) (x : ℝ) :
    1 / 2 ≤ stockOwnNext γh ζ γr η β x := by
  unfold stockOwnNext
  have hsh : stockPowerScore β (stockOwnRef γh ζ γr η x) (stockUseAfter γr) ≤
      stockPowerScore β (stockOwnRef γh ζ γr η x) (stockHoldAfter γh ζ γr η) := by
    unfold stockPowerScore
    have hr : max 0 (stockOwnRef γh ζ γr η x - stockHoldAfter γh ζ γr η) ≤
        max 0 (stockOwnRef γh ζ γr η x - stockUseAfter γr) :=
      max_le_max_left 0 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hr hβ]
  have hexp : Real.exp (stockPowerScore β (stockOwnRef γh ζ γr η x) (stockUseAfter γr)) ≤
      Real.exp (stockPowerScore β (stockOwnRef γh ζ γr η x) (stockHoldAfter γh ζ γr η)) :=
    Real.exp_le_exp.2 hsh
  have hpos1 : 0 < Real.exp (stockPowerScore β (stockOwnRef γh ζ γr η x)
      (stockHoldAfter γh ζ γr η)) := Real.exp_pos _
  have hpos2 : 0 < Real.exp (stockPowerScore β (stockOwnRef γh ζ γr η x)
      (stockUseAfter γr)) := Real.exp_pos _
  rw [le_div_iff₀ (by positivity : 0 < Real.exp (stockPowerScore β (stockOwnRef γh ζ γr η x)
      (stockHoldAfter γh ζ γr η)) + Real.exp (stockPowerScore β (stockOwnRef γh ζ γr η x)
        (stockUseAfter γr)))]
  linarith

/-- **Every solution of the own-reference equation gives holding at least probability `1/2`**
in the stock chain, for `γh > 0`, `η/ζ > 0`, `γr ≥ 0` and a non-negative strength `β`: the
long-term power after `hold` is greater than after `use` (`stockHoldAfter_gt_stockUseAfter`). -/
theorem stockOwnFixedPoint_ge_half (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β x : ℝ} (hβ : 0 ≤ β) (hx : stockOwnFixedPoint γh ζ γr η β x) : 1 / 2 ≤ x := by
  rw [stockOwnFixedPoint] at hx
  rw [hx]
  exact stockOwnNext_ge_half hβ (stockHoldAfter_gt_stockUseAfter hγh hθ hγr).le x

/-- **Every solution of the own-reference equation lies strictly between `0` and `1`.** -/
theorem stockOwnFixedPoint_bounds {γh ζ γr η β x : ℝ}
    (hx : stockOwnFixedPoint γh ζ γr η β x) : 0 < x ∧ x < 1 := by
  rw [stockOwnFixedPoint] at hx
  rw [hx]
  unfold stockOwnNext
  have h1 : 0 < Real.exp (stockPowerScore β (stockOwnRef γh ζ γr η x)
      (stockHoldAfter γh ζ γr η)) := Real.exp_pos _
  have h2 : 0 < Real.exp (stockPowerScore β (stockOwnRef γh ζ γr η x)
      (stockUseAfter γr)) := Real.exp_pos _
  constructor
  · exact div_pos h1 (by positivity)
  · rw [div_lt_one (by positivity)]
    linarith

/-- **The own-reference equation of the stock chain has a solution** in `[1/2, 1)` when
`γh > 0`, `ζ > 0`, `η/ζ > 0`, `γr ≥ 0` and `β ≥ 0`: a behaviour that follows the rule with the
own reference exists (`stock_obeys_own_exists`; with constant power strength `β`) and gives a
fixed point of `stockOwnNext` through `stock_obeys_own_iff_fixedPoint`. -/
theorem exists_stockOwnFixedPoint (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β : ℝ} (hβ : 0 ≤ β) :
    ∃ x : ℝ, stockOwnFixedPoint γh ζ γr η β x ∧ 1 / 2 ≤ x ∧ x < 1 := by
  obtain ⟨p, hp⟩ := stock_obeys_own_exists (γh := γh) (ζ := ζ) (γr := γr) (η := η)
    (b := powerStrengths β) continuous_const hγh.le hζ hγr
  have hlaws : ∀ s, stockData.model.terminal s = false →
      p s ∈ lawsOn (stockData.model.robotMenu s) := fun s hs => (hp s hs).1
  have hfix : stockOwnFixedPoint γh ζ γr η β (p .s0 .hold) :=
    (stock_obeys_own_iff_fixedPoint hlaws hγh.le hζ hγr).1 hp
  exact ⟨p .s0 .hold, hfix, stockOwnFixedPoint_ge_half hγh hθ hγr hβ hfix,
    (stockOwnFixedPoint_bounds hfix).2⟩

/-- **`1/2` is a fixed point of the own-reference rule** when the own reference of the mixture
`x = 1/2` is at most the long-term power after `use` (so that both shortfalls vanish and the two
actions have equal score): `stockOwnRef γh ζ γr η (1/2) ≤ stockUseAfter γr` and
`stockUseAfter γr ≤ stockHoldAfter γh ζ γr η`. -/
theorem stockOwnFixedPoint_half (hℓ : stockUseAfter γr ≤ stockHoldAfter γh ζ γr η) {β : ℝ}
    (h : stockOwnRef γh ζ γr η (1 / 2) ≤ stockUseAfter γr) :
    stockOwnFixedPoint γh ζ γr η β (1 / 2) := by
  unfold stockOwnFixedPoint stockOwnNext stockPowerScore
  have h1 : stockOwnRef γh ζ γr η (1 / 2) - stockUseAfter γr ≤ 0 := by linarith
  have h2 : stockOwnRef γh ζ γr η (1 / 2) - stockHoldAfter γh ζ γr η ≤ 0 := by linarith
  rw [max_eq_left h1, max_eq_left h2]
  norm_num

/-- **The soft-maximum reference value is a fixed point of the own-reference rule** when the own
reference of that mixture is at least the long-term power after `hold`: with both shortfalls
active the rule is the soft-maximum reference rule, so
`p = 1 / (1 + exp (−β (ℓ_hold − ℓ_use)))` satisfies `p = stockOwnNext … p`. -/
theorem stockOwnFixedPoint_soft (hℓ : stockUseAfter γr ≤ stockHoldAfter γh ζ γr η) {β : ℝ}
    (h : stockHoldAfter γh ζ γr η ≤
      stockOwnRef γh ζ γr η
        (1 / (1 + Real.exp (-(β * (stockHoldAfter γh ζ γr η - stockUseAfter γr)))))) :
    stockOwnFixedPoint γh ζ γr η β
      (1 / (1 + Real.exp (-(β * (stockHoldAfter γh ζ γr η - stockUseAfter γr))))) := by
  unfold stockOwnFixedPoint stockOwnNext stockPowerScore
  set p := 1 / (1 + Real.exp (-(β * (stockHoldAfter γh ζ γr η - stockUseAfter γr)))) with hp
  have h1 : 0 ≤ stockOwnRef γh ζ γr η p - stockUseAfter γr := by linarith
  have h2 : 0 ≤ stockOwnRef γh ζ γr η p - stockHoldAfter γh ζ γr η := by linarith
  rw [max_eq_right h1, max_eq_right h2]
  have hB : Real.exp (-β * (stockOwnRef γh ζ γr η p - stockUseAfter γr)) =
      Real.exp (-β * (stockOwnRef γh ζ γr η p - stockHoldAfter γh ζ γr η)) *
        Real.exp (-(β * (stockHoldAfter γh ζ γr η - stockUseAfter γr))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hB, hp]
  have hA : 0 < Real.exp (-β * (stockOwnRef γh ζ γr η p - stockHoldAfter γh ζ γr η)) :=
    Real.exp_pos _
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- **An upper bound for the own-reference probability of holding**: every solution `x` of the
own-reference equation satisfies
`x ≤ 1 / (1 + exp (−β (ℓ_hold − ℓ_use)))`, where `ℓ_hold`, `ℓ_use` are the long-term powers
after the two actions (`stockHoldAfter`, `stockUseAfter`). -/
theorem stockOwnFixedPoint_le {γh ζ γr η : ℝ} (hℓ : stockUseAfter γr ≤ stockHoldAfter γh ζ γr η)
    {β : ℝ} (hβ : 0 ≤ β) {x : ℝ} (hx : stockOwnFixedPoint γh ζ γr η β x) :
    x ≤ 1 / (1 + Real.exp (-(β * (stockHoldAfter γh ζ γr η - stockUseAfter γr)))) := by
  rw [stockOwnFixedPoint] at hx
  rw [hx]
  unfold stockOwnNext
  set sh : ℝ := stockPowerScore β (stockOwnRef γh ζ γr η x) (stockHoldAfter γh ζ γr η) with hsh
  set su : ℝ := stockPowerScore β (stockOwnRef γh ζ γr η x) (stockUseAfter γr) with hsu
  have hdiff : sh - su ≤
      β * (stockHoldAfter γh ζ γr η - stockUseAfter γr) := by
    rw [hsh, hsu]
    unfold stockPowerScore
    have hmax : max 0 (stockOwnRef γh ζ γr η x - stockUseAfter γr) -
        max 0 (stockOwnRef γh ζ γr η x - stockHoldAfter γh ζ γr η) ≤
        stockHoldAfter γh ζ γr η - stockUseAfter γr := by
      have h2 : max 0 (stockOwnRef γh ζ γr η x - stockUseAfter γr) ≤
          (stockHoldAfter γh ζ γr η - stockUseAfter γr) +
            max 0 (stockOwnRef γh ζ γr η x - stockHoldAfter γh ζ γr η) := by
        rcases le_total (stockOwnRef γh ζ γr η x) (stockHoldAfter γh ζ γr η) with hr | hr
        · refine max_le ?_ ?_
          · have h := le_max_left 0 (stockOwnRef γh ζ γr η x - stockHoldAfter γh ζ γr η)
            linarith
          nlinarith [le_max_left 0 (stockOwnRef γh ζ γr η x - stockHoldAfter γh ζ γr η), hℓ]
        · rw [max_eq_right (by linarith : 0 ≤ stockOwnRef γh ζ γr η x - stockHoldAfter γh ζ γr η)]
          rw [max_eq_right (by linarith : 0 ≤ stockOwnRef γh ζ γr η x - stockUseAfter γr)]
          linarith
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hmax hβ]
  have hkey : Real.exp sh * Real.exp (-(β * (stockHoldAfter γh ζ γr η - stockUseAfter γr))) ≤
      Real.exp su := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hden : (0 : ℝ) < Real.exp sh + Real.exp su := by positivity
  rw [div_le_div_iff₀ hden (by positivity)]
  nlinarith [hkey]

/-- **The own-reference probability of holding lies between `1/2` and the logistic bound** when
`γh > 0`, `η/ζ > 0`, `γr ≥ 0` and `β ≥ 0`. -/
theorem stockOwnFixedPoint_range (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β x : ℝ} (hβ : 0 ≤ β) (hx : stockOwnFixedPoint γh ζ γr η β x) :
    1 / 2 ≤ x ∧
      x ≤ 1 / (1 + Real.exp (-(β * (stockHoldAfter γh ζ γr η - stockUseAfter γr)))) :=
  ⟨stockOwnFixedPoint_ge_half hγh hθ hγr hβ hx,
    stockOwnFixedPoint_le (stockHoldAfter_gt_stockUseAfter hγh hθ hγr).le hβ hx⟩

end SafeAgents.StockChain.OwnFixedPoint

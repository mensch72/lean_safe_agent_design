import Trial.Power.Axioms.TwoRatesStockOwnContinuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Endpoints and a graph-closure caveat for the own-reference branch in `γr`

The no-discount endpoint is explicit. At the other end, a purely algebraic
lower bound on the pure-hold loss gives an explicit finite `γr` threshold beyond
which `1/2` is the unique fixed point for every strength. We also record why
connectedness of the closure of a monotone graph is not a general fact: jump
intervals must not be silently added to that closure.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.GammaRHomotopy

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open Filter Set
open scoped Topology

variable {γh ζ γr η β x : ℝ}

/-- At zero robot discounting, the least extreme fixed point is the explicit
logistic fixed point. -/
theorem stockOwnLeast_zero_discount (hγh : 0 < γh) (hθ : 0 < η / ζ)
    {β : ℝ} (hβ : 0 ≤ β) :
    stockOwnLeast γh ζ 0 η β =
      stockLogistic (β * stockHoldAfter γh ζ 0 η) := by
  exact stockOwnFixedPoint_zero_discount_unique hγh hθ
    (stockOwnLeast_fixedPoint hγh hθ (by norm_num) hβ)
    (stockOwnFixedPoint_zero_discount hγh hθ β)

/-- At zero robot discounting, the greatest extreme fixed point is the same
explicit logistic fixed point. -/
theorem stockOwnGreatest_zero_discount (hγh : 0 < γh) (hθ : 0 < η / ζ)
    {β : ℝ} (hβ : 0 ≤ β) :
    stockOwnGreatest γh ζ 0 η β =
      stockLogistic (β * stockHoldAfter γh ζ 0 η) := by
  exact stockOwnFixedPoint_zero_discount_unique hγh hθ
    (stockOwnGreatest_fixedPoint hγh hθ (by norm_num) hβ)
    (stockOwnFixedPoint_zero_discount hγh hθ β)

/-- In the degenerate regime `r(1) ≤ ℓu`, the least fixed point is `1/2`. -/
theorem stockOwnLeast_eq_half_of_ref_one_le (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hγr : 0 < γr) (href : stockOwnRef γh ζ γr η 1 ≤ stockUseAfter γr)
    {β : ℝ} (hβ : 0 ≤ β) :
    stockOwnLeast γh ζ γr η β = 1 / 2 := by
  have hhalf : stockOwnFixedPoint γh ζ γr η β (1 / 2) :=
    (stockOwnFixedPoint_iff_half_of_ref_one_le hγh hθ hγr href β (1 / 2)).2 rfl
  apply le_antisymm
  · exact stockOwnLeast_le_of_fixedPoint hγh hθ hγr.le hβ hhalf
  · exact (stockOwnLeast_mem hγh hθ hγr.le hβ).1

/-- In the degenerate regime `r(1) ≤ ℓu`, the greatest fixed point is `1/2`. -/
theorem stockOwnGreatest_eq_half_of_ref_one_le (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hγr : 0 < γr) (href : stockOwnRef γh ζ γr η 1 ≤ stockUseAfter γr)
    {β : ℝ} (hβ : 0 ≤ β) :
    stockOwnGreatest γh ζ γr η β = 1 / 2 := by
  have hhalf : stockOwnFixedPoint γh ζ γr η β (1 / 2) :=
    (stockOwnFixedPoint_iff_half_of_ref_one_le hγh hθ hγr href β (1 / 2)).2 rfl
  apply le_antisymm
  · have hg := stockOwnGreatest_fixedPoint hγh hθ hγr.le hβ
    exact ((stockOwnFixedPoint_iff_half_of_ref_one_le hγh hθ hγr href β _).1 hg).le
  · exact le_stockOwnGreatest_of_fixedPoint hγh hθ hγr.le hβ hhalf

/-- A large pure-hold loss compared with the use continuation loss puts the
own reference at `x = 1` below the use continuation power. -/
theorem stockOwnRef_one_le_useAfter_of_loss_ge (hγh : 0 ≤ γh) (hγr : 0 ≤ γr)
    (hloss : stockUseTailLoss γr ≤ stockHoldLoss γh ζ γr η) :
    stockOwnRef γh ζ γr η 1 ≤ stockUseAfter γr := by
  have hU : 0 < stockUseTailLoss γr := stockUseTailLoss_pos hγr
  have hH : 0 < stockHoldLoss γh ζ γr η := stockHoldLoss_pos hγh hγr
  unfold stockOwnRef stockUseAfter
  simp only [stockOwnLoss, one_mul, sub_self, zero_mul, add_zero]
  rw [neg_le_neg_iff]
  exact (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hU hH).2 hloss

/-- The quadratic term in the pure-hold loss gives the lower bound
`γr² * 2^(-η/ζ) ≤ H`. -/
theorem sq_mul_two_rpow_neg_le_stockHoldLoss (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) :
    γr ^ 2 * (2 : ℝ) ^ (-(η / ζ)) ≤ stockHoldLoss γh ζ γr η := by
  have hA : 0 ≤ (stockStartCount γh ζ) ^ (-(η / ζ)) :=
    (Real.rpow_pos_of_pos (stockStartCount_pos hγh) _).le
  have hexpand : stockHoldLoss γh ζ γr η =
      (1 + γr) * (stockStartCount γh ζ) ^ (-(η / ζ)) +
        γr ^ 2 * (2 : ℝ) ^ (-(η / ζ)) := by
    simp only [stockHoldLoss, stockHoldTailLoss]
    ring
  rw [hexpand]
  have hnonneg : 0 ≤ (1 + γr) * (stockStartCount γh ζ) ^ (-(η / ζ)) :=
    mul_nonneg (by linarith) hA
  linarith

/-- An explicit sufficient condition for the degenerate reference inequality.
The two hypotheses say `1 ≤ γr` and `2 ≤ γr * 2^(-η/ζ)`. -/
theorem stockOwnRef_one_le_useAfter_of_large (hγh : 0 ≤ γh)
    {γr : ℝ} (hγr1 : 1 ≤ γr)
    (hlarge : 2 ≤ γr * (2 : ℝ) ^ (-(η / ζ))) :
    stockOwnRef γh ζ γr η 1 ≤ stockUseAfter γr := by
  have hγr : 0 ≤ γr := by linarith
  have hC : 0 < (2 : ℝ) ^ (-(η / ζ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hmul := mul_le_mul_of_nonneg_left hlarge hγr
  have hsquare : γr * (γr * (2 : ℝ) ^ (-(η / ζ))) =
      γr ^ 2 * (2 : ℝ) ^ (-(η / ζ)) := by ring
  rw [hsquare] at hmul
  apply stockOwnRef_one_le_useAfter_of_loss_ge hγh hγr
  change 1 + γr ≤ stockHoldLoss γh ζ γr η
  have hquad := sq_mul_two_rpow_neg_le_stockHoldLoss (γh := γh) (ζ := ζ)
    (η := η) hγh hγr
  linarith

/-- **Explicit large-`γr` degenerate threshold.** If
`γr ≥ max 1 (2 / 2^(-η/ζ))`, then `r(1) ≤ ℓu`. -/
theorem stockOwnRef_one_le_useAfter_of_threshold (hγh : 0 ≤ γh)
    {γr : ℝ} (hγr : max 1 (2 / (2 : ℝ) ^ (-(η / ζ))) ≤ γr) :
    stockOwnRef γh ζ γr η 1 ≤ stockUseAfter γr := by
  have hC : 0 < (2 : ℝ) ^ (-(η / ζ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hγr1 : 1 ≤ γr := (le_max_left _ _).trans hγr
  have hdiv : 2 / (2 : ℝ) ^ (-(η / ζ)) ≤ γr := (le_max_right _ _).trans hγr
  apply stockOwnRef_one_le_useAfter_of_large hγh hγr1
  exact (div_le_iff₀ hC).1 hdiv

/-- Beyond the explicit threshold, `1/2` is the only fixed point for every
strength and every probability. -/
theorem stockOwnFixedPoint_iff_half_of_threshold (hγh : 0 < γh) (hθ : 0 < η / ζ)
    {γr : ℝ} (hγr : max 1 (2 / (2 : ℝ) ^ (-(η / ζ))) ≤ γr) (β x : ℝ) :
    stockOwnFixedPoint γh ζ γr η β x ↔ x = 1 / 2 := by
  have hγr1 : 1 ≤ γr := (le_max_left _ _).trans hγr
  exact stockOwnFixedPoint_iff_half_of_ref_one_le hγh hθ (by linarith)
    (stockOwnRef_one_le_useAfter_of_threshold hγh.le hγr) β x

/-- Both extreme selections are constantly `1/2` beyond the explicit threshold. -/
theorem stockOwnExtremes_eq_half_of_threshold (hγh : 0 < γh) (hθ : 0 < η / ζ)
    {γr : ℝ} (hγr : max 1 (2 / (2 : ℝ) ^ (-(η / ζ))) ≤ γr)
    {β : ℝ} (hβ : 0 ≤ β) :
    stockOwnLeast γh ζ γr η β = 1 / 2 ∧
      stockOwnGreatest γh ζ γr η β = 1 / 2 := by
  have hγr1 : 1 ≤ γr := (le_max_left _ _).trans hγr
  have href := stockOwnRef_one_le_useAfter_of_threshold (γh := γh) (ζ := ζ)
    (η := η) hγh.le hγr
  exact ⟨stockOwnLeast_eq_half_of_ref_one_le hγh hθ (by linarith) href hβ,
    stockOwnGreatest_eq_half_of_ref_one_le hγh hθ (by linarith) href hβ⟩

/-- The no-discount selection formulas are non-vacuous at the rational stock
parameters used in the intermediate-regime example. -/
theorem stockOwnExtremes_zero_discount_example :
    stockOwnLeast 3 1 0 3 (2 * Real.log 2) =
        stockLogistic ((2 * Real.log 2) * stockHoldAfter 3 1 0 3) ∧
      stockOwnGreatest 3 1 0 3 (2 * Real.log 2) =
        stockLogistic ((2 * Real.log 2) * stockHoldAfter 3 1 0 3) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβ : 0 ≤ 2 * Real.log 2 := by linarith
  exact ⟨stockOwnLeast_zero_discount (by norm_num) (by norm_num) hβ,
    stockOwnGreatest_zero_discount (by norm_num) (by norm_num) hβ⟩

/-- For the same rational stock parameters, the explicit general threshold
specialises to `γr ≥ 16`. -/
theorem stockOwnFixedPoint_iff_half_of_sixteen_le {γr : ℝ} (hγr : 16 ≤ γr)
    (β x : ℝ) :
    stockOwnFixedPoint 3 1 γr 3 β x ↔ x = 1 / 2 := by
  apply stockOwnFixedPoint_iff_half_of_threshold (by norm_num) (by norm_num)
  rw [max_le_iff]
  constructor
  · linarith
  · convert hγr using 1
    norm_num [Real.rpow_neg_ofNat]

/-- **The large-`γr` endpoint.** There is a finite explicit parameter after
which both extreme branches are constant at `1/2` for every nonnegative
strength. -/
theorem exists_threshold_stockOwnExtremes_eq_half (hγh : 0 < γh) (hθ : 0 < η / ζ) :
    ∃ R : ℝ, ∀ γr ≥ R, ∀ {β : ℝ}, 0 ≤ β →
      stockOwnLeast γh ζ γr η β = 1 / 2 ∧
        stockOwnGreatest γh ζ γr η β = 1 / 2 := by
  refine ⟨max 1 (2 / (2 : ℝ) ^ (-(η / ζ))), ?_⟩
  intro γr hγr β hβ
  exact stockOwnExtremes_eq_half_of_threshold hγh hθ hγr hβ

/-! ## The literal graph-closure claim is false for a monotone step -/

/-- A nondecreasing step on the nonnegative parameter half-line. -/
noncomputable def monotoneStep (x : ℝ) : ℝ := if x < 1 then 0 else 1

/-- The graph of `monotoneStep` restricted to `γr ≥ 0`. -/
noncomputable def monotoneStepGraph : Set (ℝ × ℝ) :=
  (fun x : ℝ => (x, monotoneStep x)) '' Set.Ici 0

/-- The step is monotone; thus the following disconnected closure is not a
counterexample relying on oscillation or on a non-monotone selection. -/
theorem monotone_monotoneStep : Monotone monotoneStep := by
  intro a b hab
  by_cases ha : a < 1
  · by_cases hb : b < 1 <;> simp [monotoneStep, ha, hb]
  · have hb : ¬b < 1 := by
      intro hb
      exact ha (hab.trans_lt hb)
    simp [monotoneStep, ha, hb]

/-- Every graph point has second coordinate either zero or one. -/
theorem monotoneStepGraph_subset_snd :
    monotoneStepGraph ⊆ Prod.snd ⁻¹' (({0} ∪ {1} : Set ℝ)) := by
  rintro p ⟨x, hx, rfl⟩
  change monotoneStep x = 0 ∨ monotoneStep x = 1
  by_cases h : x < 1
  · exact Or.inl (by simp [monotoneStep, h])
  · exact Or.inr (by simp [monotoneStep, h])

/-- **A monotone graph closure need not be connected.**  The closure contains
`(0,0)` and `(1,1)`, and all its second coordinates lie in `{0,1}`.  If it were
preconnected, its continuous second-coordinate image would contain the whole
interval `[0,1]`, including `1/2`, a contradiction.  In particular, one cannot
infer connectedness without adding the vertical segment at the jump. -/
theorem not_isConnected_closure_monotoneStepGraph :
    ¬IsConnected (closure monotoneStepGraph) := by
  intro hconn
  have hfinite : IsClosed (({0} ∪ {1} : Set ℝ)) :=
    isClosed_singleton.union isClosed_singleton
  have hclosed : IsClosed (Prod.snd ⁻¹' (({0} ∪ {1} : Set ℝ))) :=
    hfinite.preimage (continuous_snd (X := ℝ) (Y := ℝ))
  have hsub : closure monotoneStepGraph ⊆ Prod.snd ⁻¹' (({0} ∪ {1} : Set ℝ)) :=
    closure_minimal monotoneStepGraph_subset_snd hclosed
  have h0 : ((0, 0) : ℝ × ℝ) ∈ closure monotoneStepGraph := by
    apply subset_closure
    exact ⟨0, by norm_num, by norm_num [monotoneStepGraph, monotoneStep]⟩
  have h1 : ((1, 1) : ℝ × ℝ) ∈ closure monotoneStepGraph := by
    apply subset_closure
    exact ⟨1, by norm_num, by norm_num [monotoneStepGraph, monotoneStep]⟩
  have himage := hconn.isPreconnected.image Prod.snd continuous_snd.continuousOn
  have h0image : (0 : ℝ) ∈ Prod.snd '' closure monotoneStepGraph :=
    ⟨(0, 0), h0, rfl⟩
  have h1image : (1 : ℝ) ∈ Prod.snd '' closure monotoneStepGraph :=
    ⟨(1, 1), h1, rfl⟩
  have hhalf : (1 / 2 : ℝ) ∈ Prod.snd '' closure monotoneStepGraph :=
    himage.Icc_subset h0image h1image (by norm_num)
  rcases hhalf with ⟨p, hp, hsnd⟩
  have hp' := hsub hp
  change p.2 = 0 ∨ p.2 = 1 at hp'
  rcases hp' with hp0 | hp1
  · rw [hsnd] at hp0
    norm_num at hp0
  · rw [hsnd] at hp1
    norm_num at hp1

end SafeAgents.StockChain.OwnFixedPoint.GammaRHomotopy

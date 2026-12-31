import Trial.Power.OwnReference.StockOwnSoftComparison
import Trial.Power.OwnReference.StockOwnSmallBeta
import Trial.Power.OwnReference.ParHomotopy
import Trial.Power.Axioms.StockChainTerminalLoss
import SafeAgents.Rules.ReferenceVersions
import SafeAgents.Rules.ConstrainedFacts

/-!
# A two-rates bridge for the stock own reference

The own-reference map of the five-state stock chain is a two-action softmax
with strength only on the long-term power.  This file identifies it with the
`SafeAgents.Constrained.Par` law of a concrete choice point whose continuation
powers are the two pure-trajectory long-term powers, at a `Par` whose weight is
`1` and whose penalty equals `β` at the reference `r`.  Consequences are the
exact odds identity and the equivalence between the scalar fixed-point equation
`stockOwnFixedPoint` and the `Par` own-reference equation `own`.

We also record the exact mixture identity expressing the own loss as a convex
combination of the two terminal-inclusive two-rates round losses of the pure
trajectories.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.TwoRatesBridge

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.SoftComparison
open SafeAgents.StockChain.OwnFixedPoint.SmallBeta

variable {γh ζ γr η : ℝ}

/-! ## The bridge choice point and the bridge `Par` -/

/-- The stock own-reference choice point.  `true` is `hold` and `false` is `use`;
the present long-term power is the explicit own reference at the hold probability. -/
noncomputable def stockOwnChoice (γh ζ γr η : ℝ) : ChoicePoint Bool where
  menu := [true, false]
  after := fun b => if b then stockHoldAfter γh ζ γr η else stockUseAfter γr
  assist := fun _ => 0
  present := fun p => stockOwnRef γh ζ γr η (p true)
  level := 0

@[simp] theorem stockOwnChoice_menu (γh ζ γr η : ℝ) :
    (stockOwnChoice γh ζ γr η).menu = [true, false] := rfl

@[simp] theorem stockOwnChoice_after_true (γh ζ γr η : ℝ) :
    (stockOwnChoice γh ζ γr η).after true = stockHoldAfter γh ζ γr η := rfl

@[simp] theorem stockOwnChoice_after_false (γh ζ γr η : ℝ) :
    (stockOwnChoice γh ζ γr η).after false = stockUseAfter γr := rfl

/-- The `Par` attached to a reference `r`.  At `r` the assistance weight is `1`
and the shortfall penalty is `β`, so the net-score difference of `hold` and
`use` is `β` times the clipped power gap. -/
noncomputable def stockOwnParAt (β r : ℝ) : Par where
  beta := 1
  betaA := 1
  betaL := β
  betaP := 1
  crit := r - 1
  band := 1
  floor := 1
  scale := 1

theorem stockOwnParAt_weight (β r : ℝ) :
    (stockOwnParAt β r).weight r = 1 := by
  simp [stockOwnParAt, Par.weight]

theorem stockOwnParAt_penalty (β r : ℝ) :
    (stockOwnParAt β r).penalty r = β := by
  simp [stockOwnParAt, Par.penalty]

theorem stockOwnParAt_beta_pos (β r : ℝ) : 0 < (stockOwnParAt β r).beta := by
  norm_num [stockOwnParAt]

theorem stockOwnParAt_net_true (γh ζ γr η β r : ℝ) :
    (stockOwnParAt β r).net (stockOwnChoice γh ζ γr η) r true =
      -β * max 0 (r - stockHoldAfter γh ζ γr η) := by
  rw [Par.net_eq, stockOwnParAt_weight, stockOwnParAt_penalty]
  simp [stockOwnChoice]

theorem stockOwnParAt_net_false (γh ζ γr η β r : ℝ) :
    (stockOwnParAt β r).net (stockOwnChoice γh ζ γr η) r false =
      -β * max 0 (r - stockUseAfter γr) := by
  rw [Par.net_eq, stockOwnParAt_weight, stockOwnParAt_penalty]
  simp [stockOwnChoice]

/-- The net-score difference of `hold` and `use` is `β` times the clipped power gap. -/
theorem stockOwnParAt_net_diff (γh ζ γr η β r : ℝ) :
    (stockOwnParAt β r).net (stockOwnChoice γh ζ γr η) r true -
      (stockOwnParAt β r).net (stockOwnChoice γh ζ γr η) r false =
      β * stockRefGap r (stockHoldAfter γh ζ γr η) (stockUseAfter γr) := by
  rw [stockOwnParAt_net_true, stockOwnParAt_net_false]
  unfold stockRefGap
  ring

/-! ## Identification of the own-reference map with the `Par` law -/

/-- The own-reference map is the `Par` law at `true` (`hold`) for the choice
point `stockOwnChoice` and the reference `stockOwnRef`. -/
theorem stockOwnNext_eq_parLaw (γh ζ γr η β x : ℝ) :
    stockOwnNext γh ζ γr η β x =
      (stockOwnParAt β (stockOwnRef γh ζ γr η x)).law
        (stockOwnChoice γh ζ γr η) (stockOwnRef γh ζ γr η x) true := by
  set P := stockOwnParAt β (stockOwnRef γh ζ γr η x) with hP
  set c := stockOwnChoice γh ζ γr η with hc
  set r := stockOwnRef γh ζ γr η x with hr
  have hnd : c.menu.Nodup := by simp [c]
  have hmem : true ∈ c.menu := by simp [c]
  have hlaw := law_apply (P := P) (stockOwnParAt_beta_pos β r) hnd r hmem
  rw [stockOwnNext_eq_stockLogistic_gap]
  rw [hlaw]
  have hsum : (c.menu.map fun b => Real.exp (P.net c r b)).sum =
      Real.exp (P.net c r true) + Real.exp (P.net c r false) := by
    simp [c]
  rw [hsum]
  rw [exp_div_exp_add_eq_stockLogistic]
  congr 1
  exact (stockOwnParAt_net_diff γh ζ γr η β r).symm

/-- Exact odds form of the own-reference map: the odds of `hold` against `use`
are `exp` of `β` times the clipped power gap. -/
theorem stockOwnNext_odds (γh ζ γr η β x : ℝ) :
    stockOwnNext γh ζ γr η β x / (1 - stockOwnNext γh ζ γr η β x) =
      Real.exp (β * stockRefGap (stockOwnRef γh ζ γr η x)
        (stockHoldAfter γh ζ γr η) (stockUseAfter γr)) := by
  set P := stockOwnParAt β (stockOwnRef γh ζ γr η x) with hP
  set c := stockOwnChoice γh ζ γr η with hc
  set r := stockOwnRef γh ζ γr η x with hr
  have hnd : c.menu.Nodup := by simp [c]
  have hne : c.menu ≠ [] := by simp [c]
  have hmemT : true ∈ c.menu := by simp [c]
  have hmemF : false ∈ c.menu := by simp [c]
  have htrue : P.law c r true = stockOwnNext γh ζ γr η β x :=
    (stockOwnNext_eq_parLaw γh ζ γr η β x).symm
  have hsum : P.law c r true + P.law c r false = 1 := by
    have hmem := law_mem (P := P) (stockOwnParAt_beta_pos β r) hne hnd r
    have hsummap := hmem.2.2
    have hmap : (c.menu.map (P.law c r)).sum = P.law c r true + P.law c r false := by
      simp [c]
    rw [← hmap]
    exact hsummap
  have hfalse' : 1 - P.law c r true = P.law c r false := by
    linarith
  rw [← htrue, hfalse']
  rw [SafeAgents.Constrained.ParHomotopy.law_odds (P := P) (stockOwnParAt_beta_pos β r)
    hnd r hmemT hmemF, stockOwnParAt_net_diff]

/-! ## Fixed-point correspondence with the `Par` own equation -/

/-- The scalar own-reference fixed-point equation is exactly the `Par`
own-reference equation `own` at the bridge choice point and the reference
`stockOwnRef γh ζ γr η x`. -/
theorem stockOwnFixedPoint_iff_parOwn
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (β : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    stockOwnFixedPoint γh ζ γr η β x ↔
      own (stockOwnParAt β (stockOwnRef γh ζ γr η x))
        (stockOwnChoice γh ζ γr η) (stockOwnRef γh ζ γr η x) := by
  set P := stockOwnParAt β (stockOwnRef γh ζ γr η x) with hP
  set c := stockOwnChoice γh ζ γr η with hc
  set r := stockOwnRef γh ζ γr η x with hr
  constructor
  · intro hfix
    change stockOwnRef γh ζ γr η (P.law c r true) = r
    rw [← stockOwnNext_eq_parLaw γh ζ γr η β x]
    rw [stockOwnFixedPoint] at hfix
    rw [← hfix]
  · intro hown
    change stockOwnRef γh ζ γr η (P.law c r true) = stockOwnRef γh ζ γr η x at hown
    have hlawmem : P.law c r true ∈ Set.Icc (0 : ℝ) 1 := by
      rw [← stockOwnNext_eq_parLaw γh ζ γr η β x]
      rw [stockOwnNext_eq_stockLogistic_gap]
      exact ⟨(SafeAgents.StockChain.OwnFixedPoint.NoDiscount.stockLogistic_pos _).le,
        (SafeAgents.StockChain.OwnFixedPoint.NoDiscount.stockLogistic_lt_one _).le⟩
    have heq : P.law c r true = x :=
      (stockOwnRef_strictMonoOn (γh := γh) (ζ := ζ) (γr := γr) (η := η)
        hγh hθ hγr).injOn hlawmem hx hown
    rw [stockOwnFixedPoint]
    rw [stockOwnNext_eq_parLaw γh ζ γr η β x]
    exact heq.symm

/-! ## Mixture identity with terminal-inclusive two-rates round losses -/

/-- The own loss is the convex mixture of the two terminal-inclusive two-rates
round losses of the pure `hold` and `use` trajectories. -/
theorem stockOwnLoss_eq_roundLossThrough_mix (γh ζ γr η x : ℝ) :
    stockOwnLoss γh ζ γr η x =
      x * roundLossThrough γr (η / ζ) 2 (stockChainHoldProfile γh ζ) +
        (1 - x) * roundLossThrough γr (η / ζ) 2 (stockChainUseProfile γh ζ) := by
  rw [roundLossThrough_stockChainHoldProfile, roundLossThrough_stockChainUseProfile,
    ← stockHoldLoss_eq_ownStartHoldLoss, ← stockUseLoss_eq_ownStartUseLoss]
  rfl

/-- The own reference is minus the binary logarithm of that mixture. -/
theorem stockOwnRef_eq_roundLossThrough_mix (γh ζ γr η x : ℝ) :
    stockOwnRef γh ζ γr η x =
      -Real.logb 2
        (x * roundLossThrough γr (η / ζ) 2 (stockChainHoldProfile γh ζ) +
          (1 - x) * roundLossThrough γr (η / ζ) 2 (stockChainUseProfile γh ζ)) := by
  rw [stockOwnRef, stockOwnLoss_eq_roundLossThrough_mix]

end SafeAgents.StockChain.OwnFixedPoint.TwoRatesBridge

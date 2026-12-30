import Trial.Power.Axioms.TwoRatesStockOwnRegularity
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The own-reference fixed point on the stock: least and greatest solutions

On the five-state stock chain (`Trial/Power/Axioms/TwoRatesStockChain.lean`) the own-reference
rule at the start is the scalar equation `stockOwnFixedPoint γh ζ γr η β x`, that is
`x = stockOwnNext γh ζ γr η β x`. For `γh > 0`, `η/ζ > 0`, `γr ≥ 0` and `β ≥ 0` the map
`stockOwnNext` is monotone and continuous on `[0, 1]` (`TwoRatesStockOwnRegularity.lean`) and
sends `[1/2, 1]` into itself (`stockOwnNext_ge_half`, `stockOwnNext_lt_one`). Hence its fixed
points form a non-empty complete lattice: there is a least and a greatest fixed point, every
fixed point lies between them, and they are the limits of the iteration of the map from `1/2`
and from `1` (`stockOwnLeast`, `stockOwnGreatest`, `exists_least_stockOwnFixedPoint`,
`exists_greatest_stockOwnFixedPoint`).
-/

namespace SafeAgents.StockChain.OwnFixedPoint.Order

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open Filter
open scoped Topology

variable {γh ζ γr η β : ℝ}

/-- The own-reference map takes values strictly between `0` and `1`. -/
theorem stockOwnNext_pos (x : ℝ) :
    0 < stockOwnNext γh ζ γr η β x := by
  unfold stockOwnNext
  positivity

/-- The own-reference map takes values strictly below `1`. -/
theorem stockOwnNext_lt_one (x : ℝ) :
    stockOwnNext γh ζ γr η β x < 1 := by
  unfold stockOwnNext
  rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos (stockPowerScore β (stockOwnRef γh ζ γr η x) (stockUseAfter γr))]

/-- The own-reference map iterated from the lower end `1/2`. -/
noncomputable def stockOwnIterHalf (γh ζ γr η β : ℝ) : ℕ → ℝ
  | 0 => 1 / 2
  | n + 1 => stockOwnNext γh ζ γr η β (stockOwnIterHalf γh ζ γr η β n)

/-- The own-reference map iterated from the upper end `1`. -/
noncomputable def stockOwnIterOne (γh ζ γr η β : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => stockOwnNext γh ζ γr η β (stockOwnIterOne γh ζ γr η β n)

@[simp] theorem stockOwnIterHalf_zero : stockOwnIterHalf γh ζ γr η β 0 = 1 / 2 := rfl

@[simp] theorem stockOwnIterHalf_succ (n : ℕ) :
    stockOwnIterHalf γh ζ γr η β (n + 1) =
      stockOwnNext γh ζ γr η β (stockOwnIterHalf γh ζ γr η β n) := rfl

@[simp] theorem stockOwnIterOne_zero : stockOwnIterOne γh ζ γr η β 0 = 1 := rfl

@[simp] theorem stockOwnIterOne_succ (n : ℕ) :
    stockOwnIterOne γh ζ γr η β (n + 1) =
      stockOwnNext γh ζ γr η β (stockOwnIterOne γh ζ γr η β n) := rfl

/-- Every iterate from `1/2` stays in `[1/2, 1)`. -/
theorem stockOwnIterHalf_mem (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    1 / 2 ≤ stockOwnIterHalf γh ζ γr η β n ∧ stockOwnIterHalf γh ζ γr η β n < 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [stockOwnIterHalf_succ]
      exact ⟨stockOwnNext_ge_half hβ (stockHoldAfter_gt_stockUseAfter hγh hθ hγr).le _,
        stockOwnNext_lt_one _⟩

/-- Every iterate from `1` stays in `[1/2, 1]`. -/
theorem stockOwnIterOne_mem (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    1 / 2 ≤ stockOwnIterOne γh ζ γr η β n ∧ stockOwnIterOne γh ζ γr η β n ≤ 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [stockOwnIterOne_succ]
      exact ⟨stockOwnNext_ge_half hβ (stockHoldAfter_gt_stockUseAfter hγh hθ hγr).le _,
        (stockOwnNext_lt_one _).le⟩

/-- The iteration from `1/2` is nondecreasing. -/
theorem stockOwnIterHalf_monotone (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β : ℝ} (hβ : 0 ≤ β) : Monotone (stockOwnIterHalf γh ζ γr η β) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero =>
      rw [stockOwnIterHalf_zero, stockOwnIterHalf_succ, stockOwnIterHalf_zero]
      exact stockOwnNext_ge_half hβ (stockHoldAfter_gt_stockUseAfter hγh hθ hγr).le _
  | succ n ih =>
      rw [stockOwnIterHalf_succ, stockOwnIterHalf_succ]
      exact stockOwnNext_monotoneOn_unit hγh hθ hγr hβ
        ⟨by linarith [(stockOwnIterHalf_mem hγh hθ hγr hβ n).1],
          (stockOwnIterHalf_mem hγh hθ hγr hβ n).2.le⟩
        ⟨by linarith [(stockOwnIterHalf_mem hγh hθ hγr hβ (n + 1)).1],
          (stockOwnIterHalf_mem hγh hθ hγr hβ (n + 1)).2.le⟩
        ih

/-- The iteration from `1` is nonincreasing. -/
theorem stockOwnIterOne_antitone (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β : ℝ} (hβ : 0 ≤ β) : Antitone (stockOwnIterOne γh ζ γr η β) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n with
  | zero =>
      rw [stockOwnIterOne_zero, stockOwnIterOne_succ, stockOwnIterOne_zero]
      exact (stockOwnNext_lt_one _).le
  | succ n ih =>
      rw [stockOwnIterOne_succ, stockOwnIterOne_succ]
      exact stockOwnNext_monotoneOn_unit hγh hθ hγr hβ
        ⟨by linarith [(stockOwnIterOne_mem hγh hθ hγr hβ (n + 1)).1],
          (stockOwnIterOne_mem hγh hθ hγr hβ (n + 1)).2⟩
        ⟨by linarith [(stockOwnIterOne_mem hγh hθ hγr hβ n).1],
          (stockOwnIterOne_mem hγh hθ hγr hβ n).2⟩
        ih

/-- Every iterate from `1/2` is at most any fixed point. -/
theorem stockOwnIterHalf_le_of_fixedPoint (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β : ℝ} (hβ : 0 ≤ β) {y : ℝ} (hy : stockOwnFixedPoint γh ζ γr η β y) (n : ℕ) :
    stockOwnIterHalf γh ζ γr η β n ≤ y := by
  induction n with
  | zero =>
      rw [stockOwnIterHalf_zero]
      exact stockOwnFixedPoint_ge_half hγh hθ hγr hβ hy
  | succ n ih =>
      rw [stockOwnIterHalf_succ]
      calc stockOwnNext γh ζ γr η β (stockOwnIterHalf γh ζ γr η β n)
          ≤ stockOwnNext γh ζ γr η β y := by
            apply stockOwnNext_monotoneOn_unit hγh hθ hγr hβ
            · exact ⟨by linarith [(stockOwnIterHalf_mem hγh hθ hγr hβ n).1],
                (stockOwnIterHalf_mem hγh hθ hγr hβ n).2.le⟩
            · exact ⟨(stockOwnFixedPoint_bounds hy).1.le, (stockOwnFixedPoint_bounds hy).2.le⟩
            · exact ih
        _ = y := hy.symm

/-- Every fixed point is at most every iterate from `1`. -/
theorem le_stockOwnIterOne_of_fixedPoint (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β : ℝ} (hβ : 0 ≤ β) {y : ℝ} (hy : stockOwnFixedPoint γh ζ γr η β y) (n : ℕ) :
    y ≤ stockOwnIterOne γh ζ γr η β n := by
  induction n with
  | zero => exact (stockOwnFixedPoint_bounds hy).2.le
  | succ n ih =>
      rw [stockOwnIterOne_succ]
      calc y = stockOwnNext γh ζ γr η β y := hy
        _ ≤ stockOwnNext γh ζ γr η β (stockOwnIterOne γh ζ γr η β n) := by
            apply stockOwnNext_monotoneOn_unit hγh hθ hγr hβ
            · exact ⟨(stockOwnFixedPoint_bounds hy).1.le, (stockOwnFixedPoint_bounds hy).2.le⟩
            · exact ⟨by linarith [(stockOwnIterOne_mem hγh hθ hγr hβ n).1],
                (stockOwnIterOne_mem hγh hθ hγr hβ n).2⟩
            · exact ih

/-- The least fixed point of the own-reference map. -/
noncomputable def stockOwnLeast (γh ζ γr η β : ℝ) : ℝ :=
  ⨆ n, stockOwnIterHalf γh ζ γr η β n

/-- The greatest fixed point of the own-reference map. -/
noncomputable def stockOwnGreatest (γh ζ γr η β : ℝ) : ℝ :=
  ⨅ n, stockOwnIterOne γh ζ γr η β n

theorem stockOwnIterHalf_bddAbove (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β : ℝ} (hβ : 0 ≤ β) :
    BddAbove (Set.range (stockOwnIterHalf γh ζ γr η β)) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact (stockOwnIterHalf_mem hγh hθ hγr hβ n).2.le⟩

theorem stockOwnIterOne_bddBelow (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β : ℝ} (hβ : 0 ≤ β) :
    BddBelow (Set.range (stockOwnIterOne γh ζ γr η β)) :=
  ⟨1 / 2, by rintro _ ⟨n, rfl⟩; exact (stockOwnIterOne_mem hγh hθ hγr hβ n).1⟩

/-- The iteration from `1/2` tends to the least fixed point. -/
theorem stockOwnIterHalf_tendsto (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (stockOwnIterHalf γh ζ γr η β) atTop (𝓝 (stockOwnLeast γh ζ γr η β)) :=
  tendsto_atTop_ciSup (stockOwnIterHalf_monotone hγh hθ hγr hβ)
    (stockOwnIterHalf_bddAbove hγh hθ hγr hβ)

/-- The iteration from `1` tends to the greatest fixed point. -/
theorem stockOwnIterOne_tendsto (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (stockOwnIterOne γh ζ γr η β) atTop (𝓝 (stockOwnGreatest γh ζ γr η β)) :=
  tendsto_atTop_ciInf (stockOwnIterOne_antitone hγh hθ hγr hβ)
    (stockOwnIterOne_bddBelow hγh hθ hγr hβ)

/-- The least fixed point lies in `[1/2, 1]`. -/
theorem stockOwnLeast_mem (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β : ℝ} (hβ : 0 ≤ β) :
    1 / 2 ≤ stockOwnLeast γh ζ γr η β ∧ stockOwnLeast γh ζ γr η β ≤ 1 := by
  refine ⟨?_, ciSup_le (fun n => (stockOwnIterHalf_mem hγh hθ hγr hβ n).2.le)⟩
  rw [stockOwnLeast, ← stockOwnIterHalf_zero (γh := γh) (ζ := ζ) (γr := γr) (η := η) (β := β)]
  exact le_ciSup (stockOwnIterHalf_bddAbove hγh hθ hγr hβ) 0

/-- The greatest fixed point lies in `[1/2, 1]`. -/
theorem stockOwnGreatest_mem (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β : ℝ} (hβ : 0 ≤ β) :
    1 / 2 ≤ stockOwnGreatest γh ζ γr η β ∧ stockOwnGreatest γh ζ γr η β ≤ 1 := by
  refine ⟨le_ciInf (fun n => (stockOwnIterOne_mem hγh hθ hγr hβ n).1), ?_⟩
  rw [stockOwnGreatest, ← stockOwnIterOne_zero (γh := γh) (ζ := ζ) (γr := γr) (η := η) (β := β)]
  exact ciInf_le (stockOwnIterOne_bddBelow hγh hθ hγr hβ) 0

/-- The least fixed point of the own-reference map is a fixed point. -/
theorem stockOwnLeast_fixedPoint (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β : ℝ} (hβ : 0 ≤ β) :
    stockOwnFixedPoint γh ζ γr η β (stockOwnLeast γh ζ γr η β) := by
  have ht := stockOwnIterHalf_tendsto hγh hθ hγr hβ
  have hmem := stockOwnLeast_mem hγh hθ hγr hβ
  have hcont : ContinuousAt (stockOwnNext γh ζ γr η β) (stockOwnLeast γh ζ γr η β) :=
    continuousAt_stockOwnNext (stockOwnLoss_pos_of_mem_Icc hγh.le hγr ⟨by linarith [hmem.1], hmem.2⟩).ne'
  have h1 := hcont.tendsto.comp ht
  have h2 : Tendsto (fun n => stockOwnNext γh ζ γr η β (stockOwnIterHalf γh ζ γr η β n))
      atTop (𝓝 (stockOwnLeast γh ζ γr η β)) := by
    have h3 := ht.comp (tendsto_add_atTop_nat 1)
    exact h3.congr (fun n => stockOwnIterHalf_succ n)
  exact (tendsto_nhds_unique h1 h2).symm

/-- The greatest fixed point of the own-reference map is a fixed point. -/
theorem stockOwnGreatest_fixedPoint (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β : ℝ} (hβ : 0 ≤ β) :
    stockOwnFixedPoint γh ζ γr η β (stockOwnGreatest γh ζ γr η β) := by
  have ht := stockOwnIterOne_tendsto hγh hθ hγr hβ
  have hmem := stockOwnGreatest_mem hγh hθ hγr hβ
  have hcont : ContinuousAt (stockOwnNext γh ζ γr η β) (stockOwnGreatest γh ζ γr η β) :=
    continuousAt_stockOwnNext (stockOwnLoss_pos_of_mem_Icc hγh.le hγr ⟨by linarith [hmem.1], hmem.2⟩).ne'
  have h1 := hcont.tendsto.comp ht
  have h2 : Tendsto (fun n => stockOwnNext γh ζ γr η β (stockOwnIterOne γh ζ γr η β n))
      atTop (𝓝 (stockOwnGreatest γh ζ γr η β)) := by
    have h3 := ht.comp (tendsto_add_atTop_nat 1)
    exact h3.congr (fun n => stockOwnIterOne_succ n)
  exact (tendsto_nhds_unique h1 h2).symm

/-- The least fixed point is below every fixed point. -/
theorem stockOwnLeast_le_of_fixedPoint (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β : ℝ} (hβ : 0 ≤ β) {y : ℝ} (hy : stockOwnFixedPoint γh ζ γr η β y) :
    stockOwnLeast γh ζ γr η β ≤ y :=
  ciSup_le (fun n => stockOwnIterHalf_le_of_fixedPoint hγh hθ hγr hβ hy n)

/-- Every fixed point is below the greatest fixed point. -/
theorem le_stockOwnGreatest_of_fixedPoint (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β : ℝ} (hβ : 0 ≤ β) {y : ℝ} (hy : stockOwnFixedPoint γh ζ γr η β y) :
    y ≤ stockOwnGreatest γh ζ γr η β :=
  le_ciInf (fun n => le_stockOwnIterOne_of_fixedPoint hγh hθ hγr hβ hy n)

/-- **There is a least own-reference fixed point** on the stock: it is the limit of the map
iterated from `1/2`. -/
theorem exists_least_stockOwnFixedPoint (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β : ℝ} (hβ : 0 ≤ β) :
    ∃ L : ℝ, stockOwnFixedPoint γh ζ γr η β L ∧
      ∀ y : ℝ, stockOwnFixedPoint γh ζ γr η β y → L ≤ y :=
  ⟨stockOwnLeast γh ζ γr η β, stockOwnLeast_fixedPoint hγh hθ hγr hβ,
    fun _ hy => stockOwnLeast_le_of_fixedPoint hγh hθ hγr hβ hy⟩

/-- **There is a greatest own-reference fixed point** on the stock: it is the limit of the map
iterated from `1`. -/
theorem exists_greatest_stockOwnFixedPoint (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β : ℝ} (hβ : 0 ≤ β) :
    ∃ G : ℝ, stockOwnFixedPoint γh ζ γr η β G ∧
      ∀ y : ℝ, stockOwnFixedPoint γh ζ γr η β y → y ≤ G :=
  ⟨stockOwnGreatest γh ζ γr η β, stockOwnGreatest_fixedPoint hγh hθ hγr hβ,
    fun _ hy => le_stockOwnGreatest_of_fixedPoint hγh hθ hγr hβ hy⟩

/-- **The own-reference fixed point is unique exactly when the two extreme fixed points
coincide.** -/
theorem stockOwnFixedPoint_unique_iff (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β : ℝ} (hβ : 0 ≤ β) :
    (∀ x y : ℝ, stockOwnFixedPoint γh ζ γr η β x → stockOwnFixedPoint γh ζ γr η β y → x = y) ↔
      stockOwnLeast γh ζ γr η β = stockOwnGreatest γh ζ γr η β := by
  constructor
  · intro huniq
    exact huniq _ _ (stockOwnLeast_fixedPoint hγh hθ hγr hβ)
      (stockOwnGreatest_fixedPoint hγh hθ hγr hβ)
  · intro heq x y hx hy
    refine le_antisymm ?_ ?_
    · calc x ≤ stockOwnGreatest γh ζ γr η β :=
            le_stockOwnGreatest_of_fixedPoint hγh hθ hγr hβ hx
        _ = stockOwnLeast γh ζ γr η β := heq.symm
        _ ≤ y := stockOwnLeast_le_of_fixedPoint hγh hθ hγr hβ hy
    · calc y ≤ stockOwnGreatest γh ζ γr η β :=
            le_stockOwnGreatest_of_fixedPoint hγh hθ hγr hβ hy
        _ = stockOwnLeast γh ζ γr η β := heq.symm
        _ ≤ x := stockOwnLeast_le_of_fixedPoint hγh hθ hγr hβ hx


/-! ## Comparative statics in the strength `β` -/

/-- The iteration from `1/2` is monotone in the strength `β ≥ 0`. -/
theorem stockOwnIterHalf_mono_beta (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) (n : ℕ) :
    stockOwnIterHalf γh ζ γr η β₁ n ≤ stockOwnIterHalf γh ζ γr η β₂ n := by
  have hβ₂ : 0 ≤ β₂ := le_trans hβ₁ hβ
  induction n with
  | zero => simp
  | succ n ih =>
      rw [stockOwnIterHalf_succ, stockOwnIterHalf_succ]
      calc stockOwnNext γh ζ γr η β₁ (stockOwnIterHalf γh ζ γr η β₁ n)
          ≤ stockOwnNext γh ζ γr η β₂ (stockOwnIterHalf γh ζ γr η β₁ n) :=
            stockOwnNext_monotone_beta_stock hγh hθ hγr _ hβ
        _ ≤ stockOwnNext γh ζ γr η β₂ (stockOwnIterHalf γh ζ γr η β₂ n) := by
            apply stockOwnNext_monotoneOn_unit hγh hθ hγr hβ₂
            · exact ⟨by linarith [(stockOwnIterHalf_mem hγh hθ hγr hβ₁ n).1],
                (stockOwnIterHalf_mem hγh hθ hγr hβ₁ n).2.le⟩
            · exact ⟨by linarith [(stockOwnIterHalf_mem hγh hθ hγr hβ₂ n).1],
                (stockOwnIterHalf_mem hγh hθ hγr hβ₂ n).2.le⟩
            · exact ih

/-- The iteration from `1` is monotone in the strength `β ≥ 0`. -/
theorem stockOwnIterOne_mono_beta (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) (n : ℕ) :
    stockOwnIterOne γh ζ γr η β₁ n ≤ stockOwnIterOne γh ζ γr η β₂ n := by
  have hβ₂ : 0 ≤ β₂ := le_trans hβ₁ hβ
  induction n with
  | zero => simp
  | succ n ih =>
      rw [stockOwnIterOne_succ, stockOwnIterOne_succ]
      calc stockOwnNext γh ζ γr η β₁ (stockOwnIterOne γh ζ γr η β₁ n)
          ≤ stockOwnNext γh ζ γr η β₂ (stockOwnIterOne γh ζ γr η β₁ n) :=
            stockOwnNext_monotone_beta_stock hγh hθ hγr _ hβ
        _ ≤ stockOwnNext γh ζ γr η β₂ (stockOwnIterOne γh ζ γr η β₂ n) := by
            apply stockOwnNext_monotoneOn_unit hγh hθ hγr hβ₂
            · exact ⟨by linarith [(stockOwnIterOne_mem hγh hθ hγr hβ₁ n).1],
                (stockOwnIterOne_mem hγh hθ hγr hβ₁ n).2⟩
            · exact ⟨by linarith [(stockOwnIterOne_mem hγh hθ hγr hβ₂ n).1],
                (stockOwnIterOne_mem hγh hθ hγr hβ₂ n).2⟩
            · exact ih

/-- **The least own-reference fixed point is nondecreasing in the strength.** -/
theorem stockOwnLeast_mono_beta (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) :
    stockOwnLeast γh ζ γr η β₁ ≤ stockOwnLeast γh ζ γr η β₂ :=
  ciSup_le (fun n => le_trans (stockOwnIterHalf_mono_beta hγh hθ hγr hβ₁ hβ n)
    (le_ciSup (stockOwnIterHalf_bddAbove hγh hθ hγr (le_trans hβ₁ hβ)) n))

/-- **The greatest own-reference fixed point is nondecreasing in the strength.** -/
theorem stockOwnGreatest_mono_beta (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) :
    stockOwnGreatest γh ζ γr η β₁ ≤ stockOwnGreatest γh ζ γr η β₂ :=
  le_ciInf (fun n => le_trans
    (ciInf_le (stockOwnIterOne_bddBelow hγh hθ hγr hβ₁) n)
    (stockOwnIterOne_mono_beta hγh hθ hγr hβ₁ hβ n))


/-! ## Orbits from an arbitrary starting point in `[1/2, 1]` -/

/-- The own-reference map iterated from an arbitrary starting value `x₀`. -/
noncomputable def stockOwnIterFrom (γh ζ γr η β x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 => stockOwnNext γh ζ γr η β (stockOwnIterFrom γh ζ γr η β x₀ n)

@[simp] theorem stockOwnIterFrom_zero (γh ζ γr η β x₀ : ℝ) :
    stockOwnIterFrom γh ζ γr η β x₀ 0 = x₀ := rfl

@[simp] theorem stockOwnIterFrom_succ (γh ζ γr η β x₀ : ℝ) (n : ℕ) :
    stockOwnIterFrom γh ζ γr η β x₀ (n + 1) =
      stockOwnNext γh ζ γr η β (stockOwnIterFrom γh ζ γr η β x₀ n) := rfl

/-- Every orbit from `[1/2, 1]` stays in `[1/2, 1]`. -/
theorem stockOwnIterFrom_mem (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β x₀ : ℝ} (hβ : 0 ≤ β) (hx0 : 1 / 2 ≤ x₀) (hx1 : x₀ ≤ 1) (n : ℕ) :
    1 / 2 ≤ stockOwnIterFrom γh ζ γr η β x₀ n ∧ stockOwnIterFrom γh ζ γr η β x₀ n ≤ 1 := by
  induction n with
  | zero => exact ⟨hx0, hx1⟩
  | succ n ih =>
      rw [stockOwnIterFrom_succ]
      exact ⟨stockOwnNext_ge_half hβ (stockHoldAfter_gt_stockUseAfter hγh hθ hγr).le _,
        (stockOwnNext_lt_one _).le⟩

/-- An orbit that starts weakly below its image is nondecreasing. -/
theorem stockOwnIterFrom_monotone (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β x₀ : ℝ} (hβ : 0 ≤ β) (hx0 : 1 / 2 ≤ x₀) (hx1 : x₀ ≤ 1)
    (hle : x₀ ≤ stockOwnNext γh ζ γr η β x₀) :
    Monotone (stockOwnIterFrom γh ζ γr η β x₀) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact hle
  | succ n ih =>
      rw [stockOwnIterFrom_succ]
      exact stockOwnNext_monotoneOn_unit hγh hθ hγr hβ
        ⟨by linarith [(stockOwnIterFrom_mem hγh hθ hγr hβ hx0 hx1 n).1],
          (stockOwnIterFrom_mem hγh hθ hγr hβ hx0 hx1 n).2⟩
        ⟨by linarith [(stockOwnIterFrom_mem hγh hθ hγr hβ hx0 hx1 (n + 1)).1],
          (stockOwnIterFrom_mem hγh hθ hγr hβ hx0 hx1 (n + 1)).2⟩
        ih

/-- An orbit that starts weakly above its image is nonincreasing. -/
theorem stockOwnIterFrom_antitone (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β x₀ : ℝ} (hβ : 0 ≤ β) (hx0 : 1 / 2 ≤ x₀) (hx1 : x₀ ≤ 1)
    (hle : stockOwnNext γh ζ γr η β x₀ ≤ x₀) :
    Antitone (stockOwnIterFrom γh ζ γr η β x₀) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n with
  | zero => exact hle
  | succ n ih =>
      rw [stockOwnIterFrom_succ]
      rw [show stockOwnIterFrom γh ζ γr η β x₀ (n + 1) =
        stockOwnNext γh ζ γr η β (stockOwnIterFrom γh ζ γr η β x₀ n) from rfl]
      exact stockOwnNext_monotoneOn_unit hγh hθ hγr hβ
        ⟨by linarith [(stockOwnIterFrom_mem hγh hθ hγr hβ hx0 hx1 (n + 1)).1],
          (stockOwnIterFrom_mem hγh hθ hγr hβ hx0 hx1 (n + 1)).2⟩
        ⟨by linarith [(stockOwnIterFrom_mem hγh hθ hγr hβ hx0 hx1 n).1],
          (stockOwnIterFrom_mem hγh hθ hγr hβ hx0 hx1 n).2⟩
        ih

/-- **A nondecreasing orbit from `[1/2, 1]` converges to a fixed point** between the least and
the greatest fixed point. -/
theorem stockOwnIterFrom_tendsto_of_le (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β x₀ : ℝ} (hβ : 0 ≤ β) (hx0 : 1 / 2 ≤ x₀) (hx1 : x₀ ≤ 1)
    (hle : x₀ ≤ stockOwnNext γh ζ γr η β x₀) :
    ∃ L : ℝ, stockOwnFixedPoint γh ζ γr η β L ∧
      Tendsto (stockOwnIterFrom γh ζ γr η β x₀) atTop (𝓝 L) ∧
      stockOwnLeast γh ζ γr η β ≤ L ∧ L ≤ stockOwnGreatest γh ζ γr η β := by
  set u := stockOwnIterFrom γh ζ γr η β x₀ with hu
  have hmono : Monotone u := stockOwnIterFrom_monotone hγh hθ hγr hβ hx0 hx1 hle
  have hbdd : BddAbove (Set.range u) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (stockOwnIterFrom_mem hγh hθ hγr hβ hx0 hx1 n).2⟩
  have ht : Tendsto u atTop (𝓝 (⨆ n, u n)) := tendsto_atTop_ciSup hmono hbdd
  have hLhalf : (1 : ℝ) / 2 ≤ ⨆ n, u n := by
    have h0 : u 0 ≤ ⨆ n, u n := le_ciSup hbdd 0
    rw [hu, stockOwnIterFrom_zero] at h0
    linarith
  have hLone : (⨆ n, u n) ≤ 1 :=
    ciSup_le (fun n => (stockOwnIterFrom_mem hγh hθ hγr hβ hx0 hx1 n).2)
  have hcont : ContinuousAt (stockOwnNext γh ζ γr η β) (⨆ n, u n) :=
    continuousAt_stockOwnNext (stockOwnLoss_pos_of_mem_Icc hγh.le hγr ⟨by linarith, hLone⟩).ne'
  have h1 : Tendsto (fun n => stockOwnNext γh ζ γr η β (u n)) atTop
      (𝓝 (stockOwnNext γh ζ γr η β (⨆ n, u n))) := hcont.tendsto.comp ht
  have h2 : Tendsto (fun n => stockOwnNext γh ζ γr η β (u n)) atTop (𝓝 (⨆ n, u n)) := by
    have h3 := ht.comp (tendsto_add_atTop_nat 1)
    exact h3.congr (fun n => stockOwnIterFrom_succ γh ζ γr η β x₀ n)
  have hfix : stockOwnFixedPoint γh ζ γr η β (⨆ n, u n) :=
    (tendsto_nhds_unique h1 h2).symm
  exact ⟨⨆ n, u n, hfix, ht, stockOwnLeast_le_of_fixedPoint hγh hθ hγr hβ hfix,
    le_stockOwnGreatest_of_fixedPoint hγh hθ hγr hβ hfix⟩

/-- **A nonincreasing orbit from `[1/2, 1]` converges to a fixed point** between the least and
the greatest fixed point. -/
theorem stockOwnIterFrom_tendsto_of_ge (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β x₀ : ℝ} (hβ : 0 ≤ β) (hx0 : 1 / 2 ≤ x₀) (hx1 : x₀ ≤ 1)
    (hle : stockOwnNext γh ζ γr η β x₀ ≤ x₀) :
    ∃ L : ℝ, stockOwnFixedPoint γh ζ γr η β L ∧
      Tendsto (stockOwnIterFrom γh ζ γr η β x₀) atTop (𝓝 L) ∧
      stockOwnLeast γh ζ γr η β ≤ L ∧ L ≤ stockOwnGreatest γh ζ γr η β := by
  set u := stockOwnIterFrom γh ζ γr η β x₀ with hu
  have hanti : Antitone u := stockOwnIterFrom_antitone hγh hθ hγr hβ hx0 hx1 hle
  have hbdd : BddBelow (Set.range u) :=
    ⟨1 / 2, by rintro _ ⟨n, rfl⟩; exact (stockOwnIterFrom_mem hγh hθ hγr hβ hx0 hx1 n).1⟩
  have ht : Tendsto u atTop (𝓝 (⨅ n, u n)) := tendsto_atTop_ciInf hanti hbdd
  have hLhalf : (1 : ℝ) / 2 ≤ ⨅ n, u n :=
    le_ciInf (fun n => (stockOwnIterFrom_mem hγh hθ hγr hβ hx0 hx1 n).1)
  have hLone : (⨅ n, u n) ≤ 1 := by
    have h0 : (⨅ n, u n) ≤ u 0 := ciInf_le hbdd 0
    rw [hu, stockOwnIterFrom_zero] at h0
    linarith
  have hcont : ContinuousAt (stockOwnNext γh ζ γr η β) (⨅ n, u n) :=
    continuousAt_stockOwnNext (stockOwnLoss_pos_of_mem_Icc hγh.le hγr ⟨by linarith, hLone⟩).ne'
  have h1 : Tendsto (fun n => stockOwnNext γh ζ γr η β (u n)) atTop
      (𝓝 (stockOwnNext γh ζ γr η β (⨅ n, u n))) := hcont.tendsto.comp ht
  have h2 : Tendsto (fun n => stockOwnNext γh ζ γr η β (u n)) atTop (𝓝 (⨅ n, u n)) := by
    have h3 := ht.comp (tendsto_add_atTop_nat 1)
    exact h3.congr (fun n => stockOwnIterFrom_succ γh ζ γr η β x₀ n)
  have hfix : stockOwnFixedPoint γh ζ γr η β (⨅ n, u n) :=
    (tendsto_nhds_unique h1 h2).symm
  exact ⟨⨅ n, u n, hfix, ht, stockOwnLeast_le_of_fixedPoint hγh hθ hγr hβ hfix,
    le_stockOwnGreatest_of_fixedPoint hγh hθ hγr hβ hfix⟩

/-- **Every orbit of the own-reference map started in `[1/2, 1]` converges to a fixed point**
between the least and the greatest fixed point. -/
theorem exists_stockOwnIterFrom_tendsto (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β x₀ : ℝ} (hβ : 0 ≤ β) (hx0 : 1 / 2 ≤ x₀) (hx1 : x₀ ≤ 1) :
    ∃ L : ℝ, stockOwnFixedPoint γh ζ γr η β L ∧
      Tendsto (stockOwnIterFrom γh ζ γr η β x₀) atTop (𝓝 L) ∧
      stockOwnLeast γh ζ γr η β ≤ L ∧ L ≤ stockOwnGreatest γh ζ γr η β := by
  rcases le_total x₀ (stockOwnNext γh ζ γr η β x₀) with h | h
  · exact stockOwnIterFrom_tendsto_of_le hγh hθ hγr hβ hx0 hx1 h
  · exact stockOwnIterFrom_tendsto_of_ge hγh hθ hγr hβ hx0 hx1 h

end SafeAgents.StockChain.OwnFixedPoint.Order

import Trial.Power.Axioms.TwoRatesStockOwnGammaR

/-!
# Explicit endpoints in the remaining stock parameters

The pure-hold degeneracy inequality can be bounded using only
`1 - A ^ (-θ) ≤ θ * (A - 1)`.  This gives explicit small-`γh`, small-`η`
and large-`ζ` regimes in which `1/2` is the unique own-reference fixed point.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ParameterEndpoints

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.GammaRHomotopy
open Filter Set
open scoped Topology

variable {γh ζ γr η β x : ℝ}

/-- For `A ≥ 1` and `θ ≥ 0`, the negative power satisfies the linear bound
`1 - A ^ (-θ) ≤ θ * (A - 1)`. -/
theorem one_sub_rpow_neg_le_mul_sub_one {A θ : ℝ} (hA : 1 ≤ A) (hθ : 0 ≤ θ) :
    1 - A ^ (-θ) ≤ θ * (A - 1) := by
  have hA0 : 0 < A := by linarith
  have hlog : θ * Real.log A ≤ θ * (A - 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hA0) hθ
  have hexp : 1 - θ * (A - 1) ≤ A ^ (-θ) := by
    calc
      1 - θ * (A - 1) = (-(θ * (A - 1))) + 1 := by ring
      _ ≤ Real.exp (-(θ * (A - 1))) := Real.add_one_le_exp _
      _ ≤ Real.exp (-(θ * Real.log A)) := Real.exp_le_exp.mpr (neg_le_neg hlog)
      _ = Real.exp (Real.log A * (-θ)) := by congr 1; ring
      _ = A ^ (-θ) := (Real.rpow_def_of_pos hA0 (-θ)).symm
  linarith

/-- The exact pure-hold loss gap underlying the degeneracy criterion. -/
theorem stockHoldLoss_sub_useTailLoss_eq (γh ζ γr η : ℝ) :
    stockHoldLoss γh ζ γr η - stockUseTailLoss γr =
      γr ^ 2 * (2 : ℝ) ^ (-(η / ζ)) -
        (1 + γr) * (1 - (stockStartCount γh ζ) ^ (-(η / ζ))) := by
  simp only [stockHoldLoss, stockHoldTailLoss, stockUseTailLoss]
  ring

/-- An explicit power bound ensuring that the pure-hold loss is at least the
use continuation loss. -/
theorem stockUseTailLoss_le_stockHoldLoss_of_power_bound
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) (hθ : 0 ≤ η / ζ)
    (hbound : (1 + γr) * (η / ζ) * γh ^ ζ ≤
      γr ^ 2 * (2 : ℝ) ^ (-(η / ζ))) :
    stockUseTailLoss γr ≤ stockHoldLoss γh ζ γr η := by
  have hpow : 0 ≤ γh ^ ζ := Real.rpow_nonneg hγh ζ
  have hA : 1 ≤ stockStartCount γh ζ := by
    unfold stockStartCount
    linarith
  have hsub := one_sub_rpow_neg_le_mul_sub_one hA hθ
  have hAsub : stockStartCount γh ζ - 1 = γh ^ ζ := by
    unfold stockStartCount
    ring
  rw [hAsub] at hsub
  have hcoef : 0 ≤ 1 + γr := by linarith
  have hbound' : (1 + γr) * (1 - (stockStartCount γh ζ) ^ (-(η / ζ))) ≤
      γr ^ 2 * (2 : ℝ) ^ (-(η / ζ)) := by
    calc
      (1 + γr) * (1 - (stockStartCount γh ζ) ^ (-(η / ζ))) ≤
          (1 + γr) * ((η / ζ) * γh ^ ζ) :=
        mul_le_mul_of_nonneg_left hsub hcoef
      _ = (1 + γr) * (η / ζ) * γh ^ ζ := by ring
      _ ≤ γr ^ 2 * (2 : ℝ) ^ (-(η / ζ)) := hbound
  have hid := stockHoldLoss_sub_useTailLoss_eq γh ζ γr η
  linarith

/-- The power bound implies the degenerate reference inequality `r(1) ≤ ℓu`. -/
theorem stockOwnRef_one_le_useAfter_of_power_bound
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) (hθ : 0 ≤ η / ζ)
    (hbound : (1 + γr) * (η / ζ) * γh ^ ζ ≤
      γr ^ 2 * (2 : ℝ) ^ (-(η / ζ))) :
    stockOwnRef γh ζ γr η 1 ≤ stockUseAfter γr :=
  stockOwnRef_one_le_useAfter_of_loss_ge hγh hγr
    (stockUseTailLoss_le_stockHoldLoss_of_power_bound hγh hγr hθ hbound)

/-- **Explicit sufficient threshold for uniqueness.**  Under the displayed
power bound, `1/2` is the only fixed point, for every real strength. -/
theorem stockOwnFixedPoint_iff_half_of_power_bound
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hbound : (1 + γr) * (η / ζ) * γh ^ ζ ≤
      γr ^ 2 * (2 : ℝ) ^ (-(η / ζ))) (β x : ℝ) :
    stockOwnFixedPoint γh ζ γr η β x ↔ x = 1 / 2 :=
  stockOwnFixedPoint_iff_half_of_ref_one_le hγh hθ hγr
    (stockOwnRef_one_le_useAfter_of_power_bound hγh.le hγr.le hθ.le hbound) β x

/-- Both extreme selections are `1/2` under the explicit power bound. -/
theorem stockOwnExtremes_eq_half_of_power_bound
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hbound : (1 + γr) * (η / ζ) * γh ^ ζ ≤
      γr ^ 2 * (2 : ℝ) ^ (-(η / ζ))) {β : ℝ} (hβ : 0 ≤ β) :
    stockOwnLeast γh ζ γr η β = 1 / 2 ∧
      stockOwnGreatest γh ζ γr η β = 1 / 2 := by
  have href := stockOwnRef_one_le_useAfter_of_power_bound hγh.le hγr.le hθ.le hbound
  exact ⟨stockOwnLeast_eq_half_of_ref_one_le hγh hθ hγr href hβ,
    stockOwnGreatest_eq_half_of_ref_one_le hγh hθ hγr href hβ⟩

/-- If a parameter choice makes `1/2` the unique fixed point at a nonnegative
strength, both extreme selections equal `1/2`. -/
theorem stockOwnExtremes_eq_half_of_unique_half
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) {β : ℝ} (hβ : 0 ≤ β)
    (hunique : ∀ y : ℝ, stockOwnFixedPoint γh ζ γr η β y ↔ y = 1 / 2) :
    stockOwnLeast γh ζ γr η β = 1 / 2 ∧
      stockOwnGreatest γh ζ γr η β = 1 / 2 := by
  exact ⟨(hunique _).1 (stockOwnLeast_fixedPoint hγh hθ hγr hβ),
    (hunique _).1 (stockOwnGreatest_fixedPoint hγh hθ hγr hβ)⟩

/-- When `0 ≤ θ ≤ 1`, the second negative power is at least `1/2`. -/
theorem half_le_two_rpow_neg_of_theta_le_one {θ : ℝ} (hθ1 : θ ≤ 1) :
    (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-θ) := by
  have h := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (y := -1) (z := -θ)
    (by norm_num) (by linarith)
  norm_num [Real.rpow_neg_one] at h
  exact h

/-- A small-`θ` version of the explicit degeneracy bound, using `2 ^ (-θ) ≥ 1/2`. -/
theorem stockOwnRef_one_le_useAfter_of_small_theta
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) (hθ0 : 0 ≤ η / ζ) (hθ1 : η / ζ ≤ 1)
    (hbound : (1 + γr) * (η / ζ) * γh ^ ζ ≤ γr ^ 2 / 2) :
    stockOwnRef γh ζ γr η 1 ≤ stockUseAfter γr := by
  apply stockOwnRef_one_le_useAfter_of_power_bound hγh hγr hθ0
  calc
    (1 + γr) * (η / ζ) * γh ^ ζ ≤ γr ^ 2 / 2 := hbound
    _ = γr ^ 2 * (1 / 2 : ℝ) := by ring
    _ ≤ γr ^ 2 * (2 : ℝ) ^ (-(η / ζ)) :=
      mul_le_mul_of_nonneg_left (half_le_two_rpow_neg_of_theta_le_one hθ1) (sq_nonneg γr)

/-- **Small-`θ` uniqueness threshold.** -/
theorem stockOwnFixedPoint_iff_half_of_small_theta
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) (hθ1 : η / ζ ≤ 1)
    (hbound : (1 + γr) * (η / ζ) * γh ^ ζ ≤ γr ^ 2 / 2) (β x : ℝ) :
    stockOwnFixedPoint γh ζ γr η β x ↔ x = 1 / 2 :=
  stockOwnFixedPoint_iff_half_of_ref_one_le hγh hθ hγr
    (stockOwnRef_one_le_useAfter_of_small_theta hγh.le hγr.le hθ.le hθ1 hbound) β x

/-- The general threshold is non-vacuous: at these rational parameters its
bound holds with equality, and the unique fixed point is `1/2` for every `β`. -/
theorem stockOwnFixedPoint_iff_half_of_quarter_example (β x : ℝ) :
    stockOwnFixedPoint (1 / 4) 1 1 1 β x ↔ x = 1 / 2 := by
  apply stockOwnFixedPoint_iff_half_of_power_bound (by norm_num) (by norm_num) (by norm_num)
  norm_num [Real.rpow_neg_one]

/-- The explicit positive γh threshold obtained by solving the power bound for
`γh ^ ζ` and taking the `ζ`-th root. -/
noncomputable def stockOwnSmallGammaHThreshold (ζ γr η : ℝ) : ℝ :=
  (γr ^ 2 * (2 : ℝ) ^ (-(η / ζ)) / ((1 + γr) * (η / ζ))) ^ (1 / ζ)

/-- The small-γh threshold is strictly positive in the regular parameter regime. -/
theorem stockOwnSmallGammaHThreshold_pos (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) :
    0 < stockOwnSmallGammaHThreshold ζ γr η := by
  unfold stockOwnSmallGammaHThreshold
  apply Real.rpow_pos_of_pos
  apply div_pos
  · exact mul_pos (pow_pos hγr 2) (Real.rpow_pos_of_pos (by norm_num) _)
  · exact mul_pos (by linarith) (div_pos hη hζ)

/-- Below the explicit γh threshold, the general power bound holds. -/
theorem stockOwnPowerBound_of_small_gammah
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr)
    (hle : γh ≤ stockOwnSmallGammaHThreshold ζ γr η) :
    (1 + γr) * (η / ζ) * γh ^ ζ ≤
      γr ^ 2 * (2 : ℝ) ^ (-(η / ζ)) := by
  have hθ : 0 < η / ζ := div_pos hη hζ
  let K : ℝ := γr ^ 2 * (2 : ℝ) ^ (-(η / ζ)) / ((1 + γr) * (η / ζ))
  have hK : 0 ≤ K := by
    dsimp [K]
    exact (div_pos (mul_pos (pow_pos hγr 2) (Real.rpow_pos_of_pos (by norm_num) _))
      (mul_pos (by linarith) hθ)).le
  have hle' : γh ≤ K ^ (1 / ζ) := by
    simpa [K, stockOwnSmallGammaHThreshold] using hle
  have hpow : γh ^ ζ ≤ K := by
    calc
      γh ^ ζ ≤ (K ^ (1 / ζ)) ^ ζ := Real.rpow_le_rpow hγh.le hle' hζ.le
      _ = K := by
        simpa [one_div] using (Real.rpow_inv_rpow (x := K) (y := ζ) hK hζ.ne')
  have hden : 0 < (1 + γr) * (η / ζ) := mul_pos (by linarith) hθ
  have hmul := mul_le_mul_of_nonneg_left hpow hden.le
  calc
    (1 + γr) * (η / ζ) * γh ^ ζ = ((1 + γr) * (η / ζ)) * γh ^ ζ := by ring
    _ ≤ ((1 + γr) * (η / ζ)) * K := hmul
    _ = γr ^ 2 * (2 : ℝ) ^ (-(η / ζ)) := by
      dsimp [K]
      field_simp [hden.ne']

/-- **Explicit small-γh endpoint.**  Below the positive threshold
`stockOwnSmallGammaHThreshold`, the unique fixed point is `1/2` for every strength. -/
theorem stockOwnFixedPoint_iff_half_of_small_gammah
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr)
    (hle : γh ≤ stockOwnSmallGammaHThreshold ζ γr η) (β x : ℝ) :
    stockOwnFixedPoint γh ζ γr η β x ↔ x = 1 / 2 :=
  stockOwnFixedPoint_iff_half_of_power_bound hγh (div_pos hη hζ) hγr
    (stockOwnPowerBound_of_small_gammah hγh hζ hη hγr hle) β x

/-- Both extreme branches are constant at `1/2` below the explicit γh threshold. -/
theorem stockOwnExtremes_eq_half_of_small_gammah
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr)
    (hle : γh ≤ stockOwnSmallGammaHThreshold ζ γr η) {β : ℝ} (hβ : 0 ≤ β) :
    stockOwnLeast γh ζ γr η β = 1 / 2 ∧
      stockOwnGreatest γh ζ γr η β = 1 / 2 :=
  stockOwnExtremes_eq_half_of_power_bound hγh (div_pos hη hζ) hγr
    (stockOwnPowerBound_of_small_gammah hγh hζ hη hγr hle) hβ

/-- There is a whole punctured neighbourhood of `γh = 0` on which the fixed
point is uniquely `1/2`; in particular both extreme branches tend to `1/2`
along positive γh tending to zero. -/
theorem exists_small_gammah_unique_half (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) :
    ∃ G : ℝ, 0 < G ∧ ∀ γh ∈ Set.Ioo 0 G, ∀ β x : ℝ,
      stockOwnFixedPoint γh ζ γr η β x ↔ x = 1 / 2 := by
  refine ⟨stockOwnSmallGammaHThreshold ζ γr η,
    stockOwnSmallGammaHThreshold_pos hζ hη hγr, ?_⟩
  intro γh hγh β x
  exact stockOwnFixedPoint_iff_half_of_small_gammah hγh.1 hζ hη hγr hγh.2.le β x

/-- **Explicit large-ζ endpoint for `0 < γh ≤ 1`.**  The two arithmetic
hypotheses say respectively `η / ζ ≤ 1` and
`(1 + γr) * (η / ζ) ≤ γr² / 2`. -/
theorem stockOwnFixedPoint_iff_half_of_large_zeta
    (hγh : 0 < γh) (hγh1 : γh ≤ 1) (hη : 0 < η) (hγr : 0 < γr)
    (hζ : 0 < ζ) (hζη : η ≤ ζ) (hbound : 2 * (1 + γr) * η ≤ γr ^ 2 * ζ)
    (β x : ℝ) :
    stockOwnFixedPoint γh ζ γr η β x ↔ x = 1 / 2 := by
  have hθ : 0 < η / ζ := div_pos hη hζ
  have hθ1 : η / ζ ≤ 1 := (div_le_one hζ).2 hζη
  have hpow : γh ^ ζ ≤ 1 := Real.rpow_le_one hγh.le hγh1 hζ.le
  have hcoef : 0 ≤ (1 + γr) * (η / ζ) := by positivity
  have hbound' : (1 + γr) * (η / ζ) * γh ^ ζ ≤ γr ^ 2 / 2 := by
    calc
      (1 + γr) * (η / ζ) * γh ^ ζ ≤ (1 + γr) * (η / ζ) * 1 :=
        mul_le_mul_of_nonneg_left hpow hcoef
      _ = (1 + γr) * (η / ζ) := by ring
      _ ≤ γr ^ 2 / 2 := by
        rw [show (1 + γr) * (η / ζ) = ((1 + γr) * η) / ζ by ring]
        apply (div_le_iff₀ hζ).2
        nlinarith [hbound]
  exact stockOwnFixedPoint_iff_half_of_small_theta hγh hθ hγr hθ1 hbound' β x

/-- For every fixed `0 < γh ≤ 1`, there is an explicit finite large-ζ
threshold after which `1/2` is the unique fixed point for every strength. -/
theorem exists_large_zeta_unique_half
    (hγh : 0 < γh) (hγh1 : γh ≤ 1) (hη : 0 < η) (hγr : 0 < γr) :
    ∃ Z : ℝ, 0 < Z ∧ ∀ ζ ≥ Z, ∀ β x : ℝ,
      stockOwnFixedPoint γh ζ γr η β x ↔ x = 1 / 2 := by
  refine ⟨max η (2 * (1 + γr) * η / γr ^ 2), ?_, ?_⟩
  · exact hη.trans_le (le_max_left _ _)
  · intro ζ hζ β x
    have hζη : η ≤ ζ := (le_max_left _ _).trans hζ
    have hζpos : 0 < ζ := hη.trans_le hζη
    have hdiv : 2 * (1 + γr) * η / γr ^ 2 ≤ ζ := (le_max_right _ _).trans hζ
    have hbound : 2 * (1 + γr) * η ≤ γr ^ 2 * ζ := by
      have h := (div_le_iff₀ (pow_pos hγr 2)).1 hdiv
      nlinarith [h]
    exact stockOwnFixedPoint_iff_half_of_large_zeta hγh hγh1 hη hγr hζpos hζη hbound β x

/-- **Explicit small-η endpoint.**  The arithmetic hypotheses are
`η ≤ ζ` and `2 * (1 + γr) * γh^ζ * η ≤ γr² * ζ`. -/
theorem stockOwnFixedPoint_iff_half_of_small_eta
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr)
    (hηζ : η ≤ ζ) (hbound : 2 * (1 + γr) * γh ^ ζ * η ≤ γr ^ 2 * ζ)
    (β x : ℝ) :
    stockOwnFixedPoint γh ζ γr η β x ↔ x = 1 / 2 := by
  have hθ : 0 < η / ζ := div_pos hη hζ
  have hθ1 : η / ζ ≤ 1 := (div_le_one hζ).2 hηζ
  have hbound' : (1 + γr) * (η / ζ) * γh ^ ζ ≤ γr ^ 2 / 2 := by
    rw [show (1 + γr) * (η / ζ) * γh ^ ζ =
      ((1 + γr) * η * γh ^ ζ) / ζ by ring]
    apply (div_le_iff₀ hζ).2
    nlinarith [hbound]
  exact stockOwnFixedPoint_iff_half_of_small_theta hγh hθ hγr hθ1 hbound' β x

/-- For every fixed positive `γh`, `ζ`, `γr`, there is a positive small-η
threshold below which `1/2` is the unique fixed point for every strength. -/
theorem exists_small_eta_unique_half (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 < γr) :
    ∃ E : ℝ, 0 < E ∧ ∀ η ∈ Set.Ioo 0 E, ∀ β x : ℝ,
      stockOwnFixedPoint γh ζ γr η β x ↔ x = 1 / 2 := by
  let C : ℝ := 2 * (1 + γr) * γh ^ ζ
  have hC : 0 < C := by
    dsimp [C]
    have hpow : 0 < γh ^ ζ := Real.rpow_pos_of_pos hγh ζ
    positivity
  refine ⟨min ζ (γr ^ 2 * ζ / C), lt_min hζ (div_pos (mul_pos (pow_pos hγr 2) hζ) hC), ?_⟩
  intro η hη β x
  have hηζ : η ≤ ζ := hη.2.le.trans (min_le_left _ _)
  have hηC : η ≤ γr ^ 2 * ζ / C := hη.2.le.trans (min_le_right _ _)
  have hbound : 2 * (1 + γr) * γh ^ ζ * η ≤ γr ^ 2 * ζ := by
    have h := (le_div_iff₀ hC).1 hηC
    dsimp [C] at h
    nlinarith [h]
  exact stockOwnFixedPoint_iff_half_of_small_eta hγh hζ hη.1 hγr hηζ hbound β x

/-- Both extreme branches tend to `1/2` as positive `γh` tends to zero. -/
theorem tendsto_stockOwnExtremes_small_gammah
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun γh : ℝ => stockOwnLeast γh ζ γr η β) (𝓝[>] 0) (𝓝 (1 / 2)) ∧
      Tendsto (fun γh : ℝ => stockOwnGreatest γh ζ γr η β) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  obtain ⟨G, hG, hunique⟩ := exists_small_gammah_unique_half hζ hη hγr
  have hlt : ∀ᶠ γh : ℝ in 𝓝[>] (0 : ℝ), γh < G :=
    nhdsWithin_le_nhds (Iio_mem_nhds hG)
  have hev : ∀ᶠ γh : ℝ in 𝓝[>] (0 : ℝ), γh ∈ Set.Ioo 0 G := by
    filter_upwards [self_mem_nhdsWithin, hlt] with γh hpos hlt'
    exact ⟨hpos, hlt'⟩
  have heq (γh : ℝ) (hγh : γh ∈ Set.Ioo 0 G) :
      stockOwnLeast γh ζ γr η β = 1 / 2 ∧
        stockOwnGreatest γh ζ γr η β = 1 / 2 :=
    stockOwnExtremes_eq_half_of_unique_half hγh.1 (div_pos hη hζ) hγr.le hβ
      (hunique γh hγh β)
  constructor
  · refine Filter.Tendsto.congr' (f₁ := fun _ : ℝ => (1 / 2 : ℝ)) ?_ tendsto_const_nhds
    filter_upwards [hev] with γh hγh
    exact (heq γh hγh).1.symm
  · refine Filter.Tendsto.congr' (f₁ := fun _ : ℝ => (1 / 2 : ℝ)) ?_ tendsto_const_nhds
    filter_upwards [hev] with γh hγh
    exact (heq γh hγh).2.symm

/-- Both extreme branches tend to `1/2` as positive `η` tends to zero. -/
theorem tendsto_stockOwnExtremes_small_eta
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 < γr) {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun η : ℝ => stockOwnLeast γh ζ γr η β) (𝓝[>] 0) (𝓝 (1 / 2)) ∧
      Tendsto (fun η : ℝ => stockOwnGreatest γh ζ γr η β) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  obtain ⟨E, hE, hunique⟩ := exists_small_eta_unique_half hγh hζ hγr
  have hlt : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), η < E :=
    nhdsWithin_le_nhds (Iio_mem_nhds hE)
  have hev : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), η ∈ Set.Ioo 0 E := by
    filter_upwards [self_mem_nhdsWithin, hlt] with η hpos hlt'
    exact ⟨hpos, hlt'⟩
  have heq (η : ℝ) (hη : η ∈ Set.Ioo 0 E) :
      stockOwnLeast γh ζ γr η β = 1 / 2 ∧
        stockOwnGreatest γh ζ γr η β = 1 / 2 :=
    stockOwnExtremes_eq_half_of_unique_half hγh (div_pos hη.1 hζ) hγr.le hβ
      (hunique η hη β)
  constructor
  · refine Filter.Tendsto.congr' (f₁ := fun _ : ℝ => (1 / 2 : ℝ)) ?_ tendsto_const_nhds
    filter_upwards [hev] with η hη
    exact (heq η hη).1.symm
  · refine Filter.Tendsto.congr' (f₁ := fun _ : ℝ => (1 / 2 : ℝ)) ?_ tendsto_const_nhds
    filter_upwards [hev] with η hη
    exact (heq η hη).2.symm

/-- For `0 < γh ≤ 1`, both extreme branches tend to `1/2` as `ζ → ∞`. -/
theorem tendsto_stockOwnExtremes_large_zeta
    (hγh : 0 < γh) (hγh1 : γh ≤ 1) (hη : 0 < η) (hγr : 0 < γr)
    {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun ζ : ℝ => stockOwnLeast γh ζ γr η β) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun ζ : ℝ => stockOwnGreatest γh ζ γr η β) atTop (𝓝 (1 / 2)) := by
  obtain ⟨Z, hZ, hunique⟩ := exists_large_zeta_unique_half hγh hγh1 hη hγr
  have hev : ∀ᶠ ζ : ℝ in atTop, Z ≤ ζ := eventually_ge_atTop Z
  have heq (ζ : ℝ) (hζ : Z ≤ ζ) :
      stockOwnLeast γh ζ γr η β = 1 / 2 ∧
        stockOwnGreatest γh ζ γr η β = 1 / 2 := by
    have hζpos : 0 < ζ := hZ.trans_le hζ
    exact stockOwnExtremes_eq_half_of_unique_half hγh (div_pos hη hζpos) hγr.le hβ
      (hunique ζ hζ β)
  constructor
  · refine Filter.Tendsto.congr' (f₁ := fun _ : ℝ => (1 / 2 : ℝ)) ?_ tendsto_const_nhds
    filter_upwards [hev] with ζ hζ
    exact (heq ζ hζ).1.symm
  · refine Filter.Tendsto.congr' (f₁ := fun _ : ℝ => (1 / 2 : ℝ)) ?_ tendsto_const_nhds
    filter_upwards [hev] with ζ hζ
    exact (heq ζ hζ).2.symm

end SafeAgents.StockChain.OwnFixedPoint.ParameterEndpoints

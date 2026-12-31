import Trial.Power.OwnReference.StockOwnMiddleCubicLocalisation

/-!
# Root regimes of the middle-regime own-loss cubic

The own-loss cubic factors as `L² (L - U) + V² (L - H)`. Consequently all
its real roots lie strictly between the pure hold loss `H` and the pure use
loss `U`. Alternation of the endpoint and critical values gives a converse to
the critical-point interlacing theorem: three ordered real roots exist exactly
when the critical discriminant is positive and the lower and upper critical
values are respectively positive and negative.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicRootRegimes

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Multiplicity
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicVieta
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicDiscriminant
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicLocalisation

variable {γh ζ γr η L : ℝ}

/-- The own-loss cubic as a sum of two terms with readily determined signs. -/
theorem stockMiddleLossCubic_eq_factor (γh ζ γr η L : ℝ) :
    stockMiddleLossCubic γh ζ γr η L =
      L ^ 2 * (L - stockUseLoss γh ζ γr η) +
        (stockUseTailLoss γr) ^ 2 * (L - stockHoldLoss γh ζ γr η) := by
  unfold stockMiddleLossCubic
  ring

/-- Below or at the pure hold loss, the own-loss cubic is strictly negative. -/
theorem stockMiddleLossCubic_neg_of_le_hold
    (hH : 0 < stockHoldLoss γh ζ γr η)
    (hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η)
    (hV : 0 < stockUseTailLoss γr) (hL : L ≤ stockHoldLoss γh ζ γr η) :
    stockMiddleLossCubic γh ζ γr η L < 0 := by
  rcases hL.eq_or_lt with heq | hlt
  · rw [heq]
    exact stockMiddleLossCubic_hold_neg hH hHU
  · rw [stockMiddleLossCubic_eq_factor]
    have h₁ : L ^ 2 * (L - stockUseLoss γh ζ γr η) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg L) (by linarith)
    have h₂ : (stockUseTailLoss γr) ^ 2 *
        (L - stockHoldLoss γh ζ γr η) < 0 :=
      mul_neg_of_pos_of_neg (sq_pos_of_pos hV) (by linarith)
    linarith

/-- Above or at the pure use loss, the own-loss cubic is strictly positive. -/
theorem stockMiddleLossCubic_pos_of_use_le
    (hU : 0 < stockUseLoss γh ζ γr η)
    (hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η)
    (hV : 0 < stockUseTailLoss γr) (hL : stockUseLoss γh ζ γr η ≤ L) :
    0 < stockMiddleLossCubic γh ζ γr η L := by
  rcases hL.eq_or_lt with heq | hlt
  · rw [← heq]
    exact stockMiddleLossCubic_use_pos hV hHU
  · rw [stockMiddleLossCubic_eq_factor]
    have hLpos : 0 < L := hU.trans hlt
    have h₁ : 0 < L ^ 2 * (L - stockUseLoss γh ζ γr η) :=
      mul_pos (sq_pos_of_pos hLpos) (by linarith)
    have h₂ : 0 < (stockUseTailLoss γr) ^ 2 *
        (L - stockHoldLoss γh ζ γr η) :=
      mul_pos (sq_pos_of_pos hV) (by linarith)
    linarith

/-- Every real root of the own-loss cubic lies strictly between the pure hold
and pure use losses. -/
theorem stockMiddleLossCubic_root_mem_Ioo
    (hH : 0 < stockHoldLoss γh ζ γr η)
    (hU : 0 < stockUseLoss γh ζ γr η)
    (hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η)
    (hV : 0 < stockUseTailLoss γr)
    (hroot : stockMiddleLossCubic γh ζ γr η L = 0) :
    L ∈ Set.Ioo (stockHoldLoss γh ζ γr η) (stockUseLoss γh ζ γr η) := by
  constructor
  · by_contra! hle
    have hneg := stockMiddleLossCubic_neg_of_le_hold hH hHU hV hle
    linarith
  · by_contra! hle
    have hpos := stockMiddleLossCubic_pos_of_use_le hU hHU hV hle
    linarith

/-- The own-loss cubic is continuous in the loss variable. -/
theorem continuous_stockMiddleLossCubic (γh ζ γr η : ℝ) :
    Continuous (stockMiddleLossCubic γh ζ γr η) := by
  unfold stockMiddleLossCubic
  fun_prop

/-- The endpoint signs force at least one real root strictly between the pure
hold and pure use losses. -/
theorem exists_stockMiddleLossCubic_root
    (hH : 0 < stockHoldLoss γh ζ γr η)
    (hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η)
    (hV : 0 < stockUseTailLoss γr) :
    ∃ L ∈ Set.Ioo (stockHoldLoss γh ζ γr η) (stockUseLoss γh ζ γr η),
      stockMiddleLossCubic γh ζ γr η L = 0 := by
  obtain ⟨L, hL, hroot⟩ := intermediate_value_Ioo hHU.le
    (continuous_stockMiddleLossCubic γh ζ γr η).continuousOn
    (show (0 : ℝ) ∈ Set.Ioo
      (stockMiddleLossCubic γh ζ γr η (stockHoldLoss γh ζ γr η))
      (stockMiddleLossCubic γh ζ γr η (stockUseLoss γh ζ γr η)) from
        ⟨stockMiddleLossCubic_hold_neg hH hHU,
          stockMiddleLossCubic_use_pos hV hHU⟩)
  exact ⟨L, hL, hroot⟩

/-- Positive critical discriminant strictly separates the two critical points. -/
theorem stockMiddleLossCriticalPoints_lt
    (hdisc : 0 < stockUseLoss γh ζ γr η ^ 2 - 3 * stockUseTailLoss γr ^ 2) :
    stockMiddleLossLowerCriticalPoint γh ζ γr η <
      stockMiddleLossUpperCriticalPoint γh ζ γr η := by
  rw [stockMiddleLossLowerCriticalPoint_eq, stockMiddleLossUpperCriticalPoint_eq]
  have hs := Real.sqrt_pos.mpr hdisc
  linarith

/-- Alternating endpoint and critical values produce three roots, one in each
of the three resulting open intervals. -/
theorem exists_three_stockMiddleLossCubic_roots_of_criticalValues_signs
    (hH : 0 < stockHoldLoss γh ζ γr η)
    (hU : 0 < stockUseLoss γh ζ γr η)
    (hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η)
    (hV : 0 < stockUseTailLoss γr)
    (hdisc : 0 < stockUseLoss γh ζ γr η ^ 2 - 3 * stockUseTailLoss γr ^ 2)
    (hlower : 0 < stockMiddleLossCubic γh ζ γr η
      (stockMiddleLossLowerCriticalPoint γh ζ γr η))
    (hupper : stockMiddleLossCubic γh ζ γr η
      (stockMiddleLossUpperCriticalPoint γh ζ γr η) < 0) :
    ∃ u v w,
      u ∈ Set.Ioo (stockHoldLoss γh ζ γr η)
          (stockMiddleLossLowerCriticalPoint γh ζ γr η) ∧
        stockMiddleLossCubic γh ζ γr η u = 0 ∧
      v ∈ Set.Ioo (stockMiddleLossLowerCriticalPoint γh ζ γr η)
          (stockMiddleLossUpperCriticalPoint γh ζ γr η) ∧
        stockMiddleLossCubic γh ζ γr η v = 0 ∧
      w ∈ Set.Ioo (stockMiddleLossUpperCriticalPoint γh ζ γr η)
          (stockUseLoss γh ζ γr η) ∧
        stockMiddleLossCubic γh ζ γr η w = 0 := by
  let l := stockMiddleLossLowerCriticalPoint γh ζ γr η
  let r := stockMiddleLossUpperCriticalPoint γh ζ γr η
  have hHl : stockHoldLoss γh ζ γr η < l := by
    by_contra! hle
    have hneg := stockMiddleLossCubic_neg_of_le_hold
      (L := l) hH hHU hV hle
    dsimp [l] at hneg
    linarith
  have hrU : r < stockUseLoss γh ζ γr η := by
    by_contra! hle
    have hpos := stockMiddleLossCubic_pos_of_use_le
      (L := r) hU hHU hV hle
    dsimp [r] at hpos
    linarith
  have hlr : l < r := stockMiddleLossCriticalPoints_lt hdisc
  obtain ⟨u, hu, hpu⟩ := intermediate_value_Ioo hHl.le
    (continuous_stockMiddleLossCubic γh ζ γr η).continuousOn
    (show (0 : ℝ) ∈ Set.Ioo
      (stockMiddleLossCubic γh ζ γr η (stockHoldLoss γh ζ γr η))
      (stockMiddleLossCubic γh ζ γr η l) from
        ⟨stockMiddleLossCubic_hold_neg hH hHU, hlower⟩)
  obtain ⟨v, hv, hpv⟩ := intermediate_value_Ioo' hlr.le
    (continuous_stockMiddleLossCubic γh ζ γr η).continuousOn
    (show (0 : ℝ) ∈ Set.Ioo
      (stockMiddleLossCubic γh ζ γr η r)
      (stockMiddleLossCubic γh ζ γr η l) from ⟨hupper, hlower⟩)
  obtain ⟨w, hw, hpw⟩ := intermediate_value_Ioo hrU.le
    (continuous_stockMiddleLossCubic γh ζ γr η).continuousOn
    (show (0 : ℝ) ∈ Set.Ioo
      (stockMiddleLossCubic γh ζ γr η r)
      (stockMiddleLossCubic γh ζ γr η (stockUseLoss γh ζ γr η)) from
        ⟨hupper, stockMiddleLossCubic_use_pos hV hHU⟩)
  exact ⟨u, v, w, hu, hpu, hv, hpv, hw, hpw⟩

/-- **Exact three-root criterion.**  For positive `H < U` and positive `V`,
the own-loss cubic has three ordered real roots exactly when its critical
discriminant is positive and its lower and upper critical values have the
strictly alternating signs `+` and `-`. -/
theorem stockMiddleLossCubic_three_ordered_roots_iff
    (hH : 0 < stockHoldLoss γh ζ γr η)
    (hU : 0 < stockUseLoss γh ζ γr η)
    (hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η)
    (hV : 0 < stockUseTailLoss γr) :
    (∃ u v w,
      stockMiddleLossCubic γh ζ γr η u = 0 ∧
      stockMiddleLossCubic γh ζ γr η v = 0 ∧
      stockMiddleLossCubic γh ζ γr η w = 0 ∧ u < v ∧ v < w) ↔
    0 < stockUseLoss γh ζ γr η ^ 2 - 3 * stockUseTailLoss γr ^ 2 ∧
      0 < stockMiddleLossCubic γh ζ γr η
        (stockMiddleLossLowerCriticalPoint γh ζ γr η) ∧
      stockMiddleLossCubic γh ζ γr η
        (stockMiddleLossUpperCriticalPoint γh ζ γr η) < 0 := by
  constructor
  · rintro ⟨u, v, w, hu, hv, hw, huv, hvw⟩
    have hroot (t : ℝ) (ht : stockMiddleLossCubic γh ζ γr η t = 0) :
        t ^ 3 + (-stockUseLoss γh ζ γr η) * t ^ 2 +
          (stockUseTailLoss γr) ^ 2 * t +
          (-(stockHoldLoss γh ζ γr η * (stockUseTailLoss γr) ^ 2)) = 0 := by
      unfold stockMiddleLossCubic at ht
      linear_combination ht
    have hi := monicCubic_criticalPoints_interlace_of_three_ordered_roots
      (hroot u hu) (hroot v hv) (hroot w hw) huv hvw
    have hs := monicCubic_criticalValues_signs_of_three_ordered_roots
      (hroot u hu) (hroot v hv) (hroot w hw) huv hvw
    refine ⟨?_, ?_, ?_⟩
    · simpa only [neg_sq] using hi.1
    · simpa only [stockMiddleLossLowerCriticalPoint, stockMiddleLossCubic,
        sub_eq_add_neg, neg_mul] using hs.1
    · simpa only [stockMiddleLossUpperCriticalPoint, stockMiddleLossCubic,
        sub_eq_add_neg, neg_mul] using hs.2
  · rintro ⟨hdisc, hlower, hupper⟩
    obtain ⟨u, v, w, hu, hpu, hv, hpv, hw, hpw⟩ :=
      exists_three_stockMiddleLossCubic_roots_of_criticalValues_signs
        hH hU hHU hV hdisc hlower hupper
    exact ⟨u, v, w, hpu, hpv, hpw, hu.2.trans hv.1, hv.2.trans hw.1⟩

/-- Evaluation of a monic cubic. -/
def monicCubicEval (A B C t : ℝ) : ℝ := t ^ 3 + A * t ^ 2 + B * t + C

/-- A positive monic-cubic discriminant forces a positive critical
discriminant and strictly alternating critical values. -/
theorem monicCubic_criticalValues_signs_of_discriminant_pos
    {A B C : ℝ} (hD : 0 < monicCubicDiscriminant A B C) :
    0 < A ^ 2 - 3 * B ∧
      0 < monicCubicEval A B C (monicCubicLowerCriticalPoint A B) ∧
      monicCubicEval A B C (monicCubicUpperCriticalPoint A B) < 0 := by
  let δ := A ^ 2 - 3 * B
  let q := 2 * A ^ 3 / 27 - A * B / 3 + C
  let s := Real.sqrt δ
  have hDidentity : 4 * δ ^ 3 =
      27 * monicCubicDiscriminant A B C + 729 * q ^ 2 := by
    dsimp [δ, q]
    unfold monicCubicDiscriminant
    ring
  have hδcube : 0 < δ ^ 3 := by
    have hpos : 0 < 4 * δ ^ 3 := by
      rw [hDidentity]
      positivity
    linarith
  have hδ : 0 < δ := by
    by_contra! hle
    have hnonpos : δ ^ 3 ≤ 0 := by
      rw [show δ ^ 3 = δ ^ 2 * δ by ring]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg δ) hle
    linarith
  have hs : s ^ 2 = δ := Real.sq_sqrt hδ.le
  have hspos : 0 < s := Real.sqrt_pos.mpr hδ
  have hs3 : s ^ 3 = δ * s := by
    calc
      s ^ 3 = s ^ 2 * s := by ring
      _ = δ * s := by rw [hs]
  have hs6 : s ^ 6 = δ ^ 3 := by
    calc
      s ^ 6 = (s ^ 2) ^ 3 := by ring
      _ = δ ^ 3 := by rw [hs]
  have hs' : s ^ 2 = A ^ 2 - 3 * B := by simpa [δ] using hs
  have hPl : monicCubicEval A B C (monicCubicLowerCriticalPoint A B) =
      q + 2 * s ^ 3 / 27 := by
    unfold monicCubicEval monicCubicLowerCriticalPoint
    change ((-A - s) / 3) ^ 3 + A * ((-A - s) / 3) ^ 2 +
      B * ((-A - s) / 3) + C = q + 2 * s ^ 3 / 27
    dsimp [q]
    linear_combination (-s / 9) * hs'
  have hPr : monicCubicEval A B C (monicCubicUpperCriticalPoint A B) =
      q - 2 * s ^ 3 / 27 := by
    unfold monicCubicEval monicCubicUpperCriticalPoint
    change ((-A + s) / 3) ^ 3 + A * ((-A + s) / 3) ^ 2 +
      B * ((-A + s) / 3) + C = q - 2 * s ^ 3 / 27
    dsimp [q]
    linear_combination (s / 9) * hs'
  have hprod : (q + 2 * s ^ 3 / 27) * (q - 2 * s ^ 3 / 27) =
      -monicCubicDiscriminant A B C / 27 := by
    calc
      (q + 2 * s ^ 3 / 27) * (q - 2 * s ^ 3 / 27) =
          q ^ 2 - 4 * s ^ 6 / 729 := by ring
      _ = q ^ 2 - 4 * δ ^ 3 / 729 := by rw [hs6]
      _ = -monicCubicDiscriminant A B C / 27 := by
        linear_combination (-1 / 729) * hDidentity
  have hdiff : (q + 2 * s ^ 3 / 27) - (q - 2 * s ^ 3 / 27) =
      4 * δ * s / 27 := by
    calc
      (q + 2 * s ^ 3 / 27) - (q - 2 * s ^ 3 / 27) = 4 * s ^ 3 / 27 := by ring
      _ = 4 * δ * s / 27 := by rw [hs3]; ring
  have hprod' : monicCubicEval A B C (monicCubicLowerCriticalPoint A B) *
      monicCubicEval A B C (monicCubicUpperCriticalPoint A B) =
        -monicCubicDiscriminant A B C / 27 := by
    rw [hPl, hPr]
    exact hprod
  have hdiff' : monicCubicEval A B C (monicCubicLowerCriticalPoint A B) -
      monicCubicEval A B C (monicCubicUpperCriticalPoint A B) =
        4 * δ * s / 27 := by
    rw [hPl, hPr]
    exact hdiff
  have hposdiff : 0 < 4 * δ * s / 27 := by positivity
  have hprodneg : monicCubicEval A B C (monicCubicLowerCriticalPoint A B) *
      monicCubicEval A B C (monicCubicUpperCriticalPoint A B) < 0 := by
    rw [hprod']
    linarith
  have hsigns : 0 < monicCubicEval A B C (monicCubicLowerCriticalPoint A B) ∧
      monicCubicEval A B C (monicCubicUpperCriticalPoint A B) < 0 := by
    rcases mul_neg_iff.mp hprodneg with h | h
    · exact h
    · exfalso
      linarith
  exact ⟨by simpa [δ] using hδ, hsigns.1, hsigns.2⟩

/-- **Discriminant root-count criterion.**  In the positive nondegenerate
loss regime, the own-loss cubic has positive discriminant exactly when it has
three ordered real roots. -/
theorem stockMiddleLossCubicDiscriminant_pos_iff_three_ordered_roots
    (hH : 0 < stockHoldLoss γh ζ γr η)
    (hU : 0 < stockUseLoss γh ζ γr η)
    (hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η)
    (hV : 0 < stockUseTailLoss γr) :
    0 < stockMiddleLossCubicDiscriminant γh ζ γr η ↔
      ∃ u v w,
        stockMiddleLossCubic γh ζ γr η u = 0 ∧
        stockMiddleLossCubic γh ζ γr η v = 0 ∧
        stockMiddleLossCubic γh ζ γr η w = 0 ∧ u < v ∧ v < w := by
  constructor
  · intro hD
    have hD' : 0 < monicCubicDiscriminant (-stockUseLoss γh ζ γr η)
        ((stockUseTailLoss γr) ^ 2)
        (-(stockHoldLoss γh ζ γr η * (stockUseTailLoss γr) ^ 2)) := by
      simpa only [stockMiddleLossCubicDiscriminant] using hD
    have hc := monicCubic_criticalValues_signs_of_discriminant_pos hD'
    apply (stockMiddleLossCubic_three_ordered_roots_iff hH hU hHU hV).2
    refine ⟨?_, ?_, ?_⟩
    · simpa only [neg_sq] using hc.1
    · simpa only [monicCubicEval, stockMiddleLossLowerCriticalPoint,
        stockMiddleLossCubic, sub_eq_add_neg, neg_mul] using hc.2.1
    · simpa only [monicCubicEval, stockMiddleLossUpperCriticalPoint,
        stockMiddleLossCubic, sub_eq_add_neg, neg_mul] using hc.2.2
  · rintro ⟨u, v, w, hu, hv, hw, huv, hvw⟩
    have hroot (t : ℝ) (ht : stockMiddleLossCubic γh ζ γr η t = 0) :
        t ^ 3 + (-stockUseLoss γh ζ γr η) * t ^ 2 +
          (stockUseTailLoss γr) ^ 2 * t +
          (-(stockHoldLoss γh ζ γr η * (stockUseTailLoss γr) ^ 2)) = 0 := by
      unfold stockMiddleLossCubic at ht
      linear_combination ht
    have hpos := monicCubicDiscriminant_pos_of_three_distinct_roots
      (hroot u hu) (hroot v hv) (hroot w hw)
      huv.ne (huv.trans hvw).ne hvw.ne
    simpa only [stockMiddleLossCubicDiscriminant] using hpos

/-- Root localisation specialised to the standard positive stock parameters. -/
theorem stockMiddleLossCubic_root_mem_Ioo_of_pos
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hroot : stockMiddleLossCubic γh ζ γr η L = 0) :
    L ∈ Set.Ioo (stockHoldLoss γh ζ γr η) (stockUseLoss γh ζ γr η) :=
  stockMiddleLossCubic_root_mem_Ioo
    (stockHoldLoss_pos hγh.le hγr.le) (stockUseLoss_pos hγh.le hγr.le)
    (stockHoldLoss_lt_stockUseLoss hγh hθ hγr) (stockUseTailLoss_pos hγr.le) hroot

/-- Unconditional root existence specialised to the standard positive stock
parameters. -/
theorem exists_stockMiddleLossCubic_root_of_pos
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) :
    ∃ L ∈ Set.Ioo (stockHoldLoss γh ζ γr η) (stockUseLoss γh ζ γr η),
      stockMiddleLossCubic γh ζ γr η L = 0 :=
  exists_stockMiddleLossCubic_root
    (stockHoldLoss_pos hγh.le hγr.le)
    (stockHoldLoss_lt_stockUseLoss hγh hθ hγr) (stockUseTailLoss_pos hγr.le)

/-- The critical-value three-root criterion specialised to the standard
positive stock parameters. -/
theorem stockMiddleLossCubic_three_ordered_roots_iff_of_pos
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) :
    (∃ u v w,
      stockMiddleLossCubic γh ζ γr η u = 0 ∧
      stockMiddleLossCubic γh ζ γr η v = 0 ∧
      stockMiddleLossCubic γh ζ γr η w = 0 ∧ u < v ∧ v < w) ↔
    0 < stockUseLoss γh ζ γr η ^ 2 - 3 * stockUseTailLoss γr ^ 2 ∧
      0 < stockMiddleLossCubic γh ζ γr η
        (stockMiddleLossLowerCriticalPoint γh ζ γr η) ∧
      stockMiddleLossCubic γh ζ γr η
        (stockMiddleLossUpperCriticalPoint γh ζ γr η) < 0 :=
  stockMiddleLossCubic_three_ordered_roots_iff
    (stockHoldLoss_pos hγh.le hγr.le) (stockUseLoss_pos hγh.le hγr.le)
    (stockHoldLoss_lt_stockUseLoss hγh hθ hγr) (stockUseTailLoss_pos hγr.le)

/-- The discriminant three-root criterion specialised to the standard positive
stock parameters. -/
theorem stockMiddleLossCubicDiscriminant_pos_iff_three_ordered_roots_of_pos
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) :
    0 < stockMiddleLossCubicDiscriminant γh ζ γr η ↔
      ∃ u v w,
        stockMiddleLossCubic γh ζ γr η u = 0 ∧
        stockMiddleLossCubic γh ζ γr η v = 0 ∧
        stockMiddleLossCubic γh ζ γr η w = 0 ∧ u < v ∧ v < w :=
  stockMiddleLossCubicDiscriminant_pos_iff_three_ordered_roots
    (stockHoldLoss_pos hγh.le hγr.le) (stockUseLoss_pos hγh.le hγr.le)
    (stockHoldLoss_lt_stockUseLoss hγh hθ hγr) (stockUseTailLoss_pos hγr.le)

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicRootRegimes

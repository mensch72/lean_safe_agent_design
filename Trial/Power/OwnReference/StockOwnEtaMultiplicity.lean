import Trial.Power.OwnReference.StockOwnEtaZetaSmallStrength
import Trial.Power.OwnReference.StockOwnIntermediate
import Trial.Power.OwnReference.StockOwnIntermediateExample

/-!
# General-strength multiplicity on an η-slice

The exact three-fixed-point example at `η = 3` and `β = 2 * log 2` is not
isolated in the parameter `η`.  Continuity of the four alternating signs of
`stockOwnPhi` gives three distinct fixed points throughout a neighbourhood of
`η = 3`.  At the same fixed parameters, the uniform small-strength theorem gives
uniqueness for every `0 < η ≤ 1`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.EtaMultiplicity

open Set Filter
open scoped Topology

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Intermediate
open SafeAgents.StockChain.OwnFixedPoint.IntermediateRegime
open SafeAgents.StockChain.OwnFixedPoint.ParameterHomotopy

variable {γh ζ γr η η₀ β x : ℝ}

/-- At a fixed hold probability in the unit interval, `stockOwnPhi` is
continuous in `η`.  Both negative powers have positive constant bases, so their
continuity follows directly from continuity of `Real.rpow` in the exponent. -/
theorem continuousAt_stockOwnPhi_eta
    (hγh : 0 ≤ γh) (_hζ : 0 < ζ) (hγr : 0 ≤ γr)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousAt (fun η : ℝ => stockOwnPhi γh ζ γr η β x) η₀ := by
  have hexponent : ContinuousAt (fun η : ℝ => -(η / ζ)) η₀ := by
    fun_prop
  have hS : ContinuousAt
      (fun η : ℝ => (stockStartCount γh ζ) ^ (-(η / ζ))) η₀ :=
    continuousAt_const.rpow hexponent
      (Or.inl (stockStartCount_pos (ζ := ζ) hγh).ne')
  have htwo : ContinuousAt (fun η : ℝ => (2 : ℝ) ^ (-(η / ζ))) η₀ :=
    continuousAt_const.rpow hexponent (Or.inl (by norm_num : (2 : ℝ) ≠ 0))
  have hTail : ContinuousAt (fun η : ℝ => stockHoldTailLoss γh ζ γr η) η₀ := by
    unfold stockHoldTailLoss
    exact hS.add (continuousAt_const.mul htwo)
  have hH : ContinuousAt (fun η : ℝ => stockHoldLoss γh ζ γr η) η₀ := by
    unfold stockHoldLoss
    exact hS.add (continuousAt_const.mul hTail)
  have hU : ContinuousAt (fun η : ℝ => stockUseLoss γh ζ γr η) η₀ := by
    unfold stockUseLoss stockUseTailLoss
    exact hS.add continuousAt_const
  have hL : ContinuousAt (fun η : ℝ => stockOwnLoss γh ζ γr η x) η₀ := by
    unfold stockOwnLoss
    exact (continuousAt_const.mul hH).add (continuousAt_const.mul hU)
  have hLne : stockOwnLoss γh ζ γr η₀ x ≠ 0 :=
    (stockOwnLoss_pos_of_mem_Icc hγh hγr hx).ne'
  have hr : ContinuousAt (fun η : ℝ => stockOwnRef γh ζ γr η x) η₀ := by
    unfold stockOwnRef
    exact (hL.logb hLne).neg
  have hTailne : stockHoldTailLoss γh ζ γr η₀ ≠ 0 :=
    (stockHoldTailLoss_pos hγh hγr).ne'
  have hha : ContinuousAt (fun η : ℝ => stockHoldAfter γh ζ γr η) η₀ := by
    unfold stockHoldAfter
    exact (hTail.logb hTailne).neg
  have hΔ : ContinuousAt (fun η : ℝ => stockOwnDelta γh ζ γr η x) η₀ := by
    unfold stockOwnDelta
    exact (continuousAt_const.max (hr.sub hha)).sub
      (continuousAt_const.max (hr.sub continuousAt_const))
  unfold stockOwnPhi
  exact (continuousAt_const.mul hΔ).sub continuousAt_const

/-- The pure hold loss at the left endpoint `η = 1` of the example slice. -/
theorem stockHoldLoss_eta_one_example :
    stockHoldLoss 3 1 (9 / 5) 1 = 58 / 25 := by
  norm_num [stockHoldLoss, stockHoldTailLoss, stockStartCount, Real.rpow_neg_one]

/-- The pure use loss at the left endpoint `η = 1` of the example slice. -/
theorem stockUseLoss_eta_one_example :
    stockUseLoss 3 1 (9 / 5) 1 = 529 / 100 := by
  norm_num [stockUseLoss, stockUseTailLoss, stockStartCount, Real.rpow_neg_one]

/-- At `γh = 3`, `ζ = 1`, `γr = 9/5` and `β = 2 log 2`, the fixed point is
unique for every `0 < η ≤ 1`.  The endpoint loss ratio is `297 / 232 < 2`. -/
theorem existsUnique_stockOwnFixedPoint_eta_le_one_example {η : ℝ}
    (hη : 0 < η) (hηle : η ≤ 1) :
    ∃! x : ℝ, stockOwnFixedPoint 3 1 (9 / 5) η (2 * Real.log 2) x := by
  apply existsUnique_stockOwnFixedPoint_of_eta_le
    (γh := 3) (ζ := 1) (γr := 9 / 5) (η₂ := 1) (β := 2 * Real.log 2)
    (by norm_num) (by norm_num) (by norm_num) hη hηle (by positivity)
  rw [stockUseLoss_eta_one_example, stockHoldLoss_eta_one_example]
  have hratio : ((529 / 100 : ℝ) - 58 / 25) / (58 / 25) = 297 / 232 := by
    norm_num
  rw [hratio]
  calc
    2 * Real.log 2 * (297 / 232 : ℝ) = (2 * (297 / 232 : ℝ)) * Real.log 2 := by ring
    _ ≤ 4 * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by norm_num) (Real.log_pos (by norm_num)).le

/-- The four alternating signs of `φ` used in the exact three-root example,
packaged for parameter-continuity arguments. -/
theorem intermediate_phi_signs :
    stockOwnPhi 3 1 (9 / 5) 3 (2 * Real.log 2) (1 / 2) < 0 ∧
      0 < stockOwnPhi 3 1 (9 / 5) 3 (2 * Real.log 2) (3 / 5) ∧
      stockOwnPhi 3 1 (9 / 5) 3 (2 * Real.log 2) (4 / 5) < 0 ∧
      0 < stockOwnPhi 3 1 (9 / 5) 3 (2 * Real.log 2) (16384 / 16505) := by
  have hmiddle : ∀ x : ℝ, x = 1 / 2 ∨ x = 3 / 5 ∨ x = 4 / 5 ∨ x = 16384 / 16505 →
      stockHoldTailLoss 3 1 (9 / 5) 3 < stockOwnLoss 3 1 (9 / 5) 3 x ∧
        stockOwnLoss 3 1 (9 / 5) 3 x < stockUseTailLoss (9 / 5) := by
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      norm_num [stockOwnLoss_intermediate_example, stockHoldTailLoss_intermediate_example,
        stockUseTailLoss_intermediate_example]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((stockOwnPhi_intermediate_example_sign_iff (x := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (hmiddle _ (Or.inl rfl))).1).2
      (by norm_num [intermediateCubic])
  · exact ((stockOwnPhi_intermediate_example_sign_iff (x := (3 / 5 : ℝ))
      (by norm_num) (by norm_num) (hmiddle _ (Or.inr (Or.inl rfl)))).2).2
      (by norm_num [intermediateCubic])
  · exact ((stockOwnPhi_intermediate_example_sign_iff (x := (4 / 5 : ℝ))
      (by norm_num) (by norm_num) (hmiddle _ (Or.inr (Or.inr (Or.inl rfl))))).1).2
      (by norm_num [intermediateCubic])
  · exact ((stockOwnPhi_intermediate_example_sign_iff (x := (16384 / 16505 : ℝ))
      (by norm_num) (by norm_num) (hmiddle _ (Or.inr (Or.inr (Or.inr rfl))))).2).2
      (by norm_num [intermediateCubic])

/-- Alternating signs of `φ` at four ordered points persist under variation of
`η`, and therefore give three ordered fixed points on a whole neighbourhood of
the original parameter. -/
theorem eventually_exists_three_stockOwnFixedPoint_of_phi_signs
    (hγh : 0 ≤ γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr)
    {a b c d : ℝ} (ha : 0 < a) (hd : d < 1)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hpa : stockOwnPhi γh ζ γr η₀ β a < 0)
    (hpb : 0 < stockOwnPhi γh ζ γr η₀ β b)
    (hpc : stockOwnPhi γh ζ γr η₀ β c < 0)
    (hpd : 0 < stockOwnPhi γh ζ γr η₀ β d) :
    ∀ᶠ η : ℝ in 𝓝 η₀, ∃ x y z : ℝ,
      a < x ∧ x < b ∧ b < y ∧ y < c ∧ c < z ∧ z < d ∧
      stockOwnFixedPoint γh ζ γr η β x ∧
      stockOwnFixedPoint γh ζ γr η β y ∧
      stockOwnFixedPoint γh ζ γr η β z := by
  have hcont (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ContinuousAt (fun η : ℝ => stockOwnPhi γh ζ γr η β t) η₀ :=
    continuousAt_stockOwnPhi_eta hγh hζ hγr ht
  have ha' : ∀ᶠ η : ℝ in 𝓝 η₀, stockOwnPhi γh ζ γr η β a < 0 :=
    (hcont a (by constructor <;> linarith)).eventually (Iio_mem_nhds hpa)
  have hb' : ∀ᶠ η : ℝ in 𝓝 η₀, 0 < stockOwnPhi γh ζ γr η β b :=
    (hcont b (by constructor <;> linarith)).eventually (Ioi_mem_nhds hpb)
  have hc' : ∀ᶠ η : ℝ in 𝓝 η₀, stockOwnPhi γh ζ γr η β c < 0 :=
    (hcont c (by constructor <;> linarith)).eventually (Iio_mem_nhds hpc)
  have hd' : ∀ᶠ η : ℝ in 𝓝 η₀, 0 < stockOwnPhi γh ζ γr η β d :=
    (hcont d (by constructor <;> linarith)).eventually (Ioi_mem_nhds hpd)
  filter_upwards [ha', hb', hc', hd'] with η hηa hηb hηc hηd
  obtain ⟨x, y, z, hxa, hxb, hyb, hyc, hzc, hzd, hx, hy, hz⟩ :=
    exists_three_stockOwnFixedPoint_of_phi_signs
      (γh := γh) (ζ := ζ) (γr := γr) (η := η) (β := β)
      hγh hγr ha hd hab hbc hcd hηa hηb hηc hηd
  exact ⟨x, y, z, hxa, hxb, hyb, hyc, hzc, hzd, hx, hy, hz⟩

/-- Three ordered fixed points persist on an open neighbourhood of `η = 3`. -/
theorem eventually_exists_three_stockOwnFixedPoint_eta :
    ∀ᶠ η : ℝ in 𝓝 (3 : ℝ), ∃ x y z : ℝ,
      1 / 2 < x ∧ x < 3 / 5 ∧
      3 / 5 < y ∧ y < 4 / 5 ∧
      4 / 5 < z ∧ z < 16384 / 16505 ∧
      stockOwnFixedPoint 3 1 (9 / 5) η (2 * Real.log 2) x ∧
      stockOwnFixedPoint 3 1 (9 / 5) η (2 * Real.log 2) y ∧
      stockOwnFixedPoint 3 1 (9 / 5) η (2 * Real.log 2) z := by
  obtain ⟨ha, hb, hc, hd⟩ := intermediate_phi_signs
  exact eventually_exists_three_stockOwnFixedPoint_of_phi_signs
    (γh := 3) (ζ := 1) (γr := 9 / 5) (η₀ := 3) (β := 2 * Real.log 2)
    (a := 1 / 2) (b := 3 / 5) (c := 4 / 5) (d := 16384 / 16505)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha hb hc hd

/-- In particular, no neighbourhood of `η = 3` consists of parameters with a
unique own-reference fixed point.  This is a general-strength obstruction on
the same η-slice where uniqueness holds for all `0 < η ≤ 1`. -/
theorem eventually_not_existsUnique_stockOwnFixedPoint_eta :
    ∀ᶠ η : ℝ in 𝓝 (3 : ℝ),
      ¬ ∃! x : ℝ, stockOwnFixedPoint 3 1 (9 / 5) η (2 * Real.log 2) x := by
  filter_upwards [eventually_exists_three_stockOwnFixedPoint_eta] with η h
  obtain ⟨x, y, z, hxa, hxb, hyb, hyc, hzc, hzd, hx, hy, hz⟩ := h
  rintro ⟨w, hw, huniq⟩
  have hxy : x = y := (huniq x hx).trans (huniq y hy).symm
  have hlt : x < y := by linarith
  exact hlt.ne hxy

end SafeAgents.StockChain.OwnFixedPoint.EtaMultiplicity

import Trial.Power.OwnReference.StockOwnFoldExistence
import Trial.Power.OwnReference.StockOwnCompletedLimitPoints

/-!
# Multiplicity transitions and derivative roots of own-reference fixed points

Rolle's theorem produces stationary points of `stockOwnPhi`, not fixed points.
This distinction matters here: `stockOwnFold` also requires a fixed point, so an
additional fold strictly between three consecutive fixed points would contradict
the total cardinality bound.  The Rolle consequence is therefore stated for
zeros of the middle-regime derivative (equivalently, roots of
`stockOwnFoldQuad`).  We also record the exact cardinality transition and an
explicit saddle-node at which a genuine fold coexists with exactly two fixed
points, rather than three.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MultiplicityTransitions

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.GeneralContinuation
open SafeAgents.StockChain.OwnFixedPoint.GeneralMultiplicity
open SafeAgents.StockChain.OwnFixedPoint.FoldCalculus
open SafeAgents.StockChain.OwnFixedPoint.TotalBoundary
open SafeAgents.StockChain.OwnFixedPoint.TotalCardinality
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.SaddleNode
open SafeAgents.StockChain.OwnFixedPoint.CompletedLimitPoints
open scoped Topology

variable {γh ζ γr η β x y z u v : ℝ}

/-- A nondegenerate quadratic with two distinct roots has positive discriminant. -/
lemma quadratic_discriminant_pos_of_two_roots {A B C u v : ℝ}
    (hA : A ≠ 0) (huv : u ≠ v)
    (hu : A * u ^ 2 + B * u + C = 0)
    (hv : A * v ^ 2 + B * v + C = 0) :
    0 < B ^ 2 - 4 * A * C := by
  have hsum : A * (u + v) + B = 0 := by
    have hfactor : (u - v) * (A * (u + v) + B) = 0 := by
      calc
        (u - v) * (A * (u + v) + B) =
            (A * u ^ 2 + B * u + C) - (A * v ^ 2 + B * v + C) := by ring
        _ = 0 := by rw [hu, hv]; ring
    exact (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr huv)
  have hB : B = -A * (u + v) := by
    linear_combination hsum
  have hC : C = A * u * v := by
    linear_combination hu - u * hsum
  rw [hB, hC]
  have hpos : 0 < A ^ 2 * (u - v) ^ 2 :=
    mul_pos (sq_pos_of_ne_zero hA) (sq_pos_of_ne_zero (sub_ne_zero.mpr huv))
  convert hpos using 1 <;> ring

/-- Two distinct roots of `stockOwnFoldQuad` force a strictly positive fold
discriminant. -/
lemma stockOwnFoldDiscriminant_pos_of_two_roots
    (hA : β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≠ 0)
    (huv : u ≠ v)
    (hu : stockOwnFoldQuad γh ζ γr η β u = 0)
    (hv : stockOwnFoldQuad γh ζ γr η β v = 0) :
    0 < stockOwnFoldDiscriminant γh ζ γr η β := by
  have h := quadratic_discriminant_pos_of_two_roots
    (A := β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η))
    (B := -(β + Real.log 2) *
      (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η))
    (C := Real.log 2 * stockUseLoss γh ζ γr η) hA huv
    (by unfold stockOwnFoldQuad at hu; linear_combination hu)
    (by unfold stockOwnFoldQuad at hv; linear_combination hv)
  unfold stockOwnFoldDiscriminant
  convert h using 1 <;> ring

/-- Three ordered fixed points in the strict middle reference regime produce
two ordered stationary points, one in each open interval between consecutive
fixed points.  Both stationary points are roots of the fold quadratic.

This is the correct Rolle statement: the stationary points need not themselves
be fixed points, and hence need not satisfy `stockOwnFold`. -/
theorem exists_two_ordered_stockOwnFoldQuad_roots_of_three_ordered_middleFixedPoint
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    {x y z : ℝ} (hxy : x < y) (hyz : y < z)
    (hx : stockOwnMiddleFixedPoint γh ζ γr η β x)
    (hy : stockOwnMiddleFixedPoint γh ζ γr η β y)
    (hz : stockOwnMiddleFixedPoint γh ζ γr η β z) :
    ∃ u v : ℝ, u ∈ Ioo x y ∧ v ∈ Ioo y z ∧ u < v ∧
      stockOwnMiddlePhiDeriv γh ζ γr η β u = 0 ∧
      stockOwnMiddlePhiDeriv γh ζ γr η β v = 0 ∧
      stockOwnFoldQuad γh ζ γr η β u = 0 ∧
      stockOwnFoldQuad γh ζ γr η β v = 0 := by
  let f : ℝ → ℝ := fun t => stockOwnPhi γh ζ γr η β t
  let d : ℝ → ℝ := fun t => stockOwnMiddlePhiDeriv γh ζ γr η β t
  have hxb := stockOwnFixedPoint_bounds hx.1
  have hyb := stockOwnFixedPoint_bounds hy.1
  have hzb := stockOwnFixedPoint_bounds hz.1
  have hcont : ContinuousOn f (Icc x z) := by
    simpa only [f] using
      (stockOwnPhi_continuousOn (γh := γh) (ζ := ζ) (γr := γr) (η := η) (β := β)
        hγh.le hγr.le hxb.1 hzb.2)
  have href_strictMono : StrictMonoOn (fun t => stockOwnRef γh ζ γr η t) (Icc 0 1) :=
    stockOwnRef_strictMonoOn hγh hθ hγr
  have hmiddle : ∀ t ∈ Ioo x z,
      stockUseAfter γr < stockOwnRef γh ζ γr η t ∧
        stockOwnRef γh ζ γr η t < stockHoldAfter γh ζ γr η := by
    intro t ht
    have ht0 : 0 < t := hxb.1.trans ht.1
    have ht1 : t < 1 := ht.2.trans hzb.2
    have hxt : stockOwnRef γh ζ γr η x < stockOwnRef γh ζ γr η t :=
      href_strictMono ⟨hxb.1.le, hxb.2.le⟩ ⟨ht0.le, ht1.le⟩ ht.1
    have htz : stockOwnRef γh ζ γr η t < stockOwnRef γh ζ γr η z :=
      href_strictMono ⟨ht0.le, ht1.le⟩ ⟨hzb.1.le, hzb.2.le⟩ ht.2
    exact ⟨hx.2.1.trans hxt, htz.trans hz.2.2⟩
  have hderiv : ∀ t ∈ Ioo x z, HasDerivAt f (d t) t := by
    intro t ht
    have ht0 : 0 < t := hxb.1.trans ht.1
    have ht1 : t < 1 := ht.2.trans hzb.2
    simpa only [f, d] using
      (hasDerivAt_stockOwnPhi_x_of_between' (γh := γh) (ζ := ζ) (γr := γr)
        (η := η) (β := β) hγh.le hγr.le ht0 ht1
        (hmiddle t ht).1 (hmiddle t ht).2)
  have hxφ : f x = 0 := by
    simpa only [f] using (stockOwnFixedPoint_iff_phi hxb.1 hxb.2).1 hx.1
  have hyφ : f y = 0 := by
    simpa only [f] using (stockOwnFixedPoint_iff_phi hyb.1 hyb.2).1 hy.1
  have hzφ : f z = 0 := by
    simpa only [f] using (stockOwnFixedPoint_iff_phi hzb.1 hzb.2).1 hz.1
  have hsubxy : Icc x y ⊆ Icc x z := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hsubyz : Icc y z ⊆ Icc x z := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨u, hu, hdu⟩ := exists_hasDerivAt_eq_zero (f := f) (f' := d) hxy
    (hcont.mono hsubxy) (hxφ.trans hyφ.symm)
    (fun t ht => hderiv t ⟨ht.1, by linarith [ht.2]⟩)
  obtain ⟨v, hv, hdv⟩ := exists_hasDerivAt_eq_zero (f := f) (f' := d) hyz
    (hcont.mono hsubyz) (hyφ.trans hzφ.symm)
    (fun t ht => hderiv t ⟨by linarith [ht.1], ht.2⟩)
  have hu0 : 0 < u := hxb.1.trans hu.1
  have hu1 : u < 1 := hu.2.trans hyb.2
  have hv0 : 0 < v := hyb.1.trans hv.1
  have hv1 : v < 1 := hv.2.trans hzb.2
  have huv : u < v := hu.2.trans hv.1
  have hdu' : stockOwnMiddlePhiDeriv γh ζ γr η β u = 0 := by
    simpa only [d] using hdu
  have hdv' : stockOwnMiddlePhiDeriv γh ζ γr η β v = 0 := by
    simpa only [d] using hdv
  have huQ : stockOwnFoldQuad γh ζ γr η β u = 0 :=
    (stockOwnFoldQuad_eq_zero_iff_deriv_eq_zero hγh.le hγr.le hu0 hu1).2 hdu'
  have hvQ : stockOwnFoldQuad γh ζ γr η β v = 0 :=
    (stockOwnFoldQuad_eq_zero_iff_deriv_eq_zero hγh.le hγr.le hv0 hv1).2 hdv'
  exact ⟨u, v, hu, hv, huv, hdu', hdv', huQ, hvQ⟩

/-- Three ordered middle-regime fixed points force a positive fold discriminant. -/
theorem stockOwnFoldDiscriminant_pos_of_three_ordered_middleFixedPoint
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) (hβ : 0 < β)
    {x y z : ℝ} (hxy : x < y) (hyz : y < z)
    (hx : stockOwnMiddleFixedPoint γh ζ γr η β x)
    (hy : stockOwnMiddleFixedPoint γh ζ γr η β y)
    (hz : stockOwnMiddleFixedPoint γh ζ γr η β z) :
    0 < stockOwnFoldDiscriminant γh ζ γr η β := by
  obtain ⟨u, v, hu, hv, huv, hdu, hdv, huQ, hvQ⟩ :=
    exists_two_ordered_stockOwnFoldQuad_roots_of_three_ordered_middleFixedPoint
      hγh hθ hγr hxy hyz hx hy hz
  have hD : 0 < stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η :=
    sub_pos.mpr (stockHoldLoss_lt_stockUseLoss hγh hθ hγr)
  exact stockOwnFoldDiscriminant_pos_of_two_roots
    (mul_ne_zero hβ.ne' hD.ne') huv.ne huQ hvQ

/-- Three ordered middle-regime fixed points can occur only strictly above the
square-root fold-strength threshold. -/
theorem stockOwnFoldStrengthThreshold_lt_of_three_ordered_middleFixedPoint
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) (hβ : 0 < β)
    {x y z : ℝ} (hxy : x < y) (hyz : y < z)
    (hx : stockOwnMiddleFixedPoint γh ζ γr η β x)
    (hy : stockOwnMiddleFixedPoint γh ζ γr η β y)
    (hz : stockOwnMiddleFixedPoint γh ζ γr η β z) :
    stockOwnFoldStrengthThreshold γh ζ γr η < β := by
  have hle := stockOwnFoldStrengthThreshold_le_of_two_ordered_stockOwnFixedPoint
    hγh hθ hγr hβ.le hxy hx.1 hy.1
  by_contra! hnot
  have heq : β = stockOwnFoldStrengthThreshold γh ζ γr η := le_antisymm hnot hle
  have hzero := stockOwnFoldDiscriminant_eq_zero_of_eq_strengthThreshold
    hγh hθ hγr heq
  have hpos := stockOwnFoldDiscriminant_pos_of_three_ordered_middleFixedPoint
    hγh hθ hγr hβ hxy hyz hx hy hz
  linarith

/-- Three strictly ordered fixed points already attain the sharp total
cardinality bound. -/
theorem encard_stockOwnFixedPoints_eq_three_of_ordered
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {x y z : ℝ} (hxy : x < y) (hyz : y < z)
    (hx : stockOwnFixedPoint γh ζ γr η β x)
    (hy : stockOwnFixedPoint γh ζ γr η β y)
    (hz : stockOwnFixedPoint γh ζ γr η β z) :
    (stockOwnFixedPoints γh ζ γr η β).encard = 3 := by
  apply le_antisymm (encard_stockOwnFixedPoints_le_three hγh hθ hγr hβ)
  have hsub : ({x, y, z} : Set ℝ) ⊆ stockOwnFixedPoints γh ζ γr η β := by
    intro w hw
    simp only [mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
  have hcard : ({x, y, z} : Set ℝ).encard = 3 :=
    Set.encard_eq_three.2 ⟨x, y, z, hxy.ne, (hxy.trans hyz).ne, hyz.ne, rfl⟩
  rw [← hcard]
  exact Set.encard_le_encard hsub

/-- Natural-cardinality form of the exact three-fixed-point transition. -/
theorem ncard_stockOwnFixedPoints_eq_three_of_ordered
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {x y z : ℝ} (hxy : x < y) (hyz : y < z)
    (hx : stockOwnFixedPoint γh ζ γr η β x)
    (hy : stockOwnFixedPoint γh ζ γr η β y)
    (hz : stockOwnFixedPoint γh ζ γr η β z) :
    (stockOwnFixedPoints γh ζ γr η β).ncard = 3 := by
  rw [Set.ncard_eq_three]
  obtain ⟨a, b, c, hab, hac, hbc, hset⟩ := Set.encard_eq_three.1
    (encard_stockOwnFixedPoints_eq_three_of_ordered hγh hθ hγr hβ hxy hyz hx hy hz)
  exact ⟨a, b, c, hab, hac, hbc, hset⟩

/-- There cannot be an additional `stockOwnFold` in either open interval between
three consecutive fixed points: such a fold would itself be a fourth fixed
point.  Rolle stationary points are not covered by this obstruction. -/
theorem not_exists_stockOwnFold_between_of_three_ordered
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {x y z : ℝ} (hxy : x < y) (hyz : y < z)
    (hx : stockOwnFixedPoint γh ζ γr η β x)
    (hy : stockOwnFixedPoint γh ζ γr η β y)
    (hz : stockOwnFixedPoint γh ζ γr η β z) :
    (¬ ∃ u ∈ Ioo x y, stockOwnFold γh ζ γr η β u) ∧
      (¬ ∃ v ∈ Ioo y z, stockOwnFold γh ζ γr η β v) := by
  constructor
  · rintro ⟨u, hu, hf⟩
    exact false_of_four_ordered_stockOwnFixedPoint hγh hθ hγr hβ
      hu.1 hu.2 hyz hx hf.1 hy hz
  · rintro ⟨v, hv, hf⟩
    exact false_of_four_ordered_stockOwnFixedPoint hγh hθ hγr hβ
      hxy hv.1 hv.2 hx hy hf.1 hz

/-- The exact saddle-node is a counterexample to the assertion that a fold gives
three fixed points: it has a genuine fold and exactly two fixed points. -/
theorem stockOwnFold_saddle_and_encard_fixedPoints_eq_two :
    (∃ x, stockOwnFold saddleGammaH 1 (17 / 10) saddleTheta saddleBeta x) ∧
      (stockOwnFixedPoints saddleGammaH 1 (17 / 10) saddleTheta saddleBeta).encard = 2 := by
  constructor
  · refine ⟨25 / 34, ?_⟩
    exact ⟨saddle_fixed_double_root, saddle_double_root_phi_and_deriv_zero.2⟩
  · have hset : stockOwnFixedPoints saddleGammaH 1 (17 / 10) saddleTheta saddleBeta =
        ({25 / 34, 225 / 289} : Set ℝ) := by
      ext x
      simpa only [stockOwnFixedPoints, mem_setOf_eq, mem_insert_iff, mem_singleton_iff] using
        (saddle_fixedPoint_iff_critical x)
    rw [hset]
    exact Set.encard_eq_two.2 ⟨25 / 34, 225 / 289, by norm_num, rfl⟩

end SafeAgents.StockChain.OwnFixedPoint.MultiplicityTransitions

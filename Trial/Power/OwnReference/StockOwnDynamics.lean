import Trial.Power.OwnReference.StockOwnDisplacementInterlacing
import Trial.Power.OwnReference.StockOwnOrder
import Trial.Power.OwnReference.SwitchOwnDynamics
import Trial.Power.OwnReference.MonotoneParameterProjection

/-!
# Dynamics selected by the displacement sign

For a continuous nondecreasing self-map of a compact interval, a strict
 displacement sign on a one-sided interval forces every orbit started there to
converge to the endpoint at which the sign points.  The two lemmas below are
the abstract attraction mechanism.  They are then specialised to the stock
own-reference map; the interlacing theorem supplies the signs between three
ordered fixed points.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.Dynamics

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.SwitchOwnDynamics
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.DisplacementInterlacing
open SafeAgents.StockChain.OwnFixedPoint.MonotoneParameterProjection
open SafeAgents.StockChain.OwnFixedPoint.TotalCardinality
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open scoped Topology

/-! ## Abstract one-sided orbit lemmas -/

/-- If `f` is above the diagonal throughout `(a,x)`, every orbit started in
that interval converges to the fixed right endpoint `x`.  The map need only be
continuous and nondecreasing on the ambient interval `[A,B]`. -/
theorem tendsto_orbit_of_pos_on_left
    {f : ℝ → ℝ} {A B a b x x₀ : ℝ}
    (hmaps : ∀ t ∈ Icc A B, f t ∈ Icc A B)
    (hmono : MonotoneOn f (Icc A B))
    (hcont : ContinuousOn f (Icc A B))
    (hA : A ≤ a) (hB : b ≤ B)
    (hx : x ∈ Icc a b) (hfix : f x = x)
    (hx₀ : x₀ ∈ Ioo a x)
    (hpos : ∀ t ∈ Ioo a x, t < f t) :
    Tendsto (orbit f x₀) atTop (𝓝 x) := by
  have hsub : Icc a b ⊆ Icc A B := Icc_subset_Icc hA hB
  have hxmem : x ∈ Icc A B := hsub hx
  have hx₀mem : x₀ ∈ Icc A B :=
    hsub ⟨hx₀.1.le, hx₀.2.le.trans hx.2⟩
  have hmem : ∀ n, orbit f x₀ n ∈ Icc A B := orbit_mem hmaps hx₀mem
  have hmonoorb : Monotone (orbit f x₀) :=
    orbit_monotone_of_le hmono hmaps hx₀mem (hpos x₀ hx₀).le
  have hupper : ∀ n, orbit f x₀ n ≤ x := by
    intro n
    induction n with
    | zero => simpa only [orbit_zero] using hx₀.2.le
    | succ n ih =>
        rw [orbit_succ]
        have h := hmono (hmem n) hxmem ih
        rwa [hfix] at h
  have hbdd : BddAbove (range (orbit f x₀)) :=
    ⟨x, by rintro _ ⟨n, rfl⟩; exact hupper n⟩
  have ht : Tendsto (orbit f x₀) atTop (𝓝 (⨆ n, orbit f x₀ n)) :=
    orbit_tendsto_ciSup_of_monotone hmonoorb hupper
  have hLlower : x₀ ≤ ⨆ n, orbit f x₀ n := by
    simpa only [orbit_zero] using (le_ciSup hbdd 0)
  have hLupper : (⨆ n, orbit f x₀ n) ≤ x := ciSup_le hupper
  have hLmem : (⨆ n, orbit f x₀ n) ∈ Icc A B :=
    ⟨hx₀mem.1.trans hLlower, hLupper.trans hxmem.2⟩
  have hfixL : f (⨆ n, orbit f x₀ n) = ⨆ n, orbit f x₀ n :=
    fixed_of_tendsto_orbit hcont hmaps hx₀mem ht hLmem
  have hLx : (⨆ n, orbit f x₀ n) = x := by
    by_contra hne
    have hLt : (⨆ n, orbit f x₀ n) < x := lt_of_le_of_ne hLupper hne
    have hLa : a < ⨆ n, orbit f x₀ n := hx₀.1.trans_le hLlower
    have hp := hpos _ ⟨hLa, hLt⟩
    rw [hfixL] at hp
    exact (lt_irrefl _ hp)
  rwa [hLx] at ht

/-- If `f` is below the diagonal throughout `(x,b)`, every orbit started in
that interval converges to the fixed left endpoint `x`. -/
theorem tendsto_orbit_of_neg_on_right
    {f : ℝ → ℝ} {A B a b x x₀ : ℝ}
    (hmaps : ∀ t ∈ Icc A B, f t ∈ Icc A B)
    (hmono : MonotoneOn f (Icc A B))
    (hcont : ContinuousOn f (Icc A B))
    (hA : A ≤ a) (hB : b ≤ B)
    (hx : x ∈ Icc a b) (hfix : f x = x)
    (hx₀ : x₀ ∈ Ioo x b)
    (hneg : ∀ t ∈ Ioo x b, f t < t) :
    Tendsto (orbit f x₀) atTop (𝓝 x) := by
  have hsub : Icc a b ⊆ Icc A B := Icc_subset_Icc hA hB
  have hxmem : x ∈ Icc A B := hsub hx
  have hx₀mem : x₀ ∈ Icc A B :=
    hsub ⟨hx.1.trans hx₀.1.le, hx₀.2.le⟩
  have hmem : ∀ n, orbit f x₀ n ∈ Icc A B := orbit_mem hmaps hx₀mem
  have hantiorb : Antitone (orbit f x₀) :=
    orbit_antitone_of_le hmono hmaps hx₀mem (hneg x₀ hx₀).le
  have hlower : ∀ n, x ≤ orbit f x₀ n := by
    intro n
    induction n with
    | zero => simpa only [orbit_zero] using hx₀.1.le
    | succ n ih =>
        rw [orbit_succ]
        have h := hmono hxmem (hmem n) ih
        rwa [hfix] at h
  have hbdd : BddBelow (range (orbit f x₀)) :=
    ⟨x, by rintro _ ⟨n, rfl⟩; exact hlower n⟩
  have ht : Tendsto (orbit f x₀) atTop (𝓝 (⨅ n, orbit f x₀ n)) :=
    orbit_tendsto_ciInf_of_antitone hantiorb hlower
  have hLupper : (⨅ n, orbit f x₀ n) ≤ x₀ := by
    simpa only [orbit_zero] using (ciInf_le hbdd 0)
  have hLlower : x ≤ ⨅ n, orbit f x₀ n := le_ciInf hlower
  have hLmem : (⨅ n, orbit f x₀ n) ∈ Icc A B :=
    ⟨hxmem.1.trans hLlower, hLupper.trans hx₀mem.2⟩
  have hfixL : f (⨅ n, orbit f x₀ n) = ⨅ n, orbit f x₀ n :=
    fixed_of_tendsto_orbit hcont hmaps hx₀mem ht hLmem
  have hLx : (⨅ n, orbit f x₀ n) = x := by
    by_contra hne
    have hGt : x < ⨅ n, orbit f x₀ n := lt_of_le_of_ne hLlower (Ne.symm hne)
    have hLb : (⨅ n, orbit f x₀ n) < b := hLupper.trans_lt hx₀.2
    have hn := hneg _ ⟨hGt, hLb⟩
    rw [hfixL] at hn
    exact (lt_irrefl _ hn)
  rwa [hLx] at ht

/-! ## The stock orbit is the generic orbit -/

/-- The stock iteration from an arbitrary point is definitionally the generic
orbit of `stockOwnNext`. -/
theorem stockOwnIterFrom_eq_orbit (γh ζ γr η β x₀ : ℝ) :
    stockOwnIterFrom γh ζ γr η β x₀ =
      orbit (stockOwnNext γh ζ γr η β) x₀ := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [stockOwnIterFrom_succ, orbit_succ, ih]

/-- Stock form of the positive-left-sign orbit lemma. -/
theorem stockOwnIterFrom_tendsto_of_pos_on_left
    {γh ζ γr η β a b x x₀ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (ha : 1 / 2 ≤ a) (hb : b ≤ 1)
    (hx : x ∈ Icc a b) (hfix : stockOwnFixedPoint γh ζ γr η β x)
    (hx₀ : x₀ ∈ Ioo a x)
    (hpos : ∀ t ∈ Ioo a x, t < stockOwnNext γh ζ γr η β t) :
    Tendsto (stockOwnIterFrom γh ζ γr η β x₀) atTop (𝓝 x) := by
  rw [stockOwnIterFrom_eq_orbit]
  have hsub01 : Icc (1 / 2 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (by norm_num) (by norm_num)
  have hmaps : ∀ t ∈ Icc (1 / 2 : ℝ) 1,
      stockOwnNext γh ζ γr η β t ∈ Icc (1 / 2 : ℝ) 1 := by
    intro t _
    exact ⟨stockOwnNext_ge_half hβ
      (stockHoldAfter_gt_stockUseAfter hγh hθ hγr).le t,
      (stockOwnNext_lt_one (γh := γh) (ζ := ζ) (γr := γr) (η := η) (β := β) t).le⟩
  have hmono : MonotoneOn (stockOwnNext γh ζ γr η β) (Icc (1 / 2 : ℝ) 1) :=
    (stockOwnNext_monotoneOn_unit hγh hθ hγr hβ).mono hsub01
  have hcont : ContinuousOn (stockOwnNext γh ζ γr η β) (Icc (1 / 2 : ℝ) 1) :=
    (continuousOn_stockOwnNext_unit (γh := γh) (ζ := ζ) (γr := γr) (η := η)
      hγh.le hγr β).mono hsub01
  apply tendsto_orbit_of_pos_on_left hmaps hmono hcont ha hb hx _ hx₀ hpos
  exact hfix.symm

/-- Stock form of the negative-right-sign orbit lemma. -/
theorem stockOwnIterFrom_tendsto_of_neg_on_right
    {γh ζ γr η β a b x x₀ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (ha : 1 / 2 ≤ a) (hb : b ≤ 1)
    (hx : x ∈ Icc a b) (hfix : stockOwnFixedPoint γh ζ γr η β x)
    (hx₀ : x₀ ∈ Ioo x b)
    (hneg : ∀ t ∈ Ioo x b, stockOwnNext γh ζ γr η β t < t) :
    Tendsto (stockOwnIterFrom γh ζ γr η β x₀) atTop (𝓝 x) := by
  rw [stockOwnIterFrom_eq_orbit]
  have hsub01 : Icc (1 / 2 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (by norm_num) (by norm_num)
  have hmaps : ∀ t ∈ Icc (1 / 2 : ℝ) 1,
      stockOwnNext γh ζ γr η β t ∈ Icc (1 / 2 : ℝ) 1 := by
    intro t _
    exact ⟨stockOwnNext_ge_half hβ
      (stockHoldAfter_gt_stockUseAfter hγh hθ hγr).le t,
      (stockOwnNext_lt_one (γh := γh) (ζ := ζ) (γr := γr) (η := η) (β := β) t).le⟩
  have hmono : MonotoneOn (stockOwnNext γh ζ γr η β) (Icc (1 / 2 : ℝ) 1) :=
    (stockOwnNext_monotoneOn_unit hγh hθ hγr hβ).mono hsub01
  have hcont : ContinuousOn (stockOwnNext γh ζ γr η β) (Icc (1 / 2 : ℝ) 1) :=
    (continuousOn_stockOwnNext_unit (γh := γh) (ζ := ζ) (γr := γr) (η := η)
      hγh.le hγr β).mono hsub01
  apply tendsto_orbit_of_neg_on_right hmaps hmono hcont ha hb hx _ hx₀ hneg
  exact hfix.symm


/-! ## Signs outside the extreme fixed points -/

/-- Below the least fixed point the stock displacement is strictly positive. -/
theorem stockOwnNext_sub_self_pos_of_lt_least
    {γh ζ γr η β t : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (ht : t ∈ Ioo (1 / 2 : ℝ) (stockOwnLeast γh ζ γr η β)) :
    0 < stockOwnNext γh ζ γr η β t - t := by
  have hnonneg := zero_le_stockOwnNext_sub_self_of_le_least hγh hθ hγr hβ
    ⟨ht.1.le, ht.2.le⟩
  have hne : stockOwnNext γh ζ γr η β t - t ≠ 0 := by
    intro hzero
    have htfix : stockOwnFixedPoint γh ζ γr η β t := by
      rw [stockOwnFixedPoint]
      linarith
    have hle := stockOwnLeast_le_of_fixedPoint hγh hθ hγr hβ htfix
    linarith [ht.2]
  exact lt_of_le_of_ne hnonneg (Ne.symm hne)

/-- Above the greatest fixed point the stock displacement is nonpositive. -/
theorem stockOwnNext_sub_self_nonpos_of_ge_greatest
    {γh ζ γr η β t : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (ht : t ∈ Icc (stockOwnGreatest γh ζ γr η β) 1) :
    stockOwnNext γh ζ γr η β t - t ≤ 0 := by
  by_cases htG : t = stockOwnGreatest γh ζ γr η β
  · subst t
    have hfix := stockOwnGreatest_fixedPoint hγh hθ hγr hβ
    rw [stockOwnFixedPoint] at hfix
    linarith
  · have hGt : stockOwnGreatest γh ζ γr η β < t :=
      lt_of_le_of_ne ht.1 (Ne.symm htG)
    by_contra! hn
    have hGmem := stockOwnGreatest_mem hγh hθ hγr hβ
    have htunit : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1, hGmem.1], ht.2⟩
    have hcont₀ : ContinuousOn (fun z => stockOwnNext γh ζ γr η β z - z)
        (Icc (0 : ℝ) 1) :=
      (continuousOn_stockOwnNext_unit (γh := γh) (ζ := ζ) (γr := γr) (η := η)
        hγh.le hγr β).sub continuousOn_id
    have hcont : ContinuousOn (fun z => stockOwnNext γh ζ γr η β z - z) (Icc t 1) :=
      hcont₀.mono (fun z hz => ⟨htunit.1.trans hz.1, hz.2⟩)
    have hg1 : stockOwnNext γh ζ γr η β 1 - 1 < 0 := by
      have h := stockOwnNext_lt_one (γh := γh) (ζ := ζ) (γr := γr) (η := η)
        (β := β) 1
      linarith
    have hmem : (0 : ℝ) ∈ Icc (stockOwnNext γh ζ γr η β 1 - 1)
        (stockOwnNext γh ζ γr η β t - t) := ⟨hg1.le, hn.le⟩
    obtain ⟨z, hz, hgz⟩ := intermediate_value_Icc' ht.2 hcont hmem
    have hzfix : stockOwnFixedPoint γh ζ γr η β z := by
      rw [stockOwnFixedPoint]
      dsimp only at hgz
      linarith
    have hzle := le_stockOwnGreatest_of_fixedPoint hγh hθ hγr hβ hzfix
    linarith [hz.1]

/-- Strictly above the greatest fixed point the stock displacement is negative. -/
theorem stockOwnNext_sub_self_neg_of_gt_greatest
    {γh ζ γr η β t : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (ht : t ∈ Ioo (stockOwnGreatest γh ζ γr η β) 1) :
    stockOwnNext γh ζ γr η β t - t < 0 := by
  have hn := stockOwnNext_sub_self_nonpos_of_ge_greatest hγh hθ hγr hβ
    ⟨ht.1.le, ht.2.le⟩
  have hne : stockOwnNext γh ζ γr η β t - t ≠ 0 := by
    intro hzero
    have htfix : stockOwnFixedPoint γh ζ γr η β t := by
      rw [stockOwnFixedPoint]
      linarith
    have hle := le_stockOwnGreatest_of_fixedPoint hγh hθ hγr hβ htfix
    linarith [ht.1]
  exact lt_of_le_of_ne hn hne

/-- Every orbit started strictly between `1/2` and the least fixed point
converges to that least fixed point. -/
theorem stockOwnIterFrom_tendsto_least_of_lt
    {γh ζ γr η β x₀ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hx₀ : x₀ ∈ Ioo (1 / 2 : ℝ) (stockOwnLeast γh ζ γr η β)) :
    Tendsto (stockOwnIterFrom γh ζ γr η β x₀) atTop
      (𝓝 (stockOwnLeast γh ζ γr η β)) := by
  apply stockOwnIterFrom_tendsto_of_pos_on_left hγh hθ hγr hβ
    (a := (1 / 2 : ℝ)) (b := stockOwnLeast γh ζ γr η β)
    (x := stockOwnLeast γh ζ γr η β) le_rfl
    (stockOwnLeast_mem hγh hθ hγr hβ).2
    ⟨(stockOwnLeast_mem hγh hθ hγr hβ).1, le_rfl⟩
    (stockOwnLeast_fixedPoint hγh hθ hγr hβ) hx₀
  intro t ht
  have hp := stockOwnNext_sub_self_pos_of_lt_least hγh hθ hγr hβ ht
  linarith

/-- Every orbit started strictly between the greatest fixed point and `1`
converges to that greatest fixed point. -/
theorem stockOwnIterFrom_tendsto_greatest_of_gt
    {γh ζ γr η β x₀ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hx₀ : x₀ ∈ Ioo (stockOwnGreatest γh ζ γr η β) 1) :
    Tendsto (stockOwnIterFrom γh ζ γr η β x₀) atTop
      (𝓝 (stockOwnGreatest γh ζ γr η β)) := by
  apply stockOwnIterFrom_tendsto_of_neg_on_right hγh hθ hγr hβ
    (a := stockOwnGreatest γh ζ γr η β) (b := 1)
    (x := stockOwnGreatest γh ζ γr η β)
    (stockOwnGreatest_mem hγh hθ hγr hβ).1 le_rfl
    ⟨le_rfl, (stockOwnGreatest_mem hγh hθ hγr hβ).2⟩
    (stockOwnGreatest_fixedPoint hγh hθ hγr hβ) hx₀
  intro t ht
  have hn := stockOwnNext_sub_self_neg_of_gt_greatest hγh hθ hγr hβ ht
  linarith

/-- Three ordered fixed points are necessarily the least, middle and greatest
fixed points; in particular the two outer ones are the extreme selections. -/
theorem stockOwnExtremes_eq_of_three_ordered
    {γh ζ γr η β x y z : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hxy : x < y) (hyz : y < z)
    (hx : stockOwnFixedPoint γh ζ γr η β x)
    (hy : stockOwnFixedPoint γh ζ γr η β y)
    (hz : stockOwnFixedPoint γh ζ γr η β z) :
    stockOwnLeast γh ζ γr η β = x ∧ stockOwnGreatest γh ζ γr η β = z := by
  have hLfix := stockOwnLeast_fixedPoint hγh hθ hγr hβ
  have hGfix := stockOwnGreatest_fixedPoint hγh hθ hγr hβ
  have hLx : stockOwnLeast γh ζ γr η β ≤ x :=
    stockOwnLeast_le_of_fixedPoint hγh hθ hγr hβ hx
  have hxL : x ≤ stockOwnLeast γh ζ γr η β := by
    by_contra! h
    exact false_of_four_ordered_stockOwnFixedPoint hγh hθ hγr hβ
      h hxy hyz hLfix hx hy hz
  have hzG : z ≤ stockOwnGreatest γh ζ γr η β :=
    le_stockOwnGreatest_of_fixedPoint hγh hθ hγr hβ hz
  have hGz : stockOwnGreatest γh ζ γr η β ≤ z := by
    by_contra! h
    exact false_of_four_ordered_stockOwnFixedPoint hγh hθ hγr hβ
      hxy hyz h hx hy hz hGfix
  exact ⟨le_antisymm hLx hxL, le_antisymm hGz hzG⟩

/-! ## The three-fixed-point regime -/

/-- On the left gap of three ordered middle fixed points, every orbit converges
to the left endpoint.  Thus the middle point repels orbit from the left. -/
theorem stockOwnIterFrom_tendsto_left_gap_of_three_ordered_middleFixedPoint
    {γh ζ γr η β x y z x₀ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) (hβ : 0 < β)
    (hxy : x < y) (hyz : y < z)
    (hx : stockOwnMiddleFixedPoint γh ζ γr η β x)
    (hy : stockOwnMiddleFixedPoint γh ζ γr η β y)
    (hz : stockOwnMiddleFixedPoint γh ζ γr η β z)
    (hx₀ : x₀ ∈ Ioo x y) :
    Tendsto (stockOwnIterFrom γh ζ γr η β x₀) atTop (𝓝 x) := by
  have hs := stockOwnNext_sub_self_interlaces_three_ordered_middleFixedPoint
    hγh hθ hγr hβ hxy hyz hx hy hz
  apply stockOwnIterFrom_tendsto_of_neg_on_right hγh hθ hγr.le hβ.le
    (a := x) (b := y) (x := x)
    (stockOwnFixedPoint_ge_half hγh hθ hγr.le hβ.le hx.1)
    (stockOwnFixedPoint_bounds hy.1).2.le
    ⟨le_rfl, hxy.le⟩ hx.1 hx₀
  intro t ht
  have ht' := hs.1 t ht
  linarith

/-- On the right gap of three ordered middle fixed points, every orbit converges
to the right endpoint.  Thus the middle point repels orbit from the right. -/
theorem stockOwnIterFrom_tendsto_right_gap_of_three_ordered_middleFixedPoint
    {γh ζ γr η β x y z x₀ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) (hβ : 0 < β)
    (hxy : x < y) (hyz : y < z)
    (hx : stockOwnMiddleFixedPoint γh ζ γr η β x)
    (hy : stockOwnMiddleFixedPoint γh ζ γr η β y)
    (hz : stockOwnMiddleFixedPoint γh ζ γr η β z)
    (hx₀ : x₀ ∈ Ioo y z) :
    Tendsto (stockOwnIterFrom γh ζ γr η β x₀) atTop (𝓝 z) := by
  have hs := stockOwnNext_sub_self_interlaces_three_ordered_middleFixedPoint
    hγh hθ hγr hβ hxy hyz hx hy hz
  apply stockOwnIterFrom_tendsto_of_pos_on_left hγh hθ hγr.le hβ.le
    (a := y) (b := z) (x := z)
    (stockOwnFixedPoint_ge_half hγh hθ hγr.le hβ.le hy.1)
    (stockOwnFixedPoint_bounds hz.1).2.le
    ⟨hyz.le, le_rfl⟩ hz.1 hx₀
  intro t ht
  have ht' := hs.2 t ht
  linarith

end SafeAgents.StockChain.OwnFixedPoint.Dynamics

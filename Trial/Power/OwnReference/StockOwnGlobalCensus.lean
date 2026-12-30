import Trial.Power.OwnReference.StockOwnDynamics
import Trial.Power.OwnReference.StockOwnMultiplicityTransitions

/-!
# Global census of stock own-reference fixed points

The sharp cardinality bound upgrades three ordered fixed points to an exact
enumeration of the whole fixed-point set.  Together with existence and
finiteness, this gives a one-, two-, or three-element census and restricts the
possible limits of every orbit started in the unit fibre.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.GlobalCensus

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.TotalCardinality
open SafeAgents.StockChain.OwnFixedPoint.Dynamics
open SafeAgents.StockChain.OwnFixedPoint.CrossingAnalysis
open scoped Topology

variable {γh ζ γr η β x y z w : ℝ}

/-- Three strictly ordered fixed points enumerate the entire fixed-point set. -/
theorem stockOwnFixedPoints_eq_triple_of_ordered
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {x y z : ℝ} (hxy : x < y) (hyz : y < z)
    (hx : stockOwnFixedPoint γh ζ γr η β x)
    (hy : stockOwnFixedPoint γh ζ γr η β y)
    (hz : stockOwnFixedPoint γh ζ γr η β z) :
    stockOwnFixedPoints γh ζ γr η β = {x, y, z} := by
  ext w
  simp only [stockOwnFixedPoints, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hw
    rcases lt_trichotomy w x with hwx | hwx | hwx
    · exact (false_of_four_ordered_stockOwnFixedPoint hγh hθ hγr hβ
        hwx hxy hyz hw hx hy hz).elim
    · exact Or.inl hwx
    · rcases lt_trichotomy w y with hwy | hwy | hwy
      · exact (false_of_four_ordered_stockOwnFixedPoint hγh hθ hγr hβ
          hwx hwy hyz hx hw hy hz).elim
      · exact Or.inr (Or.inl hwy)
      · rcases lt_trichotomy w z with hwz | hwz | hwz
        · exact (false_of_four_ordered_stockOwnFixedPoint hγh hθ hγr hβ
            hxy hwy hwz hx hy hw hz).elim
        · exact Or.inr (Or.inr hwz)
        · exact (false_of_four_ordered_stockOwnFixedPoint hγh hθ hγr hβ
            hxy hyz hwz hx hy hz hw).elim
  · rintro (rfl | rfl | rfl)
    · exact hx
    · exact hy
    · exact hz

/-- Between the outer two of three ordered fixed points, the middle one is the
only fixed point. -/
theorem stockOwnFixedPoint_eq_middle_of_three_ordered
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {x y z w : ℝ} (hxy : x < y) (hyz : y < z)
    (hx : stockOwnFixedPoint γh ζ γr η β x)
    (hy : stockOwnFixedPoint γh ζ γr η β y)
    (hz : stockOwnFixedPoint γh ζ γr η β z)
    (hw : w ∈ Ioo x z) (hwfix : stockOwnFixedPoint γh ζ γr η β w) : w = y := by
  have hmem : w ∈ ({x, y, z} : Set ℝ) := by
    rw [← stockOwnFixedPoints_eq_triple_of_ordered hγh hθ hγr hβ hxy hyz hx hy hz]
    exact hwfix
  simp only [mem_insert_iff, mem_singleton_iff] at hmem
  rcases hmem with h | h | h
  · exfalso
    linarith [hw.1, h]
  · exact h
  · exfalso
    linarith [hw.2, h]

/-- Three ordered fixed points confine the whole fixed-point set to their closed
outer interval. -/
theorem stockOwnFixedPoints_subset_Icc_of_three_ordered
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {x y z : ℝ} (hxy : x < y) (hyz : y < z)
    (hx : stockOwnFixedPoint γh ζ γr η β x)
    (hy : stockOwnFixedPoint γh ζ γr η β y)
    (hz : stockOwnFixedPoint γh ζ γr η β z) :
    stockOwnFixedPoints γh ζ γr η β ⊆ Icc x z := by
  intro w hw
  have hmem : w ∈ ({x, y, z} : Set ℝ) := by
    rw [← stockOwnFixedPoints_eq_triple_of_ordered hγh hθ hγr hβ hxy hyz hx hy hz]
    exact hw
  simp only [mem_insert_iff, mem_singleton_iff] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact ⟨le_rfl, (hxy.trans hyz).le⟩
  · exact ⟨hxy.le, hyz.le⟩
  · exact ⟨(hxy.trans hyz).le, le_rfl⟩

/-- Under the standard existence hypotheses, the fixed-point set has exactly
one, two, or three elements.  The labels in the two- and three-element cases
are distinct but need not be ordered. -/
theorem stockOwnFixedPoints_census
    (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β) :
    (∃ x : ℝ, stockOwnFixedPoints γh ζ γr η β = {x}) ∨
      (∃ x y : ℝ, x ≠ y ∧ stockOwnFixedPoints γh ζ γr η β = {x, y}) ∨
      (∃ x y z : ℝ, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        stockOwnFixedPoints γh ζ γr η β = {x, y, z}) := by
  have hfin : (stockOwnFixedPoints γh ζ γr η β).Finite :=
    finite_stockOwnFixedPoints hγh hθ hγr hβ
  obtain ⟨x, hx, hxhalf, hxone⟩ :=
    exists_stockOwnFixedPoint hγh hζ hθ hγr hβ
  have hnonempty : (stockOwnFixedPoints γh ζ γr η β).Nonempty := ⟨x, hx⟩
  have hpos : 0 < (stockOwnFixedPoints γh ζ γr η β).ncard :=
    (Set.ncard_pos hfin).2 hnonempty
  have hle : (stockOwnFixedPoints γh ζ γr η β).ncard ≤ 3 :=
    ncard_stockOwnFixedPoints_le_three hγh hθ hγr hβ
  have hc : (stockOwnFixedPoints γh ζ γr η β).ncard = 1 ∨
      (stockOwnFixedPoints γh ζ γr η β).ncard = 2 ∨
        (stockOwnFixedPoints γh ζ γr η β).ncard = 3 := by
    omega
  rcases hc with h1 | h2 | h3
  · left
    exact Set.ncard_eq_one.1 h1
  · right
    left
    exact Set.ncard_eq_two.1 h2
  · right
    right
    exact Set.ncard_eq_three.1 h3

/-- If the fixed-point set is a singleton, both extreme selections equal its
unique element. -/
theorem stockOwnExtremes_eq_of_fixedPoints_eq_singleton
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {x : ℝ} (hset : stockOwnFixedPoints γh ζ γr η β = {x}) :
    stockOwnLeast γh ζ γr η β = x ∧ stockOwnGreatest γh ζ γr η β = x := by
  have hL : stockOwnLeast γh ζ γr η β ∈ stockOwnFixedPoints γh ζ γr η β :=
    stockOwnLeast_fixedPoint hγh hθ hγr hβ
  have hG : stockOwnGreatest γh ζ γr η β ∈ stockOwnFixedPoints γh ζ γr η β :=
    stockOwnGreatest_fixedPoint hγh hθ hγr hβ
  rw [hset] at hL hG
  exact ⟨by simpa only [mem_singleton_iff] using hL,
    by simpa only [mem_singleton_iff] using hG⟩

/-- If the fixed-point set is an ordered pair, its elements are respectively
the least and greatest fixed points. -/
theorem stockOwnExtremes_eq_of_fixedPoints_eq_pair
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {x y : ℝ} (hxy : x < y)
    (hset : stockOwnFixedPoints γh ζ γr η β = {x, y}) :
    stockOwnLeast γh ζ γr η β = x ∧ stockOwnGreatest γh ζ γr η β = y := by
  have hx : stockOwnFixedPoint γh ζ γr η β x := by
    have hxmem : x ∈ stockOwnFixedPoints γh ζ γr η β := by rw [hset]; simp
    exact hxmem
  have hy : stockOwnFixedPoint γh ζ γr η β y := by
    have hymem : y ∈ stockOwnFixedPoints γh ζ γr η β := by rw [hset]; simp
    exact hymem
  have hLmem : stockOwnLeast γh ζ γr η β ∈ stockOwnFixedPoints γh ζ γr η β :=
    stockOwnLeast_fixedPoint hγh hθ hγr hβ
  have hGmem : stockOwnGreatest γh ζ γr η β ∈ stockOwnFixedPoints γh ζ γr η β :=
    stockOwnGreatest_fixedPoint hγh hθ hγr hβ
  rw [hset] at hLmem hGmem
  simp only [mem_insert_iff, mem_singleton_iff] at hLmem hGmem
  have hLx : stockOwnLeast γh ζ γr η β ≤ x :=
    stockOwnLeast_le_of_fixedPoint hγh hθ hγr hβ hx
  have hyG : y ≤ stockOwnGreatest γh ζ γr η β :=
    le_stockOwnGreatest_of_fixedPoint hγh hθ hγr hβ hy
  have hxL : x ≤ stockOwnLeast γh ζ γr η β := by
    rcases hLmem with h | h <;> simp [h, hxy.le]
  have hGy : stockOwnGreatest γh ζ γr η β ≤ y := by
    rcases hGmem with h | h <;> simp [h, hxy.le]
  exact ⟨le_antisymm hLx hxL, le_antisymm hGy hyG⟩

/-- Every orbit started in `[1/2, 1]` converges to one of three ordered fixed
points; the sharp cardinality bound excludes every other possible limit. -/
theorem exists_stockOwnIterFrom_tendsto_triple_of_ordered
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {x y z x₀ : ℝ} (hxy : x < y) (hyz : y < z)
    (hx : stockOwnFixedPoint γh ζ γr η β x)
    (hy : stockOwnFixedPoint γh ζ γr η β y)
    (hz : stockOwnFixedPoint γh ζ γr η β z)
    (hx0 : 1 / 2 ≤ x₀) (hx1 : x₀ ≤ 1) :
    ∃ L : ℝ, Tendsto (stockOwnIterFrom γh ζ γr η β x₀) atTop (𝓝 L) ∧
      (L = x ∨ L = y ∨ L = z) := by
  obtain ⟨L, hLfix, hLlim, hLleast, hLgreatest⟩ :=
    exists_stockOwnIterFrom_tendsto hγh hθ hγr hβ hx0 hx1
  have hmem : L ∈ ({x, y, z} : Set ℝ) := by
    rw [← stockOwnFixedPoints_eq_triple_of_ordered hγh hθ hγr hβ hxy hyz hx hy hz]
    exact hLfix
  exact ⟨L, hLlim, by simpa only [mem_insert_iff, mem_singleton_iff] using hmem⟩

/-- There is no additional fixed point in the left gap of three ordered fixed
points. -/
theorem not_stockOwnFixedPoint_of_three_ordered_of_mem_left_Ioo
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {x y z w : ℝ} (hxy : x < y) (hyz : y < z)
    (hx : stockOwnFixedPoint γh ζ γr η β x)
    (hy : stockOwnFixedPoint γh ζ γr η β y)
    (hz : stockOwnFixedPoint γh ζ γr η β z)
    (hw : w ∈ Ioo x y) : ¬ stockOwnFixedPoint γh ζ γr η β w := by
  intro hwfix
  have heq := stockOwnFixedPoint_eq_middle_of_three_ordered hγh hθ hγr hβ
    hxy hyz hx hy hz ⟨hw.1, hw.2.trans hyz⟩ hwfix
  linarith [hw.2, heq]

/-- There is no additional fixed point in the right gap of three ordered fixed
points. -/
theorem not_stockOwnFixedPoint_of_three_ordered_of_mem_right_Ioo
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {x y z w : ℝ} (hxy : x < y) (hyz : y < z)
    (hx : stockOwnFixedPoint γh ζ γr η β x)
    (hy : stockOwnFixedPoint γh ζ γr η β y)
    (hz : stockOwnFixedPoint γh ζ γr η β z)
    (hw : w ∈ Ioo y z) : ¬ stockOwnFixedPoint γh ζ γr η β w := by
  intro hwfix
  have heq := stockOwnFixedPoint_eq_middle_of_three_ordered hγh hθ hγr hβ
    hxy hyz hx hy hz ⟨hxy.trans hw.1, hw.2⟩ hwfix
  linarith [hw.1, heq]

/-- On each gap between three ordered fixed points, the displacement has one
strict sign.  This is the general consecutive-root input to the crossing API;
unlike the middle-regime interlacing theorem, it does not predict which sign
occurs. -/
theorem stockOwnNext_sign_between_three_ordered
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {x y z : ℝ} (hxy : x < y) (hyz : y < z)
    (hx : stockOwnFixedPoint γh ζ γr η β x)
    (hy : stockOwnFixedPoint γh ζ γr η β y)
    (hz : stockOwnFixedPoint γh ζ γr η β z) :
    ((∀ t ∈ Ioo x y, t < stockOwnNext γh ζ γr η β t) ∨
      (∀ t ∈ Ioo x y, stockOwnNext γh ζ γr η β t < t)) ∧
    ((∀ t ∈ Ioo y z, t < stockOwnNext γh ζ γr η β t) ∨
      (∀ t ∈ Ioo y z, stockOwnNext γh ζ γr η β t < t)) := by
  have hx0 : 0 < x := (stockOwnFixedPoint_bounds hx).1
  have hz1 : z < 1 := (stockOwnFixedPoint_bounds hz).2
  have hy0 : 0 < y := hx0.trans hxy
  have hy1 : y < 1 := hyz.trans hz1
  constructor
  · apply stockOwnNext_sign_between_consecutive_fixedPoints
      (γh := γh) (ζ := ζ) (γr := γr) (η := η) (β := β)
      hγh.le hγr hx0 hy1 hxy hx hy
    intro t ht
    exact not_stockOwnFixedPoint_of_three_ordered_of_mem_left_Ioo
      hγh hθ hγr hβ hxy hyz hx hy hz ht
  · apply stockOwnNext_sign_between_consecutive_fixedPoints
      (γh := γh) (ζ := ζ) (γr := γr) (η := η) (β := β)
      hγh.le hγr hy0 hz1 hyz hy hz
    intro t ht
    exact not_stockOwnFixedPoint_of_three_ordered_of_mem_right_Ioo
      hγh hθ hγr hβ hxy hyz hx hy hz ht

/-- Three distinct real labels can be reordered so that the same three-element
set is written with strictly increasing entries. -/
lemma exists_ordered_triple_of_eq_triple {s : Set ℝ} {x y z : ℝ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hset : s = {x, y, z}) :
    ∃ a b c : ℝ, a < b ∧ b < c ∧ s = {a, b, c} := by
  rcases lt_trichotomy x y with hxy' | hxy' | hyx'
  · rcases lt_trichotomy y z with hyz' | hyz' | hzy'
    · exact ⟨x, y, z, hxy', hyz', hset⟩
    · exact (hyz hyz').elim
    · rcases lt_trichotomy x z with hxz' | hxz' | hzx'
      · refine ⟨x, z, y, hxz', hzy', ?_⟩
        rw [hset]
        ext w
        simp only [mem_insert_iff, mem_singleton_iff]
        tauto
      · exact (hxz hxz').elim
      · refine ⟨z, x, y, hzx', hxy', ?_⟩
        rw [hset]
        ext w
        simp only [mem_insert_iff, mem_singleton_iff]
        tauto
  · exact (hxy hxy').elim
  · rcases lt_trichotomy x z with hxz' | hxz' | hzx'
    · refine ⟨y, x, z, hyx', hxz', ?_⟩
      rw [hset]
      ext w
      simp only [mem_insert_iff, mem_singleton_iff]
      tauto
    · exact (hxz hxz').elim
    · rcases lt_trichotomy y z with hyz' | hyz' | hzy'
      · refine ⟨y, z, x, hyz', hzx', ?_⟩
        rw [hset]
        ext w
        simp only [mem_insert_iff, mem_singleton_iff]
        tauto
      · exact (hyz hyz').elim
      · refine ⟨z, y, x, hzy', hyx', ?_⟩
        rw [hset]
        ext w
        simp only [mem_insert_iff, mem_singleton_iff]
        tauto

/-- Ordered form of the global fixed-point census: the set is a singleton, an
increasing pair, or an increasing triple. -/
theorem stockOwnFixedPoints_ordered_census
    (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β) :
    (∃ x : ℝ, stockOwnFixedPoints γh ζ γr η β = {x}) ∨
      (∃ x y : ℝ, x < y ∧ stockOwnFixedPoints γh ζ γr η β = {x, y}) ∨
      (∃ x y z : ℝ, x < y ∧ y < z ∧
        stockOwnFixedPoints γh ζ γr η β = {x, y, z}) := by
  rcases stockOwnFixedPoints_census hγh hζ hθ hγr hβ with h | h | h
  · exact Or.inl h
  · right
    left
    obtain ⟨x, y, hne, hset⟩ := h
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · exact ⟨x, y, hxy, hset⟩
    · exact ⟨y, x, hyx, hset.trans (Set.pair_comm x y)⟩
  · right
    right
    obtain ⟨x, y, z, hxy, hxz, hyz, hset⟩ := h
    obtain ⟨a, b, c, hab, hbc, hset'⟩ :=
      exists_ordered_triple_of_eq_triple hxy hxz hyz hset
    exact ⟨a, b, c, hab, hbc, hset'⟩

end SafeAgents.StockChain.OwnFixedPoint.GlobalCensus

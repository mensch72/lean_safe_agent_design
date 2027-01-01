import Trial.Rules.EndlessChainLevelReadingKernel
import Trial.Rules.EndlessChain
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Simultaneous product map and contraction uniqueness

This file packages the two nested scalar room equations of the two-room
level-reading chain into one simultaneous product map on `ℝ × ℝ`, in the
coordinate order `(wU, wL)`.  We prove invariance of the common positive box,
derive a sup-norm Lipschitz estimate from separate one-variable difference
bounds, and obtain existence, uniqueness and Picard iteration error bounds from
Banach's contraction theorem.  The results are transferred to
`MoveCoupledChain`.
-/

namespace SafeAgents.OpenHier.ChainProductContraction

open Set Filter Topology Function
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel
open SafeAgents.OpenHier.EndlessChain
open SafeAgents.OpenHier.ChainLevelReadingKernel
open SafeAgents.WholeLow

/-! ### The simultaneous product map -/

/-- The upper room map, with its outside value `z` (the lower room's count)
and its own count `w`. -/
noncomputable def upperRoomMap (φ : ℝ → ℝ) (eU0 eU1 eU2 : ℝ) (z w : ℝ) : ℝ :=
  selfRoomMap φ eU0 eU1 eU2 z w

/-- The lower room map, with edge value `v` and its own count `w`. -/
noncomputable def lowerRoomMap (φ : ℝ → ℝ) (eL0 eL1 eL2 v w : ℝ) : ℝ :=
  selfRoomMap φ eL0 eL1 eL2 v w

/-- The simultaneous product map in coordinates `(wU, wL)`. -/
noncomputable def chainProductMap (φ : ℝ → ℝ)
    (eU0 eU1 eU2 eL0 eL1 eL2 v : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (upperRoomMap φ eU0 eU1 eU2 z.2 z.1,
    lowerRoomMap φ eL0 eL1 eL2 v z.2)

/-- The common positive invariant interval for both room values. -/
def chainRoomInterval (v : ℝ) : Set ℝ :=
  Icc (min 1 v) (max 1 v)

/-- The common positive invariant rectangle for both room values. -/
def chainProductDomain (v : ℝ) : Set (ℝ × ℝ) :=
  chainRoomInterval v ×ˢ chainRoomInterval v

theorem chainRoomInterval_nonempty (v : ℝ) : (chainRoomInterval v).Nonempty :=
  ⟨1, ⟨min_le_left 1 v, le_max_left 1 v⟩⟩

theorem chainProductDomain_nonempty (v : ℝ) : (chainProductDomain v).Nonempty :=
  ⟨(1, 1), ⟨min_le_left 1 v, le_max_left 1 v⟩,
    ⟨min_le_left 1 v, le_max_left 1 v⟩⟩

theorem chainProductDomain_closed (v : ℝ) : IsClosed (chainProductDomain v) :=
  isClosed_Icc.prod isClosed_Icc

theorem one_mem_chainRoomInterval (v : ℝ) : (1 : ℝ) ∈ chainRoomInterval v :=
  ⟨min_le_left 1 v, le_max_left 1 v⟩

theorem one_one_mem_chainProductDomain (v : ℝ) :
    ((1 : ℝ), (1 : ℝ)) ∈ chainProductDomain v :=
  ⟨one_mem_chainRoomInterval v, one_mem_chainRoomInterval v⟩

theorem mem_chainProductDomain {v : ℝ} {z : ℝ × ℝ} :
    z ∈ chainProductDomain v ↔
      z.1 ∈ chainRoomInterval v ∧ z.2 ∈ chainRoomInterval v := Iff.rfl

theorem isFixedPt_chainProductMap_iff {φ : ℝ → ℝ}
    {eU0 eU1 eU2 eL0 eL1 eL2 v : ℝ} (z : ℝ × ℝ) :
    IsFixedPt (chainProductMap φ eU0 eU1 eU2 eL0 eL1 eL2 v) z ↔
      upperRoomMap φ eU0 eU1 eU2 z.2 z.1 = z.1 ∧
        lowerRoomMap φ eL0 eL1 eL2 v z.2 = z.2 := by
  rcases z with ⟨wU, wL⟩
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro ⟨hU, hL⟩
    exact Prod.ext hU hL

/-- If the lower count is in the common interval, the interval between `1` and
the upper count is contained in the common interval. -/
theorem Icc_min_max_subset_of_mem_chainRoomInterval {v x : ℝ}
    (hx : x ∈ chainRoomInterval v) :
    Icc (min 1 x) (max 1 x) ⊆ chainRoomInterval v := by
  intro y hy
  constructor
  · exact (le_min (min_le_left 1 v) hx.1).trans hy.1
  · exact hy.2.trans (max_le (le_max_left 1 v) hx.2)

/-- The product map preserves the common rectangle. -/
theorem mapsTo_chainProductMap {φ : ℝ → ℝ} (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    {eU0 eU1 eU2 eL0 eL1 eL2 v : ℝ} (hv : 0 < v)
    (hU00 : 0 < eU0) (hU01 : eU0 ≤ 1) (hU10 : 0 < eU1) (hU11 : eU1 ≤ 1)
    (hU20 : 0 < eU2) (hU21 : eU2 ≤ 1)
    (hL00 : 0 < eL0) (hL01 : eL0 ≤ 1) (hL10 : 0 < eL1) (hL11 : eL1 ≤ 1)
    (hL20 : 0 < eL2) (hL21 : eL2 ≤ 1) :
    MapsTo (chainProductMap φ eU0 eU1 eU2 eL0 eL1 eL2 v)
      (chainProductDomain v) (chainProductDomain v) := by
  intro z hz
  have hz1 : z.1 ∈ chainRoomInterval v := hz.1
  have hz2 : z.2 ∈ chainRoomInterval v := hz.2
  have ha : 0 < min 1 v := lt_min zero_lt_one hv
  have hz2pos : 0 < z.2 := ha.trans_le hz2.1
  change z.1 ∈ chainRoomInterval v ∧ z.2 ∈ chainRoomInterval v at hz
  change chainProductMap φ eU0 eU1 eU2 eL0 eL1 eL2 v z ∈ chainProductDomain v
  rw [mem_chainProductDomain]
  constructor
  · have hUpper : roomValueMap eU0 z.2 (levelDiscount φ eU1 eU2 z.1) ∈
        Icc (min 1 z.2) (max 1 z.2) :=
      roomValueMap_mem_Icc hz2pos hU00 hU01
        (levelDiscount_pos (w := z.1) hφ hU10 hU20)
        (levelDiscount_le_one hφ hU11 hU21)
    exact (Icc_min_max_subset_of_mem_chainRoomInterval hz2) hUpper
  · have hLower : roomValueMap eL0 v (levelDiscount φ eL1 eL2 z.2) ∈
        chainRoomInterval v :=
      roomValueMap_mem_Icc hv hL00 hL01
        (levelDiscount_pos (w := z.2) hφ hL10 hL20)
        (levelDiscount_le_one hφ hL11 hL21)
    exact hLower

/-- A positive product fixed point lies in the common rectangle. -/
theorem mem_chainProductDomain_of_pos_fixedPoint {φ : ℝ → ℝ} {eU0 eU1 eU2 eL0 eL1 eL2 v : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v)
    (hU00 : 0 < eU0) (hU01 : eU0 ≤ 1) (hU10 : 0 < eU1) (hU11 : eU1 ≤ 1)
    (hU20 : 0 < eU2) (hU21 : eU2 ≤ 1)
    (hL00 : 0 < eL0) (hL01 : eL0 ≤ 1) (hL10 : 0 < eL1) (hL11 : eL1 ≤ 1)
    (hL20 : 0 < eL2) (hL21 : eL2 ≤ 1)
    {wU wL : ℝ} (hwL : 0 < wL)
    (hfixedU : upperRoomMap φ eU0 eU1 eU2 wL wU = wU)
    (hfixedL : lowerRoomMap φ eL0 eL1 eL2 v wL = wL) :
    (wU, wL) ∈ chainProductDomain v := by
  rw [mem_chainProductDomain]
  constructor
  · have hLmem : wL ∈ chainRoomInterval v := by
      rw [← hfixedL]
      exact roomValueMap_mem_Icc hv hL00 hL01
        (levelDiscount_pos (w := wL) hφ hL10 hL20)
        (levelDiscount_le_one hφ hL11 hL21)
    have hUmem : wU ∈ Icc (min 1 wL) (max 1 wL) := by
      rw [← hfixedU]
      exact roomValueMap_mem_Icc hwL hU00 hU01
        (levelDiscount_pos (w := wU) hφ hU10 hU20)
        (levelDiscount_le_one hφ hU11 hU21)
    exact (Icc_min_max_subset_of_mem_chainRoomInterval hLmem) hUmem
  · have hLmem : wL ∈ chainRoomInterval v := by
      rw [← hfixedL]
      exact roomValueMap_mem_Icc hv hL00 hL01
        (levelDiscount_pos (w := wL) hφ hL10 hL20)
        (levelDiscount_le_one hφ hL11 hL21)
    exact hLmem

/-! ### Separable difference bounds and the sup-norm contraction -/

/-- Separate one-variable difference bounds for the lower map and for the two
arguments of the upper map. -/
def ChainProductLipschitz (φ : ℝ → ℝ)
    (eU0 eU1 eU2 eL0 eL1 eL2 v KL a b : ℝ) : Prop :=
  0 ≤ KL ∧ 0 ≤ a ∧ 0 ≤ b ∧
    (∀ x ∈ chainRoomInterval v, ∀ y ∈ chainRoomInterval v,
      dist (lowerRoomMap φ eL0 eL1 eL2 v x)
        (lowerRoomMap φ eL0 eL1 eL2 v y) ≤ KL * dist x y) ∧
    (∀ z ∈ chainRoomInterval v, ∀ z' ∈ chainRoomInterval v,
      ∀ w ∈ chainRoomInterval v,
        dist (upperRoomMap φ eU0 eU1 eU2 z w)
          (upperRoomMap φ eU0 eU1 eU2 z' w) ≤ a * dist z z') ∧
    (∀ z ∈ chainRoomInterval v, ∀ w ∈ chainRoomInterval v,
      ∀ w' ∈ chainRoomInterval v,
        dist (upperRoomMap φ eU0 eU1 eU2 z w)
          (upperRoomMap φ eU0 eU1 eU2 z w') ≤ b * dist w w')

/-- The upper component is jointly Lipschitz in `(z, w)` with constant `a + b`
in the sup norm. -/
theorem dist_upperRoomMap_le {φ : ℝ → ℝ} {eU0 eU1 eU2 v a b : ℝ}
    {z z' w w' : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hout : ∀ z ∈ chainRoomInterval v, ∀ z' ∈ chainRoomInterval v,
      ∀ w ∈ chainRoomInterval v,
        dist (upperRoomMap φ eU0 eU1 eU2 z w)
          (upperRoomMap φ eU0 eU1 eU2 z' w) ≤ a * dist z z')
    (hown : ∀ z ∈ chainRoomInterval v, ∀ w ∈ chainRoomInterval v,
      ∀ w' ∈ chainRoomInterval v,
        dist (upperRoomMap φ eU0 eU1 eU2 z w)
          (upperRoomMap φ eU0 eU1 eU2 z w') ≤ b * dist w w')
    (hz : z ∈ chainRoomInterval v) (hz' : z' ∈ chainRoomInterval v)
    (hw : w ∈ chainRoomInterval v) (hw' : w' ∈ chainRoomInterval v) :
    dist (upperRoomMap φ eU0 eU1 eU2 z w)
        (upperRoomMap φ eU0 eU1 eU2 z' w') ≤
      (a + b) * max (dist z z') (dist w w') := by
  have htri := dist_triangle (upperRoomMap φ eU0 eU1 eU2 z w)
    (upperRoomMap φ eU0 eU1 eU2 z' w)
    (upperRoomMap φ eU0 eU1 eU2 z' w')
  have h1 := hout z hz z' hz' w hw
  have h2 := hown z' hz' w hw w' hw'
  have hmax1 : dist z z' ≤ max (dist z z') (dist w w') := le_max_left _ _
  have hmax2 : dist w w' ≤ max (dist z z') (dist w w') := le_max_right _ _
  have hm1 := mul_le_mul_of_nonneg_left hmax1 ha
  have hm2 := mul_le_mul_of_nonneg_left hmax2 hb
  calc
    dist (upperRoomMap φ eU0 eU1 eU2 z w)
        (upperRoomMap φ eU0 eU1 eU2 z' w') ≤
        dist (upperRoomMap φ eU0 eU1 eU2 z w)
            (upperRoomMap φ eU0 eU1 eU2 z' w) +
          dist (upperRoomMap φ eU0 eU1 eU2 z' w)
            (upperRoomMap φ eU0 eU1 eU2 z' w') := htri
    _ ≤ a * dist z z' + b * dist w w' := add_le_add h1 h2
    _ ≤ a * max (dist z z') (dist w w') + b * max (dist z z') (dist w w') :=
        add_le_add hm1 hm2
    _ = (a + b) * max (dist z z') (dist w w') := by ring

/-- A simultaneous contraction predicate for the product map on the common
rectangle, in the product sup norm. -/
def ChainProductContractionOn (φ : ℝ → ℝ)
    (eU0 eU1 eU2 eL0 eL1 eL2 v K : ℝ) : Prop :=
  0 ≤ K ∧ K < 1 ∧
    ∀ z ∈ chainProductDomain v, ∀ z' ∈ chainProductDomain v,
      dist (chainProductMap φ eU0 eU1 eU2 eL0 eL1 eL2 v z)
        (chainProductMap φ eU0 eU1 eU2 eL0 eL1 eL2 v z') ≤ K * dist z z'

/-- Separate difference bounds give a sup-norm contraction of the product map,
with constant `max KL (a + b)`. -/
theorem chainProductContraction_of_lipschitz {φ : ℝ → ℝ}
    {eU0 eU1 eU2 eL0 eL1 eL2 v KL a b : ℝ}
    (hLip : ChainProductLipschitz φ eU0 eU1 eU2 eL0 eL1 eL2 v KL a b)
    (hKL1 : KL < 1) (hab : a + b < 1) :
    ChainProductContractionOn φ eU0 eU1 eU2 eL0 eL1 eL2 v
      (max KL (a + b)) := by
  rcases hLip with ⟨hKL0, ha0, hb0, hL, hUout, hUown⟩
  refine ⟨le_trans hKL0 (le_max_left _ _), max_lt hKL1 hab, ?_⟩
  intro z hz z' hz'
  rcases z with ⟨wU, wL⟩
  rcases z' with ⟨wU', wL'⟩
  have hz1 : wU ∈ chainRoomInterval v := hz.1
  have hz2 : wL ∈ chainRoomInterval v := hz.2
  have hz1' : wU' ∈ chainRoomInterval v := hz'.1
  have hz2' : wL' ∈ chainRoomInterval v := hz'.2
  have hSup : max (dist wL wL') (dist wU wU') =
      dist (wU, wL) (wU', wL') := by
    rw [Prod.dist_eq, max_comm]
  have hUpper : dist (upperRoomMap φ eU0 eU1 eU2 wL wU)
      (upperRoomMap φ eU0 eU1 eU2 wL' wU') ≤
      (a + b) * dist (wU, wL) (wU', wL') := by
    have h := dist_upperRoomMap_le (φ := φ) (eU0 := eU0) (eU1 := eU1) (eU2 := eU2)
      (v := v) (a := a) (b := b) (z := wL) (z' := wL') (w := wU) (w' := wU')
      ha0 hb0 hUout hUown hz2 hz2' hz1 hz1'
    simpa only [hSup] using h
  have hLower : dist (lowerRoomMap φ eL0 eL1 eL2 v wL)
      (lowerRoomMap φ eL0 eL1 eL2 v wL') ≤
      max KL (a + b) * dist (wU, wL) (wU', wL') := by
    have h := hL wL hz2 wL' hz2'
    have hsup : dist wL wL' ≤ dist (wU, wL) (wU', wL') := by
      rw [Prod.dist_eq]
      exact le_max_right _ _
    have hKle : KL ≤ max KL (a + b) := le_max_left _ _
    have hdnonneg : 0 ≤ dist (wU, wL) (wU', wL') := dist_nonneg
    have h1 : dist wL wL' ≤ dist (wU, wL) (wU', wL') := hsup
    calc
      dist (lowerRoomMap φ eL0 eL1 eL2 v wL)
          (lowerRoomMap φ eL0 eL1 eL2 v wL') ≤ KL * dist wL wL' := h
      _ ≤ KL * dist (wU, wL) (wU', wL') :=
          mul_le_mul_of_nonneg_left hsup hKL0
      _ ≤ max KL (a + b) * dist (wU, wL) (wU', wL') :=
          mul_le_mul_of_nonneg_right hKle hdnonneg
  have hUpper' : dist (upperRoomMap φ eU0 eU1 eU2 wL wU)
      (upperRoomMap φ eU0 eU1 eU2 wL' wU') ≤
      max KL (a + b) * dist (wU, wL) (wU', wL') := by
    have hle : a + b ≤ max KL (a + b) := le_max_right _ _
    have hdnonneg : 0 ≤ dist (wU, wL) (wU', wL') := dist_nonneg
    exact hUpper.trans (mul_le_mul_of_nonneg_right hle hdnonneg)
  change dist (upperRoomMap φ eU0 eU1 eU2 wL wU,
      lowerRoomMap φ eL0 eL1 eL2 v wL)
    (upperRoomMap φ eU0 eU1 eU2 wL' wU',
      lowerRoomMap φ eL0 eL1 eL2 v wL') ≤
      max KL (a + b) * dist (wU, wL) (wU', wL')
  rw [Prod.dist_eq, max_le_iff]
  exact ⟨hUpper', hLower⟩

/-! ### Banach uniqueness, existence and Picard bounds -/

/-- A contraction on the common rectangle has a unique fixed point. -/
theorem chainProductMap_fixedPoint_unique {φ : ℝ → ℝ}
    {eU0 eU1 eU2 eL0 eL1 eL2 v K : ℝ}
    (hcont : ChainProductContractionOn φ eU0 eU1 eU2 eL0 eL1 eL2 v K)
    {z z' : ℝ × ℝ} (hz : z ∈ chainProductDomain v) (hz' : z' ∈ chainProductDomain v)
    (hfix : IsFixedPt (chainProductMap φ eU0 eU1 eU2 eL0 eL1 eL2 v) z)
    (hfix' : IsFixedPt (chainProductMap φ eU0 eU1 eU2 eL0 eL1 eL2 v) z') :
    z = z' := by
  have hK0 := hcont.1
  have hK1 := hcont.2.1
  have hlip := hcont.2.2
  have h := hlip z hz z' hz'
  rw [hfix.eq, hfix'.eq] at h
  by_contra hne
  have hdpos : 0 < dist z z' := dist_pos.2 hne
  have hlt : K * dist z z' < dist z z' := by
    calc
      K * dist z z' < 1 * dist z z' := mul_lt_mul_of_pos_right hK1 hdpos
      _ = dist z z' := one_mul _
  exact lt_irrefl _ (h.trans_lt hlt)

/-- Iterates of a point in the rectangle converge geometrically to a fixed point;
more precisely, if `x ∈ S` and `y ∈ S` is any fixed point, the `n`-th iterate
approaches `y` at rate `K ^ n`. -/
theorem iterate_dist_fixedPoint_le {α : Type*} [MetricSpace α] {F : α → α}
    {S : Set α} {K : ℝ} (hK0 : 0 ≤ K)
    (hlip : ∀ x ∈ S, ∀ y ∈ S, dist (F x) (F y) ≤ K * dist x y)
    (hmaps : MapsTo F S S) {x y : α} (hx : x ∈ S) (hy : y ∈ S)
    (hfix : IsFixedPt F y) :
    ∀ n : ℕ, dist (F^[n] x) y ≤ K ^ n * dist x y := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      have hxmem : F^[n] x ∈ S := hmaps.iterate n hx
      rw [Function.iterate_succ_apply']
      have hstep := hlip (F^[n] x) hxmem y hy
      calc
        dist (F (F^[n] x)) y = dist (F (F^[n] x)) (F y) := by rw [hfix.eq]
        _ ≤ K * dist (F^[n] x) y := hstep
        _ ≤ K * (K ^ n * dist x y) := by
          exact mul_le_mul_of_nonneg_left ih hK0
        _ = K ^ (n + 1) * dist x y := by ring

/-- The standard a priori distance bound from an initial point to a fixed
point of a contraction. -/
theorem dist_fixedPoint_le_of_contraction {α : Type*} [MetricSpace α] {F : α → α}
    {S : Set α} {K : ℝ} (_hK0 : 0 ≤ K) (hK1 : K < 1)
    (hlip : ∀ x ∈ S, ∀ y ∈ S, dist (F x) (F y) ≤ K * dist x y)
    {x y : α} (hx : x ∈ S) (hy : y ∈ S) (hfix : IsFixedPt F y) :
    dist x y ≤ dist x (F x) / (1 - K) := by
  have htri : dist x y ≤ dist x (F x) + dist (F x) y :=
    dist_triangle x (F x) y
  have hstep := hlip x hx y hy
  rw [hfix.eq] at hstep
  have hpos : 0 < 1 - K := sub_pos.2 hK1
  have hmul : dist x y * (1 - K) ≤ dist x (F x) := by
    have h := hstep
    nlinarith
  exact (le_div_iff₀ hpos).2 hmul

/-- Picard iteration for a contracting product map: convergence, explicit
a priori/a posteriori error bounds and uniqueness on the common rectangle. -/
theorem chainProductMap_picard {φ : ℝ → ℝ} (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    {eU0 eU1 eU2 eL0 eL1 eL2 v K : ℝ} (hv : 0 < v)
    (hU00 : 0 < eU0) (hU01 : eU0 ≤ 1) (hU10 : 0 < eU1) (hU11 : eU1 ≤ 1)
    (hU20 : 0 < eU2) (hU21 : eU2 ≤ 1)
    (hL00 : 0 < eL0) (hL01 : eL0 ≤ 1) (hL10 : 0 < eL1) (hL11 : eL1 ≤ 1)
    (hL20 : 0 < eL2) (hL21 : eL2 ≤ 1)
    (hcont : ChainProductContractionOn φ eU0 eU1 eU2 eL0 eL1 eL2 v K)
    (z0 : ℝ × ℝ) (hz0 : z0 ∈ chainProductDomain v) :
    ∃ z ∈ chainProductDomain v,
      IsFixedPt (chainProductMap φ eU0 eU1 eU2 eL0 eL1 eL2 v) z ∧
      Tendsto (fun n : ℕ => (chainProductMap φ eU0 eU1 eU2 eL0 eL1 eL2 v)^[n] z0)
        atTop (𝓝 z) ∧
      (∀ n : ℕ, dist ((chainProductMap φ eU0 eU1 eU2 eL0 eL1 eL2 v)^[n] z0) z ≤
        dist z0 (chainProductMap φ eU0 eU1 eU2 eL0 eL1 eL2 v z0) * K ^ n / (1 - K)) ∧
      (∀ n : ℕ, dist ((chainProductMap φ eU0 eU1 eU2 eL0 eL1 eL2 v)^[n] z0) z ≤
        dist ((chainProductMap φ eU0 eU1 eU2 eL0 eL1 eL2 v)^[n] z0)
          ((chainProductMap φ eU0 eU1 eU2 eL0 eL1 eL2 v)^[n + 1] z0) / (1 - K)) ∧
      (∀ z' ∈ chainProductDomain v,
        IsFixedPt (chainProductMap φ eU0 eU1 eU2 eL0 eL1 eL2 v) z' → z' = z) := by
  let F := chainProductMap φ eU0 eU1 eU2 eL0 eL1 eL2 v
  let S := chainProductDomain v
  have hK0 := hcont.1
  have hK1 := hcont.2.1
  have hlip := hcont.2.2
  have hmaps : MapsTo F S S :=
    mapsTo_chainProductMap hφ hv hU00 hU01 hU10 hU11 hU20 hU21
      hL00 hL01 hL10 hL11 hL20 hL21
  have hKNN : (0 : ℝ) ≤ K := hK0
  have hcontractRestr : ContractingWith ⟨K, hKNN⟩ (hmaps.restrict F S S) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
    · exact_mod_cast hK1
    · intro x y
      change dist (F x.1) (F y.1) ≤ K * dist x.1 y.1
      exact hlip x.1 x.2 y.1 y.2
  have hcomplete : IsComplete S := (chainProductDomain_closed v).isComplete
  obtain ⟨z, hzS, hzfix, htend, _⟩ :=
    ContractingWith.exists_fixedPoint' (f := F) (K := ⟨K, hKNN⟩)
      hcomplete hmaps hcontractRestr hz0 (edist_ne_top _ _)
  refine ⟨z, hzS, hzfix, htend, ?_, ?_, ?_⟩
  · intro n
    have hiter := iterate_dist_fixedPoint_le hK0 hlip hmaps hz0 hzS hzfix n
    have hinit := dist_fixedPoint_le_of_contraction hK0 hK1 hlip hz0 hzS hzfix
    have hpow : 0 ≤ K ^ n := pow_nonneg hK0 n
    calc
      dist (F^[n] z0) z ≤ K ^ n * dist z0 z := hiter
      _ ≤ K ^ n * (dist z0 (F z0) / (1 - K)) := by
        exact mul_le_mul_of_nonneg_left hinit hpow
      _ = dist z0 (F z0) * K ^ n / (1 - K) := by ring
  · intro n
    have hxmem : F^[n] z0 ∈ S := hmaps.iterate n hz0
    have h := dist_fixedPoint_le_of_contraction hK0 hK1 hlip hxmem hzS hzfix
    rw [Function.iterate_succ_apply']
    exact h
  · intro z' hz'S hz'fix
    exact chainProductMap_fixedPoint_unique hcont hz'S hzS hz'fix hzfix

/-! ### Transfer to the two-room coupled chain -/

/-- Every coupled solution gives a positive fixed point of the simultaneous
product map. -/
theorem moveCoupledChain_productFixedPoint {φ : ℝ → ℝ}
    {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ} {p : Sit Unit Room → Bool → ℝ}
    {V : Unit → Sit Unit Room → ℝ} {L : Sit Unit Room → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hdU₁ : 0 ≤ dU₁) (hdU₂ : 0 ≤ dU₂)
    (hdL₁ : 0 ≤ dL₁) (hdL₂ : 0 ≤ dL₂)
    (hc : MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p V L) :
    IsFixedPt
      (chainProductMap φ (expFactor 1 dU₀) (expFactor 1 dU₁) (expFactor 1 dU₂)
        (expFactor 1 dL₀) (expFactor 1 dL₁) (expFactor 1 dL₂) v)
      (lowValues 1 L upHome, lowValues 1 L downHome) := by
  obtain ⟨_, _, hfixedL, hfixedU⟩ :=
    moveCoupledChain_fixedPoints hφ hdU₁ hdU₂ hdL₁ hdL₂ hc
  exact (isFixedPt_chainProductMap_iff _).2 ⟨hfixedU, hfixedL⟩

/-- The pair of low values of a coupled solution lies in the common rectangle. -/
theorem moveCoupledChain_productFixedPoint_mem_domain {φ : ℝ → ℝ}
    {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ} {p : Sit Unit Room → Bool → ℝ}
    {V : Unit → Sit Unit Room → ℝ} {L : Sit Unit Room → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v)
    (hdU₀ : 0 ≤ dU₀) (hdU₁ : 0 ≤ dU₁) (hdU₂ : 0 ≤ dU₂)
    (hdL₀ : 0 ≤ dL₀) (hdL₁ : 0 ≤ dL₁) (hdL₂ : 0 ≤ dL₂)
    (hc : MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p V L) :
    (lowValues 1 L upHome, lowValues 1 L downHome) ∈ chainProductDomain v := by
  obtain ⟨hwU, hwL, hfixedL, hfixedU⟩ :=
    moveCoupledChain_fixedPoints hφ hdU₁ hdU₂ hdL₁ hdL₂ hc
  exact mem_chainProductDomain_of_pos_fixedPoint hφ hv
    (expFactor_pos 1 dU₀) (expFactor_one_le_one hdU₀)
    (expFactor_pos 1 dU₁) (expFactor_one_le_one hdU₁)
    (expFactor_pos 1 dU₂) (expFactor_one_le_one hdU₂)
    (expFactor_pos 1 dL₀) (expFactor_one_le_one hdL₀)
    (expFactor_pos 1 dL₁) (expFactor_one_le_one hdL₁)
    (expFactor_pos 1 dL₂) (expFactor_one_le_one hdL₂) hwL hfixedU hfixedL

/-! ### Fixed points and Picard iteration directly for `MoveCoupledChain` -/

/-- A fixed point of the simultaneous product map on the common rectangle,
with the six discounts written as `expFactor 1 d`, yields a canonical coupled
chain solution. -/
theorem moveCoupledChain_of_productFixedPoint {φ : ℝ → ℝ}
    {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ} {z : ℝ × ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v)
    (hdU₁ : 0 ≤ dU₁) (hdU₂ : 0 ≤ dU₂)
    (hdL₁ : 0 ≤ dL₁) (hdL₂ : 0 ≤ dL₂)
    (hz : z ∈ chainProductDomain v)
    (hfix : IsFixedPt
      (chainProductMap φ (expFactor 1 dU₀) (expFactor 1 dU₁) (expFactor 1 dU₂)
        (expFactor 1 dL₀) (expFactor 1 dL₁) (expFactor 1 dL₂) v) z) :
    MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v
      chainUniformPolicy chainUnitCounts (canonicalChainLevel v z.2 z.1) := by
  have ha : 0 < min 1 v := lt_min zero_lt_one hv
  have hwU : 0 < z.1 := ha.trans_le hz.1.1
  have hwL : 0 < z.2 := ha.trans_le hz.2.1
  have hcomp := (isFixedPt_chainProductMap_iff z).1 hfix
  exact moveCoupledChain_of_fixedPoints hφ hdU₁ hdU₂ hdL₁ hdL₂ hv hwL hwU
    hcomp.2 hcomp.1

/-- A product contraction gives a canonical coupled chain solution, plus
convergence of Picard iteration from any point of the common rectangle and the
standard a priori and a posteriori error bounds. -/
theorem moveCoupledChain_picard_of_productContraction {φ : ℝ → ℝ}
    {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v K : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v)
    (hdU₀ : 0 ≤ dU₀) (hdU₁ : 0 ≤ dU₁) (hdU₂ : 0 ≤ dU₂)
    (hdL₀ : 0 ≤ dL₀) (hdL₁ : 0 ≤ dL₁) (hdL₂ : 0 ≤ dL₂)
    (hcont : ChainProductContractionOn φ
      (expFactor 1 dU₀) (expFactor 1 dU₁) (expFactor 1 dU₂)
      (expFactor 1 dL₀) (expFactor 1 dL₁) (expFactor 1 dL₂) v K)
    (z0 : ℝ × ℝ) (hz0 : z0 ∈ chainProductDomain v) :
    ∃ z ∈ chainProductDomain v,
      0 < z.1 ∧ 0 < z.2 ∧
      MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v
        chainUniformPolicy chainUnitCounts (canonicalChainLevel v z.2 z.1) ∧
      IsFixedPt
        (chainProductMap φ (expFactor 1 dU₀) (expFactor 1 dU₁) (expFactor 1 dU₂)
          (expFactor 1 dL₀) (expFactor 1 dL₁) (expFactor 1 dL₂) v) z ∧
      Tendsto (fun n : ℕ =>
          (chainProductMap φ (expFactor 1 dU₀) (expFactor 1 dU₁) (expFactor 1 dU₂)
            (expFactor 1 dL₀) (expFactor 1 dL₁) (expFactor 1 dL₂) v)^[n] z0)
        atTop (𝓝 z) ∧
      (∀ n : ℕ, dist
          ((chainProductMap φ (expFactor 1 dU₀) (expFactor 1 dU₁) (expFactor 1 dU₂)
            (expFactor 1 dL₀) (expFactor 1 dL₁) (expFactor 1 dL₂) v)^[n] z0) z ≤
        dist z0
          (chainProductMap φ (expFactor 1 dU₀) (expFactor 1 dU₁) (expFactor 1 dU₂)
            (expFactor 1 dL₀) (expFactor 1 dL₁) (expFactor 1 dL₂) v z0) * K ^ n / (1 - K)) ∧
      (∀ n : ℕ, dist
          ((chainProductMap φ (expFactor 1 dU₀) (expFactor 1 dU₁) (expFactor 1 dU₂)
            (expFactor 1 dL₀) (expFactor 1 dL₁) (expFactor 1 dL₂) v)^[n] z0) z ≤
        dist
          ((chainProductMap φ (expFactor 1 dU₀) (expFactor 1 dU₁) (expFactor 1 dU₂)
            (expFactor 1 dL₀) (expFactor 1 dL₁) (expFactor 1 dL₂) v)^[n] z0)
          ((chainProductMap φ (expFactor 1 dU₀) (expFactor 1 dU₁) (expFactor 1 dU₂)
            (expFactor 1 dL₀) (expFactor 1 dL₁) (expFactor 1 dL₂) v)^[n + 1] z0) /
            (1 - K)) := by
  obtain ⟨z, hz, hfix, htend, ha, hb, huniq⟩ :=
    chainProductMap_picard hφ hv
      (expFactor_pos 1 dU₀) (expFactor_one_le_one hdU₀)
      (expFactor_pos 1 dU₁) (expFactor_one_le_one hdU₁)
      (expFactor_pos 1 dU₂) (expFactor_one_le_one hdU₂)
      (expFactor_pos 1 dL₀) (expFactor_one_le_one hdL₀)
      (expFactor_pos 1 dL₁) (expFactor_one_le_one hdL₁)
      (expFactor_pos 1 dL₂) (expFactor_one_le_one hdL₂) hcont z0 hz0
  have ha' : 0 < min 1 v := lt_min zero_lt_one hv
  have hwU : 0 < z.1 := ha'.trans_le hz.1.1
  have hwL : 0 < z.2 := ha'.trans_le hz.2.1
  exact ⟨z, hz, hwU, hwL,
    moveCoupledChain_of_productFixedPoint hφ hv hdU₁ hdU₂ hdL₁ hdL₂ hz hfix,
    hfix, htend, ha, hb⟩

/-- Existence of a canonical coupled chain from a product contraction, without
needing continuity of `φ` (the contraction hypothesis already provides the
fixed point). -/
theorem moveCoupledChain_exists_of_productContraction {φ : ℝ → ℝ}
    {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v K : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v)
    (hdU₀ : 0 ≤ dU₀) (hdU₁ : 0 ≤ dU₁) (hdU₂ : 0 ≤ dU₂)
    (hdL₀ : 0 ≤ dL₀) (hdL₁ : 0 ≤ dL₁) (hdL₂ : 0 ≤ dL₂)
    (hcont : ChainProductContractionOn φ
      (expFactor 1 dU₀) (expFactor 1 dU₁) (expFactor 1 dU₂)
      (expFactor 1 dL₀) (expFactor 1 dL₁) (expFactor 1 dL₂) v K) :
    ∃ p V L, MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p V L := by
  obtain ⟨z, hz, hwU, hwL, hc, _⟩ :=
    moveCoupledChain_picard_of_productContraction hφ hv hdU₀ hdU₁ hdU₂
      hdL₀ hdL₁ hdL₂ hcont (1, 1) (one_one_mem_chainProductDomain v)
  exact ⟨chainUniformPolicy, chainUnitCounts, canonicalChainLevel v z.2 z.1, hc⟩

/-- Uniqueness of the low values of two coupled chain solutions from a product
contraction on the common rectangle. -/
theorem moveCoupledChain_lowValues_unique_of_productContraction {φ : ℝ → ℝ}
    {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v K : ℝ}
    {p p' : Sit Unit Room → Bool → ℝ}
    {V V' : Unit → Sit Unit Room → ℝ} {L L' : Sit Unit Room → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v)
    (hdU₀ : 0 ≤ dU₀) (hdU₁ : 0 ≤ dU₁) (hdU₂ : 0 ≤ dU₂)
    (hdL₀ : 0 ≤ dL₀) (hdL₁ : 0 ≤ dL₁) (hdL₂ : 0 ≤ dL₂)
    (hcont : ChainProductContractionOn φ
      (expFactor 1 dU₀) (expFactor 1 dU₁) (expFactor 1 dU₂)
      (expFactor 1 dL₀) (expFactor 1 dL₁) (expFactor 1 dL₂) v K)
    (hc : MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p V L)
    (hc' : MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p' V' L') :
    lowValues 1 L downHome = lowValues 1 L' downHome ∧
      lowValues 1 L upHome = lowValues 1 L' upHome := by
  let F := chainProductMap φ (expFactor 1 dU₀) (expFactor 1 dU₁) (expFactor 1 dU₂)
    (expFactor 1 dL₀) (expFactor 1 dL₁) (expFactor 1 dL₂) v
  have hz := moveCoupledChain_productFixedPoint_mem_domain hφ hv hdU₀ hdU₁ hdU₂
    hdL₀ hdL₁ hdL₂ hc
  have hz' := moveCoupledChain_productFixedPoint_mem_domain hφ hv hdU₀ hdU₁ hdU₂
    hdL₀ hdL₁ hdL₂ hc'
  have hfix := moveCoupledChain_productFixedPoint hφ hdU₁ hdU₂ hdL₁ hdL₂ hc
  have hfix' := moveCoupledChain_productFixedPoint hφ hdU₁ hdU₂ hdL₁ hdL₂ hc'
  have heq : (lowValues 1 L upHome, lowValues 1 L downHome) =
      (lowValues 1 L' upHome, lowValues 1 L' downHome) :=
    chainProductMap_fixedPoint_unique hcont hz hz' hfix hfix'
  exact ⟨congrArg Prod.snd heq, congrArg Prod.fst heq⟩

/-- A product contraction gives uniqueness of levels on all three situations and
of the policies at both move situations. -/
theorem moveCoupledChain_unique_on_places_of_productContraction {φ : ℝ → ℝ}
    {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v K : ℝ}
    {p p' : Sit Unit Room → Bool → ℝ}
    {V V' : Unit → Sit Unit Room → ℝ} {L L' : Sit Unit Room → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v)
    (hdU₀ : 0 ≤ dU₀) (hdU₁ : 0 ≤ dU₁) (hdU₂ : 0 ≤ dU₂)
    (hdL₀ : 0 ≤ dL₀) (hdL₁ : 0 ≤ dL₁) (hdL₂ : 0 ≤ dL₂)
    (hcont : ChainProductContractionOn φ
      (expFactor 1 dU₀) (expFactor 1 dU₁) (expFactor 1 dU₂)
      (expFactor 1 dL₀) (expFactor 1 dL₁) (expFactor 1 dL₂) v K)
    (hc : MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p V L)
    (hc' : MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p' V' L') :
    (∀ s ∈ places, L s = L' s) ∧
      (∀ a, p upHome a = p' upHome a) ∧
      (∀ a, p downHome a = p' downHome a) := by
  obtain ⟨hdown, hup⟩ :=
    moveCoupledChain_lowValues_unique_of_productContraction hφ hv hdU₀ hdU₁ hdU₂
      hdL₀ hdL₁ hdL₂ hcont hc hc'
  have hlevelU : L upHome = L' upHome := lowOf_inj one_ne_zero hup
  have hlevelL : L downHome = L' downHome := lowOf_inj one_ne_zero hdown
  have hlevelA : L away = L' away := lowOf_inj one_ne_zero
    ((moveCoupledChain_lowValues_away hc).trans (moveCoupledChain_lowValues_away hc').symm)
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    rcases eq_or hs with rfl | rfl | rfl
    · exact hlevelU
    · exact hlevelL
    · exact hlevelA
  · intro a
    exact (moveCoupledChain_policy_up_eq_half hc a).trans
      (moveCoupledChain_policy_up_eq_half hc' a).symm
  · intro a
    exact (moveCoupledChain_policy_down_eq_half hc a).trans
      (moveCoupledChain_policy_down_eq_half hc' a).symm


/-- For canonical chain values, coupling is equivalent to being a fixed point of
the simultaneous product map. -/
theorem moveCoupledChain_canonical_iff_productFixedPoint {φ : ℝ → ℝ}
    {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v wL wU : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hdU₁ : 0 ≤ dU₁) (hdU₂ : 0 ≤ dU₂)
    (hdL₁ : 0 ≤ dL₁) (hdL₂ : 0 ≤ dL₂) (hv : 0 < v) (hwL : 0 < wL) (hwU : 0 < wU) :
    MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v
        chainUniformPolicy chainUnitCounts (canonicalChainLevel v wL wU) ↔
      IsFixedPt
        (chainProductMap φ (expFactor 1 dU₀) (expFactor 1 dU₁) (expFactor 1 dU₂)
          (expFactor 1 dL₀) (expFactor 1 dL₁) (expFactor 1 dL₂) v) (wU, wL) := by
  rw [moveCoupledChain_canonical_iff_fixedPoints hφ hdU₁ hdU₂ hdL₁ hdL₂ hv hwL hwU,
    isFixedPt_chainProductMap_iff]
  constructor
  · rintro ⟨hL, hU⟩
    exact ⟨hU, hL⟩
  · rintro ⟨hU, hL⟩
    exact ⟨hL, hU⟩

/-- Two positive product fixed points coincide under a product contraction. -/
theorem chainProductMap_fixedPoint_unique_of_pos {φ : ℝ → ℝ}
    {eU0 eU1 eU2 eL0 eL1 eL2 v K : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v)
    (hU00 : 0 < eU0) (hU01 : eU0 ≤ 1) (hU10 : 0 < eU1) (hU11 : eU1 ≤ 1)
    (hU20 : 0 < eU2) (hU21 : eU2 ≤ 1)
    (hL00 : 0 < eL0) (hL01 : eL0 ≤ 1) (hL10 : 0 < eL1) (hL11 : eL1 ≤ 1)
    (hL20 : 0 < eL2) (hL21 : eL2 ≤ 1)
    (hcont : ChainProductContractionOn φ eU0 eU1 eU2 eL0 eL1 eL2 v K)
    {z z' : ℝ × ℝ} (_hzU : 0 < z.1) (hzL : 0 < z.2)
    (_hzU' : 0 < z'.1) (hzL' : 0 < z'.2)
    (hfix : IsFixedPt (chainProductMap φ eU0 eU1 eU2 eL0 eL1 eL2 v) z)
    (hfix' : IsFixedPt (chainProductMap φ eU0 eU1 eU2 eL0 eL1 eL2 v) z') :
    z = z' := by
  have hcomp := (isFixedPt_chainProductMap_iff z).1 hfix
  have hcomp' := (isFixedPt_chainProductMap_iff z').1 hfix'
  have hz := mem_chainProductDomain_of_pos_fixedPoint hφ hv
    hU00 hU01 hU10 hU11 hU20 hU21 hL00 hL01 hL10 hL11 hL20 hL21 hzL hcomp.1 hcomp.2
  have hz' := mem_chainProductDomain_of_pos_fixedPoint hφ hv
    hU00 hU01 hU10 hU11 hU20 hU21 hL00 hL01 hL10 hL11 hL20 hL21 hzL' hcomp'.1 hcomp'.2
  exact chainProductMap_fixedPoint_unique hcont hz hz' hfix hfix'


/-! ### The unit-duration constant-half chain -/

theorem halfChainDiscount_lt_one : halfChainDiscount < 1 := by
  unfold halfChainDiscount expFactor
  rw [Real.exp_lt_one_iff]
  norm_num

theorem halfChainSlope_nonneg :
    0 ≤ halfChainDiscount / (2 - halfChainDiscount) :=
  div_nonneg halfChainDiscount_pos.le two_sub_halfChainDiscount_pos.le

theorem halfChainSlope_lt_one :
    halfChainDiscount / (2 - halfChainDiscount) < 1 := by
  rw [div_lt_one two_sub_halfChainDiscount_pos]
  linarith [halfChainDiscount_lt_one]

theorem lowerRoomMap_constantHalf_unit_eq (v w : ℝ) :
    lowerRoomMap constantHalf halfChainDiscount halfChainDiscount halfChainDiscount v w =
      1 + halfChainDiscount * (v - 1) / (2 - halfChainDiscount) :=
  selfRoomMap_constantHalf_unit v w

theorem upperRoomMap_constantHalf_unit_eq (z w : ℝ) :
    upperRoomMap constantHalf halfChainDiscount halfChainDiscount halfChainDiscount z w =
      1 + halfChainDiscount * (z - 1) / (2 - halfChainDiscount) :=
  selfRoomMap_constantHalf_unit z w

/-- Exact Lipschitz estimate for the affine upper map in its outside value. -/
theorem dist_constantHalf_affine_le (z z' : ℝ) :
    dist (1 + halfChainDiscount * (z - 1) / (2 - halfChainDiscount))
        (1 + halfChainDiscount * (z' - 1) / (2 - halfChainDiscount)) ≤
      (halfChainDiscount / (2 - halfChainDiscount)) * dist z z' := by
  have hd : 0 < 2 - halfChainDiscount := two_sub_halfChainDiscount_pos
  have hc : 0 ≤ halfChainDiscount / (2 - halfChainDiscount) := halfChainSlope_nonneg
  rw [Real.dist_eq, Real.dist_eq]
  have hdiff : (1 + halfChainDiscount * (z - 1) / (2 - halfChainDiscount)) -
      (1 + halfChainDiscount * (z' - 1) / (2 - halfChainDiscount)) =
      (halfChainDiscount / (2 - halfChainDiscount)) * (z - z') := by
    field_simp [hd.ne']
    ring
  rw [hdiff, abs_mul, abs_of_nonneg hc]

/-- The unit-duration constant-half product map is Lipschitz in the sup norm
with constant `halfChainDiscount / (2 - halfChainDiscount)` for every edge value
`v`. -/
theorem chainProductLipschitz_constantHalf_unit (v : ℝ) :
    ChainProductLipschitz constantHalf
      halfChainDiscount halfChainDiscount halfChainDiscount
      halfChainDiscount halfChainDiscount halfChainDiscount v
      0 (halfChainDiscount / (2 - halfChainDiscount)) 0 := by
  refine ⟨le_refl 0, halfChainSlope_nonneg, le_refl 0, ?_, ?_, ?_⟩
  · intro x _hx y _hy
    simp [lowerRoomMap_constantHalf_unit_eq]
  · intro z _hz z' _hz' w _hw
    simp only [upperRoomMap_constantHalf_unit_eq]
    exact dist_constantHalf_affine_le z z'
  · intro z _hz w _hw w' _hw'
    simp [upperRoomMap_constantHalf_unit_eq]

/-- The simultaneous product map for the unit-duration constant-half chain is
a contraction on the common rectangle with constant
`halfChainDiscount / (2 - halfChainDiscount)`. -/
theorem chainProductContraction_constantHalf_unit (v : ℝ) :
    ChainProductContractionOn constantHalf
      halfChainDiscount halfChainDiscount halfChainDiscount
      halfChainDiscount halfChainDiscount halfChainDiscount v
      (halfChainDiscount / (2 - halfChainDiscount)) := by
  have hcont := chainProductContraction_of_lipschitz
    (chainProductLipschitz_constantHalf_unit v) zero_lt_one
    (by simpa using halfChainSlope_lt_one)
  have hmax : max (0 : ℝ) (halfChainDiscount / (2 - halfChainDiscount)) =
      halfChainDiscount / (2 - halfChainDiscount) :=
    max_eq_right halfChainSlope_nonneg
  simpa [hmax] using hcont

/-- The explicit half-chain pair `(halfChainUpperValue, halfChainLowerValue)` is
the product fixed point for edge value two. -/
theorem constantHalf_unit_edge_two_productFixedPoint :
    IsFixedPt
      (chainProductMap constantHalf halfChainDiscount halfChainDiscount halfChainDiscount
        halfChainDiscount halfChainDiscount halfChainDiscount 2)
      (halfChainUpperValue, halfChainLowerValue) := by
  rw [isFixedPt_chainProductMap_iff]
  exact ⟨halfChainUpperValue_fixed, halfChainLowerValue_fixed⟩

/-- The explicit canonical coupled chain solution at edge value two. -/
theorem constantHalf_unit_edge_two_moveCoupledChain :
    MoveCoupledChain constantHalf 1 1 1 1 1 1 2
      chainUniformPolicy chainUnitCounts
      (canonicalChainLevel 2 halfChainLowerValue halfChainUpperValue) := by
  have hφ : ∀ x, constantHalf x ∈ Icc (0 : ℝ) 1 := by
    intro x
    norm_num [constantHalf]
  exact moveCoupledChain_of_fixedPoints hφ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) halfChainLowerValue_pos halfChainUpperValue_pos
    halfChainLowerValue_fixed halfChainUpperValue_fixed

/-- For unit durations and edge value two, Picard iteration of the constant-half
product map starting at `(1, 1)` converges to the explicit pair
`(halfChainUpperValue, halfChainLowerValue)`, with explicit geometric a priori
and a posteriori error bounds. -/
theorem constantHalf_unit_edge_two_picard :
    Tendsto (fun n : ℕ =>
        (chainProductMap constantHalf halfChainDiscount halfChainDiscount halfChainDiscount
          halfChainDiscount halfChainDiscount halfChainDiscount 2)^[n] ((1 : ℝ), (1 : ℝ)))
        atTop (𝓝 (halfChainUpperValue, halfChainLowerValue)) ∧
      (∀ n : ℕ, dist
          ((chainProductMap constantHalf halfChainDiscount halfChainDiscount halfChainDiscount
            halfChainDiscount halfChainDiscount halfChainDiscount 2)^[n] ((1 : ℝ), (1 : ℝ)))
          (halfChainUpperValue, halfChainLowerValue) ≤
        dist ((1 : ℝ), (1 : ℝ))
          (chainProductMap constantHalf halfChainDiscount halfChainDiscount halfChainDiscount
            halfChainDiscount halfChainDiscount halfChainDiscount 2 ((1 : ℝ), (1 : ℝ))) *
          (halfChainDiscount / (2 - halfChainDiscount)) ^ n /
          (1 - halfChainDiscount / (2 - halfChainDiscount))) ∧
      (∀ n : ℕ, dist
          ((chainProductMap constantHalf halfChainDiscount halfChainDiscount halfChainDiscount
            halfChainDiscount halfChainDiscount halfChainDiscount 2)^[n] ((1 : ℝ), (1 : ℝ)))
          (halfChainUpperValue, halfChainLowerValue) ≤
        dist
          ((chainProductMap constantHalf halfChainDiscount halfChainDiscount halfChainDiscount
            halfChainDiscount halfChainDiscount halfChainDiscount 2)^[n] ((1 : ℝ), (1 : ℝ)))
          ((chainProductMap constantHalf halfChainDiscount halfChainDiscount halfChainDiscount
            halfChainDiscount halfChainDiscount halfChainDiscount 2)^[n + 1] ((1 : ℝ), (1 : ℝ))) /
          (1 - halfChainDiscount / (2 - halfChainDiscount))) := by
  have hφ : ∀ x, constantHalf x ∈ Icc (0 : ℝ) 1 := by
    intro x
    norm_num [constantHalf]
  have hcont := chainProductContraction_constantHalf_unit 2
  obtain ⟨z, hz, hfix, htend, ha, hb, huniq⟩ :=
    chainProductMap_picard hφ (by norm_num : (0 : ℝ) < 2)
      halfChainDiscount_pos halfChainDiscount_le_one
      halfChainDiscount_pos halfChainDiscount_le_one
      halfChainDiscount_pos halfChainDiscount_le_one
      halfChainDiscount_pos halfChainDiscount_le_one
      halfChainDiscount_pos halfChainDiscount_le_one
      halfChainDiscount_pos halfChainDiscount_le_one
      hcont ((1 : ℝ), (1 : ℝ)) (one_one_mem_chainProductDomain 2)
  have hzStar : (halfChainUpperValue, halfChainLowerValue) ∈ chainProductDomain 2 := by
    exact mem_chainProductDomain_of_pos_fixedPoint hφ (by norm_num : (0 : ℝ) < 2)
      halfChainDiscount_pos halfChainDiscount_le_one
      halfChainDiscount_pos halfChainDiscount_le_one
      halfChainDiscount_pos halfChainDiscount_le_one
      halfChainDiscount_pos halfChainDiscount_le_one
      halfChainDiscount_pos halfChainDiscount_le_one
      halfChainDiscount_pos halfChainDiscount_le_one
      halfChainLowerValue_pos halfChainUpperValue_fixed halfChainLowerValue_fixed
  have hfixStar := constantHalf_unit_edge_two_productFixedPoint
  have hzEq : z = (halfChainUpperValue, halfChainLowerValue) :=
    chainProductMap_fixedPoint_unique hcont hz hzStar hfix hfixStar
  subst z
  exact ⟨htend, ha, hb⟩


end SafeAgents.OpenHier.ChainProductContraction

import Trial.Rules.EndlessChainGeneralProductContraction
import Trial.Rules.EndlessChainGeneralLadder
import Trial.Rules.EndlessChainNonunique
import Trial.Rules.EndlessFixedPointInversion
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Scalar fixed points for a cyclic level-reading arrangement

The rooms are indexed by `Fin n`; `finRotate n` is the successor modulo `n`.
This file is intentionally independent of the concrete `OpenHier` coupling.  It
contains the cyclic product map, its invariant box, contraction/Picard results,
and the uniform-discount calculation.  In particular, the outside value in a
cyclic room equation is the *next room's* value, not a fixed external edge value.
-/

namespace SafeAgents.OpenHier.CyclicScalarFixedPoints

open Set Filter Topology Function
open SafeAgents OpenHier
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel
open SafeAgents.OpenHier.ChainProductContraction
open SafeAgents.OpenHier.GeneralChainLadder
open SafeAgents.OpenHier.ChainNonunique
open SafeAgents.OpenHier.FixedPointInversion

/-- Scalar data for a cyclic arrangement.  The `e` fields are discounts; use
`ofDurations` to obtain them from durations. -/
structure CyclicScalarData (n : ℕ) where
  φ : ℝ → ℝ
  e₀ : Fin n → ℝ
  e₁ : Fin n → ℝ
  e₂ : Fin n → ℝ

/-- Install duration data at unit discount rate. -/
noncomputable def CyclicScalarData.ofDurations {n : ℕ} (φ : ℝ → ℝ)
    (d₀ d₁ d₂ : Fin n → ℝ) : CyclicScalarData n :=
  ⟨φ, fun i => SafeAgents.expFactor 1 (d₀ i),
    fun i => SafeAgents.expFactor 1 (d₁ i),
    fun i => SafeAgents.expFactor 1 (d₂ i)⟩

/-- The standard probability and discount bounds for cyclic scalar data. -/
def CyclicScalarBounds {n : ℕ} (D : CyclicScalarData n) : Prop :=
  (∀ x, D.φ x ∈ Icc (0 : ℝ) 1) ∧
    (∀ i, 0 < D.e₀ i) ∧ (∀ i, D.e₀ i ≤ 1) ∧
    (∀ i, 0 < D.e₁ i) ∧ (∀ i, D.e₁ i ≤ 1) ∧
    (∀ i, 0 < D.e₂ i) ∧ (∀ i, D.e₂ i ≤ 1)

/-- Nonnegative durations give the standard cyclic scalar bounds. -/
theorem cyclicScalarBounds_ofDurations {n : ℕ} {φ : ℝ → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) {d₀ d₁ d₂ : Fin n → ℝ}
    (hd₀ : ∀ i, 0 ≤ d₀ i) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i) :
    CyclicScalarBounds (CyclicScalarData.ofDurations φ d₀ d₁ d₂) := by
  refine ⟨hφ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact SafeAgents.expFactor_pos 1 (d₀ i)
  · intro i; exact expFactor_one_le_one (hd₀ i)
  · intro i; exact SafeAgents.expFactor_pos 1 (d₁ i)
  · intro i; exact expFactor_one_le_one (hd₁ i)
  · intro i; exact SafeAgents.expFactor_pos 1 (d₂ i)
  · intro i; exact expFactor_one_le_one (hd₂ i)

/-- One room update, with the outside and own values explicit. -/
noncomputable def cyclicRoomMap {n : ℕ} (D : CyclicScalarData n) (i : Fin n)
    (outside own : ℝ) : ℝ :=
  selfRoomMap D.φ (D.e₀ i) (D.e₁ i) (D.e₂ i) outside own

/-- The simultaneous cyclic product map.  `finRotate n i` is `i+1 mod n`. -/
noncomputable def cyclicProductMap {n : ℕ} (D : CyclicScalarData n)
    (z : Fin n → ℝ) : Fin n → ℝ :=
  fun i => cyclicRoomMap D i (z (finRotate n i)) (z i)

@[simp] theorem cyclicProductMap_apply {n : ℕ} (D : CyclicScalarData n)
    (z : Fin n → ℝ) (i : Fin n) :
    cyclicProductMap D z i =
      selfRoomMap D.φ (D.e₀ i) (D.e₁ i) (D.e₂ i) (z (finRotate n i)) (z i) := rfl

/-- The common positive box, parameterized by an arbitrary positive scale `v`.
The scale is only used to choose the box; it is not an edge value in the map. -/
def cyclicDomain {n : ℕ} (v : ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun _ => chainRoomInterval v

theorem mem_cyclicDomain {n : ℕ} {v : ℝ} {z : Fin n → ℝ} :
    z ∈ cyclicDomain (n := n) v ↔ ∀ i, z i ∈ chainRoomInterval v := by
  simp [cyclicDomain, Set.mem_pi]

theorem one_mem_cyclicDomain {n : ℕ} (v : ℝ) :
    (fun _ : Fin n => (1 : ℝ)) ∈ cyclicDomain (n := n) v := by
  rw [mem_cyclicDomain]
  intro i
  exact one_mem_chainRoomInterval v

theorem cyclicDomain_nonempty {n : ℕ} (v : ℝ) :
    (cyclicDomain (n := n) v).Nonempty :=
  ⟨fun _ => 1, one_mem_cyclicDomain v⟩

theorem cyclicDomain_closed {n : ℕ} (v : ℝ) :
    IsClosed (cyclicDomain (n := n) v) := by
  unfold cyclicDomain
  exact isClosed_set_pi fun _ _ => isClosed_Icc

/-- Fixed points are exactly the cyclic scalar recurrence. -/
theorem isFixedPt_cyclicProductMap_iff {n : ℕ} {D : CyclicScalarData n}
    {z : Fin n → ℝ} :
    IsFixedPt (cyclicProductMap D) z ↔
      ∀ i, selfRoomMap D.φ (D.e₀ i) (D.e₁ i) (D.e₂ i)
        (z (finRotate n i)) (z i) = z i := by
  constructor
  · intro h i
    exact congrFun h.eq i
  · intro h
    apply funext
    intro i
    exact h i

/-- The duration form of the fixed-point characterization. -/
theorem isFixedPt_cyclicProductMap_ofDurations_iff {n : ℕ} {φ : ℝ → ℝ}
    {d₀ d₁ d₂ : Fin n → ℝ} {z : Fin n → ℝ} :
    IsFixedPt (cyclicProductMap (CyclicScalarData.ofDurations φ d₀ d₁ d₂)) z ↔
      ∀ i, selfRoomMap φ (SafeAgents.expFactor 1 (d₀ i))
        (SafeAgents.expFactor 1 (d₁ i)) (SafeAgents.expFactor 1 (d₂ i))
        (z (finRotate n i)) (z i) = z i := by
  exact isFixedPt_cyclicProductMap_iff

/-- The cyclic product map preserves every common box whose scale is positive. -/
theorem mapsTo_cyclicProductMap {n : ℕ} {D : CyclicScalarData n}
    (hD : CyclicScalarBounds D) {v : ℝ} (hv : 0 < v) :
    MapsTo (cyclicProductMap D) (cyclicDomain v) (cyclicDomain v) := by
  rcases hD with ⟨hφ, he₀0, he₀1, he₁0, he₁1, he₂0, he₂1⟩
  intro z hz
  rw [mem_cyclicDomain] at hz ⊢
  intro i
  have hout : z (finRotate n i) ∈ chainRoomInterval v := hz (finRotate n i)
  have houtpos : 0 < z (finRotate n i) :=
    (lt_min zero_lt_one hv).trans_le hout.1
  have hroom : roomValueMap (D.e₀ i) (z (finRotate n i))
      (levelDiscount D.φ (D.e₁ i) (D.e₂ i) (z i)) ∈
        Icc (min 1 (z (finRotate n i))) (max 1 (z (finRotate n i))) :=
    roomValueMap_mem_Icc houtpos (he₀0 i) (he₀1 i)
      (levelDiscount_pos (w := z i) hφ (he₁0 i) (he₂0 i))
      (levelDiscount_le_one hφ (he₁1 i) (he₂1 i))
  exact (Icc_min_max_subset_of_mem_chainRoomInterval hout) hroom

/-- Duration data also preserve the common box. -/
theorem mapsTo_cyclicProductMap_ofDurations {n : ℕ} {φ : ℝ → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) {d₀ d₁ d₂ : Fin n → ℝ}
    (hd₀ : ∀ i, 0 ≤ d₀ i) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    {v : ℝ} (hv : 0 < v) :
    MapsTo (cyclicProductMap (CyclicScalarData.ofDurations φ d₀ d₁ d₂))
      (cyclicDomain v) (cyclicDomain v) :=
  mapsTo_cyclicProductMap (cyclicScalarBounds_ofDurations hφ hd₀ hd₁ hd₂) hv

/-- The constant-one vector is always a cyclic fixed point: the outside value
is one, so `roomValueMap` is one independently of the reading law. -/
theorem cyclicProductMap_one {n : ℕ} (D : CyclicScalarData n) :
    IsFixedPt (cyclicProductMap D) (fun _ : Fin n => (1 : ℝ)) := by
  apply funext
  intro i
  exact selfRoomMap_v_eq_one D.φ (D.e₀ i) (D.e₁ i) (D.e₂ i) 1

/-- Existence is explicit for the cyclic scalar system; no continuity or
Brouwer theorem is needed. -/
theorem cyclicProductMap_exists {n : ℕ} (D : CyclicScalarData n) (v : ℝ) :
    ∃ z ∈ cyclicDomain (n := n) v, IsFixedPt (cyclicProductMap D) z :=
  ⟨fun _ => 1, one_mem_cyclicDomain v, cyclicProductMap_one D⟩

/-- The explicit solution is positive in every room. -/
theorem cyclicProductMap_exists_positive {n : ℕ} (D : CyclicScalarData n) (v : ℝ) :
    ∃ z ∈ cyclicDomain (n := n) v,
      (∀ i, 0 < z i) ∧ IsFixedPt (cyclicProductMap D) z := by
  refine ⟨fun _ => 1, one_mem_cyclicDomain v, ?_, cyclicProductMap_one D⟩
  intro i
  norm_num

/-! ### Sup-norm contraction and Picard iteration -/

/-- A coordinatewise contraction hypothesis on the common cyclic box. -/
def CyclicProductContractionOn {n : ℕ} (D : CyclicScalarData n)
    (v K : ℝ) : Prop :=
  0 ≤ K ∧ K < 1 ∧
    ∀ z ∈ cyclicDomain (n := n) v, ∀ z' ∈ cyclicDomain (n := n) v, ∀ i,
      dist (cyclicProductMap D z i) (cyclicProductMap D z' i) ≤ K * dist z z'

/-- Coordinatewise bounds give a contraction in the finite-product sup metric. -/
theorem dist_cyclicProductMap_le {n : ℕ} {D : CyclicScalarData n} {v K : ℝ}
    (hcont : CyclicProductContractionOn D v K)
    {z z' : Fin n → ℝ} (hz : z ∈ cyclicDomain v) (hz' : z' ∈ cyclicDomain v) :
    dist (cyclicProductMap D z) (cyclicProductMap D z') ≤ K * dist z z' :=
  (dist_pi_le_iff (mul_nonneg hcont.1 dist_nonneg)).2 (hcont.2.2 z hz z' hz')

/-- A cyclic product contraction has at most one fixed point in its box. -/
theorem cyclicProductMap_fixedPoint_unique {n : ℕ} {D : CyclicScalarData n}
    {v K : ℝ} (hcont : CyclicProductContractionOn D v K)
    {z z' : Fin n → ℝ} (hz : z ∈ cyclicDomain v) (hz' : z' ∈ cyclicDomain v)
    (hfix : IsFixedPt (cyclicProductMap D) z)
    (hfix' : IsFixedPt (cyclicProductMap D) z') : z = z' := by
  have h := dist_cyclicProductMap_le hcont hz hz'
  rw [hfix.eq, hfix'.eq] at h
  by_contra hne
  have hdpos : 0 < dist z z' := dist_pos.2 hne
  have hlt : K * dist z z' < dist z z' := by
    calc
      K * dist z z' < 1 * dist z z' := mul_lt_mul_of_pos_right hcont.2.1 hdpos
      _ = dist z z' := one_mul _
  exact lt_irrefl _ (h.trans_lt hlt)

/-- Picard iteration converges to the explicit constant-one solution, with
standard a priori and a posteriori geometric error bounds and uniqueness in
the box. -/
theorem cyclicProductMap_picard_one {n : ℕ} {D : CyclicScalarData n}
    (hD : CyclicScalarBounds D) {v K : ℝ} (hv : 0 < v)
    (hcont : CyclicProductContractionOn D v K)
    (z0 : Fin n → ℝ) (hz0 : z0 ∈ cyclicDomain v) :
    Tendsto (fun k : ℕ => (cyclicProductMap D)^[k] z0) atTop
        (𝓝 (fun _ : Fin n => (1 : ℝ))) ∧
      (∀ k : ℕ, dist ((cyclicProductMap D)^[k] z0) (fun _ : Fin n => (1 : ℝ)) ≤
        dist z0 (cyclicProductMap D z0) * K ^ k / (1 - K)) ∧
      (∀ k : ℕ, dist ((cyclicProductMap D)^[k] z0) (fun _ : Fin n => (1 : ℝ)) ≤
        dist ((cyclicProductMap D)^[k] z0)
          ((cyclicProductMap D)^[k + 1] z0) / (1 - K)) ∧
      (∀ z' ∈ cyclicDomain (n := n) v,
        IsFixedPt (cyclicProductMap D) z' → z' = (fun _ : Fin n => (1 : ℝ))) := by
  let F := cyclicProductMap D
  let S : Set (Fin n → ℝ) := cyclicDomain v
  let one : Fin n → ℝ := fun _ => 1
  have hK0 : 0 ≤ K := hcont.1
  have hK1 : K < 1 := hcont.2.1
  have hlip : ∀ x ∈ S, ∀ y ∈ S, dist (F x) (F y) ≤ K * dist x y := by
    intro x hx y hy
    exact dist_cyclicProductMap_le hcont hx hy
  have hmaps : MapsTo F S S := mapsTo_cyclicProductMap hD hv
  have hone : one ∈ S := one_mem_cyclicDomain v
  have hfix : IsFixedPt F one := cyclicProductMap_one D
  have hiter : ∀ k : ℕ, dist (F^[k] z0) one ≤ K ^ k * dist z0 one :=
    iterate_dist_fixedPoint_le hK0 hlip hmaps hz0 hone hfix
  have hinit : dist z0 one ≤ dist z0 (F z0) / (1 - K) :=
    dist_fixedPoint_le_of_contraction hK0 hK1 hlip hz0 hone hfix
  have htend : Tendsto (fun k : ℕ => F^[k] z0) atTop (𝓝 one) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hlim : Tendsto (fun k : ℕ => K ^ k * dist z0 one) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hK0 hK1).mul_const
        (dist z0 one)
    exact squeeze_zero (fun k => dist_nonneg) (fun k => hiter k) hlim
  refine ⟨htend, ?_, ?_, ?_⟩
  · intro k
    calc
      dist (F^[k] z0) one ≤ K ^ k * dist z0 one := hiter k
      _ ≤ K ^ k * (dist z0 (F z0) / (1 - K)) :=
        mul_le_mul_of_nonneg_left hinit (pow_nonneg hK0 k)
      _ = dist z0 (F z0) * K ^ k / (1 - K) := by ring
  · intro k
    have hxmem : F^[k] z0 ∈ S := hmaps.iterate k hz0
    have h := dist_fixedPoint_le_of_contraction hK0 hK1 hlip hxmem hone hfix
    rw [Function.iterate_succ_apply']
    exact h
  · intro z' hz' hfix'
    exact cyclicProductMap_fixedPoint_unique hcont hz' hone hfix' hfix

/-- Existence and uniqueness in the common box under a product contraction. -/
theorem cyclicProductMap_existsUnique {n : ℕ} {D : CyclicScalarData n}
    {v K : ℝ} (hcont : CyclicProductContractionOn D v K) :
    ∃! z, z ∈ cyclicDomain (n := n) v ∧ IsFixedPt (cyclicProductMap D) z := by
  refine ⟨fun _ => 1, ⟨one_mem_cyclicDomain v, cyclicProductMap_one D⟩, ?_⟩
  rintro z' ⟨hz', hfix'⟩
  exact cyclicProductMap_fixedPoint_unique hcont hz' (one_mem_cyclicDomain v)
    hfix' (cyclicProductMap_one D)

/-! ### Uniform discounts: affine map and the boundary `δ = 1` -/

/-- Constant reading probability and the same three discounts in every room. -/
noncomputable def uniformCyclicData {n : ℕ} (q δ : ℝ) : CyclicScalarData n :=
  ⟨constantProbability q, fun _ => δ, fun _ => δ, fun _ => δ⟩

/-- Equal duration data, expressed as a cyclic scalar data object. -/
noncomputable def uniformCyclicDurationData {n : ℕ} (q d : ℝ) : CyclicScalarData n :=
  CyclicScalarData.ofDurations (constantProbability q)
    (fun _ : Fin n => d) (fun _ : Fin n => d) (fun _ : Fin n => d)

theorem uniformCyclicDurationData_eq {n : ℕ} (q d : ℝ) :
    uniformCyclicDurationData (n := n) q d =
      uniformCyclicData q (SafeAgents.expFactor 1 d) := rfl

/-- Probability and discount bounds for uniform data. -/
theorem uniformCyclicBounds {n : ℕ} {q δ : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    CyclicScalarBounds (uniformCyclicData (n := n) q δ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; exact hq
  · intro i; exact hδ0
  · intro i; exact hδ1
  · intro i; exact hδ0
  · intro i; exact hδ1
  · intro i; exact hδ0
  · intro i; exact hδ1

/-- The uniform cyclic map is affine in the successor coordinate and does not
depend on the own coordinate or on the constant reading probability. -/
theorem cyclicProductMap_uniform_apply {n : ℕ} (q δ : ℝ)
    (z : Fin n → ℝ) (i : Fin n) :
    cyclicProductMap (uniformCyclicData q δ) z i =
      1 + δ * (z (finRotate n i) - 1) / (2 - δ) := by
  rw [cyclicProductMap_apply]
  exact selfRoomMap_constantProbability_equal_eq

theorem uniformSlope_nonneg {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    0 ≤ ladderSlope δ :=
  div_nonneg hδ0 (two_sub_pos hδ1).le

theorem uniformSlope_lt_one {δ : ℝ} (hδ0 : δ < 1) (hδ1 : δ ≤ 1) :
    ladderSlope δ < 1 := by
  rw [ladderSlope, div_lt_one (two_sub_pos hδ1)]
  linarith

/-- The exact coordinatewise Lipschitz estimate for the uniform cyclic map. -/
theorem dist_cyclicProductMap_uniform_le {n : ℕ} {q δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (z z' : Fin n → ℝ) (i : Fin n) :
    dist (cyclicProductMap (uniformCyclicData q δ) z i)
      (cyclicProductMap (uniformCyclicData q δ) z' i) ≤
        ladderSlope δ * dist z z' := by
  have hden : 2 - δ ≠ 0 := (two_sub_pos hδ1).ne'
  have hcoord : dist (z (finRotate n i)) (z' (finRotate n i)) ≤ dist z z' :=
    dist_le_pi_dist z z' (finRotate n i)
  rw [cyclicProductMap_uniform_apply, cyclicProductMap_uniform_apply]
  rw [Real.dist_eq] at hcoord
  rw [Real.dist_eq]
  have hdiff : (1 + δ * (z (finRotate n i) - 1) / (2 - δ)) -
      (1 + δ * (z' (finRotate n i) - 1) / (2 - δ)) =
      ladderSlope δ * (z (finRotate n i) - z' (finRotate n i)) := by
    unfold ladderSlope
    field_simp [hden]
    ring
  rw [hdiff, abs_mul, abs_of_nonneg (uniformSlope_nonneg hδ0 hδ1)]
  exact mul_le_mul_of_nonneg_left hcoord (uniformSlope_nonneg hδ0 hδ1)

/-- For `0 ≤ δ < 1`, the uniform cyclic map is a sup-norm contraction with
constant `δ / (2 - δ)` on every common box. -/
theorem uniformCyclicContractionOn {n : ℕ} {q δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (v : ℝ) :
    CyclicProductContractionOn (uniformCyclicData (n := n) q δ)
      v (ladderSlope δ) := by
  have hδ1' : δ ≤ 1 := hδ1.le
  refine ⟨uniformSlope_nonneg hδ0 hδ1', uniformSlope_lt_one hδ1 hδ1', ?_⟩
  intro z _hz z' _hz' i
  exact dist_cyclicProductMap_uniform_le hδ0 hδ1' z z' i

/-- Picard iteration for uniform discounts converges to the constant-one
vector with the explicit slope as geometric rate. -/
theorem uniformCyclicProductMap_picard {n : ℕ} {q δ : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {v : ℝ} (hv : 0 < v) (z0 : Fin n → ℝ) (hz0 : z0 ∈ cyclicDomain v) :
    Tendsto (fun k : ℕ =>
        (cyclicProductMap (uniformCyclicData q δ))^[k] z0) atTop
        (𝓝 (fun _ : Fin n => (1 : ℝ))) ∧
      (∀ k : ℕ, dist ((cyclicProductMap (uniformCyclicData q δ))^[k] z0)
          (fun _ : Fin n => (1 : ℝ)) ≤
        dist z0 (cyclicProductMap (uniformCyclicData q δ) z0) *
          (ladderSlope δ) ^ k / (1 - ladderSlope δ)) ∧
      (∀ k : ℕ, dist ((cyclicProductMap (uniformCyclicData q δ))^[k] z0)
          (fun _ : Fin n => (1 : ℝ)) ≤
        dist ((cyclicProductMap (uniformCyclicData q δ))^[k] z0)
          ((cyclicProductMap (uniformCyclicData q δ))^[k + 1] z0) /
            (1 - ladderSlope δ)) := by
  have h := cyclicProductMap_picard_one (uniformCyclicBounds hq hδ0 hδ1.le) hv
    (uniformCyclicContractionOn hδ0.le hδ1 v) z0 hz0
  exact ⟨h.1, h.2.1, h.2.2.1⟩

end SafeAgents.OpenHier.CyclicScalarFixedPoints

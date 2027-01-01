import Trial.Rules.EndlessChainProductContraction
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Product contraction for an arbitrary finite level-reading chain

The vector has one coordinate for each of `n` rooms and one final edge
coordinate.  A room coordinate is updated by the existing scalar
`selfRoomMap`, reading its own coordinate and the next coordinate.  The edge
coordinate is updated constantly to the prescribed edge value.  Thus a fixed
point has edge value `v` and satisfies all `n` nested room equations.

The finite-product metric is the sup metric.  A common coordinatewise
contraction bound therefore gives a contraction of the whole product map.
Banach's theorem yields existence, uniqueness and Picard convergence on the
closed common product interval.
-/

namespace SafeAgents.OpenHier.GeneralChainProductContraction

open Set Filter Topology Function
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel
open SafeAgents.OpenHier.ChainProductContraction

/-- Scalar data for `n` rooms followed by an edge.  The three duration
functions are the leaving duration and the two staying durations. -/
structure GeneralChainData (n : ℕ) where
  φ : ℝ → ℝ
  d₀ : Fin n → ℝ
  d₁ : Fin n → ℝ
  d₂ : Fin n → ℝ
  v : ℝ

/-- The common closed product interval for all room and edge coordinates. -/
def generalChainDomain {n : ℕ} (v : ℝ) : Set (Fin (n + 1) → ℝ) :=
  Set.pi Set.univ fun _ => chainRoomInterval v

/-- The scalar map at room `i`, with its outside and own values made explicit. -/
noncomputable def generalChainRoomMap {n : ℕ} (D : GeneralChainData n) (i : Fin n)
    (outside own : ℝ) : ℝ :=
  selfRoomMap D.φ (expFactor 1 (D.d₀ i)) (expFactor 1 (D.d₁ i))
    (expFactor 1 (D.d₂ i)) outside own

/-- The simultaneous map on `n` room coordinates and one edge coordinate.
At room `i`, the outside value is coordinate `i.succ`; at the last room this
is precisely the edge coordinate. -/
noncomputable def generalChainProductMap {n : ℕ} (D : GeneralChainData n)
    (z : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  Fin.lastCases (motive := fun _ => ℝ) D.v
    (fun i => generalChainRoomMap D i (z i.succ) (z i.castSucc))

@[simp] theorem generalChainProductMap_last {n : ℕ} (D : GeneralChainData n)
    (z : Fin (n + 1) → ℝ) :
    generalChainProductMap D z (Fin.last n) = D.v := by
  simp [generalChainProductMap]

@[simp] theorem generalChainProductMap_castSucc {n : ℕ} (D : GeneralChainData n)
    (z : Fin (n + 1) → ℝ) (i : Fin n) :
    generalChainProductMap D z i.castSucc =
      selfRoomMap D.φ (expFactor 1 (D.d₀ i)) (expFactor 1 (D.d₁ i))
        (expFactor 1 (D.d₂ i)) (z i.succ) (z i.castSucc) := by
  simp [generalChainProductMap, generalChainRoomMap]

theorem mem_generalChainDomain {n : ℕ} {v : ℝ} {z : Fin (n + 1) → ℝ} :
    z ∈ generalChainDomain v ↔ ∀ i, z i ∈ chainRoomInterval v := by
  simp [generalChainDomain, Set.mem_pi]

/-- The constant-one vector belongs to every common product domain. -/
theorem one_mem_generalChainDomain {n : ℕ} (v : ℝ) :
    (fun _ : Fin (n + 1) => (1 : ℝ)) ∈ generalChainDomain v := by
  rw [mem_generalChainDomain]
  intro i
  exact one_mem_chainRoomInterval v

theorem generalChainDomain_nonempty {n : ℕ} (v : ℝ) :
    (generalChainDomain (n := n) v).Nonempty :=
  ⟨fun _ => 1, one_mem_generalChainDomain v⟩

theorem generalChainDomain_closed {n : ℕ} (v : ℝ) :
    IsClosed (generalChainDomain (n := n) v) := by
  unfold generalChainDomain
  exact isClosed_set_pi fun _ _ => isClosed_Icc

/-- Fixed points are exactly vectors with the prescribed edge value and the
nested scalar room equations. -/
theorem isFixedPt_generalChainProductMap_iff {n : ℕ} {D : GeneralChainData n}
    {z : Fin (n + 1) → ℝ} :
    IsFixedPt (generalChainProductMap D) z ↔
      z (Fin.last n) = D.v ∧ ∀ i : Fin n,
        selfRoomMap D.φ (expFactor 1 (D.d₀ i)) (expFactor 1 (D.d₁ i))
          (expFactor 1 (D.d₂ i)) (z i.succ) (z i.castSucc) = z i.castSucc := by
  constructor
  · intro h
    constructor
    · have hlast := congrFun h.eq (Fin.last n)
      rw [generalChainProductMap_last] at hlast
      exact hlast.symm
    · intro i
      have hi := congrFun h.eq i.castSucc
      rw [generalChainProductMap_castSucc] at hi
      exact hi
  · rintro ⟨hlast, hrooms⟩
    change generalChainProductMap D z = z
    apply funext
    intro i
    refine Fin.lastCases
      (motive := fun j => generalChainProductMap D z j = z j) ?_ ?_ i
    · rw [generalChainProductMap_last]
      exact hlast.symm
    · intro j
      rw [generalChainProductMap_castSucc]
      exact hrooms j

/-- The edge coordinate of every fixed point is the prescribed edge value. -/
theorem generalChainProductMap_fixedPoint_edge {n : ℕ} {D : GeneralChainData n}
    {z : Fin (n + 1) → ℝ} (hfix : IsFixedPt (generalChainProductMap D) z) :
    z (Fin.last n) = D.v :=
  (isFixedPt_generalChainProductMap_iff.1 hfix).1

/-- The room-local recursion satisfied by every fixed point. -/
theorem generalChainProductMap_fixedPoint_room {n : ℕ} {D : GeneralChainData n}
    {z : Fin (n + 1) → ℝ} (hfix : IsFixedPt (generalChainProductMap D) z) (i : Fin n) :
    selfRoomMap D.φ (expFactor 1 (D.d₀ i)) (expFactor 1 (D.d₁ i))
      (expFactor 1 (D.d₂ i)) (z i.succ) (z i.castSucc) = z i.castSucc :=
  (isFixedPt_generalChainProductMap_iff.1 hfix).2 i

/-- The simultaneous map preserves the common product interval. -/
theorem mapsTo_generalChainProductMap {n : ℕ} {D : GeneralChainData n}
    (hφ : ∀ x, D.φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < D.v)
    (hd₀ : ∀ i, 0 ≤ D.d₀ i) (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i) :
    MapsTo (generalChainProductMap D) (generalChainDomain D.v)
      (generalChainDomain D.v) := by
  intro z hz
  rw [mem_generalChainDomain] at hz
  rw [mem_generalChainDomain]
  intro i
  refine Fin.lastCases
    (motive := fun j => generalChainProductMap D z j ∈ chainRoomInterval D.v) ?_ ?_ i
  · rw [generalChainProductMap_last]
    exact ⟨min_le_right _ _, le_max_right _ _⟩
  · intro j
    rw [generalChainProductMap_castSucc]
    have hout : z j.succ ∈ chainRoomInterval D.v := hz j.succ
    have houtpos : 0 < z j.succ := (lt_min zero_lt_one hv).trans_le hout.1
    have hroom : roomValueMap (expFactor 1 (D.d₀ j)) (z j.succ)
        (levelDiscount D.φ (expFactor 1 (D.d₁ j)) (expFactor 1 (D.d₂ j))
          (z j.castSucc)) ∈ Icc (min 1 (z j.succ)) (max 1 (z j.succ)) :=
      roomValueMap_mem_Icc houtpos
        (expFactor_pos 1 (D.d₀ j)) (expFactor_one_le_one (hd₀ j))
        (levelDiscount_pos (w := z j.castSucc) hφ
          (expFactor_pos 1 (D.d₁ j)) (expFactor_pos 1 (D.d₂ j)))
        (levelDiscount_le_one hφ
          (expFactor_one_le_one (hd₁ j)) (expFactor_one_le_one (hd₂ j)))
    exact (Icc_min_max_subset_of_mem_chainRoomInterval hout) hroom


/-- Every fixed point lies in the common product interval and is positive in
all coordinates.  The proof runs backward from the edge using
`Fin.reverseInduction`; no a priori domain or positivity assumption is needed. -/
theorem generalChainProductMap_fixedPoint_mem_domain_and_pos {n : ℕ}
    {D : GeneralChainData n} (hφ : ∀ x, D.φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < D.v)
    (hd₀ : ∀ i, 0 ≤ D.d₀ i) (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i)
    {z : Fin (n + 1) → ℝ} (hfix : IsFixedPt (generalChainProductMap D) z) :
    z ∈ generalChainDomain D.v ∧ ∀ i, 0 < z i := by
  have hedge := generalChainProductMap_fixedPoint_edge hfix
  have hrooms := generalChainProductMap_fixedPoint_room hfix
  have hall : ∀ j, z j ∈ chainRoomInterval D.v ∧ 0 < z j := by
    intro j
    induction j using Fin.reverseInduction with
    | last =>
        rw [hedge]
        exact ⟨⟨min_le_right _ _, le_max_right _ _⟩, hv⟩
    | cast i ih =>
        have houtmem : z i.succ ∈ chainRoomInterval D.v := ih.1
        have houtpos : 0 < z i.succ := ih.2
        have hroom := hrooms i
        have hmem : z i.castSucc ∈ Icc (min 1 (z i.succ)) (max 1 (z i.succ)) := by
          rw [← hroom]
          exact roomValueMap_mem_Icc houtpos
            (expFactor_pos 1 (D.d₀ i)) (expFactor_one_le_one (hd₀ i))
            (levelDiscount_pos (w := z i.castSucc) hφ
              (expFactor_pos 1 (D.d₁ i)) (expFactor_pos 1 (D.d₂ i)))
            (levelDiscount_le_one hφ
              (expFactor_one_le_one (hd₁ i)) (expFactor_one_le_one (hd₂ i)))
        have hcommon := Icc_min_max_subset_of_mem_chainRoomInterval houtmem hmem
        exact ⟨hcommon, (lt_min zero_lt_one hv).trans_le hcommon.1⟩
  exact ⟨mem_generalChainDomain.2 fun i => (hall i).1, fun i => (hall i).2⟩

/-- Every fixed point automatically belongs to the common product domain. -/
theorem generalChainProductMap_fixedPoint_mem_domain {n : ℕ} {D : GeneralChainData n}
    (hφ : ∀ x, D.φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < D.v)
    (hd₀ : ∀ i, 0 ≤ D.d₀ i) (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i)
    {z : Fin (n + 1) → ℝ} (hfix : IsFixedPt (generalChainProductMap D) z) :
    z ∈ generalChainDomain D.v :=
  (generalChainProductMap_fixedPoint_mem_domain_and_pos hφ hv hd₀ hd₁ hd₂ hfix).1

/-- Every coordinate of a fixed point is positive. -/
theorem generalChainProductMap_fixedPoint_pos {n : ℕ} {D : GeneralChainData n}
    (hφ : ∀ x, D.φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < D.v)
    (hd₀ : ∀ i, 0 ≤ D.d₀ i) (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i)
    {z : Fin (n + 1) → ℝ} (hfix : IsFixedPt (generalChainProductMap D) z) :
    ∀ i, 0 < z i :=
  (generalChainProductMap_fixedPoint_mem_domain_and_pos hφ hv hd₀ hd₁ hd₂ hfix).2

/-- A common coordinatewise contraction bound in the product sup metric. -/
def GeneralChainProductContractionOn {n : ℕ} (D : GeneralChainData n) (K : ℝ) : Prop :=
  0 ≤ K ∧ K < 1 ∧
    ∀ z ∈ generalChainDomain D.v, ∀ z' ∈ generalChainDomain D.v, ∀ i,
      dist (generalChainProductMap D z i) (generalChainProductMap D z' i) ≤
        K * dist z z'

/-- Coordinatewise bounds give the contraction estimate for the whole finite
product, because its metric is the sup metric. -/
theorem dist_generalChainProductMap_le {n : ℕ} {D : GeneralChainData n} {K : ℝ}
    (hcont : GeneralChainProductContractionOn D K)
    {z z' : Fin (n + 1) → ℝ} (hz : z ∈ generalChainDomain D.v)
    (hz' : z' ∈ generalChainDomain D.v) :
    dist (generalChainProductMap D z) (generalChainProductMap D z') ≤ K * dist z z' :=
  (dist_pi_le_iff (mul_nonneg hcont.1 dist_nonneg)).2 (hcont.2.2 z hz z' hz')


/-- Separate room-local Lipschitz bounds for the outside value and for the
room's own value.  The own-value bound is taken after changing the outside
value, which is exactly the intermediate point used in the triangle proof. -/
def GeneralChainRoomLipschitz {n : ℕ} (D : GeneralChainData n)
    (a b : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
    (∀ z ∈ generalChainDomain D.v, ∀ z' ∈ generalChainDomain D.v, ∀ i,
      dist (generalChainRoomMap D i (z i.succ) (z i.castSucc))
        (generalChainRoomMap D i (z' i.succ) (z i.castSucc)) ≤
          a i * dist (z i.succ) (z' i.succ)) ∧
    (∀ z ∈ generalChainDomain D.v, ∀ z' ∈ generalChainDomain D.v, ∀ i,
      dist (generalChainRoomMap D i (z' i.succ) (z i.castSucc))
        (generalChainRoomMap D i (z' i.succ) (z' i.castSucc)) ≤
          b i * dist (z i.castSucc) (z' i.castSucc))

/-- Room-local outside/own Lipschitz bounds imply a common contraction of the
whole finite product whenever `K` dominates every sum `a i + b i`. -/
theorem generalChainProductContractionOn_of_roomLipschitz {n : ℕ}
    {D : GeneralChainData n} {a b : Fin n → ℝ} {K : ℝ}
    (hLip : GeneralChainRoomLipschitz D a b) (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hsum : ∀ i, a i + b i ≤ K) : GeneralChainProductContractionOn D K := by
  rcases hLip with ⟨ha, hb, hout, hown⟩
  refine ⟨hK0, hK1, ?_⟩
  intro z hz z' hz' j
  refine Fin.lastCases
    (motive := fun j => dist (generalChainProductMap D z j)
      (generalChainProductMap D z' j) ≤ K * dist z z') ?_ ?_ j
  · simp only [generalChainProductMap_last, dist_self]
    exact mul_nonneg hK0 dist_nonneg
  · intro i
    rw [generalChainProductMap_castSucc, generalChainProductMap_castSucc]
    change dist (generalChainRoomMap D i (z i.succ) (z i.castSucc))
      (generalChainRoomMap D i (z' i.succ) (z' i.castSucc)) ≤ K * dist z z'
    have htri := dist_triangle
      (generalChainRoomMap D i (z i.succ) (z i.castSucc))
      (generalChainRoomMap D i (z' i.succ) (z i.castSucc))
      (generalChainRoomMap D i (z' i.succ) (z' i.castSucc))
    have h1 := hout z hz z' hz' i
    have h2 := hown z hz z' hz' i
    have hnext : dist (z i.succ) (z' i.succ) ≤ dist z z' :=
      dist_le_pi_dist z z' i.succ
    have hownDist : dist (z i.castSucc) (z' i.castSucc) ≤ dist z z' :=
      dist_le_pi_dist z z' i.castSucc
    have h1' := mul_le_mul_of_nonneg_left hnext (ha i)
    have h2' := mul_le_mul_of_nonneg_left hownDist (hb i)
    calc
      dist (generalChainRoomMap D i (z i.succ) (z i.castSucc))
          (generalChainRoomMap D i (z' i.succ) (z' i.castSucc)) ≤
        dist (generalChainRoomMap D i (z i.succ) (z i.castSucc))
            (generalChainRoomMap D i (z' i.succ) (z i.castSucc)) +
          dist (generalChainRoomMap D i (z' i.succ) (z i.castSucc))
            (generalChainRoomMap D i (z' i.succ) (z' i.castSucc)) := htri
      _ ≤ a i * dist (z i.succ) (z' i.succ) +
          b i * dist (z i.castSucc) (z' i.castSucc) := add_le_add h1 h2
      _ ≤ a i * dist z z' + b i * dist z z' := add_le_add h1' h2'
      _ = (a i + b i) * dist z z' := by ring
      _ ≤ K * dist z z' := mul_le_mul_of_nonneg_right (hsum i) dist_nonneg

/-- A product contraction has at most one fixed point in the common domain. -/
theorem generalChainProductMap_fixedPoint_unique {n : ℕ} {D : GeneralChainData n}
    {K : ℝ} (hcont : GeneralChainProductContractionOn D K)
    {z z' : Fin (n + 1) → ℝ} (hz : z ∈ generalChainDomain D.v)
    (hz' : z' ∈ generalChainDomain D.v)
    (hfix : IsFixedPt (generalChainProductMap D) z)
    (hfix' : IsFixedPt (generalChainProductMap D) z') : z = z' := by
  have h := dist_generalChainProductMap_le hcont hz hz'
  rw [hfix.eq, hfix'.eq] at h
  by_contra hne
  have hdpos : 0 < dist z z' := dist_pos.2 hne
  have hlt : K * dist z z' < dist z z' := by
    calc
      K * dist z z' < 1 * dist z z' := mul_lt_mul_of_pos_right hcont.2.1 hdpos
      _ = dist z z' := one_mul _
  exact lt_irrefl _ (h.trans_lt hlt)



/-- Uniqueness among all fixed points, without domain or positivity
hypotheses: those properties follow from the fixed-point equations themselves. -/
theorem generalChainProductMap_fixedPoint_unique_global {n : ℕ} {D : GeneralChainData n}
    {K : ℝ} (hφ : ∀ x, D.φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < D.v)
    (hd₀ : ∀ i, 0 ≤ D.d₀ i) (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i)
    (hcont : GeneralChainProductContractionOn D K)
    {z z' : Fin (n + 1) → ℝ}
    (hfix : IsFixedPt (generalChainProductMap D) z)
    (hfix' : IsFixedPt (generalChainProductMap D) z') : z = z' :=
  generalChainProductMap_fixedPoint_unique hcont
    (generalChainProductMap_fixedPoint_mem_domain hφ hv hd₀ hd₁ hd₂ hfix)
    (generalChainProductMap_fixedPoint_mem_domain hφ hv hd₀ hd₁ hd₂ hfix') hfix hfix'

/-- Picard iteration for a contracting finite-chain product map.  Besides the
fixed point and convergence, this gives the standard a priori and a posteriori
error bounds and uniqueness in the common product domain. -/
theorem generalChainProductMap_picard {n : ℕ} {D : GeneralChainData n} {K : ℝ}
    (hφ : ∀ x, D.φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < D.v)
    (hd₀ : ∀ i, 0 ≤ D.d₀ i) (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i)
    (hcont : GeneralChainProductContractionOn D K)
    (z0 : Fin (n + 1) → ℝ) (hz0 : z0 ∈ generalChainDomain D.v) :
    ∃ z ∈ generalChainDomain D.v,
      IsFixedPt (generalChainProductMap D) z ∧
      Tendsto (fun k : ℕ => (generalChainProductMap D)^[k] z0) atTop (𝓝 z) ∧
      (∀ k : ℕ, dist ((generalChainProductMap D)^[k] z0) z ≤
        dist z0 (generalChainProductMap D z0) * K ^ k / (1 - K)) ∧
      (∀ k : ℕ, dist ((generalChainProductMap D)^[k] z0) z ≤
        dist ((generalChainProductMap D)^[k] z0)
          ((generalChainProductMap D)^[k + 1] z0) / (1 - K)) ∧
      (∀ z' ∈ generalChainDomain D.v,
        IsFixedPt (generalChainProductMap D) z' → z' = z) := by
  let F := generalChainProductMap D
  let S : Set (Fin (n + 1) → ℝ) := generalChainDomain D.v
  have hK0 := hcont.1
  have hK1 := hcont.2.1
  have hlip : ∀ x ∈ S, ∀ y ∈ S, dist (F x) (F y) ≤ K * dist x y := by
    intro x hx y hy
    exact dist_generalChainProductMap_le hcont hx hy
  have hmaps : MapsTo F S S := by
    exact mapsTo_generalChainProductMap hφ hv hd₀ hd₁ hd₂
  have hKNN : (0 : ℝ) ≤ K := hK0
  have hcontractRestr : ContractingWith ⟨K, hKNN⟩ (hmaps.restrict F S S) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
    · exact_mod_cast hK1
    · intro x y
      change dist (F x.1) (F y.1) ≤ K * dist x.1 y.1
      exact hlip x.1 x.2 y.1 y.2
  have hcomplete : IsComplete S := (generalChainDomain_closed D.v).isComplete
  obtain ⟨z, hzS, hzfix, htend, _⟩ :=
    ContractingWith.exists_fixedPoint' (f := F) (K := ⟨K, hKNN⟩)
      hcomplete hmaps hcontractRestr hz0 (edist_ne_top _ _)
  refine ⟨z, hzS, hzfix, htend, ?_, ?_, ?_⟩
  · intro k
    have hiter := iterate_dist_fixedPoint_le hK0 hlip hmaps hz0 hzS hzfix k
    have hinit := dist_fixedPoint_le_of_contraction hK0 hK1 hlip hz0 hzS hzfix
    have hpow : 0 ≤ K ^ k := pow_nonneg hK0 k
    calc
      dist (F^[k] z0) z ≤ K ^ k * dist z0 z := hiter
      _ ≤ K ^ k * (dist z0 (F z0) / (1 - K)) := by
        exact mul_le_mul_of_nonneg_left hinit hpow
      _ = dist z0 (F z0) * K ^ k / (1 - K) := by ring
  · intro k
    have hxmem : F^[k] z0 ∈ S := hmaps.iterate k hz0
    have h := dist_fixedPoint_le_of_contraction hK0 hK1 hlip hxmem hzS hzfix
    rw [Function.iterate_succ_apply']
    exact h
  · intro z' hz'S hz'fix
    exact generalChainProductMap_fixedPoint_unique hcont hz'S hzS hz'fix hzfix

/-- A common product contraction gives a fixed point, starting Picard iteration
at the constant-one vector. -/
theorem generalChainProductMap_exists {n : ℕ} {D : GeneralChainData n} {K : ℝ}
    (hφ : ∀ x, D.φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < D.v)
    (hd₀ : ∀ i, 0 ≤ D.d₀ i) (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i)
    (hcont : GeneralChainProductContractionOn D K) :
    ∃ z ∈ generalChainDomain D.v, IsFixedPt (generalChainProductMap D) z := by
  obtain ⟨z, hz, hfix, _⟩ :=
    generalChainProductMap_picard hφ hv hd₀ hd₁ hd₂ hcont
      (fun _ : Fin (n + 1) => (1 : ℝ)) (one_mem_generalChainDomain D.v)
  exact ⟨z, hz, hfix⟩


/-- Under a common product contraction, the finite-chain scalar system has a
unique fixed point in the whole vector space. -/
theorem generalChainProductMap_exists_unique {n : ℕ} {D : GeneralChainData n} {K : ℝ}
    (hφ : ∀ x, D.φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < D.v)
    (hd₀ : ∀ i, 0 ≤ D.d₀ i) (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i)
    (hcont : GeneralChainProductContractionOn D K) :
    ∃! z, IsFixedPt (generalChainProductMap D) z := by
  obtain ⟨z, _hz, hfix⟩ := generalChainProductMap_exists hφ hv hd₀ hd₁ hd₂ hcont
  refine ⟨z, hfix, ?_⟩
  intro z' hfix'
  exact generalChainProductMap_fixedPoint_unique_global hφ hv hd₀ hd₁ hd₂ hcont hfix' hfix

end SafeAgents.OpenHier.GeneralChainProductContraction

import Trial.Rules.EndlessWeightedCyclicSharpness
import Trial.Rules.EndlessWeightedCyclicRotation
import Trial.Rules.EndlessCyclicAffine

/-!
# Structured equal-discount weighted cycles

Equal discounts cancel an arbitrary level-reading law and leave an affine
successor equation.  At unit discount the fixed points are precisely the
harmonic vectors of the successor matrix.  For the four-room circulant matrix
`pairWeightedP = (I + S²) / 2`, this file computes the whole harmonic space and
an explicit spectral decomposition: two modes have eigenvalue one and the
complementary two modes have eigenvalue zero.
-/

namespace SafeAgents.OpenHier.WeightedCyclicStructured

open Set Function Topology
open SafeAgents
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.BranchingDynamics
open SafeAgents.OpenHier.WeightedBranchingKernel
open SafeAgents.OpenHier.WeightedBranchingBanach
open SafeAgents.OpenHier.WeightedBranchingOrderSharpness
open SafeAgents.OpenHier.WeightedDeterministicBridge
open SafeAgents.OpenHier.WeightedCyclicCoupling
open SafeAgents.OpenHier.WeightedCyclicSharpness
open SafeAgents.OpenHier.WeightedCyclicRotation
open SafeAgents.OpenHier.OpenCyclicRankedComparison
open SafeAgents.OpenHier.CyclicAffine
open SafeAgents.OpenHier.GeneralChainLadder

/-! ### Equal discounts and harmonic fixed points -/

/-- The affine successor-only fixed-point equation with common slope `a`. -/
def WeightedAffineFixed {n : ℕ} (a : ℝ) (P : Fin n → Fin n → ℝ)
    (w : Fin n → ℝ) : Prop :=
  ∀ i, w i = 1 + a * (weightedOutside P w i - 1)

/-- Harmonic vectors for a successor matrix, using the repository's row
expectation rather than a new matrix multiplication. -/
def SuccessorHarmonic {n : ℕ} (P : Fin n → Fin n → ℝ) (w : Fin n → ℝ) : Prop :=
  ∀ i, weightedOutside P w i = w i

/-- When all three discounts agree, the reading law cancels for every `φ`, not
just for a constant reading probability. -/
theorem selfRoomMap_all_equalDiscounts (φ : ℝ → ℝ) {δ outside own : ℝ} :
    selfRoomMap φ δ δ δ outside own =
      1 + ladderSlope δ * (outside - 1) := by
  rw [SafeAgents.OpenHier.BranchingRankedRooms.selfRoomMap_equal_discounts]
  simp only [roomValueMap, ladderSlope]
  ring

/-- Equal-discount successor-only fixed points are exactly affine harmonic
equations with slope `δ / (2 - δ)`. -/
theorem branchFixed_equalDiscounts_iff_weightedAffineFixed {n : ℕ}
    {φ : ℝ → ℝ} {δ : ℝ} {P : Fin n → Fin n → ℝ} {v : ℝ} {w : Fin n → ℝ} :
    BranchFixed φ (fun _ => δ) (fun _ => δ) (fun _ => δ)
      P (fun _ => 0) v w ↔ WeightedAffineFixed (ladderSlope δ) P w := by
  constructor
  · intro h i
    have hi := h i
    simp only [outside, zero_mul, add_zero] at hi
    rw [selfRoomMap_all_equalDiscounts] at hi
    exact hi.symm
  · intro h i
    simp only [outside, zero_mul, add_zero]
    rw [selfRoomMap_all_equalDiscounts]
    exact (h i).symm

/-- At unit discounts the room equation is exactly the successor-harmonic
equation, independently of the reading law and of the retained box scale. -/
theorem branchFixed_unitDiscounts_iff_successorHarmonic {n : ℕ}
    {φ : ℝ → ℝ} {P : Fin n → Fin n → ℝ} {v : ℝ} {w : Fin n → ℝ} :
    BranchFixed φ (fun _ => 1) (fun _ => 1) (fun _ => 1)
      P (fun _ => 0) v w ↔ SuccessorHarmonic P w := by
  constructor
  · intro h i
    have hi := h i
    simp only [outside, zero_mul, add_zero] at hi
    rw [selfRoomMap_unit_discounts] at hi
    exact hi
  · intro h i
    simp only [outside, zero_mul, add_zero]
    rw [selfRoomMap_unit_discounts]
    exact h i

/-- Every constant vector is harmonic for row-stochastic weights. -/
theorem successorHarmonic_const {n : ℕ} {P : Fin n → Fin n → ℝ}
    (hP : WeightedStochastic P) (c : ℝ) :
    SuccessorHarmonic P (fun _ => c) := by
  intro i
  unfold weightedOutside
  rw [← Finset.sum_mul, hP.2 i, one_mul]

/-- The strict-slope uniqueness theorem specialized to equal discounts.  This
is the non-boundary half of the classification; the unit-discount half can have
a nontrivial harmonic space. -/
theorem branchFixed_equalDiscounts_eq_one_of_nonneg_lt_one {n : ℕ}
    {φ : ℝ → ℝ} {δ : ℝ} {P : Fin n → Fin n → ℝ} {v : ℝ} {w : Fin n → ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hP : WeightedStochastic P)
    (hfix : BranchFixed φ (fun _ => δ) (fun _ => δ) (fun _ => δ)
      P (fun _ => 0) v w) :
    w = fun _ => 1 := by
  have hAff : RoomMapAffine φ (fun _ : Fin n => δ) (fun _ => δ) (fun _ => δ)
      (fun _ => ladderSlope δ) := by
    intro i outside own
    exact selfRoomMap_all_equalDiscounts φ
  obtain ⟨ha0, ha1⟩ := ladderSlope_mem_of_nonneg_lt_one hδ0 hδ1
  exact branchFixed_eq_one_of_affine_of_weightedStochastic hAff hP ha0 ha1 hfix

/-- Dirac successor weights recover the affine recurrence of
`EndlessCyclicAffine`. -/
theorem weightedAffineFixed_dirac_finRotate_iff_cyclicAffine {n : ℕ}
    {a : ℝ} {w : Fin n → ℝ} :
    WeightedAffineFixed a (diracP (fun i => some (finRotate n i))) w ↔
      CyclicAffineFixed (finRotate n) a w := by
  constructor
  · intro h i
    have hi := h i
    rw [weightedOutside_dirac_some] at hi
    exact hi
  · intro h i
    have hi := h i
    rw [weightedOutside_dirac_some]
    exact hi

/-- On a nonempty deterministic cycle, slope one has exactly the constant
solutions.  This is the transitive-cycle case, in contrast with the reducible
circulant example below. -/
theorem cyclicAffineFixed_slope_one_iff_exists_const {n : ℕ} (hn : 0 < n)
    {w : Fin n → ℝ} :
    CyclicAffineFixed (finRotate n) 1 w ↔ ∃ c : ℝ, w = fun _ => c := by
  constructor
  · intro h
    have hinv : ∀ j, w (finRotate n j) = w j := by
      intro j
      simpa using (h j).symm
    let i₀ : Fin n := ⟨0, hn⟩
    exact ⟨w i₀, funext fun i => eq_of_finRotate_invariant hinv i i₀⟩
  · rintro ⟨c, rfl⟩
    exact cyclicAffineFixed_const_of_slope_one (finRotate n) c

/-! ### The four-room circulant projection -/

/-- The successor expectation for `pairWeightedP`, also regarded as a linear
projection on room-value vectors. -/
noncomputable def pairProjection (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  weightedOutside pairWeightedP w

/-- The residual after projecting onto the harmonic modes. -/
noncomputable def pairResidual (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => w i - pairProjection w i

/-- Every row averages the current room and its opposite room. -/
theorem pairProjection_apply (w : Fin 4 → ℝ) (i : Fin 4) :
    pairProjection w i = (w i + w (pairNext i)) / 2 := by
  fin_cases i <;>
    norm_num [pairProjection, weightedOutside, pairWeightedP, pairNext,
      Fin.sum_univ_four] <;> ring

/-- The projected vector is constant on each opposite pair. -/
theorem pairProjection_pairNext (w : Fin 4 → ℝ) (i : Fin 4) :
    pairProjection w (pairNext i) = pairProjection w i := by
  rw [pairProjection_apply, pairProjection_apply, pairNext_pairNext]
  ring

/-- `pairProjection` is idempotent: algebraically, `P² = P`. -/
theorem pairProjection_idempotent (w : Fin 4 → ℝ) :
    pairProjection (pairProjection w) = pairProjection w := by
  funext i
  rw [pairProjection_apply, pairProjection_pairNext]
  ring

/-- The residual is exactly the eigenvalue-zero component. -/
theorem pairProjection_pairResidual (w : Fin 4 → ℝ) :
    pairProjection (pairResidual w) = 0 := by
  funext i
  fin_cases i <;>
    norm_num [pairProjection_apply, pairResidual, pairNext, Pi.zero_apply] <;> ring

/-- Projection plus residual reconstructs the original vector. -/
theorem pairDecomposition (w : Fin 4 → ℝ) :
    (fun i => pairProjection w i + pairResidual w i) = w := by
  funext i
  simp [pairResidual]

/-- A vector invariant under the opposite-room map is precisely an alternating
(parity-dependent) vector. -/
theorem eq_alternatingValue_of_pairNext_invariant {w : Fin 4 → ℝ}
    (h : ∀ i, w (pairNext i) = w i) :
    w = alternatingValue (w 0) (w 1) := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · simpa [alternatingValue, pairNext] using h 0
  · simpa [alternatingValue, pairNext] using h 1

/-- The harmonic equation for this matrix says exactly that opposite rooms
have equal values. -/
theorem successorHarmonic_pairWeightedP_iff_pairNext {w : Fin 4 → ℝ} :
    SuccessorHarmonic pairWeightedP w ↔ ∀ i, w (pairNext i) = w i := by
  constructor
  · intro h i
    have hi := h i
    rw [show weightedOutside pairWeightedP w i = pairProjection w i from rfl,
      pairProjection_apply] at hi
    linarith
  · intro h i
    change pairProjection w i = w i
    rw [pairProjection_apply, h i]
    ring

/-- The complete harmonic space is two-dimensional: arbitrary values on the
two parity classes, with no further constraint. -/
theorem successorHarmonic_pairWeightedP_iff_exists_alternating {w : Fin 4 → ℝ} :
    SuccessorHarmonic pairWeightedP w ↔
      ∃ a b : ℝ, w = alternatingValue a b := by
  rw [successorHarmonic_pairWeightedP_iff_pairNext]
  constructor
  · intro h
    exact ⟨w 0, w 1, eq_alternatingValue_of_pairNext_invariant h⟩
  · rintro ⟨a, b, rfl⟩ i
    exact alternatingValue_pairNext a b i

/-- Full fixed-point classification for the genuinely weighted four-room
cycle at zero durations (equivalently, unit discounts). -/
theorem weightedCyclicFixed_zero_pairWeightedP_iff_exists_alternating
    (φ : ℝ → ℝ) (v : ℝ) {w : Fin 4 → ℝ} :
    WeightedCyclicFixed φ (fun _ => 0) (fun _ => 0) (fun _ => 0)
      pairWeightedP v w ↔ ∃ a b : ℝ, w = alternatingValue a b := by
  have hunit : WeightedCyclicFixed φ (fun _ => 0) (fun _ => 0) (fun _ => 0)
      pairWeightedP v w ↔ SuccessorHarmonic pairWeightedP w := by
    simpa [WeightedCyclicFixed, SafeAgents.expFactor] using
      (branchFixed_unitDiscounts_iff_successorHarmonic
        (φ := φ) (P := pairWeightedP) (v := v) (w := w))
  exact hunit.trans successorHarmonic_pairWeightedP_iff_exists_alternating

/-! ### Explicit eigenmodes and spectral coordinates -/

/-- The zero-sum parity mode `(d, -d, d, -d)`, with eigenvalue one. -/
noncomputable def pairParityMode (d : ℝ) : Fin 4 → ℝ :=
  alternatingValue d (-d)

/-- The opposite-pair contrast mode `(a, b, -a, -b)`, with eigenvalue zero. -/
noncomputable def pairContrast (a b : ℝ) : Fin 4 → ℝ :=
  ![a, b, -a, -b]

/-- Constant Fourier coordinate. -/
noncomputable def pairConstantCoeff (w : Fin 4 → ℝ) : ℝ :=
  (w 0 + w 1 + w 2 + w 3) / 4

/-- Parity Fourier coordinate. -/
noncomputable def pairParityCoeff (w : Fin 4 → ℝ) : ℝ :=
  (w 0 - w 1 + w 2 - w 3) / 4

/-- Contrast coordinate on rooms zero and two. -/
noncomputable def pairContrastLeftCoeff (w : Fin 4 → ℝ) : ℝ :=
  (w 0 - w 2) / 2

/-- Contrast coordinate on rooms one and three. -/
noncomputable def pairContrastRightCoeff (w : Fin 4 → ℝ) : ℝ :=
  (w 1 - w 3) / 2

/-- The parity mode has total sum zero. -/
theorem sum_pairParityMode (d : ℝ) : ∑ i, pairParityMode d i = 0 := by
  norm_num [pairParityMode, alternatingValue, Fin.sum_univ_four]

/-- Constant vectors are eigenvalue-one modes. -/
theorem pairProjection_const (c : ℝ) :
    pairProjection (fun _ : Fin 4 => c) = fun _ => c := by
  funext i
  rw [pairProjection_apply]
  ring

/-- The parity mode is fixed by the successor projection. -/
theorem pairProjection_pairParityMode (d : ℝ) :
    pairProjection (pairParityMode d) = pairParityMode d := by
  funext i
  exact weightedOutside_pairWeightedP_alternating d (-d) i

/-- The contrast modes span the eigenvalue-zero part. -/
theorem pairProjection_pairContrast (a b : ℝ) :
    pairProjection (pairContrast a b) = 0 := by
  funext i
  fin_cases i <;>
    norm_num [pairProjection_apply, pairContrast, pairNext, Pi.zero_apply]

/-- Every room vector has an explicit four-mode spectral decomposition.  The
first two summands have eigenvalue one and the last has eigenvalue zero. -/
theorem pair_four_mode_decomposition (w : Fin 4 → ℝ) :
    w = fun i => pairConstantCoeff w + pairParityMode (pairParityCoeff w) i +
      pairContrast (pairContrastLeftCoeff w) (pairContrastRightCoeff w) i := by
  funext i
  fin_cases i <;>
    norm_num [pairConstantCoeff, pairParityCoeff, pairContrastLeftCoeff,
      pairContrastRightCoeff, pairParityMode, alternatingValue, pairContrast] <;> ring

/-- The projection discards precisely the contrast coordinate. -/
theorem pairProjection_eq_constant_add_pairParityMode (w : Fin 4 → ℝ) :
    pairProjection w = fun i =>
      pairConstantCoeff w + pairParityMode (pairParityCoeff w) i := by
  funext i
  fin_cases i <;>
    norm_num [pairProjection_apply, pairNext, pairConstantCoeff, pairParityCoeff,
      pairParityMode, alternatingValue] <;> ring

/-- Within the fixed space, the constant and zero-sum parity modes give an
explicit two-coordinate decomposition of every alternating vector. -/
theorem alternatingValue_eq_constant_add_pairParityMode (a b : ℝ) :
    alternatingValue a b = fun i =>
      (a + b) / 2 + pairParityMode ((a - b) / 2) i := by
  funext i
  fin_cases i <;> norm_num [pairParityMode, alternatingValue] <;> ring

/-- The range of the projection is explicitly parity-alternating. -/
theorem pairProjection_eq_alternatingValue (w : Fin 4 → ℝ) :
    pairProjection w = alternatingValue (pairProjection w 0) (pairProjection w 1) :=
  eq_alternatingValue_of_pairNext_invariant (pairProjection_pairNext w)

/-- Fixed points of the linear projection are exactly the alternating vectors. -/
theorem pairProjection_fixed_iff_exists_alternating {w : Fin 4 → ℝ} :
    pairProjection w = w ↔ ∃ a b : ℝ, w = alternatingValue a b := by
  constructor
  · intro h
    refine ⟨pairProjection w 0, pairProjection w 1, ?_⟩
    exact h.symm.trans (pairProjection_eq_alternatingValue w)
  · rintro ⟨a, b, rfl⟩
    funext i
    exact weightedOutside_pairWeightedP_alternating a b i

/-! ### Boundary classification and sharp contraction constant -/

/-- For a nonempty deterministic cycle, unit-discount weighted fixed points
are exactly the constant vectors. -/
theorem branchFixed_dirac_finRotate_unitDiscounts_iff_exists_const {n : ℕ}
    (hn : 0 < n) {φ : ℝ → ℝ} {v : ℝ} {w : Fin n → ℝ} :
    BranchFixed φ (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (diracP (fun i => some (finRotate n i))) (fun _ => 0) v w ↔
        ∃ c : ℝ, w = fun _ => c := by
  have h := branchFixed_equalDiscounts_iff_weightedAffineFixed
    (φ := φ) (δ := 1) (P := diracP (fun i => some (finRotate n i)))
    (v := v) (w := w)
  rw [show ladderSlope (1 : ℝ) = 1 by norm_num [ladderSlope]] at h
  exact h.trans ((weightedAffineFixed_dirac_finRotate_iff_cyclicAffine
    (n := n) (a := 1) (w := w)).trans
      (cyclicAffineFixed_slope_one_iff_exists_const hn (w := w)))

/-- The optimal Lipschitz constant of the four-room zero-duration update on
the standard box `[1,2]` is exactly one.  The upper bound is nonexpansiveness;
the lower bound comes from two distinct constant fixed points. -/
theorem isLeast_weightedCyclicMap_zero_pairWeightedP_lipschitz (φ : ℝ → ℝ) :
    IsLeast {K : ℝ | ∀ w w' : Fin 4 → ℝ,
      w ∈ branchBox (ι := Fin 4) 2 → w' ∈ branchBox (ι := Fin 4) 2 →
        dist (weightedCyclicMap φ (fun _ => 0) (fun _ => 0) (fun _ => 0)
          pairWeightedP 2 w)
          (weightedCyclicMap φ (fun _ => 0) (fun _ => 0) (fun _ => 0)
            pairWeightedP 2 w') ≤ K * dist w w'} 1 := by
  constructor
  · intro w w' hw hw'
    have hmap (ψ : ℝ → ℝ) (u : Fin 4 → ℝ) :
        weightedCyclicMap ψ (fun _ => 0) (fun _ => 0) (fun _ => 0)
          pairWeightedP 2 u = weightedOutside pairWeightedP u := by
      funext i
      exact weightedCyclicMap_zero_durations ψ pairWeightedP 2 u i
    have h := dist_weightedCyclicMap_zero_pair_le (w := w) (w' := w') hw hw'
    simp only [hmap] at h ⊢
    simpa using h
  · intro K hK
    exact weightedCyclic_zero_one_le_lipschitzConstant
      (φ := φ) pairWeightedP_weightedStochastic hK

end SafeAgents.OpenHier.WeightedCyclicStructured

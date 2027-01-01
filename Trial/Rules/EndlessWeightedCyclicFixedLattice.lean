import Trial.Rules.EndlessWeightedCyclicOrder
import Mathlib.Order.FixedPoints

/-!
# Fixed-point lattice structure of a monotone weighted cyclic room

For one monotone weighted cyclic update on its invariant box, this file makes
the Knaster--Tarski fixed-point lattice explicit.  In addition to least and
greatest fixed points, it characterizes them using all post-fixed and pre-fixed
vectors and constructs the nearest fixed point above or below a one-sided
vector.  A zero-duration example shows that the meet in this lattice is not,
in general, the pointwise minimum of two fixed vectors.
-/

namespace SafeAgents.OpenHier.WeightedCyclicFixedLattice

open Set Function
open SafeAgents
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel
open SafeAgents.OpenHier.WeightedBranchingKernel
open SafeAgents.OpenHier.WeightedBranchingOrderSharpness
open SafeAgents.OpenHier.WeightedCyclicCoupling
open SafeAgents.OpenHier.WeightedCyclicOrder

variable {n : ℕ} {φ : ℝ → ℝ} {d₁ d₂ d₀ : Fin n → ℝ}
  {P : Fin n → Fin n → ℝ} {v : ℝ}

/-- A weighted cyclic update which preserves the invariant box and is monotone
there.  Bundling these two facts lets the order API be used without repeating
the duration and stochastic-row hypotheses in every theorem. -/
structure WeightedCyclicMonotoneMap (φ : ℝ → ℝ) (d₁ d₂ d₀ : Fin n → ℝ)
    (P : Fin n → Fin n → ℝ) (v : ℝ) : Prop where
  mapsTo : MapsTo (weightedCyclicBranchMap φ d₁ d₂ d₀ P v)
    (branchBox (ι := Fin n) v) (branchBox (ι := Fin n) v)
  monotoneOn : MonotoneOn (weightedCyclicBranchMap φ d₁ d₂ d₀ P v)
    (branchBox (ι := Fin n) v)

/-- The weighted cyclic update as an order homomorphism of the complete
lattice of vectors bundled in the invariant box. -/
noncomputable def weightedCyclicBoxOrderHom
    (h : WeightedCyclicMonotoneMap φ d₁ d₂ d₀ P v) :
    BranchBoxVector (Fin n) v →o BranchBoxVector (Fin n) v where
  toFun w := boxVector
    (weightedCyclicBranchMap φ d₁ d₂ d₀ P v (boxValue w))
    (h.mapsTo (boxValue_mem_branchBox w))
  monotone' w w' hww' := by
    intro i
    change weightedCyclicBranchMap φ d₁ d₂ d₀ P v (boxValue w) i ≤
      weightedCyclicBranchMap φ d₁ d₂ d₀ P v (boxValue w') i
    exact h.monotoneOn (boxValue_mem_branchBox w) (boxValue_mem_branchBox w')
      (fun j => hww' j) i

/-- The fixed points of a monotone weighted cyclic update form a complete
lattice.  Its order is the coordinatewise order inherited from the box; its
meets and joins need not be computed coordinatewise. -/
@[instance_reducible]
noncomputable def weightedCyclicBoxFixedCompleteLattice
    (h : WeightedCyclicMonotoneMap φ d₁ d₂ d₀ P v) :
    CompleteLattice (Function.fixedPoints (weightedCyclicBoxOrderHom h)) := by
  let _ : Fact (min (1 : ℝ) v ≤ max (1 : ℝ) v) := ⟨min_le_max⟩
  infer_instance

/-- The least fixed point is least among all post-fixed vectors in the box,
and the greatest fixed point is greatest among all pre-fixed vectors. -/
theorem exists_isLeast_postFixed_isGreatest_preFixed
    (h : WeightedCyclicMonotoneMap φ d₁ d₂ d₀ P v) :
    ∃ lo hi : Fin n → ℝ,
      IsLeast {w | w ∈ branchBox (ι := Fin n) v ∧
        weightedCyclicBranchMap φ d₁ d₂ d₀ P v w ≤ w} lo ∧
      IsGreatest {w | w ∈ branchBox (ι := Fin n) v ∧
        w ≤ weightedCyclicBranchMap φ d₁ d₂ d₀ P v w} hi := by
  let _ : Fact (min (1 : ℝ) v ≤ max (1 : ℝ) v) := ⟨min_le_max⟩
  let H := weightedCyclicBoxOrderHom h
  refine ⟨boxValue H.lfp, boxValue H.gfp, ?_, ?_⟩
  · constructor
    · refine ⟨boxValue_mem_branchBox H.lfp, ?_⟩
      intro i
      exact H.map_lfp.le i
    · intro w hw
      let ww : BranchBoxVector (Fin n) v := boxVector w hw.1
      have hpost : H ww ≤ ww := by
        intro i
        exact hw.2 i
      have hle := H.lfp_le hpost
      intro i
      exact hle i
  · constructor
    · refine ⟨boxValue_mem_branchBox H.gfp, ?_⟩
      intro i
      exact H.map_gfp.ge i
    · intro w hw
      let ww : BranchBoxVector (Fin n) v := boxVector w hw.1
      have hpre : ww ≤ H ww := by
        intro i
        exact hw.2 i
      have hle := H.le_gfp hpre
      intro i
      exact hle i

/-- A least post-fixed vector is itself a fixed point. -/
theorem mem_weightedCyclicFixedPoints_of_isLeast_postFixed
    (h : WeightedCyclicMonotoneMap φ d₁ d₂ d₀ P v) {lo : Fin n → ℝ}
    (hlo : IsLeast {w | w ∈ branchBox (ι := Fin n) v ∧
      weightedCyclicBranchMap φ d₁ d₂ d₀ P v w ≤ w} lo) :
    lo ∈ weightedCyclicFixedPoints φ d₁ d₂ d₀ P v := by
  have hmap : weightedCyclicBranchMap φ d₁ d₂ d₀ P v lo ∈
      branchBox (ι := Fin n) v := h.mapsTo hlo.1.1
  have hmapPost : weightedCyclicBranchMap φ d₁ d₂ d₀ P v
      (weightedCyclicBranchMap φ d₁ d₂ d₀ P v lo) ≤
      weightedCyclicBranchMap φ d₁ d₂ d₀ P v lo :=
    h.monotoneOn hmap hlo.1.1 hlo.1.2
  have hmem : weightedCyclicBranchMap φ d₁ d₂ d₀ P v lo ∈
      {w | w ∈ branchBox (ι := Fin n) v ∧
        weightedCyclicBranchMap φ d₁ d₂ d₀ P v w ≤ w} := ⟨hmap, hmapPost⟩
  have hge : lo ≤ weightedCyclicBranchMap φ d₁ d₂ d₀ P v lo :=
    hlo.2 hmem
  refine ⟨hlo.1.1, ?_⟩
  apply isFixedPt_branchMap_iff.1
  change weightedCyclicBranchMap φ d₁ d₂ d₀ P v lo = lo
  funext i
  exact le_antisymm (hlo.1.2 i) (hge i)

/-- A greatest pre-fixed vector is itself a fixed point. -/
theorem mem_weightedCyclicFixedPoints_of_isGreatest_preFixed
    (h : WeightedCyclicMonotoneMap φ d₁ d₂ d₀ P v) {hi : Fin n → ℝ}
    (hhi : IsGreatest {w | w ∈ branchBox (ι := Fin n) v ∧
      w ≤ weightedCyclicBranchMap φ d₁ d₂ d₀ P v w} hi) :
    hi ∈ weightedCyclicFixedPoints φ d₁ d₂ d₀ P v := by
  have hmap : weightedCyclicBranchMap φ d₁ d₂ d₀ P v hi ∈
      branchBox (ι := Fin n) v := h.mapsTo hhi.1.1
  have hmapPre : weightedCyclicBranchMap φ d₁ d₂ d₀ P v hi ≤
      weightedCyclicBranchMap φ d₁ d₂ d₀ P v
        (weightedCyclicBranchMap φ d₁ d₂ d₀ P v hi) :=
    h.monotoneOn hhi.1.1 hmap hhi.1.2
  have hmem : weightedCyclicBranchMap φ d₁ d₂ d₀ P v hi ∈
      {w | w ∈ branchBox (ι := Fin n) v ∧
        w ≤ weightedCyclicBranchMap φ d₁ d₂ d₀ P v w} := ⟨hmap, hmapPre⟩
  have hle : weightedCyclicBranchMap φ d₁ d₂ d₀ P v hi ≤ hi :=
    hhi.2 hmem
  refine ⟨hhi.1.1, ?_⟩
  apply isFixedPt_branchMap_iff.1
  change weightedCyclicBranchMap φ d₁ d₂ d₀ P v hi = hi
  funext i
  exact le_antisymm (hle i) (hhi.1.2 i)

/-- The extremal one-sided vectors are fixed points, with the stated universal
comparison properties. -/
theorem exists_mem_fixedPoints_isLeast_postFixed_isGreatest_preFixed
    (h : WeightedCyclicMonotoneMap φ d₁ d₂ d₀ P v) :
    ∃ lo hi : Fin n → ℝ,
      lo ∈ weightedCyclicFixedPoints φ d₁ d₂ d₀ P v ∧
      hi ∈ weightedCyclicFixedPoints φ d₁ d₂ d₀ P v ∧
      IsLeast {w | w ∈ branchBox (ι := Fin n) v ∧
        weightedCyclicBranchMap φ d₁ d₂ d₀ P v w ≤ w} lo ∧
      IsGreatest {w | w ∈ branchBox (ι := Fin n) v ∧
        w ≤ weightedCyclicBranchMap φ d₁ d₂ d₀ P v w} hi := by
  obtain ⟨lo, hi, hlo, hhi⟩ := exists_isLeast_postFixed_isGreatest_preFixed h
  exact ⟨lo, hi, mem_weightedCyclicFixedPoints_of_isLeast_postFixed h hlo,
    mem_weightedCyclicFixedPoints_of_isGreatest_preFixed h hhi, hlo, hhi⟩

/-- A pre-fixed vector has a least fixed point above it. -/
theorem exists_isLeast_fixedAbove_of_preFixed
    (h : WeightedCyclicMonotoneMap φ d₁ d₂ d₀ P v) {w : Fin n → ℝ}
    (hw : w ∈ branchBox (ι := Fin n) v)
    (hpre : w ≤ weightedCyclicBranchMap φ d₁ d₂ d₀ P v w) :
    ∃ z : Fin n → ℝ, IsLeast
      {z | z ∈ weightedCyclicFixedPoints φ d₁ d₂ d₀ P v ∧ w ≤ z} z := by
  let _ : Fact (min (1 : ℝ) v ≤ max (1 : ℝ) v) := ⟨min_le_max⟩
  let H := weightedCyclicBoxOrderHom h
  let ww : BranchBoxVector (Fin n) v := boxVector w hw
  have hpre' : ww ≤ H ww := by
    intro i
    exact hpre i
  let z := H.nextFixed ww hpre'
  refine ⟨boxValue z.1, ?_⟩
  constructor
  · constructor
    · constructor
      · exact boxValue_mem_branchBox z.1
      · intro i
        have hi := congrArg (fun u : BranchBoxVector (Fin n) v => (u i).val) z.2
        exact hi
    · intro i
      exact H.le_nextFixed hpre' i
  · intro z' hz'
    let zz : BranchBoxVector (Fin n) v := boxVector z' hz'.1.1
    have hzz : H zz = zz := by
      funext i
      apply Subtype.ext
      exact hz'.1.2 i
    let zzfixed : Function.fixedPoints H := ⟨zz, hzz⟩
    have hle : z ≤ zzfixed := H.nextFixed_le hpre' hz'.2
    intro i
    exact hle i

/-- A post-fixed vector has a greatest fixed point below it. -/
theorem exists_isGreatest_fixedBelow_of_postFixed
    (h : WeightedCyclicMonotoneMap φ d₁ d₂ d₀ P v) {w : Fin n → ℝ}
    (hw : w ∈ branchBox (ι := Fin n) v)
    (hpost : weightedCyclicBranchMap φ d₁ d₂ d₀ P v w ≤ w) :
    ∃ z : Fin n → ℝ, IsGreatest
      {z | z ∈ weightedCyclicFixedPoints φ d₁ d₂ d₀ P v ∧ z ≤ w} z := by
  let _ : Fact (min (1 : ℝ) v ≤ max (1 : ℝ) v) := ⟨min_le_max⟩
  let H := weightedCyclicBoxOrderHom h
  let ww : BranchBoxVector (Fin n) v := boxVector w hw
  have hpost' : H ww ≤ ww := by
    intro i
    exact hpost i
  let z := H.prevFixed ww hpost'
  refine ⟨boxValue z.1, ?_⟩
  constructor
  · constructor
    · constructor
      · exact boxValue_mem_branchBox z.1
      · intro i
        have hi := congrArg (fun u : BranchBoxVector (Fin n) v => (u i).val) z.2
        exact hi
    · intro i
      exact H.prevFixed_le hpost' i
  · intro z' hz'
    let zz : BranchBoxVector (Fin n) v := boxVector z' hz'.1.1
    have hzz : H zz = zz := by
      funext i
      apply Subtype.ext
      exact hz'.1.2 i
    let zzfixed : Function.fixedPoints H := ⟨zz, hzz⟩
    have hle : zzfixed ≤ z := H.le_prevFixed hpost' hz'.2
    intro i
    exact hle i

/-- Equal staying durations provide the box-preservation and monotonicity
arguments needed by the fixed-point lattice API. -/
theorem weightedCyclicMonotoneMap_of_stayingEq
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hd₀ : ∀ i, 0 ≤ d₀ i) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (hP : WeightedStochastic P) (hv : 0 < v)
    (h12 : ∀ i, d₁ i = d₂ i) :
    WeightedCyclicMonotoneMap φ d₁ d₂ d₀ P v where
  mapsTo _ hw := weightedCyclicBranchMap_mem_branchBox hφ hd₀ hd₁ hd₂ hP hv hw
  monotoneOn := weightedCyclicBranchMap_monotoneOn_of_staying_eq hP hd₁ h12

/-- For equal staying durations, the extremal one-sided characterizations need
no continuity or strict-contraction assumption on the level-reading law. -/
theorem exists_isLeast_postFixed_isGreatest_preFixed_of_stayingEq
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hd₀ : ∀ i, 0 ≤ d₀ i) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (hP : WeightedStochastic P) (hv : 0 < v)
    (h12 : ∀ i, d₁ i = d₂ i) :
    ∃ lo hi : Fin n → ℝ,
      IsLeast {w | w ∈ branchBox (ι := Fin n) v ∧
        weightedCyclicBranchMap φ d₁ d₂ d₀ P v w ≤ w} lo ∧
      IsGreatest {w | w ∈ branchBox (ι := Fin n) v ∧
        w ≤ weightedCyclicBranchMap φ d₁ d₂ d₀ P v w} hi :=
  exists_isLeast_postFixed_isGreatest_preFixed
    (weightedCyclicMonotoneMap_of_stayingEq hφ hd₀ hd₁ hd₂ hP hv h12)

/-! ### The lattice meet is not pointwise minimum -/

/-- Room zero averages rooms one and two; the other two rooms are absorbing. -/
noncomputable def absorbingPairP (i j : Fin 3) : ℝ :=
  if i = 0 then (if j = 0 then 0 else 1 / 2) else if j = i then 1 else 0

theorem absorbingPairP_weightedStochastic : WeightedStochastic absorbingPairP := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [absorbingPairP]
  · intro i
    fin_cases i <;> norm_num [absorbingPairP, Fin.sum_univ_three]

/-- Two harmonic vectors in the invariant box `[1,2]`. -/
noncomputable def absorbingPairLeft : Fin 3 → ℝ := ![3 / 2, 2, 1]
noncomputable def absorbingPairRight : Fin 3 → ℝ := ![3 / 2, 1, 2]

theorem weightedOutside_absorbingPairP_left (i : Fin 3) :
    weightedOutside absorbingPairP absorbingPairLeft i = absorbingPairLeft i := by
  fin_cases i <;>
    norm_num [weightedOutside, absorbingPairP, absorbingPairLeft, Fin.sum_univ_three]

theorem weightedOutside_absorbingPairP_right (i : Fin 3) :
    weightedOutside absorbingPairP absorbingPairRight i = absorbingPairRight i := by
  fin_cases i <;>
    norm_num [weightedOutside, absorbingPairP, absorbingPairRight, Fin.sum_univ_three]

/-- At zero durations the room equation is precisely the successor-average
equation, independently of the level-reading law. -/
theorem weightedCyclicFixed_absorbingPairLeft (φ : ℝ → ℝ) (v : ℝ) :
    WeightedCyclicFixed φ (fun _ => 0) (fun _ => 0) (fun _ => 0)
      absorbingPairP v absorbingPairLeft := by
  rw [weightedCyclicFixed_iff]
  intro i
  simpa [expFactor, weightedOutside_absorbingPairP_left] using
    (selfRoomMap_unit_discounts φ (absorbingPairLeft i) (absorbingPairLeft i))

theorem weightedCyclicFixed_absorbingPairRight (φ : ℝ → ℝ) (v : ℝ) :
    WeightedCyclicFixed φ (fun _ => 0) (fun _ => 0) (fun _ => 0)
      absorbingPairP v absorbingPairRight := by
  rw [weightedCyclicFixed_iff]
  intro i
  simpa [expFactor, weightedOutside_absorbingPairP_right] using
    (selfRoomMap_unit_discounts φ (absorbingPairRight i) (absorbingPairRight i))

/-- The pointwise minimum has value `3/2` in room zero but successor average
zero-one boundary value `1`, so it is not fixed. -/
theorem weightedCyclicFixed_pointwiseMin_absorbingPair_not (φ : ℝ → ℝ) (v : ℝ) :
    ¬ WeightedCyclicFixed φ (fun _ => 0) (fun _ => 0) (fun _ => 0)
      absorbingPairP v (fun i => min (absorbingPairLeft i) (absorbingPairRight i)) := by
  intro h
  rw [weightedCyclicFixed_iff] at h
  have h0 := h 0
  simp only [expFactor, mul_zero, neg_zero, Real.exp_zero] at h0
  rw [selfRoomMap_unit_discounts] at h0
  norm_num [weightedOutside, absorbingPairP, absorbingPairLeft, absorbingPairRight,
    Fin.sum_univ_three] at h0

/-- This is a monotone weighted cyclic room on the box `[1,2]`. -/
theorem absorbingPairMonotoneMap :
    WeightedCyclicMonotoneMap identityΦ (fun _ : Fin 3 => 0) (fun _ : Fin 3 => 0)
      (fun _ : Fin 3 => 0) absorbingPairP 2 :=
  weightedCyclicMonotoneMap_of_stayingEq identityΦ_mem_Icc
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    absorbingPairP_weightedStochastic (by norm_num) (fun _ => rfl)

/-- Both harmonic vectors belong to the boxed fixed-point set, but their
pointwise minimum does not.  Thus the complete-lattice meet cannot in general
be computed coordinatewise. -/
theorem exists_mem_fixedPoints_pointwiseMin_not_mem :
    ∃ w w' : Fin 3 → ℝ,
      w ∈ weightedCyclicFixedPoints identityΦ (fun _ => 0) (fun _ => 0)
        (fun _ => 0) absorbingPairP 2 ∧
      w' ∈ weightedCyclicFixedPoints identityΦ (fun _ => 0) (fun _ => 0)
        (fun _ => 0) absorbingPairP 2 ∧
      (fun i => min (w i) (w' i)) ∉ weightedCyclicFixedPoints identityΦ
        (fun _ => 0) (fun _ => 0) (fun _ => 0) absorbingPairP 2 := by
  refine ⟨absorbingPairLeft, absorbingPairRight, ?_, ?_, ?_⟩
  · constructor
    · rw [mem_branchBox]
      intro i
      fin_cases i <;> norm_num [absorbingPairLeft]
    · exact weightedCyclicFixed_absorbingPairLeft identityΦ 2
  · constructor
    · rw [mem_branchBox]
      intro i
      fin_cases i <;> norm_num [absorbingPairRight]
    · exact weightedCyclicFixed_absorbingPairRight identityΦ 2
  · intro h
    exact weightedCyclicFixed_pointwiseMin_absorbingPair_not identityΦ 2 h.2

end SafeAgents.OpenHier.WeightedCyclicFixedLattice

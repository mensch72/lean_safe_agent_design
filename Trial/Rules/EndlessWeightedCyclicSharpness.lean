import Trial.Rules.EndlessWeightedCyclicCoupling
import Trial.Rules.EndlessCyclicRankedComparison
import Trial.Rules.EndlessWeightedDeterministicBridge

/-!
# Sharpness and rotation counterexamples for weighted cyclic rooms

The scalar weighted cyclic map is the weighted branching map with zero terminal
weight. At zero durations it returns the stochastic successor average. Thus
constant vectors always give distinct positive fixed points, and the explicit
four-room matrix below also has nonconstant, rotation-covariant fixed points
even though every row has two genuinely weighted successors.
-/

namespace SafeAgents.OpenHier.WeightedCyclicSharpness

open Set Function Topology
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel
open SafeAgents.OpenHier.CyclicLevelReadingKernel
open SafeAgents.OpenHier.WeightedCyclicCoupling
open SafeAgents.OpenHier.WeightedBranchingKernel
open SafeAgents.OpenHier.WeightedBranchingOrderSharpness
open SafeAgents.OpenHier.OpenCyclicRankedComparison
open SafeAgents.OpenHier.WeightedDeterministicBridge

/-! ### The room-local weighted cyclic scalar system -/

/-- The weighted cyclic update, expressed through the generic weighted
branching kernel. The terminal weight is zero and `v` only determines the
invariant box. -/
noncomputable def weightedCyclicMap {n : ℕ} (φ : ℝ → ℝ)
    (d₁ d₂ d₀ : Fin n → ℝ) (P : Fin n → Fin n → ℝ) (v : ℝ)
    (w : Fin n → ℝ) : Fin n → ℝ :=
  branchMap φ (fun i => expFactor 1 (d₀ i)) (fun i => expFactor 1 (d₁ i))
    (fun i => expFactor 1 (d₂ i)) P (fun _ => 0) v w

/-- Room-local fixed points of the weighted cyclic update. -/
def WeightedCyclicFixed {n : ℕ} (φ : ℝ → ℝ)
    (d₁ d₂ d₀ : Fin n → ℝ) (P : Fin n → Fin n → ℝ) (v : ℝ)
    (w : Fin n → ℝ) : Prop :=
  BranchFixed φ (fun i => expFactor 1 (d₀ i)) (fun i => expFactor 1 (d₁ i))
    (fun i => expFactor 1 (d₂ i)) P (fun _ => 0) v w

theorem weightedCyclicFixed_iff_isFixedPt {n : ℕ} {φ : ℝ → ℝ}
    {d₁ d₂ d₀ : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {v : ℝ} {w : Fin n → ℝ} :
    WeightedCyclicFixed φ d₁ d₂ d₀ P v w ↔
      IsFixedPt (weightedCyclicMap φ d₁ d₂ d₀ P v) w := by
  exact isFixedPt_branchMap_iff.symm

theorem weightedCyclicMap_apply {n : ℕ} (φ : ℝ → ℝ)
    (d₁ d₂ d₀ : Fin n → ℝ) (P : Fin n → Fin n → ℝ) (v : ℝ)
    (w : Fin n → ℝ) (i : Fin n) :
    weightedCyclicMap φ d₁ d₂ d₀ P v w i =
      selfRoomMap φ (expFactor 1 (d₀ i)) (expFactor 1 (d₁ i))
        (expFactor 1 (d₂ i)) (weightedOutside P w i) (w i) := by
  unfold weightedCyclicMap branchMap
  rw [show outside P (fun _ => 0) v w i = weightedOutside P w i by
    simp [outside, weightedOutside]]

/-- Zero terminal weight turns the generic stochastic-weight hypothesis into
exactly the row-stochastic hypothesis of the cyclic model. -/
theorem stochasticWeights_zero_terminal_iff {n : ℕ} {P : Fin n → Fin n → ℝ} :
    StochasticWeights P (fun _ : Fin n => (0 : ℝ)) ↔ WeightedStochastic P := by
  constructor
  · rintro ⟨hP, _hr, hsum⟩
    exact ⟨hP, fun i => by simpa using hsum i⟩
  · rintro ⟨hP, hsum⟩
    refine ⟨hP, fun _ => le_rfl, ?_⟩
    intro i
    simpa using hsum i

/-- With all durations zero, the weighted cyclic update is just the successor
average; in particular it does not depend on the level-reading law. -/
theorem weightedCyclicMap_zero_durations {n : ℕ} (φ : ℝ → ℝ)
    (P : Fin n → Fin n → ℝ) (v : ℝ) (w : Fin n → ℝ) (i : Fin n) :
    weightedCyclicMap φ (fun _ => 0) (fun _ => 0) (fun _ => 0) P v w i =
      weightedOutside P w i := by
  rw [weightedCyclicMap_apply]
  simpa [expFactor] using
    (selfRoomMap_unit_discounts φ (weightedOutside P w i) (w i))

theorem weightedCyclicMap_eq_of_fixed {n : ℕ} {φ : ℝ → ℝ}
    {d₁ d₂ d₀ : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {v : ℝ} {w : Fin n → ℝ}
    (h : WeightedCyclicFixed φ d₁ d₂ d₀ P v w) :
    weightedCyclicMap φ d₁ d₂ d₀ P v w = w :=
  (weightedCyclicFixed_iff_isFixedPt.1 h).eq

/-! ### Zero durations: positive non-uniqueness for every stochastic cycle -/

theorem weightedCyclicFixed_const_zero {n : ℕ} (φ : ℝ → ℝ)
    {P : Fin n → Fin n → ℝ} (hP : WeightedStochastic P) (v c : ℝ) :
    WeightedCyclicFixed φ (fun _ => 0) (fun _ => 0) (fun _ => 0) P v
      (fun _ => c) := by
  intro i
  change weightedCyclicMap φ (fun _ => 0) (fun _ => 0) (fun _ => 0) P v
    (fun _ => c) i = c
  rw [weightedCyclicMap_zero_durations]
  unfold weightedOutside
  rw [← Finset.sum_mul, hP.2 i, one_mul]

/-- Every nonempty weighted stochastic cycle has at least two positive
zero-duration solutions. This applies to deterministic and genuinely
multi-successor rows alike. -/
theorem weightedCyclicFixed_zero_nonunique {n : ℕ} [NeZero n] (φ : ℝ → ℝ)
    {P : Fin n → Fin n → ℝ} (hP : WeightedStochastic P) (v : ℝ) :
    ∃ w w' : Fin n → ℝ, CyclicPositiveValues w ∧ CyclicPositiveValues w' ∧
      WeightedCyclicFixed φ (fun _ => 0) (fun _ => 0) (fun _ => 0) P v w ∧
      WeightedCyclicFixed φ (fun _ => 0) (fun _ => 0) (fun _ => 0) P v w' ∧
      w ≠ w' := by
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  refine ⟨fun _ => 1, fun _ => 2, ?_, ?_,
    weightedCyclicFixed_const_zero φ hP v 1,
    weightedCyclicFixed_const_zero φ hP v 2, ?_⟩
  · intro j
    norm_num
  · intro j
    norm_num
  · intro h
    have hi := congrFun h i
    norm_num at hi

theorem two_mem_branchBox_two {n : ℕ} :
    (fun _ : Fin n => (2 : ℝ)) ∈ branchBox (ι := Fin n) 2 := by
  rw [mem_branchBox]
  intro i
  norm_num

/-- The actual Lipschitz constant on the nontrivial box is at least one in the
zero-duration case: the distinct constant fixed points one and two are unchanged
by the update. -/
theorem weightedCyclic_zero_one_le_lipschitzConstant {n : ℕ} [NeZero n]
    {φ : ℝ → ℝ} {P : Fin n → Fin n → ℝ} {K : ℝ} (hP : WeightedStochastic P)
    (h : ∀ w w' : Fin n → ℝ,
      w ∈ branchBox (ι := Fin n) 2 → w' ∈ branchBox (ι := Fin n) 2 →
        dist (weightedCyclicMap φ (fun _ => 0) (fun _ => 0) (fun _ => 0) P 2 w)
          (weightedCyclicMap φ (fun _ => 0) (fun _ => 0) (fun _ => 0) P 2 w') ≤
            K * dist w w') :
    1 ≤ K := by
  have h₁ := h (fun _ => 1) (fun _ => 2) (one_mem_branchBox 2) two_mem_branchBox_two
  have hmap₁ : weightedCyclicMap φ (fun _ => 0) (fun _ => 0) (fun _ => 0) P 2
      (fun _ : Fin n => (1 : ℝ)) = (fun _ => 1) :=
    weightedCyclicMap_eq_of_fixed (weightedCyclicFixed_const_zero φ hP 2 1)
  have hmap₂ : weightedCyclicMap φ (fun _ => 0) (fun _ => 0) (fun _ => 0) P 2
      (fun _ : Fin n => (2 : ℝ)) = (fun _ => 2) :=
    weightedCyclicMap_eq_of_fixed (weightedCyclicFixed_const_zero φ hP 2 2)
  rw [hmap₁, hmap₂] at h₁
  norm_num [dist_pi_const, Real.dist_eq] at h₁
  exact h₁

/-- Consequently no strict sup-norm contraction hypothesis can hold on the box
in this zero-duration regime. -/
theorem weightedCyclic_zero_no_strict_contraction {n : ℕ} [NeZero n]
    {φ : ℝ → ℝ} {P : Fin n → Fin n → ℝ} {K : ℝ} (hP : WeightedStochastic P)
    (hK : K < 1)
    (h : ∀ w w' : Fin n → ℝ,
      w ∈ branchBox (ι := Fin n) 2 → w' ∈ branchBox (ι := Fin n) 2 →
        dist (weightedCyclicMap φ (fun _ => 0) (fun _ => 0) (fun _ => 0) P 2 w)
          (weightedCyclicMap φ (fun _ => 0) (fun _ => 0) (fun _ => 0) P 2 w') ≤
            K * dist w w') :
    False :=
  (not_lt_of_ge (weightedCyclic_zero_one_le_lipschitzConstant hP h)) hK

/-! ### A genuinely weighted, rotation-invariant four-room example -/

/-- Half the leaving mass stays at the current room and half moves to the
opposite room. Each row therefore has two positive successor weights. -/
noncomputable def pairWeightedP (i j : Fin 4) : ℝ :=
  if j = i then 1 / 2 else if j = pairNext i then 1 / 2 else 0

theorem pairWeightedP_nonneg (i j : Fin 4) : 0 ≤ pairWeightedP i j := by
  by_cases hji : j = i
  · simp [pairWeightedP, hji]
  · by_cases hjn : j = pairNext i
    · simp [pairWeightedP, hjn]
    · simp [pairWeightedP, hji, hjn]

theorem pairWeightedP_self_pos (i : Fin 4) : 0 < pairWeightedP i i := by
  norm_num [pairWeightedP]

theorem pairWeightedP_pairNext_pos (i : Fin 4) :
    0 < pairWeightedP i (pairNext i) := by
  norm_num [pairWeightedP, pairNext_ne_self i]

theorem pairWeightedP_weightedStochastic : WeightedStochastic pairWeightedP := by
  refine ⟨pairWeightedP_nonneg, ?_⟩
  intro i
  fin_cases i <;>
    norm_num [pairWeightedP, pairNext, Fin.sum_univ_four]

/-- The matrix is invariant under the one-step rotation. -/
theorem pairWeightedP_rotate (i j : Fin 4) :
    pairWeightedP (rotate i) (rotate j) = pairWeightedP i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [pairWeightedP, pairNext, rotate]

theorem weightedOutside_pairWeightedP_alternating (a b : ℝ) (i : Fin 4) :
    weightedOutside pairWeightedP (alternatingValue a b) i =
      alternatingValue a b i := by
  fin_cases i <;>
    simp [weightedOutside, pairWeightedP, pairNext, alternatingValue,
      Fin.sum_univ_four] <;> ring

/-- Rotation of the successor average is exact for this circulant matrix. -/
theorem weightedOutside_pairWeightedP_rotate (w : Fin 4 → ℝ) (i : Fin 4) :
    weightedOutside pairWeightedP (fun j => w (rotate j)) (rotate i) =
      weightedOutside pairWeightedP w i := by
  fin_cases i <;>
    simp [weightedOutside, pairWeightedP, pairNext, rotate, Fin.sum_univ_four] <;>
    ring

theorem weightedCyclicFixed_pair_alternating (φ : ℝ → ℝ) (v a b : ℝ) :
    WeightedCyclicFixed φ (fun _ => 0) (fun _ => 0) (fun _ => 0)
      pairWeightedP v (alternatingValue a b) := by
  intro i
  change weightedCyclicMap φ (fun _ => 0) (fun _ => 0) (fun _ => 0)
    pairWeightedP v (alternatingValue a b) i = alternatingValue a b i
  rw [weightedCyclicMap_zero_durations, weightedOutside_pairWeightedP_alternating]

/-- At zero durations the whole four-room update commutes with rotation. -/
theorem weightedCyclicMap_zero_pair_rotate (φ : ℝ → ℝ) (v : ℝ)
    (w : Fin 4 → ℝ) (i : Fin 4) :
    weightedCyclicMap φ (fun _ => 0) (fun _ => 0) (fun _ => 0) pairWeightedP v
        (fun j => w (rotate j)) (rotate i) =
      weightedCyclicMap φ (fun _ => 0) (fun _ => 0) (fun _ => 0) pairWeightedP v w i := by
  rw [weightedCyclicMap_zero_durations, weightedCyclicMap_zero_durations,
    weightedOutside_pairWeightedP_rotate]

theorem alternatingValue_cyclicPositive {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    CyclicPositiveValues (alternatingValue a b) := by
  intro i
  by_cases hi : i.val % 2 = 0
  · simpa [alternatingValue, hi] using ha
  · simpa [alternatingValue, hi] using hb

theorem alternatingValue_rotate (a b : ℝ) :
    (fun i => alternatingValue a b (rotate i)) = alternatingValue b a := by
  funext i
  fin_cases i <;> rfl

theorem alternatingValue_swap_ne {a b : ℝ} (hab : a ≠ b) :
    alternatingValue a b ≠ alternatingValue b a := by
  intro h
  apply hab
  have h₀ := congrFun h 0
  simpa [alternatingValue] using h₀

/-- Two positive, distinct, nonconstant fixed points are exchanged by rotation.
This is not the deterministic single-successor phenomenon: `pairWeightedP` has
two positive entries in every row. -/
theorem weightedCyclicFixed_pair_positive_nonunique (φ : ℝ → ℝ) (v : ℝ) :
    ∃ w w' : Fin 4 → ℝ, CyclicPositiveValues w ∧ CyclicPositiveValues w' ∧
      WeightedCyclicFixed φ (fun _ => 0) (fun _ => 0) (fun _ => 0) pairWeightedP v w ∧
      WeightedCyclicFixed φ (fun _ => 0) (fun _ => 0) (fun _ => 0) pairWeightedP v w' ∧
      w ≠ w' ∧ w' = (fun i => w (rotate i)) ∧ w 0 ≠ w 1 := by
  refine ⟨alternatingValue 1 2, alternatingValue 2 1,
    alternatingValue_cyclicPositive (by norm_num) (by norm_num),
    alternatingValue_cyclicPositive (by norm_num) (by norm_num),
    weightedCyclicFixed_pair_alternating φ v 1 2,
    weightedCyclicFixed_pair_alternating φ v 2 1, ?_, ?_, ?_⟩
  · exact alternatingValue_swap_ne (by norm_num)
  · exact (alternatingValue_rotate 1 2).symm
  · exact alternatingValue_nonconstant (by norm_num)

/-- The generic per-room contraction bound is exactly one for this example when
the level law has Lipschitz constant zero. -/
theorem pairWeightedP_branchLip_zero (i : Fin 4) :
    branchLip (fun _ : Fin 4 => expFactor 1 (0 : ℝ))
      (fun _ : Fin 4 => expFactor 1 (0 : ℝ))
      (fun _ : Fin 4 => expFactor 1 (0 : ℝ)) pairWeightedP 2 0 i = 1 := by
  unfold branchLip
  rw [pairWeightedP_weightedStochastic.2 i]
  norm_num [expFactor]

/-! ### Deterministic, one-room, and terminal-edge specializations -/

theorem weightedOutside_dirac_some {n : ℕ} (next : Fin n → Fin n)
    (w : Fin n → ℝ) (i : Fin n) :
    weightedOutside (diracP (fun k => some (next k))) w i = w (next i) := by
  unfold weightedOutside
  simp [diracP]

/-- All successor mass on one prescribed room recovers the ordinary room map. -/
theorem weightedCyclicMap_dirac {n : ℕ} (next : Fin n → Fin n) (φ : ℝ → ℝ)
    (d₁ d₂ d₀ : Fin n → ℝ) (v : ℝ) (w : Fin n → ℝ) (i : Fin n) :
    weightedCyclicMap φ d₁ d₂ d₀ (diracP (fun k => some (next k))) v w i =
      selfRoomMap φ (expFactor 1 (d₀ i)) (expFactor 1 (d₁ i))
        (expFactor 1 (d₂ i)) (w (next i)) (w i) := by
  rw [weightedCyclicMap_apply, weightedOutside_dirac_some]

theorem weightedCyclicMap_dirac_cyclicSuccessor {n : ℕ} (φ : ℝ → ℝ)
    (d₁ d₂ d₀ : Fin n → ℝ) (v : ℝ) :
    weightedCyclicMap φ d₁ d₂ d₀
        (diracP (fun k => some (cyclicSuccessor n k))) v =
      cyclicProductMap φ d₁ d₂ d₀ := by
  funext w i
  rw [weightedCyclicMap_dirac]
  rfl

/-- For a deterministic cyclic successor, the weighted and unweighted
fixed-point predicates are exactly equivalent. -/
theorem weightedCyclicFixed_dirac_cyclicSuccessor_iff {n : ℕ} {φ : ℝ → ℝ}
    {d₁ d₂ d₀ : Fin n → ℝ} {v : ℝ} {w : Fin n → ℝ} :
    WeightedCyclicFixed φ d₁ d₂ d₀
        (diracP (fun k => some (cyclicSuccessor n k))) v w ↔
      CyclicFixedPoints φ d₁ d₂ d₀ w := by
  rw [weightedCyclicFixed_iff_isFixedPt, cyclicFixedPoints_iff_isFixedPt,
    weightedCyclicMap_dirac_cyclicSuccessor]

/-- In a one-room stochastic cycle every vector is fixed at zero durations. -/
theorem weightedCyclicFixed_zero_one_room (φ : ℝ → ℝ)
    {P : Fin 1 → Fin 1 → ℝ} (hP : WeightedStochastic P) (v : ℝ)
    (w : Fin 1 → ℝ) :
    WeightedCyclicFixed φ (fun _ => 0) (fun _ => 0) (fun _ => 0) P v w := by
  intro i
  change weightedCyclicMap φ (fun _ => 0) (fun _ => 0) (fun _ => 0) P v w i = w i
  rw [weightedCyclicMap_zero_durations]
  unfold weightedOutside
  rw [Fin.sum_univ_one]
  have hrow := hP.2 i
  rw [Fin.sum_univ_one] at hrow
  have hi : (0 : Fin 1) = i := Subsingleton.elim _ _
  subst i
  rw [hrow, one_mul]

/-- Positive terminal weight is precisely missing successor-row mass. -/
theorem sum_successors_lt_one_of_terminal_pos {ι : Type*} [Fintype ι]
    {P : ι → ι → ℝ} {r : ι → ℝ} (hsw : StochasticWeights P r)
    {i : ι} (hi : 0 < r i) :
    (∑ j, P i j) < 1 := by
  have hsum := hsw.2.2 i
  linarith

theorem terminal_stochasticWeights {n : ℕ} :
    StochasticWeights (fun _ : Fin n => fun _ => (0 : ℝ)) (fun _ => (1 : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intros
    norm_num
  · intros
    norm_num
  · intro i
    simp

/-- With all weight on the terminal edge, the generic weighted update has no
successor average and has outside value exactly `v`. -/
theorem branchMap_terminal_apply {n : ℕ} (φ : ℝ → ℝ)
    (d₁ d₂ d₀ : Fin n → ℝ) (v : ℝ) (w : Fin n → ℝ) (i : Fin n) :
    branchMap φ (fun k => expFactor 1 (d₀ k)) (fun k => expFactor 1 (d₁ k))
        (fun k => expFactor 1 (d₂ k)) (fun _ _ => 0) (fun _ => 1) v w i =
      selfRoomMap φ (expFactor 1 (d₀ i)) (expFactor 1 (d₁ i))
        (expFactor 1 (d₂ i)) v (w i) := by
  simp [branchMap, outside]

/-- The constant level law has Lipschitz constant zero after level reading. -/
theorem identityΦ_levelReadingLipschitz_two :
    LevelReadingLipschitzOn identityΦ 2 0 := by
  intro x _ y _
  simp [identityΦ]

/-- The generic branching estimate gives nonexpansiveness of the explicit
four-room zero-duration update. -/
theorem dist_weightedCyclicMap_zero_pair_le {w w' : Fin 4 → ℝ}
    (hw : w ∈ branchBox (ι := Fin 4) 2) (hw' : w' ∈ branchBox (ι := Fin 4) 2) :
    dist (weightedCyclicMap identityΦ (fun _ => 0) (fun _ => 0) (fun _ => 0)
      pairWeightedP 2 w)
      (weightedCyclicMap identityΦ (fun _ => 0) (fun _ => 0) (fun _ => 0)
        pairWeightedP 2 w') ≤ dist w w' := by
  have hsw : StochasticWeights pairWeightedP (fun _ : Fin 4 => (0 : ℝ)) :=
    stochasticWeights_zero_terminal_iff.2 pairWeightedP_weightedStochastic
  have h := dist_branchMap_le (φ := identityΦ)
    (e₀ := fun _ : Fin 4 => expFactor 1 (0 : ℝ))
    (e₁ := fun _ : Fin 4 => expFactor 1 (0 : ℝ))
    (e₂ := fun _ : Fin 4 => expFactor 1 (0 : ℝ))
    (P := pairWeightedP) (r := fun _ => 0) (v := 2) (L := 0) (K := 1)
    (fun x => identityΦ_mem_Icc x)
    (fun _ => by simp [expFactor]) (fun _ => by simp [expFactor])
    (fun _ => by simp [expFactor]) hsw (by norm_num)
    identityΦ_levelReadingLipschitz_two
    (fun i => by rw [pairWeightedP_branchLip_zero i]) (by norm_num) hw hw'
  simpa [weightedCyclicMap] using h

/-- In particular, the explicit genuinely weighted rotation example admits no
strict sup-norm contraction on its invariant box. -/
theorem pairWeightedP_no_strict_contraction {φ : ℝ → ℝ} {K : ℝ} (hK : K < 1)
    (h : ∀ w w' : Fin 4 → ℝ,
      w ∈ branchBox (ι := Fin 4) 2 → w' ∈ branchBox (ι := Fin 4) 2 →
        dist (weightedCyclicMap φ (fun _ => 0) (fun _ => 0) (fun _ => 0)
          pairWeightedP 2 w)
          (weightedCyclicMap φ (fun _ => 0) (fun _ => 0) (fun _ => 0)
            pairWeightedP 2 w') ≤ K * dist w w') :
    False :=
  weightedCyclic_zero_no_strict_contraction (φ := φ) (P := pairWeightedP) (K := K)
    pairWeightedP_weightedStochastic hK h

end SafeAgents.OpenHier.WeightedCyclicSharpness

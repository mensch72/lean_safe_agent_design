import Trial.Power.OwnReference.ParOwnBranch
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Explicit OWN branches under simultaneous strength scaling

Here `branchScaledPar baseA baseP t` multiplies both varying strengths of
`strengthPar` by `t`.  At `highPoint` and `lowPoint` the OWN equation remains
explicit after this scaling.  We identify the whole nonnegative-strength OWN
graph with a continuous curve, identify the connected component through the
zero-strength solution, and compute the zero and infinite-strength limits of
both the reference and the selected probability of `true`.
-/

namespace SafeAgents.Constrained.ParOwnBranch

open Set Filter Topology
open SafeAgents.Constrained

/-- Multiply both strengths by a common scale, starting from `strengthPar`. -/
def branchScaledPar (baseA baseP t : ℝ) : Par :=
  strengthPar.withStrengths (t * baseA) (t * baseP)

/-- The explicit high OWN equation after simultaneous strength scaling. -/
theorem high_branchScaled_own_iff (baseA baseP t r : ℝ) :
    own (branchScaledPar baseA baseP t) highPoint r ↔ r = highRef (t * baseA) := by
  simpa [branchScaledPar] using high_own_iff (t * baseA) (t * baseP) r

/-- The explicit low OWN equation after simultaneous strength scaling. -/
theorem low_branchScaled_own_iff (baseA baseP t r : ℝ) :
    own (branchScaledPar baseA baseP t) lowPoint r ↔ r = lowRef (t * baseP) := by
  simpa [branchScaledPar] using low_own_iff (t * baseA) (t * baseP) r

/-- The high OWN graph over the nonnegative common strength scale. -/
def highBranchScaledGraph (baseA baseP : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ own (branchScaledPar baseA baseP p.1) highPoint p.2}

/-- The low OWN graph over the nonnegative common strength scale. -/
def lowBranchScaledGraph (baseA baseP : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ own (branchScaledPar baseA baseP p.1) lowPoint p.2}

/-- The scaled high OWN graph is exactly the image of `Ici 0` under its explicit curve. -/
theorem highBranchScaledGraph_eq (baseA baseP : ℝ) :
    highBranchScaledGraph baseA baseP =
      (fun t : ℝ => (t, highRef (t * baseA))) '' Ici 0 := by
  ext p
  rcases p with ⟨t, r⟩
  constructor
  · intro h
    refine ⟨t, h.1, ?_⟩
    simp only [Prod.mk.injEq, true_and]
    exact ((high_branchScaled_own_iff baseA baseP t r).1 h.2).symm
  · rintro ⟨s, hs, heq⟩
    have hst : s = t := congrArg Prod.fst heq
    have hsr : highRef (s * baseA) = r := congrArg Prod.snd heq
    subst t
    subst r
    refine ⟨hs, ?_⟩
    exact (high_branchScaled_own_iff baseA baseP s (highRef (s * baseA))).2 rfl

/-- The scaled low OWN graph is exactly the image of `Ici 0` under its explicit curve. -/
theorem lowBranchScaledGraph_eq (baseA baseP : ℝ) :
    lowBranchScaledGraph baseA baseP =
      (fun t : ℝ => (t, lowRef (t * baseP))) '' Ici 0 := by
  ext p
  rcases p with ⟨t, r⟩
  constructor
  · intro h
    refine ⟨t, h.1, ?_⟩
    simp only [Prod.mk.injEq, true_and]
    exact ((low_branchScaled_own_iff baseA baseP t r).1 h.2).symm
  · rintro ⟨s, hs, heq⟩
    have hst : s = t := congrArg Prod.fst heq
    have hsr : lowRef (s * baseP) = r := congrArg Prod.snd heq
    subst t
    subst r
    refine ⟨hs, ?_⟩
    exact (low_branchScaled_own_iff baseA baseP s (lowRef (s * baseP))).2 rfl

/-- Continuity of the explicit high reference on the common strength scale. -/
theorem continuous_highBranchScaledRef (baseA : ℝ) :
    Continuous (fun t : ℝ => highRef (t * baseA)) :=
  continuous_highRef.comp (continuous_id.mul continuous_const)

/-- Continuity of the explicit low reference on the common strength scale. -/
theorem continuous_lowBranchScaledRef (baseP : ℝ) :
    Continuous (fun t : ℝ => lowRef (t * baseP)) :=
  continuous_lowRef.comp (continuous_id.mul continuous_const)

/-- The scaled high OWN graph is connected. -/
theorem isConnected_highBranchScaledGraph (baseA baseP : ℝ) :
    IsConnected (highBranchScaledGraph baseA baseP) := by
  rw [highBranchScaledGraph_eq]
  exact isConnected_Ici.image _
    (continuous_id.prodMk (continuous_highBranchScaledRef baseA)).continuousOn

/-- The scaled low OWN graph is connected. -/
theorem isConnected_lowBranchScaledGraph (baseA baseP : ℝ) :
    IsConnected (lowBranchScaledGraph baseA baseP) := by
  rw [lowBranchScaledGraph_eq]
  exact isConnected_Ici.image _
    (continuous_id.prodMk (continuous_lowBranchScaledRef baseP)).continuousOn

/-- The zero-scale high solution belongs to the scaled graph. -/
theorem zero_mem_highBranchScaledGraph (baseA baseP : ℝ) :
    (0, highRef 0) ∈ highBranchScaledGraph baseA baseP := by
  refine ⟨le_rfl, ?_⟩
  apply (high_branchScaled_own_iff baseA baseP 0 (highRef 0)).2
  simp

/-- The zero-scale low solution belongs to the scaled graph. -/
theorem zero_mem_lowBranchScaledGraph (baseA baseP : ℝ) :
    (0, lowRef 0) ∈ lowBranchScaledGraph baseA baseP := by
  refine ⟨le_rfl, ?_⟩
  apply (low_branchScaled_own_iff baseA baseP 0 (lowRef 0)).2
  simp

/-- The connected component through the zero-scale solution is the whole high graph. -/
theorem connectedComponentIn_highBranchScaledGraph (baseA baseP : ℝ) :
    connectedComponentIn (highBranchScaledGraph baseA baseP) (0, highRef 0) =
      highBranchScaledGraph baseA baseP := by
  refine IsPreconnected.connectedComponentIn
    (isConnected_highBranchScaledGraph baseA baseP).2 ?_
  exact zero_mem_highBranchScaledGraph baseA baseP

/-- The connected component through the zero-scale solution is the whole low graph. -/
theorem connectedComponentIn_lowBranchScaledGraph (baseA baseP : ℝ) :
    connectedComponentIn (lowBranchScaledGraph baseA baseP) (0, lowRef 0) =
      lowBranchScaledGraph baseA baseP := by
  refine IsPreconnected.connectedComponentIn
    (isConnected_lowBranchScaledGraph baseA baseP).2 ?_
  exact zero_mem_lowBranchScaledGraph baseA baseP

/-- Every nonnegative common scale occurs exactly once on the high graph. -/
theorem fst_highBranchScaledGraph (baseA baseP : ℝ) :
    Prod.fst '' highBranchScaledGraph baseA baseP = Ici 0 := by
  simp [highBranchScaledGraph_eq, image_image]

/-- Every nonnegative common scale occurs exactly once on the low graph. -/
theorem fst_lowBranchScaledGraph (baseA baseP : ℝ) :
    Prod.fst '' lowBranchScaledGraph baseA baseP = Ici 0 := by
  simp [lowBranchScaledGraph_eq, image_image]

/-- The high connected component projects onto the whole nonnegative strength range. -/
theorem fst_connectedComponentIn_highBranchScaledGraph (baseA baseP : ℝ) :
    Prod.fst '' connectedComponentIn (highBranchScaledGraph baseA baseP) (0, highRef 0) =
      Ici 0 := by
  rw [connectedComponentIn_highBranchScaledGraph, fst_highBranchScaledGraph]

/-- The low connected component projects onto the whole nonnegative strength range. -/
theorem fst_connectedComponentIn_lowBranchScaledGraph (baseA baseP : ℝ) :
    Prod.fst '' connectedComponentIn (lowBranchScaledGraph baseA baseP) (0, lowRef 0) =
      Ici 0 := by
  rw [connectedComponentIn_lowBranchScaledGraph, fst_lowBranchScaledGraph]

/-- For a positive base assistance strength, the scaled high reference is strictly increasing. -/
theorem strictMono_highBranchScaledRef {baseA : ℝ} (hA : 0 < baseA) :
    StrictMono (fun t : ℝ => highRef (t * baseA)) := by
  intro a b hab
  exact highRef_strictMono (mul_lt_mul_of_pos_right hab hA)

/-- For a positive base power strength, the scaled low reference is strictly increasing. -/
theorem strictMono_lowBranchScaledRef {baseP : ℝ} (hP : 0 < baseP) :
    StrictMono (fun t : ℝ => lowRef (t * baseP)) := by
  intro a b hab
  exact lowRef_strictMono (mul_lt_mul_of_pos_right hab hP)

/-- The unscaled high reference tends to `3/2` as its strength tends to `+∞`. -/
theorem tendsto_highRef_atTop : Tendsto highRef atTop (nhds (3 / 2)) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add
    (Real.tendsto_sigmoid_atTop.div_const 2)
  unfold highRef
  convert h using 1 <;> norm_num

/-- The unscaled high reference tends to `1` as its strength tends to `-∞`. -/
theorem tendsto_highRef_atBot : Tendsto highRef atBot (nhds 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add
    (Real.tendsto_sigmoid_atBot.div_const 2)
  unfold highRef
  convert h using 1 <;> norm_num

/-- The unscaled low reference tends to `-1/2` as its strength tends to `+∞`. -/
theorem tendsto_lowRef_atTop : Tendsto lowRef atTop (nhds (-1 / 2)) := by
  have h := (tendsto_const_nhds (x := (-1 : ℝ))).add
    (Real.tendsto_sigmoid_atTop.div_const 2)
  unfold lowRef
  convert h using 1 <;> norm_num

/-- The unscaled low reference tends to `-1` as its strength tends to `-∞`. -/
theorem tendsto_lowRef_atBot : Tendsto lowRef atBot (nhds (-1)) := by
  have h := (tendsto_const_nhds (x := (-1 : ℝ))).add
    (Real.tendsto_sigmoid_atBot.div_const 2)
  unfold lowRef
  convert h using 1 <;> norm_num

/-- At zero common scale the high reference tends to its uniform-law value `5/4`. -/
theorem tendsto_highBranchScaledRef_zero (baseA : ℝ) :
    Tendsto (fun t : ℝ => highRef (t * baseA)) (nhdsWithin 0 (Ioi 0)) (nhds (5 / 4)) := by
  rw [← highRef_zero]
  simpa using ((continuous_highBranchScaledRef baseA).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))

/-- At zero common scale the low reference tends to its uniform-law value `-3/4`. -/
theorem tendsto_lowBranchScaledRef_zero (baseP : ℝ) :
    Tendsto (fun t : ℝ => lowRef (t * baseP)) (nhdsWithin 0 (Ioi 0)) (nhds (-3 / 4)) := by
  rw [← lowRef_zero]
  simpa using ((continuous_lowBranchScaledRef baseP).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))

/-- For positive base assistance strength, the scaled high reference tends to `3/2`. -/
theorem tendsto_highBranchScaledRef_atTop {baseA : ℝ} (hA : 0 < baseA) :
    Tendsto (fun t : ℝ => highRef (t * baseA)) atTop (nhds (3 / 2)) := by
  simpa [Function.comp_def] using
    tendsto_highRef_atTop.comp (Tendsto.atTop_mul_const hA tendsto_id)

/-- For positive base power strength, the scaled low reference tends to `-1/2`. -/
theorem tendsto_lowBranchScaledRef_atTop {baseP : ℝ} (hP : 0 < baseP) :
    Tendsto (fun t : ℝ => lowRef (t * baseP)) atTop (nhds (-1 / 2)) := by
  simpa [Function.comp_def] using
    tendsto_lowRef_atTop.comp (Tendsto.atTop_mul_const hP tendsto_id)

/-- Along the high OWN branch, the probability of `true` is exactly the scaled sigmoid. -/
theorem highBranchScaled_law_true_eq (baseA baseP t : ℝ) :
    (branchScaledPar baseA baseP t).law highPoint (highRef (t * baseA)) true =
      Real.sigmoid (t * baseA) := by
  apply high_law_true
  dsimp [highRef]
  linarith [Real.sigmoid_nonneg (t * baseA)]

/-- Along the low OWN branch, the probability of `true` is exactly the scaled sigmoid. -/
theorem lowBranchScaled_law_true_eq (baseA baseP t : ℝ) :
    (branchScaledPar baseA baseP t).law lowPoint (lowRef (t * baseP)) true =
      Real.sigmoid (t * baseP) := by
  apply low_law_true
  dsimp [lowRef]
  linarith [Real.sigmoid_le_one (t * baseP)]

/-- At zero scale the high OWN law chooses `true` with probability `1/2`. -/
theorem highBranchScaled_law_true_zero (baseA baseP : ℝ) :
    (branchScaledPar baseA baseP 0).law highPoint (highRef 0) true = 1 / 2 := by
  simpa using highBranchScaled_law_true_eq baseA baseP 0

/-- At zero scale the low OWN law chooses `true` with probability `1/2`. -/
theorem lowBranchScaled_law_true_zero (baseA baseP : ℝ) :
    (branchScaledPar baseA baseP 0).law lowPoint (lowRef 0) true = 1 / 2 := by
  simpa using lowBranchScaled_law_true_eq baseA baseP 0

/-- The high OWN law tends to the uniform probability `1/2` on `true` as `t → 0⁺`. -/
theorem tendsto_highBranchScaled_law_true_zero (baseA baseP : ℝ) :
    Tendsto (fun t : ℝ =>
      (branchScaledPar baseA baseP t).law highPoint (highRef (t * baseA)) true)
      (nhdsWithin 0 (Ioi 0)) (nhds (1 / 2)) := by
  rw [show (fun t : ℝ =>
      (branchScaledPar baseA baseP t).law highPoint (highRef (t * baseA)) true) =
      (fun t : ℝ => Real.sigmoid (t * baseA)) from
    funext (highBranchScaled_law_true_eq baseA baseP)]
  have hcont : Continuous (fun t : ℝ => Real.sigmoid (t * baseA)) :=
    continuous_sigmoid.comp (continuous_id.mul continuous_const)
  simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))

/-- The low OWN law tends to the uniform probability `1/2` on `true` as `t → 0⁺`. -/
theorem tendsto_lowBranchScaled_law_true_zero (baseA baseP : ℝ) :
    Tendsto (fun t : ℝ =>
      (branchScaledPar baseA baseP t).law lowPoint (lowRef (t * baseP)) true)
      (nhdsWithin 0 (Ioi 0)) (nhds (1 / 2)) := by
  rw [show (fun t : ℝ =>
      (branchScaledPar baseA baseP t).law lowPoint (lowRef (t * baseP)) true) =
      (fun t : ℝ => Real.sigmoid (t * baseP)) from
    funext (lowBranchScaled_law_true_eq baseA baseP)]
  have hcont : Continuous (fun t : ℝ => Real.sigmoid (t * baseP)) :=
    continuous_sigmoid.comp (continuous_id.mul continuous_const)
  simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))

/-- On the high OWN branch the probability of the deterministic maximizer `true` tends to one. -/
theorem tendsto_highBranchScaled_law_true_atTop {baseA : ℝ} (hA : 0 < baseA) (baseP : ℝ) :
    Tendsto (fun t : ℝ =>
      (branchScaledPar baseA baseP t).law highPoint (highRef (t * baseA)) true)
      atTop (nhds 1) := by
  rw [show (fun t : ℝ =>
      (branchScaledPar baseA baseP t).law highPoint (highRef (t * baseA)) true) =
      (fun t : ℝ => Real.sigmoid (t * baseA)) from
    funext (highBranchScaled_law_true_eq baseA baseP)]
  exact Real.tendsto_sigmoid_atTop.comp (Tendsto.atTop_mul_const hA tendsto_id)

/-- On the low OWN branch the probability of the deterministic maximizer `true` tends to one. -/
theorem tendsto_lowBranchScaled_law_true_atTop {baseP : ℝ} (hP : 0 < baseP) (baseA : ℝ) :
    Tendsto (fun t : ℝ =>
      (branchScaledPar baseA baseP t).law lowPoint (lowRef (t * baseP)) true)
      atTop (nhds 1) := by
  rw [show (fun t : ℝ =>
      (branchScaledPar baseA baseP t).law lowPoint (lowRef (t * baseP)) true) =
      (fun t : ℝ => Real.sigmoid (t * baseP)) from
    funext (lowBranchScaled_law_true_eq baseA baseP)]
  exact Real.tendsto_sigmoid_atTop.comp (Tendsto.atTop_mul_const hP tendsto_id)

end SafeAgents.Constrained.ParOwnBranch

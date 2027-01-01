import Trial.Rules.EndlessWeightedCyclicOrder

/-!
# Comparative statics of extreme weighted cyclic solutions

The existing order development constructs least and greatest fixed points on the
finite branching box.  This file compares those extreme solutions for two
ordered monotone updates, then applies the comparison to longer durations in
weighted cyclic rooms.
-/

namespace SafeAgents.OpenHier.CyclicComparativeStatics

open Set Function
open SafeAgents
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.WeightedBranchingKernel
open SafeAgents.OpenHier.WeightedBranchingOrderSharpness
open SafeAgents.OpenHier.WeightedCyclicCoupling
open SafeAgents.OpenHier.WeightedCyclicOrder

/-- Fixed points of an arbitrary vector update, restricted to a branching box. -/
def BoxFixedPoints {ι : Type*} [Fintype ι] (f : (ι → ℝ) → (ι → ℝ)) (v : ℝ) :
    Set (ι → ℝ) :=
  {w | w ∈ branchBox (ι := ι) v ∧ IsFixedPt f w}

/-- If `f ≤ g` on a common invariant box and both updates are monotone there,
their least fixed points and their greatest fixed points are ordered in the same
direction.  The witnesses are constructed simultaneously, so the conclusion does
not depend on choosing unrelated extreme fixed points. -/
theorem exists_boxFixedPoints_pair_of_monotoneOn
    {ι : Type*} [Fintype ι] {v : ℝ} {f g : (ι → ℝ) → (ι → ℝ)}
    (hfmaps : MapsTo f (branchBox (ι := ι) v) (branchBox (ι := ι) v))
    (hgmaps : MapsTo g (branchBox (ι := ι) v) (branchBox (ι := ι) v))
    (hfmono : MonotoneOn f (branchBox (ι := ι) v))
    (hgmono : MonotoneOn g (branchBox (ι := ι) v))
    (hfg : ∀ w ∈ branchBox (ι := ι) v, f w ≤ g w) :
    ∃ loF hiF loG hiG : ι → ℝ,
      IsLeast (BoxFixedPoints f v) loF ∧ IsGreatest (BoxFixedPoints f v) hiF ∧
      IsLeast (BoxFixedPoints g v) loG ∧ IsGreatest (BoxFixedPoints g v) hiG ∧
      loF ≤ loG ∧ hiF ≤ hiG := by
  letI : Fact (min (1 : ℝ) v ≤ max (1 : ℝ) v) := ⟨min_le_max⟩
  let F : BranchBoxVector ι v → BranchBoxVector ι v := fun w =>
    boxVector (f (boxValue w)) (hfmaps (boxValue_mem_branchBox w))
  let G : BranchBoxVector ι v → BranchBoxVector ι v := fun w =>
    boxVector (g (boxValue w)) (hgmaps (boxValue_mem_branchBox w))
  have hF : Monotone F := by
    intro w w' hww'
    intro i
    change f (boxValue w) i ≤ f (boxValue w') i
    exact (hfmono (boxValue_mem_branchBox w) (boxValue_mem_branchBox w')
      (fun j => hww' j)) i
  have hG : Monotone G := by
    intro w w' hww'
    intro i
    change g (boxValue w) i ≤ g (boxValue w') i
    exact (hgmono (boxValue_mem_branchBox w) (boxValue_mem_branchBox w')
      (fun j => hww' j)) i
  let Hf : BranchBoxVector ι v →o BranchBoxVector ι v := ⟨F, hF⟩
  let Hg : BranchBoxVector ι v →o BranchBoxVector ι v := ⟨G, hG⟩
  let loF : ι → ℝ := boxValue Hf.lfp
  let hiF : ι → ℝ := boxValue Hf.gfp
  let loG : ι → ℝ := boxValue Hg.lfp
  let hiG : ι → ℝ := boxValue Hg.gfp
  have hloFfix : IsFixedPt f loF := by
    change f (boxValue Hf.lfp) = boxValue Hf.lfp
    funext i
    have h := congrArg (fun z : BranchBoxVector ι v => (z i).val) Hf.map_lfp
    change f (boxValue Hf.lfp) i = (Hf.lfp i).val at h
    exact h
  have hhiFfix : IsFixedPt f hiF := by
    change f (boxValue Hf.gfp) = boxValue Hf.gfp
    funext i
    have h := congrArg (fun z : BranchBoxVector ι v => (z i).val) Hf.map_gfp
    change f (boxValue Hf.gfp) i = (Hf.gfp i).val at h
    exact h
  have hloGfix : IsFixedPt g loG := by
    change g (boxValue Hg.lfp) = boxValue Hg.lfp
    funext i
    have h := congrArg (fun z : BranchBoxVector ι v => (z i).val) Hg.map_lfp
    change g (boxValue Hg.lfp) i = (Hg.lfp i).val at h
    exact h
  have hhiGfix : IsFixedPt g hiG := by
    change g (boxValue Hg.gfp) = boxValue Hg.gfp
    funext i
    have h := congrArg (fun z : BranchBoxVector ι v => (z i).val) Hg.map_gfp
    change g (boxValue Hg.gfp) i = (Hg.gfp i).val at h
    exact h
  have hloFleast : IsLeast (BoxFixedPoints f v) loF := by
    refine ⟨⟨boxValue_mem_branchBox Hf.lfp, hloFfix⟩, ?_⟩
    intro w hw
    change w ∈ branchBox (ι := ι) v ∧ IsFixedPt f w at hw
    let ww : BranchBoxVector ι v := boxVector w hw.1
    have hwwfix : Hf ww = ww := by
      funext i
      apply Subtype.ext
      change f w i = w i
      exact congrFun hw.2 i
    have hle := Hf.lfp_le_fixed hwwfix
    intro i
    change (Hf.lfp i).val ≤ w i
    exact hle i
  have hhiFgreatest : IsGreatest (BoxFixedPoints f v) hiF := by
    refine ⟨⟨boxValue_mem_branchBox Hf.gfp, hhiFfix⟩, ?_⟩
    intro w hw
    change w ∈ branchBox (ι := ι) v ∧ IsFixedPt f w at hw
    let ww : BranchBoxVector ι v := boxVector w hw.1
    have hwwfix : Hf ww = ww := by
      funext i
      apply Subtype.ext
      change f w i = w i
      exact congrFun hw.2 i
    have hle : ww ≤ Hf.gfp := Hf.le_gfp hwwfix.symm.le
    intro i
    change w i ≤ (Hf.gfp i).val
    exact hle i
  have hloGleast : IsLeast (BoxFixedPoints g v) loG := by
    refine ⟨⟨boxValue_mem_branchBox Hg.lfp, hloGfix⟩, ?_⟩
    intro w hw
    change w ∈ branchBox (ι := ι) v ∧ IsFixedPt g w at hw
    let ww : BranchBoxVector ι v := boxVector w hw.1
    have hwwfix : Hg ww = ww := by
      funext i
      apply Subtype.ext
      change g w i = w i
      exact congrFun hw.2 i
    have hle := Hg.lfp_le_fixed hwwfix
    intro i
    change (Hg.lfp i).val ≤ w i
    exact hle i
  have hhiGgreatest : IsGreatest (BoxFixedPoints g v) hiG := by
    refine ⟨⟨boxValue_mem_branchBox Hg.gfp, hhiGfix⟩, ?_⟩
    intro w hw
    change w ∈ branchBox (ι := ι) v ∧ IsFixedPt g w at hw
    let ww : BranchBoxVector ι v := boxVector w hw.1
    have hwwfix : Hg ww = ww := by
      funext i
      apply Subtype.ext
      change g w i = w i
      exact congrFun hw.2 i
    have hle : ww ≤ Hg.gfp := Hg.le_gfp hwwfix.symm.le
    intro i
    change w i ≤ (Hg.gfp i).val
    exact hle i
  have hlo : Hf.lfp ≤ Hg.lfp := by
    apply Hf.lfp_le
    calc
      Hf Hg.lfp ≤ Hg Hg.lfp := by
        intro i
        change f (boxValue Hg.lfp) i ≤ g (boxValue Hg.lfp) i
        exact hfg _ (boxValue_mem_branchBox Hg.lfp) i
      _ = Hg.lfp := Hg.map_lfp
  have hhi : Hf.gfp ≤ Hg.gfp := by
    apply Hg.le_gfp
    calc
      Hf.gfp = Hf Hf.gfp := Hf.map_gfp.symm
      _ ≤ Hg Hf.gfp := by
        intro i
        change f (boxValue Hf.gfp) i ≤ g (boxValue Hf.gfp) i
        exact hfg _ (boxValue_mem_branchBox Hf.gfp) i
  refine ⟨loF, hiF, loG, hiG, hloFleast, hhiFgreatest,
    hloGleast, hhiGgreatest, ?_, ?_⟩
  · intro i
    exact hlo i
  · intro i
    exact hhi i

/-- The generic boxed fixed-point set of the cyclic update is exactly the
weighted-cyclic fixed-point set from the order module. -/
theorem boxFixedPoints_weightedCyclicBranchMap {n : ℕ} {φ : ℝ → ℝ}
    {d₁ d₂ d₀ : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {v : ℝ} :
    BoxFixedPoints (weightedCyclicBranchMap φ d₁ d₂ d₀ P v) v =
      weightedCyclicFixedPoints φ d₁ d₂ d₀ P v := by
  ext w
  change (w ∈ branchBox (ι := Fin n) v ∧
      IsFixedPt (weightedCyclicBranchMap φ d₁ d₂ d₀ P v) w) ↔
    (w ∈ branchBox (ι := Fin n) v ∧ WeightedCyclicFixed φ d₁ d₂ d₀ P v w)
  rw [isFixedPt_weightedCyclicBranchMap_iff]

/-- **Duration comparative statics of extreme cyclic solutions.**  In the box
above one, lengthening the leaving duration and both staying durations lowers
the update.  If the old and new staying durations are equal in each room, both
updates are monotone, and hence both extreme fixed points move downwards. -/
theorem exists_weightedCyclic_extreme_pair_duration_mono
    {n : ℕ} {φ : ℝ → ℝ} {d₁ d₂ d₀ d₁' d₂' d₀' : Fin n → ℝ}
    {P : Fin n → Fin n → ℝ} {v : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hd₀ : ∀ i, 0 ≤ d₀ i) (hd₀' : ∀ i, 0 ≤ d₀' i)
    (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (hd₁' : ∀ i, 0 ≤ d₁' i) (hd₂' : ∀ i, 0 ≤ d₂' i)
    (hP : WeightedStochastic P) (hv0 : 0 < v) (hv : 1 ≤ v)
    (h₁₂ : ∀ i, d₁ i = d₂ i) (h₁₂' : ∀ i, d₁' i = d₂' i)
    (h₀ : ∀ i, d₀ i ≤ d₀' i) (h₁ : ∀ i, d₁ i ≤ d₁' i)
    (h₂ : ∀ i, d₂ i ≤ d₂' i) :
    ∃ lo hi lo' hi' : Fin n → ℝ,
      IsLeast (weightedCyclicFixedPoints φ d₁ d₂ d₀ P v) lo ∧
      IsGreatest (weightedCyclicFixedPoints φ d₁ d₂ d₀ P v) hi ∧
      IsLeast (weightedCyclicFixedPoints φ d₁' d₂' d₀' P v) lo' ∧
      IsGreatest (weightedCyclicFixedPoints φ d₁' d₂' d₀' P v) hi' ∧
      lo' ≤ lo ∧ hi' ≤ hi := by
  obtain ⟨loNew, hiNew, loOld, hiOld, hloNew, hhiNew, hloOld, hhiOld, hlo, hhi⟩ :=
    exists_boxFixedPoints_pair_of_monotoneOn
      (f := weightedCyclicBranchMap φ d₁' d₂' d₀' P v)
      (g := weightedCyclicBranchMap φ d₁ d₂ d₀ P v)
      (fun _ hw => weightedCyclicBranchMap_mem_branchBox
        hφ hd₀' hd₁' hd₂' hP hv0 hw)
      (fun _ hw => weightedCyclicBranchMap_mem_branchBox
        hφ hd₀ hd₁ hd₂ hP hv0 hw)
      (weightedCyclicBranchMap_monotoneOn_of_staying_eq hP hd₁' h₁₂')
      (weightedCyclicBranchMap_monotoneOn_of_staying_eq hP hd₁ h₁₂)
      (by
        intro w hw i
        have hwI : ∀ j, w j ∈ Icc (1 : ℝ) v := by
          intro j
          have h := (mem_branchBox.1 hw) j
          rwa [min_eq_left hv, max_eq_right hv] at h
        have hout : ∀ j, 1 ≤ weightedOutside P w j := by
          intro j
          exact (weightedOutside_mem_Icc_of_weightedStochastic hP hwI j).1
        calc
          weightedCyclicBranchMap φ d₁' d₂' d₀' P v w i ≤
              weightedCyclicBranchMap φ d₁' d₂' d₀ P v w i :=
            weightedCyclicBranchMap_antitone_leavingDuration_of_one_le
              hφ hd₁' hd₂' h₀ hout i
          _ ≤ weightedCyclicBranchMap φ d₁ d₂ d₀ P v w i :=
            weightedCyclicBranchMap_antitone_stayingDurations_of_one_le
              hφ hd₁ hd₂ h₁ h₂ hout i)
  refine ⟨loOld, hiOld, loNew, hiNew, ?_, ?_, ?_, ?_, hlo, hhi⟩
  · simpa only [boxFixedPoints_weightedCyclicBranchMap] using hloOld
  · simpa only [boxFixedPoints_weightedCyclicBranchMap] using hhiOld
  · simpa only [boxFixedPoints_weightedCyclicBranchMap] using hloNew
  · simpa only [boxFixedPoints_weightedCyclicBranchMap] using hhiNew

/-- Every least boxed cyclic solution lies below the canonical unit solution. -/
theorem weightedCyclic_isLeast_le_one {n : ℕ} {φ : ℝ → ℝ}
    {d₁ d₂ d₀ : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {v : ℝ} {lo : Fin n → ℝ}
    (hP : WeightedStochastic P)
    (hlo : IsLeast (weightedCyclicFixedPoints φ d₁ d₂ d₀ P v) lo) :
    lo ≤ fun _ => (1 : ℝ) :=
  hlo.2 (one_mem_weightedCyclicFixedPoints φ d₁ d₂ d₀ hP v)

/-- Every greatest boxed cyclic solution lies above the canonical unit solution. -/
theorem one_le_weightedCyclic_isGreatest {n : ℕ} {φ : ℝ → ℝ}
    {d₁ d₂ d₀ : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {v : ℝ} {hi : Fin n → ℝ}
    (hP : WeightedStochastic P)
    (hhi : IsGreatest (weightedCyclicFixedPoints φ d₁ d₂ d₀ P v) hi) :
    (fun _ => (1 : ℝ)) ≤ hi :=
  hhi.2 (one_mem_weightedCyclicFixedPoints φ d₁ d₂ d₀ hP v)

end SafeAgents.OpenHier.CyclicComparativeStatics


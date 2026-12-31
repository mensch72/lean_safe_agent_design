import SafeAgents.Power.CompoundLevels

open scoped Topology
open Filter Set

namespace SafeAgents.WideMoveM7.Outer

/-- If `f` tends to zero and `logb 2 ∘ f` has a finite zero limit, then `f` is
eventually zero.  The proof restricts to the frequently nonzero values, where
`logb 2` tends to `atBot`. -/
theorem eventually_eq_zero_of_tendsto_logb_comp
    {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : Tendsto f l (𝓝 0))
    (hlog : Tendsto (fun x => Real.logb 2 (f x)) l (𝓝 0)) :
    ∀ᶠ x in l, f x = 0 := by
  by_contra h
  have hfreq : ∃ᶠ x in l, f x ≠ 0 := Filter.not_eventually.mp h
  let l' := l ⊓ 𝓟 {x | f x ≠ 0}
  haveI : l'.NeBot := Filter.frequently_iff_neBot.mp hfreq
  have hf' : Tendsto f l' (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · exact hf.mono_left inf_le_left
    · rw [Filter.eventually_inf_principal]
      exact Filter.Eventually.of_forall fun x hx => hx
  have hbot : Tendsto (fun x => Real.logb 2 (f x)) l' atBot := by
    exact (Real.tendsto_logb_nhdsNE_zero (by norm_num : (1 : ℝ) < 2)).comp hf'
  have hfin : Tendsto (fun x => Real.logb 2 (f x)) l' (𝓝 0) :=
    hlog.mono_left inf_le_left
  exact not_tendsto_nhds_of_tendsto_atBot hbot 0 hfin

/-- Away from zeros `levelL` is continuous; at a zero it is continuous within
`s` precisely when the argument is locally zero there.  This is the sufficient
direction, and needs no hypothesis on `η`. -/
theorem continuousOn_levelL_comp_of_zero_eventually
    {α : Type*} [TopologicalSpace α] {s : Set α} {f : α → ℝ} (η : ℝ)
    (hf : ContinuousOn f s)
    (hzero : ∀ x ∈ s, f x = 0 → (fun y => f y) =ᶠ[𝓝[s] x] fun _ => 0) :
    ContinuousOn (fun x => levelL η (f x)) s := by
  intro x hx
  by_cases hfx : f x = 0
  · apply ContinuousWithinAt.congr_of_eventuallyEq_of_mem
      (continuousWithinAt_const (b := levelL η 0)) _ hx
    filter_upwards [hzero x hx hfx] with y hy
    rw [hy]
  · have hlog : ContinuousWithinAt (fun y => Real.logb 2 (f y)) s x :=
      (hf x hx).logb hfx
    have hs := (continuousWithinAt_const (b := -(1 / η))).mul hlog
    change ContinuousWithinAt (fun y => -(1 / η) * Real.logb 2 (f y)) s x at hs
    simpa only [levelL] using hs

/-- Necessity of the local-zero condition at zeros of a continuous argument.
No first-countability or nonnegativity assumption is needed. -/
theorem zero_eventually_of_continuousOn_levelL_comp
    {α : Type*} [TopologicalSpace α] {s : Set α} {f : α → ℝ} {η : ℝ}
    (hη : η ≠ 0) (hf : ContinuousOn f s)
    (hcomp : ContinuousOn (fun x => levelL η (f x)) s)
    {x : α} (hx : x ∈ s) (hfx : f x = 0) :
    (fun y => f y) =ᶠ[𝓝[s] x] fun _ => 0 := by
  have hf0 : Tendsto f (𝓝[s] x) (𝓝 0) := by
    have h := hf x hx
    change Tendsto f (𝓝[s] x) (𝓝 (f x)) at h
    rw [hfx] at h
    exact h
  have heq : (fun y => -η * levelL η (f y)) = fun y => Real.logb 2 (f y) := by
    funext y
    unfold levelL
    field_simp
  have hlogC : ContinuousWithinAt (fun y => Real.logb 2 (f y)) s x := by
    have hs := (continuousWithinAt_const (b := -η)).mul (hcomp x hx)
    have hs' : ContinuousWithinAt (fun y => -η * levelL η (f y)) s x := by
      exact hs
    apply hs'.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => (congrFun heq y).symm)
    exact (congrFun heq x).symm
  have hlog : Tendsto (fun y => Real.logb 2 (f y)) (𝓝[s] x) (𝓝 0) := by
    have h := hlogC
    change Tendsto (fun y => Real.logb 2 (f y)) (𝓝[s] x)
      (𝓝 (Real.logb 2 (f x))) at h
    have hv : Real.logb 2 (f x) = 0 := by simp [hfx]
    rw [hv] at h
    exact h
  exact eventually_eq_zero_of_tendsto_logb_comp hf0 hlog

/-- The exact continuity criterion for `levelL η ∘ f` on `s`. -/
theorem continuousOn_levelL_comp_iff
    {α : Type*} [TopologicalSpace α] {s : Set α} {f : α → ℝ} {η : ℝ}
    (hη : η ≠ 0) (hf : ContinuousOn f s) :
    ContinuousOn (fun x => levelL η (f x)) s ↔
      ∀ x ∈ s, f x = 0 → (fun y => f y) =ᶠ[𝓝[s] x] fun _ => 0 := by
  constructor
  · intro h x hx hfx
    exact zero_eventually_of_continuousOn_levelL_comp hη hf h hx hfx
  · exact continuousOn_levelL_comp_of_zero_eventually η hf

end SafeAgents.WideMoveM7.Outer

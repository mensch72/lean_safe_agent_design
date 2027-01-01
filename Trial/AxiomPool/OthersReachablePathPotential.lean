import Trial.AxiomPool.OthersMeanPayoffHistoryOptimality
import Trial.AxiomPool.OthersEnergyPotentialHistory

/-!
# Finite-path potentials on optimal strategy-reachable domains

For every finite arena and start state, memoryless determinacy gives the
closed-walk sign needed by `OthersPathPotential`.  The resulting infimum and
supremum potentials are bounded and satisfy the one-sided Bellman certificates
on the states reachable when the corresponding optimal strategy is fixed.
The Max and Min domains are separate; no global single-mean certificate is
asserted.
-/

namespace SafeAgents.Others.ReachablePathPotential

open Finset Filter
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.PotentialMeanPayoff
open SafeAgents.Others.MemorylessProfileEnergy
open SafeAgents.Others.MemorylessMeanPayoff
open SafeAgents.Others.HistoryEnergy
open SafeAgents.Others.PathPotential
open SafeAgents.Others.FixedReachable
open SafeAgents.Others.RestrictedArena
open SafeAgents.Others.EnergyPotentialHistory
open SafeAgents.Others.CesaroDual
open SafeAgents.Others.ClosedWalkOptimality
open SafeAgents.Others.MeanPayoffDeterminacy

variable {S A : Type*}

/-! ## Closed walks from one-sided memoryless value bounds -/

/-- A memoryless Max lower profile-value bound rules out every reachable
negative closed walk after shifting by the proposed mean. -/
theorem allReachableClosedWalksNonNeg_shift_of_profileValue_ge
    [Fintype S] [Fintype A] (G : Arena S A) (μ : ℝ) (σ : S → A)
    (hσ : MaxValid G σ) (s : S)
    (hlow : ∀ τ : S → A, MinValid G τ → μ ≤ profileValue G σ τ s) :
    AllReachableClosedWalksNonNeg (PathPotential.shiftArena G μ) σ s := by
  exact m8allReachableClosedWalksNonNeg_shift_of_le_profileValue
    G μ σ hσ s hlow

/-- The reward normalization obtained by shifting the negated, owner-swapped
arena by `-μ` is exactly the normalization used for a Min upper certificate. -/
theorem shiftSwapNegArena_eq (G : Arena S A) (μ : ℝ) :
    PathPotential.shiftArena (swapArena (negArena G)) (-μ) =
      negArena (PathPotential.shiftArena (swapArena G) μ) := by
  cases G with
  | mk owner valid step reward exists_valid =>
      simp only [PathPotential.shiftArena, swapArena, negArena]
      congr 1
      funext s a
      ring

/-- A memoryless Min upper profile-value bound gives precisely the nonpositive
shifted-closed-walk hypothesis required by `minUpperCertificate_of_closedWalks`.
The proof applies the Max closed-walk theorem to the negated, owner-swapped
arena at mean `-μ`. -/
theorem allReachableClosedWalksNonNeg_negShiftSwap_of_profileValue_le
    [Fintype S] [Fintype A] (G : Arena S A) (τ : S → A)
    (hτ : MinValid G τ) (s : S) (μ : ℝ)
    (hupp : ∀ σ : S → A, MaxValid G σ → profileValue G σ τ s ≤ μ) :
    AllReachableClosedWalksNonNeg
      (negArena (PathPotential.shiftArena (swapArena G) μ)) τ s := by
  let H := swapArena (negArena G)
  have hτH : MaxValid H τ := by
    simpa only [H] using (maxValid_swapNegArena_iff G τ).mpr hτ
  have hlow : ∀ σ : S → A, MinValid H σ →
      -μ ≤ profileValue H τ σ s := by
    intro σ hσ
    have hσG : MaxValid G σ := by
      apply (minValid_swapNegArena_iff G σ).mp
      simpa only [H] using hσ
    have hp := hupp σ hσG
    have hval : profileValue H τ σ s = -profileValue G σ τ s := by
      simpa only [H] using profileValue_swapNegArena G σ τ s
    rw [hval]
    linarith
  have hc := m8allReachableClosedWalksNonNeg_shift_of_le_profileValue
    H (-μ) τ hτH s hlow
  have hEq : PathPotential.shiftArena H (-μ) =
      negArena (PathPotential.shiftArena (swapArena G) μ) := by
    simpa only [H] using shiftSwapNegArena_eq G μ
  change AllReachableClosedWalksNonNeg
    (PathPotential.shiftArena H (-μ)) τ s at hc
  rwa [hEq] at hc

/-! ## The fixed-Min reachable arena -/

/-- States reachable from `s` when Min follows `τ` and Max actions are
arbitrary.  This is Max reachability in the owner-swapped arena. -/
def FixedMinReachable (G : Arena S A) (τ : S → A) (s t : S) : Prop :=
  FixedMaxReachable (swapArena G) τ s t

theorem fixedMinReachable_refl (G : Arena S A) (τ : S → A) (s : S) :
    FixedMinReachable G τ s s :=
  fixedMaxReachable_refl (swapArena G) τ s

/-- Every state in the fixed-Min reachable domain has a valid successor in
that domain. -/
theorem fixedMinReachable_hasValid (G : Arena S A) {τ : S → A}
    (hτ : MinValid G τ) (s : S) : ∀ t, FixedMinReachable G τ s t →
    ∃ a, G.valid t a ∧ FixedMinReachable G τ s (G.step t a) := by
  have hτ' : MaxValid (swapArena G) τ := by
    intro t ht
    apply hτ t
    cases ho : G.owner t with
    | max => simp [swapArena, ho] at ht
    | min => rfl
  exact fixedMaxReachable_hasValid (swapArena G) τ hτ' s

/-- The original arena restricted to states reachable with Min fixed to `τ`. -/
noncomputable def fixedMinReachableArena (G : Arena S A) (τ : S → A)
    (hτ : MinValid G τ) (s : S) : Arena {t // FixedMinReachable G τ s t} A :=
  m8RestrictArena G (FixedMinReachable G τ s) (fixedMinReachable_hasValid G hτ s)

@[simp] theorem fixedMinReachableArena_owner (G : Arena S A) (τ : S → A)
    (hτ : MinValid G τ) (s : S) (t : {t // FixedMinReachable G τ s t}) :
    (fixedMinReachableArena G τ hτ s).owner t = G.owner t.1 := by
  classical
  rfl

@[simp] theorem fixedMinReachableArena_valid (G : Arena S A) (τ : S → A)
    (hτ : MinValid G τ) (s : S) (t : {t // FixedMinReachable G τ s t}) (a : A) :
    (fixedMinReachableArena G τ hτ s).valid t a ↔
      G.valid t.1 a ∧ FixedMinReachable G τ s (G.step t.1 a) := by
  classical
  rfl

@[simp] theorem fixedMinReachableArena_reward (G : Arena S A) (τ : S → A)
    (hτ : MinValid G τ) (s : S) (t : {t // FixedMinReachable G τ s t}) (a : A) :
    (fixedMinReachableArena G τ hτ s).reward t a = G.reward t.1 a := by
  classical
  rfl

theorem fixedMinReachableArena_step_of_valid (G : Arena S A) (τ : S → A)
    (hτ : MinValid G τ) (s : S) {t : {t // FixedMinReachable G τ s t}} {a : A}
    (ha : (fixedMinReachableArena G τ hτ s).valid t a) :
    (fixedMinReachableArena G τ hτ s).step t a = ⟨G.step t.1 a, ha.2⟩ := by
  classical
  exact m8RestrictArena_step_of_valid ha

/-- The original Min-valid function restricts to the fixed-Min domain. -/
theorem minValid_fixedMinReachableArena (G : Arena S A) {τ : S → A}
    (hτ : MinValid G τ) (s : S) :
    MinValid (fixedMinReachableArena G τ hτ s) (fun t => τ t.1) := by
  intro t ht
  have htmin : G.owner t.1 = .min := ht
  have ha : G.valid t.1 (τ t.1) := hτ t.1 htmin
  exact ⟨ha, t.2.tail ha (fun _ => rfl) rfl⟩

/-! ## Bounded finite-path potentials and certificates on each domain -/

/-- Closed-walk nonnegativity from `s` gives a uniform lower bound for every
shifted finite-path total on the fixed-Max reachable restriction. -/
theorem bddBelow_fixedMaxReachable_of_closedWalks
    [Fintype S] [Fintype A] (G : Arena S A) {σ : S → A}
    (hσ : MaxValid G σ) {s : S} {μ : ℝ}
    (hclosed : AllReachableClosedWalksNonNeg
      (PathPotential.shiftArena G μ) σ s) :
    ∀ t : {t // FixedMaxReachable G σ s t},
      BddBelow (pathValues (PathPotential.shiftArena
        (fixedMaxReachableArena G σ hσ s) μ) (fun u => σ u.1) t) := by
  classical
  letI : Fintype {t // FixedMaxReachable G σ s t} := Subtype.fintype _
  have hσ' : MaxValid (PathPotential.shiftArena G μ) σ := hσ
  have hc := allReachableClosedWalksNonNeg_fixedMaxReachableArena
    (PathPotential.shiftArena G μ) hσ' hclosed
  exact bddBelow_pathValues_of_closedWalks _ _ hc

/-- The infimum finite-path potential is a Max lower certificate on the
fixed-Max reachable restriction. -/
theorem maxLowerCertificate_fixedMaxReachable_of_closedWalks
    [Fintype S] [Fintype A] (G : Arena S A) {σ : S → A}
    (hσ : MaxValid G σ) {s : S} {μ : ℝ}
    (hclosed : AllReachableClosedWalksNonNeg
      (PathPotential.shiftArena G μ) σ s) :
    MaxLowerCertificate (fixedMaxReachableArena G σ hσ s) μ
      (lowerPotential (fixedMaxReachableArena G σ hσ s) μ (fun u => σ u.1))
      (fixedMaxReachableMaxStrategy G hσ s) := by
  classical
  letI : Fintype {t // FixedMaxReachable G σ s t} := Subtype.fintype _
  exact maxLowerCertificate_of_bddBelow _ _ _
    (maxValid_fixedMaxReachableArena G hσ s)
    (bddBelow_fixedMaxReachable_of_closedWalks G hσ hclosed)

/-- The dual closed-walk hypothesis gives a uniform upper bound for every
shifted finite-path total on the fixed-Min reachable restriction. -/
theorem bddAbove_fixedMinReachable_of_closedWalks
    [Fintype S] [Fintype A] (G : Arena S A) {τ : S → A}
    (hτ : MinValid G τ) {s : S} {μ : ℝ}
    (hclosed : AllReachableClosedWalksNonNeg
      (negArena (PathPotential.shiftArena (swapArena G) μ)) τ s) :
    ∀ t : {t // FixedMinReachable G τ s t},
      BddAbove (pathValues (PathPotential.shiftArena
        (swapArena (fixedMinReachableArena G τ hτ s)) μ)
        (fun u => τ u.1) t) := by
  classical
  letI : Fintype {t // FixedMinReachable G τ s t} := Subtype.fintype _
  let K := negArena (PathPotential.shiftArena (swapArena G) μ)
  have hτK : MaxValid K τ := by
    intro t ht
    apply hτ t
    cases ho : G.owner t with
    | max => simp [K, swapArena, ho] at ht
    | min => rfl
  have hc := allReachableClosedWalksNonNeg_fixedMaxReachableArena K hτK hclosed
  exact bddAbove_pathValues_of_closedWalks _ _ hc

/-- The supremum finite-path potential in the owner-swapped restriction is a
Min upper certificate on the fixed-Min reachable restriction. -/
theorem minUpperCertificate_fixedMinReachable_of_closedWalks
    [Fintype S] [Fintype A] (G : Arena S A) {τ : S → A}
    (hτ : MinValid G τ) {s : S} {μ : ℝ}
    (hclosed : AllReachableClosedWalksNonNeg
      (negArena (PathPotential.shiftArena (swapArena G) μ)) τ s) :
    MinUpperCertificate (fixedMinReachableArena G τ hτ s) μ
      (fun t => upperPotential (swapArena (fixedMinReachableArena G τ hτ s)) μ
        (fun u => τ u.1) t)
      (minStrategy (fixedMinReachableArena G τ hτ s) (fun u => τ u.1)
        (minValid_fixedMinReachableArena G hτ s)) := by
  classical
  letI : Fintype {t // FixedMinReachable G τ s t} := Subtype.fintype _
  exact minUpperCertificate_of_bddAbove _ _ _
    (minValid_fixedMinReachableArena G hτ s)
    (bddAbove_fixedMinReachable_of_closedWalks G hτ hclosed)

/-! ## General existence at the finite max-min value -/

/-- A Max profile-value lower bound packages boundedness of the infimum path
potential and its lower Bellman certificate on the fixed-Max domain. -/
theorem maxLowerPotential_fixedMaxReachable_of_profileValue_ge
    [Fintype S] [Fintype A] (G : Arena S A) (σ : S → A)
    (hσ : MaxValid G σ) (s : S) (μ : ℝ)
    (hlow : ∀ τ : S → A, MinValid G τ → μ ≤ profileValue G σ τ s) :
    (∀ t : {t // FixedMaxReachable G σ s t},
      BddBelow (pathValues (PathPotential.shiftArena
        (fixedMaxReachableArena G σ hσ s) μ) (fun u => σ u.1) t)) ∧
    MaxLowerCertificate (fixedMaxReachableArena G σ hσ s) μ
      (lowerPotential (fixedMaxReachableArena G σ hσ s) μ (fun u => σ u.1))
      (fixedMaxReachableMaxStrategy G hσ s) := by
  have hc := allReachableClosedWalksNonNeg_shift_of_profileValue_ge
    G μ σ hσ s hlow
  exact ⟨bddBelow_fixedMaxReachable_of_closedWalks G hσ hc,
    maxLowerCertificate_fixedMaxReachable_of_closedWalks G hσ hc⟩

/-- A Min profile-value upper bound packages boundedness of the supremum path
potential and its upper Bellman certificate on the fixed-Min domain. -/
theorem minUpperPotential_fixedMinReachable_of_profileValue_le
    [Fintype S] [Fintype A] (G : Arena S A) (τ : S → A)
    (hτ : MinValid G τ) (s : S) (μ : ℝ)
    (hupp : ∀ σ : S → A, MaxValid G σ → profileValue G σ τ s ≤ μ) :
    (∀ t : {t // FixedMinReachable G τ s t},
      BddAbove (pathValues (PathPotential.shiftArena
        (swapArena (fixedMinReachableArena G τ hτ s)) μ)
        (fun u => τ u.1) t)) ∧
    MinUpperCertificate (fixedMinReachableArena G τ hτ s) μ
      (fun t => upperPotential (swapArena (fixedMinReachableArena G τ hτ s)) μ
        (fun u => τ u.1) t)
      (minStrategy (fixedMinReachableArena G τ hτ s) (fun u => τ u.1)
        (minValid_fixedMinReachableArena G hτ s)) := by
  have hc := allReachableClosedWalksNonNeg_negShiftSwap_of_profileValue_le
    G τ hτ s μ hupp
  exact ⟨bddAbove_fixedMinReachable_of_closedWalks G hτ hc,
    minUpperCertificate_fixedMinReachable_of_closedWalks G hτ hc⟩

/-- **Per-start Max potential existence.**  Every finite arena and start state
have a memoryless Max strategy whose fixed-strategy reachable arena carries a
bounded-below shifted finite-path infimum and a Max lower certificate at
`maxMinValue G s`. -/
theorem exists_maxLowerPotential_fixedMaxReachable
    [Fintype S] [Fintype A] (G : Arena S A) (s : S) :
    ∃ σ : S → A, ∃ hσ : MaxValid G σ,
      (∀ t : {t // FixedMaxReachable G σ s t},
        BddBelow (pathValues (PathPotential.shiftArena
          (fixedMaxReachableArena G σ hσ s) (maxMinValue G s))
          (fun u => σ u.1) t)) ∧
      MaxLowerCertificate (fixedMaxReachableArena G σ hσ s) (maxMinValue G s)
        (lowerPotential (fixedMaxReachableArena G σ hσ s) (maxMinValue G s)
          (fun u => σ u.1))
        (fixedMaxReachableMaxStrategy G hσ s) := by
  classical
  obtain ⟨σ, hσmem, hσlow⟩ := (memorylessDetermined G s).1
  have hσ : MaxValid G σ := mem_maxStrategies.mp hσmem
  have hlow : ∀ τ : S → A, MinValid G τ →
      maxMinValue G s ≤ profileValue G σ τ s := by
    intro τ hτ
    exact hσlow τ (mem_minStrategies.mpr hτ)
  exact ⟨σ, hσ, maxLowerPotential_fixedMaxReachable_of_profileValue_ge
    G σ hσ s (maxMinValue G s) hlow⟩

/-- **Per-start Min potential existence.**  Every finite arena and start state
have a memoryless Min strategy whose fixed-strategy reachable arena carries a
bounded-above shifted finite-path supremum and a Min upper certificate at
`maxMinValue G s`. -/
theorem exists_minUpperPotential_fixedMinReachable
    [Fintype S] [Fintype A] (G : Arena S A) (s : S) :
    ∃ τ : S → A, ∃ hτ : MinValid G τ,
      (∀ t : {t // FixedMinReachable G τ s t},
        BddAbove (pathValues (PathPotential.shiftArena
          (swapArena (fixedMinReachableArena G τ hτ s)) (maxMinValue G s))
          (fun u => τ u.1) t)) ∧
      MinUpperCertificate (fixedMinReachableArena G τ hτ s) (maxMinValue G s)
        (fun t => upperPotential (swapArena (fixedMinReachableArena G τ hτ s))
          (maxMinValue G s) (fun u => τ u.1) t)
        (minStrategy (fixedMinReachableArena G τ hτ s) (fun u => τ u.1)
          (minValid_fixedMinReachableArena G hτ s)) := by
  classical
  obtain ⟨τ, hτmem, hτupp⟩ := (memorylessDetermined G s).2
  have hτ : MinValid G τ := mem_minStrategies.mp hτmem
  have hupp : ∀ σ : S → A, MaxValid G σ →
      profileValue G σ τ s ≤ maxMinValue G s := by
    intro σ hσ
    exact hτupp σ (mem_maxStrategies.mpr hσ)
  exact ⟨τ, hτ, minUpperPotential_fixedMinReachable_of_profileValue_le
    G τ hτ s (maxMinValue G s) hupp⟩

/-! ## A common domain for matching per-start certificates -/

/-- Closed walks in a subtype arena forget to closed walks in any arena with
the same owners, valid edges, successors and rewards.  The prefix hypothesis
says that every subtype state is reachable from the original start by a valid
`σ`-compatible path. -/
theorem allReachableClosedWalksNonNeg_subtype_of_congr
    {D : S → Prop} (H : Arena {s // D s} A) (G : Arena S A)
    (σ : S → A) (s : S)
    (howner : ∀ t, H.owner t = G.owner t.1)
    (hvalid : ∀ t a, H.valid t a → G.valid t.1 a)
    (hstep : ∀ t a, H.valid t a → (H.step t a).1 = G.step t.1 a)
    (hreward : ∀ t a, H.valid t a → H.reward t a = G.reward t.1 a)
    (hreach : ∀ t : {s // D s}, ∃ q : List (S × A),
      ValidPath G σ s q ∧ endState G s q = t.1)
    (hclosed : AllReachableClosedWalksNonNeg G σ s) :
    ∀ t, AllReachableClosedWalksNonNeg H (fun u => σ u.1) t := by
  intro t u c hc
  obtain ⟨p, hp, hp_end, hc_valid, hc_ne, hc_closed⟩ := hc
  have hp' : ValidPath G σ t.1 (underlyingEdges p) :=
    validPath_underlyingEdges_of_congr H G σ howner hvalid hstep hp
  have hp_end' : endState G t.1 (underlyingEdges p) = u.1 := by
    rw [endState_underlyingEdges_of_congr H G σ hstep hp, hp_end]
  have hc_valid' : ValidPath G σ u.1 (underlyingEdges c) :=
    validPath_underlyingEdges_of_congr H G σ howner hvalid hstep hc_valid
  have hc_closed' : endState G u.1 (underlyingEdges c) = u.1 := by
    rw [endState_underlyingEdges_of_congr H G σ hstep hc_valid, hc_closed]
  have hc_ne' : underlyingEdges c ≠ [] := by
    intro h
    exact hc_ne (List.map_eq_nil_iff.mp h)
  obtain ⟨q, hq, hq_end⟩ := hreach t
  have hpre : ValidPath G σ s (q ++ underlyingEdges p) := by
    rw [validPath_append]
    exact ⟨hq, by rw [hq_end]; exact hp'⟩
  have hreach' : ReachableClosedWalk G σ s u.1 (underlyingEdges c) := by
    refine ⟨q ++ underlyingEdges p, hpre, ?_, hc_valid', hc_ne', hc_closed'⟩
    rw [endState_append, hq_end, hp_end']
  have hnonneg := hclosed u.1 (underlyingEdges c) hreach'
  have hw := pathWeight_underlyingEdges_of_congr H G σ hreward hstep hc_valid
  rw [hw] at hnonneg
  exact hnonneg

end SafeAgents.Others.ReachablePathPotential

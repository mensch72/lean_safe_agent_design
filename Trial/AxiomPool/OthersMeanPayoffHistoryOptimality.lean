import Trial.AxiomPool.OthersMeanPayoffDeterminacy
import Trial.AxiomPool.OthersClosedWalkOptimality
import Trial.AxiomPool.OthersFixedReachable
import Trial.AxiomPool.OthersPathPotential
import Trial.AxiomPool.OthersCesaroDual
import Trial.AxiomPool.OthersJointProfile

namespace SafeAgents.Others.MeanPayoffHistoryOptimality

open Finset Filter
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.PotentialMeanPayoff
open SafeAgents.Others.MemorylessProfileEnergy
open SafeAgents.Others.MemorylessMeanPayoff
open SafeAgents.Others.HistoryEnergy
open SafeAgents.Others.PathPotential
open SafeAgents.Others.ClosedWalkOptimality
open SafeAgents.Others.FixedReachable
open SafeAgents.Others.CesaroDual
open SafeAgents.Others.MeanPayoffDeterminacy
open SafeAgents.Others.JointProfile (FollowsFixedMin)

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Shifting every reward by `−μ` shifts every memoryless profile value by `−μ`. -/
private lemma profileValue_shiftArena (G : Arena S A) (μ : ℝ) (σ τ : S → A) (s : S) :
    profileValue (shiftArena G μ) σ τ s = profileValue G σ τ s - μ := by
  have hstep : step (shiftArena G μ) σ τ = step G σ τ := rfl
  have hweight : ∀ x, weight (shiftArena G μ) σ τ x = weight G σ τ x - μ := by
    intro x
    rfl
  have hev : ∀ᶠ n : ℕ in atTop,
      profileCesaro (shiftArena G μ) σ τ s n = profileCesaro G σ τ s n - μ := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [profileCesaro_eq_sum (shiftArena G μ) σ τ s n,
      profileCesaro_eq_sum G σ τ s n]
    rw [Finset.sum_congr rfl (fun k _ => hweight ((step (shiftArena G μ) σ τ)^[k] s)), hstep]
    have hsum : (∑ k ∈ Finset.range n, (weight G σ τ ((step G σ τ)^[k] s) - μ)) =
        (∑ k ∈ Finset.range n, weight G σ τ ((step G σ τ)^[k] s)) - n * μ := by
      rw [Finset.sum_sub_distrib]
      simp
    rw [hsum]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hn
    field_simp [hn']
  have hG := tendsto_profileCesaro G σ τ s
  have hsub : Tendsto (fun n => profileCesaro G σ τ s n - μ) atTop
      (𝓝 (profileValue G σ τ s - μ)) := hG.sub_const μ
  have ht : Tendsto (fun n => profileCesaro (shiftArena G μ) σ τ s n) atTop
      (𝓝 (profileValue G σ τ s - μ)) := Filter.Tendsto.congr' (hev.mono fun n h => h.symm) hsub
  exact tendsto_nhds_unique (tendsto_profileCesaro (shiftArena G μ) σ τ s) ht

/-- Shifted and original arenas have the same valid finite paths. -/
private lemma validPath_shift_arena (G : Arena S A) (σ : S → A) (μ : ℝ) (s : S)
    (l : List (S × A)) :
    ValidPath (shiftArena G μ) σ s l ↔ ValidPath G σ s l := by
  induction l generalizing s with
  | nil => simp [ValidPath]
  | cons e l ih =>
      rcases e with ⟨t, a⟩
      simp only [validPath_cons]
      rw [ih]
      simp only [shiftArena]

/-- Shifting rewards leaves endpoints of finite paths unchanged. -/
private lemma endState_shift_arena (G : Arena S A) (μ : ℝ) (s : S) (l : List (S × A)) :
    endState (shiftArena G μ) s l = endState G s l := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih =>
      rcases e with ⟨t, a⟩
      simp only [endState_cons]
      rw [ih]
      simp only [shiftArena]

/-- Shifting rewards subtracts `μ` per edge from every finite path weight. -/
private lemma pathWeight_shift_arena (G : Arena S A) (μ : ℝ) (s : S) (l : List (S × A)) :
    pathWeight (shiftArena G μ) s l = pathWeight G s l - (l.length : ℝ) * μ := by
  induction l generalizing s with
  | nil => simp
  | cons e l ih =>
      rcases e with ⟨t, a⟩
      simp only [pathWeight_cons, List.length_cons]
      rw [ih]
      simp only [shiftArena]
      push_cast
      ring

/-- Closed-walk nonnegativity passes to the fixed-strategy reachable domain:
every reachable closed walk there is the forgetful image of a reachable closed
walk in the original shifted arena. -/
private lemma fixedMaxReachable_closedWalks
    (G : Arena S A) {σ : S → A} (hσ : MaxValid G σ) (s : S) {μ : ℝ}
    (hclosed : AllReachableClosedWalksNonNeg (shiftArena G μ) σ s) :
    ∀ t : {t // FixedMaxReachable G σ s t},
      AllReachableClosedWalksNonNeg
        (shiftArena (fixedMaxReachableArena G σ hσ s) μ)
        (fun u => σ u.1) t := by
  intro t u c hc
  obtain ⟨p, hp, hp_end, hc_valid, hc_ne, hc_closed⟩ := hc
  have hp' : ValidPath (shiftArena G μ) σ t.1 (underlyingEdges p) :=
    validPath_shiftFixedMaxReachableArena G σ hσ s μ hp
  have hp_end' : endState (shiftArena G μ) t.1 (underlyingEdges p) = u.1 := by
    rw [endState_shiftFixedMaxReachableArena G σ hσ s μ hp, hp_end]
  have hc' : ValidPath (shiftArena G μ) σ u.1 (underlyingEdges c) :=
    validPath_shiftFixedMaxReachableArena G σ hσ s μ hc_valid
  have hc_closed' : endState (shiftArena G μ) u.1 (underlyingEdges c) = u.1 := by
    rw [endState_shiftFixedMaxReachableArena G σ hσ s μ hc_valid, hc_closed]
  have hc_ne' : underlyingEdges c ≠ [] := by
    intro h
    exact hc_ne (List.map_eq_nil_iff.mp h)
  obtain ⟨q, hq, hq_end⟩ := exists_validPath_of_fixedMaxReachable G σ t.2
  have hq' : ValidPath (shiftArena G μ) σ s q :=
    (validPath_shift_arena G σ μ s q).mpr hq
  have hqend : endState (shiftArena G μ) s q = t.1 := by
    rw [endState_shift_arena]
    exact hq_end
  have hpre : ValidPath (shiftArena G μ) σ s (q ++ underlyingEdges p) := by
    rw [validPath_append]
    exact ⟨hq', by rw [hqend]; exact hp'⟩
  have hreach : ReachableClosedWalk (shiftArena G μ) σ s u.1 (underlyingEdges c) := by
    refine ⟨q ++ underlyingEdges p, hpre, ?_, hc', hc_ne', hc_closed'⟩
    rw [endState_append, hqend, hp_end']
  have hnonneg := hclosed u.1 (underlyingEdges c) hreach
  have hw := pathWeight_shiftFixedMaxReachableArena G σ hσ s μ hc_valid
  rw [hw] at hnonneg
  exact hnonneg

/-- The memoryless Max strategy from finite memoryless determinacy is optimal
against arbitrary history-dependent Min plays. -/
theorem exists_max_strategy_history_optimal (G : Arena S A) (s : S) :
    ∃ σ : S → A, MaxValid G σ ∧
      ∀ p : Play G s, FollowsFixedMax G p σ →
        maxMinValue G s ≤ liminf (fun n => p.cesaro n) atTop := by
  classical
  obtain ⟨⟨σ, hσmem, hσlow⟩, ⟨τ, hτmem, hτupp⟩⟩ := memorylessDetermined G s
  have hσ : MaxValid G σ := mem_maxStrategies.mp hσmem
  have hlow : ∀ τ' : S → A, MinValid G τ' →
      maxMinValue G s ≤ profileValue G σ τ' s :=
    fun τ' hτ' => hσlow τ' (mem_minStrategies.mpr hτ')
  have hclosed : AllReachableClosedWalksNonNeg (shiftArena G (maxMinValue G s)) σ s :=
    m8allReachableClosedWalksNonNeg_shift_of_le_profileValue G (maxMinValue G s) σ hσ s hlow
  have hclosed' := fixedMaxReachable_closedWalks G hσ s hclosed
  have hcert := maxLowerCertificate_of_closedWalks
      (fixedMaxReachableArena G σ hσ s) (maxMinValue G s) (fun u => σ u.1)
      (maxValid_fixedMaxReachableArena G hσ s) hclosed'
  refine ⟨σ, hσ, ?_⟩
  intro p hp
  exact liminf_cesaro_ge_of_fixedMaxReachable_maxCertificate G hσ hcert p hp

/-- A play of `G` transported to `negArena (swapArena G)`, unchanged in states
and actions. -/
private def playNegSwap {G : Arena S A} {s : S} (p : Play G s) :
    Play (negArena (swapArena G)) s where
  state := p.state
  action := p.action
  state_zero := p.state_zero
  valid n := p.valid n
  state_succ n := p.state_succ n

@[simp] private lemma playNegSwap_cesaro {G : Arena S A} {s : S} (p : Play G s) (n : ℕ) :
    (playNegSwap p).cesaro n = - p.cesaro n := by
  rw [Play.cesaro, Play.cesaro]
  have hrew : (playNegSwap p).rewardSum n = - p.rewardSum n := by
    unfold Play.rewardSum
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp [Play.rewardAt, playNegSwap]
  rw [hrew, neg_div]

private lemma maxValid_negSwap_iff (G : Arena S A) (σ : S → A) :
    MaxValid (negArena (swapArena G)) σ ↔ MinValid G σ := by
  constructor
  · intro h x hx
    exact h x (by simp [swapArena, hx])
  · intro h x hx
    have hxmin : G.owner x = .min := by
      cases ho : G.owner x with
      | max => simp [swapArena, ho] at hx
      | min => rfl
    exact h x hxmin

private lemma minValid_negSwap_iff (G : Arena S A) (τ : S → A) :
    MinValid (negArena (swapArena G)) τ ↔ MaxValid G τ := by
  constructor
  · intro h x hx
    exact h x (by simp [swapArena, hx])
  · intro h x hx
    have hxmax : G.owner x = .max := by
      cases ho : G.owner x with
      | max => rfl
      | min => simp [swapArena, ho] at hx
    exact h x hxmax

private lemma profileValue_negSwap (G : Arena S A) (σ τ : S → A) (s : S) :
    profileValue (negArena (swapArena G)) σ τ s = - profileValue G τ σ s := by
  rw [profileValue_negArena, profileValue_swapArena G τ σ s]

private lemma inf'_neg_eq_neg_sup' {ι : Type*} (s : Finset ι) (h : s.Nonempty) (f : ι → ℝ) :
    s.inf' h (fun x => - f x) = - s.sup' h f := by
  apply le_antisymm
  · obtain ⟨x, hx, hxeq⟩ := Finset.exists_mem_eq_sup' h f
    have hle : s.inf' h (fun y => - f y) ≤ - f x :=
      Finset.inf'_le (s := s) (f := fun y => - f y) hx
    rw [← hxeq] at hle
    exact hle
  · apply Finset.le_inf'
    intro x hx
    have hle : f x ≤ s.sup' h f := Finset.le_sup' (s := s) (f := f) hx
    linarith

private lemma sup'_neg_eq_neg_inf' {ι : Type*} (s : Finset ι) (h : s.Nonempty) (f : ι → ℝ) :
    s.sup' h (fun x => - f x) = - s.inf' h f := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro x hx
    have hle : s.inf' h f ≤ f x := Finset.inf'_le (s := s) (f := f) hx
    linarith
  · obtain ⟨x, hx, hxeq⟩ := Finset.exists_mem_eq_inf' h f
    have hle : - f x ≤ s.sup' h (fun y => - f y) :=
      Finset.le_sup' (s := s) (f := fun y => - f y) hx
    rw [← hxeq] at hle
    exact hle

/-- Negating and swapping bounds the swapped max-min value below by the
negative original value, using the optimal Min strategy. -/
private lemma neg_maxMinValue_le_maxMinValue_negSwap (G : Arena S A) (s : S) :
    - maxMinValue G s ≤ maxMinValue (negArena (swapArena G)) s := by
  classical
  obtain ⟨⟨σ0, hσ0mem, hσ0low⟩, ⟨τ0, hτ0mem, hτ0upp⟩⟩ := memorylessDetermined G s
  have hτ0mem' : τ0 ∈ maxStrategies (negArena (swapArena G)) := by
    rw [mem_maxStrategies]
    exact (maxValid_negSwap_iff G τ0).mpr (mem_minStrategies.mp hτ0mem)
  have hinf : - maxMinValue G s ≤
      (minStrategies (negArena (swapArena G))).inf'
        (minStrategies_nonempty (negArena (swapArena G)) s)
        (fun τ' => profileValue (negArena (swapArena G)) τ0 τ' s) := by
    apply Finset.le_inf'
    intro τ' hτ'
    have hτ'max : MaxValid G τ' :=
      (minValid_negSwap_iff G τ').mp (mem_minStrategies.mp hτ')
    have hle : profileValue G τ' τ0 s ≤ maxMinValue G s :=
      hτ0upp τ' (mem_maxStrategies.mpr hτ'max)
    have hneg : profileValue (negArena (swapArena G)) τ0 τ' s =
        - profileValue G τ' τ0 s := profileValue_negSwap G τ0 τ' s
    linarith
  exact le_trans hinf (Finset.le_sup' (s := maxStrategies (negArena (swapArena G)))
    (f := fun σ' => (minStrategies (negArena (swapArena G))).inf'
      (minStrategies_nonempty (negArena (swapArena G)) s)
      (fun τ' => profileValue (negArena (swapArena G)) σ' τ' s)) hτ0mem')

/-- The memoryless Min strategy is optimal against arbitrary history-dependent
Max plays. -/
theorem exists_min_strategy_history_optimal (G : Arena S A) (s : S) :
    ∃ τ : S → A, MinValid G τ ∧
      ∀ p : Play G s, FollowsFixedMin G p τ →
        limsup (fun n => p.cesaro n) atTop ≤ maxMinValue G s := by
  classical
  obtain ⟨τ, hτvalid', hτguar⟩ :=
    exists_max_strategy_history_optimal (negArena (swapArena G)) s
  have hτ : MinValid G τ := (maxValid_negSwap_iff G τ).mp hτvalid'
  refine ⟨τ, hτ, ?_⟩
  intro p hp
  let p' := playNegSwap p
  have hp' : FollowsFixedMax (negArena (swapArena G)) p' τ := by
    intro n hn
    have hown : (negArena (swapArena G)).owner (p.state n) = .max := hn
    apply hp n
    cases ho : G.owner (p.state n) with
    | max => simp [swapArena, ho] at hown
    | min => rfl
  have hguar := hτguar p' hp'
  have hces : liminf (fun n => p'.cesaro n) atTop =
      -limsup (fun n => p.cesaro n) atTop := by
    obtain ⟨C, hC⟩ := exists_abs_cesaro_le G p
    have heq : (fun n => p'.cesaro n) = fun n => - p.cesaro n := by
      funext n
      exact playNegSwap_cesaro p n
    rw [heq]
    exact liminf_neg_of_abs_le hC
  have hbound : maxMinValue (negArena (swapArena G)) s ≤
      -limsup (fun n => p.cesaro n) atTop := by
    rw [← hces]
    exact hguar
  have hle := neg_maxMinValue_le_maxMinValue_negSwap G s
  linarith

end SafeAgents.Others.MeanPayoffHistoryOptimality

import Trial.AxiomPool.OthersMeanPayoffHistoryOptimality

/-!
# Explicit one-sided path potentials on per-start strategy-reachable domains

Every finite mean-payoff arena has a Max `lowerPotential` certificate and a
Min `upperPotential` certificate at the start state's value, each on the arena
reachable when that player's optimal memoryless strategy is fixed.  These are
local certificates; no global single-mean potential is asserted.
-/

namespace SafeAgents.Others.LocalReachablePotential

open Filter
open scoped Topology Pointwise

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.PotentialMeanPayoff
open SafeAgents.Others.MemorylessProfileEnergy (MaxValid MinValid)
open SafeAgents.Others.MemorylessMeanPayoff
open SafeAgents.Others.HistoryEnergy
open SafeAgents.Others.PathPotential
open SafeAgents.Others.ClosedWalkOptimality
open SafeAgents.Others.FixedReachable
open SafeAgents.Others.RestrictedArena
open SafeAgents.Others.MeanPayoffDeterminacy
open SafeAgents.Others.CesaroDual
open SafeAgents.Others.JointProfile (FollowsFixedMin)

variable {S A : Type*} [Fintype S] [Fintype A]


private lemma validPath_pathShiftArena (G : Arena S A) (σ : S → A) (μ : ℝ)
    (s : S) (l : List (S × A)) :
    ValidPath (PathPotential.shiftArena G μ) σ s l ↔ ValidPath G σ s l := by
  induction l generalizing s with
  | nil => simp [ValidPath]
  | cons e l ih =>
      rcases e with ⟨t, a⟩
      simp only [validPath_cons]
      rw [ih]
      simp only [PathPotential.shiftArena]

private lemma endState_pathShiftArena (G : Arena S A) (μ : ℝ) (s : S)
    (l : List (S × A)) :
    endState (PathPotential.shiftArena G μ) s l = endState G s l := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih =>
      rcases e with ⟨t, a⟩
      simp only [endState_cons]
      rw [ih]
      simp only [PathPotential.shiftArena]

/-- Nonnegativity of reachable shifted closed walks restricts to the arena
reachable with Max's strategy fixed. -/
private lemma fixedMaxReachable_closedWalks
    (G : Arena S A) {σ : S → A} (hσ : MaxValid G σ) (s : S) {μ : ℝ}
    (hclosed : AllReachableClosedWalksNonNeg (PathPotential.shiftArena G μ) σ s) :
    ∀ t : {t // FixedMaxReachable G σ s t},
      AllReachableClosedWalksNonNeg
        (PathPotential.shiftArena (fixedMaxReachableArena G σ hσ s) μ)
        (fun u => σ u.1) t := by
  intro t u c hc
  obtain ⟨p, hp, hp_end, hc_valid, hc_ne, hc_closed⟩ := hc
  have hp' : ValidPath (PathPotential.shiftArena G μ) σ t.1 (underlyingEdges p) :=
    validPath_shiftFixedMaxReachableArena G σ hσ s μ hp
  have hp_end' : endState (PathPotential.shiftArena G μ) t.1 (underlyingEdges p) = u.1 := by
    rw [endState_shiftFixedMaxReachableArena G σ hσ s μ hp, hp_end]
  have hc' : ValidPath (PathPotential.shiftArena G μ) σ u.1 (underlyingEdges c) :=
    validPath_shiftFixedMaxReachableArena G σ hσ s μ hc_valid
  have hc_closed' : endState (PathPotential.shiftArena G μ) u.1 (underlyingEdges c) = u.1 := by
    rw [endState_shiftFixedMaxReachableArena G σ hσ s μ hc_valid, hc_closed]
  have hc_ne' : underlyingEdges c ≠ [] := by
    intro h
    exact hc_ne (List.map_eq_nil_iff.mp h)
  obtain ⟨q, hq, hq_end⟩ := exists_validPath_of_fixedMaxReachable G σ t.2
  have hq' : ValidPath (PathPotential.shiftArena G μ) σ s q :=
    (validPath_pathShiftArena G σ μ s q).mpr hq
  have hqend : endState (PathPotential.shiftArena G μ) s q = t.1 := by
    rw [endState_pathShiftArena]
    exact hq_end
  have hpre : ValidPath (PathPotential.shiftArena G μ) σ s (q ++ underlyingEdges p) := by
    rw [validPath_append]
    exact ⟨hq', by rw [hqend]; exact hp'⟩
  have hreach : ReachableClosedWalk (PathPotential.shiftArena G μ) σ s u.1 (underlyingEdges c) := by
    refine ⟨q ++ underlyingEdges p, hpre, ?_, hc', hc_ne', hc_closed'⟩
    rw [endState_append, hqend, hp_end']
  have hnonneg := hclosed u.1 (underlyingEdges c) hreach
  have hw := pathWeight_shiftFixedMaxReachableArena G σ hσ s μ hc_valid
  rw [hw] at hnonneg
  exact hnonneg

/-- **Every finite arena has an explicit Max lower potential on a
per-start, strategy-reachable domain.**  The potential is literally the
`lowerPotential` infimum of shifted finite-path totals, and the mean is the
original start state's `maxMinValue`. -/
theorem exists_maxLowerCertificate_fixedMaxReachable (G : Arena S A) (s : S) :
    ∃ σ : S → A, ∃ hσ : MaxValid G σ,
      MaxLowerCertificate (fixedMaxReachableArena G σ hσ s) (maxMinValue G s)
        (lowerPotential (fixedMaxReachableArena G σ hσ s) (maxMinValue G s)
          (fun t => σ t.1))
        (fixedMaxReachableMaxStrategy G hσ s) := by
  classical
  obtain ⟨⟨σ, hσmem, hσlow⟩, _⟩ := memorylessDetermined G s
  have hσ : MaxValid G σ := mem_maxStrategies.mp hσmem
  have hlow : ∀ τ' : S → A, MinValid G τ' →
      maxMinValue G s ≤ profileValue G σ τ' s :=
    fun τ' hτ' => hσlow τ' (mem_minStrategies.mpr hτ')
  have hclosed : AllReachableClosedWalksNonNeg
      (PathPotential.shiftArena G (maxMinValue G s)) σ s :=
    m8allReachableClosedWalksNonNeg_shift_of_le_profileValue G (maxMinValue G s) σ hσ s hlow
  have hclosed' := fixedMaxReachable_closedWalks G hσ s hclosed
  have hcert := maxLowerCertificate_of_closedWalks
    (fixedMaxReachableArena G σ hσ s) (maxMinValue G s) (fun u => σ u.1)
    (maxValid_fixedMaxReachableArena G hσ s) hclosed'
  exact ⟨σ, hσ, hcert⟩

/-- The explicit local potential also gives the original history-dependent
one-sided guarantee; no global potential on all states is asserted. -/
theorem exists_maxLocalPotential_and_history_optimal (G : Arena S A) (s : S) :
    ∃ σ : S → A, ∃ hσ : MaxValid G σ,
      MaxLowerCertificate (fixedMaxReachableArena G σ hσ s) (maxMinValue G s)
        (lowerPotential (fixedMaxReachableArena G σ hσ s) (maxMinValue G s)
          (fun t => σ t.1))
        (fixedMaxReachableMaxStrategy G hσ s) ∧
      ∀ p : Play G s, FollowsFixedMax G p σ →
        maxMinValue G s ≤ liminf (fun n => p.cesaro n) atTop := by
  obtain ⟨σ, hσ, hcert⟩ := exists_maxLowerCertificate_fixedMaxReachable G s
  refine ⟨σ, hσ, hcert, ?_⟩
  intro p hp
  exact liminf_cesaro_ge_of_fixedMaxReachable_maxCertificate G hσ hcert p hp



private lemma validPath_negShiftArena (G : Arena S A) (σ : S → A) (μ : ℝ)
    {s : S} {l : List (S × A)} :
    ValidPath (shiftArena (negArena G) μ) σ s l ↔
      ValidPath (shiftArena G (-μ)) σ s l := by
  induction l generalizing s with
  | nil => simp [ValidPath]
  | cons e l ih =>
      rcases e with ⟨t, a⟩
      simp only [validPath_cons]
      rw [ih]
      simp only [shiftArena, negArena]

private lemma pathWeight_negShiftArena (G : Arena S A) (μ : ℝ)
    (s : S) (l : List (S × A)) :
    pathWeight (shiftArena (negArena G) μ) s l =
      -pathWeight (shiftArena G (-μ)) s l := by
  induction l generalizing s with
  | nil => simp
  | cons e l ih =>
      rcases e with ⟨t, a⟩
      simp only [pathWeight_cons]
      rw [ih]
      simp only [shiftArena, negArena]
      ring

private lemma pathValues_negShiftArena (G : Arena S A) (σ : S → A) (μ : ℝ)
    (s : S) :
    pathValues (shiftArena (negArena G) μ) σ s =
      -pathValues (shiftArena G (-μ)) σ s := by
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    rw [Set.mem_neg]
    refine ⟨l, (validPath_negShiftArena G σ μ).mp hl, ?_⟩
    rw [pathWeight_negShiftArena]
    simp
  · intro hx
    rw [Set.mem_neg] at hx
    obtain ⟨l, hl, hxeq⟩ := hx
    refine ⟨l, (validPath_negShiftArena G σ μ).mpr hl, ?_⟩
    rw [pathWeight_negShiftArena, ← hxeq]
    simp

/-- Reward negation and negation of the shift turn an infimum path potential
into minus a supremum path potential.  This is an exact identity, including
for unbounded path-value sets, by the real `sInf`/`sSup` conventions. -/
theorem lowerPotential_negArena (G : Arena S A) (μ : ℝ) (σ : S → A) (s : S) :
    lowerPotential (negArena G) μ σ s = -upperPotential G (-μ) σ s := by
  unfold lowerPotential upperPotential
  rw [pathValues_negShiftArena]
  exact Real.sInf_neg _

/-- Transport a total strategy from the negated, owner-swapped arena back to
the original arena.  Validity is unchanged by both operations. -/
def negSwapStrategy (G : Arena S A)
    (σ : Strategy (negArena (swapArena G))) : Strategy G where
  choose := σ.choose
  valid := σ.valid

/-- A Max lower certificate in the negated, owner-swapped arena at `-μ`
becomes a Min upper certificate in the original arena at `μ`, with the
potential negated. -/
theorem minUpperCertificate_of_negSwap_maxLower (G : Arena S A) (μ : ℝ)
    (V : S → ℝ) (σ : Strategy (negArena (swapArena G)))
    (h : MaxLowerCertificate (negArena (swapArena G)) (-μ)
      (fun s => -V s) σ) :
    MinUpperCertificate G μ V (negSwapStrategy G σ) := by
  constructor
  · intro s hs
    have hs' : (negArena (swapArena G)).owner s = .max := by
      cases ho : G.owner s <;> simp [negArena, swapArena, ho] at hs ⊢
    have hh := h.1 s hs'
    change G.reward s (σ.choose s) ≤
      μ + V s - V (G.step s (σ.choose s))
    simp only [negArena_step, negArena_reward, swapArena_step, swapArena_reward] at hh
    linarith
  · intro s a hs ha
    have hs' : (negArena (swapArena G)).owner s = .min := by
      cases ho : G.owner s <;> simp [negArena, swapArena, ho] at hs ⊢
    have hh := h.2 s a hs' ha
    change G.reward s a ≤ μ + V s - V (G.step s a)
    simp only [negArena_step, negArena_reward, swapArena_step, swapArena_reward] at hh
    linarith

/-- Negating rewards and exchanging owners negates the finite mean-payoff
value at each start state.  The two optimal strategies from memoryless
determinacy form a saddle at the negated value in the dual arena. -/
theorem maxMinValue_swapNegArena [Fintype S] [Fintype A] (G : Arena S A) (s : S) :
    maxMinValue (swapArena (negArena G)) s = -maxMinValue G s := by
  classical
  obtain ⟨⟨σ, hσmem, hσlow⟩, ⟨τ, hτmem, hτupp⟩⟩ := memorylessDetermined G s
  have hdet : MemorylessDeterminedAt (swapArena (negArena G)) s
      (-maxMinValue G s) := by
    constructor
    · refine ⟨τ, ?_, ?_⟩
      · exact mem_maxStrategies.mpr
          ((maxValid_swapNegArena_iff G τ).mpr (mem_minStrategies.mp hτmem))
      · intro σ' hσ'
        have hσ'valid : MaxValid G σ' :=
          (minValid_swapNegArena_iff G σ').mp (mem_minStrategies.mp hσ')
        have hle := hτupp σ' (mem_maxStrategies.mpr hσ'valid)
        rw [profileValue_swapNegArena]
        linarith
    · refine ⟨σ, ?_, ?_⟩
      · exact mem_minStrategies.mpr
          ((minValid_swapNegArena_iff G σ).mpr (mem_maxStrategies.mp hσmem))
      · intro τ' hτ'
        have hτ'valid : MinValid G τ' :=
          (maxValid_swapNegArena_iff G τ').mp (mem_maxStrategies.mp hτ')
        have hle := hσlow τ' (mem_minStrategies.mpr hτ'valid)
        rw [profileValue_swapNegArena]
        linarith
  exact (maxMinValue_eq_minMaxValue_of_determined _ s hdet).1
/-- States reachable when Min's strategy is fixed.  This is fixed-Max
reachability in the negated, owner-swapped arena; reward negation does not
change the graph. -/
abbrev FixedMinReachable (G : Arena S A) (τ : S → A) (s t : S) : Prop :=
  FixedMaxReachable (swapArena (negArena G)) τ s t

/-- The original arena restricted to its fixed-Min reachable domain. -/
noncomputable def fixedMinReachableArena (G : Arena S A) (τ : S → A)
    (hτ : MinValid G τ) (s : S) : Arena {t // FixedMinReachable G τ s t} A :=
  m8RestrictArena G (FixedMinReachable G τ s)
    (fixedMaxReachable_hasValid (swapArena (negArena G)) τ
      ((maxValid_swapNegArena_iff G τ).mpr hτ) s)

/-- The original Min-valid function restricts to the fixed-Min domain. -/
theorem minValid_fixedMinReachableArena (G : Arena S A) {τ : S → A}
    (hτ : MinValid G τ) (s : S) :
    MinValid (fixedMinReachableArena G τ hτ s) (fun t => τ t.1) := by
  intro t ht
  refine ⟨hτ t.1 ht, t.2.tail (hτ t.1 ht) (fun _ => rfl) rfl⟩

/-- The total Min strategy induced on the fixed-Min reachable arena. -/
noncomputable def fixedMinReachableMinStrategy (G : Arena S A) {τ : S → A}
    (hτ : MinValid G τ) (s : S) : Strategy (fixedMinReachableArena G τ hτ s) :=
  minStrategy (fixedMinReachableArena G τ hτ s) (fun t => τ t.1)
    (minValid_fixedMinReachableArena G hτ s)

/-- The Max reachable arena of the dual arena is definitionally the negated,
owner-swapped version of the original fixed-Min restriction. -/
theorem fixedMaxReachableArena_swapNeg_eq_negSwap_fixedMin
    (G : Arena S A) {τ : S → A} (hτ : MinValid G τ) (s : S) :
    fixedMaxReachableArena (swapArena (negArena G)) τ
        ((maxValid_swapNegArena_iff G τ).mpr hτ) s =
      negArena (swapArena (fixedMinReachableArena G τ hτ s)) := by
  rfl
/-- The total strategy in a Min upper certificate can be replaced by any
strategy making the same choices at Min-owned states. -/
theorem minUpperCertificate_congr_strategy {G : Arena S A} {μ : ℝ} {V : S → ℝ}
    {σ τ : Strategy G} (h : MinUpperCertificate G μ V σ)
    (hchoose : ∀ s, G.owner s = .min → σ.choose s = τ.choose s) :
    MinUpperCertificate G μ V τ := by
  constructor
  · intro s hs
    simpa only [hchoose s hs] using h.1 s hs
  · exact h.2

/-- **Every finite arena has an explicit Min upper potential on a
per-start, strategy-reachable domain.**  It is obtained by applying the Max
construction to the negated, owner-swapped arena and using the exact
infimum/supremum duality. -/
theorem exists_minUpperCertificate_fixedMinReachable (G : Arena S A) (s : S) :
    ∃ τ : S → A, ∃ hτ : MinValid G τ,
      MinUpperCertificate (fixedMinReachableArena G τ hτ s) (maxMinValue G s)
        (fun t => upperPotential (swapArena (fixedMinReachableArena G τ hτ s))
          (maxMinValue G s) (fun u => τ u.1) t)
        (fixedMinReachableMinStrategy G hτ s) := by
  classical
  obtain ⟨τ, hτH, hcertH⟩ :=
    exists_maxLowerCertificate_fixedMaxReachable (swapArena (negArena G)) s
  have hτ : MinValid G τ := (maxValid_swapNegArena_iff G τ).mp hτH
  rw [maxMinValue_swapNegArena] at hcertH
  have hpot :
      lowerPotential
          (fixedMaxReachableArena (swapArena (negArena G)) τ hτH s)
          (-maxMinValue G s) (fun t => τ t.1) =
        (fun t => -upperPotential
          (swapArena (fixedMinReachableArena G τ hτ s))
          (maxMinValue G s) (fun u => τ u.1) t) := by
    funext t
    rw [fixedMaxReachableArena_swapNeg_eq_negSwap_fixedMin G hτ s]
    simpa using (lowerPotential_negArena
      (swapArena (fixedMinReachableArena G τ hτ s))
      (-maxMinValue G s) (fun u => τ u.1) t)
  change MaxLowerCertificate
    (negArena (swapArena (fixedMinReachableArena G τ hτ s)))
    (-maxMinValue G s)
    (lowerPotential
      (negArena (swapArena (fixedMinReachableArena G τ hτ s)))
      (-maxMinValue G s) (fun t => τ t.1))
    (fixedMaxReachableMaxStrategy (swapArena (negArena G)) hτH s) at hcertH
  rw [show lowerPotential
      (negArena (swapArena (fixedMinReachableArena G τ hτ s)))
      (-maxMinValue G s) (fun t => τ t.1) =
    (fun t => -upperPotential
      (swapArena (fixedMinReachableArena G τ hτ s))
      (maxMinValue G s) (fun u => τ u.1) t) by
    funext t
    simpa using (lowerPotential_negArena
      (swapArena (fixedMinReachableArena G τ hτ s))
      (-maxMinValue G s) (fun u => τ u.1) t)] at hcertH
  have hdual := minUpperCertificate_of_negSwap_maxLower
    (fixedMinReachableArena G τ hτ s) (maxMinValue G s)
    (fun t => upperPotential (swapArena (fixedMinReachableArena G τ hτ s))
      (maxMinValue G s) (fun u => τ u.1) t)
    (fixedMaxReachableMaxStrategy (swapArena (negArena G)) hτH s) hcertH
  refine ⟨τ, hτ, minUpperCertificate_congr_strategy hdual ?_⟩
  intro t ht
  have ht' : G.owner t.1 = .min := by
    change G.owner t.1 = .min at ht
    exact ht
  have htH : (fixedMaxReachableArena (swapArena (negArena G)) τ hτH s).owner t = .max := by
    change (swapArena (negArena G)).owner t.1 = .max
    cases ho : G.owner t.1 <;> simp [swapArena, negArena, ho] at ht' ⊢
  have hleft : (negSwapStrategy (fixedMinReachableArena G τ hτ s)
      (fixedMaxReachableMaxStrategy (swapArena (negArena G)) hτH s)).choose t = τ t.1 := by
    change (fixedMaxReachableMaxStrategy (swapArena (negArena G)) hτH s).choose t = τ t.1
    exact fixedMaxReachableMaxStrategy_choose_of_max (swapArena (negArena G)) hτH s htH
  have hright : (fixedMinReachableMinStrategy G hτ s).choose t = τ t.1 := by
    apply minStrategy_choose_of_min
    exact ht
  rw [hleft, hright]


end SafeAgents.Others.LocalReachablePotential

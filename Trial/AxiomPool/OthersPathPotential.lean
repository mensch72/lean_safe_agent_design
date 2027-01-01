import Trial.AxiomPool.OthersHistoryEnergy
import Trial.AxiomPool.OthersMemorylessMeanPayoff
import Trial.AxiomPool.OthersUniformCycleMean

/-!
# Potential certificates from bounded finite-path totals

This file constructs one-sided mean-payoff potentials as infima and suprema of
shifted finite-path weights.  The only analytic hypothesis is boundedness of
those path totals; no limit of discounted or finite-horizon values is needed.
-/

namespace SafeAgents.Others.PathPotential

open Finset Filter
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.PotentialMeanPayoff
open SafeAgents.Others.HistoryEnergy
open SafeAgents.Others.MemorylessProfileEnergy (MaxValid MinValid)

variable {S A : Type*}

/-- Subtract a constant from every reward, leaving the game graph unchanged. -/
def shiftArena (G : Arena S A) (μ : ℝ) : Arena S A where
  owner := G.owner
  valid := G.valid
  step := G.step
  reward s a := G.reward s a - μ
  exists_valid := G.exists_valid

@[simp] theorem shiftArena_owner (G : Arena S A) (μ : ℝ) (s : S) :
    (shiftArena G μ).owner s = G.owner s := rfl

@[simp] theorem shiftArena_valid (G : Arena S A) (μ : ℝ) (s : S) (a : A) :
    (shiftArena G μ).valid s a = G.valid s a := rfl

@[simp] theorem shiftArena_step (G : Arena S A) (μ : ℝ) (s : S) (a : A) :
    (shiftArena G μ).step s a = G.step s a := rfl

@[simp] theorem shiftArena_reward (G : Arena S A) (μ : ℝ) (s : S) (a : A) :
    (shiftArena G μ).reward s a = G.reward s a - μ := rfl

/-- Exchange the two owners, leaving actions, transitions and rewards intact. -/
def swapArena (G : Arena S A) : Arena S A where
  owner s := match G.owner s with
    | .max => .min
    | .min => .max
  valid := G.valid
  step := G.step
  reward := G.reward
  exists_valid := G.exists_valid

@[simp] theorem swapArena_valid (G : Arena S A) (s : S) (a : A) :
    (swapArena G).valid s a = G.valid s a := rfl

@[simp] theorem swapArena_step (G : Arena S A) (s : S) (a : A) :
    (swapArena G).step s a = G.step s a := rfl

@[simp] theorem swapArena_reward (G : Arena S A) (s : S) (a : A) :
    (swapArena G).reward s a = G.reward s a := rfl

/-- The set of all shifted finite-path totals from `s` in the graph obtained by
fixing `σ` at Max states. -/
def pathValues (G : Arena S A) (σ : S → A) (s : S) : Set ℝ :=
  {x | ∃ l : List (S × A), ValidPath G σ s l ∧ x = pathWeight G s l}

theorem pathValues_nonempty (G : Arena S A) (σ : S → A) (s : S) :
    (pathValues G σ s).Nonempty := by
  refine ⟨0, [], validPath_nil G σ s, ?_⟩
  simp

/-- The least shifted finite-path total, used as a Max lower potential. -/
noncomputable def lowerPotential (G : Arena S A) (μ : ℝ) (σ : S → A) (s : S) : ℝ :=
  sInf (pathValues (shiftArena G μ) σ s)

/-- The greatest shifted finite-path total, used as a Min upper potential. -/
noncomputable def upperPotential (G : Arena S A) (μ : ℝ) (σ : S → A) (s : S) : ℝ :=
  sSup (pathValues (shiftArena G μ) σ s)

theorem lowerPotential_le_pathWeight (G : Arena S A) (μ : ℝ) (σ : S → A)
    {s : S} (hb : BddBelow (pathValues (shiftArena G μ) σ s))
    {l : List (S × A)} (hl : ValidPath (shiftArena G μ) σ s l) :
    lowerPotential G μ σ s ≤ pathWeight (shiftArena G μ) s l := by
  exact csInf_le hb ⟨l, hl, rfl⟩

theorem le_lowerPotential (G : Arena S A) (μ : ℝ) (σ : S → A)
    {s : S} {x : ℝ}
    (hx : ∀ y ∈ pathValues (shiftArena G μ) σ s, x ≤ y) :
    x ≤ lowerPotential G μ σ s := by
  exact le_csInf (pathValues_nonempty _ _ _) hx

theorem pathWeight_le_upperPotential (G : Arena S A) (μ : ℝ) (σ : S → A)
    {s : S} (hb : BddAbove (pathValues (shiftArena G μ) σ s))
    {l : List (S × A)} (hl : ValidPath (shiftArena G μ) σ s l) :
    pathWeight (shiftArena G μ) s l ≤ upperPotential G μ σ s := by
  exact le_csSup hb ⟨l, hl, rfl⟩

theorem upperPotential_le (G : Arena S A) (μ : ℝ) (σ : S → A)
    {s : S} {x : ℝ}
    (hx : ∀ y ∈ pathValues (shiftArena G μ) σ s, y ≤ x) :
    upperPotential G μ σ s ≤ x := by
  exact csSup_le (pathValues_nonempty _ _ _) hx

/-- Prepending a compatible edge preserves validity of a fixed-Max path. -/
theorem validPath_cons_compatible (G : Arena S A) (μ : ℝ) (σ : S → A)
    {s : S} {a : A} (ha : G.valid s a)
    (hσa : G.owner s = .max → a = σ s)
    {l : List (S × A)}
    (hl : ValidPath (shiftArena G μ) σ (G.step s a) l) :
    ValidPath (shiftArena G μ) σ s ((s, a) :: l) := by
  rw [validPath_cons]
  exact ⟨rfl, ha, hσa, hl⟩

/-- One compatible edge satisfies the lower-potential Bellman inequality. -/
theorem lowerPotential_edge (G : Arena S A) (μ : ℝ) (σ : S → A)
    (hb : ∀ s, BddBelow (pathValues (shiftArena G μ) σ s))
    {s : S} {a : A} (ha : G.valid s a)
    (hσa : G.owner s = .max → a = σ s) :
    μ + lowerPotential G μ σ s - lowerPotential G μ σ (G.step s a) ≤
      G.reward s a := by
  have hlow : lowerPotential G μ σ s - (G.reward s a - μ) ≤
      lowerPotential G μ σ (G.step s a) := by
    apply le_lowerPotential
    intro y hy
    obtain ⟨l, hl, rfl⟩ := hy
    have hle := lowerPotential_le_pathWeight G μ σ (hb s)
      (validPath_cons_compatible G μ σ ha hσa hl)
    rw [pathWeight_cons] at hle
    change lowerPotential G μ σ s ≤
      (G.reward s a - μ) + pathWeight (shiftArena G μ) (G.step s a) l at hle
    linarith
  linarith

end SafeAgents.Others.PathPotential

namespace SafeAgents.Others.PathPotential

open Finset Filter
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.PotentialMeanPayoff
open SafeAgents.Others.HistoryEnergy
open SafeAgents.Others.MemorylessProfileEnergy (MaxValid MinValid)

variable {S A : Type*}

/-- Extend a Max-valid action function to a totally valid memoryless strategy. -/
noncomputable def maxStrategy (G : Arena S A) (σ : S → A) (hσ : MaxValid G σ) :
    Strategy G where
  choose s := if G.owner s = .max then σ s else Classical.choose (G.exists_valid s)
  valid s := by
    by_cases hs : G.owner s = .max
    · change G.valid s (if G.owner s = .max then σ s else Classical.choose (G.exists_valid s))
      rw [if_pos hs]
      exact hσ s hs
    · change G.valid s (if G.owner s = .max then σ s else Classical.choose (G.exists_valid s))
      rw [if_neg hs]
      exact Classical.choose_spec (G.exists_valid s)

@[simp] theorem maxStrategy_choose_of_max (G : Arena S A) (σ : S → A)
    (hσ : MaxValid G σ) {s : S} (hs : G.owner s = .max) :
    (maxStrategy G σ hσ).choose s = σ s := by
  simp [maxStrategy, hs]

/-- Extend a Min-valid action function to a totally valid memoryless strategy. -/
noncomputable def minStrategy (G : Arena S A) (τ : S → A) (hτ : MinValid G τ) :
    Strategy G where
  choose s := if G.owner s = .min then τ s else Classical.choose (G.exists_valid s)
  valid s := by
    by_cases hs : G.owner s = .min
    · change G.valid s (if G.owner s = .min then τ s else Classical.choose (G.exists_valid s))
      rw [if_pos hs]
      exact hτ s hs
    · change G.valid s (if G.owner s = .min then τ s else Classical.choose (G.exists_valid s))
      rw [if_neg hs]
      exact Classical.choose_spec (G.exists_valid s)

@[simp] theorem minStrategy_choose_of_min (G : Arena S A) (τ : S → A)
    (hτ : MinValid G τ) {s : S} (hs : G.owner s = .min) :
    (minStrategy G τ hτ).choose s = τ s := by
  simp [minStrategy, hs]

/-- Bounded shifted path totals give a Max lower certificate on the whole
state type of the (possibly restricted) arena `G`. -/
theorem maxLowerCertificate_of_bddBelow (G : Arena S A) (μ : ℝ)
    (σ : S → A) (hσ : MaxValid G σ)
    (hb : ∀ s, BddBelow (pathValues (shiftArena G μ) σ s)) :
    MaxLowerCertificate G μ (lowerPotential G μ σ) (maxStrategy G σ hσ) := by
  constructor
  · intro s hs
    rw [maxStrategy_choose_of_max G σ hσ hs]
    exact lowerPotential_edge G μ σ hb (hσ s hs) (fun _ => rfl)
  · intro s a hs ha
    apply lowerPotential_edge G μ σ hb ha
    intro hmax
    simp [hs] at hmax

/-- One compatible edge satisfies the upper-potential Bellman inequality. -/
theorem upperPotential_edge (G : Arena S A) (μ : ℝ) (σ : S → A)
    (hb : ∀ s, BddAbove (pathValues (shiftArena G μ) σ s))
    {s : S} {a : A} (ha : G.valid s a)
    (hσa : G.owner s = .max → a = σ s) :
    G.reward s a ≤
      μ + upperPotential G μ σ s - upperPotential G μ σ (G.step s a) := by
  have hhigh : (G.reward s a - μ) + upperPotential G μ σ (G.step s a) ≤
      upperPotential G μ σ s := by
    have hsup : upperPotential G μ σ (G.step s a) ≤
        upperPotential G μ σ s - (G.reward s a - μ) := by
      apply upperPotential_le
      intro y hy
      obtain ⟨l, hl, rfl⟩ := hy
      have hle := pathWeight_le_upperPotential G μ σ (hb s)
        (validPath_cons_compatible G μ σ ha hσa hl)
      rw [pathWeight_cons] at hle
      change (G.reward s a - μ) + pathWeight (shiftArena G μ) (G.step s a) l ≤
        upperPotential G μ σ s at hle
      linarith
    linarith
  linarith

@[simp] theorem swapArena_owner_of_max (G : Arena S A) {s : S}
    (hs : G.owner s = .max) : (swapArena G).owner s = .min := by
  simp [swapArena, hs]

@[simp] theorem swapArena_owner_of_min (G : Arena S A) {s : S}
    (hs : G.owner s = .min) : (swapArena G).owner s = .max := by
  simp [swapArena, hs]

/-- Bounded shifted path totals in the owner-swapped arena give a Min upper
certificate on the whole state type of `G`.  Thus the domain of the certificate
is exactly the state type of the restricted arena to which this theorem is
applied. -/
theorem minUpperCertificate_of_bddAbove (G : Arena S A) (μ : ℝ)
    (τ : S → A) (hτ : MinValid G τ)
    (hb : ∀ s, BddAbove (pathValues (shiftArena (swapArena G) μ) τ s)) :
    MinUpperCertificate G μ (fun s => upperPotential (swapArena G) μ τ s)
      (minStrategy G τ hτ) := by
  constructor
  · intro s hs
    rw [minStrategy_choose_of_min G τ hτ hs]
    have h := upperPotential_edge (swapArena G) μ τ hb (show (swapArena G).valid s (τ s) from hτ s hs)
      (fun _ => rfl)
    simpa using h
  · intro s a hs ha
    have h := upperPotential_edge (swapArena G) μ τ hb
      (show (swapArena G).valid s a from ha) (by
        intro hmax
        rw [swapArena_owner_of_max G hs] at hmax
        cases hmax)
    simpa using h

end SafeAgents.Others.PathPotential

namespace SafeAgents.Others.PathPotential

open Finset Filter
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.PotentialMeanPayoff
open SafeAgents.Others.HistoryEnergy
open SafeAgents.Others.MemorylessProfileEnergy (MaxValid MinValid)

variable {S A : Type*}

/-- Negate every reward, leaving the game graph unchanged. -/
def negArena (G : Arena S A) : Arena S A where
  owner := G.owner
  valid := G.valid
  step := G.step
  reward s a := -G.reward s a
  exists_valid := G.exists_valid

@[simp] theorem negArena_owner (G : Arena S A) (s : S) :
    (negArena G).owner s = G.owner s := rfl

@[simp] theorem negArena_valid (G : Arena S A) (s : S) (a : A) :
    (negArena G).valid s a = G.valid s a := rfl

@[simp] theorem negArena_step (G : Arena S A) (s : S) (a : A) :
    (negArena G).step s a = G.step s a := rfl

@[simp] theorem negArena_reward (G : Arena S A) (s : S) (a : A) :
    (negArena G).reward s a = -G.reward s a := rfl

theorem pathWeight_negArena (G : Arena S A) (s : S) (l : List (S × A)) :
    pathWeight (negArena G) s l = -pathWeight G s l := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih =>
      rcases e with ⟨t, a⟩
      simp only [pathWeight_cons, negArena_reward, negArena_step, ih]
      ring

theorem validPath_negArena (G : Arena S A) (σ : S → A) {s : S} {l : List (S × A)} :
    ValidPath (negArena G) σ s l ↔ ValidPath G σ s l := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih =>
      rcases e with ⟨t, a⟩
      simp only [validPath_cons, negArena_valid, negArena_owner, negArena_step]
      rw [ih]

/-- Nonnegative reachable closed walks give a uniform lower bound for all
finite-path totals, hence boundedness below of their value set. -/
theorem bddBelow_pathValues_of_closedWalks [Fintype S] [Fintype A]
    (G : Arena S A) (σ : S → A)
    (hc : ∀ s, AllReachableClosedWalksNonNeg G σ s) :
    ∀ s, BddBelow (pathValues G σ s) := by
  intro s
  let B := totalAbsReward G
  refine ⟨-(Fintype.card S : ℝ) * B, ?_⟩
  intro x hx
  obtain ⟨l, hl, rfl⟩ := hx
  exact neg_card_mul_le_pathWeight G σ B (totalAbsReward_nonneg G)
    (abs_reward_le_totalAbsReward G) (hc s) hl

/-- Nonpositive reachable closed walks, expressed as nonnegative closed walks
after reward negation, give boundedness above of all finite-path totals. -/
theorem bddAbove_pathValues_of_closedWalks [Fintype S] [Fintype A]
    (G : Arena S A) (σ : S → A)
    (hc : ∀ s, AllReachableClosedWalksNonNeg (negArena G) σ s) :
    ∀ s, BddAbove (pathValues G σ s) := by
  intro s
  let B := totalAbsReward (negArena G)
  refine ⟨(Fintype.card S : ℝ) * B, ?_⟩
  intro x hx
  obtain ⟨l, hl, rfl⟩ := hx
  have hl' : ValidPath (negArena G) σ s l := (validPath_negArena G σ).mpr hl
  have h := neg_card_mul_le_pathWeight (negArena G) σ B
    (totalAbsReward_nonneg (negArena G))
    (abs_reward_le_totalAbsReward (negArena G)) (hc s) hl'
  rw [pathWeight_negArena] at h
  linarith

/-- If every reachable closed walk compatible with `σ` at Max states has
nonnegative `μ`-shifted weight, the infimum path potential is a Max lower
certificate.  The certificate holds on exactly the state type of `G`. -/
theorem maxLowerCertificate_of_closedWalks [Fintype S] [Fintype A]
    (G : Arena S A) (μ : ℝ) (σ : S → A) (hσ : MaxValid G σ)
    (hc : ∀ s, AllReachableClosedWalksNonNeg (shiftArena G μ) σ s) :
    MaxLowerCertificate G μ (lowerPotential G μ σ) (maxStrategy G σ hσ) :=
  maxLowerCertificate_of_bddBelow G μ σ hσ
    (bddBelow_pathValues_of_closedWalks (shiftArena G μ) σ hc)

/-- If every reachable closed walk compatible with `τ` at Min states has
nonpositive `μ`-shifted weight, the supremum path potential in the owner-swapped
arena is a Min upper certificate.  The certificate holds on exactly the state
type of `G`. -/
theorem minUpperCertificate_of_closedWalks [Fintype S] [Fintype A]
    (G : Arena S A) (μ : ℝ) (τ : S → A) (hτ : MinValid G τ)
    (hc : ∀ s, AllReachableClosedWalksNonNeg
      (negArena (shiftArena (swapArena G) μ)) τ s) :
    MinUpperCertificate G μ (fun s => upperPotential (swapArena G) μ τ s)
      (minStrategy G τ hτ) := by
  apply minUpperCertificate_of_bddAbove G μ τ hτ
  exact bddAbove_pathValues_of_closedWalks (shiftArena (swapArena G) μ) τ hc

/-- Matching closed-walk signs yield history-independent optimality through
the two potential certificates. -/
theorem meanPayoff_determinacy_of_closedWalks [Fintype S] [Fintype A]
    (G : Arena S A) (μ : ℝ) (σ τ : S → A)
    (hσ : MaxValid G σ) (hτ : MinValid G τ)
    (hcσ : ∀ s, AllReachableClosedWalksNonNeg (shiftArena G μ) σ s)
    (hcτ : ∀ s, AllReachableClosedWalksNonNeg
      (negArena (shiftArena (swapArena G) μ)) τ s) (s : S) :
    (∀ p : Play G s, FollowsMax G p (maxStrategy G σ hσ) →
      μ ≤ liminf (fun n => p.cesaro n) atTop) ∧
    (∀ p : Play G s, FollowsMin G p (minStrategy G τ hτ) →
      limsup (fun n => p.cesaro n) atTop ≤ μ) :=
  meanPayoff_determinacy_of_potentials
    (maxLowerCertificate_of_closedWalks G μ σ hσ hcσ)
    (minUpperCertificate_of_closedWalks G μ τ hτ hcτ) s

end SafeAgents.Others.PathPotential

namespace SafeAgents.Others.PathPotential

open Finset Filter
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.PotentialMeanPayoff
open SafeAgents.Others.HistoryEnergy
open SafeAgents.Others.MemorylessProfileEnergy (MaxValid MinValid)
open SafeAgents.Others.MemorylessMeanPayoff (maxMinValue)
open SafeAgents.Others.UniformCycleMean (AllCyclesMean)

variable {S A : Type*}

/-- Forget the fixed-strategy restriction and transport a finite path between
arenas with the same valid actions and transitions. -/
theorem uniformPath_of_validPath_congr (H G : Arena S A) (σ : S → A)
    (hvalid : ∀ s a, H.valid s a → G.valid s a)
    (hstep : ∀ s a, H.step s a = G.step s a)
    {s : S} {l : List (S × A)} (hl : ValidPath H σ s l) :
    SafeAgents.Others.UniformCycleMean.Path G s l := by
  induction l generalizing s with
  | nil => trivial
  | cons e l ih =>
      rcases e with ⟨t, a⟩
      rw [validPath_cons] at hl
      obtain ⟨rfl, ha, _hσ, hl⟩ := hl
      rw [SafeAgents.Others.UniformCycleMean.path_cons_iff]
      refine ⟨rfl, hvalid _ _ ha, ?_⟩
      simpa only [hstep] using ih hl

/-- On a valid path, the recursive path weight is the edge sum of any reward
function agreeing with the arena reward. -/
theorem pathWeight_eq_edgeSum_of_validPath (H : Arena S A) (w : S → A → ℝ)
    (hreward : ∀ s a, H.reward s a = w s a) {σ : S → A}
    {s : S} {l : List (S × A)} (hl : ValidPath H σ s l) :
    pathWeight H s l =
      SafeAgents.Others.UniformCycleMean.edgeSum (fun e => w e.1 e.2) l := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih =>
      rcases e with ⟨t, a⟩
      rw [validPath_cons] at hl
      obtain ⟨rfl, _ha, _hσ, hl⟩ := hl
      simp only [pathWeight_cons,
        SafeAgents.Others.UniformCycleMean.edgeSum_cons]
      rw [hreward, ih hl]

/-- A common mean on all simple cycles bounds every shifted fixed-Max path
below, uniformly in the start state and path. -/
theorem bddBelow_shiftPathValues_of_allCyclesMean [Fintype S] [Fintype A]
    (G : Arena S A) (μ : ℝ) (σ : S → A) (hcycles : AllCyclesMean G μ) :
    ∀ s, BddBelow (pathValues (shiftArena G μ) σ s) := by
  obtain ⟨C, hC⟩ := SafeAgents.Others.UniformCycleMean.exists_abs_shiftedEdgeSum_le
    G μ hcycles
  intro s
  refine ⟨-C, ?_⟩
  intro x hx
  obtain ⟨l, hl, rfl⟩ := hx
  have hp := uniformPath_of_validPath_congr (shiftArena G μ) G σ
    (fun _ _ ha => ha) (fun _ _ => rfl) hl
  have hw := pathWeight_eq_edgeSum_of_validPath (shiftArena G μ)
    (fun s a => G.reward s a - μ) (fun _ _ => rfl) hl
  rw [hw]
  exact (abs_le.mp (hC l hp)).1

/-- The same common-cycle-mean bound also bounds every shifted fixed-Min path
above, after exchanging the owners. -/
theorem bddAbove_shiftSwapPathValues_of_allCyclesMean [Fintype S] [Fintype A]
    (G : Arena S A) (μ : ℝ) (τ : S → A) (hcycles : AllCyclesMean G μ) :
    ∀ s, BddAbove (pathValues (shiftArena (swapArena G) μ) τ s) := by
  obtain ⟨C, hC⟩ := SafeAgents.Others.UniformCycleMean.exists_abs_shiftedEdgeSum_le
    G μ hcycles
  intro s
  refine ⟨C, ?_⟩
  intro x hx
  obtain ⟨l, hl, rfl⟩ := hx
  have hp := uniformPath_of_validPath_congr (shiftArena (swapArena G) μ) G τ
    (fun _ _ ha => ha) (fun _ _ => rfl) hl
  have hw := pathWeight_eq_edgeSum_of_validPath (shiftArena (swapArena G) μ)
    (fun s a => G.reward s a - μ) (fun _ _ => rfl) hl
  rw [hw]
  exact (abs_le.mp (hC l hp)).2

/-- On the exact domain where every state-simple cycle has mean `μ`, the
infimum shifted-path potential and any Max-valid `σ` form a lower certificate. -/
theorem maxLowerCertificate_of_allCyclesMean [Fintype S] [Fintype A]
    (G : Arena S A) (μ : ℝ) (σ : S → A) (hσ : MaxValid G σ)
    (hcycles : AllCyclesMean G μ) :
    MaxLowerCertificate G μ (lowerPotential G μ σ) (maxStrategy G σ hσ) :=
  maxLowerCertificate_of_bddBelow G μ σ hσ
    (bddBelow_shiftPathValues_of_allCyclesMean G μ σ hcycles)

/-- On the same explicit common-cycle-mean domain, the supremum shifted-path
potential in the owner-swapped arena and any Min-valid `τ` form an upper
certificate. -/
theorem minUpperCertificate_of_allCyclesMean [Fintype S] [Fintype A]
    (G : Arena S A) (μ : ℝ) (τ : S → A) (hτ : MinValid G τ)
    (hcycles : AllCyclesMean G μ) :
    MinUpperCertificate G μ (fun s => upperPotential (swapArena G) μ τ s)
      (minStrategy G τ hτ) :=
  minUpperCertificate_of_bddAbove G μ τ hτ
    (bddAbove_shiftSwapPathValues_of_allCyclesMean G μ τ hcycles)

/-- Potential determinacy on a common-cycle-mean domain, against arbitrary
history-dependent opposing plays. -/
theorem meanPayoff_determinacy_of_potentials_of_allCyclesMean
    [Fintype S] [Fintype A] (G : Arena S A) (μ : ℝ) (σ τ : S → A)
    (hσ : MaxValid G σ) (hτ : MinValid G τ) (hcycles : AllCyclesMean G μ)
    (s : S) :
    (∀ p : Play G s, FollowsMax G p (maxStrategy G σ hσ) →
      μ ≤ liminf (fun n => p.cesaro n) atTop) ∧
    (∀ p : Play G s, FollowsMin G p (minStrategy G τ hτ) →
      limsup (fun n => p.cesaro n) atTop ≤ μ) :=
  meanPayoff_determinacy_of_potentials
    (maxLowerCertificate_of_allCyclesMean G μ σ hσ hcycles)
    (minUpperCertificate_of_allCyclesMean G μ τ hτ hcycles) s

end SafeAgents.Others.PathPotential

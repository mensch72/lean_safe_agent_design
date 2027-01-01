import Mathlib
import Trial.AxiomPool.OthersPathPotential

/-!
# Cesàro and memoryless-profile algebra under reward negation

These lemmas are independent of the closed-walk optimality argument.  They
provide the analytical sign rules and the exact profile formulas needed when
an arena is negated, owner-swapped, or both.
-/

namespace SafeAgents.Others.CesaroDual

open Finset Filter
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.PotentialMeanPayoff
open SafeAgents.Others.MemorylessProfileEnergy
open SafeAgents.Others.MemorylessMeanPayoff
open SafeAgents.Others.PathPotential

variable {S A : Type*}

/-! ## Sign rules for bounded real sequences -/

/-- Negation exchanges liminf and limsup for a uniformly bounded sequence. -/
lemma liminf_neg_of_abs_le {u : ℕ → ℝ} {C : ℝ} (hC : ∀ n, |u n| ≤ C) :
    liminf (fun n => -u n) atTop = -limsup u atTop := by
  have hupper : IsBoundedUnder (fun x1 x2 : ℝ => x1 ≤ x2) atTop u :=
    isBoundedUnder_of ⟨C, fun n => (abs_le.mp (hC n)).2⟩
  have hcobdd : IsCoboundedUnder (fun x1 x2 : ℝ => x1 ≤ x2) atTop u :=
    isCoboundedUnder_le_of_le atTop (fun n => (abs_le.mp (hC n)).1)
  simpa only [zero_sub] using
    (liminf_const_sub (F := atTop) u 0 hupper hcobdd)

/-- Negation exchanges limsup and liminf for a uniformly bounded sequence. -/
lemma limsup_neg_of_abs_le {u : ℕ → ℝ} {C : ℝ} (hC : ∀ n, |u n| ≤ C) :
    limsup (fun n => -u n) atTop = -liminf u atTop := by
  have hcobdd : IsCoboundedUnder (fun x1 x2 : ℝ => x2 ≤ x1) atTop u :=
    isCoboundedUnder_ge_of_le atTop (fun n => (abs_le.mp (hC n)).2)
  have hlower : IsBoundedUnder (fun x1 x2 : ℝ => x2 ≤ x1) atTop u :=
    isBoundedUnder_of ⟨-C, fun n => (abs_le.mp (hC n)).1⟩
  simpa only [zero_sub] using
    (limsup_const_sub (F := atTop) u 0 hcobdd hlower)

/-! ## The same play in the reward-negated arena -/

/-- A valid play transported to `negArena G`, with unchanged states/actions. -/
def negPlay {G : Arena S A} {s : S} (p : Play G s) : Play (negArena G) s where
  state := p.state
  action := p.action
  state_zero := p.state_zero
  valid n := p.valid n
  state_succ n := p.state_succ n

@[simp] theorem negPlay_state {G : Arena S A} {s : S} (p : Play G s) (n : ℕ) :
    (negPlay p).state n = p.state n := rfl

@[simp] theorem negPlay_action {G : Arena S A} {s : S} (p : Play G s) (n : ℕ) :
    (negPlay p).action n = p.action n := rfl

@[simp] theorem negPlay_rewardAt {G : Arena S A} {s : S} (p : Play G s) (n : ℕ) :
    (negPlay p).rewardAt n = -p.rewardAt n := by
  rfl

@[simp] theorem negPlay_rewardSum {G : Arena S A} {s : S} (p : Play G s) (n : ℕ) :
    (negPlay p).rewardSum n = -p.rewardSum n := by
  simp [Play.rewardSum]

@[simp] theorem negPlay_cesaro {G : Arena S A} {s : S} (p : Play G s) (n : ℕ) :
    (negPlay p).cesaro n = -p.cesaro n := by
  rw [Play.cesaro, Play.cesaro, negPlay_rewardSum, neg_div]

/-- The liminf of a play in the negated arena is minus the original limsup. -/
lemma liminf_cesaro_negPlay [Fintype S] [Fintype A] (G : Arena S A) {s : S}
    (p : Play G s) :
    liminf (fun n => (negPlay p).cesaro n) atTop =
      -limsup (fun n => p.cesaro n) atTop := by
  obtain ⟨C, hC⟩ := exists_abs_cesaro_le G p
  simpa only [negPlay_cesaro] using
    (liminf_neg_of_abs_le (u := fun n => p.cesaro n) hC)

/-- The limsup of a play in the negated arena is minus the original liminf. -/
lemma limsup_cesaro_negPlay [Fintype S] [Fintype A] (G : Arena S A) {s : S}
    (p : Play G s) :
    limsup (fun n => (negPlay p).cesaro n) atTop =
      -liminf (fun n => p.cesaro n) atTop := by
  obtain ⟨C, hC⟩ := exists_abs_cesaro_le G p
  simpa only [negPlay_cesaro] using
    (limsup_neg_of_abs_le (u := fun n => p.cesaro n) hC)

/-! ## Memoryless profiles in the negated arena -/

@[simp] theorem action_negArena (G : Arena S A) (σ τ : S → A) (s : S) :
    action (negArena G) σ τ s = action G σ τ s := rfl

@[simp] theorem step_negArena (G : Arena S A) (σ τ : S → A) :
    step (negArena G) σ τ = step G σ τ := by
  funext s
  rfl

@[simp] theorem weight_negArena (G : Arena S A) (σ τ : S → A) (s : S) :
    weight (negArena G) σ τ s = -weight G σ τ s := rfl

/-- Reward negation negates every finite memoryless-profile Cesàro average. -/
theorem profileCesaro_negArena [Fintype S] [Fintype A]
    (G : Arena S A) (σ τ : S → A) (s : S) (n : ℕ) :
    profileCesaro (negArena G) σ τ s n = -profileCesaro G σ τ s n := by
  rw [profileCesaro_eq_sum (negArena G) σ τ s n,
    profileCesaro_eq_sum G σ τ s n]
  simp only [step_negArena, weight_negArena, Finset.sum_neg_distrib, neg_div]

/-- Reward negation negates the long-run memoryless-profile value. -/
theorem profileValue_negArena [Fintype S] [Fintype A]
    (G : Arena S A) (σ τ : S → A) (s : S) :
    profileValue (negArena G) σ τ s = -profileValue G σ τ s := by
  have hG := tendsto_profileCesaro G σ τ s
  have hneg : Tendsto (fun n => -profileCesaro G σ τ s n) atTop
      (𝓝 (-profileValue G σ τ s)) := by
    simpa using hG.neg
  have heq : (fun n => profileCesaro (negArena G) σ τ s n) =
      (fun n => -profileCesaro G σ τ s n) := by
    funext n
    exact profileCesaro_negArena G σ τ s n
  have hN : Tendsto (profileCesaro (negArena G) σ τ s) atTop
      (𝓝 (-profileValue G σ τ s)) := by
    change Tendsto (fun n => profileCesaro (negArena G) σ τ s n) atTop
      (𝓝 (-profileValue G σ τ s))
    rw [heq]
    exact hneg
  exact tendsto_nhds_unique (tendsto_profileCesaro (negArena G) σ τ s) hN

/-- Reward negation also negates the limsup form of the profile value. -/
theorem profileLimsup_negArena [Fintype S] [Fintype A]
    (G : Arena S A) (σ τ : S → A) (s : S) :
    profileLimsup (negArena G) σ τ s = -profileLimsup G σ τ s := by
  calc
    profileLimsup (negArena G) σ τ s = profileValue (negArena G) σ τ s :=
      (profileValue_eq_profileLimsup (negArena G) σ τ s).symm
    _ = -profileValue G σ τ s := profileValue_negArena G σ τ s
    _ = -profileLimsup G σ τ s := by rw [profileValue_eq_profileLimsup]

/-! ## Memoryless profiles in the owner-swapped arena -/

/-- Swapping owners exchanges the two components of a memoryless profile. -/
@[simp] theorem action_swapArena (G : Arena S A) (σ τ : S → A) (s : S) :
    action (swapArena G) τ σ s = action G σ τ s := by
  cases h : G.owner s <;> simp [action, swapArena, h]

@[simp] theorem step_swapArena (G : Arena S A) (σ τ : S → A) :
    step (swapArena G) τ σ = step G σ τ := by
  funext s
  simp [step]

@[simp] theorem weight_swapArena (G : Arena S A) (σ τ : S → A) (s : S) :
    weight (swapArena G) τ σ s = weight G σ τ s := by
  simp [weight]

/-- Owner swapping preserves profile Cesàro averages after exchanging components. -/
theorem profileCesaro_swapArena [Fintype S] [Fintype A]
    (G : Arena S A) (σ τ : S → A) (s : S) (n : ℕ) :
    profileCesaro (swapArena G) τ σ s n = profileCesaro G σ τ s n := by
  rw [profileCesaro_eq_sum (swapArena G) τ σ s n,
    profileCesaro_eq_sum G σ τ s n]
  simp only [step_swapArena, weight_swapArena]

/-- Owner swapping preserves the long-run profile value after exchanging components. -/
theorem profileValue_swapArena [Fintype S] [Fintype A]
    (G : Arena S A) (σ τ : S → A) (s : S) :
    profileValue (swapArena G) τ σ s = profileValue G σ τ s := by
  unfold profileValue
  apply Filter.liminf_congr
  exact Eventually.of_forall fun n => profileCesaro_swapArena G σ τ s n

/-- Owner swapping preserves the limsup profile value after exchanging components. -/
theorem profileLimsup_swapArena [Fintype S] [Fintype A]
    (G : Arena S A) (σ τ : S → A) (s : S) :
    profileLimsup (swapArena G) τ σ s = profileLimsup G σ τ s := by
  calc
    profileLimsup (swapArena G) τ σ s = profileValue (swapArena G) τ σ s :=
      (profileValue_eq_profileLimsup (swapArena G) τ σ s).symm
    _ = profileValue G σ τ s := profileValue_swapArena G σ τ s
    _ = profileLimsup G σ τ s := profileValue_eq_profileLimsup G σ τ s

/-! ## The composed negated and owner-swapped arena -/

/-- Finite profile averages in `swapArena (negArena G)` are the negatives of
the original averages, with the profile components exchanged. -/
theorem profileCesaro_swapNegArena [Fintype S] [Fintype A]
    (G : Arena S A) (σ τ : S → A) (s : S) (n : ℕ) :
    profileCesaro (swapArena (negArena G)) τ σ s n =
      -profileCesaro G σ τ s n := by
  rw [profileCesaro_swapArena, profileCesaro_negArena]

/-- The composed arena transformation negates profile values and exchanges
the two strategy components. -/
theorem profileValue_swapNegArena [Fintype S] [Fintype A]
    (G : Arena S A) (σ τ : S → A) (s : S) :
    profileValue (swapArena (negArena G)) τ σ s = -profileValue G σ τ s := by
  rw [profileValue_swapArena, profileValue_negArena]

/-- The composed arena transformation also negates limsup profile values. -/
theorem profileLimsup_swapNegArena [Fintype S] [Fintype A]
    (G : Arena S A) (σ τ : S → A) (s : S) :
    profileLimsup (swapArena (negArena G)) τ σ s = -profileLimsup G σ τ s := by
  rw [profileLimsup_swapArena, profileLimsup_negArena]

/-- In the composed arena, Max-valid functions are exactly the original
Min-valid functions. -/
theorem maxValid_swapNegArena_iff (G : Arena S A) (τ : S → A) :
    MaxValid (swapArena (negArena G)) τ ↔ MinValid G τ := by
  constructor
  · intro h s hs
    apply h s
    simp [swapArena, negArena, hs]
  · intro h s hs
    cases ho : G.owner s with
    | max => simp [swapArena, negArena, ho] at hs
    | min => exact h s ho

/-- In the composed arena, Min-valid functions are exactly the original
Max-valid functions. -/
theorem minValid_swapNegArena_iff (G : Arena S A) (σ : S → A) :
    MinValid (swapArena (negArena G)) σ ↔ MaxValid G σ := by
  constructor
  · intro h s hs
    apply h s
    simp [swapArena, negArena, hs]
  · intro h s hs
    cases ho : G.owner s with
    | max => exact h s ho
    | min => simp [swapArena, negArena, ho] at hs

end SafeAgents.Others.CesaroDual

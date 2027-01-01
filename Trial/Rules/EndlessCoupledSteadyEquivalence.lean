import Trial.Rules.EndlessSelfReferentialMoveLaws

/-!
# Exact reduction between steady and coupled uniqueness

The change of variables `W = lowValues η L` is a bijection on the closed set when `η ≠ 0`.
Off the closed set an arbitrary steady value function need not be positive, so the reverse
construction first replaces it by `1` there.  The specification theorem below records that this
normalization does not change the values on the closed set.  Consequently uniqueness of the
whole coupled system on `F` is equivalent to uniqueness of the whole steady system on `F`,
without any contraction, soundness, or time-running hypothesis.
-/

namespace SafeAgents.OpenHier.CoupledSteadyEquivalence

open Hierarchy Constrained
open SafeAgents.WholeLow
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.SelfReferentialMoveLaws

variable {H A Ar ι : Type} {St : ι → Type}
variable [Fintype H]
variable {N : OpenHier H A Ar ι St} {F : Finset (Sit ι St)}

/-- All steady competitors have the reference policy at move situations in `F`. -/
def SteadyPolicyUniqueOn (N : OpenHier H A Ar ι St) (F : Finset (Sit ι St))
    (p : Sit ι St → Ar → ℝ) : Prop :=
  ∀ p' V' W', N.Steady F p' V' W' →
    ∀ s ∈ F, N.Moves s → ∀ a, p' s a = p s a

/-- All coupled competitors have the reference policy at move situations in `F`. -/
def CoupledPolicyUniqueOn (N : OpenHier H A Ar ι St) (F : Finset (Sit ι St))
    (p : Sit ι St → Ar → ℝ) : Prop :=
  ∀ p' V' L', Coupled N F p' V' L' →
    ∀ s ∈ F, N.Moves s → ∀ a, p' s a = p s a

/-- Any two steady solutions agree in policy, counts, and values on `F`. -/
def SteadyUniqueOn (N : OpenHier H A Ar ι St) (F : Finset (Sit ι St)) : Prop :=
  ∀ p V W p' V' W', N.Steady F p V W → N.Steady F p' V' W' →
    (∀ s ∈ F, N.Moves s → ∀ a, p s a = p' s a) ∧
    (∀ g, ∀ s ∈ F, V g s = V' g s) ∧
    (∀ s ∈ F, W s = W' s)

/-- Any two coupled solutions agree in policy, counts, and levels on `F`. -/
def CoupledUniqueOn (N : OpenHier H A Ar ι St) (F : Finset (Sit ι St)) : Prop :=
  ∀ p V L p' V' L', Coupled N F p V L → Coupled N F p' V' L' →
    (∀ s ∈ F, N.Moves s → ∀ a, p s a = p' s a) ∧
    (∀ g, ∀ s ∈ F, V g s = V' g s) ∧
    (∀ s ∈ F, L s = L' s)

/-- The steady-to-coupled construction with its value specification on `F`.

Unlike `exists_coupled_of_steady`, this theorem exposes the relation between the resulting
levels and the *original* steady values.  This is what is needed for the reverse uniqueness
reduction: the existential theorem alone does not specify its witness. -/
theorem exists_coupled_of_steady_with_lowValues (hF : N.StaysIn F) (hη : N.par.η ≠ 0)
    {p : Sit ι St → Ar → ℝ} {V : H → Sit ι St → ℝ} {W : Sit ι St → ℝ}
    (h : N.Steady F p V W) :
    ∃ L, Coupled N F p V L ∧ ∀ s ∈ F, lowValues N.par.η L s = W s := by
  classical
  let W' : Sit ι St → ℝ := fun s => if s ∈ F then W s else 1
  have hWW' : ∀ s ∈ F, W s = W' s := by
    intro s hs
    simp [W', hs]
  have hpos : ∀ s, 0 < W' s := by
    intro s
    by_cases hs : s ∈ F
    · simpa [W', hs] using h.lows.pos s hs
    · simp [W', hs]
  have hs' : N.Steady F p V W' := steady_congr hF hWW' h
  let L : Sit ι St → ℝ := levelValues N.par.η W'
  have hlow : lowValues N.par.η L = W' := by
    funext s
    exact lowOf_levelL hη (hpos s)
  refine ⟨L, coupled_of_steady_of_global_pos hη hpos hs', ?_⟩
  intro s hs
  rw [hlow]
  simp [W', hs]

/-- **Policy uniqueness is exactly preserved by the coupled change of variables.**

The reference policy need not itself have a solution; in that case both sides can be vacuous.
Only closedness of `F` and invertibility of the level/count change of variables are needed. -/
theorem coupledPolicyUniqueOn_iff_steadyPolicyUniqueOn (hF : N.StaysIn F)
    (hη : N.par.η ≠ 0) (p : Sit ι St → Ar → ℝ) :
    CoupledPolicyUniqueOn N F p ↔ SteadyPolicyUniqueOn N F p := by
  constructor
  · intro h p' V' W' hs
    obtain ⟨L, hL⟩ := exists_coupled_of_steady hF hη hs
    exact h p' V' L hL
  · intro h p' V' L' hc
    exact h p' V' (lowValues N.par.η L') (steady_of_coupled hc)

/-- **Whole-solution uniqueness on `F` is equivalent before and after the change of variables.**

No uniqueness theorem for counts or levels is assumed here: those equalities are part of both
sides.  In particular, this is a reduction of the fixed-point systems themselves, rather than
another sufficient condition based on steady policy uniqueness. -/
theorem coupledUniqueOn_iff_steadyUniqueOn (hF : N.StaysIn F) (hη : N.par.η ≠ 0) :
    CoupledUniqueOn N F ↔ SteadyUniqueOn N F := by
  constructor
  · intro h p V W p' V' W' hs hs'
    obtain ⟨L, hL, hlow⟩ := exists_coupled_of_steady_with_lowValues hF hη hs
    obtain ⟨L', hL', hlow'⟩ := exists_coupled_of_steady_with_lowValues hF hη hs'
    obtain ⟨hp, hV, hlevels⟩ := h p V L p' V' L' hL hL'
    refine ⟨hp, hV, ?_⟩
    intro s hsF
    rw [← hlow s hsF, ← hlow' s hsF]
    simp only [lowValues, hlevels s hsF]
  · intro h p V L p' V' L' hc hc'
    obtain ⟨hp, hV, hW⟩ := h p V (lowValues N.par.η L) p' V' (lowValues N.par.η L')
      (steady_of_coupled hc) (steady_of_coupled hc')
    refine ⟨hp, hV, ?_⟩
    intro s hsF
    apply lowOf_inj hη
    simpa only [lowValues] using hW s hsF

end SafeAgents.OpenHier.CoupledSteadyEquivalence

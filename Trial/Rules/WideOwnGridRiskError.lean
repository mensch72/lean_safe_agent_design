import Responsibility.ListMinMax

/-!
# Finite-grid risk readings and their error

A risk reading takes a supremum over all fixed ways in which the people may answer a play.
For a given finite grid of response functions it is natural to replace that supremum by the
maximum over the grid.  This file isolates the real-analysis content of the resulting
discretization error:

* `gridRisk`, `fullRisk`: the maximum over a finite grid and the supremum over all responses;
* `gridRisk_le_fullRisk`: a grid can only underestimate the full reading;
* `fullRisk_le_gridRisk_add`: if every response is approximated from below within `ε` by a grid
  response, the full reading is at most the grid reading plus `ε`;
* `fullRisk_sub_gridRisk_le_of_lipschitz`: the same with a Lipschitz modulus;
* `riskNegligence`, and `negligence_error_le`: subtracting the least risk over the actions is
  stable under this one-sided error.
-/

namespace SafeAgents.WideProposal

open Responsibility (lmin lmax lmin_le le_lmin exists_lmin_eq lmax_le le_lmax lmin_nonneg)

variable {X K I Ar : Type*}

/-- A fixed way in which the people answer, one choice at each state. -/
abbrev Response (X K : Type*) := X → K

/-- **The risk reading on a finite grid of responses**: the greatest payoff among the responses
of the grid.  On an empty grid this is `0`, as for `lmax`. -/
noncomputable def gridRisk [Fintype I] (f : (X → K) → ℝ) (κ : I → X → K) : ℝ :=
  lmax (fun i => f (κ i)) Finset.univ.toList

/-- **The full risk reading**: the supremum of the payoff over all fixed responses. -/
noncomputable def fullRisk (f : (X → K) → ℝ) : ℝ := sSup (Set.range f)

/-- A grid reading never exceeds the full supremum. -/
theorem gridRisk_le_fullRisk [Fintype I] [Nonempty I] {f : (X → K) → ℝ}
    (hb : BddAbove (Set.range f)) (κ : I → X → K) :
    gridRisk f κ ≤ fullRisk f := by
  classical
  unfold gridRisk fullRisk
  have hne : (Finset.univ : Finset I).toList ≠ [] :=
    List.ne_nil_of_mem (Finset.mem_toList.2 (Finset.mem_univ (Classical.arbitrary I)))
  exact lmax_le (fun i => f (κ i)) hne fun i _ =>
    le_csSup hb (Set.mem_range_self (κ i))

/-- **The one-sided grid error.**  If every fixed response has a response in the grid whose
payoff is at least its own less `ε`, then the full risk is at most the grid risk plus `ε`. -/
theorem fullRisk_le_gridRisk_add [Fintype I] [Nonempty I] {f : (X → K) → ℝ}
    (hne : (Set.range f).Nonempty) (hb : BddAbove (Set.range f)) (κ : I → X → K)
    {ε : ℝ} (hnet : ∀ ρ : X → K, ∃ i : I, f ρ ≤ f (κ i) + ε) :
    fullRisk f ≤ gridRisk f κ + ε := by
  classical
  unfold fullRisk
  refine csSup_le hne ?_
  rintro _ ⟨ρ, rfl⟩
  obtain ⟨i, hi⟩ := hnet ρ
  have hle : f (κ i) ≤ gridRisk f κ := by
    unfold gridRisk
    exact le_lmax (fun j => f (κ j))
      (Finset.mem_toList.2 (Finset.mem_univ i))
  linarith

/-- The subtraction form of the grid error: the full reading exceeds the grid reading by at most
`ε`. -/
theorem fullRisk_sub_gridRisk_le [Fintype I] [Nonempty I] {f : (X → K) → ℝ}
    (hne : (Set.range f).Nonempty) (hb : BddAbove (Set.range f)) (κ : I → X → K)
    {ε : ℝ} (hnet : ∀ ρ : X → K, ∃ i : I, f ρ ≤ f (κ i) + ε) :
    fullRisk f - gridRisk f κ ≤ ε := by
  have h1 := gridRisk_le_fullRisk (f := f) hb κ
  have h2 := fullRisk_le_gridRisk_add (f := f) hne hb κ hnet
  linarith

/-- The absolute error form of the grid error. -/
theorem abs_fullRisk_sub_gridRisk_le [Fintype I] [Nonempty I] {f : (X → K) → ℝ}
    (hne : (Set.range f).Nonempty) (hb : BddAbove (Set.range f)) (κ : I → X → K)
    {ε : ℝ} (hnet : ∀ ρ : X → K, ∃ i : I, f ρ ≤ f (κ i) + ε) :
    |fullRisk f - gridRisk f κ| ≤ ε := by
  have h0 := gridRisk_le_fullRisk (f := f) hb κ
  have h1 := fullRisk_sub_gridRisk_le (f := f) hne hb κ hnet
  rw [abs_of_nonneg (sub_nonneg.2 h0)]
  exact h1

/-- **A modulus-of-continuity form of the grid error.**  If the payoff is `L`-Lipschitz for a
distance `d` on responses, and every response lies within `δ` of a grid response, then the full
risk exceeds the grid risk by at most `L · δ`. -/
theorem fullRisk_sub_gridRisk_le_of_lipschitz [Fintype I] [Nonempty I]
    {f : (X → K) → ℝ} (hne : (Set.range f).Nonempty) (hb : BddAbove (Set.range f))
    (κ : I → X → K) {d : (X → K) → (X → K) → ℝ} {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (hlip : ∀ ρ σ, |f ρ - f σ| ≤ L * d ρ σ)
    (hnet : ∀ ρ : X → K, ∃ i : I, d ρ (κ i) ≤ δ) :
    fullRisk f - gridRisk f κ ≤ L * δ := by
  refine fullRisk_sub_gridRisk_le (f := f) hne hb κ ?_
  intro ρ
  obtain ⟨i, hi⟩ := hnet ρ
  have h1 : f ρ - f (κ i) ≤ |f ρ - f (κ i)| := le_abs_self _
  have h2 := hlip ρ (κ i)
  have h3 : L * d ρ (κ i) ≤ L * δ := mul_le_mul_of_nonneg_left hi hL
  exact ⟨i, by linarith⟩

/-! ## Negligence on a grid -/

/-- **Negligence from a risk function**: the risk of an action less the least risk of an action at
the state.  This is the formula of `Proposal.harmNegligence`, with the risk function left
abstract. -/
noncomputable def riskNegligence [Fintype Ar] (R : Ar → ℝ) (a : Ar) : ℝ :=
  R a - lmin R Finset.univ.toList

/-- The full risk reading of each robot action. -/
noncomputable def actionRisk (f : Ar → (X → K) → ℝ) (a : Ar) : ℝ :=
  fullRisk (f a)

/-- The grid risk reading of each robot action. -/
noncomputable def actionGridRisk [Fintype I] (f : Ar → (X → K) → ℝ)
    (κ : I → X → K) (a : Ar) : ℝ :=
  gridRisk (f a) κ

/-- The full negligence of each robot action. -/
noncomputable def fullNegligence [Fintype Ar] (f : Ar → (X → K) → ℝ) (a : Ar) : ℝ :=
  riskNegligence (actionRisk f) a

/-- The grid negligence of each robot action. -/
noncomputable def gridNegligence [Fintype I] [Fintype Ar] (f : Ar → (X → K) → ℝ)
    (κ : I → X → K) (a : Ar) : ℝ :=
  riskNegligence (actionGridRisk f κ) a

/-- Every negligence is at most its risk, whenever all risks are nonnegative. -/
theorem riskNegligence_le_risk [Fintype Ar] [Nonempty Ar] {R : Ar → ℝ}
    (hR : ∀ a, 0 ≤ R a) (a : Ar) : riskNegligence R a ≤ R a := by
  classical
  unfold riskNegligence
  have hne : (Finset.univ : Finset Ar).toList ≠ [] :=
    List.ne_nil_of_mem (Finset.mem_toList.2 (Finset.mem_univ (Classical.arbitrary Ar)))
  apply sub_le_self
  exact lmin_nonneg R hne fun b _ => hR b

/-- Under the one-sided grid error, the least risk over the actions is likewise underestimated
by at most `ε`. -/
theorem lmin_actionRisk_sub_lmin_actionGridRisk_le [Fintype I] [Nonempty I] [Fintype Ar]
    [Nonempty Ar] {f : Ar → (X → K) → ℝ} (κ : I → X → K) {ε : ℝ}
    (hgrid : ∀ a, actionGridRisk f κ a ≤ actionRisk f a)
    (hfull : ∀ a, actionRisk f a ≤ actionGridRisk f κ a + ε) :
    lmin (actionRisk f) Finset.univ.toList -
        lmin (actionGridRisk f κ) Finset.univ.toList ≤ ε := by
  classical
  have hne : (Finset.univ : Finset Ar).toList ≠ [] :=
    List.ne_nil_of_mem (Finset.mem_toList.2 (Finset.mem_univ (Classical.arbitrary Ar)))
  obtain ⟨a₀, ha₀, hmin₀⟩ := exists_lmin_eq (actionGridRisk f κ) hne
  have h1 : lmin (actionRisk f) Finset.univ.toList ≤ actionRisk f a₀ :=
    lmin_le (actionRisk f) ha₀
  have h2 := hfull a₀
  have h3 : lmin (actionGridRisk f κ) Finset.univ.toList = actionGridRisk f κ a₀ := hmin₀
  linarith

/-- The least grid risk never exceeds the least full risk. -/
theorem lmin_actionGridRisk_le_lmin_actionRisk [Fintype I] [Nonempty I] [Fintype Ar]
    [Nonempty Ar] {f : Ar → (X → K) → ℝ} (κ : I → X → K)
    (hgrid : ∀ a, actionGridRisk f κ a ≤ actionRisk f a) :
    lmin (actionGridRisk f κ) Finset.univ.toList ≤ lmin (actionRisk f) Finset.univ.toList := by
  classical
  have hne : (Finset.univ : Finset Ar).toList ≠ [] :=
    List.ne_nil_of_mem (Finset.mem_toList.2 (Finset.mem_univ (Classical.arbitrary Ar)))
  obtain ⟨a₀, ha₀, hmin₀⟩ := exists_lmin_eq (actionRisk f) hne
  have h1 : lmin (actionGridRisk f κ) Finset.univ.toList ≤ actionGridRisk f κ a₀ :=
    lmin_le (actionGridRisk f κ) ha₀
  have h2 := hgrid a₀
  have h3 : lmin (actionRisk f) Finset.univ.toList = actionRisk f a₀ := hmin₀
  linarith

/-- **The negligence error bound.**  If the grid underestimates each risk by at most `ε`, then
the negligence computed from the grid differs from the full negligence by at most `ε` in absolute
value. -/
theorem abs_negligence_sub_grid_le [Fintype I] [Nonempty I] [Fintype Ar] [Nonempty Ar]
    {f : Ar → (X → K) → ℝ} (κ : I → X → K) {ε : ℝ}
    (hgrid : ∀ a, actionGridRisk f κ a ≤ actionRisk f a)
    (hfull : ∀ a, actionRisk f a ≤ actionGridRisk f κ a + ε) (a : Ar) :
    |fullNegligence f a - gridNegligence f κ a| ≤ ε := by
  unfold fullNegligence gridNegligence riskNegligence
  have hm1 := lmin_actionGridRisk_le_lmin_actionRisk (f := f) κ hgrid
  have hm2 := lmin_actionRisk_sub_lmin_actionGridRisk_le (f := f) κ hgrid hfull
  rw [abs_le]
  constructor <;> linarith [hgrid a, hfull a]

end SafeAgents.WideProposal

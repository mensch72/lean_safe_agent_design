import Trial.Rules.WideOwnPathReadings
import Trial.Rules.WideOwnRiskGrid

/-!
# Grid errors for the continuum path readings

This file extends the Lipschitz grid estimates in `WideOwnRiskGrid` in two ways.  First, a
monotone modulus of continuity gives the error `ω δ`, without requiring a linear modulus.
Second, negligence has a sharper two-sided estimate: its full-minus-grid error is the risk error
at the chosen action minus the error of the menu minimum.  Both terms are nonnegative, so their
maximum bounds the absolute negligence error.  In particular, an action-dependent error bound
only needs the errors at the chosen action and at a grid-minimizing action.

The final theorems instantiate these estimates to `OwnPathReadings.responseRise`, hence to the
continuum readings `harmRiskAfter`, `leastRisk` and `harmNegligence`.
-/

namespace SafeAgents.WideProposal.OwnPathGridError

open MeasureTheory Set
open Responsibility (lmin lmin_le)
open SafeAgents.WideProposal.RiskGrid
open SafeAgents.WideProposal.OwnPathReadings
open scoped NNReal

/-! ## A general modulus of continuity -/

section Generic

variable {ι Ar : Type*}

/-- A dense finite grid approximates a response supremum with error given by any monotone
modulus of continuity.  No linearity or nonnegativity assumption on `ω` is needed. -/
theorem responseRisk_le_gridRisk_add_of_modulus [PseudoMetricSpace ι]
    {f : ι → ℝ} {Answers : Set ι} {g : Finset ι} {ω : ℝ → ℝ} {δ : ℝ}
    (hAnswers : Answers.Nonempty) (hg : g.Nonempty)
    (hdense : ∀ x ∈ Answers, ∃ y ∈ g, dist x y ≤ δ) (hω : Monotone ω)
    (hmod : ∀ x y, |f x - f y| ≤ ω (dist x y)) :
    responseRisk f Answers ≤ gridRisk f g hg + ω δ := by
  apply csSup_le (hAnswers.image f)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := hdense x hx
  have h₁ : f x - f y ≤ ω (dist x y) := (le_abs_self _).trans (hmod x y)
  have h₂ : ω (dist x y) ≤ ω δ := hω hxy
  have h₃ : f y ≤ gridRisk f g hg := Finset.le_sup' f hy
  linarith

/-- The one-sided grid error for a general monotone modulus of continuity. -/
theorem responseRisk_gridRisk_error_of_modulus [PseudoMetricSpace ι]
    {f : ι → ℝ} {Answers : Set ι} {g : Finset ι} {ω : ℝ → ℝ} {δ : ℝ}
    (hAnswers : Answers.Nonempty) (hg : g.Nonempty) (hsub : (g : Set ι) ⊆ Answers)
    (hbound : BddAbove (f '' Answers))
    (hdense : ∀ x ∈ Answers, ∃ y ∈ g, dist x y ≤ δ) (hω : Monotone ω)
    (hmod : ∀ x y, |f x - f y| ≤ ω (dist x y)) :
    0 ≤ responseRisk f Answers - gridRisk f g hg ∧
      responseRisk f Answers - gridRisk f g hg ≤ ω δ := by
  constructor
  · exact sub_nonneg.2 (gridRisk_le_responseRisk hsub hg hbound)
  · have h := responseRisk_le_gridRisk_add_of_modulus hAnswers hg hdense hω hmod
    linarith

/-- Absolute grid error for a general monotone modulus of continuity. -/
theorem abs_responseRisk_sub_gridRisk_le_of_modulus [PseudoMetricSpace ι]
    {f : ι → ℝ} {Answers : Set ι} {g : Finset ι} {ω : ℝ → ℝ} {δ : ℝ}
    (hAnswers : Answers.Nonempty) (hg : g.Nonempty) (hsub : (g : Set ι) ⊆ Answers)
    (hbound : BddAbove (f '' Answers))
    (hdense : ∀ x ∈ Answers, ∃ y ∈ g, dist x y ≤ δ) (hω : Monotone ω)
    (hmod : ∀ x y, |f x - f y| ≤ ω (dist x y)) :
    |responseRisk f Answers - gridRisk f g hg| ≤ ω δ := by
  have hlower : gridRisk f g hg ≤ responseRisk f Answers :=
    gridRisk_le_responseRisk hsub hg hbound
  rw [abs_of_nonneg (sub_nonneg.2 hlower)]
  have h := responseRisk_le_gridRisk_add_of_modulus hAnswers hg hdense hω hmod
  linarith

/-! ## The sharp negligence error identity -/

/-- Full-minus-grid negligence is the risk error at the action minus the menu-minimum error. -/
theorem negligence_sub_gridNegligence_eq {R G : Ar → ℝ} {menu : List Ar} (a : Ar) :
    negligence R menu a - negligence G menu a =
      (R a - G a) - (lmin R menu - lmin G menu) := by
  unfold negligence
  ring

/-- The sharp two-sided negligence estimate.  Both errors on the right are nonnegative whenever
the grid is below the full reading on the menu. -/
theorem negligence_sub_gridNegligence_bounds {R G : Ar → ℝ} {menu : List Ar} {a : Ar}
    (ha : a ∈ menu) (hlower : ∀ b ∈ menu, G b ≤ R b) :
    -(lmin R menu - lmin G menu) ≤ negligence R menu a - negligence G menu a ∧
      negligence R menu a - negligence G menu a ≤ R a - G a := by
  have hmenu : menu ≠ [] := List.ne_nil_of_mem ha
  have haction : 0 ≤ R a - G a := sub_nonneg.2 (hlower a ha)
  have hmin : 0 ≤ lmin R menu - lmin G menu :=
    sub_nonneg.2 (lmin_grid_le_lmin hmenu hlower)
  rw [negligence_sub_gridNegligence_eq]
  constructor <;> linarith

/-- The absolute negligence error is at most the larger of the action-risk error and the
menu-minimum error.  This is sharper than replacing both by a common menu-wide bound. -/
theorem abs_negligence_sub_gridNegligence_le_max {R G : Ar → ℝ} {menu : List Ar} {a : Ar}
    (ha : a ∈ menu) (hlower : ∀ b ∈ menu, G b ≤ R b) :
    |negligence R menu a - negligence G menu a| ≤
      max (R a - G a) (lmin R menu - lmin G menu) := by
  have h := negligence_sub_gridNegligence_bounds ha hlower
  rw [abs_le]
  constructor
  · linarith [le_max_right (R a - G a) (lmin R menu - lmin G menu)]
  · linarith [le_max_left (R a - G a) (lmin R menu - lmin G menu)]

/-- With action-dependent risk errors, only the chosen action and a grid-minimizing action are
needed to bound the absolute negligence error. -/
theorem abs_negligence_grid_error_of_actionErrors {R G E : Ar → ℝ} {menu : List Ar}
    {a m : Ar} (ha : a ∈ menu) (hm : m ∈ menu) (hmin : lmin G menu = G m)
    (hlower : ∀ b ∈ menu, G b ≤ R b) (hupper : ∀ b ∈ menu, R b ≤ G b + E b) :
    |negligence R menu a - negligence G menu a| ≤ max (E a) (E m) := by
  have hsharp := abs_negligence_sub_gridNegligence_le_max ha hlower
  have haE : R a - G a ≤ E a := by
    have h := hupper a ha
    linarith
  have hmE : lmin R menu - lmin G menu ≤ E m := by
    have hle := lmin_le R hm
    have hup := hupper m hm
    rw [hmin]
    linarith
  exact hsharp.trans (max_le_max haE hmE)

/-- Negligence on a finite robot menu has the same general-modulus grid error as risk. -/
theorem actionNegligence_grid_error_of_modulus [PseudoMetricSpace ι]
    {f : ι → Ar → ℝ} {Answers : Set ι} {g : Finset ι} {menu : List Ar}
    {ω : ℝ → ℝ} {δ : ℝ} (hAnswers : Answers.Nonempty) (hg : g.Nonempty)
    (hsub : (g : Set ι) ⊆ Answers)
    (hdense : ∀ x ∈ Answers, ∃ y ∈ g, dist x y ≤ δ) (hω : Monotone ω)
    (hmod : ∀ a ∈ menu, ∀ x y, |f x a - f y a| ≤ ω (dist x y))
    (hbound : ∀ a ∈ menu, BddAbove ((fun x => f x a) '' Answers))
    (hmenu : menu ≠ []) {a : Ar} (ha : a ∈ menu) :
    |actionNegligence f Answers menu a - actionGridNegligence f g hg menu a| ≤ ω δ := by
  apply negligence_grid_error hmenu ha
  · intro b hb
    exact gridRisk_le_responseRisk hsub hg (hbound b hb)
  · intro b hb
    exact responseRisk_le_gridRisk_add_of_modulus hAnswers hg hdense hω (hmod b hb)

end Generic

/-! ## The continuum path readings -/

section Path

variable {H A Ar J S Y Θ Γ B C K : Type} [MeasurableSpace Y]

/-- The maximum known-response rise on a finite grid, for the continuum path recursion. -/
noncomputable def pathGridRisk [Fintype Ar]
    (D : WideProposal H A Ar J S Y Θ Γ B C K) (g : Finset (S → Ar → K)) (hg : g.Nonempty)
    (x : S) (b : Ar) : ℝ :=
  SafeAgents.WideProposal.RiskGrid.gridRisk (fun k => responseRise D k x b) g hg

/-- Negligence computed from the finite-grid continuum path risks. -/
noncomputable def pathGridNegligence [Fintype Ar]
    (D : WideProposal H A Ar J S Y Θ Γ B C K) (g : Finset (S → Ar → K)) (hg : g.Nonempty)
    (x : S) (b : Ar) : ℝ :=
  pathGridRisk D g hg x b - lmin (pathGridRisk D g hg x) Finset.univ.toList

/-- General-modulus grid error for the continuum path risk `harmRiskAfter`. -/
theorem pathRisk_gridRisk_error_of_modulus [Fintype Ar] [PseudoMetricSpace (S → Ar → K)]
    (D : WideProposal H A Ar J S Y Θ Γ B C K) {R : Set (S → Ar → K)}
    {g : Finset (S → Ar → K)} {ω : ℝ → ℝ} {δ : ℝ} {x : S} {b : Ar}
    (hR : R.Nonempty) (hg : g.Nonempty) (hsub : (g : Set (S → Ar → K)) ⊆ R)
    (hbound : BddAbove ((fun k => responseRise D k x b) '' R))
    (hdense : ∀ k ∈ R, ∃ q ∈ g, dist k q ≤ δ) (hω : Monotone ω)
    (hmod : ∀ k q, |responseRise D k x b - responseRise D q x b| ≤ ω (dist k q)) :
    0 ≤ SafeAgents.WideProposal.OwnPathReadings.harmRiskAfter D R x b - pathGridRisk D g hg x b ∧
      SafeAgents.WideProposal.OwnPathReadings.harmRiskAfter D R x b - pathGridRisk D g hg x b ≤ ω δ := by
  exact responseRisk_gridRisk_error_of_modulus hR hg hsub hbound hdense hω hmod

/-- General-modulus grid error for continuum path negligence. -/
theorem pathNegligence_grid_error_of_modulus [Fintype Ar] [PseudoMetricSpace (S → Ar → K)]
    (D : WideProposal H A Ar J S Y Θ Γ B C K) {R : Set (S → Ar → K)}
    {g : Finset (S → Ar → K)} {ω : ℝ → ℝ} {δ : ℝ} {x : S}
    (hR : R.Nonempty) (hg : g.Nonempty) (hsub : (g : Set (S → Ar → K)) ⊆ R)
    (hdense : ∀ k ∈ R, ∃ q ∈ g, dist k q ≤ δ) (hω : Monotone ω)
    (hmod : ∀ b k q, |responseRise D k x b - responseRise D q x b| ≤ ω (dist k q))
    (hbound : ∀ b, BddAbove ((fun k => responseRise D k x b) '' R)) (b : Ar) :
    |SafeAgents.WideProposal.OwnPathReadings.harmNegligence D R x b - pathGridNegligence D g hg x b| ≤ ω δ := by
  have hmenu : (Finset.univ : Finset Ar).toList ≠ [] :=
    List.ne_nil_of_mem (Finset.mem_toList.2 (Finset.mem_univ b))
  exact actionNegligence_grid_error_of_modulus
    (f := fun k : S → Ar → K => fun b : Ar => responseRise D k x b)
    hR hg hsub hdense hω (fun b _ => hmod b) (fun b _ => hbound b) hmenu
    (Finset.mem_toList.2 (Finset.mem_univ b))

/-- The usual Lipschitz special case for continuum path risk, with error `(L : ℝ) * δ`. -/
theorem pathRisk_gridRisk_error_of_lipschitz [Fintype Ar] [PseudoMetricSpace (S → Ar → K)]
    (D : WideProposal H A Ar J S Y Θ Γ B C K) {R : Set (S → Ar → K)}
    {g : Finset (S → Ar → K)} {L : ℝ≥0} {δ : ℝ} {x : S} {b : Ar}
    (hR : R.Nonempty) (hg : g.Nonempty) (hsub : (g : Set (S → Ar → K)) ⊆ R)
    (hbound : BddAbove ((fun k => responseRise D k x b) '' R))
    (hdense : ∀ k ∈ R, ∃ q ∈ g, dist k q ≤ δ)
    (hLip : LipschitzWith L (fun k => responseRise D k x b)) :
    0 ≤ SafeAgents.WideProposal.OwnPathReadings.harmRiskAfter D R x b -
        pathGridRisk D g hg x b ∧
      SafeAgents.WideProposal.OwnPathReadings.harmRiskAfter D R x b -
        pathGridRisk D g hg x b ≤ (L : ℝ) * δ := by
  have hω : Monotone (fun t : ℝ => (L : ℝ) * t) := by
    intro a c hac
    exact mul_le_mul_of_nonneg_left hac L.coe_nonneg
  have hmod : ∀ k q, |responseRise D k x b - responseRise D q x b| ≤
      (L : ℝ) * dist k q := by
    intro k q
    rw [← Real.dist_eq]
    exact hLip.dist_le_mul k q
  exact pathRisk_gridRisk_error_of_modulus D hR hg hsub hbound hdense hω hmod

/-- The usual Lipschitz special case for continuum path negligence, with error `(L : ℝ) * δ`. -/
theorem pathNegligence_grid_error_of_lipschitz [Fintype Ar] [PseudoMetricSpace (S → Ar → K)]
    (D : WideProposal H A Ar J S Y Θ Γ B C K) {R : Set (S → Ar → K)}
    {g : Finset (S → Ar → K)} {L : ℝ≥0} {δ : ℝ} {x : S}
    (hR : R.Nonempty) (hg : g.Nonempty) (hsub : (g : Set (S → Ar → K)) ⊆ R)
    (hdense : ∀ k ∈ R, ∃ q ∈ g, dist k q ≤ δ)
    (hLip : ∀ b, LipschitzWith L (fun k => responseRise D k x b))
    (hbound : ∀ b, BddAbove ((fun k => responseRise D k x b) '' R)) (b : Ar) :
    |SafeAgents.WideProposal.OwnPathReadings.harmNegligence D R x b -
      pathGridNegligence D g hg x b| ≤ (L : ℝ) * δ := by
  have hω : Monotone (fun t : ℝ => (L : ℝ) * t) := by
    intro a c hac
    exact mul_le_mul_of_nonneg_left hac L.coe_nonneg
  have hmod : ∀ c k q, |responseRise D k x c - responseRise D q x c| ≤
      (L : ℝ) * dist k q := by
    intro c k q
    rw [← Real.dist_eq]
    exact (hLip c).dist_le_mul k q
  exact pathNegligence_grid_error_of_modulus D hR hg hsub hdense hω hmod hbound b

/-- The sharp continuum path negligence estimate, with no continuity hypothesis. -/
theorem pathNegligence_sub_pathGridNegligence_bounds [Fintype Ar]
    (D : WideProposal H A Ar J S Y Θ Γ B C K) {R : Set (S → Ar → K)}
    {g : Finset (S → Ar → K)} {x : S} (hg : g.Nonempty)
    (hsub : (g : Set (S → Ar → K)) ⊆ R)
    (hbound : ∀ b, BddAbove ((fun k => responseRise D k x b) '' R)) (b : Ar) :
    -(SafeAgents.WideProposal.OwnPathReadings.leastRisk D R x - lmin (pathGridRisk D g hg x) Finset.univ.toList) ≤
        SafeAgents.WideProposal.OwnPathReadings.harmNegligence D R x b - pathGridNegligence D g hg x b ∧
      SafeAgents.WideProposal.OwnPathReadings.harmNegligence D R x b - pathGridNegligence D g hg x b ≤
        SafeAgents.WideProposal.OwnPathReadings.harmRiskAfter D R x b - pathGridRisk D g hg x b := by
  apply negligence_sub_gridNegligence_bounds
    (R := SafeAgents.WideProposal.OwnPathReadings.harmRiskAfter D R x) (G := pathGridRisk D g hg x)
    (menu := (Finset.univ : Finset Ar).toList)
    (Finset.mem_toList.2 (Finset.mem_univ b))
  intro c _
  exact gridRisk_le_responseRisk hsub hg (hbound c)

/-- The sharp absolute continuum path negligence error, again with no continuity hypothesis. -/
theorem abs_pathNegligence_sub_pathGridNegligence_le_max [Fintype Ar]
    (D : WideProposal H A Ar J S Y Θ Γ B C K) {R : Set (S → Ar → K)}
    {g : Finset (S → Ar → K)} {x : S} (hg : g.Nonempty)
    (hsub : (g : Set (S → Ar → K)) ⊆ R)
    (hbound : ∀ b, BddAbove ((fun k => responseRise D k x b) '' R)) (b : Ar) :
    |SafeAgents.WideProposal.OwnPathReadings.harmNegligence D R x b - pathGridNegligence D g hg x b| ≤
      max (SafeAgents.WideProposal.OwnPathReadings.harmRiskAfter D R x b - pathGridRisk D g hg x b)
        (SafeAgents.WideProposal.OwnPathReadings.leastRisk D R x - lmin (pathGridRisk D g hg x) Finset.univ.toList) := by
  apply abs_negligence_sub_gridNegligence_le_max
    (R := SafeAgents.WideProposal.OwnPathReadings.harmRiskAfter D R x) (G := pathGridRisk D g hg x)
    (menu := (Finset.univ : Finset Ar).toList)
    (Finset.mem_toList.2 (Finset.mem_univ b))
  intro c _
  exact gridRisk_le_responseRisk hsub hg (hbound c)

end Path

end SafeAgents.WideProposal.OwnPathGridError

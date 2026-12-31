import Trial.Rules.WideOwnProposal

/-!
# Risk and negligence on a response grid

The finite risk reading takes the supremum of the rises for fixed human responses.  Here
`harmRiskAfter` is the corresponding one-step wide rise: the response `k` is fixed throughout
the play, while `w k` contains the backward numbers for that response.  `harmRisk` takes the
supremum over the permitted responses, and `harmNegligence` subtracts the least risk on the
robot menu.

The main results approximate these suprema by a finite response grid.  If the response-wise
rises are `L`-Lipschitz and every permitted response is within `δ` of the grid, the full and
grid risks differ by at most `L * δ`.  The same bound holds for negligence, not twice that
bound: the one-sided risk estimate also controls the menu minimum in the required direction.

Lean's Bochner integral is total, so the algebraic definitions and approximation theorems do
not need measurability or integrability hypotheses.  For their interpretation as genuine
integrals one must additionally assume, for every permitted response `k`, state `x` and action
`b`, that `k` is measurable and that the integrand in `harmKnownAfter` is integrable for
`D.model.vol x`.  Those analytic hypotheses are deliberately not hidden in the order-theoretic
error bound.
-/

namespace SafeAgents.WideProposal.RiskGrid

open MeasureTheory Set
open Responsibility (lmin lmin_le le_lmin exists_lmin_eq lmin_nonneg)
open scoped Topology NNReal

/-! ## Abstract response suprema and finite grids -/

section Generic

variable {ι Ar : Type*}

/-- The supremum of a real-valued reading over the permitted responses. -/
noncomputable def responseRisk (f : ι → ℝ) (Answers : Set ι) : ℝ :=
  sSup (f '' Answers)

/-- The maximum of a reading on a nonempty finite response grid. -/
noncomputable def gridRisk (f : ι → ℝ) (g : Finset ι) (hg : g.Nonempty) : ℝ :=
  g.sup' hg f

/-- Risk less the least risk on a finite robot menu. -/
noncomputable def negligence (r : Ar → ℝ) (menu : List Ar) (a : Ar) : ℝ :=
  r a - lmin r menu

/-- A grid maximum is at most the full response supremum. -/
theorem gridRisk_le_responseRisk {f : ι → ℝ} {Answers : Set ι} {g : Finset ι}
    (hsub : (g : Set ι) ⊆ Answers) (hg : g.Nonempty)
    (hbound : BddAbove (f '' Answers)) :
    gridRisk f g hg ≤ responseRisk f Answers := by
  apply (Finset.sup'_le_iff hg f).2
  intro x hx
  apply le_csSup hbound
  exact ⟨x, hsub hx, rfl⟩

/-- A dense finite grid approximates the full supremum from below, with the explicit
Lipschitz/modulus error `L * δ`. -/
theorem responseRisk_le_gridRisk_add [PseudoMetricSpace ι] {f : ι → ℝ} {Answers : Set ι}
    {g : Finset ι} {L δ : ℝ} (hAnswers : Answers.Nonempty) (hg : g.Nonempty)
    (hdense : ∀ x ∈ Answers, ∃ y ∈ g, dist x y ≤ δ) (hL0 : 0 ≤ L)
    (hLip : ∀ x y, |f x - f y| ≤ L * dist x y) :
    responseRisk f Answers ≤ gridRisk f g hg + L * δ := by
  apply csSup_le (hAnswers.image f)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := hdense x hx
  have h₁ : f x - f y ≤ L * dist x y := (le_abs_self _).trans (hLip x y)
  have h₂ : L * dist x y ≤ L * δ := mul_le_mul_of_nonneg_left hxy hL0
  have h₃ : f y ≤ gridRisk f g hg := Finset.le_sup' f hy
  linarith

/-- The one-sided error between a full response supremum and a dense grid maximum. -/
theorem responseRisk_gridRisk_error [PseudoMetricSpace ι] {f : ι → ℝ} {Answers : Set ι}
    {g : Finset ι} {L δ : ℝ} (hAnswers : Answers.Nonempty) (hg : g.Nonempty)
    (hsub : (g : Set ι) ⊆ Answers) (hbound : BddAbove (f '' Answers))
    (hdense : ∀ x ∈ Answers, ∃ y ∈ g, dist x y ≤ δ) (hL0 : 0 ≤ L)
    (hLip : ∀ x y, |f x - f y| ≤ L * dist x y) :
    0 ≤ responseRisk f Answers - gridRisk f g hg ∧
      responseRisk f Answers - gridRisk f g hg ≤ L * δ := by
  constructor
  · exact sub_nonneg.2 (gridRisk_le_responseRisk hsub hg hbound)
  · have h := responseRisk_le_gridRisk_add hAnswers hg hdense hL0 hLip
    linarith

/-- Lipschitz version of the upper grid-approximation bound. -/
theorem responseRisk_le_gridRisk_add_of_lipschitz [PseudoMetricSpace ι] {f : ι → ℝ}
    {Answers : Set ι} {g : Finset ι} {L : ℝ≥0} {δ : ℝ}
    (hAnswers : Answers.Nonempty) (hg : g.Nonempty)
    (hdense : ∀ x ∈ Answers, ∃ y ∈ g, dist x y ≤ δ) (hLip : LipschitzWith L f) :
    responseRisk f Answers ≤ gridRisk f g hg + (L : ℝ) * δ := by
  apply responseRisk_le_gridRisk_add hAnswers hg hdense L.coe_nonneg
  intro x y
  rw [← Real.dist_eq]
  exact hLip.dist_le_mul x y

/-- Lipschitz version of the two-sided, one-sided-error estimate. -/
theorem responseRisk_gridRisk_error_of_lipschitz [PseudoMetricSpace ι] {f : ι → ℝ}
    {Answers : Set ι} {g : Finset ι} {L : ℝ≥0} {δ : ℝ}
    (hAnswers : Answers.Nonempty) (hg : g.Nonempty) (hsub : (g : Set ι) ⊆ Answers)
    (hbound : BddAbove (f '' Answers))
    (hdense : ∀ x ∈ Answers, ∃ y ∈ g, dist x y ≤ δ) (hLip : LipschitzWith L f) :
    0 ≤ responseRisk f Answers - gridRisk f g hg ∧
      responseRisk f Answers - gridRisk f g hg ≤ (L : ℝ) * δ := by
  apply responseRisk_gridRisk_error hAnswers hg hsub hbound hdense L.coe_nonneg
  intro x y
  rw [← Real.dist_eq]
  exact hLip.dist_le_mul x y

/-- The grid menu minimum is no larger than the full menu minimum. -/
theorem lmin_grid_le_lmin {R G : Ar → ℝ} {menu : List Ar} (hmenu : menu ≠ [])
    (hlower : ∀ a ∈ menu, G a ≤ R a) : lmin G menu ≤ lmin R menu := by
  obtain ⟨a, ha, e⟩ := exists_lmin_eq R hmenu
  calc
    lmin G menu ≤ G a := lmin_le G ha
    _ ≤ R a := hlower a ha
    _ = lmin R menu := e.symm

/-- The full menu minimum exceeds the grid minimum by at most the common risk error. -/
theorem lmin_le_lmin_grid_add {R G : Ar → ℝ} {menu : List Ar} {E : ℝ}
    (hmenu : menu ≠ []) (hupper : ∀ a ∈ menu, R a ≤ G a + E) :
    lmin R menu ≤ lmin G menu + E := by
  obtain ⟨a, ha, e⟩ := exists_lmin_eq G hmenu
  calc
    lmin R menu ≤ R a := lmin_le R ha
    _ ≤ G a + E := hupper a ha
    _ = lmin G menu + E := by rw [e]

/-- Full negligence exceeds grid negligence by at most the common one-sided risk error. -/
theorem negligence_le_gridNegligence_add {R G : Ar → ℝ} {menu : List Ar} {E : ℝ}
    (hmenu : menu ≠ []) {a : Ar} (ha : a ∈ menu)
    (hlower : ∀ b ∈ menu, G b ≤ R b) (hupper : ∀ b ∈ menu, R b ≤ G b + E) :
    negligence R menu a ≤ negligence G menu a + E := by
  have hm := lmin_grid_le_lmin (R := R) (G := G) hmenu hlower
  have ha' := hupper a ha
  unfold negligence
  linarith

/-- Grid negligence exceeds full negligence by at most the common one-sided risk error. -/
theorem gridNegligence_le_negligence_add {R G : Ar → ℝ} {menu : List Ar} {E : ℝ}
    (hmenu : menu ≠ []) {a : Ar} (ha : a ∈ menu)
    (hlower : ∀ b ∈ menu, G b ≤ R b) (hupper : ∀ b ∈ menu, R b ≤ G b + E) :
    negligence G menu a ≤ negligence R menu a + E := by
  have hm := lmin_le_lmin_grid_add (R := R) (G := G) hmenu hupper
  have ha' := hlower a ha
  unfold negligence
  linarith

/-- Negligence has the same grid error as risk, rather than twice that error. -/
theorem negligence_grid_error {R G : Ar → ℝ} {menu : List Ar} {E : ℝ}
    (hmenu : menu ≠ []) {a : Ar} (ha : a ∈ menu)
    (hlower : ∀ b ∈ menu, G b ≤ R b) (hupper : ∀ b ∈ menu, R b ≤ G b + E) :
    |negligence R menu a - negligence G menu a| ≤ E := by
  have h₁ := negligence_le_gridNegligence_add (R := R) (G := G) hmenu ha hlower hupper
  have h₂ := gridNegligence_le_negligence_add (R := R) (G := G) hmenu ha hlower hupper
  rw [abs_le]
  constructor <;> linarith

/-- Risk as a function of the robot action. -/
noncomputable def actionRisk (f : ι → Ar → ℝ) (Answers : Set ι) : Ar → ℝ :=
  fun a => responseRisk (fun x => f x a) Answers

/-- Grid risk as a function of the robot action. -/
noncomputable def actionGridRisk (f : ι → Ar → ℝ) (g : Finset ι) (hg : g.Nonempty) : Ar → ℝ :=
  fun a => gridRisk (fun x => f x a) g hg

/-- Negligence computed from the full response supremum. -/
noncomputable def actionNegligence (f : ι → Ar → ℝ) (Answers : Set ι)
    (menu : List Ar) (a : Ar) : ℝ :=
  negligence (actionRisk f Answers) menu a

/-- Negligence computed from the finite response grid. -/
noncomputable def actionGridNegligence (f : ι → Ar → ℝ) (g : Finset ι) (hg : g.Nonempty)
    (menu : List Ar) (a : Ar) : ℝ :=
  negligence (actionGridRisk f g hg) menu a

/-- The finite-grid error bound for negligence, with all supremum side conditions explicit. -/
theorem actionNegligence_grid_error_of_lipschitz [PseudoMetricSpace ι]
    {f : ι → Ar → ℝ} {Answers : Set ι} {g : Finset ι} {menu : List Ar}
    {L : ℝ≥0} {δ : ℝ} (hAnswers : Answers.Nonempty) (hg : g.Nonempty)
    (hsub : (g : Set ι) ⊆ Answers)
    (hdense : ∀ x ∈ Answers, ∃ y ∈ g, dist x y ≤ δ)
    (hLip : ∀ a ∈ menu, LipschitzWith L (fun x => f x a))
    (hbound : ∀ a ∈ menu, BddAbove ((fun x => f x a) '' Answers))
    (hmenu : menu ≠ []) {a : Ar} (ha : a ∈ menu) :
    |actionNegligence f Answers menu a - actionGridNegligence f g hg menu a| ≤ (L : ℝ) * δ := by
  apply negligence_grid_error hmenu ha
  · intro b hb
    exact gridRisk_le_responseRisk hsub hg (hbound b hb)
  · intro b hb
    exact responseRisk_le_gridRisk_add_of_lipschitz hAnswers hg hdense (hLip b hb)

end Generic

end SafeAgents.WideProposal.RiskGrid

namespace SafeAgents.WideProposal

open MeasureTheory Set
open Responsibility (lmin lmin_le le_lmin exists_lmin_eq lmin_nonneg)
open scoped Topology NNReal
open RiskGrid

/-! ## The one-step wide own-level reading -/

section Wide

variable {H A Ar J S Y Θ Γ B C K : Type} [MeasurableSpace Y]
variable (D : WideProposal H A Ar J S Y Θ Γ B C K) (p : Y → Y)
  (w : (S → K) → Column Θ Γ C × S → ℝ)

/-- The chance of harm after an action when the people use one fixed response `k : S → K`.
The backward numbers `w k` may depend on that response, as they do for the finite risk reading. -/
noncomputable def harmKnownAfter (k : S → K) (x : S) (b : Ar) : ℝ :=
  ∫ z, D.may (k x) b x z * w k (.harm, D.model.next x (p z)) ∂D.model.vol x

/-- The least chance of harm available to a robot that knows the fixed response. -/
noncomputable def harmKnownNow [Fintype Ar] (k : S → K) (x : S) : ℝ :=
  lmin (D.harmKnownAfter p w k x) Finset.univ.toList

/-- The rise for one fixed response: the wide analogue of `Proposal.harmWorst` restricted to
that response. -/
noncomputable def harmRiskAfter [Fintype Ar] (k : S → K) (x : S) (b : Ar) : ℝ :=
  D.harmKnownAfter p w k x b - D.harmKnownNow p w k x

/-- **Risk on the wide own-level rule**: the supremum of the fixed-response rises.  For the
own-level rule, instantiate `D` with `D.ownHolding ...` and `w k` with the backward numbers for
that fixed response. -/
noncomputable def harmRisk [Fintype Ar] (Answers : Set (S → K)) (x : S) (b : Ar) : ℝ :=
  sSup ((fun k : S → K => D.harmRiskAfter p w k x b) '' Answers)

/-- **Negligence on the wide own-level rule**: risk less the least risk on the robot menu. -/
noncomputable def harmNegligence [Fintype Ar] (Answers : Set (S → K)) (menu : List Ar)
    (x : S) (b : Ar) : ℝ :=
  D.harmRisk p w Answers x b - lmin (D.harmRisk p w Answers x) menu

/-- The maximum fixed-response rise on a nonempty finite response grid. -/
noncomputable def harmGridRisk [Fintype Ar] (g : Finset (S → K)) (hg : g.Nonempty)
    (x : S) (b : Ar) : ℝ :=
  gridRisk (fun k : S → K => D.harmRiskAfter p w k x b) g hg

/-- Negligence computed from the finite response grid. -/
noncomputable def harmGridNegligence [Fintype Ar] (g : Finset (S → K)) (hg : g.Nonempty)
    (menu : List Ar) (x : S) (b : Ar) : ℝ :=
  D.harmGridRisk p w g hg x b - lmin (D.harmGridRisk p w g hg x) menu

/-- Every permitted fixed-response rise is at most the wide risk. -/
theorem harmRiskAfter_le_harmRisk [Fintype Ar] {Answers : Set (S → K)} {k : S → K}
    {x : S} {b : Ar} (hk : k ∈ Answers)
    (hbound : BddAbove ((fun q : S → K => D.harmRiskAfter p w q x b) '' Answers)) :
    D.harmRiskAfter p w k x b ≤ D.harmRisk p w Answers x b :=
  le_csSup hbound ⟨k, hk, rfl⟩

/-- The exact negligence formula, and its comparison with risk when all menu risks are
nonnegative. -/
theorem harmNegligence_le_harmRisk [Fintype Ar] {Answers : Set (S → K)} {menu : List Ar}
    {x : S} (hmenu : menu ≠ []) (hnonneg : ∀ a ∈ menu, 0 ≤ D.harmRisk p w Answers x a) (b : Ar) :
    D.harmNegligence p w Answers menu x b ≤ D.harmRisk p w Answers x b := by
  unfold harmNegligence
  exact sub_le_self _ (lmin_nonneg _ hmenu hnonneg)

/-- **Main wide grid theorem.**  Under the explicit density, Lipschitz and boundedness
hypotheses, full and grid negligence differ by at most `L * δ`. -/
theorem harmNegligence_grid_error_of_lipschitz [Fintype Ar] [PseudoMetricSpace (S → K)]
    {Answers : Set (S → K)} {g : Finset (S → K)} {menu : List Ar} {L : ℝ≥0} {δ : ℝ} {x : S}
    (hAnswers : Answers.Nonempty) (hg : g.Nonempty) (hsub : (g : Set (S → K)) ⊆ Answers)
    (hdense : ∀ k ∈ Answers, ∃ q ∈ g, dist k q ≤ δ)
    (hLip : ∀ b ∈ menu, LipschitzWith L (fun k : S → K => D.harmRiskAfter p w k x b))
    (hbound : ∀ b ∈ menu,
      BddAbove ((fun k : S → K => D.harmRiskAfter p w k x b) '' Answers))
    (hmenu : menu ≠ []) {b : Ar} (hb : b ∈ menu) :
    |D.harmNegligence p w Answers menu x b - D.harmGridNegligence p w g hg menu x b| ≤
      (L : ℝ) * δ := by
  exact actionNegligence_grid_error_of_lipschitz
    (f := fun k : S → K => fun b : Ar => D.harmRiskAfter p w k x b)
    hAnswers hg hsub hdense hLip hbound hmenu hb

end Wide

end SafeAgents.WideProposal

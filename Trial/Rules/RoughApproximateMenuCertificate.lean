import Trial.Rules.RoughBothLeast
import Trial.Rules.RoughMenuMismatchQuantitative

/-!
# Executable menu certificates for approximate action correspondence

For finite model and state types, `menuMatch` decides whether the menus of `N'`
are exactly the images under `e : Ar ≃ Ar'` of the menus of `N`.  Its soundness
and completeness theorem says that, after transporting `N'` back by `e.symm`,
this boolean condition is exactly the menu equality required by `Near`.

The quantitative law comparisons are proof-carrying: they quantify over real
numbers, real-valued functions and measure expectations, and are not made
decidable by finiteness of the action types.  `ApproximateCertificate` therefore
combines the executable menu check with an explicit `NearOtherActions` witness
at one-step error `ε + δ`.  The existing `near_rule` and `near_both` theorems then
give the corresponding bounds without a new induction.
-/

namespace SafeAgents.Rough.MenuCertificate

open Hierarchy Constrained Finset
open SafeAgents SafeAgents.Rough

variable {H A Ar Ar' ι : Type} {St : ι → Type}

/-- The robot menus of an open hierarchy, as a finite-family input to the checker. -/
def robotMenus (N : OpenHier H A Ar ι St) : ∀ i, St i → Finset Ar :=
  fun i x => (N.base.model i).robotMenu x

/-- `N'`'s menus are exactly the `e`-images of `N`'s menus.  This is equality,
not a one-sided inclusion. -/
def MenuImagesAgree [DecidableEq Ar'] (menu : ∀ i, St i → Finset Ar)
    (menu' : ∀ i, St i → Finset Ar') (e : Ar ≃ Ar') : Prop :=
  ∀ i x, menu' i x = (menu i x).map e.toEmbedding

/-- The finite universal quantifiers and finset equalities are decidable.  The
`change` is intentional: it exposes the quantifiers without asking typeclass
search to unfold the instance parameter of `MenuImagesAgree`. -/
instance menuImagesAgreeDecidable [Fintype ι] [∀ i, Fintype (St i)] [DecidableEq Ar']
    (menu : ∀ i, St i → Finset Ar) (menu' : ∀ i, St i → Finset Ar')
    (e : Ar ≃ Ar') : Decidable (MenuImagesAgree menu menu' e) := by
  change Decidable (∀ i x, menu' i x = (menu i x).map e.toEmbedding)
  infer_instance

/-- Executable certification of exact menu correspondence on finite model and
state types.  The real-valued law mismatch is deliberately not part of this
boolean computation. -/
def menuMatch [Fintype ι] [∀ i, Fintype (St i)] [DecidableEq Ar']
    (menu : ∀ i, St i → Finset Ar) (menu' : ∀ i, St i → Finset Ar')
    (e : Ar ≃ Ar') : Bool :=
  decide (MenuImagesAgree menu menu' e)

theorem menuMatch_eq_true_iff [Fintype ι] [∀ i, Fintype (St i)] [DecidableEq Ar']
    (menu : ∀ i, St i → Finset Ar) (menu' : ∀ i, St i → Finset Ar')
    (e : Ar ≃ Ar') :
    menuMatch menu menu' e = true ↔ MenuImagesAgree menu menu' e := by
  simp only [menuMatch, decide_eq_true_eq]

theorem menuMatch_eq_false_iff [Fintype ι] [∀ i, Fintype (St i)] [DecidableEq Ar']
    (menu : ∀ i, St i → Finset Ar) (menu' : ∀ i, St i → Finset Ar')
    (e : Ar ≃ Ar') :
    menuMatch menu menu' e = false ↔ ¬ MenuImagesAgree menu menu' e := by
  simp only [menuMatch, decide_eq_false_iff_not]

/-- Mapping a finite menu forward by `e` and back by `e.symm` changes nothing. -/
theorem map_equiv_symm [DecidableEq Ar] [DecidableEq Ar']
    (t : Finset Ar) (e : Ar ≃ Ar') :
    (t.map e.toEmbedding).map e.symm.toEmbedding = t := by
  rw [Finset.map_map]
  have he : e.toEmbedding.trans e.symm.toEmbedding = Function.Embedding.refl Ar := by
    ext a
    exact e.symm_apply_apply a
  rw [he]
  exact Finset.map_refl

/-- The menu of the repository's noncomputable transport agrees with the
computable `Finset.map` used by the checker; decidable-equality instances are
irrelevant to the resulting finset. -/
theorem relabelActions_robotMenu_eq_map (N : OpenHier H A Ar ι St)
    (e : Ar ≃ Ar') [DecidableEq Ar'] (i : ι) (x : St i) :
    ((N.relabelActions e).base.model i).robotMenu x =
      ((N.base.model i).robotMenu x).map e.toEmbedding := by
  classical
  exact OpenHier.relabelActions.robotMenu N e i x

/-- Exact image agreement is precisely equality of the menus after transporting
`N'` back to `N`'s action type. -/
theorem menuImagesAgree_iff_transport [DecidableEq Ar] [DecidableEq Ar']
    (N : OpenHier H A Ar ι St) (N' : OpenHier H A Ar' ι St) (e : Ar ≃ Ar') :
    MenuImagesAgree (robotMenus N) (robotMenus N') e ↔
      ∀ i x, ((N'.relabelActions e.symm).base.model i).robotMenu x =
        (N.base.model i).robotMenu x := by
  constructor
  · intro h i x
    have hi : (N'.base.model i).robotMenu x =
        ((N.base.model i).robotMenu x).map e.toEmbedding := by
      simpa [robotMenus] using h i x
    rw [relabelActions_robotMenu_eq_map, hi]
    exact map_equiv_symm ((N.base.model i).robotMenu x) e
  · intro h i x
    have hi := h i x
    rw [relabelActions_robotMenu_eq_map] at hi
    change (N'.base.model i).robotMenu x =
      ((N.base.model i).robotMenu x).map e.toEmbedding
    apply Finset.map_injective e.symm.toEmbedding
    rw [hi]
    exact (map_equiv_symm ((N.base.model i).robotMenu x) e).symm

/-- The boolean checker is sound and complete for the transported menu equation. -/
theorem menuMatch_eq_true_iff_transport [Fintype ι] [∀ i, Fintype (St i)]
    [DecidableEq Ar] [DecidableEq Ar']
    (N : OpenHier H A Ar ι St) (N' : OpenHier H A Ar' ι St) (e : Ar ≃ Ar') :
    menuMatch (robotMenus N) (robotMenus N') e = true ↔
      ∀ i x, ((N'.relabelActions e.symm).base.model i).robotMenu x =
        (N.base.model i).robotMenu x := by
  rw [menuMatch_eq_true_iff]
  exact menuImagesAgree_iff_transport N N' e

/-- For a fixed quantitative witness, the executable menu check is exactly the
extra condition needed for `Near`.  In particular, relabelling alone or a
one-sided menu inclusion is not accepted as a substitute. -/
theorem menuMatch_eq_true_iff_near [Fintype ι] [∀ i, Fintype (St i)]
    [DecidableEq Ar] [DecidableEq Ar']
    (N : OpenHier H A Ar ι St) (N' : OpenHier H A Ar' ι St) (e : Ar ≃ Ar')
    {E ε₀ : ℝ}
    (hother : NearOtherActions N (N'.relabelActions e.symm) E ε₀) :
    menuMatch (robotMenus N) (robotMenus N') e = true ↔
      Near N (N'.relabelActions e.symm) E ε₀ := by
  constructor
  · intro hm
    apply hother.toNear
    exact (menuMatch_eq_true_iff_transport N N' e).mp hm
  · intro hn
    exact (menuMatch_eq_true_iff_transport N N' e).mpr hn.menu

/-- Soundness direction as a direct constructor for `Near`. -/
theorem near_of_menuMatch [Fintype ι] [∀ i, Fintype (St i)]
    [DecidableEq Ar] [DecidableEq Ar']
    {N : OpenHier H A Ar ι St} {N' : OpenHier H A Ar' ι St} {e : Ar ≃ Ar'}
    {E ε₀ : ℝ} (hm : menuMatch (robotMenus N) (robotMenus N') e = true)
    (hother : NearOtherActions N (N'.relabelActions e.symm) E ε₀) :
    Near N (N'.relabelActions e.symm) E ε₀ :=
  (menuMatch_eq_true_iff_near N N' e hother).mp hm

/-- A proof-carrying approximate-correspondence certificate.  `other` contains
all quantitative non-menu data at the explicit combined error `ε + δ`; the
boolean field certifies exact menu matching after action transport. -/
structure ApproximateCertificate [Fintype ι] [∀ i, Fintype (St i)]
    [DecidableEq Ar] [DecidableEq Ar']
    (N : OpenHier H A Ar ι St) (N' : OpenHier H A Ar' ι St) (e : Ar ≃ Ar')
    (ε δ ε₀ : ℝ) : Prop where
  menu_ok : menuMatch (robotMenus N) (robotMenus N') e = true
  other : NearOtherActions N (N'.relabelActions e.symm) (ε + δ) ε₀

/-- A certificate yields `Near` with one-step error exactly `ε + δ`. -/
theorem ApproximateCertificate.near [Fintype ι] [∀ i, Fintype (St i)]
    [DecidableEq Ar] [DecidableEq Ar']
    {N : OpenHier H A Ar ι St} {N' : OpenHier H A Ar' ι St} {e : Ar ≃ Ar'}
    {ε δ ε₀ : ℝ} (h : ApproximateCertificate N N' e ε δ ε₀) :
    Near N (N'.relabelActions e.symm) (ε + δ) ε₀ :=
  near_of_menuMatch h.menu_ok h.other

/-- Conversely, every such `Near` proof gives a certificate; the menu checker is
therefore complete as well as sound. -/
theorem ApproximateCertificate.ofNear [Fintype ι] [∀ i, Fintype (St i)]
    [DecidableEq Ar] [DecidableEq Ar']
    {N : OpenHier H A Ar ι St} {N' : OpenHier H A Ar' ι St} {e : Ar ≃ Ar'}
    {ε δ ε₀ : ℝ} (hn : Near N (N'.relabelActions e.symm) (ε + δ) ε₀) :
    ApproximateCertificate N N' e ε δ ε₀ where
  menu_ok := (menuMatch_eq_true_iff_near N N' e hn.toNearOtherActions).mpr hn
  other := hn.toNearOtherActions

/-- The existing soft-rule bound, with the action-menu mismatch visible as the
additional `δ` in every one-step error parameter. -/
theorem ApproximateCertificate.near_rule [Fintype H] [Nonempty H]
    [Fintype ι] [∀ i, Fintype (St i)] [DecidableEq Ar] [DecidableEq Ar']
    {N : OpenHier H A Ar ι St} {N' : OpenHier H A Ar' ι St} {e : Ar ≃ Ar'}
    {ε δ ε₀ : ℝ} (h : ApproximateCertificate N N' e ε δ ε₀)
    (hN : N.Ok) (hN' : (N'.relabelActions e.symm).Ok)
    (hS : N.Sound) (hS' : (N'.relabelActions e.symm).Sound)
    (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hβ : 0 ≤ N.par.β)
    (hε : 0 ≤ ε + δ) (h0 : 0 ≤ ε₀)
    {p p' : Sit ι St → Ar → ℝ} (hc : N.Consistent p)
    (hc' : (N'.relabelActions e.symm).Consistent p') (s : Sit ι St) :
    (∀ j, |levelI N.par.ζ (N.V p j s) -
        levelI N.par.ζ ((N'.relabelActions e.symm).V p' j s)| ≤
      bound N.par (ε + δ) ε₀ (N.base.rank s)) ∧
    |N.P p s - (N'.relabelActions e.symm).P p' s| ≤
      bound N.par (ε + δ) ε₀ (N.base.rank s) ∧
    |N.L p s - (N'.relabelActions e.symm).L p' s| ≤
      (1 + 1 / N.par.η) * bound N.par (ε + δ) ε₀ (N.base.rank s) ∧
    (N.Moves s → ∀ a ∈ N.base.menuAt s,
      Upto (bound N.par (ε + δ) ε₀ (N.base.rank s)) (p s a) (p' s a)) :=
  SafeAgents.Rough.near_rule h.near hN hN' hS hS' hξ hη hβ hε h0 hc hc' s

/-- The existing least `ruleP`/`ruleL` bounds for a certified approximate
correspondence.  This is the `near_both`/`BothBounds`-style consequence; the
probability comparison is consequently `Upto` at `ruleP` evaluated at `ε + δ`. -/
theorem ApproximateCertificate.near_both [Fintype H] [Nonempty H]
    [Fintype ι] [∀ i, Fintype (St i)] [DecidableEq Ar] [DecidableEq Ar']
    {N : OpenHier H A Ar ι St} {N' : OpenHier H A Ar' ι St} {e : Ar ≃ Ar'}
    {ε δ ε₀ : ℝ} (h : ApproximateCertificate N N' e ε δ ε₀)
    (hL : ∀ s, Upto (N.par.η * ε₀) (N.edgeVL s)
      ((N'.relabelActions e.symm).edgeVL s))
    (hN : N.Ok) (hN' : (N'.relabelActions e.symm).Ok)
    (hS : N.Sound) (hS' : (N'.relabelActions e.symm).Sound)
    (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hβ : 0 ≤ N.par.β)
    (hε : 0 ≤ ε + δ) (h0 : 0 ≤ ε₀)
    {p p' : Sit ι St → Ar → ℝ} (hc : N.Consistent p)
    (hc' : (N'.relabelActions e.symm).Consistent p') (s : Sit ι St) :
    (∀ j, |levelI N.par.ζ (N.V p j s) -
        levelI N.par.ζ ((N'.relabelActions e.symm).V p' j s)| ≤
      ruleP N.par (ε + δ) ε₀ (N.base.rank s)) ∧
    |N.P p s - (N'.relabelActions e.symm).P p' s| ≤
      ruleP N.par (ε + δ) ε₀ (N.base.rank s) ∧
    |N.L p s - (N'.relabelActions e.symm).L p' s| ≤
      ruleL N.par (ε + δ) ε₀ (N.base.rank s) ∧
    (N.Moves s → ∀ a ∈ N.base.menuAt s,
      Upto (ruleP N.par (ε + δ) ε₀ (N.base.rank s)) (p s a) (p' s a)) :=
  SafeAgents.Rough.near_both h.near hL hN hN' hS hS' hξ hη hβ hε h0 hc hc' s

end SafeAgents.Rough.MenuCertificate

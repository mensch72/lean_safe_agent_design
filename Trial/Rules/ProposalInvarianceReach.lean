import Trial.Rules.ProposalInvarianceRelabel
import Responsibility.Results.NSR_odrsuw

/-!
# Question 10: contribution readings and reachability under relabelling

`Trial/Rules/ProposalInvarianceRelabel.lean` transports the four backward degrees along a
tree isomorphism and a renaming of agents.  This file adds the two missing transport layers
needed to use that theorem geometrically:

* a sum of arbitrary per-step contribution readings is preserved when corresponding steps
  have the same reading (`contributionSum_relabel`);
* scenario reachability and plan-reachability are preserved, including when the agent type
  itself is renamed (`reachable_relabel`, `planReachable_relabel`).

It then proves that relabelling preserves the helped/risk and negligence/risk orderings and
the corridor's `0, 0, 1, 0` separation pattern.  A closed two-action example over `ℚ`
relabels outcomes by Boolean negation and checks that a plan-reachable branch keeps all four
backward degrees equal to `1`.
-/

namespace Responsibility.Question10.Relabel

open Responsibility

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {S S' : Sig} {O O' : Type} {I I' : Type} [DecidableEq I] [DecidableEq I']
variable {T : GTree S O K} {T' : GTree S' O' K}
variable {ag : OwnerMap S I} {ag' : OwnerMap S' I}
variable {ε : Event O} [DecidablePred ε] {ε' : Event O'} [DecidablePred ε']

/-- A position is plan-reachable if some profile of the other agents and some resolution of
ambiguity reaches it; at the group's own decisions every action is allowed. -/
def PlanReachable {S : Sig} {O K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I)
    {T : GTree S O K} (q : Path T) : Prop :=
  ∃ (τ : Profile S) (r : Res T), Path.reachable ag G τ r q = true

/-- **A sum of contribution readings is invariant under simultaneous tree and agent
relabelling.**  `Δ` and `Δ'` are arbitrary per-step readings, so this applies in particular to
the helped, worst-case, risk and negligence contributions of the proposed rule whenever their
values agree at corresponding steps.  No well-formedness hypothesis is needed. -/
theorem contributionSum_relabel {φ : SigHom S S'} {eO : O ≃ O'}
    (eI : I ≃ I') (hag : ∀ y, ag' (φ.f y) = ag y) (h : TIso φ eO T T')
    (G : Group I) (Δ' : (q : Path T') → Step q.subtree → K)
    (Δ : (q : Path T) → Step q.subtree → K)
    (hΔ : ∀ (x : Path T') (s : Step x.subtree),
      Δ' x s = Δ (h.back x) ((h.atPos x).stepBack s)) (q : Path T') :
    pathSum (eI ∘ ag') (G.image eI) T' Δ' q = pathSum ag G T Δ (h.back q) := by
  have hag' : ∀ y, (eI ∘ ag') (φ.f y) = (eI ∘ ag) y :=
    fun y => congrArg eI (hag y)
  have hown : ∀ y, ag y ∈ G ↔ (eI ∘ ag) y ∈ G.image eI :=
    own_iff_image ag G eI eI.injective
  calc
    pathSum (eI ∘ ag') (G.image eI) T' Δ' q =
        pathSum (eI ∘ ag) (G.image eI) T Δ (h.back q) :=
      h.pathSum_eq (G.image eI) hag' Δ' Δ (fun x s _ => hΔ x s) q
    _ = pathSum ag G T Δ (h.back q) :=
      (pathSum_congr_own ag G hown Δ (h.back q)).symm

/-- **Scenario reachability is invariant under simultaneous tree and agent relabelling.**
The profile on the right is pulled back along the signature morphism, and the resolution is
transported forward along the tree isomorphism. -/
theorem reachable_relabel {φ : SigHom S S'} {eO : O ≃ O'}
    (eI : I ≃ I') (hag : ∀ y, ag' (φ.f y) = ag y) (h : TIso φ eO T T')
    (G : Group I) (τ' : Profile S') (r : Res T) (q : Path T') :
    Path.reachable (eI ∘ ag') (G.image eI) τ' (h.resFwd r) q =
      Path.reachable ag G (φ.pull τ') r (h.back q) := by
  have hag' : ∀ y, (eI ∘ ag') (φ.f y) = (eI ∘ ag) y :=
    fun y => congrArg eI (hag y)
  have hown : ∀ y, ag y ∈ G ↔ (eI ∘ ag) y ∈ G.image eI :=
    own_iff_image ag G eI eI.injective
  calc
    Path.reachable (eI ∘ ag') (G.image eI) τ' (h.resFwd r) q =
        Path.reachable (eI ∘ ag) (G.image eI) (φ.pull τ') r (h.back q) :=
      h.reachable_resFwd (G.image eI) hag' τ' r q
    _ = Path.reachable ag G (φ.pull τ') r (h.back q) :=
      (Path.reachable_congr_own hown (φ.pull τ') r (h.back q)).symm

/-- **Plan-reachability is invariant under relabelling.**  Surjectivity of the pulled-back
profiles and of transported resolutions gives both directions; bijectivity of the label map is
used only for the profile surjectivity. -/
theorem planReachable_relabel {φ : SigHom S S'} {eO : O ≃ O'}
    (hf : Function.Bijective φ.f) (eI : I ≃ I')
    (hag : ∀ y, ag' (φ.f y) = ag y) (h : TIso φ eO T T')
    (G : Group I) (q : Path T') :
    PlanReachable (eI ∘ ag') (G.image eI) q ↔ PlanReachable ag G (h.back q) := by
  constructor
  · rintro ⟨τ', r', hq⟩
    obtain ⟨r, rfl⟩ := h.resFwd_surj r'
    refine ⟨φ.pull τ', r, ?_⟩
    rwa [reachable_relabel eI hag h G τ' r q] at hq
  · rintro ⟨τ, r, hq⟩
    obtain ⟨τ', hτ'⟩ := φ.pull_surj hf.injective τ
    refine ⟨τ', h.resFwd r, ?_⟩
    rw [reachable_relabel eI hag h G τ' r q, hτ']
    exact hq

/-- **Relabelling preserves the helped-degree/risk-degree ordering.** -/
theorem helped_degree_le_risk_degree_relabel {φ : SigHom S S'} {eO : O ≃ O'}
    (hf : Function.Bijective φ.f) (eI : I ≃ I')
    (hag : ∀ y, ag' (φ.f y) = ag y) (h : TIso φ eO T T')
    (hε : ∀ o, ε' (eO o) ↔ ε o) (G : Group I) (q : Path T')
    (hle : Rb_lbods ag G ε T (h.back q) ≤
      Rb_odquws ownerInfo ag G ε T (h.back q)) :
    Rb_lbods (eI ∘ ag') (G.image eI) ε' T' q ≤
      Rb_odquws ownerInfo (eI ∘ ag') (G.image eI) ε' T' q := by
  have hd := Responsibility.Question10.backward_degrees_relabel hf eI hag h hε G q
  rw [hd.1, hd.2.2.1]
  exact hle

/-- **Relabelling preserves the negligence-degree/risk-degree ordering.** -/
theorem negligence_degree_le_risk_degree_relabel {φ : SigHom S S'} {eO : O ≃ O'}
    (hf : Function.Bijective φ.f) (eI : I ≃ I')
    (hag : ∀ y, ag' (φ.f y) = ag y) (h : TIso φ eO T T')
    (hε : ∀ o, ε' (eO o) ↔ ε o) (G : Group I) (q : Path T')
    (hle : Rb_odquwns ownerInfo ag G ε T (h.back q) ≤
      Rb_odquws ownerInfo ag G ε T (h.back q)) :
    Rb_odquwns ownerInfo (eI ∘ ag') (G.image eI) ε' T' q ≤
      Rb_odquws ownerInfo (eI ∘ ag') (G.image eI) ε' T' q := by
  have hd := Responsibility.Question10.backward_degrees_relabel hf eI hag h hε G q
  rw [hd.2.2.2, hd.2.2.1]
  exact hle

/-- **Relabelling preserves the Q10 separation pattern.**  If the four original backward
 degrees at the corresponding position are respectively `0, 0, 1, 0` (helped, worst case,
 risk, negligence), then so are the four relabelled degrees. -/
theorem risk_separation_relabel {φ : SigHom S S'} {eO : O ≃ O'}
    (hf : Function.Bijective φ.f) (eI : I ≃ I')
    (hag : ∀ y, ag' (φ.f y) = ag y) (h : TIso φ eO T T')
    (hε : ∀ o, ε' (eO o) ↔ ε o) (G : Group I) (q : Path T')
    (hsep : Rb_lbods ag G ε T (h.back q) = 0 ∧
      Rb_quwods ownerInfo ag G ε T (h.back q) = 0 ∧
      Rb_odquws ownerInfo ag G ε T (h.back q) = 1 ∧
      Rb_odquwns ownerInfo ag G ε T (h.back q) = 0) :
    Rb_lbods (eI ∘ ag') (G.image eI) ε' T' q = 0 ∧
      Rb_quwods ownerInfo (eI ∘ ag') (G.image eI) ε' T' q = 0 ∧
      Rb_odquws ownerInfo (eI ∘ ag') (G.image eI) ε' T' q = 1 ∧
      Rb_odquwns ownerInfo (eI ∘ ag') (G.image eI) ε' T' q = 0 := by
  have hd := Responsibility.Question10.backward_degrees_relabel hf eI hag h hε G q
  exact ⟨hd.1.trans hsep.1, hd.2.1.trans hsep.2.1,
    hd.2.2.1.trans hsep.2.2.1, hd.2.2.2.trans hsep.2.2.2⟩

/-! ### A closed two-action example

The root has two actions, leading respectively to outcomes `true` and `false`.  The old harm
event selects `true`; after outcome relabelling by `Equiv.boolNot`, the new harm event selects
`false`.  The selected branch is the first action.  All numerical facts below are closed and
are checked by kernel computation. -/

abbrev twoChoiceSig : Sig where
  Y := Unit
  ys := [()]
  mem_ys y := by cases y; simp
  act _ := .fin 1

abbrev twoChoiceTree : GTree twoChoiceSig Bool ℚ :=
  .decision () (fun a => .outcome (a == 0))

abbrev owner : OwnerMap twoChoiceSig Bool := fun _ => true

abbrev oldHarm (o : Bool) : Prop := o = true

abbrev newHarm (o : Bool) : Prop := o = false

abbrev mappedPath : Path (twoChoiceTree.mapO Equiv.boolNot) :=
  .cons (.dec 0) .here

abbrev originalPath : Path twoChoiceTree :=
  .cons (.dec 0) .here

theorem sigHom_id_bijective (S : Sig) : Function.Bijective (SigHom.id S).f := by
  constructor
  · intro x y hxy
    exact hxy
  · intro y
    exact ⟨y, rfl⟩

theorem newHarm_boolNot (o : Bool) : newHarm (Equiv.boolNot o) ↔ oldHarm o := by
  cases o <;> simp [newHarm, oldHarm, Equiv.boolNot]

theorem twoChoice_back :
    (TIso.ofMapO Equiv.boolNot twoChoiceTree).back mappedPath = originalPath := rfl

/-- The four original backward degrees on the selected branch are all `1`. -/
theorem twoChoice_original_degrees :
    Rb_lbods owner {true} oldHarm twoChoiceTree originalPath = 1 ∧
      Rb_quwods ownerInfo owner {true} oldHarm twoChoiceTree originalPath = 1 ∧
      Rb_odquws ownerInfo owner {true} oldHarm twoChoiceTree originalPath = 1 ∧
      Rb_odquwns ownerInfo owner {true} oldHarm twoChoiceTree originalPath = 1 := by
  decide +kernel

theorem twoChoice_original_planReachable :
    PlanReachable owner {true} originalPath := by
  refine ⟨twoChoiceSig.defaultProfile, Res.default _, ?_⟩
  decide +kernel

/-- The selected branch remains plan-reachable after outcome and agent relabelling. -/
theorem twoChoice_planReachable :
    PlanReachable (Equiv.refl Bool ∘ owner) (Finset.image (Equiv.refl Bool) {true}) mappedPath := by
  apply (planReachable_relabel
    (S := twoChoiceSig) (S' := twoChoiceSig) (O := Bool) (O' := Bool)
    (T := twoChoiceTree) (T' := twoChoiceTree.mapO Equiv.boolNot)
    (ag := owner) (ag' := owner) (φ := SigHom.id twoChoiceSig) (eO := Equiv.boolNot)
    (sigHom_id_bijective twoChoiceSig) (Equiv.refl Bool) (fun _ => rfl)
    (TIso.ofMapO Equiv.boolNot twoChoiceTree) {true} mappedPath).2
  rw [twoChoice_back]
  exact twoChoice_original_planReachable

/-- The main Q10 degree-transport theorem instantiated at the closed example. -/
theorem twoChoice_backward_degrees_relabel :
    Rb_lbods (Equiv.refl Bool ∘ owner) (Finset.image (Equiv.refl Bool) {true})
        newHarm (twoChoiceTree.mapO Equiv.boolNot) mappedPath =
      Rb_lbods owner {true} oldHarm twoChoiceTree originalPath ∧
    Rb_quwods ownerInfo (Equiv.refl Bool ∘ owner) (Finset.image (Equiv.refl Bool) {true})
        newHarm (twoChoiceTree.mapO Equiv.boolNot) mappedPath =
      Rb_quwods ownerInfo owner {true} oldHarm twoChoiceTree originalPath ∧
    Rb_odquws ownerInfo (Equiv.refl Bool ∘ owner) (Finset.image (Equiv.refl Bool) {true})
        newHarm (twoChoiceTree.mapO Equiv.boolNot) mappedPath =
      Rb_odquws ownerInfo owner {true} oldHarm twoChoiceTree originalPath ∧
    Rb_odquwns ownerInfo (Equiv.refl Bool ∘ owner) (Finset.image (Equiv.refl Bool) {true})
        newHarm (twoChoiceTree.mapO Equiv.boolNot) mappedPath =
      Rb_odquwns ownerInfo owner {true} oldHarm twoChoiceTree originalPath := by
  simpa only [twoChoice_back] using
    (Responsibility.Question10.backward_degrees_relabel
      (S := twoChoiceSig) (S' := twoChoiceSig) (O := Bool) (O' := Bool)
      (T := twoChoiceTree) (T' := twoChoiceTree.mapO Equiv.boolNot)
      (ag := owner) (ag' := owner) (ε := oldHarm) (ε' := newHarm)
      (φ := SigHom.id twoChoiceSig) (eO := Equiv.boolNot)
      (sigHom_id_bijective twoChoiceSig) (Equiv.refl Bool) (fun _ => rfl)
      (TIso.ofMapO Equiv.boolNot twoChoiceTree) newHarm_boolNot {true} mappedPath)

/-- **Worked example:** Boolean outcome negation, with the harm predicate changed
accordingly, preserves plan-reachability and all four nonzero backward degrees on the selected
branch. -/
theorem twoChoice_relabel_worked_example :
    PlanReachable (Equiv.refl Bool ∘ owner) (Finset.image (Equiv.refl Bool) {true}) mappedPath ∧
    Rb_lbods (Equiv.refl Bool ∘ owner) (Finset.image (Equiv.refl Bool) {true})
        newHarm (twoChoiceTree.mapO Equiv.boolNot) mappedPath = 1 ∧
    Rb_quwods ownerInfo (Equiv.refl Bool ∘ owner) (Finset.image (Equiv.refl Bool) {true})
        newHarm (twoChoiceTree.mapO Equiv.boolNot) mappedPath = 1 ∧
    Rb_odquws ownerInfo (Equiv.refl Bool ∘ owner) (Finset.image (Equiv.refl Bool) {true})
        newHarm (twoChoiceTree.mapO Equiv.boolNot) mappedPath = 1 ∧
    Rb_odquwns ownerInfo (Equiv.refl Bool ∘ owner) (Finset.image (Equiv.refl Bool) {true})
        newHarm (twoChoiceTree.mapO Equiv.boolNot) mappedPath = 1 := by
  refine ⟨twoChoice_planReachable, ?_, ?_, ?_, ?_⟩
  · exact twoChoice_backward_degrees_relabel.1.trans twoChoice_original_degrees.1
  · exact twoChoice_backward_degrees_relabel.2.1.trans twoChoice_original_degrees.2.1
  · exact twoChoice_backward_degrees_relabel.2.2.1.trans twoChoice_original_degrees.2.2.1
  · exact twoChoice_backward_degrees_relabel.2.2.2.trans twoChoice_original_degrees.2.2.2

end Responsibility.Question10.Relabel

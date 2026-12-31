import SafeAgents.Rules.ProposalKnownDegree
import Responsibility.Results.TreeIso
import Responsibility.Results.General

set_option linter.unusedSectionVars false

/-!
# Question 10: relabelling and dummy-agent invariance

The first theorem transports all four backward degrees along a tree isomorphism.  The
isomorphism renames outcomes (states in `Proposal`), information-set labels and actions; an
additional equivalence renames the agents and the group.  The second theorem adds an unused
agent `none` to the agent type.  Both are stated for the degrees themselves, so they apply
without any well-formedness hypothesis.
-/

namespace Responsibility.Question10

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {S S' : Sig} {O O' : Type} {I I' : Type} [DecidableEq I] [DecidableEq I']
variable {T : GTree S O K} {T' : GTree S' O' K}
variable {ag : OwnerMap S I} {ag' : OwnerMap S' I}
variable {ε : Event O} [DecidablePred ε] {ε' : Event O'} [DecidablePred ε']

/-- **Simultaneous state/outcome, label/action and agent relabelling leaves all four backward
 degrees unchanged.**  `φ.e` supplies the action bijections, `eO` the outcome bijection and `eI`
 the agent bijection.  The path on the right is the corresponding path in the original tree. -/
theorem backward_degrees_relabel {φ : SigHom S S'} {eO : O ≃ O'}
    (hf : Function.Bijective φ.f) (eI : I ≃ I')
    (hag : ∀ y, ag' (φ.f y) = ag y) (h : TIso φ eO T T')
    (hε : ∀ o, ε' (eO o) ↔ ε o) (G : Group I) (q : Path T') :
    Rb_lbods (eI ∘ ag') (G.image eI) ε' T' q = Rb_lbods ag G ε T (h.back q) ∧
    Rb_quwods ownerInfo (eI ∘ ag') (G.image eI) ε' T' q =
      Rb_quwods ownerInfo ag G ε T (h.back q) ∧
    Rb_odquws ownerInfo (eI ∘ ag') (G.image eI) ε' T' q =
      Rb_odquws ownerInfo ag G ε T (h.back q) ∧
    Rb_odquwns ownerInfo (eI ∘ ag') (G.image eI) ε' T' q =
      Rb_odquwns ownerInfo ag G ε T (h.back q) := by
  have hag' : ∀ y, (eI ∘ ag') (φ.f y) = (eI ∘ ag) y :=
    fun y => congrArg eI (hag y)
  have hown : ∀ y, ag y ∈ G ↔ (eI ∘ ag) y ∈ G.image eI :=
    own_iff_image ag G eI eI.injective
  have hcls : ∀ p : Path T,
      (ownerInfo : InfoModel I S O K).cls T ag G p =
        (ownerInfo : InfoModel I' S O K).cls T (eI ∘ ag) (G.image eI) p :=
    fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (h.Rb_lbods_eq (G.image eI) hf.injective hag' hε q).trans
      (Rb_lbods_congr_own ε hown (h.back q)).symm
  · exact (h.Rb_quwods_eq (G.image eI) hf.injective hag' hε q).trans
      (Rb_quwods_congr_own ε hcls hown (h.back q)).symm
  · exact (h.Rb_odquws_eq (G.image eI) hf.injective hag' hε q).trans
      (Rb_odquws_congr_own ε hcls hown (h.back q)).symm
  · exact (h.Rb_odquwns_eq (G.image eI) hf.injective hag' hε q).trans
      (Rb_odquwns_congr_own ε hcls hown (h.back q)).symm

/-- The owner map after adjoining the fresh agent `none`; no old information set is assigned to
 it. -/
def dummyOwner (ag : OwnerMap S I) : OwnerMap S (Option I) := some ∘ ag

/-- The image of the old group after adjoining `none`; in particular, `none` is not a member. -/
def dummyGroup (G : Group I) : Group (Option I) := G.image some

@[simp] theorem dummyOwner_apply (ag : OwnerMap S I) (y : S.Y) :
    dummyOwner ag y = some (ag y) := rfl

theorem dummyOwner_ne_none (ag : OwnerMap S I) (y : S.Y) : dummyOwner ag y ≠ none := by
  simp

@[simp] theorem none_notMem_dummyGroup (G : Group I) : none ∉ dummyGroup G := by
  simp [dummyGroup]

/-- **Adjoining a dummy agent leaves all four backward degrees unchanged.**  The new agent is
 `none`; it owns no information set and belongs to no group. -/
theorem backward_degrees_dummy_agent (ag : OwnerMap S I) (G : Group I)
    (ε : Event O) [DecidablePred ε] (T : GTree S O K) (p : Path T) :
    Rb_lbods (dummyOwner ag) (dummyGroup G) ε T p = Rb_lbods ag G ε T p ∧
    Rb_quwods ownerInfo (dummyOwner ag) (dummyGroup G) ε T p =
      Rb_quwods ownerInfo ag G ε T p ∧
    Rb_odquws ownerInfo (dummyOwner ag) (dummyGroup G) ε T p =
      Rb_odquws ownerInfo ag G ε T p ∧
    Rb_odquwns ownerInfo (dummyOwner ag) (dummyGroup G) ε T p =
      Rb_odquwns ownerInfo ag G ε T p := by
  have hown : ∀ y, ag y ∈ G ↔ dummyOwner ag y ∈ dummyGroup G := by
    intro y
    exact own_iff_image ag G some (Option.some_injective I) y
  have hcls : ∀ q : Path T,
      (ownerInfo : InfoModel I S O K).cls T ag G q =
        (ownerInfo : InfoModel (Option I) S O K).cls T (dummyOwner ag) (dummyGroup G) q :=
    fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Rb_lbods_congr_own ε hown p).symm
  · exact (Rb_quwods_congr_own ε hcls hown p).symm
  · exact (Rb_odquws_congr_own ε hcls hown p).symm
  · exact (Rb_odquwns_congr_own ε hcls hown p).symm

end Responsibility.Question10

namespace SafeAgents.Constrained.Proposal

open Responsibility (OwnerMap Path InfoModel Rb_lbods Rb_quwods Rb_odquws Rb_odquwns
  ownerInfo)

variable {n : ℕ} {St Ar Ah Γ Θ : Type} [DecidableEq St] [Fintype St]
variable {D : Proposal n St Ar Ah Γ Θ} {could : St → List (List Ah)}

/-- **The proposed rule's four backward degrees for `D.harmEvent` are unchanged by adjoining a
dummy agent.**  This is the generic dummy-agent theorem instantiated at `D.peopleTree`; no
`D.Ok` or `D.May could` hypothesis is needed for the invariance itself. -/
theorem backward_degrees_dummy_agent {I : Type} [DecidableEq I]
    (ag : OwnerMap (D.peopleSig could) I) (G : Responsibility.Group I) {N : ℕ} {s : St}
    (p : Path (D.peopleTree could N s)) :
    Rb_lbods (Responsibility.Question10.dummyOwner ag)
        (Responsibility.Question10.dummyGroup G) D.harmEvent (D.peopleTree could N s) p =
      Rb_lbods ag G D.harmEvent (D.peopleTree could N s) p ∧
    Rb_quwods ownerInfo (Responsibility.Question10.dummyOwner ag)
        (Responsibility.Question10.dummyGroup G) D.harmEvent (D.peopleTree could N s) p =
      Rb_quwods ownerInfo ag G D.harmEvent (D.peopleTree could N s) p ∧
    Rb_odquws ownerInfo (Responsibility.Question10.dummyOwner ag)
        (Responsibility.Question10.dummyGroup G) D.harmEvent (D.peopleTree could N s) p =
      Rb_odquws ownerInfo ag G D.harmEvent (D.peopleTree could N s) p ∧
    Rb_odquwns ownerInfo (Responsibility.Question10.dummyOwner ag)
        (Responsibility.Question10.dummyGroup G) D.harmEvent (D.peopleTree could N s) p =
      Rb_odquwns ownerInfo ag G D.harmEvent (D.peopleTree could N s) p :=
  Responsibility.Question10.backward_degrees_dummy_agent ag G D.harmEvent
    (D.peopleTree could N s) p

end SafeAgents.Constrained.Proposal

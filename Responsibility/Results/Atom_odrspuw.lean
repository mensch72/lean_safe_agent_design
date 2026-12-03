import Responsibility.Results.ASM
import Responsibility.Results.Variant_odrspuw_ULI
import Responsibility.Results.Variant_odrspuw_IND
import Responsibility.Results.TreeIso

/-!
# The atom closure of variant 6h: odrspuw.t

`odrsuw_t` = odrsuw.t (`Results/IGCminus.lean`) is the atom closure of variant 6: the maximum of
variant 6 over the fictitious groups owning a union of *atoms* of the group (classes of a
member's information sets under nesting).  It still charges the pair in Rock throwing
(Fig. 1(b), both threw) `2`: the fictitious group owning both atoms is the pair itself, and
variant 6 double counts two incompatible histories of the pair's own behaviour.  Variant 6h
(odrspuw, `Results/Variant_odrspuw.lean`) fixes one coherent history of the group with the scenario
and charges the pair `1`.  This file takes the atom closure of variant 6h:

  `odrspuw_t := (odrspuw ownerInfos).atomClosure`   (operator string odrspuw.t).

**What transfers through the generic atom-closure lemmas.**
* (GSM), (IGC⁻), (ASM), (Anon): from (OwnOnly) of 6h (`odrspuw_t_GSM`, `odrspuw_t_IGCminus`, `odrspuw_t_ASM`,
  `odrspuw_t_Anon`).
* (OCon), (Relabel), (ULI): from the tree-isomorphism invariance of 6h (`odrspuw_IsoInv`,
  `RF.atomClosure_IsoInv`).
* (IOAci), (IATdec): from those of 6h through the nesting-preserving local rewrites.
* (NSR) version (b): 6h has `RF.DomZero` (`odrspuw_DomZero`), because under complete information
  for the group 6h equals variant 6 (`Rb_odrspuw_eq_Rb_odrsuw_of_complete`), and variant 6 has `DomZero`.
  More generally `odrspuw_t` and `odrsuw_t` agree on backward responsibility whenever the group has
  complete information (`odrspuw_t_Rb_eq_odrsuw_t_of_complete`), and their forward responsibilities agree
  always (6h's forward part is variant 6's, `odrspuw_t_Rf_eq_odrsuw_t`).
* The example axioms (Norm), (NWT), (NUT), (NFT), (NUD), (UFR), (MFR), (CFR): single
  information sets (`RF.atomClosure_Rb_card`); 6h is `Tame` (`odrspuw_tame`).
* Order: `odrspuw ≤ odrspuw_t ≤ odrsuw_t` (`odrspuw_le_odrspuw_t`, `odrspuw_t_le_odrsuw_t`).

**Values.**  Rock throwing, both threw: the pair gets `1` (`odrspuw_t_throw_pair`; odrsuw.t: `2`,
`odrsuw_t_throw_pair`), each thrower `1`.  Hand-over tree at `o1`: `i` gets `1`, the pair `1` (the
atom closure keeps `i`'s atom; `odrspuw_t_handover`).  The one-node tree of `one_node_two_safe`:
`0`, `0`, `1` (`odrspuw_t_one_node`).

**(IND) fails** (`odrspuw_t_not_IND`), on the witness of `odrspuw_not_IND`: `i`'s two nested nodes form
one atom and `j`'s node another; before the merger the fictitious group owning both atoms (the
pair) has value `3/2`, after it every union of atoms has value at most `1`.  The atom closure
cannot repair a failure of (IND) that its base shows on a union of atoms.

**Failures.**  (IGC) (`no_chain_GSM_IGC_NSRdom`), (NSR) (`no_GSM_NSR`), (NSR) version (c)
(agreement with `odrsuw_t` under complete information), (NUR) (Climate).

Main result: `odrspuw_t_chain_GSM_IGCminus_ASM_NSRdom` (no (IND)).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Properties of variant 6h needed by the atom closure -/

theorem odrspuw_tame : (odrspuw (ownerInfos K)).Tame where
  Rb_nonneg S ag _ ε _ G p := Rb_odrspuw_nonneg (ownerInfos K S _) ag G ε p
  Rf_nonneg S ag _ ε _ G p := Rf_odrsuw_nonneg (ownerInfos K S _) ag G ε p
  Rb_empty S ag _ ε _ p := le_antisymm
    ((Rb_odrspuw_le_Rb_odrsuw (ownerInfos K S _) ag ∅ ε p).trans (Rb_odrsuw_empty (ownerInfos K S _) ag ε p).le)
    (Rb_odrspuw_nonneg (ownerInfos K S _) ag ∅ ε p)
  Rf_empty S ag _ ε _ p := Rf_odrsuw_empty (ownerInfos K S _) ag ε p

/-- variant 6h has `DomZero`: under complete information for the group it equals variant 6 -/
theorem odrspuw_DomZero : (odrspuw (ownerInfos K)).DomZero := by
  intro I O _ S ag T hT ε _ G hci σ q hq hf hd
  have h0 := odrsuw_DomZero S ag T hT ε G hci σ q hq hf hd
  show Rb_odrspuw ownerInfo ag G ε T q = 0
  rw [Rb_odrspuw_eq_Rb_odrsuw_of_complete ag G ε hT hci q]
  exact h0

/-! ### Definition and the axioms that transfer -/

/-- odrspuw.t: the atom closure of variant 6h -/
def odrspuw_t (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : RF K :=
  (odrspuw (ownerInfos K)).atomClosure

theorem odrspuw_t_GSM : (odrspuw_t K).GSM := RF.atomClosure_GSM _
theorem odrspuw_t_IGCminus : (odrspuw_t K).IGCminus := RF.atomClosure_IGCminus _ odrspuw_ownOnly
theorem odrspuw_t_ASM : (odrspuw_t K).ASM := RF.atomClosure_ASM _ odrspuw_ownOnly
theorem odrspuw_t_Anon : (odrspuw_t K).Anon := RF.atomClosure_Anon _ odrspuw_ownOnly
theorem odrspuw_t_IsoInv : (odrspuw_t K).IsoInv := RF.atomClosure_IsoInv odrspuw_IsoInv
theorem odrspuw_t_OCon : (odrspuw_t K).OCon := odrspuw_t_IsoInv.OCon
theorem odrspuw_t_Relabel : (odrspuw_t K).Relabel := odrspuw_t_IsoInv.Relabel
theorem odrspuw_t_ULI : (odrspuw_t K).ULI := odrspuw_t_IsoInv.ULI
theorem odrspuw_t_IOAci : (odrspuw_t K).IOAci := RF.atomClosure_IOAci _ odrspuw_IOAci
theorem odrspuw_t_IATdec : (odrspuw_t K).IATdec := RF.atomClosure_IATdec _ odrspuw_IATdec
theorem odrspuw_t_NSRdom : (odrspuw_t K).NSRdom := RF.atomClosure_NSRdom _ odrspuw_DomZero

theorem odrspuw_t_Norm : (odrspuw_t ℚ).Norm := (RF.atomClosure_Norm_iff _ odrspuw_ownOnly odrspuw_tame).2 odrspuw_Norm
theorem odrspuw_t_NWT : (odrspuw_t ℚ).NWT := (RF.atomClosure_NWT_iff _ odrspuw_ownOnly odrspuw_tame).2 odrspuw_NWT
theorem odrspuw_t_NUT : (odrspuw_t ℚ).NUT := (RF.atomClosure_NUT_iff _ odrspuw_ownOnly odrspuw_tame).2 odrspuw_NUT
theorem odrspuw_t_NFT : (odrspuw_t ℚ).NFT := (RF.atomClosure_NFT_iff _ odrspuw_ownOnly odrspuw_tame).2 odrspuw_NFT
theorem odrspuw_t_NUD : (odrspuw_t ℚ).NUD := (RF.atomClosure_NUD_iff _ odrspuw_ownOnly odrspuw_tame).2 odrspuw_NUD
theorem odrspuw_t_UFR : (odrspuw_t ℚ).UFR := (RF.atomClosure_UFR_iff _ odrspuw_ownOnly odrspuw_tame).2 odrspuw_UFR
theorem odrspuw_t_MFR : (odrspuw_t ℚ).MFR := (RF.atomClosure_MFR_iff _ odrspuw_ownOnly odrspuw_tame).2 odrspuw_MFR
theorem odrspuw_t_CFR : (odrspuw_t ℚ).CFR := (RF.atomClosure_CFR_iff _ odrspuw_ownOnly odrspuw_tame).2 odrspuw_CFR

/-- `odrspuw_t` has the load-and-shoot chain -/
theorem odrspuw_t_chain : (odrspuw_t ℚ).Chain :=
  ⟨odrspuw_t_OCon, odrspuw_t_Relabel, odrspuw_t_IATdec, odrspuw_t_CFR, odrspuw_t_Anon, odrspuw_t_ULI, odrspuw_t_IOAci⟩

/-- the chain, (GSM), (IGC⁻), (ASM) and (NSR) version (b) are consistent with a base that does
not double count the group's own history -/
theorem odrspuw_t_chain_GSM_IGCminus_ASM_NSRdom :
    (odrspuw_t ℚ).Chain ∧ (odrspuw_t ℚ).GSM ∧ (odrspuw_t ℚ).IGCminus ∧ (odrspuw_t ℚ).ASM ∧ (odrspuw_t ℚ).NSRdom :=
  ⟨odrspuw_t_chain, odrspuw_t_GSM, odrspuw_t_IGCminus, odrspuw_t_ASM, odrspuw_t_NSRdom⟩

/-! ### Comparison with variant 6h and with odrsuw.t -/

section compare
variable {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O)
  [DecidablePred ε] (G : Group I) (p : Path T)

/-- the group itself is among the fictitious groups -/
theorem odrspuw_le_odrspuw_t :
    (odrspuw (ownerInfos K)).Rb S ag T ε G p ≤ (odrspuw_t K).Rb S ag T ε G p ∧
      (odrspuw (ownerInfos K)).Rf S ag T ε G p ≤ (odrspuw_t K).Rf S ag T ε G p :=
  ⟨RF.le_atomClosure_Rb_self _ ag T ε odrspuw_ownOnly p,
    RF.le_atomClosure_Rf_self _ ag T ε odrspuw_ownOnly p⟩

/-- odrspuw.t never exceeds odrsuw.t -/
theorem odrspuw_t_Rb_le_odrsuw_t : (odrspuw_t K).Rb S ag T ε G p ≤ (odrsuw_t K).Rb S ag T ε G p :=
  RF.atomClosure_Rb_le _ ag T ε fun M hM =>
    (Rb_odrspuw_le_Rb_odrsuw ownerInfo (agFict ag M) {none} ε p).trans (RF.le_atomClosure_Rb (odrsuw (ownerInfos K)) ag T ε hM p)

/-- forward responsibility is that of odrsuw.t -/
theorem odrspuw_t_Rf_eq_odrsuw_t : (odrspuw_t K).Rf S ag T ε G p = (odrsuw_t K).Rf S ag T ε G p := rfl

/-- under complete information for the group odrspuw.t equals odrsuw.t -/
theorem odrspuw_t_Rb_eq_odrsuw_t_of_complete (hT : T.WF) (hc : ∀ y, ag y ∈ G → T.countLabel y ≤ 1) :
    (odrspuw_t K).Rb S ag T ε G p = (odrsuw_t K).Rb S ag T ε G p := by
  refine le_antisymm (odrspuw_t_Rb_le_odrsuw_t S ag T ε G p) ?_
  refine RF.atomClosure_Rb_le _ ag T ε fun M hM => ?_
  have hMG : ∀ y, agFict ag M y ∈ ({none} : Finset (Option I)) → ag y ∈ G := fun y hy =>
    mem_labelsOf.1 ((mem_atomSets.1 hM).1 ((agFict_mem_iff ag M y).1 hy))
  have e : Rb_odrspuw ownerInfo (agFict ag M) {none} ε T p = Rb_odrsuw ownerInfo (agFict ag M) {none} ε T p :=
    Rb_odrspuw_eq_Rb_odrsuw_of_complete (agFict ag M) {none} ε hT (fun y hy => hc y (hMG y hy)) p
  have := RF.le_atomClosure_Rb (odrspuw (ownerInfos K)) ag T ε hM p
  exact (e.symm.le).trans this

end compare

/-! ### Values -/

namespace Examples.Throw

/-- Rock throwing, both threw: odrspuw.t charges the pair `1` -/
theorem odrspuw_t_throw_pair : (odrspuw_t ℚ).Rb Sg ag T ε Gij v6 = 1 := by decide +kernel
/-- odrsuw.t charges it `2` -/
theorem odrsuw_t_throw_pair : (odrsuw_t ℚ).Rb Sg ag T ε Gij v6 = 2 := by decide +kernel
/-- each thrower: `1` -/
theorem odrspuw_t_throw_i : (odrspuw_t ℚ).Rb Sg ag T ε Gi v6 = 1 := by decide +kernel
theorem odrspuw_t_throw_j : (odrspuw_t ℚ).Rb Sg ag T ε Gj v6 = 1 := by decide +kernel

end Examples.Throw

namespace Examples.GSMfail

/-- the hand-over tree at `o1` (`i` handed over, `j` chose safely): `i` alone `1`, the pair `1`
(variant 6h: `0`) -/
theorem odrspuw_t_handover : (odrspuw_t ℚ).Rb Sg ag T ε Gi o1 = 1 ∧ (odrspuw_t ℚ).Rb Sg ag T ε Gij o1 = 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

end Examples.GSMfail

open GSMlimit Examples RF.ShootIAT in
/-- in the one-node tree `{stop, (go, safe), (go, bad)}` of `one_node_two_safe`, `odrspuw_t` charges
the safe actions `0` and the bad one `1` -/
theorem odrspuw_t_one_node : (odrspuw_t ℚ).Rb SgH' agH' TH' ε' Finset.univ vstop = 0 ∧
    (odrspuw_t ℚ).Rb SgH' agH' TH' ε' Finset.univ v = 0 ∧ (odrspuw_t ℚ).Rb SgH' agH' TH' ε' Finset.univ vbad = 1 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ### (IND) fails -/

namespace Examples.IND_odrspuw_Fail

/-- after the merger: every union of atoms has value at most `1` -/
theorem odrspuw_t_T' : (odrspuw_t ℚ).Rb Sg₂ ag' T' ε G q' = 1 := by decide +kernel
/-- before: the pair (both atoms) has value `3/2` -/
theorem odrspuw_t_T : (odrspuw_t ℚ).Rb Sg₁ ag T ε G (h.back IND.bk q') = 3 / 2 := by decide +kernel

end Examples.IND_odrspuw_Fail

open Examples.IND_odrspuw_Fail in
/-- odrspuw.t violates (IND), on the witness of `odrspuw_not_IND` -/
theorem odrspuw_t_not_IND : ¬ (odrspuw_t ℚ).IND := by
  intro hax
  have h1 : (odrspuw_t ℚ).Rb Sg₂ ag' T' ε G q' = (odrspuw_t ℚ).Rb Sg₁ ag T ε G (h.back IND.bk q') :=
    (hax Sg 0 (.fin 0) ag wf wf' h ε G rfl count1 count2 count3 count4 count5 q').1 rfl
  rw [odrspuw_t_T', odrspuw_t_T] at h1
  norm_num at h1

/-! ### Further failures -/

/-- `odrspuw_t` fails (IGC) -/
theorem odrspuw_t_not_IGC : ¬ (odrspuw_t ℚ).IGC := fun h =>
  no_chain_GSM_IGC_NSRdom (odrspuw_t ℚ) odrspuw_t_chain odrspuw_t_GSM h odrspuw_t_NSRdom

/-- `odrspuw_t` fails (NSR) -/
theorem odrspuw_t_not_NSR : ¬ (odrspuw_t ℚ).NSR := fun h => by
  obtain ⟨hO, hRel, hI, hCFR, hA, hL, hIOAci⟩ := odrspuw_t_chain
  exact no_GSM_NSR (odrspuw_t ℚ) hO hRel hI hCFR hA hL hIOAci odrspuw_t_GSM h

open NSRweak in
/-- `odrspuw_t` fails (NSR) version (c): under complete information it equals `odrsuw_t` -/
theorem odrspuw_t_not_NSRmin : ¬ (odrspuw_t ℚ).NSRmin := fun h => by
  have hz : (odrspuw_t ℚ).Rb Ex3.Sg Ex3.ag Ex3.T Ex3.ε Ex3.G Ex3.q = 0 :=
    h Ex3.Sg Ex3.ag Ex3.T Ex3.wf Ex3.ε Ex3.G Ex3.complete Ex3.σ Ex3.minSafe Ex3.q rfl Ex3.follows
  rw [odrspuw_t_Rb_eq_odrsuw_t_of_complete _ _ _ _ _ _ Ex3.wf Ex3.complete] at hz
  have h1 := Ex3.one_le_Rb_odrsuw_g.trans (odrsuw_g_le_odrsuw_t Ex3.Sg Ex3.ag Ex3.T Ex3.ε Ex3.G Ex3.q).1
  rw [hz] at h1
  norm_num at h1

/-- `odrspuw_t` fails (NUR) (Climate: one information set, so `odrspuw_t` agrees with 6h there) -/
theorem odrspuw_t_not_NUR : ¬ (odrspuw_t ℚ).NUR := by
  intro h
  obtain ⟨σ, hσ⟩ := h Examples.Climate.Sg Examples.Climate.ag Examples.Climate.T Examples.Climate.wf
    Examples.Climate.ε Examples.Climate.G
  refine climate_no_avoiding (fun q => (odrspuw_t ℚ).Rb Examples.Climate.Sg Examples.Climate.ag
    Examples.Climate.T Examples.Climate.ε Examples.Climate.G q) ?_ ?_ σ hσ
  · exact (RF.atomClosure_Rb_card _ odrspuw_ownOnly odrspuw_tame _ _ _
      (by decide : (labelsOf Examples.Climate.ag Examples.Climate.G).card ≤ 1) _).trans
      Examples.Climate.Rb_odrspuw_v10
  · exact (RF.atomClosure_Rb_card _ odrspuw_ownOnly odrspuw_tame _ _ _
      (by decide : (labelsOf Examples.Climate.ag Examples.Climate.G).card ≤ 1) _).trans
      Examples.Climate.Rb_odrspuw_v11


end Responsibility

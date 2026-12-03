import Responsibility.Results.OrbitB_Inv
import Responsibility.Results.TreeIso
import Responsibility.Results.GapsA2

/-!
# Variant 10 below variant 8 when the group has no complete-information node (agent B, round 4)

The steps of the orbit that change the group's own decisions, (IND) and the deletions (PAM),
(CAM), need complete-information decision nodes of the group (their labels occur exactly once).
If no label of the group with at least two actions occurs exactly once (`OrbitB.KC`) and every
ambiguity node has at most one successor, no orbit step creates such a node: (IND) merges only
nodes outside the group, (IAT) copies nothing, (IST) removes or inserts nodes with one action, and
the deletions do not apply.  On this class variant 8 (`odrsuw_i`, the information-set closure of
variant 6) is invariant under the equality steps (for (IND) only nodes outside the group are
merged, and fictitious groups owning labels of the group see the same merge) and monotone under
the subgroup steps.  So the orbit stays in the class and below the value of variant 8 at its start:

* `OrbitB.odrsuw_h_Rb_le_odrsuw_i`, `odrsuw_h_Rf_le_odrsuw_i`: `odrsuw_h ≤ odrsuw_i` on the class;
* for a group with one information set, `odrsuw_i = odrsuw` (`labelClosure_Rb_card`), so there
  `odrsuw ≤ odrsuw_h ≤ odrsuw`: variant 10 is variant 6 (`odrsuw_h_Rb_eq_odrsuw_of_card`, `odrsuw_h_Rf_eq_odrsuw_of_card`),
  and the same for 10h with variant 6h below.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace OrbitB

variable {S : Sig} {O : Type} {I : Type} [DecidableEq I]

/-- no label of the group with at least two actions occurs exactly once -/
def KC (ag : OwnerMap S I) (G : Group I) (T : GTree S O K) : Prop :=
  ∀ y, ag y ∈ G → 2 ≤ (S.act y).elems.length → T.countLabel y ≠ 1

omit [DecidableEq I] in
theorem KC.congr {I' : Type} [DecidableEq I'] {ag : OwnerMap S I} {ag' : OwnerMap S I'} {G : Group I}
    {G' : Group I'} {T : GTree S O K} (hm : ∀ y, ag y ∈ G ↔ ag' y ∈ G') (h : KC ag G T) :
    KC ag' G' T :=
  fun y hy hl => h y ((hm y).2 hy) hl

theorem CAM.two_le {ι : Ix} {t t'} (l : CAM (S := S) (O := O) (K := K) ι t t') :
    2 ≤ (S.act (CAM.label l)).elems.length := by
  cases l with
  | remove y e child => rw [CAM.label, Ix.length_elems_equiv e]; exact Ix.two_le_opt_length ι

/-! ### Variant 8 along an (IND) merge outside the group -/

section ind
variable (S) (y' : S.Y) (ι : Ix) (ag : Option S.Y → I) {G : Group I}

/-- the agents after an (IND) merge -/
@[reducible] def agInd {S : Sig} (ag : Option S.Y → I) : Option (Option S.Y) → I :=
  fun z => z.elim (ag none) ag

omit [DecidableEq I] in
theorem agFict_ind {M : Finset (S.addLabel (.opt ι)).Y}
    {M' : Finset ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).Y}
    (h0 : none ∉ M) (h0' : none ∉ M') (h1 : ∀ x, some x ∈ M' ↔ x ∈ M) :
    agFict (fun z : Option (Option S.Y) => z.elim (ag none) ag) M' =
      fun z => z.elim (agFict ag M none) (agFict ag M) := by
  funext z
  cases z with
  | none => simp [agFict, h0, h0']
  | some x => simp only [agFict, Option.elim_some, h1 x]

theorem odrsuw_i_IND_out {T : GTree (S.addLabel (.opt ι)) O K}
    {T' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K} (hT : T.WF) (hT' : T'.WF)
    (h : Ctx ((S.addLabel (.opt ι)).addLabelHom _) (Responsibility.IND y' ι) T T')
    (ε : Event O) [DecidablePred ε] (hag : ag none = ag (some y')) (hout : ag none ∉ G)
    (c1 : T.countLabel none = 1) (c2 : T.countLabel (some y') = 1)
    (c3 : T'.countLabel none = 1) (c4 : T'.countLabel (some none) = 0)
    (c5 : T'.countLabel (some (some y')) = 0) (q : Path T') :
    (q.subtree.isOutcome = true →
      (odrsuw (ownerInfos K)).labelClosure.Rb _ (fun z : Option (Option S.Y) => z.elim (ag none) ag) T' ε G q =
        (odrsuw (ownerInfos K)).labelClosure.Rb _ ag T ε G (h.back IND.bk q)) ∧
      (q.subtree.isDecision = true → q ∉ h.localPositions →
        (odrsuw (ownerInfos K)).labelClosure.Rf _ (fun z : Option (Option S.Y) => z.elim (ag none) ag) T' ε G q =
          (odrsuw (ownerInfos K)).labelClosure.Rf _ ag T ε G (h.back IND.bk q)) := by
  have hnoneM : ∀ M : Finset (S.addLabel (.opt ι)).Y, M ⊆ labelsOf ag G → none ∉ M := fun M hM hm => hout (mem_labelsOf.1 (hM hm))
  have hyM : ∀ M : Finset (S.addLabel (.opt ι)).Y, M ⊆ labelsOf ag G → some y' ∉ M := fun M hM hm =>
    hout (hag ▸ mem_labelsOf.1 (hM hm))
  have hag₀ : ∀ M : Finset (S.addLabel (.opt ι)).Y, M ⊆ labelsOf ag G → agFict ag M none = agFict ag M (some y') := fun M hM => by
    simp [agFict, hnoneM M hM, hyM M hM, hag]
  -- the fictitious groups correspond
  have hfwd : ∀ M' : Finset ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).Y,
      M' ⊆ labelsOf (agInd ag) G → ∃ M : Finset (S.addLabel (.opt ι)).Y, M ⊆ labelsOf ag G ∧
      agFict (agInd ag) M' = fun z : Option (Option S.Y) => z.elim (agFict ag M none) (agFict ag M) := by
    intro M' hM'
    refine ⟨(labelsOf ag G).filter fun x => some x ∈ M', Finset.filter_subset _ _, ?_⟩
    have h0' : none ∉ M' := fun hm => hout (mem_labelsOf.1 (hM' hm))
    refine agFict_ind S y' ι ag (hnoneM _ (Finset.filter_subset _ _)) h0' fun x => ?_
    simp only [Finset.mem_filter]
    refine ⟨fun hx => ⟨?_, hx⟩, fun hx => hx.2⟩
    have := hM' hx
    rw [mem_labelsOf] at this ⊢
    exact this
  have hbwd : ∀ M : Finset (S.addLabel (.opt ι)).Y, M ⊆ labelsOf ag G → ∃ M' : Finset ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).Y,
      M' ⊆ labelsOf (agInd ag) G ∧
      agFict (agInd ag) M' = fun z : Option (Option S.Y) => z.elim (agFict ag M none) (agFict ag M) := by
    intro M hM
    refine ⟨M.map ⟨some, Option.some_injective _⟩, fun z hz => ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hz
      have := hM hx
      rw [mem_labelsOf] at this ⊢
      exact this
    · refine agFict_ind S y' ι ag (hnoneM M hM) (by simp) fun x => ?_
      simp
  have key := fun (M : Finset (S.addLabel (.opt ι)).Y) (hM : M ⊆ labelsOf ag G) =>
    odrsuw_IND S y' ι (agFict ag M) hT hT' h ε {none} (hag₀ M hM) c1 c2 c3 c4 c5 q
  refine ⟨fun hq => le_antisymm ?_ ?_, fun hq hql => le_antisymm ?_ ?_⟩
  · refine (odrsuw (ownerInfos K)).labelClosure_Rb_le (S := (S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) (agInd ag) T' ε fun M' hM' => ?_
    obtain ⟨M, hM, he⟩ := hfwd M' hM'
    rw [he, (key M hM).1 hq]
    exact (odrsuw (ownerInfos K)).le_labelClosure_Rb (S := S.addLabel (.opt ι)) ag T ε hM _
  · refine (odrsuw (ownerInfos K)).labelClosure_Rb_le (S := S.addLabel (.opt ι)) ag T ε fun M hM => ?_
    obtain ⟨M', hM', he⟩ := hbwd M hM
    rw [← (key M hM).1 hq, ← he]
    exact (odrsuw (ownerInfos K)).le_labelClosure_Rb (S := (S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) (agInd ag) T' ε hM' _
  · refine (odrsuw (ownerInfos K)).labelClosure_Rf_le (S := (S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) (agInd ag) T' ε fun M' hM' => ?_
    obtain ⟨M, hM, he⟩ := hfwd M' hM'
    rw [he, (key M hM).2 hq hql]
    exact (odrsuw (ownerInfos K)).le_labelClosure_Rf (S := S.addLabel (.opt ι)) ag T ε hM _
  · refine (odrsuw (ownerInfos K)).labelClosure_Rf_le (S := S.addLabel (.opt ι)) ag T ε fun M hM => ?_
    obtain ⟨M', hM', he⟩ := hbwd M hM
    rw [← (key M hM).2 hq hql, ← he]
    exact (odrsuw (ownerInfos K)).le_labelClosure_Rf (S := (S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) (agInd ag) T' ε hM' _

end ind

/-! ### The invariant of the class -/

/-- the class: well formed, ambiguity nodes with at most one successor, no complete-information
label of the group with at least two actions, value of variant 8 at most `v` -/
structure InvK (c : Config K) (v : K) : Prop where
  wf : c.T.WF
  amb : c.T.ambLe1 = true
  kc : KC c.ag c.G c.T
  val : c.val (odrsuw_i K) ≤ v

section inv
variable {S : Sig} {O : Type} {I : Type} [DecidableEq I]

omit [DecidableEq I] in
theorem KC.not_mem_of_count {ag : OwnerMap S I} {G : Group I} {T : GTree S O K} (hK : KC ag G T)
    {y : S.Y} (hl : 2 ≤ (S.act y).elems.length) (hc : T.countLabel y = 1) : ag y ∉ G :=
  fun hy => hK y hy hl hc

end inv

theorem KC.tiso_fwd {S S' : Sig} {O O' I : Type} [DecidableEq I] {φ : SigHom S S'} {g : O → O'}
    (hf : Function.Injective φ.f) {ag : OwnerMap S I} {ag' : OwnerMap S' I} (hag : ∀ y, ag' (φ.f y) = ag y)
    {G : Group I} {T : GTree S O K} {T' : GTree S' O' K} (h : TIso φ g T T') (hc : KC ag G T) :
    KC ag' G T' := by
  intro z hz hl
  by_cases hex : ∃ y, φ.f y = z
  · obtain ⟨y, rfl⟩ := hex
    rw [h.countLabel_eq hf y]
    exact hc y (hag y ▸ hz) (Ix.length_elems_equiv (φ.e y).symm ▸ hl)
  · push_neg at hex
    rw [h.countLabel_out hex]; exact Nat.zero_ne_one

theorem KC.tiso_bwd {S S' : Sig} {O O' I : Type} [DecidableEq I] {φ : SigHom S S'} {g : O → O'}
    (hf : Function.Injective φ.f) {ag : OwnerMap S I} {ag' : OwnerMap S' I} (hag : ∀ y, ag' (φ.f y) = ag y)
    {G : Group I} {T : GTree S O K} {T' : GTree S' O' K} (h : TIso φ g T T') (hc : KC ag' G T') :
    KC ag G T := by
  intro y hy hl
  rw [← h.countLabel_eq hf y]
  exact hc (φ.f y) ((hag y).symm ▸ hy) ((Ix.length_elems_equiv (φ.e y).symm).symm ▸ hl)

theorem EqStep.invK_fwd {c c' : Config K} (h : EqStep c c') {v : K} (hc : InvK c v) : InvK c' v := by
  cases h with
  | own S ag ag' T ε G G' hm p b =>
    refine ⟨hc.wf, hc.amb, KC.congr hm hc.kc, le_of_eq_of_le ?_ hc.val⟩
    cases b
    · exact ((odrsuw (ownerInfos K)).labelClosure_Rb_eq_of_labels odrsuw_ownOnly ag ag' T ε
        (labelsOf_congr hm) p).symm
    · exact ((odrsuw (ownerInfos K)).labelClosure_Rf_eq_of_labels odrsuw_ownOnly ag ag' T ε
        (labelsOf_congr hm) p).symm
  | igc S ag T hT ε G i i' hi hi' p b =>
    have hm : ∀ y, ag y ∈ G ↔ (fun y => if ag y = i' then i else ag y) y ∈ G := fun y => by
      by_cases h : ag y = i' <;> simp [h, hi, hi']
    refine ⟨hc.wf, hc.amb, KC.congr hm hc.kc, le_of_eq_of_le ?_ hc.val⟩
    cases b
    · exact ((odrsuw (ownerInfos K)).labelClosure_IGC odrsuw_ownOnly S ag T hT ε G i i' hi hi' p).1
    · exact ((odrsuw (ownerInfos K)).labelClosure_IGC odrsuw_ownOnly S ag T hT ε G i i' hi hi' p).2
  | ind S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq =>
    have hout : ag none ∉ G := hc.kc.not_mem_of_count (Ix.two_le_opt_length ι) c1
    have hamb' : T'.ambLe1 = true := Ctx.ambLe1_fwd (fun l h => (IND.ambLe1_iff l).trans h) h hc.amb
    refine ⟨hT', hamb', ?_, le_of_eq_of_le
      ((odrsuw_i_IND_out S y' ι ag hT hT' h ε hag hout c1 c2 c3 c4 c5 q).1 hq) hc.val⟩
    rintro (_ | x) hx hl
    · exact absurd hx hout
    · have h1 : x ≠ none := by rintro rfl; exact hout hx
      have h2 : x ≠ some y' := by rintro rfl; exact hout (hag ▸ hx)
      have e : T'.countLabel (some x) = T.countLabel x :=
        le_antisymm (Ctx.count_le x (some x) (fun y h => Option.some.inj h)
          (fun l _ => IND.count_some_le l x) h hc.amb)
          (Ctx.count_ge x (some x) rfl (fun l _ => IND.count_some_ge l h1 h2) h hamb')
      rw [e]; exact hc.kc x hx hl
  | indf S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq hql =>
    have hout : ag none ∉ G := hc.kc.not_mem_of_count (Ix.two_le_opt_length ι) c1
    have hamb' : T'.ambLe1 = true := Ctx.ambLe1_fwd (fun l h => (IND.ambLe1_iff l).trans h) h hc.amb
    refine ⟨hT', hamb', ?_, le_of_eq_of_le
      ((odrsuw_i_IND_out S y' ι ag hT hT' h ε hag hout c1 c2 c3 c4 c5 q).2 hq hql) hc.val⟩
    rintro (_ | x) hx hl
    · exact absurd hx hout
    · have h1 : x ≠ none := by rintro rfl; exact hout hx
      have h2 : x ≠ some y' := by rintro rfl; exact hout (hag ▸ hx)
      have e : T'.countLabel (some x) = T.countLabel x :=
        le_antisymm (Ctx.count_le x (some x) (fun y h => Option.some.inj h)
          (fun l _ => IND.count_some_le l x) h hc.amb)
          (Ctx.count_ge x (some x) rfl (fun l _ => IND.count_some_ge l h1 h2) h hamb')
      rw [e]; exact hc.kc x hx hl
  | iat S ι κ ag T T' hT hT' h ε G c1 q hq =>
    have hamb' : T'.ambLe1 = true :=
      Ctx.ambLe1_fwd (fun l h => (IATdec.ambLe1_iff l).trans h) h hc.amb
    refine ⟨hT', hamb', fun z hz hl => ?_, le_of_eq_of_le
      (((odrsuw (ownerInfos K)).labelClosure_IATdec odrsuw_IATdec S ι κ ag hT hT' h ε G c1 q).1 hq) hc.val⟩
    have e : T'.countLabel z = T.countLabel z :=
      le_antisymm (Ctx.count_le z z (fun y h => h)
          (fun l ht => (IATdec.count_eq l (Or.inl ht) z).le) h hc.amb)
        (Ctx.count_ge z z rfl (fun l ht => (IATdec.count_eq l (Or.inr ht) z).ge) h hamb')
    rw [e]; exact hc.kc z hz hl
  | iatf S ι κ ag T T' hT hT' h ε G c1 q hq =>
    have hamb' : T'.ambLe1 = true :=
      Ctx.ambLe1_fwd (fun l h => (IATdec.ambLe1_iff l).trans h) h hc.amb
    refine ⟨hT', hamb', fun z hz hl => ?_, le_of_eq_of_le
      (((odrsuw (ownerInfos K)).labelClosure_IATdec odrsuw_IATdec S ι κ ag hT hT' h ε G c1 q).2 hq) hc.val⟩
    have e : T'.countLabel z = T.countLabel z :=
      le_antisymm (Ctx.count_le z z (fun y h => h)
          (fun l ht => (IATdec.count_eq l (Or.inl ht) z).le) h hc.amb)
        (Ctx.count_ge z z rfl (fun l ht => (IATdec.count_eq l (Or.inr ht) z).ge) h hamb')
    rw [e]; exact hc.kc z hz hl
  | iatc S ag T T' hT hT' h ε G q hq =>
    have hamb' : T'.ambLe1 = true :=
      Ctx.ambLe1_fwd (fun l h => (IATchn.ambLe1_iff l).trans h) h hc.amb
    refine ⟨hT', hamb', fun z hz hl => ?_, le_of_eq_of_le
      (((odrsuw (ownerInfos K)).labelClosure_IATchn odrsuw_IATchn S ag hT hT' h ε G trivial q).1 hq) hc.val⟩
    have e : T'.countLabel z = T.countLabel z :=
      le_antisymm (Ctx.count_le z z (fun y h => h)
          (fun l ht => (IATchn.count_eq l (Or.inl ht) z).le) h hc.amb)
        (Ctx.count_ge z z rfl (fun l ht => (IATchn.count_eq l (Or.inr ht) z).ge) h hamb')
    rw [e]; exact hc.kc z hz hl
  | reidx S ag T T' hT hT' h ε G q hq =>
    have hamb' : T'.ambLe1 = true :=
      Ctx.ambLe1_fwd (fun l h => (Reindex.ambLe1_iff l).trans h) h hc.amb
    refine ⟨hT', hamb', fun z hz hl => ?_, le_of_eq_of_le
      (((odrsuw (ownerInfos K)).labelClosure_Reindex odrsuw_Reindex S ag hT hT' h ε G trivial q).1 hq) hc.val⟩
    have e : T'.countLabel z = T.countLabel z :=
      le_antisymm (Ctx.count_le z z (fun y h => h)
          (fun l ht => (Reindex.count_eq l (Or.inl ht) z).le) h hc.amb)
        (Ctx.count_ge z z rfl (fun l ht => (Reindex.count_eq l (Or.inr ht) z).ge) h hamb')
    rw [e]; exact hc.kc z hz hl
  | iatcf S ag T T' hT hT' h ε G q hq =>
    have hamb' : T'.ambLe1 = true :=
      Ctx.ambLe1_fwd (fun l h => (IATchn.ambLe1_iff l).trans h) h hc.amb
    refine ⟨hT', hamb', fun z hz hl => ?_, le_of_eq_of_le
      (((odrsuw (ownerInfos K)).labelClosure_IATchn odrsuw_IATchn S ag hT hT' h ε G trivial q).2 hq) hc.val⟩
    have e : T'.countLabel z = T.countLabel z :=
      le_antisymm (Ctx.count_le z z (fun y h => h)
          (fun l ht => (IATchn.count_eq l (Or.inl ht) z).le) h hc.amb)
        (Ctx.count_ge z z rfl (fun l ht => (IATchn.count_eq l (Or.inr ht) z).ge) h hamb')
    rw [e]; exact hc.kc z hz hl
  | reidxf S ag T T' hT hT' h ε G q hq =>
    have hamb' : T'.ambLe1 = true :=
      Ctx.ambLe1_fwd (fun l h => (Reindex.ambLe1_iff l).trans h) h hc.amb
    refine ⟨hT', hamb', fun z hz hl => ?_, le_of_eq_of_le
      (((odrsuw (ownerInfos K)).labelClosure_Reindex odrsuw_Reindex S ag hT hT' h ε G trivial q).2 hq) hc.val⟩
    have e : T'.countLabel z = T.countLabel z :=
      le_antisymm (Ctx.count_le z z (fun y h => h)
          (fun l ht => (Reindex.count_eq l (Or.inl ht) z).le) h hc.amb)
        (Ctx.count_ge z z rfl (fun l ht => (Reindex.count_eq l (Or.inr ht) z).ge) h hamb')
    rw [e]; exact hc.kc z hz hl
  | ist S ag T T' hT hT' h hcl ε G q hq =>
    have hamb' : T'.ambLe1 = true := Ctx.ambLe1_fwd (fun l h => IST.ambLe1_fwd l h) h hc.amb
    refine ⟨hT', hamb', fun z hz hl => ?_, le_of_eq_of_le
      (((odrsuw (ownerInfos K)).labelClosure_IST odrsuw_IST S ag hT hT' h ε G hcl q).1 hq) hc.val⟩
    have e : T'.countLabel z = T.countLabel z :=
      le_antisymm (Ctx.count_le z z (fun y h => h) (fun l _ => IST.count_le l z) h hc.amb)
        (Ctx.count_ge z z rfl (fun l _ => IST.count_ge l hl) h hamb')
    rw [e]; exact hc.kc z hz hl
  | istf S ag T T' hT hT' h hcl ε G q hq =>
    have hamb' : T'.ambLe1 = true := Ctx.ambLe1_fwd (fun l h => IST.ambLe1_fwd l h) h hc.amb
    refine ⟨hT', hamb', fun z hz hl => ?_, le_of_eq_of_le
      (((odrsuw (ownerInfos K)).labelClosure_IST odrsuw_IST S ag hT hT' h ε G hcl q).2 hq) hc.val⟩
    have e : T'.countLabel z = T.countLabel z :=
      le_antisymm (Ctx.count_le z z (fun y h => h) (fun l _ => IST.count_le l z) h hc.amb)
        (Ctx.count_ge z z rfl (fun l _ => IST.count_ge l hl) h hamb')
    rw [e]; exact hc.kc z hz hl
  | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε G q b =>
    exact ⟨h.wf_fwd hf hT, (TIso.ambLe1_eq h).trans hc.amb, KC.tiso_fwd hf hag h hc.kc,
      le_of_eq_of_le (val_iso (odrsuw_i K) odrsuw_i_IsoInv S S' φ hf g ag ag' hag T T' h hT ε ε' hε G q b)
        hc.val⟩

theorem EqStep.invK_bwd {c c' : Config K} (h : EqStep c c') {v : K} (hc : InvK c' v) : InvK c v := by
  cases h with
  | own S ag ag' T ε G G' hm p b =>
    have hm' : ∀ y, ag' y ∈ G' ↔ ag y ∈ G := fun y => (hm y).symm
    refine ⟨hc.wf, hc.amb, KC.congr hm' hc.kc, le_of_eq_of_le ?_ hc.val⟩
    cases b
    · exact ((odrsuw (ownerInfos K)).labelClosure_Rb_eq_of_labels odrsuw_ownOnly ag ag' T ε
        (labelsOf_congr hm) p)
    · exact ((odrsuw (ownerInfos K)).labelClosure_Rf_eq_of_labels odrsuw_ownOnly ag ag' T ε
        (labelsOf_congr hm) p)
  | igc S ag T hT ε G i i' hi hi' p b =>
    have hm : ∀ y, (fun y => if ag y = i' then i else ag y) y ∈ G ↔ ag y ∈ G := fun y => by
      by_cases h : ag y = i' <;> simp [h, hi, hi']
    refine ⟨hc.wf, hc.amb, KC.congr hm hc.kc, le_of_eq_of_le ?_ hc.val⟩
    cases b
    · exact ((odrsuw (ownerInfos K)).labelClosure_IGC odrsuw_ownOnly S ag T hT ε G i i' hi hi' p).1.symm
    · exact ((odrsuw (ownerInfos K)).labelClosure_IGC odrsuw_ownOnly S ag T hT ε G i i' hi hi' p).2.symm
  | ind S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq =>
    have hout : ag none ∉ G := hc.kc.not_mem_of_count (Ix.two_le_sum_length _ _) c3
    have hamb : T.ambLe1 = true :=
      Ctx.ambLe1_bwd (fun l h => (IND.ambLe1_iff l).symm.trans h) h hc.amb
    refine ⟨hT, hamb, ?_, le_of_eq_of_le
      ((odrsuw_i_IND_out S y' ι ag hT hT' h ε hag hout c1 c2 c3 c4 c5 q).1 hq).symm hc.val⟩
    intro x hx hl
    have h1 : x ≠ none := by rintro rfl; exact hout hx
    have h2 : x ≠ some y' := by rintro rfl; exact hout (hag ▸ hx)
    have e : T'.countLabel (some x) = T.countLabel x :=
      le_antisymm (Ctx.count_le x (some x) (fun y h => Option.some.inj h)
        (fun l _ => IND.count_some_le l x) h hamb)
        (Ctx.count_ge x (some x) rfl (fun l _ => IND.count_some_ge l h1 h2) h hc.amb)
    rw [← e]; exact hc.kc (some x) hx hl
  | indf S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq hql =>
    have hout : ag none ∉ G := hc.kc.not_mem_of_count (Ix.two_le_sum_length _ _) c3
    have hamb : T.ambLe1 = true :=
      Ctx.ambLe1_bwd (fun l h => (IND.ambLe1_iff l).symm.trans h) h hc.amb
    refine ⟨hT, hamb, ?_, le_of_eq_of_le
      ((odrsuw_i_IND_out S y' ι ag hT hT' h ε hag hout c1 c2 c3 c4 c5 q).2 hq hql).symm hc.val⟩
    intro x hx hl
    have h1 : x ≠ none := by rintro rfl; exact hout hx
    have h2 : x ≠ some y' := by rintro rfl; exact hout (hag ▸ hx)
    have e : T'.countLabel (some x) = T.countLabel x :=
      le_antisymm (Ctx.count_le x (some x) (fun y h => Option.some.inj h)
        (fun l _ => IND.count_some_le l x) h hamb)
        (Ctx.count_ge x (some x) rfl (fun l _ => IND.count_some_ge l h1 h2) h hc.amb)
    rw [← e]; exact hc.kc (some x) hx hl
  | iat S ι κ ag T T' hT hT' h ε G c1 q hq =>
    have hamb : T.ambLe1 = true :=
      Ctx.ambLe1_bwd (fun l h => (IATdec.ambLe1_iff l).symm.trans h) h hc.amb
    refine ⟨hT, hamb, fun z hz hl => ?_, le_of_eq_of_le
      (((odrsuw (ownerInfos K)).labelClosure_IATdec odrsuw_IATdec S ι κ ag hT hT' h ε G c1 q).1 hq).symm
        hc.val⟩
    have e : T'.countLabel z = T.countLabel z :=
      le_antisymm (Ctx.count_le z z (fun y h => h)
          (fun l ht => (IATdec.count_eq l (Or.inl ht) z).le) h hamb)
        (Ctx.count_ge z z rfl (fun l ht => (IATdec.count_eq l (Or.inr ht) z).ge) h hc.amb)
    rw [← e]; exact hc.kc z hz hl
  | iatf S ι κ ag T T' hT hT' h ε G c1 q hq =>
    have hamb : T.ambLe1 = true :=
      Ctx.ambLe1_bwd (fun l h => (IATdec.ambLe1_iff l).symm.trans h) h hc.amb
    refine ⟨hT, hamb, fun z hz hl => ?_, le_of_eq_of_le
      (((odrsuw (ownerInfos K)).labelClosure_IATdec odrsuw_IATdec S ι κ ag hT hT' h ε G c1 q).2 hq).symm
        hc.val⟩
    have e : T'.countLabel z = T.countLabel z :=
      le_antisymm (Ctx.count_le z z (fun y h => h)
          (fun l ht => (IATdec.count_eq l (Or.inl ht) z).le) h hamb)
        (Ctx.count_ge z z rfl (fun l ht => (IATdec.count_eq l (Or.inr ht) z).ge) h hc.amb)
    rw [← e]; exact hc.kc z hz hl
  | iatc S ag T T' hT hT' h ε G q hq =>
    have hamb : T.ambLe1 = true :=
      Ctx.ambLe1_bwd (fun l h => (IATchn.ambLe1_iff l).symm.trans h) h hc.amb
    refine ⟨hT, hamb, fun z hz hl => ?_, le_of_eq_of_le
      (((odrsuw (ownerInfos K)).labelClosure_IATchn odrsuw_IATchn S ag hT hT' h ε G trivial q).1 hq).symm
        hc.val⟩
    have e : T'.countLabel z = T.countLabel z :=
      le_antisymm (Ctx.count_le z z (fun y h => h)
          (fun l ht => (IATchn.count_eq l (Or.inl ht) z).le) h hamb)
        (Ctx.count_ge z z rfl (fun l ht => (IATchn.count_eq l (Or.inr ht) z).ge) h hc.amb)
    rw [← e]; exact hc.kc z hz hl
  | reidx S ag T T' hT hT' h ε G q hq =>
    have hamb : T.ambLe1 = true :=
      Ctx.ambLe1_bwd (fun l h => (Reindex.ambLe1_iff l).symm.trans h) h hc.amb
    refine ⟨hT, hamb, fun z hz hl => ?_, le_of_eq_of_le
      (((odrsuw (ownerInfos K)).labelClosure_Reindex odrsuw_Reindex S ag hT hT' h ε G trivial q).1 hq).symm
        hc.val⟩
    have e : T'.countLabel z = T.countLabel z :=
      le_antisymm (Ctx.count_le z z (fun y h => h)
          (fun l ht => (Reindex.count_eq l (Or.inl ht) z).le) h hamb)
        (Ctx.count_ge z z rfl (fun l ht => (Reindex.count_eq l (Or.inr ht) z).ge) h hc.amb)
    rw [← e]; exact hc.kc z hz hl
  | iatcf S ag T T' hT hT' h ε G q hq =>
    have hamb : T.ambLe1 = true :=
      Ctx.ambLe1_bwd (fun l h => (IATchn.ambLe1_iff l).symm.trans h) h hc.amb
    refine ⟨hT, hamb, fun z hz hl => ?_, le_of_eq_of_le
      (((odrsuw (ownerInfos K)).labelClosure_IATchn odrsuw_IATchn S ag hT hT' h ε G trivial q).2 hq).symm
        hc.val⟩
    have e : T'.countLabel z = T.countLabel z :=
      le_antisymm (Ctx.count_le z z (fun y h => h)
          (fun l ht => (IATchn.count_eq l (Or.inl ht) z).le) h hamb)
        (Ctx.count_ge z z rfl (fun l ht => (IATchn.count_eq l (Or.inr ht) z).ge) h hc.amb)
    rw [← e]; exact hc.kc z hz hl
  | reidxf S ag T T' hT hT' h ε G q hq =>
    have hamb : T.ambLe1 = true :=
      Ctx.ambLe1_bwd (fun l h => (Reindex.ambLe1_iff l).symm.trans h) h hc.amb
    refine ⟨hT, hamb, fun z hz hl => ?_, le_of_eq_of_le
      (((odrsuw (ownerInfos K)).labelClosure_Reindex odrsuw_Reindex S ag hT hT' h ε G trivial q).2 hq).symm
        hc.val⟩
    have e : T'.countLabel z = T.countLabel z :=
      le_antisymm (Ctx.count_le z z (fun y h => h)
          (fun l ht => (Reindex.count_eq l (Or.inl ht) z).le) h hamb)
        (Ctx.count_ge z z rfl (fun l ht => (Reindex.count_eq l (Or.inr ht) z).ge) h hc.amb)
    rw [← e]; exact hc.kc z hz hl
  | ist S ag T T' hT hT' h hcl ε G q hq =>
    have hamb : T.ambLe1 = true := Ctx.ambLe1_bwd (fun l h => IST.ambLe1_bwd l h) h hc.amb
    refine ⟨hT, hamb, fun z hz hl => ?_, le_of_eq_of_le
      (((odrsuw (ownerInfos K)).labelClosure_IST odrsuw_IST S ag hT hT' h ε G hcl q).1 hq).symm hc.val⟩
    have e : T'.countLabel z = T.countLabel z :=
      le_antisymm (Ctx.count_le z z (fun y h => h) (fun l _ => IST.count_le l z) h hamb)
        (Ctx.count_ge z z rfl (fun l _ => IST.count_ge l hl) h hc.amb)
    rw [← e]; exact hc.kc z hz hl
  | istf S ag T T' hT hT' h hcl ε G q hq =>
    have hamb : T.ambLe1 = true := Ctx.ambLe1_bwd (fun l h => IST.ambLe1_bwd l h) h hc.amb
    refine ⟨hT, hamb, fun z hz hl => ?_, le_of_eq_of_le
      (((odrsuw (ownerInfos K)).labelClosure_IST odrsuw_IST S ag hT hT' h ε G hcl q).2 hq).symm hc.val⟩
    have e : T'.countLabel z = T.countLabel z :=
      le_antisymm (Ctx.count_le z z (fun y h => h) (fun l _ => IST.count_le l z) h hamb)
        (Ctx.count_ge z z rfl (fun l _ => IST.count_ge l hl) h hc.amb)
    rw [← e]; exact hc.kc z hz hl
  | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε G q b =>
    exact ⟨hT, (TIso.ambLe1_eq h).symm.trans hc.amb, KC.tiso_bwd hf hag h hc.kc,
      le_of_eq_of_le (val_iso (odrsuw_i K) odrsuw_i_IsoInv S S' φ hf g ag ag' hag T T' h hT ε ε' hε G q b).symm
        hc.val⟩

theorem OrbitStep.invK {c c' : Config K} (h : OrbitStep c c') {v : K} (hc : InvK c v) :
    InvK c' v := by
  cases h with
  | eq h => exact EqStep.invK_fwd h hc
  | eq' h => exact EqStep.invK_bwd h hc
  | sub S ag T hT ε G H hH p b =>
    refine ⟨hc.wf, hc.amb, fun y hy hl => hc.kc y (hH hy) hl, le_trans ?_ hc.val⟩
    cases b
    · exact (odrsuw (ownerInfos K)).labelClosure_Rb_mono ag T ε hH p
    · exact (odrsuw (ownerInfos K)).labelClosure_Rf_mono ag T ε hH p
  | pam S ι ag y T T' hT hT' h ε G q hl hq hy c1 r hr =>
    exfalso
    have hne : h.locals ≠ [] := fun he => by rw [he] at hl; simp at hl
    obtain ⟨l, hlm⟩ := List.exists_mem_of_ne_nil _ hne
    have hlab : CAM.label l.2.2 = y := by
      have := List.mem_map_of_mem (f := fun l => CAM.label l.2.2) hlm
      rw [hl, List.mem_singleton] at this; exact this
    have h2 := CAM.two_le l.2.2
    rw [hlab] at h2
    exact hc.kc y hy h2 c1
  | cam S ι ag y T T' hT hT' h ε G q hl hq hy c1 =>
    exfalso
    have hne : h.locals ≠ [] := fun he => by rw [he] at hl; simp at hl
    obtain ⟨l, hlm⟩ := List.exists_mem_of_ne_nil _ hne
    have hlab : CAM.label l.2.2 = y := by
      have := List.mem_map_of_mem (f := fun l => CAM.label l.2.2) hlm
      rw [hl, List.mem_singleton] at this; exact this
    have h2 := CAM.two_le l.2.2
    rw [hlab] at h2
    exact hc.kc y hy h2 c1

theorem Deriv.invK {c c' : Config K} (h : Deriv c c') {v : K} (hc : InvK c v) : InvK c' v := by
  induction h with
  | refl => exact hc
  | tail _ hs ih => exact OrbitStep.invK hs ih

/-! ### The bounds -/

theorem val_odrsuw_le_odrsuw_i (c : Config K) : c.val (odrsuw (ownerInfos K)) ≤ c.val (odrsuw_i K) := by
  rcases c with ⟨S, ag, T, ε, G, p, b⟩
  cases b
  · exact (odrsuw (ownerInfos K)).le_labelClosure_Rb_self ag T ε odrsuw_ownOnly p
  · exact (odrsuw (ownerInfos K)).le_labelClosure_Rf_self ag T ε odrsuw_ownOnly p

/-- **the orbit bound of the class**: the orbit of a configuration without complete-information
nodes of the group stays below variant 8 at the start -/
theorem orbitK_le {c c' : Config K} (hwf : c.T.WF) (hamb : c.T.ambLe1 = true)
    (hkc : KC c.ag c.G c.T) (hd : Deriv c c') : c'.val (odrsuw (ownerInfos K)) ≤ c.val (odrsuw_i K) :=
  (val_odrsuw_le_odrsuw_i c').trans (Deriv.invK hd ⟨hwf, hamb, hkc, le_rfl⟩).val

theorem odrsuw_h_val_le_odrsuw_i {c : Config K} (hwf : c.T.WF) (hamb : c.T.ambLe1 = true)
    (hkc : KC c.ag c.G c.T) : c.val (odrsuw_h K) ≤ c.val (odrsuw_i K) := by
  rw [odrsuw_h_val]
  obtain ⟨c', hd, hx⟩ := (orbitMax_spec hasMax c).1
  rw [hx]; exact orbitK_le hwf hamb hkc hd

/-- a value of variant 6 on the orbit is a lower bound for variant 10 -/
theorem le_odrsuw_h_of_deriv {c c' : Config K} (hd : Deriv c c') : c'.val (odrsuw (ownerInfos K)) ≤ c.val (odrsuw_h K) := by
  rw [odrsuw_h_val]; exact le_orbitMax hasMax ⟨c', hd, rfl⟩

theorem le_odrspuw_h_of_deriv {c c' : Config K} (hd : Deriv c c') :
    c'.val (odrspuw (ownerInfos K)) ≤ c.val (odrspuw_h K) := by
  rw [show (odrspuw_h K) = RF.subself (odrspuw (ownerInfos K)) from rfl, RF.subself_val]
  exact le_orbitMaxOf hasMax_odrspuw ⟨c', hd, rfl⟩

section api
variable {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O)
  [DecidablePred ε] (G : Group I)

theorem odrsuw_h_Rb_le_odrsuw_i (hT : T.WF) (hamb : T.ambLe1 = true) (hkc : KC ag G T) (p : Path T) :
    (odrsuw_h K).Rb S ag T ε G p ≤ (odrsuw_i K).Rb S ag T ε G p :=
  odrsuw_h_val_le_odrsuw_i (c := Config.mk S ag T ε G p false) hT hamb hkc

theorem odrsuw_h_Rf_le_odrsuw_i (hT : T.WF) (hamb : T.ambLe1 = true) (hkc : KC ag G T) (p : Path T) :
    (odrsuw_h K).Rf S ag T ε G p ≤ (odrsuw_i K).Rf S ag T ε G p :=
  odrsuw_h_val_le_odrsuw_i (c := Config.mk S ag T ε G p true) hT hamb hkc

/-- **on the class, a group with one information set gets variant 6's values from variant 10** -/
theorem odrsuw_h_Rb_eq_odrsuw_of_card (hT : T.WF) (hamb : T.ambLe1 = true) (hkc : KC ag G T)
    (hc : (labelsOf ag G).card ≤ 1) (p : Path T) :
    (odrsuw_h K).Rb S ag T ε G p = (odrsuw (ownerInfos K)).Rb S ag T ε G p := by
  refine le_antisymm ((odrsuw_h_Rb_le_odrsuw_i S ag T ε G hT hamb hkc p).trans (le_of_eq ?_))
    (odrsuw_below_odrsuw_h (Config.mk S ag T ε G p false))
  exact (odrsuw (ownerInfos K)).labelClosure_Rb_card odrsuw_ownOnly (odrsuw_tame _) ag T ε hc p

theorem odrsuw_h_Rf_eq_odrsuw_of_card (hT : T.WF) (hamb : T.ambLe1 = true) (hkc : KC ag G T)
    (hc : (labelsOf ag G).card ≤ 1) (p : Path T) :
    (odrsuw_h K).Rf S ag T ε G p = (odrsuw (ownerInfos K)).Rf S ag T ε G p := by
  refine le_antisymm ((odrsuw_h_Rf_le_odrsuw_i S ag T ε G hT hamb hkc p).trans (le_of_eq ?_))
    (odrsuw_below_odrsuw_h (Config.mk S ag T ε G p true))
  exact (odrsuw (ownerInfos K)).labelClosure_Rf_card odrsuw_ownOnly (odrsuw_tame _) ag T ε hc p

theorem odrspuw_h_Rb_le_odrsuw_of_card (hT : T.WF) (hamb : T.ambLe1 = true) (hkc : KC ag G T)
    (hc : (labelsOf ag G).card ≤ 1) (p : Path T) :
    (odrspuw_h K).Rb S ag T ε G p ≤ (odrsuw (ownerInfos K)).Rb S ag T ε G p :=
  (odrspuw_h_le_odrsuw_h (Config.mk S ag T ε G p false) hT).trans
    (le_of_eq (odrsuw_h_Rb_eq_odrsuw_of_card S ag T ε G hT hamb hkc hc p))

theorem odrspuw_h_Rf_eq_odrsuw_of_card (hT : T.WF) (hamb : T.ambLe1 = true) (hkc : KC ag G T)
    (hc : (labelsOf ag G).card ≤ 1) (p : Path T) :
    (odrspuw_h K).Rf S ag T ε G p = (odrsuw (ownerInfos K)).Rf S ag T ε G p :=
  (odrspuw_h_Rf_eq S ag T ε G p).trans (odrsuw_h_Rf_eq_odrsuw_of_card S ag T ε G hT hamb hkc hc p)

end api

end OrbitB

end Responsibility

import Responsibility.Results.Sweep12C

/-!
# Round 4 (agent C): odrsuw.ck and odrsuw.xky satisfy (AMF), (AMFa), (AMFf), (CAM), (LocPos)

The forward part of odrsuw.ck (`odrsuw_ck`) is the atom maximum of variant 6's forward part (the
(NUR) correction keeps the forward part); odrsuw.xky (`odrsuw_xky`) has the same forward part
(`odrsuw_xky_RfEq_odrsuw_ck`).  The proofs of `odrsuw_t_AMF` (`Results/GapsBAMF_odrsuw_t.lean`) and `odrsuw_t_CAM`
(`Results/Cap.lean`) for the atom closure bound the value of every union of atoms of the new
tree by the value of a single atom of the old tree (the atom of the evaluated or rewritten
label) or of the empty set, so they apply verbatim to the atom maximum, whose family consists
of the single atoms and the empty set (`atomFam_subset_atomSets` on the new side,
`le_atomMax_Rf` on the old side).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {S : Sig} {O : Type}

open GapsB

/-- **odrsuw.ck satisfies (AMF)** -/
theorem odrsuw_ck_AMF : (odrsuw_ck (K := K)).AMF := by
  intro I O _ S ag T T' hT hT' h ε _ G q hq
  obtain ⟨y, hy⟩ : ∃ y, q.subtree.label? = some y := by
    cases e : q.subtree with
    | decision y _ => exact ⟨y, rfl⟩
    | _ => rw [e] at hq; simp [GTree.isDecision] at hq
  have h0 : 0 ≤ (odrsuw_ck (K := K)).Rf S ag T ε G (h.back AMF.bk q) :=
    (Rf_odrsuw_nonneg ownerInfo (agFict ag ∅) {none} ε _).trans
      (odrsuw_c.le_atomMax_Rf ag T ε empty_mem_atomFam _)
  refine (odrsuw_c (K := K)).atomMax_Rf_le ag T' ε fun M hM₀ => ?_
  have hM := atomFam_subset_atomSets hM₀
  show Rf_odrsuw ownerInfo (agFict ag M) {none} ε T' q ≤ (odrsuw_ck (K := K)).Rf S ag T ε G (h.back AMF.bk q)
  by_cases hyM : y ∈ M
  swap
  · rw [Rf_odrsuw_eq_zero_of_not_mem ownerInfo (agFict ag M) {none} ε q fun z hz hzM => by
      rw [hy, Option.some.injEq] at hz
      subst hz
      exact hyM ((agFict_mem_iff ag M _).1 hzM)]
    exact h0
  have hyL : y ∈ labelsOf ag G := (mem_atomSets.1 hM).1 hyM
  -- the old atom of `y` is a union of atoms of the new tree
  have hA_T' : atomOf ag T G y ∈ atomSets ag T' G :=
    mem_atomSets.2 ⟨atomOf_subset_labelsOf y, fun pr hpr he =>
      (mem_atomSets.1 (atomOf_mem_atomSets (ag := ag) (T := T) (G := G) y)).2 pr
        (AMF_nestPairs_sub h pr.1 pr.2 hpr) he⟩
  have hA'A : atomOf ag T' G y ⊆ atomOf ag T G y := atomOf_subset hA_T' (self_mem_atomOf hyL)
  have hA'M : atomOf ag T' G y ⊆ M := atomOf_subset hM hyM
  have hyA' : y ∈ atomOf ag T' G y := self_mem_atomOf hyL
  -- step 1: antitonicity
  have s1 : Rf_odrsuw ownerInfo (agFict ag M) {none} ε T' q ≤
      Rf_odrsuw ownerInfo (agFict ag (atomOf ag T' G y)) {none} ε T' q :=
    Rf_odrsuw_le_sub (agFict ag M) {none} (agFict ag (atomOf ag T' G y)) {none} ε hT' hy
      ((agFict_mem_iff ag _ y).2 hyA')
      fun z hz => (agFict_mem_iff ag M z).2 (hA'M ((agFict_mem_iff ag _ z).1 hz))
  -- step 2: locality
  have hcl' := (mem_atomSets.1 (atomOf_mem_atomSets (ag := ag) (T := T') (G := G) y)).2
  have s2 : Rf_odrsuw ownerInfo (agFict ag (atomOf ag T' G y)) {none} ε T' q =
      Rf_odrsuw ownerInfo (agFict ag (atomOf ag T G y)) {none} ε T' q := by
    refine Rf_odrsuw_congr_near ε hy fun x hx z hz => ?_
    rw [agFict_mem_iff, agFict_mem_iff]
    refine ⟨fun h' => hA'A h', fun hzA => ?_⟩
    by_cases hzy : z = y
    · rw [hzy]; exact hyA'
    have hag : ag z = ag y := atomOf_same_agent ag T G hyL hzA
    obtain ⟨child, hxc⟩ := GTree.exists_decision_of_label hx
    rcases hz with hz | hz
    · -- `z` above a node of label `y`
      have hyx : y ∈ x.subtree.decLabels := by
        rw [hxc]; exact GTree.mem_decLabels_decision.2 (Or.inl rfl)
      have hpr := Path.decLabelsAlong_nested x hz hyx
      exact (hcl' (z, y) hpr hag).2 hyA'
    · -- `z` below a node of label `y`
      rw [hxc] at hz
      rcases GTree.mem_decLabels_decision.1 hz with e | ⟨a, ha⟩
      · exact absurd e hzy
      have hpr : (y, z) ∈ x.subtree.nestPairs := by
        rw [hxc]; exact GTree.mem_nestPairs_decision.2 ⟨a, Or.inl ⟨rfl, ha⟩⟩
      exact (hcl' (y, z) (GTree.nestPairs_subtree x hpr) hag.symm).1 hyA'
  -- step 3: variant 6's (AMF)
  have s3 := odrsuw_AMF S (agFict ag (atomOf ag T G y)) hT hT' h ε {none} q hq
  -- step 4: the old atom is a union of atoms of the old tree
  have s4 := (odrsuw_c (K := K)).le_atomMax_Rf ag T ε
    (mem_atomFam.2 (Or.inr ⟨y, hyL, rfl⟩) : atomOf ag T G y ∈ atomFam ag T G) (h.back AMF.bk q)
  exact s1.trans (s2.le.trans (s3.trans s4))

/-- **odrsuw.ck satisfies (CAM)** -/
theorem odrsuw_ck_CAM : (odrsuw_ck (K := K)).CAM := by
  intro I O _ S ι ag y T T' hT hT' h ε _ G q hlab hloc hy hc1
  obtain ⟨e, child, hq, hb⟩ := CAM.setup h q hlab hloc
  have hqlab : q.subtree.label? = some none := by rw [hq]; rfl
  have hci : ∀ q' : Path T', q'.subtree.label? = some none → q' = q := fun q' hq' =>
    CAM.cls_new (y := y) ag G h q hloc hqlab q' ((ownerInfo_mem_cls _ G hqlab q').2 hq')
  show (odrsuw_c (K := K)).atomMax.Rf (S.addLabel ι) (fun z : Option S.Y => z.elim (ag y) ag) T' ε G q ≤
    (odrsuw_c (K := K)).atomMax.Rf S ag T ε G (h.back CAM.bk q)
  refine RF.atomMax_Rf_le (odrsuw_c (K := K)) (S := S.addLabel ι)
    (fun z : Option S.Y => z.elim (ag y) ag) T' ε (G := G) (p := q) fun M' hM'₀ => ?_
  have hM' := atomFam_subset_atomSets hM'₀
  by_cases hnone : (none : Option S.Y) ∈ M'
  · obtain ⟨M, hM, hyM, hMag⟩ : ∃ M ∈ atomFam ag T G, y ∈ M ∧ ∀ z ∈ M, ag z = ag y :=
      ⟨atomOf ag T G y, mem_atomFam.2 (Or.inr ⟨y, mem_labelsOf.2 hy, rfl⟩), self_mem_atomOf (mem_labelsOf.2 hy),
        fun z hz => ag_eq_of_mem_atomOf' ag T hy hz⟩
    obtain ⟨M₂, hM₂⟩ : ∃ M₂ : Finset (Option S.Y), ∀ z, z ∈ M₂ ↔ z.elim True (· ∈ M) := by
      refine ⟨insert none (M.map ⟨some, Option.some_injective _⟩), fun z => ?_⟩
      cases z with
      | none => simp
      | some w => simp
    -- below `q`, the atom of `y` lies in `M'`
    have hsub : ∀ z, Occ z q.subtree →
        agFict (fun z : Option S.Y => z.elim (ag y) ag) M₂ z ∈ ({none} : Finset (Option I)) →
        agFict (fun z : Option S.Y => z.elim (ag y) ag) M' z ∈ ({none} : Finset (Option I)) := by
      intro z hz hz2
      rw [agFict_mem_iff] at hz2 ⊢
      cases z with
      | none => exact hnone
      | some w =>
        have hwM : w ∈ M := by simpa using (hM₂ (some w)).1 hz2
        have hag : ag w = ag y := hMag w hwM
        rcases GTree.mem_decLabels_label hqlab (let ⟨q', hq'⟩ := hz; GTree.mem_decLabels_of_label q' hq') with
          hzn | hpair
        · cases hzn
        · have hpair' := GTree.nestPairs_subtree q hpair
          exact ((mem_atomSets.1 hM').2 _ hpair' (by simp [hag])).1 hnone
    have hle := Rf_odrsuw_le_of_below (agFict (fun z : Option S.Y => z.elim (ag y) ag) M') {none}
      (agFict (fun z : Option S.Y => z.elim (ag y) ag) M₂) {none} ε hT' q hqlab hci
      ((agFict_mem_iff _ _ _).2 hnone) ((agFict_mem_iff _ _ _).2 ((hM₂ none).2 trivial)) hsub
    have hown := (odrsuw_ownOnly _ (agFict (fun z : Option S.Y => z.elim (ag y) ag) M₂)
      (fun z : Option S.Y => z.elim (agFict ag M y) (agFict ag M))
      T' ε {none} {none} (fun z => by
        rw [agFict_mem_iff, hM₂]
        cases z with
        | none => simp [agFict, hyM]
        | some w => simp [agFict]) q).2
    have hcam := odrsuw_CAM S ι (agFict ag M) y hT hT' h ε {none} q hlab hloc
      ((agFict_mem_iff _ _ _).2 hyM) hc1
    have hcl := (odrsuw_c (K := K)).le_atomMax_Rf ag T ε hM (h.back CAM.bk q)
    exact hle.trans (hown.trans_le (hcam.trans hcl))
  · have h0 : (odrsuw (ownerInfos K)).Rf _ (agFict (fun z : Option S.Y => z.elim (ag y) ag) M') T' ε
        {none} q = 0 :=
      odrsuw_rfNotMem _ _ _ T' ε {none} q fun z hz hzM => by
        rw [hqlab] at hz
        cases hz
        exact hnone ((agFict_mem_iff _ _ _).1 hzM)
    exact (le_of_eq h0).trans ((Rf_odrsuw_nonneg ownerInfo (agFict ag ∅) {none} ε _).trans
      (odrsuw_c.le_atomMax_Rf ag T ε empty_mem_atomFam _))

theorem odrsuw_ck_AMFa : (odrsuw_ck (K := K)).AMFa := fun S ag _ _ hT hT' d ε _ G q hq _ => odrsuw_ck_AMF S ag hT hT' d ε G q hq
theorem odrsuw_ck_AMFf : (odrsuw_ck (K := K)).AMFf := RF.AMFf_of_AMF _ odrsuw_ck_AMF

theorem odrsuw_xky_AMF : (odrsuw_xky K).AMF := RF.AMF_of_RfEq odrsuw_xky_RfEq_odrsuw_ck odrsuw_ck_AMF
theorem odrsuw_xky_AMFa : (odrsuw_xky K).AMFa := RF.AMFa_of_RfEq odrsuw_xky_RfEq_odrsuw_ck odrsuw_ck_AMFa
theorem odrsuw_xky_AMFf : (odrsuw_xky K).AMFf := RF.AMFf_of_RfEq odrsuw_xky_RfEq_odrsuw_ck odrsuw_ck_AMFf
theorem odrsuw_xky_CAM : (odrsuw_xky K).CAM := RF.CAM_of_RfEq odrsuw_xky_RfEq_odrsuw_ck odrsuw_ck_CAM

/-- **odrsuw.ck has (LocPos)**: the proof of `odrsuw_t_LocPos` with single atoms; an atom of the
whole tree containing `y` contains the atom of `y` in the subtree, and the atom of `y` in the
whole tree meets the labels of the subtree inside every atom of the subtree containing `y` -/
theorem odrsuw_ck_LocPos : (odrsuw_ck (K := K)).LocPos := by
  intro I O _ S ag T hT hpos ε _ G p y hy hG hc
  have hwfs := hT.subtree p
  have hyL : y ∈ labelsOf ag G := mem_labelsOf.2 hG
  show (atomFam ag T G).sup' ⟨∅, empty_mem_atomFam⟩
      (fun M => Rf_odrsuw ownerInfo (agFict ag M) {none} ε T p) =
    (atomFam ag p.subtree G).sup' ⟨∅, empty_mem_atomFam⟩
      (fun M => Rf_odrsuw ownerInfo (agFict ag M) {none} ε p.subtree .here)
  rw [Finset.sup'_congr ⟨∅, empty_mem_atomFam⟩ rfl fun M _ =>
    Rf_odrsuw_local (agFict ag M) {none} ε hT hpos p hy hc]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun M hM => ?_
    by_cases hyM : y ∈ M
    · have hMs := atomSets_subtree p (atomFam_subset_atomSets hM)
      refine le_trans ?_ (Finset.le_sup' (fun M => Rf_odrsuw ownerInfo (agFict ag M) {none} ε p.subtree .here)
        (mem_atomFam.2 (Or.inr ⟨y, hyL, rfl⟩) : atomOf ag p.subtree G y ∈ atomFam ag p.subtree G))
      exact Rf_odrsuw_root_mono ag ε hwfs hy (atomOf ag p.subtree G y) M fun _ =>
        ⟨self_mem_atomOf hyL, fun z _ hz => atomOf_subset hMs hyM hz⟩
    · refine le_trans ?_ (Finset.le_sup' (fun M => Rf_odrsuw ownerInfo (agFict ag M) {none} ε p.subtree .here)
        (empty_mem_atomFam (ag := ag) (T := p.subtree) (G := G)))
      exact Rf_odrsuw_root_mono ag ε hwfs hy ∅ M fun h' => absurd h' hyM
  · refine Finset.sup'_le _ _ fun M' hM'₀ => ?_
    have hM' := atomFam_subset_atomSets hM'₀
    have hM0 : atomOf ag T G y ∈ atomFam ag T G := mem_atomFam.2 (Or.inr ⟨y, hyL, rfl⟩)
    refine le_trans ?_ (Finset.le_sup' (fun M => Rf_odrsuw ownerInfo (agFict ag M) {none} ε p.subtree .here) hM0)
    refine Rf_odrsuw_root_mono ag ε hwfs hy _ _ fun hyM' => ⟨self_mem_atomOf hyL, fun z hz hz0 => ?_⟩
    have hag : ag z = ag y := atomOf_same_agent ag T G hyL hz0
    by_cases hzy : z = y
    · rw [hzy]; exact hyM'
    · exact ((mem_atomSets.1 hM').2 (y, z) (nest_root hy hz hzy) hag.symm).1 hyM'

theorem odrsuw_xky_LocPos : (odrsuw_xky K).LocPos := RF.LocPos_of_RfEq odrsuw_xky_RfEq_odrsuw_ck odrsuw_ck_LocPos

end Responsibility

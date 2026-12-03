import Responsibility.Results.Prop2
import Responsibility.Results.Family
import Responsibility.Results.GlobalSim

set_option linter.unusedSectionVars false

/-!
# Variant 5 satisfies (IOAci)

Turning a complete-information decision node of a non-member into an ambiguity node
exchanges the others' choice at that node for a possibility of the ambiguity node.  For the
scenario maximum of `R_b^5`, which sits outside the path sum, the scenarios of the two trees
have to correspond *globally*: a scenario of the new tree (profile `τ'`, resolution with
possibility `i` at the converted node) is matched by the old scenario with `τ' y := i`, and a
scenario of the old tree by the new resolution choosing `τ y`.  `Ctx.gdomM`/`Ctx.gdom'` build
these correspondences along a derivation over `SigHom.id` (combining the profiles of the
subtrees with `exists_combine_profile`); the classes of the paper's information model
correspond under the back map (labels are preserved and the back map is onto the positions
with labels of the new tree), so the per-scenario risk terms agree and the path sums are equal
scenario by scenario.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Global scenario correspondences along derivations over `SigHom.id` -/

section global
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

/-- every scenario of the new tree is matched by one of the old tree, with the others'
profile changed only at `M`-labels occurring in the old tree, such that the likelihoods agree
at all positions (`f` maps positions of the new tree to positions of the old one) -/
def GDomM (M : S.Y → Prop) {T T' : GTree S O K} (f : Path T' → Path T) : Prop :=
  ∀ (τ' : Profile S) (r' : Res T'), ∃ (τ : Profile S) (r : Res T),
    (∀ y, τ y ≠ τ' y → M y ∧ Occ y T) ∧
    ∀ (σ : Profile S) (q' : Path T'), likeAt ag G ε σ τ' T' r' q' = likeAt ag G ε σ τ T r (f q')

/-- the converse: every scenario of the old tree is matched by one of the new tree with the
same others' profile -/
def GDom' {T T' : GTree S O K} (f : Path T' → Path T) : Prop :=
  ∀ (τ : Profile S) (r : Res T), ∃ r' : Res T',
    ∀ (σ : Profile S) (q' : Path T'), likeAt ag G ε σ τ T' r' q' = likeAt ag G ε σ τ T r (f q')

variable {L : GTree S O K → GTree S O K → Type}
  (bk : ∀ {t t' : GTree S O K}, L t t' → Path t' → Path t)

theorem Ctx.back_here (hroot : ∀ {t t' : GTree S O K} (l : L t t'), bk l .here = .here) :
    ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'), h.back bk .here = .here
  | _, _, .outcome _ => rfl
  | _, _, .here l => hroot l
  | _, _, .decision _ _ => rfl
  | _, _, .ambiguity _ _ => rfl
  | _, _, .chance _ _ _ => rfl

theorem Ctx.gdomM (hroot : ∀ {t t' : GTree S O K} (l : L t t'), bk l .here = .here) (M : S.Y → Prop) :
    ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'),
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM M t →
        GDomM ag G ε M (bk l)) →
      T.WF → UniqM M T → GDomM ag G ε M (h.back bk)
  | _, _, .outcome o, _, _, _ => fun τ' r' =>
      ⟨τ', (), fun _ h => absurd rfl h, fun σ q' => by
        cases q' with
        | here => rfl
        | cons s _ => cases s⟩
  | _, _, .here l, hL, hwf, hU => hL l List.mem_cons_self hwf hU
  | _, _, .decision y hc, hL, hwf, hU => fun τ' r' => by
      choose τ r hτ hl using fun a => Ctx.gdomM hroot M (hc a)
        (fun l hl => hL l (List.mem_flatMap.2 ⟨a, Ix.mem_elems _ a, hl⟩)) (hwf.decision a)
        (hU.step (.dec a)) τ' (r' a)
      obtain ⟨τ₀, h₁, h₂⟩ := exists_combine_profile _ M τ' τ hτ (fun i j y' hM hi hj => by
        obtain ⟨q, hq⟩ := hi
        obtain ⟨q', hq'⟩ := hj
        have := hU y' hM (.cons (.dec i) q) (.cons (.dec j) q') hq hq'
        exact Step.dec.inj (Path.cons.inj this).1)
      have hy : τ₀ y = τ' y := by
        by_contra hne
        obtain ⟨hM, a, q, hq⟩ := h₁ y hne
        have := hU y hM .here (.cons (.dec a) q) rfl hq
        cases this
      refine ⟨τ₀, fun a => r a, fun y' hy' => ?_, fun σ q' => ?_⟩
      · obtain ⟨hM, a, ha⟩ := h₁ y' hy'
        exact ⟨hM, Occ.of_step (.dec a) ha⟩
      · cases q' with
        | here =>
          show like ag G ε σ τ' (.decision y _) r' = like ag G ε σ τ₀ (.decision y _) (fun a => r a)
          simp only [like]
          rw [hy]
          generalize (if ag y ∈ G then σ y else τ' y) = a
          have := hl a σ .here
          rw [likeAt_here, Ctx.back_here bk hroot, likeAt_here] at this
          exact this.trans (like_congr_labels ag G ε _ (fun y hy => ⟨rfl, (h₂ a y hy).symm⟩) _)
        | cons s q' =>
          cases s with
          | dec b =>
            exact (hl b σ q').trans
              (likeAt_congr_labels ag G ε _ (fun y hy => ⟨rfl, (h₂ b y hy).symm⟩) _ _)
  | _, _, .ambiguity κ hc, hL, hwf, hU => fun τ' r' => by
      obtain ⟨i, r'⟩ := r'
      choose τ r hτ hl using fun j => Ctx.gdomM hroot M (hc j)
        (fun l hl => hL l (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hl⟩)) (hwf.ambiguity j)
        (hU.step (.amb j)) τ' (r' j)
      obtain ⟨τ₀, h₁, h₂⟩ := exists_combine_profile _ M τ' τ hτ (fun i j y' hM hi hj => by
        obtain ⟨q, hq⟩ := hi
        obtain ⟨q', hq'⟩ := hj
        have := hU y' hM (.cons (.amb i) q) (.cons (.amb j) q') hq hq'
        exact Step.amb.inj (Path.cons.inj this).1)
      refine ⟨τ₀, (i, fun j => r j), fun y' hy' => ?_, fun σ q' => ?_⟩
      · obtain ⟨hM, j, hj⟩ := h₁ y' hy'
        exact ⟨hM, Occ.of_step (.amb j) hj⟩
      · cases q' with
        | here =>
          show like ag G ε σ τ' (.ambiguity κ _) (i, r') =
            like ag G ε σ τ₀ (.ambiguity κ _) (i, fun j => r j)
          simp only [like]
          have := hl i σ .here
          rw [likeAt_here, Ctx.back_here bk hroot, likeAt_here] at this
          exact this.trans (like_congr_labels ag G ε _ (fun y hy => ⟨rfl, (h₂ i y hy).symm⟩) _)
        | cons s q' =>
          cases s with
          | amb j =>
            exact (hl j σ q').trans
              (likeAt_congr_labels ag G ε _ (fun y hy => ⟨rfl, (h₂ j y hy).symm⟩) _ _)
  | _, _, .chance κ p hc, hL, hwf, hU => fun τ' r' => by
      choose τ r hτ hl using fun j => Ctx.gdomM hroot M (hc j)
        (fun l hl => hL l (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hl⟩)) (hwf.chance.2.2 j)
        (hU.step (.chn j)) τ' (r' j)
      obtain ⟨τ₀, h₁, h₂⟩ := exists_combine_profile _ M τ' τ hτ (fun i j y' hM hi hj => by
        obtain ⟨q, hq⟩ := hi
        obtain ⟨q', hq'⟩ := hj
        have := hU y' hM (.cons (.chn i) q) (.cons (.chn j) q') hq hq'
        exact Step.chn.inj (Path.cons.inj this).1)
      refine ⟨τ₀, fun j => r j, fun y' hy' => ?_, fun σ q' => ?_⟩
      · obtain ⟨hM, j, hj⟩ := h₁ y' hy'
        exact ⟨hM, Occ.of_step (.chn j) hj⟩
      · cases q' with
        | here =>
          show like ag G ε σ τ' (.chance κ p _) r' = like ag G ε σ τ₀ (.chance κ p _) (fun j => r j)
          simp only [like]
          congr 1
          refine List.map_congr_left fun j _ => ?_
          have := hl j σ .here
          rw [likeAt_here, Ctx.back_here bk hroot, likeAt_here] at this
          rw [this, like_congr_labels ag G ε _ (fun y hy => ⟨rfl, (h₂ j y hy).symm⟩) (r j)]
        | cons s q' =>
          cases s with
          | chn j =>
            exact (hl j σ q').trans
              (likeAt_congr_labels ag G ε _ (fun y hy => ⟨rfl, (h₂ j y hy).symm⟩) _ _)

theorem Ctx.gdom' (hroot : ∀ {t t' : GTree S O K} (l : L t t'), bk l .here = .here) :
    ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'),
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → GDom' ag G ε (bk l)) →
      GDom' ag G ε (h.back bk)
  | _, _, .outcome o, _ => fun τ r => ⟨(), fun σ q' => by
      cases q' with
      | here => rfl
      | cons s _ => cases s⟩
  | _, _, .here l, hL => hL l List.mem_cons_self
  | _, _, .decision y hc, hL => fun τ r => by
      choose r' hl using fun a => Ctx.gdom' hroot (hc a)
        (fun l hl => hL l (List.mem_flatMap.2 ⟨a, Ix.mem_elems _ a, hl⟩)) τ (r a)
      refine ⟨fun a => r' a, fun σ q' => ?_⟩
      cases q' with
      | here =>
        show like ag G ε σ τ (.decision y _) (fun a => r' a) = like ag G ε σ τ (.decision y _) r
        simp only [like]
        generalize (if ag y ∈ G then σ y else τ y) = a
        exact (likeAt_here ag G ε σ τ _ (r' a)).symm.trans ((hl a σ .here).trans
          (by rw [Ctx.back_here bk hroot]; exact likeAt_here ag G ε σ τ _ (r a)))
      | cons s q' =>
        cases s with
        | dec b => exact hl b σ q'
  | _, _, .ambiguity κ hc, hL => fun τ r => by
      obtain ⟨i, r⟩ := r
      choose r' hl using fun j => Ctx.gdom' hroot (hc j)
        (fun l hl => hL l (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hl⟩)) τ (r j)
      refine ⟨(i, fun j => r' j), fun σ q' => ?_⟩
      cases q' with
      | here =>
        show like ag G ε σ τ (.ambiguity κ _) (i, fun j => r' j) =
          like ag G ε σ τ (.ambiguity κ _) (i, r)
        simp only [like]
        exact (likeAt_here ag G ε σ τ _ (r' i)).symm.trans ((hl i σ .here).trans
          (by rw [Ctx.back_here bk hroot]; exact likeAt_here ag G ε σ τ _ (r i)))
      | cons s q' =>
        cases s with
        | amb j => exact hl j σ q'
  | _, _, .chance κ p hc, hL => fun τ r => by
      choose r' hl using fun j => Ctx.gdom' hroot (hc j)
        (fun l hl => hL l (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hl⟩)) τ (r j)
      refine ⟨fun j => r' j, fun σ q' => ?_⟩
      cases q' with
      | here =>
        show like ag G ε σ τ (.chance κ p _) (fun j => r' j) = like ag G ε σ τ (.chance κ p _) r
        simp only [like]
        congr 1
        refine List.map_congr_left fun j _ => ?_
        exact congrArg (p j * ·) ((likeAt_here ag G ε σ τ _ (r' j)).symm.trans ((hl j σ .here).trans
          (by rw [Ctx.back_here bk hroot]; exact likeAt_here ag G ε σ τ _ (r j))))
      | cons s q' =>
        cases s with
        | chn j => exact hl j σ q'

end global

/-! ### The local correspondences of (IOAci) -/

section localIOA
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

theorem IOA.bk_here {t t' : GTree S O K} (l : IOA t t') : IOA.bk l .here = .here := by
  cases l; rfl

theorem IOA.gdomM_local {t t' : GTree S O K} (l : IOA t t') (M : S.Y → Prop) (hM : M l.label)
    (hG : ag l.label ∉ G) (hwf : t.WF) : GDomM ag G ε M (IOA.bk l) := by
  cases l with
  | toAmb y child =>
    rintro τ' ⟨i, r'⟩
    have hG' : ag y ∉ G := hG
    have hfresh : ∀ a y', Occ y' (child a) → y' ≠ y := fun a y' hy' hne => by
      subst hne
      exact (occ_iff_countLabel_ne_zero y' (child a)).1 hy' (hwf.countLabel_child a)
    refine ⟨Function.update τ' y i, r', fun y' hy' => ?_, fun σ q' => ?_⟩
    · by_cases h : y' = y
      · subst h; exact ⟨hM, Occ.decision_self⟩
      · exact absurd (Function.update_of_ne h i τ') hy'
    · cases q' with
      | here =>
        show like ag G ε σ τ' (.ambiguity _ child) (i, r') =
          like ag G ε σ (Function.update τ' y i) (.decision y child) r'
        simp only [like]
        rw [ite_eq_right hG', Function.update_self]
        exact like_congr_labels ag G ε (child i)
          (fun y' hy' => ⟨rfl, (Function.update_of_ne (hfresh i y' hy') i τ').symm⟩) (r' i)
      | cons s q =>
        cases s with
        | amb a =>
          exact likeAt_congr_labels ag G ε (child a)
            (fun y' hy' => ⟨rfl, (Function.update_of_ne (hfresh a y' hy') i τ').symm⟩) (r' a) q

theorem IOA.gdom'_local {t t' : GTree S O K} (l : IOA t t') (hG : ag l.label ∉ G) :
    GDom' ag G ε (IOA.bk l) := by
  cases l with
  | toAmb y child =>
    intro τ r
    have hG' : ag y ∉ G := hG
    refine ⟨(τ y, r), fun σ q' => ?_⟩
    cases q' with
    | here =>
      show like ag G ε σ τ (.ambiguity _ child) (τ y, r) = like ag G ε σ τ (.decision y child) r
      simp only [like]
      rw [ite_eq_right hG']
    | cons s q =>
      cases s with
      | amb a => rfl

variable {T T' : GTree S O K}

/-- the global correspondences along a derivation of (IOAci) -/
theorem IOA.gdomM (hT : T.WF) (h : Ctx (SigHom.id S) IOA T T')
    (hcond : ∀ l ∈ h.locals, ag l.2.2.label ∉ G ∧ T.countLabel l.2.2.label = 1 ∧
      T'.countLabel l.2.2.label = 0) :
    GDomM ag G ε (fun y => ∃ x ∈ h.locals, x.2.2.label = y) (h.back IOA.bk) :=
  Ctx.gdomM ag G ε IOA.bk IOA.bk_here _ h
    (fun l hl hwf _ => IOA.gdomM_local ag G ε l _ ⟨_, hl, rfl⟩ (hcond _ hl).1 hwf) hT
    (IOA.uniq h fun x hx => (hcond x hx).2.1)

theorem IOA.gdom' (h : Ctx (SigHom.id S) IOA T T')
    (hcond : ∀ l ∈ h.locals, ag l.2.2.label ∉ G ∧ T.countLabel l.2.2.label = 1 ∧
      T'.countLabel l.2.2.label = 0) :
    GDom' ag G ε (h.back IOA.bk) :=
  Ctx.gdom' ag G ε IOA.bk IOA.bk_here h fun l hl => IOA.gdom'_local ag G ε l (hcond _ hl).1

/-- the back map is onto the positions carrying a label of the new tree -/
theorem IOA.surj (h : Ctx (SigHom.id S) IOA T T')
    (hcond : ∀ l ∈ h.locals, ag l.2.2.label ∉ G ∧ T.countLabel l.2.2.label = 1 ∧
      T'.countLabel l.2.2.label = 0) (q : Path T) (y : S.Y) (hy : Occ y T')
    (hq : q.subtree.label? = some y) :
    ∃ q' : Path T', h.back IOA.bk q' = q ∧ q'.subtree.label? = some y :=
  Ctx.back_surj IOA.bk (Occ · T') h
    (fun l hl q y hP hq => by
      cases l with
      | toAmb y₀ child =>
        cases q with
        | here =>
          simp only [Path.subtree_here, GTree.label?, Option.some.injEq] at hq
          subst hq
          exact absurd hP fun hocc => (occ_iff_countLabel_ne_zero _ T').1 hocc (hcond _ hl).2.2
        | cons s q =>
          cases s with
          | dec a => exact ⟨.cons (.amb a) q, rfl, hq⟩)
    q y hy hq

end localIOA

/-! ### The per-scenario risk terms correspond -/

section terms
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
variable {T T' : GTree S O K}

theorem riskZ_eq_zero_of_single (τ : Profile S) (r : Res T) (p : Path T) (s : Step p.subtree)
    (h : ∀ (y : S.Y) (a : S.Act y), s.actAt = some ⟨y, a⟩ → ∀ b : S.Act y, b = a) :
    riskZ ownerInfo ag G ε T τ r p s = 0 := by
  unfold riskZ
  cases hs : s.actAt with
  | none => rfl
  | some ya =>
    obtain ⟨y, a⟩ := ya
    simp only
    have hz : ∀ q : Path T, (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r q) -
        (pmin fun σ => likeAt ag G ε σ τ T r q) = 0 := fun q => by
      rw [sub_eq_zero]
      exact pmin_congr fun σ => by rw [← h y a hs (σ y), Function.update_eq_self]
    exact le_antisymm (cmax_le _ _ _ fun q _ => (hz q).le) ((hz p).symm.le.trans (self_le_cmax _ _ _ _ _))

/-- class maxima of corresponding position functions -/
theorem IOA.cmax_eq (h : Ctx (SigHom.id S) IOA T T')
    (hcond : ∀ l ∈ h.locals, ag l.2.2.label ∉ G ∧ T.countLabel l.2.2.label = 1 ∧
      T'.countLabel l.2.2.label = 0)
    (q' : Path T') {z : S.Y} (hq' : q'.subtree.label? = some z) {f : Path T → K} {f' : Path T' → K}
    (hf : ∀ q'' ∈ (ownerInfo : InfoModel I S O K).cls T' ag G q', f' q'' = f (h.back IOA.bk q'')) :
    cmax ownerInfo ag G T' q' f' = cmax ownerInfo ag G T (h.back IOA.bk q') f := by
  have hlab := Ctx.back_label IOA.bk h fun l _ q'' y hy => by
    cases l with
    | toAmb y₀ child =>
      cases q'' with
      | here => simp [GTree.label?] at hy
      | cons s q => cases s; exact hy
  have hb := hlab q' z hq'
  unfold cmax
  apply le_antisymm
  · refine lmax_le f' (List.ne_nil_of_mem ((ownerInfo : InfoModel I S O K).self_mem T' ag G q'))
      fun q'' hq'' => ?_
    rw [hf q'' hq'']
    exact le_lmax f ((ownerInfo_mem_cls ag G hb _).2
      (hlab q'' z ((ownerInfo_mem_cls ag G hq' q'').1 hq'')))
  · refine lmax_le f (List.ne_nil_of_mem ((ownerInfo : InfoModel I S O K).self_mem T ag G _))
      fun q hq => ?_
    obtain ⟨q'', hq''b, hq''l⟩ := IOA.surj ag G h hcond q z ⟨q', hq'⟩
      ((ownerInfo_mem_cls ag G hb q).1 hq)
    have hm : q'' ∈ (ownerInfo : InfoModel I S O K).cls T' ag G q' :=
      (ownerInfo_mem_cls ag G hq' q'').2 hq''l
    rw [← hq''b, ← hf q'' hm]
    exact le_lmax f' hm

variable {τ τ' : Profile S} {r : Res T} {r' : Res T'}

/-- the risk terms of corresponding steps agree, given scenarios that correspond at all
positions -/
theorem IOA.term_eq (h : Ctx (SigHom.id S) IOA T T')
    (hcond : ∀ l ∈ h.locals, ag l.2.2.label ∉ G ∧ T.countLabel l.2.2.label = 1 ∧
      T'.countLabel l.2.2.label = 0)
    (H : ∀ σ q'', likeAt ag G ε σ τ' T' r' q'' = likeAt ag G ε σ τ T r (h.back IOA.bk q''))
    (q' : Path T') {z : S.Y} (hq' : q'.subtree.label? = some z) (a : S.Act z) :
    (cmax ownerInfo ag G T' q' fun q'' =>
        (pmin fun σ => likeAt ag G ε (Function.update σ z a) τ' T' r' q'') -
          (pmin fun σ => likeAt ag G ε σ τ' T' r' q'')) =
      cmax ownerInfo ag G T (h.back IOA.bk q') fun q =>
        (pmin fun σ => likeAt ag G ε (Function.update σ z a) τ T r q) -
          (pmin fun σ => likeAt ag G ε σ τ T r q) :=
  IOA.cmax_eq ag G h hcond q' hq' fun q'' _ => by
    congr 1 <;> exact pmin_congr fun σ => H _ q''

/-- the path sums of the per-scenario risks agree -/
theorem IOA.pathSum_eq (hT : T.WF) (h : Ctx (SigHom.id S) IOA T T')
    (hcond : ∀ l ∈ h.locals, ag l.2.2.label ∉ G ∧ T.countLabel l.2.2.label = 1 ∧
      T'.countLabel l.2.2.label = 0)
    (H : ∀ σ q'', likeAt ag G ε σ τ' T' r' q'' = likeAt ag G ε σ τ T r (h.back IOA.bk q''))
    (q' : Path T') :
    pathSum ag G T' (riskZ ownerInfo ag G ε T' τ' r') q' =
      pathSum ag G T (riskZ ownerInfo ag G ε T τ r) (h.back IOA.bk q') := by
  have hs := IOA.simSpecIM (ag := ag) (G := G) (ε := ε) hT h hcond
  refine hs.pathSum_eq _ _ (fun q' s s' y a _ hs1 hs2 => ?_)
    (fun q s hsing => riskZ_eq_zero_of_single ag G ε τ r q s hsing) q'
  have hy := Step.label_of_actAt s' hs2
  unfold riskZ
  rw [hs1, hs2]
  simp only
  exact (IOA.term_eq ag G ε h hcond H q' hy a).symm

end terms

/-! ### (IOAci) for variant 5 -/

section main
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
variable {T T' : GTree S O K}

theorem IOA.Rb_odqsuw_eq (hT : T.WF) (h : Ctx (SigHom.id S) IOA T T')
    (hcond : ∀ l ∈ h.locals, ag l.2.2.label ∉ G ∧ T.countLabel l.2.2.label = 1 ∧
      T'.countLabel l.2.2.label = 0) (q' : Path T') :
    Rb_odqsuw ownerInfo ag G ε T' q' = Rb_odqsuw ownerInfo ag G ε T (h.back IOA.bk q') := by
  unfold Rb_odqsuw
  apply le_antisymm
  · refine pmax_le fun τ' => rmax_le fun r' => ?_
    obtain ⟨τ, r, -, H⟩ := IOA.gdomM ag G ε hT h hcond τ' r'
    calc pathSum ag G T' (riskZ ownerInfo ag G ε T' τ' r') q'
        = pathSum ag G T (riskZ ownerInfo ag G ε T τ r) (h.back IOA.bk q') :=
          IOA.pathSum_eq ag G ε hT h hcond H q'
      _ ≤ rmax T fun r => pathSum ag G T (riskZ ownerInfo ag G ε T τ r) (h.back IOA.bk q') :=
          le_rmax _ _
      _ ≤ pmax fun τ => rmax T fun r => pathSum ag G T (riskZ ownerInfo ag G ε T τ r)
            (h.back IOA.bk q') := le_pmax _ _
  · refine pmax_le fun τ => rmax_le fun r => ?_
    obtain ⟨r', H⟩ := IOA.gdom' ag G ε h hcond τ r
    calc pathSum ag G T (riskZ ownerInfo ag G ε T τ r) (h.back IOA.bk q')
        = pathSum ag G T' (riskZ ownerInfo ag G ε T' τ r') q' :=
          (IOA.pathSum_eq ag G ε hT h hcond H q').symm
      _ ≤ rmax T' fun r' => pathSum ag G T' (riskZ ownerInfo ag G ε T' τ r') q' := le_rmax _ _
      _ ≤ pmax fun τ' => rmax T' fun r' => pathSum ag G T' (riskZ ownerInfo ag G ε T' τ' r') q' :=
          le_pmax _ _

theorem IOA.rhoDec_odqsuw_eq (hT : T.WF) (h : Ctx (SigHom.id S) IOA T T')
    (hcond : ∀ l ∈ h.locals, ag l.2.2.label ∉ G ∧ T.countLabel l.2.2.label = 1 ∧
      T'.countLabel l.2.2.label = 0) (q' : Path T') {z : S.Y} (hq' : q'.subtree.label? = some z)
    (a : S.Act z) :
    rhoDec ownerInfo ag G ε T' q' z a = rhoDec ownerInfo ag G ε T (h.back IOA.bk q') z a := by
  unfold rhoDec
  apply le_antisymm
  · refine pmax_le fun τ' => rmax_le fun r' => ?_
    obtain ⟨τ, r, -, H⟩ := IOA.gdomM ag G ε hT h hcond τ' r'
    rw [IOA.term_eq ag G ε h hcond H q' hq' a]
    exact le_pmax_rmax (fun τ r => cmax ownerInfo ag G T (h.back IOA.bk q') fun q =>
      (pmin fun σ => likeAt ag G ε (Function.update σ z a) τ T r q) -
        (pmin fun σ => likeAt ag G ε σ τ T r q)) τ r
  · refine pmax_le fun τ => rmax_le fun r => ?_
    obtain ⟨r', H⟩ := IOA.gdom' ag G ε h hcond τ r
    rw [← IOA.term_eq ag G ε h hcond H q' hq' a]
    exact le_pmax_rmax (fun τ' r' => cmax ownerInfo ag G T' q' fun q'' =>
      (pmin fun σ => likeAt ag G ε (Function.update σ z a) τ' T' r' q'') -
        (pmin fun σ => likeAt ag G ε σ τ' T' r' q'')) τ r'

theorem IOA.Rf_odqsuw_eq (hT : T.WF) (h : Ctx (SigHom.id S) IOA T T')
    (hcond : ∀ l ∈ h.locals, ag l.2.2.label ∉ G ∧ T.countLabel l.2.2.label = 1 ∧
      T'.countLabel l.2.2.label = 0) (q' : Path T') (hd : q'.subtree.isDecision = true) :
    Rf_odqsuw ownerInfo ag G ε T' q' = Rf_odqsuw ownerInfo ag G ε T (h.back IOA.bk q') := by
  obtain ⟨z, hz⟩ := GTree.label?_of_isDecision hd
  have hs := IOA.simSpecIM (ag := ag) (G := G) (ε := ε) hT h hcond
  rw [Rf_odqsuw_eq_lmax ag G ε q' hz, Rf_odqsuw_eq_lmax ag G ε (h.back IOA.bk q') (hs.lab q' z hz)]
  exact lmax_congr _ fun a _ => IOA.rhoDec_odqsuw_eq ag G ε hT h hcond q' hz a

end main

/-- variant 5 satisfies (IOAci) -/
theorem odqsuw_IOAci : (odqsuw (ownerInfos K)).IOAci := by
  intro I O _ S ag T T' hT _ h ε _ G hcond q'
  exact ⟨fun _ => IOA.Rb_odqsuw_eq ag G ε hT h hcond q', fun hd => IOA.Rf_odqsuw_eq ag G ε hT h hcond q' hd⟩

end Responsibility

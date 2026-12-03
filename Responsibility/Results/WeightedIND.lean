import Responsibility.Results.Weighted
import Responsibility.Results.IND_odrsuw
import Responsibility.Results.IND_odrsuw_t
import Responsibility.Results.PAM_lbods_quwods

/-!
# (IND) for the chance-weighted class (eodpsuw, eodpsuw.t)

The variant 6 proof (`Results/IND_odrsuw.lean`) carries over.  The merged node and the two nodes it
replaces have complete information, so their weighted terms are variant 6's
(`riskZ_eodpsuw_eq_riskZ_odrsuw_of_ci`) and the local identities `IND.Scen_odrsuw.term_inr`/`term_merge` apply
unchanged.  At the ordinary positions the weighted terms quantify over the own past `π'`; the
cell of the merged tree under `π'` is mapped by the back map (injective, preserving path
probabilities) onto the cell of the old tree under `Φ π'`.  This uses reachability under a
fixed profile, which is `Path.reachable` for the empty group (`Path.reachable_empty`), so the
transports of `Results/ReachSimA.lean` apply, together with `Φ (combine ag' G π' τ') =
combine ag G (Φ π') (Φ τ')` (`IND.Φ_combine`).

* `eodpsuw_IND`: eodpsuw satisfies (IND).
* `eodpsuw_t_IND`: eodpsuw.t satisfies (IND) (`RF.atomClosure_IND`, with `eodpsuw_occOnly`).
* `eodpsuw_t_chain_GSM_IGCminus_ASM_IND_NSRdom_PContPos`.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type}

/-! ### Preliminaries -/

/-- reachability for the empty group is reachability under the given profile -/
theorem Path.reachable_empty (ag : OwnerMap S I) (π : Profile S) :
    ∀ {t : GTree S O K} (r : Res t) (q : Path t), Path.reachable ag ∅ π r q = Path.reachP π r q
  | _, _, .here => rfl
  | .decision y _, r, .cons (.dec a) q => by
      show ((decide (ag y ∈ (∅ : Finset I)) || decide (π y = a)) && Path.reachable ag ∅ π (r a) q) =
        (decide (π y = a) && Path.reachP π (r a) q)
      rw [Path.reachable_empty ag π (r a) q]
      simp
  | .ambiguity _ _, (i, r), .cons (.amb j) q => by
      show (decide (i = j) && Path.reachable ag ∅ π (r j) q) = (decide (i = j) && Path.reachP π (r j) q)
      rw [Path.reachable_empty ag π (r j) q]
  | .chance _ p _, r, .cons (.chn j) q => by
      show (decide (0 < p j) && Path.reachable ag ∅ π (r j) q) =
        (decide (0 < p j) && Path.reachP π (r j) q)
      rw [Path.reachable_empty ag π (r j) q]

section probs
variable {S' : Sig}

theorem Path.prob_relabelBack (φ : SigHom S S') :
    ∀ {t : GTree S O K} (q : Path (t.relabel φ)), (q.relabelBack φ).prob = q.prob
  | .outcome _, .here => rfl
  | .decision _ _, .here => rfl
  | .ambiguity _ _, .here => rfl
  | .chance _ _ _, .here => rfl
  | .decision _ _, .cons (.dec _) q => Path.prob_relabelBack φ q
  | .ambiguity _ _, .cons (.amb _) q => Path.prob_relabelBack φ q
  | .chance _ p _, .cons (.chn i) q => congrArg (p i * ·) (Path.prob_relabelBack φ q)

theorem Ctx.back_probG {φ : SigHom S S'} {L : GTree S O K → GTree S' O K → Type}
    (bk : ∀ {t : GTree S O K} {t' : GTree S' O K}, L t t' → Path t' → Path t)
    (hloc : ∀ {t : GTree S O K} {t' : GTree S' O K} (l : L t t') (q' : Path t'),
      (bk l q').prob = q'.prob) :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (h : Ctx φ L T T') (q' : Path T'),
      (h.back bk q').prob = q'.prob
  | _, _, .outcome _, .here => rfl
  | _, _, .here l, q' => hloc l q'
  | _, _, .decision _ _, .here => rfl
  | _, _, .decision _ hc, .cons (.dec b) q' => Ctx.back_probG bk hloc (hc b) q'
  | _, _, .ambiguity _ _, .here => rfl
  | _, _, .ambiguity _ hc, .cons (.amb i) q' => Ctx.back_probG bk hloc (hc i) q'
  | _, _, .chance _ _ _, .here => rfl
  | _, _, .chance _ p hc, .cons (.chn i) q' =>
      congrArg (p i * ·) (Ctx.back_probG bk hloc (hc i) q')

end probs

theorem IND.bk_prob {y' : S.Y} {ι : Ix} {t : GTree (S.addLabel (.opt ι)) O K}
    {t' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K} (l : IND y' ι t t')
    (q' : Path t') : (IND.bk l q').prob = q'.prob := by
  cases l with
  | merge child' other =>
    cases q' with
    | here => rfl
    | cons s q =>
      cases s with
      | dec j =>
        cases j with
        | inl c => exact Path.prob_relabelBack _ q
        | inr i => exact Path.prob_relabelBack _ q

theorem IND.bk_inj {y' : S.Y} {ι : Ix} {t : GTree (S.addLabel (.opt ι)) O K}
    {t' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K} (l : IND y' ι t t') :
    ∀ q₁ q₂ : Path t', IND.bk l q₁ = IND.bk l q₂ → q₁ = q₂ := by
  cases l with
  | merge child' other =>
    intro q₁ q₂ e
    cases q₁ with
    | here =>
      cases q₂ with
      | here => rfl
      | cons s q₂ => cases s with | dec j => cases j <;> cases e
    | cons s₁ q₁ =>
      cases s₁ with
      | dec j₁ =>
        cases q₂ with
        | here => cases j₁ <;> cases e
        | cons s₂ q₂ =>
          cases s₂ with
          | dec j₂ =>
            cases j₁ with
            | inl c₁ =>
              cases j₂ with
              | inl c₂ =>
                have e1 := Path.cons.inj e
                have e2 := Path.cons.inj (eq_of_heq e1.2)
                have hc : c₁ = c₂ := by injection e2.1
                subst hc
                exact congrArg _ (Path.relabelBack_injective (eq_of_heq e2.2))
              | inr i₂ =>
                have e1 := (Path.cons.inj e).1
                injection e1 with _ _ e1
                cases e1
            | inr i₁ =>
              cases j₂ with
              | inl c₂ =>
                have e1 := (Path.cons.inj e).1
                injection e1 with _ _ e1
                cases e1
              | inr i₂ =>
                have e1 := Path.cons.inj e
                have hi : (some i₁ : Option ι.T) = some i₂ := by injection e1.1
                cases hi
                exact congrArg _ (Path.relabelBack_injective (eq_of_heq e1.2))

section phi
variable {y' : S.Y} {ι : Ix}

/-- `Φ` commutes with combining profiles -/
theorem IND.Φ_combine (ag : Option S.Y → I) (G : Group I) (hy : ag none = ag (some y'))
    (π' τ' : Profile ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι))) :
    IND.Φ y' ι (combine (IND.ag' ag) G π' τ') =
      combine ag G (IND.Φ y' ι π') (IND.Φ y' ι τ') := by
  funext z
  by_cases h₁ : z = none
  · subst h₁
    rw [IND.Φ_none]
    simp only [combine]
    rw [IND.Φ_none, IND.Φ_none]
    show Sum.elim _ _ (if ag none ∈ G then π' none else τ' none) = _
    split_ifs <;> rfl
  · by_cases h₂ : z = some y'
    · subst h₂
      rw [IND.Φ_inner]
      simp only [combine]
      rw [IND.Φ_inner, IND.Φ_inner]
      show Sum.elim _ (fun _ => if ag (some y') ∈ G then π' (some (some y')) else τ' (some (some y')))
        (if ag none ∈ G then π' none else τ' none) = _
      rw [← hy]
      split_ifs <;> rfl
    · rw [IND.Φ_of_ne _ h₁ h₂]
      simp only [combine]
      rw [IND.Φ_of_ne _ h₁ h₂, IND.Φ_of_ne _ h₁ h₂]
      rfl

end phi

/-! ### Reachability under a fixed profile along a derivation -/

section reach
variable {y' : S.Y} {ι : Ix} {ag : Option S.Y → I} {G : Group I} {ε : Event O} [DecidablePred ε]
variable {T : GTree (S.addLabel (Ix.opt ι)) O K}
  {T' : GTree ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι)) O K}
  {h : Ctx (IND.φ y' ι) (IND y' ι) T T'}

theorem IND.back_inj (h : Ctx (IND.φ y' ι) (IND y' ι) T T') :
    ∀ q₁ q₂ : Path T', h.back IND.bk q₁ = h.back IND.bk q₂ → q₁ = q₂ :=
  Ctx.back_injective IND.bk (fun l => IND.bk_inj l) h

theorem IND.back_prob (h : Ctx (IND.φ y' ι) (IND y' ι) T T') (q' : Path T') :
    (h.back IND.bk q').prob = q'.prob :=
  Ctx.back_probG IND.bk (fun l q => IND.bk_prob l q) h q'

theorem IND.reachP_back (F : IND.Facts ag G ε h) (hT : T.WF) (hy : ag none = ag (some y'))
    (hc1 : T.countLabel none = 1) (hc2 : T.countLabel (some y') = 1) {r : Res T} {r' : Res T'}
    (hrel : Ctx.RelResA IND.Rel h r r')
    (π' : Profile ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι))) (q'' : Path T')
    (hq : Path.reachP π' r' q'' = true) :
    Path.reachP (IND.Φ y' ι π') r (h.back IND.bk q'') = true := by
  rw [← Path.reachable_empty (IND.ag' ag)] at hq
  rw [← Path.reachable_empty ag]
  exact Ctx.reach_relA ag (IND.ag' ag) ∅ IND.bk (IND.M y' ι) (IND.hag ag) h (IND.hΦocc F)
    (by
      intro t t' l hl hwf hU₀ r r' hrel τ' q' hq'
      cases l with
      | merge child' other => exact IND.reach_local ag ∅ hy (IND.fresh_of_uniq hU₀) hrel τ' q' hq')
    hT (IND.uniqM hc1 hc2) r r' hrel π' q'' hq

theorem IND.reachP_surj (F : IND.Facts ag G ε h) (hT : T.WF) (hy : ag none = ag (some y'))
    (hc1 : T.countLabel none = 1) (hc2 : T.countLabel (some y') = 1) {r : Res T} {r' : Res T'}
    (hrel : Ctx.RelResA IND.Rel h r r')
    (π' : Profile ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι))) (q : Path T)
    (z : (S.addLabel (Ix.opt ι)).Y) (hP : z ≠ none ∧ z ≠ some y') (hz : q.subtree.label? = some z)
    (hq : Path.reachP (IND.Φ y' ι π') r q = true) :
    ∃ q' : Path T', h.back IND.bk q' = q ∧ q'.subtree.label? = some (some z) ∧
      Path.reachP π' r' q' = true := by
  rw [← Path.reachable_empty ag] at hq
  obtain ⟨q', h1, h2, h3⟩ := Ctx.surj_relA ag (IND.ag' ag) ∅ IND.bk (IND.M y' ι) (IND.hag ag)
    (fun z => z ≠ none ∧ z ≠ some y') h (IND.hΦocc F)
    (by
      intro t t' l hl hwf hU₀ r r' hrel τ' q z hP hz hq
      cases l with
      | merge child' other => exact IND.surj_local ag ∅ hy (IND.fresh_of_uniq hU₀) hrel τ' q z hP hz hq)
    hT (IND.uniqM hc1 hc2) r r' hrel π' q z hP hz hq
  exact ⟨q', h1, h2, by rwa [Path.reachable_empty] at h3⟩

end reach

/-! ### Scenario data for the weighted class -/

section scen
variable {y' : S.Y} {ι : Ix} (ag : Option S.Y → I) (G : Group I) (ε : Event O) [DecidablePred ε]
variable {T : GTree (S.addLabel (Ix.opt ι)) O K}
  {T' : GTree ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι)) O K}

/-- variant 6's scenario data, plus reachability under every own past (transported back, and
hit at the ordinary labels) -/
structure IND.Scen_eodpsuw (h : Ctx (IND.φ y' ι) (IND y' ι) T T') (τ : Profile (S.addLabel (Ix.opt ι)))
    (r : Res T) (τ' : Profile ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι)))
    (r' : Res T') : Prop where
  base : IND.Scen_odrsuw ag G ε h τ r τ' r'
  reachH : ∀ (π' : Profile ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι))) (q'' : Path T'),
    Path.reachP (combine (IND.ag' ag) G π' τ') r' q'' = true →
    Path.reachP (combine ag G (IND.Φ y' ι π') τ) r (h.back IND.bk q'') = true
  surjH : ∀ (π' : Profile ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι))) (q : Path T)
    (z : (S.addLabel (Ix.opt ι)).Y), (z ≠ none ∧ z ≠ some y') → q.subtree.label? = some z →
    Path.reachP (combine ag G (IND.Φ y' ι π') τ) r q = true →
    ∃ q' : Path T', h.back IND.bk q' = q ∧ q'.subtree.label? = some (some z) ∧
      Path.reachP (combine (IND.ag' ag) G π' τ') r' q' = true

end scen

section facts
variable {y' : S.Y} {ι : Ix} {ag : Option S.Y → I} {G : Group I} {ε : Event O} [DecidablePred ε]
variable {T : GTree (S.addLabel (Ix.opt ι)) O K}
  {T' : GTree ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι)) O K}
variable {h : Ctx (IND.φ y' ι) (IND y' ι) T T'}
variable {τ : Profile (S.addLabel (Ix.opt ι))} {r : Res T}
  {τ' : Profile ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι))} {r' : Res T'}

theorem IND.scen_eodpsuw_of (F : IND.Facts ag G ε h) (hT : T.WF) (hy : ag none = ag (some y'))
    (hc1 : T.countLabel none = 1) (hc2 : T.countLabel (some y') = 1)
    (D : IND.Scen_odrsuw ag G ε h τ r τ' r') (hrel : Ctx.RelResA IND.Rel h r r')
    (hτ : IND.Φ y' ι τ' = τ) : IND.Scen_eodpsuw ag G ε h τ r τ' r' where
  base := D
  reachH π' q'' hq := by
    have := IND.reachP_back F hT hy hc1 hc2 hrel _ q'' hq
    rwa [IND.Φ_combine ag G hy, hτ] at this
  surjH π' q z hP hz hq := by
    rw [← hτ, ← IND.Φ_combine ag G hy] at hq
    exact IND.reachP_surj F hT hy hc1 hc2 hrel _ q z hP hz hq

theorem IND.Scen_eodpsuw.cellE_perm (F : IND.Facts ag G ε h) (E : IND.Scen_eodpsuw ag G ε h τ r τ' r')
    (q' : Path T') {z : (S.addLabel (Ix.opt ι)).Y} (hq' : q'.subtree.label? = some (some z))
    (π' : Profile ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι))) :
    ((cellE ownerInfo (IND.ag' ag) G T' τ' π' r' q').map (h.back IND.bk)).Perm
      (cellE ownerInfo ag G T τ (IND.Φ y' ι π') r (h.back IND.bk q')) := by
  have hz := F.fresh' z ⟨q', hq'⟩
  have hb := F.lab q' z hq'
  refine (List.perm_ext_iff_of_nodup ((cellE_nodup _ (IND.ag' ag) G τ' π' r' q').map
    fun a b e => IND.back_inj h a b e) (cellE_nodup _ ag G τ _ r _)).2 fun x => ?_
  rw [List.mem_map, mem_cellE]
  constructor
  · rintro ⟨x', hx', rfl⟩
    obtain ⟨h1, h2⟩ := (mem_cellE (S := (S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι)) ownerInfo (IND.ag' ag) G).1 hx'
    exact ⟨(ownerInfo_mem_cls ag G hb _).2
      (F.lab x' z ((ownerInfo_mem_cls (IND.ag' ag) G hq' x').1 h1)), E.reachH π' x' h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨x', hb', hl, hr⟩ := E.surjH π' x z hz ((ownerInfo_mem_cls ag G hb x).1 h1) h2
    exact ⟨x', (mem_cellE (S := (S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι)) ownerInfo (IND.ag' ag) G).2
      ⟨(ownerInfo_mem_cls (IND.ag' ag) G hq' x').2 hl, hr⟩, hb'⟩

theorem IND.Scen_eodpsuw.cellLike_eq (F : IND.Facts ag G ε h) (E : IND.Scen_eodpsuw ag G ε h τ r τ' r')
    (q' : Path T') {z : (S.addLabel (Ix.opt ι)).Y} (hq' : q'.subtree.label? = some (some z))
    (π' σ' : Profile ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι))) :
    cellLike ownerInfo (IND.ag' ag) G ε T' τ' π' r' q' σ' =
      cellLike ownerInfo ag G ε T τ (IND.Φ y' ι π') r (h.back IND.bk q') (IND.Φ y' ι σ') := by
  have hp := E.cellE_perm F q' hq' π'
  unfold cellLike cellMass
  have e1 : ((cellE ownerInfo (IND.ag' ag) G T' τ' π' r' q').map fun x' =>
      x'.prob * likeAt (IND.ag' ag) G ε σ' τ' T' r' x') =
      ((cellE ownerInfo (IND.ag' ag) G T' τ' π' r' q').map (h.back IND.bk)).map fun x =>
        x.prob * likeAt ag G ε (IND.Φ y' ι σ') τ T r x := by
    rw [List.map_map]
    exact List.map_congr_left fun x' _ => by
      show _ = (h.back IND.bk x').prob * _
      rw [IND.back_prob, E.base.pos σ' x']
  have e2 : (cellE ownerInfo (IND.ag' ag) G T' τ' π' r' q').map Path.prob =
      ((cellE ownerInfo (IND.ag' ag) G T' τ' π' r' q').map (h.back IND.bk)).map Path.prob := by
    rw [List.map_map]
    exact List.map_congr_left fun x' _ => (IND.back_prob h x').symm
  rw [e1, e2, (hp.map _).sum_eq, (hp.map _).sum_eq]

/-- the weighted per-scenario risk of an ordinary decision position -/
theorem IND.Scen_eodpsuw.term_eq (F : IND.Facts ag G ε h) (E : IND.Scen_eodpsuw ag G ε h τ r τ' r')
    (q' : Path T') {z : (S.addLabel (Ix.opt ι)).Y} (hq' : q'.subtree.label? = some (some z))
    (a : (S.addLabel (Ix.opt ι)).Act z) :
    riskZ_eodpsuw_Dec ownerInfo (IND.ag' ag) G ε T' τ' r' q' (some z) a =
      riskZ_eodpsuw_Dec ownerInfo ag G ε T τ r (h.back IND.bk q') z a := by
  have hz := F.fresh' z ⟨q', hq'⟩
  unfold riskZ_eodpsuw_Dec
  refine lmax_eq_of_surj _ (IND.Φ y' ι) (fun π' _ => ?_) (fun π' hπ' => ?_) (fun π hπ => ?_)
  · congr 1
    · rw [← pmin_comp_surj (IND.Φ_surj (y' := y') (ι := ι))
        (fun σ => cellLike ownerInfo ag G ε T τ (IND.Φ y' ι π') r (h.back IND.bk q')
          (Function.update σ z a))]
      exact pmin_congr fun σ' => by
        rw [E.cellLike_eq F q' hq' π', IND.Φ_update σ' hz.1 hz.2 a]
    · rw [← pmin_comp_surj (IND.Φ_surj (y' := y') (ι := ι))
        (fun σ => cellLike ownerInfo ag G ε T τ (IND.Φ y' ι π') r (h.back IND.bk q') σ)]
      exact pmin_congr fun σ' => E.cellLike_eq F q' hq' π' σ'
  · have hp := E.cellE_perm F q' hq' π'
    rw [mem_pastsE] at hπ' ⊢
    intro e
    rw [e] at hp
    exact hπ' (List.map_eq_nil_iff.1 hp.eq_nil)
  · refine ⟨IND.Ψ y' ι π, ?_, IND.Φ_Ψ π⟩
    have hp := E.cellE_perm F q' hq' (IND.Ψ y' ι π)
    rw [mem_pastsE] at hπ ⊢
    intro e
    rw [e, List.map_nil, IND.Φ_Ψ] at hp
    exact hπ hp.symm.eq_nil

/-- the path sums of the weighted per-scenario risks agree along corresponding paths -/
theorem IND.Scen_eodpsuw.pathSum_eq (F : IND.Facts ag G ε h) (E : IND.Scen_eodpsuw ag G ε h τ r τ' r')
    (hT : T.WF) (hT' : T'.WF) (hy : ag none = ag (some y')) (hc1 : T.countLabel none = 1)
    (hc2 : T.countLabel (some y') = 1) (hc3 : T'.countLabel none = 1) (q' : Path T') :
    pathSum (IND.ag' ag) G T' (riskZ_eodpsuw ownerInfo (IND.ag' ag) G ε T' τ' r') q' =
      pathSum ag G T (riskZ_eodpsuw ownerInfo ag G ε T τ r) (h.back IND.bk q') := by
  have hU : UniqM (IND.M y' ι) T := IND.uniqM hc1 hc2
  have hU' : UniqM (fun w => w = none) T' := UniqM.of_countLabel fun w hw => by
    subst hw
    exact hc3.le
  have D := E.base
  unfold pathSum
  refine ((F.corr q').sum_eq ?_ ?_).symm
  · rintro ⟨x1, x2⟩ ⟨x1', x2'⟩ ⟨h1, h2, -, hact⟩
    simp only at h1 h2 hact
    subst h1
    simp only [h2]
    split_ifs with hg
    · rcases hact with hact | ⟨child', other, i, hF, h4, h5, h6, h7, h8, h9⟩
      · obtain ⟨z, a, ha⟩ := Step.exists_actAt_of_isGdec (h2.trans hg) x2
        rw [ha] at hact
        have hact' : x2'.actAt = some ⟨some z, a⟩ := hact
        have hq' := Step.label_of_actAt x2' hact'
        rw [riskZ_eodpsuw_eq_dec ownerInfo ag G ε τ r _ x2 ha,
          riskZ_eodpsuw_eq_dec ownerInfo (IND.ag' ag) G ε τ' r' x1' x2' hact']
        exact (E.term_eq F x1' hq' a).symm
      · have hG : ag none ∈ G := by
          rw [h5] at hg
          exact of_decide_eq_true hg
        rw [riskZ_eodpsuw_eq_riskZ_odrsuw_of_ci ag G ε hT τ r _ x2 (y := none) (by rw [h4]; rfl) hc1.le,
          riskZ_eodpsuw_eq_riskZ_odrsuw_of_ci (IND.ag' ag) G ε hT' τ' r' x1' x2' (y := none)
            (by rw [h5]; rfl) hc3.le]
        exact D.term_inr F hU hU' hF h4 h5 h6 h7 h8 hG
    · rfl
  · rintro ⟨x1, x2⟩ ⟨x3, x4⟩ ⟨x1', x2'⟩ ⟨child', other, c, hF, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    subst h1
    subst h2
    have e3 : ((h.back IND.bk x1').snoc x2).subtree = GTree.decision (some y') child' := by
      rw [Path.subtree_snoc, h8]
    by_cases hG : ag none ∈ G
    · have hg1 : (h.back IND.bk x1').subtree.isGdec ag G = true := by
        rw [h3]; exact decide_eq_true hG
      have hg2 : ((h.back IND.bk x1').snoc x2).subtree.isGdec ag G = true := by
        rw [e3]; exact decide_eq_true (hy ▸ hG)
      have hg3 : x1'.subtree.isGdec (IND.ag' ag) G = true := by
        rw [h4]; exact decide_eq_true hG
      rw [if_pos hg1, if_pos hg2, if_pos hg3]
      rw [riskZ_eodpsuw_eq_riskZ_odrsuw_of_ci ag G ε hT τ r _ x2 (y := none) (by rw [h3]; rfl) hc1.le,
        riskZ_eodpsuw_eq_riskZ_odrsuw_of_ci ag G ε hT τ r _ x4 (y := some y') (by rw [e3]; rfl) hc2.le,
        riskZ_eodpsuw_eq_riskZ_odrsuw_of_ci (IND.ag' ag) G ε hT' τ' r' x1' x2' (y := none)
          (by rw [h4]; rfl) hc3.le]
      exact D.term_merge F hU hU' hy hF h3 h4 h5 h6 h7 h8 h9 hG
    · simp [h3, e3, h4, GTree.isGdec, IND.ag', ← hy, hG]

end facts

/-! ### The invariance -/

section main
variable {y' : S.Y} {ι : Ix} {ag : Option S.Y → I} {G : Group I} {ε : Event O} [DecidablePred ε]
variable {T : GTree (S.addLabel (Ix.opt ι)) O K}
  {T' : GTree ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι)) O K}
  {h : Ctx (IND.φ y' ι) (IND y' ι) T T'}

theorem IND.scen_eodpsuw_bk (F : IND.Facts ag G ε h) (hT : T.WF) (hy : ag none = ag (some y'))
    (hc1 : T.countLabel none = 1) (hc2 : T.countLabel (some y') = 1)
    (hc4 : T'.countLabel (some none) = 0) (hc5 : T'.countLabel (some (some y')) = 0)
    (τ' : Profile ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι))) (r' : Res T') :
    IND.Scen_eodpsuw ag G ε h (IND.Φ y' ι τ') (h.resBk IND.R r') τ' r' :=
  IND.scen_eodpsuw_of F hT hy hc1 hc2 (IND.scen_odrsuw_bk F hT hy hc1 hc2 hc4 hc5 τ' r')
    (Ctx.relResA_resBk (Rel := IND.Rel) IND.R (fun _ _ => Or.inl rfl) h r') rfl

theorem IND.scen_eodpsuw_fwd (F : IND.Facts ag G ε h) (hT : T.WF) (hy : ag none = ag (some y'))
    (hc1 : T.countLabel none = 1) (hc2 : T.countLabel (some y') = 1)
    (hc4 : T'.countLabel (some none) = 0) (hc5 : T'.countLabel (some (some y')) = 0)
    (τ : Profile (S.addLabel (Ix.opt ι))) (r : Res T) :
    IND.Scen_eodpsuw ag G ε h τ r (IND.Ψ y' ι τ) (h.resFwd IND.R r) :=
  IND.scen_eodpsuw_of F hT hy hc1 hc2 (IND.scen_odrsuw_fwd F hT hy hc1 hc2 hc4 hc5 τ r)
    (Ctx.relResA_resFwd (Rel := IND.Rel) IND.R (fun _ _ => Or.inr rfl) h r) (IND.Φ_Ψ τ)

theorem IND.Rb_eodpsuw_eq (F : IND.Facts ag G ε h) (hT : T.WF) (hT' : T'.WF) (hy : ag none = ag (some y'))
    (hc1 : T.countLabel none = 1) (hc2 : T.countLabel (some y') = 1) (hc3 : T'.countLabel none = 1)
    (hc4 : T'.countLabel (some none) = 0) (hc5 : T'.countLabel (some (some y')) = 0) (q' : Path T') :
    Rb_eodpsuw ownerInfo (IND.ag' ag) G ε T' q' = Rb_eodpsuw ownerInfo ag G ε T (h.back IND.bk q') := by
  unfold Rb_eodpsuw
  apply le_antisymm
  · refine pmax_le fun τ' => rmax_le fun r' => ?_
    have E := IND.scen_eodpsuw_bk F hT hy hc1 hc2 hc4 hc5 τ' r'
    have e := E.pathSum_eq F hT hT' hy hc1 hc2 hc3 q'
    calc pathSum (IND.ag' ag) G T' (riskZ_eodpsuw ownerInfo (IND.ag' ag) G ε T' τ' r') q'
        = pathSum ag G T (riskZ_eodpsuw ownerInfo ag G ε T (IND.Φ y' ι τ') (h.resBk IND.R r'))
            (h.back IND.bk q') := e
      _ ≤ rmax T fun r => pathSum ag G T (riskZ_eodpsuw ownerInfo ag G ε T (IND.Φ y' ι τ') r)
            (h.back IND.bk q') := le_rmax _ _
      _ ≤ pmax fun τ => rmax T fun r => pathSum ag G T (riskZ_eodpsuw ownerInfo ag G ε T τ r)
            (h.back IND.bk q') := le_pmax _ _
  · refine pmax_le fun τ => rmax_le fun r => ?_
    have E := IND.scen_eodpsuw_fwd F hT hy hc1 hc2 hc4 hc5 τ r
    have e := E.pathSum_eq F hT hT' hy hc1 hc2 hc3 q'
    calc pathSum ag G T (riskZ_eodpsuw ownerInfo ag G ε T τ r) (h.back IND.bk q')
        = pathSum (IND.ag' ag) G T' (riskZ_eodpsuw ownerInfo (IND.ag' ag) G ε T' (IND.Ψ y' ι τ)
            (h.resFwd IND.R r)) q' := e.symm
      _ ≤ rmax T' fun r' => pathSum (IND.ag' ag) G T'
            (riskZ_eodpsuw ownerInfo (IND.ag' ag) G ε T' (IND.Ψ y' ι τ) r') q' := le_rmax _ _
      _ ≤ pmax fun τ' => rmax T' fun r' => pathSum (IND.ag' ag) G T'
            (riskZ_eodpsuw ownerInfo (IND.ag' ag) G ε T' τ' r') q' := le_pmax _ _

theorem IND.Rf_eodpsuw_eq (F : IND.Facts ag G ε h) (hT : T.WF) (hy : ag none = ag (some y'))
    (hc1 : T.countLabel none = 1) (hc2 : T.countLabel (some y') = 1)
    (hc4 : T'.countLabel (some none) = 0) (hc5 : T'.countLabel (some (some y')) = 0) (q' : Path T')
    (hq' : q'.subtree.isDecision = true) (hloc : q' ∉ h.localPositions) :
    Rf_eodpsuw ownerInfo (IND.ag' ag) G ε T' q' = Rf_eodpsuw ownerInfo ag G ε T (h.back IND.bk q') := by
  obtain ⟨w, hw⟩ := GTree.label?_of_isDecision hq'
  obtain ⟨z, rfl⟩ : ∃ z, w = some z := by
    cases w with
    | none => exact absurd (F.loc q' hw) hloc
    | some z => exact ⟨z, rfl⟩
  rw [Rf_eodpsuw_eq_lmax ownerInfo (IND.ag' ag) G ε q' hw,
    Rf_eodpsuw_eq_lmax ownerInfo ag G ε (h.back IND.bk q') (F.lab q' z hw)]
  refine lmax_congr _ fun a _ => ?_
  unfold rho_eodpsuw_Dec
  apply le_antisymm
  · refine pmax_le fun τ' => rmax_le fun r' => ?_
    have E := IND.scen_eodpsuw_bk F hT hy hc1 hc2 hc4 hc5 τ' r'
    have e := E.term_eq F q' hw a
    calc riskZ_eodpsuw_Dec ownerInfo (IND.ag' ag) G ε T' τ' r' q' (some z) a
        = riskZ_eodpsuw_Dec ownerInfo ag G ε T (IND.Φ y' ι τ') (h.resBk IND.R r') (h.back IND.bk q') z a := e
      _ ≤ rmax T fun r => riskZ_eodpsuw_Dec ownerInfo ag G ε T (IND.Φ y' ι τ') r (h.back IND.bk q') z a :=
          le_rmax _ _
      _ ≤ pmax fun τ => rmax T fun r => riskZ_eodpsuw_Dec ownerInfo ag G ε T τ r (h.back IND.bk q') z a :=
          le_pmax _ _
  · refine pmax_le fun τ => rmax_le fun r => ?_
    have E := IND.scen_eodpsuw_fwd F hT hy hc1 hc2 hc4 hc5 τ r
    have e := E.term_eq F q' hw a
    calc riskZ_eodpsuw_Dec ownerInfo ag G ε T τ r (h.back IND.bk q') z a
        = riskZ_eodpsuw_Dec ownerInfo (IND.ag' ag) G ε T' (IND.Ψ y' ι τ) (h.resFwd IND.R r) q' (some z) a :=
          e.symm
      _ ≤ rmax T' fun r' => riskZ_eodpsuw_Dec ownerInfo (IND.ag' ag) G ε T' (IND.Ψ y' ι τ) r' q' (some z) a :=
          le_rmax _ _
      _ ≤ pmax fun τ' => rmax T' fun r' => riskZ_eodpsuw_Dec ownerInfo (IND.ag' ag) G ε T' τ' r' q' (some z) a :=
          le_pmax _ _

end main

/-- eodpsuw satisfies (IND) -/
theorem eodpsuw_IND : (eodpsuw (ownerInfos K)).IND := by
  intro I O _ S y' ι ag T T' hT hT' h ε _ G hy hc1 hc2 hc3 hc4 hc5 q'
  have F := IND.facts ag G ε h hT hy hc1 hc2 hc4 hc5
  exact ⟨fun _ => IND.Rb_eodpsuw_eq F hT hT' hy hc1 hc2 hc3 hc4 hc5 q',
    fun hd hloc => IND.Rf_eodpsuw_eq F hT hy hc1 hc2 hc4 hc5 q' hd hloc⟩

/-- eodpsuw.t satisfies (IND) -/
theorem eodpsuw_t_IND : (eodpsuw_t K).IND := RF.atomClosure_IND _ eodpsuw_occOnly eodpsuw_IND

/-- eodpsuw.t: the chain axioms, (GSM), (IGC⁻), (ASM), (IND), (NSRdom) and (PCont⁺) -/
theorem eodpsuw_t_chain_GSM_IGCminus_ASM_IND_NSRdom_PContPos :
    (eodpsuw_t ℚ).Chain ∧ (eodpsuw_t ℚ).GSM ∧ (eodpsuw_t ℚ).IGCminus ∧ (eodpsuw_t ℚ).ASM ∧ (eodpsuw_t ℚ).IND ∧ (eodpsuw_t ℚ).NSRdom ∧ (eodpsuw_t ℚ).PContPos :=
  ⟨eodpsuw_t_chain, eodpsuw_t_GSM, eodpsuw_t_IGCminus, eodpsuw_t_ASM, eodpsuw_t_IND, eodpsuw_t_NSRdom, eodpsuw_t_PContPos⟩

end Responsibility

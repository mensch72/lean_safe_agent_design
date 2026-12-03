import Responsibility.Results.Variant_odrspuw_Inv
import Responsibility.Results.ULI_odrsuw
import Responsibility.Results.NURtransfer

/-!
# (ULI) for variant 6h

As for variant 6 (`Results/ULI_odrsuw.lean`), with the group's history `π'` restricted to the smaller
signature like the other profiles (`Profile.pullA`, surjective); `follows` is carried across
the relabelling by `Path.follows_relabelBack`.  Forward responsibility is variant 6's.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} {ι : Ix}

/-- the scenario aggregation of variant 6h across the label inclusion -/
theorem pmax_rmax_pmax_relabelBackA {T : GTree S O K} (F : Profile S → Res T → Profile S → K)
    (F' : Profile (S.addLabel ι) → Res (T.relabel (S.addLabelHom ι)) →
      Profile (S.addLabel ι) → K)
    (h : ∀ τ' r' π', F' τ' r' π' = F (Profile.pullA τ') r'.relabelBackA (Profile.pullA π')) :
    (pmax fun τ' => rmax (T.relabel (S.addLabelHom ι)) fun r' => pmax fun π' => F' τ' r' π') =
      pmax fun τ => rmax T fun r => pmax fun π => F τ r π :=
  pmax_rmax_relabelBackA _ _ fun τ' r' =>
    (pmax_congr fun π' => h τ' r' π').trans
      (pmax_comp_surj (Profile.pullA_surj (S := S) (ι := ι)) _)

section transport
variable (ag : OwnerMap S I) (ag' : (S.addLabel ι).Y → I) (G : Group I) (ε : Event O)
  [DecidablePred ε] {T : GTree S O K}

/-- 6h's per-scenario risk of a decision step across the label inclusion -/
theorem riskZ_odrspuw_Dec_relabelBackA (hag : ∀ y, ag' (some y) = ag y) (τ' : Profile (S.addLabel ι))
    (r' : Res (T.relabel (S.addLabelHom ι))) (π' : Profile (S.addLabel ι))
    (p' : Path (T.relabel (S.addLabelHom ι))) {y : S.Y}
    (hp' : p'.subtree.label? = some (some y)) (a : S.Act y) :
    riskZ_odrspuw_Dec (ag := ag') (G := G) (ε := ε) τ' r' π' p' (some y) a =
      riskZ_odrspuw_Dec (ag := ag) (G := G) (ε := ε) (Profile.pullA τ') r'.relabelBackA
        (Profile.pullA π') (p'.relabelBack (S.addLabelHom ι)) y a := by
  have back_lab : ∀ x' : Path (T.relabel (S.addLabelHom ι)), x'.subtree.label? = some (some y) →
      (x'.relabelBack (S.addLabelHom ι)).subtree.label? = some y := fun x' hx' => by
    have := Path.label_relabelBack x'
    rw [hx'] at this
    cases hl : (x'.relabelBack (S.addLabelHom ι)).subtree.label? with
    | none => rw [hl] at this; cases this
    | some z =>
      rw [hl] at this
      change some (some y) = some (some z) at this
      rw [Option.some.inj (Option.some.inj this)]
  have hpb := back_lab p' hp'
  have hfol : ∀ x' : Path (T.relabel (S.addLabelHom ι)),
      (x'.relabelBack (S.addLabelHom ι)).follows ag G (Profile.pullA π') = x'.follows ag' G π' :=
    fun x' => Path.follows_relabelBack ag ag' G hag (Profile.pullA π') π' x' fun _ _ => rfl
  unfold riskZ_odrspuw_Dec
  split_ifs with h1 h2 h2
  · refine lmax_eq_of_surj _ (fun x' => x'.relabelBack (S.addLabelHom ι)) (fun x' _ => ?_)
      (fun x' hx' => ?_) (fun x hx => ?_)
    · have e1 : (pmin fun σ' => likeAt ag' G ε (Function.update σ' (some y) a) τ' _ r' x') =
          pmin fun σ => likeAt ag G ε (Function.update σ y a) (Profile.pullA τ') T
            r'.relabelBackA (x'.relabelBack (S.addLabelHom ι)) := by
        refine Eq.trans ?_ (pmin_comp_surj (Profile.pullA_surj (S := S) (ι := ι)) _)
        exact pmin_congr fun σ' => by
          rw [likeAt_relabelBackA ag ag' G ε hag _ τ' r' x', Profile.pullA_update]
      have e2 : (pmin fun σ' => likeAt ag' G ε σ' τ' _ r' x') =
          pmin fun σ => likeAt ag G ε σ (Profile.pullA τ') T r'.relabelBackA
            (x'.relabelBack (S.addLabelHom ι)) := by
        refine Eq.trans ?_ (pmin_comp_surj (Profile.pullA_surj (S := S) (ι := ι)) _)
        exact pmin_congr fun σ' => likeAt_relabelBackA ag ag' G ε hag σ' τ' r' x'
      rw [e1, e2]
    · obtain ⟨hm, hr⟩ := List.mem_filter.1 hx'
      obtain ⟨hre, hfo⟩ := (Bool.and_eq_true _ _).mp hr
      refine List.mem_filter.2 ⟨(ownerInfo_mem_cls ag G hpb _).2
        (back_lab x' ((ownerInfo_mem_cls ag' G hp' x').1 hm)), ?_⟩
      rw [← Path.reachable_relabelBack ag ag' G hag τ' r' x', hfol x', hre, hfo]
      rfl
    · obtain ⟨hm, hr⟩ := List.mem_filter.1 hx
      obtain ⟨hre, hfo⟩ := (Bool.and_eq_true _ _).mp hr
      refine ⟨x.relabelA, List.mem_filter.2 ⟨(ownerInfo_mem_cls ag' G hp' _).2 ?_, ?_⟩,
        Path.relabelBack_relabelA x⟩
      · rw [Path.label_relabelA, (ownerInfo_mem_cls ag G hpb x).1 hm]
        rfl
      · rw [Path.reachable_relabelBack ag ag' G hag τ' r' x.relabelA, ← hfol x.relabelA,
          Path.relabelBack_relabelA, hre, hfo]
        rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl

theorem riskZ_odrspuw_relabelBackA_corr (hag : ∀ y, ag' (some y) = ag y)
    (τ' : Profile (S.addLabel ι)) (r' : Res (T.relabel (S.addLabelHom ι)))
    (π' : Profile (S.addLabel ι)) (x' : Path (T.relabel (S.addLabelHom ι)))
    (s' : Step x'.subtree) (s : Step (x'.relabelBack (S.addLabelHom ι)).subtree)
    (h : s'.actAt = s.actAt.map (fun ya => ⟨some ya.1, ya.2⟩)) :
    riskZ_odrspuw ownerInfo ag' G ε (T.relabel (S.addLabelHom ι)) τ' r' π' x' s' =
      riskZ_odrspuw ownerInfo ag G ε T (Profile.pullA τ') r'.relabelBackA (Profile.pullA π')
        (x'.relabelBack (S.addLabelHom ι)) s := by
  rcases hs : s.actAt with _ | ⟨y, a⟩
  · rw [hs] at h
    have h' : s'.actAt = none := h
    unfold riskZ_odrspuw
    rw [h', hs]
  · rw [hs] at h
    have h' : s'.actAt = some ⟨some y, a⟩ := h
    rw [riskZ_odrspuw_eq_dec τ' r' π' x' s' h', riskZ_odrspuw_eq_dec _ _ _ _ s hs]
    exact riskZ_odrspuw_Dec_relabelBackA ag ag' G ε hag τ' r' π' x' (Step.label_of_actAt s' h') a

theorem Rb_odrspuw_relabelBackA (hag : ∀ y, ag' (some y) = ag y)
    (q' : Path (T.relabel (S.addLabelHom ι))) :
    Rb_odrspuw ownerInfo ag' G ε (T.relabel (S.addLabelHom ι)) q' =
      Rb_odrspuw ownerInfo ag G ε T (q'.relabelBack (S.addLabelHom ι)) := by
  unfold Rb_odrspuw
  exact pmax_rmax_pmax_relabelBackA _ _ fun τ' r' π' => pathSum_relabelBackA ag ag' G hag _ _
    (fun x' s' s h => riskZ_odrspuw_relabelBackA_corr ag ag' G ε hag τ' r' π' x' s' s h) q'

end transport

theorem odrspuw_ULI : (odrspuw (ownerInfos K)).ULI := by
  intro I O _ S ι ag ag' hag T _ ε _ G q
  exact ⟨Rb_odrspuw_relabelBackA ag ag' G ε hag q, Rf_odrsuw_relabelBackA ag ag' G ε hag q⟩

end Responsibility

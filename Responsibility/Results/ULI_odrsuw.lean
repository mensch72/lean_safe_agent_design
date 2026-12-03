import Responsibility.Results.Variant_odrsuw_g

/-!
# (ULI) for variants 6 and 7

Adding an unused label to the signature changes nothing for variant 6: profiles of the
larger signature restrict to profiles of the smaller one (`Profile.pullA`, surjective),
resolutions and positions of the relabelled tree correspond bijectively to those of the
original tree, and likelihoods, reachability and classes are transported along these maps.
Variant 7 inherits the invariance subgroup by subgroup.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} {ι : Ix}

theorem Profile.pullA_liftA (τ : Profile S) (d : ι.T) : Profile.pullA (Profile.liftA τ d) = τ :=
  funext fun _ => rfl

theorem Profile.pullA_update (σ' : Profile (S.addLabel ι)) (y : S.Y) (a : S.Act y) :
    Profile.pullA (Function.update σ' (some y) a) = Function.update (Profile.pullA σ') y a := by
  funext z
  by_cases h : z = y
  · subst h
    show Function.update σ' (some z) a (some z) = Function.update (Profile.pullA σ') z a z
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h]
    show Function.update σ' (some y) a (some z) = σ' (some z)
    exact Function.update_of_ne (fun h' => h (Option.some.inj h')) a σ'

/-- the scenario aggregation of variant 6 across the label inclusion -/
theorem pmax_rmax_relabelBackA {T : GTree S O K} (F : Profile S → Res T → K)
    (F' : Profile (S.addLabel ι) → Res (T.relabel (S.addLabelHom ι)) → K)
    (h : ∀ τ' r', F' τ' r' = F (Profile.pullA τ') r'.relabelBackA) :
    (pmax fun τ' => rmax (T.relabel (S.addLabelHom ι)) fun r' => F' τ' r') =
      pmax fun τ => rmax T fun r => F τ r := by
  apply le_antisymm
  · refine pmax_le fun τ' => rmax_le fun r' => ?_
    rw [h]
    calc F (Profile.pullA τ') r'.relabelBackA ≤ rmax T fun r => F (Profile.pullA τ') r :=
          le_rmax _ _
      _ ≤ _ := le_pmax _ _
  · refine pmax_le fun τ => rmax_le fun r => ?_
    calc F τ r = F' (Profile.liftA τ ι.default) r.relabelA := by
          rw [h, Profile.pullA_liftA, Res.relabelBackA_relabelA]
      _ ≤ rmax (T.relabel (S.addLabelHom ι)) fun r' => F' (Profile.liftA τ ι.default) r' :=
          le_rmax _ _
      _ ≤ _ := le_pmax _ _

section transport
variable (ag : OwnerMap S I) (ag' : (S.addLabel ι).Y → I) (G : Group I) (ε : Event O)
  [DecidablePred ε]

theorem GTree.isGdec_relabelA' (hag : ∀ y, ag' (some y) = ag y) (t : GTree S O K) :
    (t.relabel (S.addLabelHom ι)).isGdec ag' G = t.isGdec ag G := by
  cases t <;> simp [GTree.relabel, GTree.isGdec, Sig.addLabelHom, hag]

/-- path sums across the label inclusion, for step functions that agree on corresponding
steps -/
theorem pathSum_relabelBackA (hag : ∀ y, ag' (some y) = ag y) :
    ∀ {t : GTree S O K} (Δ : (q : Path t) → Step q.subtree → K)
      (Δ' : (q' : Path (t.relabel (S.addLabelHom ι))) → Step q'.subtree → K),
      (∀ (x' : Path (t.relabel (S.addLabelHom ι))) (s' : Step x'.subtree)
        (s : Step (x'.relabelBack (S.addLabelHom ι)).subtree),
        s'.actAt = s.actAt.map (fun ya => ⟨some ya.1, ya.2⟩) →
          Δ' x' s' = Δ (x'.relabelBack (S.addLabelHom ι)) s) →
      ∀ q' : Path (t.relabel (S.addLabelHom ι)),
        pathSum ag' G (t.relabel (S.addLabelHom ι)) Δ' q' =
          pathSum ag G t Δ (q'.relabelBack (S.addLabelHom ι))
  | .outcome _, _, _, _, .here => rfl
  | .decision _ _, _, _, _, .here => rfl
  | .ambiguity _ _, _, _, _, .here => rfl
  | .chance _ _ _, _, _, _, .here => rfl
  | .decision y child, Δ, Δ', hc, .cons (.dec b) q' => by
      have ih := pathSum_relabelBackA hag (t := child ((S.addLabelHom ι).actBack b))
        (fun q s => Δ (.cons (.dec ((S.addLabelHom ι).actBack b)) q) s)
        (fun q s' => Δ' (.cons (.dec b) q) s')
        (fun x' s' s h => hc (.cons (.dec b) x') s' s h) q'
      have e1 := pathSum_cons ag' G Δ' (T := (GTree.decision y child).relabel (S.addLabelHom ι))
        (.dec b) q'
      have e2 := pathSum_cons ag G Δ (T := GTree.decision y child)
        (.dec ((S.addLabelHom ι).actBack b)) (q'.relabelBack (S.addLabelHom ι))
      refine e1.trans (Eq.trans ?_ e2.symm)
      rw [GTree.isGdec_relabelA' ag ag' G hag]
      exact congrArg₂ (· + ·)
        (by rw [hc .here (.dec b) (.dec ((S.addLabelHom ι).actBack b)) rfl]; rfl) ih
  | .ambiguity κ child, Δ, Δ', hc, .cons (.amb i) q' => by
      have ih := pathSum_relabelBackA hag (t := child i)
        (fun q s => Δ (.cons (.amb i) q) s) (fun q s' => Δ' (.cons (.amb i) q) s')
        (fun x' s' s h => hc (.cons (.amb i) x') s' s h) q'
      have e1 := pathSum_cons ag' G Δ' (T := (GTree.ambiguity κ child).relabel (S.addLabelHom ι))
        (.amb i) q'
      have e2 := pathSum_cons ag G Δ (T := GTree.ambiguity κ child) (.amb i)
        (q'.relabelBack (S.addLabelHom ι))
      refine e1.trans (Eq.trans ?_ e2.symm)
      rw [GTree.isGdec_relabelA' ag ag' G hag]
      exact congrArg₂ (· + ·) (by rw [hc .here (.amb i) (.amb i) rfl]; rfl) ih
  | .chance κ p child, Δ, Δ', hc, .cons (.chn i) q' => by
      have ih := pathSum_relabelBackA hag (t := child i)
        (fun q s => Δ (.cons (.chn i) q) s) (fun q s' => Δ' (.cons (.chn i) q) s')
        (fun x' s' s h => hc (.cons (.chn i) x') s' s h) q'
      have e1 := pathSum_cons ag' G Δ' (T := (GTree.chance κ p child).relabel (S.addLabelHom ι))
        (.chn i) q'
      have e2 := pathSum_cons ag G Δ (T := GTree.chance κ p child) (.chn i)
        (q'.relabelBack (S.addLabelHom ι))
      refine e1.trans (Eq.trans ?_ e2.symm)
      rw [GTree.isGdec_relabelA' ag ag' G hag]
      exact congrArg₂ (· + ·) (by rw [hc .here (.chn i) (.chn i) rfl]; rfl) ih

variable {T : GTree S O K}

/-- the per-scenario risk of a decision step across the label inclusion -/
theorem riskZ_odrsuw_Dec_relabelBackA (hag : ∀ y, ag' (some y) = ag y) (τ' : Profile (S.addLabel ι))
    (r' : Res (T.relabel (S.addLabelHom ι))) (p' : Path (T.relabel (S.addLabelHom ι))) {y : S.Y}
    (hp' : p'.subtree.label? = some (some y)) (a : S.Act y) :
    riskZ_odrsuw_Dec ownerInfo ag' G ε τ' r' p' (some y) a =
      riskZ_odrsuw_Dec ownerInfo ag G ε (Profile.pullA τ') r'.relabelBackA
        (p'.relabelBack (S.addLabelHom ι)) y a := by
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
  unfold riskZ_odrsuw_Dec
  refine lmax_eq_of_surj _ (fun x' => x'.relabelBack (S.addLabelHom ι)) (fun x' _ => ?_)
    (fun x' hx' => ?_) (fun x hx => ?_)
  · have e1 : (pmin fun σ' => likeAt ag' G ε (Function.update σ' (some y) a) τ' _ r' x') =
        pmin fun σ => likeAt ag G ε (Function.update σ y a) (Profile.pullA τ') T r'.relabelBackA
          (x'.relabelBack (S.addLabelHom ι)) := by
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
    refine List.mem_filter.2 ⟨(ownerInfo_mem_cls ag G hpb _).2
      (back_lab x' ((ownerInfo_mem_cls ag' G hp' x').1 hm)), ?_⟩
    show Path.reachable ag G (Profile.pullA τ') r'.relabelBackA (x'.relabelBack (S.addLabelHom ι)) =
      true
    rw [← Path.reachable_relabelBack ag ag' G hag τ' r' x']
    exact hr
  · obtain ⟨hm, hr⟩ := List.mem_filter.1 hx
    refine ⟨x.relabelA, List.mem_filter.2 ⟨(ownerInfo_mem_cls ag' G hp' _).2 ?_, ?_⟩,
      Path.relabelBack_relabelA x⟩
    · rw [Path.label_relabelA, (ownerInfo_mem_cls ag G hpb x).1 hm]
      rfl
    · show Path.reachable ag' G τ' r' x.relabelA = true
      rw [Path.reachable_relabelBack ag ag' G hag τ' r' x.relabelA, Path.relabelBack_relabelA]
      exact hr

theorem riskZ_odrsuw_relabelBackA_corr (hag : ∀ y, ag' (some y) = ag y) (τ' : Profile (S.addLabel ι))
    (r' : Res (T.relabel (S.addLabelHom ι))) (x' : Path (T.relabel (S.addLabelHom ι)))
    (s' : Step x'.subtree) (s : Step (x'.relabelBack (S.addLabelHom ι)).subtree)
    (h : s'.actAt = s.actAt.map (fun ya => ⟨some ya.1, ya.2⟩)) :
    riskZ_odrsuw ownerInfo ag' G ε (T.relabel (S.addLabelHom ι)) τ' r' x' s' =
      riskZ_odrsuw ownerInfo ag G ε T (Profile.pullA τ') r'.relabelBackA
        (x'.relabelBack (S.addLabelHom ι)) s := by
  rcases hs : s.actAt with _ | ⟨y, a⟩
  · rw [hs] at h
    rw [riskZ_odrsuw_eq_zero_of_actAt_none ownerInfo ag' G ε τ' r' x' s' h,
      riskZ_odrsuw_eq_zero_of_actAt_none ownerInfo ag G ε _ _ _ s hs]
  · rw [hs] at h
    have h' : s'.actAt = some ⟨some y, a⟩ := h
    rw [riskZ_odrsuw_eq_dec ownerInfo ag' G ε τ' r' x' s' h', riskZ_odrsuw_eq_dec ownerInfo ag G ε _ _ _ s hs]
    exact riskZ_odrsuw_Dec_relabelBackA ag ag' G ε hag τ' r' x' (Step.label_of_actAt s' h') a

theorem Rb_odrsuw_relabelBackA (hag : ∀ y, ag' (some y) = ag y) (q' : Path (T.relabel (S.addLabelHom ι))) :
    Rb_odrsuw ownerInfo ag' G ε (T.relabel (S.addLabelHom ι)) q' =
      Rb_odrsuw ownerInfo ag G ε T (q'.relabelBack (S.addLabelHom ι)) := by
  unfold Rb_odrsuw
  exact pmax_rmax_relabelBackA _ _ fun τ' r' => pathSum_relabelBackA ag ag' G hag _ _
    (fun x' s' s h => riskZ_odrsuw_relabelBackA_corr ag ag' G ε hag τ' r' x' s' s h) q'

theorem rho_odrsuw_Dec_relabelBackA (hag : ∀ y, ag' (some y) = ag y)
    (q' : Path (T.relabel (S.addLabelHom ι))) {y : S.Y} (hq' : q'.subtree.label? = some (some y))
    (a : S.Act y) :
    rho_odrsuw_Dec ownerInfo ag' G ε q' (some y) a =
      rho_odrsuw_Dec ownerInfo ag G ε (q'.relabelBack (S.addLabelHom ι)) y a := by
  unfold rho_odrsuw_Dec
  exact pmax_rmax_relabelBackA _ _ fun τ' r' => riskZ_odrsuw_Dec_relabelBackA ag ag' G ε hag τ' r' q' hq' a

theorem Rf_odrsuw_relabelBackA (hag : ∀ y, ag' (some y) = ag y) (q' : Path (T.relabel (S.addLabelHom ι))) :
    Rf_odrsuw ownerInfo ag' G ε (T.relabel (S.addLabelHom ι)) q' =
      Rf_odrsuw ownerInfo ag G ε T (q'.relabelBack (S.addLabelHom ι)) := by
  have hl := Path.label_relabelBack q'
  cases hb : (q'.relabelBack (S.addLabelHom ι)).subtree.label? with
  | none =>
    rw [hb] at hl
    change q'.subtree.label? = none at hl
    rw [Rf_odrsuw_eq_zero_of_not_mem ownerInfo ag' G ε q' (fun z hz => by rw [hz] at hl; cases hl),
      Rf_odrsuw_eq_zero_of_not_mem ownerInfo ag G ε _ (fun z hz => by rw [hz] at hb; cases hb)]
  | some y =>
    rw [hb] at hl
    change q'.subtree.label? = some (some y) at hl
    rw [Rf_odrsuw_eq_lmax ownerInfo ag' G ε q' hl, Rf_odrsuw_eq_lmax ownerInfo ag G ε _ hb]
    exact lmax_congr _ fun a _ => rho_odrsuw_Dec_relabelBackA ag ag' G ε hag q' hl a

end transport

theorem odrsuw_ULI : (odrsuw (ownerInfos K)).ULI := by
  intro I O _ S ι ag ag' hag T _ ε _ G q
  exact ⟨Rb_odrsuw_relabelBackA ag ag' G ε hag q, Rf_odrsuw_relabelBackA ag ag' G ε hag q⟩

theorem odrsuw_g_ULI : (odrsuw_g (ownerInfos K)).ULI := by
  intro I O _ S ι ag ag' hag T _ ε _ G q
  exact ⟨Rb_odrsuw_g_eq_Rb_odrsuw_g _ _ _ _ G _ _ fun H _ => Rb_odrsuw_relabelBackA ag ag' H ε hag q,
    Rf_odrsuw_g_eq_Rf_odrsuw_g _ _ _ _ G _ _ fun H _ => Rf_odrsuw_relabelBackA ag ag' H ε hag q⟩

end Responsibility

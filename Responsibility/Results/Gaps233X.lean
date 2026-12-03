import Responsibility.Results.GapsA1
import Responsibility.Results.Variant_odrspuw_Inv
import Responsibility.Results.Atom_odrspuw

/-!
# Round 4 (agent C): the unrestricted (IZP) for odrspuw (6h); (IZPn) for odrspuw.t (7h)

As for variant 6 (`odrsuw_IZP`, `Results/GapsA1.lean`): the class field of `SimSpecIM` is not used
by variant 6h either, since its class maximum only sees members that are reachable in the
scenario (and that the history `π` leads to), and a member behind a branch of probability `0`
is never reached.  The scenario correspondence lemmas of `Results/Variant_odrspuw_Inv.lean` are
copied with `SimSpecLC` in place of `SimSpecIM`; the forward part is variant 6's.  The atom
closure inherits (IZPn) (`RF.atomClosure_IZPn`).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I : Type} [DecidableEq I] {S : Sig} {O : Type}

section corr
variable {ag : OwnerMap S I} {G : Group I} {ε : Event O} [DecidablePred ε]
variable {T T' : GTree S O K} {f : Path T' → Path T} {P : S.Y → Prop}
  (hs : SimSpecLC ag G f) (hP : ∀ y, Occ y T' → P y)
  (hfol : ∀ (π : Profile S) (q' : Path T'), (f q').follows ag G π = q'.follows ag G π)
include hs hP hfol

theorem ScenCorr.riskZ_odrspuw_Dec_eqLC {τ : Profile S} {r : Res T} {τ' : Profile S} {r' : Res T'}
    (hc : ScenCorr ag G ε f P τ r τ' r') (π : Profile S) (q' : Path T') {z : S.Y}
    (hq' : q'.subtree.label? = some z) (y : S.Y) (a : S.Act y) :
    riskZ_odrspuw_Dec (ag := ag) (G := G) (ε := ε) τ' r' π q' y a =
      riskZ_odrspuw_Dec (ag := ag) (G := G) (ε := ε) τ r π (f q') y a := by
  have hb := hs.lab q' z hq'
  unfold riskZ_odrspuw_Dec
  split_ifs with ha
  · refine lmax_eq_of_surj _ f (fun x' hx' => ?_) (fun x' hx' => ?_) (fun x hx => ?_)
    · have hr := ((Bool.and_eq_true _ _).mp (List.mem_filter.1 hx').2).1
      congr 1 <;> exact pmin_congr fun σ => hc.pos _ x' hr
    · obtain ⟨hm, hr⟩ := List.mem_filter.1 hx'
      obtain ⟨hre, hfo⟩ := (Bool.and_eq_true _ _).mp hr
      refine List.mem_filter.2 ⟨(ownerInfo_mem_cls ag G hb _).2
        (hs.lab x' z ((ownerInfo_mem_cls ag G hq' x').1 hm)), ?_⟩
      rw [hc.reach x' hre, hfol π x', hfo]
      rfl
    · obtain ⟨hm, hr⟩ := List.mem_filter.1 hx
      obtain ⟨hre, hfo⟩ := (Bool.and_eq_true _ _).mp hr
      obtain ⟨x', hx'b, hx'y, hx'r⟩ := hc.surj x z (hP z ⟨q', hq'⟩)
        ((ownerInfo_mem_cls ag G hb x).1 hm) hre
      refine ⟨x', List.mem_filter.2 ⟨(ownerInfo_mem_cls ag G hq' x').2 hx'y, ?_⟩, hx'b⟩
      rw [hx'r, ← hfol π x', hx'b, hfo]
      rfl
  · rfl

theorem ScenCorr.pathSum_odrspuw_eqLC {τ : Profile S} {r : Res T} {τ' : Profile S} {r' : Res T'}
    (hc : ScenCorr ag G ε f P τ r τ' r') (π : Profile S) (q' : Path T') :
    pathSum ag G T' (riskZ_odrspuw ownerInfo ag G ε T' τ' r' π) q' =
      pathSum ag G T (riskZ_odrspuw ownerInfo ag G ε T τ r π) (f q') := by
  refine hs.pathSum_eq _ _ (fun q' s s' y a _ hs1 hs2 => ?_)
    (fun q s hsing => riskZ_odrspuw_eq_zero_of_single ownerInfo ag G ε τ r π q s hsing) q'
  have hy := Step.label_of_actAt s' hs2
  rw [riskZ_odrspuw_eq_dec τ r π _ s hs1, riskZ_odrspuw_eq_dec τ' r' π q' s' hs2]
  exact (hc.riskZ_odrspuw_Dec_eqLC hs hP hfol π q' hy y a).symm

variable (H1 : ∀ (τ' : Profile S) (r' : Res T'), ∃ (τ : Profile S) (r : Res T),
    ScenCorr ag G ε f P τ r τ' r')
  (H2 : ∀ (τ : Profile S) (r : Res T), ∃ r' : Res T', ScenCorr ag G ε f P τ r τ r')
include H1 H2

theorem Rb_odrspuw_eq_of_corrLC (q' : Path T') :
    Rb_odrspuw ownerInfo ag G ε T' q' = Rb_odrspuw ownerInfo ag G ε T (f q') := by
  unfold Rb_odrspuw
  apply le_antisymm
  · refine pmax_le fun τ' => rmax_le fun r' => pmax_le fun π => ?_
    obtain ⟨τ, r, hc⟩ := H1 τ' r'
    rw [hc.pathSum_odrspuw_eqLC hs hP hfol π q']
    exact (le_pmax (fun π => pathSum ag G T (riskZ_odrspuw ownerInfo ag G ε T τ r π) (f q')) π).trans
      (le_pmax_rmax (fun τ r => pmax fun π => pathSum ag G T (riskZ_odrspuw ownerInfo ag G ε T τ r π)
        (f q')) τ r)
  · refine pmax_le fun τ => rmax_le fun r => pmax_le fun π => ?_
    obtain ⟨r', hc⟩ := H2 τ r
    rw [← hc.pathSum_odrspuw_eqLC hs hP hfol π q']
    exact (le_pmax (fun π => pathSum ag G T' (riskZ_odrspuw ownerInfo ag G ε T' τ r' π) q') π).trans
      (le_pmax_rmax (fun τ r' => pmax fun π => pathSum ag G T' (riskZ_odrspuw ownerInfo ag G ε T' τ r' π)
        q') τ r')

end corr

/-- **odrspuw (6h) satisfies the unrestricted (IZP)** -/
theorem odrspuw_IZP : (odrspuw (ownerInfos K)).IZP := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := IZP.simSpecLC (ag := ag) (G := G) hT h
  have hR := IZP.reachSpec (K := K) ag G ε
  refine ⟨fun _ => ?_, fun hd =>
    hR.Rf_odrsuw_eqLC h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q' hd⟩
  exact Rb_odrspuw_eq_of_corrLC hs (fun _ _ => trivial)
    (Ctx.back_follows_eq IZP.bk (fun _ => True) ag G (fun l _ π q' => IZP.bk_follows ag G π l q') h
      (fun _ _ => trivial))
    (fun τ' r' => let ⟨r, hrel⟩ := hR.toReachSpecLe.relRes_ex h hT (fun _ _ => trivial) r'
      ⟨τ', r, hR.scenCorr h hT (fun _ _ => trivial) hrel τ'⟩)
    (fun τ r => let ⟨r', hrel⟩ := hR.relRes_ex' h hT (fun _ _ => trivial) r
      ⟨r', hR.scenCorr h hT (fun _ _ => trivial) hrel τ⟩) q'

/-- **odrspuw (6h) satisfies (IZPn)** -/
theorem odrspuw_IZPn : (odrspuw (ownerInfos K)).IZPn := RF.IZPn_of_IZP _ odrspuw_IZP

/-- **odrspuw.t (7h) satisfies (IZPn)** -/
theorem odrspuw_t_IZPn : (odrspuw_t K).IZPn := RF.atomClosure_IZPn _ odrspuw_IZP

end Responsibility

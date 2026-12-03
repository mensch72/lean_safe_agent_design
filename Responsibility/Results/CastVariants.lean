import Responsibility.Results.CastAxioms
import Responsibility.Results.Family

/-!
# The variants of Heitzig and Hiller are mapped by order embeddings

`clbodm_isCast` … `odqsuw_isCast`: for a strictly monotone ring hom `φ : K →+* L`, the values of
variants 0–5 on the image of a tree are the images of the values.  The proofs read the
quantities of variants 1–4 off the likelihood table (`gammaL`, `muL`, `rhoL`, `inflL`, …,
`Results/SweepPCont.lean`): on an image tree the table is the image of the table
(`likeAt_isMap`), and every table quantity commutes with `φ` (`gammaL_map`, …).
-/

set_option linter.unusedSectionVars false

namespace Responsibility

variable {S : Sig} {O : Type} {K L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L]

open GTree.SameShape

section mapTable
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) {T : GTree S O K}
  (φ : K →+* L) (hφ : Monotone φ) (lk : Profile S → Profile S → Res T → Path T → K)
include hφ

theorem rmin_map (f : Res T → K) : (rmin T fun r => φ (f r)) = φ (rmin T f) :=
  lmin_map_mono hφ (map_zero φ) f _

theorem cmax_map (x : Path T) (f : Path T → K) :
    (cmax ownerInfo ag G T x fun q => φ (f q)) = φ (cmax ownerInfo ag G T x f) :=
  lmax_map_mono hφ (map_zero φ) f _

theorem gammaL_map (z : Path T) :
    gammaL (fun σ τ r q => φ (lk σ τ r q)) z = φ (gammaL lk z) := by
  unfold gammaL
  rw [← pmin_map hφ (map_zero φ)]
  refine pmin_congr fun σ => ?_
  rw [← pmin_map hφ (map_zero φ)]
  exact pmin_congr fun τ => rmin_map φ hφ _

theorem lamL_map (x : Path T) (σ : Profile S) :
    lamL ag G (fun σ τ r q => φ (lk σ τ r q)) x σ = φ (lamL ag G lk x σ) := by
  unfold lamL
  rw [← pmax_map hφ (map_zero φ)]
  refine pmax_congr fun τ => ?_
  rw [← rmax_map hφ (map_zero φ)]
  exact lmax_congr _ fun r _ => cmax_map ag G φ hφ x _

theorem muL_map (x : Path T) :
    muL ag G (fun σ τ r q => φ (lk σ τ r q)) x = φ (muL ag G lk x) := by
  unfold muL
  rw [← pmin_map hφ (map_zero φ)]
  exact pmin_congr fun σ => lamL_map ag G φ hφ lk x σ

theorem muActL_map (x : Path T) (o : Option (Σ y : S.Y, S.Act y)) :
    muActL ag G (fun σ τ r q => φ (lk σ τ r q)) x o = φ (muActL ag G lk x o) := by
  rcases o with _ | ⟨y, a⟩
  · exact muL_map ag G φ hφ lk x
  · unfold muActL
    rw [← pmin_map hφ (map_zero φ)]
    exact pmin_congr fun σ => lamL_map ag G φ hφ lk x _

theorem rhoL_map (x : Path T) (o : Option (Σ y : S.Y, S.Act y)) :
    rhoL ag G (fun σ τ r q => φ (lk σ τ r q)) x o = φ (rhoL ag G lk x o) := by
  rcases o with _ | ⟨y, a⟩
  · unfold rhoL; exact (map_zero φ).symm
  · unfold rhoL rhoDecL
    rw [← pmax_map hφ (map_zero φ)]
    refine pmax_congr fun τ => ?_
    rw [← rmax_map hφ (map_zero φ)]
    refine lmax_congr _ fun r _ => ?_
    rw [← cmax_map ag G φ hφ x]
    refine cmax_congr _ _ _ fun q _ => ?_
    rw [map_sub, ← pmin_map hφ (map_zero φ), ← pmin_map hφ (map_zero φ)]

theorem inflL_map (x : Path T) :
    inflL ag G (fun σ τ r q => φ (lk σ τ r q)) x = φ (inflL ag G lk x) := by
  unfold inflL
  rw [← pmax_map hφ (map_zero φ)]
  refine pmax_congr fun τ => ?_
  rw [← rmax_map hφ (map_zero φ)]
  refine lmax_congr _ fun r _ => ?_
  rw [← cmax_map ag G φ hφ x]
  refine cmax_congr _ _ _ fun q _ => ?_
  rw [map_sub, ← pmax_map hφ (map_zero φ), ← pmin_map hφ (map_zero φ)]

end mapTable

section variants
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] {T : GTree S O K} {T' : GTree S O L} (h : T.SameShape T')
  (φ : K →+* L) (hφ : StrictMono φ) (hm : h.IsMap φ)
include hφ hm

theorem lkT_isMap : lkT ag G ε h = fun σ τ r q => φ (lk0 ag G ε T σ τ r q) :=
  funext fun σ => funext fun τ => funext fun r => funext fun q =>
    likeAt_isMap ag G ε φ σ τ h hm r q

theorem Rb_clbodm_isMap (p : Path T) : Rb_clbodm ag G ε T' (h.transport p) = φ (Rb_clbodm ag G ε T p) := by
  unfold Rb_clbodm
  have hany : ∀ {α : Type} (l : List α) (P : α → Bool), l.any P = (l.map P).any id := by
    intro α l P
    rw [List.any_map]
    rfl
  have e : ((h.transport p).prefixes.any fun x =>
      x.1.subtree.isGdec ag G && x.2.target.certain ε && !x.1.subtree.certain ε) =
      (p.prefixes.any fun x =>
        x.1.subtree.isGdec ag G && x.2.target.certain ε && !x.1.subtree.certain ε) := by
    rw [hany, h.map_prefixes, hany p.prefixes]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    dsimp only
    rw [(h.sub x.1).isGdec_eq, GTree.SameShape.certain_eq ε ((h.sub x.1).stepSub x.2),
      GTree.SameShape.certain_eq ε (h.sub x.1)]
  rw [e]
  split_ifs <;> simp

/-- the backward sum along the path, transported and mapped -/
theorem pathSum_isMap (Δ' : (q : Path T') → Step q.subtree → L) (Δ : (q : Path T) → Step q.subtree → K)
    (hΔ : ∀ (x : Path T) (s : Step x.subtree), x.subtree.isGdec ag G = true →
      Δ' (h.transport x) ((h.sub x).stepFwd s) = φ (Δ x s)) (p : Path T) :
    pathSum ag G T' Δ' (h.transport p) = φ (pathSum ag G T Δ p) := by
  rw [pathSum_transport' ag G h]
  unfold pathSum
  rw [map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply]
  split_ifs with hg
  · exact hΔ x.1 x.2 hg
  · exact (map_zero φ).symm

theorem stepMax_isMap (Δ' : (q : Path T') → Step q.subtree → L) (Δ : (q : Path T) → Step q.subtree → K)
    (p : Path T) (hΔ : ∀ (s : Step p.subtree), Δ' (h.transport p) ((h.sub p).stepFwd s) = φ (Δ p s)) :
    stepMax T' Δ' (h.transport p) = φ (stepMax T Δ p) := by
  rw [stepMax_transport h]
  unfold stepMax
  rw [← lmax_map_mono hφ.monotone (map_zero φ)]
  exact lmax_congr _ fun s _ => hΔ s

theorem dgamma_isMap (x : Path T) (s : Step x.subtree) :
    dgamma ag G ε T' (h.transport x) ((h.sub x).stepFwd s) = φ (dgamma ag G ε T x s) := by
  rw [dgamma_transport ag G ε h, lkT_isMap ag G ε h φ hφ hm, gammaL_map _ hφ.monotone,
    gammaL_map _ hφ.monotone, ← map_sub, dgamma_eq_L]

theorem dmu_isMap (x : Path T) (s : Step x.subtree) :
    dmu ownerInfo ag G ε T' (h.transport x) ((h.sub x).stepFwd s) =
      φ (dmu ownerInfo ag G ε T x s) := by
  rw [dmu_transport ag G ε h, lkT_isMap ag G ε h φ hφ hm, muActL_map ag G φ hφ.monotone,
    muL_map ag G φ hφ.monotone, ← map_sub, dmu_eq_L]

theorem rho_isMap (x : Path T) (s : Step x.subtree) :
    rho ownerInfo ag G ε T' (h.transport x) ((h.sub x).stepFwd s) = φ (rho ownerInfo ag G ε T x s) := by
  rw [rho_transport ag G ε h, lkT_isMap ag G ε h φ hφ hm, rhoL_map ag G φ hφ.monotone, rho_eq_L]

theorem drho_isMap (x : Path T) (s : Step x.subtree) :
    drho ownerInfo ag G ε T' (h.transport x) ((h.sub x).stepFwd s) =
      φ (drho ownerInfo ag G ε T x s) := by
  rw [drho_transport ag G ε h, lkT_isMap ag G ε h φ hφ hm, drho_eq_L, map_sub,
    ← lmin_map_mono hφ.monotone (map_zero φ), rhoL_map ag G φ hφ.monotone]
  congr 1
  exact lmin_congr _ fun s' _ => rhoL_map ag G φ hφ.monotone _ x _

theorem influence_isMap (x : Path T) :
    influence ownerInfo ag G ε T' (h.transport x) = φ (influence ownerInfo ag G ε T x) := by
  rw [influence_eq_L, inflL_transport ag G ε h, lkT_isMap ag G ε h φ hφ hm,
    inflL_map ag G φ hφ.monotone, influence_eq_L]

theorem riskZ_isMap (τ : Profile S) (r : Res T) (x : Path T) (s : Step x.subtree) :
    riskZ ownerInfo ag G ε T' τ (h.resFwd r) (h.transport x) ((h.sub x).stepFwd s) =
      φ (riskZ ownerInfo ag G ε T τ r x s) := by
  unfold riskZ
  rw [(h.sub x).actAt_stepFwd s]
  rcases s.actAt with _ | ⟨y, a⟩
  · dsimp only; exact (map_zero φ).symm
  · dsimp only
    rw [cmax_transport ag G h x, ← cmax_map ag G φ hφ.monotone x]
    refine cmax_congr _ _ _ fun q _ => ?_
    simp only [likeAt_isMap ag G ε φ _ τ h hm r q, map_sub]
    rw [pmin_map hφ.monotone (map_zero φ), pmin_map hφ.monotone (map_zero φ)]

end variants

/-! ### The responsibility functions -/

section rf
variable (φ : K →+* L) (hφ : StrictMono φ)
include hφ

theorem clbodm_isCast : (clbodm K).IsCast φ (clbodm L) := fun S ag _ _ h hm ε _ G p =>
  ⟨Rb_clbodm_isMap ag G ε h φ hφ hm p, (map_zero φ).symm⟩

theorem lbods_isCast : (lbods K).IsCast φ (lbods L) := fun S ag _ _ h hm ε _ G p =>
  ⟨pathSum_isMap ag G h φ hφ hm _ _ (fun x s _ => dgamma_isMap ag G ε h φ hφ hm x s) p,
    stepMax_isMap h φ hφ hm _ _ p (fun s => dgamma_isMap ag G ε h φ hφ hm p s)⟩

theorem quwods_isCast : (quwods (ownerInfos K)).IsCast φ (quwods (ownerInfos L)) := fun S ag _ _ h hm ε _ G p =>
  ⟨pathSum_isMap ag G h φ hφ hm _ _ (fun x s _ => dmu_isMap ag G ε h φ hφ hm x s) p,
    stepMax_isMap h φ hφ hm _ _ p (fun s => dmu_isMap ag G ε h φ hφ hm p s)⟩

theorem odquws_isCast : (odquws (ownerInfos K)).IsCast φ (odquws (ownerInfos L)) := fun S ag _ _ h hm ε _ G p =>
  ⟨pathSum_isMap ag G h φ hφ hm _ _ (fun x s _ => rho_isMap ag G ε h φ hφ hm x s) p,
    influence_isMap ag G ε h φ hφ hm p⟩

theorem odquwns_isCast : (odquwns (ownerInfos K)).IsCast φ (odquwns (ownerInfos L)) := fun S ag _ _ h hm ε _ G p =>
  ⟨pathSum_isMap ag G h φ hφ hm _ _ (fun x s _ => drho_isMap ag G ε h φ hφ hm x s) p,
    stepMax_isMap h φ hφ hm _ _ p (fun s => drho_isMap ag G ε h φ hφ hm p s)⟩

theorem odqsuw_isCast : (odqsuw (ownerInfos K)).IsCast φ (odqsuw (ownerInfos L)) := by
  intro I O _ S ag T T' h hm ε _ G p
  refine ⟨?_, stepMax_isMap h φ hφ hm _ _ p (fun s => rho_isMap ag G ε h φ hφ hm p s)⟩
  show (pmax fun τ => rmax T' fun r => pathSum ag G T' (riskZ ownerInfo ag G ε T' τ r) _) =
    φ (pmax fun τ => rmax T fun r => pathSum ag G T (riskZ ownerInfo ag G ε T τ r) p)
  rw [← pmax_map hφ.monotone (map_zero φ)]
  refine pmax_congr fun τ => ?_
  rw [rmax_resFwd h, ← rmax_map hφ.monotone (map_zero φ)]
  exact lmax_congr _ fun r _ => pathSum_isMap ag G h φ hφ hm _ _
    (fun x s _ => riskZ_isMap ag G ε h φ hφ hm τ r x s) p

end rf

end Responsibility

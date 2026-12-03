import Responsibility.Results.CastVariants
import Responsibility.Results.PastWeighted
import Responsibility.Results.Variant_odrspuw
import Responsibility.Results.Atom_odrspuw

/-!
# Variants 6h, eodpsuw and eodksuw are mapped by order embeddings

On the image of a tree under a strictly monotone ring hom `φ`, path probabilities, cells, cell
masses and cell likelihoods are the images (`prob_isMap`, `cellE_transport`,
`cellMass_isMap`, `cellLike_isMap`), hence so are the values of eodpsuw (`eodpsuw_isCast`), of
eodksuw (`eodksuw_isCast`, with `fuzzyMax_map`) and of variant 6h (`odrspuw_isCast`), and of their atom
closures (`eodpsuw_t_isCast`, `eodksuw_t_isCast`, `odrspuw_t_isCast`).
-/

set_option linter.unusedSectionVars false

namespace Responsibility

variable {S : Sig} {O : Type} {K L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L]

open GTree.SameShape

namespace GTree.SameShape

/-- positions of `t'` read back on `t` -/
def untransport : {t : GTree S O K} → {t' : GTree S O L} → t.SameShape t' → Path t' → Path t
  | _, _, .outcome _, .here => .here
  | _, _, .decision _ _, .here => .here
  | _, _, .ambiguity _ _, .here => .here
  | _, _, .chance _ _ _ _, .here => .here
  | _, _, .decision _ h, .cons (.dec a) q => .cons (.dec a) (untransport (h a) q)
  | _, _, .ambiguity _ h, .cons (.amb i) q => .cons (.amb i) (untransport (h i) q)
  | _, _, .chance _ _ _ h, .cons (.chn i) q => .cons (.chn i) (untransport (h i) q)

theorem untransport_transport : ∀ {t : GTree S O K} {t' : GTree S O L} (h : t.SameShape t')
    (q : Path t), untransport h (h.transport q) = q
  | _, _, .outcome _, .here => rfl
  | _, _, .decision _ _, .here => rfl
  | _, _, .ambiguity _ _, .here => rfl
  | _, _, .chance _ _ _ _, .here => rfl
  | _, _, .decision _ h, .cons (.dec a) q => congrArg (Path.cons _) (untransport_transport (h a) q)
  | _, _, .ambiguity _ h, .cons (.amb i) q => congrArg (Path.cons _) (untransport_transport (h i) q)
  | _, _, .chance _ _ _ h, .cons (.chn i) q => congrArg (Path.cons _) (untransport_transport (h i) q)

theorem transport_injective {t : GTree S O K} {t' : GTree S O L} (h : t.SameShape t') :
    Function.Injective h.transport := fun q q' e => by
  rw [← untransport_transport h q, e, untransport_transport]

variable {φ : K →+* L}

theorem prob_isMap : ∀ {t : GTree S O K} {t' : GTree S O L} {h : t.SameShape t'}, h.IsMap φ →
    ∀ q : Path t, (h.transport q).prob = φ q.prob
  | _, _, .outcome _, _, .here => (map_one φ).symm
  | _, _, .decision _ _, _, .here => (map_one φ).symm
  | _, _, .ambiguity _ _, _, .here => (map_one φ).symm
  | _, _, .chance _ _ _ _, _, .here => (map_one φ).symm
  | _, _, .decision _ _, hm, .cons (.dec a) q => prob_isMap (hm a) q
  | _, _, .ambiguity _ _, hm, .cons (.amb i) q => prob_isMap (hm i) q
  | _, _, @SameShape.chance _ _ _ _ _ p p' _ _ h, hm, .cons (.chn i) q => by
      show p' i * ((h i).transport q).prob = φ (p i * q.prob)
      rw [hm.1 i, map_mul]
      exact congrArg _ (prob_isMap (hm.2 i) q)

theorem reachP_isMap (hpos : ∀ x, 0 < φ x ↔ 0 < x) (π : Profile S) :
    ∀ {t : GTree S O K} {t' : GTree S O L} {h : t.SameShape t'}, h.IsMap φ → ∀ (r : Res t) (q : Path t),
      Path.reachP π (h.resFwd r) (h.transport q) = Path.reachP π r q
  | _, _, .outcome _, _, _, .here => rfl
  | _, _, .decision _ _, _, _, .here => rfl
  | _, _, .ambiguity _ _, _, _, .here => rfl
  | _, _, .chance _ _ _ _, _, _, .here => rfl
  | _, _, @SameShape.decision _ _ _ _ y _ _ h, hm, r, .cons (.dec a) q => by
      show (decide (π y = a) && Path.reachP π ((h a).resFwd (r a)) ((h a).transport q)) =
        (decide (π y = a) && Path.reachP π (r a) q)
      rw [reachP_isMap hpos π (hm a) (r a) q]
  | _, _, .ambiguity _ h, hm, (i, r), .cons (.amb j) q => by
      show (decide (i = j) && Path.reachP π ((h j).resFwd (r j)) ((h j).transport q)) =
        (decide (i = j) && Path.reachP π (r j) q)
      rw [reachP_isMap hpos π (hm j) (r j) q]
  | _, _, @SameShape.chance _ _ _ _ ι p p' _ _ h, hm, r, .cons (.chn j) q => by
      show (decide (0 < p' j) && Path.reachP π ((h j).resFwd (r j)) ((h j).transport q)) =
        (decide (0 < p j) && Path.reachP π (r j) q)
      rw [reachP_isMap hpos π (hm.2 j) (r j) q, hm.1 j, decide_eq_decide.2 (hpos (p j))]

theorem ownerCls_transport {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I)
    {t : GTree S O K} {t' : GTree S O L} (h : t.SameShape t') (p : Path t) :
    (ownerInfo : InfoModel I S O L).cls t' ag G (h.transport p) =
      ((ownerInfo : InfoModel I S O K).cls t ag G p).map h.transport := by
  show h.transport p :: _ = h.transport p :: _
  congr 1
  rw [h.label_transport p]
  rcases p.subtree.label? with _ | y
  · rfl
  · exact h.positions_eq y

end GTree.SameShape

section cells
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] {T : GTree S O K} {T' : GTree S O L} (h : T.SameShape T')
  (φ : K →+* L) (hφ : StrictMono φ) (hm : h.IsMap φ)
include hφ hm

theorem cellE_transportC (τ π : Profile S) (r : Res T) (p : Path T) :
    cellE ownerInfo ag G T' τ π (h.resFwd r) (h.transport p) =
      (cellE ownerInfo ag G T τ π r p).map h.transport := by
  unfold cellE
  rw [ownerCls_transport ag G h p, List.dedup_map_of_injective h.transport_injective,
    List.filter_map]
  congr 1
  refine List.filter_congr fun q _ => ?_
  exact reachP_isMap (pos_iff_of_strictMono φ hφ) _ hm r q

theorem cellMass_isMap (τ π : Profile S) (r : Res T) (p : Path T) :
    cellMass ownerInfo ag G T' τ π (h.resFwd r) (h.transport p) = φ (cellMass ownerInfo ag G T τ π r p) := by
  unfold cellMass
  rw [cellE_transportC ag G h φ hφ hm, List.map_map, map_list_sum, List.map_map]
  congr 1
  exact List.map_congr_left fun q _ => prob_isMap hm q

theorem cellLike_isMap (τ π : Profile S) (r : Res T) (p : Path T) (σ : Profile S) :
    cellLike ownerInfo ag G ε T' τ π (h.resFwd r) (h.transport p) σ =
      φ (cellLike ownerInfo ag G ε T τ π r p σ) := by
  unfold cellLike
  rw [cellMass_isMap ag G h φ hφ hm, map_div₀, cellE_transportC ag G h φ hφ hm, List.map_map,
    map_list_sum, List.map_map]
  congr 2
  refine List.map_congr_left fun q _ => ?_
  simp only [Function.comp_apply, map_mul, prob_isMap hm q, likeAt_isMap ag G ε φ σ τ h hm r q]

theorem pastsE_eqC (τ : Profile S) (r : Res T) (p : Path T) :
    pastsE ownerInfo ag G T' τ (h.resFwd r) (h.transport p) = pastsE ownerInfo ag G T τ r p := by
  unfold pastsE
  refine List.filter_congr fun π _ => ?_
  rw [cellE_transportC ag G h φ hφ hm, List.isEmpty_map]

theorem riskZ_eodpsuw_Dec_isMap (τ : Profile S) (r : Res T) (p : Path T) (y : S.Y) (a : S.Act y) :
    riskZ_eodpsuw_Dec ownerInfo ag G ε T' τ (h.resFwd r) (h.transport p) y a =
      φ (riskZ_eodpsuw_Dec ownerInfo ag G ε T τ r p y a) := by
  unfold riskZ_eodpsuw_Dec
  rw [pastsE_eqC ag G h φ hφ hm, ← lmax_map_mono hφ.monotone (map_zero φ)]
  refine lmax_congr _ fun π _ => ?_
  simp only [cellLike_isMap ag G ε h φ hφ hm, map_sub]
  rw [pmin_map hφ.monotone (map_zero φ), pmin_map hφ.monotone (map_zero φ)]

theorem riskZ_eodpsuw_isMap (τ : Profile S) (r : Res T) (x : Path T) (s : Step x.subtree) :
    riskZ_eodpsuw ownerInfo ag G ε T' τ (h.resFwd r) (h.transport x) ((h.sub x).stepFwd s) =
      φ (riskZ_eodpsuw ownerInfo ag G ε T τ r x s) := by
  unfold riskZ_eodpsuw
  rw [(h.sub x).actAt_stepFwd s]
  rcases s.actAt with _ | ⟨y, a⟩
  · dsimp only; exact (map_zero φ).symm
  · exact riskZ_eodpsuw_Dec_isMap ag G ε h φ hφ hm τ r x y a

theorem zStar_isMap (p : Path T) :
    zStar ownerInfo ag G T' (h.transport p) = φ (zStar ownerInfo ag G T p) := by
  unfold zStar
  rw [← pmax_map hφ.monotone (map_zero φ)]
  refine pmax_congr fun τ => ?_
  rw [rmax_resFwd h, ← rmax_map hφ.monotone (map_zero φ)]
  refine lmax_congr _ fun r _ => ?_
  rw [← pmax_map hφ.monotone (map_zero φ)]
  exact pmax_congr fun π => cellMass_isMap ag G h φ hφ hm τ π r p

theorem riskZ_eodksuw_Dec_isMap (τ : Profile S) (r : Res T) (p : Path T) (y : S.Y) (a : S.Act y) :
    riskZ_eodksuw_Dec ownerInfo ag G ε T' τ (h.resFwd r) (h.transport p) y a =
      φ (riskZ_eodksuw_Dec ownerInfo ag G ε T τ r p y a) := by
  unfold riskZ_eodksuw_Dec
  rw [fuzzyMax_map φ hφ, List.map_map]
  congr 1
  refine List.map_congr_left fun π _ => ?_
  simp only [Function.comp_apply, Prod.map]
  unfold membW shortW
  rw [cellMass_isMap ag G h φ hφ hm, zStar_isMap ag G h φ hφ hm, map_div₀, map_sub,
    ← pmin_map hφ.monotone (map_zero φ), ← pmin_map hφ.monotone (map_zero φ)]
  simp only [cellLike_isMap ag G ε h φ hφ hm]

theorem riskZ_eodksuw_isMap (τ : Profile S) (r : Res T) (x : Path T) (s : Step x.subtree) :
    riskZ_eodksuw ownerInfo ag G ε T' τ (h.resFwd r) (h.transport x) ((h.sub x).stepFwd s) =
      φ (riskZ_eodksuw ownerInfo ag G ε T τ r x s) := by
  unfold riskZ_eodksuw
  rw [(h.sub x).actAt_stepFwd s]
  rcases s.actAt with _ | ⟨y, a⟩
  · dsimp only; exact (map_zero φ).symm
  · exact riskZ_eodksuw_Dec_isMap ag G ε h φ hφ hm τ r x y a

theorem riskZ_odrspuw_isMap (τ : Profile S) (r : Res T) (π : Profile S) (x : Path T) (s : Step x.subtree) :
    riskZ_odrspuw ownerInfo ag G ε T' τ (h.resFwd r) π (h.transport x) ((h.sub x).stepFwd s) =
      φ (riskZ_odrspuw ownerInfo ag G ε T τ r π x s) := by
  unfold riskZ_odrspuw
  rw [(h.sub x).actAt_stepFwd s]
  rcases s.actAt with _ | ⟨y, a⟩
  · dsimp only; exact (map_zero φ).symm
  · dsimp only
    split_ifs
    · rw [lmax_cls_transport ag G h x _ _ (fun q => by
        rw [reachable_isMap ag G (pos_iff_of_strictMono φ hφ) τ h hm r q, follows_transport]),
        ← lmax_map_mono hφ.monotone (map_zero φ)]
      refine lmax_congr _ fun q _ => ?_
      simp only [likeAt_isMap ag G ε φ _ τ h hm r q, map_sub]
      rw [pmin_map hφ.monotone (map_zero φ), pmin_map hφ.monotone (map_zero φ)]
    · exact (map_zero φ).symm

/-- a scenario maximum of a path sum, transported and mapped -/
theorem scen_isMap (F : Profile S → Res T → (q : Path T) → Step q.subtree → K)
    (F' : Profile S → Res T' → (q : Path T') → Step q.subtree → L)
    (hF : ∀ τ r x s, x.subtree.isGdec ag G = true →
      F' τ (h.resFwd r) (h.transport x) ((h.sub x).stepFwd s) = φ (F τ r x s)) (p : Path T) :
    (pmax fun τ => rmax T' fun r => pathSum ag G T' (F' τ r) (h.transport p)) =
      φ (pmax fun τ => rmax T fun r => pathSum ag G T (F τ r) p) := by
  rw [← pmax_map hφ.monotone (map_zero φ)]
  refine pmax_congr fun τ => ?_
  rw [rmax_resFwd h, ← rmax_map hφ.monotone (map_zero φ)]
  exact lmax_congr _ fun r _ => pathSum_isMap ag G h φ hφ hm _ _ (fun x s hg => hF τ r x s hg) p

/-- a scenario maximum of a step term, transported and mapped -/
theorem scenStep_isMap (F : Profile S → Res T → (q : Path T) → Step q.subtree → K)
    (F' : Profile S → Res T' → (q : Path T') → Step q.subtree → L)
    (hF : ∀ τ r x s, F' τ (h.resFwd r) (h.transport x) ((h.sub x).stepFwd s) = φ (F τ r x s))
    (p : Path T) :
    stepMax T' (fun q s => pmax fun τ => rmax T' fun r => F' τ r q s) (h.transport p) =
      φ (stepMax T (fun q s => pmax fun τ => rmax T fun r => F τ r q s) p) := by
  refine stepMax_isMap h φ hφ hm _ _ p fun s => ?_
  rw [← pmax_map hφ.monotone (map_zero φ)]
  refine pmax_congr fun τ => ?_
  rw [rmax_resFwd h, ← rmax_map hφ.monotone (map_zero φ)]
  exact lmax_congr _ fun r _ => hF τ r p s

end cells

section rf
variable (φ : K →+* L) (hφ : StrictMono φ)
include hφ

theorem eodpsuw_isCast : (eodpsuw (ownerInfos K)).IsCast φ (eodpsuw (ownerInfos L)) :=
  fun S ag _ _ h hm ε _ G p =>
    ⟨scen_isMap ag G h φ hφ hm _ _ (fun τ r x s _ => riskZ_eodpsuw_isMap ag G ε h φ hφ hm τ r x s) p,
      scenStep_isMap h φ hφ hm _ _ (fun τ r x s => riskZ_eodpsuw_isMap ag G ε h φ hφ hm τ r x s) p⟩

theorem eodksuw_isCast : (eodksuw (ownerInfos K)).IsCast φ (eodksuw (ownerInfos L)) :=
  fun S ag _ _ h hm ε _ G p =>
    ⟨scen_isMap ag G h φ hφ hm _ _ (fun τ r x s _ => riskZ_eodksuw_isMap ag G ε h φ hφ hm τ r x s) p,
      scenStep_isMap h φ hφ hm _ _ (fun τ r x s => riskZ_eodksuw_isMap ag G ε h φ hφ hm τ r x s) p⟩

theorem odrspuw_isCast : (odrspuw (ownerInfos K)).IsCast φ (odrspuw (ownerInfos L)) := by
  intro I O _ S ag T T' h hm ε _ G p
  refine ⟨?_, ((odrsuw_isCast φ hφ) S ag T T' h hm ε G p).2⟩
  show (pmax fun τ => rmax T' fun r => pmax fun π => pathSum ag G T' (riskZ_odrspuw ownerInfo ag G ε T' τ r π) _) =
    φ (pmax fun τ => rmax T fun r => pmax fun π => pathSum ag G T (riskZ_odrspuw ownerInfo ag G ε T τ r π) p)
  rw [← pmax_map hφ.monotone (map_zero φ)]
  refine pmax_congr fun τ => ?_
  rw [rmax_resFwd h, ← rmax_map hφ.monotone (map_zero φ)]
  refine lmax_congr _ fun r _ => ?_
  rw [← pmax_map hφ.monotone (map_zero φ)]
  exact pmax_congr fun π => pathSum_isMap ag G h φ hφ hm _ _
    (fun x s _ => riskZ_odrspuw_isMap ag G ε h φ hφ hm τ r π x s) p

theorem eodpsuw_t_isCast : (eodpsuw_t K).IsCast φ (eodpsuw_t L) :=
  RF.IsCast.atomClosure hφ.monotone (eodpsuw_isCast φ hφ)

theorem eodksuw_t_isCast : (eodksuw_t K).IsCast φ (eodksuw_t L) :=
  RF.IsCast.atomClosure hφ.monotone (eodksuw_isCast φ hφ)

theorem odrspuw_t_isCast : (odrspuw_t K).IsCast φ (odrspuw_t L) :=
  RF.IsCast.atomClosure hφ.monotone (odrspuw_isCast φ hφ)

end rf

end Responsibility

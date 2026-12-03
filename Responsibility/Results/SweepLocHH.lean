import Responsibility.Results.GapsA3

/-!
# Sweep: (Loc), hence (LocPos), for the variants of Heitzig and Hiller (0–4)

(Loc) (`RF.Loc`, `Results/ForwardF.lean`): forward responsibility at a complete-information
decision node of the group equals forward responsibility at the root of its subtree, taken as a
tree of its own.  (Loc) ⇒ (LocPos) (`RF.LocPos_of_Loc`).

* Strict causation has forward value `0` (`clbodm_Loc`), variant 1's forward value reads only
  the subtree (`lbods_Loc`, by `rfl`).
* Variants 2, 3, 4 read the whole tree only through the information class of the node and
  the resolutions of the whole tree.  At a node whose label occurs once the class is the node
  itself (`cmax_eq_self`), the likelihood there is that of the subtree under the restricted
  resolution, and restriction is surjective (`Res.restrict_surj`); so `λ`, `μ`, `ρ`, the minimal
  risk and the influence agree with those at the root of the subtree (`lam_loc`, `rhoDec_loc`,
  `influence_loc`), and so do `Δμ`, `Δρ` (`quwods_Loc`, `odquws_Loc`, `odquwns_Loc`).  Positivity of the
  probabilities is not needed (unlike eodpsuw, odrsuw: variant 6 fails (Loc) at a node behind a
  zero-probability branch).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type}

omit [DecidableEq I] in
/-- every resolution of the subtree at `p` is the restriction of one of the whole tree -/
theorem Res.restrict_surj {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] : ∀ {t : GTree S O K} (p : Path t),
    Function.Surjective (fun r : Res t => r.restrict p)
  | _, .here => fun r' => ⟨r', rfl⟩
  | .decision y child, .cons (.dec a) p => fun r' => by
      obtain ⟨r1, h1⟩ := Res.restrict_surj (t := child a) p r'
      refine ⟨Res.extendDec a r1, ?_⟩
      change Res.restrict (t := child a) ((Res.extendDec a r1 : Res (.decision y child)) a) p = r'
      rw [Res.extendDec_self]
      exact h1
  | .ambiguity ι child, .cons (.amb i) p => fun r' => by
      obtain ⟨r1, h1⟩ := Res.restrict_surj (t := child i) p r'
      refine ⟨Res.extendAmb i r1, ?_⟩
      change Res.restrict (t := child i) ((Res.extendAmb i r1 : Res (.ambiguity ι child)).2 i) p = r'
      rw [Res.extendAmb_self]
      exact h1
  | .chance ι q child, .cons (.chn i) p => fun r' => by
      obtain ⟨r1, h1⟩ := Res.restrict_surj (t := child i) p r'
      refine ⟨Res.extendChn i r1, ?_⟩
      change Res.restrict (t := child i) ((Res.extendChn i r1 : Res (.chance ι q child)) i) p = r'
      rw [Res.extendChn_self]
      exact h1

section loc
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε] {T : GTree S O K}

/-- the class maximum at a position whose label has no other position -/
theorem cmax_eq_self {p : Path T} {y : S.Y} (hp : p.subtree.label? = some y)
    (hu : ∀ x : Path T, x.subtree.label? = some y → x = p) (f : Path T → K) :
    cmax ownerInfo ag G T p f = f p :=
  le_antisymm (cmax_le ownerInfo ag G fun q hq => by rw [hu q ((ownerInfo_mem_cls ag G hp q).1 hq)])
    (self_le_cmax ownerInfo ag G p f)

variable (hT : T.WF) {p : Path T} {y : S.Y} (hp : p.subtree.label? = some y)
  (hc : T.countLabel y = 1)
include hT hp hc

theorem lam_loc (σ : Profile S) :
    lam ownerInfo ag G ε T p σ = lam ownerInfo ag G ε p.subtree .here σ := by
  have hu := eq_of_count_one hc hp
  have hu' := eq_here_of_label (hT.subtree p) hp
  unfold lam
  refine pmax_congr fun τ => ?_
  rw [rmax_congr fun r => cmax_eq_self ag G hp hu _,
    rmax_congr fun r' => cmax_eq_self ag G (T := p.subtree) (p := .here) hp hu' _]
  exact rmax_comp_surj (Res.restrict_surj p) fun r' => like ag G ε σ τ p.subtree r'

theorem rhoDec_loc (y' : S.Y) (a : S.Act y') :
    rhoDec ownerInfo ag G ε T p y' a = rhoDec ownerInfo ag G ε p.subtree .here y' a := by
  have hu := eq_of_count_one hc hp
  have hu' := eq_here_of_label (hT.subtree p) hp
  unfold rhoDec
  refine pmax_congr fun τ => ?_
  rw [rmax_congr fun r => cmax_eq_self ag G hp hu _,
    rmax_congr fun r' => cmax_eq_self ag G (T := p.subtree) (p := .here) hp hu' _]
  exact rmax_comp_surj (Res.restrict_surj p) fun r' =>
    (pmin fun σ => like ag G ε (Function.update σ y' a) τ p.subtree r') -
      pmin fun σ => like ag G ε σ τ p.subtree r'

theorem influence_loc :
    influence ownerInfo ag G ε T p = influence ownerInfo ag G ε p.subtree .here := by
  have hu := eq_of_count_one hc hp
  have hu' := eq_here_of_label (hT.subtree p) hp
  unfold influence
  refine pmax_congr fun τ => ?_
  rw [rmax_congr fun r => cmax_eq_self ag G hp hu _,
    rmax_congr fun r' => cmax_eq_self ag G (T := p.subtree) (p := .here) hp hu' _]
  exact rmax_comp_surj (Res.restrict_surj p) fun r' =>
    (pmax fun σ => like ag G ε σ τ p.subtree r') - pmin fun σ => like ag G ε σ τ p.subtree r'

theorem mu_loc : mu ownerInfo ag G ε T p = mu ownerInfo ag G ε p.subtree .here :=
  pmin_congr fun σ => lam_loc ag G ε hT hp hc σ

theorem dmu_loc (s : Step p.subtree) :
    dmu ownerInfo ag G ε T p s = dmu ownerInfo ag G ε p.subtree .here s := by
  have key : ∀ o : Option (Σ y : S.Y, S.Act y),
      (match o with
        | some ⟨y, a⟩ => muActDec ownerInfo ag G ε T p y a
        | none => mu ownerInfo ag G ε T p) =
      (match o with
        | some ⟨y, a⟩ => muActDec ownerInfo ag G ε p.subtree .here y a
        | none => mu ownerInfo ag G ε p.subtree .here) := by
    rintro (_ | ⟨y', a⟩)
    · exact mu_loc ag G ε hT hp hc
    · exact pmin_congr fun σ => lam_loc ag G ε hT hp hc (Function.update σ y' a)
  show (match s.actAt with
        | some ⟨y, a⟩ => muActDec ownerInfo ag G ε T p y a
        | none => mu ownerInfo ag G ε T p) - mu ownerInfo ag G ε T p =
      (match s.actAt with
        | some ⟨y, a⟩ => muActDec ownerInfo ag G ε p.subtree .here y a
        | none => mu ownerInfo ag G ε p.subtree .here) - mu ownerInfo ag G ε p.subtree .here
  rw [key, mu_loc ag G ε hT hp hc]

theorem rho_loc (s : Step p.subtree) :
    rho ownerInfo ag G ε T p s = rho ownerInfo ag G ε p.subtree .here s := by
  have key : ∀ o : Option (Σ y : S.Y, S.Act y),
      (match o with
        | some ⟨y, a⟩ => rhoDec ownerInfo ag G ε T p y a
        | none => 0) =
      (match o with
        | some ⟨y, a⟩ => rhoDec ownerInfo ag G ε p.subtree .here y a
        | none => 0) := by
    rintro (_ | ⟨y', a⟩)
    · rfl
    · exact rhoDec_loc ag G ε hT hp hc y' a
  exact key s.actAt

theorem drho_loc (s : Step p.subtree) :
    drho ownerInfo ag G ε T p s = drho ownerInfo ag G ε p.subtree .here s := by
  show rho ownerInfo ag G ε T p s - lmin (rho ownerInfo ag G ε T p) (Step.all p.subtree) =
    rho ownerInfo ag G ε p.subtree .here s -
      lmin (rho ownerInfo ag G ε p.subtree .here) (Step.all p.subtree)
  rw [rho_loc ag G ε hT hp hc s, lmin_congr _ fun s' _ => rho_loc ag G ε hT hp hc s']
  rfl

end loc

theorem clbodm_Loc : (clbodm K).Loc := fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl

theorem lbods_Loc : (lbods K).Loc := fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl

theorem quwods_Loc : (quwods (ownerInfos K)).Loc := fun _ ag _ hT ε _ G _ _ hp _ hc =>
  lmax_congr _ fun s _ => dmu_loc ag G ε hT hp hc s

theorem odquws_Loc : (odquws (ownerInfos K)).Loc := fun _ ag _ hT ε _ G _ _ hp _ hc =>
  influence_loc ag G ε hT hp hc

theorem odquwns_Loc : (odquwns (ownerInfos K)).Loc := fun _ ag _ hT ε _ G _ _ hp _ hc =>
  lmax_congr _ fun s _ => drho_loc ag G ε hT hp hc s

theorem clbodm_LocPos : (clbodm K).LocPos := RF.LocPos_of_Loc _ clbodm_Loc
theorem lbods_LocPos : (lbods K).LocPos := RF.LocPos_of_Loc _ lbods_Loc
theorem quwods_LocPos : (quwods (ownerInfos K)).LocPos := RF.LocPos_of_Loc _ quwods_Loc
theorem odquws_LocPos : (odquws (ownerInfos K)).LocPos := RF.LocPos_of_Loc _ odquws_Loc
theorem odquwns_LocPos : (odquwns (ownerInfos K)).LocPos := RF.LocPos_of_Loc _ odquwns_Loc

end Responsibility

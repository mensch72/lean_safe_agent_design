import Responsibility.Results.CastPAM
import Responsibility.Results.RecallDom
import Responsibility.Results.RecallGSA
import Responsibility.Results.ClaimsDPAM
import Responsibility.Results.GapsBPAM
import Responsibility.Results.PAMweighted
import Responsibility.Results.PastWeightedAMF

/-!
# The perfect-group-recall axioms are pulled back along an order embedding

Perfect group recall, `chanceLate`, `noChanceAfterG` and root dominance are carried by a shape
correspondence (`pgr_transport`, `chanceLate_eq`, …).  With them (JFRpgr), (JFRci), (GSApgr),
(DomZeroPGR), (DomZeroCI), (PAMpgr), and the nesting-restricted (PAMn), (PAMn′), (AMFf), (AMFfn)
are pulled back.
-/

set_option linter.unusedSectionVars false

namespace Responsibility

variable {S : Sig} {O : Type} {K L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L]

open GTree.SameShape

namespace GTree.SameShape

variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I)

theorem gHist_transport : ∀ {t : GTree S O K} {t' : GTree S O L} (h : t.SameShape t') (q : Path t),
    (h.transport q).gHist ag G = q.gHist ag G
  | _, _, .outcome _, .here => rfl
  | _, _, .decision _ _, .here => rfl
  | _, _, .ambiguity _ _, .here => rfl
  | _, _, .chance _ _ _ _, .here => rfl
  | _, _, .decision _ h, .cons (.dec a) q => congrArg (_ ++ ·) (gHist_transport (h a) q)
  | _, _, .ambiguity _ h, .cons (.amb i) q => gHist_transport (h i) q
  | _, _, .chance _ _ _ h, .cons (.chn i) q => gHist_transport (h i) q

theorem noChn_transport : ∀ {t : GTree S O K} {t' : GTree S O L} (h : t.SameShape t') (q : Path t),
    (h.transport q).noChn = q.noChn
  | _, _, .outcome _, .here => rfl
  | _, _, .decision _ _, .here => rfl
  | _, _, .ambiguity _ _, .here => rfl
  | _, _, .chance _ _ _ _, .here => rfl
  | _, _, .decision _ h, .cons (.dec a) q => noChn_transport (h a) q
  | _, _, .ambiguity _ h, .cons (.amb i) q => noChn_transport (h i) q
  | _, _, .chance _ _ _ _, .cons (.chn _) _ => rfl

theorem noChanceAfterG_transport : ∀ {t : GTree S O K} {t' : GTree S O L} (h : t.SameShape t')
    (q : Path t), (h.transport q).noChanceAfterG ag G = q.noChanceAfterG ag G
  | _, _, .outcome _, .here => rfl
  | _, _, .decision _ _, .here => rfl
  | _, _, .ambiguity _ _, .here => rfl
  | _, _, .chance _ _ _ _, .here => rfl
  | _, _, .decision y h, .cons (.dec a) q =>
      congrArg₂ (fun x z => if ag y ∈ G then x else z) (noChn_transport (h a) q)
        (noChanceAfterG_transport (h a) q)
  | _, _, .ambiguity _ h, .cons (.amb i) q => noChanceAfterG_transport (h i) q
  | _, _, .chance _ _ _ h, .cons (.chn i) q => noChanceAfterG_transport (h i) q

theorem chanceLate_eq : ∀ {t : GTree S O K} {t' : GTree S O L} (_ : t.SameShape t'),
    t'.chanceLate ag G = t.chanceLate ag G
  | _, _, .outcome _ => rfl
  | _, _, .decision y h => by
      simp only [GTree.chanceLate]
      exact congrArg _ (funext fun a => chanceLate_eq (h a))
  | _, _, .ambiguity ι h => by
      simp only [GTree.chanceLate]
      exact congrArg _ (funext fun i => chanceLate_eq (h i))
  | _, _, .chance ι _ _ h => by
      simp only [GTree.chanceLate]
      exact congrArg _ (funext fun i => by rw [decLabels_eq (h i)])

theorem pgr_transport {t : GTree S O K} {t' : GTree S O L} (h : t.SameShape t')
    (hp : t.PerfectGroupRecall ag G) : t'.PerfectGroupRecall ag G := by
  intro p q y hy hpy hqy
  obtain ⟨p, rfl⟩ := h.transport_surj p
  obtain ⟨q, rfl⟩ := h.transport_surj q
  rw [gHist_transport, gHist_transport]
  rw [label_transport] at hpy hqy
  exact hp _ _ y hy hpy hqy

theorem rootDom_transport {T : GTree S O K} {T' : GTree S O L} (h : T.SameShape T') (φ : K →+* L)
    (hφ : StrictMono φ) (hm : h.IsMap φ) (ε : Event O) [DecidablePred ε] (H : Group I)
    (σ : Profile S) (hd : RootDom ag ε T H σ) : RootDom ag ε T' H σ := by
  intro τ r'
  obtain ⟨r, rfl⟩ := h.resFwd_surj r'
  rw [like_isMap ag H ε φ σ τ h hm r, hd τ r]
  rw [← pmin_map hφ.monotone (map_zero φ)]
  exact congrArg _ (funext fun σ' => (like_isMap ag H ε φ σ' τ h hm r).symm)

end GTree.SameShape

namespace RF.IsCast

variable {φ : K →+* L} {R : RF K} {R' : RF L} (hc : R.IsCast φ R') (hφ : StrictMono φ)
include hc hφ

theorem le_one {x : K} {y : L} (e : y = φ x) (h : y ≤ 1) : x ≤ 1 :=
  hφ.le_iff_le.1 (e ▸ h.trans_eq (map_one φ).symm)

theorem jfrpgr (h : R'.JFRpgr) : R.JFRpgr := by
  intro I O _ S ag T hT ε _ G hp hl q hq
  exact hc.le_one hφ (hc.rb hφ S ag hT ε G q) (h S ag (T.mapP φ) (wf hφ hT) ε G
    (pgr_transport ag G (ofMapP φ T) hp) ((chanceLate_eq ag G (ofMapP φ T)).trans hl)
    ((ofMapP φ T).transport q) ((isOutcome_transport _ q).trans hq))

theorem jfrci (h : R'.JFRci) : R.JFRci := by
  intro I O _ S ag T hT ε _ G hci q hq hx
  refine hc.le_one hφ (hc.rb hφ S ag hT ε G q) (h S ag (T.mapP φ) (wf hφ hT) ε G
    (fun y hy => ((ofMapP φ T).countLabel_eq y).trans_le (hci y hy))
    ((ofMapP φ T).transport q) ((isOutcome_transport _ q).trans hq) ?_)
  intro x' hx' hg
  obtain ⟨x, hxm, rfl⟩ := mem_prefixes_transport _ q hx'
  rw [noChanceAfterG_transport]
  rw [isGdec_eq ag G ((ofMapP φ T).sub x.1)] at hg
  exact hx x hxm hg

theorem gsapgr (h : R'.GSApgr) : R.GSApgr := by
  intro I O _ S ag T hT ε _ G G' hp p
  obtain ⟨h1, h2⟩ := h S ag (T.mapP φ) (wf hφ hT) ε G G'
    (pgr_transport ag _ (ofMapP φ T) hp) ((ofMapP φ T).transport p)
  rw [hc.rb hφ _ _ hT, hc.rb hφ _ _ hT, hc.rb hφ _ _ hT, ← map_add] at h1
  rw [hc.rf hφ _ _ hT, hc.rf hφ _ _ hT, hc.rf hφ _ _ hT, ← map_add] at h2
  exact ⟨hφ.le_iff_le.1 h1, hφ.le_iff_le.1 h2⟩

theorem domZeroPGR (h : R'.DomZeroPGR) : R.DomZeroPGR := by
  intro I O _ S ag T hT ε _ G hp σ hd q hq hf
  have e := h S ag (T.mapP φ) (wf hφ hT) ε G (pgr_transport ag G (ofMapP φ T) hp) σ
    (fun H hH hne => rootDom_transport ag (ofMapP φ T) φ hφ (ofMapP_isMap φ T) ε H σ (hd H hH hne))
    ((ofMapP φ T).transport q) ((isOutcome_transport _ q).trans hq)
    ((follows_transport _ _ _ _ q).trans hf)
  rw [hc.rb hφ _ _ hT, ← map_zero φ] at e
  exact hφ.injective e

theorem domZeroCI (h : R'.DomZeroCI) : R.DomZeroCI := by
  intro I O _ S ag T hT ε _ G hci σ hd q hq hf
  have e := h S ag (T.mapP φ) (wf hφ hT) ε G
    (fun y hy => ((ofMapP φ T).countLabel_eq y).trans_le (hci y hy)) σ
    (fun H hH hne => rootDom_transport ag (ofMapP φ T) φ hφ (ofMapP_isMap φ T) ε H σ (hd H hH hne))
    ((ofMapP φ T).transport q) ((isOutcome_transport _ q).trans hq)
    ((follows_transport _ _ _ _ q).trans hf)
  rw [hc.rb hφ _ _ hT, ← map_zero φ] at e
  exact hφ.injective e

theorem pampgr (h : R'.PAMpgr) : R.PAMpgr := by
  intro I O _ S ι ag y T T' hT hT' d ε _ G q hl hp hy hcnt hpgr r hr
  set m := CAM.localCast (S := S) (O := O) φ ι
  have hT₂ := (Ctx.isMapC m d).wf φ hφ hT'
  have e := h S ι ag y (wf hφ hT) hT₂ (Ctx.mapC m d) ε G ((Ctx.shapeC m d).transport q)
    (by
      rw [Ctx.localsC, List.map_map]
      rw [← hl]
      exact List.map_congr_left fun l _ => CAM.castP_label φ ι l.2.2)
    (by rw [Ctx.localPositionsC, hp]; rfl) hy (((ofMapP φ T).countLabel_eq y).trans hcnt)
    (pgr_transport ag G (ofMapP φ T) hpgr)
    (((Ctx.shapeC m d).sub q).transport r) ((isOutcome_transport _ r).trans hr)
  rw [transport_append, Ctx.backC m (fun l q => CAM.castP_bk φ ι l q),
    (hc _ _ T' _ _ (Ctx.isMapC m d) ε G _).1, hc.rb hφ _ _ hT] at e
  exact hφ.le_iff_le.1 e

theorem pamn' (h : R'.PAMn') : R.PAMn' := by
  intro I O _ S ι ag y T T' hT hT' d ε _ G q hl hp hy hcnt hn r hr
  set m := CAM.localCast (S := S) (O := O) φ ι
  have hT₂ := (Ctx.isMapC m d).wf φ hφ hT'
  have e := h S ι ag y (wf hφ hT) hT₂ (Ctx.mapC m d) ε G ((Ctx.shapeC m d).transport q)
    (by
      rw [Ctx.localsC, List.map_map]
      rw [← hl]
      exact List.map_congr_left fun l _ => CAM.castP_label φ ι l.2.2)
    (by rw [Ctx.localPositionsC, hp]; rfl) hy (((ofMapP φ T).countLabel_eq y).trans hcnt)
    (fun pr hpr => by
      rw [(ofMapP φ T).nestPairs_eq, (Ctx.shapeC m d).nestPairs_eq]
      exact hn pr hpr)
    (((Ctx.shapeC m d).sub q).transport r) ((isOutcome_transport _ r).trans hr)
  rw [transport_append, Ctx.backC m (fun l q => CAM.castP_bk φ ι l q),
    (hc _ _ T' _ _ (Ctx.isMapC m d) ε G _).1, hc.rb hφ _ _ hT] at e
  exact hφ.le_iff_le.1 e

theorem pamn (h : R'.PAMn) : R.PAMn := by
  intro I O _ S ι ag y T T' hT hT' d ε _ G q hl hp hy hcnt hn r hr
  set m := CAM.localCast (S := S) (O := O) φ ι
  have hT₂ := (Ctx.isMapC m d).wf φ hφ hT'
  have e := h S ι ag y (wf hφ hT) hT₂ (Ctx.mapC m d) ε G ((Ctx.shapeC m d).transport q)
    (by
      rw [Ctx.localsC, List.map_map]
      rw [← hl]
      exact List.map_congr_left fun l _ => CAM.castP_label φ ι l.2.2)
    (by rw [Ctx.localPositionsC, hp]; rfl) hy (((ofMapP φ T).countLabel_eq y).trans hcnt)
    (fun pr hpr => by
      rw [(ofMapP φ T).nestPairs_eq, (Ctx.shapeC m d).nestPairs_eq]
      exact hn pr hpr)
    (((Ctx.shapeC m d).sub q).transport r) ((isOutcome_transport _ r).trans hr)
  rw [transport_append, Ctx.backC m (fun l q => CAM.castP_bk φ ι l q),
    (hc _ _ T' _ _ (Ctx.isMapC m d) ε G _).1, hc.rb hφ _ _ hT] at e
  exact hφ.le_iff_le.1 e

theorem amff (h : R'.AMFf) : R.AMFf := by
  intro I O _ S ag T T' hT hT' d ε _ G q y hy hl
  have hT₂ := (Ctx.isMapC (AMF.localCast φ) d).wf φ hφ hT'
  have e := h S ag (wf hφ hT) hT₂ (Ctx.mapC (AMF.localCast φ) d) ε G
    ((Ctx.shapeC (AMF.localCast φ) d).transport q) y ((label_transport _ q).trans hy)
    (fun l' hl' => by
      obtain ⟨l, hlm, rfl⟩ := Ctx.mem_localsC _ d hl'
      exact ((ofMapP φ _).countLabel_eq y).trans (hl l hlm))
  rw [Ctx.backC (AMF.localCast φ) (fun l q => AMF.castP_bk φ l q),
    (hc S ag T' _ _ (Ctx.isMapC (AMF.localCast φ) d) ε G q).2, hc.rf hφ _ _ hT] at e
  exact hφ.le_iff_le.1 e

theorem amffn (h : R'.AMFfn) : R.AMFfn := by
  intro I O _ S ag T T' hT hT' d ε _ G hn q y hy hl
  have hT₂ := (Ctx.isMapC (AMF.localCast φ) d).wf φ hφ hT'
  have e := h S ag (wf hφ hT) hT₂ (Ctx.mapC (AMF.localCast φ) d) ε G
    (fun pr hpr => by
      rw [(ofMapP φ T).nestPairs_eq, (Ctx.shapeC (AMF.localCast φ) d).nestPairs_eq]
      exact hn pr hpr)
    ((Ctx.shapeC (AMF.localCast φ) d).transport q) y ((label_transport _ q).trans hy)
    (fun l' hl' => by
      obtain ⟨l, hlm, rfl⟩ := Ctx.mem_localsC _ d hl'
      exact ((ofMapP φ _).countLabel_eq y).trans (hl l hlm))
  rw [Ctx.backC (AMF.localCast φ) (fun l q => AMF.castP_bk φ l q),
    (hc S ag T' _ _ (Ctx.isMapC (AMF.localCast φ) d) ε G q).2, hc.rf hφ _ _ hT] at e
  exact hφ.le_iff_le.1 e

theorem not_jfrpgr (h : ¬ R.JFRpgr) : ¬ R'.JFRpgr := fun h' => h (hc.jfrpgr hφ h')
theorem not_jfrci (h : ¬ R.JFRci) : ¬ R'.JFRci := fun h' => h (hc.jfrci hφ h')
theorem not_gsapgr (h : ¬ R.GSApgr) : ¬ R'.GSApgr := fun h' => h (hc.gsapgr hφ h')
theorem not_domZeroPGR (h : ¬ R.DomZeroPGR) : ¬ R'.DomZeroPGR := fun h' => h (hc.domZeroPGR hφ h')
theorem not_domZeroCI (h : ¬ R.DomZeroCI) : ¬ R'.DomZeroCI := fun h' => h (hc.domZeroCI hφ h')
theorem not_pampgr (h : ¬ R.PAMpgr) : ¬ R'.PAMpgr := fun h' => h (hc.pampgr hφ h')
theorem not_pamn' (h : ¬ R.PAMn') : ¬ R'.PAMn' := fun h' => h (hc.pamn' hφ h')
theorem not_pamn (h : ¬ R.PAMn) : ¬ R'.PAMn := fun h' => h (hc.pamn hφ h')
theorem not_amff (h : ¬ R.AMFf) : ¬ R'.AMFf := fun h' => h (hc.amff hφ h')
theorem not_amffn (h : ¬ R.AMFfn) : ¬ R'.AMFfn := fun h' => h (hc.amffn hφ h')

end RF.IsCast

end Responsibility

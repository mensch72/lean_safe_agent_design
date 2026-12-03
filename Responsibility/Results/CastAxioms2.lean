import Responsibility.Results.CastCtx
import Responsibility.Results.CastComb
import Responsibility.Results.NoPContAMF
import Responsibility.Results.CastCont

/-!
# More axioms pulled back along an order embedding

(OwnOnly), (Loc), (LocPos), (MBF), the weakened (NSR) axioms (NSRrob), (NSRrob′), (NSRdom),
(NSRmin), (DomZero), and the restricted invariance axioms (IZPn), (ISTna), (AMFn).
-/

set_option linter.unusedSectionVars false

namespace Responsibility

variable {S : Sig} {O : Type} {K L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L]

open GTree.SameShape

namespace GTree.SameShape

theorem transport_append : ∀ {t : GTree S O K} {t' : GTree S O L} (h : t.SameShape t') (p : Path t)
    (q : Path p.subtree), (h.transport p).append ((h.sub p).transport q) = h.transport (p.append q)
  | _, _, .outcome _, .here, _ => rfl
  | _, _, .decision _ _, .here, _ => rfl
  | _, _, .ambiguity _ _, .here, _ => rfl
  | _, _, .chance _ _ _ _, .here, _ => rfl
  | _, _, .decision _ h, .cons (.dec a) p, q => congrArg (Path.cons _) (transport_append (h a) p q)
  | _, _, .ambiguity _ h, .cons (.amb i) p, q => congrArg (Path.cons _) (transport_append (h i) p q)
  | _, _, .chance _ _ _ h, .cons (.chn i) p, q => congrArg (Path.cons _) (transport_append (h i) p q)

theorem safeFor_transport {I : Type} [DecidableEq I] (ag : OwnerMap S I) {t : GTree S O K}
    {t' : GTree S O L} (h : t.SameShape t') (ε : Event O) [DecidablePred ε] (G : Group I)
    (σ : Profile S) (hs : SafeFor ag t ε G σ) : SafeFor ag t' ε G σ := fun q' hq hf => by
  obtain ⟨x, rfl⟩ := h.transport_surj q'
  rw [isOutcome_transport] at hq
  rw [follows_transport] at hf
  rw [inEvent_transport]
  exact hs x hq hf

theorem mem_prefixes_transport {t : GTree S O K} {t' : GTree S O L} (h : t.SameShape t') (q : Path t)
    {x' : Σ x : Path t', Step x.subtree} (hx : x' ∈ (h.transport q).prefixes) :
    ∃ x ∈ q.prefixes, x' = ⟨h.transport x.1, (h.sub x.1).stepFwd x.2⟩ := by
  have e : (h.transport q).prefixes =
      q.prefixes.map fun x => ⟨h.transport x.1, (h.sub x.1).stepFwd x.2⟩ := by
    simpa using h.map_prefixes (fun x => x) q
  rw [e] at hx
  obtain ⟨x, hxm, rfl⟩ := List.mem_map.1 hx
  exact ⟨x, hxm, rfl⟩

end GTree.SameShape

section hyp
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) {T : GTree S O K} {T' : GTree S O L}
  (h : T.SameShape T') (φ : K →+* L) (hφ : StrictMono φ) (hm : h.IsMap φ) (ε : Event O)
  [DecidablePred ε] (G : Group I) (σ : Profile S)
include h

theorem robSafe_transport (hs : RobSafe ag T ε G σ) : RobSafe ag T' ε G σ :=
  ⟨h.safeFor_transport ag ε G σ hs.1, fun i hi => h.safeFor_transport ag ε {i} σ (hs.2 i hi)⟩

theorem robSafe'_transport (hs : RobSafe' ag T ε G σ) : RobSafe' ag T' ε G σ := by
  refine ⟨h.safeFor_transport ag ε G σ hs.1, fun i hi ⟨x', y, hx, hy⟩ => ?_⟩
  obtain ⟨x, rfl⟩ := h.transport_surj x'
  rw [h.label_transport] at hx
  exact h.safeFor_transport ag ε {i} σ (hs.2 i hi ⟨x, y, hx, hy⟩)

include hφ hm

theorem worstLike_isMap (H : Group I) (σ : Profile S) :
    worstLike ag T' ε H σ = φ (worstLike ag T ε H σ) := by
  unfold worstLike
  rw [← pmax_map hφ.monotone (map_zero φ)]
  refine pmax_congr fun τ => ?_
  rw [rmax_resFwd h, ← rmax_map hφ.monotone (map_zero φ)]
  exact lmax_congr _ fun r _ => like_isMap ag H ε φ σ τ h hm r

theorem minSafe_transport (hs : MinSafe ag T ε G σ) : MinSafe ag T' ε G σ := by
  refine ⟨h.safeFor_transport ag ε G σ hs.1, fun H hH hne σ' => ?_⟩
  rw [worstLike_isMap ag h φ hφ hm, worstLike_isMap ag h φ hφ hm]
  exact hφ.monotone (hs.2 H hH hne σ')

theorem domAt_transport (H : Group I) (q : Path T) (hd : DomAt ag T ε H σ q) :
    DomAt ag T' ε H σ (h.transport q) := by
  intro x' hx' y hy hH τ r'
  obtain ⟨x, hx, rfl⟩ := h.mem_prefixes_transport q hx'
  obtain ⟨r, rfl⟩ := h.resFwd_surj r'
  rw [h.label_transport] at hy
  have e := hd x hx y hy hH τ r
  simp only [likeAt_isMap ag H ε φ _ τ h hm r x.1]
  rw [pmin_map hφ.monotone (map_zero φ), pmin_map hφ.monotone (map_zero φ), e]

theorem domSafe_transport (q : Path T) (hd : DomSafe ag T ε G σ q) :
    DomSafe ag T' ε G σ (h.transport q) :=
  ⟨h.safeFor_transport ag ε G σ hd.1, fun H hH hne => domAt_transport ag h φ hφ hm ε σ H q (hd.2 H hH hne)⟩

end hyp

namespace RF.IsCast

variable {φ : K →+* L} {R : RF K} {R' : RF L} (hc : R.IsCast φ R') (hφ : StrictMono φ)
include hc hφ

theorem ownOnly (h : R'.OwnOnly) : R.OwnOnly := by
  intro I I' O _ _ S ag ag' T ε _ G G' hm p
  obtain ⟨h1, h2⟩ := h S ag ag' (T.mapP φ) ε G G' hm ((ofMapP φ T).transport p)
  rw [(hc S ag T _ _ (ofMapP_isMap φ T) ε G p).1, (hc S ag' T _ _ (ofMapP_isMap φ T) ε G' p).1] at h1
  rw [(hc S ag T _ _ (ofMapP_isMap φ T) ε G p).2, (hc S ag' T _ _ (ofMapP_isMap φ T) ε G' p).2] at h2
  exact ⟨hφ.injective h1, hφ.injective h2⟩

/-- the forward value at the root of a subtree, transported -/
theorem rf_sub {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) :
    R'.Rf S ag ((ofMapP φ T).transport p).subtree ε G .here = φ (R.Rf S ag p.subtree ε G .here) := by
  have := (hc S ag p.subtree _ ((ofMapP φ T).sub p) ((ofMapP_isMap φ T).sub p) ε G .here).2
  rwa [transport_here] at this

theorem loc (h : R'.Loc) : R.Loc := by
  intro I O _ S ag T hT ε _ G p y hy hG hcnt
  have e := h S ag (T.mapP φ) (wf hφ hT) ε G ((ofMapP φ T).transport p) y
    ((label_transport _ p).trans hy) hG (((ofMapP φ T).countLabel_eq y).trans hcnt)
  rw [hc.rf hφ _ _ hT, hc.rf_sub hφ] at e
  exact hφ.injective e

theorem locPos (h : R'.LocPos) : R.LocPos := by
  intro I O _ S ag T hT hP ε _ G p y hy hG hcnt
  have e := h S ag (T.mapP φ) (wf hφ hT) ((ofMapP_isMap φ T).posProb hφ hP) ε G
    ((ofMapP φ T).transport p) y ((label_transport _ p).trans hy) hG
    (((ofMapP φ T).countLabel_eq y).trans hcnt)
  rw [hc.rf hφ _ _ hT, hc.rf_sub hφ] at e
  exact hφ.injective e

theorem mbf (h : R'.MBF) : R.MBF := by
  intro I O _ S ag T hT ε _ G p hp
  obtain ⟨σ, q', hq, hf, hle⟩ := h S ag (T.mapP φ) (wf hφ hT) ε G ((ofMapP φ T).transport p)
    (((ofMapP φ T).sub p).isGdec_eq ag G ▸ hp)
  obtain ⟨q, rfl⟩ := ((ofMapP φ T).sub p).transport_surj q'
  refine ⟨σ, q, (isOutcome_transport _ q).symm.trans hq, (follows_transport _ _ _ _ q).symm.trans hf, ?_⟩
  rw [transport_append, hc.rf hφ _ _ hT, hc.rb hφ _ _ hT] at hle
  exact hφ.le_iff_le.1 hle

theorem nsrrob (h : R'.NSRrob) : R.NSRrob := by
  intro I O _ S ag T hT ε _ G hci σ hs q hq hf
  have e := h S ag (T.mapP φ) (wf hφ hT) ε G
    (fun y hy => ((ofMapP φ T).countLabel_eq y).trans_le (hci y hy)) σ
    (robSafe_transport ag (ofMapP φ T) ε G σ hs) ((ofMapP φ T).transport q)
    ((isOutcome_transport _ q).trans hq) ((follows_transport _ _ _ _ q).trans hf)
  rw [hc.rb hφ _ _ hT, ← map_zero φ] at e
  exact hφ.injective e

theorem nsrrob' (h : R'.NSRrob') : R.NSRrob' := by
  intro I O _ S ag T hT ε _ G hci σ hs q hq hf
  have e := h S ag (T.mapP φ) (wf hφ hT) ε G
    (fun y hy => ((ofMapP φ T).countLabel_eq y).trans_le (hci y hy)) σ
    (robSafe'_transport ag (ofMapP φ T) ε G σ hs) ((ofMapP φ T).transport q)
    ((isOutcome_transport _ q).trans hq) ((follows_transport _ _ _ _ q).trans hf)
  rw [hc.rb hφ _ _ hT, ← map_zero φ] at e
  exact hφ.injective e

theorem nsrmin (h : R'.NSRmin) : R.NSRmin := by
  intro I O _ S ag T hT ε _ G hci σ hs q hq hf
  have e := h S ag (T.mapP φ) (wf hφ hT) ε G
    (fun y hy => ((ofMapP φ T).countLabel_eq y).trans_le (hci y hy)) σ
    (minSafe_transport ag (ofMapP φ T) φ hφ (ofMapP_isMap φ T) ε G σ hs) ((ofMapP φ T).transport q)
    ((isOutcome_transport _ q).trans hq) ((follows_transport _ _ _ _ q).trans hf)
  rw [hc.rb hφ _ _ hT, ← map_zero φ] at e
  exact hφ.injective e

theorem nsrdom (h : R'.NSRdom) : R.NSRdom := by
  intro I O _ S ag T hT ε _ G hci σ q hq hf hd
  have e := h S ag (T.mapP φ) (wf hφ hT) ε G
    (fun y hy => ((ofMapP φ T).countLabel_eq y).trans_le (hci y hy)) σ ((ofMapP φ T).transport q)
    ((isOutcome_transport _ q).trans hq) ((follows_transport _ _ _ _ q).trans hf)
    (domSafe_transport ag (ofMapP φ T) φ hφ (ofMapP_isMap φ T) ε G σ q hd)
  rw [hc.rb hφ _ _ hT, ← map_zero φ] at e
  exact hφ.injective e

theorem domZero (h : R'.DomZero) : R.DomZero := by
  intro I O _ S ag T hT ε _ G hci σ q hq hf hd
  have e := h S ag (T.mapP φ) (wf hφ hT) ε G
    (fun y hy => ((ofMapP φ T).countLabel_eq y).trans_le (hci y hy)) σ ((ofMapP φ T).transport q)
    ((isOutcome_transport _ q).trans hq) ((follows_transport _ _ _ _ q).trans hf)
    (domAt_transport ag (ofMapP φ T) φ hφ (ofMapP_isMap φ T) ε σ G q hd)
  rw [hc.rb hφ _ _ hT, ← map_zero φ] at e
  exact hφ.injective e

theorem izpn (h : R'.IZPn) : R.IZPn := by
  unfold RF.IZPn at h ⊢
  refine hc.invariantUnder hφ
    (c₁ := fun _ _ _ S ag _ T T' _ => ∀ pr : S.Y × S.Y, ag pr.1 = ag pr.2 →
      (pr ∈ T.nestPairs ↔ pr ∈ T'.nestPairs))
    (c₂ := fun _ _ _ S ag _ T T' _ => ∀ pr : S.Y × S.Y, ag pr.1 = ag pr.2 →
      (pr ∈ T.nestPairs ↔ pr ∈ T'.nestPairs))
    (fun {S O} => IZP.localCast (S := S) (O := O) φ) (fun l q => IZP.castP_bk φ l q) ?_ h
  intro I O _ S ag G T T' d hd pr hpr
  show pr ∈ (T.mapP φ).nestPairs ↔ pr ∈ (Ctx.tgtC _ d).nestPairs
  rw [(ofMapP φ T).nestPairs_eq, (Ctx.shapeC _ d).nestPairs_eq]
  exact hd pr hpr

theorem istna (h : R'.ISTna) : R.ISTna := by
  unfold RF.ISTna at h ⊢
  refine hc.invariantUnder hφ
    (c₁ := fun _ _ _ _ _ _ _ _ h => ∀ l ∈ h.locals, l.2.2.label? = none)
    (c₂ := fun _ _ _ _ _ _ _ _ h => ∀ l ∈ h.locals, l.2.2.label? = none)
    (fun {S O} => IST.localCast (S := S) (O := O) φ) (fun l q => IST.castP_bk φ l q) ?_ h
  intro I O _ S ag G T T' d hd l' hl'
  obtain ⟨l, hl, rfl⟩ := Ctx.mem_localsC _ d hl'
  exact (IST.castP_label? φ l.2.2).trans (hd l hl)

theorem amfn (h : R'.AMFn) : R.AMFn := by
  intro I O _ S ag T T' hT hT' d ε _ G hn q hq
  have hT₂ := (Ctx.isMapC (AMF.localCast φ) d).wf φ hφ hT'
  have e := h S ag (wf hφ hT) hT₂ (Ctx.mapC (AMF.localCast φ) d) ε G
    (fun pr hpr => by
      rw [(ofMapP φ T).nestPairs_eq, (Ctx.shapeC (AMF.localCast φ) d).nestPairs_eq]
      exact hn pr hpr)
    ((Ctx.shapeC (AMF.localCast φ) d).transport q) ((isDecision_transport _ q).trans hq)
  rw [Ctx.backC (AMF.localCast φ) (fun l q => AMF.castP_bk φ l q),
    (hc S ag T' _ _ (Ctx.isMapC (AMF.localCast φ) d) ε G q).2, hc.rf hφ _ _ hT] at e
  exact hφ.le_iff_le.1 e

theorem not_ownOnly (h : ¬ R.OwnOnly) : ¬ R'.OwnOnly := fun h' => h (hc.ownOnly hφ h')
theorem not_loc (h : ¬ R.Loc) : ¬ R'.Loc := fun h' => h (hc.loc hφ h')
theorem not_locPos (h : ¬ R.LocPos) : ¬ R'.LocPos := fun h' => h (hc.locPos hφ h')
theorem not_mbf (h : ¬ R.MBF) : ¬ R'.MBF := fun h' => h (hc.mbf hφ h')
theorem not_nsrrob (h : ¬ R.NSRrob) : ¬ R'.NSRrob := fun h' => h (hc.nsrrob hφ h')
theorem not_nsrrob' (h : ¬ R.NSRrob') : ¬ R'.NSRrob' := fun h' => h (hc.nsrrob' hφ h')
theorem not_nsrmin (h : ¬ R.NSRmin) : ¬ R'.NSRmin := fun h' => h (hc.nsrmin hφ h')
theorem not_nsrdom (h : ¬ R.NSRdom) : ¬ R'.NSRdom := fun h' => h (hc.nsrdom hφ h')
theorem not_domZero (h : ¬ R.DomZero) : ¬ R'.DomZero := fun h' => h (hc.domZero hφ h')
theorem not_izpn (h : ¬ R.IZPn) : ¬ R'.IZPn := fun h' => h (hc.izpn hφ h')
theorem not_istna (h : ¬ R.ISTna) : ¬ R'.ISTna := fun h' => h (hc.istna hφ h')
theorem not_amfn (h : ¬ R.AMFn) : ¬ R'.AMFn := fun h' => h (hc.amfn hφ h')

end RF.IsCast

end Responsibility

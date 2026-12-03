import Responsibility.Results.CastPAM
import Responsibility.Results.CastICT
import Responsibility.Results.CalbSeq
import Responsibility.Results.Convention

/-!
# (CALb), (SEQ) and the convention axioms are pulled back along an order embedding

For `hc : R.IsCast φ R'` with `φ` strictly monotone:

* (CALb), (CALb⁰): the scenario values `wlike` and the lottery values `lotP` of an image tree
  are the images (`wlike_isMap`, `lotP_isMap`), and `φ` commutes with `pmax`, `rmax`, `lmin`
  and differences (`RF.IsCast.calb`, `calb0`);
* (SEQ): a graft is carried to the image trees (`Graft.mapP`; playing a strategy commutes with
  `mapP`, `GTree.play_mapP`), with its holes, back-map and outside positions
  (`Graft.isHole_mapP`, `back_mapP`, `out_mapP`), and the side conditions are shape-only or
  preserved by `φ` (`Path.clean_isMap`) (`RF.IsCast.seq`);
* the convention axioms (IZPc), (IZP′c), (AMFc), (PAMc), (CAMc) chain two derivations; the
  carried first derivation ends at a tree that is an image of the middle tree, hence equal to
  its `mapP` (`GTree.SameShape.IsMap.eq_mapP`), and the carried second derivation is moved
  to start there (`Ctx.castSrc`) (`RF.IsCast.izpc`, `izp'c`, `amfc`, `pamc`, `camc`).

Contrapositively every rational counterexample of these axioms refutes them over every ordered
field (`not_calb`, …; the lifts are in `Results/LiftK2.lean`).
-/

set_option linter.unusedSectionVars false

namespace Responsibility

variable {K L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L]

open GTree.SameShape

/-! ### Shape-only facts -/

namespace GTree.SameShape

variable {S : Sig} {O : Type}

/-- an image tree is the `mapP` image -/
theorem IsMap.eq_mapP {φ : K → L} : ∀ {t : GTree S O K} {t' : GTree S O L} {h : t.SameShape t'},
    h.IsMap φ → t' = t.mapP φ
  | _, _, .outcome _, _ => rfl
  | _, _, .decision y h, hm => by
      show GTree.decision y _ = GTree.decision y _
      exact congrArg _ (funext fun a => IsMap.eq_mapP (hm a))
  | _, _, .ambiguity ι h, hm => by
      show GTree.ambiguity ι _ = GTree.ambiguity ι _
      exact congrArg _ (funext fun i => IsMap.eq_mapP (hm i))
  | _, _, .chance ι p p' h, hm => by
      show GTree.chance ι p' _ = GTree.chance ι (fun i => φ (p i)) _
      rw [show p' = fun i => φ (p i) from funext hm.1]
      exact congrArg _ (funext fun i => IsMap.eq_mapP (hm.2 i))

/-- the transport does not depend on the shape correspondence -/
theorem transport_congr : ∀ {t : GTree S O K} {t' : GTree S O L} (h₁ h₂ : t.SameShape t')
    (q : Path t), h₁.transport q = h₂.transport q
  | _, _, .outcome _, .outcome _, .here => rfl
  | _, _, .decision _ _, .decision _ _, .here => rfl
  | _, _, .ambiguity _ _, .ambiguity _ _, .here => rfl
  | _, _, .chance _ _ _ _, .chance _ _ _ _, .here => rfl
  | _, _, .decision _ h, .decision _ h', .cons (.dec a) q =>
      congrArg (Path.cons _) (transport_congr (h a) (h' a) q)
  | _, _, .ambiguity _ h, .ambiguity _ h', .cons (.amb i) q =>
      congrArg (Path.cons _) (transport_congr (h i) (h' i) q)
  | _, _, .chance _ _ _ h, .chance _ _ _ h', .cons (.chn i) q =>
      congrArg (Path.cons _) (transport_congr (h i) (h' i) q)

theorem cast_transport {T : GTree S O K} {A B : GTree S O L} (e : A = B) (s₁ : T.SameShape A)
    (s₂ : T.SameShape B) (x : Path T) : Path.cast e (s₁.transport x) = s₂.transport x := by
  subst e
  exact transport_congr s₁ s₂ x

theorem noUnary_iff : ∀ {t : GTree S O K} {t' : GTree S O L} (_ : t.SameShape t'),
    t'.NoUnary ↔ t.NoUnary
  | _, _, .outcome _ => Iff.rfl
  | _, _, .decision _ h => and_congr Iff.rfl (forall_congr' fun a => noUnary_iff (h a))
  | _, _, .ambiguity _ h => and_congr Iff.rfl (forall_congr' fun i => noUnary_iff (h i))
  | _, _, .chance _ _ _ h => and_congr Iff.rfl (forall_congr' fun i => noUnary_iff (h i))

theorem isLottery_eq : ∀ {t : GTree S O K} {t' : GTree S O L} (_ : t.SameShape t'),
    t'.isLottery = t.isLottery
  | _, _, .outcome _ => rfl
  | _, _, .decision _ _ => rfl
  | _, _, .ambiguity _ _ => rfl
  | _, _, .chance ι _ _ h => by
      simp only [GTree.isLottery]
      exact congrArg _ (funext fun i => isLottery_eq (h i))

end GTree.SameShape

/-! ### Scenario and lottery values of an image tree -/

section values
variable {S : Sig} {O : Type} (ε : Event O) [DecidablePred ε] (φ : K →+* L)

theorem wlike_isMap (w : Profile S) :
    ∀ {t : GTree S O K} {t' : GTree S O L} (h : t.SameShape t'), h.IsMap φ → ∀ r : Res t,
      wlike ε w t' (h.resFwd r) = φ (wlike ε w t r)
  | _, _, .outcome o, _, _ => by
      show (if ε o then (1 : L) else 0) = φ (if ε o then 1 else 0)
      split_ifs <;> simp
  | _, _, .decision _ h, hm, r => wlike_isMap w (h _) (hm _) (r _)
  | _, _, .ambiguity _ h, hm, (i, r) => wlike_isMap w (h i) (hm i) (r i)
  | _, _, .chance ι p p' h, hm, r => by
      show (ι.elems.map fun i => p' i * wlike ε w _ ((h i).resFwd (r i))).sum =
        φ (ι.elems.map fun i => p i * wlike ε w _ (r i)).sum
      rw [map_list_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply, map_mul, hm.1 i, wlike_isMap w (h i) (hm.2 i) (r i)]

theorem lotP_isMap : ∀ {t : GTree S O K} {t' : GTree S O L} (h : t.SameShape t'), h.IsMap φ →
    lotP ε t' = φ (lotP ε t)
  | _, _, .outcome o, _ => by
      show (if ε o then (1 : L) else 0) = φ (if ε o then 1 else 0)
      split_ifs <;> simp
  | _, _, .decision _ _, _ => by show (0 : L) = φ 0; exact (map_zero φ).symm
  | _, _, .ambiguity _ _, _ => by show (0 : L) = φ 0; exact (map_zero φ).symm
  | _, _, .chance ι p p' h, hm => by
      show (ι.elems.map fun i => p' i * lotP ε _).sum = φ (ι.elems.map fun i => p i * lotP ε _).sum
      rw [map_list_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply, map_mul, hm.1 i, lotP_isMap (h i) (hm.2 i)]

end values

/-! ### Clean paths, played trees and grafts -/

section graft
variable {S : Sig} {O : Type}

theorem Path.clean_isMap {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) {φ : K → L}
    (hpos : ∀ x, 0 < φ x ↔ 0 < x) :
    ∀ {t : GTree S O K} {t' : GTree S O L} (h : t.SameShape t'), h.IsMap φ → ∀ q : Path t,
      Path.clean ag G (h.transport q) = Path.clean ag G q
  | _, _, .outcome _, _, .here => rfl
  | _, _, .decision _ _, _, .here => rfl
  | _, _, .ambiguity _ _, _, .here => rfl
  | _, _, .chance _ _ _ _, _, .here => rfl
  | _, _, @GTree.SameShape.decision _ _ _ _ y _ _ h, hm, .cons (.dec a) q => by
      show (decide (ag y ∈ G) && Path.clean ag G ((h a).transport q)) =
        (decide (ag y ∈ G) && Path.clean ag G q)
      exact congrArg (decide (ag y ∈ G) && ·) (Path.clean_isMap ag G hpos (h a) (hm a) q)
  | _, _, .ambiguity _ _, _, .cons (.amb _) _ => rfl
  | _, _, @GTree.SameShape.chance _ _ _ _ ι p p' _ _ h, hm, .cons (.chn j) q => by
      show (decide (0 < p' j) && Path.clean ag G ((h j).transport q)) =
        (decide (0 < p j) && Path.clean ag G q)
      rw [hm.1 j, decide_eq_decide.2 (hpos (p j))]
      exact congrArg (decide (0 < p j) && ·) (Path.clean_isMap ag G hpos (h j) (hm.2 j) q)

theorem GTree.play_mapP (φ : K → L) (w : Profile S) :
    ∀ t : GTree S O K, (t.play w).mapP φ = (t.mapP φ).play w
  | .outcome _ => rfl
  | .decision y child => GTree.play_mapP φ w (child (w y))
  | .ambiguity ι child => by
      show GTree.ambiguity ι _ = GTree.ambiguity ι _
      exact congrArg _ (funext fun i => GTree.play_mapP φ w (child i))
  | .chance ι p child => by
      show GTree.chance ι _ _ = GTree.chance ι _ _
      exact congrArg _ (funext fun i => GTree.play_mapP φ w (child i))

namespace Graft

variable (φ : K → L) {u u' : GTree S O K} {u'' : GTree S O L} (e : u'.mapP φ = u'')

/-- a graft carried to the image trees; the replacement is given up to an equation -/
def mapP : {T T' : GTree S O K} → Graft u u' T T' → Graft (u.mapP φ) u'' (T.mapP φ) (T'.mapP φ)
  | _, _, .here => Eq.rec (motive := fun x _ => Graft (u.mapP φ) x (u.mapP φ) (u'.mapP φ)) .here e
  | _, _, .outcome o => .outcome o
  | _, _, .decision y h => .decision y fun a => mapP (h a)
  | _, _, .ambiguity ι h => .ambiguity ι fun i => mapP (h i)
  | _, _, .chance ι p h => .chance ι (fun i => φ (p i)) fun i => mapP (h i)

theorem back_mapP : ∀ {T T' : GTree S O K} (g : Graft u u' T T') (q : Path T'),
    (g.mapP φ e).back ((ofMapP φ T').transport q) = (ofMapP φ T).transport (g.back q)
  | _, _, .here, _ => by cases e; exact (transport_here _).symm
  | _, _, .outcome _, .here => rfl
  | _, _, .decision _ _, .here => rfl
  | _, _, .decision _ h, .cons (.dec a) q => congrArg (Path.cons _) (back_mapP (h a) q)
  | _, _, .ambiguity _ _, .here => rfl
  | _, _, .ambiguity _ h, .cons (.amb i) q => congrArg (Path.cons _) (back_mapP (h i) q)
  | _, _, .chance _ _ _, .here => rfl
  | _, _, .chance _ _ h, .cons (.chn i) q => congrArg (Path.cons _) (back_mapP (h i) q)

theorem out_mapP : ∀ {T T' : GTree S O K} (g : Graft u u' T T') (q : Path T'),
    (g.mapP φ e).out ((ofMapP φ T').transport q) = g.out q
  | _, _, .here, _ => by cases e; rfl
  | _, _, .outcome _, .here => rfl
  | _, _, .decision _ _, .here => rfl
  | _, _, .decision _ h, .cons (.dec a) q => out_mapP (h a) q
  | _, _, .ambiguity _ _, .here => rfl
  | _, _, .ambiguity _ h, .cons (.amb i) q => out_mapP (h i) q
  | _, _, .chance _ _ _, .here => rfl
  | _, _, .chance _ _ h, .cons (.chn i) q => out_mapP (h i) q

theorem isHole_mapP {T T' : GTree S O K} {g : Graft u u' T T'} {p : Path T} {p' : Path T'}
    (hp : g.IsHole p p') :
    (g.mapP φ e).IsHole ((ofMapP φ T).transport p) ((ofMapP φ T').transport p') := by
  induction hp with
  | here =>
      cases e
      rw [transport_here, transport_here]
      exact .here
  | decision a _ ih => exact .decision a ih
  | ambiguity i _ ih => exact .ambiguity i ih
  | chance i _ ih => exact .chance i ih

end Graft

end graft

/-! ### Moving the source of a derivation along an equation -/

namespace Ctx

variable {S S' : Sig} {O : Type} {ψ : SigHom S S'} {L₀ : GTree S O L → GTree S' O L → Type}

/-- a derivation from `A`, read as one from `B = A` -/
def castSrc {A B : GTree S O L} {C : GTree S' O L} (e : A = B) (d : Ctx ψ L₀ A C) : Ctx ψ L₀ B C :=
  e ▸ d

theorem castSrc_back {A B : GTree S O L} {C : GTree S' O L} (e : A = B) (d : Ctx ψ L₀ A C)
    (bk : ∀ {t : GTree S O L} {t' : GTree S' O L}, L₀ t t' → Path t' → Path t) (q : Path C) :
    (d.castSrc e).back bk q = Path.cast e (d.back bk q) := by
  subst e
  rfl

theorem castSrc_locals {A B : GTree S O L} {C : GTree S' O L} (e : A = B) (d : Ctx ψ L₀ A C) :
    (d.castSrc e).locals = d.locals := by
  subst e
  rfl

end Ctx

/-! ### The transfers -/

namespace RF.IsCast

variable {φ : K →+* L} {R : RF K} {R' : RF L} (hc : R.IsCast φ R') (hφ : StrictMono φ)
include hc hφ

theorem calb (h : R'.CALb) : R.CALb := by
  intro I O _ S ag y child ε _ G hwf hy hno a q hq
  have h1 := h S ag y (fun c => (child c).mapP φ) ε G (wf hφ hwf) hy
    (fun c z hz => hno c z (((ofMapP φ (child c)).decLabels_eq) ▸ hz)) a
    ((ofMapP φ (child a)).transport q) ((isOutcome_transport _ q).trans hq)
  have e1 : R'.Rb S ag (GTree.decision y fun c => (child c).mapP φ) ε G
      (.cons (.dec a) ((ofMapP φ (child a)).transport q)) =
      φ (R.Rb S ag (.decision y child) ε G (.cons (.dec a) q)) :=
    hc.rb hφ S ag hwf ε G (.cons (.dec a) q)
  have e2 : ∀ τ : Profile S,
      (rmax (GTree.decision y fun c => (child c).mapP φ) fun r =>
        wlike ε τ ((child a).mapP φ) (r a) -
          lmin (fun b => wlike ε τ ((child b).mapP φ) (r b)) (S.act y).elems) =
      φ (rmax (GTree.decision y child) fun r =>
        wlike ε τ (child a) (r a) - lmin (fun b => wlike ε τ (child b) (r b)) (S.act y).elems) := by
    intro τ
    refine (rmax_resFwd (ofMapP φ (GTree.decision y child)) _).trans ?_
    rw [← rmax_map (φ := φ) hφ.monotone (map_zero φ)]
    congr 1
    funext r
    show wlike ε τ ((child a).mapP φ) ((ofMapP φ (child a)).resFwd (r a)) -
        lmin (fun b => wlike ε τ ((child b).mapP φ) ((ofMapP φ (child b)).resFwd (r b)))
          (S.act y).elems = _
    simp only [wlike_isMap ε φ τ (ofMapP φ _) (ofMapP_isMap φ _)]
    rw [lmin_map_mono (φ := φ) hφ.monotone (map_zero φ), map_sub]
  rw [e1, funext e2, pmax_map (φ := φ) hφ.monotone (map_zero φ)] at h1
  exact hφ.injective h1

theorem calb0 (h : R'.CALb0) : R.CALb0 := by
  intro I O _ S ag y child ε _ G hwf hlot hy a q hq
  have h1 := h S ag y (fun c => (child c).mapP φ) ε G (wf hφ hwf)
    (fun c => ((ofMapP φ (child c)).isLottery_eq).trans (hlot c)) hy a
    ((ofMapP φ (child a)).transport q) ((isOutcome_transport _ q).trans hq)
  have e1 : R'.Rb S ag (GTree.decision y fun c => (child c).mapP φ) ε G
      (.cons (.dec a) ((ofMapP φ (child a)).transport q)) =
      φ (R.Rb S ag (.decision y child) ε G (.cons (.dec a) q)) :=
    hc.rb hφ S ag hwf ε G (.cons (.dec a) q)
  simp only [lotP_isMap ε φ (ofMapP φ _) (ofMapP_isMap φ _)] at h1
  rw [e1, lmin_map_mono (φ := φ) hφ.monotone (map_zero φ), ← map_sub] at h1
  exact hφ.injective h1

theorem seq (h : R'.SEQ) : R.SEQ := by
  intro I O _ S ag G i ε _ T T' u σ₀ g pw pw' hp hwf hi hdec hown hamb hopt hctx hS2 hclean
  have eP := GTree.play_mapP φ σ₀ u
  set g' := g.mapP φ eP
  obtain ⟨H1, H2⟩ := h S ag G i ε (T.mapP φ) (T'.mapP φ) (u.mapP φ) σ₀ g'
    ((ofMapP φ T).transport pw) ((ofMapP φ T').transport pw') (Graft.isHole_mapP φ eP hp)
    (wf hφ hwf) hi ((ofMapP φ u).isDecision_eqH.trans hdec)
    (fun z hz => hown z ((ofMapP φ u).decLabels_eq ▸ hz))
    ((ofMapP φ u).ambFree_eq.trans hamb)
    (fun σ r' => by
      obtain ⟨r, rfl⟩ := (ofMapP φ u).resFwd_surj r'
      rw [wlike_isMap ε φ σ₀ _ (ofMapP_isMap φ u), wlike_isMap ε φ σ _ (ofMapP_isMap φ u)]
      exact hφ.monotone (hopt σ r))
    (fun z hz hz' => hctx z ((ofMapP φ T').decLabels_eq ▸ hz) ((ofMapP φ u).decLabels_eq ▸ hz'))
    (fun x z hx hz => by
      obtain ⟨x0, rfl⟩ := (ofMapP φ T).transport_surj x
      obtain ⟨q0, rfl⟩ := hS2 x0 z ((label_transport _ x0).symm.trans hx)
        ((ofMapP φ u).decLabels_eq ▸ hz)
      exact ⟨_, (transport_append _ pw q0).symm⟩)
    ((Path.clean_isMap ag {i} (pos_iff_of_strictMono φ hφ) (ofMapP φ T) (ofMapP_isMap φ T) pw).trans
      hclean)
  refine ⟨fun q' hq hq' => ?_, fun q q' hq hq' => ?_⟩
  · have e := H1 ((ofMapP φ T').transport q') ((Graft.out_mapP φ eP g q').trans hq)
      ((isOutcome_transport _ q').trans hq')
    rw [Graft.back_mapP, (hc S ag T' _ (ofMapP φ T') (ofMapP_isMap φ T') ε G q').1,
      hc.rb hφ _ _ hwf] at e
    exact hφ.injective e
  · have e := H2 (((ofMapP φ T).sub pw).transport q) (((ofMapP φ T').sub pw').transport q')
      ((isOutcome_transport _ q).trans hq) ((isOutcome_transport _ q').trans hq')
    rw [transport_append, transport_append, hc.rb hφ _ _ hwf,
      (hc S ag T' _ (ofMapP φ T') (ofMapP_isMap φ T') ε G _).1,
      (hc S ag _ _ ((ofMapP φ T).sub pw) ((ofMapP_isMap φ T).sub pw) ε G q).1, ← map_add] at e
    exact hφ.injective e

/-! ### The convention axioms -/

theorem izpc (h : R'.IZPc) : R.IZPc := by
  intro I O _ S ag T T' T'' hT hT' hT'' hn hn'' d d' hcond ε _ G q
  have e : T'.mapP φ = Ctx.tgtC (IZP.localCast φ) d := (Ctx.isMapC (IZP.localCast φ) d).eq_mapP.symm
  have H := h S ag (wf hφ hT) ((Ctx.isMapC (IZP.localCast φ) d).wf φ hφ hT')
    ((Ctx.isMapC (IST.localCast φ) d').wf φ hφ hT'') ((ofMapP φ T).noUnary_iff.2 hn)
    ((Ctx.shapeC (IST.localCast φ) d').noUnary_iff.2 hn'') (Ctx.mapC (IZP.localCast φ) d)
    ((Ctx.mapC (IST.localCast φ) d').castSrc e)
    (by
      intro l' hl' z hz
      rw [Ctx.castSrc_locals] at hl'
      obtain ⟨l, hl, rfl⟩ := Ctx.mem_localsC _ d' hl'
      rw [(Ctx.shapeC _ d').countLabel_eq]
      exact hcond l hl z ((IST.castP_label? φ l.2.2) ▸ hz))
    ε G ((Ctx.shapeC (IST.localCast φ) d').transport q)
  rw [Ctx.castSrc_back, Ctx.backC (IST.localCast φ) (fun l q => IST.castP_bk φ l q),
    cast_transport e _ (Ctx.shapeC (IZP.localCast φ) d),
    Ctx.backC (IZP.localCast φ) (fun l q => IZP.castP_bk φ l q)] at H
  have v := hc S ag T'' _ (Ctx.shapeC (IST.localCast φ) d') (Ctx.isMapC (IST.localCast φ) d') ε G q
  refine ⟨fun ho ho' => ?_, fun hd hd' => ?_⟩
  · have e1 := H.1 ((isOutcome_transport _ q).trans ho) ((isOutcome_transport _ _).trans ho')
    rw [v.1, hc.rb hφ _ _ hT] at e1
    exact hφ.injective e1
  · have e1 := H.2 ((isDecision_transport _ q).trans hd) ((isDecision_transport _ _).trans hd')
    rw [v.2, hc.rf hφ _ _ hT] at e1
    exact hφ.injective e1

theorem izp'c (h : R'.IZP'c) : R.IZP'c := by
  intro I O _ S ag T T' T'' hT hT' hT'' hn hn'' d d' hrem hcond ε _ G q
  have e : T'.mapP φ = Ctx.tgtC (IZP.localCast φ) d := (Ctx.isMapC (IZP.localCast φ) d).eq_mapP.symm
  have H := h S ag (wf hφ hT) ((Ctx.isMapC (IZP.localCast φ) d).wf φ hφ hT')
    ((Ctx.isMapC (IST.localCast φ) d').wf φ hφ hT'') ((ofMapP φ T).noUnary_iff.2 hn)
    ((Ctx.shapeC (IST.localCast φ) d').noUnary_iff.2 hn'') (Ctx.mapC (IZP.localCast φ) d)
    ((Ctx.mapC (IST.localCast φ) d').castSrc e)
    (by
      intro l' hl' y hy
      obtain ⟨l, hl, rfl⟩ := Ctx.mem_localsC _ d hl'
      rw [(Ctx.shapeC _ d).countLabel_eq]
      refine hrem l hl y ?_
      have : (IZP.castP φ l.2.2).removed.countLabel y ≠ 0 := hy
      rwa [IZP.castP_removed, (ofMapP φ _).countLabel_eq] at this)
    (by
      intro l' hl' z hz
      rw [Ctx.castSrc_locals] at hl'
      obtain ⟨l, hl, rfl⟩ := Ctx.mem_localsC _ d' hl'
      rw [(Ctx.shapeC _ d').countLabel_eq]
      exact hcond l hl z ((IST.castP_label? φ l.2.2) ▸ hz))
    ε G ((Ctx.shapeC (IST.localCast φ) d').transport q)
  rw [Ctx.castSrc_back, Ctx.backC (IST.localCast φ) (fun l q => IST.castP_bk φ l q),
    cast_transport e _ (Ctx.shapeC (IZP.localCast φ) d),
    Ctx.backC (IZP.localCast φ) (fun l q => IZP.castP_bk φ l q)] at H
  have v := hc S ag T'' _ (Ctx.shapeC (IST.localCast φ) d') (Ctx.isMapC (IST.localCast φ) d') ε G q
  refine ⟨fun ho ho' => ?_, fun hd hd' => ?_⟩
  · have e1 := H.1 ((isOutcome_transport _ q).trans ho) ((isOutcome_transport _ _).trans ho')
    rw [v.1, hc.rb hφ _ _ hT] at e1
    exact hφ.injective e1
  · have e1 := H.2 ((isDecision_transport _ q).trans hd) ((isDecision_transport _ _).trans hd')
    rw [v.2, hc.rf hφ _ _ hT] at e1
    exact hφ.injective e1

theorem amfc (h : R'.AMFc) : R.AMFc := by
  intro I O _ S ag T T' T'' hT hT' hT'' hn hn'' d d' hcond ε _ G q hq hq'
  have e : T'.mapP φ = Ctx.tgtC (AMF.localCast φ) d := (Ctx.isMapC (AMF.localCast φ) d).eq_mapP.symm
  have H := h S ag (wf hφ hT) ((Ctx.isMapC (AMF.localCast φ) d).wf φ hφ hT')
    ((Ctx.isMapC (IST.localCast φ) d').wf φ hφ hT'') ((ofMapP φ T).noUnary_iff.2 hn)
    ((Ctx.shapeC (IST.localCast φ) d').noUnary_iff.2 hn'') (Ctx.mapC (AMF.localCast φ) d)
    ((Ctx.mapC (IST.localCast φ) d').castSrc e)
    (by
      intro l' hl' z hz
      rw [Ctx.castSrc_locals] at hl'
      obtain ⟨l, hl, rfl⟩ := Ctx.mem_localsC _ d' hl'
      rw [(Ctx.shapeC _ d').countLabel_eq]
      exact hcond l hl z ((IST.castP_label? φ l.2.2) ▸ hz))
    ε G ((Ctx.shapeC (IST.localCast φ) d').transport q)
  rw [Ctx.castSrc_back, Ctx.backC (IST.localCast φ) (fun l q => IST.castP_bk φ l q),
    cast_transport e _ (Ctx.shapeC (AMF.localCast φ) d),
    Ctx.backC (AMF.localCast φ) (fun l q => AMF.castP_bk φ l q)] at H
  have e1 := H ((isDecision_transport _ q).trans hq) ((isDecision_transport _ _).trans hq')
  rw [(hc S ag T'' _ (Ctx.shapeC (IST.localCast φ) d') (Ctx.isMapC (IST.localCast φ) d') ε G q).2,
    hc.rf hφ _ _ hT] at e1
  exact hφ.le_iff_le.1 e1

theorem pamc (h : R'.PAMc) : R.PAMc := by
  intro I O _ S ι ag y T T' T'' hT hT' hT'' hn hn'' d d' hcond ε _ G q hl hp hy hcnt r q'' hr hq'' hb
  set m := CAM.localCast (S := S) (O := O) φ ι
  set m' := IST.localCast (S := S.addLabel ι) (O := O) φ
  have e : T'.mapP φ = Ctx.tgtC m d := (Ctx.isMapC m d).eq_mapP.symm
  have H := h S ι ag y (wf hφ hT) ((Ctx.isMapC m d).wf φ hφ hT')
    ((Ctx.isMapC m' d').wf φ hφ hT'') ((ofMapP φ T).noUnary_iff.2 hn)
    ((Ctx.shapeC m' d').noUnary_iff.2 hn'') (Ctx.mapC m d) ((Ctx.mapC m' d').castSrc e)
    (by
      intro l' hl' z hz
      rw [Ctx.castSrc_locals] at hl'
      obtain ⟨l, hl, rfl⟩ := Ctx.mem_localsC _ d' hl'
      rw [(Ctx.shapeC _ d').countLabel_eq]
      exact hcond l hl z ((IST.castP_label? φ l.2.2) ▸ hz))
    ε G ((Ctx.shapeC m d).transport q)
    (by
      rw [Ctx.localsC, List.map_map]
      rw [← hl]
      exact List.map_congr_left fun l _ => CAM.castP_label φ ι l.2.2)
    (by rw [Ctx.localPositionsC, hp]; rfl) hy (((ofMapP φ T).countLabel_eq y).trans hcnt)
    (((Ctx.shapeC m d).sub q).transport r) ((Ctx.shapeC m' d').transport q'')
    ((isOutcome_transport _ r).trans hr) ((isOutcome_transport _ q'').trans hq'')
    (by
      rw [Ctx.castSrc_back, Ctx.backC m' (fun l q => IST.castP_bk φ l q),
        cast_transport e _ (Ctx.shapeC m d), hb, transport_append])
  rw [transport_append, Ctx.backC m (fun l q => CAM.castP_bk φ ι l q),
    (hc _ _ T'' _ _ (Ctx.isMapC m' d') ε G _).1, hc.rb hφ _ _ hT] at H
  exact hφ.le_iff_le.1 H

theorem camc (h : R'.CAMc) : R.CAMc := by
  intro I O _ S ι ag y T T' T'' hT hT' hT'' hn hn'' d d' hcond ε _ G q hl hp hy hcnt q'' hq'' hb
  set m := CAM.localCast (S := S) (O := O) φ ι
  set m' := IST.localCast (S := S.addLabel ι) (O := O) φ
  have e : T'.mapP φ = Ctx.tgtC m d := (Ctx.isMapC m d).eq_mapP.symm
  have H := h S ι ag y (wf hφ hT) ((Ctx.isMapC m d).wf φ hφ hT')
    ((Ctx.isMapC m' d').wf φ hφ hT'') ((ofMapP φ T).noUnary_iff.2 hn)
    ((Ctx.shapeC m' d').noUnary_iff.2 hn'') (Ctx.mapC m d) ((Ctx.mapC m' d').castSrc e)
    (by
      intro l' hl' z hz
      rw [Ctx.castSrc_locals] at hl'
      obtain ⟨l, hl, rfl⟩ := Ctx.mem_localsC _ d' hl'
      rw [(Ctx.shapeC _ d').countLabel_eq]
      exact hcond l hl z ((IST.castP_label? φ l.2.2) ▸ hz))
    ε G ((Ctx.shapeC m d).transport q)
    (by
      rw [Ctx.localsC, List.map_map]
      rw [← hl]
      exact List.map_congr_left fun l _ => CAM.castP_label φ ι l.2.2)
    (by rw [Ctx.localPositionsC, hp]; rfl) hy (((ofMapP φ T).countLabel_eq y).trans hcnt)
    ((Ctx.shapeC m' d').transport q'') ((isDecision_transport _ q'').trans hq'')
    (by
      rw [Ctx.castSrc_back, Ctx.backC m' (fun l q => IST.castP_bk φ l q),
        cast_transport e _ (Ctx.shapeC m d), hb])
  rw [Ctx.backC m (fun l q => CAM.castP_bk φ ι l q),
    (hc _ _ T'' _ _ (Ctx.isMapC m' d') ε G _).2, hc.rf hφ _ _ hT] at H
  exact hφ.le_iff_le.1 H

theorem not_calb (h : ¬ R.CALb) : ¬ R'.CALb := fun h' => h (hc.calb hφ h')
theorem not_calb0 (h : ¬ R.CALb0) : ¬ R'.CALb0 := fun h' => h (hc.calb0 hφ h')
theorem not_seq (h : ¬ R.SEQ) : ¬ R'.SEQ := fun h' => h (hc.seq hφ h')
theorem not_izpc (h : ¬ R.IZPc) : ¬ R'.IZPc := fun h' => h (hc.izpc hφ h')
theorem not_izp'c (h : ¬ R.IZP'c) : ¬ R'.IZP'c := fun h' => h (hc.izp'c hφ h')
theorem not_amfc (h : ¬ R.AMFc) : ¬ R'.AMFc := fun h' => h (hc.amfc hφ h')
theorem not_pamc (h : ¬ R.PAMc) : ¬ R'.PAMc := fun h' => h (hc.pamc hφ h')
theorem not_camc (h : ¬ R.CAMc) : ¬ R'.CAMc := fun h' => h (hc.camc hφ h')

end RF.IsCast

end Responsibility

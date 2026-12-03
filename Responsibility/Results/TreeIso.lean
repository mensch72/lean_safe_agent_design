import Responsibility.Results.NURtransfer
import Responsibility.Results.TIsoBase
import Responsibility.Results.Variant_odrspuw

/-!
# Transport along tree isomorphisms

(OCon) renames the outcomes of a tree (`GTree.mapO`), (Relabel) and (ULI) rename its
information sets and actions (`GTree.relabel`).  Both are instances of one relation:
`TIso φ g t t'` witnesses that `t'` is `t` with every label `y` renamed to `φ.f y`, the
actions of `y` renamed along the bijection `φ.e y`, and every outcome `o` renamed to `g o`
(`TIso.ofMapO`, `TIso.ofRelabel`).  This file transports everything the responsibility
functions are built from along such a witness `h`, for a label map `φ.f` that is injective:

* positions: `h.back : Path t' → Path t` is onto (`TIso.back_surj`), the subtrees at
  corresponding positions are again related (`h.atPos`), and so are the steps (`stepBack`);
* resolutions: `h.resFwd : Res t → Res t'` is onto (`TIso.resFwd_surj`);
* profiles: `φ.pull σ' = fun y => φ.actBack (σ' (φ.f y))` is onto (`SigHom.pull_surj`) and
  commutes with updates (`SigHom.pull_update`);
* likelihoods, reachability, `follows`, labels, certainty, the classes of `ownerInfo`, path
  sums and step maxima.

For agents with `ag' (φ.f y) = ag y` and events with `ε' (g o) ↔ ε o` the minima and maxima
over profiles, resolutions and classes then agree term by term, and the values of variants
0–6 and 6h at `q` equal those at `h.back q` (`TIso.Rb_clbodm_eq`, …, `TIso.Rb_odrspuw_eq`).  `RF.IsoInv`
packages this invariance; it implies (OCon), (Relabel) and (ULI) (`RF.IsoInv.OCon`, …), holds
for variants 0–8 and 6h (`clbodm_IsoInv`, …, `odrsuw_i_IsoInv`, `odrspuw_IsoInv`) and is inherited by the
subgroup closure, the information-set closure and the (NUR) correction.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace TIso

variable {φ : SigHom S S'} {g : O → O'}

/-! ### Positions, steps and resolutions correspond -/

theorem back_surj : ∀ {t : GTree S O K} {t' : GTree S' O' K} (h : TIso φ g t t') (q : Path t),
    ∃ q' : Path t', h.back q' = q
  | _, _, .outcome _, .here => ⟨.here, rfl⟩
  | _, _, .decision _ _, .here => ⟨.here, rfl⟩
  | _, _, .decision _ h, .cons (.dec a) q => by
      obtain ⟨b, rfl⟩ : ∃ b, φ.actBack b = a := ⟨φ.act a, φ.actBack_act a⟩
      obtain ⟨q', hq'⟩ := back_surj (h b) q
      exact ⟨.cons (.dec b) q', congrArg (Path.cons (.dec (φ.actBack b))) hq'⟩
  | _, _, .ambiguity _ _, .here => ⟨.here, rfl⟩
  | _, _, .ambiguity _ h, .cons (.amb i) q => by
      obtain ⟨q', hq'⟩ := back_surj (h i) q
      exact ⟨.cons (.amb i) q', congrArg (Path.cons (.amb i)) hq'⟩
  | _, _, .chance _ _ _, .here => ⟨.here, rfl⟩
  | _, _, .chance _ _ h, .cons (.chn i) q => by
      obtain ⟨q', hq'⟩ := back_surj (h i) q
      exact ⟨.cons (.chn i) q', congrArg (Path.cons (.chn i)) hq'⟩

theorem stepBack_surj : ∀ {t : GTree S O K} {t' : GTree S' O' K} (h : TIso φ g t t') (s : Step t),
    ∃ s' : Step t', h.stepBack s' = s
  | _, _, .decision _ _, .dec a => ⟨.dec (φ.act a), congrArg Step.dec (φ.actBack_act a)⟩
  | _, _, .ambiguity _ _, .amb i => ⟨.amb i, rfl⟩
  | _, _, .chance _ _ _, .chn i => ⟨.chn i, rfl⟩

theorem resFwd_surj : ∀ {t : GTree S O K} {t' : GTree S' O' K} (h : TIso φ g t t') (r' : Res t'),
    ∃ r : Res t, h.resFwd r = r'
  | _, _, .outcome _, _ => ⟨(), Subsingleton.elim (α := Unit) _ _⟩
  | _, _, @TIso.decision _ _ _ _ _ _ _ y child _ h, r' => by
      choose X hX using fun b => resFwd_surj (h b) (r' b)
      refine ⟨(Equiv.piCongrLeft' (fun a => Res (child a)) (φ.e y)).symm X, funext fun b => ?_⟩
      have e := congrFun ((Equiv.piCongrLeft' (fun a => Res (child a)) (φ.e y)).apply_symm_apply X) b
      exact (congrArg (h b).resFwd e).trans (hX b)
  | _, _, .ambiguity _ h, (i, r') => by
      choose X hX using fun j => resFwd_surj (h j) (r' j)
      exact ⟨(i, X), congrArg (Prod.mk i) (funext hX)⟩
  | _, _, .chance _ _ h, r' => by
      choose X hX using fun j => resFwd_surj (h j) (r' j)
      exact ⟨X, funext hX⟩

/-! ### Root properties -/

theorem label_eq : ∀ {t : GTree S O K} {t' : GTree S' O' K} (_ : TIso φ g t t'),
    t'.label? = t.label?.map φ.f
  | _, _, .outcome _ => rfl
  | _, _, .decision _ _ => rfl
  | _, _, .ambiguity _ _ => rfl
  | _, _, .chance _ _ _ => rfl

theorem isOutcome_eq : ∀ {t : GTree S O K} {t' : GTree S' O' K} (_ : TIso φ g t t'),
    t'.isOutcome = t.isOutcome
  | _, _, .outcome _ => rfl
  | _, _, .decision _ _ => rfl
  | _, _, .ambiguity _ _ => rfl
  | _, _, .chance _ _ _ => rfl

theorem isDecision_eq : ∀ {t : GTree S O K} {t' : GTree S' O' K} (_ : TIso φ g t t'),
    t'.isDecision = t.isDecision
  | _, _, .outcome _ => rfl
  | _, _, .decision _ _ => rfl
  | _, _, .ambiguity _ _ => rfl
  | _, _, .chance _ _ _ => rfl

theorem isGdec_eq {I : Type} [DecidableEq I] {ag : OwnerMap S I} {ag' : OwnerMap S' I} (G : Group I)
    (hag : ∀ y, ag' (φ.f y) = ag y) :
    ∀ {t : GTree S O K} {t' : GTree S' O' K} (_ : TIso φ g t t'), t'.isGdec ag' G = t.isGdec ag G
  | _, _, .outcome _ => rfl
  | _, _, .decision y _ => by simp only [GTree.isGdec, hag y]
  | _, _, .ambiguity _ _ => rfl
  | _, _, .chance _ _ _ => rfl

end TIso

theorem Ix.all_eq_true_iff (a : Ix) (f : a.T → Bool) : a.elems.all f = true ↔ ∀ x, f x = true := by
  rw [List.all_eq_true]
  exact ⟨fun h x => h x (a.mem_elems x), fun h x _ => h x⟩

namespace TIso

variable {φ : SigHom S S'} {g : O → O'}

theorem certain_eq (ε : Event O) [DecidablePred ε] (ε' : Event O') [DecidablePred ε']
    (hε : ∀ o, ε' (g o) ↔ ε o) :
    ∀ {t : GTree S O K} {t' : GTree S' O' K} (_ : TIso φ g t t'), t'.certain ε' = t.certain ε
  | _, _, .outcome o => by simp only [GTree.certain, hε o]
  | _, _, @TIso.decision _ _ _ _ _ _ _ y child child' h => by
      show ((S'.act (φ.f y)).elems.all fun b => (child' b).certain ε') =
        (S.act y).elems.all fun a => (child a).certain ε
      refine Bool.eq_iff_iff.2 ((Ix.all_eq_true_iff _ _).trans
        (Iff.trans ?_ (Ix.all_eq_true_iff _ _).symm))
      refine ⟨fun H a => ?_, fun H b => ?_⟩
      · have := H (φ.act a)
        rw [certain_eq ε ε' hε (h (φ.act a)), φ.actBack_act] at this
        exact this
      · rw [certain_eq ε ε' hε (h b)]
        exact H _
  | _, _, @TIso.ambiguity _ _ _ _ _ _ _ ι child child' h => by
      show (ι.elems.all fun i => (child' i).certain ε') = ι.elems.all fun i => (child i).certain ε
      congr 1
      funext i
      exact certain_eq ε ε' hε (h i)
  | _, _, @TIso.chance _ _ _ _ _ _ _ ι p child child' h => by
      show (ι.elems.all fun i => (child' i).certain ε') = ι.elems.all fun i => (child i).certain ε
      congr 1
      funext i
      exact certain_eq ε ε' hε (h i)

end TIso

/-! ### Profiles -/

/-- pulling a profile back along a signature morphism -/
def SigHom.pull (φ : SigHom S S') (σ' : Profile S') : Profile S := fun y => φ.actBack (σ' (φ.f y))

theorem SigHom.actBack_inj (φ : SigHom S S') {y : S.Y} {b b' : S'.Act (φ.f y)} :
    φ.actBack b = φ.actBack b' ↔ b = b' :=
  (φ.e y).symm.injective.eq_iff

/-- with an injective label map, every profile is a pull-back -/
theorem SigHom.pull_surj (φ : SigHom S S') (hf : Function.Injective φ.f) :
    Function.Surjective φ.pull := by
  classical
  intro σ
  refine ⟨fun y' => if h : ∃ y, φ.f y = y' then h.choose_spec ▸ φ.act (σ h.choose)
    else (S'.act y').default, funext fun y => ?_⟩
  have hy : ∃ y₀, φ.f y₀ = φ.f y := ⟨y, rfl⟩
  have key : ∀ (y₀ : S.Y) (e : φ.f y₀ = φ.f y), y₀ = y →
      φ.actBack (e ▸ φ.act (σ y₀) : S'.Act (φ.f y)) = σ y := by
    rintro y₀ e rfl
    exact φ.actBack_act _
  show φ.actBack (dite _ _ _) = σ y
  rw [dite_eq_left hy]
  exact key _ _ (hf hy.choose_spec)

theorem SigHom.pull_update (φ : SigHom S S') (hf : Function.Injective φ.f) (σ' : Profile S')
    (y : S.Y) (b : S'.Act (φ.f y)) :
    φ.pull (Function.update σ' (φ.f y) b) = Function.update (φ.pull σ') y (φ.actBack b) := by
  funext z
  by_cases hz : z = y
  · subst hz
    simp only [SigHom.pull, Function.update_self]
  · simp only [SigHom.pull]
    rw [Function.update_of_ne (fun e => hz (hf e)), Function.update_of_ne hz]
    rfl

/-! ### Maxima and minima along surjections -/

theorem lmin_eq_of_surj {α β : Type} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (f : α → K) {g : β → K} {l : List α} {l' : List β}
    (m : β → α) (hf : ∀ b ∈ l', g b = f (m b)) (hm : ∀ b ∈ l', m b ∈ l)
    (hs : ∀ a ∈ l, ∃ b ∈ l', m b = a) : lmin g l' = lmin f l := by
  have h := lmax_eq_of_surj (fun a => -f a) (g := fun b => -g b) m
    (fun b hb => by rw [hf b hb]) hm hs
  have neg : ∀ {γ : Type} (k : γ → K) (l : List γ), lmax (fun c => -k c) l = -lmin k l := by
    intro γ k l
    cases l with
    | nil => simp [lmax, lmin]
    | cons c l =>
      simp only [lmax, lmin]
      induction l with
      | nil => rfl
      | cons d l ih => simp only [List.foldr_cons, ih, max_neg_neg]
  rw [neg, neg] at h
  exact neg_inj.1 h

theorem rmax_comp_surj {K K₁ K₂ : Type} [LinearOrder K] [Zero K] {T : GTree S O K₁} {T' : GTree S' O' K₂}
    {m : Res T → Res T'}
    (hm : Function.Surjective m) (F : Res T' → K) : (rmax T fun r => F (m r)) = rmax T' F :=
  lmax_eq_of_surj F m (fun _ _ => rfl) (fun r _ => T'.mem_allRes (m r)) fun r' _ => by
    obtain ⟨r, rfl⟩ := hm r'
    exact ⟨r, T.mem_allRes r, rfl⟩

theorem rmin_comp_surj {K K₁ K₂ : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {T : GTree S O K₁}
    {T' : GTree S' O' K₂} {m : Res T → Res T'}
    (hm : Function.Surjective m) (F : Res T' → K) : (rmin T fun r => F (m r)) = rmin T' F :=
  lmin_eq_of_surj F m (fun _ _ => rfl) (fun r _ => T'.mem_allRes (m r)) fun r' _ => by
    obtain ⟨r, rfl⟩ := hm r'
    exact ⟨r, T.mem_allRes r, rfl⟩

/-! ### Likelihoods, reachability, `follows` -/

namespace TIso

variable {φ : SigHom S S'} {g : O → O'}

section transport
variable {I : Type} [DecidableEq I] {ag : OwnerMap S I} {ag' : OwnerMap S' I} (G : Group I)
  {ε : Event O} [DecidablePred ε] {ε' : Event O'} [DecidablePred ε']
  (hag : ∀ y, ag' (φ.f y) = ag y) (hε : ∀ o, ε' (g o) ↔ ε o)

include hag hε in
theorem like_resFwd (σ' τ' : Profile S') :
    ∀ {t : GTree S O K} {t' : GTree S' O' K} (h : TIso φ g t t') (r : Res t),
      like ag' G ε' σ' τ' t' (h.resFwd r) = like ag G ε (φ.pull σ') (φ.pull τ') t r
  | _, _, .outcome o, _ => by simp only [like, hε o]
  | _, _, .decision y h, r => by
      simp only [like, resFwd, SigHom.pull]
      have e : (if ag y ∈ G then φ.actBack (σ' (φ.f y)) else φ.actBack (τ' (φ.f y))) =
          φ.actBack (if ag' (φ.f y) ∈ G then σ' (φ.f y) else τ' (φ.f y)) := by
        rw [hag y]
        split_ifs <;> rfl
      rw [e]
      exact like_resFwd σ' τ' (h _) _
  | _, _, .ambiguity _ h, (i, r) => by
      simp only [like, resFwd]
      exact like_resFwd σ' τ' (h i) (r i)
  | _, _, .chance _ p h, r => by
      simp only [like, resFwd]
      congr 1
      exact List.map_congr_left fun i _ => by rw [like_resFwd σ' τ' (h i) (r i)]

include hag hε in
theorem likeAt_resFwd (σ' τ' : Profile S') :
    ∀ {t : GTree S O K} {t' : GTree S' O' K} (h : TIso φ g t t') (r : Res t) (q : Path t'),
      likeAt ag' G ε' σ' τ' t' (h.resFwd r) q =
        likeAt ag G ε (φ.pull σ') (φ.pull τ') t r (h.back q)
  | _, _, .outcome o, r, .here => like_resFwd G hag hε σ' τ' (.outcome o) r
  | _, _, .decision y h, r, .here => like_resFwd G hag hε σ' τ' (.decision y h) r
  | _, _, .decision _ h, r, .cons (.dec b) q => likeAt_resFwd σ' τ' (h b) (r (φ.actBack b)) q
  | _, _, .ambiguity ι h, r, .here => like_resFwd G hag hε σ' τ' (.ambiguity ι h) r
  | _, _, .ambiguity _ h, (_, r), .cons (.amb j) q => likeAt_resFwd σ' τ' (h j) (r j) q
  | _, _, .chance ι p h, r, .here => like_resFwd G hag hε σ' τ' (.chance ι p h) r
  | _, _, .chance _ _ h, r, .cons (.chn j) q => likeAt_resFwd σ' τ' (h j) (r j) q

include hag in
theorem reachable_resFwd (τ' : Profile S') :
    ∀ {t : GTree S O K} {t' : GTree S' O' K} (h : TIso φ g t t') (r : Res t) (q : Path t'),
      Path.reachable ag' G τ' (h.resFwd r) q = Path.reachable ag G (φ.pull τ') r (h.back q)
  | _, _, .outcome _, _, .here => rfl
  | _, _, .decision _ _, _, .here => rfl
  | _, _, .decision y h, r, .cons (.dec b) q => by
      have ih := reachable_resFwd τ' (h b) (r (φ.actBack b)) q
      have e : decide (τ' (φ.f y) = b) = decide (φ.actBack (τ' (φ.f y)) = φ.actBack b) :=
        decide_eq_decide.2 φ.actBack_inj.symm
      show ((decide (ag' (φ.f y) ∈ G) || decide (τ' (φ.f y) = b)) &&
          Path.reachable ag' G τ' ((h b).resFwd (r (φ.actBack b))) q) =
        ((decide (ag y ∈ G) || decide (φ.actBack (τ' (φ.f y)) = φ.actBack b)) &&
          Path.reachable ag G (φ.pull τ') (r (φ.actBack b)) ((h b).back q))
      rw [hag y, e, ih]
  | _, _, .ambiguity _ _, _, .here => rfl
  | _, _, .ambiguity _ h, (i, r), .cons (.amb j) q => by
      have ih := reachable_resFwd τ' (h j) (r j) q
      show (decide (i = j) && Path.reachable ag' G τ' ((h j).resFwd (r j)) q) =
        (decide (i = j) && Path.reachable ag G (φ.pull τ') (r j) ((h j).back q))
      rw [ih]
  | _, _, .chance _ _ _, _, .here => rfl
  | _, _, .chance _ p h, r, .cons (.chn j) q => by
      have ih := reachable_resFwd τ' (h j) (r j) q
      show (decide (0 < p j) && Path.reachable ag' G τ' ((h j).resFwd (r j)) q) =
        (decide (0 < p j) && Path.reachable ag G (φ.pull τ') (r j) ((h j).back q))
      rw [ih]

include hag in
theorem follows_back (σ' : Profile S') :
    ∀ {t : GTree S O K} {t' : GTree S' O' K} (h : TIso φ g t t') (q : Path t'),
      (h.back q).follows ag G (φ.pull σ') = q.follows ag' G σ'
  | _, _, .outcome _, .here => rfl
  | _, _, .decision _ _, .here => rfl
  | _, _, .decision y h, .cons (.dec b) q => by
      have ih := follows_back σ' (h b) q
      have e : decide (φ.actBack b = φ.actBack (σ' (φ.f y))) = decide (b = σ' (φ.f y)) :=
        decide_eq_decide.2 φ.actBack_inj
      show ((!decide (ag y ∈ G) || decide (φ.actBack b = φ.actBack (σ' (φ.f y)))) &&
          ((h b).back q).follows ag G (φ.pull σ')) =
        ((!decide (ag' (φ.f y) ∈ G) || decide (b = σ' (φ.f y))) && q.follows ag' G σ')
      rw [hag y, e, ih]
      rfl
  | _, _, .ambiguity _ _, .here => rfl
  | _, _, .ambiguity _ h, .cons (.amb i) q => follows_back σ' (h i) q
  | _, _, .chance _ _ _, .here => rfl
  | _, _, .chance _ _ h, .cons (.chn i) q => follows_back σ' (h i) q

end transport

/-! ### Prefixes, path sums, step maxima -/

theorem map_prefixes {α : Type} :
    ∀ {t : GTree S O K} {t' : GTree S' O' K} (h : TIso φ g t t')
      (F' : (Σ x : Path t', Step x.subtree) → α) (F : (Σ x : Path t, Step x.subtree) → α),
      (∀ (x : Path t') (s : Step x.subtree), F' ⟨x, s⟩ = F ⟨h.back x, (h.atPos x).stepBack s⟩) →
      ∀ q : Path t', q.prefixes.map F' = (h.back q).prefixes.map F
  | _, _, .outcome _, _, _, _, .here => rfl
  | _, _, .decision _ _, _, _, _, .here => rfl
  | _, _, .decision _ h, F', F, hF, .cons (.dec b) q => by
      have ih := map_prefixes (h b) (fun x => F' ⟨.cons (.dec b) x.1, x.2⟩)
        (fun x => F ⟨.cons (.dec (φ.actBack b)) x.1, x.2⟩) (fun x s => hF (.cons (.dec b) x) s) q
      simp only [Path.prefixes, List.map_cons, List.map_map]
      refine congrArg₂ List.cons (hF .here (.dec b)) ?_
      (try simp only [List.map_map])
      exact ih
  | _, _, .ambiguity _ _, _, _, _, .here => rfl
  | _, _, .ambiguity _ h, F', F, hF, .cons (.amb i) q => by
      have ih := map_prefixes (h i) (fun x => F' ⟨.cons (.amb i) x.1, x.2⟩)
        (fun x => F ⟨.cons (.amb i) x.1, x.2⟩) (fun x s => hF (.cons (.amb i) x) s) q
      simp only [Path.prefixes, List.map_cons, List.map_map]
      refine congrArg₂ List.cons (hF .here (.amb i)) ?_
      (try simp only [List.map_map])
      exact ih
  | _, _, .chance _ _ _, _, _, _, .here => rfl
  | _, _, .chance _ _ h, F', F, hF, .cons (.chn i) q => by
      have ih := map_prefixes (h i) (fun x => F' ⟨.cons (.chn i) x.1, x.2⟩)
        (fun x => F ⟨.cons (.chn i) x.1, x.2⟩) (fun x s => hF (.cons (.chn i) x) s) q
      simp only [Path.prefixes, List.map_cons, List.map_map]
      refine congrArg₂ List.cons (hF .here (.chn i)) ?_
      (try simp only [List.map_map])
      exact ih

section sums
variable {I : Type} [DecidableEq I] {ag : OwnerMap S I} {ag' : OwnerMap S' I} (G : Group I)
  (hag : ∀ y, ag' (φ.f y) = ag y)
include hag

/-- path sums agree if the summands agree at corresponding steps -/
theorem pathSum_eq {T : GTree S O K} {T' : GTree S' O' K} (h : TIso φ g T T')
    (Δ' : (q : Path T') → Step q.subtree → K) (Δ : (q : Path T) → Step q.subtree → K)
    (hΔ : ∀ (x : Path T') (s : Step x.subtree), x.subtree.isGdec ag' G = true →
      Δ' x s = Δ (h.back x) ((h.atPos x).stepBack s)) (q : Path T') :
    pathSum ag' G T' Δ' q = pathSum ag G T Δ (h.back q) := by
  unfold pathSum
  rw [h.map_prefixes _ _ (fun x s => ?_) q]
  show (if x.subtree.isGdec ag' G then Δ' x s else 0) =
    if (h.back x).subtree.isGdec ag G then Δ (h.back x) ((h.atPos x).stepBack s) else 0
  rw [← (h.atPos x).isGdec_eq G hag]
  split_ifs with hx
  · exact hΔ x s hx
  · rfl

end sums

/-- step maxima agree if the quantities agree at corresponding steps -/
theorem stepMax_eq {T : GTree S O K} {T' : GTree S' O' K} (h : TIso φ g T T')
    (Δ' : (q : Path T') → Step q.subtree → K) (Δ : (q : Path T) → Step q.subtree → K) (q : Path T')
    (hΔ : ∀ s : Step q.subtree, Δ' q s = Δ (h.back q) ((h.atPos q).stepBack s)) :
    stepMax T' Δ' q = stepMax T Δ (h.back q) := by
  unfold stepMax
  refine lmax_eq_of_surj _ (h.atPos q).stepBack (fun s _ => hΔ s) (fun s _ => Step.mem_all _)
    fun s _ => ?_
  obtain ⟨s', hs'⟩ := (h.atPos q).stepBack_surj s
  exact ⟨s', Step.mem_all _, hs'⟩

/-- step minima agree if the quantities agree at corresponding steps -/
theorem stepMin_eq {T : GTree S O K} {T' : GTree S' O' K} (h : TIso φ g T T')
    (Δ' : (q : Path T') → Step q.subtree → K) (Δ : (q : Path T) → Step q.subtree → K) (q : Path T')
    (hΔ : ∀ s : Step q.subtree, Δ' q s = Δ (h.back q) ((h.atPos q).stepBack s)) :
    lmin (Δ' q) (Step.all q.subtree) = lmin (Δ (h.back q)) (Step.all (h.back q).subtree) := by
  refine lmin_eq_of_surj _ (h.atPos q).stepBack (fun s _ => hΔ s) (fun s _ => Step.mem_all _)
    fun s _ => ?_
  obtain ⟨s', hs'⟩ := (h.atPos q).stepBack_surj s
  exact ⟨s', Step.mem_all _, hs'⟩

/-- corresponding steps: both are no decisions, or they are decisions with corresponding
labels and actions -/
theorem actAt_stepBack : ∀ {t : GTree S O K} {t' : GTree S' O' K} (h : TIso φ g t t') (s : Step t'),
    (s.actAt = none ∧ (h.stepBack s).actAt = none) ∨
      ∃ (y : S.Y) (b : S'.Act (φ.f y)), s.actAt = some ⟨φ.f y, b⟩ ∧
        (h.stepBack s).actAt = some ⟨y, φ.actBack b⟩ ∧ t'.label? = some (φ.f y)
  | _, _, .decision y _, .dec b => Or.inr ⟨y, b, rfl, rfl, rfl⟩
  | _, _, .ambiguity _ _, .amb _ => Or.inl ⟨rfl, rfl⟩
  | _, _, .chance _ _ _, .chn _ => Or.inl ⟨rfl, rfl⟩

/-! ### Classes of the paper's information model -/

section cls
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (ag' : OwnerMap S' I) (G : Group I)

theorem _root_.Responsibility.mem_ownerInfo_cls_iff {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K]    {T : GTree S O K} (ag : OwnerMap S I) (G : Group I) (p q : Path T) :
    q ∈ (ownerInfo : InfoModel I S O K).cls T ag G p ↔
      q = p ∨ ∃ y, p.subtree.label? = some y ∧ q.subtree.label? = some y := by
  cases hp : p.subtree.label? with
  | none =>
    simp only [ownerInfo, hp, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
      false_and, exists_false]
  | some y =>
    rw [ownerInfo_mem_cls ag G hp q]
    constructor
    · intro hq
      exact Or.inr ⟨y, rfl, hq⟩
    · rintro (rfl | ⟨z, hz, hq⟩)
      · exact hp
      · rw [hq, ← Option.some.inj hz]

variable (hf : Function.Injective φ.f)
include hf

/-- the maximum over a filtered class: the class of `p` in the new tree is mapped onto the
class of its image -/
theorem lmax_cls_filter {T : GTree S O K} {T' : GTree S' O' K} (h : TIso φ g T T') (p : Path T')
    (P' : Path T' → Bool) (P : Path T → Bool) (hP : ∀ q, P' q = P (h.back q))
    (f' : Path T' → K) (f : Path T → K) (hff : ∀ q, f' q = f (h.back q)) :
    lmax f' (((ownerInfo : InfoModel I S' O' K).cls T' ag' G p).filter P') =
      lmax f (((ownerInfo : InfoModel I S O K).cls T ag G (h.back p)).filter P) := by
  have hlab : ∀ q : Path T', q.subtree.label? = (h.back q).subtree.label?.map φ.f :=
    fun q => (h.atPos q).label_eq
  refine lmax_eq_of_surj f h.back (fun q _ => hff q) (fun q hq => ?_) (fun q hq => ?_)
  · obtain ⟨hq, hPq⟩ := List.mem_filter.1 hq
    refine List.mem_filter.2 ⟨(mem_ownerInfo_cls_iff ag G _ _).2 ?_, (hP q).symm.trans hPq⟩
    rcases (mem_ownerInfo_cls_iff ag' G p q).1 hq with rfl | ⟨y', hp, hq⟩
    · exact Or.inl rfl
    · rw [hlab] at hp hq
      cases hb : (h.back p).subtree.label? with
      | none => rw [hb] at hp; cases hp
      | some y =>
        rw [hb] at hp
        cases hb' : (h.back q).subtree.label? with
        | none => rw [hb'] at hq; cases hq
        | some z =>
          rw [hb'] at hq
          have : z = y := hf ((Option.some.inj hq).trans (Option.some.inj hp).symm)
          exact Or.inr ⟨y, rfl, this ▸ rfl⟩
  · obtain ⟨hq, hPq⟩ := List.mem_filter.1 hq
    rcases (mem_ownerInfo_cls_iff ag G _ q).1 hq with rfl | ⟨y, hp, hq⟩
    · exact ⟨p, List.mem_filter.2 ⟨(ownerInfo : InfoModel I S' O' K).self_mem T' ag' G p,
        (hP p).trans hPq⟩, rfl⟩
    · obtain ⟨q', rfl⟩ := h.back_surj q
      refine ⟨q', List.mem_filter.2 ⟨(mem_ownerInfo_cls_iff ag' G p q').2
        (Or.inr ⟨φ.f y, by rw [hlab, hp]; rfl, by rw [hlab, hq]; rfl⟩), (hP q').trans hPq⟩, rfl⟩

theorem cmax_eq {T : GTree S O K} {T' : GTree S' O' K} (h : TIso φ g T T') (p : Path T')
    (f' : Path T' → K) (f : Path T → K) (hff : ∀ q, f' q = f (h.back q)) :
    cmax ownerInfo ag' G T' p f' = cmax ownerInfo ag G T (h.back p) f := by
  have := lmax_cls_filter ag ag' G hf h p (fun _ => true) (fun _ => true) (fun _ => rfl) f' f hff
  unfold cmax
  simpa only [List.filter_true] using this

end cls

/-! ### Scenario aggregates -/

section aggregates
variable (hf : Function.Injective φ.f)
include hf

theorem pmax_rmax_eq {T : GTree S O K} {T' : GTree S' O' K} (h : TIso φ g T T')
    (F' : Profile S' → Res T' → K) (F : Profile S → Res T → K)
    (hF : ∀ τ' r, F' τ' (h.resFwd r) = F (φ.pull τ') r) :
    (pmax fun τ' => rmax T' fun r' => F' τ' r') = pmax fun τ => rmax T fun r => F τ r := by
  rw [← pmax_comp_surj (φ.pull_surj hf)]
  exact pmax_congr fun τ' => by
    rw [← rmax_comp_surj h.resFwd_surj]
    exact rmax_congr fun r => hF τ' r

theorem pmin_pmin_rmin_eq {T : GTree S O K} {T' : GTree S' O' K} (h : TIso φ g T T')
    (F' : Profile S' → Profile S' → Res T' → K) (F : Profile S → Profile S → Res T → K)
    (hF : ∀ σ' τ' r, F' σ' τ' (h.resFwd r) = F (φ.pull σ') (φ.pull τ') r) :
    (pmin fun σ' => pmin fun τ' => rmin T' fun r' => F' σ' τ' r') =
      pmin fun σ => pmin fun τ => rmin T fun r => F σ τ r := by
  rw [← pmin_comp_surj (φ.pull_surj hf)]
  refine pmin_congr fun σ' => ?_
  rw [← pmin_comp_surj (φ.pull_surj hf)]
  refine pmin_congr fun τ' => ?_
  rw [← rmin_comp_surj h.resFwd_surj]
  exact rmin_congr fun r => hF σ' τ' r

end aggregates

/-! ### The values of the variants -/

section values
variable {I : Type} [DecidableEq I] {ag : OwnerMap S I} {ag' : OwnerMap S' I} (G : Group I)
  {ε : Event O} [DecidablePred ε] {ε' : Event O'} [DecidablePred ε']
  (hf : Function.Injective φ.f) (hag : ∀ y, ag' (φ.f y) = ag y) (hε : ∀ o, ε' (g o) ↔ ε o)
  {T : GTree S O K} {T' : GTree S' O' K}

include hag hε in
theorem Rb_clbodm_eq (h : TIso φ g T T') (q : Path T') :
    Rb_clbodm ag' G ε' T' q = Rb_clbodm ag G ε T (h.back q) := by
  unfold Rb_clbodm
  have key := h.map_prefixes
    (fun x => x.1.subtree.isGdec ag' G && x.2.target.certain ε' && !x.1.subtree.certain ε')
    (fun x => x.1.subtree.isGdec ag G && x.2.target.certain ε && !x.1.subtree.certain ε)
    (fun x s => by
      dsimp only
      rw [(h.atPos x).isGdec_eq G hag, ((h.atPos x).stepAt s).certain_eq ε ε' hε,
        (h.atPos x).certain_eq ε ε' hε]) q
  have e : ∀ {α : Type} (l : List α) (P : α → Bool), l.any P = (l.map P).any id := fun l P => by
    rw [List.any_map]
    rfl
  rw [e q.prefixes, e (h.back q).prefixes, key]

include hf hag hε in
theorem gammaT_eq {t : GTree S O K} {t' : GTree S' O' K} (k : TIso φ g t t') :
    gammaT ag' G ε' t' = gammaT ag G ε t := by
  unfold gammaT
  exact k.pmin_pmin_rmin_eq hf _ _ fun σ' τ' r => k.like_resFwd G hag hε σ' τ' r

include hf hag hε in
theorem dgamma_eq (h : TIso φ g T T') (x : Path T') (s : Step x.subtree) :
    dgamma ag' G ε' T' x s = dgamma ag G ε T (h.back x) ((h.atPos x).stepBack s) := by
  unfold dgamma dgammaT
  rw [((h.atPos x).stepAt s).gammaT_eq G hf hag hε, (h.atPos x).gammaT_eq G hf hag hε]

include hf hag hε in
theorem Rb_lbods_eq (h : TIso φ g T T') (q : Path T') :
    Rb_lbods ag' G ε' T' q = Rb_lbods ag G ε T (h.back q) :=
  h.pathSum_eq G hag _ _ (fun x s _ => h.dgamma_eq G hf hag hε x s) q

include hf hag hε in
theorem Rf_lbods_eq (h : TIso φ g T T') (q : Path T') :
    Rf_lbods ag' G ε' T' q = Rf_lbods ag G ε T (h.back q) :=
  h.stepMax_eq _ _ q fun s => h.dgamma_eq G hf hag hε q s

/-! #### Variant 2 -/

include hf hag hε in
theorem lam_eq (h : TIso φ g T T') (p : Path T') (σ' : Profile S') :
    lam ownerInfo ag' G ε' T' p σ' = lam ownerInfo ag G ε T (h.back p) (φ.pull σ') := by
  unfold lam
  exact h.pmax_rmax_eq hf _ _ fun τ' r =>
    h.cmax_eq ag ag' G hf p _ _ fun q => h.likeAt_resFwd G hag hε σ' τ' r q

include hf hag hε in
theorem mu_eq (h : TIso φ g T T') (p : Path T') :
    mu ownerInfo ag' G ε' T' p = mu ownerInfo ag G ε T (h.back p) := by
  unfold mu
  rw [← pmin_comp_surj (φ.pull_surj hf)]
  exact pmin_congr fun σ' => h.lam_eq G hf hag hε p σ'

include hf hag hε in
theorem muActDec_eq (h : TIso φ g T T') (p : Path T') (y : S.Y) (b : S'.Act (φ.f y)) :
    muActDec ownerInfo ag' G ε' T' p (φ.f y) b =
      muActDec ownerInfo ag G ε T (h.back p) y (φ.actBack b) := by
  unfold muActDec
  rw [← pmin_comp_surj (φ.pull_surj hf)]
  exact pmin_congr fun σ' => by rw [h.lam_eq G hf hag hε p, φ.pull_update hf]

include hf hag hε in
theorem muAct_eq (h : TIso φ g T T') (p : Path T') (s : Step p.subtree) :
    muAct ownerInfo ag' G ε' T' p s =
      muAct ownerInfo ag G ε T (h.back p) ((h.atPos p).stepBack s) := by
  unfold muAct
  rcases (h.atPos p).actAt_stepBack s with ⟨h1, h2⟩ | ⟨y, b, h1, h2, -⟩
  · rw [h1, h2]
    exact h.mu_eq G hf hag hε p
  · rw [h1, h2]
    exact h.muActDec_eq G hf hag hε p y b

include hf hag hε in
theorem dmu_eq (h : TIso φ g T T') (p : Path T') (s : Step p.subtree) :
    dmu ownerInfo ag' G ε' T' p s = dmu ownerInfo ag G ε T (h.back p) ((h.atPos p).stepBack s) := by
  unfold dmu
  rw [h.muAct_eq G hf hag hε p s, h.mu_eq G hf hag hε p]

include hf hag hε in
theorem Rb_quwods_eq (h : TIso φ g T T') (q : Path T') :
    Rb_quwods ownerInfo ag' G ε' T' q = Rb_quwods ownerInfo ag G ε T (h.back q) :=
  h.pathSum_eq G hag _ _ (fun x s _ => h.dmu_eq G hf hag hε x s) q

include hf hag hε in
theorem Rf_quwods_eq (h : TIso φ g T T') (q : Path T') :
    Rf_quwods ownerInfo ag' G ε' T' q = Rf_quwods ownerInfo ag G ε T (h.back q) :=
  h.stepMax_eq _ _ q fun s => h.dmu_eq G hf hag hε q s

/-! #### Variants 3 and 4 -/

include hf hag hε in
/-- the best likelihood when committed to an action, across the renaming -/
theorem pmin_update_eq (τ' : Profile S') (r : Res T) (q : Path T') (y : S.Y) (b : S'.Act (φ.f y))
    (h : TIso φ g T T') :
    (pmin fun σ' => likeAt ag' G ε' (Function.update σ' (φ.f y) b) τ' T' (h.resFwd r) q) =
      pmin fun σ => likeAt ag G ε (Function.update σ y (φ.actBack b)) (φ.pull τ') T r (h.back q) := by
  rw [← pmin_comp_surj (φ.pull_surj hf)]
  exact pmin_congr fun σ' => by rw [h.likeAt_resFwd G hag hε, φ.pull_update hf]

include hf hag hε in
theorem pmin_eq (τ' : Profile S') (r : Res T) (q : Path T') (h : TIso φ g T T') :
    (pmin fun σ' => likeAt ag' G ε' σ' τ' T' (h.resFwd r) q) =
      pmin fun σ => likeAt ag G ε σ (φ.pull τ') T r (h.back q) := by
  rw [← pmin_comp_surj (φ.pull_surj hf)]
  exact pmin_congr fun σ' => h.likeAt_resFwd G hag hε σ' τ' r q

include hf hag hε in
theorem pmax_eq (τ' : Profile S') (r : Res T) (q : Path T') (h : TIso φ g T T') :
    (pmax fun σ' => likeAt ag' G ε' σ' τ' T' (h.resFwd r) q) =
      pmax fun σ => likeAt ag G ε σ (φ.pull τ') T r (h.back q) := by
  rw [← pmax_comp_surj (φ.pull_surj hf)]
  exact pmax_congr fun σ' => h.likeAt_resFwd G hag hε σ' τ' r q

include hf hag hε in
theorem rhoDec_eq (h : TIso φ g T T') (p : Path T') (y : S.Y) (b : S'.Act (φ.f y)) :
    rhoDec ownerInfo ag' G ε' T' p (φ.f y) b =
      rhoDec ownerInfo ag G ε T (h.back p) y (φ.actBack b) := by
  unfold rhoDec
  exact h.pmax_rmax_eq hf _ _ fun τ' r => h.cmax_eq ag ag' G hf p _ _ fun q => by
    rw [h.pmin_update_eq G hf hag hε τ' r q y b, h.pmin_eq G hf hag hε τ' r q]

include hf hag hε in
theorem rho_eq (h : TIso φ g T T') (p : Path T') (s : Step p.subtree) :
    rho ownerInfo ag' G ε' T' p s = rho ownerInfo ag G ε T (h.back p) ((h.atPos p).stepBack s) := by
  unfold rho
  rcases (h.atPos p).actAt_stepBack s with ⟨h1, h2⟩ | ⟨y, b, h1, h2, -⟩
  · rw [h1, h2]
  · rw [h1, h2]
    exact h.rhoDec_eq G hf hag hε p y b

include hf hag hε in
theorem Rb_odquws_eq (h : TIso φ g T T') (q : Path T') :
    Rb_odquws ownerInfo ag' G ε' T' q = Rb_odquws ownerInfo ag G ε T (h.back q) :=
  h.pathSum_eq G hag _ _ (fun x s _ => h.rho_eq G hf hag hε x s) q

include hf hag hε in
theorem Rf_odquws_eq (h : TIso φ g T T') (q : Path T') :
    Rf_odquws ownerInfo ag' G ε' T' q = Rf_odquws ownerInfo ag G ε T (h.back q) := by
  unfold Rf_odquws influence
  exact h.pmax_rmax_eq hf _ _ fun τ' r => h.cmax_eq ag ag' G hf q _ _ fun q' => by
    rw [h.pmax_eq G hf hag hε τ' r q', h.pmin_eq G hf hag hε τ' r q']

include hf hag hε in
theorem rhoMin_eq (h : TIso φ g T T') (p : Path T') :
    rhoMin ownerInfo ag' G ε' T' p = rhoMin ownerInfo ag G ε T (h.back p) :=
  h.stepMin_eq _ _ p fun s => h.rho_eq G hf hag hε p s

include hf hag hε in
theorem drho_eq (h : TIso φ g T T') (p : Path T') (s : Step p.subtree) :
    drho ownerInfo ag' G ε' T' p s = drho ownerInfo ag G ε T (h.back p) ((h.atPos p).stepBack s) := by
  unfold drho
  rw [h.rho_eq G hf hag hε p s, h.rhoMin_eq G hf hag hε p]

include hf hag hε in
theorem Rb_odquwns_eq (h : TIso φ g T T') (q : Path T') :
    Rb_odquwns ownerInfo ag' G ε' T' q = Rb_odquwns ownerInfo ag G ε T (h.back q) :=
  h.pathSum_eq G hag _ _ (fun x s _ => h.drho_eq G hf hag hε x s) q

include hf hag hε in
theorem Rf_odquwns_eq (h : TIso φ g T T') (q : Path T') :
    Rf_odquwns ownerInfo ag' G ε' T' q = Rf_odquwns ownerInfo ag G ε T (h.back q) :=
  h.stepMax_eq _ _ q fun s => h.drho_eq G hf hag hε q s

/-! #### Variant 5 -/

include hf hag hε in
theorem riskZ_eq (h : TIso φ g T T') (τ' : Profile S') (r : Res T) (p : Path T')
    (s : Step p.subtree) :
    riskZ ownerInfo ag' G ε' T' τ' (h.resFwd r) p s =
      riskZ ownerInfo ag G ε T (φ.pull τ') r (h.back p) ((h.atPos p).stepBack s) := by
  unfold riskZ
  rcases (h.atPos p).actAt_stepBack s with ⟨h1, h2⟩ | ⟨y, b, h1, h2, -⟩
  · rw [h1, h2]
  · rw [h1, h2]
    exact h.cmax_eq ag ag' G hf p _ _ fun q => by
      rw [h.pmin_update_eq G hf hag hε τ' r q y b, h.pmin_eq G hf hag hε τ' r q]

include hf hag hε in
theorem Rb_odqsuw_eq (h : TIso φ g T T') (q : Path T') :
    Rb_odqsuw ownerInfo ag' G ε' T' q = Rb_odqsuw ownerInfo ag G ε T (h.back q) := by
  unfold Rb_odqsuw
  exact h.pmax_rmax_eq hf _ _ fun τ' r =>
    h.pathSum_eq G hag _ _ (fun x s _ => h.riskZ_eq G hf hag hε τ' r x s) q

include hf hag hε in
theorem Rf_odqsuw_eq (h : TIso φ g T T') (q : Path T') :
    Rf_odqsuw ownerInfo ag' G ε' T' q = Rf_odqsuw ownerInfo ag G ε T (h.back q) :=
  h.stepMax_eq _ _ q fun s => h.rho_eq G hf hag hε q s

/-! #### Variant 6 -/

include hf hag hε in
theorem riskZ_odrsuw_Dec_eq (h : TIso φ g T T') (τ' : Profile S') (r : Res T) (p : Path T') (y : S.Y)
    (b : S'.Act (φ.f y)) :
    riskZ_odrsuw_Dec ownerInfo ag' G ε' τ' (h.resFwd r) p (φ.f y) b =
      riskZ_odrsuw_Dec ownerInfo ag G ε (φ.pull τ') r (h.back p) y (φ.actBack b) := by
  unfold riskZ_odrsuw_Dec
  exact h.lmax_cls_filter ag ag' G hf p _ _ (fun q => h.reachable_resFwd G hag τ' r q) _ _
    fun q => by rw [h.pmin_update_eq G hf hag hε τ' r q y b, h.pmin_eq G hf hag hε τ' r q]

include hf hag hε in
theorem riskZ_odrsuw_eq (h : TIso φ g T T') (τ' : Profile S') (r : Res T) (p : Path T')
    (s : Step p.subtree) :
    riskZ_odrsuw ownerInfo ag' G ε' T' τ' (h.resFwd r) p s =
      riskZ_odrsuw ownerInfo ag G ε T (φ.pull τ') r (h.back p) ((h.atPos p).stepBack s) := by
  rcases (h.atPos p).actAt_stepBack s with ⟨h1, h2⟩ | ⟨y, b, h1, h2, -⟩
  · rw [riskZ_odrsuw_eq_zero_of_actAt_none _ _ _ _ _ _ _ _ h1,
      riskZ_odrsuw_eq_zero_of_actAt_none _ _ _ _ _ _ _ _ h2]
  · rw [riskZ_odrsuw_eq_dec _ _ _ _ _ _ _ _ h1, riskZ_odrsuw_eq_dec _ _ _ _ _ _ _ _ h2]
    exact h.riskZ_odrsuw_Dec_eq G hf hag hε τ' r p y b

include hf hag hε in
theorem Rb_odrsuw_eq (h : TIso φ g T T') (q : Path T') :
    Rb_odrsuw ownerInfo ag' G ε' T' q = Rb_odrsuw ownerInfo ag G ε T (h.back q) := by
  unfold Rb_odrsuw
  exact h.pmax_rmax_eq hf _ _ fun τ' r =>
    h.pathSum_eq G hag _ _ (fun x s _ => h.riskZ_odrsuw_eq G hf hag hε τ' r x s) q

include hf hag hε in
theorem rho_odrsuw_eq (h : TIso φ g T T') (p : Path T') (s : Step p.subtree) :
    rho_odrsuw ownerInfo ag' G ε' T' p s = rho_odrsuw ownerInfo ag G ε T (h.back p) ((h.atPos p).stepBack s) := by
  unfold rho_odrsuw
  exact h.pmax_rmax_eq hf _ _ fun τ' r => h.riskZ_odrsuw_eq G hf hag hε τ' r p s

include hf hag hε in
theorem Rf_odrsuw_eq (h : TIso φ g T T') (q : Path T') :
    Rf_odrsuw ownerInfo ag' G ε' T' q = Rf_odrsuw ownerInfo ag G ε T (h.back q) :=
  h.stepMax_eq _ _ q fun s => h.rho_odrsuw_eq G hf hag hε q s

/-! #### Variant 6h -/

include hf hag hε in
theorem riskZ_odrspuw_eq (h : TIso φ g T T') (τ' : Profile S') (r : Res T) (π' : Profile S')
    (p : Path T') (s : Step p.subtree) :
    riskZ_odrspuw ownerInfo ag' G ε' T' τ' (h.resFwd r) π' p s =
      riskZ_odrspuw ownerInfo ag G ε T (φ.pull τ') r (φ.pull π') (h.back p) ((h.atPos p).stepBack s) := by
  unfold riskZ_odrspuw
  rcases (h.atPos p).actAt_stepBack s with ⟨h1, h2⟩ | ⟨y, b, h1, h2, -⟩
  · rw [h1, h2]
  · rw [h1, h2]
    show (if b = π' (φ.f y) then _ else 0) = if φ.actBack b = φ.actBack (π' (φ.f y)) then _ else 0
    refine if_congr φ.actBack_inj.symm ?_ rfl
    exact h.lmax_cls_filter ag ag' G hf p _ _
      (fun q => by rw [h.reachable_resFwd G hag τ' r q, ← h.follows_back G hag π' q]) _ _
      fun q => by rw [h.pmin_update_eq G hf hag hε τ' r q y b, h.pmin_eq G hf hag hε τ' r q]

include hf hag hε in
theorem Rb_odrspuw_eq (h : TIso φ g T T') (q : Path T') :
    Rb_odrspuw ownerInfo ag' G ε' T' q = Rb_odrspuw ownerInfo ag G ε T (h.back q) := by
  unfold Rb_odrspuw
  refine h.pmax_rmax_eq hf _ _ fun τ' r => ?_
  rw [← pmax_comp_surj (φ.pull_surj hf)]
  exact pmax_congr fun π' =>
    h.pathSum_eq G hag _ _ (fun x s _ => h.riskZ_odrspuw_eq G hf hag hε τ' r π' x s) q

end values

end TIso

/-! ### Invariance of a responsibility function under renaming -/

namespace RF


variable {R : RF K}

/-! ### Transfer to the closures and the correction -/

theorem closure_IsoInv (hR : R.IsoInv) : R.closure.IsoInv := by
  intro I O O' _ S S' φ hf g ag ag' hag T T' h hT ε _ ε' _ hε G q
  exact ⟨R.closure_Rb_eq_closure_Rb _ _ G _ _ fun H _ =>
      (hR S S' φ hf g ag ag' hag h hT ε ε' hε H q).1,
    R.closure_Rf_eq_closure_Rf _ _ G _ _ fun H _ => (hR S S' φ hf g ag ag' hag h hT ε ε' hε H q).2⟩

/-- the fictitious agents of corresponding sets of labels correspond -/
theorem agFict_compat {I : Type} [DecidableEq I] {S S' : Sig} {φ : SigHom S S'} {ag : OwnerMap S I}
    {ag' : OwnerMap S' I} (hag : ∀ y, ag' (φ.f y) = ag y) {M : Finset S.Y} {M' : Finset S'.Y}
    (hM : ∀ y, φ.f y ∈ M' ↔ y ∈ M) (y : S.Y) : agFict ag' M' (φ.f y) = agFict ag M y := by
  simp only [agFict, hM y, hag y]

/-- the information-set closure of a renaming-invariant function, given the invariance for
all corresponding fictitious groups -/
theorem labelClosure_eq_of_compat {I O O' : Type} [DecidableEq I] {S S' : Sig} {φ : SigHom S S'}
    (hf : Function.Injective φ.f) {ag : OwnerMap S I} {ag' : OwnerMap S' I}
    (hag : ∀ y, ag' (φ.f y) = ag y) {T : GTree S O K} {T' : GTree S' O' K} (ε : Event O)
    [DecidablePred ε] (ε' : Event O') [DecidablePred ε'] (G : Group I) (q : Path T')
    (q₀ : Path T)
    (hk : ∀ (M : Finset S.Y) (M' : Finset S'.Y), (∀ y, φ.f y ∈ M' ↔ y ∈ M) →
      R.Rb S' (agFict ag' M') T' ε' {none} q = R.Rb S (agFict ag M) T ε {none} q₀ ∧
        R.Rf S' (agFict ag' M') T' ε' {none} q = R.Rf S (agFict ag M) T ε {none} q₀) :
    R.labelClosure.Rb S' ag' T' ε' G q = R.labelClosure.Rb S ag T ε G q₀ ∧
      R.labelClosure.Rf S' ag' T' ε' G q = R.labelClosure.Rf S ag T ε G q₀ := by
  have hpre : ∀ M' : Finset S'.Y, ∀ y, φ.f y ∈ M' ↔ y ∈ M'.preimage φ.f hf.injOn :=
    fun M' y => Finset.mem_preimage.symm
  have himg : ∀ M : Finset S.Y, ∀ y, φ.f y ∈ M.image φ.f ↔ y ∈ M :=
    fun M y => hf.mem_finset_image
  have sub1 : ∀ M' ⊆ labelsOf ag' G, M'.preimage φ.f hf.injOn ⊆ labelsOf ag G := fun M' hM' y hy =>
    mem_labelsOf.2 ((hag y) ▸ mem_labelsOf.1 (hM' (Finset.mem_preimage.1 hy)))
  have sub2 : ∀ M ⊆ labelsOf ag G, M.image φ.f ⊆ labelsOf ag' G := fun M hM y' hy' => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
    exact mem_labelsOf.2 ((hag y).symm ▸ mem_labelsOf.1 (hM hy))
  constructor
  · apply le_antisymm
    · refine R.labelClosure_Rb_le ag' T' ε' fun M' hM' => ?_
      rw [(hk _ M' (hpre M')).1]
      exact R.le_labelClosure_Rb ag T ε (sub1 M' hM') q₀
    · refine R.labelClosure_Rb_le ag T ε fun M hM => ?_
      rw [← (hk M _ (himg M)).1]
      exact R.le_labelClosure_Rb ag' T' ε' (sub2 M hM) q
  · apply le_antisymm
    · refine R.labelClosure_Rf_le ag' T' ε' fun M' hM' => ?_
      rw [(hk _ M' (hpre M')).2]
      exact R.le_labelClosure_Rf ag T ε (sub1 M' hM') q₀
    · refine R.labelClosure_Rf_le ag T ε fun M hM => ?_
      rw [← (hk M _ (himg M)).2]
      exact R.le_labelClosure_Rf ag' T' ε' (sub2 M hM) q

theorem labelClosure_IsoInv (hR : R.IsoInv) : R.labelClosure.IsoInv := by
  intro I O O' _ S S' φ hf g ag ag' hag T T' h hT ε _ ε' _ hε G q
  exact labelClosure_eq_of_compat hf hag ε ε' G q (h.back q) fun M M' hM =>
    hR S S' φ hf g (agFict ag M) (agFict ag' M') (agFict_compat hag hM) h hT ε ε' hε {none} q

/-- the unavoidable responsibility is invariant under renaming if the backward
responsibility is -/
theorem unavoidable_eq_of_iso (R : RF K) {I O O' : Type} [DecidableEq I] {S S' : Sig}
    {φ : SigHom S S'} (hf : Function.Injective φ.f) {g : O → O'} {ag : OwnerMap S I} {ag' : OwnerMap S' I}
    (hag : ∀ y, ag' (φ.f y) = ag y) {T : GTree S O K} {T' : GTree S' O' K} (h : TIso φ g T T')
    (ε : Event O) [DecidablePred ε] (ε' : Event O') [DecidablePred ε'] (G : Group I)
    (hRb : ∀ q : Path T', R.Rb S' ag' T' ε' G q = R.Rb S ag T ε G (h.back q)) :
    R.unavoidable ag' T' ε' G = R.unavoidable ag T ε G := by
  unfold RF.unavoidable
  rw [← pmin_comp_surj (φ.pull_surj hf)]
  refine pmin_congr fun σ' => ?_
  refine lmax_eq_of_surj _ h.back (fun q _ => hRb q) (fun q hq => ?_) (fun q hq => ?_)
  · obtain ⟨h1, h2⟩ := mem_possibleOutcomes_iff.1 hq
    exact mem_possibleOutcomes ((h.atPos q).isOutcome_eq ▸ h1)
      ((h.follows_back G hag σ' q).symm ▸ h2)
  · obtain ⟨h1, h2⟩ := mem_possibleOutcomes_iff.1 hq
    obtain ⟨q', rfl⟩ := h.back_surj q
    exact ⟨q', mem_possibleOutcomes ((h.atPos q').isOutcome_eq.symm ▸ h1)
      ((h.follows_back G hag σ' q') ▸ h2), rfl⟩

theorem nurCorrect_IsoInv (hR : R.IsoInv) : R.nurCorrect.IsoInv := by
  intro I O O' _ S S' φ hf g ag ag' hag T T' h hT ε _ ε' _ hε G q
  refine ⟨?_, (hR S S' φ hf g ag ag' hag h hT ε ε' hε G q).2⟩
  rw [nurCorrect_Rb, nurCorrect_Rb, (hR S S' φ hf g ag ag' hag h hT ε ε' hε G q).1,
    R.unavoidable_eq_of_iso hf hag h ε ε' G fun q' => (hR S S' φ hf g ag ag' hag h hT ε ε' hε G q').1]

end RF

/-! ### The variants -/

theorem clbodm_IsoInv : (clbodm K).IsoInv := fun _ _ _ _ _ _ _ hag _ _ h _ _ _ _ _ hε G q =>
  ⟨h.Rb_clbodm_eq G hag hε q, rfl⟩

theorem lbods_IsoInv : (lbods K).IsoInv := fun _ _ _ hf _ _ _ hag _ _ h _ _ _ _ _ hε G q =>
  ⟨h.Rb_lbods_eq G hf hag hε q, h.Rf_lbods_eq G hf hag hε q⟩

theorem quwods_IsoInv : (quwods (ownerInfos K)).IsoInv := fun _ _ _ hf _ _ _ hag _ _ h _ _ _ _ _ hε G q =>
  ⟨h.Rb_quwods_eq G hf hag hε q, h.Rf_quwods_eq G hf hag hε q⟩

theorem odquws_IsoInv : (odquws (ownerInfos K)).IsoInv := fun _ _ _ hf _ _ _ hag _ _ h _ _ _ _ _ hε G q =>
  ⟨h.Rb_odquws_eq G hf hag hε q, h.Rf_odquws_eq G hf hag hε q⟩

theorem odquwns_IsoInv : (odquwns (ownerInfos K)).IsoInv := fun _ _ _ hf _ _ _ hag _ _ h _ _ _ _ _ hε G q =>
  ⟨h.Rb_odquwns_eq G hf hag hε q, h.Rf_odquwns_eq G hf hag hε q⟩

theorem odqsuw_IsoInv : (odqsuw (ownerInfos K)).IsoInv := fun _ _ _ hf _ _ _ hag _ _ h _ _ _ _ _ hε G q =>
  ⟨h.Rb_odqsuw_eq G hf hag hε q, h.Rf_odqsuw_eq G hf hag hε q⟩

theorem odrsuw_IsoInv : (odrsuw (ownerInfos K)).IsoInv := fun _ _ _ hf _ _ _ hag _ _ h _ _ _ _ _ hε G q =>
  ⟨h.Rb_odrsuw_eq G hf hag hε q, h.Rf_odrsuw_eq G hf hag hε q⟩

theorem odrspuw_IsoInv : (odrspuw (ownerInfos K)).IsoInv :=
  fun _ _ _ hf _ _ _ hag _ _ h _ _ _ _ _ hε G q =>
    ⟨h.Rb_odrspuw_eq G hf hag hε q, h.Rf_odrsuw_eq G hf hag hε q⟩

theorem odrsuw_g_IsoInv : (odrsuw_g (ownerInfos K)).IsoInv := RF.closure_IsoInv odrsuw_IsoInv

theorem odrsuw_i_IsoInv : (odrsuw_i K).IsoInv := RF.labelClosure_IsoInv odrsuw_IsoInv

end Responsibility

import Responsibility.Results.PContPos

/-!
# Transport of values along an embedding of ordered fields

A tree `t'` over `L` is the *image* of a tree `t` over `K` under `φ : K → L`
(`GTree.SameShape.IsMap φ h` for a shape correspondence `h : t.SameShape t'`) if the two have
the same shape and every chance probability of `t'` is the `φ`-image of the corresponding one
of `t`.  For a strictly monotone ring homomorphism `φ` (e.g. `Rat.castHom K` into any linearly
ordered field `K`, `Rat.cast_strictMono`):

* likelihoods are mapped by `φ` (`like_isMap`, `likeAt_isMap`);
* reachability is unchanged (`reachable_isMap`: `0 < φ x ↔ 0 < x`);
* the finite minima and maxima commute with `φ` (`lmax_map_mono`, `pmin_map`, …);
* hence the values of variant 6 (odrsuw) are mapped by `φ`: `Rb_odrsuw_isMap`, `Rf_odrsuw_isMap`.

So every value of variant 6 computed exactly over `ℚ` (`decide +kernel`) is a value over every
ordered field (`Rf_odrsuw_ratCast`), which lifts the rational counterexamples of variant 6 and its
closures to every `K` (`Results/PContNegK.lean`).
-/

set_option linter.unusedSectionVars false

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {S : Sig} {O : Type} {K L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L]

namespace GTree.SameShape

/-- `t'` is the image of `t` under `φ`: same shape, chance probabilities mapped by `φ` -/
def IsMap (φ : K → L) : {t : GTree S O K} → {t' : GTree S O L} → t.SameShape t' → Prop
  | _, _, .outcome _ => True
  | _, _, .decision _ h => ∀ a, (h a).IsMap φ
  | _, _, .ambiguity _ h => ∀ i, (h i).IsMap φ
  | _, _, .chance _ p p' h => (∀ i, p' i = φ (p i)) ∧ ∀ i, (h i).IsMap φ

variable {φ : K → L}

theorem IsMap.sub : ∀ {t : GTree S O K} {t' : GTree S O L} {h : t.SameShape t'}, h.IsMap φ →
    ∀ q : Path t, (h.sub q).IsMap φ
  | _, _, .outcome _, hm, .here => hm
  | _, _, .decision _ _, hm, .here => hm
  | _, _, .ambiguity _ _, hm, .here => hm
  | _, _, .chance _ _ _ _, hm, .here => hm
  | _, _, .decision _ _, hm, .cons (.dec a) q => IsMap.sub (hm a) q
  | _, _, .ambiguity _ _, hm, .cons (.amb i) q => IsMap.sub (hm i) q
  | _, _, .chance _ _ _ _, hm, .cons (.chn i) q => IsMap.sub (hm.2 i) q

end GTree.SameShape

open GTree.SameShape

section mono
variable {φ : K → L} (hφ : Monotone φ) (h0 : φ 0 = 0)
include hφ

theorem foldr_max_map {α : Type*} (f : α → K) (l : List α) (x : K) :
    φ (l.foldr (fun b m => max (f b) m) x) = l.foldr (fun b m => max (φ (f b)) m) (φ x) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.foldr_cons, hφ.map_max, ih]

theorem foldr_min_map {α : Type*} (f : α → K) (l : List α) (x : K) :
    φ (l.foldr (fun b m => min (f b) m) x) = l.foldr (fun b m => min (φ (f b)) m) (φ x) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.foldr_cons, hφ.map_min, ih]

include h0

theorem lmax_map_mono {α : Type*} (f : α → K) (l : List α) :
    lmax (fun a => φ (f a)) l = φ (lmax f l) := by
  cases l with
  | nil => exact h0.symm
  | cons a l => exact (foldr_max_map hφ f l (f a)).symm

theorem lmin_map_mono {α : Type*} (f : α → K) (l : List α) :
    lmin (fun a => φ (f a)) l = φ (lmin f l) := by
  cases l with
  | nil => exact h0.symm
  | cons a l => exact (foldr_min_map hφ f l (f a)).symm

theorem pmax_map (f : Profile S → K) : (pmax fun σ => φ (f σ)) = φ (pmax f) :=
  lmax_map_mono hφ h0 f _
theorem pmin_map (f : Profile S → K) : (pmin fun σ => φ (f σ)) = φ (pmin f) :=
  lmin_map_mono hφ h0 f _
theorem rmax_map (T : GTree S O K) (f : Res T → K) : (lmax (fun r => φ (f r)) T.allRes) = φ (rmax T f) :=
  lmax_map_mono hφ h0 f _

end mono

/-- the maximum over the resolutions of a tree of the same shape -/
theorem rmax_resFwd {t : GTree S O K} {t' : GTree S O L} (h : t.SameShape t') (F : Res t' → L) :
    rmax t' F = lmax (fun r => F (h.resFwd r)) t.allRes :=
  (lmax_eq_of_surj F h.resFwd (fun _ _ => rfl) (fun r _ => t'.mem_allRes _) fun r' _ => by
    obtain ⟨r, rfl⟩ := h.resFwd_surj r'
    exact ⟨r, t.mem_allRes r, rfl⟩).symm

section like
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
  (φ : K →+* L)

theorem like_isMap (σ τ : Profile S) :
    ∀ {t : GTree S O K} {t' : GTree S O L} (h : t.SameShape t'), h.IsMap φ → ∀ r : Res t,
      like ag G ε σ τ t' (h.resFwd r) = φ (like ag G ε σ τ t r)
  | _, _, .outcome o, _, _ => by
      show (if ε o then (1 : L) else 0) = φ (if ε o then 1 else 0)
      split_ifs <;> simp
  | _, _, .decision y h, hm, r => like_isMap σ τ (h _) (hm _) (r _)
  | _, _, .ambiguity _ h, hm, (i, r) => like_isMap σ τ (h i) (hm i) (r i)
  | _, _, .chance ι p p' h, hm, r => by
      show (ι.elems.map fun i => p' i * like ag G ε σ τ _ ((h i).resFwd (r i))).sum =
        φ (ι.elems.map fun i => p i * like ag G ε σ τ _ (r i)).sum
      rw [map_list_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply, map_mul, hm.1 i, like_isMap σ τ (h i) (hm.2 i) (r i)]

theorem likeAt_isMap (σ τ : Profile S) {T : GTree S O K} {T' : GTree S O L} (h : T.SameShape T')
    (hm : h.IsMap φ) (r : Res T) (q : Path T) :
    likeAt ag G ε σ τ T' (h.resFwd r) (h.transport q) = φ (likeAt ag G ε σ τ T r q) := by
  unfold likeAt
  rw [h.resFwd_restrict]
  exact like_isMap ag G ε φ σ τ (h.sub q) (hm.sub q) _

end like

section reach
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) {φ : K → L}

/-- reachability is unchanged by a map that preserves positivity -/
theorem reachable_isMap (hpos : ∀ x, 0 < φ x ↔ 0 < x) (τ : Profile S) :
    ∀ {t : GTree S O K} {t' : GTree S O L} (h : t.SameShape t'), h.IsMap φ → ∀ (r : Res t) (q : Path t),
      Path.reachable ag G τ (h.resFwd r) (h.transport q) = Path.reachable ag G τ r q
  | _, _, .outcome _, _, _, .here => rfl
  | _, _, .decision _ _, _, _, .here => rfl
  | _, _, .ambiguity _ _, _, _, .here => rfl
  | _, _, .chance _ _ _ _, _, _, .here => rfl
  | _, _, @GTree.SameShape.decision _ _ _ _ y _ _ h, hm, r, .cons (.dec a) q => by
      have ih := reachable_isMap hpos τ (h a) (hm a) (r a) q
      show ((decide (ag y ∈ G) || decide (τ y = a)) &&
          Path.reachable ag G τ ((h a).resFwd (r a)) ((h a).transport q)) =
        ((decide (ag y ∈ G) || decide (τ y = a)) && Path.reachable ag G τ (r a) q)
      rw [ih]
  | _, _, .ambiguity _ h, hm, (i, r), .cons (.amb j) q => by
      have ih := reachable_isMap hpos τ (h j) (hm j) (r j) q
      show (decide (i = j) && Path.reachable ag G τ ((h j).resFwd (r j)) ((h j).transport q)) =
        (decide (i = j) && Path.reachable ag G τ (r j) q)
      rw [ih]
  | _, _, @GTree.SameShape.chance _ _ _ _ ι p p' _ _ h, hm, r, .cons (.chn j) q => by
      have ih := reachable_isMap hpos τ (h j) (hm.2 j) (r j) q
      show (decide (0 < p' j) && Path.reachable ag G τ ((h j).resFwd (r j)) ((h j).transport q)) =
        (decide (0 < p j) && Path.reachable ag G τ (r j) q)
      rw [ih, hm.1 j, decide_eq_decide.2 (hpos (p j))]

end reach

theorem pos_iff_of_strictMono (φ : K →+* L) (hφ : StrictMono φ) (x : K) : 0 < φ x ↔ 0 < x := by
  rw [← map_zero φ]; exact hφ.lt_iff_lt

section transport
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] {T : GTree S O K} {T' : GTree S O L} (h : T.SameShape T')

/-- the maximum over a filtered class of `ownerInfo`, transported to a tree of the same shape -/
theorem lmax_cls_transport' (x : Path T) (P' : Path T' → Bool) (P : Path T → Bool)
    (hP : ∀ q, P' (h.transport q) = P q) (f' : Path T' → L) :
    lmax f' (((ownerInfo : InfoModel I S O L).cls T' ag G (h.transport x)).filter P') =
      lmax (fun q => f' (h.transport q)) (((ownerInfo : InfoModel I S O K).cls T ag G x).filter P) := by
  refine (lmax_eq_of_surj f' h.transport (fun _ _ => rfl) (fun q hq => ?_) (fun q' hq' => ?_)).symm
  · obtain ⟨hq, hPq⟩ := List.mem_filter.1 hq
    refine List.mem_filter.2 ⟨(mem_ownerInfo_cls_iff ag G _ _).2 ?_, (hP q).trans hPq⟩
    rcases (mem_ownerInfo_cls_iff ag G x q).1 hq with rfl | ⟨y, hx, hq⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨y, by rw [h.label_transport, hx], by rw [h.label_transport, hq]⟩
  · obtain ⟨hq', hPq'⟩ := List.mem_filter.1 hq'
    obtain ⟨q, rfl⟩ := h.transport_surj q'
    rcases (mem_ownerInfo_cls_iff ag G _ _).1 hq' with e | ⟨y, hx, hq⟩
    · refine ⟨x, List.mem_filter.2 ⟨(ownerInfo : InfoModel I S O K).self_mem T ag G x, ?_⟩, e.symm⟩
      rw [← hP x, ← e]
      exact hPq'
    · refine ⟨q, List.mem_filter.2 ⟨(mem_ownerInfo_cls_iff ag G _ _).2
        (Or.inr ⟨y, by rw [← h.label_transport, hx], by rw [← h.label_transport, hq]⟩), ?_⟩, rfl⟩
      rw [← hP q]
      exact hPq'

theorem pathSum_transport' (Δ' : (q : Path T') → Step q.subtree → L) (p : Path T) :
    pathSum ag G T' Δ' (h.transport p) =
      (p.prefixes.map fun x => if x.1.subtree.isGdec ag G then
        Δ' (h.transport x.1) ((h.sub x.1).stepFwd x.2) else 0).sum := by
  unfold pathSum
  rw [h.map_prefixes]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  rw [(h.sub x.1).isGdec_eq ag G]

variable (φ : K →+* L) (hφ : StrictMono φ) (hm : h.IsMap φ)
include hφ hm

theorem riskZ_odrsuw_isMap (τ : Profile S) (r : Res T) (x : Path T) (s : Step x.subtree) :
    riskZ_odrsuw ownerInfo ag G ε T' τ (h.resFwd r) (h.transport x) ((h.sub x).stepFwd s) =
      φ (riskZ_odrsuw ownerInfo ag G ε T τ r x s) := by
  unfold riskZ_odrsuw
  rw [(h.sub x).actAt_stepFwd s]
  rcases s.actAt with _ | ⟨y, a⟩
  · dsimp only; exact (map_zero φ).symm
  · dsimp only
    rw [lmax_cls_transport' ag G h x _ _
      (fun q => reachable_isMap ag G (pos_iff_of_strictMono φ hφ) τ h hm r q)]
    rw [← lmax_map_mono hφ.monotone (map_zero φ)]
    refine lmax_congr _ fun q _ => ?_
    simp only [likeAt_isMap ag G ε φ _ τ h hm r q, map_sub]
    rw [pmin_map hφ.monotone (map_zero φ), pmin_map hφ.monotone (map_zero φ)]

theorem Rb_odrsuw_isMap (p : Path T) :
    Rb_odrsuw ownerInfo ag G ε T' (h.transport p) = φ (Rb_odrsuw ownerInfo ag G ε T p) := by
  unfold Rb_odrsuw
  rw [← pmax_map hφ.monotone (map_zero φ)]
  refine pmax_congr fun τ => ?_
  rw [rmax_resFwd h, ← rmax_map hφ.monotone (map_zero φ)]
  refine lmax_congr _ fun r _ => ?_
  rw [pathSum_transport' ag G h]
  unfold pathSum
  rw [map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply]
  split_ifs
  · exact riskZ_odrsuw_isMap ag G ε h φ hφ hm τ r x.1 x.2
  · exact (map_zero φ).symm

theorem Rf_odrsuw_isMap (p : Path T) :
    Rf_odrsuw ownerInfo ag G ε T' (h.transport p) = φ (Rf_odrsuw ownerInfo ag G ε T p) := by
  unfold Rf_odrsuw stepMax
  rw [(h.sub p).stepAll_eq, lmax_map', ← lmax_map_mono hφ.monotone (map_zero φ)]
  refine lmax_congr _ fun s _ => ?_
  show (pmax fun τ => rmax T' fun r' => riskZ_odrsuw ownerInfo ag G ε T' τ r' (h.transport p) _) =
    φ (pmax fun τ => rmax T fun r => riskZ_odrsuw ownerInfo ag G ε T τ r p s)
  rw [← pmax_map hφ.monotone (map_zero φ)]
  refine pmax_congr fun τ => ?_
  rw [rmax_resFwd h, ← rmax_map hφ.monotone (map_zero φ)]
  exact lmax_congr _ fun r _ => riskZ_odrsuw_isMap ag G ε h φ hφ hm τ r p s

end transport

/-! ### From the rationals to every ordered field -/

section ratCast
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] {T : GTree S O ℚ} {T' : GTree S O K} (h : T.SameShape T')
  (hm : h.IsMap (Rat.castHom K))
include hm

/-- a value of variant 6 computed over `ℚ` is a value over every ordered field -/
theorem Rf_odrsuw_ratCast (p : Path T) :
    (odrsuw (ownerInfos K)).Rf S ag T' ε G (h.transport p) = ((odrsuw (ownerInfos ℚ)).Rf S ag T ε G p : K) :=
  Rf_odrsuw_isMap ag G ε h (Rat.castHom K) Rat.cast_strictMono hm p

theorem Rb_odrsuw_ratCast (p : Path T) :
    (odrsuw (ownerInfos K)).Rb S ag T' ε G (h.transport p) = ((odrsuw (ownerInfos ℚ)).Rb S ag T ε G p : K) :=
  Rb_odrsuw_isMap ag G ε h (Rat.castHom K) Rat.cast_strictMono hm p

end ratCast

end Responsibility

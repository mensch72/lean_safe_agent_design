import Responsibility.Results.ReachSim
import Responsibility.Results.IAT

set_option linter.unusedSectionVars false

/-!
# Variant 6 satisfies (IAT)

Both parts of (IAT): pulling an ambiguity node before a chance node or before a
complete-information decision node.  The scenario relation pairs a resolution `(k, r')` of the
new tree (the pulled node resolved to `k`, the `k'`-th copy resolved by `r' k'`) with the
resolutions `r` of the old tree that resolve the ambiguity node to `k` and agree with the
`k`-th copy elsewhere.  The copies `k' ≠ k` are unreachable in the new scenario, and the
branches `k' ≠ k` of the ambiguity node are unreachable in the old one, so the
reachability-restricted class maxima of variant 6 agree.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### The decision case -/

section dec
variable {ι κ : Ix} (ag : (S.addLabel (Ix.opt ι)).Y → I) (G : Group I) (ε : Event O)
  [DecidablePred ε]

/-- the scenario relation of the decision case of (IAT) -/
def IATdec.Rel : ∀ {t t' : GTree (S.addLabel (.opt ι)) O K}, IATdec ι κ t t' → Res t → Res t' → Prop
  | _, _, .pull inner other, r, (k, r') =>
      r none = (k, fun k' => r' k' none) ∧ ∀ i, r (some i) = r' k (some i)

variable {inner : κ.T → GTree (S.addLabel (.opt ι)) O K} {other : ι.T → GTree (S.addLabel (.opt ι)) O K}

/-- related scenarios have the same likelihood at the root -/
theorem IATdec.like_rel (k : κ.T)
    (r' : (k : κ.T) → Res ((.decision none fun a => Option.elim a (inner k) other :
      GTree (S.addLabel (.opt ι)) O K)))
    (r : Res ((.decision none fun a => Option.elim a (.ambiguity κ inner) other :
      GTree (S.addLabel (.opt ι)) O K)))
    (h1 : r (none : Option ι.T) = (k, fun k' => r' k' (none : Option ι.T))) (h2 : ∀ i, r (some i) = r' k (some i))
    (σ τ : Profile (S.addLabel (.opt ι))) :
    like ag G ε σ τ ((.ambiguity κ fun k => .decision none fun a => Option.elim a (inner k) other :
        GTree (S.addLabel (.opt ι)) O K)) (k, r') =
      like ag G ε σ τ ((.decision none fun a => Option.elim a (.ambiguity κ inner) other :
        GTree (S.addLabel (.opt ι)) O K)) r := by
  simp only [like]
  generalize (if ag none ∈ G then σ none else τ none) = a
  cases a with
  | none =>
    show like ag G ε σ τ (inner k) (r' k (none : Option ι.T)) =
      like ag G ε σ τ (.ambiguity κ inner) (r (none : Option ι.T))
    rw [h1]
    rfl
  | some i =>
    show like ag G ε σ τ (other i) (r' k (some i)) = like ag G ε σ τ (other i) (r (some i))
    rw [h2 i]

theorem IATdec.reachSpec :
    ReachSpec (K := K) ag G ε IATdec.bk (fun _ => True) (fun _ => True) (IATdec.Rel (ι := ι) (κ := κ)) where
  ex := by
    intro t t' l _ _ r'
    cases l with
    | pull inner other =>
      obtain ⟨k, r'⟩ := r'
      exact ⟨fun a => match a with
        | none => (k, fun k' => r' k' none)
        | some i => r' k (some i), rfl, fun _ => rfl⟩
  ex' := by
    intro t t' l _ _ r
    cases l with
    | pull inner other =>
      exact ⟨((r none).1, fun k' a => match a with
        | none => (r none).2 k'
        | some i => r (some i)), rfl, fun _ => rfl⟩
  root := by
    intro t t' l _ _ r r' hrel σ τ
    cases l with
    | pull inner other =>
      obtain ⟨k, r'⟩ := r'
      obtain ⟨h1, h2⟩ := hrel
      exact IATdec.like_rel ag G ε k r' r h1 h2 σ τ
  pos := by
    intro t t' l _ _ r r' hrel σ τ q' hq'
    cases l with
    | pull inner other =>
      obtain ⟨k, r'⟩ := r'
      obtain ⟨h1, h2⟩ := hrel
      cases q' with
      | here => exact IATdec.like_rel ag G ε k r' r h1 h2 σ τ
      | cons s q'' =>
        cases s with
        | amb k' =>
          simp only [Path.reachable, Bool.and_eq_true, decide_eq_true_eq] at hq'
          obtain ⟨rfl, hq'⟩ := hq'
          cases q'' with
          | here => exact IATdec.like_rel ag G ε k r' r h1 h2 σ τ
          | cons s q''' =>
            cases s with
            | dec a =>
              cases a with
              | none =>
                show likeAt ag G ε σ τ (inner k) (r' k (none : Option ι.T)) q''' =
                  likeAt ag G ε σ τ (.ambiguity κ inner) (r (none : Option ι.T)) (.cons (.amb k) q''')
                rw [h1]
                rfl
              | some i =>
                show likeAt ag G ε σ τ (other i) (r' k (some i)) q''' =
                  likeAt ag G ε σ τ (other i) (r (some i)) q'''
                rw [h2 i]
  reach := by
    intro t t' l _ _ r r' hrel τ q' hq'
    cases l with
    | pull inner other =>
      obtain ⟨k, r'⟩ := r'
      obtain ⟨h1, h2⟩ := hrel
      cases q' with
      | here => rfl
      | cons s q'' =>
        cases s with
        | amb k' =>
          simp only [Path.reachable, Bool.and_eq_true, decide_eq_true_eq] at hq'
          obtain ⟨rfl, hq'⟩ := hq'
          cases q'' with
          | here => rfl
          | cons s q''' =>
            cases s with
            | dec a =>
              obtain ⟨ha, hq'⟩ := (Bool.and_eq_true _ _).mp hq'
              refine (Bool.and_eq_true _ _).mpr ⟨ha, ?_⟩
              cases a with
              | none =>
                show Path.reachable ag G τ (r (none : Option ι.T)) (.cons (.amb k) q''') = true
                rw [h1]
                exact (Bool.and_eq_true _ _).mpr ⟨by simp, hq'⟩
              | some i =>
                show Path.reachable ag G τ (r (some i)) q''' = true
                rw [h2 i]
                exact hq'
  surj := by
    intro t t' l _ _ r r' hrel τ q y _ hy hq
    cases l with
    | pull inner other =>
      obtain ⟨k, r'⟩ := r'
      obtain ⟨h1, h2⟩ := hrel
      cases q with
      | here => exact ⟨.cons (.amb k) .here, rfl, hy, by simp [Path.reachable]⟩
      | cons s q₁ =>
        cases s with
        | dec a =>
          simp only [Path.reachable, Bool.and_eq_true] at hq
          cases a with
          | none =>
            cases q₁ with
            | here => exact (Option.some_ne_none y hy.symm).elim
            | cons s q₂ =>
              cases s with
              | amb k'' =>
                have h3 := hq.2
                rw [h1] at h3
                obtain ⟨hk, h3⟩ := (Bool.and_eq_true _ _).mp h3
                obtain rfl := of_decide_eq_true hk
                exact ⟨.cons (.amb k) (.cons (.dec none) q₂), rfl, hy,
                  (Bool.and_eq_true _ _).mpr ⟨by simp, (Bool.and_eq_true _ _).mpr ⟨hq.1, h3⟩⟩⟩
          | some i =>
            have h3 := hq.2
            rw [h2 i] at h3
            exact ⟨.cons (.amb k) (.cons (.dec (some i)) q₁), rfl, hy,
              (Bool.and_eq_true _ _).mpr ⟨by simp, (Bool.and_eq_true _ _).mpr ⟨hq.1, h3⟩⟩⟩

variable {T T' : GTree (S.addLabel (.opt ι)) O K}

theorem IATdec.Rb_odrsuw_eq (hT : T.WF) (h : Ctx (SigHom.id _) (IATdec ι κ) T T') (q' : Path T') :
    Rb_odrsuw ownerInfo ag G ε T' q' = Rb_odrsuw ownerInfo ag G ε T (h.back IATdec.bk q') :=
  (IATdec.reachSpec ag G ε).Rb_odrsuw_eq h hT (fun _ _ => trivial)
    (IATdec.simSpecIM (ag := ag) (G := G) (ε := ε) hT h) (fun _ _ => trivial) q'

theorem IATdec.Rf_odrsuw_eq (hT : T.WF) (h : Ctx (SigHom.id _) (IATdec ι κ) T T') (q' : Path T')
    (hd : q'.subtree.isDecision = true) :
    Rf_odrsuw ownerInfo ag G ε T' q' = Rf_odrsuw ownerInfo ag G ε T (h.back IATdec.bk q') :=
  (IATdec.reachSpec ag G ε).Rf_odrsuw_eq h hT (fun _ _ => trivial)
    (IATdec.simSpecIM (ag := ag) (G := G) (ε := ε) hT h) (fun _ _ => trivial) q' hd

end dec

/-- variant 6 satisfies the decision case of (IAT) -/
theorem odrsuw_IATdec : (odrsuw (ownerInfos K)).IATdec := by
  intro I O _ S ι κ ag T T' hT _ h ε _ G _ q'
  exact ⟨fun _ => IATdec.Rb_odrsuw_eq ag G ε hT h q', fun hd => IATdec.Rf_odrsuw_eq ag G ε hT h q' hd⟩

/-! ### The chance case -/

section chn
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

/-- the scenario relation of the chance case of (IAT) -/
def IATchn.Rel : ∀ {t t' : GTree S O K}, IATchn t t' → Res t → Res t' → Prop
  | _, _, .pull _ _ _ _ _, r, (k, r') =>
      r none = (k, fun k' => r' k' none) ∧ ∀ i, r (some i) = r' k (some i)

variable {ι κ : Ix} {p : (Ix.opt ι).T → K} {inner : κ.T → GTree S O K} {other : ι.T → GTree S O K}

theorem IATchn.like_rel (k : κ.T)
    (r' : (k : κ.T) → Res ((.chance (.opt ι) p fun j => j.elim (inner k) other : GTree S O K)))
    (r : Res ((.chance (.opt ι) p fun j => j.elim (.ambiguity κ inner) other : GTree S O K)))
    (h1 : r (none : Option ι.T) = (k, fun k' => r' k' (none : Option ι.T))) (h2 : ∀ i, r (some i) = r' k (some i))
    (σ τ : Profile S) :
    like ag G ε σ τ ((.ambiguity κ fun k => .chance (.opt ι) p fun j => j.elim (inner k) other :
        GTree S O K)) (k, r') =
      like ag G ε σ τ ((.chance (.opt ι) p fun j => j.elim (.ambiguity κ inner) other :
        GTree S O K)) r := by
  simp only [like, Ix.elems, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
  rw [h1]
  simp only [h2]
  rfl

theorem IATchn.reachSpec :
    ReachSpec (K := K) ag G ε IATchn.bk (fun _ => True) (fun _ => True) IATchn.Rel where
  ex := by
    intro t t' l _ _ r'
    cases l with
    | pull ι κ p inner other =>
      obtain ⟨k, r'⟩ := r'
      exact ⟨fun j => match j with
        | none => (k, fun k' => r' k' none)
        | some i => r' k (some i), rfl, fun _ => rfl⟩
  ex' := by
    intro t t' l _ _ r
    cases l with
    | pull ι κ p inner other =>
      exact ⟨((r none).1, fun k' j => match j with
        | none => (r none).2 k'
        | some i => r (some i)), rfl, fun _ => rfl⟩
  root := by
    intro t t' l _ _ r r' hrel σ τ
    cases l with
    | pull ι κ p inner other =>
      obtain ⟨k, r'⟩ := r'
      obtain ⟨h1, h2⟩ := hrel
      exact IATchn.like_rel ag G ε k r' r h1 h2 σ τ
  pos := by
    intro t t' l _ _ r r' hrel σ τ q' hq'
    cases l with
    | pull ι κ p inner other =>
      obtain ⟨k, r'⟩ := r'
      obtain ⟨h1, h2⟩ := hrel
      cases q' with
      | here => exact IATchn.like_rel ag G ε k r' r h1 h2 σ τ
      | cons s q'' =>
        cases s with
        | amb k' =>
          simp only [Path.reachable, Bool.and_eq_true, decide_eq_true_eq] at hq'
          obtain ⟨rfl, hq'⟩ := hq'
          cases q'' with
          | here => exact IATchn.like_rel ag G ε k r' r h1 h2 σ τ
          | cons s q''' =>
            cases s with
            | chn j =>
              cases j with
              | none =>
                show likeAt ag G ε σ τ (inner k) (r' k (none : Option ι.T)) q''' =
                  likeAt ag G ε σ τ (.ambiguity κ inner) (r (none : Option ι.T)) (.cons (.amb k) q''')
                rw [h1]
                rfl
              | some i =>
                show likeAt ag G ε σ τ (other i) (r' k (some i)) q''' =
                  likeAt ag G ε σ τ (other i) (r (some i)) q'''
                rw [h2 i]
  reach := by
    intro t t' l _ _ r r' hrel τ q' hq'
    cases l with
    | pull ι κ p inner other =>
      obtain ⟨k, r'⟩ := r'
      obtain ⟨h1, h2⟩ := hrel
      cases q' with
      | here => rfl
      | cons s q'' =>
        cases s with
        | amb k' =>
          simp only [Path.reachable, Bool.and_eq_true, decide_eq_true_eq] at hq'
          obtain ⟨rfl, hq'⟩ := hq'
          cases q'' with
          | here => rfl
          | cons s q''' =>
            cases s with
            | chn j =>
              obtain ⟨ha, hq'⟩ := (Bool.and_eq_true _ _).mp hq'
              cases j with
              | none =>
                refine (Bool.and_eq_true _ _).mpr ⟨ha, ?_⟩
                show Path.reachable ag G τ (r (none : Option ι.T)) (.cons (.amb k) q''') = true
                rw [h1]
                exact (Bool.and_eq_true _ _).mpr ⟨by simp, hq'⟩
              | some i =>
                refine (Bool.and_eq_true _ _).mpr ⟨ha, ?_⟩
                show Path.reachable ag G τ (r (some i)) q''' = true
                rw [h2 i]
                exact hq'
  surj := by
    intro t t' l _ _ r r' hrel τ q y _ hy hq
    cases l with
    | pull ι κ p inner other =>
      obtain ⟨k, r'⟩ := r'
      obtain ⟨h1, h2⟩ := hrel
      cases q with
      | here => simp [GTree.label?] at hy
      | cons s q₁ =>
        cases s with
        | chn j =>
          simp only [Path.reachable, Bool.and_eq_true] at hq
          cases j with
          | none =>
            cases q₁ with
            | here => exact (Option.some_ne_none y hy.symm).elim
            | cons s q₂ =>
              cases s with
              | amb k'' =>
                have h3 := hq.2
                rw [h1] at h3
                obtain ⟨hk, h3⟩ := (Bool.and_eq_true _ _).mp h3
                obtain rfl := of_decide_eq_true hk
                exact ⟨.cons (.amb k) (.cons (.chn none) q₂), rfl, hy,
                  (Bool.and_eq_true _ _).mpr ⟨by simp, (Bool.and_eq_true _ _).mpr ⟨hq.1, h3⟩⟩⟩
          | some i =>
            have h3 := hq.2
            rw [h2 i] at h3
            exact ⟨.cons (.amb k) (.cons (.chn (some i)) q₁), rfl, hy,
              (Bool.and_eq_true _ _).mpr ⟨by simp, (Bool.and_eq_true _ _).mpr ⟨hq.1, h3⟩⟩⟩

end chn

/-- variant 6 satisfies the chance case of (IAT) -/
theorem odrsuw_IATchn : (odrsuw (ownerInfos K)).IATchn := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpecIM IATchn.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (fun _ h => h) (IATchn.localSpec ag G ε (Occ · T')).toLocalSpecIM
  exact ⟨fun _ => (IATchn.reachSpec ag G ε).Rb_odrsuw_eq h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q',
    fun hd => (IATchn.reachSpec ag G ε).Rf_odrsuw_eq h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q' hd⟩

/-- variant 6 satisfies (IAT) -/
theorem odrsuw_IAT : (odrsuw (ownerInfos K)).IAT := ⟨odrsuw_IATchn, odrsuw_IATdec⟩

end Responsibility

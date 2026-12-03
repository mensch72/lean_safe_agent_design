import Responsibility.Results.IND
import Responsibility.Results.Family
import Responsibility.Results.GlobalSim

set_option linter.unusedSectionVars false

/-!
# Variant 5 satisfies (IND)

The scenario maximum of `R_b^5` is taken outside the path sum, so the proof needs one
scenario correspondence for the whole tree (`Results/GlobalSim.lean`): a resolution of the
merged tree is transported to the original tree and back, and the profiles are transported
by `IND.Φ`/`IND.Ψ`.  With the likelihoods agreeing at all positions in corresponding
scenarios, the per-scenario risk terms of corresponding path prefixes agree (the classes
of the paper's information model correspond under the back map), and the two terms of the
merged nodes add up: in the scenario `(τ, r)` and under complete information at the two
nodes, the outer term is `ω(w) − ω(v)` and the inner one `ω_c(w) − ω(w)`, where
`ω_none(v) = ω(w)` because committing to "go to `w`" at `v` leaves the best achievable
likelihood of `w`; the sum `ω_c(w) − ω(v)` is the term of the merged node.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Helpers -/

section helpers
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

theorem likeAt_snoc (σ τ : Profile S) :
    ∀ {t : GTree S O K} (p : Path t) (r : Res t) (s : Step p.subtree),
      likeAt ag G ε σ τ t r (p.snoc s) = like ag G ε σ τ s.target ((r.restrict p).step s)
  | _, .here, r, s => by cases s <;> rfl
  | .decision _ _, .cons (.dec a) p, r, s => likeAt_snoc σ τ p (r a) s
  | .ambiguity _ _, .cons (.amb i) p, (_, r), s => likeAt_snoc σ τ p (r i) s
  | .chance _ _ _, .cons (.chn i) p, r, s => likeAt_snoc σ τ p (r i) s

/-- at a decision node of the group, the likelihood under a profile choosing the action of
the step `s` is the likelihood of the target of `s` -/
theorem like_step_of_actAt_mem {t : GTree S O K} (s : Step t) {z : S.Y} {a : S.Act z}
    (hs : s.actAt = some ⟨z, a⟩) (hG : ag z ∈ G) (ρ : Res t) {σ τ : Profile S} (hσ : σ z = a) :
    like ag G ε σ τ t ρ = like ag G ε σ τ s.target (ρ.step s) := by
  cases s with
  | dec a' =>
    simp only [Step.actAt, Option.some.injEq, Sigma.mk.injEq] at hs
    obtain ⟨rfl, ha⟩ := hs
    have ha' := eq_of_heq ha
    subst ha'
    simp only [like]
    rw [if_pos hG, hσ]
    rfl
  | amb _ => cases hs
  | chn _ => cases hs

end helpers

/-! ### The local transports of (IND) -/

section localstep
variable {y' : S.Y} {ι : Ix}

/-- resolutions of the tree before merging, transported to the merged tree -/
def IND.fwd : {t : GTree (S.addLabel (.opt ι)) O K} →
    {t' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K} →
    IND y' ι t t' → Res t → Res t'
  | _, _, .merge _ _, r => fun j => match j with
      | .inl c => (r none c).relabelA
      | .inr i => (r (some i)).relabelA

/-- resolutions of the merged tree, transported back -/
def IND.bkRes : {t : GTree (S.addLabel (.opt ι)) O K} →
    {t' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K} →
    IND y' ι t t' → Res t' → Res t
  | _, _, .merge _ _, r' => fun a => match a with
      | none => fun c => (r' (.inl c)).relabelBackA
      | some i => (r' (.inr i)).relabelBackA

/-- the two transports as a `ResTrans` -/
def IND.R : ResTrans (@IND S O K y' ι) := ⟨IND.fwd, IND.bkRes⟩

variable {child' : S.Act y' → GTree (S.addLabel (Ix.opt ι)) O K}
  {other : ι.T → GTree (S.addLabel (Ix.opt ι)) O K}
variable (ag : Option S.Y → I) (G : Group I) (ε : Event O) [DecidablePred ε]

theorem IND.like_fwd (hy : ag none = ag (some y')) (hF : IND.Fresh y' ι child' other)
    (r : Res (IND.T₀ child' other))
    (σ' τ' : Profile ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι))) :
    like (IND.ag' ag) G ε σ' τ' (IND.T₁ child' other) (IND.fwd (.merge child' other) r) =
      like ag G ε (IND.Φ y' ι σ') (IND.Φ y' ι τ') (IND.T₀ child' other) r := by
  simp only [like]
  by_cases hG' : IND.ag' ag none ∈ G
  · have hG : ag none ∈ G := hG'
    rw [if_pos hG', if_pos hG, IND.Φ_none]
    cases hj : σ' none with
    | inl c =>
      simp only [Sum.elim_inl, Option.elim, like, IND.fwd]
      rw [← hy, if_pos hG, IND.Φ_inner, hj]
      simp only [Sum.elim_inl]
      rw [like_relabelA ag (IND.ag' ag) G ε (fun _ => rfl) σ' τ' (child' c) (r none c)]
      exact like_congr_labels ag G ε (child' c)
        (fun z hz => ⟨((IND.hΦ hF).1 c σ' z hz).symm, ((IND.hΦ hF).1 c τ' z hz).symm⟩) _
    | inr i =>
      simp only [Sum.elim_inr, Option.elim, IND.fwd]
      rw [like_relabelA ag (IND.ag' ag) G ε (fun _ => rfl) σ' τ' (other i) (r (some i))]
      exact like_congr_labels ag G ε (other i)
        (fun z hz => ⟨((IND.hΦ hF).2 i σ' z hz).symm, ((IND.hΦ hF).2 i τ' z hz).symm⟩) _
  · have hG : ag none ∉ G := hG'
    rw [if_neg hG', if_neg hG, IND.Φ_none]
    cases hj : τ' none with
    | inl c =>
      simp only [Sum.elim_inl, Option.elim, like, IND.fwd]
      rw [← hy, if_neg hG, IND.Φ_inner, hj]
      simp only [Sum.elim_inl]
      rw [like_relabelA ag (IND.ag' ag) G ε (fun _ => rfl) σ' τ' (child' c) (r none c)]
      exact like_congr_labels ag G ε (child' c)
        (fun z hz => ⟨((IND.hΦ hF).1 c σ' z hz).symm, ((IND.hΦ hF).1 c τ' z hz).symm⟩) _
    | inr i =>
      simp only [Sum.elim_inr, Option.elim, IND.fwd]
      rw [like_relabelA ag (IND.ag' ag) G ε (fun _ => rfl) σ' τ' (other i) (r (some i))]
      exact like_congr_labels ag G ε (other i)
        (fun z hz => ⟨((IND.hΦ hF).2 i σ' z hz).symm, ((IND.hΦ hF).2 i τ' z hz).symm⟩) _

theorem IND.like_bk (hy : ag none = ag (some y')) (hF : IND.Fresh y' ι child' other)
    (r' : Res (IND.T₁ child' other))
    (σ' τ' : Profile ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι))) :
    like (IND.ag' ag) G ε σ' τ' (IND.T₁ child' other) r' =
      like ag G ε (IND.Φ y' ι σ') (IND.Φ y' ι τ') (IND.T₀ child' other)
        (IND.bkRes (.merge child' other) r') := by
  simp only [like]
  by_cases hG' : IND.ag' ag none ∈ G
  · have hG : ag none ∈ G := hG'
    rw [if_pos hG', if_pos hG, IND.Φ_none]
    cases hj : σ' none with
    | inl c =>
      simp only [Sum.elim_inl, Option.elim, like, IND.bkRes]
      rw [← hy, if_pos hG, IND.Φ_inner, hj]
      simp only [Sum.elim_inl]
      rw [like_relabelBackA ag (IND.ag' ag) G ε (fun _ => rfl) σ' τ' (child' c) (r' (.inl c))]
      exact like_congr_labels ag G ε (child' c)
        (fun z hz => ⟨((IND.hΦ hF).1 c σ' z hz).symm, ((IND.hΦ hF).1 c τ' z hz).symm⟩) _
    | inr i =>
      simp only [Sum.elim_inr, Option.elim, IND.bkRes]
      rw [like_relabelBackA ag (IND.ag' ag) G ε (fun _ => rfl) σ' τ' (other i) (r' (.inr i))]
      exact like_congr_labels ag G ε (other i)
        (fun z hz => ⟨((IND.hΦ hF).2 i σ' z hz).symm, ((IND.hΦ hF).2 i τ' z hz).symm⟩) _
  · have hG : ag none ∉ G := hG'
    rw [if_neg hG', if_neg hG, IND.Φ_none]
    cases hj : τ' none with
    | inl c =>
      simp only [Sum.elim_inl, Option.elim, like, IND.bkRes]
      rw [← hy, if_neg hG, IND.Φ_inner, hj]
      simp only [Sum.elim_inl]
      rw [like_relabelBackA ag (IND.ag' ag) G ε (fun _ => rfl) σ' τ' (child' c) (r' (.inl c))]
      exact like_congr_labels ag G ε (child' c)
        (fun z hz => ⟨((IND.hΦ hF).1 c σ' z hz).symm, ((IND.hΦ hF).1 c τ' z hz).symm⟩) _
    | inr i =>
      simp only [Sum.elim_inr, Option.elim, IND.bkRes]
      rw [like_relabelBackA ag (IND.ag' ag) G ε (fun _ => rfl) σ' τ' (other i) (r' (.inr i))]
      exact like_congr_labels ag G ε (other i)
        (fun z hz => ⟨((IND.hΦ hF).2 i σ' z hz).symm, ((IND.hΦ hF).2 i τ' z hz).symm⟩) _

theorem IND.likeAt_fwd (hy : ag none = ag (some y')) (hF : IND.Fresh y' ι child' other)
    (r : Res (IND.T₀ child' other))
    (σ' τ' : Profile ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι))) :
    ∀ q' : Path (IND.T₁ child' other),
      likeAt (IND.ag' ag) G ε σ' τ' (IND.T₁ child' other) (IND.fwd (.merge child' other) r) q' =
        likeAt ag G ε (IND.Φ y' ι σ') (IND.Φ y' ι τ') (IND.T₀ child' other) r
          (IND.bk (.merge child' other) q')
  | .here => IND.like_fwd ag G ε hy hF r σ' τ'
  | .cons (.dec (.inl c)) q => by
      show likeAt (IND.ag' ag) G ε σ' τ' ((child' c).relabel (IND.φ y' ι)) (r none c).relabelA q =
        likeAt ag G ε (IND.Φ y' ι σ') (IND.Φ y' ι τ') (child' c) (r none c)
          (q.relabelBack (IND.φ y' ι))
      exact (likeAt_relabelA ag (IND.ag' ag) G ε (fun _ => rfl) σ' τ' (t := child' c) (r none c) q).trans
        (likeAt_congr_labels ag G ε (child' c)
          (fun z hz => ⟨((IND.hΦ hF).1 c σ' z hz).symm, ((IND.hΦ hF).1 c τ' z hz).symm⟩) _ _)
  | .cons (.dec (.inr i)) q => by
      show likeAt (IND.ag' ag) G ε σ' τ' ((other i).relabel (IND.φ y' ι)) (r (some i)).relabelA q =
        likeAt ag G ε (IND.Φ y' ι σ') (IND.Φ y' ι τ') (other i) (r (some i))
          (q.relabelBack (IND.φ y' ι))
      exact (likeAt_relabelA ag (IND.ag' ag) G ε (fun _ => rfl) σ' τ' (t := other i) (r (some i)) q).trans
        (likeAt_congr_labels ag G ε (other i)
          (fun z hz => ⟨((IND.hΦ hF).2 i σ' z hz).symm, ((IND.hΦ hF).2 i τ' z hz).symm⟩) _ _)

theorem IND.likeAt_bk (hy : ag none = ag (some y')) (hF : IND.Fresh y' ι child' other)
    (r' : Res (IND.T₁ child' other))
    (σ' τ' : Profile ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι))) :
    ∀ q' : Path (IND.T₁ child' other),
      likeAt (IND.ag' ag) G ε σ' τ' (IND.T₁ child' other) r' q' =
        likeAt ag G ε (IND.Φ y' ι σ') (IND.Φ y' ι τ') (IND.T₀ child' other)
          (IND.bkRes (.merge child' other) r') (IND.bk (.merge child' other) q')
  | .here => IND.like_bk ag G ε hy hF r' σ' τ'
  | .cons (.dec (.inl c)) q => by
      show likeAt (IND.ag' ag) G ε σ' τ' ((child' c).relabel (IND.φ y' ι)) (r' (.inl c)) q =
        likeAt ag G ε (IND.Φ y' ι σ') (IND.Φ y' ι τ') (child' c) (r' (.inl c)).relabelBackA
          (q.relabelBack (IND.φ y' ι))
      exact (likeAt_relabelBackA ag (IND.ag' ag) G ε (fun _ => rfl) σ' τ' (t := child' c) (r' (.inl c)) q).trans
        (likeAt_congr_labels ag G ε (child' c)
          (fun z hz => ⟨((IND.hΦ hF).1 c σ' z hz).symm, ((IND.hΦ hF).1 c τ' z hz).symm⟩) _ _)
  | .cons (.dec (.inr i)) q => by
      show likeAt (IND.ag' ag) G ε σ' τ' ((other i).relabel (IND.φ y' ι)) (r' (.inr i)) q =
        likeAt ag G ε (IND.Φ y' ι σ') (IND.Φ y' ι τ') (other i) (r' (.inr i)).relabelBackA
          (q.relabelBack (IND.φ y' ι))
      exact (likeAt_relabelBackA ag (IND.ag' ag) G ε (fun _ => rfl) σ' τ' (t := other i) (r' (.inr i)) q).trans
        (likeAt_congr_labels ag G ε (other i)
          (fun z hz => ⟨((IND.hΦ hF).2 i σ' z hz).symm, ((IND.hΦ hF).2 i τ' z hz).symm⟩) _ _)

/-- the label `none` does not occur in the inner node's subtree -/
theorem IND.Fresh.not_occ_none_inner (hF : IND.Fresh y' ι child' other) :
    ¬ Occ (none : (S.addLabel (.opt ι)).Y)
      (GTree.decision (S := S.addLabel (.opt ι)) (O := O) (some y') child') := by
  rintro ⟨q, hq⟩
  cases q with
  | here => simp [GTree.label?] at hq
  | cons s q' =>
    cases s with
    | dec c => exact (hF.1 c none ⟨q', hq⟩).1 rfl

end localstep

/-! ### The transports along a derivation -/

section derivation
variable {y' : S.Y} {ι : Ix} (ag : Option S.Y → I) (G : Group I) (ε : Event O) [DecidablePred ε]
variable {T : GTree (S.addLabel (Ix.opt ι)) O K}
  {T' : GTree ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι)) O K}

theorem IND.likeAt_resFwd (h : Ctx (IND.φ y' ι) (IND y' ι) T T') (hT : T.WF)
    (hy : ag none = ag (some y')) (hc1 : T.countLabel none = 1) (hc2 : T.countLabel (some y') = 1)
    (hc4 : T'.countLabel (some none) = 0) (hc5 : T'.countLabel (some (some y')) = 0)
    (r : Res T) (σ' τ' : Profile ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι)))
    (q' : Path T') :
    likeAt (IND.ag' ag) G ε σ' τ' T' (h.resFwd IND.R r) q' =
      likeAt ag G ε (IND.Φ y' ι σ') (IND.Φ y' ι τ') T r (h.back IND.bk q') := by
  have fresh' : ∀ z, Occ (some z) T' → z ≠ none ∧ z ≠ some y' := fun z hz =>
    ⟨fun e => (occ_iff_countLabel_ne_zero _ _).1 (e ▸ hz) hc4,
     fun e => (occ_iff_countLabel_ne_zero _ _).1 (e ▸ hz) hc5⟩
  have hU : UniqM (IND.M y' ι) T := UniqM.of_countLabel fun z hz => by
    rcases hz with rfl | rfl
    · exact hc1.le
    · exact hc2.le
  have hΦocc : ∀ σ' z, Occ (some z) T' → IND.Φ y' ι σ' z = σ' (some z) := fun σ' z hz =>
    IND.Φ_of_ne σ' (fresh' z hz).1 (fresh' z hz).2
  exact Ctx.likeAt_resFwd ag (IND.ag' ag) G ε IND.bk IND.R (IND.M y' ι) (IND.hag ag) h hΦocc
    (fun l _ _ hU₀ r σ' τ' => by
      cases l with
      | merge child' other => exact IND.like_fwd ag G ε hy (IND.fresh_of_uniq hU₀) r σ' τ')
    (fun l _ _ hU₀ r σ' τ' q' => by
      cases l with
      | merge child' other => exact IND.likeAt_fwd ag G ε hy (IND.fresh_of_uniq hU₀) r σ' τ' q')
    hT hU r σ' τ' q'

theorem IND.likeAt_resBk (h : Ctx (IND.φ y' ι) (IND y' ι) T T') (hT : T.WF)
    (hy : ag none = ag (some y')) (hc1 : T.countLabel none = 1) (hc2 : T.countLabel (some y') = 1)
    (hc4 : T'.countLabel (some none) = 0) (hc5 : T'.countLabel (some (some y')) = 0)
    (r' : Res T') (σ' τ' : Profile ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι)))
    (q' : Path T') :
    likeAt (IND.ag' ag) G ε σ' τ' T' r' q' =
      likeAt ag G ε (IND.Φ y' ι σ') (IND.Φ y' ι τ') T (h.resBk IND.R r') (h.back IND.bk q') := by
  have fresh' : ∀ z, Occ (some z) T' → z ≠ none ∧ z ≠ some y' := fun z hz =>
    ⟨fun e => (occ_iff_countLabel_ne_zero _ _).1 (e ▸ hz) hc4,
     fun e => (occ_iff_countLabel_ne_zero _ _).1 (e ▸ hz) hc5⟩
  have hU : UniqM (IND.M y' ι) T := UniqM.of_countLabel fun z hz => by
    rcases hz with rfl | rfl
    · exact hc1.le
    · exact hc2.le
  have hΦocc : ∀ σ' z, Occ (some z) T' → IND.Φ y' ι σ' z = σ' (some z) := fun σ' z hz =>
    IND.Φ_of_ne σ' (fresh' z hz).1 (fresh' z hz).2
  exact Ctx.likeAt_resBk ag (IND.ag' ag) G ε IND.bk IND.R (IND.M y' ι) (IND.hag ag) h hΦocc
    (fun l _ _ hU₀ r' σ' τ' => by
      cases l with
      | merge child' other => exact IND.like_bk ag G ε hy (IND.fresh_of_uniq hU₀) r' σ' τ')
    (fun l _ _ hU₀ r' σ' τ' q' => by
      cases l with
      | merge child' other => exact IND.likeAt_bk ag G ε hy (IND.fresh_of_uniq hU₀) r' σ' τ' q')
    hT hU r' σ' τ' q'

end derivation

/-! ### The per-scenario risk terms of corresponding prefixes -/

section facts
variable {y' : S.Y} {ι : Ix} {ag : Option S.Y → I} {G : Group I} {ε : Event O} [DecidablePred ε]
variable {T : GTree (S.addLabel (Ix.opt ι)) O K}
  {T' : GTree ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι)) O K}
  {h : Ctx (IND.φ y' ι) (IND y' ι) T T'}

/-- class maxima of position functions that correspond under the back map -/
theorem IND.Facts.cmax_eq (F : IND.Facts ag G ε h) (q' : Path T') {z : (S.addLabel (Ix.opt ι)).Y}
    (hq' : q'.subtree.label? = some (some z)) {f : Path T → K} {f' : Path T' → K}
    (hf : ∀ q'' ∈ (ownerInfo : InfoModel I _ O K).cls T' (IND.ag' ag) G q',
      f' q'' = f (h.back IND.bk q'')) :
    cmax ownerInfo (IND.ag' ag) G T' q' f' = cmax ownerInfo ag G T (h.back IND.bk q') f := by
  have hz := F.fresh' z ⟨q', hq'⟩
  have hb := F.lab q' z hq'
  unfold cmax
  apply le_antisymm
  · refine lmax_le f' (List.ne_nil_of_mem ((ownerInfo : InfoModel I _ O K).self_mem T' (IND.ag' ag) G q'))
      fun q'' hq'' => ?_
    rw [hf q'' hq'']
    exact le_lmax f ((ownerInfo_mem_cls ag G hb _).2
      (F.lab q'' z ((ownerInfo_mem_cls (IND.ag' ag) G hq' q'').1 hq'')))
  · refine lmax_le f (List.ne_nil_of_mem ((ownerInfo : InfoModel I _ O K).self_mem T ag G _))
      fun q hq => ?_
    obtain ⟨q'', hq''b, hq''l⟩ := F.surj q z hz ((ownerInfo_mem_cls ag G hb q).1 hq)
    have hm : q'' ∈ (ownerInfo : InfoModel I _ O K).cls T' (IND.ag' ag) G q' :=
      (ownerInfo_mem_cls (IND.ag' ag) G hq' q'').2 hq''l
    rw [← hq''b, ← hf q'' hm]
    exact le_lmax f' hm

variable {τ' : Profile ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι))}
  {τ : Profile (S.addLabel (Ix.opt ι))} {r' : Res T'} {r : Res T}

/-- the term of an ordinary step (one-to-one correspondence), given that the scenarios
correspond at all positions -/
theorem IND.Facts.term_eq (F : IND.Facts ag G ε h)
    (H : ∀ σ' q'', likeAt (IND.ag' ag) G ε σ' τ' T' r' q'' =
      likeAt ag G ε (IND.Φ y' ι σ') τ T r (h.back IND.bk q''))
    (q' : Path T') {z : (S.addLabel (Ix.opt ι)).Y} (hq' : q'.subtree.label? = some (some z))
    (a : (S.addLabel (Ix.opt ι)).Act z) :
    (cmax ownerInfo (IND.ag' ag) G T' q' fun q'' =>
        (pmin fun σ' => likeAt (IND.ag' ag) G ε (Function.update σ' (some z) a) τ' T' r' q'') -
          (pmin fun σ' => likeAt (IND.ag' ag) G ε σ' τ' T' r' q'')) =
      cmax ownerInfo ag G T (h.back IND.bk q') fun q =>
        (pmin fun σ => likeAt ag G ε (Function.update σ z a) τ T r q) -
          (pmin fun σ => likeAt ag G ε σ τ T r q) := by
  have hz := F.fresh' z ⟨q', hq'⟩
  refine F.cmax_eq q' hq' fun q'' _ => ?_
  congr 1
  · rw [← pmin_comp_surj (IND.Φ_surj (y' := y') (ι := ι))
      (fun σ => likeAt ag G ε (Function.update σ z a) τ T r (h.back IND.bk q''))]
    exact pmin_congr fun σ' => by rw [H, IND.Φ_update σ' hz.1 hz.2 a]
  · rw [← pmin_comp_surj (IND.Φ_surj (y' := y') (ι := ι))
      (fun σ => likeAt ag G ε σ τ T r (h.back IND.bk q''))]
    exact pmin_congr fun σ' => H σ' q''

set_option maxHeartbeats 800000 in
/-- the term of the step `some i` at the outer node, matched with `inr i` at the merged node -/
theorem IND.Facts.term_inr (F : IND.Facts ag G ε h) (hU : UniqM (IND.M y' ι) T)
    (hU' : UniqM (fun w => w = none) T')
    (H : ∀ σ' q'', likeAt (IND.ag' ag) G ε σ' τ' T' r' q'' =
      likeAt ag G ε (IND.Φ y' ι σ') τ T r (h.back IND.bk q''))
    {x1' : Path T'} {x2' : Step x1'.subtree} {x2 : Step (h.back IND.bk x1').subtree}
    {child' : S.Act y' → GTree (S.addLabel (Ix.opt ι)) O K}
    {other : ι.T → GTree (S.addLabel (Ix.opt ι)) O K} {i : ι.T} (hF : IND.Fresh y' ι child' other)
    (h4 : (h.back IND.bk x1').subtree = IND.T₀ child' other) (h5 : x1'.subtree = IND.T₁ child' other)
    (h6 : x2.actAt = some ⟨none, some i⟩) (h7 : x2'.actAt = some ⟨none, Sum.inr i⟩)
    (h8 : x2.target = other i) (hG : ag none ∈ G) :
    riskZ ownerInfo ag G ε T τ r (h.back IND.bk x1') x2 =
      riskZ ownerInfo (IND.ag' ag) G ε T' τ' r' x1' x2' := by
  have hs1 : ∀ q ∈ (ownerInfo : InfoModel I _ O K).cls T ag G (h.back IND.bk x1'),
      q = h.back IND.bk x1' :=
    ownerInfo_cls_singleton ag G hU (by simp [h4, GTree.label?]) (Or.inl rfl)
  have hs1' : ∀ q ∈ (ownerInfo : InfoModel I _ O K).cls T' (IND.ag' ag) G x1', q = x1' :=
    ownerInfo_cls_singleton (IND.ag' ag) G hU' (by simp [h5, GTree.label?]) rfl
  have hocc : ∀ z, Occ z x2.target → z ≠ none ∧ z ≠ some y' := fun z hz =>
    hF.2 i z (by rw [← h8]; exact hz)
  unfold riskZ
  rw [h6, h7]
  simp only
  rw [cmax_singleton ag G ownerInfo hs1, cmax_singleton (IND.ag' ag) G ownerInfo hs1']
  have hB : (pmin fun σ' => likeAt (IND.ag' ag) G ε σ' τ' T' r' x1') =
      pmin fun σ => likeAt ag G ε σ τ T r (h.back IND.bk x1') := by
    rw [← pmin_comp_surj (IND.Φ_surj (y' := y') (ι := ι))
      (fun σ => likeAt ag G ε σ τ T r (h.back IND.bk x1'))]
    exact pmin_congr fun σ' => H σ' x1'
  rw [hB]
  congr 1
  have e1 : ∀ ρ : Profile (S.addLabel (Ix.opt ι)), ρ none = some i →
      likeAt ag G ε ρ τ T r (h.back IND.bk x1') =
        like ag G ε ρ τ x2.target ((r.restrict (h.back IND.bk x1')).step x2) :=
    fun ρ hρ => like_step_of_actAt_mem (S := S.addLabel (Ix.opt ι)) ag G ε x2 h6 hG _ hρ
  calc (pmin fun σ => likeAt ag G ε (Function.update σ none (some i)) τ T r (h.back IND.bk x1'))
      = pmin fun σ => like ag G ε σ τ x2.target ((r.restrict (h.back IND.bk x1')).step x2) :=
        pmin_congr fun σ => by
          rw [e1 _ (Function.update_self _ _ _)]
          exact like_congr_labels ag G ε (σ := Function.update σ none (some i)) (σ' := σ)
            (τ := τ) (τ' := τ) x2.target
            (fun z hz => ⟨Function.update_of_ne (hocc z hz).1 _ _, rfl⟩) _
    _ = pmin fun σ' => like ag G ε (IND.Φ y' ι σ') τ x2.target
          ((r.restrict (h.back IND.bk x1')).step x2) :=
        (pmin_comp_surj (IND.Φ_surj (y' := y') (ι := ι))
          (fun σ => like ag G ε σ τ x2.target ((r.restrict (h.back IND.bk x1')).step x2))).symm
    _ = pmin fun σ' => likeAt (IND.ag' ag) G ε (Function.update σ' none (Sum.inr i)) τ' T' r' x1' :=
        pmin_congr fun σ' => by
          rw [H, e1 _ (by rw [IND.Φ_none, Function.update_self]; rfl)]
          exact like_congr_labels ag G ε (σ := IND.Φ y' ι σ')
            (σ' := IND.Φ y' ι (Function.update σ' none (Sum.inr i))) (τ := τ) (τ' := τ) x2.target
            (fun z hz => ⟨by
              rw [IND.Φ_of_ne _ (hocc z hz).1 (hocc z hz).2, IND.Φ_of_ne _ (hocc z hz).1 (hocc z hz).2,
                Function.update_of_ne (by simp)], rfl⟩) _

/-- the terms of the steps `none` at the outer node and `c` at the inner node add up to the
term of the step `inl c` at the merged node -/
theorem IND.Facts.term_merge (F : IND.Facts ag G ε h) (hU : UniqM (IND.M y' ι) T)
    (hU' : UniqM (fun w => w = none) T') (hy : ag none = ag (some y'))
    (H : ∀ σ' q'', likeAt (IND.ag' ag) G ε σ' τ' T' r' q'' =
      likeAt ag G ε (IND.Φ y' ι σ') τ T r (h.back IND.bk q''))
    {x1' : Path T'} {x2' : Step x1'.subtree} {x2 : Step (h.back IND.bk x1').subtree}
    {x4 : Step ((h.back IND.bk x1').snoc x2).subtree}
    {child' : S.Act y' → GTree (S.addLabel (Ix.opt ι)) O K}
    {other : ι.T → GTree (S.addLabel (Ix.opt ι)) O K} {c : S.Act y'} (hF : IND.Fresh y' ι child' other)
    (h3 : (h.back IND.bk x1').subtree = IND.T₀ child' other) (h4 : x1'.subtree = IND.T₁ child' other)
    (h5 : x2.actAt = some ⟨none, none⟩) (h6 : x4.actAt = some ⟨some y', c⟩)
    (h7 : x2'.actAt = some ⟨none, Sum.inl c⟩) (h8 : x2.target = .decision (some y') child')
    (h9 : x4.target = child' c) (hG : ag none ∈ G) :
    riskZ ownerInfo ag G ε T τ r (h.back IND.bk x1') x2 +
        riskZ ownerInfo ag G ε T τ r ((h.back IND.bk x1').snoc x2) x4 =
      riskZ ownerInfo (IND.ag' ag) G ε T' τ' r' x1' x2' := by
  have hG' : ag (some y') ∈ G := hy ▸ hG
  have hs1 : ∀ q ∈ (ownerInfo : InfoModel I _ O K).cls T ag G (h.back IND.bk x1'),
      q = h.back IND.bk x1' :=
    ownerInfo_cls_singleton ag G hU (by simp [h3, GTree.label?]) (Or.inl rfl)
  have e3 : ((h.back IND.bk x1').snoc x2).subtree.label? = some (some y') := by
    rw [Path.subtree_snoc, h8]; rfl
  have hs3 : ∀ q ∈ (ownerInfo : InfoModel I _ O K).cls T ag G ((h.back IND.bk x1').snoc x2),
      q = (h.back IND.bk x1').snoc x2 :=
    ownerInfo_cls_singleton ag G hU e3 (Or.inr rfl)
  have hs1' : ∀ q ∈ (ownerInfo : InfoModel I _ O K).cls T' (IND.ag' ag) G x1', q = x1' :=
    ownerInfo_cls_singleton (IND.ag' ag) G hU' (by simp [h4, GTree.label?]) rfl
  have hocc2 : ∀ z, Occ z x2.target → z ≠ none := fun z hz hz0 =>
    hF.not_occ_none_inner (by rw [← h8, ← hz0]; exact hz)
  have hocc4 : ∀ z, Occ z x4.target → z ≠ none ∧ z ≠ some y' := fun z hz =>
    hF.1 c z (by rw [← h9]; exact hz)
  unfold riskZ
  rw [h5, h6, h7]
  simp only
  rw [cmax_singleton ag G ownerInfo hs1, cmax_singleton ag G ownerInfo hs3,
    cmax_singleton (IND.ag' ag) G ownerInfo hs1']
  -- the likelihood at the outer node under a profile choosing `none` is the one at the inner node
  have e2 : ∀ ρ : Profile (S.addLabel (Ix.opt ι)), ρ none = none →
      likeAt ag G ε ρ τ T r (h.back IND.bk x1') =
        likeAt ag G ε ρ τ T r ((h.back IND.bk x1').snoc x2) := fun ρ hρ => by
    rw [likeAt_snoc]
    exact like_step_of_actAt_mem (S := S.addLabel (Ix.opt ι)) ag G ε x2 h5 hG _ hρ
  -- and at the inner node under a profile choosing `c` it is the one at the chosen child
  have e4 : ∀ ρ : Profile (S.addLabel (Ix.opt ι)), ρ (some y') = c →
      likeAt ag G ε ρ τ T r ((h.back IND.bk x1').snoc x2) =
        like ag G ε ρ τ x4.target ((r.restrict ((h.back IND.bk x1').snoc x2)).step x4) :=
    fun ρ hρ => like_step_of_actAt_mem (S := S.addLabel (Ix.opt ι)) ag G ε x4 h6 hG' _ hρ
  have hB : (pmin fun σ' => likeAt (IND.ag' ag) G ε σ' τ' T' r' x1') =
      pmin fun σ => likeAt ag G ε σ τ T r (h.back IND.bk x1') := by
    rw [← pmin_comp_surj (IND.Φ_surj (y' := y') (ι := ι))
      (fun σ => likeAt ag G ε σ τ T r (h.back IND.bk x1'))]
    exact pmin_congr fun σ' => H σ' x1'
  have hAD : (pmin fun σ => likeAt ag G ε (Function.update σ none none) τ T r (h.back IND.bk x1')) =
      pmin fun σ => likeAt ag G ε σ τ T r ((h.back IND.bk x1').snoc x2) :=
    pmin_congr fun σ => by
      rw [e2 _ (Function.update_self _ _ _), likeAt_snoc, likeAt_snoc]
      exact like_congr_labels ag G ε (σ := Function.update σ none none) (σ' := σ) (τ := τ) (τ' := τ)
        x2.target (fun z hz => ⟨Function.update_of_ne (hocc2 z hz) _ _, rfl⟩) _
  have hC : (pmin fun σ' => likeAt (IND.ag' ag) G ε (Function.update σ' none (Sum.inl c)) τ' T' r' x1') =
      pmin fun σ => likeAt ag G ε (Function.update σ (some y') c) τ T r ((h.back IND.bk x1').snoc x2) := by
    rw [← pmin_comp_surj (IND.Φ_surj (y' := y') (ι := ι)) (fun σ =>
      likeAt ag G ε (Function.update σ (some y') c) τ T r ((h.back IND.bk x1').snoc x2))]
    exact pmin_congr fun σ' => by
      rw [H, e2 _ (by rw [IND.Φ_none, Function.update_self]; rfl),
        e4 _ (by rw [IND.Φ_inner, Function.update_self]; rfl), e4 _ (Function.update_self _ _ _)]
      exact like_congr_labels ag G ε (σ := IND.Φ y' ι (Function.update σ' none (Sum.inl c)))
        (σ' := Function.update (IND.Φ y' ι σ') (some y') c) (τ := τ) (τ' := τ) x4.target
        (fun z hz => ⟨by
          rw [IND.Φ_of_ne _ (hocc4 z hz).1 (hocc4 z hz).2, Function.update_of_ne (by simp),
            Function.update_of_ne (hocc4 z hz).2, IND.Φ_of_ne _ (hocc4 z hz).1 (hocc4 z hz).2],
          rfl⟩) _
  rw [hB, hAD, hC]
  ring

/-- the path sums of the per-scenario risks agree along corresponding paths -/
theorem IND.Facts.pathSum_riskZ_eq (F : IND.Facts ag G ε h) (hy : ag none = ag (some y'))
    (hc1 : T.countLabel none = 1) (hc2 : T.countLabel (some y') = 1) (hc3 : T'.countLabel none = 1)
    (H : ∀ σ' q'', likeAt (IND.ag' ag) G ε σ' τ' T' r' q'' =
      likeAt ag G ε (IND.Φ y' ι σ') τ T r (h.back IND.bk q''))
    (q' : Path T') :
    pathSum (IND.ag' ag) G T' (riskZ ownerInfo (IND.ag' ag) G ε T' τ' r') q' =
      pathSum ag G T (riskZ ownerInfo ag G ε T τ r) (h.back IND.bk q') := by
  have hU : UniqM (IND.M y' ι) T := UniqM.of_countLabel fun z hz => by
    rcases hz with rfl | rfl
    · exact hc1.le
    · exact hc2.le
  have hU' : UniqM (fun w => w = none) T' := UniqM.of_countLabel fun w hw => by
    subst hw
    exact hc3.le
  unfold pathSum
  refine ((F.corr q').sum_eq ?_ ?_).symm
  · rintro ⟨x1, x2⟩ ⟨x1', x2'⟩ ⟨h1, h2, -, hact⟩
    simp only at h1 h2 hact
    subst h1
    simp only [h2]
    split_ifs with hg
    · rcases hact with hact | ⟨child', other, i, hF, h4, h5, h6, h7, h8, h9⟩
      · obtain ⟨z, a, ha⟩ := Step.exists_actAt_of_isGdec (h2.trans hg) x2
        rw [ha] at hact
        have hact' : x2'.actAt = some ⟨some z, a⟩ := hact
        have hq' := Step.label_of_actAt x2' hact'
        unfold riskZ
        rw [ha, hact']
        simp only
        exact (F.term_eq H x1' hq' a).symm
      · have hG : ag none ∈ G := by
          rw [h5] at hg
          exact of_decide_eq_true hg
        exact F.term_inr hU hU' H hF h4 h5 h6 h7 h8 hG
    · rfl
  · rintro ⟨x1, x2⟩ ⟨x3, x4⟩ ⟨x1', x2'⟩ ⟨child', other, c, hF, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    subst h1
    subst h2
    have e3 : ((h.back IND.bk x1').snoc x2).subtree = GTree.decision (some y') child' := by
      rw [Path.subtree_snoc, h8]
    by_cases hG : ag none ∈ G
    · have hg1 : (h.back IND.bk x1').subtree.isGdec ag G = true := by
        rw [h3]; exact decide_eq_true hG
      have hg2 : ((h.back IND.bk x1').snoc x2).subtree.isGdec ag G = true := by
        rw [e3]; exact decide_eq_true (hy ▸ hG)
      have hg3 : x1'.subtree.isGdec (IND.ag' ag) G = true := by
        rw [h4]; exact decide_eq_true hG
      rw [if_pos hg1, if_pos hg2, if_pos hg3]
      exact F.term_merge hU hU' hy H hF h3 h4 h5 h6 h7 h8 h9 hG
    · simp [h3, e3, h4, GTree.isGdec, IND.ag', ← hy, hG]

end facts

/-! ### (IND) for variant 5 -/

section main
variable {y' : S.Y} {ι : Ix} {ag : Option S.Y → I} {G : Group I} {ε : Event O} [DecidablePred ε]
variable {T : GTree (S.addLabel (Ix.opt ι)) O K}
  {T' : GTree ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι)) O K}
  {h : Ctx (IND.φ y' ι) (IND y' ι) T T'}

theorem IND.Facts.Rb_odqsuw_eq (F : IND.Facts ag G ε h) (hT : T.WF) (hy : ag none = ag (some y'))
    (hc1 : T.countLabel none = 1) (hc2 : T.countLabel (some y') = 1) (hc3 : T'.countLabel none = 1)
    (hc4 : T'.countLabel (some none) = 0) (hc5 : T'.countLabel (some (some y')) = 0) (q' : Path T') :
    Rb_odqsuw ownerInfo (IND.ag' ag) G ε T' q' = Rb_odqsuw ownerInfo ag G ε T (h.back IND.bk q') := by
  unfold Rb_odqsuw
  apply le_antisymm
  · refine pmax_le fun τ' => rmax_le fun r' => ?_
    have e := F.pathSum_riskZ_eq hy hc1 hc2 hc3 (τ := IND.Φ y' ι τ') (r := h.resBk IND.R r')
      (fun σ' q'' => IND.likeAt_resBk ag G ε h hT hy hc1 hc2 hc4 hc5 r' σ' τ' q'') q'
    calc pathSum (IND.ag' ag) G T' (riskZ ownerInfo (IND.ag' ag) G ε T' τ' r') q'
        = pathSum ag G T (riskZ ownerInfo ag G ε T (IND.Φ y' ι τ') (h.resBk IND.R r'))
            (h.back IND.bk q') := e
      _ ≤ rmax T fun r => pathSum ag G T (riskZ ownerInfo ag G ε T (IND.Φ y' ι τ') r)
            (h.back IND.bk q') := le_rmax _ _
      _ ≤ pmax fun τ => rmax T fun r => pathSum ag G T (riskZ ownerInfo ag G ε T τ r)
            (h.back IND.bk q') := le_pmax _ _
  · refine pmax_le fun τ => rmax_le fun r => ?_
    have e := F.pathSum_riskZ_eq hy hc1 hc2 hc3 (τ' := IND.Ψ y' ι τ) (r' := h.resFwd IND.R r)
      (fun σ' q'' => by
        rw [IND.likeAt_resFwd ag G ε h hT hy hc1 hc2 hc4 hc5 r σ' (IND.Ψ y' ι τ) q'', IND.Φ_Ψ]) q'
    calc pathSum ag G T (riskZ ownerInfo ag G ε T τ r) (h.back IND.bk q')
        = pathSum (IND.ag' ag) G T' (riskZ ownerInfo (IND.ag' ag) G ε T' (IND.Ψ y' ι τ)
            (h.resFwd IND.R r)) q' := e.symm
      _ ≤ rmax T' fun r' => pathSum (IND.ag' ag) G T'
            (riskZ ownerInfo (IND.ag' ag) G ε T' (IND.Ψ y' ι τ) r') q' := le_rmax _ _
      _ ≤ pmax fun τ' => rmax T' fun r' => pathSum (IND.ag' ag) G T'
            (riskZ ownerInfo (IND.ag' ag) G ε T' τ' r') q' := le_pmax _ _

theorem IND.Facts.Rf_odqsuw_eq (F : IND.Facts ag G ε h) (hT : T.WF) (hy : ag none = ag (some y'))
    (hc1 : T.countLabel none = 1) (hc2 : T.countLabel (some y') = 1)
    (hc4 : T'.countLabel (some none) = 0) (hc5 : T'.countLabel (some (some y')) = 0) (q' : Path T')
    (hq' : q'.subtree.isDecision = true) (hloc : q' ∉ h.localPositions) :
    Rf_odqsuw ownerInfo (IND.ag' ag) G ε T' q' = Rf_odqsuw ownerInfo ag G ε T (h.back IND.bk q') := by
  obtain ⟨w, hw⟩ := GTree.label?_of_isDecision hq'
  obtain ⟨z, rfl⟩ : ∃ z, w = some z := by
    cases w with
    | none => exact absurd (F.loc q' hw) hloc
    | some z => exact ⟨z, rfl⟩
  unfold Rf_odqsuw
  refine (stepMax_congr_decΦ _ _ (h.back IND.bk q') q' (F.lab q' z hw) hw
    fun s s' a hs hs' => ?_).symm
  unfold rho
  rw [hs, hs']
  simp only
  unfold rhoDec
  apply le_antisymm
  · refine pmax_le fun τ => rmax_le fun r => ?_
    have e := F.term_eq (τ' := IND.Ψ y' ι τ) (r' := h.resFwd IND.R r)
      (fun σ' q'' => by
        rw [IND.likeAt_resFwd ag G ε h hT hy hc1 hc2 hc4 hc5 r σ' (IND.Ψ y' ι τ) q'', IND.Φ_Ψ])
      q' hw a
    exact e.ge.trans (le_pmax_rmax (fun τ' r' => cmax ownerInfo (IND.ag' ag) G T' q' fun q'' =>
      (pmin fun σ' => likeAt (IND.ag' ag) G ε (Function.update σ' (some z) a) τ' T' r' q'') -
        (pmin fun σ' => likeAt (IND.ag' ag) G ε σ' τ' T' r' q'')) _ _)
  · refine pmax_le fun τ' => rmax_le fun r' => ?_
    have e := F.term_eq (τ := IND.Φ y' ι τ') (r := h.resBk IND.R r')
      (fun σ' q'' => IND.likeAt_resBk ag G ε h hT hy hc1 hc2 hc4 hc5 r' σ' τ' q'') q' hw a
    exact e.le.trans (le_pmax_rmax (fun τ r => cmax ownerInfo ag G T (h.back IND.bk q') fun q =>
      (pmin fun σ => likeAt ag G ε (Function.update σ z a) τ T r q) -
        (pmin fun σ => likeAt ag G ε σ τ T r q)) _ _)

end main

/-- variant 5 satisfies (IND) -/
theorem odqsuw_IND : (odqsuw (ownerInfos K)).IND := by
  intro I O _ S y' ι ag T T' hT hT' h ε _ G hy hc1 hc2 hc3 hc4 hc5 q'
  have F := IND.facts ag G ε h hT hy hc1 hc2 hc4 hc5
  exact ⟨fun _ => F.Rb_odqsuw_eq hT hy hc1 hc2 hc3 hc4 hc5 q',
    fun hd hloc => F.Rf_odqsuw_eq hT hy hc1 hc2 hc4 hc5 q' hd hloc⟩

end Responsibility

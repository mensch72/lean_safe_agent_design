import Responsibility.Results.NURcorrect

/-!
# The (NUR) correction inherits the invariance axioms

`R.nurCorrect` subtracts the unavoidable responsibility `R.unavoidable ag T ε G`, the least
over the group's strategies of the largest `R_b` among the outcomes possible under the
strategy.  A rewrite of the tree that leaves `R_b` invariant at corresponding outcome
positions also leaves the unavoidable responsibility invariant as soon as the back map of
the derivation restricts, for corresponding strategies, to a surjection between the possible
outcomes (`OutcomeCorr`, `RF.unavoidable_eq_of_corr`).  The correspondence is lifted along
derivations from local data (`FollowSpec`: the back map of the local rewrite preserves
outcomes and `follows`, and every possible outcome of the old subtree is hit), with a
profile map `Φ` from the new to the old signature that has a right inverse; for the rewrites
that keep the signature `Φ` is the identity.

This gives (IOAci), (IATchn), (IATdec), (IST), (ICPs), (INA), (INP) and (IND) for `R.nurCorrect`
whenever `R` has them (`RF.nurCorrect_IOAci`, …, `RF.nurCorrect_IND`); for (IND) the profile map
is `IND.Φ` with right inverse `IND.Ψ`, and `follows` is carried across the relabelling by
`Path.follows_relabelBack`.  (IZP′) is not inherited in general (`Results/NURizp.lean`,
`nurCorrect_IZP'_not_inherited`): the outcomes inside a removed zero-probability branch are
not hit, and the branch can carry unavoidable responsibility of its own.  The corrections of
variants 6–8 have it (`Results/NURizp_odrsuw.lean`).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I O : Type} [DecidableEq I]

theorem mem_possibleOutcomes_iff {S : Sig} {ag : OwnerMap S I} {G : Group I} {T : GTree S O K}
    {σ : Profile S} {q : Path T} :
    q ∈ possibleOutcomes ag G T σ ↔ q.subtree.isOutcome = true ∧ q.follows ag G σ = true := by
  simp only [possibleOutcomes, List.mem_filter, Path.mem_all, true_and, Bool.and_eq_true]

/-! ### Outcome correspondences -/

section corr
variable {S S' : Sig} (ag : OwnerMap S I) (ag' : OwnerMap S' I) (G : Group I)
  {T : GTree S O K} {T' : GTree S' O K} (f : Path T' → Path T)

/-- for the strategies `σ` (old tree) and `σ'` (new tree), `f` maps the outcomes possible
under `σ'` onto those possible under `σ` -/
def OutcomeSurj (σ : Profile S) (σ' : Profile S') : Prop :=
  (∀ q' ∈ possibleOutcomes ag' G T' σ', f q' ∈ possibleOutcomes ag G T σ) ∧
    ∀ q ∈ possibleOutcomes ag G T σ, ∃ q' ∈ possibleOutcomes ag' G T' σ', f q' = q

/-- every strategy of either tree has a counterpart in the other with an outcome
surjection -/
structure OutcomeCorr : Prop where
  fwd : ∀ σ' : Profile S', ∃ σ : Profile S, OutcomeSurj ag ag' G f σ σ'
  bwd : ∀ σ : Profile S, ∃ σ' : Profile S', OutcomeSurj ag ag' G f σ σ'

variable {ag ag' G f}

/-- the unavoidable responsibility is invariant under a rewrite with an outcome
correspondence that leaves `R_b` invariant at outcome positions -/
theorem RF.unavoidable_eq_of_corr (R : RF K) (ε : Event O) [DecidablePred ε]
    (hc : OutcomeCorr ag ag' G f)
    (hRb : ∀ q' : Path T', q'.subtree.isOutcome = true →
      R.Rb S' ag' T' ε G q' = R.Rb S ag T ε G (f q')) :
    R.unavoidable ag' T' ε G = R.unavoidable ag T ε G := by
  have key : ∀ (σ : Profile S) (σ' : Profile S'), OutcomeSurj ag ag' G f σ σ' →
      lmax (fun q => R.Rb S' ag' T' ε G q) (possibleOutcomes ag' G T' σ') =
        lmax (fun q => R.Rb S ag T ε G q) (possibleOutcomes ag G T σ) := fun σ σ' hs =>
    lmax_eq_of_surj _ f (fun q' hq' => hRb q' (mem_possibleOutcomes_iff.1 hq').1) hs.1 hs.2
  unfold RF.unavoidable
  apply le_antisymm
  · refine le_pmin fun σ => ?_
    obtain ⟨σ', hs⟩ := hc.bwd σ
    exact (pmin_le _ σ').trans_eq (key σ σ' hs)
  · refine le_pmin fun σ' => ?_
    obtain ⟨σ, hs⟩ := hc.fwd σ'
    exact (pmin_le _ σ).trans_eq (key σ σ' hs).symm

end corr

/-! ### Lifting local data along derivations -/

section lift
variable {S S' : Sig} (φ : SigHom S S') {L : GTree S O K → GTree S' O K → Type}
  (bk : ∀ {t : GTree S O K} {t' : GTree S' O K}, L t t' → Path t' → Path t)
  (Good : ∀ {t : GTree S O K} {t' : GTree S' O K}, L t t' → Prop)
  (ag : OwnerMap S I) (ag' : OwnerMap S' I) (G : Group I) (Φ : Profile S' → Profile S)

/-- `Φ σ'` agrees with `σ'` at the labels of `t'` that come from the old signature -/
def ProfileAgrees (σ' : Profile S') (t' : GTree S' O K) : Prop :=
  ∀ z : S.Y, Occ (φ.f z) t' → Φ σ' z = φ.actBack (σ' (φ.f z))

/-- the local data of an outcome correspondence: the back map of a local rewrite preserves
being an outcome and following the strategy (with the profile pulled back by `Φ`), and
every possible outcome of the old subtree is hit -/
structure FollowSpec : Prop where
  out : ∀ {t t'} (l : L t t'), Good l → ∀ q' : Path t',
    (bk l q').subtree.isOutcome = q'.subtree.isOutcome
  fol : ∀ {t t'} (l : L t t'), Good l → ∀ σ' : Profile S', ProfileAgrees φ Φ σ' t' →
    ∀ q' : Path t', q'.follows ag' G σ' = true → (bk l q').follows ag G (Φ σ') = true
  surj : ∀ {t t'} (l : L t t'), Good l → ∀ σ' : Profile S', ProfileAgrees φ Φ σ' t' →
    ∀ q : Path t, q.subtree.isOutcome = true → q.follows ag G (Φ σ') = true →
      ∃ q' : Path t', bk l q' = q ∧ q'.follows ag' G σ' = true

variable {φ bk Good ag ag' G Φ}
variable (fs : FollowSpec φ bk Good ag ag' G Φ)
include fs

theorem Ctx.back_isOutcome :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (h : Ctx φ L T T'), (∀ x ∈ h.locals, Good x.2.2) →
      ∀ q' : Path T', (h.back bk q').subtree.isOutcome = q'.subtree.isOutcome
  | _, _, .outcome _, _, .here => rfl
  | _, _, .here l, hg, q' => fs.out l (hg _ List.mem_cons_self) q'
  | _, _, .decision _ _, _, .here => rfl
  | _, _, .decision _ hc, hg, .cons (.dec b) q' =>
      Ctx.back_isOutcome (hc b)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hx⟩)) q'
  | _, _, .ambiguity _ _, _, .here => rfl
  | _, _, .ambiguity _ hc, hg, .cons (.amb i) q' =>
      Ctx.back_isOutcome (hc i)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hx⟩)) q'
  | _, _, .chance _ _ _, _, .here => rfl
  | _, _, .chance _ _ hc, hg, .cons (.chn i) q' =>
      Ctx.back_isOutcome (hc i)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hx⟩)) q'

variable (hag : ∀ y, ag' (φ.f y) = ag y)
include hag

theorem Ctx.back_follows :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (h : Ctx φ L T T'), (∀ x ∈ h.locals, Good x.2.2) →
      ∀ σ' : Profile S', ProfileAgrees φ Φ σ' T' →
      ∀ q' : Path T', q'.follows ag' G σ' = true → (h.back bk q').follows ag G (Φ σ') = true
  | _, _, .outcome _, _, _, _, .here, _ => rfl
  | _, _, .here l, hg, σ', hΦ, q', hq' => fs.fol l (hg _ List.mem_cons_self) σ' hΦ q' hq'
  | _, _, .decision _ _, _, _, _, .here, _ => rfl
  | _, _, .decision y hc, hg, σ', hΦ, .cons (.dec b) q', hq' => by
      simp only [Path.follows, Bool.and_eq_true] at hq'
      refine (Bool.and_eq_true _ _).mpr ⟨?_, Ctx.back_follows (hc b)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hx⟩)) σ'
        (fun z hz => hΦ z (Occ.of_step (.dec b) hz)) q' hq'.2⟩
      by_cases hm : ag y ∈ G
      · have hm' : ag' (φ.f y) ∈ G := by rwa [hag y]
        have hb : b = σ' (φ.f y) := by simpa [hm'] using hq'.1
        rw [hΦ y ⟨.here, rfl⟩, hb]
        simp
      · simp [hm]
  | _, _, .ambiguity _ _, _, _, _, .here, _ => rfl
  | _, _, .ambiguity _ hc, hg, σ', hΦ, .cons (.amb i) q', hq' =>
      Ctx.back_follows (hc i)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hx⟩)) σ'
        (fun z hz => hΦ z (Occ.of_step (.amb i) hz)) q' hq'
  | _, _, .chance _ _ _, _, _, _, .here, _ => rfl
  | _, _, .chance _ _ hc, hg, σ', hΦ, .cons (.chn i) q', hq' =>
      Ctx.back_follows (hc i)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hx⟩)) σ'
        (fun z hz => hΦ z (Occ.of_step (.chn i) hz)) q' hq'

theorem Ctx.back_follows_surj :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (h : Ctx φ L T T'), (∀ x ∈ h.locals, Good x.2.2) →
      ∀ σ' : Profile S', ProfileAgrees φ Φ σ' T' →
      ∀ q : Path T, q.subtree.isOutcome = true → q.follows ag G (Φ σ') = true →
        ∃ q' : Path T', h.back bk q' = q ∧ q'.follows ag' G σ' = true
  | _, _, .outcome _, _, _, _, .here, _, _ => ⟨.here, rfl, rfl⟩
  | _, _, .here l, hg, σ', hΦ, q, hq, hf => fs.surj l (hg _ List.mem_cons_self) σ' hΦ q hq hf
  | _, _, .decision _ _, _, _, _, .here, hq, _ => by simp [GTree.isOutcome, Step.target] at hq
  | _, _, .decision y hc, hg, σ', hΦ, .cons (.dec a) q, hq, hf => by
      obtain ⟨b, rfl⟩ : ∃ b, φ.actBack b = a := ⟨φ.act a, φ.actBack_act a⟩
      simp only [Path.follows, Bool.and_eq_true] at hf
      obtain ⟨q', hq', hf'⟩ := Ctx.back_follows_surj (hc b)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hx⟩)) σ'
        (fun z hz => hΦ z (Occ.of_step (t := .decision (φ.f y) _) (.dec b) hz)) q hq hf.2
      refine ⟨.cons (.dec b) q', congrArg _ hq', (Bool.and_eq_true _ _).mpr ⟨?_, hf'⟩⟩
      by_cases hm : ag y ∈ G
      · have ha : φ.actBack b = Φ σ' y := by simpa [hm] using hf.1
        rw [hΦ y ⟨.here, rfl⟩] at ha
        have : b = σ' (φ.f y) := (φ.e y).symm.injective ha
        simp [this]
      · have hm' : ag' (φ.f y) ∉ G := by rwa [hag y]
        simp [hm']
  | _, _, .ambiguity _ _, _, _, _, .here, hq, _ => by simp [GTree.isOutcome, Step.target] at hq
  | _, _, .ambiguity _ hc, hg, σ', hΦ, .cons (.amb i) q, hq, hf =>
      let ⟨q', hq', hf'⟩ := Ctx.back_follows_surj (hc i)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hx⟩)) σ'
        (fun z hz => hΦ z (Occ.of_step (.amb i) hz)) q hq hf
      ⟨.cons (.amb i) q', congrArg _ hq', hf'⟩
  | _, _, .chance _ _ _, _, _, _, .here, hq, _ => by simp [GTree.isOutcome, Step.target] at hq
  | _, _, .chance _ _ hc, hg, σ', hΦ, .cons (.chn i) q, hq, hf =>
      let ⟨q', hq', hf'⟩ := Ctx.back_follows_surj (hc i)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hx⟩)) σ'
        (fun z hz => hΦ z (Occ.of_step (.chn i) hz)) q hq hf
      ⟨.cons (.chn i) q', congrArg _ hq', hf'⟩

/-- the outcome surjection of a derivation for a new strategy and its pull-back -/
theorem Ctx.outcomeSurj {T : GTree S O K} {T' : GTree S' O K} (h : Ctx φ L T T')
    (hg : ∀ x ∈ h.locals, Good x.2.2) (σ' : Profile S') (hΦ : ProfileAgrees φ Φ σ' T') :
    OutcomeSurj ag ag' G (h.back bk) (Φ σ') σ' := by
  refine ⟨fun q' hq' => ?_, fun q hq => ?_⟩
  · rw [mem_possibleOutcomes_iff] at hq' ⊢
    exact ⟨(Ctx.back_isOutcome fs h hg q').trans hq'.1,
      Ctx.back_follows fs hag h hg σ' hΦ q' hq'.2⟩
  · rw [mem_possibleOutcomes_iff] at hq
    obtain ⟨q', hq', hf'⟩ := Ctx.back_follows_surj fs hag h hg σ' hΦ q hq.1 hq.2
    refine ⟨q', mem_possibleOutcomes_iff.2 ⟨?_, hf'⟩, hq'⟩
    rw [← Ctx.back_isOutcome fs h hg q', hq']
    exact hq.1

/-- the outcome correspondence of a derivation, given the local data, a profile map
agreeing with the new strategies on the labels of the new tree, and a right inverse -/
theorem Ctx.outcomeCorr {T : GTree S O K} {T' : GTree S' O K} (h : Ctx φ L T T')
    (hg : ∀ x ∈ h.locals, Good x.2.2) (hΦ : ∀ σ', ProfileAgrees φ Φ σ' T')
    (Ψ : Profile S → Profile S') (hΨ : ∀ σ, Φ (Ψ σ) = σ) :
    OutcomeCorr ag ag' G (h.back bk) where
  fwd σ' := ⟨Φ σ', Ctx.outcomeSurj fs hag h hg σ' (hΦ σ')⟩
  bwd σ := ⟨Ψ σ, by
    have := Ctx.outcomeSurj fs hag h hg (Ψ σ) (hΦ (Ψ σ))
    rwa [hΨ σ] at this⟩

end lift

/-! ### The local data of the rewrites that keep the signature -/

section specs
variable {S : Sig} (ag : OwnerMap S I) (G : Group I)

theorem IOA.followSpec :
    FollowSpec (SigHom.id S) IOA.bk (fun l => ag l.label ∉ G) ag ag G (O := O) (K := K) id where
  out l _ q' := by
    cases l; cases q' with
    | here => rfl
    | cons s q => cases s; rfl
  fol l hg σ _ q' hq' := by
    cases l with
    | toAmb y child =>
      cases q' with
      | here => rfl
      | cons s q =>
        cases s with
        | amb a =>
          have hg' : ag y ∉ G := hg
          exact (Bool.and_eq_true _ _).mpr ⟨by simp [hg'], hq'⟩
  surj l _ σ _ q hq hf := by
    cases l; cases q with
    | here => simp [GTree.isOutcome, Step.target] at hq
    | cons s q =>
      cases s with
      | dec a => exact ⟨.cons (.amb a) q, rfl, ((Bool.and_eq_true _ _).mp hf).2⟩

theorem IATchn.followSpec :
    FollowSpec (SigHom.id S) IATchn.bk (fun _ => True) ag ag G (O := O) (K := K) id where
  out l _ q' := by
    cases l; cases q' with
    | here => rfl
    | cons s q =>
      cases s with
      | amb k =>
        cases q with
        | here => rfl
        | cons s q =>
          cases s with
          | chn j => cases j <;> rfl
  fol l _ σ _ q' hq' := by
    cases l; cases q' with
    | here => rfl
    | cons s q =>
      cases s with
      | amb k =>
        cases q with
        | here => rfl
        | cons s q =>
          cases s with
          | chn j => cases j <;> exact hq'
  surj l _ σ _ q hq hf := by
    cases l with
    | pull ι κ p inner other =>
      cases q with
      | here => simp [GTree.isOutcome, Step.target] at hq
      | cons s q =>
        cases s with
        | chn j =>
          cases j with
          | none =>
            cases q with
            | here => exact Bool.noConfusion hq
            | cons s q =>
              cases s with
              | amb k => exact ⟨.cons (.amb k) (.cons (.chn none) q), rfl, hf⟩
          | some i => exact ⟨.cons (.amb κ.default) (.cons (.chn (some i)) q), rfl, hf⟩

theorem IST.followSpec :
    FollowSpec (SigHom.id S) IST.bk (fun _ => True) ag ag G (O := O) (K := K) id where
  out l _ q' := by cases l <;> rfl
  fol l _ σ _ q' hq' := by
    cases l with
    | amb u => exact hq'
    | chn p u => exact hq'
    | dec y hy child =>
      exact (Bool.and_eq_true _ _).mpr ⟨by simp [hy (S.act y).default (σ y)], hq'⟩
  surj l _ σ _ q hq hf := by
    cases l with
    | amb u =>
      cases q with
      | here => simp [GTree.isOutcome, Step.target] at hq
      | cons s q =>
        cases s with
        | amb j =>
          obtain rfl := Fin.one_eq_zero' j
          exact ⟨q, rfl, hf⟩
    | chn p u =>
      cases q with
      | here => simp [GTree.isOutcome, Step.target] at hq
      | cons s q =>
        cases s with
        | chn j =>
          obtain rfl := Fin.one_eq_zero' j
          exact ⟨q, rfl, hf⟩
    | dec y hy child =>
      cases q with
      | here => simp [GTree.isOutcome, Step.target] at hq
      | cons s q =>
        cases s with
        | dec a =>
          obtain rfl := hy a (S.act y).default
          exact ⟨q, rfl, ((Bool.and_eq_true _ _).mp hf).2⟩

theorem ICP.followSpec :
    FollowSpec (SigHom.id S) ICP.bk (fun _ => True) ag ag G (O := O) (K := K) id where
  out l _ q' := by
    cases l; cases q' with
    | here => rfl
    | cons s q =>
      cases s with
      | amb j => cases j <;> rfl
  fol l _ σ _ q' hq' := by
    cases l; cases q' with
    | here => rfl
    | cons s q =>
      cases s with
      | amb j => cases j <;> exact hq'
  surj l _ σ _ q hq hf := by
    cases l; cases q with
    | here => simp [GTree.isOutcome, Step.target] at hq
    | cons s q =>
      cases s with
      | amb j => exact ⟨.cons (.amb (some j)) q, rfl, hf⟩

theorem INA.followSpec :
    FollowSpec (SigHom.id S) INA.bk (fun _ => True) ag ag G (O := O) (K := K) id where
  out l _ q' := by
    cases l; cases q' with
    | here => rfl
    | cons s q =>
      cases s with
      | amb j => cases j <;> rfl
  fol l _ σ _ q' hq' := by
    cases l; cases q' with
    | here => rfl
    | cons s q =>
      cases s with
      | amb j => cases j <;> exact hq'
  surj l _ σ _ q hq hf := by
    cases l with
    | flat ι κ inner other =>
      cases q with
      | here => simp [GTree.isOutcome, Step.target] at hq
      | cons s q =>
        cases s with
        | amb j =>
          cases j with
          | none =>
            cases q with
            | here => exact Bool.noConfusion hq
            | cons s q =>
              cases s with
              | amb k => exact ⟨.cons (.amb (.inl k)) q, rfl, hf⟩
          | some i => exact ⟨.cons (.amb (.inr i)) q, rfl, hf⟩

theorem INP.followSpec :
    FollowSpec (SigHom.id S) INP.bk (fun _ => True) ag ag G (O := O) (K := K) id where
  out l _ q' := by
    cases l; cases q' with
    | here => rfl
    | cons s q =>
      cases s with
      | chn j => cases j <;> rfl
  fol l _ σ _ q' hq' := by
    cases l; cases q' with
    | here => rfl
    | cons s q =>
      cases s with
      | chn j => cases j <;> exact hq'
  surj l _ σ _ q hq hf := by
    cases l with
    | flat ι κ p p' inner other =>
      cases q with
      | here => simp [GTree.isOutcome, Step.target] at hq
      | cons s q =>
        cases s with
        | chn j =>
          cases j with
          | none =>
            cases q with
            | here => exact Bool.noConfusion hq
            | cons s q =>
              cases s with
              | chn k => exact ⟨.cons (.chn (.inl k)) q, rfl, hf⟩
          | some i => exact ⟨.cons (.chn (.inr i)) q, rfl, hf⟩

end specs

section iatdec
variable {S : Sig} {ι κ : Ix} (ag : Option S.Y → I) (G : Group I)

theorem IATdec.followSpec :
    FollowSpec (SigHom.id (S.addLabel (.opt ι))) IATdec.bk (fun _ => True) ag ag G (O := O) (K := K)
      (L := IATdec ι κ) id where
  out l _ q' := by
    cases l; cases q' with
    | here => rfl
    | cons s q =>
      cases s with
      | amb k =>
        cases q with
        | here => rfl
        | cons s q =>
          cases s with
          | dec a => cases a <;> rfl
  fol l _ σ _ q' hq' := by
    cases l; cases q' with
    | here => rfl
    | cons s q =>
      cases s with
      | amb k =>
        cases q with
        | here => rfl
        | cons s q =>
          cases s with
          | dec a => cases a <;> exact hq'
  surj l _ σ _ q hq hf := by
    cases l with
    | pull inner other =>
      cases q with
      | here => simp [GTree.isOutcome, Step.target] at hq
      | cons s q =>
        cases s with
        | dec a =>
          cases a with
          | none =>
            cases q with
            | here => exact Bool.noConfusion hq
            | cons s q =>
              cases s with
              | amb k => exact ⟨.cons (.amb k) (.cons (.dec none) q), rfl, hf⟩
          | some i => exact ⟨.cons (.amb κ.default) (.cons (.dec (some i)) q), rfl, hf⟩

end iatdec

/-! ### Following a strategy across a relabelling -/

theorem GTree.isOutcome_relabel {S S' : Sig} (φ : SigHom S S') (t : GTree S O K) :
    (t.relabel φ).isOutcome = t.isOutcome := by
  cases t <;> rfl

theorem Path.isOutcome_relabelBack {S S' : Sig} (φ : SigHom S S') {t : GTree S O K}
    (q : Path (t.relabel φ)) : (q.relabelBack φ).subtree.isOutcome = q.subtree.isOutcome := by
  rw [Path.subtree_relabelBack φ q, GTree.isOutcome_relabel]

section relabel
variable {S : Sig} {ι : Ix} (ag : OwnerMap S I) (ag' : (S.addLabel ι).Y → I) (G : Group I)
  (hag : ∀ y, ag' (some y) = ag y) (σ : Profile S) (σ' : Profile (S.addLabel ι))
include hag

/-- a path of a relabelled tree follows `σ'` iff its image follows `σ`, if the two profiles
agree on the labels of the tree -/
theorem Path.follows_relabelBack :
    ∀ {t : GTree S O K} (q : Path (t.relabel (S.addLabelHom ι))),
      (∀ z, Occ (some z) (t.relabel (S.addLabelHom ι)) → σ z = σ' (some z)) →
      (q.relabelBack (S.addLabelHom ι)).follows ag G σ = q.follows ag' G σ'
  | .outcome _, .here, _ => rfl
  | .decision _ _, .here, _ => rfl
  | .ambiguity _ _, .here, _ => rfl
  | .chance _ _ _, .here, _ => rfl
  | .decision y child, .cons (.dec b) q, hσ => by
      have ih := Path.follows_relabelBack q fun z hz =>
        hσ z (Occ.of_step (t := (GTree.decision y child).relabel (S.addLabelHom ι)) (.dec b) hz)
      have e : σ y = σ' (some y) := hσ y ⟨.here, rfl⟩
      show ((!decide (ag y ∈ G) || _) && _) = ((!decide (ag' (some y) ∈ G) || _) && _)
      rw [hag y, e]
      exact congrArg₂ (fun x y => x && y) rfl ih
  | .ambiguity κ child, .cons (.amb i) q, hσ =>
      Path.follows_relabelBack q fun z hz =>
        hσ z (Occ.of_step (t := (GTree.ambiguity κ child).relabel (S.addLabelHom ι)) (.amb i) hz)
  | .chance κ p child, .cons (.chn i) q, hσ =>
      Path.follows_relabelBack q fun z hz =>
        hσ z (Occ.of_step (t := (GTree.chance κ p child).relabel (S.addLabelHom ι)) (.chn i) hz)

end relabel

/-! ### The local data of (IND) -/

section ind
variable {S : Sig} {y' : S.Y} {ι : Ix} (ag : Option S.Y → I) (G : Group I)
  (hy : ag none = ag (some y'))
include hy

theorem IND.followSpec :
    FollowSpec (IND.φ y' ι) IND.bk (fun _ => True) ag (IND.ag' ag) G (O := O) (K := K) (L := IND y' ι)
      (IND.Φ y' ι) where
  out l _ q' := by
    cases l with
    | merge child' other =>
      cases q' with
      | here => rfl
      | cons s q =>
        cases s with
        | dec j =>
          cases j with
          | inl c => exact Path.isOutcome_relabelBack _ q
          | inr i => exact Path.isOutcome_relabelBack _ q
  fol l _ σ' hΦ q' hq' := by
    cases l with
    | merge child' other =>
      cases q' with
      | here => rfl
      | cons s q =>
        cases s with
        | dec j =>
          obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hq'
          replace h1 : (!decide (ag none ∈ G) || decide (j = σ' none)) = true := h1
          cases j with
          | inl c =>
            have hq : (q.relabelBack (IND.φ y' ι)).follows ag G (IND.Φ y' ι σ') = true := by
              rw [Path.follows_relabelBack ag (IND.ag' ag) G (IND.hag ag) (IND.Φ y' ι σ') σ' q
                fun z hz => hΦ z (Occ.of_step (t := IND.T₁ child' other) (.dec (.inl c)) hz)]
              exact h2
            show ((!decide (ag none ∈ G) || decide (none = IND.Φ y' ι σ' none)) &&
              ((!decide (ag (some y') ∈ G) || decide (c = IND.Φ y' ι σ' (some y'))) &&
                (q.relabelBack (IND.φ y' ι)).follows ag G (IND.Φ y' ι σ'))) = true
            by_cases hm : ag none ∈ G
            · have hs : σ' none = .inl c := (by simpa [hm] using h1 : Sum.inl c = σ' none).symm
              obtain ⟨e1, e2⟩ := IND.Φ_none_of σ' c hs
              rw [e1, e2, hq]
              simp
            · have hm2 : ag (some y') ∉ G := hy ▸ hm
              rw [hq]
              simp [hm, hm2]
          | inr i =>
            have hq : (q.relabelBack (IND.φ y' ι)).follows ag G (IND.Φ y' ι σ') = true := by
              rw [Path.follows_relabelBack ag (IND.ag' ag) G (IND.hag ag) (IND.Φ y' ι σ') σ' q
                fun z hz => hΦ z (Occ.of_step (t := IND.T₁ child' other) (.dec (.inr i)) hz)]
              exact h2
            show ((!decide (ag none ∈ G) || decide (some i = IND.Φ y' ι σ' none)) &&
              (q.relabelBack (IND.φ y' ι)).follows ag G (IND.Φ y' ι σ')) = true
            by_cases hm : ag none ∈ G
            · have hs : σ' none = .inr i := (by simpa [hm] using h1 : Sum.inr i = σ' none).symm
              rw [IND.Φ_some_of σ' i hs, hq]
              simp
            · rw [hq]
              simp [hm]
  surj l _ σ' hΦ q hq hf := by
    cases l with
    | merge child' other =>
      cases q with
      | here => exact Bool.noConfusion hq
      | cons s q₀ =>
        cases s with
        | dec a =>
          obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hf
          cases a with
          | none =>
            cases q₀ with
            | here => exact Bool.noConfusion hq
            | cons s q₁ =>
              cases s with
              | dec c =>
                obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp h2
                refine ⟨.cons (.dec (.inl c)) q₁.relabelA, ?_, ?_⟩
                · show (Path.cons (.dec none) (.cons (.dec c) ((q₁.relabelA).relabelBack (IND.φ y' ι))) :
                    Path (IND.T₀ child' other)) = _
                  rw [Path.relabelBack_relabelA]
                · show ((!decide (ag none ∈ G) || decide (Sum.inl c = σ' none)) &&
                    (q₁.relabelA).follows (IND.ag' ag) G σ') = true
                  rw [← Path.follows_relabelBack ag (IND.ag' ag) G (IND.hag ag) (IND.Φ y' ι σ') σ'
                    q₁.relabelA
                    (fun z hz => hΦ z (Occ.of_step (t := IND.T₁ child' other) (.dec (.inl c)) hz)),
                    Path.relabelBack_relabelA]
                  refine (Bool.and_eq_true _ _).mpr ⟨?_, h4⟩
                  by_cases hm : ag none ∈ G
                  · have hm2 : ag (some y') ∈ G := hy ▸ hm
                    have e1 : none = IND.Φ y' ι σ' none := by simpa [hm] using h1
                    have e2 : c = IND.Φ y' ι σ' (some y') := by simpa [hm2] using h3
                    rw [IND.inl_of_Φ σ' c e1.symm e2.symm]
                    simp
                  · simp [hm]
          | some i =>
            refine ⟨.cons (.dec (.inr i)) q₀.relabelA, ?_, ?_⟩
            · show (Path.cons (.dec (some i)) ((q₀.relabelA).relabelBack (IND.φ y' ι)) :
                Path (IND.T₀ child' other)) = _
              rw [Path.relabelBack_relabelA]
            · show ((!decide (ag none ∈ G) || decide (Sum.inr i = σ' none)) &&
                (q₀.relabelA).follows (IND.ag' ag) G σ') = true
              rw [← Path.follows_relabelBack ag (IND.ag' ag) G (IND.hag ag) (IND.Φ y' ι σ') σ'
                q₀.relabelA
                (fun z hz => hΦ z (Occ.of_step (t := IND.T₁ child' other) (.dec (.inr i)) hz)),
                Path.relabelBack_relabelA]
              refine (Bool.and_eq_true _ _).mpr ⟨?_, h2⟩
              by_cases hm : ag none ∈ G
              · have e1 : some i = IND.Φ y' ι σ' none := by simpa [hm] using h1
                rw [IND.inr_of_Φ σ' i e1.symm]
                simp
              · simp [hm]

end ind

/-! ### Transfer of the invariance axioms -/

namespace RF
variable (R : RF K)

/-- an invariance axiom transfers to the correction as soon as every valid derivation has an
outcome correspondence -/
theorem nurCorrect_InvariantUnder (L : ∀ {S : Sig} {O : Type}, GTree S O K → GTree S O K → Type)
    (bk : ∀ {S : Sig} {O : Type} {t t' : GTree S O K}, L t t' → Path t' → Path t)
    (cond : ∀ (I O : Type) [DecidableEq I] (S : Sig), (S.Y → I) → Finset I →
      ∀ (T T' : GTree S O K), Ctx (SigHom.id S) L T T' → Prop)
    (hR : R.InvariantUnder L bk cond)
    (hc : ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (G : Group I)
      {T T' : GTree S O K}, T.WF → T'.WF → ∀ (h : Ctx (SigHom.id S) L T T'),
      cond I O S ag G T T' h → OutcomeCorr ag ag G (h.back bk)) :
    R.nurCorrect.InvariantUnder L bk cond := by
  intro I O _ S ag T T' hT hT' h ε _ G hcond q
  have hu : R.unavoidable ag T' ε G = R.unavoidable ag T ε G :=
    R.unavoidable_eq_of_corr ε (hc S ag G hT hT' h hcond)
      fun q' hq' => (hR S ag hT hT' h ε G hcond q').1 hq'
  refine ⟨fun hq => ?_, fun hq => (hR S ag hT hT' h ε G hcond q).2 hq⟩
  rw [nurCorrect_Rb, nurCorrect_Rb, hu, (hR S ag hT hT' h ε G hcond q).1 hq]

theorem nurCorrect_IOAci (hR : R.IOAci) : R.nurCorrect.IOAci :=
  R.nurCorrect_InvariantUnder _ _ _ hR fun S ag G _ _ _ _ h hcond =>
    Ctx.outcomeCorr (IOA.followSpec ag G) (fun _ => rfl) h (fun x hx => (hcond x hx).1)
      (fun _ _ _ => rfl) id (fun _ => rfl)

theorem nurCorrect_IATchn (hR : R.IATchn) : R.nurCorrect.IATchn :=
  R.nurCorrect_InvariantUnder _ _ _ hR fun S ag G _ _ _ _ h _ =>
    Ctx.outcomeCorr (IATchn.followSpec ag G) (fun _ => rfl) h (fun _ _ => trivial)
      (fun _ _ _ => rfl) id (fun _ => rfl)

theorem nurCorrect_IST (hR : R.IST) : R.nurCorrect.IST :=
  R.nurCorrect_InvariantUnder _ _ _ hR fun S ag G _ _ _ _ h _ =>
    Ctx.outcomeCorr (IST.followSpec ag G) (fun _ => rfl) h (fun _ _ => trivial)
      (fun _ _ _ => rfl) id (fun _ => rfl)

theorem nurCorrect_ICPs (hR : R.ICPs) : R.nurCorrect.ICPs :=
  R.nurCorrect_InvariantUnder _ _ _ hR fun S ag G _ _ _ _ h _ =>
    Ctx.outcomeCorr (ICP.followSpec ag G) (fun _ => rfl) h (fun _ _ => trivial)
      (fun _ _ _ => rfl) id (fun _ => rfl)

theorem nurCorrect_INA (hR : R.INA) : R.nurCorrect.INA :=
  R.nurCorrect_InvariantUnder _ _ _ hR fun S ag G _ _ _ _ h _ =>
    Ctx.outcomeCorr (INA.followSpec ag G) (fun _ => rfl) h (fun _ _ => trivial)
      (fun _ _ _ => rfl) id (fun _ => rfl)

theorem nurCorrect_INP (hR : R.INP) : R.nurCorrect.INP :=
  R.nurCorrect_InvariantUnder _ _ _ hR fun S ag G _ _ _ _ h _ =>
    Ctx.outcomeCorr (INP.followSpec ag G) (fun _ => rfl) h (fun _ _ => trivial)
      (fun _ _ _ => rfl) id (fun _ => rfl)

theorem nurCorrect_IATdec (hR : R.IATdec) : R.nurCorrect.IATdec := by
  intro I O _ S ι κ ag T T' hT hT' h ε _ G hc q
  have hu : R.unavoidable ag T' ε G = R.unavoidable ag T ε G :=
    R.unavoidable_eq_of_corr ε
      (Ctx.outcomeCorr (IATdec.followSpec ag G) (fun _ => rfl) h (fun _ _ => trivial)
        (fun _ _ _ => rfl) id (fun _ => rfl))
      fun q' hq' => (hR S ι κ ag hT hT' h ε G hc q').1 hq'
  refine ⟨fun hq => ?_, fun hq => (hR S ι κ ag hT hT' h ε G hc q).2 hq⟩
  rw [nurCorrect_Rb, nurCorrect_Rb, hu, (hR S ι κ ag hT hT' h ε G hc q).1 hq]

theorem nurCorrect_IAT (hR : R.IAT) : R.nurCorrect.IAT :=
  ⟨R.nurCorrect_IATchn hR.1, R.nurCorrect_IATdec hR.2⟩

theorem nurCorrect_IND (hR : R.IND) : R.nurCorrect.IND := by
  intro I O _ S y' ι ag T T' hT hT' h ε _ G hy hc1 hc2 hc3 hc4 hc5 q
  have hΦ : ∀ σ', ProfileAgrees (IND.φ y' ι) (IND.Φ y' ι) σ' T' := fun σ' z hz =>
    IND.Φ_of_ne σ' (fun e => (occ_iff_countLabel_ne_zero _ _).1 (e ▸ hz) hc4)
      (fun e => (occ_iff_countLabel_ne_zero _ _).1 (e ▸ hz) hc5)
  have hu : R.unavoidable (IND.ag' ag) T' ε G = R.unavoidable ag T ε G :=
    R.unavoidable_eq_of_corr ε
      (Ctx.outcomeCorr (IND.followSpec ag G hy) (IND.hag ag) h (fun _ _ => trivial) hΦ
        (IND.Ψ y' ι) (fun σ => IND.Φ_Ψ σ))
      fun q' hq' => (hR S y' ι ag hT hT' h ε G hy hc1 hc2 hc3 hc4 hc5 q').1 hq'
  refine ⟨fun hq => ?_, fun hq hloc => (hR S y' ι ag hT hT' h ε G hy hc1 hc2 hc3 hc4 hc5 q).2 hq hloc⟩
  rw [nurCorrect_Rb, nurCorrect_Rb, hu, (hR S y' ι ag hT hT' h ε G hy hc1 hc2 hc3 hc4 hc5 q).1 hq]

end RF

/-! ### The corrected variants -/

theorem odrsuw_gc_IOAci : (odrsuw_gc ℚ).IOAci := RF.nurCorrect_IOAci _ odrsuw_g_IOAci
theorem odrsuw_gc_IATchn : (odrsuw_gc ℚ).IATchn := RF.nurCorrect_IATchn _ odrsuw_g_IATchn
theorem odrsuw_gc_IATdec : (odrsuw_gc ℚ).IATdec := RF.nurCorrect_IATdec _ odrsuw_g_IATdec
theorem odrsuw_gc_IAT : (odrsuw_gc ℚ).IAT := RF.nurCorrect_IAT _ odrsuw_g_IAT
theorem odrsuw_gc_IST : (odrsuw_gc ℚ).IST := RF.nurCorrect_IST _ odrsuw_g_IST
theorem odrsuw_gc_ICPs : (odrsuw_gc ℚ).ICPs := RF.nurCorrect_ICPs _ odrsuw_g_ICPs
theorem odrsuw_gc_INA : (odrsuw_gc ℚ).INA := RF.nurCorrect_INA _ odrsuw_g_INA
theorem odrsuw_gc_INP : (odrsuw_gc ℚ).INP := RF.nurCorrect_INP _ odrsuw_g_INP
theorem odrsuw_gc_IND : (odrsuw_gc ℚ).IND := RF.nurCorrect_IND _ odrsuw_g_IND
theorem odrsuw_hc_IATdec (hmax : HasMax K) : (odrsuw_hc K).IATdec := RF.nurCorrect_IATdec _ (odrsuw_h_IATdec hmax)
theorem odrsuw_hc_IATchn (hmax : HasMax K) : (odrsuw_hc K).IATchn := RF.nurCorrect_IATchn _ (odrsuw_h_IATchn hmax)
theorem odrsuw_hc_IAT (hmax : HasMax K) : (odrsuw_hc K).IAT := RF.nurCorrect_IAT _ (odrsuw_h_IAT hmax)
theorem odrsuw_hc_IND (hmax : HasMax K) : (odrsuw_hc K).IND := RF.nurCorrect_IND _ (odrsuw_h_IND hmax)

end Responsibility

import Responsibility.Results.Prop2

set_option linter.unusedSectionVars false

/-!
# Transport along the label inclusion `S → S.addLabel ι`

The rewrites that change the signature ((IND), (CAM), (PAM)) relabel the context along
`S.addLabelHom ι : S → S.addLabel ι` (the inclusion `some` of labels, with identity action
maps) and use the fresh label `none` at the rewritten node.  This file provides

* resolutions and likelihoods across `GTree.relabel (S.addLabelHom ι)` (cast-free, since the
  action maps are identities);
* a simulation relation `DomΦ` relative to a *profile transport* `Φ` from profiles of the
  extended signature to profiles of the original one, its congruences and its lifting along
  `Ctx` derivations, and the value consequences (γ, λ, μ, influence) when `Φ` is surjective.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ι : Ix}

/-- pulling a profile of the extended signature back along `some` -/
def Profile.pullA (σ' : Profile (S.addLabel ι)) : Profile S := fun y => σ' (some y)

/-- resolutions along the relabelling -/
def Res.relabelA : {t : GTree S O K} → Res t → Res (t.relabel (S.addLabelHom ι))
  | .outcome _, _ => ()
  | .decision _ _, r => fun b => Res.relabelA (r b)
  | .ambiguity _ _, (i, r) => (i, fun j => Res.relabelA (r j))
  | .chance _ _ _, r => fun j => Res.relabelA (r j)

/-- resolutions back along the relabelling -/
def Res.relabelBackA : {t : GTree S O K} → Res (t.relabel (S.addLabelHom ι)) → Res t
  | .outcome _, _ => ()
  | .decision _ _, r' => fun b => Res.relabelBackA (r' b)
  | .ambiguity _ _, (i, r') => (i, fun j => Res.relabelBackA (r' j))
  | .chance _ _ _, r' => fun j => Res.relabelBackA (r' j)

section transport
variable (ag : OwnerMap S I) (ag' : (S.addLabel ι).Y → I) (G : Group I) (ε : Event O)
  [DecidablePred ε]

theorem like_relabelA (hag : ∀ y, ag' (some y) = ag y) (σ' τ' : Profile (S.addLabel ι)) :
    ∀ (t : GTree S O K) (r : Res t),
    like ag' G ε σ' τ' (t.relabel (S.addLabelHom ι)) r.relabelA =
      like ag G ε (Profile.pullA σ') (Profile.pullA τ') t r
  | .outcome _, _ => rfl
  | .decision y child, r => by
      show like ag' G ε σ' τ' (.decision (some y) fun b => (child b).relabel _)
        (fun b => (r b).relabelA) = _
      simp only [like]
      rw [hag y]
      exact like_relabelA hag σ' τ' (child _) (r _)
  | .ambiguity _ child, (i, r) => by
      show like ag' G ε σ' τ' (.ambiguity _ fun j => (child j).relabel _)
        (i, fun j => (r j).relabelA) = _
      simp only [like]
      exact like_relabelA hag σ' τ' (child i) (r i)
  | .chance _ p child, r => by
      show like ag' G ε σ' τ' (.chance _ p fun j => (child j).relabel _)
        (fun j => (r j).relabelA) = _
      simp only [like]
      congr 1
      exact List.map_congr_left fun i _ => by rw [like_relabelA hag σ' τ' (child i) (r i)]

theorem like_relabelBackA (hag : ∀ y, ag' (some y) = ag y) (σ' τ' : Profile (S.addLabel ι)) :
    ∀ (t : GTree S O K) (r' : Res (t.relabel (S.addLabelHom ι))),
    like ag' G ε σ' τ' (t.relabel (S.addLabelHom ι)) r' =
      like ag G ε (Profile.pullA σ') (Profile.pullA τ') t r'.relabelBackA
  | .outcome _, _ => rfl
  | .decision y child, r' => by
      show like ag' G ε σ' τ' (.decision (some y) fun b => (child b).relabel _) r' =
        like ag G ε _ _ (.decision y child) (fun b => (r' b).relabelBackA)
      simp only [like]
      rw [hag y]
      exact like_relabelBackA hag σ' τ' (child _) (r' _)
  | .ambiguity _ child, (i, r') => by
      show like ag' G ε σ' τ' (.ambiguity _ fun j => (child j).relabel _) (i, r') =
        like ag G ε _ _ (.ambiguity _ child) (i, fun j => (r' j).relabelBackA)
      simp only [like]
      exact like_relabelBackA hag σ' τ' (child i) (r' i)
  | .chance _ p child, r' => by
      show like ag' G ε σ' τ' (.chance _ p fun j => (child j).relabel _) r' =
        like ag G ε _ _ (.chance _ p child) (fun j => (r' j).relabelBackA)
      simp only [like]
      congr 1
      exact List.map_congr_left fun i _ => by rw [like_relabelBackA hag σ' τ' (child i) (r' i)]

/-- every scenario at a position of the relabelled tree is matched at the image position -/
theorem exists_res_relabelBack (hag : ∀ y, ag' (some y) = ag y) (σ' τ' : Profile (S.addLabel ι)) :
    ∀ {t : GTree S O K} (q : Path (t.relabel (S.addLabelHom ι))) (r' : Res q.subtree),
      ∃ r : Res (q.relabelBack (S.addLabelHom ι)).subtree,
        like ag' G ε σ' τ' q.subtree r' =
          like ag G ε (Profile.pullA σ') (Profile.pullA τ') _ r
  | .outcome o, .here, r' => ⟨(), by rfl⟩
  | .decision y child, .here, r' => ⟨r'.relabelBackA, like_relabelBackA ag ag' G ε hag σ' τ' _ r'⟩
  | .ambiguity _ _, .here, r' => ⟨r'.relabelBackA, like_relabelBackA ag ag' G ε hag σ' τ' _ r'⟩
  | .chance _ _ _, .here, r' => ⟨r'.relabelBackA, like_relabelBackA ag ag' G ε hag σ' τ' _ r'⟩
  | .decision _ child, .cons (.dec b) q, r' => exists_res_relabelBack hag σ' τ' q r'
  | .ambiguity _ child, .cons (.amb i) q, r' => exists_res_relabelBack hag σ' τ' q r'
  | .chance _ _ child, .cons (.chn i) q, r' => exists_res_relabelBack hag σ' τ' q r'

/-- and conversely -/
theorem exists_res_relabel (hag : ∀ y, ag' (some y) = ag y) (σ' τ' : Profile (S.addLabel ι)) :
    ∀ {t : GTree S O K} (q : Path (t.relabel (S.addLabelHom ι)))
      (r : Res (q.relabelBack (S.addLabelHom ι)).subtree), ∃ r' : Res q.subtree,
        like ag' G ε σ' τ' q.subtree r' =
          like ag G ε (Profile.pullA σ') (Profile.pullA τ') _ r
  | .outcome o, .here, r => ⟨(), by rfl⟩
  | .decision y child, .here, r => ⟨r.relabelA, like_relabelA ag ag' G ε hag σ' τ' _ r⟩
  | .ambiguity _ _, .here, r => ⟨r.relabelA, like_relabelA ag ag' G ε hag σ' τ' _ r⟩
  | .chance _ _ _, .here, r => ⟨r.relabelA, like_relabelA ag ag' G ε hag σ' τ' _ r⟩
  | .decision _ child, .cons (.dec b) q, r => exists_res_relabel hag σ' τ' q r
  | .ambiguity _ child, .cons (.amb i) q, r => exists_res_relabel hag σ' τ' q r
  | .chance _ _ child, .cons (.chn i) q, r => exists_res_relabel hag σ' τ' q r

/-- labels along `relabelBack` -/
theorem Path.label_relabelBack : ∀ {t : GTree S O K} (q : Path (t.relabel (S.addLabelHom ι))),
    q.subtree.label? = ((q.relabelBack (S.addLabelHom ι)).subtree.label?).map some
  | .outcome _, .here => rfl
  | .decision _ _, .here => rfl
  | .ambiguity _ _, .here => rfl
  | .chance _ _ _, .here => rfl
  | .decision _ _, .cons (.dec b) q => Path.label_relabelBack q
  | .ambiguity _ _, .cons (.amb i) q => Path.label_relabelBack q
  | .chance _ _ _, .cons (.chn i) q => Path.label_relabelBack q

/-- positions of the original tree, relabelled -/
def Path.relabelA : {t : GTree S O K} → Path t → Path (t.relabel (S.addLabelHom ι))
  | _, .here => .here
  | .decision _ _, .cons (.dec a) q => .cons (.dec a) q.relabelA
  | .ambiguity _ _, .cons (.amb i) q => .cons (.amb i) q.relabelA
  | .chance _ _ _, .cons (.chn i) q => .cons (.chn i) q.relabelA

theorem Path.relabelBack_relabelA : ∀ {t : GTree S O K} (q : Path t),
    (q.relabelA (ι := ι)).relabelBack (S.addLabelHom ι) = q
  | .outcome _, .here => rfl
  | .decision _ _, .here => rfl
  | .ambiguity _ _, .here => rfl
  | .chance _ _ _, .here => rfl
  | .decision _ _, .cons (.dec a) q => congrArg (Path.cons (.dec a)) (Path.relabelBack_relabelA q)
  | .ambiguity _ _, .cons (.amb i) q => congrArg (Path.cons (.amb i)) (Path.relabelBack_relabelA q)
  | .chance _ _ _, .cons (.chn i) q => congrArg (Path.cons (.chn i)) (Path.relabelBack_relabelA q)

theorem Path.label_relabelA : ∀ {t : GTree S O K} (q : Path t),
    (q.relabelA (ι := ι)).subtree.label? = q.subtree.label?.map some
  | .outcome _, .here => rfl
  | .decision _ _, .here => rfl
  | .ambiguity _ _, .here => rfl
  | .chance _ _ _, .here => rfl
  | .decision _ _, .cons (.dec a) q => Path.label_relabelA q
  | .ambiguity _ _, .cons (.amb i) q => Path.label_relabelA q
  | .chance _ _ _, .cons (.chn i) q => Path.label_relabelA q

/-! ### Simulation relative to a profile transport -/

/-- `t` simulates `t'` relative to `Φ`: every scenario of `t'` (profiles over the extended
signature) is matched by a scenario of `t` whose profiles are the transports -/
def DomΦ (Φ : Profile (S.addLabel ι) → Profile S) (t : GTree S O K) (t' : GTree (S.addLabel ι) O K) :
    Prop :=
  ∀ (τ' : Profile (S.addLabel ι)) (r' : Res t'), ∃ r : Res t, ∀ σ',
    like ag' G ε σ' τ' t' r' = like ag G ε (Φ σ') (Φ τ') t r

/-- the converse direction (the profiles of `t'` are still quantified first) -/
def DomΦ' (Φ : Profile (S.addLabel ι) → Profile S) (t : GTree S O K) (t' : GTree (S.addLabel ι) O K) :
    Prop :=
  ∀ (τ' : Profile (S.addLabel ι)) (r : Res t), ∃ r' : Res t', ∀ σ',
    like ag' G ε σ' τ' t' r' = like ag G ε (Φ σ') (Φ τ') t r

variable {ag ag' G ε} {Φ : Profile (S.addLabel ι) → Profile S}

theorem DomΦ.outcome (o : O) : DomΦ ag ag' G ε Φ (.outcome o : GTree S O K) (.outcome o) :=
  fun _ _ => ⟨(), fun _ => rfl⟩

theorem DomΦ'.outcome (o : O) : DomΦ' ag ag' G ε Φ (.outcome o : GTree S O K) (.outcome o) :=
  fun _ _ => ⟨(), fun _ => rfl⟩

theorem DomΦ.decision (y : S.Y) (hy : ag' (some y) = ag y) (hΦ : ∀ σ', Φ σ' y = σ' (some y))
    {child : S.Act y → GTree S O K} {child' : (S.addLabel ι).Act (some y) → GTree (S.addLabel ι) O K}
    (h : ∀ a, DomΦ ag ag' G ε Φ (child a) (child' a)) :
    DomΦ ag ag' G ε Φ (.decision y child) (.decision (some y) child') := by
  intro τ' r'
  choose r hr using fun a => h a τ' (r' a)
  refine ⟨r, fun σ' => ?_⟩
  simp only [like]
  rw [hy, hΦ, hΦ]
  exact hr _ σ'

theorem DomΦ'.decision (y : S.Y) (hy : ag' (some y) = ag y) (hΦ : ∀ σ', Φ σ' y = σ' (some y))
    {child : S.Act y → GTree S O K} {child' : (S.addLabel ι).Act (some y) → GTree (S.addLabel ι) O K}
    (h : ∀ a, DomΦ' ag ag' G ε Φ (child a) (child' a)) :
    DomΦ' ag ag' G ε Φ (.decision y child) (.decision (some y) child') := by
  intro τ' r
  choose r' hr using fun a => h a τ' (r a)
  refine ⟨r', fun σ' => ?_⟩
  simp only [like]
  rw [hy, hΦ, hΦ]
  exact hr _ σ'

theorem DomΦ.ambiguity {κ : Ix} {child : κ.T → GTree S O K} {child' : κ.T → GTree (S.addLabel ι) O K}
    (h : ∀ i, DomΦ ag ag' G ε Φ (child i) (child' i)) :
    DomΦ ag ag' G ε Φ (.ambiguity κ child) (.ambiguity κ child') := by
  rintro τ' ⟨i, r'⟩
  obtain ⟨r, hr⟩ := h i τ' (r' i)
  exact ⟨Res.extendAmb i r, fun σ' => by rw [like_extendAmb]; exact hr σ'⟩

theorem DomΦ'.ambiguity {κ : Ix} {child : κ.T → GTree S O K} {child' : κ.T → GTree (S.addLabel ι) O K}
    (h : ∀ i, DomΦ' ag ag' G ε Φ (child i) (child' i)) :
    DomΦ' ag ag' G ε Φ (.ambiguity κ child) (.ambiguity κ child') := by
  rintro τ' ⟨i, r⟩
  obtain ⟨r', hr⟩ := h i τ' (r i)
  exact ⟨Res.extendAmb i r', fun σ' => by rw [like_extendAmb]; exact hr σ'⟩

theorem DomΦ.chance {κ : Ix} (p : κ.T → K) {child : κ.T → GTree S O K}
    {child' : κ.T → GTree (S.addLabel ι) O K} (h : ∀ i, DomΦ ag ag' G ε Φ (child i) (child' i)) :
    DomΦ ag ag' G ε Φ (.chance κ p child) (.chance κ p child') := by
  intro τ' r'
  choose r hr using fun i => h i τ' (r' i)
  refine ⟨r, fun σ' => ?_⟩
  simp only [like]
  congr 1
  exact List.map_congr_left fun i _ => by rw [hr i σ']

theorem DomΦ'.chance {κ : Ix} (p : κ.T → K) {child : κ.T → GTree S O K}
    {child' : κ.T → GTree (S.addLabel ι) O K} (h : ∀ i, DomΦ' ag ag' G ε Φ (child i) (child' i)) :
    DomΦ' ag ag' G ε Φ (.chance κ p child) (.chance κ p child') := by
  intro τ' r
  choose r' hr using fun i => h i τ' (r i)
  refine ⟨r', fun σ' => ?_⟩
  simp only [like]
  congr 1
  exact List.map_congr_left fun i _ => by rw [hr i σ']

/-! ### Lifting along context derivations -/

variable {L : GTree S O K → GTree (S.addLabel ι) O K → Type}

/-- context nodes: `Φ` must agree with the pull-back on their labels (all labels `some z`
occurring in the new tree); well-formedness and uniqueness of the labels in `M` are threaded
to the local steps -/
theorem Ctx.domΦ (hag : ∀ y, ag' (some y) = ag y) (M : S.Y → Prop) :
    ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι) O K} (h : Ctx (S.addLabelHom ι) L T T'),
      (∀ σ' z, Occ (some z) T' → Φ σ' z = σ' (some z)) →
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM M t → DomΦ ag ag' G ε Φ t t') →
      T.WF → UniqM M T → DomΦ ag ag' G ε Φ T T'
  | _, _, .outcome o, _, _, _, _ => DomΦ.outcome o
  | _, _, .here l, _, hL, hwf, hU => hL l List.mem_cons_self hwf hU
  | _, _, .decision y hc, hΦ, hL, hwf, hU =>
      DomΦ.decision y (hag y) (fun σ' => hΦ σ' y ⟨.here, rfl⟩) fun a =>
        Ctx.domΦ hag M (hc a) (fun σ' z ⟨q, hq⟩ => hΦ σ' z ⟨.cons (.dec a) q, hq⟩)
          (fun l hl => hL l (List.mem_flatMap.2 ⟨a, Ix.mem_elems _ a, hl⟩)) (hwf.decision a)
          (hU.step (.dec a))
  | _, _, .ambiguity κ hc, hΦ, hL, hwf, hU =>
      DomΦ.ambiguity fun i =>
        Ctx.domΦ hag M (hc i) (fun σ' z hz => hΦ σ' z (Occ.of_step (.amb i) hz))
          (fun l hl => hL l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩)) (hwf.ambiguity i)
          (hU.step (.amb i))
  | _, _, .chance κ p hc, hΦ, hL, hwf, hU =>
      DomΦ.chance p fun i =>
        Ctx.domΦ hag M (hc i) (fun σ' z hz => hΦ σ' z (Occ.of_step (.chn i) hz))
          (fun l hl => hL l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩)) (hwf.chance.2.2 i)
          (hU.step (.chn i))

theorem Ctx.domΦ' (hag : ∀ y, ag' (some y) = ag y) (M : S.Y → Prop) :
    ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι) O K} (h : Ctx (S.addLabelHom ι) L T T'),
      (∀ σ' z, Occ (some z) T' → Φ σ' z = σ' (some z)) →
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM M t → DomΦ' ag ag' G ε Φ t t') →
      T.WF → UniqM M T → DomΦ' ag ag' G ε Φ T T'
  | _, _, .outcome o, _, _, _, _ => DomΦ'.outcome o
  | _, _, .here l, _, hL, hwf, hU => hL l List.mem_cons_self hwf hU
  | _, _, .decision y hc, hΦ, hL, hwf, hU =>
      DomΦ'.decision y (hag y) (fun σ' => hΦ σ' y ⟨.here, rfl⟩) fun a =>
        Ctx.domΦ' hag M (hc a) (fun σ' z ⟨q, hq⟩ => hΦ σ' z ⟨.cons (.dec a) q, hq⟩)
          (fun l hl => hL l (List.mem_flatMap.2 ⟨a, Ix.mem_elems _ a, hl⟩)) (hwf.decision a)
          (hU.step (.dec a))
  | _, _, .ambiguity κ hc, hΦ, hL, hwf, hU =>
      DomΦ'.ambiguity fun i =>
        Ctx.domΦ' hag M (hc i) (fun σ' z hz => hΦ σ' z (Occ.of_step (.amb i) hz))
          (fun l hl => hL l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩)) (hwf.ambiguity i)
          (hU.step (.amb i))
  | _, _, .chance κ p hc, hΦ, hL, hwf, hU =>
      DomΦ'.chance p fun i =>
        Ctx.domΦ' hag M (hc i) (fun σ' z hz => hΦ σ' z (Occ.of_step (.chn i) hz))
          (fun l hl => hL l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩)) (hwf.chance.2.2 i)
          (hU.step (.chn i))

variable (bk : ∀ {t : GTree S O K} {t' : GTree (S.addLabel ι) O K}, L t t' → Path t' → Path t)

/-- position-level lifting (at all positions) -/
theorem Ctx.domΦ_at (hag : ∀ y, ag' (some y) = ag y) (M : S.Y → Prop) :
    ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι) O K} (h : Ctx (S.addLabelHom ι) L T T'),
      (∀ σ' z, Occ (some z) T' → Φ σ' z = σ' (some z)) →
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM M t → DomΦ ag ag' G ε Φ t t') →
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM M t → ∀ q' : Path t',
        DomΦ ag ag' G ε Φ (bk l q').subtree q'.subtree) →
      T.WF → UniqM M T → ∀ q' : Path T', DomΦ ag ag' G ε Φ (h.back bk q').subtree q'.subtree
  | _, _, .outcome o, _, _, _, _, _, .here => DomΦ.outcome o
  | _, _, .here l, _, _, hpos, hwf, hU, q' => hpos l List.mem_cons_self hwf hU q'
  | _, _, .decision y hc, hΦ, hL, _, hwf, hU, .here => Ctx.domΦ hag M (.decision y hc) hΦ hL hwf hU
  | _, _, .decision y hc, hΦ, hL, hpos, hwf, hU, .cons (.dec b) q' =>
      Ctx.domΦ_at hag M (hc b) (fun σ' z ⟨q, hq⟩ => hΦ σ' z ⟨.cons (.dec b) q, hq⟩)
        (fun l hl => hL l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩))
        (fun l hl => hpos l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩)) (hwf.decision b)
        (hU.step (.dec b)) q'
  | _, _, .ambiguity κ hc, hΦ, hL, _, hwf, hU, .here => Ctx.domΦ hag M (.ambiguity κ hc) hΦ hL hwf hU
  | _, _, .ambiguity κ hc, hΦ, hL, hpos, hwf, hU, .cons (.amb i) q' =>
      Ctx.domΦ_at hag M (hc i) (fun σ' z hz => hΦ σ' z (Occ.of_step (.amb i) hz))
        (fun l hl => hL l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (fun l hl => hpos l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩)) (hwf.ambiguity i)
        (hU.step (.amb i)) q'
  | _, _, .chance κ p hc, hΦ, hL, _, hwf, hU, .here => Ctx.domΦ hag M (.chance κ p hc) hΦ hL hwf hU
  | _, _, .chance κ p hc, hΦ, hL, hpos, hwf, hU, .cons (.chn i) q' =>
      Ctx.domΦ_at hag M (hc i) (fun σ' z hz => hΦ σ' z (Occ.of_step (.chn i) hz))
        (fun l hl => hL l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (fun l hl => hpos l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩)) (hwf.chance.2.2 i)
        (hU.step (.chn i)) q'

theorem Ctx.domΦ_at' (hag : ∀ y, ag' (some y) = ag y) (M : S.Y → Prop) :
    ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι) O K} (h : Ctx (S.addLabelHom ι) L T T'),
      (∀ σ' z, Occ (some z) T' → Φ σ' z = σ' (some z)) →
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM M t → DomΦ' ag ag' G ε Φ t t') →
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM M t → ∀ q' : Path t',
        DomΦ' ag ag' G ε Φ (bk l q').subtree q'.subtree) →
      T.WF → UniqM M T → ∀ q' : Path T', DomΦ' ag ag' G ε Φ (h.back bk q').subtree q'.subtree
  | _, _, .outcome o, _, _, _, _, _, .here => DomΦ'.outcome o
  | _, _, .here l, _, _, hpos, hwf, hU, q' => hpos l List.mem_cons_self hwf hU q'
  | _, _, .decision y hc, hΦ, hL, _, hwf, hU, .here => Ctx.domΦ' hag M (.decision y hc) hΦ hL hwf hU
  | _, _, .decision y hc, hΦ, hL, hpos, hwf, hU, .cons (.dec b) q' =>
      Ctx.domΦ_at' hag M (hc b) (fun σ' z ⟨q, hq⟩ => hΦ σ' z ⟨.cons (.dec b) q, hq⟩)
        (fun l hl => hL l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩))
        (fun l hl => hpos l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩)) (hwf.decision b)
        (hU.step (.dec b)) q'
  | _, _, .ambiguity κ hc, hΦ, hL, _, hwf, hU, .here => Ctx.domΦ' hag M (.ambiguity κ hc) hΦ hL hwf hU
  | _, _, .ambiguity κ hc, hΦ, hL, hpos, hwf, hU, .cons (.amb i) q' =>
      Ctx.domΦ_at' hag M (hc i) (fun σ' z hz => hΦ σ' z (Occ.of_step (.amb i) hz))
        (fun l hl => hL l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (fun l hl => hpos l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩)) (hwf.ambiguity i)
        (hU.step (.amb i)) q'
  | _, _, .chance κ p hc, hΦ, hL, _, hwf, hU, .here => Ctx.domΦ' hag M (.chance κ p hc) hΦ hL hwf hU
  | _, _, .chance κ p hc, hΦ, hL, hpos, hwf, hU, .cons (.chn i) q' =>
      Ctx.domΦ_at' hag M (hc i) (fun σ' z hz => hΦ σ' z (Occ.of_step (.chn i) hz))
        (fun l hl => hL l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (fun l hl => hpos l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩)) (hwf.chance.2.2 i)
        (hU.step (.chn i)) q'

/-- labels along the back map: a context position of the new tree with label `some z` maps
to a position with label `z`, given the corresponding local fact -/
theorem Ctx.back_labelΦ :
    ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι) O K} (h : Ctx (S.addLabelHom ι) L T T'),
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → ∀ (q' : Path t') (z : S.Y),
        q'.subtree.label? = some (some z) → (bk l q').subtree.label? = some z) →
      ∀ (q' : Path T') (z : S.Y), q'.subtree.label? = some (some z) →
        (h.back bk q').subtree.label? = some z
  | _, _, .outcome _, _, .here, _, hy => by simp [GTree.label?] at hy
  | _, _, .here l, hl, q', z, hy => hl l List.mem_cons_self q' z hy
  | _, _, .decision y _, _, .here, z, hy => by
      show some y = some z
      exact Option.some.inj hy
  | _, _, .decision _ hc, hl, .cons (.dec b) q', z, hy =>
      Ctx.back_labelΦ (hc b) (fun l hl' => hl l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl'⟩)) q' z hy
  | _, _, .ambiguity _ _, _, .here, _, hy => by simp [GTree.label?] at hy
  | _, _, .ambiguity _ hc, hl, .cons (.amb i) q', z, hy =>
      Ctx.back_labelΦ (hc i) (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩)) q' z hy
  | _, _, .chance _ _ _, _, .here, _, hy => by simp [GTree.label?] at hy
  | _, _, .chance _ _ hc, hl, .cons (.chn i) q', z, hy =>
      Ctx.back_labelΦ (hc i) (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩)) q' z hy

/-- surjectivity of the back map on positions with a label satisfying `P` -/
theorem Ctx.back_surjΦ (P : S.Y → Prop) :
    ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι) O K} (h : Ctx (S.addLabelHom ι) L T T'),
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → ∀ (q : Path t) (z : S.Y), P z →
        q.subtree.label? = some z → ∃ q' : Path t', bk l q' = q ∧ q'.subtree.label? = some (some z)) →
      ∀ (q : Path T) (z : S.Y), P z → q.subtree.label? = some z →
        ∃ q' : Path T', h.back bk q' = q ∧ q'.subtree.label? = some (some z)
  | _, _, .outcome _, _, .here, _, _, hy => by simp [GTree.label?] at hy
  | _, _, .here l, hl, q, z, hP, hy => hl l List.mem_cons_self q z hP hy
  | _, _, .decision _ _, _, .here, _, _, hy => ⟨.here, rfl, by
      simp only [Path.subtree_here, GTree.label?, Option.some.injEq] at hy ⊢; rw [hy]; rfl⟩
  | _, _, .decision _ hc, hl, .cons (.dec b) q, z, hP, hy =>
      let ⟨q', hq', hy'⟩ := Ctx.back_surjΦ P (hc b)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl'⟩)) q z hP hy
      ⟨.cons (.dec b) q', congrArg _ hq', hy'⟩
  | _, _, .ambiguity _ _, _, .here, _, _, hy => by simp [GTree.label?] at hy
  | _, _, .ambiguity _ hc, hl, .cons (.amb i) q, z, hP, hy =>
      let ⟨q', hq', hy'⟩ := Ctx.back_surjΦ P (hc i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩)) q z hP hy
      ⟨.cons (.amb i) q', congrArg _ hq', hy'⟩
  | _, _, .chance _ _ _, _, .here, _, _, hy => by simp [GTree.label?] at hy
  | _, _, .chance _ _ hc, hl, .cons (.chn i) q, z, hP, hy =>
      let ⟨q', hq', hy'⟩ := Ctx.back_surjΦ P (hc i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩)) q z hP hy
      ⟨.cons (.chn i) q', congrArg _ hq', hy'⟩

/-! ### Consequences for the values -/

theorem pmin_comp_surj {S₁ S₂ : Sig} {Φ : Profile S₂ → Profile S₁} (hΦ : Function.Surjective Φ)
    (f : Profile S₁ → K) : pmin (fun σ' => f (Φ σ')) = pmin f := by
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := exists_pmin_eq f
    obtain ⟨σ', rfl⟩ := hΦ σ
    rw [hσ]
    exact pmin_le _ σ'
  · exact le_pmin fun σ' => pmin_le f (Φ σ')

theorem pmax_comp_surj {S₁ S₂ : Sig} {Φ : Profile S₂ → Profile S₁} (hΦ : Function.Surjective Φ)
    (f : Profile S₁ → K) : pmax (fun σ' => f (Φ σ')) = pmax f := by
  apply le_antisymm
  · exact pmax_le fun σ' => le_pmax f (Φ σ')
  · obtain ⟨σ, hσ⟩ := exists_pmax_eq f
    obtain ⟨σ', rfl⟩ := hΦ σ
    rw [hσ]
    exact le_pmax _ σ'

variable (ag ag' G ε)

theorem gammaT_eq_of_domΦ (hΦ : Function.Surjective Φ) {t : GTree S O K}
    {t' : GTree (S.addLabel ι) O K} (h : DomΦ ag ag' G ε Φ t t') (h' : DomΦ' ag ag' G ε Φ t t') :
    gammaT ag' G ε t' = gammaT ag G ε t := by
  unfold gammaT
  apply le_antisymm
  · refine le_pmin fun σ => le_pmin fun τ => le_rmin fun r => ?_
    obtain ⟨σ', rfl⟩ := hΦ σ
    obtain ⟨τ', rfl⟩ := hΦ τ
    obtain ⟨r', hr⟩ := h' τ' r
    calc (pmin fun σ' => pmin fun τ' => rmin t' fun r' => like ag' G ε σ' τ' t' r')
        ≤ pmin fun τ' => rmin t' fun r' => like ag' G ε σ' τ' t' r' := pmin_le _ σ'
      _ ≤ rmin t' fun r' => like ag' G ε σ' τ' t' r' := pmin_le _ τ'
      _ ≤ like ag' G ε σ' τ' t' r' := rmin_le _ r'
      _ = _ := hr σ'
  · refine le_pmin fun σ' => le_pmin fun τ' => le_rmin fun r' => ?_
    obtain ⟨r, hr⟩ := h τ' r'
    rw [hr σ']
    calc (pmin fun σ => pmin fun τ => rmin t fun r => like ag G ε σ τ t r)
        ≤ pmin fun τ => rmin t fun r => like ag G ε (Φ σ') τ t r := pmin_le _ _
      _ ≤ rmin t fun r => like ag G ε (Φ σ') (Φ τ') t r := pmin_le _ _
      _ ≤ _ := rmin_le _ r

/-- class-wise simulation relative to `Φ` -/
def ClsSimΦ (Φ : Profile (S.addLabel ι) → Profile S) (IM : InfoModel I S O K)
    (IM' : InfoModel I (S.addLabel ι) O K)
    (T : GTree S O K) (p : Path T) (T' : GTree (S.addLabel ι) O K) (p' : Path T') : Prop :=
  ∀ q' ∈ IM'.cls T' ag' G p', ∀ (τ' : Profile (S.addLabel ι)) (r' : Res q'.subtree),
    ∃ q ∈ IM.cls T ag G p, ∃ r : Res q.subtree, ∀ σ',
      like ag' G ε σ' τ' q'.subtree r' = like ag G ε (Φ σ') (Φ τ') q.subtree r

def ClsSimΦ' (Φ : Profile (S.addLabel ι) → Profile S) (IM : InfoModel I S O K)
    (IM' : InfoModel I (S.addLabel ι) O K)
    (T : GTree S O K) (p : Path T) (T' : GTree (S.addLabel ι) O K) (p' : Path T') : Prop :=
  ∀ q ∈ IM.cls T ag G p, ∀ (τ' : Profile (S.addLabel ι)) (r : Res q.subtree),
    ∃ q' ∈ IM'.cls T' ag' G p', ∃ r' : Res q'.subtree, ∀ σ',
      like ag' G ε σ' τ' q'.subtree r' = like ag G ε (Φ σ') (Φ τ') q.subtree r

variable {ag ag' G ε} {IM : InfoModel I S O K} {IM' : InfoModel I (S.addLabel ι) O K}
  {T : GTree S O K} {T' : GTree (S.addLabel ι) O K} {p : Path T} {p' : Path T'}

/-- the class relations for the owner model, from position-level simulation, label
preservation and surjectivity of a position map `f` -/
theorem clsSimΦ_ownerInfo (f : Path T' → Path T)
    (hpos : ∀ q', DomΦ ag ag' G ε Φ (f q').subtree q'.subtree)
    (hlab : ∀ (q' : Path T') (z : S.Y), q'.subtree.label? = some (some z) →
      (f q').subtree.label? = some z)
    (p' : Path T') {z : S.Y} (hp' : p'.subtree.label? = some (some z)) :
    ClsSimΦ ag ag' G ε Φ ownerInfo ownerInfo T (f p') T' p' := fun q' hq' τ' r' =>
  let ⟨r, hr⟩ := hpos q' τ' r'
  ⟨f q', (ownerInfo_mem_cls ag G (hlab p' z hp') (f q')).2
    (hlab q' z ((ownerInfo_mem_cls ag' G hp' q').1 hq')), r, hr⟩

theorem clsSimΦ_ownerInfo' (f : Path T' → Path T)
    (hpos : ∀ q', DomΦ' ag ag' G ε Φ (f q').subtree q'.subtree)
    (hlab : ∀ (q' : Path T') (z : S.Y), q'.subtree.label? = some (some z) →
      (f q').subtree.label? = some z)
    (hsurj : ∀ (q : Path T) (z : S.Y), Occ (some z) T' → q.subtree.label? = some z →
      ∃ q' : Path T', f q' = q ∧ q'.subtree.label? = some (some z))
    (p' : Path T') {z : S.Y} (hp' : p'.subtree.label? = some (some z)) :
    ClsSimΦ' ag ag' G ε Φ ownerInfo ownerInfo T (f p') T' p' := fun q hq τ' r => by
  obtain ⟨q', hq', hy'⟩ := hsurj q z ⟨p', hp'⟩ ((ownerInfo_mem_cls ag G (hlab p' z hp') q).1 hq)
  subst hq'
  obtain ⟨r', hr⟩ := hpos q' τ' r
  exact ⟨q', (ownerInfo_mem_cls ag' G hp' q').2 hy', r', hr⟩

theorem lam_eq_of_clsSimΦ (hΦ : Function.Surjective Φ) (h : ClsSimΦ ag ag' G ε Φ IM IM' T p T' p')
    (h' : ClsSimΦ' ag ag' G ε Φ IM IM' T p T' p') (σ' : Profile (S.addLabel ι)) :
    lam IM' ag' G ε T' p' σ' = lam IM ag G ε T p (Φ σ') := by
  unfold lam
  apply le_antisymm
  · refine pmax_le fun τ' => rmax_le fun r' => cmax_le IM' ag' G fun q' hq' => ?_
    obtain ⟨q, hq, r, hr⟩ := h q' hq' τ' (r'.restrict q')
    calc likeAt ag' G ε σ' τ' T' r' q' = like ag G ε (Φ σ') (Φ τ') q.subtree r := hr σ'
      _ = likeAt ag G ε (Φ σ') (Φ τ') T ((Res.default T).extend q r) q :=
          (likeAt_extend ag G ε _ _ _ q r).symm
      _ ≤ cmax IM ag G T p fun q₁ => likeAt ag G ε (Φ σ') (Φ τ') T ((Res.default T).extend q r) q₁ :=
          le_cmax IM ag G p _ hq
      _ ≤ rmax T fun r => cmax IM ag G T p fun q => likeAt ag G ε (Φ σ') (Φ τ') T r q := le_rmax _ _
      _ ≤ _ := le_pmax _ _
  · refine pmax_le fun τ => rmax_le fun r => cmax_le IM ag G fun q hq => ?_
    obtain ⟨τ', rfl⟩ := hΦ τ
    obtain ⟨q', hq', r', hr⟩ := h' q hq τ' (r.restrict q)
    calc likeAt ag G ε (Φ σ') (Φ τ') T r q = like ag' G ε σ' τ' q'.subtree r' := (hr σ').symm
      _ = likeAt ag' G ε σ' τ' T' ((Res.default T').extend q' r') q' :=
          (likeAt_extend ag' G ε _ _ _ q' r').symm
      _ ≤ cmax IM' ag' G T' p' fun q₁ =>
            likeAt ag' G ε σ' τ' T' ((Res.default T').extend q' r') q₁ := le_cmax IM' ag' G p' _ hq'
      _ ≤ rmax T' fun r' => cmax IM' ag' G T' p' fun q => likeAt ag' G ε σ' τ' T' r' q :=
          le_rmax _ _
      _ ≤ _ := le_pmax _ _

theorem mu_eq_of_clsSimΦ (hΦ : Function.Surjective Φ) (h : ClsSimΦ ag ag' G ε Φ IM IM' T p T' p')
    (h' : ClsSimΦ' ag ag' G ε Φ IM IM' T p T' p') :
    mu IM' ag' G ε T' p' = mu IM ag G ε T p := by
  unfold mu
  rw [pmin_congr fun σ' => lam_eq_of_clsSimΦ hΦ h h' σ']
  exact pmin_comp_surj hΦ _

/-- committing to an action at a label on which `Φ` commutes with `Function.update` -/
theorem muActDec_eq_of_clsSimΦ (hΦ : Function.Surjective Φ)
    (h : ClsSimΦ ag ag' G ε Φ IM IM' T p T' p') (h' : ClsSimΦ' ag ag' G ε Φ IM IM' T p T' p')
    (z : S.Y) (a : S.Act z)
    (hupd : ∀ σ', Φ (Function.update σ' (some z) a) = Function.update (Φ σ') z a) :
    muActDec IM' ag' G ε T' p' (some z) a = muActDec IM ag G ε T p z a := by
  unfold muActDec
  rw [pmin_congr fun σ' => lam_eq_of_clsSimΦ hΦ h h' _]
  rw [pmin_congr fun σ' => by rw [hupd σ']]
  exact pmin_comp_surj hΦ fun σ => lam IM ag G ε T p (Function.update σ z a)

theorem influence_eq_of_clsSimΦ (hΦ : Function.Surjective Φ)
    (h : ClsSimΦ ag ag' G ε Φ IM IM' T p T' p') (h' : ClsSimΦ' ag ag' G ε Φ IM IM' T p T' p') :
    influence IM' ag' G ε T' p' = influence IM ag G ε T p := by
  unfold influence
  apply le_antisymm
  · refine pmax_le fun τ' => rmax_le fun r' => cmax_le IM' ag' G fun q' hq' => ?_
    obtain ⟨q, hq, r, hr⟩ := h q' hq' τ' (r'.restrict q')
    have key : ∀ σ', likeAt ag' G ε σ' τ' T' r' q' =
        likeAt ag G ε (Φ σ') (Φ τ') T ((Res.default T).extend q r) q := fun σ' => by
      rw [likeAt_extend]; exact hr σ'
    calc (pmax fun σ' => likeAt ag' G ε σ' τ' T' r' q') - (pmin fun σ' => likeAt ag' G ε σ' τ' T' r' q')
        = (pmax fun σ => likeAt ag G ε σ (Φ τ') T ((Res.default T).extend q r) q) -
          (pmin fun σ => likeAt ag G ε σ (Φ τ') T ((Res.default T).extend q r) q) := by
          rw [pmax_congr key, pmin_congr key,
            pmax_comp_surj hΦ fun σ => likeAt ag G ε σ (Φ τ') T ((Res.default T).extend q r) q,
            pmin_comp_surj hΦ fun σ => likeAt ag G ε σ (Φ τ') T ((Res.default T).extend q r) q]
      _ ≤ cmax IM ag G T p fun q₁ =>
            (pmax fun σ => likeAt ag G ε σ (Φ τ') T ((Res.default T).extend q r) q₁) -
              (pmin fun σ => likeAt ag G ε σ (Φ τ') T ((Res.default T).extend q r) q₁) :=
          le_cmax IM ag G p _ hq
      _ ≤ rmax T fun r => cmax IM ag G T p fun q =>
            (pmax fun σ => likeAt ag G ε σ (Φ τ') T r q) - (pmin fun σ => likeAt ag G ε σ (Φ τ') T r q) :=
          le_rmax _ _
      _ ≤ _ := le_pmax _ _
  · refine pmax_le fun τ => rmax_le fun r => cmax_le IM ag G fun q hq => ?_
    obtain ⟨τ', rfl⟩ := hΦ τ
    obtain ⟨q', hq', r', hr⟩ := h' q hq τ' (r.restrict q)
    have key : ∀ σ', likeAt ag' G ε σ' τ' T' ((Res.default T').extend q' r') q' =
        likeAt ag G ε (Φ σ') (Φ τ') T r q := fun σ' => by
      rw [likeAt_extend]; exact hr σ'
    calc (pmax fun σ => likeAt ag G ε σ (Φ τ') T r q) - (pmin fun σ => likeAt ag G ε σ (Φ τ') T r q)
        = (pmax fun σ' => likeAt ag' G ε σ' τ' T' ((Res.default T').extend q' r') q') -
          (pmin fun σ' => likeAt ag' G ε σ' τ' T' ((Res.default T').extend q' r') q') := by
          rw [pmax_congr key, pmin_congr key,
            pmax_comp_surj hΦ fun σ => likeAt ag G ε σ (Φ τ') T r q,
            pmin_comp_surj hΦ fun σ => likeAt ag G ε σ (Φ τ') T r q]
      _ ≤ cmax IM' ag' G T' p' fun q₁ =>
            (pmax fun σ' => likeAt ag' G ε σ' τ' T' ((Res.default T').extend q' r') q₁) -
              (pmin fun σ' => likeAt ag' G ε σ' τ' T' ((Res.default T').extend q' r') q₁) :=
          le_cmax IM' ag' G p' _ hq'
      _ ≤ rmax T' fun r' => cmax IM' ag' G T' p' fun q =>
            (pmax fun σ' => likeAt ag' G ε σ' τ' T' r' q) - (pmin fun σ' => likeAt ag' G ε σ' τ' T' r' q) :=
          le_rmax _ _
      _ ≤ _ := le_pmax _ _

end transport

end Responsibility

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ι : Ix}

/-! ### Positions of relabelled trees -/

theorem Path.subtree_relabelBack {S' : Sig} (φ : SigHom S S') :
    ∀ {t : GTree S O K} (q : Path (t.relabel φ)), q.subtree = ((q.relabelBack φ).subtree).relabel φ
  | .outcome _, .here => rfl
  | .decision _ _, .here => rfl
  | .ambiguity _ _, .here => rfl
  | .chance _ _ _, .here => rfl
  | .decision _ _, .cons (.dec b) q => Path.subtree_relabelBack φ q
  | .ambiguity _ _, .cons (.amb i) q => Path.subtree_relabelBack φ q
  | .chance _ _ _, .cons (.chn i) q => Path.subtree_relabelBack φ q

theorem Occ.of_path {t : GTree S O K} {z : S.Y} : (p : Path t) → Occ z p.subtree → Occ z t
  | .here, h => h
  | .cons s p, h => Occ.of_step s (Occ.of_path p h)

theorem GTree.certain_relabelA (ε : Event O) [DecidablePred ε] :
    ∀ t : GTree S O K, (t.relabel (S.addLabelHom ι)).certain ε = t.certain ε
  | .outcome _ => rfl
  | .decision y child => by
      show ((S.act y).elems.all fun b => ((child b).relabel _).certain ε) =
        (S.act y).elems.all fun a => (child a).certain ε
      congr 1
      funext b
      exact GTree.certain_relabelA ε (child b)
  | .ambiguity κ child => by
      show (κ.elems.all fun i => ((child i).relabel _).certain ε) =
        κ.elems.all fun i => (child i).certain ε
      congr 1
      funext i
      exact GTree.certain_relabelA ε (child i)
  | .chance κ p child => by
      show (κ.elems.all fun i => ((child i).relabel _).certain ε) =
        κ.elems.all fun i => (child i).certain ε
      congr 1
      funext i
      exact GTree.certain_relabelA ε (child i)

theorem GTree.certain_decision_imp (ε : Event O) [DecidablePred ε] (y : S.Y)
    (child : S.Act y → GTree S O K) (a : S.Act y) (h : (GTree.decision y child).certain ε = true) :
    (child a).certain ε = true := by
  simp only [GTree.certain, List.all_eq_true] at h
  exact h a (Ix.mem_elems _ a)

/-- the target of a matching step of a relabelled tree -/
theorem relabel_step_target (t : GTree S O K) (t₁ : GTree (S.addLabel ι) O K)
    (e : t₁ = t.relabel (S.addLabelHom ι)) (s : Step t) (s₁ : Step t₁) {z : S.Y} {a : S.Act z}
    (hs : s.actAt = some ⟨z, a⟩) (hs₁ : s₁.actAt = some ⟨some z, a⟩) :
    s₁.target = s.target.relabel (S.addLabelHom ι) := by
  subst e
  cases s with
  | dec b =>
    cases s₁ with
    | dec b₁ =>
      simp only [Step.actAt, Option.some.injEq, Sigma.mk.injEq] at hs hs₁
      obtain ⟨rfl, hb⟩ := hs
      obtain ⟨-, hb₁⟩ := hs₁
      have : b₁ = b := (eq_of_heq hb₁).trans (eq_of_heq hb).symm
      subst this
      rfl
  | amb _ => simp [Step.actAt] at hs
  | chn _ => simp [Step.actAt] at hs

section certainty
variable {L : GTree S O K → GTree (S.addLabel ι) O K → Type} (ε : Event O) [DecidablePred ε]

theorem Ctx.certainΦ_eq :
    ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι) O K} (h : Ctx (S.addLabelHom ι) L T T'),
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → t.certain ε = t'.certain ε) →
      T.WF → T.certain ε = T'.certain ε
  | _, _, .outcome _, _, _ => rfl
  | _, _, .here l, hL, hwf => hL l List.mem_cons_self hwf
  | _, _, .decision y hc, hL, hwf => by
      show ((S.act y).elems.all fun a => _) = ((S.act y).elems.all fun b => _)
      congr 1
      funext b
      exact Ctx.certainΦ_eq (hc b) (fun l hl => hL l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩))
        (hwf.decision b)
  | _, _, .ambiguity κ hc, hL, hwf => by
      show (κ.elems.all fun i => _) = (κ.elems.all fun i => _)
      congr 1
      funext i
      exact Ctx.certainΦ_eq (hc i) (fun l hl => hL l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (hwf.ambiguity i)
  | _, _, .chance κ p hc, hL, hwf => by
      show (κ.elems.all fun i => _) = (κ.elems.all fun i => _)
      congr 1
      funext i
      exact Ctx.certainΦ_eq (hc i) (fun l hl => hL l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (hwf.chance.2.2 i)

variable (bk : ∀ {t : GTree S O K} {t' : GTree (S.addLabel ι) O K}, L t t' → Path t' → Path t)

theorem Ctx.certainΦ_at :
    ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι) O K} (h : Ctx (S.addLabelHom ι) L T T'),
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → t.certain ε = t'.certain ε) →
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF →
        ∀ q' : Path t', (bk l q').subtree.certain ε = q'.subtree.certain ε) →
      T.WF → ∀ q' : Path T', (h.back bk q').subtree.certain ε = q'.subtree.certain ε
  | _, _, .outcome _, _, _, _, .here => rfl
  | _, _, .here l, _, hpos, hwf, q' => hpos l List.mem_cons_self hwf q'
  | _, _, .decision y hc, hroot, _, hwf, .here => Ctx.certainΦ_eq ε (.decision y hc) hroot hwf
  | _, _, .decision y hc, hroot, hpos, hwf, .cons (.dec b) q' =>
      Ctx.certainΦ_at (hc b) (fun l hl => hroot l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩))
        (fun l hl => hpos l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩)) (hwf.decision b) q'
  | _, _, .ambiguity κ hc, hroot, _, hwf, .here => Ctx.certainΦ_eq ε (.ambiguity κ hc) hroot hwf
  | _, _, .ambiguity κ hc, hroot, hpos, hwf, .cons (.amb i) q' =>
      Ctx.certainΦ_at (hc i) (fun l hl => hroot l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (fun l hl => hpos l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩)) (hwf.ambiguity i) q'
  | _, _, .chance κ p hc, hroot, _, hwf, .here => Ctx.certainΦ_eq ε (.chance κ p hc) hroot hwf
  | _, _, .chance κ p hc, hroot, hpos, hwf, .cons (.chn i) q' =>
      Ctx.certainΦ_at (hc i) (fun l hl => hroot l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (fun l hl => hpos l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩)) (hwf.chance.2.2 i) q'

end certainty

/-- positions carrying a label that no context node can carry are local positions -/
theorem Ctx.mem_localPositions_of_label {S' : Sig} {φ : SigHom S S'}
    {L : GTree S O K → GTree S' O K → Type} (w : S'.Y) (hw : ∀ y, φ.f y ≠ w) :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (h : Ctx φ L T T'),
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → ∀ q' : Path t',
        q'.subtree.label? = some w → q' = .here) →
      ∀ q' : Path T', q'.subtree.label? = some w → q' ∈ h.localPositions
  | _, _, .outcome _, _, .here, hq => by simp [GTree.label?] at hq
  | _, _, .here l, hL, q', hq => by
      rw [hL l List.mem_cons_self q' hq]
      exact List.mem_singleton_self _
  | _, _, .decision y _, _, .here, hq => by
      simp only [Path.subtree_here, GTree.label?, Option.some.injEq] at hq
      exact absurd hq (hw y)
  | _, _, .decision _ hc, hL, .cons (.dec b) q', hq =>
      List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, List.mem_map.2 ⟨q',
        Ctx.mem_localPositions_of_label w hw (hc b)
          (fun l hl => hL l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩)) q' hq, rfl⟩⟩
  | _, _, .ambiguity _ _, _, .here, hq => by simp [GTree.label?] at hq
  | _, _, .ambiguity _ hc, hL, .cons (.amb i) q', hq =>
      List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, List.mem_map.2 ⟨q',
        Ctx.mem_localPositions_of_label w hw (hc i)
          (fun l hl => hL l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩)) q' hq, rfl⟩⟩
  | _, _, .chance _ _ _, _, .here, hq => by simp [GTree.label?] at hq
  | _, _, .chance _ _ hc, hL, .cons (.chn i) q', hq =>
      List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, List.mem_map.2 ⟨q',
        Ctx.mem_localPositions_of_label w hw (hc i)
          (fun l hl => hL l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩)) q' hq, rfl⟩⟩

end Responsibility

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ι : Ix}

/-! ### Simulation of a relabelled subtree -/

section relabel
variable {ag : OwnerMap S I} {ag' : (S.addLabel ι).Y → I} {G : Group I} {ε : Event O}
  [DecidablePred ε] {Φ : Profile (S.addLabel ι) → Profile S}

/-- a tree simulates its relabelling relative to any `Φ` agreeing with the pull-back on the
labels of the tree -/
theorem DomΦ.relabel (hag : ∀ y, ag' (some y) = ag y) (t : GTree S O K)
    (hΦ : ∀ σ' z, Occ z t → Φ σ' z = σ' (some z)) :
    DomΦ ag ag' G ε Φ t (t.relabel (S.addLabelHom ι)) := fun τ' r' =>
  ⟨r'.relabelBackA, fun σ' => by
    rw [like_relabelBackA ag ag' G ε hag σ' τ' t r']
    exact like_congr_labels ag G ε t (fun z hz => ⟨(hΦ σ' z hz).symm, (hΦ τ' z hz).symm⟩) _⟩

theorem DomΦ'.relabel (hag : ∀ y, ag' (some y) = ag y) (t : GTree S O K)
    (hΦ : ∀ σ' z, Occ z t → Φ σ' z = σ' (some z)) :
    DomΦ' ag ag' G ε Φ t (t.relabel (S.addLabelHom ι)) := fun τ' r =>
  ⟨r.relabelA, fun σ' => by
    rw [like_relabelA ag ag' G ε hag σ' τ' t r]
    exact like_congr_labels ag G ε t (fun z hz => ⟨(hΦ σ' z hz).symm, (hΦ τ' z hz).symm⟩) _⟩

end relabel

/-! ### Forward responsibility across the label inclusion -/

theorem stepMax_congr_decΦ {T : GTree S O K} {T' : GTree (S.addLabel ι) O K}
    (Δ : (q : Path T) → Step q.subtree → K) (Δ' : (q : Path T') → Step q.subtree → K)
    (p : Path T) (p' : Path T') {z : S.Y} (hp : p.subtree.label? = some z)
    (hp' : p'.subtree.label? = some (some z))
    (hΔ : ∀ (s : Step p.subtree) (s' : Step p'.subtree) (a : S.Act z), s.actAt = some ⟨z, a⟩ →
      s'.actAt = some ⟨some z, a⟩ → Δ p s = Δ' p' s') :
    stepMax T Δ p = stepMax T' Δ' p' := by
  choose sT hsT using fun a => GTree.exists_step_of_label hp a
  exact (stepMax_eq_lmax_act' Δ p (fun a => Δ p (sT a)) hp
      (fun s a hs => congrArg (Δ p) (Step.eq_of_actAt_some hs (hsT a)))).trans
    (stepMax_eq_lmax_act' Δ' p' (fun a => Δ p (sT a)) hp'
      (fun s' a hs' => (hΔ (sT a) s' a (hsT a) hs').symm)).symm

/-! ### Singleton information classes and the isolated minimax value -/

section mmT
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

/-- the minimax likelihood of a tree seen in isolation (singleton information class) -/
def mmT (t : GTree S O K) : K := pmin fun σ => pmax fun τ => rmax t fun r => like ag G ε σ τ t r

theorem rmax_restrict {T : GTree S O K} (p : Path T) (f : Res p.subtree → K) :
    rmax T (fun r => f (r.restrict p)) = rmax p.subtree f := by
  apply le_antisymm
  · exact rmax_le fun r => le_rmax f (r.restrict p)
  · obtain ⟨r, hr⟩ := exists_rmax_eq f
    rw [hr]
    calc f r = f (((Res.default T).extend p r).restrict p) := by rw [Res.restrict_extend]
      _ ≤ _ := le_rmax (fun r => f (r.restrict p)) _

theorem rmax_decision_proj {y : S.Y} {child : S.Act y → GTree S O K} (a : S.Act y)
    (f : Res (child a) → K) :
    rmax (GTree.decision y child) (fun r : (b : S.Act y) → Res (child b) => f (r a)) =
      rmax (child a) f := by
  apply le_antisymm
  · exact rmax_le fun r : (b : S.Act y) → Res (child b) => le_rmax f (r a)
  · obtain ⟨r, hr⟩ := exists_rmax_eq f
    rw [hr]
    have h1 := le_rmax (fun r : (b : S.Act y) → Res (child b) => f (r a)) (Res.extendDec a r)
    rw [Res.extendDec_self] at h1
    exact h1

theorem cmax_singleton {T : GTree S O K} (IM : InfoModel I S O K) {p : Path T}
    (hp : ∀ q ∈ IM.cls T ag G p, q = p) (f : Path T → K) : cmax IM ag G T p f = f p :=
  le_antisymm (cmax_le IM ag G fun q hq => by rw [hp q hq]) (self_le_cmax IM ag G p f)

theorem ownerInfo_cls_singleton {M : S.Y → Prop} {T : GTree S O K} (hU : UniqM M T) {p : Path T}
    {y : S.Y} (hp : p.subtree.label? = some y) (hy : M y) :
    ∀ q ∈ (ownerInfo : InfoModel I S O K).cls T ag G p, q = p :=
  fun q hq => hU y hy q p ((ownerInfo_mem_cls ag G hp q).1 hq) hp

theorem mu_eq_mmT {T : GTree S O K} (p : Path T)
    (hp : ∀ q ∈ (ownerInfo : InfoModel I S O K).cls T ag G p, q = p) :
    mu ownerInfo ag G ε T p = mmT ag G ε p.subtree := by
  unfold mu lam mmT
  refine pmin_congr fun σ => pmax_congr fun τ => ?_
  rw [rmax_congr fun r => cmax_singleton ag G ownerInfo hp _]
  exact rmax_restrict p fun r => like ag G ε σ τ p.subtree r

theorem muActDec_eq_mmT {T : GTree S O K} (hT : T.WF) (p : Path T)
    (hp : ∀ q ∈ (ownerInfo : InfoModel I S O K).cls T ag G p, q = p) {z : S.Y}
    {child : S.Act z → GTree S O K} (hpt : p.subtree = .decision z child) (hz : ag z ∈ G)
    (a : S.Act z) : muActDec ownerInfo ag G ε T p z a = mmT ag G ε (child a) := by
  have hwf := hT.subtree p
  rw [hpt] at hwf
  have hocc : ¬ Occ z (child a) := fun h =>
    (occ_iff_countLabel_ne_zero z _).1 h (hwf.countLabel_child a)
  unfold muActDec lam mmT
  refine pmin_congr fun σ => pmax_congr fun τ => ?_
  rw [rmax_congr fun r => cmax_singleton ag G ownerInfo hp _]
  rw [show (rmax T fun r => likeAt ag G ε (Function.update σ z a) τ T r p) =
      rmax p.subtree fun r => like ag G ε (Function.update σ z a) τ p.subtree r from
    rmax_restrict p _]
  rw [hpt, ← rmax_decision_proj a fun r => like ag G ε σ τ (child a) r]
  refine rmax_congr fun r => ?_
  simp only [like]
  rw [if_pos hz, Function.update_self]
  exact like_congr_labels ag G ε (child a)
    (fun y hy => ⟨Function.update_of_ne (fun h : y = z => hocc (h ▸ hy)) _ _, rfl⟩) (r a)

variable {ag G ε}

theorem mmT_eq_of_domΦ {ag' : (S.addLabel ι).Y → I} {Φ : Profile (S.addLabel ι) → Profile S}
    (hΦ : Function.Surjective Φ) {t : GTree S O K} {t' : GTree (S.addLabel ι) O K}
    (h : DomΦ ag ag' G ε Φ t t') (h' : DomΦ' ag ag' G ε Φ t t') :
    mmT ag' G ε t' = mmT ag G ε t := by
  unfold mmT
  apply le_antisymm
  · refine le_pmin fun σ => ?_
    obtain ⟨σ', rfl⟩ := hΦ σ
    refine (pmin_le _ σ').trans (pmax_le fun τ' => rmax_le fun r' => ?_)
    obtain ⟨r, hr⟩ := h τ' r'
    rw [hr σ']
    exact (le_rmax _ r).trans (le_pmax _ (Φ τ'))
  · refine le_pmin fun σ' => ?_
    refine (pmin_le _ (Φ σ')).trans (pmax_le fun τ => rmax_le fun r => ?_)
    obtain ⟨τ', rfl⟩ := hΦ τ
    obtain ⟨r', hr⟩ := h' τ' r
    rw [← hr σ']
    exact (le_rmax _ r').trans (le_pmax _ τ')

end mmT

end Responsibility

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ι : Ix}

section steps
variable {ag : OwnerMap S I} {ag' : (S.addLabel ι).Y → I} {G : Group I} {ε : Event O}
  [DecidablePred ε] {Φ : Profile (S.addLabel ι) → Profile S}
  {L : GTree S O K → GTree (S.addLabel ι) O K → Type}
  (bk : ∀ {t : GTree S O K} {t' : GTree (S.addLabel ι) O K}, L t t' → Path t' → Path t)

/-- matching decision steps at corresponding positions have simulating targets -/
theorem Ctx.stepΦ_at (hag : ∀ y, ag' (some y) = ag y) (M : S.Y → Prop) :
    ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι) O K} (h : Ctx (S.addLabelHom ι) L T T'),
      (∀ σ' z, Occ (some z) T' → Φ σ' z = σ' (some z)) →
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM M t → DomΦ ag ag' G ε Φ t t') →
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM M t → DomΦ' ag ag' G ε Φ t t') →
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM M t →
        ∀ (q' : Path t') (s' : Step q'.subtree) (s : Step (bk l q').subtree) (z : S.Y)
          (a : S.Act z), s.actAt = some ⟨z, a⟩ → s'.actAt = some ⟨some z, a⟩ →
          DomΦ ag ag' G ε Φ s.target s'.target ∧ DomΦ' ag ag' G ε Φ s.target s'.target) →
      T.WF → UniqM M T →
      ∀ (q' : Path T') (s' : Step q'.subtree) (s : Step (h.back bk q').subtree) (z : S.Y)
        (a : S.Act z), s.actAt = some ⟨z, a⟩ → s'.actAt = some ⟨some z, a⟩ →
        DomΦ ag ag' G ε Φ s.target s'.target ∧ DomΦ' ag ag' G ε Φ s.target s'.target
  | _, _, .outcome _, _, _, _, _, _, _, .here, s', _, _, _, _, _ => by cases s'
  | _, _, .here l, _, _, _, hstep, hwf, hU, q', s', s, z, a, hs, hs' =>
      hstep l List.mem_cons_self hwf hU q' s' s z a hs hs'
  | _, _, .decision y₀ hc, hΦ, hroot, hroot', _, hwf, hU, .here, s', s, _, _, hs, hs' => by
      cases s' with
      | dec b' =>
        cases s with
        | dec b =>
          simp only [Step.actAt, Option.some.injEq, Sigma.mk.injEq] at hs hs'
          obtain ⟨rfl, hb⟩ := hs
          have hb' : b = b' := (eq_of_heq hb).trans (eq_of_heq hs'.2).symm
          subst hb'
          exact ⟨Ctx.domΦ hag M (hc b) (fun σ' z ⟨q, hq⟩ => hΦ σ' z ⟨.cons (.dec b) q, hq⟩)
              (fun l hl => hroot l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩))
              (hwf.decision b) (hU.step (.dec b)),
            Ctx.domΦ' hag M (hc b) (fun σ' z ⟨q, hq⟩ => hΦ σ' z ⟨.cons (.dec b) q, hq⟩)
              (fun l hl => hroot' l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩))
              (hwf.decision b) (hU.step (.dec b))⟩
  | _, _, .decision _ hc, hΦ, hroot, hroot', hstep, hwf, hU, .cons (.dec b) q', s', s, z, a, hs, hs' =>
      Ctx.stepΦ_at hag M (hc b) (fun σ' z hz => hΦ σ' z (Occ.of_step (.dec b) hz))
        (fun l hl => hroot l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩))
        (fun l hl => hroot' l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩))
        (fun l hl => hstep l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩))
        (hwf.decision b) (hU.step (.dec b)) q' s' s z a hs hs'
  | _, _, .ambiguity _ _, _, _, _, _, _, _, .here, s', _, _, _, _, hs' => by
      cases s'; simp [Step.actAt] at hs'
  | _, _, .ambiguity _ hc, hΦ, hroot, hroot', hstep, hwf, hU, .cons (.amb i) q', s', s, z, a, hs, hs' =>
      Ctx.stepΦ_at hag M (hc i) (fun σ' z hz => hΦ σ' z (Occ.of_step (.amb i) hz))
        (fun l hl => hroot l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (fun l hl => hroot' l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (fun l hl => hstep l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (hwf.ambiguity i) (hU.step (.amb i)) q' s' s z a hs hs'
  | _, _, .chance _ _ _, _, _, _, _, _, _, .here, s', _, _, _, _, hs' => by
      cases s'; simp [Step.actAt] at hs'
  | _, _, .chance _ _ hc, hΦ, hroot, hroot', hstep, hwf, hU, .cons (.chn i) q', s', s, z, a, hs, hs' =>
      Ctx.stepΦ_at hag M (hc i) (fun σ' z hz => hΦ σ' z (Occ.of_step (.chn i) hz))
        (fun l hl => hroot l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (fun l hl => hroot' l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (fun l hl => hstep l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (hwf.chance.2.2 i) (hU.step (.chn i)) q' s' s z a hs hs'

end steps

end Responsibility

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ι : Ix}

/-! ### Inequalities without surjectivity, and further helpers -/

theorem Profile.pullA_surj :
    Function.Surjective (Profile.pullA : Profile (S.addLabel ι) → Profile S) := fun σ =>
  ⟨fun z => match z with
    | none => ι.default
    | some w => σ w, funext fun _ => rfl⟩

/-- extend a profile by an action at the fresh label -/
def Profile.liftA (τ : Profile S) (d : ι.T) : Profile (S.addLabel ι) := fun z => match z with
  | none => d
  | some w => τ w

theorem Path.label_relabel_ne_none {t : GTree S O K} (q : Path (t.relabel (S.addLabelHom ι)))
    (hq : q.subtree.label? = some none) : False := by
  rw [Path.label_relabelBack] at hq
  obtain ⟨w, -, hw⟩ := Option.map_eq_some_iff.1 hq
  cases hw

theorem Step.target_eq_of_actAt {t : GTree S O K} {z : S.Y} {child : S.Act z → GTree S O K}
    (e : t = .decision z child) (s : Step t) {a : S.Act z} (hs : s.actAt = some ⟨z, a⟩) :
    s.target = child a := by
  subst e
  cases s with
  | dec b =>
    simp only [Step.actAt, Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hs
    subst hs
    rfl

/-- the local step at a local position -/
theorem Ctx.exists_of_mem_localPositions {S' : Sig} {φ : SigHom S S'}
    {L : GTree S O K → GTree S' O K → Type}
    (bk : ∀ {t : GTree S O K} {t' : GTree S' O K}, L t t' → Path t' → Path t)
    (hbk : ∀ {t t'} (l : L t t'), bk l .here = .here) :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (h : Ctx φ L T T') (q : Path T'), q ∈ h.localPositions →
      ∃ (t : GTree S O K) (t' : GTree S' O K) (l : L t t'), ⟨t, t', l⟩ ∈ h.locals ∧
        q.subtree = t' ∧ (h.back bk q).subtree = t
  | _, _, .outcome _, q, hq => by simp [Ctx.localPositions] at hq
  | _, _, .here l, q, hq => by
      rw [Ctx.localPositions, List.mem_singleton] at hq
      subst hq
      exact ⟨_, _, l, List.mem_cons_self, rfl, by
        show (bk l .here).subtree = _
        rw [hbk]
        rfl⟩
  | _, _, .decision y hc, q, hq => by
      obtain ⟨b, -, hq₂⟩ := List.mem_flatMap.1 hq
      obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.1 hq₂
      obtain ⟨t, t', l, hl, e1, e2⟩ := Ctx.exists_of_mem_localPositions bk hbk (hc b) q₁ hq₁
      exact ⟨t, t', l, List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩, e1, e2⟩
  | _, _, .ambiguity κ hc, q, hq => by
      obtain ⟨i, -, hq₂⟩ := List.mem_flatMap.1 hq
      obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.1 hq₂
      obtain ⟨t, t', l, hl, e1, e2⟩ := Ctx.exists_of_mem_localPositions bk hbk (hc i) q₁ hq₁
      exact ⟨t, t', l, List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩, e1, e2⟩
  | _, _, .chance κ p hc, q, hq => by
      obtain ⟨i, -, hq₂⟩ := List.mem_flatMap.1 hq
      obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.1 hq₂
      obtain ⟨t, t', l, hl, e1, e2⟩ := Ctx.exists_of_mem_localPositions bk hbk (hc i) q₁ hq₁
      exact ⟨t, t', l, List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩, e1, e2⟩

section ineq
variable {ag : OwnerMap S I} {ag' : (S.addLabel ι).Y → I} {G : Group I} {ε : Event O}
  [DecidablePred ε] {Φ : Profile (S.addLabel ι) → Profile S}

theorem gammaT_le_of_domΦ {t : GTree S O K} {t' : GTree (S.addLabel ι) O K}
    (h : DomΦ ag ag' G ε Φ t t') : gammaT ag G ε t ≤ gammaT ag' G ε t' := by
  unfold gammaT
  refine le_pmin fun σ' => le_pmin fun τ' => le_rmin fun r' => ?_
  obtain ⟨r, hr⟩ := h τ' r'
  rw [hr σ']
  exact ((pmin_le _ (Φ σ')).trans (pmin_le _ (Φ τ'))).trans (rmin_le _ r)

variable (ag ag' G ε) in
/-- for every profile of the new tree, every scenario of the old tree is matched by a
scenario of the new one (the others' profile is arbitrary) -/
def DomΦ'' (Φ : Profile (S.addLabel ι) → Profile S) (t : GTree S O K) (t' : GTree (S.addLabel ι) O K) :
    Prop :=
  ∀ (σ' : Profile (S.addLabel ι)) (τ : Profile S) (r : Res t),
    ∃ (τ' : Profile (S.addLabel ι)) (r' : Res t'), like ag' G ε σ' τ' t' r' = like ag G ε (Φ σ') τ t r

theorem mmT_le_of_domΦ'' {t : GTree S O K} {t' : GTree (S.addLabel ι) O K}
    (h : DomΦ'' ag ag' G ε Φ t t') : mmT ag G ε t ≤ mmT ag' G ε t' := by
  unfold mmT
  refine le_pmin fun σ' => (pmin_le _ (Φ σ')).trans (pmax_le fun τ => rmax_le fun r => ?_)
  obtain ⟨τ', r', hr⟩ := h σ' τ r
  rw [← hr]
  exact (le_rmax _ r').trans (le_pmax _ τ')

variable {IM : InfoModel I S O K} {IM' : InfoModel I (S.addLabel ι) O K}
  {T : GTree S O K} {T' : GTree (S.addLabel ι) O K} {p : Path T} {p' : Path T'}

theorem clsSimΦ_of_singleton (hs' : ∀ q' ∈ IM'.cls T' ag' G p', q' = p')
    (hd : DomΦ ag ag' G ε Φ p.subtree p'.subtree) :
    ClsSimΦ ag ag' G ε Φ IM IM' T p T' p' := fun q' hq' τ' r' => by
  obtain rfl := hs' q' hq'
  obtain ⟨r, hr⟩ := hd τ' r'
  exact ⟨p, IM.self_mem T ag G p, r, hr⟩

theorem influence_le_of_clsSimΦ (h : ClsSimΦ ag ag' G ε Φ IM IM' T p T' p') :
    influence IM' ag' G ε T' p' ≤ influence IM ag G ε T p := by
  unfold influence
  refine pmax_le fun τ' => rmax_le fun r' => cmax_le IM' ag' G fun q' hq' => ?_
  obtain ⟨q, hq, r, hr⟩ := h q' hq' τ' (r'.restrict q')
  have key : ∀ σ', likeAt ag' G ε σ' τ' T' r' q' =
      likeAt ag G ε (Φ σ') (Φ τ') T ((Res.default T).extend q r) q := fun σ' => by
    rw [likeAt_extend]; exact hr σ'
  calc (pmax fun σ' => likeAt ag' G ε σ' τ' T' r' q') - (pmin fun σ' => likeAt ag' G ε σ' τ' T' r' q')
      ≤ (pmax fun σ => likeAt ag G ε σ (Φ τ') T ((Res.default T).extend q r) q) -
        (pmin fun σ => likeAt ag G ε σ (Φ τ') T ((Res.default T).extend q r) q) := by
        rw [pmax_congr key, pmin_congr key]
        exact sub_le_sub (pmax_le fun σ' => le_pmax _ (Φ σ')) (le_pmin fun σ' => pmin_le _ (Φ σ'))
    _ ≤ cmax IM ag G T p fun q₁ =>
          (pmax fun σ => likeAt ag G ε σ (Φ τ') T ((Res.default T).extend q r) q₁) -
            (pmin fun σ => likeAt ag G ε σ (Φ τ') T ((Res.default T).extend q r) q₁) :=
        le_cmax IM ag G p _ hq
    _ ≤ rmax T fun r => cmax IM ag G T p fun q =>
          (pmax fun σ => likeAt ag G ε σ (Φ τ') T r q) - (pmin fun σ => likeAt ag G ε σ (Φ τ') T r q) :=
        le_rmax _ _
    _ ≤ _ := le_pmax _ _

end ineq

end Responsibility

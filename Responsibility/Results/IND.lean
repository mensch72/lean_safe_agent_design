import Responsibility.Results.AddLabel

set_option linter.unusedSectionVars false

/-!
# (IND): independence of nested decisions

Merging a complete-information decision node (fresh label `none` of `S.addLabel (.opt ι)`)
with the complete-information decision node (label `some y'`) of the same agent below its
action `none` into one node with the fresh label `none` of the further extended signature.

* Variants 0, 1, 2 are invariant: the two decisions telescope (`Δγ`, resp. `Δμ`, of the outer
  node followed by the inner node add up to the value of the merged node).
* Variants 3 and 4 are not: in Fig. 3 (hesitation II) they count two failures before
  merging and one after.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

section IND
variable (y' : S.Y) (ι : Ix)

/-- the profile transport: the merged node's action `inl c` means "action `none` at the
outer node, then `c` at the inner node", `inr i` means "action `some i` at the outer node" -/
def IND.Φ (σ' : Profile ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι))) : Profile (S.addLabel (Ix.opt ι)) :=
  Function.update
    (Function.update (Profile.pullA σ') none (Sum.elim (fun _ => none) (fun i => some i) (σ' none)))
    (some y') (Sum.elim (fun c => c) (fun _ => σ' (some (some y'))) (σ' none))

variable {y' ι}

theorem IND.Φ_of_ne (σ' : Profile ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι))) {z : (S.addLabel (Ix.opt ι)).Y} (h₁ : z ≠ none) (h₂ : z ≠ some y') :
    IND.Φ y' ι σ' z = σ' (some z) := by
  unfold IND.Φ
  rw [Function.update_of_ne h₂, Function.update_of_ne h₁]
  rfl

theorem IND.Φ_none (σ' : Profile ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι))) :
    IND.Φ y' ι σ' none = Sum.elim (fun _ => none) (fun i => some i) (σ' none) := by
  unfold IND.Φ
  rw [Function.update_of_ne (by simp), Function.update_self]

theorem IND.Φ_inner (σ' : Profile ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι))) :
    IND.Φ y' ι σ' (some y') = Sum.elim (fun c => c) (fun _ => σ' (some (some y'))) (σ' none) := by
  unfold IND.Φ
  rw [Function.update_self]

/-- a profile of `S₂` inducing a given profile of `S₁` -/
def IND.Ψ (y' : S.Y) (ι : Ix) (σ : Profile (S.addLabel (Ix.opt ι))) :
    Profile ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι)) := fun z =>
  match z with
  | none => (match σ none with
    | none => Sum.inl (σ (some y'))
    | some i => Sum.inr i)
  | some z => σ z

theorem IND.Φ_Ψ (σ : Profile (S.addLabel (Ix.opt ι))) : IND.Φ y' ι (IND.Ψ y' ι σ) = σ := by
  funext z
  by_cases h₁ : z = none
  · subst h₁
    rw [IND.Φ_none]
    show Sum.elim _ _ (match σ none with | none => Sum.inl (σ (some y')) | some i => Sum.inr i) = _
    cases σ none <;> rfl
  · by_cases h₂ : z = some y'
    · subst h₂
      rw [IND.Φ_inner]
      show Sum.elim _ _ (match σ none with | none => Sum.inl (σ (some y')) | some i => Sum.inr i) = _
      cases σ none <;> rfl
    · rw [IND.Φ_of_ne _ h₁ h₂]
      rfl

theorem IND.Φ_surj : Function.Surjective (IND.Φ y' ι) := fun σ => ⟨IND.Ψ y' ι σ, IND.Φ_Ψ σ⟩

/-- `Φ` commutes with updates at labels other than the two merged ones -/
theorem IND.Φ_update (σ' : Profile ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι)))
    {z : (S.addLabel (Ix.opt ι)).Y} (h₁ : z ≠ none) (h₂ : z ≠ some y')
    (a : (S.addLabel (Ix.opt ι)).Act z) :
    IND.Φ y' ι (Function.update σ' (some z) a) = Function.update (IND.Φ y' ι σ') z a := by
  funext w
  by_cases hw : w = z
  · subst hw
    rw [Function.update_self, IND.Φ_of_ne _ h₁ h₂, Function.update_self]
  · rw [Function.update_of_ne hw]
    by_cases hw₁ : w = none
    · subst hw₁
      rw [IND.Φ_none, IND.Φ_none, Function.update_of_ne (by simp)]
    · by_cases hw₂ : w = some y'
      · subst hw₂
        rw [IND.Φ_inner, IND.Φ_inner,
          Function.update_of_ne (show (none : Option (Option S.Y)) ≠ some z by simp) a σ',
          Function.update_of_ne (show (some (some y') : Option (Option S.Y)) ≠ some z by
            simpa using Ne.symm h₂) a σ']
      · rw [IND.Φ_of_ne _ hw₁ hw₂, IND.Φ_of_ne _ hw₁ hw₂,
          Function.update_of_ne (show (some w : Option (Option S.Y)) ≠ some z by simpa using hw)]

end IND

/-! ### The local step: simulation facts -/

section INDlocal
variable {y' : S.Y} {ι : Ix}

/-- the label inclusion used by (IND) -/
abbrev IND.φ (y' : S.Y) (ι : Ix) :
    SigHom (S.addLabel (Ix.opt ι)) ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι)) :=
  (S.addLabel (Ix.opt ι)).addLabelHom _

/-- the agent assignment of the merged tree -/
abbrev IND.ag' (ag : Option S.Y → I) : Option (Option S.Y) → I := fun z => z.elim (ag none) ag

theorem IND.hag (ag : Option S.Y → I) : ∀ y, IND.ag' ag (some y) = ag y := fun _ => rfl

/-- the tree before merging -/
abbrev IND.T₀ (child' : S.Act y' → GTree (S.addLabel (Ix.opt ι)) O K)
    (other : ι.T → GTree (S.addLabel (Ix.opt ι)) O K) : GTree (S.addLabel (Ix.opt ι)) O K :=
  .decision none fun a => Option.elim a (.decision (some y') child') other

/-- the merged tree -/
abbrev IND.T₁ (child' : S.Act y' → GTree (S.addLabel (Ix.opt ι)) O K)
    (other : ι.T → GTree (S.addLabel (Ix.opt ι)) O K) :
    GTree ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι)) O K :=
  .decision none fun j => Sum.elim (fun c => (child' c).relabel (IND.φ y' ι))
    (fun i => (other i).relabel (IND.φ y' ι)) j

/-- the labels of the two merged nodes -/
def IND.M (y' : S.Y) (ι : Ix) : (S.addLabel (Ix.opt ι)).Y → Prop := fun z => z = none ∨ z = some y'

/-- the labels of the two merged nodes do not occur below them -/
def IND.Fresh (y' : S.Y) (ι : Ix) (child' : S.Act y' → GTree (S.addLabel (Ix.opt ι)) O K)
    (other : ι.T → GTree (S.addLabel (Ix.opt ι)) O K) : Prop :=
  (∀ c z, Occ z (child' c) → z ≠ none ∧ z ≠ some y') ∧
    ∀ i z, Occ z (other i) → z ≠ none ∧ z ≠ some y'

variable {child' : S.Act y' → GTree (S.addLabel (Ix.opt ι)) O K}
  {other : ι.T → GTree (S.addLabel (Ix.opt ι)) O K}

theorem IND.fresh_of_uniq (hU : UniqM (IND.M y' ι) (IND.T₀ child' other)) :
    IND.Fresh y' ι child' other := by
  refine ⟨fun c z ⟨q, hq⟩ => ⟨fun hz => ?_, fun hz => ?_⟩,
    fun i z ⟨q, hq⟩ => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · subst hz
    have := hU none (Or.inl rfl) .here (.cons (.dec none) (.cons (.dec c) q)) rfl hq
    cases this
  · subst hz
    have := hU (some y') (Or.inr rfl) (.cons (.dec none) .here)
      (.cons (.dec none) (.cons (.dec c) q)) rfl hq
    cases this
  · subst hz
    have := hU none (Or.inl rfl) .here (.cons (.dec (some i)) q) rfl hq
    cases this
  · subst hz
    have := hU (some y') (Or.inr rfl) (.cons (.dec none) .here) (.cons (.dec (some i)) q) rfl hq
    cases this

theorem IND.hΦ (hF : IND.Fresh y' ι child' other) :
    (∀ c σ' z, Occ z (child' c) → IND.Φ y' ι σ' z = σ' (some z)) ∧
      ∀ i σ' z, Occ z (other i) → IND.Φ y' ι σ' z = σ' (some z) :=
  ⟨fun c σ' z hz => IND.Φ_of_ne σ' (hF.1 c z hz).1 (hF.1 c z hz).2,
    fun i σ' z hz => IND.Φ_of_ne σ' (hF.2 i z hz).1 (hF.2 i z hz).2⟩

variable (ag : Option S.Y → I) (G : Group I) (ε : Event O) [DecidablePred ε]

theorem IND.root (hy : ag none = ag (some y')) (hF : IND.Fresh y' ι child' other) :
    DomΦ ag (IND.ag' ag) G ε (IND.Φ y' ι) (IND.T₀ child' other) (IND.T₁ child' other) := by
  intro τ' r'
  refine ⟨fun a => match a with
    | none => fun c => (r' (.inl c)).relabelBackA
    | some i => (r' (.inr i)).relabelBackA, fun σ' => ?_⟩
  simp only [like]
  by_cases hG' : IND.ag' ag none ∈ G
  · have hG : ag none ∈ G := hG'
    rw [if_pos hG', if_pos hG, IND.Φ_none]
    cases hj : σ' none with
    | inl c =>
      simp only [Sum.elim_inl, Option.elim, like]
      rw [← hy, if_pos hG, IND.Φ_inner, hj]
      simp only [Sum.elim_inl]
      rw [like_relabelBackA ag (IND.ag' ag) G ε (fun _ => rfl) σ' τ' (child' c) (r' (.inl c))]
      exact like_congr_labels ag G ε (child' c)
        (fun z hz => ⟨((IND.hΦ hF).1 c σ' z hz).symm, ((IND.hΦ hF).1 c τ' z hz).symm⟩) _
    | inr i =>
      simp only [Sum.elim_inr, Option.elim]
      rw [like_relabelBackA ag (IND.ag' ag) G ε (fun _ => rfl) σ' τ' (other i) (r' (.inr i))]
      exact like_congr_labels ag G ε (other i)
        (fun z hz => ⟨((IND.hΦ hF).2 i σ' z hz).symm, ((IND.hΦ hF).2 i τ' z hz).symm⟩) _
  · have hG : ag none ∉ G := hG'
    rw [if_neg hG', if_neg hG, IND.Φ_none]
    cases hj : τ' none with
    | inl c =>
      simp only [Sum.elim_inl, Option.elim, like]
      rw [← hy, if_neg hG, IND.Φ_inner, hj]
      simp only [Sum.elim_inl]
      rw [like_relabelBackA ag (IND.ag' ag) G ε (fun _ => rfl) σ' τ' (child' c) (r' (.inl c))]
      exact like_congr_labels ag G ε (child' c)
        (fun z hz => ⟨((IND.hΦ hF).1 c σ' z hz).symm, ((IND.hΦ hF).1 c τ' z hz).symm⟩) _
    | inr i =>
      simp only [Sum.elim_inr, Option.elim]
      rw [like_relabelBackA ag (IND.ag' ag) G ε (fun _ => rfl) σ' τ' (other i) (r' (.inr i))]
      exact like_congr_labels ag G ε (other i)
        (fun z hz => ⟨((IND.hΦ hF).2 i σ' z hz).symm, ((IND.hΦ hF).2 i τ' z hz).symm⟩) _

theorem IND.root' (hy : ag none = ag (some y')) (hF : IND.Fresh y' ι child' other) :
    DomΦ' ag (IND.ag' ag) G ε (IND.Φ y' ι) (IND.T₀ child' other) (IND.T₁ child' other) := by
  intro τ' r
  refine ⟨fun j => match j with
    | .inl c => (r none c).relabelA
    | .inr i => (r (some i)).relabelA, fun σ' => ?_⟩
  simp only [like]
  by_cases hG' : IND.ag' ag none ∈ G
  · have hG : ag none ∈ G := hG'
    rw [if_pos hG', if_pos hG, IND.Φ_none]
    cases hj : σ' none with
    | inl c =>
      simp only [Sum.elim_inl, Option.elim, like]
      rw [← hy, if_pos hG, IND.Φ_inner, hj]
      simp only [Sum.elim_inl]
      rw [like_relabelA ag (IND.ag' ag) G ε (fun _ => rfl) σ' τ' (child' c) (r none c)]
      exact like_congr_labels ag G ε (child' c)
        (fun z hz => ⟨((IND.hΦ hF).1 c σ' z hz).symm, ((IND.hΦ hF).1 c τ' z hz).symm⟩) _
    | inr i =>
      simp only [Sum.elim_inr, Option.elim]
      rw [like_relabelA ag (IND.ag' ag) G ε (fun _ => rfl) σ' τ' (other i) (r (some i))]
      exact like_congr_labels ag G ε (other i)
        (fun z hz => ⟨((IND.hΦ hF).2 i σ' z hz).symm, ((IND.hΦ hF).2 i τ' z hz).symm⟩) _
  · have hG : ag none ∉ G := hG'
    rw [if_neg hG', if_neg hG, IND.Φ_none]
    cases hj : τ' none with
    | inl c =>
      simp only [Sum.elim_inl, Option.elim, like]
      rw [← hy, if_neg hG, IND.Φ_inner, hj]
      simp only [Sum.elim_inl]
      rw [like_relabelA ag (IND.ag' ag) G ε (fun _ => rfl) σ' τ' (child' c) (r none c)]
      exact like_congr_labels ag G ε (child' c)
        (fun z hz => ⟨((IND.hΦ hF).1 c σ' z hz).symm, ((IND.hΦ hF).1 c τ' z hz).symm⟩) _
    | inr i =>
      simp only [Sum.elim_inr, Option.elim]
      rw [like_relabelA ag (IND.ag' ag) G ε (fun _ => rfl) σ' τ' (other i) (r (some i))]
      exact like_congr_labels ag G ε (other i)
        (fun z hz => ⟨((IND.hΦ hF).2 i σ' z hz).symm, ((IND.hΦ hF).2 i τ' z hz).symm⟩) _

/-- simulation facts for positions inside a relabelled fresh subtree -/
theorem IND.pos_relabel (t : GTree (S.addLabel (Ix.opt ι)) O K)
    (ht : ∀ z, Occ z t → z ≠ none ∧ z ≠ some y') (q : Path (t.relabel (IND.φ y' ι))) :
    DomΦ ag (IND.ag' ag) G ε (IND.Φ y' ι) (q.relabelBack (IND.φ y' ι)).subtree q.subtree := by
  rw [Path.subtree_relabelBack (IND.φ y' ι) q]
  exact DomΦ.relabel (fun _ => rfl) _ fun σ' z hz =>
    IND.Φ_of_ne σ' (ht z (Occ.of_path _ hz)).1 (ht z (Occ.of_path _ hz)).2

theorem IND.pos'_relabel (t : GTree (S.addLabel (Ix.opt ι)) O K)
    (ht : ∀ z, Occ z t → z ≠ none ∧ z ≠ some y') (q : Path (t.relabel (IND.φ y' ι))) :
    DomΦ' ag (IND.ag' ag) G ε (IND.Φ y' ι) (q.relabelBack (IND.φ y' ι)).subtree q.subtree := by
  rw [Path.subtree_relabelBack (IND.φ y' ι) q]
  exact DomΦ'.relabel (fun _ => rfl) _ fun σ' z hz =>
    IND.Φ_of_ne σ' (ht z (Occ.of_path _ hz)).1 (ht z (Occ.of_path _ hz)).2

theorem IND.cert_relabel (t : GTree (S.addLabel (Ix.opt ι)) O K) (q : Path (t.relabel (IND.φ y' ι))) :
    (q.relabelBack (IND.φ y' ι)).subtree.certain ε = q.subtree.certain ε := by
  rw [Path.subtree_relabelBack (IND.φ y' ι) q, GTree.certain_relabelA]

theorem IND.lab_relabel (t : GTree (S.addLabel (Ix.opt ι)) O K) (q : Path (t.relabel (IND.φ y' ι)))
    (z : (S.addLabel (Ix.opt ι)).Y) (hz : q.subtree.label? = some (some z)) :
    (q.relabelBack (IND.φ y' ι)).subtree.label? = some z := by
  rw [Path.label_relabelBack] at hz
  obtain ⟨w, hw, hwz⟩ := Option.map_eq_some_iff.1 hz
  rw [hw, Option.some.inj hwz]

theorem IND.loc_relabel (t : GTree (S.addLabel (Ix.opt ι)) O K) (q : Path (t.relabel (IND.φ y' ι)))
    (hq : q.subtree.label? = some none) : False := by
  rw [Path.label_relabelBack] at hq
  obtain ⟨w, -, hw⟩ := Option.map_eq_some_iff.1 hq
  cases hw

theorem IND.step_relabel (t : GTree (S.addLabel (Ix.opt ι)) O K)
    (ht : ∀ z, Occ z t → z ≠ none ∧ z ≠ some y') (q : Path (t.relabel (IND.φ y' ι)))
    (s' : Step q.subtree) (s : Step (q.relabelBack (IND.φ y' ι)).subtree)
    (z : (S.addLabel (Ix.opt ι)).Y) (a : (S.addLabel (Ix.opt ι)).Act z)
    (hs : s.actAt = some ⟨z, a⟩) (hs' : s'.actAt = some ⟨some z, a⟩) :
    DomΦ ag (IND.ag' ag) G ε (IND.Φ y' ι) s.target s'.target ∧
      DomΦ' ag (IND.ag' ag) G ε (IND.Φ y' ι) s.target s'.target := by
  have e := relabel_step_target _ _ (Path.subtree_relabelBack (IND.φ y' ι) q) s s' hs hs'
  rw [e]
  exact ⟨DomΦ.relabel (fun _ => rfl) _ fun σ' w hw =>
      IND.Φ_of_ne σ' (ht w (Occ.of_path _ (Occ.of_step s hw))).1
        (ht w (Occ.of_path _ (Occ.of_step s hw))).2,
    DomΦ'.relabel (fun _ => rfl) _ fun σ' w hw =>
      IND.Φ_of_ne σ' (ht w (Occ.of_path _ (Occ.of_step s hw))).1
        (ht w (Occ.of_path _ (Occ.of_step s hw))).2⟩

theorem IND.pos (hy : ag none = ag (some y')) (hF : IND.Fresh y' ι child' other) :
    ∀ q' : Path (IND.T₁ child' other), DomΦ ag (IND.ag' ag) G ε (IND.Φ y' ι)
      (IND.bk (.merge child' other) q').subtree q'.subtree
  | .here => IND.root ag G ε hy hF
  | .cons (.dec (.inl c)) q => IND.pos_relabel ag G ε (child' c) (hF.1 c) q
  | .cons (.dec (.inr i)) q => IND.pos_relabel ag G ε (other i) (hF.2 i) q

theorem IND.pos' (hy : ag none = ag (some y')) (hF : IND.Fresh y' ι child' other) :
    ∀ q' : Path (IND.T₁ child' other), DomΦ' ag (IND.ag' ag) G ε (IND.Φ y' ι)
      (IND.bk (.merge child' other) q').subtree q'.subtree
  | .here => IND.root' ag G ε hy hF
  | .cons (.dec (.inl c)) q => IND.pos'_relabel ag G ε (child' c) (hF.1 c) q
  | .cons (.dec (.inr i)) q => IND.pos'_relabel ag G ε (other i) (hF.2 i) q

theorem IND.lab : ∀ (q' : Path (IND.T₁ child' other)) (z : (S.addLabel (Ix.opt ι)).Y),
    q'.subtree.label? = some (some z) → (IND.bk (.merge child' other) q').subtree.label? = some z
  | .here, z, hz => by
      have : (none : Option (Option S.Y)) = some z := Option.some.inj hz
      cases this
  | .cons (.dec (.inl c)) q, z, hz => IND.lab_relabel (child' c) q z hz
  | .cons (.dec (.inr i)) q, z, hz => IND.lab_relabel (other i) q z hz

theorem IND.surj : ∀ (q : Path (IND.T₀ child' other)) (z : (S.addLabel (Ix.opt ι)).Y),
    (z ≠ none ∧ z ≠ some y') → q.subtree.label? = some z →
    ∃ q' : Path (IND.T₁ child' other), IND.bk (.merge child' other) q' = q ∧
      q'.subtree.label? = some (some z)
  | .here, z, hP, hz => absurd (Option.some.inj hz).symm hP.1
  | .cons (.dec none) .here, z, hP, hz => absurd (Option.some.inj hz).symm hP.2
  | .cons (.dec none) (.cons (.dec c) q), z, _, hz =>
      ⟨.cons (.dec (.inl c)) q.relabelA,
        congrArg (fun p : Path (child' c) =>
          (Path.cons (.dec none) (Path.cons (.dec c) p) : Path (IND.T₀ child' other)))
          (Path.relabelBack_relabelA q), by
        show q.relabelA.subtree.label? = _
        rw [Path.label_relabelA]
        have hq : q.subtree.label? = some z := hz
        rw [hq]
        rfl⟩
  | .cons (.dec (some i)) q, z, _, hz =>
      ⟨.cons (.dec (.inr i)) q.relabelA,
        congrArg (fun p : Path (other i) =>
          (Path.cons (.dec (some i)) p : Path (IND.T₀ child' other)))
          (Path.relabelBack_relabelA q), by
        show q.relabelA.subtree.label? = _
        rw [Path.label_relabelA]
        have hq : q.subtree.label? = some z := hz
        rw [hq]
        rfl⟩

theorem IND.loc : ∀ q' : Path (IND.T₁ child' other), q'.subtree.label? = some none → q' = .here
  | .here, _ => rfl
  | .cons (.dec (.inl c)) q, hq => (IND.loc_relabel (child' c) q hq).elim
  | .cons (.dec (.inr i)) q, hq => (IND.loc_relabel (other i) q hq).elim

theorem IND.cert_root : (IND.T₁ child' other).certain ε = (IND.T₀ child' other).certain ε := by
  show ((Ix.sum (S.act y') ι).elems.all fun j => (Sum.elim (fun c => (child' c).relabel (IND.φ y' ι))
      (fun i => (other i).relabel (IND.φ y' ι)) j).certain ε) =
    (Ix.opt ι).elems.all fun a => (Option.elim a (GTree.decision (some y') child') other).certain ε
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · intro H a _
    cases a with
    | none =>
      show ((S.act y').elems.all fun c => (child' c).certain ε) = true
      rw [List.all_eq_true]
      intro c _
      have := H (.inl c) (Ix.mem_elems _ _)
      rwa [Sum.elim_inl, GTree.certain_relabelA] at this
    | some i =>
      have := H (.inr i) (Ix.mem_elems _ _)
      rwa [Sum.elim_inr, GTree.certain_relabelA] at this
  · intro H j _
    cases j with
    | inl c =>
      have := H none (Ix.mem_elems _ _)
      rw [Sum.elim_inl, GTree.certain_relabelA]
      exact GTree.certain_decision_imp (S := S.addLabel (Ix.opt ι)) ε (some y') child' c this
    | inr i =>
      rw [Sum.elim_inr, GTree.certain_relabelA]
      exact H (some i) (Ix.mem_elems _ _)

theorem IND.cert_pos : ∀ q' : Path (IND.T₁ child' other),
    (IND.bk (.merge child' other) q').subtree.certain ε = q'.subtree.certain ε
  | .here => (IND.cert_root ε).symm
  | .cons (.dec (.inl c)) q => IND.cert_relabel ε (child' c) q
  | .cons (.dec (.inr i)) q => IND.cert_relabel ε (other i) q

theorem IND.step (hF : IND.Fresh y' ι child' other) :
    ∀ (q' : Path (IND.T₁ child' other)) (s' : Step q'.subtree)
      (s : Step (IND.bk (.merge child' other) q').subtree) (z : (S.addLabel (Ix.opt ι)).Y)
      (a : (S.addLabel (Ix.opt ι)).Act z), s.actAt = some ⟨z, a⟩ → s'.actAt = some ⟨some z, a⟩ →
      DomΦ ag (IND.ag' ag) G ε (IND.Φ y' ι) s.target s'.target ∧
        DomΦ' ag (IND.ag' ag) G ε (IND.Φ y' ι) s.target s'.target
  | .here, s', _, z, a, _, hs' => by
      cases s' with
      | dec j =>
        simp only [Step.actAt, Option.some.injEq, Sigma.mk.injEq] at hs'
        cases hs'.1
  | .cons (.dec (.inl c)) q, s', s, z, a, hs, hs' =>
      IND.step_relabel ag G ε (child' c) (hF.1 c) q s' s z a hs hs'
  | .cons (.dec (.inr i)) q, s', s, z, a, hs, hs' =>
      IND.step_relabel ag G ε (other i) (hF.2 i) q s' s z a hs hs'

end INDlocal

/-! ### Prefix correspondence with two-to-one matches -/

/-- `Corr2 Kr K₂ l l'`: the lists correspond element-wise via `Kr`, except that two consecutive
elements of `l` may be matched with one element of `l'` via `K₂` -/
inductive Corr2 {α β : Type} (Kr : α → β → Prop) (K₂ : α → α → β → Prop) : List α → List β → Prop
  | nil : Corr2 Kr K₂ [] []
  | keep {a b l l'} : Kr a b → Corr2 Kr K₂ l l' → Corr2 Kr K₂ (a :: l) (b :: l')
  | keep2 {a₁ a₂ b l l'} : K₂ a₁ a₂ b → Corr2 Kr K₂ l l' → Corr2 Kr K₂ (a₁ :: a₂ :: l) (b :: l')

namespace Corr2

variable {α β α' β' : Type} {Kr : α → β → Prop} {K₂ : α → α → β → Prop}

theorem sum_eq {F : α → K} {F' : β → K} {l : List α} {l' : List β} (h : Corr2 Kr K₂ l l')
    (hK : ∀ a b, Kr a b → F a = F' b) (hK₂ : ∀ a₁ a₂ b, K₂ a₁ a₂ b → F a₁ + F a₂ = F' b) :
    (l.map F).sum = (l'.map F').sum := by
  induction h with
  | nil => rfl
  | keep hab _ ih => simp only [List.map_cons, List.sum_cons, hK _ _ hab, ih]
  | keep2 hab _ ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← add_assoc, hK₂ _ _ _ hab]

theorem any_eq {F : α → Bool} {F' : β → Bool} {l : List α} {l' : List β} (h : Corr2 Kr K₂ l l')
    (hK : ∀ a b, Kr a b → F a = F' b) (hK₂ : ∀ a₁ a₂ b, K₂ a₁ a₂ b → (F a₁ || F a₂) = F' b) :
    l.any F = l'.any F' := by
  induction h with
  | nil => rfl
  | keep hab _ ih => simp only [List.any_cons, hK _ _ hab, ih]
  | keep2 hab _ ih =>
    simp only [List.any_cons, ih]
    rw [← Bool.or_assoc, hK₂ _ _ _ hab]

theorem map {K' : α' → β' → Prop} {K₂' : α' → α' → β' → Prop} {l : List α} {l' : List β}
    (h : Corr2 Kr K₂ l l') (f : α → α') (g : β → β') (hK : ∀ a b, Kr a b → K' (f a) (g b))
    (hK₂ : ∀ a₁ a₂ b, K₂ a₁ a₂ b → K₂' (f a₁) (f a₂) (g b)) :
    Corr2 K' K₂' (l.map f) (l'.map g) := by
  induction h with
  | nil => exact .nil
  | keep hab _ ih => exact .keep (hK _ _ hab) ih
  | keep2 hab _ ih => exact .keep2 (hK₂ _ _ _ hab) ih

end Corr2

section INDcorr
variable {y' : S.Y} {ι : Ix}
variable (ag : Option S.Y → I) (G : Group I)

/-- lifting the label/action data of a step of the old tree to the new signature -/
def IND.liftAct (za : Σ z : (S.addLabel (Ix.opt ι)).Y, (S.addLabel (Ix.opt ι)).Act z) :
    Σ w : ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι)).Y,
      ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι)).Act w :=
  ⟨some za.1, za.2⟩

variable (Kt : GTree (S.addLabel (Ix.opt ι)) O K →
  GTree ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι)) O K → Prop)

section
variable {T : GTree (S.addLabel (Ix.opt ι)) O K}
  {T' : GTree ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι)) O K}

/-- one-to-one corresponding prefixes: positions correspond under `f`, group-decision status
agrees, the targets are related by `Kt`, and either the actions correspond (context steps,
steps inside relabelled subtrees) or the step is `inr i` at the merged node, matched with
the step `some i` at the outer node -/
def IND.Kr (f : Path T' → Path T) (x : Σ q : Path T, Step q.subtree)
    (x' : Σ q' : Path T', Step q'.subtree) : Prop :=
  x.1 = f x'.1 ∧ x.1.subtree.isGdec ag G = x'.1.subtree.isGdec (IND.ag' ag) G ∧
    Kt x.2.target x'.2.target ∧
    (x'.2.actAt = x.2.actAt.map IND.liftAct ∨
      ∃ (child' : S.Act y' → GTree (S.addLabel (Ix.opt ι)) O K)
        (other : ι.T → GTree (S.addLabel (Ix.opt ι)) O K) (i : ι.T),
        IND.Fresh y' ι child' other ∧ x.1.subtree = IND.T₀ child' other ∧
          x'.1.subtree = IND.T₁ child' other ∧ x.2.actAt = some ⟨none, some i⟩ ∧
          x'.2.actAt = some ⟨none, Sum.inr i⟩ ∧ x.2.target = other i ∧
          x'.2.target = (other i).relabel (IND.φ y' ι))

/-- two-to-one corresponding prefixes: the steps `none` at the outer node and `c` at the
inner node, matched with the step `inl c` at the merged node -/
def IND.K₂ (f : Path T' → Path T) (x₁ x₂ : Σ q : Path T, Step q.subtree)
    (x' : Σ q' : Path T', Step q'.subtree) : Prop :=
  ∃ (child' : S.Act y' → GTree (S.addLabel (Ix.opt ι)) O K)
    (other : ι.T → GTree (S.addLabel (Ix.opt ι)) O K) (c : S.Act y'),
    IND.Fresh y' ι child' other ∧ x₁.1 = f x'.1 ∧ x₂.1 = x₁.1.snoc x₁.2 ∧
      x₁.1.subtree = IND.T₀ child' other ∧ x'.1.subtree = IND.T₁ child' other ∧
      x₁.2.actAt = some ⟨none, none⟩ ∧ x₂.2.actAt = some ⟨some y', c⟩ ∧
      x'.2.actAt = some ⟨none, Sum.inl c⟩ ∧ x₁.2.target = .decision (some y') child' ∧
      x₂.2.target = child' c ∧ x'.2.target = (child' c).relabel (IND.φ y' ι)

end

/-- corresponding prefixes of a tree and its relabelling -/
def IND.Krel (t : GTree (S.addLabel (Ix.opt ι)) O K) (x : Σ q : Path t, Step q.subtree)
    (x' : Σ q' : Path (t.relabel (IND.φ y' ι)), Step q'.subtree) : Prop :=
  x.1 = x'.1.relabelBack (IND.φ y' ι) ∧
    x.1.subtree.isGdec ag G = x'.1.subtree.isGdec (IND.ag' ag) G ∧
    x'.2.actAt = x.2.actAt.map IND.liftAct ∧ x'.2.target = x.2.target.relabel (IND.φ y' ι) ∧
    ∀ z, Occ z x.2.target → Occ z t

theorem IND.corr_relabel : ∀ {t : GTree (S.addLabel (Ix.opt ι)) O K} (q : Path (t.relabel (IND.φ y' ι))),
    Corr2 (IND.Krel ag G t) (fun _ _ _ => False) (q.relabelBack (IND.φ y' ι)).prefixes q.prefixes
  | .outcome _, .here => .nil
  | .decision _ _, .here => .nil
  | .ambiguity _ _, .here => .nil
  | .chance _ _ _, .here => .nil
  | .decision y child, .cons (.dec b) q => by
      refine .keep ⟨rfl, rfl, rfl, rfl, fun z hz => Occ.of_step (Step.dec (child := child) b) hz⟩ ?_
      refine (IND.corr_relabel q).map _ _ (fun x x' hx => ?_) (fun _ _ _ h => h.elim)
      obtain ⟨h1, h2, h3, h4, h5⟩ := hx
      exact ⟨congrArg _ h1, h2, h3, h4,
        fun z hz => Occ.of_step (Step.dec (child := child) b) (h5 z hz)⟩
  | .ambiguity κ child, .cons (.amb i) q => by
      refine .keep ⟨rfl, rfl, rfl, rfl, fun z hz => Occ.of_step (.amb i) hz⟩ ?_
      refine (IND.corr_relabel q).map _ _ (fun x x' hx => ?_) (fun _ _ _ h => h.elim)
      obtain ⟨h1, h2, h3, h4, h5⟩ := hx
      exact ⟨congrArg _ h1, h2, h3, h4, fun z hz => Occ.of_step (.amb i) (h5 z hz)⟩
  | .chance κ p child, .cons (.chn i) q => by
      refine .keep ⟨rfl, rfl, rfl, rfl, fun z hz => Occ.of_step (.chn i) hz⟩ ?_
      refine (IND.corr_relabel q).map _ _ (fun x x' hx => ?_) (fun _ _ _ h => h.elim)
      obtain ⟨h1, h2, h3, h4, h5⟩ := hx
      exact ⟨congrArg _ h1, h2, h3, h4, fun z hz => Occ.of_step (.chn i) (h5 z hz)⟩

variable {child' : S.Act y' → GTree (S.addLabel (Ix.opt ι)) O K}
  {other : ι.T → GTree (S.addLabel (Ix.opt ι)) O K}

/-- the prefix correspondence at the local step -/
theorem IND.corr (hKt : ∀ t : GTree (S.addLabel (Ix.opt ι)) O K,
      (∀ z, Occ z t → z ≠ none ∧ z ≠ some y') → Kt t (t.relabel (IND.φ y' ι)))
    (hF : IND.Fresh y' ι child' other) :
    ∀ q' : Path (IND.T₁ child' other),
      Corr2 (IND.Kr ag G Kt (IND.bk (.merge child' other))) (IND.K₂ (IND.bk (.merge child' other)))
        (IND.bk (.merge child' other) q').prefixes q'.prefixes
  | .here => .nil
  | .cons (.dec (.inl c)) q => by
      refine .keep2 ?_ ?_
      · exact ⟨child', other, c, hF, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [List.map_map]
        refine (IND.corr_relabel ag G q).map _ _ (fun x x' hx => ?_) (fun _ _ _ h => h.elim)
        obtain ⟨h1, h2, h3, h4, h5⟩ := hx
        refine ⟨?_, h2, ?_, Or.inl h3⟩
        · exact congrArg (fun p : Path (child' c) =>
            (Path.cons (.dec none) (Path.cons (.dec c) p) : Path (IND.T₀ child' other))) h1
        · show Kt x.2.target x'.2.target
          rw [h4]
          exact hKt _ fun z hz => hF.1 c z (h5 z hz)
  | .cons (.dec (.inr i)) q => by
      refine .keep ?_ ?_
      · exact ⟨rfl, rfl, hKt _ fun z hz => hF.2 i z hz,
          Or.inr ⟨child', other, i, hF, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      · refine (IND.corr_relabel ag G q).map _ _ (fun x x' hx => ?_) (fun _ _ _ h => h.elim)
        obtain ⟨h1, h2, h3, h4, h5⟩ := hx
        refine ⟨?_, h2, ?_, Or.inl h3⟩
        · exact congrArg (fun p : Path (other i) =>
            (Path.cons (.dec (some i)) p : Path (IND.T₀ child' other))) h1
        · show Kt x.2.target x'.2.target
          rw [h4]
          exact hKt _ fun z hz => hF.2 i z (h5 z hz)

/-- the prefix correspondence along a derivation -/
theorem IND.corr_prefixes :
    ∀ {T : GTree (S.addLabel (Ix.opt ι)) O K}
      {T' : GTree ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι)) O K}
      (h : Ctx (IND.φ y' ι) (IND y' ι) T T'),
      (∀ {t t'} (h₀ : Ctx (IND.φ y' ι) (IND y' ι) t t'), (∀ x ∈ h₀.locals, x ∈ h.locals) →
        (∃ p' : Path T', p'.subtree = t') → t.WF → UniqM (IND.M y' ι) t → Kt t t') →
      (∀ {t t'} (l : IND y' ι t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM (IND.M y' ι) t →
        ∀ q' : Path t', Corr2 (IND.Kr ag G Kt (IND.bk l)) (IND.K₂ (IND.bk l))
          (IND.bk l q').prefixes q'.prefixes) →
      T.WF → UniqM (IND.M y' ι) T →
      ∀ q' : Path T', Corr2 (IND.Kr ag G Kt (h.back IND.bk)) (IND.K₂ (h.back IND.bk))
        (h.back IND.bk q').prefixes q'.prefixes
  | _, _, .outcome _, _, _, _, _, .here => .nil
  | _, _, .here l, _, hl, hwf, hU, q' => hl l List.mem_cons_self hwf hU q'
  | _, _, .decision _ _, _, _, _, _, .here => .nil
  | _, _, .decision y hc, hKt, hl, hwf, hU, .cons (.dec b) q' => by
      have ih := IND.corr_prefixes (hc b)
        (fun h₀ hsub hp => hKt h₀ (fun x hx => List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hsub x hx⟩)
          (let ⟨p', hp'⟩ := hp; ⟨.cons (.dec b) p', hp'⟩))
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl'⟩))
        (hwf.decision b) (hU.step (.dec b)) q'
      refine .keep ⟨rfl, rfl, hKt (hc b) (fun x hx => List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hx⟩)
        ⟨.cons (.dec b) .here, rfl⟩ (hwf.decision b) (hU.step (.dec b)), Or.inl rfl⟩ ?_
      refine ih.map _ _ (fun x x' hx => ?_) (fun x₁ x₂ x' hx => ?_)
      · obtain ⟨h1, h2, h3, h4⟩ := hx
        refine ⟨congrArg _ h1, h2, h3, ?_⟩
        rcases h4 with h4 | ⟨c', o', i, hF, h5, h6, h7, h8, h9, h10⟩
        · exact Or.inl h4
        · exact Or.inr ⟨c', o', i, hF, h5, h6, h7, h8, h9, h10⟩
      · obtain ⟨c', o', c, hF, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hx
        exact ⟨c', o', c, hF, congrArg _ h1, congrArg _ h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  | _, _, .ambiguity _ _, _, _, _, _, .here => .nil
  | _, _, .ambiguity κ hc, hKt, hl, hwf, hU, .cons (.amb i) q' => by
      have ih := IND.corr_prefixes (hc i)
        (fun h₀ hsub hp => hKt h₀ (fun x hx => List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hsub x hx⟩)
          (let ⟨p', hp'⟩ := hp; ⟨.cons (.amb i) p', hp'⟩))
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩))
        (hwf.ambiguity i) (hU.step (.amb i)) q'
      refine .keep ⟨rfl, rfl, hKt (hc i) (fun x hx => List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hx⟩)
        ⟨.cons (.amb i) .here, rfl⟩ (hwf.ambiguity i) (hU.step (.amb i)), Or.inl rfl⟩ ?_
      refine ih.map _ _ (fun x x' hx => ?_) (fun x₁ x₂ x' hx => ?_)
      · obtain ⟨h1, h2, h3, h4⟩ := hx
        refine ⟨congrArg _ h1, h2, h3, ?_⟩
        rcases h4 with h4 | ⟨c', o', j, hF, h5, h6, h7, h8, h9, h10⟩
        · exact Or.inl h4
        · exact Or.inr ⟨c', o', j, hF, h5, h6, h7, h8, h9, h10⟩
      · obtain ⟨c', o', c, hF, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hx
        exact ⟨c', o', c, hF, congrArg _ h1, congrArg _ h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  | _, _, .chance _ _ _, _, _, _, _, .here => .nil
  | _, _, .chance κ p hc, hKt, hl, hwf, hU, .cons (.chn i) q' => by
      have ih := IND.corr_prefixes (hc i)
        (fun h₀ hsub hp => hKt h₀ (fun x hx => List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hsub x hx⟩)
          (let ⟨p', hp'⟩ := hp; ⟨.cons (.chn i) p', hp'⟩))
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩))
        (hwf.chance.2.2 i) (hU.step (.chn i)) q'
      refine .keep ⟨rfl, rfl, hKt (hc i) (fun x hx => List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hx⟩)
        ⟨.cons (.chn i) .here, rfl⟩ (hwf.chance.2.2 i) (hU.step (.chn i)), Or.inl rfl⟩ ?_
      refine ih.map _ _ (fun x x' hx => ?_) (fun x₁ x₂ x' hx => ?_)
      · obtain ⟨h1, h2, h3, h4⟩ := hx
        refine ⟨congrArg _ h1, h2, h3, ?_⟩
        rcases h4 with h4 | ⟨c', o', j, hF, h5, h6, h7, h8, h9, h10⟩
        · exact Or.inl h4
        · exact Or.inr ⟨c', o', j, hF, h5, h6, h7, h8, h9, h10⟩
      · obtain ⟨c', o', c, hF, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hx
        exact ⟨c', o', c, hF, congrArg _ h1, congrArg _ h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

end INDcorr

/-! ### The global facts about a derivation, and the invariance theorems -/

section INDfacts
variable {y' : S.Y} {ι : Ix}
variable (ag : Option S.Y → I) (G : Group I) (ε : Event O) [DecidablePred ε]
variable {T : GTree (S.addLabel (Ix.opt ι)) O K}
  {T' : GTree ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι)) O K}

/-- the facts about a derivation of (IND) used by the invariance proofs -/
structure IND.Facts (h : Ctx (IND.φ y' ι) (IND y' ι) T T') : Prop where
  fresh' : ∀ z, Occ (some z) T' → z ≠ none ∧ z ≠ some y'
  pos : ∀ q' : Path T',
    DomΦ ag (IND.ag' ag) G ε (IND.Φ y' ι) (h.back IND.bk q').subtree q'.subtree
  pos' : ∀ q' : Path T',
    DomΦ' ag (IND.ag' ag) G ε (IND.Φ y' ι) (h.back IND.bk q').subtree q'.subtree
  lab : ∀ (q' : Path T') (z : (S.addLabel (Ix.opt ι)).Y), q'.subtree.label? = some (some z) →
    (h.back IND.bk q').subtree.label? = some z
  surj : ∀ (q : Path T) (z : (S.addLabel (Ix.opt ι)).Y), (z ≠ none ∧ z ≠ some y') →
    q.subtree.label? = some z →
    ∃ q' : Path T', h.back IND.bk q' = q ∧ q'.subtree.label? = some (some z)
  step : ∀ (q' : Path T') (s' : Step q'.subtree) (s : Step (h.back IND.bk q').subtree)
    (z : (S.addLabel (Ix.opt ι)).Y) (a : (S.addLabel (Ix.opt ι)).Act z),
    s.actAt = some ⟨z, a⟩ → s'.actAt = some ⟨some z, a⟩ →
    DomΦ ag (IND.ag' ag) G ε (IND.Φ y' ι) s.target s'.target ∧
      DomΦ' ag (IND.ag' ag) G ε (IND.Φ y' ι) s.target s'.target
  corr : ∀ q' : Path T', Corr2 (IND.Kr ag G (fun t t' => DomΦ ag (IND.ag' ag) G ε (IND.Φ y' ι) t t' ∧
      DomΦ' ag (IND.ag' ag) G ε (IND.Φ y' ι) t t') (h.back IND.bk)) (IND.K₂ (h.back IND.bk))
    (h.back IND.bk q').prefixes q'.prefixes
  corr0 : ∀ q' : Path T', Corr2 (IND.Kr ag G (fun t t' => t.certain ε = t'.certain ε) (h.back IND.bk))
    (IND.K₂ (h.back IND.bk)) (h.back IND.bk q').prefixes q'.prefixes
  cert : ∀ q' : Path T', (h.back IND.bk q').subtree.certain ε = q'.subtree.certain ε
  loc : ∀ q' : Path T', q'.subtree.label? = some none → q' ∈ h.localPositions

theorem IND.facts (h : Ctx (IND.φ y' ι) (IND y' ι) T T') (hT : T.WF)
    (hy : ag none = ag (some y')) (hc1 : T.countLabel none = 1) (hc2 : T.countLabel (some y') = 1)
    (hc4 : T'.countLabel (some none) = 0) (hc5 : T'.countLabel (some (some y')) = 0) :
    IND.Facts ag G ε h := by
  have fresh' : ∀ z, Occ (some z) T' → z ≠ none ∧ z ≠ some y' := fun z hz =>
    ⟨fun e => (occ_iff_countLabel_ne_zero _ _).1 (e ▸ hz) hc4,
     fun e => (occ_iff_countLabel_ne_zero _ _).1 (e ▸ hz) hc5⟩
  have hU : UniqM (IND.M y' ι) T := UniqM.of_countLabel fun z hz => by
    rcases hz with rfl | rfl
    · exact hc1.le
    · exact hc2.le
  have hΦocc : ∀ σ' z, Occ (some z) T' → IND.Φ y' ι σ' z = σ' (some z) := fun σ' z hz =>
    IND.Φ_of_ne σ' (fresh' z hz).1 (fresh' z hz).2
  have hroot : ∀ {t t'} (l : IND y' ι t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM (IND.M y' ι) t →
      DomΦ ag (IND.ag' ag) G ε (IND.Φ y' ι) t t' := fun l _ _ hU₀ => by
    cases l with
    | merge child' other => exact IND.root ag G ε hy (IND.fresh_of_uniq hU₀)
  have hroot' : ∀ {t t'} (l : IND y' ι t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM (IND.M y' ι) t →
      DomΦ' ag (IND.ag' ag) G ε (IND.Φ y' ι) t t' := fun l _ _ hU₀ => by
    cases l with
    | merge child' other => exact IND.root' ag G ε hy (IND.fresh_of_uniq hU₀)
  have hpos : ∀ {t t'} (l : IND y' ι t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM (IND.M y' ι) t →
      ∀ q' : Path t', DomΦ ag (IND.ag' ag) G ε (IND.Φ y' ι) (IND.bk l q').subtree q'.subtree :=
    fun l _ _ hU₀ q' => by
      cases l with
      | merge child' other => exact IND.pos ag G ε hy (IND.fresh_of_uniq hU₀) q'
  have hpos' : ∀ {t t'} (l : IND y' ι t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM (IND.M y' ι) t →
      ∀ q' : Path t', DomΦ' ag (IND.ag' ag) G ε (IND.Φ y' ι) (IND.bk l q').subtree q'.subtree :=
    fun l _ _ hU₀ q' => by
      cases l with
      | merge child' other => exact IND.pos' ag G ε hy (IND.fresh_of_uniq hU₀) q'
  have hcertroot : ∀ {t t'} (l : IND y' ι t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF →
      t.certain ε = t'.certain ε := fun l _ _ => by
    cases l with
    | merge child' other => exact (IND.cert_root ε).symm
  exact {
    fresh' := fresh'
    pos := Ctx.domΦ_at IND.bk (IND.hag ag) (IND.M y' ι) h hΦocc hroot hpos hT hU
    pos' := Ctx.domΦ_at' IND.bk (IND.hag ag) (IND.M y' ι) h hΦocc hroot' hpos' hT hU
    lab := Ctx.back_labelΦ IND.bk h fun l _ => by
      cases l with
      | merge child' other => exact IND.lab
    surj := Ctx.back_surjΦ IND.bk (fun z => z ≠ none ∧ z ≠ some y') h fun l _ => by
      cases l with
      | merge child' other => exact IND.surj
    step := Ctx.stepΦ_at IND.bk (IND.hag ag) (IND.M y' ι) h hΦocc hroot hroot'
      (fun l _ _ hU₀ => by
        cases l with
        | merge child' other => exact IND.step ag G ε (IND.fresh_of_uniq hU₀)) hT hU
    corr := IND.corr_prefixes ag G _ h
      (fun h₀ hsub hp hwf hU₀ =>
        ⟨Ctx.domΦ (IND.hag ag) (IND.M y' ι) h₀
          (fun σ' z hz => hΦocc σ' z (hp.elim fun p' hp' => Occ.of_path p' (by rw [hp']; exact hz)))
          (fun l hl => hroot l (hsub _ hl)) hwf hU₀,
         Ctx.domΦ' (IND.hag ag) (IND.M y' ι) h₀
          (fun σ' z hz => hΦocc σ' z (hp.elim fun p' hp' => Occ.of_path p' (by rw [hp']; exact hz)))
          (fun l hl => hroot' l (hsub _ hl)) hwf hU₀⟩)
      (fun l _ _ hU₀ => by
        cases l with
        | merge child' other =>
          exact IND.corr ag G _ (fun t ht =>
            ⟨DomΦ.relabel (IND.hag ag) t fun σ' z hz => IND.Φ_of_ne σ' (ht z hz).1 (ht z hz).2,
             DomΦ'.relabel (IND.hag ag) t fun σ' z hz => IND.Φ_of_ne σ' (ht z hz).1 (ht z hz).2⟩)
            (IND.fresh_of_uniq hU₀))
      hT hU
    corr0 := IND.corr_prefixes ag G _ h
      (fun h₀ hsub _ hwf _ => Ctx.certainΦ_eq ε h₀ (fun l hl => hcertroot l (hsub _ hl)) hwf)
      (fun l _ _ hU₀ => by
        cases l with
        | merge child' other =>
          exact IND.corr ag G _ (fun t _ => (GTree.certain_relabelA ε t).symm)
            (IND.fresh_of_uniq hU₀))
      hT hU
    cert := Ctx.certainΦ_at ε IND.bk h hcertroot (fun l _ _ => by
      cases l with
      | merge child' other => exact IND.cert_pos ε) hT
    loc := Ctx.mem_localPositions_of_label none (fun y => Option.some_ne_none y) h fun l _ => by
      cases l with
      | merge child' other => exact IND.loc }

variable {ag G ε} {h : Ctx (IND.φ y' ι) (IND y' ι) T T'}

theorem IND.Facts.gammaT_eq (F : IND.Facts ag G ε h) (q' : Path T') :
    gammaT (IND.ag' ag) G ε q'.subtree = gammaT ag G ε (h.back IND.bk q').subtree :=
  gammaT_eq_of_domΦ (S := S.addLabel (Ix.opt ι)) (ι := Ix.sum (S.act y') ι) ag (IND.ag' ag) G ε
    (IND.Φ_surj (y' := y') (ι := ι)) (F.pos q') (F.pos' q')

theorem IND.Facts.cls (F : IND.Facts ag G ε h) (q' : Path T') {z : (S.addLabel (Ix.opt ι)).Y}
    (hq' : q'.subtree.label? = some (some z)) :
    ClsSimΦ ag (IND.ag' ag) G ε (IND.Φ y' ι) ownerInfo ownerInfo T (h.back IND.bk q') T' q' ∧
      ClsSimΦ' ag (IND.ag' ag) G ε (IND.Φ y' ι) ownerInfo ownerInfo T (h.back IND.bk q') T' q' :=
  ⟨clsSimΦ_ownerInfo (h.back IND.bk) F.pos F.lab q' hq',
   clsSimΦ_ownerInfo' (h.back IND.bk) F.pos' F.lab
     (fun q z hocc hl => F.surj q z (F.fresh' z hocc) hl) q' hq'⟩

theorem IND.Facts.mu_eq (F : IND.Facts ag G ε h) (q' : Path T') {z : (S.addLabel (Ix.opt ι)).Y}
    (hq' : q'.subtree.label? = some (some z)) :
    mu ownerInfo (IND.ag' ag) G ε T' q' = mu ownerInfo ag G ε T (h.back IND.bk q') :=
  mu_eq_of_clsSimΦ (IND.Φ_surj (y' := y') (ι := ι)) (F.cls q' hq').1 (F.cls q' hq').2

theorem IND.Facts.muActDec_eq (F : IND.Facts ag G ε h) (q' : Path T')
    {z : (S.addLabel (Ix.opt ι)).Y} (hq' : q'.subtree.label? = some (some z))
    (a : (S.addLabel (Ix.opt ι)).Act z) :
    muActDec ownerInfo (IND.ag' ag) G ε T' q' (some z) a =
      muActDec ownerInfo ag G ε T (h.back IND.bk q') z a :=
  muActDec_eq_of_clsSimΦ (IND.Φ_surj (y' := y') (ι := ι)) (F.cls q' hq').1 (F.cls q' hq').2 z a
    (fun σ' => IND.Φ_update σ' (F.fresh' z ⟨q', hq'⟩).1 (F.fresh' z ⟨q', hq'⟩).2 a)

/-- backward responsibility of variant 1 -/
theorem IND.Facts.Rb_lbods_eq (F : IND.Facts ag G ε h) (hy : ag none = ag (some y')) (q' : Path T') :
    Rb_lbods (IND.ag' ag) G ε T' q' = Rb_lbods ag G ε T (h.back IND.bk q') := by
  unfold Rb_lbods pathSum
  refine ((F.corr q').sum_eq ?_ ?_).symm
  · rintro ⟨x1, x2⟩ ⟨x1', x2'⟩ ⟨h1, h2, ⟨hd, hd'⟩, -⟩
    simp only at h1 h2 hd hd'
    subst h1
    simp only [h2]
    split_ifs with hg
    · unfold dgamma dgammaT
      rw [gammaT_eq_of_domΦ ag (IND.ag' ag) G ε (IND.Φ_surj (y' := y') (ι := ι)) hd hd', F.gammaT_eq x1']
    · rfl
  · rintro ⟨x1, x2⟩ ⟨x3, x4⟩ ⟨x1', x2'⟩ ⟨child', other, c, hF, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    subst h1
    have e3 : x3.subtree = GTree.decision (some y') child' := by rw [h2, Path.subtree_snoc, h8]
    by_cases hG : ag none ∈ G
    · have hg1 : (h.back IND.bk x1').subtree.isGdec ag G = true := by
        rw [h3]; exact decide_eq_true hG
      have hg2 : x3.subtree.isGdec ag G = true := by
        rw [e3]; exact decide_eq_true (hy ▸ hG)
      have hg3 : x1'.subtree.isGdec (IND.ag' ag) G = true := by
        rw [h4]; exact decide_eq_true hG
      rw [if_pos hg1, if_pos hg2, if_pos hg3]
      unfold dgamma dgammaT
      rw [h8, h9, h10, h3, h4, e3,
        gammaT_eq_of_domΦ ag (IND.ag' ag) G ε (IND.Φ_surj (y' := y') (ι := ι))
          (DomΦ.relabel (IND.hag ag) _ ((IND.hΦ hF).1 c))
          (DomΦ'.relabel (IND.hag ag) _ ((IND.hΦ hF).1 c)),
        gammaT_eq_of_domΦ ag (IND.ag' ag) G ε (IND.Φ_surj (y' := y') (ι := ι))
          (IND.root ag G ε hy hF) (IND.root' ag G ε hy hF)]
      ring
    · simp [h3, e3, h4, GTree.isGdec, IND.ag', ← hy, hG]

/-- backward responsibility of variant 2 -/
theorem IND.Facts.Rb_quwods_eq (F : IND.Facts ag G ε h) (hT : T.WF) (hT' : T'.WF)
    (hy : ag none = ag (some y')) (hc1 : T.countLabel none = 1) (hc2 : T.countLabel (some y') = 1)
    (hc3 : T'.countLabel none = 1) (q' : Path T') :
    Rb_quwods ownerInfo (IND.ag' ag) G ε T' q' = Rb_quwods ownerInfo ag G ε T (h.back IND.bk q') := by
  have hU : UniqM (IND.M y' ι) T := UniqM.of_countLabel fun z hz => by
    rcases hz with rfl | rfl
    · exact hc1.le
    · exact hc2.le
  have hU' : UniqM (fun w => w = none) T' := UniqM.of_countLabel fun w hw => by
    subst hw
    exact hc3.le
  unfold Rb_quwods pathSum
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
        unfold dmu muAct
        rw [ha, hact']
        simp only
        rw [F.muActDec_eq x1' hq' a, F.mu_eq x1' hq']
      · have hG : ag none ∈ G := by
          rw [h5] at hg
          exact of_decide_eq_true hg
        have hs1 : ∀ q ∈ (ownerInfo : InfoModel I _ O K).cls T ag G (h.back IND.bk x1'),
            q = h.back IND.bk x1' :=
          ownerInfo_cls_singleton ag G hU (by simp [h4, GTree.label?]) (Or.inl rfl)
        have hs1' : ∀ q ∈ (ownerInfo : InfoModel I _ O K).cls T' (IND.ag' ag) G x1', q = x1' :=
          ownerInfo_cls_singleton (IND.ag' ag) G hU' (by simp [h5, GTree.label?]) rfl
        unfold dmu muAct
        rw [h6, h7]
        simp only
        rw [muActDec_eq_mmT ag G ε hT _ hs1 h4 hG (some i), mu_eq_mmT ag G ε _ hs1,
          muActDec_eq_mmT (IND.ag' ag) G ε hT' x1' hs1' h5 hG (Sum.inr i),
          mu_eq_mmT (IND.ag' ag) G ε x1' hs1', h4, h5]
        simp only [Option.elim, Sum.elim_inr]
        rw [mmT_eq_of_domΦ (IND.Φ_surj (y' := y') (ι := ι)) (DomΦ.relabel (IND.hag ag) _ ((IND.hΦ hF).2 i))
            (DomΦ'.relabel (IND.hag ag) _ ((IND.hΦ hF).2 i)),
          mmT_eq_of_domΦ (IND.Φ_surj (y' := y') (ι := ι)) (IND.root ag G ε hy hF) (IND.root' ag G ε hy hF)]
    · rfl
  · rintro ⟨x1, x2⟩ ⟨x3, x4⟩ ⟨x1', x2'⟩ ⟨child', other, c, hF, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    subst h1
    have e3 : x3.subtree = GTree.decision (some y') child' := by rw [h2, Path.subtree_snoc, h8]
    by_cases hG : ag none ∈ G
    · have hg1 : (h.back IND.bk x1').subtree.isGdec ag G = true := by
        rw [h3]; exact decide_eq_true hG
      have hg2 : x3.subtree.isGdec ag G = true := by
        rw [e3]; exact decide_eq_true (hy ▸ hG)
      have hg3 : x1'.subtree.isGdec (IND.ag' ag) G = true := by
        rw [h4]; exact decide_eq_true hG
      rw [if_pos hg1, if_pos hg2, if_pos hg3]
      have hs1 : ∀ q ∈ (ownerInfo : InfoModel I _ O K).cls T ag G (h.back IND.bk x1'),
          q = h.back IND.bk x1' :=
        ownerInfo_cls_singleton ag G hU (by simp [h3, GTree.label?]) (Or.inl rfl)
      have hs3 : ∀ q ∈ (ownerInfo : InfoModel I _ O K).cls T ag G x3, q = x3 :=
        ownerInfo_cls_singleton ag G hU (by simp [e3, GTree.label?]) (Or.inr rfl)
      have hs1' : ∀ q ∈ (ownerInfo : InfoModel I _ O K).cls T' (IND.ag' ag) G x1', q = x1' :=
        ownerInfo_cls_singleton (IND.ag' ag) G hU' (by simp [h4, GTree.label?]) rfl
      unfold dmu muAct
      rw [h5, h6, h7]
      simp only
      rw [muActDec_eq_mmT ag G ε hT _ hs1 h3 hG none, mu_eq_mmT ag G ε _ hs1,
        muActDec_eq_mmT ag G ε hT x3 hs3 e3 (hy ▸ hG) c, mu_eq_mmT ag G ε x3 hs3,
        muActDec_eq_mmT (IND.ag' ag) G ε hT' x1' hs1' h4 hG (Sum.inl c),
        mu_eq_mmT (IND.ag' ag) G ε x1' hs1', h3, e3, h4]
      simp only [Option.elim, Sum.elim_inl]
      rw [mmT_eq_of_domΦ (IND.Φ_surj (y' := y') (ι := ι)) (DomΦ.relabel (IND.hag ag) _ ((IND.hΦ hF).1 c))
          (DomΦ'.relabel (IND.hag ag) _ ((IND.hΦ hF).1 c)),
        mmT_eq_of_domΦ (IND.Φ_surj (y' := y') (ι := ι)) (IND.root ag G ε hy hF) (IND.root' ag G ε hy hF)]
      ring
    · simp [h3, e3, h4, GTree.isGdec, IND.ag', ← hy, hG]

/-- backward responsibility of variant 0 -/
theorem IND.Facts.Rb_clbodm_eq (F : IND.Facts ag G ε h) (hy : ag none = ag (some y')) (q' : Path T') :
    Rb_clbodm (IND.ag' ag) G ε T' q' = Rb_clbodm ag G ε T (h.back IND.bk q') := by
  unfold Rb_clbodm
  rw [(F.corr0 q').any_eq ?_ ?_]
  · rintro ⟨x1, x2⟩ ⟨x1', x2'⟩ ⟨h1, h2, hc, -⟩
    simp only at h1 h2 hc
    subst h1
    simp only [h2, hc, F.cert x1']
  · rintro ⟨x1, x2⟩ ⟨x3, x4⟩ ⟨x1', x2'⟩ ⟨child', other, c, hF, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    subst h1
    have e3 : x3.subtree = GTree.decision (some y') child' := by rw [h2, Path.subtree_snoc, h8]
    simp only [h8, h9, h10]
    rw [h3, h4, e3]
    have i1 : (IND.T₀ child' other).certain ε = true →
        (GTree.decision (S := S.addLabel (Ix.opt ι)) (some y') child').certain ε = true :=
      GTree.certain_decision_imp (S := S.addLabel (Ix.opt ι)) ε none
        (fun a => Option.elim a (GTree.decision (some y') child') other) none
    have i2 : (GTree.decision (S := S.addLabel (Ix.opt ι)) (some y') child').certain ε = true →
        (child' c).certain ε = true :=
      GTree.certain_decision_imp (S := S.addLabel (Ix.opt ι)) ε (some y') child' c
    simp only [GTree.isGdec, GTree.certain_relabelA, IND.cert_root, IND.ag', Option.elim, ← hy]
    by_cases hG : ag none ∈ G
    · simp only [hG, decide_true, Bool.true_and]
      cases hA : (child' c).certain ε <;>
        cases hB : (GTree.decision (S := S.addLabel (Ix.opt ι)) (some y') child').certain ε <;>
        cases hC : (IND.T₀ child' other).certain ε <;> simp_all
    · simp [hG]

/-- forward responsibility of variant 1 at decision positions other than the merged node -/
theorem IND.Facts.Rf_lbods_eq (F : IND.Facts ag G ε h) (q' : Path T') (hq' : q'.subtree.isDecision = true)
    (hloc : q' ∉ h.localPositions) : Rf_lbods (IND.ag' ag) G ε T' q' = Rf_lbods ag G ε T (h.back IND.bk q') := by
  obtain ⟨w, hw⟩ := GTree.label?_of_isDecision hq'
  obtain ⟨z, rfl⟩ : ∃ z, w = some z := by
    cases w with
    | none => exact absurd (F.loc q' hw) hloc
    | some z => exact ⟨z, rfl⟩
  unfold Rf_lbods
  refine (stepMax_congr_decΦ _ _ (h.back IND.bk q') q' (F.lab q' z hw) hw
    fun s s' a hs hs' => ?_).symm
  unfold dgamma dgammaT
  obtain ⟨hd, hd'⟩ := F.step q' s' s z a hs hs'
  rw [gammaT_eq_of_domΦ ag (IND.ag' ag) G ε (IND.Φ_surj (y' := y') (ι := ι)) hd hd', F.gammaT_eq q']

/-- forward responsibility of variant 2 at decision positions other than the merged node -/
theorem IND.Facts.Rf_quwods_eq (F : IND.Facts ag G ε h) (q' : Path T') (hq' : q'.subtree.isDecision = true)
    (hloc : q' ∉ h.localPositions) :
    Rf_quwods ownerInfo (IND.ag' ag) G ε T' q' = Rf_quwods ownerInfo ag G ε T (h.back IND.bk q') := by
  obtain ⟨w, hw⟩ := GTree.label?_of_isDecision hq'
  obtain ⟨z, rfl⟩ : ∃ z, w = some z := by
    cases w with
    | none => exact absurd (F.loc q' hw) hloc
    | some z => exact ⟨z, rfl⟩
  unfold Rf_quwods
  refine (stepMax_congr_decΦ _ _ (h.back IND.bk q') q' (F.lab q' z hw) hw
    fun s s' a hs hs' => ?_).symm
  unfold dmu muAct
  rw [hs, hs']
  simp only
  rw [F.muActDec_eq q' hw a, F.mu_eq q' hw]

end INDfacts

theorem clbodm_IND : (clbodm K).IND := by
  intro I O _ S y' ι ag T T' hT hT' h ε _ G hy hc1 hc2 hc3 hc4 hc5 q'
  have F := IND.facts ag G ε h hT hy hc1 hc2 hc4 hc5
  exact ⟨fun _ => F.Rb_clbodm_eq hy q', fun _ _ => rfl⟩

theorem lbods_IND : (lbods K).IND := by
  intro I O _ S y' ι ag T T' hT hT' h ε _ G hy hc1 hc2 hc3 hc4 hc5 q'
  have F := IND.facts ag G ε h hT hy hc1 hc2 hc4 hc5
  exact ⟨fun _ => F.Rb_lbods_eq hy q', fun hd hloc => F.Rf_lbods_eq q' hd hloc⟩

theorem quwods_IND : (quwods (ownerInfos K)).IND := by
  intro I O _ S y' ι ag T T' hT hT' h ε _ G hy hc1 hc2 hc3 hc4 hc5 q'
  have F := IND.facts ag G ε h hT hy hc1 hc2 hc4 hc5
  exact ⟨fun _ => F.Rb_quwods_eq hT hT' hy hc1 hc2 hc3 q', fun hd hloc => F.Rf_quwods_eq q' hd hloc⟩

/-! ### The counterexample for variants 3 and 4 (Fig. 3, hesitation II) -/

namespace Examples.INDfail

/-- the inner node's label `0` with two actions: `0` = try after all, `1` = pass -/
abbrev Sg : Sig where
  Y := Fin 1
  ys := [0]
  mem_ys := fun y => by fin_cases y; simp
  act := fun _ => .fin 1

/-- the signature of the original tree: outer label `none` (actions `none` = hesitate,
`some 0` = don't hesitate) and inner label `some 0` -/
abbrev Sg₁ : Sig := Sg.addLabel (.opt (.fin 0))
/-- the signature of the merged tree -/
abbrev Sg₂ : Sig := Sg₁.addLabel (.sum (.fin 1) (.fin 0))

def ag : Sg₁.Y → Unit := fun _ => ()
def ag' : Sg₂.Y → Unit := fun _ => ()
def ε (o : Fin 7) : Prop := o = 5 ∨ o = 6
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 5 ∨ o = 6))

/-- below "try after all": ambiguity between `4` (fails) and `6` (succeeds); below "pass": `5` -/
def child' : Fin 2 → GTree Sg₁ (Fin 7) ℚ
  | 0 => .ambiguity (.fin 1) fun k => Fin.cases (.outcome 4) (fun _ => .outcome 6) k
  | 1 => .outcome 5
def other : Fin 1 → GTree Sg₁ (Fin 7) ℚ := fun _ => .outcome 3

abbrev T : GTree Sg₁ (Fin 7) ℚ :=
  .decision none fun a => Option.elim a (.decision (some 0) child') other
abbrev T' : GTree Sg₂ (Fin 7) ℚ :=
  .decision none fun j => Sum.elim (fun c => (child' c).relabel (Sg₁.addLabelHom _))
    (fun i => (other i).relabel (Sg₁.addLabelHom _)) j

def l : IND (S := Sg) 0 (.fin 0) T T' := @IND.merge Sg (Fin 7) _ 0 (Ix.fin 0) child' other
def h : Ctx (Sg₁.addLabelHom _) (IND (S := Sg) 0 (.fin 0)) T T' := .here l

/-- hesitate and then pass: outcome `5` -/
def v5 : Path T' := .cons (.dec (.inl 1)) .here

theorem wf : T.WF := by decide
theorem wf' : T'.WF := by decide
theorem count1 : T.countLabel none = 1 := by decide
theorem count2 : T.countLabel (some 0) = 1 := by decide
theorem count3 : T'.countLabel none = 1 := by decide
theorem count4 : T'.countLabel (some none) = 0 := by decide
theorem count5 : T'.countLabel (some (some 0)) = 0 := by decide

theorem Rb_odquws_T' : Rb_odquws ownerInfo ag' {()} ε T' v5 = 1 := by decide +kernel
theorem Rb_odquws_T : Rb_odquws ownerInfo ag {()} ε T (h.back IND.bk v5) = 2 := by decide +kernel
theorem Rb_odquwns_T' : Rb_odquwns ownerInfo ag' {()} ε T' v5 = 1 := by decide +kernel
theorem Rb_odquwns_T : Rb_odquwns ownerInfo ag {()} ε T (h.back IND.bk v5) = 2 := by decide +kernel

end Examples.INDfail

open Examples.INDfail in
/-- variant 3 violates (IND) (Fig. 3, hesitation II) -/
theorem odquws_not_IND : ¬ (odquws (ownerInfos ℚ)).IND := by
  intro hax
  have := (hax Sg 0 (.fin 0) ag wf wf' h ε {()} rfl count1 count2 count3 count4 count5 v5).1 rfl
  have h1 : Rb_odquws ownerInfo ag' {()} ε T' v5 = Rb_odquws ownerInfo ag {()} ε T (h.back IND.bk v5) := this
  rw [Rb_odquws_T', Rb_odquws_T] at h1
  norm_num at h1

open Examples.INDfail in
/-- variant 4 violates (IND) (Fig. 3, hesitation II) -/
theorem odquwns_not_IND : ¬ (odquwns (ownerInfos ℚ)).IND := by
  intro hax
  have := (hax Sg 0 (.fin 0) ag wf wf' h ε {()} rfl count1 count2 count3 count4 count5 v5).1 rfl
  have h1 : Rb_odquwns ownerInfo ag' {()} ε T' v5 = Rb_odquwns ownerInfo ag {()} ε T (h.back IND.bk v5) := this
  rw [Rb_odquwns_T', Rb_odquwns_T] at h1
  norm_num at h1

end Responsibility

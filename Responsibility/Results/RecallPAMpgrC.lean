import Responsibility.Results.RecallPAMpgrO

/-!
# (PAMpgr) for the atom closures eodpsuw.t and eodksuw.t

The transfer `RF.atomClosure_PAMpgr` mirrors `RF.atomClosure_PAMci` (`Results/RecallPAMt.lean`):
given a union of atoms `M'` of the new tree, the union of atoms `M` of the old tree agrees with
`M'` on the labels still present and puts a label of the removed branch into `M` iff some
nesting ancestor of the same agent with a present label is in `M'`.  Complete information is
replaced by perfect group recall, which gives the needed facts about nesting of the group's
labels through the group's history: for labels `a`, `b` of the group and a node `w` of label `b`,
`a` is nested above `b` iff `a` occurs in the history of `w` (`nest_iff_hist`).  Hence the
ancestors of a label form a chain (`chain_pgr`), nesting is transitive (`trans_pgr`), and the
nesting of present labels survives the removal (`nest_present`, via the history of the new tree,
`gHist_back`).  The fictitious group either owns the rewritten node ((PAMpgr) of the base) or not
((PAMoutpgr), with the group itself as the supergroup).

Results: `eodpsuw_t_PAMpgr` (eodpsuw.t), `eodksuw_t_PAMpgr` (eodksuw.t).
-/

set_option linter.deprecated false

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {S : Sig} {O : Type}

namespace RecallPAMpgr

open RecallPAMt

/-! ### Nesting and histories -/

section nest
variable {I : Type} [DecidableEq I]

/-- a nested pair is a node and a node strictly below it -/
theorem exists_strict_of_nestPairs : ∀ {t : GTree S O K} {a b : S.Y}, (a, b) ∈ t.nestPairs →
    ∃ (x : Path t) (s : Step x.subtree) (ρ : Path s.target), x.subtree.label? = some a ∧
      (x.append (.cons s ρ)).subtree.label? = some b
  | .outcome _, _, _, h => by simp [GTree.nestPairs] at h
  | .decision _ child, _, _, h => by
      rcases GTree.mem_nestPairs_decision.1 h with ⟨c, ⟨rfl, hb⟩ | h'⟩
      · obtain ⟨ρ, hρ⟩ := GTree.exists_path_of_mem_decLabels hb
        exact ⟨.here, .dec c, ρ, rfl, hρ⟩
      · obtain ⟨x, s, ρ, hx, hb⟩ := exists_strict_of_nestPairs (t := child c) h'
        exact ⟨.cons (.dec c) x, s, ρ, hx, hb⟩
  | .ambiguity _ child, _, _, h => by
      obtain ⟨i, h'⟩ := GTree.mem_nestPairs_ambiguity.1 h
      obtain ⟨x, s, ρ, hx, hb⟩ := exists_strict_of_nestPairs (t := child i) h'
      exact ⟨.cons (.amb i) x, s, ρ, hx, hb⟩
  | .chance _ _ child, _, _, h => by
      obtain ⟨i, h'⟩ := GTree.mem_nestPairs_chance.1 h
      obtain ⟨x, s, ρ, hx, hb⟩ := exists_strict_of_nestPairs (t := child i) h'
      exact ⟨.cons (.chn i) x, s, ρ, hx, hb⟩

variable {ag : OwnerMap S I} {G : Group I} {T : GTree S O K}

/-- a label in the history of a node is nested above the node's label -/
theorem nest_of_hist {w : Path T} {b : S.Y} (hw : w.subtree.label? = some b)
    {e : Σ y : S.Y, S.Act y} (he : e ∈ w.gHist ag G) : (e.1, b) ∈ T.nestPairs := by
  obtain ⟨x, hx, hl, -, -⟩ := Path.mem_gHist ag G w he
  exact nestPairs_of_prefix w hw x hx hl

/-- **nesting of the group's labels is membership in the history** -/
theorem hist_of_nest (hpgr : T.PerfectGroupRecall ag G) {a b : S.Y} (ha : ag a ∈ G)
    (hb : ag b ∈ G) (hn : (a, b) ∈ T.nestPairs) {w : Path T} (hw : w.subtree.label? = some b) :
    ∃ c : S.Act a, (⟨a, c⟩ : Σ y : S.Y, S.Act y) ∈ w.gHist ag G := by
  obtain ⟨x, s, ρ, hx, hb'⟩ := exists_strict_of_nestPairs hn
  obtain ⟨a', c, hs, hxl, -⟩ := actAt_of_isGdec ag G
    (by rw [isGdec_eq_of_label ag G hx]; exact decide_eq_true ha) s
  have ha' : a' = a := by rw [hx] at hxl; exact (Option.some.inj hxl).symm
  subst ha'
  refine ⟨c, ?_⟩
  rw [hpgr w _ b hb hw hb', Path.gHist_append, Path.gHist_cons', Step.gEntry_of_actAt ag G s hs,
    if_pos ha]
  simp

theorem chain_pgr (hpgr : T.PerfectGroupRecall ag G) {a a' c : S.Y} (ha : ag a ∈ G)
    (ha' : ag a' ∈ G) (hc : ag c ∈ G) (h1 : (a, c) ∈ T.nestPairs) (h2 : (a', c) ∈ T.nestPairs) :
    a = a' ∨ (a, a') ∈ T.nestPairs ∨ (a', a) ∈ T.nestPairs := by
  obtain ⟨w, hw⟩ := GTree.exists_path_of_mem_decLabels (GTree.mem_decLabels_of_nestPairs h1).2
  obtain ⟨c₁, hc₁⟩ := hist_of_nest hpgr ha hc h1 hw
  obtain ⟨c₂, hc₂⟩ := hist_of_nest hpgr ha' hc h2 hw
  obtain ⟨x, hxl, -, hx⟩ := Path.mem_gHist' ag G w hc₁
  obtain ⟨x', hxl', -, hx'⟩ := Path.mem_gHist' ag G w hc₂
  rcases lt_trichotomy (x.gHist ag G).length (x'.gHist ag G).length with hl | hl | hl
  · exact Or.inr (Or.inl (nest_of_hist (e := ⟨a, c₁⟩) hxl'
      ((List.prefix_of_lt hx hx' hl).subset (List.mem_append_right _ (List.mem_singleton_self _)))))
  · have e1 := List.eq_of_prefix_of_length_eq ((List.prefix_append _ _).trans hx)
      ((List.prefix_append _ _).trans hx') hl
    rw [e1] at hx
    have := List.eq_of_append_singleton_prefix hx hx'
    exact Or.inl (congrArg Sigma.fst this)
  · exact Or.inr (Or.inr (nest_of_hist (e := ⟨a', c₂⟩) hxl
      ((List.prefix_of_lt hx' hx hl).subset (List.mem_append_right _ (List.mem_singleton_self _)))))

theorem trans_pgr (hpgr : T.PerfectGroupRecall ag G) {a b c : S.Y} (ha : ag a ∈ G)
    (hb : ag b ∈ G) (hc : ag c ∈ G) (h1 : (a, b) ∈ T.nestPairs) (h2 : (b, c) ∈ T.nestPairs) :
    (a, c) ∈ T.nestPairs := by
  obtain ⟨w, hw⟩ := GTree.exists_path_of_mem_decLabels (GTree.mem_decLabels_of_nestPairs h2).2
  obtain ⟨cb, hcb⟩ := hist_of_nest hpgr hb hc h2 hw
  obtain ⟨x, hxl, -, hx⟩ := Path.mem_gHist' ag G w hcb
  obtain ⟨ca, hca⟩ := hist_of_nest hpgr ha hb h1 hxl
  exact nest_of_hist (e := ⟨a, ca⟩) hw (hx.subset (List.mem_append_left _ hca))

end nest

/-! ### Labels and histories along the back map -/

section backhist
variable {I : Type} [DecidableEq I] {ι : Ix} (ag : OwnerMap S I) (G : Group I) {y : S.Y}
  (e : S.Act y ≃ (Ix.opt ι).T)

theorem gHist_relabelBack : ∀ {t : GTree S O K} (q : Path (t.relabel (S.addLabelHom ι))),
    (q.relabelBack (S.addLabelHom ι)).gHist ag G = (q.gHist (CAM.ag' ag y) G).map (CAM.actMap e)
  | .outcome _, .here => rfl
  | .decision _ _, .here => rfl
  | .ambiguity _ _, .here => rfl
  | .chance _ _ _, .here => rfl
  | .decision z _, .cons (.dec b) q => by
      show ((if ag z ∈ G then [(⟨z, (S.addLabelHom ι).actBack b⟩ : Σ y : S.Y, S.Act y)] else []) ++
          (q.relabelBack (S.addLabelHom ι)).gHist ag G) =
        ((if CAM.ag' ag y (some z) ∈ G then
            [(⟨some z, b⟩ : Σ y : (S.addLabel ι).Y, (S.addLabel ι).Act y)] else []) ++
          q.gHist (CAM.ag' ag y) G).map (CAM.actMap e)
      rw [gHist_relabelBack q, List.map_append]
      congr 1
      show _ = List.map (CAM.actMap e) (if ag z ∈ G then _ else _)
      split_ifs <;> rfl
  | .ambiguity _ _, .cons (.amb _) q => gHist_relabelBack q
  | .chance _ _ _, .cons (.chn _) q => gHist_relabelBack q

variable {child : S.Act y → GTree S O K}

/-- **the history along the back map** is the image of the history of the new tree -/
theorem gHist_back : ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι) O K}
    (h : Ctx (S.addLabelHom ι) (CAM ι) T T'),
    (∀ {t t'} (l : CAM ι t t'), ⟨t, t', l⟩ ∈ h.locals →
      (⟨t, t', l⟩ : Σ t t', CAM ι t t') = ⟨_, _, CAM.remove y e child⟩) →
    ∀ w' : Path T', (h.back CAM.bk w').gHist ag G = (w'.gHist (CAM.ag' ag y) G).map (CAM.actMap e)
  | _, _, .outcome _, _, .here => rfl
  | _, _, .here l, hloc1, w' => by
      have := hloc1 l List.mem_cons_self
      cases this
      cases w' with
      | here => rfl
      | cons s' r₁ =>
        cases s' with
        | dec i =>
          show ((if ag y ∈ G then [(⟨y, e.symm (some i)⟩ : Σ y : S.Y, S.Act y)] else []) ++
              (r₁.relabelBack (S.addLabelHom ι)).gHist ag G) =
            ((if CAM.ag' ag y none ∈ G then
                [(⟨none, i⟩ : Σ y : (S.addLabel ι).Y, (S.addLabel ι).Act y)] else []) ++
              r₁.gHist (CAM.ag' ag y) G).map (CAM.actMap e)
          rw [gHist_relabelBack ag G e r₁, List.map_append]
          congr 1
          show _ = List.map (CAM.actMap e) (if ag y ∈ G then _ else _)
          split_ifs <;> rfl
  | _, _, .decision _ _, _, .here => rfl
  | _, _, .decision z hc, hloc1, .cons (.dec b) w'' => by
      show ((if ag z ∈ G then [(⟨z, (S.addLabelHom ι).actBack b⟩ : Σ y : S.Y, S.Act y)] else []) ++
          ((hc b).back CAM.bk w'').gHist ag G) =
        ((if CAM.ag' ag y (some z) ∈ G then
            [(⟨some z, b⟩ : Σ y : (S.addLabel ι).Y, (S.addLabel ι).Act y)] else []) ++
          w''.gHist (CAM.ag' ag y) G).map (CAM.actMap e)
      rw [gHist_back (hc b) (fun l hl => hloc1 l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩)) w'',
        List.map_append]
      congr 1
      show _ = List.map (CAM.actMap e) (if ag z ∈ G then _ else _)
      split_ifs <;> rfl
  | _, _, .ambiguity _ _, _, .here => rfl
  | _, _, .ambiguity _ hc, hloc1, .cons (.amb i) w'' =>
      gHist_back (hc i) (fun l hl => hloc1 l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩)) w''
  | _, _, .chance _ _ _, _, .here => rfl
  | _, _, .chance _ _ hc, hloc1, .cons (.chn i) w'' =>
      gHist_back (hc i) (fun l hl => hloc1 l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩)) w''

end backhist

section labelsback
variable {I : Type} [DecidableEq I] {ι : Ix} {y : S.Y} {e : S.Act y ≃ (Ix.opt ι).T}
  {child : S.Act y → GTree S O K} {T : GTree S O K} {T' : GTree (S.addLabel ι) O K}
  (h : Ctx (S.addLabelHom ι) (CAM ι) T T')
  (hloc1 : ∀ {t t'} (l : CAM ι t t'), ⟨t, t', l⟩ ∈ h.locals →
    (⟨t, t', l⟩ : Σ t t', CAM ι t t') = ⟨_, _, CAM.remove y e child⟩)
  (hc1 : T.countLabel y = 1)
  {q : Path T'} (hloc : h.localPositions = [q]) (hqn : q.subtree.label? = some none)
  (hqb : (h.back CAM.bk q).subtree.label? = some y)

theorem elim_fwd (z : S.Y) : (fwd y z).elim y id = z := by
  unfold fwd
  split_ifs with h
  · exact h.symm
  · rfl

theorem fwd_elim {z' : Option S.Y} (h : z' ≠ some y) : fwd y (z'.elim y id) = z' := by
  cases z' with
  | none => exact fwd_self y
  | some z => exact fwd_of_ne fun h' => h (by rw [show z = y from h'])

include hloc hqn hqb in
/-- labels along the back map -/
theorem label_back (w' : Path T') {z' : Option S.Y} (hw' : w'.subtree.label? = some z') :
    (h.back CAM.bk w').subtree.label? = some (z'.elim y id) := by
  cases z' with
  | none =>
    have := Ctx.mem_localPositions_of_label none (fun z => Option.some_ne_none z) h
      (fun l _ q₁ hq₁ => by
        cases l with
        | remove _ e₁ child₁ => exact CAM.loc e₁ child₁ q₁ hq₁) w' hw'
    rw [hloc, List.mem_singleton] at this
    subst this
    exact hqb
  | some z => exact Ctx.back_labelΦ CAM.bk h (fun l _ => CAM.bk_label l) w' z hw'

include hloc1 hc1 hloc hqn hqb in
/-- **nesting of present labels of the group survives the removal** -/
theorem nest_present {ag : OwnerMap S I} {G : Group I} (hpgr : T.PerfectGroupRecall ag G) {a b : S.Y}
    (ha : ag a ∈ G) (hb : ag b ∈ G) (hn : (a, b) ∈ T.nestPairs) (hPb : fwd y b ∈ T'.decLabels) :
    (fwd y a, fwd y b) ∈ T'.nestPairs := by
  have hqm : q ∈ h.localPositions := hloc ▸ List.mem_singleton_self q
  obtain ⟨w', hw'⟩ := GTree.exists_path_of_mem_decLabels hPb
  have hwb := label_back h hloc hqn hqb w' hw'
  rw [elim_fwd] at hwb
  obtain ⟨c, hc⟩ := hist_of_nest hpgr ha hb hn hwb
  rw [gHist_back ag G e h hloc1 w'] at hc
  obtain ⟨e', he', hee⟩ := List.mem_map.1 hc
  have he1 : e'.1.elim y id = a := by
    have := congrArg Sigma.fst hee
    obtain ⟨z', c'⟩ := e'
    cases z' <;> exact this
  have hne : e'.1 ≠ some y := by
    intro h'
    obtain ⟨x, -, hxl, -, -⟩ := Path.mem_gHist (CAM.ag' ag y) G w' he'
    exact not_occ_some_y h hc1 hqm hqn hqb (h' ▸ ⟨x.1, hxl⟩)
  have := nest_of_hist hw' he'
  rwa [← fwd_elim hne, he1] at this

include hloc hqn hqb hc1 in
theorem labels_back {z' : Option S.Y} (hz' : z' ∈ T'.decLabels) :
    ∃ z ∈ T.decLabels, z' = fwd y z := by
  have hqm : q ∈ h.localPositions := hloc ▸ List.mem_singleton_self q
  obtain ⟨w', hw'⟩ := GTree.exists_path_of_mem_decLabels hz'
  have hb := label_back h hloc hqn hqb w' hw'
  refine ⟨_, GTree.mem_decLabels_of_label _ hb, ?_⟩
  refine (fwd_elim fun h' => ?_).symm
  exact not_occ_some_y h hc1 hqm hqn hqb (h' ▸ ⟨w', hw'⟩)

end labelsback

end RecallPAMpgr

open RecallPAMpgr RecallPAMt

namespace RF

/-- **the atom closure has (PAMpgr)** when the base has (PAMpgr), its form for nodes of other
agents, and depends on the assignment only through membership at occurring labels -/
theorem atomClosure_PAMpgr (R : RF K) (hO : R.OccOnly) (hP : R.PAMpgr) (hQ : R.PAMoutpgr) :
    R.atomClosure.PAMpgr := by
  intro I O _ S ι ag y T T' hT hT' h ε _ G q hlab hpos hy hc1 hpgr r hr
  classical
  obtain ⟨x₀, hx₀, hx₀y⟩ := List.map_eq_singleton_iff.1 hlab
  obtain ⟨t, t', l, hl, hqs, hb⟩ := Ctx.exists_of_mem_localPositions CAM.bk
    (fun l => by cases l; rfl) h q (hpos ▸ List.mem_singleton_self q)
  have hlx : (⟨t, t', l⟩ : Σ t t', Responsibility.CAM ι t t') = x₀ := by
    rw [hx₀] at hl
    exact List.mem_singleton.1 hl
  subst hlx
  cases l with
  | remove y₀ e child =>
  have hy₀ : y₀ = y := hx₀y
  subst hy₀
  have hloc1 : ∀ {t₁ t₁'} (l₁ : Responsibility.CAM ι t₁ t₁'), ⟨t₁, t₁', l₁⟩ ∈ h.locals →
      (⟨t₁, t₁', l₁⟩ : Σ t t', Responsibility.CAM ι t t') = ⟨_, _, CAM.remove y₀ e child⟩ :=
    fun l₁ hl₁ => by
      rw [hx₀] at hl₁
      exact List.mem_singleton.1 hl₁
  have hqn : q.subtree.label? = some none := by rw [hqs]; rfl
  have hqb : (h.back CAM.bk q).subtree.label? = some y₀ := by rw [hb]; rfl
  have hPres : ∀ a b, ag a ∈ G → ag b ∈ G → (a, b) ∈ T.nestPairs → fwd y₀ b ∈ T'.decLabels →
      (fwd y₀ a, fwd y₀ b) ∈ T'.nestPairs := fun a b ha hb hn hP =>
    nest_present h hloc1 hc1 hpos hqn hqb hpgr ha hb hn hP
  refine R.atomClosure_Rb_le _ T' ε fun M' hM' => ?_
  obtain ⟨hsub', hcl'⟩ := mem_atomSets.1 hM'
  let P : S.Y → Prop := fun z => fwd y₀ z ∈ T'.decLabels
  let M : Finset S.Y := (labelsOf ag G).filter fun z => (P z ∧ fwd y₀ z ∈ M') ∨
    (¬ P z ∧ ∃ a, (a, z) ∈ T.nestPairs ∧ ag a = ag z ∧ P a ∧ fwd y₀ a ∈ M')
  have hmem : ∀ z, z ∈ M ↔ ag z ∈ G ∧ ((P z ∧ fwd y₀ z ∈ M') ∨
      (¬ P z ∧ ∃ a, (a, z) ∈ T.nestPairs ∧ ag a = ag z ∧ P a ∧ fwd y₀ a ∈ M')) := fun z => by
    simp only [M, Finset.mem_filter, mem_labelsOf]
  have hG' : ∀ z, fwd y₀ z ∈ M' → ag z ∈ G := fun z hz => by
    have := mem_labelsOf.1 (hsub' hz)
    rw [← ag'_fwd ag y₀ z]
    exact this
  have hMP : ∀ z, P z → (z ∈ M ↔ fwd y₀ z ∈ M') := fun z hp => by
    rw [hmem]
    constructor
    · rintro ⟨-, ⟨-, h'⟩ | ⟨h', -⟩⟩
      · exact h'
      · exact absurd hp h'
    · intro h'
      exact ⟨hG' z h', Or.inl ⟨hp, h'⟩⟩
  have hMnP : ∀ z, ¬ P z → (z ∈ M ↔ ag z ∈ G ∧
      ∃ a, (a, z) ∈ T.nestPairs ∧ ag a = ag z ∧ P a ∧ fwd y₀ a ∈ M') := fun z hp => by
    rw [hmem]
    constructor
    · rintro ⟨hg, ⟨h', -⟩ | ⟨-, h'⟩⟩
      · exact absurd h' hp
      · exact ⟨hg, h'⟩
    · rintro ⟨hg, h'⟩
      exact ⟨hg, Or.inr ⟨hp, h'⟩⟩
  have hcl'' : ∀ a b, (fwd y₀ a, fwd y₀ b) ∈ T'.nestPairs → ag a = ag b →
      (fwd y₀ a ∈ M' ↔ fwd y₀ b ∈ M') := fun a b hn he =>
    hcl' _ hn (by
      show CAM.ag' ag y₀ (fwd y₀ a) = CAM.ag' ag y₀ (fwd y₀ b)
      rw [ag'_fwd, ag'_fwd]
      exact he)
  have hMat : M ∈ atomSets ag T G := by
    refine mem_atomSets.2 ⟨Finset.filter_subset _ _, fun pr hpr he => ?_⟩
    rcases pr with ⟨a, b⟩
    simp only at he ⊢
    by_cases hbG : ag b ∈ G
    · have haG : ag a ∈ G := he ▸ hbG
      by_cases hPb : P b
      · have hn := hPres a b haG hbG hpr hPb
        have hPa : P a := (GTree.mem_decLabels_of_nestPairs hn).1
        rw [hMP a hPa, hMP b hPb]
        exact hcl'' a b hn he
      · rw [hMnP b hPb]
        by_cases hPa : P a
        · rw [hMP a hPa]
          constructor
          · intro h1
            exact ⟨hbG, a, hpr, he, hPa, h1⟩
          · rintro ⟨-, a0, h0, he0, hP0, hm0⟩
            have ha0G : ag a0 ∈ G := he0 ▸ hbG
            rcases chain_pgr hpgr haG ha0G hbG hpr h0 with rfl | hn | hn
            · exact hm0
            · exact (hcl'' a a0 (hPres a a0 haG ha0G hn hP0) (he.trans he0.symm)).2 hm0
            · exact (hcl'' a0 a (hPres a0 a ha0G haG hn hPa) (he0.trans he.symm)).1 hm0
        · rw [hMnP a hPa]
          constructor
          · rintro ⟨-, a1, h1, he1, hP1, hm1⟩
            have ha1G : ag a1 ∈ G := he1 ▸ haG
            exact ⟨hbG, a1, trans_pgr hpgr ha1G haG hbG h1 hpr, he1.trans he, hP1, hm1⟩
          · rintro ⟨-, a0, h0, he0, hP0, hm0⟩
            refine ⟨haG, ?_⟩
            have ha0G : ag a0 ∈ G := he0 ▸ hbG
            rcases chain_pgr hpgr haG ha0G hbG hpr h0 with rfl | hn | hn
            · exact absurd hP0 hPa
            · exact absurd (GTree.mem_decLabels_of_nestPairs (hPres a a0 haG ha0G hn hP0)).1 hPa
            · exact ⟨a0, hn, he0.trans he.symm, hP0, hm0⟩
    · have haG : ag a ∉ G := fun h' => hbG (he ▸ h')
      constructor
      · intro hm; exact absurd ((hmem a).1 hm).1 haG
      · intro hm; exact absurd ((hmem b).1 hm).1 hbG
  have hkey : ∀ z' ∈ T'.decLabels, (agFict (fun z : Option S.Y => z.elim (ag y₀) ag) M' z' ∈
      ({none} : Finset (Option I)) ↔ CAM.ag' (agFict ag M) y₀ z' ∈ ({none} : Finset (Option I))) := by
    intro z' hz'
    obtain ⟨z, -, rfl⟩ := labels_back h hc1 hpos hqn hqb hz'
    rw [agFict_mem_iff, ag'_fwd, agFict_mem_iff]
    exact (hMP z hz').symm
  have o := (hO _ (agFict (fun z : Option S.Y => z.elim (ag y₀) ag) M') (CAM.ag' (agFict ag M) y₀) T' ε
    {none} {none} hkey (q.append r)).1
  rw [o]
  refine le_trans ?_ (R.le_atomClosure_Rb ag T ε hMat _)
  have hm : ∀ z, agFict ag M z ∈ ({none} : Finset (Option I)) → ag z ∈ G := fun z hz =>
    mem_labelsOf.1 (Finset.filter_subset _ _ ((agFict_mem_iff ag M z).1 hz))
  by_cases hyM : y₀ ∈ M
  · exact hP S ι (agFict ag M) y₀ hT hT' h ε {none} q hlab hpos ((agFict_mem_iff ag M y₀).2 hyM) hc1
      (GTree.PerfectGroupRecall.mono hm hpgr) r hr
  · exact hQ S ι (agFict ag M) y₀ hT hT' h ε {none} q hlab hpos
      (fun h' => hyM ((agFict_mem_iff ag M y₀).1 h')) hc1 ag G hpgr hy hm r hr

end RF

/-- **eodpsuw.t has (PAMpgr)** -/
theorem eodpsuw_t_PAMpgr : (eodpsuw_t K).PAMpgr :=
  RF.atomClosure_PAMpgr _ eodpsuw_occOnly eodpsuw_PAMpgr eodpsuw_PAMoutpgr

/-- **eodksuw.t has (PAMpgr)** -/
theorem eodksuw_t_PAMpgr : (eodksuw_t K).PAMpgr :=
  RF.atomClosure_PAMpgr _ eodksuw_occOnly eodksuw_PAMpgr eodksuw_PAMoutpgr

end Responsibility

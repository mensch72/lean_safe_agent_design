import Responsibility.Results.PastWeighted
import Responsibility.Results.WeightedAgree

/-!
# Perfect group recall: (JFRpgr) and (JFRci) for eodpsuw, eodpsuw.t, PLW, PLW.t

`paper_v2/WEAK_FORMS.md` §4.  The four candidate functions fail (JFR) (Rock throwing: the pair
gets `2`), but the excess over `1` comes only from the group not recalling its own past.  This
file proves the weak forms:

* **(JFRpgr)** (`RF.JFRpgr`): if the group has *perfect group recall*
  (`GTree.PerfectGroupRecall`: all nodes of each of its information sets have the same history of
  the group's own (label, action) pairs) and no chance node lies above a decision node of the
  group (`GTree.chanceLate`), then `R_b ≤ 1`;
* **(JFRci)** (`RF.JFRci`): if the group has complete information (each of its labels occurs at
  most once) and no chance node lies strictly between its first and its last decision on the
  path to the outcome (`Path.noChanceAfterG` at every decision prefix of the group), then
  `R_b ≤ 1`.

Both follow from one bound for odrsuw (`Rb_odrsuw_le_one_of_recall`), whose hypotheses are perfect
group recall, uniqueness of the reachable member of each information set of the group in each
scenario (`ReachUnique`), and the absence of chance steps after the first decision of the group
on the paths to the members of the information sets met along the path.  The argument is the
telescoping of `WEAK_FORMS.md` §4.3: in a scenario every term is the shortfall
`W(c_q(a)) − W(q)` at the unique reachable member `q`, the members of consecutive decisions lie
on one path, and the sum along it telescopes to at most `1`.

Transfers:
* eodpsuw = odrsuw at every decision node of the group when its cells are single nodes
  (`Rb_eodpsuw_eq_Rb_odrsuw_of_cellG`), which `ReachUnique` gives;
* **PLW ≤ eodpsuw** everywhere (`Rb_eodksuw_le_Rb_eodpsuw`, `Rf_eodksuw_le_Rf_eodpsuw`): the fuzzy maximum of the
  shortfalls never exceeds their maximum over the pasts with positive membership; so every upper
  bound of eodpsuw holds for PLW, and of eodpsuw.t for PLW.t (`eodksuw_t_le_eodpsuw_t`);
* the atom closures: a fictitious group owning a set of labels of the group inherits perfect
  group recall, complete information and the chance conditions (`RF.atomClosure_JFRpgr`,
  `RF.atomClosure_JFRci`).

Results: `eodpsuw_JFRpgr`, `eodpsuw_t_JFRpgr`, `eodksuw_JFRpgr`, `eodksuw_t_JFRpgr`, `eodpsuw_JFRci`, `eodpsuw_t_JFRci`,
`eodksuw_JFRci`, `eodksuw_t_JFRci` (and the same for odrsuw, odrsuw.t).  The learning tree
(`Examples.LearnPGR`) shows that chance before the first decision breaks the cap under perfect
group recall when an information set straddles it (`3/2`, `learn_pgr_not_cap`).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {S : Sig} {O : Type}

/-! ### Definitions -/

section defs
variable {I : Type} [DecidableEq I]

/-- **perfect group recall**: all nodes of an information set of the group have the same
history of the group's own (label, action) pairs -/
def GTree.PerfectGroupRecall {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (ag : OwnerMap S I) (G : Group I) (T : GTree S O K) : Prop :=
  ∀ (p q : Path T) (y : S.Y), ag y ∈ G → p.subtree.label? = some y → q.subtree.label? = some y →
    p.gHist ag G = q.gHist ag G

/-- no chance node lies above a decision node of the group -/
def GTree.chanceLate {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (ag : OwnerMap S I) (G : Group I) : GTree S O K → Bool
  | .outcome _ => true
  | .decision y child => (S.act y).elems.all fun a => GTree.chanceLate ag G (child a)
  | .ambiguity ι child => ι.elems.all fun i => GTree.chanceLate ag G (child i)
  | .chance ι _ child => ι.elems.all fun i => (child i).decLabels.all fun z => !decide (ag z ∈ G)

/-- the path takes no chance step -/
def Path.noChn {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] : {t : GTree S O K} → Path t → Bool
  | _, .here => true
  | .decision _ _, .cons (.dec _) q => q.noChn
  | .ambiguity _ _, .cons (.amb _) q => q.noChn
  | .chance _ _ _, .cons (.chn _) _ => false

/-- the path takes no chance step after the first decision of the group on it -/
def Path.noChanceAfterG {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (ag : OwnerMap S I) (G : Group I) : {t : GTree S O K} → Path t → Bool
  | _, .here => true
  | .decision y _, .cons (.dec _) q => if ag y ∈ G then q.noChn else q.noChanceAfterG ag G
  | .ambiguity _ _, .cons (.amb _) q => q.noChanceAfterG ag G
  | .chance _ _ _, .cons (.chn _) q => q.noChanceAfterG ag G

/-- in every scenario, each information set of the group has at most one reachable member -/
def GTree.ReachUnique {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (ag : OwnerMap S I) (G : Group I) (T : GTree S O K) : Prop :=
  ∀ (τ : Profile S) (r : Res T) (y : S.Y) (q q' : Path T), ag y ∈ G →
    q.subtree.label? = some y → q'.subtree.label? = some y →
    Path.reachable ag G τ r q = true → Path.reachable ag G τ r q' = true → q = q'

end defs

/-! ### Snoc induction and the history of a snoc -/

section snoc

theorem Path.eq_here_or_snoc : ∀ {t : GTree S O K} (p : Path t),
    p = .here ∨ ∃ (q : Path t) (s : Step q.subtree), p = q.snoc s
  | _, .here => Or.inl rfl
  | _, .cons s p => by
      rcases Path.eq_here_or_snoc p with rfl | ⟨q, s', rfl⟩
      · exact Or.inr ⟨.here, s, rfl⟩
      · exact Or.inr ⟨.cons s q, s', rfl⟩

theorem Path.len_snoc : ∀ {t : GTree S O K} (p : Path t) (s : Step p.subtree),
    (p.snoc s).len = p.len + 1
  | _, .here, _ => rfl
  | _, .cons _ p, s => by
      show (p.snoc s).len + 1 = p.len + 1 + 1
      rw [Path.len_snoc p s]

/-- induction on paths by extension at the end -/
theorem Path.snoc_induction {t : GTree S O K} (P : Path t → Prop) (h0 : P .here)
    (hs : ∀ (p : Path t) (s : Step p.subtree), P p → P (p.snoc s)) : ∀ p, P p := by
  suffices h : ∀ n, ∀ p : Path t, p.len = n → P p from fun p => h _ p rfl
  intro n
  induction n with
  | zero =>
    intro p hp
    rcases Path.eq_here_or_snoc p with rfl | ⟨q, s, rfl⟩
    · exact h0
    · rw [Path.len_snoc] at hp; omega
  | succ n ih =>
    intro p hp
    rcases Path.eq_here_or_snoc p with rfl | ⟨q, s, rfl⟩
    · exact h0
    · rw [Path.len_snoc] at hp
      exact hs q s (ih q (by omega))

theorem Path.prefixes_snoc : ∀ {t : GTree S O K} (p : Path t) (s : Step p.subtree),
    (p.snoc s).prefixes = p.prefixes ++ [⟨p, s⟩]
  | _, .here, _ => rfl
  | _, .cons s' p, s => by
      simp only [Path.snoc, Path.prefixes, Path.prefixes_snoc p s, List.map_append]
      rfl

variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I)

theorem pathSum_snoc {T : GTree S O K} (Δ : (q : Path T) → Step q.subtree → K) (p : Path T)
    (s : Step p.subtree) :
    pathSum ag G T Δ (p.snoc s) =
      pathSum ag G T Δ p + (if p.subtree.isGdec ag G then Δ p s else 0) := by
  unfold pathSum
  rw [Path.prefixes_snoc, List.map_append, List.sum_append]
  simp

/-- the entry of a step in the group's history -/
def Step.gEntry : {t : GTree S O K} → Step t → List (Σ y : S.Y, S.Act y)
  | .decision y _, .dec a => if ag y ∈ G then [⟨y, a⟩] else []
  | _, .amb _ => []
  | _, .chn _ => []

theorem Path.gHist_snoc : ∀ {t : GTree S O K} (p : Path t) (s : Step p.subtree),
    (p.snoc s).gHist ag G = p.gHist ag G ++ s.gEntry ag G
  | _, .here, s => by
      cases s <;> simp [Path.snoc, Path.gHist, Step.gEntry]
  | .decision y _, .cons (.dec a) p, s => by
      simp only [Path.snoc, Path.gHist, Path.gHist_snoc p s, List.append_assoc]
      rfl
  | .ambiguity _ _, .cons (.amb _) p, s => Path.gHist_snoc (t := _) p s
  | .chance _ _ _, .cons (.chn _) p, s => Path.gHist_snoc (t := _) p s

theorem Step.gEntry_of_actAt {t : GTree S O K} (s : Step t) {y : S.Y} {a : S.Act y}
    (hs : s.actAt = some ⟨y, a⟩) : s.gEntry ag G = if ag y ∈ G then [⟨y, a⟩] else [] := by
  cases s with
  | dec a' =>
    simp only [Step.actAt, Option.some.injEq, Sigma.mk.injEq] at hs
    obtain ⟨rfl, ha⟩ := hs
    cases ha
    rfl
  | amb _ => cases hs
  | chn _ => cases hs

theorem Step.gEntry_of_actAt_none {t : GTree S O K} (s : Step t) (hs : s.actAt = none) :
    s.gEntry ag G = [] := by
  cases s with
  | dec _ => cases hs
  | amb _ => rfl
  | chn _ => rfl

theorem Step.gEntry_of_not_isGdec {t : GTree S O K} (s : Step t) (h : t.isGdec ag G = false) :
    s.gEntry ag G = [] := by
  cases s with
  | dec a =>
    simp only [GTree.isGdec, decide_eq_false_iff_not] at h
    simp [Step.gEntry, h]
  | amb _ => rfl
  | chn _ => rfl

/-- a step at a decision node carries its label and action -/
theorem exists_step_of_label {t : GTree S O K} {y : S.Y} (h : t.label? = some y) (a : S.Act y) :
    ∃ s : Step t, s.actAt = some ⟨y, a⟩ := by
  cases t with
  | decision y' child =>
    simp only [GTree.label?, Option.some.injEq] at h
    subst h
    exact ⟨.dec a, rfl⟩
  | outcome _ => cases h
  | ambiguity _ _ => cases h
  | chance _ _ _ => cases h

/-- the path sum restricted to the prefixes of the path -/
theorem pathSum_congr_prefixes {T : GTree S O K} {Δ Δ' : (q : Path T) → Step q.subtree → K}
    (p : Path T)
    (h : ∀ x ∈ p.prefixes, x.1.subtree.isGdec ag G = true → Δ x.1 x.2 = Δ' x.1 x.2) :
    pathSum ag G T Δ p = pathSum ag G T Δ' p := by
  unfold pathSum
  congr 1
  refine List.map_congr_left fun x hx => ?_
  split_ifs with hg
  · exact h x hx hg
  · rfl

theorem pathSum_mono {T : GTree S O K} {Δ Δ' : (q : Path T) → Step q.subtree → K}
    (h : ∀ (q : Path T) (s : Step q.subtree), q.subtree.isGdec ag G = true → Δ q s ≤ Δ' q s)
    (p : Path T) : pathSum ag G T Δ p ≤ pathSum ag G T Δ' p := by
  unfold pathSum
  refine List.sum_le_sum fun x _ => ?_
  split_ifs with hg
  · exact h _ _ hg
  · exact le_rfl

/-- prefixes of a reachable path are reachable -/
theorem Path.reachable_of_mem_prefixes (τ : Profile S) :
    ∀ {t : GTree S O K} (r : Res t) (z : Path t), Path.reachable ag G τ r z = true →
      ∀ x ∈ z.prefixes, Path.reachable ag G τ r x.1 = true
  | _, _, .here, _, x, hx => by simp [Path.prefixes] at hx
  | .decision y _, r, .cons (.dec a) z, hz, x, hx => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      simp only [Path.reachable, Bool.and_eq_true] at hz
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · rfl
      · simp only [Path.reachable, Bool.and_eq_true]
        exact ⟨hz.1, Path.reachable_of_mem_prefixes τ (r a) z hz.2 x' hx'⟩
  | .ambiguity _ _, (i, r), .cons (.amb j) z, hz, x, hx => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      simp only [Path.reachable, Bool.and_eq_true] at hz
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · rfl
      · simp only [Path.reachable, Bool.and_eq_true]
        exact ⟨hz.1, Path.reachable_of_mem_prefixes τ (r j) z hz.2 x' hx'⟩
  | .chance _ _ _, r, .cons (.chn j) z, hz, x, hx => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      simp only [Path.reachable, Bool.and_eq_true] at hz
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · rfl
      · simp only [Path.reachable, Bool.and_eq_true]
        exact ⟨hz.1, Path.reachable_of_mem_prefixes τ (r j) z hz.2 x' hx'⟩

/-- an entry of the group's history comes from a decision prefix of the group -/
theorem Path.mem_gHist : ∀ {t : GTree S O K} (p : Path t) {e : Σ y : S.Y, S.Act y},
    e ∈ p.gHist ag G → ∃ x ∈ p.prefixes, x.1.subtree.label? = some e.1 ∧ ag e.1 ∈ G ∧
      x.1.subtree.isGdec ag G = true
  | _, .here, _, he => by simp [Path.gHist] at he
  | .decision y _, .cons (.dec a) p, e, he => by
      simp only [Path.gHist, List.mem_append] at he
      rcases he with he | he
      · by_cases hy : ag y ∈ G
        · rw [ite_eq_left hy, List.mem_singleton] at he
          subst he
          exact ⟨⟨.here, .dec a⟩, List.mem_cons_self, rfl, hy, by simp [GTree.isGdec, hy]⟩
        · rw [ite_eq_right hy] at he; cases he
      · obtain ⟨x, hx, h1, h2, h3⟩ := Path.mem_gHist p he
        exact ⟨⟨.cons (.dec a) x.1, x.2⟩, List.mem_cons_of_mem _ (List.mem_map_of_mem hx), h1, h2, h3⟩
  | .ambiguity _ _, .cons (.amb i) p, e, he => by
      obtain ⟨x, hx, h1, h2, h3⟩ := Path.mem_gHist p he
      exact ⟨⟨.cons (.amb i) x.1, x.2⟩, List.mem_cons_of_mem _ (List.mem_map_of_mem hx), h1, h2, h3⟩
  | .chance _ _ _, .cons (.chn i) p, e, he => by
      obtain ⟨x, hx, h1, h2, h3⟩ := Path.mem_gHist p he
      exact ⟨⟨.cons (.chn i) x.1, x.2⟩, List.mem_cons_of_mem _ (List.mem_map_of_mem hx), h1, h2, h3⟩

end snoc

/-! ### One-step lemmas -/

section step
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
  (τ : Profile S)

theorem Path.reachable_cons_iff {t : GTree S O K} (r : Res t) (s : Step t) (q : Path s.target) :
    Path.reachable ag G τ r (.cons s q) =
      (Path.reachable ag G τ r (.cons s .here) && Path.reachable ag G τ (r.step s) q) := by
  cases s with
  | dec a => simp only [Path.reachable, Bool.and_true]; rfl
  | amb i => obtain ⟨_, r⟩ := r; simp only [Path.reachable, Bool.and_true]; rfl
  | chn i => simp only [Path.reachable, Bool.and_true]; rfl

omit [DecidableEq I] in
theorem Path.noChn_cons {t : GTree S O K} (s : Step t) (q : Path s.target) :
    (Path.cons s q).noChn = ((Path.cons s .here : Path t).noChn && q.noChn) := by
  cases s <;> simp [Path.noChn]

theorem Path.noChanceAfterG_cons {t : GTree S O K} (s : Step t) (q : Path s.target) :
    (Path.cons s q).noChanceAfterG ag G =
      if t.isGdec ag G then q.noChn else q.noChanceAfterG ag G := by
  cases s with
  | dec a => simp [Path.noChanceAfterG, GTree.isGdec]
  | amb i => simp [Path.noChanceAfterG, GTree.isGdec]
  | chn i => simp [Path.noChanceAfterG, GTree.isGdec]

omit [DecidableEq I] in
theorem Path.noChn_snoc_of_isDec : ∀ {t : GTree S O K} (q : Path t) (s : Step q.subtree),
    s.isDec = true → q.noChn = true → (q.snoc s).noChn = true
  | _, .here, s, hs, _ => by cases s <;> simp_all [Step.isDec, Path.snoc, Path.noChn]
  | .decision _ _, .cons (.dec _) q, s, hs, hq => Path.noChn_snoc_of_isDec (t := _) q s hs hq
  | .ambiguity _ _, .cons (.amb _) q, s, hs, hq => Path.noChn_snoc_of_isDec (t := _) q s hs hq
  | .chance _ _ _, .cons (.chn _) _, _, _, hq => by simp [Path.noChn] at hq

theorem Path.noChanceAfterG_snoc_of_isDec : ∀ {t : GTree S O K} (q : Path t) (s : Step q.subtree),
    s.isDec = true → q.noChanceAfterG ag G = true → (q.snoc s).noChanceAfterG ag G = true
  | _, .here, s, hs, _ => by
      cases s <;> simp_all [Step.isDec, Path.snoc, Path.noChanceAfterG, Path.noChn]
  | .decision y _, .cons (.dec _) q, s, hs, hq => by
      simp only [Path.snoc, Path.noChanceAfterG] at hq ⊢
      split_ifs at hq ⊢
      · exact Path.noChn_snoc_of_isDec (t := _) q s hs hq
      · exact Path.noChanceAfterG_snoc_of_isDec (t := _) q s hs hq
  | .ambiguity _ _, .cons (.amb _) q, s, hs, hq =>
      Path.noChanceAfterG_snoc_of_isDec (t := _) q s hs hq
  | .chance _ _ _, .cons (.chn _) q, s, hs, hq =>
      Path.noChanceAfterG_snoc_of_isDec (t := _) q s hs hq

/-- a step of the scenario at a node of a non-member that is not a chance node keeps the
likelihood -/
theorem like_eq_step_of_reach {t : GTree S O K} (ρ : Res t) (s : Step t)
    (hG : t.isGdec ag G = false) (hc : (Path.cons s .here : Path t).noChn = true)
    (hr : Path.reachable ag G τ ρ (.cons s .here) = true) (σ : Profile S) :
    like ag G ε σ τ t ρ = like ag G ε σ τ s.target (ρ.step s) := by
  cases s with
  | dec a =>
    rename_i y child
    simp only [GTree.isGdec, decide_eq_false_iff_not] at hG
    have ha : τ y = a := by simpa [Path.reachable, hG] using hr
    subst ha
    simp only [like]
    rw [if_neg hG]
    rfl
  | amb j =>
    obtain ⟨i, ρ'⟩ := ρ
    have hi : i = j := by simpa [Path.reachable] using hr
    subst hi
    rfl
  | chn j => simp [Path.noChn] at hc

theorem countLabel_target_of_actAt {t : GTree S O K} (ht : t.WF) (s : Step t) {y : S.Y}
    {a : S.Act y} (hs : s.actAt = some ⟨y, a⟩) : s.target.countLabel y = 0 := by
  cases s with
  | dec a' =>
    simp only [Step.actAt, Option.some.injEq, Sigma.mk.injEq] at hs
    obtain ⟨rfl, -⟩ := hs
    exact ht.countLabel_child a'
  | amb _ => cases hs
  | chn _ => cases hs

/-- committing to the action of a decision step of the group is moving along the step -/
theorem pmin_like_update_eq_step {t : GTree S O K} (ht : t.WF) (ρ : Res t) (s : Step t) {y : S.Y}
    {a : S.Act y} (hs : s.actAt = some ⟨y, a⟩) (hG : ag y ∈ G) :
    (pmin fun σ => like ag G ε (Function.update σ y a) τ t ρ) =
      pmin fun σ => like ag G ε σ τ s.target (ρ.step s) := by
  refine pmin_congr fun σ => ?_
  rw [like_step_of_actAt_mem ag G ε s hs hG ρ (by simp)]
  refine like_congr_occ G τ s.target (fun x z hx _ => ?_) _
  have hne : z ≠ y := by
    rintro rfl
    exact (occ_iff_countLabel_ne_zero z s.target).1 ⟨x, hx⟩ (countLabel_target_of_actAt ht s hs)
  exact Function.update_of_ne hne a σ

/-- the least attainable likelihood at a position, in the scenario `(τ, r)` -/
def wAt {t : GTree S O K} (r : Res t) (x : Path t) : K := pmin fun σ => likeAt ag G ε σ τ t r x

theorem wAt_nonneg {t : GTree S O K} (ht : t.WF) (r : Res t) (x : Path t) : 0 ≤ wAt ag G ε τ r x :=
  le_pmin fun σ => likeAt_nonneg ag G ε σ τ ht r x

theorem wAt_le_one {t : GTree S O K} (ht : t.WF) (r : Res t) (x : Path t) : wAt ag G ε τ r x ≤ 1 :=
  (pmin_le _ S.defaultProfile).trans (likeAt_le_one ag G ε _ τ ht r x)

theorem wAt_cons {t : GTree S O K} (r : Res t) (s : Step t) (q : Path s.target) :
    wAt ag G ε τ r (.cons s q) = wAt ag G ε τ (r.step s) q := by
  cases s with
  | dec a => rfl
  | amb i => obtain ⟨_, r⟩ := r; rfl
  | chn i => rfl

theorem wAt_cons_here {t : GTree S O K} (r : Res t) (s : Step t) :
    wAt ag G ε τ r (.cons s .here) = pmin fun σ => like ag G ε σ τ s.target (r.step s) := by
  rw [wAt_cons]; rfl

theorem wAt_here {t : GTree S O K} (r : Res t) :
    wAt ag G ε τ r (.here : Path t) = pmin fun σ => like ag G ε σ τ t r := rfl

/-- the shortfall of the action of a decision step of the group at a position is the increase of
the least attainable likelihood along the step -/
theorem pmin_likeAt_update_eq_snoc {T : GTree S O K} (hT : T.WF) (r : Res T) (z : Path T)
    (s : Step z.subtree) {y : S.Y} {a : S.Act y} (hs : s.actAt = some ⟨y, a⟩) (hG : ag y ∈ G) :
    (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r z) = wAt ag G ε τ r (z.snoc s) := by
  show (pmin fun σ => like ag G ε (Function.update σ y a) τ z.subtree (r.restrict z)) =
    pmin fun σ => likeAt ag G ε σ τ T r (z.snoc s)
  rw [pmin_like_update_eq_step ag G ε τ (hT.subtree z) (r.restrict z) s hs hG]
  exact pmin_congr fun σ => (likeAt_snoc ag G ε σ τ z r s).symm

theorem pathSum_wAt_cons {t : GTree S O K} (r : Res t) (s : Step t) (z : Path s.target) :
    pathSum ag G t (fun x s => wAt ag G ε τ r (x.snoc s) - wAt ag G ε τ r x) (.cons s z) =
      (if t.isGdec ag G then wAt ag G ε τ (r.step s) .here - wAt ag G ε τ r .here else 0) +
        pathSum ag G s.target
          (fun x s' => wAt ag G ε τ (r.step s) (x.snoc s') - wAt ag G ε τ (r.step s) x) z := by
  rw [pathSum_cons]
  cases s with
  | dec a => rfl
  | amb i => obtain ⟨_, r⟩ := r; rfl
  | chn i => rfl

/-- **telescoping** along a reachable path without chance steps -/
theorem pathSum_wAt_noChn : ∀ {t : GTree S O K} (r : Res t) (z : Path t),
    Path.reachable ag G τ r z = true → z.noChn = true →
    pathSum ag G t (fun x s => wAt ag G ε τ r (x.snoc s) - wAt ag G ε τ r x) z =
      wAt ag G ε τ r z - wAt ag G ε τ r .here
  | _, _, .here, _, _ => by simp [pathSum, Path.prefixes]
  | t, r, .cons s z, hr, hc => by
      rw [Path.reachable_cons_iff] at hr
      rw [Path.noChn_cons] at hc
      simp only [Bool.and_eq_true] at hr hc
      have ih := pathSum_wAt_noChn (r.step s) z hr.2 hc.2
      rw [pathSum_wAt_cons, ih, wAt_cons ag G ε τ r s z]
      by_cases hg : t.isGdec ag G = true
      · simp only [hg, if_true]
        ring
      · have hg' : t.isGdec ag G = false := by simpa using hg
        have hX : wAt ag G ε τ (r.step s) .here = wAt ag G ε τ r .here := by
          rw [wAt_here, wAt_here]
          exact pmin_congr fun σ => (like_eq_step_of_reach ag G ε τ r s hg' hc.1 hr.1 σ).symm
        simp only [hg']
        rw [hX]
        simp

/-- **the telescoping bound**: along a reachable path that takes no chance step after the first
decision of the group, the increases of the least attainable likelihood at the decisions of the
group add up to at most `1` -/
theorem pathSum_wAt_le_one : ∀ {t : GTree S O K}, t.WF → ∀ (r : Res t) (z : Path t),
    Path.reachable ag G τ r z = true → z.noChanceAfterG ag G = true →
    pathSum ag G t (fun x s => wAt ag G ε τ r (x.snoc s) - wAt ag G ε τ r x) z ≤ 1
  | _, _, _, .here, _, _ => by simp [pathSum, Path.prefixes]
  | t, ht, r, .cons s z, hr, hc => by
      have hr' := hr
      rw [Path.reachable_cons_iff] at hr'
      simp only [Bool.and_eq_true] at hr'
      rw [Path.noChanceAfterG_cons] at hc
      have hts : s.target.WF := ht.subtree (.cons s .here)
      rw [pathSum_wAt_cons]
      by_cases hg : t.isGdec ag G = true
      · rw [if_pos hg] at hc
        rw [pathSum_wAt_noChn ag G ε τ (r.step s) z hr'.2 hc]
        simp only [hg, if_true]
        have := wAt_le_one ag G ε τ hts (r.step s) z
        have := wAt_nonneg ag G ε τ ht r .here
        linarith
      · have hg' : t.isGdec ag G = false := by simpa using hg
        rw [if_neg hg] at hc
        simp only [hg']
        simpa using pathSum_wAt_le_one hts (r.step s) z hr'.2 hc

end step

/-! ### The bound for odrsuw -/

section bound
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
  {T : GTree S O K} (τ : Profile S) (r : Res T)

/-- the shortfall of `a` at a position -/
def fRisk (y : S.Y) (a : S.Act y) (q : Path T) : K :=
  (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r q) - wAt ag G ε τ r q

/-- the per-scenario term of odrsuw for the label `y` and the action `a` -/
def bTerm (y : S.Y) (a : S.Act y) : K :=
  lmax (fRisk ag G ε τ r y a) ((positionsWithLabel y T).filter fun q => Path.reachable ag G τ r q)

theorem riskZ_odrsuw_eq_bTerm (x : Path T) (s : Step x.subtree) {y : S.Y} {a : S.Act y}
    (hs : s.actAt = some ⟨y, a⟩) : riskZ_odrsuw ownerInfo ag G ε T τ r x s = bTerm ag G ε τ r y a := by
  rw [riskZ_odrsuw_eq_dec ownerInfo ag G ε τ r x s hs]
  have hlab := Step.label_of_actAt s hs
  exact lmax_congr_mem _ fun q => by
    simp only [List.mem_filter, ownerInfo_mem_cls ag G hlab, mem_positionsWithLabel]

theorem isGdec_eq_of_label {t : GTree S O K} {y : S.Y} (h : t.label? = some y) :
    t.isGdec ag G = decide (ag y ∈ G) := by
  cases t with
  | decision y' _ =>
    simp only [GTree.label?, Option.some.injEq] at h
    subst h
    rfl
  | outcome _ => cases h
  | ambiguity _ _ => cases h
  | chance _ _ _ => cases h

/-- the path sum of odrsuw in a scenario is a sum over the group's history -/
theorem pathSum_riskZ_odrsuw_eq_hist (p : Path T) :
    pathSum ag G T (riskZ_odrsuw ownerInfo ag G ε T τ r) p =
      ((p.gHist ag G).map fun e => bTerm ag G ε τ r e.1 e.2).sum := by
  induction p using Path.snoc_induction with
  | h0 => simp [pathSum, Path.prefixes, Path.gHist]
  | hs p s ih =>
    rw [pathSum_snoc, Path.gHist_snoc, List.map_append, List.sum_append, ih]
    congr 1
    rcases hsa : s.actAt with _ | ⟨y, a⟩
    · rw [Step.gEntry_of_actAt_none ag G s hsa, riskZ_odrsuw_eq_zero_of_actAt_none ownerInfo ag G ε τ r p s hsa]
      simp
    · rw [Step.gEntry_of_actAt ag G s hsa, riskZ_odrsuw_eq_bTerm ag G ε τ r p s hsa,
        isGdec_eq_of_label ag G (Step.label_of_actAt s hsa)]
      by_cases hy : ag y ∈ G <;> simp [hy]

/-- the maximum over a list all of whose members are `x` -/
theorem lmax_eq_of_all_eq {α : Type} (f : α → K) {l : List α} {x : α} (hx : x ∈ l)
    (h : ∀ b ∈ l, b = x) : lmax f l = f x :=
  le_antisymm (lmax_le f (List.ne_nil_of_mem hx) fun b hb => (h b hb) ▸ le_rfl) (le_lmax f hx)

variable {ag G}

/-- **the core bound** for odrsuw: perfect group recall, a unique reachable member of each
information set of the group in every scenario, and no chance step after the first decision of
the group on the paths to the members of the information sets met on the way -/
theorem Rb_odrsuw_le_one_of_recall (hT : T.WF) (hpgr : T.PerfectGroupRecall ag G)
    (hU : T.ReachUnique ag G) (o : Path T)
    (h3 : ∀ e ∈ o.gHist ag G, ∀ q : Path T, q.subtree.label? = some e.1 →
      q.noChanceAfterG ag G = true) :
    Rb_odrsuw ownerInfo ag G ε T o ≤ 1 := by
  refine pmax_le fun τ => rmax_le fun r => ?_
  rw [pathSum_riskZ_odrsuw_eq_hist ag G ε τ r o]
  -- the terms at the decisions of the group along a reachable path
  have hz : ∀ z : Path T, Path.reachable ag G τ r z = true →
      pathSum ag G T (riskZ_odrsuw ownerInfo ag G ε T τ r) z =
        pathSum ag G T (fun x s => wAt ag G ε τ r (x.snoc s) - wAt ag G ε τ r x) z := by
    intro z hzr
    refine pathSum_congr_prefixes ag G z fun x hx hg => ?_
    obtain ⟨y, child, hxy, hyG⟩ := (GTree.isGdec_eq_true_iff ag G _).1 hg
    have hlab : x.1.subtree.label? = some y := by rw [hxy]; rfl
    obtain ⟨⟨y', a⟩, hsa⟩ : ∃ ya, x.2.actAt = some ya := by
      cases hact : x.2.actAt with
      | none =>
        have := Step.isDec_of_isGdec hg x.2
        rw [(Step.actAt_eq_none_iff x.2).1 hact] at this; cases this
      | some ya => exact ⟨ya, rfl⟩
    have hy' : y' = y := by
      have := Step.label_of_actAt x.2 hsa
      rw [hlab] at this
      exact (Option.some.inj this).symm
    subst hy'
    rw [riskZ_odrsuw_eq_bTerm ag G ε τ r x.1 x.2 hsa]
    have hxr := Path.reachable_of_mem_prefixes ag G τ r z hzr x hx
    unfold bTerm
    rw [lmax_eq_of_all_eq _ (List.mem_filter.2 ⟨(mem_positionsWithLabel y' x.1).2 hlab, hxr⟩)
      fun b hb => hU τ r y' b x.1 hyG ((mem_positionsWithLabel y' b).1 (List.mem_filter.1 hb).1)
        hlab (List.mem_filter.1 hb).2 hxr]
    unfold fRisk
    rw [pmin_likeAt_update_eq_snoc ag G ε τ hT r x.1 x.2 hsa hyG]
  -- the invariant along any path
  have key : ∀ p : Path T, (∀ e ∈ p.gHist ag G, ∀ q : Path T, q.subtree.label? = some e.1 →
      q.noChanceAfterG ag G = true) →
      ((p.gHist ag G).map fun e => bTerm ag G ε τ r e.1 e.2).sum ≤ 1 := by
    intro p
    induction p using Path.snoc_induction with
    | h0 => intro _; simp [Path.gHist]
    | hs p s ih =>
      intro h3p
      rw [Path.gHist_snoc] at h3p ⊢
      have ih' := ih fun e he => h3p e (List.mem_append_left _ he)
      rcases hsa : s.actAt with _ | ⟨y, a⟩
      · rw [Step.gEntry_of_actAt_none ag G s hsa]; simpa using ih'
      · rw [Step.gEntry_of_actAt ag G s hsa] at h3p ⊢
        by_cases hyG : ag y ∈ G
        · rw [if_pos hyG] at h3p ⊢
          have hp : p.subtree.label? = some y := Step.label_of_actAt s hsa
          by_cases hex : ∃ q, q ∈ (positionsWithLabel y T).filter (fun q => Path.reachable ag G τ r q)
          · obtain ⟨q, hq⟩ := hex
            obtain ⟨hq1, hq2⟩ := List.mem_filter.1 hq
            have hql := (mem_positionsWithLabel y q).1 hq1
            obtain ⟨s', hs'⟩ := exists_step_of_label hql a
            have hdec : s'.isDec = true := by
              by_contra h
              have := (Step.actAt_eq_none_iff s').2 (by simpa using h)
              rw [this] at hs'
              cases hs'
            have hzr : Path.reachable ag G τ r (q.snoc s') = true := by
              rw [Path.reachable_snoc, hq2, Path.reachable_cons_here_of_mem ag G s' hs' hyG]
              rfl
            have hzc : (q.snoc s').noChanceAfterG ag G = true :=
              Path.noChanceAfterG_snoc_of_isDec ag G q s' hdec
                (h3p ⟨y, a⟩ (List.mem_append_right _ (List.mem_singleton_self _)) q hql)
            have hh : (q.snoc s').gHist ag G = p.gHist ag G ++ [⟨y, a⟩] := by
              rw [Path.gHist_snoc, Step.gEntry_of_actAt ag G s' hs', if_pos hyG,
                hpgr q p y hyG hql hp]
            rw [← hh, ← pathSum_riskZ_odrsuw_eq_hist ag G ε τ r, hz _ hzr]
            exact pathSum_wAt_le_one ag G ε τ hT r _ hzr hzc
          · have hnil : ((positionsWithLabel y T).filter fun q => Path.reachable ag G τ r q) = [] :=
              List.eq_nil_iff_forall_not_mem.2 fun q hq => hex ⟨q, hq⟩
            have hb : bTerm ag G ε τ r y a = 0 := by
              unfold bTerm; rw [hnil]; rfl
            simpa [hb] using ih'
        · rw [if_neg hyG]; simpa using ih'
  exact key o h3

end bound

/-! ### Sufficient conditions for the hypotheses -/

section suff
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I)

/-- complete information gives perfect group recall -/
theorem GTree.perfectGroupRecall_of_ci {T : GTree S O K} (hci : ∀ y, ag y ∈ G → T.countLabel y ≤ 1) :
    T.PerfectGroupRecall ag G := fun p q y hy hp hq => by
  rw [UniqM.of_countLabel (M := fun y => ag y ∈ G) hci y hy p q hp hq]

/-- complete information gives unique reachable members -/
theorem GTree.reachUnique_of_ci {T : GTree S O K} (hci : ∀ y, ag y ∈ G → T.countLabel y ≤ 1) :
    T.ReachUnique ag G := fun _ _ y q q' hy hq hq' _ _ =>
  UniqM.of_countLabel (M := fun y => ag y ∈ G) hci y hy q q' hq hq'

theorem GTree.chanceLate_decision {y : S.Y} {child : S.Act y → GTree S O K}
    (h : (GTree.decision y child).chanceLate ag G = true) (a : S.Act y) :
    (child a).chanceLate ag G = true := by
  simp only [GTree.chanceLate, List.all_eq_true] at h
  exact h a (Ix.mem_elems _ a)

theorem GTree.chanceLate_ambiguity {ι : Ix} {child : ι.T → GTree S O K}
    (h : (GTree.ambiguity ι child).chanceLate ag G = true) (i : ι.T) :
    (child i).chanceLate ag G = true := by
  simp only [GTree.chanceLate, List.all_eq_true] at h
  exact h i (Ix.mem_elems _ i)

theorem GTree.chanceLate_chance {ι : Ix} {p : ι.T → K} {child : ι.T → GTree S O K}
    (h : (GTree.chance ι p child).chanceLate ag G = true) (i : ι.T) {z : S.Y}
    (hz : z ∈ (child i).decLabels) : ag z ∉ G := by
  simp only [GTree.chanceLate, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact h i (Ix.mem_elems _ i) z hz

/-- below `chanceLate`, the path to a decision node of the group takes no chance step -/
theorem Path.noChn_of_chanceLate : ∀ {t : GTree S O K}, t.chanceLate ag G = true →
    ∀ (q : Path t) {y : S.Y}, q.subtree.label? = some y → ag y ∈ G → q.noChn = true
  | _, _, .here, _, _, _ => rfl
  | .decision _ _, h, .cons (.dec a) q, _, hy, hG =>
      Path.noChn_of_chanceLate (GTree.chanceLate_decision ag G h a) q hy hG
  | .ambiguity _ _, h, .cons (.amb i) q, _, hy, hG =>
      Path.noChn_of_chanceLate (GTree.chanceLate_ambiguity ag G h i) q hy hG
  | .chance _ _ child, h, .cons (.chn i) q, _, hy, hG =>
      absurd hG (GTree.chanceLate_chance ag G h i (GTree.mem_decLabels_of_label (t := child i) q hy))

theorem Path.noChanceAfterG_of_noChn : ∀ {t : GTree S O K} (q : Path t), q.noChn = true →
    q.noChanceAfterG ag G = true
  | _, .here, _ => rfl
  | .decision _ _, .cons (.dec _) q, h => by
      simp only [Path.noChanceAfterG, Path.noChn] at h ⊢
      split_ifs
      · exact h
      · exact Path.noChanceAfterG_of_noChn (t := _) q h
  | .ambiguity _ _, .cons (.amb _) q, h => Path.noChanceAfterG_of_noChn (t := _) q h
  | .chance _ _ _, .cons (.chn _) _, h => by simp [Path.noChn] at h

/-- with no chance node above a decision node of the group, two reachable members of an
information set of the group with the same history coincide -/
theorem Path.eq_of_reachable_gHist (τ : Profile S) : ∀ {t : GTree S O K}, t.WF →
    t.chanceLate ag G = true → ∀ (r : Res t) (q q' : Path t) (y : S.Y), ag y ∈ G →
    q.subtree.label? = some y → q'.subtree.label? = some y →
    Path.reachable ag G τ r q = true → Path.reachable ag G τ r q' = true →
    q.gHist ag G = q'.gHist ag G → q = q'
  | _, _, _, _, .here, .here, _, _, _, _, _, _, _ => rfl
  | .decision z child, hT, _, _, .here, .cons (.dec a) q', y, _, hy, hy', _, _, _ => by
      have hz : z = y := Option.some.inj hy
      subst hz
      exact absurd (hT.countLabel_child a) ((occ_iff_countLabel_ne_zero z (child a)).1 ⟨q', hy'⟩)
  | .decision z child, hT, _, _, .cons (.dec a) q, .here, y, _, hy, hy', _, _, _ => by
      have hz : z = y := Option.some.inj hy'
      subst hz
      exact absurd (hT.countLabel_child a) ((occ_iff_countLabel_ne_zero z (child a)).1 ⟨q, hy⟩)
  | .decision z child, hT, hc, r, .cons (.dec a) q, .cons (.dec b) q', y, hG, hy, hy', h1, h2, hh => by
      simp only [Path.reachable, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h1 h2
      simp only [Path.gHist] at hh
      have hab : a = b ∧ q.gHist ag G = q'.gHist ag G := by
        by_cases hz : ag z ∈ G
        · rw [if_pos hz, if_pos hz] at hh
          simp only [List.singleton_append, List.cons.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hh
          exact hh
        · rw [if_neg hz, if_neg hz] at hh
          exact ⟨(h1.1.resolve_left hz).symm.trans (h2.1.resolve_left hz), by simpa using hh⟩
      obtain ⟨rfl, hh'⟩ := hab
      exact congrArg _ (Path.eq_of_reachable_gHist τ (hT.decision a) (GTree.chanceLate_decision ag G hc a)
        (r a) q q' y hG hy hy' h1.2 h2.2 hh')
  | .ambiguity _ _, _, _, _, .here, .cons _ _, _, _, hy, _, _, _, _ => by simp [GTree.label?] at hy
  | .ambiguity _ _, _, _, _, .cons _ _, .here, _, _, _, hy', _, _, _ => by simp [GTree.label?] at hy'
  | .ambiguity ι child, hT, hc, (i, r), .cons (.amb j) q, .cons (.amb k) q', y, hG, hy, hy', h1, h2, hh => by
      simp only [Path.reachable, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      obtain rfl : j = k := h1.1.symm.trans h2.1
      exact congrArg _ (Path.eq_of_reachable_gHist τ (hT.ambiguity j)
        (GTree.chanceLate_ambiguity ag G hc j) (r j) q q' y hG hy hy' h1.2 h2.2 hh)
  | .chance _ _ _, _, _, _, .here, .cons _ _, _, _, hy, _, _, _, _ => by simp [GTree.label?] at hy
  | .chance _ _ _, _, _, _, .cons _ _, .here, _, _, _, hy', _, _, _ => by simp [GTree.label?] at hy'
  | .chance _ _ child, _, hc, _, .cons (.chn j) q, .cons (.chn _) _, y, hG, hy, _, _, _, _ =>
      absurd hG (GTree.chanceLate_chance ag G hc j (GTree.mem_decLabels_of_label (t := child j) q hy))

/-- perfect group recall and no chance node above a decision node of the group give unique
reachable members -/
theorem GTree.reachUnique_of_pgr {T : GTree S O K} (hT : T.WF) (hpgr : T.PerfectGroupRecall ag G)
    (hc : T.chanceLate ag G = true) : T.ReachUnique ag G :=
  fun τ r y q q' hy hq hq' h1 h2 =>
    Path.eq_of_reachable_gHist ag G τ hT hc r q q' y hy hq hq' h1 h2 (hpgr q q' y hy hq hq')

end suff

/-! ### eodpsuw is odrsuw when the reachable members are unique -/

section agree
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
  {T : GTree S O K}

theorem cellE_single_of_reachUnique (hU : T.ReachUnique ag G) (τ h : Profile S) (r : Res T)
    (p : Path T) (hp : p.subtree.isGdec ag G = true) :
    ∀ q ∈ cellE ownerInfo ag G T τ h r p, ∀ q' ∈ cellE ownerInfo ag G T τ h r p, q = q' := by
  obtain ⟨y, child, hpy, hyG⟩ := (GTree.isGdec_eq_true_iff ag G _).1 hp
  have hlab : p.subtree.label? = some y := by rw [hpy]; rfl
  intro q hq q' hq'
  obtain ⟨h1, h2⟩ := (mem_cellE ownerInfo ag G).1 hq
  obtain ⟨h1', h2'⟩ := (mem_cellE ownerInfo ag G).1 hq'
  exact hU τ r y q q' hyG ((ownerInfo_mem_cls ag G hlab q).1 h1) ((ownerInfo_mem_cls ag G hlab q').1 h1')
    (Path.reachable_of_reachP ag G τ h r q h2) (Path.reachable_of_reachP ag G τ h r q' h2')

/-- with unique reachable members, eodpsuw is odrsuw -/
theorem Rb_eodpsuw_eq_Rb_odrsuw_of_reachUnique (hT : T.WF) (hU : T.ReachUnique ag G) (o : Path T) :
    Rb_eodpsuw ownerInfo ag G ε T o = Rb_odrsuw ownerInfo ag G ε T o := by
  unfold Rb_eodpsuw Rb_odrsuw
  refine pmax_congr fun τ => rmax_congr fun r => pathSum_congr ag G (fun q s hq => ?_) o
  rcases hsa : s.actAt with _ | ⟨y, a⟩
  · rw [riskZ_eodpsuw_eq_zero_of_actAt_none ownerInfo ag G ε τ r q s hsa,
      riskZ_odrsuw_eq_zero_of_actAt_none ownerInfo ag G ε τ r q s hsa]
  · rw [riskZ_eodpsuw_eq_dec ownerInfo ag G ε τ r q s hsa, riskZ_odrsuw_eq_dec ownerInfo ag G ε τ r q s hsa]
    exact riskZ_eodpsuw_Dec_eq_riskZ_odrsuw_Dec_of_single ownerInfo ag G ε hT τ r q
      (fun h => cellE_single_of_reachUnique ag G hU τ h r q hq) y a

end agree

/-! ### PLW never exceeds eodpsuw -/

section plw

theorem le_sndMax_of_mem : ∀ {l : List (K × K)} {x : K × K}, x ∈ l → x.2 ≤ sndMax l
  | _ :: _, _, .head _ => le_max_left _ _
  | _ :: _l, _, .tail _ h => (le_sndMax_of_mem h).trans (le_max_right _ (sndMax _l))

theorem sndMax_le_of : ∀ {l : List (K × K)} {c : K}, 0 ≤ c → (∀ x ∈ l, x.2 ≤ c) → sndMax l ≤ c
  | [], _, hc, _ => hc
  | x :: _, _, hc, h => max_le (h x List.mem_cons_self)
      (sndMax_le_of hc fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem sndMax_filter_le (l : List (K × K)) (P : K × K → Bool) : sndMax (l.filter P) ≤ sndMax l :=
  sndMax_le_of (sndMax_nonneg l) fun _ hx => le_sndMax_of_mem (List.mem_filter.1 hx).1

/-- the fuzzy fold never exceeds the largest value of positive membership -/
theorem fzFold_le_sndMax_pos : ∀ l : List (K × K), (∀ x ∈ l, x.1 ≤ 1) → (∀ x ∈ l, 0 ≤ x.2) →
    fzFold l ≤ sndMax (l.filter fun x => decide (0 < x.1))
  | [], _, _ => le_rfl
  | x :: l, h1, h2 => by
      have ih := fzFold_le_sndMax_pos l (fun y hy => h1 y (List.mem_cons_of_mem _ hy))
        (fun y hy => h2 y (List.mem_cons_of_mem _ hy))
      have hA := sndMax_filter_le l fun x => decide (0 < x.1)
      have hA0 := sndMax_nonneg (l.filter fun x => decide (0 < x.1))
      have hx1 := h1 x List.mem_cons_self
      simp only [fzFold, List.filter_cons]
      by_cases hx : 0 < x.1
      · simp only [hx, decide_true, if_true]
        show _ ≤ max x.2 (sndMax (l.filter fun x => decide (0 < x.1)))
        have hm : x.1 * max 0 (x.2 - sndMax l) ≤ max 0 (x.2 - sndMax (l.filter fun x => decide (0 < x.1))) := by
          refine (mul_le_of_le_one_left (le_max_left _ _) hx1).trans ?_
          exact max_le_max le_rfl (by linarith)
        rcases le_total x.2 (sndMax (l.filter fun x => decide (0 < x.1))) with h | h
        · have e : max 0 (x.2 - sndMax (l.filter fun x => decide (0 < x.1))) = 0 :=
            max_eq_left (by linarith)
          rw [max_eq_right h]
          linarith
        · have e : max 0 (x.2 - sndMax (l.filter fun x => decide (0 < x.1))) =
              x.2 - sndMax (l.filter fun x => decide (0 < x.1)) := max_eq_right (by linarith)
          rw [max_eq_left h]
          linarith
      · simp only [hx, decide_false]
        simp only [Bool.false_eq_true, if_false]
        have : x.1 * max 0 (x.2 - sndMax l) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hx) (le_max_left _ _)
        linarith

theorem fuzzyMax_le_of (l : List (K × K)) (h1 : ∀ x ∈ l, x.1 ≤ 1) (h2 : ∀ x ∈ l, 0 ≤ x.2) {c : K}
    (hc : 0 ≤ c) (h : ∀ x ∈ l, 0 < x.1 → x.2 ≤ c) : fuzzyMax l ≤ c := by
  unfold fuzzyMax
  have hm : ∀ x, x ∈ l.insertionSort fstLe ↔ x ∈ l := fun x => List.mem_insertionSort fstLe
  refine (fzFold_le_sndMax_pos _ (fun x hx => h1 x ((hm x).1 hx))
    (fun x hx => h2 x ((hm x).1 hx))).trans (sndMax_le_of hc fun x hx => ?_)
  obtain ⟨hx, hpos⟩ := List.mem_filter.1 hx
  exact h x ((hm x).1 hx) (by simpa using hpos)

variable {I : Type} [DecidableEq I] (IM : InfoModel I S O K) (ag : OwnerMap S I) (G : Group I)
  (ε : Event O) [DecidablePred ε] {T : GTree S O K}

theorem riskZ_eodksuw_Dec_le_riskZ_eodpsuw_Dec (τ : Profile S) (r : Res T) (p : Path T) (y : S.Y) (a : S.Act y) :
    riskZ_eodksuw_Dec IM ag G ε T τ r p y a ≤ riskZ_eodpsuw_Dec IM ag G ε T τ r p y a := by
  unfold riskZ_eodksuw_Dec riskZ_eodpsuw_Dec
  refine fuzzyMax_le_of _ ?_ ?_ (lmax_nonneg' _ fun h _ => shortW_nonneg IM ag G ε τ h r p y a) ?_
  · intro x hx
    obtain ⟨h, -, rfl⟩ := List.mem_map.1 hx
    exact membW_le_one IM ag G τ h r p
  · intro x hx
    obtain ⟨h, -, rfl⟩ := List.mem_map.1 hx
    exact shortW_nonneg IM ag G ε τ h r p y a
  · intro x hx hpos
    obtain ⟨h, -, rfl⟩ := List.mem_map.1 hx
    have hne : cellE IM ag G T τ h r p ≠ [] := by
      intro he
      have : membW IM ag G T τ h r p = 0 := by
        unfold membW cellMass; rw [he]; simp
      exact absurd hpos (by rw [this]; exact lt_irrefl 0)
    have hmem : h ∈ pastsE IM ag G T τ r p :=
      List.mem_filter.2 ⟨S.mem_allProfiles h, by simpa [List.isEmpty_iff] using hne⟩
    exact le_lmax (fun h => (pmin fun σ => cellLike IM ag G ε T τ h r p (Function.update σ y a)) -
        (pmin fun σ => cellLike IM ag G ε T τ h r p σ)) hmem

theorem riskZ_eodksuw_le_riskZ_eodpsuw (τ : Profile S) (r : Res T) (p : Path T) (s : Step p.subtree) :
    riskZ_eodksuw IM ag G ε T τ r p s ≤ riskZ_eodpsuw IM ag G ε T τ r p s := by
  rcases hsa : s.actAt with _ | ⟨y, a⟩
  · rw [riskZ_eodksuw_eq_zero_of_actAt_none IM ag G ε τ r p s hsa,
      riskZ_eodpsuw_eq_zero_of_actAt_none IM ag G ε τ r p s hsa]
  · rw [riskZ_eodksuw_eq_dec IM ag G ε τ r p s hsa, riskZ_eodpsuw_eq_dec IM ag G ε τ r p s hsa]
    exact riskZ_eodksuw_Dec_le_riskZ_eodpsuw_Dec IM ag G ε τ r p y a

/-- **PLW ≤ eodpsuw**, backward -/
theorem Rb_eodksuw_le_Rb_eodpsuw (p : Path T) : Rb_eodksuw IM ag G ε T p ≤ Rb_eodpsuw IM ag G ε T p :=
  pmax_mono fun τ => rmax_mono fun r =>
    pathSum_mono ag G (fun q s _ => riskZ_eodksuw_le_riskZ_eodpsuw IM ag G ε τ r q s) p

/-- **PLW ≤ eodpsuw**, forward -/
theorem Rf_eodksuw_le_Rf_eodpsuw (p : Path T) : Rf_eodksuw IM ag G ε T p ≤ Rf_eodpsuw IM ag G ε T p := by
  unfold Rf_eodksuw Rf_eodpsuw stepMax
  refine lmax_le' _ (lmax_nonneg' _ fun s _ => rho_eodpsuw_nonneg IM ag G ε p s) fun s hs => ?_
  refine le_trans ?_ (le_lmax _ hs)
  exact pmax_mono fun τ => rmax_mono fun r => riskZ_eodksuw_le_riskZ_eodpsuw IM ag G ε τ r p s

end plw

/-- PLW ≤ eodpsuw and PLW.t ≤ eodpsuw.t, at every position -/
theorem eodksuw_le_eodpsuw {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) :
    (eodksuw (ownerInfos K)).Rb S ag T ε G p ≤ (eodpsuw (ownerInfos K)).Rb S ag T ε G p ∧
      (eodksuw (ownerInfos K)).Rf S ag T ε G p ≤ (eodpsuw (ownerInfos K)).Rf S ag T ε G p :=
  ⟨Rb_eodksuw_le_Rb_eodpsuw ownerInfo ag G ε p, Rf_eodksuw_le_Rf_eodpsuw ownerInfo ag G ε p⟩

theorem eodksuw_t_le_eodpsuw_t {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) :
    (eodksuw_t K).Rb S ag T ε G p ≤ (eodpsuw_t K).Rb S ag T ε G p ∧ (eodksuw_t K).Rf S ag T ε G p ≤ (eodpsuw_t K).Rf S ag T ε G p :=
  ⟨(eodksuw (ownerInfos K)).atomClosure_Rb_le ag T ε fun M hM =>
      (eodksuw_le_eodpsuw S (agFict ag M) T ε {none} p).1.trans ((eodpsuw (ownerInfos K)).le_atomClosure_Rb ag T ε hM p),
    (eodksuw (ownerInfos K)).atomClosure_Rf_le ag T ε fun M hM =>
      (eodksuw_le_eodpsuw S (agFict ag M) T ε {none} p).2.trans ((eodpsuw (ownerInfos K)).le_atomClosure_Rf ag T ε hM p)⟩

/-! ### Fictitious groups owning labels of the group inherit the hypotheses -/

section mono
variable {I I' : Type} [DecidableEq I] [DecidableEq I'] {ag : OwnerMap S I} {G : Group I}
  {ag' : OwnerMap S I'} {G' : Group I'} (hm : ∀ y, ag' y ∈ G' → ag y ∈ G)
include hm

/-- the history of a smaller label set is the filtered history -/
theorem Path.gHist_filter : ∀ {t : GTree S O K} (p : Path t),
    p.gHist ag' G' = (p.gHist ag G).filter fun e => decide (ag' e.1 ∈ G')
  | _, .here => rfl
  | .decision y _, .cons (.dec a) p => by
      simp only [Path.gHist, List.filter_append, Path.gHist_filter (t := _) p]
      congr 1
      by_cases h' : ag' y ∈ G'
      · simp [h', hm y h']
      · by_cases h : ag y ∈ G <;> simp [h, h']
  | .ambiguity _ _, .cons (.amb _) p => Path.gHist_filter (t := _) p
  | .chance _ _ _, .cons (.chn _) p => Path.gHist_filter (t := _) p

theorem GTree.PerfectGroupRecall.mono {T : GTree S O K} (h : T.PerfectGroupRecall ag G) :
    T.PerfectGroupRecall ag' G' := fun p q y hy hp hq => by
  rw [Path.gHist_filter hm p, Path.gHist_filter hm q, h p q y (hm y hy) hp hq]

theorem GTree.chanceLate_mono : ∀ {t : GTree S O K}, t.chanceLate ag G = true →
    t.chanceLate ag' G' = true
  | .outcome _, _ => rfl
  | .decision y child, h => by
      simp only [GTree.chanceLate, List.all_eq_true] at h ⊢
      exact fun a ha => GTree.chanceLate_mono (h a ha)
  | .ambiguity ι child, h => by
      simp only [GTree.chanceLate, List.all_eq_true] at h ⊢
      exact fun i hi => GTree.chanceLate_mono (h i hi)
  | .chance ι _ child, h => by
      simp only [GTree.chanceLate, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h ⊢
      exact fun i hi z hz hz' => h i hi z hz (hm z hz')

theorem Path.noChanceAfterG_mono : ∀ {t : GTree S O K} (q : Path t),
    q.noChanceAfterG ag G = true → q.noChanceAfterG ag' G' = true
  | _, .here, _ => rfl
  | .decision y _, .cons (.dec _) q, h => by
      simp only [Path.noChanceAfterG] at h ⊢
      by_cases hy : ag y ∈ G
      · rw [if_pos hy] at h
        split_ifs
        · exact h
        · exact Path.noChanceAfterG_of_noChn ag' G' q h
      · rw [if_neg hy] at h
        rw [if_neg fun h' => hy (hm y h')]
        exact Path.noChanceAfterG_mono (t := _) q h
  | .ambiguity _ _, .cons (.amb _) q, h => Path.noChanceAfterG_mono (t := _) q h
  | .chance _ _ _, .cons (.chn _) q, h => Path.noChanceAfterG_mono (t := _) q h

theorem GTree.isGdec_mono_mem {t : GTree S O K} (h : t.isGdec ag' G' = true) : t.isGdec ag G = true := by
  obtain ⟨y, child, rfl, hy⟩ := (GTree.isGdec_eq_true_iff ag' G' t).1 h
  exact (GTree.isGdec_eq_true_iff ag G _).2 ⟨y, child, rfl, hm y hy⟩

end mono

theorem agFict_mem_of_atomSets {I : Type} [DecidableEq I] {ag : OwnerMap S I} {T : GTree S O K}
    {G : Group I} {M : Finset S.Y} (hM : M ∈ atomSets ag T G) :
    ∀ y, agFict ag M y ∈ ({none} : Finset (Option I)) → ag y ∈ G := fun y hy =>
  mem_labelsOf.1 ((mem_atomSets.1 hM).1 ((agFict_mem_iff ag M y).1 hy))

/-! ### The axioms -/

namespace RF

variable (R : RF K)

/-- (JFRpgr): under perfect group recall, with no chance node above a decision node of the
group, backward responsibility is at most `1` -/
def JFRpgr {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (R : RF K) : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I), T.PerfectGroupRecall ag G →
      T.chanceLate ag G = true → ∀ q : Path T, q.subtree.isOutcome = true →
        R.Rb S ag T ε G q ≤ 1

/-- (JFRci): under complete information of the group, with no chance node between the group's
first and last decision on the path, backward responsibility is at most `1` -/
def JFRci {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (R : RF K) : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I), (∀ y, ag y ∈ G → T.countLabel y ≤ 1) →
      ∀ q : Path T, q.subtree.isOutcome = true →
        (∀ x ∈ q.prefixes, x.1.subtree.isGdec ag G = true → x.1.noChanceAfterG ag G = true) →
        R.Rb S ag T ε G q ≤ 1

theorem JFRpgr_of_le {R' : RF K} (h : R'.JFRpgr)
    (hle : ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
      (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T), R.Rb S ag T ε G p ≤ R'.Rb S ag T ε G p) :
    R.JFRpgr := fun S ag T hT ε _ G h1 h2 q hq => (hle S ag T ε G q).trans (h S ag T hT ε G h1 h2 q hq)

theorem JFRci_of_le {R' : RF K} (h : R'.JFRci)
    (hle : ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
      (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T), R.Rb S ag T ε G p ≤ R'.Rb S ag T ε G p) :
    R.JFRci := fun S ag T hT ε _ G h1 q hq h2 => (hle S ag T ε G q).trans (h S ag T hT ε G h1 q hq h2)

/-- the atom closure keeps (JFRpgr): every fictitious group owning labels of the group inherits
perfect group recall and the chance condition -/
theorem atomClosure_JFRpgr (h : R.JFRpgr) : R.atomClosure.JFRpgr := by
  intro I O _ S ag T hT ε _ G hpgr hc q hq
  refine R.atomClosure_Rb_le ag T ε fun M hM => ?_
  have hm := agFict_mem_of_atomSets hM
  exact h S (agFict ag M) T hT ε {none} (hpgr.mono hm) (GTree.chanceLate_mono hm hc) q hq

/-- the atom closure keeps (JFRci) -/
theorem atomClosure_JFRci (h : R.JFRci) : R.atomClosure.JFRci := by
  intro I O _ S ag T hT ε _ G hci q hq h3
  refine R.atomClosure_Rb_le ag T ε fun M hM => ?_
  have hm := agFict_mem_of_atomSets hM
  exact h S (agFict ag M) T hT ε {none} (fun y hy => hci y (hm y hy)) q hq fun x hx hg =>
    Path.noChanceAfterG_mono hm x.1 (h3 x hx (GTree.isGdec_mono_mem hm hg))

end RF

/-! ### The instances -/

section inst
variable {I O : Type} [DecidableEq I] {S : Sig} {ag : OwnerMap S I} {G : Group I} {ε : Event O}
  [DecidablePred ε] {T : GTree S O K}

/-- under (JFRpgr)'s hypotheses the core bound applies -/
theorem Rb_odrsuw_le_one_of_pgr (hT : T.WF) (hpgr : T.PerfectGroupRecall ag G)
    (hc : T.chanceLate ag G = true) (o : Path T) : Rb_odrsuw ownerInfo ag G ε T o ≤ 1 :=
  Rb_odrsuw_le_one_of_recall ε hT hpgr (GTree.reachUnique_of_pgr ag G hT hpgr hc) o
    fun _ he q hq => Path.noChanceAfterG_of_noChn ag G q
      (Path.noChn_of_chanceLate ag G hc q hq (Path.mem_gHist ag G o he).choose_spec.2.2.1)

/-- under (JFRci)'s hypotheses the core bound applies -/
theorem Rb_odrsuw_le_one_of_ci (hT : T.WF) (hci : ∀ y, ag y ∈ G → T.countLabel y ≤ 1) (o : Path T)
    (h3 : ∀ x ∈ o.prefixes, x.1.subtree.isGdec ag G = true → x.1.noChanceAfterG ag G = true) :
    Rb_odrsuw ownerInfo ag G ε T o ≤ 1 := by
  refine Rb_odrsuw_le_one_of_recall ε hT (GTree.perfectGroupRecall_of_ci ag G hci)
    (GTree.reachUnique_of_ci ag G hci) o fun e he q hq => ?_
  obtain ⟨x, hx, hlab, hG, hg⟩ := Path.mem_gHist ag G o he
  rw [UniqM.of_countLabel (M := fun y => ag y ∈ G) hci e.1 hG q x.1 hq hlab]
  exact h3 x hx hg

end inst

theorem odrsuw_JFRpgr : (odrsuw (ownerInfos K)).JFRpgr :=
  fun _ _ _ hT _ _ _ hpgr hc q _ => Rb_odrsuw_le_one_of_pgr hT hpgr hc q

theorem odrsuw_JFRci : (odrsuw (ownerInfos K)).JFRci :=
  fun _ _ _ hT _ _ _ hci q _ h3 => Rb_odrsuw_le_one_of_ci hT hci q h3

/-- **eodpsuw has (JFRpgr)** -/
theorem eodpsuw_JFRpgr : (eodpsuw (ownerInfos K)).JFRpgr := fun _ ag _ hT ε _ G hpgr hc q _ => by
  show Rb_eodpsuw ownerInfo ag G ε _ q ≤ 1
  rw [Rb_eodpsuw_eq_Rb_odrsuw_of_reachUnique ag G ε hT (GTree.reachUnique_of_pgr ag G hT hpgr hc) q]
  exact Rb_odrsuw_le_one_of_pgr hT hpgr hc q

/-- **eodpsuw has (JFRci)** -/
theorem eodpsuw_JFRci : (eodpsuw (ownerInfos K)).JFRci := fun _ ag _ hT ε _ G hci q _ h3 => by
  show Rb_eodpsuw ownerInfo ag G ε _ q ≤ 1
  rw [Rb_eodpsuw_eq_Rb_odrsuw_of_reachUnique ag G ε hT (GTree.reachUnique_of_ci ag G hci) q]
  exact Rb_odrsuw_le_one_of_ci hT hci q h3

/-- **eodpsuw.t has (JFRpgr)** -/
theorem eodpsuw_t_JFRpgr : (eodpsuw_t K).JFRpgr := RF.atomClosure_JFRpgr _ eodpsuw_JFRpgr
/-- **eodpsuw.t has (JFRci)** -/
theorem eodpsuw_t_JFRci : (eodpsuw_t K).JFRci := RF.atomClosure_JFRci _ eodpsuw_JFRci

/-- **PLW has (JFRpgr)**, below eodpsuw -/
theorem eodksuw_JFRpgr : (eodksuw (ownerInfos K)).JFRpgr :=
  RF.JFRpgr_of_le _ eodpsuw_JFRpgr fun S ag T ε _ G p => (eodksuw_le_eodpsuw S ag T ε G p).1
/-- **PLW has (JFRci)** -/
theorem eodksuw_JFRci : (eodksuw (ownerInfos K)).JFRci :=
  RF.JFRci_of_le _ eodpsuw_JFRci fun S ag T ε _ G p => (eodksuw_le_eodpsuw S ag T ε G p).1

/-- **PLW.t has (JFRpgr)** -/
theorem eodksuw_t_JFRpgr : (eodksuw_t K).JFRpgr := RF.atomClosure_JFRpgr _ eodksuw_JFRpgr
/-- **PLW.t has (JFRci)** -/
theorem eodksuw_t_JFRci : (eodksuw_t K).JFRci := RF.atomClosure_JFRci _ eodksuw_JFRci

theorem odrsuw_t_JFRpgr : (odrsuw_t K).JFRpgr := RF.atomClosure_JFRpgr _ odrsuw_JFRpgr
theorem odrsuw_t_JFRci : (odrsuw_t K).JFRci := RF.atomClosure_JFRci _ odrsuw_JFRci

/-- the four candidates have both weak forms of (JFR) -/
theorem candidates_JFRpgr_JFRci :
    (eodpsuw (ownerInfos K)).JFRpgr ∧ (eodpsuw_t K).JFRpgr ∧ (eodksuw (ownerInfos K)).JFRpgr ∧ (eodksuw_t K).JFRpgr ∧
      (eodpsuw (ownerInfos K)).JFRci ∧ (eodpsuw_t K).JFRci ∧ (eodksuw (ownerInfos K)).JFRci ∧ (eodksuw_t K).JFRci :=
  ⟨eodpsuw_JFRpgr, eodpsuw_t_JFRpgr, eodksuw_JFRpgr, eodksuw_t_JFRpgr, eodpsuw_JFRci, eodpsuw_t_JFRci, eodksuw_JFRci,
    eodksuw_t_JFRci⟩

/-! ### Chance before the first decision: the learning tree

Under perfect group recall alone, chance before the group's first decision breaks the cap when
an information set of the group straddles it (`WEAK_FORMS.md` §4.2): chance `½/½` leads to the
two nodes `q1`, `q2` of one information set of `i`; `a` at `q1` is harmful, `a` at `q2` leads to
`w`, where `x` is harmful.  At "`q2`, `a`, `x`" all four functions give `3/2` (`1/2` for `a`, `1`
for `x`), although the group has perfect group recall and no chance node lies between its
decisions on the path.  So (JFRpgr) cannot drop `chanceLate`, and (JFRci) cannot replace complete
information by perfect group recall. -/

/-- a decidable test of perfect group recall -/
def GTree.pgrB {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (T : GTree S O K) : Bool :=
  (Path.all T).all fun p => (Path.all T).all fun q =>
    !(decide (p.subtree.label? = q.subtree.label?) && p.subtree.isGdec ag G) ||
      decide (p.gHist ag G = q.gHist ag G)

theorem GTree.perfectGroupRecall_of_pgrB {I : Type} [DecidableEq I] {ag : OwnerMap S I} {G : Group I}
    {T : GTree S O K} (h : T.pgrB ag G = true) : T.PerfectGroupRecall ag G := by
  intro p q y hy hp hq
  simp only [GTree.pgrB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, decide_eq_true_eq] at h
  rcases h p (Path.mem_all p) q (Path.mem_all q) with (h1 | h1) | h1
  · exact absurd (hp.trans hq.symm) h1
  · rw [isGdec_eq_of_label ag G hp] at h1; simp [hy] at h1
  · exact h1

namespace Examples.LearnPGR

abbrev Sg : Sig := { Y := Fin 2, ys := [0, 1], mem_ys := by decide, act := fun _ => .fin 1 }

/-- one agent `i` owns both labels -/
def ag : Sg.Y → Fin 1 := fun _ => 0
def G : Finset (Fin 1) := {0}

def ε (b : Bool) : Prop := b = true
instance : DecidablePred ε := fun b => inferInstanceAs (Decidable (b = true))

/-- `q1`: `a` harmful, `b` harmless -/
def q1 : GTree Sg Bool K := .decision 0 ![.outcome true, .outcome false]
/-- `q2`: `a` leads to `w` (`x` harmful, `y` harmless), `b` harmless -/
def q2 : GTree Sg Bool K := .decision 0 ![.decision 1 ![.outcome true, .outcome false], .outcome false]
/-- chance `½/½` before the information set `{q1, q2}` -/
def T : GTree Sg Bool K := .chance (.fin 1) ![1 / 2, 1 / 2] ![q1, q2]

/-- "`q2`, `a`, `x`" -/
def h2 : Path (T (K := K)) := .cons (.chn 1) (.cons (.dec 0) (.cons (.dec 0) .here))

theorem wf : (T (K := ℚ)).WF := by decide +kernel

theorem pgr : (T (K := ℚ)).PerfectGroupRecall ag G := GTree.perfectGroupRecall_of_pgrB (by decide +kernel)

theorem noChanceBetween :
    ∀ x ∈ (h2 (K := ℚ)).prefixes, x.1.subtree.isGdec ag G = true → x.1.noChanceAfterG ag G = true := by
  decide +kernel

theorem not_chanceLate : (T (K := ℚ)).chanceLate ag G = false := by decide +kernel

theorem Rb_eodpsuw_h2 : (Rb_eodpsuw (K := ℚ)) ownerInfo ag G ε T h2 = 3 / 2 := by decide +kernel
theorem Rb_eodksuw_h2 : (Rb_eodksuw (K := ℚ)) ownerInfo ag G ε T h2 = 3 / 2 := by decide +kernel
theorem eodpsuw_t_h2 : (eodpsuw_t ℚ).Rb Sg ag T ε G h2 = 3 / 2 := by decide +kernel
theorem eodksuw_t_h2 : (eodksuw_t ℚ).Rb Sg ag T ε G h2 = 3 / 2 := by decide +kernel

end Examples.LearnPGR

-- `learn_pgr_not_cap`: stated over every ordered field in `Results/ClaimsK.lean`

end Responsibility

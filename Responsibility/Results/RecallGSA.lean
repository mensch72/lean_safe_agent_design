import Responsibility.Results.RecallJFR

/-!
# Perfect group recall: (GSA-pgr) for odrsuw, eodpsuw, PLW and their atom closures

`paper_v2/WEAK_FORMS.md` §5.  The candidate functions fail group subadditivity (GSA)
(`Results/WeightedFail.lean`, `Results/PLWfail.lean`, `Results/GapsBGSA.lean`); every known
counterexample has an information set of the union that straddles a move of the union.  This
file proves the weak form

* **(GSA-pgr)** (`RF.GSApgr`): if `G ∪ G'` has perfect group recall
  (`GTree.PerfectGroupRecall`), then `R(G ∪ G') ≤ R(G) + R(G')`, backward at every position and
  forward at every position (forward responsibility of a group at a node it does not own is
  `0` for these functions, so this is the prototype's form, which compares at the decision
  nodes of the union with `0` for non-owners).

There are no further side conditions: no disjointness, no chance condition.  The groups may
overlap; `G ⊆ G'` is allowed (then the statement is trivial).

**The argument.**  Write `U = G ∪ G'` and fix a scenario `ζ = (τ, r)` of `U` and the path to
the position.  Under perfect group recall all members of an information set of `U` have the
same history `M` of `U`'s own (label, action) pairs, so all nonempty cells of `U` at a node `x`
coincide, and every label of `U` occurs at most once in the history `H` of the path.  For a
decision node `x` of `G` on the path, with label `y` and action `a`, write
`W(c) = min_σ ω(σ[y := c])` (`U`'s best value after `c`); the term of `U` is
`W(a) − min_c W(c)`.  Give the members of `U \ G` the strategy `ρ` that

* plays the action of the path at every label of `H`, and
* plays, below the other actions `c ≠ a` of the members of the information set of `x`, a
  minimiser `σ_y` of `U`'s value at `x` (the labels below different such branches are
  disjoint, and disjoint from `H`, by perfect group recall: `inBr_unique`, `inBr_not_hist`).

Then `G`'s cell in the scenario `(ρ, τ)` is `U`'s cell, `G`'s value after `a` is at least
`W(a)` (it minimises over fewer strategies), and if `σ_y` plays some `c ≠ a` at `y`, `G`
attains `W(c)` by copying `σ_y`.  So the term of `G` is at least the term of `U`
(`bracket_le`), node by node, in one scenario of `G` for the whole path.  Summing over the
nodes of `G` and of `G'` gives the backward inequality, and the forward inequality is the
same node-wise bound.  For PLW the memberships of `G` and `U` agree (`zStar_eq`), and the fuzzy
maximum of a two-valued list is the product (`fuzzyMax_two`).  The atom closures inherit
(GSA-pgr): a union of atoms of `G ∪ G'` splits into a union of atoms of `G` and one of `G'`
(`RF.atomClosure_GSApgr`).

Results: `odrsuw_GSApgr` (odrsuw), `eodpsuw_GSApgr` (eodpsuw), `eodksuw_GSApgr` (PLW = eodksuw),
`odrsuw_t_GSApgr` (odrsuw.t), `eodpsuw_t_GSApgr` (eodpsuw.t), `eodksuw_t_GSApgr` (PLW.t = eodksuw.t).
The caps are in `Results/RecallGSAcap.lean`.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {S : Sig} {O : Type}

/-! ### Histories along paths -/

section hist
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (U : Group I)

theorem Path.gHist_cons' {t : GTree S O K} (s : Step t) (q : Path s.target) :
    (Path.cons s q).gHist ag U = s.gEntry ag U ++ q.gHist ag U := by
  cases s <;> rfl

theorem Path.gHist_append : ∀ {t : GTree S O K} (p : Path t) (q : Path p.subtree),
    (p.append q).gHist ag U = p.gHist ag U ++ q.gHist ag U
  | _, .here, _ => rfl
  | _, .cons s p, q => by
      show (Path.cons s (p.append q)).gHist ag U = _
      rw [Path.gHist_cons', Path.gHist_cons', Path.gHist_append p q, List.append_assoc]
      rfl

theorem Path.exists_of_mem_prefixes : ∀ {t : GTree S O K} (p : Path t) (x : Σ q : Path t, Step q.subtree),
    x ∈ p.prefixes → ∃ rest : Path x.2.target, p = x.1.append (Path.cons x.2 rest)
  | _, .here, x, hx => by simp [Path.prefixes] at hx
  | _, .cons s p, x, hx => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · exact ⟨p, rfl⟩
      · obtain ⟨rest, h⟩ := Path.exists_of_mem_prefixes p x' hx'
        exact ⟨rest, by rw [h]; rfl⟩

theorem Path.gHist_of_mem_prefixes {t : GTree S O K} (p : Path t) {x : Σ q : Path t, Step q.subtree}
    (hx : x ∈ p.prefixes) : x.1.gHist ag U ++ x.2.gEntry ag U <+: p.gHist ag U := by
  obtain ⟨rest, h⟩ := Path.exists_of_mem_prefixes p x hx
  rw [h, Path.gHist_append, Path.gHist_cons', ← List.append_assoc]
  exact List.prefix_append _ _

/-- a decision prefix of the union contributes its entry to the history of the path -/
theorem Path.key_prefix {t : GTree S O K} (p : Path t) {x : Σ q : Path t, Step q.subtree}
    (hx : x ∈ p.prefixes) {y : S.Y} {a : S.Act y} (hs : x.2.actAt = some ⟨y, a⟩) (hy : ag y ∈ U) :
    x.1.gHist ag U ++ [⟨y, a⟩] <+: p.gHist ag U := by
  have := Path.gHist_of_mem_prefixes ag U p hx
  rwa [Step.gEntry_of_actAt ag U x.2 hs, if_pos hy] at this

/-- an entry of the history of a path sits at a prefix whose history precedes it -/
theorem Path.mem_gHist' : ∀ {t : GTree S O K} (p : Path t) {e : Σ y : S.Y, S.Act y},
    e ∈ p.gHist ag U → ∃ x : Path t, x.subtree.label? = some e.1 ∧ ag e.1 ∈ U ∧
      x.gHist ag U ++ [e] <+: p.gHist ag U
  | _, .here, _, he => by simp [Path.gHist] at he
  | .decision y _, .cons (.dec a) p, e, he => by
      simp only [Path.gHist, List.mem_append] at he
      rcases he with he | he
      · by_cases hy : ag y ∈ U
        · rw [if_pos hy, List.mem_singleton] at he
          subst he
          refine ⟨.here, rfl, hy, ?_⟩
          simp only [Path.gHist, if_pos hy, List.nil_append]
          exact List.prefix_append _ _
        · rw [if_neg hy] at he; simp at he
      · obtain ⟨x, hx1, hx2, hx3⟩ := Path.mem_gHist' p he
        refine ⟨.cons (.dec a) x, hx1, hx2, ?_⟩
        simp only [Path.gHist, List.append_assoc]
        exact (List.prefix_append_right_inj _).2 hx3
  | .ambiguity _ _, .cons (.amb i) p, e, he => by
      obtain ⟨x, hx1, hx2, hx3⟩ := Path.mem_gHist' (t := _) p he
      exact ⟨.cons (.amb i) x, hx1, hx2, hx3⟩
  | .chance _ _ _, .cons (.chn i) p, e, he => by
      obtain ⟨x, hx1, hx2, hx3⟩ := Path.mem_gHist' (t := _) p he
      exact ⟨.cons (.chn i) x, hx1, hx2, hx3⟩

end hist

/-! ### Two prefixes of one list -/

section lists
variable {α : Type}

theorem List.eq_of_prefix_of_length_eq {l₁ l₂ L : List α} (h₁ : l₁ <+: L) (h₂ : l₂ <+: L)
    (hl : l₁.length = l₂.length) : l₁ = l₂ :=
  (List.prefix_of_prefix_length_le h₁ h₂ hl.le).eq_of_length hl

theorem List.eq_of_append_singleton_prefix {L M : List α} {e e' : α} (h₁ : L ++ [e] <+: M)
    (h₂ : L ++ [e'] <+: M) : e = e' := by
  have := List.eq_of_prefix_of_length_eq h₁ h₂ (by simp)
  simpa using this

/-- if `L ++ [e]` and `L' ++ [e']` are prefixes of one list and `L` is shorter than `L'`,
then `L ++ [e]` is a prefix of `L'` -/
theorem List.prefix_of_lt {L L' M : List α} {e e' : α} (h₁ : L ++ [e] <+: M)
    (h₂ : L' ++ [e'] <+: M) (hl : L.length < L'.length) : L ++ [e] <+: L' :=
  List.prefix_of_prefix_length_le h₁ ((List.prefix_append L' [e']).trans h₂) (by simp; omega)

end lists

/-! ### Consequences of perfect group recall along a path -/

section pgr
variable {I : Type} [DecidableEq I] {ag : OwnerMap S I} {U : Group I} {T : GTree S O K}
  (hpgr : T.PerfectGroupRecall ag U)
include hpgr

/-- under perfect group recall, every label of the union occurs at most once in the history of
a path -/
theorem pgr_entry_unique (p : Path T) {e e' : Σ y : S.Y, S.Act y} (he : e ∈ p.gHist ag U)
    (he' : e' ∈ p.gHist ag U) (h1 : e.1 = e'.1) : e = e' := by
  obtain ⟨x, hx1, hx2, hx3⟩ := Path.mem_gHist' ag U p he
  obtain ⟨x', hx1', -, hx3'⟩ := Path.mem_gHist' ag U p he'
  rw [← h1] at hx1'
  have := hpgr x x' e.1 hx2 hx1 hx1'
  rw [this] at hx3
  exact List.eq_of_append_singleton_prefix hx3 hx3'

/-- `z` lies below an action `e' ≠ e` at an information set whose entry `e` (with label `y`)
follows the history `L` on the path with history `H` -/
def InBr (U : Group I) (H : List (Σ y : S.Y, S.Act y)) (y z : S.Y) : Prop :=
  ∃ (L : List (Σ y : S.Y, S.Act y)) (e e' : Σ y : S.Y, S.Act y) (P : Path T),
    e.1 = y ∧ e'.1 = y ∧ e' ≠ e ∧ L ++ [e] <+: H ∧ P.subtree.label? = some z ∧
      L ++ [e'] <+: P.gHist ag U

omit hpgr in
theorem InBr.def' {H : List (Σ y : S.Y, S.Act y)} {y z : S.Y} :
    InBr (T := T) (ag := ag) U H y z ↔
    ∃ (L : List (Σ y : S.Y, S.Act y)) (e e' : Σ y : S.Y, S.Act y) (P : Path T),
    e.1 = y ∧ e'.1 = y ∧ e' ≠ e ∧ L ++ [e] <+: H ∧ P.subtree.label? = some z ∧
      L ++ [e'] <+: P.gHist ag U := Iff.rfl

/-- the branch sets of different information sets on the path are disjoint -/
theorem inBr_unique {H : List (Σ y : S.Y, S.Act y)} {y y' z : S.Y} (hz : ag z ∈ U)
    (h : InBr (T := T) (ag := ag) U H y z) (h' : InBr (T := T) (ag := ag) U H y' z) : y = y' := by
  obtain ⟨L, e, e', P, rfl, he', hne, hLH, hP, hLP⟩ := h
  obtain ⟨L', f, f', P', rfl, hf', hne', hLH', hP', hLP'⟩ := h'
  have hQ := hpgr P P' z hz hP hP'
  rw [hQ] at hLP
  rcases lt_trichotomy L.length L'.length with hl | hl | hl
  · have h1 := List.prefix_of_lt hLH hLH' hl
    have h2 := List.prefix_of_lt hLP hLP' hl
    exact absurd (List.eq_of_append_singleton_prefix h2 h1) hne
  · have h1 := List.eq_of_prefix_of_length_eq hLP hLP' (by simp [hl])
    have h2 : e' = f' := by
      have := congrArg List.getLast? h1
      simpa using this
    rw [← he', ← hf', h2]
  · have h1 := List.prefix_of_lt hLH' hLH hl
    have h2 := List.prefix_of_lt hLP' hLP hl
    exact absurd (List.eq_of_append_singleton_prefix h2 h1) hne'

/-- no label of a branch set is a label of the history of the path -/
theorem inBr_not_hist {p : Path T} {y z : S.Y} (hz : ag z ∈ U)
    (h : InBr (T := T) (ag := ag) U (p.gHist ag U) y z) :
    ∀ e ∈ p.gHist ag U, e.1 ≠ z := by
  intro e he hez
  obtain ⟨L, f, f', P, rfl, hf', hne, hLH, hP, hLP⟩ := h
  obtain ⟨x, hx1, -, hx3⟩ := Path.mem_gHist' ag U p he
  rw [hez] at hx1
  have hM := hpgr P x z hz hP hx1
  rw [hM] at hLP
  -- `L ++ [f'] <+: M`, `L ++ [f] <+: H`, `M ++ [e] <+: H`
  have hlen : L.length < (x.gHist ag U).length := by
    have := hLP.length_le
    simp at this; omega
  have h1 := List.prefix_of_lt hLH hx3 hlen
  exact hne (List.eq_of_append_singleton_prefix hLP h1)

end pgr

/-! ### The patched strategy -/

section patch
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (U : Group I) (T : GTree S O K)

open Classical in
/-- the strategy that plays the action of the history `H` at its labels and `σf y` at the labels
below the other actions at the information set `y` of the path -/
noncomputable def patch (H : List (Σ y : S.Y, S.Act y)) (σf : S.Y → Profile S) : Profile S :=
  fun z => if h : ∃ b : S.Act z, (⟨z, b⟩ : Σ y : S.Y, S.Act y) ∈ H then h.choose
    else if h' : ∃ y, InBr (T := T) (ag := ag) U H y z then σf h'.choose z else S.defaultProfile z

variable {ag U T}

theorem patch_hist (hpgr : T.PerfectGroupRecall ag U) (p : Path T) (σf : S.Y → Profile S) :
    ∀ e ∈ p.gHist ag U, patch ag U T (p.gHist ag U) σf e.1 = e.2 := by
  rintro ⟨z, b⟩ he
  have hex : ∃ b : S.Act z, (⟨z, b⟩ : Σ y : S.Y, S.Act y) ∈ p.gHist ag U := ⟨b, he⟩
  simp only [patch, dif_pos hex]
  have := pgr_entry_unique hpgr p hex.choose_spec he rfl
  exact eq_of_heq (Sigma.mk.inj this).2

theorem patch_br (hpgr : T.PerfectGroupRecall ag U) (p : Path T) (σf : S.Y → Profile S)
    {y z : S.Y} (hz : ag z ∈ U) (h : InBr (T := T) (ag := ag) U (p.gHist ag U) y z) :
    patch ag U T (p.gHist ag U) σf z = σf y z := by
  have hn : ¬ ∃ b : S.Act z, (⟨z, b⟩ : Σ y : S.Y, S.Act y) ∈ p.gHist ag U := fun ⟨b, hb⟩ =>
    inBr_not_hist hpgr hz h _ hb rfl
  have hex : ∃ y, InBr (T := T) (ag := ag) U (p.gHist ag U) y z := ⟨y, h⟩
  simp only [patch, dif_neg hn, dif_pos hex]
  rw [inBr_unique hpgr hz hex.choose_spec h]

/-- the labels below another action `c ≠ a` of a member of the information set of a decision
prefix of the path form a branch set -/
theorem inBr_of_branch (hpgr : T.PerfectGroupRecall ag U) (p : Path T)
    {x : Σ q : Path T, Step q.subtree} (hx : x ∈ p.prefixes) {y : S.Y} {a : S.Act y}
    (hs : x.2.actAt = some ⟨y, a⟩) (hy : ag y ∈ U) {q : Path T} (hq : q.subtree.label? = some y)
    {st : Step q.subtree} {c : S.Act y} (hst : st.actAt = some ⟨y, c⟩) (hc : c ≠ a) {z : S.Y}
    (hzo : Occ z st.target) : InBr (T := T) (ag := ag) U (p.gHist ag U) y z := by
  obtain ⟨P', hP'⟩ := hzo
  refine ⟨x.1.gHist ag U, ⟨y, a⟩, ⟨y, c⟩, q.append (.cons st P'), rfl, rfl, ?_,
    Path.key_prefix ag U p hx hs hy, by simpa using hP', ?_⟩
  · intro h
    exact hc (eq_of_heq (Sigma.mk.inj h).2)
  · rw [Path.gHist_append, Path.gHist_cons', Step.gEntry_of_actAt ag U st hst, if_pos hy,
      hpgr q x.1 y hy hq (Step.label_of_actAt x.2 hs), ← List.append_assoc]
    exact List.prefix_append _ _

end patch

/-! ### Profiles of a subgroup inside the union -/

section comb
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) {G U : Group I}

theorem combine_combine (hGU : G ⊆ U) (h ρ τ : Profile S) :
    combine ag G h (combine ag U ρ τ) = combine ag U (combine ag G h ρ) τ := by
  funext z
  simp only [combine]
  by_cases hg : ag z ∈ G
  · simp [hg, hGU hg]
  · simp [hg]

theorem combine_update {y : S.Y} (hy : ag y ∈ G) (σ ρ : Profile S) (a : S.Act y) :
    combine ag G (Function.update σ y a) ρ = Function.update (combine ag G σ ρ) y a := by
  funext z
  by_cases hz : z = y
  · subst hz; simp [combine, hy]
  · simp [combine, Function.update_of_ne hz]

theorem like_full (ε : Event O) [DecidablePred ε] (σ τ : Profile S) (t : GTree S O K) (r : Res t) :
    like ag U ε σ τ t r = like ag ∅ ε τ (combine ag U σ τ) t r := by
  rw [like_combine, like_empty_group ag ε σ τ]

/-- the subgroup `G` against `ρ` (for `U \ G`) and `τ` is the union playing `G`'s part with `ρ` -/
theorem like_sub (hGU : G ⊆ U) (ε : Event O) [DecidablePred ε] (σ ρ τ : Profile S)
    (t : GTree S O K) (r : Res t) :
    like ag G ε σ (combine ag U ρ τ) t r = like ag U ε (combine ag G σ ρ) τ t r := by
  rw [like_full ag ε σ, like_full ag ε (combine ag G σ ρ), combine_combine ag hGU,
    like_empty_group ag ε (combine ag U ρ τ) τ]

/-- at a decision node of the union the likelihood depends only on the action taken and the
union's actions in the branch below it -/
theorem like_congr_branch (ε : Event O) [DecidablePred ε] {t : GTree S O K} {y : S.Y}
    (ht : t.label? = some y) (hyU : ag y ∈ U) {σ σ' : Profile S} (τ : Profile S) (hy : σ y = σ' y)
    (h : ∀ st : Step t, st.actAt = some ⟨y, σ y⟩ → ∀ z, Occ z st.target → ag z ∈ U → σ z = σ' z)
    (r : Res t) : like ag U ε σ τ t r = like ag U ε σ' τ t r := by
  cases t with
  | decision y' child =>
    simp only [GTree.label?, Option.some.injEq] at ht
    subst ht
    simp only [like]
    rw [if_pos hyU, if_pos hyU, ← hy, like_full ag ε σ τ, like_full ag ε σ' τ]
    refine like_congr_labels ag ∅ ε (child (σ y')) (fun z hz => ⟨rfl, ?_⟩) _
    simp only [combine]
    split_ifs with hzU
    · exact h (.dec (σ y')) rfl z hz hzU
    · rfl
  | outcome _ => cases ht
  | ambiguity _ _ => cases ht
  | chance _ _ _ => cases ht

/-- **the node-wise comparison**: the shortfall of the union at a decision of `G` is at most
the shortfall of `G` when `U \ G` plays `ρ`, provided a minimiser `σ0` of the union's value is
copied by `ρ` in the branch of `σ0`'s action (if that action is not `a`) -/
theorem bracket_le (F : Profile S → K) {y : S.Y} (hy : ag y ∈ G) (a : S.Act y) (ρ σ0 : Profile S)
    (h0 : ∀ σ, F σ0 ≤ F σ) (hloc : σ0 y ≠ a → F (combine ag G σ0 ρ) = F σ0) :
    (pmin fun σ => F (Function.update σ y a)) - pmin F ≤
      (pmin fun σ => F (combine ag G (Function.update σ y a) ρ)) -
        pmin fun σ => F (combine ag G σ ρ) := by
  have hm : pmin F = F σ0 := le_antisymm (pmin_le _ σ0) (le_pmin h0)
  have h1 : (pmin fun σ => F (Function.update σ y a)) ≤
      pmin fun σ => F (combine ag G (Function.update σ y a) ρ) :=
    le_pmin fun σ => by
      rw [combine_update ag hy]
      exact pmin_le (fun σ => F (Function.update σ y a)) _
  have h2 : (pmin fun σ => F (combine ag G σ ρ)) ≤
      pmin fun σ => F (combine ag G (Function.update σ y a) ρ) :=
    le_pmin fun σ => pmin_le (fun σ => F (combine ag G σ ρ)) _
  by_cases hc : σ0 y = a
  · subst hc
    have h3 : (pmin fun σ => F (Function.update σ y (σ0 y))) ≤ pmin F := by
      rw [hm]
      have := pmin_le (fun σ => F (Function.update σ y (σ0 y))) σ0
      rwa [Function.update_eq_self] at this
    linarith
  · have h3 : (pmin fun σ => F (combine ag G σ ρ)) ≤ pmin F := by
      rw [hm, ← hloc hc]
      exact pmin_le (fun σ => F (combine ag G σ ρ)) σ0
    linarith

end comb

/-! ### Cells under perfect group recall -/

section cells
variable {I : Type} [DecidableEq I] {ag : OwnerMap S I} {U : Group I}

theorem reachP_combine_iff (h τ : Profile S) : ∀ {t : GTree S O K} (r : Res t) (q : Path t),
    Path.reachP (combine ag U h τ) r q = true ↔
      Path.reachable ag U τ r q = true ∧ ∀ e ∈ q.gHist ag U, h e.1 = e.2
  | _, _, .here => by simp [Path.reachP, Path.reachable, Path.gHist]
  | .decision y _, r, .cons (.dec a) q => by
      have ih := reachP_combine_iff h τ (r a) q
      simp only [Path.reachP, Path.reachable, Path.gHist, Bool.and_eq_true, ih, List.mem_append,
        decide_eq_true_eq, Bool.or_eq_true]
      by_cases hy : ag y ∈ U
      · simp only [combine, if_pos hy, List.mem_singleton]
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨⟨Or.inl hy, h2⟩, fun e he => by
            rcases he with rfl | he
            · exact h1
            · exact h3 e he⟩
        · rintro ⟨⟨-, h2⟩, h3⟩
          exact ⟨h3 _ (Or.inl rfl), h2, fun e he => h3 e (Or.inr he)⟩
      · simp only [combine, if_neg hy, List.not_mem_nil, false_or]
        tauto
  | .ambiguity _ _, (i, r), .cons (.amb j) q => by
      have ih := reachP_combine_iff h τ (r j) q
      simp only [Path.reachP, Path.reachable, Path.gHist, Bool.and_eq_true, ih]
      tauto
  | .chance _ _ _, r, .cons (.chn j) q => by
      have ih := reachP_combine_iff h τ (r j) q
      simp only [Path.reachP, Path.reachable, Path.gHist, Bool.and_eq_true, ih]
      tauto

variable {T : GTree S O K}

omit [DecidableEq I] in
theorem mem_ownerInfo_cls {x q : Path T} {y : S.Y} (G : Group I) (hx : x.subtree.label? = some y) :
    q ∈ (ownerInfo : InfoModel I S O K).cls T ag G x ↔ q.subtree.label? = some y := by
  simp only [ownerInfo, hx, List.mem_cons, mem_positionsWithLabel]
  constructor
  · rintro (rfl | h)
    · exact hx
    · exact h
  · exact Or.inr

theorem cellE_congr_past (hpgr : T.PerfectGroupRecall ag U) {x : Path T} {y : S.Y}
    (hx : x.subtree.label? = some y) (hyU : ag y ∈ U) (τ h h' : Profile S) (r : Res T)
    (hh : ∀ e ∈ x.gHist ag U, h e.1 = e.2) (hh' : ∀ e ∈ x.gHist ag U, h' e.1 = e.2) :
    cellE ownerInfo ag U T τ h r x = cellE ownerInfo ag U T τ h' r x := by
  unfold cellE
  refine List.filter_congr fun q hq => ?_
  have hq' : q.subtree.label? = some y := (mem_ownerInfo_cls U hx).1 (List.mem_dedup.1 hq)
  have hM := hpgr q x y hyU hq' hx
  rw [Bool.eq_iff_iff, reachP_combine_iff, reachP_combine_iff, hM]
  exact ⟨fun ⟨a, _⟩ => ⟨a, hh'⟩, fun ⟨a, _⟩ => ⟨a, hh⟩⟩

theorem label_of_mem_cellE {x : Path T} {y : S.Y} (hx : x.subtree.label? = some y)
    {τ h : Profile S} {r : Res T} {q : Path T} (hq : q ∈ cellE ownerInfo ag U T τ h r x) :
    q.subtree.label? = some y :=
  (mem_ownerInfo_cls U hx).1 (List.mem_dedup.1 (List.mem_filter.1 hq).1)

theorem consistent_of_mem_cellE (hpgr : T.PerfectGroupRecall ag U) {x : Path T} {y : S.Y}
    (hx : x.subtree.label? = some y) (hyU : ag y ∈ U) {τ h : Profile S} {r : Res T} {q : Path T}
    (hq : q ∈ cellE ownerInfo ag U T τ h r x) : ∀ e ∈ x.gHist ag U, h e.1 = e.2 := by
  have hq' := label_of_mem_cellE hx hq
  have := ((reachP_combine_iff h τ r q).1 (List.mem_filter.1 hq).2).2
  rwa [hpgr q x y hyU hq' hx] at this

theorem cellE_congr_pos {G : Group I} {x x' : Path T} {y : S.Y} (hx : x.subtree.label? = some y)
    (hx' : x'.subtree.label? = some y) (τ h : Profile S) (r : Res T) :
    cellE ownerInfo ag G T τ h r x = cellE ownerInfo ag G T τ h r x' := by
  unfold cellE
  congr 1
  simp only [ownerInfo, hx, hx']
  rw [List.dedup_cons_of_mem ((mem_positionsWithLabel y x).2 hx),
    List.dedup_cons_of_mem ((mem_positionsWithLabel y x').2 hx')]

theorem cellLike_congr_cellE {IM : InfoModel I S O K} {G : Group I} {ε : Event O} [DecidablePred ε]
    {τ h τ' h' : Profile S} {r : Res T} {x x' : Path T}
    (hc : cellE IM ag G T τ h r x = cellE IM ag G T τ' h' r x')
    (hl : ∀ q ∈ cellE IM ag G T τ h r x, ∀ σ, likeAt ag G ε σ τ T r q = likeAt ag G ε σ τ' T r q) :
    cellLike IM ag G ε T τ h r x = cellLike IM ag G ε T τ' h' r x' := by
  funext σ
  unfold cellLike cellMass
  rw [← hc]
  congr 2
  exact List.map_congr_left fun q hq => by rw [hl q hq σ]

theorem cellE_sub {G : Group I} (hGU : G ⊆ U) (τ ρ h : Profile S) (r : Res T) (x : Path T) :
    cellE ownerInfo ag G T (combine ag U ρ τ) h r x = cellE ownerInfo ag U T τ (combine ag G h ρ) r x := by
  unfold cellE
  rw [combine_combine ag hGU]
  rfl

theorem cellLike_sub {G : Group I} (hGU : G ⊆ U) (ε : Event O) [DecidablePred ε]
    (τ ρ h : Profile S) (r : Res T) (x : Path T) (σ : Profile S) :
    cellLike ownerInfo ag G ε T (combine ag U ρ τ) h r x σ =
      cellLike ownerInfo ag U ε T τ (combine ag G h ρ) r x (combine ag G σ ρ) := by
  unfold cellLike cellMass
  rw [cellE_sub hGU]
  congr 2
  exact List.map_congr_left fun q _ => by unfold likeAt; rw [like_sub ag hGU]

end cells

/-! ### Minimisers and the patched strategy of a scenario -/

section choice
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (U : Group I) (ε : Event O)
  [DecidablePred ε] (T : GTree S O K)

/-- a minimiser over the profiles -/
noncomputable def argminP (f : Profile S → K) : Profile S := (exists_pmin_eq f).choose

theorem argminP_le (f : Profile S → K) (σ : Profile S) : f (argminP f) ≤ f σ := by
  rw [argminP, ← (exists_pmin_eq f).choose_spec]
  exact pmin_le f σ

open Classical in
/-- a position with label `y` (the root if there is none) -/
noncomputable def posOf (y : S.Y) : Path T :=
  if h : ∃ x : Path T, x.subtree.label? = some y then h.choose else .here

theorem posOf_label {y : S.Y} {x : Path T} (hx : x.subtree.label? = some y) :
    (posOf T y).subtree.label? = some y := by
  have h : ∃ x : Path T, x.subtree.label? = some y := ⟨x, hx⟩
  simp only [posOf, dif_pos h]
  exact h.choose_spec

/-- the history strategy: the actions of the path at its labels -/
noncomputable def hist0 (p : Path T) : Profile S :=
  patch ag U T (p.gHist ag U) fun _ => S.defaultProfile

/-- for eodpsuw and PLW: at each label, a minimiser of the union's value over the cell of the
history strategy -/
noncomputable def σfE (τ : Profile S) (r : Res T) (p : Path T) : S.Y → Profile S := fun y =>
  argminP (cellLike ownerInfo ag U ε T τ (hist0 ag U T p) r (posOf T y))

/-- the patched strategy of `U \ G` for eodpsuw and PLW -/
noncomputable def ρE (τ : Profile S) (r : Res T) (p : Path T) : Profile S :=
  patch ag U T (p.gHist ag U) (σfE ag U ε T τ r p)

end choice

/-! ### eodpsuw -/

section eodpsuw
variable {I : Type} [DecidableEq I] {ag : OwnerMap S I} {G U : Group I} {ε : Event O}
  [DecidablePred ε] {T : GTree S O K}

/-- the data of a decision prefix of the path: its cell equals the cell of the patched
strategy, and the union's value there is minimised by `σfE` -/
theorem cellE_hist0_eq (hpgr : T.PerfectGroupRecall ag U) (τ : Profile S) (r : Res T) (p : Path T)
    {x : Σ q : Path T, Step q.subtree} (hx : x ∈ p.prefixes) {y : S.Y} {a : S.Act y}
    (hs : x.2.actAt = some ⟨y, a⟩) (hyU : ag y ∈ U) (σf : S.Y → Profile S) :
    cellE ownerInfo ag U T τ (hist0 ag U T p) r x.1 =
      cellE ownerInfo ag U T τ (patch ag U T (p.gHist ag U) σf) r x.1 := by
  have hHx : ∀ e ∈ x.1.gHist ag U, e ∈ p.gHist ag U := fun e he =>
    (Path.key_prefix ag U p hx hs hyU).subset (List.mem_append_left _ he)
  exact cellE_congr_past hpgr (Step.label_of_actAt x.2 hs) hyU τ _ _ r
    (fun e he => patch_hist hpgr p _ e (hHx e he)) (fun e he => patch_hist hpgr p _ e (hHx e he))

theorem patch_consistent (hpgr : T.PerfectGroupRecall ag U) (p : Path T)
    {x : Σ q : Path T, Step q.subtree} (hx : x ∈ p.prefixes) {y : S.Y} {a : S.Act y}
    (hs : x.2.actAt = some ⟨y, a⟩) (hyU : ag y ∈ U) (σf : S.Y → Profile S) :
    ∀ e ∈ x.1.gHist ag U, patch ag U T (p.gHist ag U) σf e.1 = e.2 := fun e he =>
  patch_hist hpgr p _ e ((Path.key_prefix ag U p hx hs hyU).subset (List.mem_append_left _ he))

/-- the union's value at a decision of `G` on the path, as a function of the profile, with the
minimiser `σfE` and the locality needed by `bracket_le` -/
theorem valE_spec (hGU : G ⊆ U) (hpgr : T.PerfectGroupRecall ag U) (τ : Profile S) (r : Res T)
    (p : Path T) {x : Σ q : Path T, Step q.subtree} (hx : x ∈ p.prefixes) {y : S.Y} {a : S.Act y}
    (hs : x.2.actAt = some ⟨y, a⟩) (hy : ag y ∈ G) :
    (∀ σ, cellLike ownerInfo ag U ε T τ (ρE ag U ε T τ r p) r x.1 (σfE ag U ε T τ r p y) ≤
      cellLike ownerInfo ag U ε T τ (ρE ag U ε T τ r p) r x.1 σ) ∧
    (σfE ag U ε T τ r p y y ≠ a →
      cellLike ownerInfo ag U ε T τ (ρE ag U ε T τ r p) r x.1
          (combine ag G (σfE ag U ε T τ r p y) (ρE ag U ε T τ r p)) =
        cellLike ownerInfo ag U ε T τ (ρE ag U ε T τ r p) r x.1 (σfE ag U ε T τ r p y)) := by
  have hyU := hGU hy
  have hxl : x.1.subtree.label? = some y := Step.label_of_actAt x.2 hs
  have hc0 := cellE_hist0_eq hpgr τ r p hx hs hyU (σfE ag U ε T τ r p)
  have hF0 : cellLike ownerInfo ag U ε T τ (hist0 ag U T p) r (posOf T y) =
      cellLike ownerInfo ag U ε T τ (ρE ag U ε T τ r p) r x.1 :=
    cellLike_congr_cellE ((cellE_congr_pos (posOf_label T hxl) hxl τ _ r).trans hc0)
      fun _ _ _ => rfl
  refine ⟨fun σ => ?_, fun hc => ?_⟩
  · rw [← hF0]
    exact argminP_le _ σ
  · unfold cellLike
    congr 1
    congr 1
    refine List.map_congr_left fun q hq => ?_
    congr 1
    unfold likeAt
    have hq := label_of_mem_cellE hxl hq
    refine like_congr_branch ag ε hq hyU τ (by simp [combine, hy]) ?_ _
    intro st hst z hz hzU
    simp only [combine]
    split_ifs with hzG
    · rfl
    · have hc' : combine ag G (σfE ag U ε T τ r p y) (ρE ag U ε T τ r p) y =
          σfE ag U ε T τ r p y y := by simp [combine, hy]
      rw [hc'] at hst
      exact patch_br hpgr p _ hzU (inBr_of_branch hpgr p hx hs hyU hq hst hc hz)

/-- **eodpsuw, node by node** -/
theorem riskZ_eodpsuw_Dec_le_patch (hGU : G ⊆ U) (hpgr : T.PerfectGroupRecall ag U) (τ : Profile S)
    (r : Res T) (p : Path T) {x : Σ q : Path T, Step q.subtree} (hx : x ∈ p.prefixes) {y : S.Y}
    {a : S.Act y} (hs : x.2.actAt = some ⟨y, a⟩) (hy : ag y ∈ G) :
    riskZ_eodpsuw_Dec ownerInfo ag U ε T τ r x.1 y a ≤
      riskZ_eodpsuw_Dec ownerInfo ag G ε T (combine ag U (ρE ag U ε T τ r p) τ) r x.1 y a := by
  have hyU := hGU hy
  have hxl : x.1.subtree.label? = some y := Step.label_of_actAt x.2 hs
  set ρ := ρE ag U ε T τ r p with hρdef
  have hρ : ∀ e ∈ x.1.gHist ag U, ρ e.1 = e.2 := patch_consistent hpgr p hx hs hyU _
  obtain ⟨h0, hloc⟩ := valE_spec (ε := ε) hGU hpgr τ r p hx hs hy
  refine lmax_le' _ (riskZ_eodpsuw_Dec_nonneg _ _ _ _ _ _ _ _ _) fun h hh => ?_
  have hne : cellE ownerInfo ag U T τ h r x.1 ≠ [] := by
    have := (List.mem_filter.1 hh).2
    simpa [List.isEmpty_iff] using this
  obtain ⟨q0, hq0⟩ := List.exists_mem_of_ne_nil _ hne
  have hh' := consistent_of_mem_cellE hpgr hxl hyU hq0
  have hcell := cellE_congr_past hpgr hxl hyU τ h ρ r hh' hρ
  have hFh : cellLike ownerInfo ag U ε T τ h r x.1 = cellLike ownerInfo ag U ε T τ ρ r x.1 :=
    cellLike_congr_cellE hcell fun _ _ _ => rfl
  have hmemG : ρ ∈ pastsE ownerInfo ag G T (combine ag U ρ τ) r x.1 := by
    refine List.mem_filter.2 ⟨S.mem_allProfiles _, ?_⟩
    rw [cellE_sub hGU, combine_self, ← hcell]
    simpa [List.isEmpty_iff] using hne
  refine le_trans ?_ (le_lmax _ hmemG)
  have hG : ∀ σ, cellLike ownerInfo ag G ε T (combine ag U ρ τ) ρ r x.1 σ =
      cellLike ownerInfo ag U ε T τ ρ r x.1 (combine ag G σ ρ) := fun σ => by
    rw [cellLike_sub hGU, combine_self]
  simp only [hFh, hG]
  exact bracket_le ag _ hy a ρ _ h0 hloc

end eodpsuw

/-! ### Summing along the path -/

section sum
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) {T : GTree S O K}

theorem isGdec_union {G G' : Group I} {t : GTree S O K} (h : t.isGdec ag (G ∪ G') = true) :
    t.isGdec ag G = true ∨ t.isGdec ag G' = true := by
  obtain ⟨y, child, rfl, hy⟩ := (GTree.isGdec_eq_true_iff ag _ t).1 h
  rcases Finset.mem_union.1 hy with h | h
  · exact Or.inl ((GTree.isGdec_eq_true_iff ag G _).2 ⟨y, child, rfl, h⟩)
  · exact Or.inr ((GTree.isGdec_eq_true_iff ag G' _).2 ⟨y, child, rfl, h⟩)

theorem pathSum_union_le {G G' : Group I} (Δ Δ1 Δ2 : (q : Path T) → Step q.subtree → K) (p : Path T)
    (h1 : ∀ x ∈ p.prefixes, x.1.subtree.isGdec ag G = true → Δ x.1 x.2 ≤ Δ1 x.1 x.2)
    (h2 : ∀ x ∈ p.prefixes, x.1.subtree.isGdec ag G' = true → Δ x.1 x.2 ≤ Δ2 x.1 x.2)
    (n1 : ∀ x ∈ p.prefixes, 0 ≤ Δ1 x.1 x.2) (n2 : ∀ x ∈ p.prefixes, 0 ≤ Δ2 x.1 x.2) :
    pathSum ag (G ∪ G') T Δ p ≤ pathSum ag G T Δ1 p + pathSum ag G' T Δ2 p := by
  unfold pathSum
  rw [← List.sum_map_add]
  refine List.sum_le_sum fun x hx => ?_
  have m1 := n1 x hx
  have m2 := n2 x hx
  by_cases hU : x.1.subtree.isGdec ag (G ∪ G') = true
  · rw [if_pos hU]
    rcases isGdec_union ag hU with hg | hg
    · have := h1 x hx hg
      rw [if_pos hg]
      split_ifs <;> linarith
    · have := h2 x hx hg
      rw [if_pos hg]
      split_ifs <;> linarith
  · rw [if_neg hU]
    split_ifs <;> linarith

end sum

/-! ### The axiom -/

namespace RF

variable (R : RF K)

/-- **(GSA-pgr)** group subadditivity under perfect group recall of the union: backward
responsibility at every position and forward responsibility at every position -/
def GSApgr {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (R : RF K) : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G G' : Group I), T.PerfectGroupRecall ag (G ∪ G') →
      ∀ p : Path T, R.Rb S ag T ε (G ∪ G') p ≤ R.Rb S ag T ε G p + R.Rb S ag T ε G' p ∧
        R.Rf S ag T ε (G ∪ G') p ≤ R.Rf S ag T ε G p + R.Rf S ag T ε G' p

theorem GSA_GSApgr (h : R.GSA) : R.GSApgr := fun S ag T hT ε _ G G' _ p => h S ag T hT ε G G' p

end RF

/-! ### eodpsuw: the theorem -/

section eodpsuwThm
variable {I : Type} [DecidableEq I] {ag : OwnerMap S I} {G G' : Group I} {ε : Event O}
  [DecidablePred ε] {T : GTree S O K}

theorem riskZ_eodpsuw_Dec_eq_zero_of_not_mem (IM : InfoModel I S O K) {U : Group I} (τ : Profile S)
    (r : Res T) (x : Path T) {y : S.Y} (a : S.Act y) (hy : ag y ∉ U) :
    riskZ_eodpsuw_Dec IM ag U ε T τ r x y a = 0 := by
  unfold riskZ_eodpsuw_Dec
  have e : ∀ h, (pmin fun σ => cellLike IM ag U ε T τ h r x (Function.update σ y a)) -
      (pmin fun σ => cellLike IM ag U ε T τ h r x σ) = 0 := by
    intro h
    rw [sub_eq_zero]
    refine pmin_congr fun σ => ?_
    unfold cellLike
    congr 2
    refine List.map_congr_left fun q _ => ?_
    unfold likeAt
    rw [like_congr_mem ag U ε τ (σ' := σ) (fun z hz => Function.update_of_ne
      (fun h => hy (by rw [← h]; exact hz)) _ _)]
  exact le_antisymm (lmax_le' _ le_rfl fun h _ => (e h).le) (lmax_nonneg' _ fun h _ => (e h).ge)

theorem riskZ_eodpsuw_le_Rf_eodpsuw (IM : InfoModel I S O K) {H : Group I} (τ : Profile S) (r : Res T)
    (x : Path T) (s : Step x.subtree) : riskZ_eodpsuw IM ag H ε T τ r x s ≤ Rf_eodpsuw IM ag H ε T x :=
  ((le_rmax (fun r => riskZ_eodpsuw IM ag H ε T τ r x s) r).trans
    (le_pmax (fun τ => rmax T fun r => riskZ_eodpsuw IM ag H ε T τ r x s) τ)).trans
    (le_lmax (rho_eodpsuw IM ag H ε T x) (Step.mem_all s))

/-- eodpsuw, backward (GSA-pgr) -/
theorem Rb_eodpsuw_GSApgr (hpgr : T.PerfectGroupRecall ag (G ∪ G')) (p : Path T) :
    Rb_eodpsuw ownerInfo ag (G ∪ G') ε T p ≤ Rb_eodpsuw ownerInfo ag G ε T p + Rb_eodpsuw ownerInfo ag G' ε T p := by
  refine pmax_le fun τ => rmax_le fun r => ?_
  set ρ := ρE ag (G ∪ G') ε T τ r p
  have key : ∀ {H : Group I}, H ⊆ G ∪ G' → ∀ x ∈ p.prefixes, x.1.subtree.isGdec ag H = true →
      riskZ_eodpsuw ownerInfo ag (G ∪ G') ε T τ r x.1 x.2 ≤
        riskZ_eodpsuw ownerInfo ag H ε T (combine ag (G ∪ G') ρ τ) r x.1 x.2 := by
    intro H hH x hx hg
    rcases hsa : x.2.actAt with _ | ⟨y, a⟩
    · rw [riskZ_eodpsuw_eq_zero_of_actAt_none _ _ _ _ _ _ _ _ hsa]
      exact riskZ_eodpsuw_nonneg _ _ _ _ _ _ _ _
    · have hy : ag y ∈ H := by
        rw [isGdec_eq_of_label ag H (Step.label_of_actAt x.2 hsa)] at hg
        simpa using hg
      rw [riskZ_eodpsuw_eq_dec _ _ _ _ _ _ _ _ hsa, riskZ_eodpsuw_eq_dec _ _ _ _ _ _ _ _ hsa]
      exact riskZ_eodpsuw_Dec_le_patch hH hpgr τ r p hx hsa hy
  refine (pathSum_union_le ag _ _ _ p (key Finset.subset_union_left)
    (key Finset.subset_union_right) (fun x _ => riskZ_eodpsuw_nonneg _ _ _ _ _ _ _ _)
    (fun x _ => riskZ_eodpsuw_nonneg _ _ _ _ _ _ _ _)).trans (add_le_add ?_ ?_)
  · exact (le_rmax (fun r => pathSum ag G T (riskZ_eodpsuw ownerInfo ag G ε T _ r) p) r).trans
      (le_pmax (fun τ => rmax T fun r => pathSum ag G T (riskZ_eodpsuw ownerInfo ag G ε T τ r) p) _)
  · exact (le_rmax (fun r => pathSum ag G' T (riskZ_eodpsuw ownerInfo ag G' ε T _ r) p) r).trans
      (le_pmax (fun τ => rmax T fun r => pathSum ag G' T (riskZ_eodpsuw ownerInfo ag G' ε T τ r) p) _)

/-- eodpsuw, forward (GSA-pgr) -/
theorem Rf_eodpsuw_GSApgr (hpgr : T.PerfectGroupRecall ag (G ∪ G')) (x : Path T) :
    Rf_eodpsuw ownerInfo ag (G ∪ G') ε T x ≤ Rf_eodpsuw ownerInfo ag G ε T x + Rf_eodpsuw ownerInfo ag G' ε T x := by
  have n1 := Rf_eodpsuw_nonneg ownerInfo ag G ε (T := T) x
  have n2 := Rf_eodpsuw_nonneg ownerInfo ag G' ε (T := T) x
  refine lmax_le' _ (add_nonneg n1 n2) fun s _ => pmax_le fun τ => rmax_le fun r => ?_
  rcases hsa : s.actAt with _ | ⟨y, a⟩
  · rw [riskZ_eodpsuw_eq_zero_of_actAt_none _ _ _ _ _ _ _ _ hsa]
    exact add_nonneg n1 n2
  · rw [riskZ_eodpsuw_eq_dec _ _ _ _ _ _ _ _ hsa]
    have hx : (⟨x, s⟩ : Σ q : Path T, Step q.subtree) ∈ (x.snoc s).prefixes := by
      rw [Path.prefixes_snoc]; simp
    by_cases hyG : ag y ∈ G
    · have h1 := riskZ_eodpsuw_Dec_le_patch (ε := ε) Finset.subset_union_left hpgr τ r (x.snoc s) hx hsa hyG
      have h2 : riskZ_eodpsuw ownerInfo ag G ε T
          (combine ag (G ∪ G') (ρE ag (G ∪ G') ε T τ r (x.snoc s)) τ) r x s ≤
          Rf_eodpsuw ownerInfo ag G ε T x := riskZ_eodpsuw_le_Rf_eodpsuw ownerInfo _ r x s
      rw [riskZ_eodpsuw_eq_dec _ _ _ _ _ _ _ _ hsa] at h2
      linarith
    · by_cases hyG' : ag y ∈ G'
      · have h1 := riskZ_eodpsuw_Dec_le_patch (ε := ε) Finset.subset_union_right hpgr τ r (x.snoc s) hx hsa hyG'
        have h2 : riskZ_eodpsuw ownerInfo ag G' ε T
            (combine ag (G ∪ G') (ρE ag (G ∪ G') ε T τ r (x.snoc s)) τ) r x s ≤
            Rf_eodpsuw ownerInfo ag G' ε T x := riskZ_eodpsuw_le_Rf_eodpsuw ownerInfo _ r x s
        rw [riskZ_eodpsuw_eq_dec _ _ _ _ _ _ _ _ hsa] at h2
        linarith
      · rw [riskZ_eodpsuw_Dec_eq_zero_of_not_mem _ τ r x a (by simp [hyG, hyG'])]
        exact add_nonneg n1 n2

end eodpsuwThm

/-- **eodpsuw has (GSA-pgr)** -/
theorem eodpsuw_GSApgr : (eodpsuw (ownerInfos K)).GSApgr := fun _ _ _ _ _ _ _ _ hpgr p =>
  ⟨Rb_eodpsuw_GSApgr hpgr p, Rf_eodpsuw_GSApgr hpgr p⟩

/-! ### PLW (eodksuw) -/

section fuzzy2

/-- the fuzzy fold of a sorted list with only the pairs `(m, δ)` and `(0, 0)` -/
theorem fzFold_two {m δ : K} (hm : 0 ≤ m) (hδ : 0 ≤ δ) : ∀ l : List (K × K), l.Pairwise fstLe →
    (∀ x ∈ l, x = (m, δ) ∨ x = (0, 0)) → fzFold l = if (m, δ) ∈ l then m * δ else 0
  | [], _, _ => by simp [fzFold]
  | x :: l, hp, h => by
      have hp' := List.pairwise_cons.1 hp
      have ih := fzFold_two hm hδ l hp'.2 fun y hy => h y (List.mem_cons_of_mem _ hy)
      simp only [fzFold, ih, List.mem_cons]
      rcases h x List.mem_cons_self with rfl | rfl
      · rcases hm.lt_or_eq with hpos | hzero
        · have hall : ∀ y ∈ l, y = (m, δ) := fun y hy => by
            rcases h y (List.mem_cons_of_mem _ hy) with e | e
            · exact e
            · have := hp'.1 y hy
              rw [e] at this
              exact absurd this (not_le.2 hpos)
          by_cases hl : l = []
          · subst hl; simp [sndMax, max_eq_right hδ]
          · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil l hl
            have hs : sndMax l = δ := le_antisymm (sndMax_le_of hδ fun z hz => by rw [hall z hz])
              (by have := le_sndMax_of_mem hy; rwa [hall y hy] at this)
            have hmem : (m, δ) ∈ l := hall y hy ▸ hy
            simp [hs, hmem]
        · subst hzero; simp
      · by_cases hmd : (m, δ) = (0, 0)
        · simp only [Prod.mk.injEq] at hmd
          obtain ⟨rfl, rfl⟩ := hmd
          simp
        · simp [hmd]

theorem fuzzyMax_two {m δ : K} (hm : 0 ≤ m) (hδ : 0 ≤ δ) (l : List (K × K))
    (h : ∀ x ∈ l, x = (m, δ) ∨ x = (0, 0)) (hmem : (m, δ) ∈ l) : fuzzyMax l = m * δ := by
  unfold fuzzyMax
  rw [fzFold_two hm hδ _ (List.pairwise_insertionSort fstLe l)
    (fun x hx => h x ((List.mem_insertionSort fstLe).1 hx)),
    if_pos ((List.mem_insertionSort fstLe).2 hmem)]

end fuzzy2

section plw
variable {I : Type} [DecidableEq I] {ag : OwnerMap S I} {G U : Group I} {ε : Event O}
  [DecidablePred ε] {T : GTree S O K}

/-- `Z*` of a subgroup equals `Z*` of the union: every cell of the one is a cell of the other -/
theorem zStar_sub (hGU : G ⊆ U) (x : Path T) :
    zStar ownerInfo ag G T x = zStar ownerInfo ag U T x := by
  apply le_antisymm
  · refine pmax_le fun τ => rmax_le fun r => pmax_le fun h => ?_
    have e : cellMass ownerInfo ag G T τ h r x = cellMass ownerInfo ag U T τ (combine ag G h τ) r x := by
      have hc : combine ag U (combine ag G h τ) τ = combine ag G h τ := by
        funext z
        simp only [combine]
        by_cases hz : ag z ∈ G
        · simp [hz, hGU hz]
        · simp [hz]
      unfold cellMass cellE
      rw [hc]
      rfl
    rw [e]
    exact cellMass_le_zStar ownerInfo ag U _ _ r x
  · refine pmax_le fun τ => rmax_le fun r => pmax_le fun h => ?_
    have e : cellMass ownerInfo ag U T τ h r x =
        cellMass ownerInfo ag G T (combine ag U h τ) h r x := by
      unfold cellMass
      rw [cellE_sub hGU, combine_self]
    rw [e]
    exact cellMass_le_zStar ownerInfo ag G _ _ r x

theorem membW_shortW_empty {H : Group I} {τ h : Profile S} {r : Res T} {x : Path T} (y : S.Y)
    (a : S.Act y) (he : cellE ownerInfo ag H T τ h r x = []) :
    (membW ownerInfo ag H T τ h r x, shortW ownerInfo ag H ε T τ h r x y a) = (0, 0) := by
  have hl : ∀ σ, cellLike ownerInfo ag H ε T τ h r x σ = 0 := fun σ => by
    unfold cellLike cellMass; rw [he]; simp
  simp only [membW, cellMass, he, shortW, hl]
  simp

/-- **PLW, node by node** -/
theorem riskZ_eodksuw_Dec_le_patch (hGU : G ⊆ U) (hpgr : T.PerfectGroupRecall ag U) (τ : Profile S)
    (r : Res T) (p : Path T) {x : Σ q : Path T, Step q.subtree} (hx : x ∈ p.prefixes) {y : S.Y}
    {a : S.Act y} (hs : x.2.actAt = some ⟨y, a⟩) (hy : ag y ∈ G) :
    riskZ_eodksuw_Dec ownerInfo ag U ε T τ r x.1 y a ≤
      riskZ_eodksuw_Dec ownerInfo ag G ε T (combine ag U (ρE ag U ε T τ r p) τ) r x.1 y a := by
  have hyU := hGU hy
  have hxl : x.1.subtree.label? = some y := Step.label_of_actAt x.2 hs
  set ρ := ρE ag U ε T τ r p with hρdef
  have hρ : ∀ e ∈ x.1.gHist ag U, ρ e.1 = e.2 := patch_consistent hpgr p hx hs hyU _
  obtain ⟨h0, hloc⟩ := valE_spec (ε := ε) hGU hpgr τ r p hx hs hy
  have nG : 0 ≤ riskZ_eodksuw_Dec ownerInfo ag G ε T (combine ag U ρ τ) r x.1 y a :=
    fuzzyMax_nonneg _ fun z hz => by
      obtain ⟨h, -, rfl⟩ := List.mem_map.1 hz
      exact membW_nonneg _ _ _ _ _ _ _
  by_cases hC : cellE ownerInfo ag U T τ ρ r x.1 = []
  · -- no member is reached: the union's term is `0`
    have : riskZ_eodksuw_Dec ownerInfo ag U ε T τ r x.1 y a = 0 := by
      refine fuzzyMax_eq_zero _ fun z hz => ?_
      obtain ⟨h, -, rfl⟩ := List.mem_map.1 hz
      by_cases hh : cellE ownerInfo ag U T τ h r x.1 = []
      · exact congrArg Prod.snd (membW_shortW_empty (ε := ε) y a hh)
      · exfalso
        obtain ⟨q0, hq0⟩ := List.exists_mem_of_ne_nil _ hh
        have hc := cellE_congr_past hpgr hxl hyU τ h ρ r
          (consistent_of_mem_cellE hpgr hxl hyU hq0) hρ
        exact hh (hc.trans hC)
    rw [this]; exact nG
  · set m := membW ownerInfo ag U T τ ρ r x.1
    set δ := shortW ownerInfo ag U ε T τ ρ r x.1 y a
    set δG := shortW ownerInfo ag G ε T (combine ag U ρ τ) ρ r x.1 y a
    have hm0 : 0 ≤ m := membW_nonneg _ _ _ _ _ _ _
    -- the union's list
    have hU : riskZ_eodksuw_Dec ownerInfo ag U ε T τ r x.1 y a = m * δ := by
      refine fuzzyMax_two hm0 (shortW_nonneg _ _ _ _ _ _ _ _ _ _) _ ?_
        (List.mem_map.2 ⟨ρ, S.mem_allProfiles ρ, rfl⟩)
      intro z hz
      obtain ⟨h, -, rfl⟩ := List.mem_map.1 hz
      by_cases hh : cellE ownerInfo ag U T τ h r x.1 = []
      · exact Or.inr (membW_shortW_empty (ε := ε) y a hh)
      · left
        obtain ⟨q0, hq0⟩ := List.exists_mem_of_ne_nil _ hh
        have hc := cellE_congr_past hpgr hxl hyU τ h ρ r
          (consistent_of_mem_cellE hpgr hxl hyU hq0) hρ
        have hl := cellLike_congr_cellE (ε := ε) hc fun _ _ _ => rfl
        simp only [m, membW, cellMass, shortW, hc, hl]
    -- the subgroup's list
    have hG : ∀ h, cellE ownerInfo ag G T (combine ag U ρ τ) h r x.1 ≠ [] →
        cellE ownerInfo ag G T (combine ag U ρ τ) h r x.1 = cellE ownerInfo ag U T τ ρ r x.1 := by
      intro h hh
      rw [cellE_sub hGU] at hh ⊢
      obtain ⟨q0, hq0⟩ := List.exists_mem_of_ne_nil _ hh
      exact cellE_congr_past hpgr hxl hyU τ _ ρ r (consistent_of_mem_cellE hpgr hxl hyU hq0) hρ
    have hGl : ∀ h, cellE ownerInfo ag G T (combine ag U ρ τ) h r x.1 ≠ [] →
        cellLike ownerInfo ag G ε T (combine ag U ρ τ) h r x.1 =
          cellLike ownerInfo ag G ε T (combine ag U ρ τ) ρ r x.1 := fun h hh =>
      cellLike_congr_cellE ((hG h hh).trans (by rw [cellE_sub hGU, combine_self])) fun _ _ _ => rfl
    have hmG : ∀ h, cellE ownerInfo ag G T (combine ag U ρ τ) h r x.1 ≠ [] →
        membW ownerInfo ag G T (combine ag U ρ τ) h r x.1 = m := fun h hh => by
      simp only [m, membW, cellMass, hG h hh, zStar_sub hGU]
    have hρG : cellE ownerInfo ag G T (combine ag U ρ τ) ρ r x.1 ≠ [] := by
      rw [cellE_sub hGU, combine_self]; exact hC
    have hGv : riskZ_eodksuw_Dec ownerInfo ag G ε T (combine ag U ρ τ) r x.1 y a = m * δG := by
      refine fuzzyMax_two hm0 (shortW_nonneg _ _ _ _ _ _ _ _ _ _) _ ?_
        (List.mem_map.2 ⟨ρ, S.mem_allProfiles ρ, by rw [hmG ρ hρG]⟩)
      intro z hz
      obtain ⟨h, -, rfl⟩ := List.mem_map.1 hz
      by_cases hh : cellE ownerInfo ag G T (combine ag U ρ τ) h r x.1 = []
      · exact Or.inr (membW_shortW_empty (ε := ε) y a hh)
      · left
        rw [hmG h hh]
        simp only [shortW, hGl h hh]
    -- the shortfalls
    have hδ : δ ≤ δG := by
      have hGc : ∀ σ, cellLike ownerInfo ag G ε T (combine ag U ρ τ) ρ r x.1 σ =
          cellLike ownerInfo ag U ε T τ ρ r x.1 (combine ag G σ ρ) := fun σ => by
        rw [cellLike_sub hGU, combine_self]
      simp only [δ, δG, shortW, hGc]
      exact bracket_le ag _ hy a ρ _ h0 hloc
    rw [hU, hGv]
    exact mul_le_mul_of_nonneg_left hδ hm0

end plw

/-! ### From the node-wise bound to (GSA-pgr) -/

section generic
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) {G G' : Group I} {T : GTree S O K}
  (Z : Finset I → Profile S → Res T → (q : Path T) → Step q.subtree → K)
  (ρf : Profile S → Res T → Path T → Profile S)
  (hn : ∀ H τ r q s, 0 ≤ Z H τ r q s)
  (hnode : ∀ {H : Group I}, H ⊆ G ∪ G' → ∀ τ r (p : Path T), ∀ x ∈ p.prefixes,
    x.1.subtree.isGdec ag H = true →
      Z (G ∪ G') τ r x.1 x.2 ≤ Z H (combine ag (G ∪ G') (ρf τ r p) τ) r x.1 x.2)
include hn hnode

theorem back_GSApgr_of (p : Path T) :
    (pmax fun τ => rmax T fun r => pathSum ag (G ∪ G') T (Z (G ∪ G') τ r) p) ≤
      (pmax fun τ => rmax T fun r => pathSum ag G T (Z G τ r) p) +
        pmax fun τ => rmax T fun r => pathSum ag G' T (Z G' τ r) p := by
  refine pmax_le fun τ => rmax_le fun r => ?_
  refine (pathSum_union_le ag _ _ _ p (hnode Finset.subset_union_left τ r p)
    (hnode Finset.subset_union_right τ r p) (fun x _ => hn _ _ _ _ _)
    (fun x _ => hn _ _ _ _ _)).trans (add_le_add ?_ ?_)
  · exact (le_rmax (fun r => pathSum ag G T (Z G _ r) p) r).trans
      (le_pmax (fun τ => rmax T fun r => pathSum ag G T (Z G τ r) p) _)
  · exact (le_rmax (fun r => pathSum ag G' T (Z G' _ r) p) r).trans
      (le_pmax (fun τ => rmax T fun r => pathSum ag G' T (Z G' τ r) p) _)

theorem fwd_GSApgr_of (hzero : ∀ τ r (q : Path T) (s : Step q.subtree),
      q.subtree.isGdec ag (G ∪ G') = false → Z (G ∪ G') τ r q s = 0) (x : Path T) :
    lmax (fun s => pmax fun τ => rmax T fun r => Z (G ∪ G') τ r x s) (Step.all x.subtree) ≤
      lmax (fun s => pmax fun τ => rmax T fun r => Z G τ r x s) (Step.all x.subtree) +
        lmax (fun s => pmax fun τ => rmax T fun r => Z G' τ r x s) (Step.all x.subtree) := by
  have nn : ∀ H : Group I,
      0 ≤ lmax (fun s => pmax fun τ => rmax T fun r => Z H τ r x s) (Step.all x.subtree) :=
    fun H => lmax_nonneg' _ fun s _ => (hn H _ _ x s).trans
      ((le_rmax (fun r => Z H _ r x s) (Res.default T)).trans
        (le_pmax (fun τ => rmax T fun r => Z H τ r x s) S.defaultProfile))
  have up : ∀ (H : Group I) τ r (s : Step x.subtree), Z H τ r x s ≤
      lmax (fun s => pmax fun τ => rmax T fun r => Z H τ r x s) (Step.all x.subtree) :=
    fun H τ r s => ((le_rmax (fun r => Z H τ r x s) r).trans
      (le_pmax (fun τ => rmax T fun r => Z H τ r x s) τ)).trans
      (le_lmax (fun s => pmax fun τ => rmax T fun r => Z H τ r x s) (Step.mem_all s))
  refine lmax_le' _ (add_nonneg (nn G) (nn G')) fun s _ => pmax_le fun τ => rmax_le fun r => ?_
  have hx : (⟨x, s⟩ : Σ q : Path T, Step q.subtree) ∈ (x.snoc s).prefixes := by
    rw [Path.prefixes_snoc]; simp
  by_cases hU : x.subtree.isGdec ag (G ∪ G') = true
  · rcases isGdec_union ag hU with hg | hg
    · have := hnode Finset.subset_union_left τ r (x.snoc s) _ hx hg
      linarith [up G (combine ag (G ∪ G') (ρf τ r (x.snoc s)) τ) r s, nn G']
    · have := hnode Finset.subset_union_right τ r (x.snoc s) _ hx hg
      linarith [up G' (combine ag (G ∪ G') (ρf τ r (x.snoc s)) τ) r s, nn G]
  · rw [hzero τ r x s (by simpa using hU)]
    exact add_nonneg (nn G) (nn G')

end generic

section plwThm
variable {I : Type} [DecidableEq I] {ag : OwnerMap S I} {G G' : Group I} {ε : Event O}
  [DecidablePred ε] {T : GTree S O K}

theorem riskZ_eodksuw_Dec_eq_zero_of_not_mem (IM : InfoModel I S O K) {U : Group I} (τ : Profile S)
    (r : Res T) (x : Path T) {y : S.Y} (a : S.Act y) (hy : ag y ∉ U) :
    riskZ_eodksuw_Dec IM ag U ε T τ r x y a = 0 := by
  refine fuzzyMax_eq_zero _ fun z hz => ?_
  obtain ⟨h, -, rfl⟩ := List.mem_map.1 hz
  show shortW IM ag U ε T τ h r x y a = 0
  unfold shortW
  rw [sub_eq_zero]
  refine pmin_congr fun σ => ?_
  unfold cellLike
  congr 2
  refine List.map_congr_left fun q _ => ?_
  unfold likeAt
  rw [like_congr_mem ag U ε τ (σ' := σ) (fun z hz => Function.update_of_ne
    (fun h => hy (by rw [← h]; exact hz)) _ _)]

theorem riskZ_eodksuw_node (hpgr : T.PerfectGroupRecall ag (G ∪ G')) {H : Group I} (hH : H ⊆ G ∪ G')
    (τ : Profile S) (r : Res T) (p : Path T) (x : Σ q : Path T, Step q.subtree) (hx : x ∈ p.prefixes)
    (hg : x.1.subtree.isGdec ag H = true) :
    riskZ_eodksuw ownerInfo ag (G ∪ G') ε T τ r x.1 x.2 ≤
      riskZ_eodksuw ownerInfo ag H ε T (combine ag (G ∪ G') (ρE ag (G ∪ G') ε T τ r p) τ) r x.1 x.2 := by
  rcases hsa : x.2.actAt with _ | ⟨y, a⟩
  · rw [riskZ_eodksuw_eq_zero_of_actAt_none _ _ _ _ _ _ _ _ hsa]
    exact riskZ_eodksuw_nonneg _ _ _ _ _ _ _ _
  · have hy : ag y ∈ H := by
      rw [isGdec_eq_of_label ag H (Step.label_of_actAt x.2 hsa)] at hg
      simpa using hg
    rw [riskZ_eodksuw_eq_dec _ _ _ _ _ _ _ _ hsa, riskZ_eodksuw_eq_dec _ _ _ _ _ _ _ _ hsa]
    exact riskZ_eodksuw_Dec_le_patch hH hpgr τ r p hx hsa hy

theorem riskZ_eodksuw_zero {U : Group I} (τ : Profile S) (r : Res T) (q : Path T) (s : Step q.subtree)
    (hq : q.subtree.isGdec ag U = false) : riskZ_eodksuw ownerInfo ag U ε T τ r q s = 0 := by
  rcases hsa : s.actAt with _ | ⟨y, a⟩
  · exact riskZ_eodksuw_eq_zero_of_actAt_none _ _ _ _ _ _ _ _ hsa
  · rw [riskZ_eodksuw_eq_dec _ _ _ _ _ _ _ _ hsa]
    rw [isGdec_eq_of_label ag U (Step.label_of_actAt s hsa)] at hq
    exact riskZ_eodksuw_Dec_eq_zero_of_not_mem _ τ r q a (by simpa using hq)

/-- PLW, backward (GSA-pgr) -/
theorem Rb_eodksuw_GSApgr (hpgr : T.PerfectGroupRecall ag (G ∪ G')) (p : Path T) :
    Rb_eodksuw ownerInfo ag (G ∪ G') ε T p ≤ Rb_eodksuw ownerInfo ag G ε T p + Rb_eodksuw ownerInfo ag G' ε T p :=
  back_GSApgr_of ag (fun H τ r => riskZ_eodksuw ownerInfo ag H ε T τ r) (ρE ag (G ∪ G') ε T)
    (fun _ _ _ _ _ => riskZ_eodksuw_nonneg _ _ _ _ _ _ _ _)
    (fun hH τ r p x hx hg => riskZ_eodksuw_node hpgr hH τ r p x hx hg) p

/-- PLW, forward (GSA-pgr) -/
theorem Rf_eodksuw_GSApgr (hpgr : T.PerfectGroupRecall ag (G ∪ G')) (x : Path T) :
    Rf_eodksuw ownerInfo ag (G ∪ G') ε T x ≤ Rf_eodksuw ownerInfo ag G ε T x + Rf_eodksuw ownerInfo ag G' ε T x :=
  fwd_GSApgr_of ag (fun H τ r => riskZ_eodksuw ownerInfo ag H ε T τ r) (ρE ag (G ∪ G') ε T)
    (fun _ _ _ _ _ => riskZ_eodksuw_nonneg _ _ _ _ _ _ _ _)
    (fun hH τ r p x hx hg => riskZ_eodksuw_node hpgr hH τ r p x hx hg)
    (fun τ r q s hq => riskZ_eodksuw_zero τ r q s hq) x

end plwThm

/-- **PLW (eodksuw) has (GSA-pgr)** -/
theorem eodksuw_GSApgr : (eodksuw (ownerInfos K)).GSApgr := fun _ _ _ _ _ _ _ _ hpgr p =>
  ⟨Rb_eodksuw_GSApgr hpgr p, Rf_eodksuw_GSApgr hpgr p⟩

/-! ### odrsuw (variant 6) -/

section odrsuw
variable {I : Type} [DecidableEq I] {ag : OwnerMap S I} {G G' U : Group I} {ε : Event O}
  [DecidablePred ε] {T : GTree S O K}

theorem reachable_sub (hGU : G ⊆ U) (ρ τ : Profile S) : ∀ {t : GTree S O K} (r : Res t) (q : Path t),
    (∀ e ∈ q.gHist ag U, ρ e.1 = e.2) →
      Path.reachable ag G (combine ag U ρ τ) r q = Path.reachable ag U τ r q
  | _, _, .here, _ => rfl
  | .decision y _, r, .cons (.dec a) q, hc => by
      have ih := reachable_sub hGU ρ τ (r a) q fun e he => hc e (by
        simp only [Path.gHist, List.mem_append]; exact Or.inr he)
      simp only [Path.reachable, ih]
      congr 1
      by_cases hyG : ag y ∈ G
      · simp [hyG, hGU hyG]
      · by_cases hyU : ag y ∈ U
        · have : ρ y = a := hc ⟨y, a⟩ (by simp [Path.gHist, hyU])
          simp [hyG, hyU, combine, this]
        · simp [hyG, hyU, combine]
  | .ambiguity _ _, (i, r), .cons (.amb j) q, hc => by
      simp only [Path.reachable, reachable_sub hGU ρ τ (r j) q hc]
  | .chance _ _ _, r, .cons (.chn j) q, hc => by
      simp only [Path.reachable, reachable_sub hGU ρ τ (r j) q hc]

variable (ag U ε T)

/-- the shortfall of a member for odrsuw -/
def fR (τ : Profile S) (r : Res T) (y : S.Y) (a : S.Act y) (q : Path T) : K :=
  (pmin fun σ => likeAt ag U ε (Function.update σ y a) τ T r q) -
    (pmin fun σ => likeAt ag U ε σ τ T r q)

open Classical in
/-- a reachable member of the information set `y` with the largest shortfall of the action of
the path -/
noncomputable def qStar (τ : Profile S) (r : Res T) (p : Path T) (y : S.Y) : Path T :=
  if h : (positionsWithLabel y T).filter (fun q => Path.reachable ag U τ r q) ≠ [] then
    (exists_lmax_eq (fR ag U ε T τ r y (hist0 ag U T p y)) h).choose else .here

/-- for odrsuw: at each label, a minimiser of the union's value at `qStar` -/
noncomputable def σfR (τ : Profile S) (r : Res T) (p : Path T) : S.Y → Profile S := fun y =>
  argminP fun σ => likeAt ag U ε σ τ T r (qStar ag U ε T τ r p y)

/-- the patched strategy of `U \ G` for odrsuw -/
noncomputable def ρR (τ : Profile S) (r : Res T) (p : Path T) : Profile S :=
  patch ag U T (p.gHist ag U) (σfR ag U ε T τ r p)

variable {ag U ε T}

/-- **odrsuw, node by node** -/
theorem riskZ_odrsuw_Dec_le_patch (hGU : G ⊆ U) (hpgr : T.PerfectGroupRecall ag U) (τ : Profile S)
    (r : Res T) (p : Path T) {x : Σ q : Path T, Step q.subtree} (hx : x ∈ p.prefixes) {y : S.Y}
    {a : S.Act y} (hs : x.2.actAt = some ⟨y, a⟩) (hy : ag y ∈ G) :
    riskZ_odrsuw_Dec ownerInfo ag U ε τ r x.1 y a ≤
      riskZ_odrsuw_Dec ownerInfo ag G ε (combine ag U (ρR ag U ε T τ r p) τ) r x.1 y a := by
  have hyU := hGU hy
  have hxl : x.1.subtree.label? = some y := Step.label_of_actAt x.2 hs
  set ρ := ρR ag U ε T τ r p with hρdef
  have hHx : ∀ e ∈ x.1.gHist ag U, e ∈ p.gHist ag U := fun e he =>
    (Path.key_prefix ag U p hx hs hyU).subset (List.mem_append_left _ he)
  have hρ : ∀ e ∈ x.1.gHist ag U, ρ e.1 = e.2 := patch_consistent hpgr p hx hs hyU _
  have ha : hist0 ag U T p y = a :=
    patch_hist hpgr p _ ⟨y, a⟩ ((Path.key_prefix ag U p hx hs hyU).subset (by simp))
  have nG : 0 ≤ riskZ_odrsuw_Dec ownerInfo ag G ε (combine ag U ρ τ) r x.1 y a := by
    rw [← riskZ_odrsuw_eq_dec ownerInfo ag G ε (combine ag U ρ τ) r x.1 x.2 hs]
    exact riskZ_odrsuw_nonneg _ _ _ _ _ _ _ _
  set L := (positionsWithLabel y T).filter fun q => Path.reachable ag U τ r q
  have hmemL : ∀ q, q ∈ ((ownerInfo : InfoModel I S O K).cls T ag U x.1).filter
      (fun q => Path.reachable ag U τ r q) ↔ q ∈ L := fun q => by
    simp only [L, List.mem_filter, mem_ownerInfo_cls U hxl, mem_positionsWithLabel]
  unfold riskZ_odrsuw_Dec
  rw [lmax_congr_mem _ hmemL]
  by_cases hL : L = []
  · rw [hL]; exact nG
  · set f := fR ag U ε T τ r y a
    have hq := (exists_lmax_eq (fR ag U ε T τ r y (hist0 ag U T p y)) hL).choose_spec
    have hqs : qStar ag U ε T τ r p y =
        (exists_lmax_eq (fR ag U ε T τ r y (hist0 ag U T p y)) hL).choose := by
      unfold qStar; rw [dif_pos hL]
    rw [← hqs, ha] at hq
    obtain ⟨hqL, hqmax⟩ := hq
    set q := qStar ag U ε T τ r p y
    have hql : q.subtree.label? = some y :=
      (mem_positionsWithLabel y q).1 (List.mem_filter.1 hqL).1
    have hqr : Path.reachable ag U τ r q = true := by simpa using (List.mem_filter.1 hqL).2
    -- `q` is a reachable member for `G` in the patched scenario
    have hqG : q ∈ ((ownerInfo : InfoModel I S O K).cls T ag G x.1).filter
        (fun q => Path.reachable ag G (combine ag U ρ τ) r q) := by
      refine List.mem_filter.2 ⟨(mem_ownerInfo_cls G hxl).2 hql, ?_⟩
      rw [reachable_sub hGU ρ τ r q (by rw [hpgr q x.1 y hyU hql hxl]; exact hρ)]
      simpa using hqr
    show lmax (fR ag U ε T τ r y a) L ≤ _
    rw [hqmax]
    refine le_trans ?_ (le_lmax _ hqG)
    -- the comparison at `q`
    set F : Profile S → K := fun σ => likeAt ag U ε σ τ T r q
    have hGF : ∀ σ, likeAt ag G ε σ (combine ag U ρ τ) T r q = F (combine ag G σ ρ) := fun σ => by
      simp only [F, likeAt]; rw [like_sub ag hGU]
    simp only [fR, hGF]
    refine bracket_le ag F hy a ρ (σfR ag U ε T τ r p y) (fun σ => argminP_le _ σ) fun hc => ?_
    simp only [F, likeAt]
    refine like_congr_branch ag ε hql hyU τ (by simp [combine, hy]) ?_ _
    intro st hst z hz hzU
    simp only [combine]
    split_ifs with hzG
    · rfl
    · have hc' : combine ag G (σfR ag U ε T τ r p y) ρ y = σfR ag U ε T τ r p y y := by
        simp [combine, hy]
      rw [hc'] at hst
      exact patch_br hpgr p _ hzU (inBr_of_branch hpgr p hx hs hyU hql hst hc hz)

end odrsuw

section odrsuwThm
variable {I : Type} [DecidableEq I] {ag : OwnerMap S I} {G G' : Group I} {ε : Event O}
  [DecidablePred ε] {T : GTree S O K}

theorem riskZ_odrsuw_node (hpgr : T.PerfectGroupRecall ag (G ∪ G')) {H : Group I} (hH : H ⊆ G ∪ G')
    (τ : Profile S) (r : Res T) (p : Path T) (x : Σ q : Path T, Step q.subtree) (hx : x ∈ p.prefixes)
    (hg : x.1.subtree.isGdec ag H = true) :
    riskZ_odrsuw ownerInfo ag (G ∪ G') ε T τ r x.1 x.2 ≤
      riskZ_odrsuw ownerInfo ag H ε T (combine ag (G ∪ G') (ρR ag (G ∪ G') ε T τ r p) τ) r x.1 x.2 := by
  rcases hsa : x.2.actAt with _ | ⟨y, a⟩
  · rw [riskZ_odrsuw_eq_zero_of_actAt_none _ _ _ _ _ _ _ _ hsa]
    exact riskZ_odrsuw_nonneg _ _ _ _ _ _ _ _
  · have hy : ag y ∈ H := by
      rw [isGdec_eq_of_label ag H (Step.label_of_actAt x.2 hsa)] at hg
      simpa using hg
    rw [riskZ_odrsuw_eq_dec _ _ _ _ _ _ _ _ hsa, riskZ_odrsuw_eq_dec _ _ _ _ _ _ _ _ hsa]
    exact riskZ_odrsuw_Dec_le_patch hH hpgr τ r p hx hsa hy

theorem riskZ_odrsuw_zero {U : Group I} (τ : Profile S) (r : Res T) (q : Path T) (s : Step q.subtree)
    (hq : q.subtree.isGdec ag U = false) : riskZ_odrsuw ownerInfo ag U ε T τ r q s = 0 := by
  rcases hsa : s.actAt with _ | ⟨y, a⟩
  · exact riskZ_odrsuw_eq_zero_of_actAt_none _ _ _ _ _ _ _ _ hsa
  · rw [riskZ_odrsuw_eq_dec _ _ _ _ _ _ _ _ hsa]
    rw [isGdec_eq_of_label ag U (Step.label_of_actAt s hsa)] at hq
    have hy : ag y ∉ U := by simpa using hq
    have e : ∀ q', (pmin fun σ => likeAt ag U ε (Function.update σ y a) τ T r q') -
        (pmin fun σ => likeAt ag U ε σ τ T r q') = 0 := fun q' => by
      rw [sub_eq_zero]
      refine pmin_congr fun σ => ?_
      unfold likeAt
      rw [like_congr_mem ag U ε τ (σ' := σ) (fun z hz => Function.update_of_ne
        (fun h => hy (by rw [← h]; exact hz)) _ _)]
    unfold riskZ_odrsuw_Dec
    exact le_antisymm (lmax_le' _ le_rfl fun q' _ => (e q').le)
      (lmax_nonneg' _ fun q' _ => (e q').ge)

/-- odrsuw, backward (GSA-pgr) -/
theorem Rb_odrsuw_GSApgr (hpgr : T.PerfectGroupRecall ag (G ∪ G')) (p : Path T) :
    Rb_odrsuw ownerInfo ag (G ∪ G') ε T p ≤ Rb_odrsuw ownerInfo ag G ε T p + Rb_odrsuw ownerInfo ag G' ε T p :=
  back_GSApgr_of ag (fun H τ r => riskZ_odrsuw ownerInfo ag H ε T τ r) (ρR ag (G ∪ G') ε T)
    (fun _ _ _ _ _ => riskZ_odrsuw_nonneg _ _ _ _ _ _ _ _)
    (fun hH τ r p x hx hg => riskZ_odrsuw_node hpgr hH τ r p x hx hg) p

/-- odrsuw, forward (GSA-pgr) -/
theorem Rf_odrsuw_GSApgr (hpgr : T.PerfectGroupRecall ag (G ∪ G')) (x : Path T) :
    Rf_odrsuw ownerInfo ag (G ∪ G') ε T x ≤ Rf_odrsuw ownerInfo ag G ε T x + Rf_odrsuw ownerInfo ag G' ε T x :=
  fwd_GSApgr_of ag (fun H τ r => riskZ_odrsuw ownerInfo ag H ε T τ r) (ρR ag (G ∪ G') ε T)
    (fun _ _ _ _ _ => riskZ_odrsuw_nonneg _ _ _ _ _ _ _ _)
    (fun hH τ r p x hx hg => riskZ_odrsuw_node hpgr hH τ r p x hx hg)
    (fun τ r q s hq => riskZ_odrsuw_zero τ r q s hq) x

end odrsuwThm

/-- **odrsuw has (GSA-pgr)** -/
theorem odrsuw_GSApgr : (odrsuw (ownerInfos K)).GSApgr := fun _ _ _ _ _ _ _ _ hpgr p =>
  ⟨Rb_odrsuw_GSApgr hpgr p, Rf_odrsuw_GSApgr hpgr p⟩

/-! ### The atom closures -/

namespace RF

variable (R : RF K)

/-- **the atom closure keeps (GSA-pgr)**: a union of atoms of `G ∪ G'` is the union of its
labels of `G` (a union of atoms of `G`) and its other labels (a union of atoms of `G'`); the
fictitious group owning it is the union of the two fictitious groups, and it inherits perfect
group recall -/
theorem atomClosure_GSApgr (hO : R.OwnOnly) (h : R.GSApgr) : R.atomClosure.GSApgr := by
  intro I O _ S ag T hT ε _ G G' hpgr p
  -- the split of a union of atoms and the two-agent fictitious assignment
  have split : ∀ M ∈ atomSets ag T (G ∪ G'),
      R.Rb S (agFict ag M) T ε {none} p ≤ R.atomClosure.Rb S ag T ε G p + R.atomClosure.Rb S ag T ε G' p ∧
      R.Rf S (agFict ag M) T ε {none} p ≤ R.atomClosure.Rf S ag T ε G p + R.atomClosure.Rf S ag T ε G' p := by
    intro M hM
    obtain ⟨hMsub, hMc⟩ := mem_atomSets.1 hM
    set M₁ := M.filter fun y => ag y ∈ G
    set M₂ := M.filter fun y => ag y ∉ G
    have hM₁ : M₁ ∈ atomSets ag T G := by
      refine mem_atomSets.2 ⟨fun y hy => ?_, fun pr hpr he => ?_⟩
      · exact mem_labelsOf.2 (Finset.mem_filter.1 hy).2
      · simp only [M₁, Finset.mem_filter, he, hMc pr hpr he]
    have hM₂ : M₂ ∈ atomSets ag T G' := by
      refine mem_atomSets.2 ⟨fun y hy => ?_, fun pr hpr he => ?_⟩
      · obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
        have := mem_labelsOf.1 (hMsub hy1)
        exact mem_labelsOf.2 ((Finset.mem_union.1 this).resolve_left hy2)
      · simp only [M₂, Finset.mem_filter, he, hMc pr hpr he]
    let ag₂ : S.Y → Option Bool := fun y => if y ∈ M then some (decide (ag y ∈ G)) else none
    have e₀ : ∀ y, agFict ag M y ∈ ({none} : Finset (Option I)) ↔
        ag₂ y ∈ ({some true} ∪ {some false} : Finset (Option Bool)) := fun y => by
      rw [agFict_mem_iff]
      by_cases hy : y ∈ M
      · simp only [ag₂, if_pos hy, Finset.mem_union, Finset.mem_singleton, Option.some.injEq]
        cases decide (ag y ∈ G) <;> simp [hy]
      · simp [ag₂, hy]
    have e₁ : ∀ y, agFict ag M₁ y ∈ ({none} : Finset (Option I)) ↔
        ag₂ y ∈ ({some true} : Finset (Option Bool)) := fun y => by
      rw [agFict_mem_iff]
      by_cases hy : y ∈ M
      · by_cases hg : ag y ∈ G <;> simp [ag₂, M₁, hy, hg]
      · simp [ag₂, M₁, hy]
    have e₂ : ∀ y, agFict ag M₂ y ∈ ({none} : Finset (Option I)) ↔
        ag₂ y ∈ ({some false} : Finset (Option Bool)) := fun y => by
      rw [agFict_mem_iff]
      by_cases hy : y ∈ M
      · by_cases hg : ag y ∈ G <;> simp [ag₂, M₂, hy, hg]
      · simp [ag₂, M₂, hy]
    have hpgr₂ : T.PerfectGroupRecall ag₂ ({some true} ∪ {some false}) := by
      refine hpgr.mono fun y hy => ?_
      have := (e₀ y).2 hy
      rw [agFict_mem_iff] at this
      exact mem_labelsOf.1 (hMsub this)
    obtain ⟨hb, hf⟩ := h S ag₂ T hT ε {some true} {some false} hpgr₂ p
    have k₀ := hO S (agFict ag M) ag₂ T ε {none} _ e₀ p
    have k₁ := hO S (agFict ag M₁) ag₂ T ε {none} _ e₁ p
    have k₂ := hO S (agFict ag M₂) ag₂ T ε {none} _ e₂ p
    refine ⟨?_, ?_⟩
    · rw [k₀.1]
      refine hb.trans (add_le_add ?_ ?_)
      · rw [← k₁.1]; exact R.le_atomClosure_Rb ag T ε hM₁ p
      · rw [← k₂.1]; exact R.le_atomClosure_Rb ag T ε hM₂ p
    · rw [k₀.2]
      refine hf.trans (add_le_add ?_ ?_)
      · rw [← k₁.2]; exact R.le_atomClosure_Rf ag T ε hM₁ p
      · rw [← k₂.2]; exact R.le_atomClosure_Rf ag T ε hM₂ p
  exact ⟨R.atomClosure_Rb_le ag T ε fun M hM => (split M hM).1,
    R.atomClosure_Rf_le ag T ε fun M hM => (split M hM).2⟩

end RF

/-- **odrsuw.t has (GSA-pgr)** -/
theorem odrsuw_t_GSApgr : (odrsuw_t K).GSApgr := RF.atomClosure_GSApgr _ odrsuw_ownOnly odrsuw_GSApgr

/-- **eodpsuw.t has (GSA-pgr)** -/
theorem eodpsuw_t_GSApgr : (eodpsuw_t K).GSApgr := RF.atomClosure_GSApgr _ eodpsuw_ownOnly eodpsuw_GSApgr

/-- **PLW.t (eodksuw.t) has (GSA-pgr)** -/
theorem eodksuw_t_GSApgr : (eodksuw_t K).GSApgr := RF.atomClosure_GSApgr _ eodksuw_ownOnly eodksuw_GSApgr

end Responsibility

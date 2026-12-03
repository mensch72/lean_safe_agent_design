import Responsibility.Axioms.NRVSum
import Responsibility.Results.Closure

set_option linter.unusedSectionVars false

/-!
# (NRV1), (NRVΣ∃), (NRVΣ∀): the generic part

Statements: `Axioms/NRVSum.lean`.  This file, generic in the ordered field `K`:

* the implications (NRVΣ∀) ⇒ (NRV1) ⇒ (NRVΣ∃) ⇒ (NRV) (the last one without any sign
  condition: a sum `≥ 1` has a positive term), and (NRVpiv) with nonnegative values ⇒ (NRVΣ∀);
* under (GSM): (NRVΣ∃) gives `|A| · R_b(q, A) ≥ 1` for the grand coalition `A` (so (NRVΣ∃)
  and (GSM) give (NRV) for `A`, but not (NRV1): `Results/NRVSumInst.lean`); under (GPA)
  (NRVΣ∃) ⇔ (NRV1);
* the **pivot**: in a well-formed tree without uncertainty nodes whose event is not certain,
  every path to an outcome in the event passes a decision node `p` whose subtree still has a
  harmless outcome while the subtree after the action taken is entirely harmful
  (`exists_pivot`);
* (NRVpiv) and nonnegativity for strict causation (variant 0), lbods (variant 1), odquws
  (variant 3), variant 5 and odrsuw (variant 6), for every information model: the group
  containing the pivot's owner is charged `≥ 1` in the scenario in which the others steer
  towards the harmless outcome below the pivot (`one_le_riskZ_odrsuw_of_doom` etc.).  Hence all
  three new forms for these variants;
* transfer: (NRVpiv), (NRV1) and nonnegativity pass to every function that is pointwise
  above on trees without uncertainty (`NRVpiv.of_le`), to the (GSM) closure, and to pointwise
  maps `f` with `f x ≥ 1` for `x ≥ 1`, `f x ≥ 0` for `x ≥ 0` (e.g. the cap at `1`).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I : Type} [DecidableEq I] {S : Sig} {O : Type}

theorem sigAgents_eq_allAgents (S : Sig) (ag : OwnerMap S I) : sigAgents S ag = allAgents ag S := rfl

theorem mem_sigAgents (ag : OwnerMap S I) (y : S.Y) : ag y ∈ sigAgents S ag := mem_allAgents ag y

/-! ### The implications -/

namespace RF

variable (R : RF K)

theorem sum_indiscrete {I O : Type} [DecidableEq I] {S : Sig} {ag : OwnerMap S I} {T : GTree S O K}
    {ε : Event O} [DecidablePred ε] {q : Path T} {A : Group I} (hA : A ≠ ⊥) :
    ∑ G ∈ (Finpartition.indiscrete hA).parts, R.Rb S ag T ε G q = R.Rb S ag T ε A q := by
  simp [Finpartition.indiscrete_parts]

theorem sigAgents_ne_bot {I O : Type} [DecidableEq I] {S : Sig} (ag : OwnerMap S I) {T : GTree S O K}
    {ε : Event O} [DecidablePred ε] (hnu : T.noUncertainty = true) (hε : T.certain ε = false)
    (q : Path T) (hq : q.inEvent ε) : sigAgents S ag ≠ ⊥ :=
  Finset.nonempty_iff_ne_empty.1 (allAgents_nonempty ag ε hnu hε q hq)

/-- (NRVΣ∀) ⇒ (NRV1): the one-block partition -/
theorem NRV1_of_NRVSumAll (h : R.NRVSumAll) : R.NRV1 := by
  intro I O _ S ag T hT ε _ hnu hε q hq
  have := h S ag T hT ε hnu hε q hq (Finpartition.indiscrete (sigAgents_ne_bot ag hnu hε q hq))
  rwa [sum_indiscrete] at this

/-- (NRV1) ⇒ (NRVΣ∃): the one-block partition -/
theorem NRVSumEx_of_NRV1 (h : R.NRV1) : R.NRVSumEx := by
  intro I O _ S ag T hT ε _ hnu hε q hq
  refine ⟨Finpartition.indiscrete (sigAgents_ne_bot ag hnu hε q hq), ?_⟩
  rw [sum_indiscrete]
  exact h S ag T hT ε hnu hε q hq

/-- (NRVΣ∃) ⇒ (NRV), without any sign condition: a sum `≥ 1` has a positive term, and the
blocks of a partition are nonempty -/
theorem NRV_of_NRVSumEx (h : R.NRVSumEx) : R.NRV := by
  intro I O _ S ag T hT ε _ hnu hε q hq
  obtain ⟨P, hP⟩ := h S ag T hT ε hnu hε q hq
  by_contra hcon
  push Not at hcon
  have : ∑ G ∈ P.parts, R.Rb S ag T ε G q ≤ 0 :=
    Finset.sum_nonpos fun G hG => hcon G (P.nonempty_of_mem_parts hG)
  linarith

theorem NRVSumEx_of_NRVSumAll (h : R.NRVSumAll) : R.NRVSumEx :=
  R.NRVSumEx_of_NRV1 (R.NRV1_of_NRVSumAll h)

theorem NRV_of_NRV1 (h : R.NRV1) : R.NRV := R.NRV_of_NRVSumEx (R.NRVSumEx_of_NRV1 h)

theorem NRV_of_NRVSumAll (h : R.NRVSumAll) : R.NRV := R.NRV_of_NRV1 (R.NRV1_of_NRVSumAll h)

/-- (NRVpiv) with nonnegative values ⇒ (NRVΣ∀): the block containing the pivotal agent
carries `1`, the others `≥ 0` -/
theorem NRVSumAll_of_NRVpiv (hp : R.NRVpiv) (h0 : R.RbNonnegNU) : R.NRVSumAll := by
  intro I O _ S ag T hT ε _ hnu hε q hq P
  obtain ⟨i, hi, hG⟩ := hp S ag T hT ε hnu hε q hq
  obtain ⟨t, ht, hit⟩ := P.exists_mem hi
  exact (hG t hit).trans
    (Finset.single_le_sum (fun G _ => h0 S ag T hT ε hnu G q) ht)

/-- (NRVpiv) ⇒ (NRV1) (the grand coalition contains the pivotal agent) -/
theorem NRV1_of_NRVpiv (hp : R.NRVpiv) : R.NRV1 := by
  intro I O _ S ag T hT ε _ hnu hε q hq
  obtain ⟨i, hi, hG⟩ := hp S ag T hT ε hnu hε q hq
  exact hG _ hi

/-- under (GSM), (NRVΣ∃) gives the grand coalition at least `1 / |A|` -/
theorem one_le_card_mul_of_GSM_NRVSumEx (hG : R.GSM) (h : R.NRVSumEx) {I O : Type}
    [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K) (hT : T.WF) (ε : Event O)
    [DecidablePred ε] (hnu : T.noUncertainty = true) (hε : T.certain ε = false) (q : Path T)
    (hq : q.inEvent ε) :
    1 ≤ ((sigAgents S ag).card : K) * R.Rb S ag T ε (sigAgents S ag) q := by
  obtain ⟨P, hP⟩ := h S ag T hT ε hnu hε q hq
  set x := R.Rb S ag T ε (sigAgents S ag) q
  have hle : ∑ G ∈ P.parts, R.Rb S ag T ε G q ≤ ∑ _G ∈ P.parts, x :=
    Finset.sum_le_sum fun G hG' => (hG S ag T hT ε G _ (P.le hG') q).1
  rw [Finset.sum_const, nsmul_eq_mul] at hle
  have h1 : 1 ≤ (P.parts.card : K) * x := hP.trans hle
  have hx : 0 < x := by
    by_contra hx
    push Not at hx
    have : (P.parts.card : K) * x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hx
    linarith
  have hc : (P.parts.card : K) ≤ (sigAgents S ag).card := by
    exact_mod_cast P.card_parts_le_card
  exact h1.trans (mul_le_mul_of_nonneg_right hc hx.le)

/-- (GSM) and (NRVΣ∃) give (NRV) for the grand coalition -/
theorem pos_of_GSM_NRVSumEx (hG : R.GSM) (h : R.NRVSumEx) {I O : Type}
    [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K) (hT : T.WF) (ε : Event O)
    [DecidablePred ε] (hnu : T.noUncertainty = true) (hε : T.certain ε = false) (q : Path T)
    (hq : q.inEvent ε) : 0 < R.Rb S ag T ε (sigAgents S ag) q := by
  have h1 := R.one_le_card_mul_of_GSM_NRVSumEx hG h S ag T hT ε hnu hε q hq
  by_contra hx
  push Not at hx
  have : ((sigAgents S ag).card : K) * R.Rb S ag T ε (sigAgents S ag) q ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hx
  linarith

/-- (GPA) bounds the sum over a nonempty family of groups by the value of the union -/
theorem sum_le_sup_of_GPA (hG : R.GPA) {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I)
    (T : GTree S O K) (hT : T.WF) (ε : Event O) [DecidablePred ε] (q : Path T)
    {s : Finset (Finset I)} (hs : s.Nonempty) :
    ∑ G ∈ s, R.Rb S ag T ε G q ≤ R.Rb S ag T ε (s.sup id) q := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs ih =>
    rw [Finset.sum_cons, Finset.sup_cons, id, Finset.sup_eq_union]
    exact (add_le_add (le_refl _) ih).trans (hG S ag T hT ε a (s.sup id) q).1

/-- under (GPA), (NRVΣ∃) ⇒ (NRV1) -/
theorem NRV1_of_GPA_NRVSumEx (hG : R.GPA) (h : R.NRVSumEx) : R.NRV1 := by
  intro I O _ S ag T hT ε _ hnu hε q hq
  obtain ⟨P, hP⟩ := h S ag T hT ε hnu hε q hq
  have hne : P.parts.Nonempty := by
    rcases P.parts.eq_empty_or_nonempty with he | he
    · rw [he, Finset.sum_empty] at hP
      norm_num at hP
    · exact he
  have := R.sum_le_sup_of_GPA hG S ag T hT ε q hne
  rw [P.sup_parts] at this
  exact hP.trans this

/-! ### Transfer -/

/-- `R_b ≤ R'_b` on well-formed trees without uncertainty nodes -/
def RbLeNU (R R' : RF K) : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε], T.noUncertainty = true →
    ∀ (G : Group I) (q : Path T), R.Rb S ag T ε G q ≤ R'.Rb S ag T ε G q

variable {R}

theorem NRVpiv.of_le {R' : RF K} (h : R.NRVpiv) (hle : R.RbLeNU R') : R'.NRVpiv := by
  intro I O _ S ag T hT ε _ hnu hε q hq
  obtain ⟨i, hi, hG⟩ := h S ag T hT ε hnu hε q hq
  exact ⟨i, hi, fun G hiG => (hG G hiG).trans (hle S ag T hT ε hnu G q)⟩

theorem NRV1.of_le {R' : RF K} (h : R.NRV1) (hle : R.RbLeNU R') : R'.NRV1 :=
  fun S ag T hT ε _ hnu hε q hq => (h S ag T hT ε hnu hε q hq).trans (hle S ag T hT ε hnu _ q)

theorem RbNonnegNU.of_le {R' : RF K} (h : R.RbNonnegNU) (hle : R.RbLeNU R') : R'.RbNonnegNU :=
  fun S ag T hT ε _ hnu G q => (h S ag T hT ε hnu G q).trans (hle S ag T hT ε hnu G q)

theorem RbLeNU.trans {R' R'' : RF K} (h : R.RbLeNU R') (h' : R'.RbLeNU R'') : R.RbLeNU R'' :=
  fun S ag T hT ε _ hnu G q => (h S ag T hT ε hnu G q).trans (h' S ag T hT ε hnu G q)

theorem RbNonnegNU.of_tame (h : R.Tame) : R.RbNonnegNU :=
  fun S ag T _ ε _ _ G q => h.Rb_nonneg S ag T ε G q

variable (R)

theorem le_closure_RbLeNU : R.RbLeNU R.closure :=
  fun _ ag T _ ε _ _ _ q => R.le_closure_Rb ag T ε subset_rfl q

/-- the three forms and the sufficient condition for a function and the functions above it -/
theorem NRVSumAll.of_le {R' : RF K} (hp : R.NRVpiv) (h0 : R.RbNonnegNU) (hle : R.RbLeNU R') :
    R'.NRVSumAll :=
  R'.NRVSumAll_of_NRVpiv (hp.of_le hle) (h0.of_le hle)

end RF

/-! ### The pivot -/

section pivot
variable (ε : Event O) [DecidablePred ε]

/-- an outcome position in the event has a certain subtree -/
theorem Path.certain_of_inEvent {T : GTree S O K} (q : Path T) (hq : q.inEvent ε) :
    q.subtree.certain ε = true := by
  obtain ⟨o, ho, hεo⟩ := hq
  simp only [Path.outcome?] at ho
  split at ho
  · next o' h =>
    rw [h]
    simp [GTree.certain, Option.some.inj ho, hεo]
  · exact absurd ho (by simp)

/-- a step in a tree without uncertainty nodes is a decision step -/
theorem Step.exists_actAt_of_noUncertainty {t : GTree S O K} (h : t.noUncertainty = true)
    (s : Step t) : ∃ (y : S.Y) (a : S.Act y), s.actAt = some ⟨y, a⟩ := by
  cases s with
  | dec a => exact ⟨_, a, rfl⟩
  | amb _ => simp [GTree.noUncertainty] at h
  | chn _ => simp [GTree.noUncertainty] at h

/-- **the pivot**: on the path to an outcome in the event, in a tree without uncertainty nodes
whose event is not certain, there is a decision step after which the event is certain from a
node at which it is not -/
theorem exists_pivot :
    ∀ {T : GTree S O K}, T.noUncertainty = true → T.certain ε = false → ∀ q : Path T,
      q.inEvent ε → ∃ (p : Path T) (s : Step p.subtree) (w : Path s.target) (y : S.Y)
        (a : S.Act y), q = p.append (.cons s w) ∧ p.subtree.certain ε = false ∧
          s.target.certain ε = true ∧ s.actAt = some ⟨y, a⟩
  | T, hnu, hε, .here, hq => by
      have := Path.certain_of_inEvent ε (Path.here : Path T) hq
      rw [Path.subtree_here, hε] at this
      exact absurd this (by simp)
  | T, hnu, hε, .cons s q, hq => by
      obtain ⟨y, a, hs⟩ := Step.exists_actAt_of_noUncertainty hnu s
      by_cases hc : s.target.certain ε = true
      · exact ⟨.here, s, q, y, a, rfl, hε, hc, hs⟩
      · obtain ⟨p, s', w, y', a', e, h1, h2, h3⟩ :=
          exists_pivot (Step.target_noUncertainty hnu s) (by simpa using hc) q hq
        exact ⟨.cons s p, s', w, y', a', by rw [e]; rfl, h1, h2, h3⟩

end pivot

/-! ### Dooming a still avoidable harm (generic versions of the lemmas of `Results/B6nrv.lean`) -/

section doom
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

/-- the likelihood of a certain event without uncertainty nodes is `1` -/
theorem like_eq_one_of_certain' (σ τ : Profile S) :
    ∀ (t : GTree S O K), t.noUncertainty = true → t.certain ε = true → ∀ r : Res t,
      like ag G ε σ τ t r = 1
  | .outcome o, _, hc, _ => by
      simp only [GTree.certain, decide_eq_true_eq] at hc
      simp [like, hc]
  | .decision y child, hnu, hc, r => by
      simp only [GTree.certain, List.all_eq_true] at hc
      simp only [like]
      exact like_eq_one_of_certain' σ τ (child _) (GTree.noUncertainty_decision hnu _)
        (hc _ (Ix.mem_elems _ _)) (r _)
  | .ambiguity _ _, hnu, _, _ => by simp [GTree.noUncertainty] at hnu
  | .chance _ _ _, hnu, _, _ => by simp [GTree.noUncertainty] at hnu

/-- committing the group to an action after which harm is certain gives likelihood `1` -/
theorem like_update_of_certain' (σ τ : Profile S) {t : GTree S O K} (s : Step t) {y : S.Y}
    {a : S.Act y} (hs : s.actAt = some ⟨y, a⟩) (hy : ag y ∈ G)
    (hnu : s.target.noUncertainty = true) (hc : s.target.certain ε = true) (r : Res t) :
    like ag G ε (Function.update σ y a) τ t r = 1 := by
  cases s with
  | dec a' =>
    rename_i y' child
    simp only [Step.actAt, Option.some.injEq, Sigma.mk.injEq] at hs
    obtain ⟨rfl, hh⟩ := hs
    cases hh
    simp only [like]
    rw [if_pos hy, Function.update_self]
    exact like_eq_one_of_certain' ag G ε _ τ (child a') hnu hc (r a')
  | amb i => simp [Step.actAt] at hs
  | chn i => simp [Step.actAt] at hs

/-- the profile of a path through `p` restricted to the subtree at `p` -/
theorem like_toProfile_append' (c₀ : Profile S) :
    ∀ {t : GTree S O K}, t.WF → ∀ (p : Path t) (h₀ : Path p.subtree) (r : Res p.subtree),
      like ag G ε ((p.append h₀).toProfile c₀) ((p.append h₀).toProfile c₀) p.subtree r =
        like ag G ε (h₀.toProfile c₀) (h₀.toProfile c₀) p.subtree r
  | _, _, .here, _, _ => rfl
  | .decision y child, ht, .cons (.dec a) p, h₀, r => by
      show like ag G ε (Function.update ((p.append h₀).toProfile c₀) y a)
        (Function.update ((p.append h₀).toProfile c₀) y a) p.subtree r = _
      have hz : p.subtree.countLabel y = 0 := by
        by_contra hne
        exact (occ_iff_countLabel_ne_zero _ _).1
          (Occ.of_path p ((occ_iff_countLabel_ne_zero _ _).2 hne)) (ht.countLabel_child a)
      rw [like_update_of_countLabel_eq_zero ag G ε _ _ y a _ hz r]
      exact like_toProfile_append' c₀ (ht.decision a) p h₀ r
  | .ambiguity _ _, ht, .cons (.amb i) p, h₀, r =>
      like_toProfile_append' c₀ (ht.ambiguity i) p h₀ r
  | .chance _ _ _, ht, .cons (.chn i) p, h₀, r =>
      like_toProfile_append' c₀ (ht.chance.2.2 i) p h₀ r

/-- a node on a path is reachable when the others play the path -/
theorem reachable_toProfile_append' (c₀ : Profile S) :
    ∀ {t : GTree S O K}, t.WF → t.noUncertainty = true → ∀ (p : Path t) (h₀ : Path p.subtree)
      (r : Res t), Path.reachable ag G ((p.append h₀).toProfile c₀) r p = true
  | _, _, _, .here, _, _ => rfl
  | .decision y child, ht, hnu, .cons (.dec a) p, h₀, r => by
      show ((decide (ag y ∈ G) || decide (Function.update ((p.append h₀).toProfile c₀) y a y = a)) &&
        Path.reachable ag G (Function.update ((p.append h₀).toProfile c₀) y a) (r a) p) = true
      rw [Function.update_self, Path.reachable_congr_labels ag G (τ' := (p.append h₀).toProfile c₀)
        (fun z hz => Function.update_of_ne (fun e => by
          subst e
          exact (occ_iff_countLabel_ne_zero _ _).1 hz (ht.countLabel_child a)) _ _) (r a) p]
      simp only [decide_true, Bool.or_true, Bool.true_and]
      exact reachable_toProfile_append' c₀ (ht.decision a) (GTree.noUncertainty_decision hnu a)
        p h₀ (r a)
  | .ambiguity _ _, _, hnu, .cons (.amb _) _, _, _ => by simp [GTree.noUncertainty] at hnu
  | .chance _ _ _, _, hnu, .cons (.chn _) _, _, _ => by simp [GTree.noUncertainty] at hnu

theorem isGdec_of_label' {t : GTree S O K} {y : S.Y} (h : t.label? = some y) (hy : ag y ∈ G) :
    t.isGdec ag G = true := by
  cases t with
  | decision y' _ =>
    simp only [GTree.label?, Option.some.injEq] at h
    subst h
    simp [GTree.isGdec, hy]
  | outcome _ => simp [GTree.label?] at h
  | ambiguity _ _ => simp [GTree.label?] at h
  | chance _ _ _ => simp [GTree.label?] at h

/-- the core of every doom argument: in the scenario `τ` in which the others walk to a
harmless outcome below `p`, committing to the dooming action raises the least attainable
likelihood of harm at `p` from `0` to `1` -/
theorem one_le_doom {T : GTree S O K} (hT : T.WF) (hnu : T.noUncertainty = true)
    (p : Path T) (s : Step p.subtree) {y : S.Y} {a : S.Act y}
    (hs : s.actAt = some ⟨y, a⟩) (hy : ag y ∈ G) (hc : s.target.certain ε = true)
    (h₀ : Path p.subtree) (o : O) (ho : h₀.outcome? = some o) (hno : ¬ ε o) (r : Res T) :
    1 ≤ (pmin fun σ => likeAt ag G ε (Function.update σ y a)
          ((p.append h₀).toProfile S.defaultProfile) T r p) -
        (pmin fun σ => likeAt ag G ε σ ((p.append h₀).toProfile S.defaultProfile) T r p) := by
  set τ : Profile S := (p.append h₀).toProfile S.defaultProfile with hτ
  have hnu_p : p.subtree.noUncertainty = true := Path.subtree_noUncertainty hnu p
  have hwf_p : p.subtree.WF := hT.subtree p
  have h1 : 1 ≤ pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r p := by
    refine le_pmin fun σ => ?_
    unfold likeAt
    rw [like_update_of_certain' ag G ε σ τ s hs hy (Step.target_noUncertainty hnu_p s) hc]
  have h2 : (pmin fun σ => likeAt ag G ε σ τ T r p) ≤ 0 := by
    refine (pmin_le _ τ).trans (le_of_eq ?_)
    unfold likeAt
    rw [like_combine, combine_self, hτ, like_toProfile_append' ag ∅ ε _ hT p h₀,
      like_toProfile ag ε _ hwf_p hnu_p h₀ o ho, ite_eq_right hno]
  linarith

end doom

/-! ### The instances -/

section inst
variable (IM : InfoModel I S O K) (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

/-- variant 6 charges at least `1` below an action that dooms a still avoidable harm, for every
information model -/
theorem one_le_Rb_odrsuw_of_doom' {T : GTree S O K} (hT : T.WF) (hnu : T.noUncertainty = true)
    (p : Path T) (hp : p.subtree.certain ε = false) (s : Step p.subtree) {y : S.Y} {a : S.Act y}
    (hs : s.actAt = some ⟨y, a⟩) (hy : ag y ∈ G) (hc : s.target.certain ε = true)
    (w : Path s.target) : 1 ≤ Rb_odrsuw IM ag G ε T (p.append (.cons s w)) := by
  obtain ⟨h₀, o, ho, hno⟩ := exists_outcome_not_of_certain_eq_false ε p.subtree hp
  set τ : Profile S := (p.append h₀).toProfile S.defaultProfile with hτ
  let r : Res T := Res.default T
  have hmem : p ∈ (IM.cls T ag G p).filter fun q => Path.reachable ag G τ r q :=
    List.mem_filter.2 ⟨IM.self_mem T ag G p, reachable_toProfile_append' ag G _ hT hnu p h₀ r⟩
  have h3 : 1 ≤ riskZ_odrsuw IM ag G ε T τ r p s := by
    rw [riskZ_odrsuw_eq_dec IM ag G ε τ r p s hs]
    unfold riskZ_odrsuw_Dec
    exact (one_le_doom ag G ε hT hnu p s hs hy hc h₀ o ho hno r).trans (le_lmax _ hmem)
  have hG : p.subtree.isGdec ag G = true := isGdec_of_label' ag G (Step.label_of_actAt s hs) hy
  unfold Rb_odrsuw
  refine le_trans ?_ (le_pmax _ τ)
  refine le_trans ?_ (le_rmax _ r)
  exact h3.trans (le_pathSum_of_mem ag G _ (fun q s _ => riskZ_odrsuw_nonneg IM ag G ε τ r q s) _
    (Path.mem_prefixes_append_cons p s w) hG)

/-- variant 5: the same with the full class maximum -/
theorem one_le_Rb_odqsuw_of_doom {T : GTree S O K} (hT : T.WF) (hnu : T.noUncertainty = true)
    (p : Path T) (hp : p.subtree.certain ε = false) (s : Step p.subtree) {y : S.Y} {a : S.Act y}
    (hs : s.actAt = some ⟨y, a⟩) (hy : ag y ∈ G) (hc : s.target.certain ε = true)
    (w : Path s.target) : 1 ≤ Rb_odqsuw IM ag G ε T (p.append (.cons s w)) := by
  obtain ⟨h₀, o, ho, hno⟩ := exists_outcome_not_of_certain_eq_false ε p.subtree hp
  set τ : Profile S := (p.append h₀).toProfile S.defaultProfile with hτ
  let r : Res T := Res.default T
  have h3 : 1 ≤ riskZ IM ag G ε T τ r p s := by
    unfold riskZ
    rw [hs]
    exact (one_le_doom ag G ε hT hnu p s hs hy hc h₀ o ho hno r).trans (self_le_cmax IM ag G p _)
  have hG : p.subtree.isGdec ag G = true := isGdec_of_label' ag G (Step.label_of_actAt s hs) hy
  unfold Rb_odqsuw
  refine le_trans ?_ (le_pmax _ τ)
  refine le_trans ?_ (le_rmax _ r)
  exact h3.trans (le_pathSum_of_mem ag G _ (fun q s _ => riskZ_nonneg IM ag G ε τ r q s) _
    (Path.mem_prefixes_append_cons p s w) hG)

/-- variant 3 (odquws): the risk of the dooming action is at least `1` -/
theorem one_le_Rb_odquws_of_doom {T : GTree S O K} (hT : T.WF) (hnu : T.noUncertainty = true)
    (p : Path T) (hp : p.subtree.certain ε = false) (s : Step p.subtree) {y : S.Y} {a : S.Act y}
    (hs : s.actAt = some ⟨y, a⟩) (hy : ag y ∈ G) (hc : s.target.certain ε = true)
    (w : Path s.target) : 1 ≤ Rb_odquws IM ag G ε T (p.append (.cons s w)) := by
  obtain ⟨h₀, o, ho, hno⟩ := exists_outcome_not_of_certain_eq_false ε p.subtree hp
  set τ : Profile S := (p.append h₀).toProfile S.defaultProfile with hτ
  let r : Res T := Res.default T
  have h3 : 1 ≤ rho IM ag G ε T p s := by
    unfold rho
    rw [hs]
    unfold rhoDec
    refine le_trans ?_ (le_pmax _ τ)
    refine le_trans ?_ (le_rmax _ r)
    exact (one_le_doom ag G ε hT hnu p s hs hy hc h₀ o ho hno r).trans (self_le_cmax IM ag G p _)
  have hG : p.subtree.isGdec ag G = true := isGdec_of_label' ag G (Step.label_of_actAt s hs) hy
  exact h3.trans (le_pathSum_of_mem ag G _ (fun q s _ => rho_nonneg IM ag G ε q s) _
    (Path.mem_prefixes_append_cons p s w) hG)

/-- strict causation: the pivot's owner's groups get `1` -/
theorem Rb_clbodm_eq_one_of_doom {T : GTree S O K} (p : Path T) (hp : p.subtree.certain ε = false)
    (s : Step p.subtree) {y : S.Y} {a : S.Act y} (hs : s.actAt = some ⟨y, a⟩) (hy : ag y ∈ G)
    (hc : s.target.certain ε = true) (w : Path s.target) :
    Rb_clbodm ag G ε T (p.append (.cons s w)) = 1 := by
  unfold Rb_clbodm
  rw [if_pos]
  refine List.any_eq_true.2 ⟨⟨p, s⟩, Path.mem_prefixes_append_cons p s w, ?_⟩
  simp [isGdec_of_label' ag G (Step.label_of_actAt s hs) hy, hc, hp]

/-- without uncertainty nodes, the guaranteed likelihood is `1` iff the event is certain -/
theorem gammaT_eq_ite {t : GTree S O K} (ht : t.WF) (hnu : t.noUncertainty = true) :
    gammaT ag G ε t = if t.certain ε = true then 1 else 0 := by
  split_ifs with hc
  · unfold gammaT
    refine le_antisymm (gammaT_le_one ag G ε ht) ?_
    refine le_pmin fun σ => le_pmin fun τ => le_rmin fun r => ?_
    rw [like_eq_one_of_certain' ag G ε σ τ t hnu hc r]
  · exact gammaT_eq_zero ag G ε ht hnu (by simpa using hc)

theorem certain_target_of_certain {t : GTree S O K} (h : t.certain ε = true) (s : Step t) :
    s.target.certain ε = true := by
  cases s with
  | dec a =>
    simp only [GTree.certain, List.all_eq_true] at h
    exact h a (Ix.mem_elems _ a)
  | amb i =>
    simp only [GTree.certain, List.all_eq_true] at h
    exact h i (Ix.mem_elems _ i)
  | chn i =>
    simp only [GTree.certain, List.all_eq_true] at h
    exact h i (Ix.mem_elems _ i)

/-- without uncertainty nodes the caused increase in guaranteed likelihood is nonnegative -/
theorem dgamma_nonneg_NU {T : GTree S O K} (hT : T.WF) (hnu : T.noUncertainty = true)
    (q : Path T) (s : Step q.subtree) : 0 ≤ dgamma ag G ε T q s := by
  have hq := Path.subtree_noUncertainty hnu q
  have hwt : s.target.WF := (hT.subtree q).subtree (.cons s .here)
  show 0 ≤ gammaT ag G ε s.target - gammaT ag G ε q.subtree
  rw [gammaT_eq_ite ag G ε hwt (Step.target_noUncertainty hq s),
    gammaT_eq_ite ag G ε (hT.subtree q) hq]
  by_cases h : q.subtree.certain ε = true
  · rw [if_pos h, if_pos (certain_target_of_certain ε h s)]
    norm_num
  · rw [if_neg h]
    split_ifs <;> norm_num

theorem Rb_lbods_nonneg_NU {T : GTree S O K} (hT : T.WF) (hnu : T.noUncertainty = true) (q : Path T) :
    0 ≤ Rb_lbods ag G ε T q :=
  pathSum_nonneg ag G _ (fun q' s _ => dgamma_nonneg_NU ag G ε hT hnu q' s) q

/-- lbods: the increase in guaranteed likelihood at the pivot is `1 − 0` -/
theorem one_le_Rb_lbods_of_doom {T : GTree S O K} (hT : T.WF) (hnu : T.noUncertainty = true)
    (p : Path T) (hp : p.subtree.certain ε = false) (s : Step p.subtree) {y : S.Y} {a : S.Act y}
    (hs : s.actAt = some ⟨y, a⟩) (hy : ag y ∈ G) (hc : s.target.certain ε = true)
    (w : Path s.target) : 1 ≤ Rb_lbods ag G ε T (p.append (.cons s w)) := by
  have hpu := Path.subtree_noUncertainty hnu p
  have hwt : s.target.WF := (hT.subtree p).subtree (.cons s .here)
  have h3 : 1 ≤ dgamma ag G ε T p s := by
    unfold dgamma dgammaT
    rw [gammaT_eq_ite ag G ε hwt (Step.target_noUncertainty hpu s),
      gammaT_eq_ite ag G ε (hT.subtree p) hpu, if_pos hc, hp]
    norm_num
  have hG : p.subtree.isGdec ag G = true := isGdec_of_label' ag G (Step.label_of_actAt s hs) hy
  have h4 : dgamma ag G ε T p s ≤ pathSum ag G T (dgamma ag G ε T) (p.append (.cons s w)) :=
    le_pathSum_of_mem ag G (dgamma ag G ε T) (fun q s _ => dgamma_nonneg_NU ag G ε hT hnu q s)
      (p.append (.cons s w)) (x := ⟨p, s⟩) (Path.mem_prefixes_append_cons p s w) hG
  exact h3.trans h4

end inst

/-! ### (NRVpiv) and the three forms for variants 0, 1, 3, 5, 6 -/

namespace RF

/-- a doom bound for the pivot's owner gives (NRVpiv) -/
theorem NRVpiv_of_doom (R : RF K)
    (hd : ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (G : Group I)
      (T : GTree S O K), T.WF → ∀ (ε : Event O) [DecidablePred ε], T.noUncertainty = true →
      ∀ (p : Path T), p.subtree.certain ε = false → ∀ (s : Step p.subtree) {y : S.Y}
        {a : S.Act y}, s.actAt = some ⟨y, a⟩ → ag y ∈ G → s.target.certain ε = true →
        ∀ (w : Path s.target), 1 ≤ R.Rb S ag T ε G (p.append (.cons s w))) : R.NRVpiv := by
  intro I O _ S ag T hT ε _ hnu hε q hq
  obtain ⟨p, s, w, y, a, rfl, hp, hc, hs⟩ := exists_pivot ε hnu hε q hq
  exact ⟨ag y, mem_sigAgents ag y, fun G hG => hd S ag G T hT ε hnu p hp s hs hG hc w⟩

end RF

theorem clbodm_NRVpiv : (clbodm K).NRVpiv :=
  RF.NRVpiv_of_doom _ fun S ag G T _ ε _ _ p hp s _ _ hs hy hc w =>
    (Rb_clbodm_eq_one_of_doom ag G ε p hp s hs hy hc w).ge

theorem clbodm_RbNonnegNU : (clbodm K).RbNonnegNU := fun S ag T _ ε _ _ G q => by
  show (0 : K) ≤ Rb_clbodm ag G ε T q
  unfold Rb_clbodm
  split_ifs <;> norm_num

theorem lbods_NRVpiv : (lbods K).NRVpiv :=
  RF.NRVpiv_of_doom _ fun S ag G T hT ε _ hnu p hp s _ _ hs hy hc w =>
    one_le_Rb_lbods_of_doom ag G ε hT hnu p hp s hs hy hc w

theorem lbods_RbNonnegNU : (lbods K).RbNonnegNU := fun S ag T hT ε _ hnu G q =>
  Rb_lbods_nonneg_NU ag G ε hT hnu q

theorem odquws_NRVpiv (IM : InfoModels K) : (odquws IM).NRVpiv :=
  RF.NRVpiv_of_doom _ fun S ag G T hT ε _ hnu p hp s _ _ hs hy hc w =>
    one_le_Rb_odquws_of_doom (IM S _) ag G ε hT hnu p hp s hs hy hc w

theorem odquws_RbNonnegNU (IM : InfoModels K) : (odquws IM).RbNonnegNU := fun S ag T _ ε _ _ G q =>
  pathSum_nonneg ag G _ (fun q s _ => rho_nonneg (IM S _) ag G ε q s) q

theorem odqsuw_NRVpiv (IM : InfoModels K) : (odqsuw IM).NRVpiv :=
  RF.NRVpiv_of_doom _ fun S ag G T hT ε _ hnu p hp s _ _ hs hy hc w =>
    one_le_Rb_odqsuw_of_doom (IM S _) ag G ε hT hnu p hp s hs hy hc w

theorem odqsuw_RbNonnegNU (IM : InfoModels K) : (odqsuw IM).RbNonnegNU := fun S ag T _ ε _ _ G q => by
  show 0 ≤ Rb_odqsuw (IM S _) ag G ε T q
  unfold Rb_odqsuw
  obtain ⟨τ, hτ⟩ := exists_pmax_eq fun τ => rmax T fun r =>
    pathSum ag G T (riskZ (IM S _) ag G ε T τ r) q
  obtain ⟨r, hr⟩ := exists_rmax_eq fun r => pathSum ag G T (riskZ (IM S _) ag G ε T τ r) q
  rw [hτ, hr]
  exact pathSum_nonneg ag G _ (fun q s _ => riskZ_nonneg (IM S _) ag G ε τ r q s) q

theorem odrsuw_NRVpiv (IM : InfoModels K) : (odrsuw IM).NRVpiv :=
  RF.NRVpiv_of_doom _ fun S ag G T hT ε _ hnu p hp s _ _ hs hy hc w =>
    one_le_Rb_odrsuw_of_doom' (IM S _) ag G ε hT hnu p hp s hs hy hc w

theorem odrsuw_RbNonnegNU (IM : InfoModels K) : (odrsuw IM).RbNonnegNU := fun S ag T _ ε _ _ G q =>
  Rb_odrsuw_nonneg (IM S _) ag G ε q

theorem clbodm_NRVSumAll : (clbodm K).NRVSumAll := RF.NRVSumAll_of_NRVpiv _ clbodm_NRVpiv clbodm_RbNonnegNU
theorem lbods_NRVSumAll : (lbods K).NRVSumAll := RF.NRVSumAll_of_NRVpiv _ lbods_NRVpiv lbods_RbNonnegNU
theorem odquws_NRVSumAll (IM : InfoModels K) : (odquws IM).NRVSumAll :=
  RF.NRVSumAll_of_NRVpiv _ (odquws_NRVpiv IM) (odquws_RbNonnegNU IM)
theorem odqsuw_NRVSumAll (IM : InfoModels K) : (odqsuw IM).NRVSumAll :=
  RF.NRVSumAll_of_NRVpiv _ (odqsuw_NRVpiv IM) (odqsuw_RbNonnegNU IM)
theorem odrsuw_NRVSumAll (IM : InfoModels K) : (odrsuw IM).NRVSumAll :=
  RF.NRVSumAll_of_NRVpiv _ (odrsuw_NRVpiv IM) (odrsuw_RbNonnegNU IM)

/-! ### The (GSM) closure -/

namespace RF

theorem closure_NRVpiv (R : RF K) (h : R.NRVpiv) : R.closure.NRVpiv := h.of_le R.le_closure_RbLeNU
theorem closure_RbNonnegNU (R : RF K) (h : R.RbNonnegNU) : R.closure.RbNonnegNU :=
  h.of_le R.le_closure_RbLeNU
theorem closure_NRVSumAll (R : RF K) (hp : R.NRVpiv) (h0 : R.RbNonnegNU) : R.closure.NRVSumAll :=
  R.closure.NRVSumAll_of_NRVpiv (R.closure_NRVpiv hp) (R.closure_RbNonnegNU h0)

end RF

/-- odrsuw.g = 6^c -/
theorem odrsuw_g_NRVpiv (IM : InfoModels K) : (odrsuw_g IM).NRVpiv := (odrsuw IM).closure_NRVpiv (odrsuw_NRVpiv IM)
theorem odrsuw_g_RbNonnegNU (IM : InfoModels K) : (odrsuw_g IM).RbNonnegNU :=
  (odrsuw IM).closure_RbNonnegNU (odrsuw_RbNonnegNU IM)
theorem odrsuw_g_NRVSumAll (IM : InfoModels K) : (odrsuw_g IM).NRVSumAll :=
  (odrsuw IM).closure_NRVSumAll (odrsuw_NRVpiv IM) (odrsuw_RbNonnegNU IM)

end Responsibility

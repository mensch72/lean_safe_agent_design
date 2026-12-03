import Responsibility.Results.PAM_clbodm
import Responsibility.Results.RecallGSA
import Responsibility.Results.Recursion

/-!
# Round 2: group additivity for strict causation; (JFRci), (JFRpgr) for lbods

* **Strict causation has (GA) and (GSA)** (`clbodm_GA`, `clbodm_GSA`, hence `clbodm_GSApgr`).  `R_b⁰`
  is `1` iff some decision of the group on the path flips the event from uncertain to certain
  (`flips`, `Results/PAM_clbodm.lean`).  Flips for a union are flips for one of the two groups
  (`flips_union`), and a path has at most one flip of any group: below a flip the event is
  certain, and a certain node has only certain successors (`flips_eq_false_of_certain`), so
  disjoint groups cannot both flip (`flips_disjoint`).  The forward part is `0`.
* **odquws has (GSA)** (`odquws_GSA`, hence `odquws_GSApgr`; prototype p✗ refuted, see below).
* **lbods has (JFRci) and (JFRpgr)** (`lbods_JFRci`, `lbods_JFRpgr`).  The guaranteed likelihood
  `γ` does not decrease along decision and ambiguity steps (`gammaT_decision_eq`,
  `gammaT_ambiguity_eq`), and variant 1's path sum adds its increments at the group's nodes.
  Without a chance step between the group's first and last node the increments telescope:
  from the first node on the sum is at most `1 − γ(first node)` (`Rb_lbods_le_one_sub`), so at most
  `1` (`Rb_lbods_le_one_of_noChanceAfterG`).  Under (JFRpgr)'s hypothesis `chanceLate` no chance node
  lies above a node of the group at all.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type}

section flips
variable (ag : OwnerMap S I) (ε : Event O) [DecidablePred ε]

theorem GTree.certain_step {t : GTree S O K} (h : t.certain ε = true) (s : Step t) :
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

theorem flips_eq_false_of_certain (G : Group I) :
    ∀ {t : GTree S O K} (q : Path t), t.certain ε = true → flips ag G ε q = false
  | _, .here, _ => rfl
  | _, .cons s q, h => by
      simp only [flips, h, Bool.not_true, Bool.and_false, Bool.false_or]
      exact flips_eq_false_of_certain G q (GTree.certain_step ε h s)

theorem GTree.isGdec_union (G G' : Group I) (t : GTree S O K) :
    t.isGdec ag (G ∪ G') = (t.isGdec ag G || t.isGdec ag G') := by
  cases t <;> simp [GTree.isGdec, Finset.mem_union]

theorem flips_union (G G' : Group I) :
    ∀ {t : GTree S O K} (q : Path t), flips ag (G ∪ G') ε q = (flips ag G ε q || flips ag G' ε q)
  | _, .here => rfl
  | t, .cons s q => by
      simp only [flips, GTree.isGdec_union, flips_union G G' q]
      cases t.isGdec ag G <;> cases t.isGdec ag G' <;> cases s.target.certain ε <;>
        cases t.certain ε <;> cases flips ag G ε q <;> cases flips ag G' ε q <;> rfl

theorem flips_disjoint {G G' : Group I} (hd : Disjoint G G') :
    ∀ {t : GTree S O K} (q : Path t), ¬ (flips ag G ε q = true ∧ flips ag G' ε q = true)
  | _, .here => by simp [flips]
  | t, .cons s q => by
      intro ⟨h1, h2⟩
      by_cases hc : s.target.certain ε = true
      · rw [flips, flips_eq_false_of_certain ag ε G q hc, Bool.or_false] at h1
        rw [flips, flips_eq_false_of_certain ag ε G' q hc, Bool.or_false] at h2
        simp only [Bool.and_eq_true] at h1 h2
        cases t with
        | decision y child =>
          simp only [GTree.isGdec, decide_eq_true_eq] at h1 h2
          exact Finset.disjoint_left.1 hd h1.1.1 h2.1.1
        | outcome _ => simp [GTree.isGdec] at h1
        | ambiguity _ _ => simp [GTree.isGdec] at h1
        | chance _ _ _ => simp [GTree.isGdec] at h1
      · have hf : s.target.certain ε = false := by simpa using hc
        rw [flips, hf, Bool.and_false, Bool.false_and, Bool.false_or] at h1
        rw [flips, hf, Bool.and_false, Bool.false_and, Bool.false_or] at h2
        exact flips_disjoint hd q ⟨h1, h2⟩

end flips

theorem clbodm_GA : (clbodm K).GA := by
  intro I O _ S ag T _ ε _ G G' hd p
  refine ⟨?_, by show (0 : K) = 0 + 0; norm_num⟩
  show Rb_clbodm ag (G ∪ G') ε T p = Rb_clbodm ag G ε T p + Rb_clbodm ag G' ε T p
  rw [Rb_clbodm_eq_flips, Rb_clbodm_eq_flips, Rb_clbodm_eq_flips, flips_union]
  have := flips_disjoint ag ε hd p
  cases h1 : flips ag G ε p <;> cases h2 : flips ag G' ε p <;> simp_all

theorem clbodm_GSA : (clbodm K).GSA := by
  intro I O _ S ag T _ ε _ G G' p
  refine ⟨?_, by show (0 : K) ≤ 0 + 0; norm_num⟩
  show Rb_clbodm ag (G ∪ G') ε T p ≤ Rb_clbodm ag G ε T p + Rb_clbodm ag G' ε T p
  rw [Rb_clbodm_eq_flips, Rb_clbodm_eq_flips, Rb_clbodm_eq_flips, flips_union]
  cases flips ag G ε p <;> cases flips ag G' ε p <;> norm_num

theorem clbodm_GSApgr : (clbodm K).GSApgr := RF.GSA_GSApgr _ clbodm_GSA

/-! ### (JFRci), (JFRpgr) for lbods -/

section jfr1
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

/-- variant 1's path sum, with the root term split off -/
theorem Rb_lbods_cons {t : GTree S O K} (s : Step t) (q : Path s.target) :
    Rb_lbods ag G ε t (.cons s q) =
      (if t.isGdec ag G then dgammaT ag G ε t s else 0) + Rb_lbods ag G ε s.target q := by
  unfold Rb_lbods
  rw [pathSum_cons]
  rfl

/-- no decision node of the group among the prefixes: the sum vanishes -/
theorem Rb_lbods_eq_zero_of_noGprefix {t : GTree S O K} (q : Path t)
    (h : ∀ x ∈ q.prefixes, x.1.subtree.isGdec ag G = false) : Rb_lbods ag G ε t q = 0 := by
  unfold Rb_lbods pathSum
  refine List.sum_eq_zero fun v hv => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
  simp [h x hx]

theorem mem_prefixes_cons {t : GTree S O K} (s : Step t) (q : Path s.target)
    (x : Σ z : Path s.target, Step z.subtree) (hx : x ∈ q.prefixes) :
    (⟨.cons s x.1, x.2⟩ : Σ z : Path t, Step z.subtree) ∈ (Path.cons s q).prefixes := by
  simp only [Path.prefixes, List.mem_cons, List.mem_map]
  exact Or.inr ⟨x, hx, rfl⟩

theorem here_mem_prefixes_cons {t : GTree S O K} (s : Step t) (q : Path s.target) :
    (⟨.here, s⟩ : Σ z : Path t, Step z.subtree) ∈ (Path.cons s q).prefixes := by
  simp [Path.prefixes]

theorem gammaT_le_step {t : GTree S O K} (ht : t.WF) (s : Step t) (hs : ∀ p c i, t ≠ .chance p c i) :
    gammaT ag G ε t ≤ gammaT ag G ε s.target := by
  cases s with
  | dec a =>
    rw [gammaT_decision_eq ag G ε ht]
    exact lmin_le _ (Ix.mem_elems _ a)
  | amb i =>
    rw [gammaT_ambiguity_eq ag G ε]
    exact lmin_le _ (Ix.mem_elems _ i)
  | chn i => exact absurd rfl (hs _ _ _)

/-- **the telescoping bound**: if no G-node prefix is reached through a chance step, the sum
from the root is at most `1 − γ(root)` -/
theorem Rb_lbods_le_one_sub : ∀ {t : GTree S O K} (_ : t.WF) (q : Path t),
    (∀ x ∈ q.prefixes, x.1.subtree.isGdec ag G = true → x.1.noChn = true) →
    Rb_lbods ag G ε t q ≤ 1 - gammaT ag G ε t
  | _, ht, .here, _ => by
      have := gammaT_le_one ag G ε ht
      show pathSum ag G _ _ .here ≤ _
      simp only [pathSum, Path.prefixes, List.map_nil, List.sum_nil]
      linarith
  | .decision y child, ht, .cons (.dec a) q, h => by
      rw [Rb_lbods_cons]
      have ih := Rb_lbods_le_one_sub (ht.decision a) q fun x hx hg =>
        h _ (mem_prefixes_cons (.dec a) q x hx) hg
      have hle := gammaT_le_step ag G ε ht (.dec a) (by intro _ _ _ h; cases h)
      simp only [dgammaT, Step.target] at hle ⊢
      split_ifs <;> linarith
  | .ambiguity κ child, ht, .cons (.amb i) q, h => by
      rw [Rb_lbods_cons]
      have ih := Rb_lbods_le_one_sub (ht.ambiguity i) q fun x hx hg =>
        h _ (mem_prefixes_cons (.amb i) q x hx) hg
      have hle := gammaT_le_step ag G ε ht (.amb i) (by intro _ _ _ h; cases h)
      simp only [GTree.isGdec, Bool.false_eq_true, ↓reduceIte, zero_add, Step.target] at hle ⊢
      linarith
  | .chance κ p child, ht, .cons (.chn i) q, h => by
      rw [Rb_lbods_cons]
      have h0 : Rb_lbods ag G ε (child i) q = 0 := by
        refine Rb_lbods_eq_zero_of_noGprefix ag G ε q fun x hx => ?_
        by_contra hg
        have := h _ (mem_prefixes_cons (.chn i) q x hx) (by simpa using hg)
        simp [Path.noChn] at this
      simp only [GTree.isGdec, Bool.false_eq_true, ↓reduceIte, zero_add, Step.target]
      rw [h0]
      have := gammaT_le_one ag G ε ht
      linarith

/-- the bound `1` under (JFRci)'s path condition -/
theorem Rb_lbods_le_one_of_noChanceAfterG : ∀ {t : GTree S O K} (_ : t.WF) (q : Path t),
    (∀ x ∈ q.prefixes, x.1.subtree.isGdec ag G = true → x.1.noChanceAfterG ag G = true) →
    Rb_lbods ag G ε t q ≤ 1
  | _, _, .here, _ => by
      show pathSum ag G _ _ .here ≤ _
      simp [pathSum, Path.prefixes]
  | .decision y child, ht, .cons (.dec a) q, h => by
      rw [Rb_lbods_cons]
      by_cases hy : ag y ∈ G
      · have hA := Rb_lbods_le_one_sub ag G ε (ht.decision a) q fun x hx hg => by
          have := h _ (mem_prefixes_cons (.dec a) q x hx) hg
          simp only [Path.noChanceAfterG, hy, ↓reduceIte] at this
          exact this
        have h0 := gammaT_nonneg ag G ε ht
        have hle := gammaT_le_one ag G ε (ht.decision a)
        simp only [GTree.isGdec, hy, decide_true, ↓reduceIte, dgammaT, Step.target]
        linarith
      · have ih := Rb_lbods_le_one_of_noChanceAfterG (ht.decision a) q fun x hx hg => by
          have := h _ (mem_prefixes_cons (.dec a) q x hx) hg
          simp only [Path.noChanceAfterG, hy, ↓reduceIte] at this
          exact this
        simp only [GTree.isGdec, hy, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
        exact ih
  | .ambiguity κ child, ht, .cons (.amb i) q, h => by
      rw [Rb_lbods_cons]
      simp only [GTree.isGdec, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact Rb_lbods_le_one_of_noChanceAfterG (ht.ambiguity i) q fun x hx hg => by
        have := h _ (mem_prefixes_cons (.amb i) q x hx) hg
        simp only [Path.noChanceAfterG] at this
        exact this
  | .chance κ p child, ht, .cons (.chn i) q, h => by
      rw [Rb_lbods_cons]
      simp only [GTree.isGdec, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact Rb_lbods_le_one_of_noChanceAfterG (ht.chance.2.2 i) q fun x hx hg => by
        have := h _ (mem_prefixes_cons (.chn i) q x hx) hg
        simp only [Path.noChanceAfterG] at this
        exact this

/-- under `chanceLate`, no node of the group is reached through a chance step -/
theorem noChn_of_chanceLate : ∀ {t : GTree S O K} (_ : t.chanceLate ag G = true) (q : Path t),
    ∀ x ∈ q.prefixes, x.1.subtree.isGdec ag G = true → x.1.noChn = true
  | _, _, .here, x, hx, _ => by simp [Path.prefixes] at hx
  | .decision y child, h, .cons (.dec a) q, x, hx, hg => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨z, hz, rfl⟩
      · rfl
      · have hc : (child a).chanceLate ag G = true := by
          simp only [GTree.chanceLate, List.all_eq_true] at h
          exact h a (Ix.mem_elems _ a)
        exact noChn_of_chanceLate hc q z hz hg
  | .ambiguity κ child, h, .cons (.amb i) q, x, hx, hg => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨z, hz, rfl⟩
      · rfl
      · have hc : (child i).chanceLate ag G = true := by
          simp only [GTree.chanceLate, List.all_eq_true] at h
          exact h i (Ix.mem_elems _ i)
        exact noChn_of_chanceLate hc q z hz hg
  | .chance κ p child, h, .cons (.chn i) q, x, hx, hg => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨z, hz, rfl⟩
      · simp [GTree.isGdec] at hg
      · exfalso
        have hno : ∀ w ∈ (child i).decLabels, ag w ∉ G := by
          simp only [GTree.chanceLate, List.all_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not] at h
          exact h i (Ix.mem_elems _ i)
        have := isGdec_false_of_noG (t := child i) ag G hno z.1
        simp only [Path.subtree_cons] at hg
        exact absurd (hg.symm.trans this) (by decide)

end jfr1

theorem lbods_JFRci : (lbods K).JFRci := fun _ ag _ hT ε _ G _ q _ h3 =>
  Rb_lbods_le_one_of_noChanceAfterG ag G ε hT q h3

theorem lbods_JFRpgr : (lbods K).JFRpgr := fun _ ag _ hT ε _ G _ hc q _ =>
  (Rb_lbods_le_one_sub ag G ε hT q (noChn_of_chanceLate ag G hc q)).trans
    (by have := gammaT_nonneg ag G ε hT; linarith)

/-! ### (GSA) for odquws

Both parts follow from a pointwise comparison of profiles (`like_eq_of_combine`).  Backward:
at a node of `G`, the union's shortfall in a scenario `τ` is at most `G`'s shortfall in the
scenario where the members of `G'` play their part of the union's best plan
(`rhoDec_union_le`); the path sum of the union counts each node once, the right-hand side at
least once.  Forward: the union's range of likelihoods splits into a range of `G` (with `G'`
fixed at its part of the maximising plan) and a range of `G'` (with `G` fixed at its part of
the minimising plan) (`influence_union_le`). -/

section gsa3
variable (ag : OwnerMap S I) (ε : Event O) [DecidablePred ε]

theorem like_eq_of_combine {G H : Group I} {ρ1 τ1 ρ2 τ2 : Profile S}
    (h : combine ag G ρ1 τ1 = combine ag H ρ2 τ2) (t : GTree S O K) (r : Res t) :
    like ag G ε ρ1 τ1 t r = like ag H ε ρ2 τ2 t r := by
  rw [like_combine, like_combine ag H, like_empty_group ag ε ρ1 ρ2, h]

/-- the union's shortfall is at most `G`'s in a suitable scenario -/
theorem shortfall_union_le (G G' : Group I) {y : S.Y} (hy : ag y ∈ G) (a : S.Act y)
    (τ : Profile S) (t : GTree S O K) (r : Res t) : ∃ τ' : Profile S,
    (pmin fun σ => like ag (G ∪ G') ε (Function.update σ y a) τ t r) -
        (pmin fun σ => like ag (G ∪ G') ε σ τ t r) ≤
      (pmin fun σ => like ag G ε (Function.update σ y a) τ' t r) -
        (pmin fun σ => like ag G ε σ τ' t r) := by
  obtain ⟨σs, hσs⟩ := exists_pmin_eq fun σ => like ag (G ∪ G') ε σ τ t r
  refine ⟨combine ag G' σs τ, ?_⟩
  have hA : (pmin fun σ => like ag (G ∪ G') ε (Function.update σ y a) τ t r) ≤
      pmin fun σ => like ag G ε (Function.update σ y a) (combine ag G' σs τ) t r := by
    refine le_pmin fun σ => ?_
    let ρ : Profile S := combine ag G (Function.update σ y a) σs
    have hρ : Function.update ρ y a = ρ := by
      have : ρ y = a := by simp [ρ, combine, hy]
      rw [← this, Function.update_eq_self]
    refine (pmin_le _ ρ).trans (le_of_eq ?_)
    rw [hρ]
    refine like_eq_of_combine ag ε ?_ t r
    funext z
    simp only [ρ, combine, Finset.mem_union]
    by_cases h1 : ag z ∈ G <;> by_cases h2 : ag z ∈ G' <;> simp [h1, h2]
  have hB : (pmin fun σ => like ag G ε σ (combine ag G' σs τ) t r) ≤
      pmin fun σ => like ag (G ∪ G') ε σ τ t r := by
    refine (pmin_le _ σs).trans (le_of_eq ?_)
    rw [hσs]
    refine like_eq_of_combine ag ε ?_ t r
    funext z
    simp only [combine, Finset.mem_union]
    by_cases h1 : ag z ∈ G <;> by_cases h2 : ag z ∈ G' <;> simp [h1, h2]
  linarith

theorem rhoDec_union_le (G G' : Group I) {T : GTree S O K} (p : Path T) {y : S.Y} (hy : ag y ∈ G)
    (a : S.Act y) :
    rhoDec ownerInfo ag (G ∪ G') ε T p y a ≤ rhoDec ownerInfo ag G ε T p y a := by
  unfold rhoDec
  refine pmax_le fun τ => rmax_le fun r => ?_
  unfold cmax
  have hmem := (ownerInfo : InfoModel I S O K).self_mem T ag (G ∪ G') p
  refine lmax_le _ (List.ne_nil_of_mem hmem) fun q hq => ?_
  obtain ⟨τ', h⟩ := shortfall_union_le ag ε G G' hy a τ q.subtree (r.restrict q)
  refine h.trans ?_
  refine le_trans ?_ (le_pmax _ τ')
  refine le_trans ?_ (le_rmax _ r)
  exact le_lmax (fun q => (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ' T r q) -
    pmin fun σ => likeAt ag G ε σ τ' T r q) (l := (ownerInfo : InfoModel I S O K).cls T ag G p) hq

theorem rho_union_le (G G' : Group I) {T : GTree S O K} (p : Path T)
    (hG : p.subtree.isGdec ag G = true) (s : Step p.subtree) :
    rho ownerInfo ag (G ∪ G') ε T p s ≤ rho ownerInfo ag G ε T p s := by
  unfold rho
  split
  · next y a h =>
    have hl := Step.label_of_actAt s h
    have hy : ag y ∈ G := by
      revert hG hl
      cases p.subtree <;> simp [GTree.isGdec, GTree.label?]
      rintro h1 rfl; exact h1
    exact rhoDec_union_le ag ε G G' p hy a
  · exact le_rfl

theorem Rb_odquws_GSA (G G' : Group I) {T : GTree S O K} (p : Path T) :
    Rb_odquws ownerInfo ag (G ∪ G') ε T p ≤ Rb_odquws ownerInfo ag G ε T p + Rb_odquws ownerInfo ag G' ε T p := by
  unfold Rb_odquws pathSum
  rw [← List.sum_map_add]
  refine List.sum_le_sum fun x _ => ?_
  rw [GTree.isGdec_union]
  have n1 := rho_nonneg ownerInfo ag G ε (T := T) x.1 x.2
  have n2 := rho_nonneg ownerInfo ag G' ε (T := T) x.1 x.2
  cases h1 : x.1.subtree.isGdec ag G <;> cases h2 : x.1.subtree.isGdec ag G' <;>
    simp only [Bool.or_true, Bool.or_false, ↓reduceIte, Bool.false_eq_true]
  · simp
  · rw [Finset.union_comm]
    simpa using rho_union_le ag ε G' G x.1 h2 x.2
  · simpa using rho_union_le ag ε G G' x.1 h1 x.2
  · linarith [rho_union_le ag ε G G' x.1 h1 x.2]

theorem range_union_le (G G' : Group I) (τ : Profile S) (t : GTree S O K) (r : Res t) :
    ∃ τ1 τ2 : Profile S,
    (pmax fun σ => like ag (G ∪ G') ε σ τ t r) - (pmin fun σ => like ag (G ∪ G') ε σ τ t r) ≤
      ((pmax fun σ => like ag G ε σ τ1 t r) - (pmin fun σ => like ag G ε σ τ1 t r)) +
        ((pmax fun σ => like ag G' ε σ τ2 t r) - (pmin fun σ => like ag G' ε σ τ2 t r)) := by
  obtain ⟨σM, hM⟩ := exists_pmax_eq fun σ => like ag (G ∪ G') ε σ τ t r
  obtain ⟨σm, hm⟩ := exists_pmin_eq fun σ => like ag (G ∪ G') ε σ τ t r
  let mix : Profile S := combine ag G σm σM
  refine ⟨combine ag G' σM τ, combine ag G σm τ, ?_⟩
  have e1 : like ag (G ∪ G') ε σM τ t r = like ag G ε σM (combine ag G' σM τ) t r := by
    refine like_eq_of_combine ag ε ?_ t r
    funext z; simp only [combine, Finset.mem_union]
    by_cases h1 : ag z ∈ G <;> by_cases h2 : ag z ∈ G' <;> simp [h1, h2]
  have e2 : like ag (G ∪ G') ε mix τ t r = like ag G ε σm (combine ag G' σM τ) t r := by
    refine like_eq_of_combine ag ε ?_ t r
    funext z; simp only [mix, combine, Finset.mem_union]
    by_cases h1 : ag z ∈ G <;> by_cases h2 : ag z ∈ G' <;> simp [h1, h2]
  have e3 : like ag (G ∪ G') ε mix τ t r = like ag G' ε mix (combine ag G σm τ) t r := by
    refine like_eq_of_combine ag ε ?_ t r
    funext z; simp only [mix, combine, Finset.mem_union]
    by_cases h1 : ag z ∈ G <;> by_cases h2 : ag z ∈ G' <;> simp [h1, h2]
  have e4 : like ag (G ∪ G') ε σm τ t r = like ag G' ε σm (combine ag G σm τ) t r := by
    refine like_eq_of_combine ag ε ?_ t r
    funext z; simp only [combine, Finset.mem_union]
    by_cases h1 : ag z ∈ G <;> by_cases h2 : ag z ∈ G' <;> simp [h1, h2]
  have b1 := le_pmax (fun σ => like ag G ε σ (combine ag G' σM τ) t r) σM
  have b2 := pmin_le (fun σ => like ag G ε σ (combine ag G' σM τ) t r) σm
  have b3 := le_pmax (fun σ => like ag G' ε σ (combine ag G σm τ) t r) mix
  have b4 := pmin_le (fun σ => like ag G' ε σ (combine ag G σm τ) t r) σm
  rw [hM, hm]
  linarith

theorem influence_union_le (G G' : Group I) {T : GTree S O K} (p : Path T) :
    influence ownerInfo ag (G ∪ G') ε T p ≤
      influence ownerInfo ag G ε T p + influence ownerInfo ag G' ε T p := by
  unfold influence
  refine pmax_le fun τ => rmax_le fun r => ?_
  unfold cmax
  have hmem := (ownerInfo : InfoModel I S O K).self_mem T ag (G ∪ G') p
  refine lmax_le _ (List.ne_nil_of_mem hmem) fun q hq => ?_
  obtain ⟨τ1, τ2, h⟩ := range_union_le ag ε G G' τ q.subtree (r.restrict q)
  refine h.trans (add_le_add ?_ ?_)
  · refine le_trans ?_ (le_pmax _ τ1)
    refine le_trans ?_ (le_rmax _ r)
    exact le_lmax (fun q => (pmax fun σ => likeAt ag G ε σ τ1 T r q) -
      pmin fun σ => likeAt ag G ε σ τ1 T r q) (l := (ownerInfo : InfoModel I S O K).cls T ag G p) hq
  · refine le_trans ?_ (le_pmax _ τ2)
    refine le_trans ?_ (le_rmax _ r)
    exact le_lmax (fun q => (pmax fun σ => likeAt ag G' ε σ τ2 T r q) -
      pmin fun σ => likeAt ag G' ε σ τ2 T r q) (l := (ownerInfo : InfoModel I S O K).cls T ag G' p) hq

end gsa3

/-- **odquws has (GSA)** (the prototype's p✗ came from its convention `R_f = 0` at nodes of
non-members; Lean's influence is defined at every node) -/
theorem odquws_GSA : (odquws (ownerInfos K)).GSA := fun _ ag _ _ ε _ G G' p =>
  ⟨Rb_odquws_GSA ag ε G G' p, influence_union_le ag ε G G' p⟩

theorem odquws_GSApgr : (odquws (ownerInfos K)).GSApgr := RF.GSA_GSApgr _ odquws_GSA

end Responsibility

import Responsibility.Results.OrbitB_Base
import Responsibility.Results.RecallJFR

/-!
# Variant 6 is bounded by the number of blocks of the group (agent B, round 4)

If every label of the group with at least two actions occurs at most once in the tree
(`OrbitB.CIm`), variant 6's backward responsibility is at most the number of blocks of the group
along the worst path (`GTree.blk`, `Results/OrbitB_Base.lean`): in a scenario the terms of the
decisions of the group telescope inside a block, between two chance nodes with at least two
successors, to at most `1` (the argument of `Results/RecallJFR.lean`, extended to several blocks
and to decision nodes, ambiguity nodes and chance nodes with a single successor, which do not end a
block).  Forward responsibility of variant 6 is at most `1` on every well-formed tree.

* `OrbitB.Rb_odrsuw_le_blk`: `Rb_odrsuw ≤ blk` under `CIm` (well-formed trees);
* `OrbitB.Rf_odrsuw_le_one`: `Rf_odrsuw ≤ 1` (well-formed trees).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace OrbitB

variable {S : Sig} {O : Type} {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I)
  (ε : Event O) [DecidablePred ε]

/-- complete information for the labels of the group with at least two actions -/
def CIm (T : GTree S O K) : Prop :=
  ∀ y, ag y ∈ G → 2 ≤ (S.act y).elems.length → T.countLabel y ≤ 1

/-! ### Forward responsibility is at most one -/

theorem riskZ_odrsuw_le_one (IM : InfoModel I S O K) {T : GTree S O K} (hT : T.WF) (τ : Profile S)
    (r : Res T) (p : Path T) (s : Step p.subtree) : riskZ_odrsuw IM ag G ε T τ r p s ≤ 1 := by
  unfold riskZ_odrsuw
  split
  · refine lmax_prop _ (· ≤ 1) zero_le_one fun q _ => ?_
    refine (sub_le_sub_right (pmin_le _ S.defaultProfile) _).trans ?_
    refine (sub_le_sub_left (le_pmin fun σ => likeAt_nonneg ag G ε σ τ hT r q) _).trans ?_
    rw [sub_zero]
    exact likeAt_le_one ag G ε _ τ hT r q
  · exact zero_le_one

theorem Rf_odrsuw_le_one (IM : InfoModel I S O K) {T : GTree S O K} (hT : T.WF) (p : Path T) :
    Rf_odrsuw IM ag G ε T p ≤ 1 :=
  lmax_prop _ (· ≤ 1) zero_le_one fun s _ =>
    pmax_prop _ (· ≤ 1) fun τ => rmax_prop _ (· ≤ 1) fun r => riskZ_odrsuw_le_one ag G ε IM hT τ r p s

/-! ### The telescoping terms -/

section tel
variable (τ : Profile S)

/-- the telescoping term of a step at a position: the increase of the least attainable likelihood
if the position is reachable in the scenario, `0` otherwise -/
def tel {t : GTree S O K} (r : Res t) (x : Path t) (s : Step x.subtree) : K :=
  if Path.reachable ag G τ r x then wAt ag G ε τ r (x.snoc s) - wAt ag G ε τ r x else 0

theorem lmax_eq_zero_of {α : Type} (f : α → K) {l : List α} (h : ∀ a ∈ l, f a = 0) :
    lmax f l = 0 := by
  rcases eq_or_ne l [] with rfl | hl
  · rfl
  · refine le_antisymm (lmax_le f hl fun a ha => (h a ha).le) ?_
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l hl
    exact (h a ha).symm.le.trans (le_lmax f ha)

/-- under `CIm`, the per-scenario term of variant 6 at a decision of the group is the telescoping
term -/
theorem riskZ_odrsuw_eq_tel {T : GTree S O K} (hT : T.WF) (hci : CIm ag G T) (r : Res T) (x : Path T)
    (s : Step x.subtree) (hg : x.subtree.isGdec ag G = true) :
    riskZ_odrsuw ownerInfo ag G ε T τ r x s = tel ag G ε τ r x s := by
  obtain ⟨y, child, hxy, hyG⟩ := (GTree.isGdec_eq_true_iff ag G _).1 hg
  have hlab : x.subtree.label? = some y := by rw [hxy]; rfl
  obtain ⟨⟨y', a⟩, hsa⟩ : ∃ ya, s.actAt = some ya := by
    cases hact : s.actAt with
    | none =>
      have := Step.isDec_of_isGdec hg s
      rw [(Step.actAt_eq_none_iff s).1 hact] at this; cases this
    | some ya => exact ⟨ya, rfl⟩
  have hy' : y' = y := by
    have := Step.label_of_actAt s hsa
    rw [hlab] at this
    exact (Option.some.inj this).symm
  subst hy'
  rw [riskZ_odrsuw_eq_bTerm ag G ε τ r x s hsa]
  unfold bTerm tel
  by_cases hm : 2 ≤ (S.act y').elems.length
  · have hU : UniqM (fun z => ag z ∈ G ∧ 2 ≤ (S.act z).elems.length) T :=
      UniqM.of_countLabel fun z hz => hci z hz.1 hz.2
    by_cases hxr : Path.reachable ag G τ r x = true
    · rw [if_pos hxr, lmax_eq_of_all_eq _ (List.mem_filter.2 ⟨(mem_positionsWithLabel y' x).2 hlab,
        hxr⟩) fun b hb => hU y' ⟨hyG, hm⟩ b x ((mem_positionsWithLabel y' b).1
          (List.mem_filter.1 hb).1) hlab]
      unfold fRisk
      rw [pmin_likeAt_update_eq_snoc ag G ε τ hT r x s hsa hyG]
    · rw [if_neg hxr]
      have hnil : ((positionsWithLabel y' T).filter fun q => Path.reachable ag G τ r q) = [] := by
        refine List.eq_nil_iff_forall_not_mem.2 fun b hb => ?_
        have hbx := hU y' ⟨hyG, hm⟩ b x ((mem_positionsWithLabel y' b).1
          (List.mem_filter.1 hb).1) hlab
        subst hbx
        exact hxr (by simpa using (List.mem_filter.1 hb).2)
      rw [hnil]; rfl
  · have hsub : ∀ b c : S.Act y', b = c := Ix.subsingleton_of_length_le_one (by omega)
    have hupd : ∀ σ : Profile S, Function.update σ y' a = σ := fun σ =>
      Function.update_eq_self_iff.2 (hsub _ _)
    have h0 : lmax (fRisk ag G ε τ r y' a)
        ((positionsWithLabel y' T).filter fun q => Path.reachable ag G τ r q) = 0 :=
      lmax_eq_zero_of _ fun q _ => by unfold fRisk wAt; simp only [hupd, sub_self]
    rw [h0]
    split_ifs
    · have := pmin_likeAt_update_eq_snoc ag G ε τ hT r x s hsa hyG
      simp only [hupd] at this
      rw [← this]; unfold wAt; ring
    · rfl

theorem pathSum_eq_zero_of {T : GTree S O K} {Δ : (q : Path T) → Step q.subtree → K}
    (h : ∀ x s, Δ x s = 0) (p : Path T) : pathSum ag G T Δ p = 0 := by
  unfold pathSum; simp [h]

theorem pathSum_tel_cons {t : GTree S O K} (r : Res t) (s : Step t) (z : Path s.target) :
    pathSum ag G t (tel ag G ε τ r) (.cons s z) =
      (if t.isGdec ag G then tel ag G ε τ r .here s else 0) +
        (if Path.reachable ag G τ r (.cons s .here) then
          pathSum ag G s.target (tel ag G ε τ (r.step s)) z else 0) := by
  rw [pathSum_cons]
  congr 1
  split_ifs with h
  · congr 1
    funext x s'
    unfold tel
    rw [Path.reachable_cons_iff, h, Bool.true_and,
      show (Path.cons s x).snoc s' = Path.cons s (x.snoc s') from rfl, wAt_cons, wAt_cons]
  · refine pathSum_eq_zero_of ag G (fun x s' => ?_) z
    unfold tel
    rw [Path.reachable_cons_iff]
    simp [h]

theorem blk_dec_ge {y : S.Y} {child : S.Act y → GTree S O K} (o : Bool) (a : S.Act y) :
    (if gnode ag G y && !o then 1 else 0) + (child a).blk ag G (o || gnode ag G y) ≤
      (GTree.decision y child).blk ag G o := by
  simp only [GTree.blk]
  exact Nat.add_le_add_left (le_natMax (List.mem_map_of_mem
    (f := fun a => (child a).blk ag G (o || gnode ag G y)) (Ix.mem_elems _ a))) _

theorem blk_amb_ge {ι : Ix} {child : ι.T → GTree S O K} (o : Bool) (j : ι.T) :
    (child j).blk ag G o ≤ (GTree.ambiguity ι child).blk ag G o := by
  simp only [GTree.blk]
  exact le_natMax (List.mem_map_of_mem (f := fun i => (child i).blk ag G o) (Ix.mem_elems _ j))

theorem blk_chn_ge {ι : Ix} {p : ι.T → K} {child : ι.T → GTree S O K} (o : Bool) (j : ι.T) :
    (child j).blk ag G (if 2 ≤ ι.elems.length then false else o) ≤
      (GTree.chance ι p child).blk ag G o := by
  simp only [GTree.blk]
  exact le_natMax (List.mem_map_of_mem
    (f := fun i => (child i).blk ag G (if 2 ≤ ι.elems.length then false else o)) (Ix.mem_elems _ j))

theorem tel_rhs_nonneg {t : GTree S O K} (ht : t.WF) (r : Res t) (o : Bool) :
    0 ≤ ((t.blk ag G o : ℕ) : K) + (if o then 1 - wAt ag G ε τ r .here else 0) := by
  have := wAt_le_one ag G ε τ ht r .here
  have h0 : (0 : K) ≤ ((t.blk ag G o : ℕ) : K) := Nat.cast_nonneg _
  split_ifs <;> linarith

/-- **the block bound** in a scenario: the telescoping terms along a path add up to at most the
number of blocks below the root, plus `1 − w` if the current block has already been counted -/
theorem tel_le : ∀ {t : GTree S O K}, t.WF → ∀ (r : Res t) (z : Path t) (o : Bool),
    pathSum ag G t (tel ag G ε τ r) z ≤
      ((t.blk ag G o : ℕ) : K) + (if o then 1 - wAt ag G ε τ r .here else 0)
  | t, ht, r, .here, o => by
      have h1 : pathSum ag G t (tel ag G ε τ r) .here = 0 := by simp [pathSum, Path.prefixes]
      rw [h1]
      exact tel_rhs_nonneg ag G ε τ ht r o
  | .decision y child, ht, r, .cons (.dec a) z, o => by
      rw [pathSum_tel_cons]
      have hca := ht.decision a
      have htel : tel ag G ε τ r .here (.dec a) = wAt ag G ε τ (r a) .here - wAt ag G ε τ r .here := by
        unfold tel; simp only [Path.reachable, ↓reduceIte]; rfl
      have hwc := wAt_le_one ag G ε τ hca (r a) .here
      have hwc0 := wAt_nonneg ag G ε τ hca (r a) .here
      have hwt := wAt_le_one ag G ε τ ht r .here
      have hwt0 := wAt_nonneg ag G ε τ ht r .here
      have hb := blk_dec_ge ag G (child := child) o a
      have hbq : ((if gnode ag G y && !o then 1 else 0 : ℕ) : K) +
          (((child a).blk ag G (o || gnode ag G y) : ℕ) : K) ≤
            (((GTree.decision y child).blk ag G o : ℕ) : K) := by exact_mod_cast hb
      have ih := tel_le hca (r a) z (o || gnode ag G y)
      by_cases hyG : ag y ∈ G
      · have hgd : (GTree.decision y child).isGdec ag G = true := by simp [GTree.isGdec, hyG]
        have hre : Path.reachable ag G τ r (.cons (.dec a) .here) = true := by
          simp [Path.reachable, hyG]
        rw [if_pos hgd, htel, if_pos hre]
        change _ + pathSum ag G (child a) (tel ag G ε τ (r a)) z ≤ _
        cases hg : gnode ag G y
        · -- a single action: the step changes nothing
          have hlen : ¬ 2 ≤ (S.act y).elems.length := by
            simpa [gnode, hyG] using hg
          have hsub : ∀ b c : S.Act y, b = c := Ix.subsingleton_of_length_le_one (by omega)
          have hupd : ∀ σ : Profile S, Function.update σ y a = σ := fun σ =>
            Function.update_eq_self_iff.2 (hsub _ _)
          have heq := pmin_like_update_eq_step ag G ε τ ht r (.dec a) (y := y) (a := a) rfl hyG
          simp only [hupd] at heq
          have hw : wAt ag G ε τ (r a) .here = wAt ag G ε τ r .here := by
            rw [wAt_here, wAt_here]; exact heq.symm
          rw [hg] at ih hbq
          simp only [Bool.or_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            Nat.cast_zero, zero_add] at ih hbq
          rw [hw] at ih ⊢
          cases o <;> simp only [↓reduceIte, Bool.false_eq_true] at ih ⊢ <;> linarith
        · rw [hg] at ih hbq
          cases o <;> simp only [Bool.or_true, Bool.true_or, Bool.false_or, Bool.or_false, Bool.or_self, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.and_self, ↓reduceIte, Bool.false_eq_true, Nat.cast_one, Nat.cast_zero, zero_add] at ih hbq ⊢ <;> linarith
      · have hgd : (GTree.decision y child).isGdec ag G = false := by simp [GTree.isGdec, hyG]
        have hg : gnode ag G y = false := by simp [gnode, hyG]
        rw [if_neg (by simp [hgd]), zero_add]
        rw [hg] at ih hbq
        simp only [Bool.or_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          Nat.cast_zero, zero_add] at ih hbq
        by_cases hre : Path.reachable ag G τ r (.cons (.dec a) .here) = true
        · rw [if_pos hre]
          change pathSum ag G (child a) (tel ag G ε τ (r a)) z ≤ _
          have hw : wAt ag G ε τ (r a) .here = wAt ag G ε τ r .here := by
            rw [wAt_here, wAt_here]
            exact pmin_congr fun σ =>
              (like_eq_step_of_reach ag G ε τ r (.dec a) hgd rfl hre σ).symm
          rw [hw] at ih
          cases o <;> simp only [↓reduceIte, Bool.false_eq_true] at ih ⊢ <;> linarith
        · rw [if_neg hre]; exact tel_rhs_nonneg ag G ε τ ht r o
  | .ambiguity ι child, ht, r, .cons (.amb j) z, o => by
      rw [pathSum_tel_cons]
      obtain ⟨i, r⟩ := r
      have hgd : (GTree.ambiguity ι child).isGdec ag G = false := rfl
      rw [if_neg (by simp [hgd]), zero_add]
      by_cases hre : Path.reachable ag G τ (t := GTree.ambiguity ι child) (i, r)
          (.cons (.amb j) .here) = true
      · rw [if_pos hre]
        have hij : i = j := by simpa [Path.reachable] using hre
        subst hij
        have hca := ht.ambiguity i
        have ih := tel_le hca (r i) z o
        have hb : (((child i).blk ag G o : ℕ) : K) ≤ (((GTree.ambiguity ι child).blk ag G o : ℕ) : K) := by
          exact_mod_cast blk_amb_ge ag G o i
        change pathSum ag G (child i) (tel ag G ε τ (r i)) z ≤ _
        have hw : wAt ag G ε τ (r i) .here =
            wAt ag G ε τ (t := GTree.ambiguity ι child) (i, r) .here := rfl
        rw [hw] at ih
        cases o <;> simp only [↓reduceIte, Bool.false_eq_true] at ih ⊢ <;> linarith
      · rw [if_neg hre]; exact tel_rhs_nonneg ag G ε τ ht _ o
  | .chance ι p child, ht, r, .cons (.chn j) z, o => by
      rw [pathSum_tel_cons]
      have hgd : (GTree.chance ι p child).isGdec ag G = false := rfl
      rw [if_neg (by simp [hgd]), zero_add]
      by_cases hre : Path.reachable ag G τ r (.cons (.chn j) .here) = true
      · rw [if_pos hre]
        have hca := (GTree.WF.chance ht).2.2 j
        have hb := blk_chn_ge ag G (p := p) (child := child) o j
        change pathSum ag G (child j) (tel ag G ε τ (r j)) z ≤ _
        by_cases hm : 2 ≤ ι.elems.length
        · rw [if_pos hm] at hb
          have ih := tel_le hca (r j) z false
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at ih
          have hbq : (((child j).blk ag G false : ℕ) : K) ≤
              (((GTree.chance ι p child).blk ag G o : ℕ) : K) := by exact_mod_cast hb
          have := tel_rhs_nonneg ag G ε τ ht r o
          have h0 : (0 : K) ≤ (if o then 1 - wAt ag G ε τ r .here else 0) := by
            have := wAt_le_one ag G ε τ ht r .here
            split_ifs <;> linarith
          linarith
        · rw [if_neg hm] at hb
          have ih := tel_le hca (r j) z o
          have hbq : (((child j).blk ag G o : ℕ) : K) ≤
              (((GTree.chance ι p child).blk ag G o : ℕ) : K) := by exact_mod_cast hb
          have hel : ι.elems = [j] := Ix.elems_eq_singleton_of_le_one (by omega) j
          have hp1 : p j = 1 := by
            have := (GTree.WF.chance ht).2.1
            rw [hel] at this; simpa using this
          have hw : wAt ag G ε τ (r j) .here = wAt ag G ε τ r .here := by
            rw [wAt_here, wAt_here]
            refine pmin_congr fun σ => ?_
            show _ = (ι.elems.map fun i => p i * like ag G ε σ τ (child i) (r i)).sum
            rw [hel]; simp [hp1]
          rw [hw] at ih
          cases o <;> simp only [↓reduceIte, Bool.false_eq_true] at ih ⊢ <;> linarith
      · rw [if_neg hre]; exact tel_rhs_nonneg ag G ε τ ht r o

end tel

/-! ### The bound -/

/-- **variant 6 is bounded by the number of blocks** when the labels of the group with at least
two actions occur at most once -/
theorem Rb_odrsuw_le_blk {T : GTree S O K} (hT : T.WF) (hci : CIm ag G T) (p : Path T) :
    Rb_odrsuw ownerInfo ag G ε T p ≤ T.blk ag G false := by
  refine pmax_le fun τ => rmax_le fun r => ?_
  rw [pathSum_congr_prefixes ag G p (Δ' := tel ag G ε τ r) fun x _ hg =>
    riskZ_odrsuw_eq_tel ag G ε τ hT hci r x.1 x.2 hg]
  simpa using tel_le ag G ε τ hT r p false

end OrbitB

end Responsibility

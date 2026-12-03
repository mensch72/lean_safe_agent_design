import Responsibility.Results.ClaimsHookQ

/-!
# The hook tree for general `q`: the pair `{i, k}` and the eodpsuw.t forms

* `odrsuw_t_ik_v6_q`, `eodpsuw_t_ik_v6_q` (H13): `{i, k}` at `v6` gets exactly `q` for every
  `q ∈ [0, 1]` (board); `odrsuw_t_ikN_v6_q`, `eodpsuw_t_ikN_v6_q` without the board.  The upper bound is
  proved from the definition for every fictitious group of the atom closure (`riskZ_odrsuw_le_of`):
  the engineer's step costs at most the likelihood `q · ℓ(J) ≤ q` of the harm after *weak*,
  `k`'s report costs nothing, `j`'s step is not the group's.
* the eodpsuw.t forms of `ClaimsHookQ.lean` (by `eodpsuw_t_eq_odrsuw_t_of_noChanceSplit`): `eodpsuw_t_k_q`,
  `eodpsuw_t_j_v3_q`, `eodpsuw_t_jN_v45_q`, `eodpsuw_t_j_noAvoid`, `eodpsuw_t_B_zero_one`, `eodpsuw_t_N_zero_one`,
  `eodpsuw_t_j_unavoidable`.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

section bound
variable {S : Sig} {O : Type} {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I)
  (ε : Event O) [DecidablePred ε]

/-- an upper bound for variant 6's per-scenario risk of a decision step: at every class member
some strategy committed to the action has likelihood at most `c` -/
theorem riskZ_odrsuw_le_of {T : GTree S O K} (hT : T.WF) (τ : Profile S) (r : Res T) (x : Path T)
    (s : Step x.subtree) {y : S.Y} {a : S.Act y} (hs : s.actAt = some ⟨y, a⟩) (c : K) (hc : 0 ≤ c)
    (H : ∀ q ∈ (ownerInfo : InfoModel I S O K).cls T ag G x, ∃ σ : Profile S,
      likeAt ag G ε (Function.update σ y a) τ T r q ≤ c) :
    riskZ_odrsuw ownerInfo ag G ε T τ r x s ≤ c := by
  unfold riskZ_odrsuw
  rw [hs]
  refine lmax_le' _ hc fun q hq => ?_
  obtain ⟨σ, hσ⟩ := H q (List.mem_filter.1 hq).1
  have h0 : 0 ≤ pmin fun σ => likeAt ag G ε σ τ T r q :=
    le_pmin fun σ => by unfold likeAt; exact like_nonneg ag G ε σ τ _ (hT.subtree q) _
  have h1 := pmin_le (fun σ => likeAt ag G ε (Function.update σ y a) τ T r q) σ
  linarith

/-- the likelihood at a decision node whose action is `b` -/
theorem like_dec (σ τ : Profile S) {y : S.Y} (child : S.Act y → GTree S O K) (r : Res (.decision y child))
    (b : S.Act y) (hb : (if ag y ∈ G then σ y else τ y) = b) :
    like ag G ε σ τ (.decision y child) r = like ag G ε σ τ (child b) (r b) := by
  subst hb; rfl

end bound

namespace Examples.Hook

/-- `k`'s node after `j` exploited -/
def pK2K (q : K) : Path (TBK q) := .cons (.dec 1) (.cons (.chn 1) (.cons (.dec 1) .here))
abbrev pK2 (q : ℚ) : Path (TB q) := pK2K q

theorem lab0_B : ∀ x : Path (TB (1/4)), x.subtree.label? = some 0 → x = .here :=
  Path.forall_of_all (by decide +kernel)
theorem lab3_B : ∀ x : Path (TB (1/4)), x.subtree.label? = some 3 → x = pK2 _ :=
  Path.forall_of_all (by decide +kernel)

/-- a label that occurs once at `q = 1/4` occurs once for every `q` -/
theorem lab_q (q : K) (y : SgB.Y) (z : {L : Type} → [Field L] → [LinearOrder L] →
      [IsStrictOrderedRing L] → (q : L) → Path (TBK q))
    (hz : ∀ q : K, (shBX (1/4) q).transport (z (1/4 : ℚ)) = z q)
    (h : ∀ x : Path (TB (1/4)), x.subtree.label? = some y → x = z _) (x : Path (TBK q))
    (hx : x.subtree.label? = some y) : x = z q := by
  obtain ⟨x0, rfl⟩ := (shBX (1/4) q).transport_surj x
  rw [(shBX (1/4) q).label_transport] at hx
  rw [h x0 hx, hz]

theorem like_C (agF : SgB.Y → Option (Fin 3)) (σ τ : Profile SgB) (q : K) (r : Res (CK q)) :
    like agF {none} ε σ τ (CK q) r = q * like agF {none} ε σ τ JK (r 1) := by
  show ((List.finRange 2).map fun i => (![1 - q, q] : Fin 2 → K) i *
    like agF {none} ε σ τ ((![.outcome 2, JK] : Fin 2 → GTree SgB (Fin 9) K) i) (r i)).sum = _
  simp [List.finRange_succ, like, ε]


theorem odrsuw_t_ik_v6_le (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    (odrsuw_t K).Rb SgB agB (TBK q) ε Gik (v6K q) ≤ q := by
  refine RF.atomClosure_Rb_le _ agB (TBK q) ε fun M hM => ?_
  have hsub := (mem_atomSets.1 hM).1
  have hM1 : (1 : SgB.Y) ∉ M := fun h => absurd (mem_labelsOf.1 (hsub h)) (by decide)
  have hT := wfTB q h0 h1
  show Rb_odrsuw ownerInfo (agFict agB M) {none} ε (TBK q) (v6K q) ≤ q
  refine pmax_le fun τ => rmax_le fun r => ?_
  unfold pathSum
  simp only [v6K, Path.prefixes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have n2 : ¬ (GTree.isGdec (agFict agB M) {none} (CK q) = true) := by simp [GTree.isGdec, CK]
  have n3 : ¬ (GTree.isGdec (agFict agB M) {none} (JK (K := K)) = true) := by
    simp [GTree.isGdec, JK, agFict, hM1]
  have t2 : (if GTree.isGdec (agFict agB M) {none} (Path.cons (Step.dec 1) Path.here : Path (TBK q)).subtree = true
      then riskZ_odrsuw ownerInfo (agFict agB M) {none} ε (TBK q) τ r (Path.cons (Step.dec 1) Path.here) (Step.chn 1)
      else 0) = 0 := if_neg n2
  have t3 : (if GTree.isGdec (agFict agB M) {none}
        (Path.cons (Step.dec 1) (Path.cons (Step.chn 1) Path.here) : Path (TBK q)).subtree = true
      then riskZ_odrsuw ownerInfo (agFict agB M) {none} ε (TBK q) τ r
        (Path.cons (Step.dec 1) (Path.cons (Step.chn 1) Path.here)) (Step.dec 1)
      else 0) = 0 := if_neg n3
  have t1 : (if GTree.isGdec (agFict agB M) {none} (Path.here : Path (TBK q)).subtree = true then
      riskZ_odrsuw ownerInfo (agFict agB M) {none} ε (TBK q) τ r Path.here (Step.dec 1) else 0) ≤ q := by
    split_ifs with hg
    · have h0M : (0 : SgB.Y) ∈ M := by
        obtain ⟨y, child, hy, hyG⟩ := (GTree.isGdec_eq_true_iff _ _ _).1 hg
        cases hy
        exact (agFict_mem_iff agB M 0).1 hyG
      refine riskZ_odrsuw_le_of _ _ ε hT τ r .here (Step.dec 1) rfl q h0 fun x hx => ⟨τ, ?_⟩
      have hxe : x = .here := by
        rcases (mem_ownerInfo_cls_iff _ _ _ x).1 hx with rfl | ⟨y, hy, hxy⟩
        · rfl
        · cases hy
          exact lab_q q 0 (fun _ => .here) (fun _ => rfl) lab0_B x hxy
      subst hxe
      show like (agFict agB M) {none} ε (Function.update τ 0 1) τ (TBK q) r ≤ q
      refine le_trans (le_of_eq (like_dec (agFict agB M) {none} ε (Function.update τ 0 1) τ
        (y := (0 : SgB.Y)) ![.outcome 1, CK q] r 1
        (by rw [if_pos ((agFict_mem_iff agB M 0).2 h0M)]; rfl))) ?_
      refine le_trans (le_of_eq (like_C _ _ _ q (r 1))) ?_
      have := like_le_one (agFict agB M) {none} ε (Function.update τ 0 1) τ JK wfJ
        (((r 1 : Res (CK q))) 1)
      nlinarith
    · exact h0
  have t4 : (if GTree.isGdec (agFict agB M) {none} (Path.cons (Step.dec 1) (Path.cons (Step.chn 1)
        (Path.cons (Step.dec 1) Path.here)) : Path (TBK q)).subtree = true then
      riskZ_odrsuw ownerInfo (agFict agB M) {none} ε (TBK q) τ r (Path.cons (Step.dec 1) (Path.cons (Step.chn 1)
        (Path.cons (Step.dec 1) Path.here))) (Step.dec 0) else 0) ≤ 0 := by
    split_ifs with hg
    · have h3M : (3 : SgB.Y) ∈ M := by
        obtain ⟨y, child, hy, hyG⟩ := (GTree.isGdec_eq_true_iff _ _ _).1 hg
        cases hy
        exact (agFict_mem_iff agB M 3).1 hyG
      refine riskZ_odrsuw_le_of _ _ ε hT τ r (pK2K q) (Step.dec 0) rfl 0 le_rfl fun x hx => ⟨τ, ?_⟩
      have hxe : x = pK2K q := by
        rcases (mem_ownerInfo_cls_iff _ _ _ x).1 hx with rfl | ⟨y, hy, hxy⟩
        · rfl
        · cases hy
          exact lab_q q 3 pK2K (fun _ => rfl) lab3_B x hxy
      subst hxe
      have hb : (if agFict agB M 3 ∈ ({none} : Finset (Option (Fin 3))) then
          Function.update τ 3 0 3 else τ 3) = (0 : SgB.Act 3) := by
        rw [if_pos ((agFict_mem_iff agB M 3).2 h3M)]; rfl
      show like (agFict agB M) {none} ε (Function.update τ 3 0) τ (GTree.decision 3 _) _ ≤ 0
      refine le_trans (le_of_eq (like_dec (agFict agB M) {none} ε _ τ _ _ 0 hb)) ?_
      show (if ε 6 then (1 : K) else 0) ≤ 0
      rw [if_neg (by decide)]
    · exact le_rfl
  linarith

/-! ### Without the board -/

def pK1NK (q : K) : Path (TNK q) := .cons (.dec 1) (.cons (.chn 1) (.cons (.dec 0) .here))
def pK2NK (q : K) : Path (TNK q) := .cons (.dec 1) (.cons (.chn 1) (.cons (.dec 1) .here))
abbrev pK1N (q : ℚ) : Path (TN q) := pK1NK q
abbrev pK2N (q : ℚ) : Path (TN q) := pK2NK q

theorem lab0_N' : ∀ x : Path (TN (1/4)), x.subtree.label? = some 0 → x = .here :=
  Path.forall_of_all (by decide +kernel)
theorem lab2_N : ∀ x : Path (TN (1/4)), x.subtree.label? = some 2 → x = pK1N _ ∨ x = pK2N _ :=
  Path.forall_of_all (by decide +kernel)

theorem lab0_N_q (q : K) (x : Path (TNK q)) (hx : x.subtree.label? = some 0) : x = .here := by
  obtain ⟨x0, rfl⟩ := (shNX (1/4) q).transport_surj x
  rw [(shNX (1/4) q).label_transport] at hx
  rw [lab0_N' x0 hx]; rfl

theorem like_CN (agF : SgN.Y → Option (Fin 3)) (σ τ : Profile SgN) (q : K) (r : Res (CNK q)) :
    like agF {none} ε σ τ (CNK q) r = q * like agF {none} ε σ τ JNK (r 1) := by
  show ((List.finRange 2).map fun i => (![1 - q, q] : Fin 2 → K) i *
    like agF {none} ε σ τ ((![.outcome 2, JNK] : Fin 2 → GTree SgN (Fin 9) K) i) (r i)).sum = _
  simp [List.finRange_succ, like, ε]

theorem odrsuw_t_ikN_v6_le (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    (odrsuw_t K).Rb SgN agN (TNK q) ε Gik (v6NK q) ≤ q := by
  refine RF.atomClosure_Rb_le _ agN (TNK q) ε fun M hM => ?_
  have hsub := (mem_atomSets.1 hM).1
  have hM1 : (1 : SgN.Y) ∉ M := fun h => absurd (mem_labelsOf.1 (hsub h)) (by decide)
  have hT := wfTN q h0 h1
  show Rb_odrsuw ownerInfo (agFict agN M) {none} ε (TNK q) (v6NK q) ≤ q
  refine pmax_le fun τ => rmax_le fun r => ?_
  unfold pathSum
  simp only [v6NK, Path.prefixes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have n2 : ¬ (GTree.isGdec (agFict agN M) {none} (CNK q) = true) := by simp [GTree.isGdec, CNK]
  have n3 : ¬ (GTree.isGdec (agFict agN M) {none} (JNK (K := K)) = true) := by
    simp [GTree.isGdec, JNK, agFict, hM1]
  have t2 : (if GTree.isGdec (agFict agN M) {none} (Path.cons (Step.dec 1) Path.here : Path (TNK q)).subtree = true
      then riskZ_odrsuw ownerInfo (agFict agN M) {none} ε (TNK q) τ r (Path.cons (Step.dec 1) Path.here) (Step.chn 1)
      else 0) = 0 := if_neg n2
  have t3 : (if GTree.isGdec (agFict agN M) {none}
        (Path.cons (Step.dec 1) (Path.cons (Step.chn 1) Path.here) : Path (TNK q)).subtree = true
      then riskZ_odrsuw ownerInfo (agFict agN M) {none} ε (TNK q) τ r
        (Path.cons (Step.dec 1) (Path.cons (Step.chn 1) Path.here)) (Step.dec 1)
      else 0) = 0 := if_neg n3
  have t1 : (if GTree.isGdec (agFict agN M) {none} (Path.here : Path (TNK q)).subtree = true then
      riskZ_odrsuw ownerInfo (agFict agN M) {none} ε (TNK q) τ r Path.here (Step.dec 1) else 0) ≤ q := by
    split_ifs with hg
    · have h0M : (0 : SgN.Y) ∈ M := by
        obtain ⟨y, child, hy, hyG⟩ := (GTree.isGdec_eq_true_iff _ _ _).1 hg
        cases hy
        exact (agFict_mem_iff agN M 0).1 hyG
      refine riskZ_odrsuw_le_of _ _ ε hT τ r .here (Step.dec 1) rfl q h0 fun x hx => ⟨τ, ?_⟩
      have hxe : x = .here := by
        rcases (mem_ownerInfo_cls_iff _ _ _ x).1 hx with rfl | ⟨y, hy, hxy⟩
        · rfl
        · cases hy
          exact lab0_N_q q x hxy
      subst hxe
      show like (agFict agN M) {none} ε (Function.update τ 0 1) τ (TNK q) r ≤ q
      refine le_trans (le_of_eq (like_dec (agFict agN M) {none} ε (Function.update τ 0 1) τ
        (y := (0 : SgN.Y)) ![.outcome 1, CNK q] r 1
        (by rw [if_pos ((agFict_mem_iff agN M 0).2 h0M)]; rfl))) ?_
      refine le_trans (le_of_eq (like_CN _ _ _ q (r 1))) ?_
      have := like_le_one (agFict agN M) {none} ε (Function.update τ 0 1) τ JNK wfJN
        (((r 1 : Res (CNK q))) 1)
      nlinarith
    · exact h0
  have t4 : (if GTree.isGdec (agFict agN M) {none} (Path.cons (Step.dec 1) (Path.cons (Step.chn 1)
        (Path.cons (Step.dec 1) Path.here)) : Path (TNK q)).subtree = true then
      riskZ_odrsuw ownerInfo (agFict agN M) {none} ε (TNK q) τ r (Path.cons (Step.dec 1) (Path.cons (Step.chn 1)
        (Path.cons (Step.dec 1) Path.here))) (Step.dec 0) else 0) ≤ 0 := by
    split_ifs with hg
    · have h2M : (2 : SgN.Y) ∈ M := by
        obtain ⟨y, child, hy, hyG⟩ := (GTree.isGdec_eq_true_iff _ _ _).1 hg
        cases hy
        exact (agFict_mem_iff agN M 2).1 hyG
      have hb : (if agFict agN M 2 ∈ ({none} : Finset (Option (Fin 3))) then
          Function.update τ 2 0 2 else τ 2) = (0 : SgN.Act 2) := by
        rw [if_pos ((agFict_mem_iff agN M 2).2 h2M)]; rfl
      refine riskZ_odrsuw_le_of _ _ ε hT τ r (pK2NK q) (Step.dec 0) rfl 0 le_rfl fun x hx => ⟨τ, ?_⟩
      have hxe : x = pK1NK q ∨ x = pK2NK q := by
        rcases (mem_ownerInfo_cls_iff _ _ _ x).1 hx with rfl | ⟨y, hy, hxy⟩
        · exact Or.inr rfl
        · cases hy
          obtain ⟨x0, rfl⟩ := (shNX (1/4) q).transport_surj x
          rw [(shNX (1/4) q).label_transport] at hxy
          rcases lab2_N x0 hxy with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
      rcases hxe with rfl | rfl
      · show like (agFict agN M) {none} ε (Function.update τ 2 0) τ (GTree.decision 2 _) _ ≤ 0
        refine le_trans (le_of_eq (like_dec (agFict agN M) {none} ε _ τ _ _ 0 hb)) ?_
        show (if ε 3 then (1 : K) else 0) ≤ 0
        rw [if_neg (by decide)]
      · show like (agFict agN M) {none} ε (Function.update τ 2 0) τ (GTree.decision 2 _) _ ≤ 0
        refine le_trans (le_of_eq (like_dec (agFict agN M) {none} ε _ τ _ _ 0 hb)) ?_
        show (if ε 6 then (1 : K) else 0) ≤ 0
        rw [if_neg (by decide)]
    · exact le_rfl
  linarith


/-- **(H13)** `{i, k}` at `v6` (board): odrsuw.t and eodpsuw.t charge `q`, for every `q ∈ [0, 1]` -/
theorem odrsuw_t_ik_v6_q (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    (odrsuw_t K).Rb SgB agB (TBK q) ε Gik (v6K q) = q :=
  le_antisymm (odrsuw_t_ik_v6_le q h0 h1) (odrsuw_t_ik_v6_ge q h0 h1)

theorem eodpsuw_t_ik_v6_q (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    (eodpsuw_t K).Rb SgB agB (TBK q) ε Gik (v6K q) = q :=
  (eodpsuw_t_eq_B q h0 h1 Gik _).1.trans (odrsuw_t_ik_v6_q q h0 h1)

/-- and without the board -/
theorem odrsuw_t_ikN_v6_q (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    (odrsuw_t K).Rb SgN agN (TNK q) ε Gik (v6NK q) = q :=
  le_antisymm (odrsuw_t_ikN_v6_le q h0 h1) (odrsuw_t_ikN_v6_ge q h0 h1)

theorem eodpsuw_t_ikN_v6_q (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    (eodpsuw_t K).Rb SgN agN (TNK q) ε Gik (v6NK q) = q :=
  (eodpsuw_t_eq_N q h0 h1 Gik _).1.trans (odrsuw_t_ikN_v6_q q h0 h1)


/-! ### The eodpsuw.t forms (the hook trees have no chance-split cell) -/

theorem eodpsuw_t_k_q (q : K) (h0 : 0 < q) (h1 : q ≤ 1) :
    (eodpsuw_t K).Rb SgB agB (TBK q) ε Gk (v7K q) = 1 ∧ (eodpsuw_t K).Rb SgB agB (TBK q) ε Gk (v6K q) = 0 ∧
      (eodpsuw_t K).Rb SgN agN (TNK q) ε Gk (v7NK q) = 1 ∧ (eodpsuw_t K).Rb SgN agN (TNK q) ε Gk (v6NK q) = 0 := by
  obtain ⟨a, b, c, d⟩ := odrsuw_t_k_q q h0 h1
  exact ⟨(eodpsuw_t_eq_B q h0.le h1 _ _).1.trans a, (eodpsuw_t_eq_B q h0.le h1 _ _).1.trans b,
    (eodpsuw_t_eq_N q h0.le h1 _ _).1.trans c, (eodpsuw_t_eq_N q h0.le h1 _ _).1.trans d⟩

theorem eodpsuw_t_j_v3_q (q : K) (h0 : 0 < q) (h1 : q ≤ 1) :
    (eodpsuw_t K).Rb SgB agB (TBK q) ε Gj (v3K q) = 1 ∧ (eodpsuw_t K).Rb SgN agN (TNK q) ε Gj (v3NK q) = 0 := by
  obtain ⟨a, b⟩ := odrsuw_t_j_v3_q q h0 h1
  exact ⟨(eodpsuw_t_eq_B q h0.le h1 _ _).1.trans a, (eodpsuw_t_eq_N q h0.le h1 _ _).1.trans b⟩

theorem eodpsuw_t_jN_v45_q (q : K) (h0 : 0 < q) (h1 : q ≤ 1) :
    (eodpsuw_t K).Rb SgN agN (TNK q) ε Gj (v4NK q) = 0 ∧ (eodpsuw_t K).Rb SgN agN (TNK q) ε Gj (v5NK q) = 0 := by
  obtain ⟨a, b⟩ := odrsuw_t_jN_v45_q q h0 h1
  exact ⟨(eodpsuw_t_eq_N q h0.le h1 _ _).1.trans a, (eodpsuw_t_eq_N q h0.le h1 _ _).1.trans b⟩

theorem eodpsuw_t_j_noAvoid (q : K) (h0 : 0 < q) (h1 : q ≤ 1) (σ : Profile SgB) :
    ∃ x : Path (TBK q), x.subtree.isOutcome = true ∧ x.follows agB Gj σ = true ∧
      (eodpsuw_t K).Rb SgB agB (TBK q) ε Gj x = 1 := by
  obtain ⟨x, a, b, c⟩ := odrsuw_t_j_noAvoid q h0 h1 σ
  exact ⟨x, a, b, (eodpsuw_t_eq_B q h0.le h1 _ _).1.trans c⟩

theorem eodpsuw_t_B_zero_one (q : K) (h0 : 0 < q) (h1 : q ≤ 1) (G : Finset (Fin 3)) (hG : 0 ∉ G)
    (x : Path (TBK q)) (hx : x.subtree.isOutcome = true) :
    (eodpsuw_t K).Rb SgB agB (TBK q) ε G x = 0 ∨ (eodpsuw_t K).Rb SgB agB (TBK q) ε G x = 1 := by
  rw [(eodpsuw_t_eq_B q h0.le h1 _ _).1]; exact odrsuw_t_B_zero_one q h0 h1 G hG x hx

theorem eodpsuw_t_N_zero_one (q : K) (h0 : 0 < q) (h1 : q ≤ 1) (G : Finset (Fin 3)) (hG : 0 ∉ G)
    (x : Path (TNK q)) (hx : x.subtree.isOutcome = true) :
    (eodpsuw_t K).Rb SgN agN (TNK q) ε G x = 0 ∨ (eodpsuw_t K).Rb SgN agN (TNK q) ε G x = 1 := by
  rw [(eodpsuw_t_eq_N q h0.le h1 _ _).1]; exact odrsuw_t_N_zero_one q h0 h1 G hG x hx

theorem eodpsuw_t_j_unavoidable (q : K) (h0 : 0 < q) (h1 : q ≤ 1) :
    (eodpsuw_t K).unavoidable agB (TBK q) ε Gj = 1 := by
  rw [← odrsuw_t_j_unavoidable q h0 h1]
  unfold RF.unavoidable
  exact pmin_congr fun σ => lmax_congr _ fun x _ => (eodpsuw_t_eq_B q h0.le h1 _ _).1

end Examples.Hook
end Responsibility

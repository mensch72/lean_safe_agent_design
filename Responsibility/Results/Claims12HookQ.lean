import Responsibility.Results.Claims12Hook

/-!
# The hook tree: `{j}` for odrsuw's closures and corrections at every `q` (X6, X7, M9)

`paper_v2/CLAIMS.md` §11.  The tables of `Results/Claims12Hook.lean` (kernel computations at
`q = 1/4` and `q = 1`) hold for every `q ∈ (0, 1]` for odrsuw (6), odrsuw.g (7), odrsuw.i (8),
odrsuw.t (7a) and the (NUR) corrections odrsuw.c (6n), odrsuw.gc (7n), odrsuw.tc (7a corrected):

* 6, 7, 8 by the transfer `Rb_odrsuw_transport_eq_lab` (`Results/ClaimsHookQ.lean`): `j`'s nodes root
  chance-free subtrees, so nothing changes with `q ∈ (0, 1)`; 7a by `odrsuw_t_B_transfer`;
* the corrections from the values of 6, 7, 7a: with the board every plan of `j` has a possible
  outcome charged `1` and no value exceeds `1`, so the correction leaves `0` everywhere; without
  the board staying is charged `0` at every outcome it allows, the unavoidable responsibility is
  `0` and the correction changes nothing.

Not covered here for general `q`: 2, 3, 4, 5, 6h, 0, 1 (only `q = 1/4`, `q = 1`); their
definitions are not of the variant-6 form that `Rb_odrsuw_transport_eq_lab` covers.
-/

namespace Responsibility.Examples.Hook

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open GTree

/-! ### Transport of tables -/

/-- the outcome of a tree -/
def oc {S : Sig} : GTree S (Fin 9) K → Option (Fin 9)
  | .outcome o => some o
  | _ => none

theorem oc_eq {S : Sig} {L : Type} [Field L] [LinearOrder L] [IsStrictOrderedRing L] :
    ∀ {u : GTree S (Fin 9) K} {u' : GTree S (Fin 9) L}, u.SameShape u' → oc u' = oc u
  | _, _, .outcome _ => rfl
  | _, _, .decision _ _ => rfl
  | _, _, .ambiguity _ _ => rfl
  | _, _, .chance _ _ _ _ => rfl

theorem outcome?_eq_oc {S : Sig} {t : GTree S (Fin 9) K} (x : Path t) : x.outcome? = oc x.subtree := by
  unfold Path.outcome?
  generalize x.subtree = u
  cases u <;> rfl

theorem oval_transport {S : Sig} {t t' : GTree S (Fin 9) K} (h : t.SameShape t') (tab : Fin 9 → K)
    (x : Path t) : oval tab (h.transport x) = oval tab x := by
  unfold oval
  rw [outcome?_eq_oc, outcome?_eq_oc, oc_eq (h.sub x)]

/-- a table over `ℚ` read in `K` -/
theorem oval_cast {S : Sig} {t : GTree S (Fin 9) ℚ} {t' : GTree S (Fin 9) K} (h : t.SameShape t')
    (tab : Fin 9 → ℚ) (tab' : Fin 9 → K) (ht : ∀ o, tab' o = tab o) (x : Path t) :
    oval tab' (h.transport x) = ((oval tab x : ℚ) : K) := by
  unfold oval
  rw [outcome?_eq_oc, outcome?_eq_oc, oc_eq (h.sub x)]
  rcases oc x.subtree with _ | o
  · simp
  · exact ht o

theorem tab_mainB_cast : ∀ o, (tab_mainB : Fin 9 → K) o = (tab_mainB o : ℚ) := by
  intro o; fin_cases o <;> simp [tab_mainB]
theorem tab_mainN_cast : ∀ o, (tab_mainN : Fin 9 → K) o = (tab_mainN o : ℚ) := by
  intro o; fin_cases o <;> simp [tab_mainN]

theorem isOutcome_transportB {t : GTree SgB (Fin 9) ℚ} {t' : GTree SgB (Fin 9) K}
    (h : t.SameShape t') (x : Path t) :
    (h.transport x).subtree.isOutcome = x.subtree.isOutcome := h.isOutcome_transport x

theorem isOutcome_transportN {t : GTree SgN (Fin 9) ℚ} {t' : GTree SgN (Fin 9) K}
    (h : t.SameShape t') (x : Path t) :
    (h.transport x).subtree.isOutcome = x.subtree.isOutcome := h.isOutcome_transport x

/-- a function whose values of `j` transfer from `q = 1/4` has the table at every `q ∈ (0, 1]`,
over every ordered field: the tables at `1/4` and `1` are cast from the kernel computations -/
theorem tabB_of {R : RF ℚ} {R' : RF K} (hc : R.IsCast (Rat.castHom K) R') (tab : Fin 9 → ℚ)
    (tab' : Fin 9 → K) (ht : ∀ o, tab' o = tab o)
    (tr : ∀ q : K, 0 < q → q < 1 → ∀ x : Path (TBK (1/4 : K)),
      R'.Rb SgB agB (TBK q) ε Gj ((shB q).transport x) = R'.Rb SgB agB (TBK (1/4)) ε Gj x)
    (h4 : ∀ x : Path (TB (1/4)), x.subtree.isOutcome = true → R.Rb SgB agB (TB (1/4)) ε Gj x = oval tab x)
    (h1v : ∀ x : Path (TB 1), x.subtree.isOutcome = true → R.Rb SgB agB (TB 1) ε Gj x = oval tab x)
    (q : K) (h0 : 0 < q) (h1 : q ≤ 1) :
    ∀ x : Path (TBK q), x.subtree.isOutcome = true → R'.Rb SgB agB (TBK q) ε Gj x = oval tab' x := by
  rcases lt_or_eq_of_le h1 with h1 | rfl
  · intro x hx
    obtain ⟨x0, rfl⟩ := GTree.SameShape.transport_surj (shB q) x
    have hx0 : x0.subtree.isOutcome = true := by
      rw [← GTree.SameShape.isOutcome_eq ((shB q).sub x0)]; exact hx
    rw [tr q h0 h1, oval_transport]
    obtain ⟨x1, rfl⟩ := (shBX (1/4) (1/4 : K)).transport_surj x0
    rw [castB hc Gj (1/4) (1/4) quarter_eq, oval_cast _ tab tab' ht,
      h4 x1 (by rw [← isOutcome_transportB (shBX (1/4) (1/4 : K))]; exact hx0)]
  · intro x hx
    obtain ⟨x1, rfl⟩ := (shBX 1 (1 : K)).transport_surj x
    rw [castB hc Gj 1 1 one_eq, oval_cast _ tab tab' ht,
      h1v x1 (by rw [← isOutcome_transportB (shBX 1 (1 : K))]; exact hx)]

theorem tabN_of {R : RF ℚ} {R' : RF K} (hc : R.IsCast (Rat.castHom K) R') (tab : Fin 9 → ℚ)
    (tab' : Fin 9 → K) (ht : ∀ o, tab' o = tab o)
    (tr : ∀ q : K, 0 < q → q < 1 → ∀ x : Path (TNK (1/4 : K)),
      R'.Rb SgN agN (TNK q) ε Gj ((shN q).transport x) = R'.Rb SgN agN (TNK (1/4)) ε Gj x)
    (h4 : ∀ x : Path (TN (1/4)), x.subtree.isOutcome = true → R.Rb SgN agN (TN (1/4)) ε Gj x = oval tab x)
    (h1v : ∀ x : Path (TN 1), x.subtree.isOutcome = true → R.Rb SgN agN (TN 1) ε Gj x = oval tab x)
    (q : K) (h0 : 0 < q) (h1 : q ≤ 1) :
    ∀ x : Path (TNK q), x.subtree.isOutcome = true → R'.Rb SgN agN (TNK q) ε Gj x = oval tab' x := by
  rcases lt_or_eq_of_le h1 with h1 | rfl
  · intro x hx
    obtain ⟨x0, rfl⟩ := GTree.SameShape.transport_surj (shN q) x
    have hx0 : x0.subtree.isOutcome = true := by
      rw [← GTree.SameShape.isOutcome_eq ((shN q).sub x0)]; exact hx
    rw [tr q h0 h1, oval_transport]
    obtain ⟨x1, rfl⟩ := (shNX (1/4) (1/4 : K)).transport_surj x0
    rw [castN hc Gj (1/4) (1/4) quarter_eq, oval_cast _ tab tab' ht,
      h4 x1 (by rw [← isOutcome_transportN (shNX (1/4) (1/4 : K))]; exact hx0)]
  · intro x hx
    obtain ⟨x1, rfl⟩ := (shNX 1 (1 : K)).transport_surj x
    rw [castN hc Gj 1 1 one_eq, oval_cast _ tab tab' ht,
      h1v x1 (by rw [← isOutcome_transportN (shNX 1 (1 : K))]; exact hx)]

/-! ### The transfers for 6, 7, 8 -/

theorem trB6 (q : K) (h0 : 0 < q) (h1 : q < 1) (x : Path (TBK (1/4 : K))) :
    (odrsuw (ownerInfos K)).Rb SgB agB (TBK q) ε Gj ((shB q).transport x) =
      (odrsuw (ownerInfos K)).Rb SgB agB (TBK (1/4 : K)) ε Gj x :=
  Rb_odrsuw_transport_eq_lab agB Gj ε (shB q) wfB4K (wfTB q h0.le h1.le)
    (posB _ (by norm_num) (by norm_num)) (posB q h0 h1) (lipB Gj hGj) x

theorem trN6 (q : K) (h0 : 0 < q) (h1 : q < 1) (x : Path (TNK (1/4 : K))) :
    (odrsuw (ownerInfos K)).Rb SgN agN (TNK q) ε Gj ((shN q).transport x) =
      (odrsuw (ownerInfos K)).Rb SgN agN (TNK (1/4 : K)) ε Gj x :=
  Rb_odrsuw_transport_eq_lab agN Gj ε (shN q) wfN4K (wfTN q h0.le h1.le)
    (posN _ (by norm_num) (by norm_num)) (posN q h0 h1) (lipN Gj hGj) x

theorem trB7 (q : K) (h0 : 0 < q) (h1 : q < 1) (x : Path (TBK (1/4 : K))) :
    (odrsuw_g (ownerInfos K)).Rb SgB agB (TBK q) ε Gj ((shB q).transport x) =
      (odrsuw_g (ownerInfos K)).Rb SgB agB (TBK (1/4 : K)) ε Gj x := by
  show Rb_odrsuw_g ownerInfo agB Gj ε (TBK q) _ = Rb_odrsuw_g ownerInfo agB Gj ε (TBK (1/4 : K)) x
  unfold Rb_odrsuw_g
  refine Finset.sup'_congr _ rfl fun H hH => ?_
  exact Rb_odrsuw_transport_eq_lab agB H ε (shB q) wfB4K (wfTB q h0.le h1.le)
    (posB _ (by norm_num) (by norm_num)) (posB q h0 h1)
    (lipB H fun h => hGj (Finset.mem_powerset.1 hH h)) x

theorem trN7 (q : K) (h0 : 0 < q) (h1 : q < 1) (x : Path (TNK (1/4 : K))) :
    (odrsuw_g (ownerInfos K)).Rb SgN agN (TNK q) ε Gj ((shN q).transport x) =
      (odrsuw_g (ownerInfos K)).Rb SgN agN (TNK (1/4 : K)) ε Gj x := by
  show Rb_odrsuw_g ownerInfo agN Gj ε (TNK q) _ = Rb_odrsuw_g ownerInfo agN Gj ε (TNK (1/4 : K)) x
  unfold Rb_odrsuw_g
  refine Finset.sup'_congr _ rfl fun H hH => ?_
  exact Rb_odrsuw_transport_eq_lab agN H ε (shN q) wfN4K (wfTN q h0.le h1.le)
    (posN _ (by norm_num) (by norm_num)) (posN q h0 h1)
    (lipN H fun h => hGj (Finset.mem_powerset.1 hH h)) x

theorem trB8 (q : K) (h0 : 0 < q) (h1 : q < 1) (x : Path (TBK (1/4 : K))) :
    (odrsuw_i K).Rb SgB agB (TBK q) ε Gj ((shB q).transport x) = (odrsuw_i K).Rb SgB agB (TBK (1/4 : K)) ε Gj x := by
  show (labelsOf agB Gj).powerset.sup' ⟨∅, Finset.empty_mem_powerset _⟩ (fun M => Rb_odrsuw ownerInfo (agFict agB M) {none} ε (TBK q) _) =
    (labelsOf agB Gj).powerset.sup' ⟨∅, Finset.empty_mem_powerset _⟩ (fun M => Rb_odrsuw ownerInfo (agFict agB M) {none} ε (TBK (1/4 : K)) x)
  refine Finset.sup'_congr _ rfl fun M hM => ?_
  refine Rb_odrsuw_transport_eq_lab (agFict agB M) {none} ε (shB q) wfB4K (wfTB q h0.le h1.le)
    (posB _ (by norm_num) (by norm_num)) (posB q h0 h1) (fun z y hl hy => ?_) x
  exact lipB Gj hGj z y hl
    (mem_labelsOf.1 (Finset.mem_powerset.1 hM ((agFict_mem_iff agB M y).1 hy)))

theorem trN8 (q : K) (h0 : 0 < q) (h1 : q < 1) (x : Path (TNK (1/4 : K))) :
    (odrsuw_i K).Rb SgN agN (TNK q) ε Gj ((shN q).transport x) = (odrsuw_i K).Rb SgN agN (TNK (1/4 : K)) ε Gj x := by
  show (labelsOf agN Gj).powerset.sup' ⟨∅, Finset.empty_mem_powerset _⟩ (fun M => Rb_odrsuw ownerInfo (agFict agN M) {none} ε (TNK q) _) =
    (labelsOf agN Gj).powerset.sup' ⟨∅, Finset.empty_mem_powerset _⟩ (fun M => Rb_odrsuw ownerInfo (agFict agN M) {none} ε (TNK (1/4 : K)) x)
  refine Finset.sup'_congr _ rfl fun M hM => ?_
  refine Rb_odrsuw_transport_eq_lab (agFict agN M) {none} ε (shN q) wfN4K (wfTN q h0.le h1.le)
    (posN _ (by norm_num) (by norm_num)) (posN q h0 h1) (fun z y hl hy => ?_) x
  exact lipN Gj hGj z y hl
    (mem_labelsOf.1 (Finset.mem_powerset.1 hM ((agFict_mem_iff agN M y).1 hy)))

/-- odrsuw.i (variant 8) is mapped by the cast -/
theorem odrsuw_i_isCastQ : (odrsuw_i ℚ).IsCast (Rat.castHom K) (odrsuw_i K) :=
  RF.IsCast.labelClosure castQ_monotone (odrsuw_isCast _ castQ_strictMono)

/-! ### The tables for every `q ∈ (0, 1]`, over every ordered field -/

/-- `R` has the table `tab` for `j` at every `q ∈ (0, 1]`, with the board -/
abbrev TabB (R : RF K) (tab : Fin 9 → K) : Prop := ∀ q : K, 0 < q → q ≤ 1 →
  ∀ x : Path (TBK q), x.subtree.isOutcome = true → R.Rb SgB agB (TBK q) ε Gj x = oval tab x
/-- … without the board -/
abbrev TabN (R : RF K) (tab : Fin 9 → K) : Prop := ∀ q : K, 0 < q → q ≤ 1 →
  ∀ x : Path (TNK q), x.subtree.isOutcome = true → R.Rb SgN agN (TNK q) ε Gj x = oval tab x

theorem odrsuw_jB_q : TabB (odrsuw (ownerInfos K)) tab_mainB :=
  tabB_of (odrsuw_isCast _ castQ_strictMono) tab_mainB tab_mainB tab_mainB_cast trB6 odrsuw_jB4 odrsuw_jB1
theorem odrsuw_jN_q : TabN (odrsuw (ownerInfos K)) tab_mainN :=
  tabN_of (odrsuw_isCast _ castQ_strictMono) tab_mainN tab_mainN tab_mainN_cast trN6 odrsuw_jN4 odrsuw_jN1
theorem odrsuw_g_jB_q : TabB (odrsuw_g (ownerInfos K)) tab_mainB :=
  tabB_of (odrsuw_g_isCast _ castQ_strictMono) tab_mainB tab_mainB tab_mainB_cast trB7 odrsuw_g_jB4 odrsuw_g_jB1
theorem odrsuw_g_jN_q : TabN (odrsuw_g (ownerInfos K)) tab_mainN :=
  tabN_of (odrsuw_g_isCast _ castQ_strictMono) tab_mainN tab_mainN tab_mainN_cast trN7 odrsuw_g_jN4 odrsuw_g_jN1
theorem odrsuw_i_jB_q : TabB (odrsuw_i K) tab_mainB :=
  tabB_of odrsuw_i_isCastQ tab_mainB tab_mainB tab_mainB_cast trB8 odrsuw_i_jB4 odrsuw_i_jB1
theorem odrsuw_i_jN_q : TabN (odrsuw_i K) tab_mainN :=
  tabN_of odrsuw_i_isCastQ tab_mainN tab_mainN tab_mainN_cast trN8 odrsuw_i_jN4 odrsuw_i_jN1
theorem odrsuw_t_jB_q : TabB (odrsuw_t K) tab_mainB :=
  tabB_of (odrsuw_t_isCast _ castQ_strictMono) tab_mainB tab_mainB tab_mainB_cast
    (fun q h0 h1 => odrsuw_t_B_transfer q h0 h1 Gj hGj) odrsuw_t_jB4 odrsuw_t_jB1
theorem odrsuw_t_jN_q : TabN (odrsuw_t K) tab_mainN :=
  tabN_of (odrsuw_t_isCast _ castQ_strictMono) tab_mainN tab_mainN tab_mainN_cast
    (fun q h0 h1 => odrsuw_t_N_transfer q h0 h1 Gj hGj) odrsuw_t_jN4 odrsuw_t_jN1

/-! ### The corrections -/

theorem follows_v3 : ∀ σ ∈ SgB.allProfiles, σ 1 = 0 → (v3 (1/4)).follows agB Gj σ = true := by
  decide +kernel
theorem follows_v6 : ∀ σ ∈ SgB.allProfiles, σ 1 = 1 → (v6 (1/4)).follows agB Gj σ = true := by
  decide +kernel

/-- with the board: a function with the main table has unavoidable responsibility `≥ 1` for `j`
and its correction charges `0` everywhere -/
theorem nurCorrect_B_zero (R : RF K) (q : K)
    (hR : ∀ x : Path (TBK q), x.subtree.isOutcome = true → R.Rb SgB agB (TBK q) ε Gj x = oval tab_mainB x) :
    ∀ x : Path (TBK q), x.subtree.isOutcome = true → R.nurCorrect.Rb SgB agB (TBK q) ε Gj x = 0 := by
  have hu : 1 ≤ R.unavoidable agB (TBK q) ε Gj := by
    unfold RF.unavoidable
    refine le_pmin fun σ => ?_
    have hσ : σ 1 = 0 ∨ σ 1 = 1 := by
      rcases σ 1 with ⟨_ | _ | n, hn⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hn (by simp)
    rcases hσ with h | h
    · have hf : (v3K q).follows agB Gj σ = true := by
        show ((shBX (1/4) q).transport (v3K (1/4))).follows agB Gj σ = true
        rw [follows_transport]
        exact follows_v3 σ (SgB.mem_allProfiles σ) h
      have := le_lmax (fun x => R.Rb SgB agB (TBK q) ε Gj x) (mem_possibleOutcomes (q := v3K q) rfl hf)
      rw [hR (v3K q) rfl] at this
      exact le_trans (le_of_eq rfl) this
    · have hf : (v6K q).follows agB Gj σ = true := by
        show ((shBX (1/4) q).transport (v6K (1/4))).follows agB Gj σ = true
        rw [follows_transport]
        exact follows_v6 σ (SgB.mem_allProfiles σ) h
      have := le_lmax (fun x => R.Rb SgB agB (TBK q) ε Gj x) (mem_possibleOutcomes (q := v6K q) rfl hf)
      rw [hR (v6K q) rfl] at this
      exact le_trans (le_of_eq rfl) this
  intro x hx
  rw [RF.nurCorrect_Rb, hR x hx]
  have : oval tab_mainB x ≤ 1 := by
    unfold oval
    rcases x.outcome? with _ | o
    · simp
    · fin_cases o <;> simp [tab_mainB]
  exact max_eq_right (by linarith)

/-- `j` stays (action `0` at its label) -/
def σ0N : Profile SgN := fun y => (⟨0, by omega⟩ : Fin (y.val / 2 + 1 + 1))

theorem stay_zeroN : ∀ x : Path (TN (1/4)), x.subtree.isOutcome = true →
    x.follows agN Gj σ0N = true → oval tab_mainN x = 0 :=
  Path.forall_of_all (by decide +kernel)

/-- without the board: a nonnegative function with the main table has unavoidable
responsibility `0` for `j`, and its correction changes nothing -/
theorem nurCorrect_N_eq (R : RF K) (q : K)
    (hR : ∀ x : Path (TNK q), x.subtree.isOutcome = true → R.Rb SgN agN (TNK q) ε Gj x = oval tab_mainN x) :
    ∀ x : Path (TNK q), x.subtree.isOutcome = true →
      R.nurCorrect.Rb SgN agN (TNK q) ε Gj x = oval tab_mainN x := by
  have hnn : ∀ x : Path (TNK q), 0 ≤ oval tab_mainN x := fun x => by
    unfold oval
    rcases x.outcome? with _ | o
    · simp
    · fin_cases o <;> simp [tab_mainN]
  have hu : R.unavoidable agN (TNK q) ε Gj = 0 := by
    unfold RF.unavoidable
    refine le_antisymm ((pmin_le _ σ0N).trans (lmax_le' _ le_rfl fun x hx => ?_))
      (le_pmin fun σ => lmax_nonneg' _ fun x hx => ?_)
    · simp only [possibleOutcomes, List.mem_filter, Bool.and_eq_true] at hx
      rw [hR x hx.2.1]
      obtain ⟨x0, rfl⟩ := GTree.SameShape.transport_surj (shNX (1/4) q) x
      rw [oval_cast _ tab_mainN tab_mainN tab_mainN_cast]
      refine le_of_eq ?_
      rw [stay_zeroN x0 ?_ ?_, Rat.cast_zero]
      · rw [← isOutcome_transportN (shNX (1/4) q)]; exact hx.2.1
      · rw [← follows_transport]; exact hx.2.2
    · simp only [possibleOutcomes, List.mem_filter, Bool.and_eq_true] at hx
      rw [hR x hx.2.1]
      exact hnn x
  intro x hx
  rw [RF.nurCorrect_Rb, hu, sub_zero, hR x hx]
  exact max_eq_left (hnn x)

/-- **(X7) the corrections give `j` `0` for both actions with the board**, for every
`q ∈ (0, 1]`; without the board they keep odrsuw's values -/
theorem corrections_j_q (q : K) (h0 : 0 < q) (h1 : q ≤ 1) :
    (∀ x : Path (TBK q), x.subtree.isOutcome = true → (odrsuw_c (K := K)).Rb SgB agB (TBK q) ε Gj x = 0) ∧
    (∀ x : Path (TBK q), x.subtree.isOutcome = true → (odrsuw_gc K).Rb SgB agB (TBK q) ε Gj x = 0) ∧
    (∀ x : Path (TBK q), x.subtree.isOutcome = true → (odrsuw_t K).nurCorrect.Rb SgB agB (TBK q) ε Gj x = 0) ∧
    (∀ x : Path (TNK q), x.subtree.isOutcome = true → (odrsuw_c (K := K)).Rb SgN agN (TNK q) ε Gj x = oval tab_mainN x) ∧
    (∀ x : Path (TNK q), x.subtree.isOutcome = true → (odrsuw_gc K).Rb SgN agN (TNK q) ε Gj x = oval tab_mainN x) ∧
    (∀ x : Path (TNK q), x.subtree.isOutcome = true →
      (odrsuw_t K).nurCorrect.Rb SgN agN (TNK q) ε Gj x = oval tab_mainN x) :=
  ⟨nurCorrect_B_zero _ q (odrsuw_jB_q q h0 h1), nurCorrect_B_zero _ q (odrsuw_g_jB_q q h0 h1),
    nurCorrect_B_zero _ q (odrsuw_t_jB_q q h0 h1), nurCorrect_N_eq _ q (odrsuw_jN_q q h0 h1),
    nurCorrect_N_eq _ q (odrsuw_g_jN_q q h0 h1), nurCorrect_N_eq _ q (odrsuw_t_jN_q q h0 h1)⟩

/-- **(X6) odrsuw and its closures `.g`, `.i`, `.t` agree on `j`** at every `q ∈ (0, 1]`, with
and without the board (eodpsuw, eodpsuw.t equal odrsuw, odrsuw.t there: `eodpsuw_eq_B`, `eodpsuw_t_eq_B`) -/
theorem closures_j_q (q : K) (h0 : 0 < q) (h1 : q ≤ 1) :
    (∀ x : Path (TBK q), x.subtree.isOutcome = true →
      (odrsuw (ownerInfos K)).Rb SgB agB (TBK q) ε Gj x = oval tab_mainB x ∧
      (odrsuw_g (ownerInfos K)).Rb SgB agB (TBK q) ε Gj x = oval tab_mainB x ∧
      (odrsuw_i K).Rb SgB agB (TBK q) ε Gj x = oval tab_mainB x ∧ (odrsuw_t K).Rb SgB agB (TBK q) ε Gj x = oval tab_mainB x ∧
      (eodpsuw (ownerInfos K)).Rb SgB agB (TBK q) ε Gj x = oval tab_mainB x ∧
      (eodpsuw_t K).Rb SgB agB (TBK q) ε Gj x = oval tab_mainB x) ∧
    (∀ x : Path (TNK q), x.subtree.isOutcome = true →
      (odrsuw (ownerInfos K)).Rb SgN agN (TNK q) ε Gj x = oval tab_mainN x ∧
      (odrsuw_g (ownerInfos K)).Rb SgN agN (TNK q) ε Gj x = oval tab_mainN x ∧
      (odrsuw_i K).Rb SgN agN (TNK q) ε Gj x = oval tab_mainN x ∧ (odrsuw_t K).Rb SgN agN (TNK q) ε Gj x = oval tab_mainN x ∧
      (eodpsuw (ownerInfos K)).Rb SgN agN (TNK q) ε Gj x = oval tab_mainN x ∧
      (eodpsuw_t K).Rb SgN agN (TNK q) ε Gj x = oval tab_mainN x) := by
  refine ⟨fun x hx => ⟨odrsuw_jB_q q h0 h1 x hx, odrsuw_g_jB_q q h0 h1 x hx, odrsuw_i_jB_q q h0 h1 x hx,
    odrsuw_t_jB_q q h0 h1 x hx, ?_, ?_⟩, fun x hx => ⟨odrsuw_jN_q q h0 h1 x hx, odrsuw_g_jN_q q h0 h1 x hx,
    odrsuw_i_jN_q q h0 h1 x hx, odrsuw_t_jN_q q h0 h1 x hx, ?_, ?_⟩⟩
  · rw [eodpsuw_eq_B q h0.le h1 Gj x]; exact odrsuw_jB_q q h0 h1 x hx
  · rw [(eodpsuw_t_eq_B q h0.le h1 Gj x).1]; exact odrsuw_t_jB_q q h0 h1 x hx
  · rw [eodpsuw_eq_N q h0.le h1 Gj x]; exact odrsuw_jN_q q h0 h1 x hx
  · rw [(eodpsuw_t_eq_N q h0.le h1 Gj x).1]; exact odrsuw_t_jN_q q h0 h1 x hx

end Responsibility.Examples.Hook

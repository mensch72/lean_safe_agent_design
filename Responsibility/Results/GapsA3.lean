import Responsibility.Results.Cap
import Responsibility.Results.GapsA1

/-!
# Gaps A3: (LocPos) for eodpsuw, eodpsuw.t, PLW, PLW.t; the trade-off for eodpsuw.t and eodpsuw

(LocPos): on a well-formed tree with positive probabilities, forward responsibility at a
complete-information decision node of the group equals forward responsibility at the root of
its subtree, taken as a tree of its own.

**eodpsuw** (`eodpsuw_LocPos`).  At a node `q` whose label `y` occurs once, the cell of every
scenario and own past is `[q]` or empty, so the weighted term of an action `a` is
`K = min_σ ℓ(σ[y ↦ a]) − min_σ ℓ(σ)` (likelihoods in the subtree) if `q` is reached by some own
past, and `0` otherwise (`riskZ_eodpsuw_Dec_single_of_reach`, `riskZ_eodpsuw_Dec_single_of_not_reach`);
`K ≥ 0`.  At the root of the subtree, `q` is always reached.  Conversely every scenario of the
subtree is the restriction of a scenario of the whole tree that reaches `q`
(`exists_reach_extend`): the others' labels on the path to `q` do not occur below `q` (no
absent-mindedness, part of `WF`), so they can be set to follow the path without changing the
likelihoods below `q`; ambiguity is resolved along the path, and all chance branches have
positive probability.  So the scenario maxima agree (`Rf_eodpsuw_local`, for a node of any owner).

**eodpsuw.t** (`eodpsuw_t_LocPos`).  The fictitious groups of the tree are unions of atoms of the
subtree (`atomSets_subtree`), which gives `≤`.  For `≥`: at the root of the subtree the value
does not increase when the fictitious group grows below the root, and vanishes when the root's
label is outside the group (`Rf_eodpsuw_root_mono`); every union of atoms of the subtree containing
`y` contains all labels of `y`'s owner in the subtree (they are nested below `y`), and the set
of all labels of that owner is a union of atoms of the whole tree; so both maxima are its value.

**PLW, PLW.t** (`eodksuw_LocPos`, `eodksuw_t_LocPos`): the memberships are crisp at a position whose
label has no other position (`crispAt_of_unique`), so PLW is eodpsuw there.

**Trade-off** (`eodpsuw_t_trade_off`, `eodpsuw_trade_off`): eodpsuw.t and eodpsuw have every hypothesis
of `no_PContJ_IZPn_LocPos_Norm` except (PContJ) ((IZPn) from `Results/GapsA1.lean`), hence fail
(PContJ).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type}

/-- a resolution of a chance node extending one of a branch -/
def Res.extendChn {K : Type} {ι : Ix} {p : ι.T → K} {child : ι.T → GTree S O K} (i : ι.T) (r : Res (child i)) :
    Res (.chance ι p child) :=
  fun j => if h : j = i then h ▸ r else Res.default (child j)

omit [DecidableEq I] in
@[simp] theorem Res.extendChn_self {K : Type} {ι : Ix} {p : ι.T → K} {child : ι.T → GTree S O K} (i : ι.T)
    (r : Res (child i)) : (Res.extendChn i r : Res (.chance ι p child)) i = r := by
  simp [Res.extendChn]

omit [DecidableEq I] in
/-- reachability under a full profile only depends on the profile at the occurring labels -/
theorem reachP_congr {π π' : Profile S} : ∀ {t : GTree S O K}, (∀ z, Occ z t → π z = π' z) →
    ∀ (r : Res t) (q : Path t), Path.reachP π r q = Path.reachP π' r q
  | _, _, _, .here => rfl
  | .decision y child, h, r, .cons (.dec a) q => by
      simp only [Path.reachP]
      rw [h y Occ.decision_self]
      congr 1
      exact reachP_congr (fun z hz => h z (Occ.of_step (.dec a) hz)) (r a) q
  | .ambiguity _ child, h, (i, r), .cons (.amb j) q => by
      simp only [Path.reachP]
      congr 1
      exact reachP_congr (fun z hz => h z (Occ.of_step (.amb j) hz)) (r j) q
  | .chance _ p child, h, r, .cons (.chn j) q => by
      simp only [Path.reachP]
      congr 1
      exact reachP_congr (fun z hz => h z (Occ.of_step (.chn j) hz)) (r j) q

omit [DecidableEq I] in
/-- the only position with the label of the root is the root (no absent-mindedness) -/
theorem eq_here_of_label {t : GTree S O K} (hwf : t.WF) {y : S.Y} (ht : t.label? = some y) :
    ∀ x : Path t, x.subtree.label? = some y → x = .here := by
  intro x hx
  cases t with
  | outcome _ => simp [GTree.label?] at ht
  | ambiguity _ _ => simp [GTree.label?] at ht
  | chance _ _ _ => simp [GTree.label?] at ht
  | decision y' child =>
    have hy : y' = y := Option.some.inj ht
    subst hy
    cases x with
    | here => rfl
    | cons s x' =>
      cases s with
      | dec a =>
        exfalso
        exact (occ_iff_countLabel_ne_zero y' (child a)).1 ⟨x', hx⟩ (hwf.countLabel_child a)

omit [DecidableEq I] in
/-- a label occurring once has one position -/
theorem eq_of_count_one {t : GTree S O K} {y : S.Y} (hc : t.countLabel y = 1) {q : Path t}
    (hq : q.subtree.label? = some y) : ∀ x : Path t, x.subtree.label? = some y → x = q := by
  intro x hx
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 hc
  have h1 := (mem_positionsWithLabel y x).2 hx
  have h2 := (mem_positionsWithLabel y q).2 hq
  rw [ha, List.mem_singleton] at h1 h2
  rw [h1, h2]

section loc
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

/-- `q` is reached in a scenario of the whole tree whose restriction to the subtree at `q` is
`r'` and whose others' profile agrees with `τ` on the labels of the subtree -/
def ReachExt {t : GTree S O K} (q : Path t) (τ : Profile S) (r' : Res q.subtree) : Prop :=
  ∃ (τ' h : Profile S) (r : Res t), (∀ z, Occ z q.subtree → τ' z = τ z) ∧ r.restrict q = r' ∧
    Path.reachP (combine ag G h τ') r q = true

theorem ReachExt.dec {y : S.Y} {child : S.Act y → GTree S O K} (a : S.Act y) (q : Path (child a))
    (hy : ∀ z, Occ z (child a) → z ≠ y) (τ : Profile S) (r' : Res q.subtree)
    (H : ReachExt ag G q τ r') : ReachExt ag G (t := .decision y child) (.cons (.dec a) q) τ r' := by
  obtain ⟨τ₁, h₁, r₁, hag, hres, hre⟩ := H
  refine ⟨Function.update τ₁ y a, Function.update h₁ y a, Res.extendDec a r₁,
    fun z hz => ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (hy z (Occ.of_path q hz))]
    exact hag z hz
  · show Res.restrict ((Res.extendDec a r₁ : Res (.decision y child)) a) q = r'
    rw [Res.extendDec_self]
    exact hres
  · show (decide (combine ag G (Function.update h₁ y a) (Function.update τ₁ y a) y = a) &&
        Path.reachP (combine ag G (Function.update h₁ y a) (Function.update τ₁ y a))
          ((Res.extendDec a r₁ : Res (.decision y child)) a) q) = true
    rw [Res.extendDec_self]
    have e1 : combine ag G (Function.update h₁ y a) (Function.update τ₁ y a) y = a := by
      simp [combine]
    rw [e1, reachP_congr (π' := combine ag G h₁ τ₁) (fun z hz => by
      simp [combine, Function.update_of_ne (hy z hz)]) r₁ q]
    simpa using hre

theorem ReachExt.amb {ι : Ix} {child : ι.T → GTree S O K} (i : ι.T) (q : Path (child i))
    (τ : Profile S) (r' : Res q.subtree)
    (H : ReachExt ag G q τ r') : ReachExt ag G (t := .ambiguity ι child) (.cons (.amb i) q) τ r' := by
  obtain ⟨τ₁, h₁, r₁, hag, hres, hre⟩ := H
  refine ⟨τ₁, h₁, Res.extendAmb i r₁, hag, ?_, ?_⟩
  · show Res.restrict ((Res.extendAmb i r₁ : Res (.ambiguity ι child)).2 i) q = r'
    rw [Res.extendAmb_self]
    exact hres
  · show (decide (i = i) && Path.reachP (combine ag G h₁ τ₁)
        ((Res.extendAmb i r₁ : Res (.ambiguity ι child)).2 i) q) = true
    rw [Res.extendAmb_self]
    simpa using hre

theorem ReachExt.chn {ι : Ix} {p : ι.T → K} {child : ι.T → GTree S O K} (i : ι.T) (hp : 0 < p i)
    (q : Path (child i)) (τ : Profile S) (r' : Res q.subtree)
    (H : ReachExt ag G q τ r') : ReachExt ag G (t := .chance ι p child) (.cons (.chn i) q) τ r' := by
  obtain ⟨τ₁, h₁, r₁, hag, hres, hre⟩ := H
  refine ⟨τ₁, h₁, Res.extendChn i r₁, hag, ?_, ?_⟩
  · show Res.restrict ((Res.extendChn i r₁ : Res (.chance ι p child)) i) q = r'
    rw [Res.extendChn_self]
    exact hres
  · show (decide (0 < p i) && Path.reachP (combine ag G h₁ τ₁)
        ((Res.extendChn i r₁ : Res (.chance ι p child)) i) q) = true
    rw [Res.extendChn_self]
    simp [hp, hre]

/-- every scenario of the subtree at `q` is the restriction of a scenario of the whole tree in
which `q` is reached, with the others' profile changed only outside the subtree -/
theorem exists_reach_extend : ∀ {t : GTree S O K} (q : Path t), t.WF → t.PosProb →
    ∀ (τ : Profile S) (r' : Res q.subtree), ReachExt ag G q τ r'
  | _, .here, _, _, τ, r' => ⟨τ, τ, r', fun _ _ => rfl, rfl, rfl⟩
  | .decision y child, .cons (.dec a) q, hwf, hpos, τ, r' =>
      ReachExt.dec ag G a q (fun z hz e => by
        subst e
        exact (occ_iff_countLabel_ne_zero _ _).1 hz (hwf.countLabel_child a)) τ r'
        (exists_reach_extend q (hwf.decision a) (hpos.decision a) τ r')
  | .ambiguity ι child, .cons (.amb i) q, hwf, hpos, τ, r' =>
      ReachExt.amb ag G i q τ r' (exists_reach_extend q (hwf.ambiguity i) (hpos.ambiguity i) τ r')
  | .chance ι p child, .cons (.chn i) q, hwf, hpos, τ, r' =>
      ReachExt.chn ag G i (hpos.chance.1 i) q τ r'
        (exists_reach_extend q (hwf.chance.2.2 i) (hpos.chance.2 i) τ r')

variable {T : GTree S O K}

/-- the cell of a position whose label has no other position -/
theorem cellE_perm_single {q : Path T} {y : S.Y} (hq : q.subtree.label? = some y)
    (hu : ∀ x : Path T, x.subtree.label? = some y → x = q) (τ h : Profile S) (r : Res T) :
    (cellE ownerInfo ag G T τ h r q).Perm
      (if Path.reachP (combine ag G h τ) r q = true then [q] else []) := by
  refine (List.perm_ext_iff_of_nodup (cellE_nodup ownerInfo ag G τ h r q) ?_).2 fun x => ?_
  · split_ifs <;> simp
  · rw [mem_cellE ownerInfo ag G, ownerInfo_mem_cls ag G hq]
    split_ifs with hr
    · rw [List.mem_singleton]
      constructor
      · rintro ⟨hx, -⟩
        exact hu x hx
      · rintro rfl
        exact ⟨hq, hr⟩
    · simp only [List.not_mem_nil, iff_false, not_and]
      intro hx hx'
      exact hr (hu x hx ▸ hx')

/-- the weighted term at a reached complete-information position -/
theorem riskZ_eodpsuw_Dec_single_of_reach {q : Path T} {y : S.Y} (hq : q.subtree.label? = some y)
    (hu : ∀ x : Path T, x.subtree.label? = some y → x = q) (τ : Profile S) (r : Res T)
    (hreach : ∃ h, Path.reachP (combine ag G h τ) r q = true) (y' : S.Y) (a : S.Act y') :
    riskZ_eodpsuw_Dec ownerInfo ag G ε T τ r q y' a =
      (pmin fun σ => likeAt ag G ε (Function.update σ y' a) τ T r q) -
        pmin fun σ => likeAt ag G ε σ τ T r q := by
  have hcl : ∀ h, Path.reachP (combine ag G h τ) r q = true → ∀ σ,
      cellLike ownerInfo ag G ε T τ h r q σ = likeAt ag G ε σ τ T r q := by
    intro h hr σ
    have hp := (cellE_perm_single ag G hq hu τ h r).map (fun x => x.prob * likeAt ag G ε σ τ T r x)
    have hm := (cellE_perm_single ag G hq hu τ h r).map Path.prob
    rw [if_pos hr] at hp hm
    unfold cellLike cellMass
    rw [hp.sum_eq, hm.sum_eq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact mul_div_cancel_left₀ _ (Path.prob_pos_of_reachP _ r q hr).ne'
  have hmem : ∀ h, h ∈ pastsE ownerInfo ag G T τ r q ↔ Path.reachP (combine ag G h τ) r q = true := by
    intro h
    rw [mem_pastsE ownerInfo ag G]
    constructor
    · intro hne
      by_contra hr
      have hp := cellE_perm_single ag G hq hu τ h r
      rw [if_neg hr] at hp
      exact hne (List.Perm.eq_nil hp)
    · intro hr he
      have hp := cellE_perm_single ag G hq hu τ h r
      rw [if_pos hr, he] at hp
      exact List.cons_ne_nil _ _ (List.Perm.nil_eq hp).symm
  obtain ⟨h₀, hr₀⟩ := hreach
  unfold riskZ_eodpsuw_Dec
  apply le_antisymm
  · refine lmax_le _ (List.ne_nil_of_mem ((hmem h₀).2 hr₀)) fun h hh => ?_
    have hr := (hmem h).1 hh
    rw [pmin_congr fun _ => hcl h hr _, pmin_congr fun σ => hcl h hr σ]
  · refine le_trans (le_of_eq ?_) (le_lmax _ ((hmem h₀).2 hr₀))
    rw [pmin_congr fun _ => hcl h₀ hr₀ _, pmin_congr fun σ => hcl h₀ hr₀ σ]

/-- and at an unreached one -/
theorem riskZ_eodpsuw_Dec_single_of_not_reach {q : Path T} {y : S.Y} (hq : q.subtree.label? = some y)
    (hu : ∀ x : Path T, x.subtree.label? = some y → x = q) (τ : Profile S) (r : Res T)
    (hreach : ¬ ∃ h, Path.reachP (combine ag G h τ) r q = true) (y' : S.Y) (a : S.Act y') :
    riskZ_eodpsuw_Dec ownerInfo ag G ε T τ r q y' a = 0 := by
  have he : pastsE ownerInfo ag G T τ r q = [] := by
    refine List.eq_nil_iff_forall_not_mem.2 fun h hh => ?_
    rw [mem_pastsE ownerInfo ag G] at hh
    have hp := cellE_perm_single ag G hq hu τ h r
    rw [if_neg fun hr => hreach ⟨h, hr⟩] at hp
    exact hh (List.Perm.eq_nil hp)
  unfold riskZ_eodpsuw_Dec
  rw [he]
  rfl

/-- the commitment excess is nonnegative -/
theorem excess_nonneg (f : Profile S → K) (y' : S.Y) (a : S.Act y') :
    0 ≤ (pmin fun σ => f (Function.update σ y' a)) - pmin f :=
  sub_nonneg.2 (le_pmin fun _ => pmin_le f _)

/-- **eodpsuw is local at complete-information nodes** (of any owner) on trees with positive
probabilities -/
theorem Rf_eodpsuw_local (hwf : T.WF) (hpos : T.PosProb) (q : Path T) {y : S.Y}
    (hq : q.subtree.label? = some y) (hc : T.countLabel y = 1) :
    Rf_eodpsuw ownerInfo ag G ε T q = Rf_eodpsuw ownerInfo ag G ε q.subtree .here := by
  have hu := eq_of_count_one hc hq
  have hu' := eq_here_of_label (hwf.subtree q) hq
  rw [Rf_eodpsuw_eq_lmax ownerInfo ag G ε q hq, Rf_eodpsuw_eq_lmax ownerInfo ag G ε (.here : Path q.subtree) hq]
  refine lmax_congr _ fun a _ => ?_
  -- the value of the subtree at a scenario
  have hsub : ∀ (τ : Profile S) (r' : Res q.subtree),
      riskZ_eodpsuw_Dec ownerInfo ag G ε q.subtree τ r' .here y a =
        (pmin fun σ => like ag G ε (Function.update σ y a) τ q.subtree r') -
          pmin fun σ => like ag G ε σ τ q.subtree r' := fun τ r' =>
    riskZ_eodpsuw_Dec_single_of_reach (T := q.subtree) (q := .here) ag G ε hq hu' τ r' ⟨τ, rfl⟩ y a
  unfold rho_eodpsuw_Dec
  apply le_antisymm
  · refine pmax_le fun τ => rmax_le fun r => ?_
    refine le_trans ?_ (le_pmax_rmax (fun τ r' => riskZ_eodpsuw_Dec ownerInfo ag G ε q.subtree τ r' .here y a)
      τ (r.restrict q))
    rw [hsub]
    by_cases hr : ∃ h, Path.reachP (combine ag G h τ) r q = true
    · exact (riskZ_eodpsuw_Dec_single_of_reach ag G ε hq hu τ r hr y a).le
    · rw [riskZ_eodpsuw_Dec_single_of_not_reach ag G ε hq hu τ r hr y a]
      exact excess_nonneg (fun σ => like ag G ε σ τ q.subtree (r.restrict q)) y a
  · refine pmax_le fun τ => rmax_le fun r' => ?_
    obtain ⟨τ', h, r, hag, hres, hre⟩ := exists_reach_extend ag G q hwf hpos τ r'
    refine le_trans (le_of_eq ?_) (le_pmax_rmax (fun τ r => riskZ_eodpsuw_Dec ownerInfo ag G ε T τ r q y a) τ' r)
    rw [hsub, riskZ_eodpsuw_Dec_single_of_reach ag G ε hq hu τ' r ⟨h, hre⟩ y a]
    unfold likeAt
    rw [hres]
    have hl : ∀ σ, like ag G ε σ τ q.subtree r' = like ag G ε σ τ' q.subtree r' := fun σ =>
      like_congr_labels ag G ε q.subtree (fun z hz => ⟨rfl, (hag z hz).symm⟩) r'
    rw [pmin_congr fun σ => hl (Function.update σ y a), pmin_congr hl]

/-! ### The atom closure: monotonicity at a complete-information root -/

/-- at the root of a tree whose label occurs only there, eodpsuw's forward responsibility of the
fictitious group `M` does not increase when the group grows on the labels below (and is `0`
when the root's label is outside the group) -/
theorem Rf_eodpsuw_root_mono {t : GTree S O K} (hwf : t.WF) {y : S.Y} (ht : t.label? = some y)
    (M M' : Finset S.Y) (hMM : y ∈ M' → y ∈ M ∧ ∀ z ∈ t.decLabels, z ∈ M → z ∈ M') :
    Rf_eodpsuw ownerInfo (agFict ag M') {none} ε t .here ≤ Rf_eodpsuw ownerInfo (agFict ag M) {none} ε t .here := by
  have hu := eq_here_of_label hwf ht
  have hq : (Path.here : Path t).subtree.label? = some y := ht
  rw [Rf_eodpsuw_eq_lmax ownerInfo _ _ ε (.here : Path t) hq, Rf_eodpsuw_eq_lmax ownerInfo _ _ ε (.here : Path t) hq]
  refine lmax_mono _ (List.ne_nil_of_mem (Ix.mem_elems _ (S.act y).default)) fun a _ => ?_
  have hK : ∀ (N : Finset S.Y) (τ : Profile S) (r : Res t),
      riskZ_eodpsuw_Dec ownerInfo (agFict ag N) {none} ε t τ r .here y a =
        (pmin fun σ => like (agFict ag N) {none} ε (Function.update σ y a) τ t r) -
          pmin fun σ => like (agFict ag N) {none} ε σ τ t r := fun N τ r =>
    riskZ_eodpsuw_Dec_single_of_reach (agFict ag N) {none} ε hq hu τ r ⟨τ, rfl⟩ y a
  unfold rho_eodpsuw_Dec
  refine pmax_le fun τ => rmax_le fun r => ?_
  rw [hK M' τ r]
  by_cases hy : y ∈ M'
  · obtain ⟨hyM, hsub⟩ := hMM hy
    obtain ⟨σ0, hσ0⟩ := exists_pmin_eq fun σ => like (agFict ag M') {none} ε σ τ t r
    let τ' : Profile S := fun z => if z ∈ M' then σ0 z else τ z
    refine le_trans ?_ (le_pmax_rmax
      (fun τ r => riskZ_eodpsuw_Dec ownerInfo (agFict ag M) {none} ε t τ r .here y a) τ' r)
    rw [hK M τ' r, hσ0]
    refine sub_le_sub ?_ ?_
    · refine le_pmin fun σ => ?_
      refine le_trans (pmin_le _ (fun z => if z ∈ M then σ z else σ0 z)) (le_of_eq ?_)
      beta_reduce
      refine like_congr_comb ε _ _ _ _ _ _ _ _ t (fun z hz => ?_) r
      simp only [agFict_mem_iff]
      by_cases hzy : z = y
      · rw [hzy]
        simp [hy, hyM]
      · rw [Function.update_of_ne hzy, Function.update_of_ne hzy]
        by_cases hzM : z ∈ M
        · simp [hzM, hsub z hz hzM]
        · by_cases hzM' : z ∈ M' <;> simp [hzM, hzM', τ']
    · refine le_trans (pmin_le _ σ0) (le_of_eq ?_)
      beta_reduce
      refine like_congr_comb ε _ _ _ _ _ _ _ _ t (fun z hz => ?_) r
      simp only [agFict_mem_iff]
      by_cases hzM : z ∈ M
      · simp [hzM, hsub z hz hzM]
      · by_cases hzM' : z ∈ M' <;> simp [hzM, hzM', τ']
  · have h0 : (pmin fun σ => like (agFict ag M') {none} ε (Function.update σ y a) τ t r) =
        pmin fun σ => like (agFict ag M') {none} ε σ τ t r :=
      pmin_congr fun σ => like_congr_comb ε _ _ _ _ _ _ _ _ t (fun z _ => by
        simp only [agFict_mem_iff]
        by_cases hzy : z = y
        · rw [hzy]
          simp [hy]
        · rw [Function.update_of_ne hzy]) r
    rw [h0, sub_self]
    refine le_trans ?_ (le_pmax_rmax
      (fun τ r => riskZ_eodpsuw_Dec ownerInfo (agFict ag M) {none} ε t τ r .here y a) τ r)
    rw [hK M τ r]
    exact excess_nonneg (fun σ => like (agFict ag M) {none} ε σ τ t r) y a

end loc

omit [DecidableEq I] in
theorem nestPairs_subtree : ∀ {t : GTree S O K} (p : Path t) (pr : S.Y × S.Y),
    pr ∈ p.subtree.nestPairs → pr ∈ t.nestPairs
  | _, .here, _, h => h
  | .decision _ _, .cons (.dec a) p, pr, h =>
      List.mem_flatMap.2 ⟨a, Ix.mem_elems _ a, List.mem_append_right _ (nestPairs_subtree p pr h)⟩
  | .ambiguity _ _, .cons (.amb i) p, pr, h =>
      List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, nestPairs_subtree p pr h⟩
  | .chance _ _ _, .cons (.chn i) p, pr, h =>
      List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, nestPairs_subtree p pr h⟩

omit [DecidableEq I] in
/-- the root's label is nested above every other label of the tree -/
theorem nest_root {t : GTree S O K} {y : S.Y} (ht : t.label? = some y) {z : S.Y}
    (hz : z ∈ t.decLabels) (hzy : z ≠ y) : (y, z) ∈ t.nestPairs := by
  cases t with
  | outcome _ => simp [GTree.label?] at ht
  | ambiguity _ _ => simp [GTree.label?] at ht
  | chance _ _ _ => simp [GTree.label?] at ht
  | decision y' child =>
    have hy : y' = y := Option.some.inj ht
    subst hy
    rcases GTree.mem_decLabels_decision.1 hz with h | ⟨a, ha⟩
    · exact absurd h hzy
    · exact List.mem_flatMap.2 ⟨a, Ix.mem_elems _ a,
        List.mem_append_left _ (List.mem_map.2 ⟨z, ha, rfl⟩)⟩

theorem atomSets_subtree {ag : OwnerMap S I} {T : GTree S O K} {G : Group I} (p : Path T)
    {M : Finset S.Y} (hM : M ∈ atomSets ag T G) : M ∈ atomSets ag p.subtree G :=
  mem_atomSets.2 ⟨(mem_atomSets.1 hM).1, fun pr hpr he =>
    (mem_atomSets.1 hM).2 pr (nestPairs_subtree p pr hpr) he⟩

/-! ### (LocPos) -/

/-- **eodpsuw has (LocPos)** -/
theorem eodpsuw_LocPos : (eodpsuw (ownerInfos K)).LocPos := by
  intro I O _ S ag T hT hpos ε _ G p y hy _ hc
  exact Rf_eodpsuw_local ag G ε hT hpos p hy hc

/-- **eodpsuw.t has (LocPos)**: the maximum over the fictitious groups is attained, in the tree
and in the subtree, at the group of all labels of the node's owner -/
theorem eodpsuw_t_LocPos : (eodpsuw_t K).LocPos := by
  intro I O _ S ag T hT hpos ε _ G p y hy hG hc
  have hwfs := hT.subtree p
  show (atomSets ag T G).sup' ⟨∅, empty_mem_atomSets ag T G⟩
      (fun M => Rf_eodpsuw ownerInfo (agFict ag M) {none} ε T p) =
    (atomSets ag p.subtree G).sup' ⟨∅, empty_mem_atomSets ag p.subtree G⟩
      (fun M => Rf_eodpsuw ownerInfo (agFict ag M) {none} ε p.subtree .here)
  rw [Finset.sup'_congr ⟨∅, empty_mem_atomSets ag T G⟩ rfl fun M _ =>
    Rf_eodpsuw_local (agFict ag M) {none} ε hT hpos p hy hc]
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun M hM =>
      Finset.le_sup' (fun M => Rf_eodpsuw ownerInfo (agFict ag M) {none} ε p.subtree .here)
        (atomSets_subtree p hM)
  · refine Finset.sup'_le _ _ fun M' hM' => ?_
    have hM0 : labelsOf ag {ag y} ∈ atomSets ag T G := by
      refine mem_atomSets.2 ⟨fun z hz => ?_, fun pr _ he => ?_⟩
      · rw [mem_labelsOf, Finset.mem_singleton.1 (mem_labelsOf.1 hz)]
        exact hG
      · simp only [mem_labelsOf, Finset.mem_singleton, he]
    refine le_trans ?_ (Finset.le_sup' (fun M => Rf_eodpsuw ownerInfo (agFict ag M) {none} ε p.subtree .here) hM0)
    refine Rf_eodpsuw_root_mono ag ε hwfs hy _ _ fun hyM' => ⟨mem_labelsOf.2 (Finset.mem_singleton_self _),
      fun z hz hz0 => ?_⟩
    have hag : ag z = ag y := Finset.mem_singleton.1 (mem_labelsOf.1 hz0)
    by_cases hzy : z = y
    · rw [hzy]; exact hyM'
    · exact ((mem_atomSets.1 hM').2 (y, z) (nest_root hy hz hzy) hag.symm).1 hyM'

/-- cells of a position whose label has no other position are crisp -/
theorem crispAt_of_unique (ag : OwnerMap S I) (G : Group I) {T : GTree S O K} {q : Path T} {y : S.Y}
    (hq : q.subtree.label? = some y) (hu : ∀ x : Path T, x.subtree.label? = some y → x = q) :
    CrispAt ownerInfo ag G q :=
  crispAt_of_single ownerInfo ag G q.prob
    (fun _ _ _ x hx x' hx' => (hu x ((ownerInfo_mem_cls ag G hq x).1 ((mem_cellE ownerInfo ag G).1 hx).1)).trans
      (hu x' ((ownerInfo_mem_cls ag G hq x').1 ((mem_cellE ownerInfo ag G).1 hx').1)).symm)
    fun _ _ _ x hx => by
      rw [hu x ((ownerInfo_mem_cls ag G hq x).1 ((mem_cellE ownerInfo ag G).1 hx).1)]

/-- **PLW has (LocPos)** (PLW is eodpsuw at complete-information positions) -/
theorem eodksuw_LocPos : (eodksuw (ownerInfos K)).LocPos := by
  intro I O _ S ag T hT hpos ε _ G p y hy _ hc
  show Rf_eodksuw ownerInfo ag G ε T p = Rf_eodksuw ownerInfo ag G ε p.subtree .here
  rw [Rf_eodksuw_eq_of_crisp ownerInfo ag G ε (crispAt_of_unique ag G hy (eq_of_count_one hc hy)),
    Rf_eodksuw_eq_of_crisp ownerInfo ag G ε (crispAt_of_unique (q := (.here : Path p.subtree)) ag G hy
      (eq_here_of_label (hT.subtree p) hy))]
  exact Rf_eodpsuw_local ag G ε hT hpos p hy hc

/-- **PLW.t has (LocPos)** (PLW.t is eodpsuw.t at complete-information positions) -/
theorem eodksuw_t_LocPos : (eodksuw_t K).LocPos := by
  intro I O _ S ag T hT hpos ε _ G p y hy hG hc
  have e : ∀ {t : GTree S O K} (q : Path t), q.subtree.label? = some y →
      (∀ x : Path t, x.subtree.label? = some y → x = q) →
      (eodksuw_t K).Rf S ag t ε G q = (eodpsuw_t K).Rf S ag t ε G q := fun q hq hu =>
    Finset.sup'_congr ⟨∅, empty_mem_atomSets ag _ G⟩ rfl fun M _ =>
      Rf_eodksuw_eq_of_crisp ownerInfo (agFict ag M) {none} ε (crispAt_of_unique (agFict ag M) {none} hq hu)
  rw [e p hy (eq_of_count_one hc hy), e (.here : Path p.subtree) hy (eq_here_of_label (hT.subtree p) hy)]
  exact eodpsuw_t_LocPos S ag T hT hpos ε G p y hy hG hc

/-! ### The trade-off -/

-- `eodpsuw_t_trade_off`: stated over every ordered field in `Results/ClaimsK.lean`

/-- **The same for eodpsuw**, with the unrestricted (IZP), (AMF), (IST) -/
theorem eodpsuw_trade_off :
    (eodpsuw (ownerInfos ℚ)).IZP ∧ (eodpsuw (ownerInfos ℚ)).IOAci ∧ (eodpsuw (ownerInfos ℚ)).FIU ∧
      (eodpsuw (ownerInfos ℚ)).AMF ∧ (eodpsuw (ownerInfos ℚ)).IST ∧ (eodpsuw (ownerInfos ℚ)).MBF ∧
      (eodpsuw (ownerInfos ℚ)).NSRdom ∧ (eodpsuw (ownerInfos ℚ)).LocPos ∧ (eodpsuw (ownerInfos ℚ)).Norm ∧
      (eodpsuw (ownerInfos ℚ)).Reindex ∧ (eodpsuw (ownerInfos ℚ)).Anon ∧ (eodpsuw (ownerInfos ℚ)).ULI ∧
      ¬ (eodpsuw (ownerInfos ℚ)).PContJ :=
  ⟨eodpsuw_IZP, eodpsuw_IOAci, eodpsuw_FIU, eodpsuw_AMF, eodpsuw_IST, eodpsuw_MBF _, eodpsuw_NSRdom, eodpsuw_LocPos,
    eodpsuw_Norm, eodpsuw_Reindex, eodpsuw_Anon, eodpsuw_ULI, fun hP => no_PContJ_IZPn_LocPos_Norm _ hP
      (RF.IZPn_of_IZP _ eodpsuw_IZP) eodpsuw_IOAci eodpsuw_FIU (RF.AMFn_of_AMF _ eodpsuw_AMF)
      (RF.ISTna_of_IST _ eodpsuw_IST) (eodpsuw_MBF _) eodpsuw_NSRdom eodpsuw_LocPos eodpsuw_Norm eodpsuw_Reindex
      eodpsuw_Anon eodpsuw_ULI⟩

end Responsibility

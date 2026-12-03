import Responsibility.Results.ASM
import Responsibility.Results.ForwardF

/-!
# Backward calibration (CALb) and sequential additivity (SEQ)

Two new axioms for backward responsibility (definitions and motivation in
`paper_v2/CALB_SEQ.md`, prototype `prototype/calb_seq.py`).  Not imported in
`Responsibility.lean`; compiles alone with `lake env lean`.

**(CALb)** (`RF.CALb`): at the root `v` of a tree whose only decision node of the group is
`v`, backward responsibility at every outcome below the action `a` is
`max_ζ (P_ζ(ε | a) − min_b P_ζ(ε | b))`, the scenario `ζ = (τ, r)` fixing the non-members'
strategies and the ambiguity resolutions.  (CALb⁰) (`RF.CALb0`) is the lottery case,
`P(ε | a) − min_b P(ε | b)`: (Norm) and (OPR) for backward responsibility in lottery form.

**(SEQ)** (`RF.SEQ`): `T'` is `T` with the subtree `u` at `pw` replaced by the lottery
`u.play σ₀` of a strategy minimising the probability of the event in `u` (a `Graft` with
hole `pw`, `Graft.IsHole`); `u` is rooted at a decision node, has no ambiguity node and only
decision nodes of one member `i`; no information set meets both `u` and the rest; the path
to `u` has no ambiguity node, only decision nodes of `i` and only chance steps of positive
probability (`Path.clean`).  Then (i) backward responsibility outside the hole is kept and
(ii) inside, it is the value at an outcome of the lottery plus the value in `u` taken alone.

Results:
* `RF.CALb_CALb0`; `RF.CALb0_normB`, `RF.CALb0_oprB`: the backward halves of (Norm), (OPR);
* (CALb): `odrsuw_CALb` (odrsuw), `odrsuw_g_CALb` (odrsuw.g), `odrsuw_t_CALb` (odrsuw.t), `odrsuw_i_CALb`
  (odrsuw.i);
* (SEQ): `odrsuw_SEQ` (from `Graft.Rb_odrsuw_seq`, which needs neither the one-member condition nor
  a chance node above the hole), `odrsuw_g_SEQ`, `odrsuw_t_SEQ`; `odrsuw_i_not_SEQ` (odrsuw.i charges the
  first risk of the repeated risk `2p − p²`);
* forcing: `RF.CALb0_SEQ_twoStage` (repeated risk: `p`, `p`, `2p`), `odrsuw_t_twoStage`,
  `RF.CALb0_SEQ_multiple` (Fig. 1(d): `1 − p`, `2 − p`), `RF.CALb0_SEQ_MAR`;
* incompatibility: `no_CALb0_GSM_IGC_IND_chain` ((CALb⁰) against `one_node_two_safe`, which
  needs full (IGC));
* consistency: `odrsuw_t_chain_GSM_IGCminus_ASM_IND_NSRdom_CALb_SEQ`.

The core for variant 6 (`Graft.Rb_odrsuw_back`, `Graft.optCorr_play`, `Graft.pathSum_hole`): along
a graft by an optimal continuation the optima of the group at every decision position outside
the hole are unchanged (`Graft.pmin_likeAt_graft`: the hole played optimally never raises a
likelihood, `Graft.like_hatP_le`), so the per-scenario risks along paths not entering the hole
agree; inside the hole the information classes and likelihoods are those of `u` alone, and
since `u` has one scenario its path sum is a constant added to every scenario's sum.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {S : Sig} {O : Type}

/-! ### Trees without decision nodes of the group -/

section noG
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε]

/-- without decision nodes of the group, the likelihood is that of the world in which every
decision follows the others' profile -/
theorem like_eq_wlike_of_noG (σ τ : Profile S) : ∀ (t : GTree S O K),
    (∀ z ∈ t.decLabels, ag z ∉ G) → ∀ r : Res t, like ag G ε σ τ t r = wlike ε τ t r
  | .outcome _, _, _ => rfl
  | .decision y child, h, r => by
      have hy : ag y ∉ G := h y (GTree.mem_decLabels_decision.2 (Or.inl rfl))
      simp only [like, wlike]
      rw [ite_eq_right hy]
      exact like_eq_wlike_of_noG σ τ (child (τ y))
        (fun z hz => h z (GTree.mem_decLabels_decision.2 (Or.inr ⟨_, hz⟩))) _
  | .ambiguity _ child, h, (i, r) => by
      simp only [like, wlike]
      exact like_eq_wlike_of_noG σ τ (child i)
        (fun z hz => h z (GTree.mem_decLabels_ambiguity.2 ⟨i, hz⟩)) _
  | .chance _ _ child, h, r => by
      simp only [like, wlike]
      congr 1
      exact List.map_congr_left fun i _ => by
        rw [like_eq_wlike_of_noG σ τ (child i)
          (fun z hz => h z (GTree.mem_decLabels_chance.2 ⟨i, hz⟩)) (r i)]

/-- a position in a tree without decision nodes of the group is not one -/
theorem isGdec_false_of_noG {t : GTree S O K} (h : ∀ z ∈ t.decLabels, ag z ∉ G) (x : Path t) :
    x.subtree.isGdec ag G = false := by
  cases hx : x.subtree.isGdec ag G with
  | false => rfl
  | true =>
    obtain ⟨y, child, he, hy⟩ := (GTree.isGdec_eq_true_iff ag G _).1 hx
    have hl : x.subtree.label? = some y := by rw [he]; rfl
    exact absurd hy (h y (GTree.mem_decLabels_of_label x hl))

/-- path sums vanish in a tree without decision nodes of the group -/
theorem pathSum_eq_zero_of_noG {t : GTree S O K} (h : ∀ z ∈ t.decLabels, ag z ∉ G)
    (Δ : (q : Path t) → Step q.subtree → K) (q : Path t) : pathSum ag G t Δ q = 0 := by
  unfold pathSum
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  rw [isGdec_false_of_noG ag G h]
  rfl

/-- the path sum at a path through the root whose subtree has no decision node of the
group -/
theorem pathSum_dec_noG {y : S.Y} {child : S.Act y → GTree S O K}
    (Δ : (q : Path (GTree.decision y child)) → Step q.subtree → K) (a : S.Act y)
    (q : Path (child a)) (h : ∀ z ∈ (child a).decLabels, ag z ∉ G) :
    pathSum ag G (GTree.decision y child) Δ (.cons (.dec a) q) =
      if ag y ∈ G then Δ .here (.dec a) else 0 := by
  unfold pathSum
  simp only [Path.prefixes, List.map_cons, List.sum_cons, List.map_map]
  rw [List.sum_eq_zero, add_zero]
  · simp [GTree.isGdec]
  · intro x hx
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
    simp only [Function.comp, Path.subtree_cons]
    have hf : GTree.isGdec ag G z.1.subtree = false :=
      isGdec_false_of_noG (t := (Step.dec (child := child) a).target) ag G h z.1
    simp only [hf]
    rfl

end noG

/-- the minimum over profiles of a function of the action at one label -/
theorem pmin_act (y : S.Y) (g : S.Act y → K) :
    (pmin fun σ : Profile S => g (σ y)) = lmin g (S.act y).elems := by
  apply le_antisymm
  · obtain ⟨b, -, hb⟩ := exists_lmin_eq g (Ix.elems_ne_nil (S.act y))
    rw [hb]
    have := pmin_le (fun σ : Profile S => g (σ y)) (Function.update S.defaultProfile y b)
    simpa using this
  · exact le_pmin fun σ => lmin_le g (Ix.mem_elems _ (σ y))

theorem pmin_const' (c : K) : (pmin fun _ : Profile S => c) = c :=
  le_antisymm (pmin_le (fun _ => c) S.defaultProfile) (le_pmin fun _ => le_rfl)

/-! ### The axioms -/

namespace RF

variable (R : RF K)

/-- **(CALb) backward calibration**, not in the catalogue: at the root of a well-formed tree
whose root is a decision node of the group and which has no other decision node of the group,
backward responsibility at every outcome below the action `a` is the largest, over the
scenarios (the others' profile `τ`, the resolution `r`), shortfall of `a`:
`P_ζ(ε | a) − min_b P_ζ(ε | b)` -/
def CALb : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (y : S.Y) (child : S.Act y → GTree S O K)
    (ε : Event O) [DecidablePred ε] (G : Group I), (GTree.decision y child).WF → ag y ∈ G →
    (∀ c, ∀ z ∈ (child c).decLabels, ag z ∉ G) → ∀ (a : S.Act y) (q : Path (child a)),
    q.subtree.isOutcome = true →
      R.Rb S ag (.decision y child) ε G (.cons (.dec a) q) =
        pmax fun τ => rmax (.decision y child) fun r =>
          wlike ε τ (child a) (r a) - lmin (fun b => wlike ε τ (child b) (r b)) (S.act y).elems

/-- **(CALb⁰)**, the lottery case of (CALb): at the root of a well-formed tree consisting of
a decision node of the group whose actions lead to lotteries, backward responsibility at
every outcome below `a` is `P(ε | a) − min_b P(ε | b)` -/
def CALb0 : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (y : S.Y) (child : S.Act y → GTree S O K)
    (ε : Event O) [DecidablePred ε] (G : Group I), (GTree.decision y child).WF →
    (∀ c, (child c).isLottery = true) → ag y ∈ G → ∀ (a : S.Act y) (q : Path (child a)),
    q.subtree.isOutcome = true →
      R.Rb S ag (.decision y child) ε G (.cons (.dec a) q) =
        lotP ε (child a) - lmin (fun b => lotP ε (child b)) (S.act y).elems

end RF

theorem GTree.decLabels_of_isLottery : ∀ {t : GTree S O K}, t.isLottery = true → t.decLabels = []
  | .outcome _, _ => rfl
  | .chance ι _ child, h => by
      simp only [GTree.decLabels, List.flatMap_eq_nil_iff]
      exact fun i _ => GTree.decLabels_of_isLottery (GTree.isLottery_chance h i)
  | .decision _ _, h => by simp [GTree.isLottery] at h
  | .ambiguity _ _, h => by simp [GTree.isLottery] at h

namespace RF

variable (R : RF K)

theorem CALb_CALb0 (h : R.CALb) : R.CALb0 := by
  intro I O _ S ag y child ε _ G hwf hlot hy a q hq
  rw [h S ag y child ε G hwf hy (fun c z hz => by
    rw [GTree.decLabels_of_isLottery (hlot c)] at hz; cases hz) a q hq]
  have e : ∀ (τ : Profile S) (r : Res (GTree.decision y child)),
      wlike ε τ (child a) (r a) - lmin (fun b => wlike ε τ (child b) (r b)) (S.act y).elems =
        lotP ε (child a) - lmin (fun b => lotP ε (child b)) (S.act y).elems := by
    intro τ r
    rw [wlike_lottery ε τ _ (hlot a)]
    congr 1
    exact lmin_congr _ fun b _ => wlike_lottery ε τ _ (hlot b) _
  rw [pmax_congr fun τ => rmax_congr fun r => e τ r, ForwardF.rmax_const, ForwardF.pmax_const]

end RF

/-! ### Variant 6 satisfies (CALb) -/

section rf6
variable {I : Type} [DecidableEq I]

/-- the (CALb) value of variant 6, for any group whose only node is the root -/
theorem Rb_odrsuw_calb (ag : OwnerMap S I) (y : S.Y) (child : S.Act y → GTree S O K) (ε : Event O)
    [DecidablePred ε] (G : Group I) (hy : ag y ∈ G)
    (hno : ∀ c, ∀ z ∈ (child c).decLabels, ag z ∉ G) (a : S.Act y) (q : Path (child a)) :
    Rb_odrsuw ownerInfo ag G ε (.decision y child) (.cons (.dec a) q) =
      pmax fun τ => rmax (.decision y child) fun r =>
        wlike ε τ (child a) (r a) - lmin (fun b => wlike ε τ (child b) (r b)) (S.act y).elems := by
  unfold Rb_odrsuw
  refine pmax_congr fun τ => rmax_congr fun r => ?_
  rw [pathSum_dec_noG ag G _ a q (hno a), ite_eq_left hy,
    riskZ_odrsuw_eq_dec ownerInfo ag G ε τ r .here (.dec a) rfl]
  unfold riskZ_odrsuw_Dec
  -- the information class of the root is the root itself
  have hcls : ∀ x ∈ ((ownerInfo : InfoModel I S O K).cls (.decision y child) ag G .here).filter
      (fun q => Path.reachable ag G τ r q), x = .here := by
    intro x hx
    have hx' := (ownerInfo_mem_cls ag G (p := (.here : Path (GTree.decision y child)))
      (y := y) rfl x).1 (List.mem_filter.1 hx).1
    cases x with
    | here => rfl
    | cons s x =>
      cases s with
      | dec b =>
        exact absurd hy (hno b y (GTree.mem_decLabels_of_label x hx'))
  have hmem : (.here : Path (GTree.decision y child)) ∈
      ((ownerInfo : InfoModel I S O K).cls (.decision y child) ag G .here).filter
        (fun q => Path.reachable ag G τ r q) :=
    List.mem_filter.2 ⟨List.mem_cons_self, rfl⟩
  have hl : ∀ x, x ∈ ((ownerInfo : InfoModel I S O K).cls (.decision y child) ag G .here).filter
      (fun q => Path.reachable ag G τ r q) ↔ x ∈ [(.here : Path (GTree.decision y child))] := by
    intro x
    constructor
    · intro h
      rw [hcls x h]
      exact List.mem_singleton_self _
    · intro h
      rw [List.mem_singleton.1 h]
      exact hmem
  rw [lmax_congr_mem _ hl]
  have e1 : ∀ σ : Profile S, likeAt ag G ε (Function.update σ y a) τ (GTree.decision y child) r
      .here = wlike ε τ (child a) (r a) := by
    intro σ
    show like ag G ε _ τ (GTree.decision y child) r = _
    simp only [like]
    rw [ite_eq_left hy, Function.update_self]
    exact like_eq_wlike_of_noG ag G ε _ τ (child a) (hno a) _
  have e2 : ∀ σ : Profile S, likeAt ag G ε σ τ (GTree.decision y child) r .here =
      wlike ε τ (child (σ y)) (r (σ y)) := by
    intro σ
    show like ag G ε _ τ (GTree.decision y child) r = _
    simp only [like]
    rw [ite_eq_left hy]
    exact like_eq_wlike_of_noG ag G ε _ τ _ (hno _) _
  simp only [lmax, List.foldr_nil]
  rw [pmin_congr e1, pmin_congr e2, pmin_const', pmin_act y (fun b => wlike ε τ (child b) (r b))]

theorem odrsuw_CALb : (odrsuw (ownerInfos K)).CALb := by
  intro I O _ S ag y child ε _ G _ hy hno a q _
  exact Rb_odrsuw_calb ag y child ε G hy hno a q

/-- the (CALb) value is nonnegative -/
theorem calb_value_nonneg (y : S.Y) (child : S.Act y → GTree S O K) (ε : Event O)
    [DecidablePred ε] (a : S.Act y) :
    0 ≤ pmax fun τ => rmax (.decision y child) fun r =>
      wlike ε τ (child a) (r a) - lmin (fun b => wlike ε τ (child b) (r b)) (S.act y).elems :=
  le_trans (sub_nonneg.2 (lmin_le (fun b => wlike ε S.defaultProfile (child b)
      (Res.default (GTree.decision y child) b)) (Ix.mem_elems _ a)))
    (le_trans (le_rmax (T := GTree.decision y child) (fun r =>
      wlike ε S.defaultProfile (child a) (r a) -
        lmin (fun b => wlike ε S.defaultProfile (child b) (r b)) (S.act y).elems)
      (Res.default _)) (le_pmax (fun τ => rmax (GTree.decision y child) fun r =>
        wlike ε τ (child a) (r a) - lmin (fun b => wlike ε τ (child b) (r b)) (S.act y).elems)
        S.defaultProfile))

end rf6

/-! ### The atom closure -/

namespace RF

variable (R : RF K)

/-- the atom closure of a function whose (CALb) value holds for every group (here: given as
a hypothesis on `R` for all fictitious groups) satisfies (CALb); the fictitious groups not
owning the root's label have no node in the tree -/
theorem atomClosure_CALb (hc : R.CALb)
    (h0 : ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
      (ε : Event O) [DecidablePred ε] (G : Group I), (∀ z ∈ T.decLabels, ag z ∉ G) →
      ∀ q : Path T, R.Rb S ag T ε G q = 0) :
    R.atomClosure.CALb := by
  intro I O _ S ag y child ε _ G hwf hy hno a q hq
  have hyM : y ∈ labelsOf ag G := mem_labelsOf.2 hy
  apply le_antisymm
  · refine R.atomClosure_Rb_le ag _ ε fun M hM => ?_
    by_cases hyM' : y ∈ M
    · rw [hc S (agFict ag M) y child ε {none} hwf ((agFict_mem_iff ag M y).2 hyM')
        (fun c z hz hzM => hno c z hz (mem_labelsOf.1 ((mem_atomSets.1 hM).1
          ((agFict_mem_iff ag M z).1 hzM)))) a q hq]
    · rw [h0 S (agFict ag M) _ ε {none} (fun z hz hzM => ?_) _]
      · exact calb_value_nonneg y child ε a
      · have hzM' := (agFict_mem_iff ag M z).1 hzM
        rcases GTree.mem_decLabels_decision.1 hz with rfl | ⟨c, hc'⟩
        · exact hyM' hzM'
        · exact hno c z hc' (mem_labelsOf.1 ((mem_atomSets.1 hM).1 hzM'))
  · rw [← hc S (agFict ag (labelsOf ag G)) y child ε {none} hwf
      ((agFict_mem_iff ag _ y).2 hyM)
      (fun c z hz hzM => hno c z hz (mem_labelsOf.1 ((agFict_mem_iff ag _ z).1 hzM))) a q hq]
    exact R.le_atomClosure_Rb ag _ ε (labelsOf_mem_atomSets ag _) _

end RF

/-- variant 6 vanishes on trees without decision nodes of the group -/
theorem Rb_odrsuw_eq_zero_of_noG {I : Type} [DecidableEq I] (ag : OwnerMap S I) (T : GTree S O K)
    (ε : Event O) [DecidablePred ε] (G : Group I) (h : ∀ z ∈ T.decLabels, ag z ∉ G)
    (q : Path T) : Rb_odrsuw ownerInfo ag G ε T q = 0 := by
  unfold Rb_odrsuw
  have e : ∀ τ (r : Res T), pathSum ag G T (riskZ_odrsuw ownerInfo ag G ε T τ r) q = 0 :=
    fun τ r => pathSum_eq_zero_of_noG ag G h _ q
  rw [pmax_congr fun τ => rmax_congr fun r => e τ r, ForwardF.rmax_const, ForwardF.pmax_const]

/-- **odrsuw.t satisfies (CALb)** -/
theorem odrsuw_t_CALb : (odrsuw_t K).CALb :=
  RF.atomClosure_CALb _ odrsuw_CALb fun _ ag T ε _ G h q => Rb_odrsuw_eq_zero_of_noG ag T ε G h q

theorem odrsuw_t_CALb0 : (odrsuw_t K).CALb0 := RF.CALb_CALb0 _ odrsuw_t_CALb

/-! ### Consequences in the paradigmatic situations -/

namespace Examples.MinProb

theorem wf_of (p q : K) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) : (TK p q).WF := by
  have h1 : 0 ≤ 1 - p := by linarith
  have h2 : 0 ≤ 1 - q := by linarith
  simp [TK, TK, GTree.WF, GTree.wfB, GTree.countLabel, positionsWithLabel, Ix.elems, List.finRange,
    hp, hq, h1, h2]
  exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

theorem lotP_A (p : K) :
    lotP ε (GTree.chance (S := Sg) (O := Fin 6) (.fin 1) ![1 - p, p] ![.outcome 2, .outcome 3]) =
      p := by
  simp [lotP, Ix.elems, List.finRange, ε]

theorem lotP_B (q : K) :
    lotP ε (GTree.chance (S := Sg) (O := Fin 6) (.fin 1) ![1 - q, q] ![.outcome 4, .outcome 5]) =
      q := by
  simp [lotP, Ix.elems, List.finRange, ε]

theorem isLottery_child (p q : K) : ∀ c : Fin 2,
    (![GTree.chance (S := Sg) (O := Fin 6) (.fin 1) ![1 - p, p] ![.outcome 2, .outcome 3],
      GTree.chance (.fin 1) ![1 - q, q] ![.outcome 4, .outcome 5]] c).isLottery = true := by
  intro c; fin_cases c <;> rfl

end Examples.MinProb

namespace RF

variable (R : RF K)

open Examples in
/-- (CALb⁰) gives the value of Fig. 1(c) at outcome 5: `q − min(p, q)` -/
theorem CALb0_minProb (h : R.CALb0) (p q : K) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q)
    (hq1 : q ≤ 1) :
    R.Rb MinProb.Sg MinProb.ag (MinProb.TK p q) MinProb.ε MinProb.G (MinProb.v5K p q) =
        q - min q p ∧
      R.Rb MinProb.Sg MinProb.ag (MinProb.TK p q) MinProb.ε MinProb.G (MinProb.v2K p q) =
        p - min q p := by
  have hG : MinProb.ag 0 ∈ MinProb.G := by simp [MinProb.G, MinProb.ag]
  have e := fun a (x : Path _) hx => h MinProb.Sg MinProb.ag 0 _ MinProb.ε MinProb.G
    (MinProb.wf_of p q hp hp1 hq hq1) (MinProb.isLottery_child p q) hG a x hx
  have hmin : lmin (fun b => lotP MinProb.ε (![GTree.chance (S := MinProb.Sg) (.fin 1) ![1 - p, p]
      ![.outcome 2, .outcome 3], GTree.chance (.fin 1) ![1 - q, q] ![.outcome 4, .outcome 5]] b))
      (MinProb.Sg.act 0).elems = min q p := by
    simp [lmin, Ix.elems, List.finRange, MinProb.lotP_A p, MinProb.lotP_B q]
  refine ⟨(e 1 (.cons (.chn 1) .here) rfl).trans ?_, (e 0 (.cons (.chn 0) .here) rfl).trans ?_⟩
  · rw [hmin]
    show lotP MinProb.ε (GTree.chance (S := MinProb.Sg) (O := Fin 6) (.fin 1) ![1 - q, q]
      ![.outcome 4, .outcome 5]) - min q p = _
    rw [MinProb.lotP_B q]
  · rw [hmin]
    show lotP MinProb.ε (GTree.chance (S := MinProb.Sg) (O := Fin 6) (.fin 1) ![1 - p, p]
      ![.outcome 2, .outcome 3]) - min q p = _
    rw [MinProb.lotP_A p]

/-- (CALb⁰) gives the backward half of (Norm) -/
theorem CALb0_normB (h : R.CALb0) :
    R.Rb Examples.MinProb.Sg Examples.MinProb.ag (Examples.MinProb.TK 0 1) Examples.MinProb.ε
        Examples.MinProb.G (Examples.MinProb.v5K 0 1) = 1 ∧
      R.Rb Examples.MinProb.Sg Examples.MinProb.ag (Examples.MinProb.TK 0 1) Examples.MinProb.ε
        Examples.MinProb.G (Examples.MinProb.v2K 0 1) = 0 := by
  obtain ⟨h5, h2⟩ := R.CALb0_minProb h 0 1 le_rfl zero_le_one zero_le_one le_rfl
  exact ⟨h5.trans (by norm_num), h2.trans (by norm_num)⟩

open Examples in
/-- (CALb⁰) gives the backward half of (OPR) -/
theorem CALb0_oprB (h : R.CALb0) : ∀ p q p' q' : K, 0 ≤ p → p < q → q ≤ 1 →
    ((q < q' ∧ q' ≤ 1 ∧ p' = p) ∨ (0 ≤ p' ∧ p' < p ∧ q' = q)) →
    R.Rb MinProb.Sg MinProb.ag (MinProb.TK p q) MinProb.ε MinProb.G (MinProb.v5K p q) <
      R.Rb MinProb.Sg MinProb.ag (MinProb.TK p' q') MinProb.ε MinProb.G (MinProb.v5K p' q') := by
  intro p q p' q' hp hpq hq1 hc
  have hp' : 0 ≤ p' ∧ p' ≤ 1 ∧ 0 ≤ q' ∧ q' ≤ 1 ∧ p' < q' := by
    rcases hc with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  rw [(R.CALb0_minProb h p q hp (by linarith) (by linarith) hq1).1,
    (R.CALb0_minProb h p' q' hp'.1 hp'.2.1 hp'.2.2.1 hp'.2.2.2.1).1,
    min_eq_right hpq.le, min_eq_right hp'.2.2.2.2.le]
  rcases hc with ⟨h1, -, rfl⟩ | ⟨-, h2, rfl⟩ <;> linarith

end RF

open GSMlimit Examples RF.ShootIAT in
/-- **(CALb⁰) against full (IGC).**  The chain, (GSM), (IGC) and (IND) force responsibility
`≥ 1` for the safe action `stop` of the one-node tree `{stop, (go, safe), (go, bad)}`
(`one_node_two_safe`); (CALb⁰) gives it `0` -/
theorem no_CALb0_GSM_IGC_IND_chain (R : RF ℚ) (hcal : R.CALb0) (hO : R.OCon) (hRel : R.Relabel)
    (hI : R.IATdec) (hC : R.CFR) (hA : R.Anon) (hL : R.ULI) (hIOAci : R.IOAci) (hG : R.GSM)
    (hIGC : R.IGC) (hIND : R.IND) : False := by
  have h1 := (one_node_two_safe R hO hRel hI hC hA hL hIOAci hG hIGC hIND).2
  have hlot : ∀ c, ((fun j => Sum.elim (fun c => (childH c).relabel (SgH.addLabelHom _))
      (fun i => (otherH i).relabel (SgH.addLabelHom _)) j :
        SgH'.Act none → GTree SgH' Bool ℚ) c).isLottery = true := by
    intro c
    rcases c with c | c
    · fin_cases c <;> rfl
    · rfl
  have h2 : R.Rb SgH' agH' TH' ε' Finset.univ vstop = 0 := by
    refine (hcal SgH' agH' none _ ε' Finset.univ wfTH' hlot (Finset.mem_univ _) (Sum.inr 0)
      .here rfl).trans ?_
    decide +kernel
  rw [h2] at h1
  norm_num at h1

/-! ## (SEQ): grafts -/

/-- `Graft u u' T T'`: `T'` arises from `T` by replacing some subtrees equal to `u` (the
holes) by `u'` -/
inductive Graft (u u' : GTree S O K) : GTree S O K → GTree S O K → Type
  | here : Graft u u' u u'
  | outcome (o : O) : Graft u u' (.outcome o) (.outcome o)
  | decision (y : S.Y) {child child' : S.Act y → GTree S O K}
      (h : ∀ a, Graft u u' (child a) (child' a)) :
      Graft u u' (.decision y child) (.decision y child')
  | ambiguity (ι : Ix) {child child' : ι.T → GTree S O K}
      (h : ∀ i, Graft u u' (child i) (child' i)) :
      Graft u u' (.ambiguity ι child) (.ambiguity ι child')
  | chance (ι : Ix) (p : ι.T → K) {child child' : ι.T → GTree S O K}
      (h : ∀ i, Graft u u' (child i) (child' i)) :
      Graft u u' (.chance ι p child) (.chance ι p child')

namespace Graft

variable {u u' : GTree S O K}

/-- positions of the new tree mapped to the old tree (positions inside a hole go to the hole) -/
def back : {T T' : GTree S O K} → Graft u u' T T' → Path T' → Path T
  | _, _, .here, _ => .here
  | _, _, .outcome _, _ => .here
  | _, _, .decision _ _, .here => .here
  | _, _, .decision _ h, .cons (.dec a) q => .cons (.dec a) ((h a).back q)
  | _, _, .ambiguity _ _, .here => .here
  | _, _, .ambiguity _ h, .cons (.amb i) q => .cons (.amb i) ((h i).back q)
  | _, _, .chance _ _ _, .here => .here
  | _, _, .chance _ _ h, .cons (.chn i) q => .cons (.chn i) ((h i).back q)

/-- the position lies outside the holes -/
def out : {T T' : GTree S O K} → Graft u u' T T' → Path T' → Bool
  | _, _, .here, _ => false
  | _, _, .outcome _, _ => true
  | _, _, .decision _ _, .here => true
  | _, _, .decision _ h, .cons (.dec a) q => (h a).out q
  | _, _, .ambiguity _ _, .here => true
  | _, _, .ambiguity _ h, .cons (.amb i) q => (h i).out q
  | _, _, .chance _ _ _, .here => true
  | _, _, .chance _ _ h, .cons (.chn i) q => (h i).out q

/-- the path does not enter a hole (it may end at the root of one) -/
def outP : {T T' : GTree S O K} → Graft u u' T T' → Path T' → Bool
  | _, _, .here, .here => true
  | _, _, .here, .cons _ _ => false
  | _, _, .outcome _, _ => true
  | _, _, .decision _ _, .here => true
  | _, _, .decision _ h, .cons (.dec a) q => (h a).outP q
  | _, _, .ambiguity _ _, .here => true
  | _, _, .ambiguity _ h, .cons (.amb i) q => (h i).outP q
  | _, _, .chance _ _ _, .here => true
  | _, _, .chance _ _ h, .cons (.chn i) q => (h i).outP q

/-- `p` and `p'` lead to corresponding holes -/
inductive IsHole : {T T' : GTree S O K} → Graft u u' T T' → Path T → Path T' → Prop
  | here : IsHole .here .here .here
  | decision {y : S.Y} {child child' : S.Act y → GTree S O K}
      {h : ∀ a, Graft u u' (child a) (child' a)} (a : S.Act y) {p : Path (child a)}
      {p' : Path (child' a)} (hp : IsHole (h a) p p') :
      IsHole (.decision y h) (.cons (.dec a) p) (.cons (.dec a) p')
  | ambiguity {ι : Ix} {child child' : ι.T → GTree S O K}
      {h : ∀ i, Graft u u' (child i) (child' i)} (i : ι.T) {p : Path (child i)}
      {p' : Path (child' i)} (hp : IsHole (h i) p p') :
      IsHole (.ambiguity ι h) (.cons (.amb i) p) (.cons (.amb i) p')
  | chance {ι : Ix} {pr : ι.T → K} {child child' : ι.T → GTree S O K}
      {h : ∀ i, Graft u u' (child i) (child' i)} (i : ι.T) {p : Path (child i)}
      {p' : Path (child' i)} (hp : IsHole (h i) p p') :
      IsHole (.chance ι pr h) (.cons (.chn i) p) (.cons (.chn i) p')

/-- resolutions agreeing outside the holes -/
def RelRes : {T T' : GTree S O K} → Graft u u' T T' → Res T → Res T' → Prop
  | _, _, .here, _, _ => True
  | _, _, .outcome _, _, _ => True
  | _, _, .decision _ h, r, r' => ∀ a, RelRes (h a) (r a) (r' a)
  | _, _, .ambiguity _ h, (i, r), (i', r') => i = i' ∧ ∀ j, RelRes (h j) (r j) (r' j)
  | _, _, .chance _ _ h, r, r' => ∀ j, RelRes (h j) (r j) (r' j)

theorem relRes_fwd : ∀ {T T' : GTree S O K} (g : Graft u u' T T') (r : Res T),
    ∃ r', g.RelRes r r'
  | _, _, .here, _ => ⟨Res.default _, trivial⟩
  | _, _, .outcome _, _ => ⟨(), trivial⟩
  | _, _, .decision _ h, r => ⟨fun a => (relRes_fwd (h a) (r a)).choose,
      fun a => (relRes_fwd (h a) (r a)).choose_spec⟩
  | _, _, .ambiguity _ h, (i, r) => ⟨(i, fun j => (relRes_fwd (h j) (r j)).choose),
      rfl, fun j => (relRes_fwd (h j) (r j)).choose_spec⟩
  | _, _, .chance _ _ h, r => ⟨fun j => (relRes_fwd (h j) (r j)).choose,
      fun j => (relRes_fwd (h j) (r j)).choose_spec⟩

theorem relRes_bwd : ∀ {T T' : GTree S O K} (g : Graft u u' T T') (r' : Res T'),
    ∃ r, g.RelRes r r'
  | _, _, .here, _ => ⟨Res.default _, trivial⟩
  | _, _, .outcome _, _ => ⟨(), trivial⟩
  | _, _, .decision _ h, r' => ⟨fun a => (relRes_bwd (h a) (r' a)).choose,
      fun a => (relRes_bwd (h a) (r' a)).choose_spec⟩
  | _, _, .ambiguity _ h, (i, r') => ⟨(i, fun j => (relRes_bwd (h j) (r' j)).choose),
      rfl, fun j => (relRes_bwd (h j) (r' j)).choose_spec⟩
  | _, _, .chance _ _ h, r' => ⟨fun j => (relRes_bwd (h j) (r' j)).choose,
      fun j => (relRes_bwd (h j) (r' j)).choose_spec⟩

theorem out_outP : ∀ {T T' : GTree S O K} (g : Graft u u' T T') (x : Path T'),
    g.out x = true → g.outP x = true
  | _, _, .here, _, h => by simp [out] at h
  | _, _, .outcome _, _, _ => rfl
  | _, _, .decision _ _, .here, _ => rfl
  | _, _, .decision _ hc, .cons (.dec a) q, h => out_outP (hc a) q h
  | _, _, .ambiguity _ _, .here, _ => rfl
  | _, _, .ambiguity _ hc, .cons (.amb i) q, h => out_outP (hc i) q h
  | _, _, .chance _ _ _, .here, _ => rfl
  | _, _, .chance _ _ hc, .cons (.chn i) q, h => out_outP (hc i) q h

/-- the label is kept outside the holes -/
theorem label_back : ∀ {T T' : GTree S O K} (g : Graft u u' T T') (x : Path T'),
    g.out x = true → (g.back x).subtree.label? = x.subtree.label?
  | _, _, .here, _, h => by simp [out] at h
  | _, _, .outcome _, .here, _ => rfl
  | _, _, .decision _ _, .here, _ => rfl
  | _, _, .decision _ hc, .cons (.dec a) q, h => label_back (hc a) q h
  | _, _, .ambiguity _ _, .here, _ => rfl
  | _, _, .ambiguity _ hc, .cons (.amb i) q, h => label_back (hc i) q h
  | _, _, .chance _ _ _, .here, _ => rfl
  | _, _, .chance _ _ hc, .cons (.chn i) q, h => label_back (hc i) q h

end Graft

/-! ### Positions, reachability and path sums along a graft -/

theorem lmax_map {α β : Type} (f : β → K) (g : α → β) (l : List α) :
    lmax f (l.map g) = lmax (f ∘ g) l := by
  cases l with
  | nil => rfl
  | cons a l =>
    simp only [List.map_cons, lmax]
    induction l with
    | nil => rfl
    | cons b l ih => simp only [List.map_cons, List.foldr_cons, ih, Function.comp]

theorem ownerInfo_cls_label' {I : Type} [DecidableEq I] {T : GTree S O K} (ag : OwnerMap S I)
    (G : Group I) {p q : Path T} (hq : q ∈ (ownerInfo (I := I) (S := S) (O := O) (K := K)).cls T ag G p)
    {y : S.Y} (hy : p.subtree.label? = some y) : q.subtree.label? = some y := by
  simp only [ownerInfo, hy, List.mem_cons] at hq
  rcases hq with rfl | hq
  · exact hy
  · exact (mem_positionsWithLabel y q).1 hq

/-- path sums through a step at the root, with the subtree path typed by the child -/
theorem pathSum_cons_dec {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) {y : S.Y}
    {child : S.Act y → GTree S O K} (Δ : (q : Path (GTree.decision y child)) → Step q.subtree → K)
    (a : S.Act y) (q : Path (child a)) :
    pathSum ag G (GTree.decision y child) Δ (.cons (.dec a) q) =
      (if ag y ∈ G then Δ .here (.dec a) else 0) +
        pathSum ag G (child a) (fun x s => Δ (.cons (.dec a) x) s) q := by
  refine (pathSum_cons ag G Δ (.dec a) q).trans ?_
  simp only [GTree.isGdec, decide_eq_true_eq]
  rfl

theorem pathSum_cons_amb {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) {ι : Ix}
    {child : ι.T → GTree S O K} (Δ : (q : Path (GTree.ambiguity ι child)) → Step q.subtree → K)
    (i : ι.T) (q : Path (child i)) :
    pathSum ag G (GTree.ambiguity ι child) Δ (.cons (.amb i) q) =
      pathSum ag G (child i) (fun x s => Δ (.cons (.amb i) x) s) q := by
  refine (pathSum_cons ag G Δ (.amb i) q).trans ?_
  simp only [GTree.isGdec, Bool.false_eq_true, ↓reduceIte, zero_add]
  rfl

theorem pathSum_cons_chn {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) {ι : Ix}
    {p : ι.T → K} {child : ι.T → GTree S O K}
    (Δ : (q : Path (GTree.chance ι p child)) → Step q.subtree → K) (i : ι.T) (q : Path (child i)) :
    pathSum ag G (GTree.chance ι p child) Δ (.cons (.chn i) q) =
      pathSum ag G (child i) (fun x s => Δ (.cons (.chn i) x) s) q := by
  refine (pathSum_cons ag G Δ (.chn i) q).trans ?_
  simp only [GTree.isGdec, Bool.false_eq_true, ↓reduceIte, zero_add]
  rfl

theorem map_map_eq {α β γ δ : Type} (f : β → γ) (g : α → β) (f' : δ → γ) (g' : α → δ)
    (h : ∀ x, f (g x) = f' (g' x)) (l : List α) : (l.map g).map f = (l.map g').map f' := by
  simp only [List.map_map]
  exact List.map_congr_left fun x _ => h x

theorem positionsWithLabel_eq_nil {z : S.Y} {t : GTree S O K} (h : z ∉ t.decLabels) :
    positionsWithLabel z t = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun x hx =>
    h (GTree.mem_decLabels_of_label x ((mem_positionsWithLabel z x).1 hx))

namespace Graft

variable {u u' : GTree S O K}

section reach
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (τ : Profile S)

theorem reach_back : ∀ {T T' : GTree S O K} (g : Graft u u' T T') (x : Path T') (r : Res T)
    (r' : Res T'), g.out x = true → g.RelRes r r' →
    Path.reachable ag G τ r (g.back x) = Path.reachable ag G τ r' x
  | _, _, .here, _, _, _, h, _ => by simp [out] at h
  | _, _, .outcome _, .here, _, _, _, _ => rfl
  | _, _, .decision _ _, .here, _, _, _, _ => rfl
  | _, _, .decision _ hc, .cons (.dec a) q, r, r', h, hrel => by
      show ((_ || _) && Path.reachable ag G τ (r a) ((hc a).back q)) =
        ((_ || _) && Path.reachable ag G τ (r' a) q)
      rw [reach_back (hc a) q (r a) (r' a) h (hrel a)]
  | _, _, .ambiguity _ _, .here, _, _, _, _ => rfl
  | _, _, .ambiguity _ hc, .cons (.amb j) q, (i, r), (i', r'), h, hrel => by
      obtain ⟨rfl, hrel⟩ := hrel
      show (decide (i = j) && Path.reachable ag G τ (r j) ((hc j).back q)) =
        (decide (i = j) && Path.reachable ag G τ (r' j) q)
      rw [reach_back (hc j) q (r j) (r' j) h (hrel j)]
  | _, _, .chance _ _ _, .here, _, _, _, _ => rfl
  | _, _, .chance _ _ hc, .cons (.chn j) q, r, r', h, hrel => by
      show (decide _ && Path.reachable ag G τ (r j) ((hc j).back q)) =
        (decide _ && Path.reachable ag G τ (r' j) q)
      rw [reach_back (hc j) q (r j) (r' j) h (hrel j)]

end reach

/-- the positions of a label not occurring in the holes correspond -/
theorem positionsWithLabel_back {z : S.Y} (hz : z ∉ u.decLabels) (hu' : u'.decLabels = []) :
    ∀ {T T' : GTree S O K} (g : Graft u u' T T'),
      positionsWithLabel z T = (positionsWithLabel z T').map g.back
  | _, _, .here => by
      rw [positionsWithLabel_eq_nil hz, positionsWithLabel_eq_nil (by rw [hu']; simp)]; rfl
  | _, _, .outcome _ => rfl
  | _, _, .decision y hc => by
      simp only [positionsWithLabel, List.map_append, List.map_flatMap]
      congr 1
      · split_ifs <;> rfl
      · refine List.flatMap_congr fun a _ => ?_
        refine (congrArg (List.map (Path.cons (t := GTree.decision y _) (.dec a)))
          (positionsWithLabel_back hz hu' (hc a))).trans ?_
        refine map_map_eq _ _ _ _ ?_ _
        intro x; rfl
  | _, _, .ambiguity ι hc => by
      simp only [positionsWithLabel, List.map_flatMap]
      refine List.flatMap_congr fun i _ => ?_
      refine (congrArg (List.map (Path.cons (t := GTree.ambiguity ι _) (.amb i)))
        (positionsWithLabel_back hz hu' (hc i))).trans ?_
      refine map_map_eq _ _ _ _ ?_ _
      intro x; rfl
  | _, _, .chance ι p hc => by
      simp only [positionsWithLabel, List.map_flatMap]
      refine List.flatMap_congr fun i _ => ?_
      refine (congrArg (List.map (Path.cons (t := GTree.chance ι p _) (.chn i)))
        (positionsWithLabel_back hz hu' (hc i))).trans ?_
      refine map_map_eq _ _ _ _ ?_ _
      intro x; rfl

/-- a decision position of the new tree lies outside the holes if `u'` has no decision node -/
theorem out_of_label (hu' : u'.decLabels = []) : ∀ {T T' : GTree S O K} (g : Graft u u' T T')
    (x : Path T') {z : S.Y}, x.subtree.label? = some z → g.out x = true
  | _, _, .here, x, _, hx => by
      have := GTree.mem_decLabels_of_label x hx
      rw [hu'] at this; cases this
  | _, _, .outcome _, _, _, _ => rfl
  | _, _, .decision _ _, .here, _, _ => rfl
  | _, _, .decision _ hc, .cons (.dec a) q, _, hx => out_of_label hu' (hc a) q hx
  | _, _, .ambiguity _ _, .here, _, _ => rfl
  | _, _, .ambiguity _ hc, .cons (.amb i) q, _, hx => out_of_label hu' (hc i) q hx
  | _, _, .chance _ _ _, .here, _, _ => rfl
  | _, _, .chance _ _ hc, .cons (.chn i) q, _, hx => out_of_label hu' (hc i) q hx

section risk
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε]

/-- the per-scenario risk at corresponding positions agrees if the optima agree at the
members of the information class -/
theorem riskZ_odrsuw_Dec_back {T T' : GTree S O K} (g : Graft u u' T T') (hu' : u'.decLabels = [])
    (x : Path T') {z : S.Y} (hx : x.subtree.label? = some z) (hz : z ∉ u.decLabels)
    (τ : Profile S) (r : Res T) (r' : Res T') (hrel : g.RelRes r r') (y : S.Y) (a : S.Act y)
    (H : ∀ x' : Path T', x'.subtree.label? = some z →
      ((pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T' r' x') =
          pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r (g.back x')) ∧
        ((pmin fun σ => likeAt ag G ε σ τ T' r' x') =
          pmin fun σ => likeAt ag G ε σ τ T r (g.back x'))) :
    riskZ_odrsuw_Dec ownerInfo ag G ε τ r (g.back x) y a = riskZ_odrsuw_Dec ownerInfo ag G ε τ r' x y a := by
  unfold riskZ_odrsuw_Dec
  have hx' : (g.back x).subtree.label? = some z := by rw [label_back g x (out_of_label hu' g x hx), hx]
  have hcls : (ownerInfo : InfoModel I S O K).cls T ag G (g.back x) =
      ((ownerInfo : InfoModel I S O K).cls T' ag G x).map g.back := by
    simp only [ownerInfo, hx, hx', List.map_cons, positionsWithLabel_back hz hu' g]
  have hmem : ∀ x' ∈ (ownerInfo : InfoModel I S O K).cls T' ag G x, x'.subtree.label? = some z :=
    fun x' hm => ownerInfo_cls_label' ag G hm hx
  rw [hcls, List.filter_map, lmax_map]
  have hf : ((ownerInfo : InfoModel I S O K).cls T' ag G x).filter
      ((fun q => Path.reachable ag G τ r q) ∘ g.back) =
      ((ownerInfo : InfoModel I S O K).cls T' ag G x).filter fun q => Path.reachable ag G τ r' q := by
    refine List.filter_congr fun x' hm => ?_
    exact reach_back ag G τ g x' r r' (out_of_label hu' g x' (hmem x' hm)) hrel
  rw [hf]
  refine lmax_congr _ fun x' hm => ?_
  have hm' := hmem x' (List.mem_filter.1 hm).1
  simp only [Function.comp]
  rw [(H x' hm').1, (H x' hm').2]

end risk

/-- path sums along a path not entering a hole correspond -/
theorem pathSum_back {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) :
    ∀ {T T' : GTree S O K} (g : Graft u u' T T') (Δ : (q : Path T) → Step q.subtree → K)
    (Δ' : (q : Path T') → Step q.subtree → K) (q : Path T'), g.outP q = true →
    (∀ (x : Path T') (s : Step (g.back x).subtree) (s' : Step x.subtree), g.out x = true →
      s.actAt = s'.actAt → (g.back x).subtree.isGdec ag G = true → Δ (g.back x) s = Δ' x s') →
    pathSum ag G T Δ (g.back q) = pathSum ag G T' Δ' q
  | _, _, .here, _, _, .here, _, _ => rfl
  | _, _, .here, _, _, .cons _ _, h, _ => by simp [outP] at h
  | _, _, .outcome _, _, _, .here, _, _ => rfl
  | _, _, .decision _ _, _, _, .here, _, _ => rfl
  | _, _, .decision y hc, Δ, Δ', .cons (.dec a) q, h, hΔ => by
      have e1 := pathSum_cons_dec ag G Δ a ((hc a).back q)
      have e2 := pathSum_cons_dec ag G Δ' a q
      refine e1.trans (Eq.trans ?_ e2.symm)
      congr 1
      · split_ifs with hy
        · exact hΔ .here (.dec a) (.dec a) rfl rfl
            (by show GTree.isGdec ag G (GTree.decision y _) = true; simp [GTree.isGdec, hy])
        · rfl
      · exact pathSum_back ag G (hc a) _ _ q h fun x s s' hx hs hg =>
          hΔ (.cons (.dec a) x) s s' hx hs hg
  | _, _, .ambiguity _ _, _, _, .here, _, _ => rfl
  | _, _, .ambiguity ι hc, Δ, Δ', .cons (.amb i) q, h, hΔ => by
      refine (pathSum_cons_amb ag G Δ i ((hc i).back q)).trans
        (Eq.trans ?_ (pathSum_cons_amb ag G Δ' i q).symm)
      exact pathSum_back ag G (hc i) _ _ q h fun x s s' hx hs hg =>
          hΔ (.cons (.amb i) x) s s' hx hs hg
  | _, _, .chance _ _ _, _, _, .here, _, _ => rfl
  | _, _, .chance ι p hc, Δ, Δ', .cons (.chn i) q, h, hΔ => by
      refine (pathSum_cons_chn ag G Δ i ((hc i).back q)).trans
        (Eq.trans ?_ (pathSum_cons_chn ag G Δ' i q).symm)
      exact pathSum_back ag G (hc i) _ _ q h fun x s s' hx hs hg =>
          hΔ (.cons (.chn i) x) s s' hx hs hg

end Graft

namespace Graft

variable {u u' : GTree S O K}

section inv
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε]

/-- the optima of the group agree at corresponding decision positions of the group, with and
without the commitment to an action of the position -/
def OptCorr {T T' : GTree S O K} (g : Graft u u' T T') : Prop :=
  ∀ (x : Path T') (z : S.Y), x.subtree.label? = some z → ag z ∈ G →
    ∀ (τ : Profile S) (r : Res T) (r' : Res T'), g.RelRes r r' → ∀ a : S.Act z,
      ((pmin fun σ => likeAt ag G ε (Function.update σ z a) τ T' r' x) =
          pmin fun σ => likeAt ag G ε (Function.update σ z a) τ T r (g.back x)) ∧
        ((pmin fun σ => likeAt ag G ε σ τ T' r' x) =
          pmin fun σ => likeAt ag G ε σ τ T r (g.back x))

variable {ag G ε}

theorem riskZ_odrsuw_back {T T' : GTree S O K} (g : Graft u u' T T') (hu' : u'.decLabels = [])
    (hctx : ∀ z ∈ T'.decLabels, z ∉ u.decLabels) (H : g.OptCorr ag G ε) (τ : Profile S)
    (r : Res T) (r' : Res T') (hrel : g.RelRes r r') (x : Path T')
    (s : Step (g.back x).subtree) (s' : Step x.subtree) (hx : g.out x = true)
    (hs : s.actAt = s'.actAt) (hg : (g.back x).subtree.isGdec ag G = true) :
    riskZ_odrsuw ownerInfo ag G ε T τ r (g.back x) s = riskZ_odrsuw ownerInfo ag G ε T' τ r' x s' := by
  obtain ⟨z, child, he, hzG⟩ := (GTree.isGdec_eq_true_iff ag G _).1 hg
  have hlab : x.subtree.label? = some z := by rw [← label_back g x hx, he]; rfl
  cases h' : s'.actAt with
  | none =>
    rw [riskZ_odrsuw_eq_zero_of_actAt_none _ _ _ _ _ _ _ _ (hs.trans h'),
      riskZ_odrsuw_eq_zero_of_actAt_none _ _ _ _ _ _ _ _ h']
  | some ya =>
    obtain ⟨y, a⟩ := ya
    have hy : y = z := by
      have := Step.label_of_actAt s' h'
      rw [hlab] at this
      exact (Option.some.inj this).symm
    subst hy
    rw [riskZ_odrsuw_eq_dec _ _ _ _ _ _ _ _ (hs.trans h'), riskZ_odrsuw_eq_dec _ _ _ _ _ _ _ _ h']
    exact riskZ_odrsuw_Dec_back ag G ε g hu' x hlab (hctx y (GTree.mem_decLabels_of_label x hlab))
      τ r r' hrel y a fun x' hx' => H x' y hx' hzG τ r r' hrel a

/-- **Invariance of variant 6 along a graft**: if the optima agree at corresponding decision
positions of the group, backward responsibility at positions not entering a hole is kept -/
theorem Rb_odrsuw_back {T T' : GTree S O K} (g : Graft u u' T T') (hu' : u'.decLabels = [])
    (hctx : ∀ z ∈ T'.decLabels, z ∉ u.decLabels) (H : g.OptCorr ag G ε) (q : Path T')
    (hq : g.outP q = true) :
    Rb_odrsuw ownerInfo ag G ε T (g.back q) = Rb_odrsuw ownerInfo ag G ε T' q := by
  unfold Rb_odrsuw
  refine pmax_congr fun τ => le_antisymm ?_ ?_
  · refine rmax_le fun r => ?_
    obtain ⟨r', hrel⟩ := g.relRes_fwd r
    rw [pathSum_back ag G g _ _ q hq fun x s s' hx hs hg =>
      riskZ_odrsuw_back g hu' hctx H τ r r' hrel x s s' hx hs hg]
    exact le_rmax (fun r' => pathSum ag G T' (riskZ_odrsuw ownerInfo ag G ε T' τ r') q) r'
  · refine rmax_le fun r' => ?_
    obtain ⟨r, hrel⟩ := g.relRes_bwd r'
    rw [← pathSum_back ag G g _ _ q hq fun x s s' hx hs hg =>
      riskZ_odrsuw_back g hu' hctx H τ r r' hrel x s s' hx hs hg]
    exact le_rmax (fun r => pathSum ag G T (riskZ_odrsuw ownerInfo ag G ε T τ r) (g.back q)) r

end inv

end Graft

/-! ### Playing a strategy: the lottery of the optimal continuation -/

/-- `t` played by the profile `w`: every decision node replaced by the subtree of its action -/
def GTree.play (w : Profile S) : GTree S O K → GTree S O K
  | .outcome o => .outcome o
  | .decision y child => (child (w y)).play w
  | .ambiguity ι child => .ambiguity ι fun i => (child i).play w
  | .chance ι p child => .chance ι p fun i => (child i).play w

/-- `t` has no ambiguity node -/
def GTree.ambFree {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] : GTree S O K → Bool
  | .outcome _ => true
  | .decision y child => (S.act y).elems.all fun a => (child a).ambFree
  | .ambiguity _ _ => false
  | .chance ι _ child => ι.elems.all fun i => (child i).ambFree

theorem GTree.ambFree_decision {y : S.Y} {child : S.Act y → GTree S O K}
    (h : (GTree.decision y child).ambFree = true) (a : S.Act y) : (child a).ambFree = true := by
  simp only [GTree.ambFree, List.all_eq_true] at h
  exact h a (Ix.mem_elems _ a)

theorem GTree.ambFree_chance {ι : Ix} {p : ι.T → K} {child : ι.T → GTree S O K}
    (h : (GTree.chance ι p child).ambFree = true) (i : ι.T) : (child i).ambFree = true := by
  simp only [GTree.ambFree, List.all_eq_true] at h
  exact h i (Ix.mem_elems _ i)

theorem GTree.decLabels_play (w : Profile S) : ∀ t : GTree S O K, (t.play w).decLabels = []
  | .outcome _ => rfl
  | .decision y child => GTree.decLabels_play w (child (w y))
  | .ambiguity ι child => by
      simp only [GTree.play, GTree.decLabels, List.flatMap_eq_nil_iff]
      exact fun i _ => GTree.decLabels_play w (child i)
  | .chance ι p child => by
      simp only [GTree.play, GTree.decLabels, List.flatMap_eq_nil_iff]
      exact fun i _ => GTree.decLabels_play w (child i)

theorem GTree.isLottery_play (w : Profile S) : ∀ t : GTree S O K, t.ambFree = true →
    (t.play w).isLottery = true
  | .outcome _, _ => rfl
  | .decision y child, h => GTree.isLottery_play w (child (w y)) (GTree.ambFree_decision h _)
  | .ambiguity _ _, h => by simp [GTree.ambFree] at h
  | .chance ι p child, h => by
      simp only [GTree.play, GTree.isLottery, List.all_eq_true]
      exact fun i _ => GTree.isLottery_play w (child i) (GTree.ambFree_chance h i)

theorem wlike_play (ε : Event O) [DecidablePred ε] (w : Profile S) : ∀ (t : GTree S O K),
    t.ambFree = true → ∀ r : Res t, wlike ε w t r = lotP ε (t.play w)
  | .outcome _, _, _ => rfl
  | .decision y child, h, r => wlike_play ε w (child (w y)) (GTree.ambFree_decision h _) _
  | .ambiguity _ _, h, _ => by simp [GTree.ambFree] at h
  | .chance ι p child, h, r => by
      simp only [wlike, GTree.play, lotP]
      congr 1
      exact List.map_congr_left fun i _ => by
        rw [wlike_play ε w (child i) (GTree.ambFree_chance h i) (r i)]

theorem wlike_congr (ε : Event O) [DecidablePred ε] (w w' : Profile S) : ∀ (t : GTree S O K),
    (∀ z ∈ t.decLabels, w z = w' z) → ∀ r : Res t, wlike ε w t r = wlike ε w' t r
  | .outcome _, _, _ => rfl
  | .decision y child, h, r => by
      simp only [wlike]
      rw [h y (GTree.mem_decLabels_decision.2 (Or.inl rfl))]
      exact wlike_congr ε w w' (child (w' y))
        (fun z hz => h z (GTree.mem_decLabels_decision.2 (Or.inr ⟨_, hz⟩))) _
  | .ambiguity _ child, h, (i, r) => by
      simp only [wlike]
      exact wlike_congr ε w w' (child i) (fun z hz => h z (GTree.mem_decLabels_ambiguity.2 ⟨i, hz⟩)) _
  | .chance _ _ child, h, r => by
      simp only [wlike]
      congr 1
      exact List.map_congr_left fun i _ => by
        rw [wlike_congr ε w w' (child i)
          (fun z hz => h z (GTree.mem_decLabels_chance.2 ⟨i, hz⟩)) (r i)]

section allG
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε]

/-- with every decision node owned by the group, the likelihood is that of the world in which
every decision follows the group's profile -/
theorem like_eq_wlike_of_allG (σ τ : Profile S) : ∀ (t : GTree S O K),
    (∀ z ∈ t.decLabels, ag z ∈ G) → ∀ r : Res t, like ag G ε σ τ t r = wlike ε σ t r
  | .outcome _, _, _ => rfl
  | .decision y child, h, r => by
      have hy : ag y ∈ G := h y (GTree.mem_decLabels_decision.2 (Or.inl rfl))
      simp only [like, wlike]
      rw [ite_eq_left hy]
      exact like_eq_wlike_of_allG σ τ (child (σ y))
        (fun z hz => h z (GTree.mem_decLabels_decision.2 (Or.inr ⟨_, hz⟩))) _
  | .ambiguity _ child, h, (i, r) => by
      simp only [like, wlike]
      exact like_eq_wlike_of_allG σ τ (child i)
        (fun z hz => h z (GTree.mem_decLabels_ambiguity.2 ⟨i, hz⟩)) _
  | .chance _ _ child, h, r => by
      simp only [like, wlike]
      congr 1
      exact List.map_congr_left fun i _ => by
        rw [like_eq_wlike_of_allG σ τ (child i)
          (fun z hz => h z (GTree.mem_decLabels_chance.2 ⟨i, hz⟩)) (r i)]

theorem like_lottery (σ τ : Profile S) {t : GTree S O K} (h : t.isLottery = true) (r : Res t) :
    like ag G ε σ τ t r = lotP ε t := by
  rw [like_eq_wlike_of_noG ag G ε σ τ t (fun z hz => by
    rw [GTree.decLabels_of_isLottery h] at hz; cases hz) r, wlike_lottery ε τ t h r]

end allG

/-! ### Optima along a graft by an optimal continuation -/

/-- the profile `σ` with the labels in `L` played by `σ₀` -/
def hatP (σ₀ : Profile S) (L : List S.Y) (σ : Profile S) : Profile S :=
  fun z => if z ∈ L then σ₀ z else σ z

theorem hatP_update (σ₀ : Profile S) (L : List S.Y) (σ : Profile S) {y : S.Y} (hy : y ∉ L)
    (a : S.Act y) : hatP σ₀ L (Function.update σ y a) = Function.update (hatP σ₀ L σ) y a := by
  funext z
  by_cases hz : z = y
  · subst hz
    simp [hatP, hy]
  · simp [hatP, Function.update_of_ne hz]

namespace Graft

section opt
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] {u : GTree S O K} (σ₀ : Profile S)

/-- in the new tree, a profile plays as in the old tree with the holes played optimally -/
theorem like_graft (hamb : u.ambFree = true) (hG : ∀ z ∈ u.decLabels, ag z ∈ G)
    (σ τ : Profile S) : ∀ {T T' : GTree S O K} (g : Graft u (u.play σ₀) T T'),
    (∀ z ∈ T'.decLabels, z ∉ u.decLabels) → ∀ (r : Res T) (r' : Res T'), g.RelRes r r' →
      like ag G ε σ τ T' r' = like ag G ε (hatP σ₀ u.decLabels σ) τ T r
  | _, _, .here, _, r, r', _ => by
      rw [like_lottery ag G ε σ τ (GTree.isLottery_play σ₀ u hamb),
        like_eq_wlike_of_allG ag G ε _ τ u hG,
        wlike_congr ε _ σ₀ u (fun z hz => by simp [hatP, hz]), wlike_play ε σ₀ u hamb]
  | _, _, .outcome _, _, _, _, _ => rfl
  | _, _, .decision y hc, hctx, r, r', hrel => by
      have hy : y ∉ u.decLabels := hctx y (GTree.mem_decLabels_decision.2 (Or.inl rfl))
      have e : hatP σ₀ u.decLabels σ y = σ y := by simp [hatP, hy]
      simp only [like]
      rw [e]
      exact like_graft hamb hG σ τ (hc _)
        (fun z hz => hctx z (GTree.mem_decLabels_decision.2 (Or.inr ⟨_, hz⟩))) _ _ (hrel _)
  | _, _, .ambiguity _ hc, hctx, (i, r), (i', r'), hrel => by
      obtain ⟨rfl, hrel⟩ := hrel
      simp only [like]
      exact like_graft hamb hG σ τ (hc i)
        (fun z hz => hctx z (GTree.mem_decLabels_ambiguity.2 ⟨i, hz⟩)) _ _ (hrel i)
  | _, _, .chance _ _ hc, hctx, r, r', hrel => by
      simp only [like]
      congr 1
      exact List.map_congr_left fun i _ => by
        rw [like_graft hamb hG σ τ (hc i)
          (fun z hz => hctx z (GTree.mem_decLabels_chance.2 ⟨i, hz⟩)) _ _ (hrel i)]

/-- playing the holes optimally does not raise the likelihood -/
theorem like_hatP_le (hG : ∀ z ∈ u.decLabels, ag z ∈ G)
    (hopt : ∀ (σ : Profile S) (r : Res u), wlike ε σ₀ u r ≤ wlike ε σ u r) (σ τ : Profile S) :
    ∀ {T T' : GTree S O K} {u' : GTree S O K} (_g : Graft u u' T T'), T.WF →
    (∀ z ∈ T'.decLabels, z ∉ u.decLabels) → ∀ r : Res T,
      like ag G ε (hatP σ₀ u.decLabels σ) τ T r ≤ like ag G ε σ τ T r
  | _, _, _, .here, _, _, r => by
      rw [like_eq_wlike_of_allG ag G ε _ τ u hG, like_eq_wlike_of_allG ag G ε _ τ u hG,
        wlike_congr ε _ σ₀ u (fun z hz => by simp [hatP, hz])]
      exact hopt σ r
  | _, _, _, .outcome _, _, _, _ => le_rfl
  | _, _, _, .decision y hc, hwf, hctx, r => by
      have hy : y ∉ u.decLabels := hctx y (GTree.mem_decLabels_decision.2 (Or.inl rfl))
      have e : hatP σ₀ u.decLabels σ y = σ y := by simp [hatP, hy]
      simp only [like]
      rw [e]
      exact like_hatP_le hG hopt σ τ (hc _) (hwf.decision _)
        (fun z hz => hctx z (GTree.mem_decLabels_decision.2 (Or.inr ⟨_, hz⟩))) _
  | _, _, _, .ambiguity _ hc, hwf, hctx, (i, r) => by
      simp only [like]
      exact like_hatP_le hG hopt σ τ (hc i) (hwf.ambiguity i)
        (fun z hz => hctx z (GTree.mem_decLabels_ambiguity.2 ⟨i, hz⟩)) _
  | _, _, _, .chance _ _ hc, hwf, hctx, r => by
      simp only [like]
      refine List.sum_le_sum fun i _ => ?_
      exact mul_le_mul_of_nonneg_left (like_hatP_le hG hopt σ τ (hc i) (hwf.chance.2.2 i)
        (fun z hz => hctx z (GTree.mem_decLabels_chance.2 ⟨i, hz⟩)) _) (hwf.chance.1 i)

/-- the optimum is kept at the root -/
theorem pmin_like_graft (hamb : u.ambFree = true) (hG : ∀ z ∈ u.decLabels, ag z ∈ G)
    (hopt : ∀ (σ : Profile S) (r : Res u), wlike ε σ₀ u r ≤ wlike ε σ u r) (τ : Profile S)
    (F : Profile S → Profile S) (hF : ∀ σ, hatP σ₀ u.decLabels (F σ) = F (hatP σ₀ u.decLabels σ))
    {T T' : GTree S O K} (g : Graft u (u.play σ₀) T T') (hwf : T.WF)
    (hctx : ∀ z ∈ T'.decLabels, z ∉ u.decLabels) (r : Res T) (r' : Res T') (hrel : g.RelRes r r') :
    (pmin fun σ => like ag G ε (F σ) τ T' r') = pmin fun σ => like ag G ε (F σ) τ T r := by
  apply le_antisymm
  · obtain ⟨σm, hm⟩ := exists_pmin_eq fun σ => like ag G ε (F σ) τ T r
    rw [hm]
    refine (pmin_le _ σm).trans ?_
    rw [like_graft ag G ε σ₀ hamb hG _ τ g hctx r r' hrel]
    exact like_hatP_le ag G ε σ₀ hG hopt _ τ g hwf hctx r
  · refine le_pmin fun σ => ?_
    rw [like_graft ag G ε σ₀ hamb hG _ τ g hctx r r' hrel, hF]
    exact pmin_le (fun σ => like ag G ε (F σ) τ T r) _

/-- the optimum is kept at every position outside the holes -/
theorem pmin_likeAt_graft (hamb : u.ambFree = true) (hG : ∀ z ∈ u.decLabels, ag z ∈ G)
    (hopt : ∀ (σ : Profile S) (r : Res u), wlike ε σ₀ u r ≤ wlike ε σ u r) (τ : Profile S)
    (F : Profile S → Profile S) (hF : ∀ σ, hatP σ₀ u.decLabels (F σ) = F (hatP σ₀ u.decLabels σ)) :
    ∀ {T T' : GTree S O K} (g : Graft u (u.play σ₀) T T'), T.WF →
    (∀ z ∈ T'.decLabels, z ∉ u.decLabels) → ∀ (x : Path T') (r : Res T) (r' : Res T'),
    g.out x = true → g.RelRes r r' →
      (pmin fun σ => likeAt ag G ε (F σ) τ T' r' x) =
        pmin fun σ => likeAt ag G ε (F σ) τ T r (g.back x)
  | _, _, .here, _, _, _, _, _, h, _ => by simp [out] at h
  | _, _, .outcome _, _, _, .here, _, _, _, _ => rfl
  | _, _, .decision y hc, hwf, hctx, .here, r, r', _, hrel =>
      pmin_like_graft ag G ε σ₀ hamb hG hopt τ F hF (.decision y hc) hwf hctx r r' hrel
  | _, _, .decision _ hc, hwf, hctx, .cons (.dec a) q, r, r', h, hrel =>
      pmin_likeAt_graft hamb hG hopt τ F hF (hc a) (hwf.decision a)
        (fun z hz => hctx z (GTree.mem_decLabels_decision.2 (Or.inr ⟨_, hz⟩))) q (r a) (r' a) h
        (hrel a)
  | _, _, .ambiguity ι hc, hwf, hctx, .here, r, r', _, hrel =>
      pmin_like_graft ag G ε σ₀ hamb hG hopt τ F hF (.ambiguity ι hc) hwf hctx r r' hrel
  | _, _, .ambiguity _ hc, hwf, hctx, .cons (.amb i) q, (j, r), (j', r'), h, hrel =>
      pmin_likeAt_graft hamb hG hopt τ F hF (hc i) (hwf.ambiguity i)
        (fun z hz => hctx z (GTree.mem_decLabels_ambiguity.2 ⟨i, hz⟩)) q (r i) (r' i) h
        (hrel.2 i)
  | _, _, .chance ι p hc, hwf, hctx, .here, r, r', _, hrel =>
      pmin_like_graft ag G ε σ₀ hamb hG hopt τ F hF (.chance ι p hc) hwf hctx r r' hrel
  | _, _, .chance _ _ hc, hwf, hctx, .cons (.chn i) q, r, r', h, hrel =>
      pmin_likeAt_graft hamb hG hopt τ F hF (hc i) (hwf.chance.2.2 i)
        (fun z hz => hctx z (GTree.mem_decLabels_chance.2 ⟨i, hz⟩)) q (r i) (r' i) h (hrel i)

/-- hence the optima correspond at all decision positions -/
theorem optCorr_play (hamb : u.ambFree = true) (hG : ∀ z ∈ u.decLabels, ag z ∈ G)
    (hopt : ∀ (σ : Profile S) (r : Res u), wlike ε σ₀ u r ≤ wlike ε σ u r)
    {T T' : GTree S O K} (g : Graft u (u.play σ₀) T T') (hwf : T.WF)
    (hctx : ∀ z ∈ T'.decLabels, z ∉ u.decLabels) : g.OptCorr ag G ε := by
  intro x z hx _ τ r r' hrel a
  have hx' := out_of_label (GTree.decLabels_play σ₀ u) g x hx
  have hz := hctx z (GTree.mem_decLabels_of_label x hx)
  exact ⟨pmin_likeAt_graft ag G ε σ₀ hamb hG hopt τ _ (fun σ => hatP_update σ₀ _ σ hz a) g hwf
      hctx x r r' hx' hrel,
    pmin_likeAt_graft ag G ε σ₀ hamb hG hopt τ id (fun _ => rfl) g hwf hctx x r r' hx' hrel⟩

end opt

end Graft

/-! ### Paths into a subtree -/

theorem Path.extendPrefix_fst : ∀ {t : GTree S O K} (v : Path t)
    (x : Σ q : Path v.subtree, Step q.subtree), (v.extendPrefix x).1 = v.append x.1
  | _, .here, _ => rfl
  | _, .cons s v, x => by
      show Path.cons s (v.extendPrefix x).1 = Path.cons s (v.append x.1)
      rw [Path.extendPrefix_fst v x]

theorem Path.subtree_extendPrefix' : ∀ {t : GTree S O K} (v : Path t)
    (x : Σ q : Path v.subtree, Step q.subtree), (v.extendPrefix x).1.subtree = x.1.subtree
  | _, .here, _ => rfl
  | _, .cons _ v, x => Path.subtree_extendPrefix' v x

theorem Path.actAt_extendPrefix : ∀ {t : GTree S O K} (v : Path t)
    (x : Σ q : Path v.subtree, Step q.subtree), (v.extendPrefix x).2.actAt = x.2.actAt
  | _, .here, _ => rfl
  | _, .cons _ v, x => Path.actAt_extendPrefix v x

theorem GTree.ambFree_subtree : ∀ {t : GTree S O K}, t.ambFree = true → ∀ x : Path t,
    x.subtree.ambFree = true
  | _, h, .here => h
  | .decision _ _, h, .cons (.dec a) x => GTree.ambFree_subtree (GTree.ambFree_decision h a) x
  | .ambiguity _ _, h, .cons (.amb _) _ => by simp [GTree.ambFree] at h
  | .chance _ _ _, h, .cons (.chn i) x => GTree.ambFree_subtree (GTree.ambFree_chance h i) x

theorem GTree.decLabels_subtree {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ∀ {t : GTree S O K} (x : Path t) {z : S.Y},
    z ∈ x.subtree.decLabels → z ∈ t.decLabels
  | _, .here, _, h => h
  | .decision _ _, .cons (.dec a) x, _, h =>
      GTree.mem_decLabels_decision.2 (Or.inr ⟨a, GTree.decLabels_subtree x h⟩)
  | .ambiguity _ _, .cons (.amb i) x, _, h =>
      GTree.mem_decLabels_ambiguity.2 ⟨i, GTree.decLabels_subtree x h⟩
  | .chance _ _ _, .cons (.chn i) x, _, h =>
      GTree.mem_decLabels_chance.2 ⟨i, GTree.decLabels_subtree x h⟩

section paths
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε]

theorem likeAt_append (σ τ : Profile S) : ∀ {t : GTree S O K} (p : Path t) (q : Path p.subtree)
    (r : Res t), likeAt ag G ε σ τ t r (p.append q) = likeAt ag G ε σ τ p.subtree (r.restrict p) q
  | _, .here, _, _ => rfl
  | .decision _ _, .cons (.dec a) p, q, r => likeAt_append σ τ p q (r a)
  | .ambiguity _ _, .cons (.amb i) p, q, (_, r) => likeAt_append σ τ p q (r i)
  | .chance _ _ _, .cons (.chn i) p, q, r => likeAt_append σ τ p q (r i)

theorem reach_append (τ : Profile S) : ∀ {t : GTree S O K} (p : Path t) (q : Path p.subtree)
    (r : Res t), Path.reachable ag G τ r (p.append q) =
      (Path.reachable ag G τ r p && Path.reachable ag G τ (r.restrict p) q)
  | _, .here, _, _ => by simp [Path.reachable, Path.append, Res.restrict]
  | .decision y _, .cons (.dec a) p, q, r =>
      (congrArg (fun b => (decide (ag y ∈ G) || decide (τ y = a)) && b)
        (reach_append τ p q (r a))).trans (Bool.and_assoc _ _ _).symm
  | .ambiguity _ _, .cons (.amb i) p, q, (j, r) =>
      (congrArg (fun b => decide (j = i) && b) (reach_append τ p q (r i))).trans
        (Bool.and_assoc _ _ _).symm
  | .chance _ pr _, .cons (.chn i) p, q, r =>
      (congrArg (fun b => decide (0 < pr i) && b) (reach_append τ p q (r i))).trans
        (Bool.and_assoc _ _ _).symm

/-- the path has no ambiguity node, only decision nodes of the group and only chance steps of
positive probability -/
def Path.clean : {t : GTree S O K} → Path t → Bool
  | _, .here => true
  | .decision y _, .cons (.dec _) q => decide (ag y ∈ G) && q.clean
  | .ambiguity _ _, .cons (.amb _) _ => false
  | .chance _ p _, .cons (.chn j) q => decide (0 < p j) && q.clean

theorem Path.reachable_of_clean (τ : Profile S) : ∀ {t : GTree S O K} (p : Path t) (r : Res t),
    Path.clean ag G p = true → Path.reachable ag G τ r p = true
  | _, .here, _, _ => rfl
  | .decision _ _, .cons (.dec a) p, r, h => by
      simp only [Path.clean, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [Path.reachable, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨Or.inl h.1, Path.reachable_of_clean τ p (r a) h.2⟩
  | .ambiguity _ _, .cons (.amb _) _, _, h => by simp [Path.clean] at h
  | .chance _ _ _, .cons (.chn i) p, r, h => by
      simp only [Path.clean, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [Path.reachable, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h.1, Path.reachable_of_clean τ p (r i) h.2⟩

theorem Path.clean_mono {G' : Group I} (hG : G ⊆ G') : ∀ {t : GTree S O K} (p : Path t),
    Path.clean ag G p = true → Path.clean ag G' p = true
  | _, .here, _ => rfl
  | .decision _ _, .cons (.dec _) p, h => by
      simp only [Path.clean, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨hG h.1, Path.clean_mono hG p h.2⟩
  | .ambiguity _ _, .cons (.amb _) _, h => by simp [Path.clean] at h
  | .chance _ _ _, .cons (.chn _) p, h => by
      simp only [Path.clean, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨h.1, Path.clean_mono hG p h.2⟩

/-! ### Trees with one scenario -/

theorem reach_allG {t : GTree S O K} (hG : ∀ z ∈ t.decLabels, ag z ∈ G) (hamb : t.ambFree = true)
    (τ τ' : Profile S) : ∀ (x : Path t) (r : Res t) (r' : Res t),
    Path.reachable ag G τ r x = Path.reachable ag G τ' r' x := by
  induction t with
  | outcome o =>
    intro x r r'
    cases x with
    | here => rfl
    | cons s _ => cases s
  | decision y child ih =>
    intro x r r'
    cases x with
    | here => rfl
    | cons s x =>
      cases s with
      | dec a =>
        have hy : ag y ∈ G := hG y (GTree.mem_decLabels_decision.2 (Or.inl rfl))
        simp only [Path.reachable, decide_eq_true hy, Bool.true_or, Bool.true_and]
        exact ih a (fun z hz => hG z (GTree.mem_decLabels_decision.2 (Or.inr ⟨a, hz⟩)))
          (GTree.ambFree_decision hamb a) x (r a) (r' a)
  | ambiguity ι child ih => simp [GTree.ambFree] at hamb
  | chance ι p child ih =>
    intro x r r'
    cases x with
    | here => rfl
    | cons s x =>
      cases s with
      | chn i =>
        simp only [Path.reachable]
        rw [ih i (fun z hz => hG z (GTree.mem_decLabels_chance.2 ⟨i, hz⟩))
          (GTree.ambFree_chance hamb i) x (r i) (r' i)]

theorem likeAt_allG {t : GTree S O K} (hG : ∀ z ∈ t.decLabels, ag z ∈ G) (hamb : t.ambFree = true)
    (σ τ τ' : Profile S) (x : Path t) (r r' : Res t) :
    likeAt ag G ε σ τ t r x = likeAt ag G ε σ τ' t r' x := by
  have hG' : ∀ z ∈ x.subtree.decLabels, ag z ∈ G := fun z hz => hG z (GTree.decLabels_subtree x hz)
  have ha := GTree.ambFree_subtree hamb x
  unfold likeAt
  rw [like_eq_wlike_of_allG ag G ε σ τ _ hG', like_eq_wlike_of_allG ag G ε σ τ' _ hG',
    wlike_play ε σ _ ha, wlike_play ε σ _ ha]

theorem riskZ_odrsuw_allG {t : GTree S O K} (hG : ∀ z ∈ t.decLabels, ag z ∈ G) (hamb : t.ambFree = true)
    (τ τ' : Profile S) (r r' : Res t) (x : Path t) (s : Step x.subtree) :
    riskZ_odrsuw ownerInfo ag G ε t τ r x s = riskZ_odrsuw ownerInfo ag G ε t τ' r' x s := by
  unfold riskZ_odrsuw
  split
  · rw [List.filter_congr fun q _ => reach_allG ag G hG hamb τ τ' q r r']
    refine lmax_congr _ fun q _ => ?_
    simp only [likeAt_allG ag G ε hG hamb _ τ τ' q r r']
  · rfl

theorem Rb_odrsuw_allG {t : GTree S O K} (hG : ∀ z ∈ t.decLabels, ag z ∈ G) (hamb : t.ambFree = true)
    (τ : Profile S) (r : Res t) (x : Path t) :
    Rb_odrsuw ownerInfo ag G ε t x = pathSum ag G t (riskZ_odrsuw ownerInfo ag G ε t τ r) x := by
  unfold Rb_odrsuw
  have e : ∀ τ' (r' : Res t), pathSum ag G t (riskZ_odrsuw ownerInfo ag G ε t τ' r') x =
      pathSum ag G t (riskZ_odrsuw ownerInfo ag G ε t τ r) x := fun τ' r' =>
    pathSum_congr ag G (fun q s _ => riskZ_odrsuw_allG ag G ε hG hamb τ' τ r' r q s) x
  rw [pmax_congr fun τ' => rmax_congr fun r' => e τ' r', ForwardF.rmax_const,
    ForwardF.pmax_const]

end paths

namespace Graft

variable {u u' : GTree S O K}

theorem IsHole.back_eq {T T' : GTree S O K} {g : Graft u u' T T'} {p : Path T} {p' : Path T'}
    (hp : g.IsHole p p') : g.back p' = p := by
  induction hp with
  | here => rfl
  | decision a _ ih => exact congrArg (Path.cons (.dec a)) ih
  | ambiguity i _ ih => exact congrArg (Path.cons (.amb i)) ih
  | chance i _ ih => exact congrArg (Path.cons (.chn i)) ih

theorem IsHole.outP {T T' : GTree S O K} {g : Graft u u' T T'} {p : Path T} {p' : Path T'}
    (hp : g.IsHole p p') : g.outP p' = true := by
  induction hp with
  | here => rfl
  | decision a _ ih => exact ih
  | ambiguity i _ ih => exact ih
  | chance i _ ih => exact ih

theorem IsHole.subtree {T T' : GTree S O K} {g : Graft u u' T T'} {p : Path T} {p' : Path T'}
    (hp : g.IsHole p p') : p.subtree = u ∧ p'.subtree = u' := by
  induction hp with
  | here => exact ⟨rfl, rfl⟩
  | decision a _ ih => exact ih
  | ambiguity i _ ih => exact ih
  | chance i _ ih => exact ih

end Graft

theorem pmax_add_const (f : Profile S → K) (c : K) : (pmax fun τ => f τ + c) = pmax f + c := by
  apply le_antisymm
  · exact pmax_le fun τ => by linarith [le_pmax f τ]
  · obtain ⟨τm, hm⟩ := exists_pmax_eq f
    rw [hm]
    exact le_pmax (fun τ => f τ + c) τm

theorem rmax_add_const {T : GTree S O K} (f : Res T → K) (c : K) :
    (rmax T fun r => f r + c) = rmax T f + c := by
  apply le_antisymm
  · exact rmax_le fun r => by linarith [le_rmax f r]
  · obtain ⟨rm, hm⟩ := exists_rmax_eq f
    rw [hm]
    exact le_rmax (fun r => f r + c) rm

namespace Graft

variable {u : GTree S O K}

section seq
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε]

/-- inside the hole the per-scenario risk is that of the subtree taken alone -/
theorem riskZ_odrsuw_Dec_hole {T : GTree S O K} (pw : Path T) (hclean : Path.clean ag G pw = true)
    (hS2 : ∀ (x : Path T) (z : S.Y), x.subtree.label? = some z → z ∈ pw.subtree.decLabels →
      ∃ q : Path pw.subtree, x = pw.append q)
    (τ : Profile S) (r : Res T) (x : Path pw.subtree) {y : S.Y} (hx : x.subtree.label? = some y)
    (a : S.Act y) :
    riskZ_odrsuw_Dec ownerInfo ag G ε τ r (pw.append x) y a =
      riskZ_odrsuw_Dec ownerInfo ag G ε τ (r.restrict pw) x y a := by
  have hx' : (pw.append x).subtree.label? = some y := by rw [Path.subtree_append]; exact hx
  unfold riskZ_odrsuw_Dec
  symm
  refine lmax_eq_of_surj _ (Path.append pw) (fun b _ => ?_) (fun b hb => ?_) (fun c hc => ?_)
  · simp only [likeAt_append]
  · obtain ⟨hm, hr⟩ := List.mem_filter.1 hb
    have hb' := (ownerInfo_mem_cls ag G hx b).1 hm
    refine List.mem_filter.2 ⟨(ownerInfo_mem_cls ag G hx' _).2 ?_, ?_⟩
    · rw [Path.subtree_append]; exact hb'
    · rw [reach_append, Path.reachable_of_clean ag G τ pw r hclean, hr]; rfl
  · obtain ⟨hm, hr⟩ := List.mem_filter.1 hc
    have hc' := (ownerInfo_mem_cls ag G hx' c).1 hm
    obtain ⟨b, rfl⟩ := hS2 c y hc' (GTree.mem_decLabels_of_label x hx)
    refine ⟨b, List.mem_filter.2 ⟨(ownerInfo_mem_cls ag G hx b).2 ?_, ?_⟩, rfl⟩
    · rw [← Path.subtree_append pw b]; exact hc'
    · rw [reach_append] at hr
      simp only [Bool.and_eq_true] at hr
      exact hr.2

theorem riskZ_odrsuw_hole {T : GTree S O K} (pw : Path T) (hclean : Path.clean ag G pw = true)
    (hS2 : ∀ (x : Path T) (z : S.Y), x.subtree.label? = some z → z ∈ pw.subtree.decLabels →
      ∃ q : Path pw.subtree, x = pw.append q)
    (τ : Profile S) (r : Res T) (x : Σ q : Path pw.subtree, Step q.subtree) :
    riskZ_odrsuw ownerInfo ag G ε T τ r (pw.extendPrefix x).1 (pw.extendPrefix x).2 =
      riskZ_odrsuw ownerInfo ag G ε pw.subtree τ (r.restrict pw) x.1 x.2 := by
  cases h : x.2.actAt with
  | none =>
    rw [riskZ_odrsuw_eq_zero_of_actAt_none _ _ _ _ _ _ _ _ ((Path.actAt_extendPrefix pw x).trans h),
      riskZ_odrsuw_eq_zero_of_actAt_none _ _ _ _ _ _ _ _ h]
  | some ya =>
    obtain ⟨y, a⟩ := ya
    rw [riskZ_odrsuw_eq_dec _ _ _ _ _ _ _ _ ((Path.actAt_extendPrefix pw x).trans h),
      riskZ_odrsuw_eq_dec _ _ _ _ _ _ _ _ h, Path.extendPrefix_fst]
    exact riskZ_odrsuw_Dec_hole ag G ε pw hclean hS2 τ r x.1 (Step.label_of_actAt x.2 h) a

/-- the path sum to a position in the hole splits into the path sum to the hole and that of
the subtree taken alone -/
theorem pathSum_hole {T : GTree S O K} (pw : Path T) (hclean : Path.clean ag G pw = true)
    (hS2 : ∀ (x : Path T) (z : S.Y), x.subtree.label? = some z → z ∈ pw.subtree.decLabels →
      ∃ q : Path pw.subtree, x = pw.append q)
    (τ : Profile S) (r : Res T) (q : Path pw.subtree) :
    pathSum ag G T (riskZ_odrsuw ownerInfo ag G ε T τ r) (pw.append q) =
      pathSum ag G T (riskZ_odrsuw ownerInfo ag G ε T τ r) pw +
        pathSum ag G pw.subtree (riskZ_odrsuw ownerInfo ag G ε pw.subtree τ (r.restrict pw)) q := by
  rw [pathSum_append]
  congr 1
  unfold pathSum
  congr 1
  refine List.map_congr_left fun x _ => ?_
  have hc : (pw.extendPrefix x).1.subtree.isGdec ag G = x.1.subtree.isGdec ag G := by
    rw [Path.subtree_extendPrefix']
  by_cases h1 : x.1.subtree.isGdec ag G = true
  · rw [ite_eq_left (hc.trans h1), ite_eq_left h1]
    exact riskZ_odrsuw_hole ag G ε pw hclean hS2 τ r x
  · rw [ite_eq_right (by rw [hc]; exact h1), ite_eq_right h1]

/-- **(SEQ) for variant 6.**  `T'` is `T` with the subtree `u` at `pw` (without ambiguity,
with decision nodes of the group only, its labels occurring nowhere else) replaced by the
lottery of an optimal strategy `σ₀`; the path to `pw` is clean.  (i) Outside the hole the
values are kept; (ii) inside, the value is the value at an outcome of the lottery plus the
value in `u` taken alone -/
theorem Rb_odrsuw_seq {T T' : GTree S O K} (σ₀ : Profile S) (g : Graft u (u.play σ₀) T T') {pw : Path T}
    {pw' : Path T'} (hp : g.IsHole pw pw') (hwf : T.WF) (hamb : u.ambFree = true)
    (hG : ∀ z ∈ u.decLabels, ag z ∈ G)
    (hopt : ∀ (σ : Profile S) (r : Res u), wlike ε σ₀ u r ≤ wlike ε σ u r)
    (hctx : ∀ z ∈ T'.decLabels, z ∉ u.decLabels)
    (hS2 : ∀ (x : Path T) (z : S.Y), x.subtree.label? = some z → z ∈ u.decLabels →
      ∃ q : Path pw.subtree, x = pw.append q)
    (hclean : Path.clean ag G pw = true) :
    (∀ q' : Path T', g.out q' = true →
      Rb_odrsuw ownerInfo ag G ε T' q' = Rb_odrsuw ownerInfo ag G ε T (g.back q')) ∧
    (∀ (q : Path pw.subtree) (q' : Path pw'.subtree),
      Rb_odrsuw ownerInfo ag G ε T (pw.append q) =
        Rb_odrsuw ownerInfo ag G ε T' (pw'.append q') + Rb_odrsuw ownerInfo ag G ε pw.subtree q) := by
  have H := optCorr_play ag G ε σ₀ hamb hG hopt g hwf hctx
  have hu' := GTree.decLabels_play σ₀ u
  refine ⟨fun q' hq => (Rb_odrsuw_back g hu' hctx H q' (out_outP g q' hq)).symm, fun q q' => ?_⟩
  obtain ⟨hs1, hs2⟩ := hp.subtree
  have hG1 : ∀ z ∈ pw.subtree.decLabels, ag z ∈ G := by rw [hs1]; exact hG
  have hamb1 : pw.subtree.ambFree = true := by rw [hs1]; exact hamb
  have hS2' : ∀ (x : Path T) (z : S.Y), x.subtree.label? = some z → z ∈ pw.subtree.decLabels →
      ∃ q : Path pw.subtree, x = pw.append q := fun x z hx hz => hS2 x z hx (hs1 ▸ hz)
  have hA : ∀ τ (r : Res T) (r' : Res T'), g.RelRes r r' →
      pathSum ag G T (riskZ_odrsuw ownerInfo ag G ε T τ r) pw =
        pathSum ag G T' (riskZ_odrsuw ownerInfo ag G ε T' τ r') pw' := by
    intro τ r r' hrel
    have := pathSum_back ag G g _ _ pw' hp.outP fun x s s' hx hs hg =>
      riskZ_odrsuw_back g hu' hctx H τ r r' hrel x s s' hx hs hg
    rwa [hp.back_eq] at this
  have hno : ∀ z ∈ pw'.subtree.decLabels, ag z ∉ G := by
    rw [hs2, hu']; intro z hz; cases hz
  have hT' : ∀ τ (r' : Res T'), pathSum ag G T' (riskZ_odrsuw ownerInfo ag G ε T' τ r') (pw'.append q') =
      pathSum ag G T' (riskZ_odrsuw ownerInfo ag G ε T' τ r') pw' := by
    intro τ r'
    rw [pathSum_append, add_eq_left]
    refine List.sum_eq_zero fun v hv => ?_
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv
    have : (pw'.extendPrefix x).1.subtree.isGdec ag G = false := by
      rw [Path.subtree_extendPrefix']; exact isGdec_false_of_noG ag G hno x.1
    simp [this]
  have L : Rb_odrsuw ownerInfo ag G ε T (pw.append q) =
      (pmax fun τ => rmax T fun r => pathSum ag G T (riskZ_odrsuw ownerInfo ag G ε T τ r) pw) +
        Rb_odrsuw ownerInfo ag G ε pw.subtree q := by
    rw [Rb_odrsuw.eq_1 ownerInfo ag G ε T (pw.append q), ← pmax_add_const]
    refine pmax_congr fun τ => ?_
    rw [← rmax_add_const]
    refine rmax_congr fun r => ?_
    rw [pathSum_hole ag G ε pw hclean hS2' τ r q,
      ← Rb_odrsuw_allG ag G ε hG1 hamb1 τ (r.restrict pw) q]
  have R' : Rb_odrsuw ownerInfo ag G ε T' (pw'.append q') =
      pmax fun τ => rmax T' fun r' => pathSum ag G T' (riskZ_odrsuw ownerInfo ag G ε T' τ r') pw' := by
    rw [Rb_odrsuw.eq_1 ownerInfo ag G ε T' (pw'.append q')]
    exact pmax_congr fun τ => rmax_congr fun r' => hT' τ r'
  have M : (pmax fun τ => rmax T fun r => pathSum ag G T (riskZ_odrsuw ownerInfo ag G ε T τ r) pw) =
      pmax fun τ => rmax T' fun r' => pathSum ag G T' (riskZ_odrsuw ownerInfo ag G ε T' τ r') pw' := by
    refine pmax_congr fun τ => le_antisymm ?_ ?_
    · refine rmax_le fun r => ?_
      obtain ⟨r', hrel⟩ := g.relRes_fwd r
      rw [hA τ r r' hrel]
      exact le_rmax (fun r' => pathSum ag G T' (riskZ_odrsuw ownerInfo ag G ε T' τ r') pw') r'
    · refine rmax_le fun r' => ?_
      obtain ⟨r, hrel⟩ := g.relRes_bwd r'
      rw [← hA τ r r' hrel]
      exact le_rmax (fun r => pathSum ag G T (riskZ_odrsuw ownerInfo ag G ε T τ r) pw) r
  rw [L, R', M]

end seq

end Graft

/-! ### The axiom (SEQ) -/

namespace RF

variable (R : RF K)

/-- **(SEQ) sequential additivity**, not in the catalogue.  `T'` is `T` with the subtree `u`
at the position `pw` (the hole; `pw'` is the corresponding position of `T'`) replaced by the
lottery `u.play σ₀` of a strategy `σ₀` minimising the probability of the event in `u`.
Conditions: `u` is rooted at a decision node, has no ambiguity node and only decision nodes
of the member `i` (S1); no information set meets both `u` and the rest of the tree (S2: no
label of `u` occurs in `T'`, and every position of `T` with a label of `u` lies in `u`); the
path to `u` has no ambiguity node, only decision nodes of `i` and only chance steps of
positive probability (S3).  Then (i) backward responsibility at the outcomes outside the hole
is kept, and (ii) at an outcome in `u` it is the value at any outcome of the lottery plus the
value in `u` taken as a tree of its own -/
def SEQ : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (G : Group I) (i : I)
    (ε : Event O) [DecidablePred ε] (T T' u : GTree S O K) (σ₀ : Profile S)
    (g : Graft u (u.play σ₀) T T') (pw : Path T) (pw' : Path T'), g.IsHole pw pw' → T.WF →
    i ∈ G → u.isDecision = true → (∀ z ∈ u.decLabels, ag z = i) → u.ambFree = true →
    (∀ (σ : Profile S) (r : Res u), wlike ε σ₀ u r ≤ wlike ε σ u r) →
    (∀ z ∈ T'.decLabels, z ∉ u.decLabels) →
    (∀ (x : Path T) (z : S.Y), x.subtree.label? = some z → z ∈ u.decLabels →
      ∃ q : Path pw.subtree, x = pw.append q) →
    Path.clean ag {i} pw = true →
    (∀ q' : Path T', g.out q' = true → q'.subtree.isOutcome = true →
      R.Rb S ag T' ε G q' = R.Rb S ag T ε G (g.back q')) ∧
    (∀ (q : Path pw.subtree) (q' : Path pw'.subtree), q.subtree.isOutcome = true →
      q'.subtree.isOutcome = true →
      R.Rb S ag T ε G (pw.append q) = R.Rb S ag T' ε G (pw'.append q') + R.Rb S ag pw.subtree ε G q)

end RF

/-- **odrsuw satisfies (SEQ)** (`Graft.Rb_odrsuw_seq` gives more: any members, at every position) -/
theorem odrsuw_SEQ : (odrsuw (ownerInfos K)).SEQ := by
  intro I O _ S ag G i ε _ T T' u σ₀ g pw pw' hp hwf hi _ hown hamb hopt hctx hS2 hclean
  have hG : ∀ z ∈ u.decLabels, ag z ∈ G := fun z hz => hown z hz ▸ hi
  obtain ⟨h1, h2⟩ := Graft.Rb_odrsuw_seq ag G ε σ₀ g hp hwf hamb hG hopt hctx hS2
    (Path.clean_mono ag {i} (Finset.singleton_subset_iff.2 hi) pw hclean)
  exact ⟨fun q' hq _ => h1 q' hq, fun q q' _ _ => h2 q q'⟩

/-! ## (SEQ) for the atom closure -/

/-! ### Labels along a path -/

/-- the labels of the decision nodes strictly before the end of a path -/
def Path.decLabelsAlong : {t : GTree S O K} → Path t → List S.Y
  | _, .here => []
  | .decision y _, .cons (.dec _) q => y :: q.decLabelsAlong
  | .ambiguity _ _, .cons (.amb _) q => q.decLabelsAlong
  | .chance _ _ _, .cons (.chn _) q => q.decLabelsAlong

theorem Path.decLabelsAlong_sub : ∀ {t : GTree S O K} (p : Path t) {b : S.Y},
    b ∈ p.decLabelsAlong → b ∈ t.decLabels
  | _, .here, _, h => by cases h
  | .decision _ _, .cons (.dec a) q, _, h => by
      rcases List.mem_cons.1 h with rfl | h
      · exact GTree.mem_decLabels_decision.2 (Or.inl rfl)
      · exact GTree.mem_decLabels_decision.2 (Or.inr ⟨a, Path.decLabelsAlong_sub q h⟩)
  | .ambiguity _ _, .cons (.amb i) q, _, h =>
      GTree.mem_decLabels_ambiguity.2 ⟨i, Path.decLabelsAlong_sub q h⟩
  | .chance _ _ _, .cons (.chn i) q, _, h =>
      GTree.mem_decLabels_chance.2 ⟨i, Path.decLabelsAlong_sub q h⟩

/-- a label along the path is nested above every label of the subtree at its end -/
theorem Path.decLabelsAlong_nested : ∀ {t : GTree S O K} (p : Path t) {a z : S.Y},
    a ∈ p.decLabelsAlong → z ∈ p.subtree.decLabels → (a, z) ∈ t.nestPairs
  | _, .here, _, _, h, _ => by cases h
  | .decision _ _, .cons (.dec c) q, _, _, h, hz => by
      rcases List.mem_cons.1 h with rfl | h
      · exact GTree.mem_nestPairs_decision.2 ⟨c, Or.inl ⟨rfl, GTree.decLabels_subtree q hz⟩⟩
      · exact GTree.nestPairs_step (.dec c) (Path.decLabelsAlong_nested q h hz)
  | .ambiguity _ _, .cons (.amb i) q, _, _, h, hz =>
      GTree.nestPairs_step (.amb i) (Path.decLabelsAlong_nested q h hz)
  | .chance _ _ _, .cons (.chn i) q, _, _, h, hz =>
      GTree.nestPairs_step (.chn i) (Path.decLabelsAlong_nested q h hz)

/-- labels along a path are pairwise nested -/
theorem Path.decLabelsAlong_pairwise : ∀ {t : GTree S O K} (p : Path t) {a b : S.Y},
    a ∈ p.decLabelsAlong → b ∈ p.decLabelsAlong →
      a = b ∨ (a, b) ∈ t.nestPairs ∨ (b, a) ∈ t.nestPairs
  | _, .here, _, _, h, _ => by cases h
  | .decision _ _, .cons (.dec c) q, _, _, ha, hb => by
      rcases List.mem_cons.1 ha with rfl | ha <;> rcases List.mem_cons.1 hb with rfl | hb
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (GTree.mem_nestPairs_decision.2
          ⟨c, Or.inl ⟨rfl, Path.decLabelsAlong_sub q hb⟩⟩))
      · exact Or.inr (Or.inr (GTree.mem_nestPairs_decision.2
          ⟨c, Or.inl ⟨rfl, Path.decLabelsAlong_sub q ha⟩⟩))
      · rcases Path.decLabelsAlong_pairwise q ha hb with e | h | h
        · exact Or.inl e
        · exact Or.inr (Or.inl (GTree.nestPairs_step (.dec c) h))
        · exact Or.inr (Or.inr (GTree.nestPairs_step (.dec c) h))
  | .ambiguity _ _, .cons (.amb i) q, _, _, ha, hb => by
      rcases Path.decLabelsAlong_pairwise q ha hb with e | h | h
      · exact Or.inl e
      · exact Or.inr (Or.inl (GTree.nestPairs_step (.amb i) h))
      · exact Or.inr (Or.inr (GTree.nestPairs_step (.amb i) h))
  | .chance _ _ _, .cons (.chn i) q, _, _, ha, hb => by
      rcases Path.decLabelsAlong_pairwise q ha hb with e | h | h
      · exact Or.inl e
      · exact Or.inr (Or.inl (GTree.nestPairs_step (.chn i) h))
      · exact Or.inr (Or.inr (GTree.nestPairs_step (.chn i) h))

/-- the label of a position strictly before the end of a path is a label along it -/
theorem Path.label_mem_decLabelsAlong : ∀ {t : GTree S O K} (p : Path t) (s : Step p.subtree)
    (v : Path s.target) {z : S.Y}, p.subtree.label? = some z →
      z ∈ (p.append (.cons s v)).decLabelsAlong
  | .decision _ _, .here, s, _, _, h => by
      cases s with
      | dec a =>
        simp only [Path.subtree_here, GTree.label?, Option.some.injEq] at h
        subst h
        exact List.mem_cons_self
  | .ambiguity _ _, .here, _, _, _, h => by cases h
  | .chance _ _ _, .here, _, _, _, h => by cases h
  | .outcome _, .here, s, _, _, _ => by cases s
  | .decision _ _, .cons (.dec _) p, s, v, _, h =>
      List.mem_cons_of_mem _ (Path.label_mem_decLabelsAlong p s v h)
  | .ambiguity _ _, .cons (.amb _) p, s, v, _, h => Path.label_mem_decLabelsAlong p s v h
  | .chance _ _ _, .cons (.chn _) p, s, v, _, h => Path.label_mem_decLabelsAlong p s v h

/-- two paths with a common extension are comparable -/
theorem Path.append_eq_append : ∀ {t : GTree S O K} (p₁ p₂ : Path t) (w₁ : Path p₁.subtree)
    (w₂ : Path p₂.subtree), p₁.append w₁ = p₂.append w₂ →
      (∃ v : Path p₁.subtree, p₂ = p₁.append v) ∨ (∃ v : Path p₂.subtree, p₁ = p₂.append v)
  | _, .here, p₂, _, _, _ => Or.inl ⟨p₂, rfl⟩
  | _, .cons s p₁, .here, _, _, _ => Or.inr ⟨.cons s p₁, rfl⟩
  | _, .cons s₁ p₁, .cons s₂ p₂, w₁, w₂, h => by
      simp only [Path.append] at h
      injection h with _ h1 h2
      subst h1
      rcases Path.append_eq_append p₁ p₂ w₁ w₂ (eq_of_heq h2) with ⟨v, hv⟩ | ⟨v, hv⟩
      · exact Or.inl ⟨v, by rw [hv]; rfl⟩
      · exact Or.inr ⟨v, by rw [hv]; rfl⟩

/-- a nested pair is a decision node and a label below it -/
theorem GTree.exists_path_of_nestPairs : ∀ {t : GTree S O K} {a b : S.Y}, (a, b) ∈ t.nestPairs →
    ∃ x : Path t, x.subtree.label? = some a ∧ b ∈ x.subtree.decLabels
  | .outcome _, _, _, h => by simp [GTree.nestPairs] at h
  | .decision _ child, _, _, h => by
      rcases GTree.mem_nestPairs_decision.1 h with ⟨c, ⟨rfl, hb⟩ | h'⟩
      · exact ⟨.here, rfl, GTree.mem_decLabels_decision.2 (Or.inr ⟨c, hb⟩)⟩
      · obtain ⟨x, hx, hb⟩ := GTree.exists_path_of_nestPairs (t := child c) h'
        exact ⟨.cons (.dec c) x, hx, hb⟩
  | .ambiguity _ child, _, _, h => by
      obtain ⟨i, h'⟩ := GTree.mem_nestPairs_ambiguity.1 h
      obtain ⟨x, hx, hb⟩ := GTree.exists_path_of_nestPairs (t := child i) h'
      exact ⟨.cons (.amb i) x, hx, hb⟩
  | .chance _ _ child, _, _, h => by
      obtain ⟨i, h'⟩ := GTree.mem_nestPairs_chance.1 h
      obtain ⟨x, hx, hb⟩ := GTree.exists_path_of_nestPairs (t := child i) h'
      exact ⟨.cons (.chn i) x, hx, hb⟩

section along
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I)

theorem Path.ag_of_clean (i : I) : ∀ {t : GTree S O K} (p : Path t), Path.clean ag {i} p = true →
    ∀ b ∈ p.decLabelsAlong, ag b = i
  | _, .here, _, _, h => by cases h
  | .decision _ _, .cons (.dec _) q, h, _, hb => by
      simp only [Path.clean, Bool.and_eq_true, decide_eq_true_eq, Finset.mem_singleton] at h
      rcases List.mem_cons.1 hb with rfl | hb
      · exact h.1
      · exact Path.ag_of_clean i q h.2 _ hb
  | .ambiguity _ _, .cons (.amb _) _, h, _, _ => by simp [Path.clean] at h
  | .chance _ _ _, .cons (.chn _) q, h, _, hb => by
      simp only [Path.clean, Bool.and_eq_true] at h
      exact Path.ag_of_clean i q h.2 _ hb

theorem Path.clean_fict (i : I) (M : Finset S.Y) : ∀ {t : GTree S O K} (p : Path t),
    Path.clean ag {i} p = true → (∀ b ∈ p.decLabelsAlong, b ∈ M) →
      Path.clean (agFict ag M) {none} p = true
  | _, .here, _, _ => rfl
  | .decision _ _, .cons (.dec _) q, h, hM => by
      simp only [Path.clean, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨(agFict_mem_iff ag M _).2 (hM _ List.mem_cons_self),
        Path.clean_fict i M q h.2 fun b hb => hM b (List.mem_cons_of_mem _ hb)⟩
  | .ambiguity _ _, .cons (.amb _) _, h, _ => by simp [Path.clean] at h
  | .chance _ _ _, .cons (.chn _) q, h, hM => by
      simp only [Path.clean, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨h.1, Path.clean_fict i M q h.2 hM⟩

/-- path sums vanish along a path without decision nodes of the group -/
theorem pathSum_eq_zero_of_along (G : Group I) : ∀ {t : GTree S O K}
    (Δ : (q : Path t) → Step q.subtree → K) (p : Path t),
    (∀ b ∈ p.decLabelsAlong, ag b ∉ G) → pathSum ag G t Δ p = 0
  | _, _, .here, _ => rfl
  | .decision y _, Δ, .cons (.dec a) q, h => by
      refine (pathSum_cons_dec ag G Δ a q).trans ?_
      rw [ite_eq_right (h y List.mem_cons_self), zero_add]
      exact pathSum_eq_zero_of_along G _ q fun b hb => h b (List.mem_cons_of_mem _ hb)
  | .ambiguity _ _, Δ, .cons (.amb i) q, h =>
      (pathSum_cons_amb ag G Δ i q).trans (pathSum_eq_zero_of_along G _ q h)
  | .chance _ _ _, Δ, .cons (.chn i) q, h =>
      (pathSum_cons_chn ag G Δ i q).trans (pathSum_eq_zero_of_along G _ q h)

end along

namespace Graft

variable {u u' : GTree S O K}

theorem IsHole.decLabelsAlong {T T' : GTree S O K} {g : Graft u u' T T'} {p : Path T}
    {p' : Path T'} (hp : g.IsHole p p') : p'.decLabelsAlong = p.decLabelsAlong := by
  induction hp with
  | here => rfl
  | decision a _ ih => exact congrArg (List.cons _) ih
  | ambiguity i _ ih => exact ih
  | chance i _ ih => exact ih

theorem decLabels_new (hu' : u'.decLabels = []) : ∀ {T T' : GTree S O K} (_g : Graft u u' T T')
    {z : S.Y}, z ∈ T'.decLabels → z ∈ T.decLabels
  | _, _, .here, _, h => by rw [hu'] at h; cases h
  | _, _, .outcome _, _, h => h
  | _, _, .decision _ hc, _, h => by
      rcases GTree.mem_decLabels_decision.1 h with rfl | ⟨a, ha⟩
      · exact GTree.mem_decLabels_decision.2 (Or.inl rfl)
      · exact GTree.mem_decLabels_decision.2 (Or.inr ⟨a, decLabels_new hu' (hc a) ha⟩)
  | _, _, .ambiguity _ hc, _, h => by
      obtain ⟨i, hi⟩ := GTree.mem_decLabels_ambiguity.1 h
      exact GTree.mem_decLabels_ambiguity.2 ⟨i, decLabels_new hu' (hc i) hi⟩
  | _, _, .chance _ _ hc, _, h => by
      obtain ⟨i, hi⟩ := GTree.mem_decLabels_chance.1 h
      exact GTree.mem_decLabels_chance.2 ⟨i, decLabels_new hu' (hc i) hi⟩

theorem decLabels_old : ∀ {T T' : GTree S O K} (_g : Graft u u' T T') {z : S.Y},
    z ∈ T.decLabels → z ∈ T'.decLabels ∨ z ∈ u.decLabels
  | _, _, .here, _, h => Or.inr h
  | _, _, .outcome _, _, h => Or.inl h
  | _, _, .decision _ hc, _, h => by
      rcases GTree.mem_decLabels_decision.1 h with rfl | ⟨a, ha⟩
      · exact Or.inl (GTree.mem_decLabels_decision.2 (Or.inl rfl))
      · rcases decLabels_old (hc a) ha with h' | h'
        · exact Or.inl (GTree.mem_decLabels_decision.2 (Or.inr ⟨a, h'⟩))
        · exact Or.inr h'
  | _, _, .ambiguity _ hc, _, h => by
      obtain ⟨i, hi⟩ := GTree.mem_decLabels_ambiguity.1 h
      rcases decLabels_old (hc i) hi with h' | h'
      · exact Or.inl (GTree.mem_decLabels_ambiguity.2 ⟨i, h'⟩)
      · exact Or.inr h'
  | _, _, .chance _ _ hc, _, h => by
      obtain ⟨i, hi⟩ := GTree.mem_decLabels_chance.1 h
      rcases decLabels_old (hc i) hi with h' | h'
      · exact Or.inl (GTree.mem_decLabels_chance.2 ⟨i, h'⟩)
      · exact Or.inr h'

theorem nestPairs_new (hu' : u'.decLabels = []) : ∀ {T T' : GTree S O K} (_g : Graft u u' T T')
    {a b : S.Y}, (a, b) ∈ T'.nestPairs → (a, b) ∈ T.nestPairs
  | _, _, .here, _, _, h => by
      have := (GTree.mem_decLabels_of_nestPairs h).1
      rw [hu'] at this; cases this
  | _, _, .outcome _, _, _, h => h
  | _, _, .decision _ hc, _, _, h => by
      rcases GTree.mem_nestPairs_decision.1 h with ⟨c, ⟨rfl, hb⟩ | h'⟩
      · exact GTree.mem_nestPairs_decision.2 ⟨c, Or.inl ⟨rfl, decLabels_new hu' (hc c) hb⟩⟩
      · exact GTree.mem_nestPairs_decision.2 ⟨c, Or.inr (nestPairs_new hu' (hc c) h')⟩
  | _, _, .ambiguity _ hc, _, _, h => by
      obtain ⟨i, h'⟩ := GTree.mem_nestPairs_ambiguity.1 h
      exact GTree.mem_nestPairs_ambiguity.2 ⟨i, nestPairs_new hu' (hc i) h'⟩
  | _, _, .chance _ _ hc, _, _, h => by
      obtain ⟨i, h'⟩ := GTree.mem_nestPairs_chance.1 h
      exact GTree.mem_nestPairs_chance.2 ⟨i, nestPairs_new hu' (hc i) h'⟩

theorem nestPairs_old : ∀ {T T' : GTree S O K} (_g : Graft u u' T T') {a b : S.Y},
    (a, b) ∈ T.nestPairs → a ∉ u.decLabels → b ∉ u.decLabels → (a, b) ∈ T'.nestPairs
  | _, _, .here, _, _, h, ha, _ => absurd (GTree.mem_decLabels_of_nestPairs h).1 ha
  | _, _, .outcome _, _, _, h, _, _ => h
  | _, _, .decision _ hc, _, _, h, ha, hb => by
      rcases GTree.mem_nestPairs_decision.1 h with ⟨c, ⟨rfl, hb'⟩ | h'⟩
      · rcases decLabels_old (hc c) hb' with h'' | h''
        · exact GTree.mem_nestPairs_decision.2 ⟨c, Or.inl ⟨rfl, h''⟩⟩
        · exact absurd h'' hb
      · exact GTree.mem_nestPairs_decision.2 ⟨c, Or.inr (nestPairs_old (hc c) h' ha hb)⟩
  | _, _, .ambiguity _ hc, _, _, h, ha, hb => by
      obtain ⟨i, h'⟩ := GTree.mem_nestPairs_ambiguity.1 h
      exact GTree.mem_nestPairs_ambiguity.2 ⟨i, nestPairs_old (hc i) h' ha hb⟩
  | _, _, .chance _ _ hc, _, _, h, ha, hb => by
      obtain ⟨i, h'⟩ := GTree.mem_nestPairs_chance.1 h
      exact GTree.mem_nestPairs_chance.2 ⟨i, nestPairs_old (hc i) h' ha hb⟩

section noL
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε]

/-- without labels of the hole, the trees have the same likelihoods -/
theorem like_back_of_noL (hu : u.decLabels ≠ []) (σ τ : Profile S) :
    ∀ {T T' : GTree S O K} (g : Graft u u' T T'), (∀ z ∈ T.decLabels, z ∉ u.decLabels) →
    ∀ (r : Res T) (r' : Res T'), g.RelRes r r' → like ag G ε σ τ T' r' = like ag G ε σ τ T r
  | _, _, .here, h, _, _, _ => by
      obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ hu
      exact absurd hz (h z hz)
  | _, _, .outcome _, _, _, _, _ => rfl
  | _, _, .decision _ hc, h, r, r', hrel => by
      simp only [like]
      exact like_back_of_noL hu σ τ (hc _)
        (fun z hz => h z (GTree.mem_decLabels_decision.2 (Or.inr ⟨_, hz⟩))) _ _ (hrel _)
  | _, _, .ambiguity _ hc, h, (i, r), (i', r'), hrel => by
      obtain ⟨rfl, hrel⟩ := hrel
      simp only [like]
      exact like_back_of_noL hu σ τ (hc i)
        (fun z hz => h z (GTree.mem_decLabels_ambiguity.2 ⟨i, hz⟩)) _ _ (hrel i)
  | _, _, .chance _ _ hc, h, r, r', hrel => by
      simp only [like]
      congr 1
      exact List.map_congr_left fun i _ => by
        rw [like_back_of_noL hu σ τ (hc i)
          (fun z hz => h z (GTree.mem_decLabels_chance.2 ⟨i, hz⟩)) _ _ (hrel i)]

theorem likeAt_back_of_noL (hu : u.decLabels ≠ []) (σ τ : Profile S) :
    ∀ {T T' : GTree S O K} (g : Graft u u' T T') (x : Path T') (r : Res T) (r' : Res T'),
    g.out x = true → g.RelRes r r' →
    (∀ z ∈ (g.back x).subtree.decLabels, z ∉ u.decLabels) →
      likeAt ag G ε σ τ T' r' x = likeAt ag G ε σ τ T r (g.back x)
  | _, _, .here, _, _, _, h, _, _ => by simp [out] at h
  | _, _, .outcome _, .here, _, _, _, _, _ => rfl
  | _, _, .decision y hc, .here, r, r', _, hrel, h =>
      like_back_of_noL ag G ε hu σ τ (.decision y hc) h r r' hrel
  | _, _, .decision _ hc, .cons (.dec a) q, r, r', hx, hrel, h =>
      likeAt_back_of_noL hu σ τ (hc a) q (r a) (r' a) hx (hrel a) h
  | _, _, .ambiguity ι hc, .here, r, r', _, hrel, h =>
      like_back_of_noL ag G ε hu σ τ (.ambiguity ι hc) h r r' hrel
  | _, _, .ambiguity _ hc, .cons (.amb i) q, (_, r), (_, r'), hx, hrel, h =>
      likeAt_back_of_noL hu σ τ (hc i) q (r i) (r' i) hx (hrel.2 i) h
  | _, _, .chance ι p hc, .here, r, r', _, hrel, h =>
      like_back_of_noL ag G ε hu σ τ (.chance ι p hc) h r r' hrel
  | _, _, .chance _ _ hc, .cons (.chn i) q, r, r', hx, hrel, h =>
      likeAt_back_of_noL hu σ τ (hc i) q (r i) (r' i) hx (hrel i) h

end noL

end Graft

/-! ### The theorem -/

theorem Rb_odrsuw_eq_zero_of_pathSum {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I)
    (ε : Event O) [DecidablePred ε] {T : GTree S O K} (p : Path T)
    (h : ∀ τ (r : Res T), pathSum ag G T (riskZ_odrsuw ownerInfo ag G ε T τ r) p = 0) :
    Rb_odrsuw ownerInfo ag G ε T p = 0 := by
  unfold Rb_odrsuw
  rw [pmax_congr fun τ => rmax_congr fun r => h τ r, ForwardF.rmax_const, ForwardF.pmax_const]

/-- the path sum to a position in the hole vanishes for a group owning no label along the path
and no label of the hole -/
theorem pathSum_hole_zero {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) {T : GTree S O K}
    (Δ : (q : Path T) → Step q.subtree → K) (pw : Path T) (q : Path pw.subtree)
    (hA : ∀ b ∈ pw.decLabelsAlong, ag b ∉ G) (hL : ∀ z ∈ pw.subtree.decLabels, ag z ∉ G) :
    pathSum ag G T Δ (pw.append q) = 0 := by
  rw [pathSum_append, pathSum_eq_zero_of_along ag G Δ pw hA, zero_add]
  refine List.sum_eq_zero fun v hv => ?_
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv
  have : (pw.extendPrefix x).1.subtree.isGdec ag G = false := by
    rw [Path.subtree_extendPrefix']; exact isGdec_false_of_noG ag G hL x.1
  simp [this]

open Graft in
/-- **odrsuw.t satisfies (SEQ).**  Every union of atoms either contains the labels of the hole
and the labels along the path to it (one atom: they are nested and belong to `i`), and then
(SEQ) for variant 6 applies to the fictitious group, or contains none of them, and then the
fictitious group's values vanish inside the hole and do not see the replacement outside it.
The unions of atoms of `T'` lift to unions of atoms of `T` by adding or removing the labels of
the hole, which do not occur in `T'` -/
theorem odrsuw_t_SEQ : (odrsuw_t K).SEQ := by
  intro I O _ S ag G i ε _ T T' u σ₀ g pw pw' hp hwf hi hdec hown hamb hopt hctx hS2 hclean
  obtain ⟨hs1, hs2⟩ := hp.subtree
  have hu' : (u.play σ₀).decLabels = [] := GTree.decLabels_play σ₀ u
  obtain ⟨y0, hy0⟩ := GTree.label?_of_isDecision hdec
  have hy0L : y0 ∈ u.decLabels := GTree.mem_decLabels_of_label (Path.here : Path u) hy0
  have huL : u.decLabels ≠ [] := List.ne_nil_of_mem hy0L
  have hy0pw : pw.subtree.label? = some y0 := by rw [hs1]; exact hy0
  have hLpw : ∀ z, z ∈ pw.subtree.decLabels ↔ z ∈ u.decLabels := fun z => by rw [hs1]
  have hagA : ∀ b ∈ pw.decLabelsAlong, ag b = i := Path.ag_of_clean ag i pw hclean
  have hAlong' : pw'.decLabelsAlong = pw.decLabelsAlong := hp.decLabelsAlong
  -- the labels of the hole and along the path lie in one atom
  have hcase : ∀ M : Finset S.Y, T.AtomClosed ag M →
      (y0 ∈ M → (∀ z ∈ u.decLabels, z ∈ M) ∧ ∀ b ∈ pw.decLabelsAlong, b ∈ M) ∧
      (y0 ∉ M → (∀ z ∈ u.decLabels, z ∉ M) ∧ ∀ b ∈ pw.decLabelsAlong, b ∉ M) := by
    intro M hM
    have hz : ∀ z ∈ u.decLabels, (y0 ∈ M ↔ z ∈ M) := by
      intro z hz
      rcases GTree.mem_decLabels_label hy0 hz with rfl | hn
      · exact Iff.rfl
      · have hn' : (y0, z) ∈ pw.subtree.nestPairs := by rw [hs1]; exact hn
        exact hM _ (GTree.nestPairs_subtree pw hn') ((hown y0 hy0L).trans (hown z hz).symm)
    have hb : ∀ b ∈ pw.decLabelsAlong, (b ∈ M ↔ y0 ∈ M) := fun b hb =>
      hM _ (Path.decLabelsAlong_nested pw hb ((hLpw y0).2 hy0L))
        ((hagA b hb).trans (hown y0 hy0L).symm)
    exact ⟨fun h => ⟨fun z hz' => (hz z hz').1 h, fun b hb' => (hb b hb').2 h⟩,
      fun h => ⟨fun z hz' hzM => h ((hz z hz').2 hzM), fun b hb' hbM => h ((hb b hb').1 hbM)⟩⟩
  -- case A: the fictitious group owns the hole and the path
  have caseA : ∀ M : Finset S.Y, (∀ z ∈ u.decLabels, z ∈ M) → (∀ b ∈ pw.decLabelsAlong, b ∈ M) →
      (∀ q' : Path T', g.out q' = true → Rb_odrsuw ownerInfo (agFict ag M) {none} ε T' q' =
        Rb_odrsuw ownerInfo (agFict ag M) {none} ε T (g.back q')) ∧
      (∀ (q : Path pw.subtree) (q' : Path pw'.subtree),
        Rb_odrsuw ownerInfo (agFict ag M) {none} ε T (pw.append q) =
          Rb_odrsuw ownerInfo (agFict ag M) {none} ε T' (pw'.append q') +
            Rb_odrsuw ownerInfo (agFict ag M) {none} ε pw.subtree q) := fun M hL hA =>
    Graft.Rb_odrsuw_seq (agFict ag M) {none} ε σ₀ g hp hwf hamb
      (fun z hz => (agFict_mem_iff ag M z).2 (hL z hz)) hopt hctx hS2
      (Path.clean_fict ag i M pw hclean hA)
  -- case B: the fictitious group owns neither
  have caseBi : ∀ M : Finset S.Y, (∀ z ∈ u.decLabels, z ∉ M) →
      (∀ b ∈ pw.decLabelsAlong, b ∉ M) → ∀ q' : Path T', g.out q' = true →
        Rb_odrsuw ownerInfo (agFict ag M) {none} ε T' q' =
          Rb_odrsuw ownerInfo (agFict ag M) {none} ε T (g.back q') := by
    intro M _ hA q' hq
    refine (Graft.Rb_odrsuw_back g hu' hctx ?_ q' (Graft.out_outP g q' hq)).symm
    intro x z hx hzM τ r r' hrel a
    have hzM' : z ∈ M := (agFict_mem_iff ag M z).1 hzM
    have hxo := Graft.out_of_label hu' g x hx
    have hzu : z ∉ u.decLabels := hctx z (GTree.mem_decLabels_of_label x hx)
    have hbx : (g.back x).subtree.label? = some z := by rw [Graft.label_back g x hxo]; exact hx
    have hnoL : ∀ z' ∈ (g.back x).subtree.decLabels, z' ∉ u.decLabels := by
      intro z' hz' hz'L
      obtain ⟨w, hw⟩ := GTree.exists_path_of_mem_decLabels hz'
      have hw' : ((g.back x).append w).subtree.label? = some z' := by
        rw [Path.subtree_append]; exact hw
      obtain ⟨qb, hqb⟩ := hS2 _ z' hw' hz'L
      rcases Path.append_eq_append _ _ _ _ hqb with ⟨v, hv⟩ | ⟨v, hv⟩
      · cases v with
        | here =>
          have e : pw.subtree = (g.back x).subtree := by rw [hv, Path.subtree_append]; rfl
          rw [e, hbx] at hy0pw
          exact hzu ((Option.some.inj hy0pw) ▸ hy0L)
        | cons s v0 =>
          have h1 := Path.label_mem_decLabelsAlong (g.back x) s v0 hbx
          rw [← hv] at h1
          exact hA z h1 hzM'
      · have e : (g.back x).subtree.label? = v.subtree.label? := by rw [hv, Path.subtree_append]
        exact hzu ((hLpw z).1 (GTree.mem_decLabels_of_label v (e ▸ hbx)))
    exact ⟨pmin_congr fun σ => Graft.likeAt_back_of_noL _ _ ε huL _ τ g x r r' hxo hrel hnoL,
      pmin_congr fun σ => Graft.likeAt_back_of_noL _ _ ε huL _ τ g x r r' hxo hrel hnoL⟩
  have caseBii : ∀ M : Finset S.Y, (∀ z ∈ u.decLabels, z ∉ M) →
      (∀ b ∈ pw.decLabelsAlong, b ∉ M) → ∀ (q : Path pw.subtree) (q' : Path pw'.subtree),
        Rb_odrsuw ownerInfo (agFict ag M) {none} ε T (pw.append q) = 0 ∧
        Rb_odrsuw ownerInfo (agFict ag M) {none} ε T' (pw'.append q') = 0 ∧
        Rb_odrsuw ownerInfo (agFict ag M) {none} ε pw.subtree q = 0 := by
    intro M hL hA q q'
    have hA1 : ∀ b ∈ pw.decLabelsAlong, agFict ag M b ∉ ({none} : Finset (Option I)) :=
      fun b hb h => hA b hb ((agFict_mem_iff ag M b).1 h)
    have hL1 : ∀ z ∈ pw.subtree.decLabels, agFict ag M z ∉ ({none} : Finset (Option I)) :=
      fun z hz h => hL z ((hLpw z).1 hz) ((agFict_mem_iff ag M z).1 h)
    refine ⟨Rb_odrsuw_eq_zero_of_pathSum _ _ ε _ fun τ r => pathSum_hole_zero _ _ _ pw q hA1 hL1,
      Rb_odrsuw_eq_zero_of_pathSum _ _ ε _ fun τ r => pathSum_hole_zero _ _ _ pw' q' (by
        rw [hAlong']; exact hA1) (by rw [hs2, hu']; intro z hz; cases hz),
      Rb_odrsuw_eq_zero_of_noG _ _ ε _ hL1 q⟩
  -- unions of atoms of `T` are unions of atoms of `T'`
  have hsubAS : atomSets ag T G ⊆ atomSets ag T' G := fun M hM =>
    mem_atomSets.2 ⟨(mem_atomSets.1 hM).1,
      fun pr hpr hag => (mem_atomSets.1 hM).2 pr (Graft.nestPairs_new hu' g hpr) hag⟩
  -- nested pairs of `T` touching the hole
  have de1 : ∀ a b : S.Y, (a, b) ∈ T.nestPairs → b ∈ u.decLabels →
      a ∈ u.decLabels ∨ a ∈ pw.decLabelsAlong := by
    intro a b h hb
    obtain ⟨xa, hxa, hbx⟩ := GTree.exists_path_of_nestPairs h
    obtain ⟨w, hw⟩ := GTree.exists_path_of_mem_decLabels hbx
    have hw' : (xa.append w).subtree.label? = some b := by rw [Path.subtree_append]; exact hw
    obtain ⟨qb, hqb⟩ := hS2 _ b hw' hb
    rcases Path.append_eq_append _ _ _ _ hqb with ⟨v, hv⟩ | ⟨v, hv⟩
    · cases v with
      | here =>
        have e : pw.subtree = xa.subtree := by rw [hv, Path.subtree_append]; rfl
        rw [e, hxa] at hy0pw
        exact Or.inl ((Option.some.inj hy0pw) ▸ hy0L)
      | cons s v0 =>
        have h1 := Path.label_mem_decLabelsAlong xa s v0 hxa
        rw [← hv] at h1
        exact Or.inr h1
    · have e : xa.subtree.label? = v.subtree.label? := by rw [hv, Path.subtree_append]
      exact Or.inl ((hLpw a).1 (GTree.mem_decLabels_of_label v (e ▸ hxa)))
  have de2 : ∀ a b : S.Y, (a, b) ∈ T.nestPairs → a ∈ u.decLabels → b ∈ u.decLabels := by
    intro a b h ha
    obtain ⟨xa, hxa, hbx⟩ := GTree.exists_path_of_nestPairs h
    obtain ⟨qa, rfl⟩ := hS2 xa a hxa ha
    rw [Path.subtree_append] at hbx
    exact (hLpw b).1 (GTree.decLabels_subtree qa hbx)
  have hLG : ∀ z ∈ u.decLabels.toFinset, z ∈ labelsOf ag G := fun z hz =>
    mem_labelsOf.2 ((hown z (List.mem_toFinset.1 hz)).symm ▸ hi)
  -- lifting unions of atoms of `T'`
  have hlift : ∀ M' ∈ atomSets ag T' G,
      ((∀ b ∈ pw.decLabelsAlong, b ∈ M') → M' ∪ u.decLabels.toFinset ∈ atomSets ag T G) ∧
      ((∀ b ∈ pw.decLabelsAlong, b ∉ M') → M' \ u.decLabels.toFinset ∈ atomSets ag T G) := by
    intro M' hM'
    obtain ⟨hM'G, hM'c⟩ := mem_atomSets.1 hM'
    refine ⟨fun hA => mem_atomSets.2 ⟨Finset.union_subset hM'G hLG, ?_⟩,
      fun hA => mem_atomSets.2 ⟨Finset.sdiff_subset.trans hM'G, ?_⟩⟩
    · rintro ⟨a, b⟩ hpr hag
      simp only [Finset.mem_union, List.mem_toFinset]
      by_cases hb : b ∈ u.decLabels
      · rcases de1 a b hpr hb with ha | ha
        · exact iff_of_true (Or.inr ha) (Or.inr hb)
        · exact iff_of_true (Or.inl (hA a ha)) (Or.inr hb)
      · have ha : a ∉ u.decLabels := fun ha => hb (de2 a b hpr ha)
        simp only [ha, hb, or_false]
        exact hM'c _ (Graft.nestPairs_old g hpr ha hb) hag
    · rintro ⟨a, b⟩ hpr hag
      simp only [Finset.mem_sdiff, List.mem_toFinset]
      by_cases hb : b ∈ u.decLabels
      · rcases de1 a b hpr hb with ha | ha
        · exact iff_of_false (fun h => h.2 ha) (fun h => h.2 hb)
        · exact iff_of_false (fun h => hA a ha h.1) (fun h => h.2 hb)
      · have ha : a ∉ u.decLabels := fun ha => hb (de2 a b hpr ha)
        simp only [ha, hb, not_false_eq_true, and_true]
        exact hM'c _ (Graft.nestPairs_old g hpr ha hb) hag
  -- the labels of the hole do not occur in `T'`
  have hocc : ∀ M M' : Finset S.Y, (∀ y ∈ T'.decLabels, y ∈ M ↔ y ∈ M') → ∀ p : Path T',
      Rb_odrsuw ownerInfo (agFict ag M) {none} ε T' p = Rb_odrsuw ownerInfo (agFict ag M') {none} ε T' p :=
    fun M M' h p => (odrsuw_occOnly S (agFict ag M) (agFict ag M') T' ε {none} {none}
      (fun y hy => by rw [agFict_mem_iff, agFict_mem_iff]; exact h y hy) p).1
  have hoccU : ∀ M' : Finset S.Y, ∀ p : Path T',
      Rb_odrsuw ownerInfo (agFict ag (M' ∪ u.decLabels.toFinset)) {none} ε T' p =
        Rb_odrsuw ownerInfo (agFict ag M') {none} ε T' p := fun M' p =>
    hocc _ _ (fun y hy => by
      simp only [Finset.mem_union, List.mem_toFinset, hctx y hy, or_false]) p
  have hoccD : ∀ M' : Finset S.Y, ∀ p : Path T',
      Rb_odrsuw ownerInfo (agFict ag (M' \ u.decLabels.toFinset)) {none} ε T' p =
        Rb_odrsuw ownerInfo (agFict ag M') {none} ε T' p := fun M' p =>
    hocc _ _ (fun y hy => by
      simp only [Finset.mem_sdiff, List.mem_toFinset, hctx y hy, not_false_eq_true, and_true]) p
  -- the subtree taken alone: owning the hole is owning the group's part of it
  have hoccS : ∀ M : Finset S.Y, (∀ z ∈ u.decLabels, z ∈ M) → ∀ q : Path pw.subtree,
      Rb_odrsuw ownerInfo (agFict ag M) {none} ε pw.subtree q = Rb_odrsuw ownerInfo ag G ε pw.subtree q :=
    fun M hL q => (odrsuw_occOnly S (agFict ag M) ag pw.subtree ε {none} G (fun y hy => by
      rw [agFict_mem_iff]
      have hyL := (hLpw y).1 hy
      exact iff_of_true (hL y hyL) ((hown y hyL).symm ▸ hi)) q).1
  -- if not all labels along the path are owned, none is
  have hnone : ∀ M' ∈ atomSets ag T' G, ¬ (∀ b ∈ pw.decLabelsAlong, b ∈ M') →
      ∀ b ∈ pw.decLabelsAlong, b ∉ M' := by
    intro M' hM' hn b hb hbM
    apply hn
    intro b' hb'
    have hb1 : b ∈ pw'.decLabelsAlong := hAlong' ▸ hb
    have hb2 : b' ∈ pw'.decLabelsAlong := hAlong' ▸ hb'
    rcases Path.decLabelsAlong_pairwise pw' hb2 hb1 with e | h | h
    · exact e ▸ hbM
    · exact ((mem_atomSets.1 hM').2 _ h ((hagA b' hb').trans (hagA b hb).symm)).2 hbM
    · exact ((mem_atomSets.1 hM').2 _ h ((hagA b hb).trans (hagA b' hb').symm)).1 hbM
  refine ⟨fun q' hq _ => ?_, fun q q' _ _ => ?_⟩
  · -- (i)
    show (atomSets ag T' G).sup' ⟨∅, empty_mem_atomSets ag T' G⟩
        (fun M => Rb_odrsuw ownerInfo (agFict ag M) {none} ε T' q') =
      (atomSets ag T G).sup' ⟨∅, empty_mem_atomSets ag T G⟩
        (fun M => Rb_odrsuw ownerInfo (agFict ag M) {none} ε T (g.back q'))
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun M' hM' => ?_
      by_cases hA : ∀ b ∈ pw.decLabelsAlong, b ∈ M'
      · have hM := (hlift M' hM').1 hA
        rw [← hoccU M' q', (caseA _ (fun z hz => Finset.mem_union_right _ (List.mem_toFinset.2 hz))
          (fun b hb => Finset.mem_union_left _ (hA b hb))).1 q' hq]
        exact Finset.le_sup' (fun M => Rb_odrsuw ownerInfo (agFict ag M) {none} ε T (g.back q')) hM
      · have hA' := hnone M' hM' hA
        have hM := (hlift M' hM').2 hA'
        rw [← hoccD M' q', caseBi _ (fun z hz h => (Finset.mem_sdiff.1 h).2 (List.mem_toFinset.2 hz))
          (fun b hb h => hA' b hb (Finset.mem_sdiff.1 h).1) q' hq]
        exact Finset.le_sup' (fun M => Rb_odrsuw ownerInfo (agFict ag M) {none} ε T (g.back q')) hM
    · refine Finset.sup'_le _ _ fun M hM => ?_
      have hMT := (mem_atomSets.1 hM).2
      by_cases hy : y0 ∈ M
      · obtain ⟨hL, hA⟩ := (hcase M hMT).1 hy
        rw [← (caseA M hL hA).1 q' hq]
        exact Finset.le_sup' (fun M => Rb_odrsuw ownerInfo (agFict ag M) {none} ε T' q') (hsubAS hM)
      · obtain ⟨hL, hA⟩ := (hcase M hMT).2 hy
        rw [← caseBi M hL hA q' hq]
        exact Finset.le_sup' (fun M => Rb_odrsuw ownerInfo (agFict ag M) {none} ε T' q') (hsubAS hM)
  · -- (ii)
    have hB : (odrsuw_t K).Rb S ag pw.subtree ε G q = Rb_odrsuw ownerInfo ag G ε pw.subtree q := by
      apply le_antisymm
      · refine RF.atomClosure_Rb_le _ ag _ ε fun N hN => ?_
        show Rb_odrsuw ownerInfo (agFict ag N) {none} ε pw.subtree q ≤ _
        by_cases hy : y0 ∈ N
        · have hL : ∀ z ∈ u.decLabels, z ∈ N := by
            intro z hz
            rcases GTree.mem_decLabels_label hy0 hz with rfl | hn
            · exact hy
            · have hn' : (y0, z) ∈ pw.subtree.nestPairs := by rw [hs1]; exact hn
              exact ((mem_atomSets.1 hN).2 _ hn' ((hown y0 hy0L).trans (hown z hz).symm)).1 hy
          rw [hoccS N hL q]
        · have hL1 : ∀ z ∈ pw.subtree.decLabels, agFict ag N z ∉ ({none} : Finset (Option I)) := by
            intro z hz h
            have hzN := (agFict_mem_iff ag N z).1 h
            rcases GTree.mem_decLabels_label hy0pw hz with rfl | hn
            · exact hy hzN
            · exact hy (((mem_atomSets.1 hN).2 _ hn
                ((hown y0 hy0L).trans (hown z ((hLpw z).1 hz)).symm)).2 hzN)
          rw [Rb_odrsuw_eq_zero_of_noG _ _ ε _ hL1 q]
          exact Rb_odrsuw_nonneg ownerInfo ag G ε q
      · exact RF.le_atomClosure_Rb_self _ ag pw.subtree ε odrsuw_ownOnly q
    rw [hB]
    show (atomSets ag T G).sup' ⟨∅, empty_mem_atomSets ag T G⟩
        (fun M => Rb_odrsuw ownerInfo (agFict ag M) {none} ε T (pw.append q)) =
      (atomSets ag T' G).sup' ⟨∅, empty_mem_atomSets ag T' G⟩
        (fun M => Rb_odrsuw ownerInfo (agFict ag M) {none} ε T' (pw'.append q')) +
        Rb_odrsuw ownerInfo ag G ε pw.subtree q
    have hnn : 0 ≤ (atomSets ag T' G).sup' ⟨∅, empty_mem_atomSets ag T' G⟩
        (fun M => Rb_odrsuw ownerInfo (agFict ag M) {none} ε T' (pw'.append q')) :=
      (Rb_odrsuw_nonneg ownerInfo _ _ ε _).trans (Finset.le_sup'
        (fun M => Rb_odrsuw ownerInfo (agFict ag M) {none} ε T' (pw'.append q'))
        (empty_mem_atomSets ag T' G))
    have hB0 := Rb_odrsuw_nonneg ownerInfo ag G ε q
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun M hM => ?_
      have hMT := (mem_atomSets.1 hM).2
      by_cases hy : y0 ∈ M
      · obtain ⟨hL, hA⟩ := (hcase M hMT).1 hy
        rw [(caseA M hL hA).2 q q', hoccS M hL q]
        have := Finset.le_sup'
          (fun M => Rb_odrsuw ownerInfo (agFict ag M) {none} ε T' (pw'.append q')) (hsubAS hM)
        linarith
      · obtain ⟨hL, hA⟩ := (hcase M hMT).2 hy
        rw [(caseBii M hL hA q q').1]
        linarith
    · -- the value of the whole group is attained with the hole owned
      have hall : Rb_odrsuw ownerInfo ag G ε pw.subtree q ≤
          (atomSets ag T G).sup' ⟨∅, empty_mem_atomSets ag T G⟩
            (fun M => Rb_odrsuw ownerInfo (agFict ag M) {none} ε T (pw.append q)) := by
        have hM := RF.labelsOf_mem_atomSets ag T (G := G)
        have hL : ∀ z ∈ u.decLabels, z ∈ labelsOf ag G := fun z hz =>
          mem_labelsOf.2 ((hown z hz).symm ▸ hi)
        have hA : ∀ b ∈ pw.decLabelsAlong, b ∈ labelsOf ag G := fun b hb =>
          mem_labelsOf.2 ((hagA b hb).symm ▸ hi)
        refine le_trans ?_ (Finset.le_sup'
          (fun M => Rb_odrsuw ownerInfo (agFict ag M) {none} ε T (pw.append q)) hM)
        rw [(caseA _ hL hA).2 q q', hoccS _ hL q]
        linarith [Rb_odrsuw_nonneg ownerInfo (agFict ag (labelsOf ag G)) {none} ε (pw'.append q')]
      have key : (atomSets ag T' G).sup' ⟨∅, empty_mem_atomSets ag T' G⟩
          (fun M => Rb_odrsuw ownerInfo (agFict ag M) {none} ε T' (pw'.append q')) ≤
          (atomSets ag T G).sup' ⟨∅, empty_mem_atomSets ag T G⟩
            (fun M => Rb_odrsuw ownerInfo (agFict ag M) {none} ε T (pw.append q)) -
            Rb_odrsuw ownerInfo ag G ε pw.subtree q := by
        refine Finset.sup'_le _ _ fun M' hM' => ?_
        by_cases hA : ∀ b ∈ pw.decLabelsAlong, b ∈ M'
        · have hM := (hlift M' hM').1 hA
          have hL : ∀ z ∈ u.decLabels, z ∈ M' ∪ u.decLabels.toFinset := fun z hz =>
            Finset.mem_union_right _ (List.mem_toFinset.2 hz)
          have hA2 : ∀ b ∈ pw.decLabelsAlong, b ∈ M' ∪ u.decLabels.toFinset := fun b hb =>
            Finset.mem_union_left _ (hA b hb)
          have e := (caseA _ hL hA2).2 q q'
          rw [hoccU M', hoccS _ hL q] at e
          have := Finset.le_sup' (fun M => Rb_odrsuw ownerInfo (agFict ag M) {none} ε T (pw.append q)) hM
          linarith
        · have hA' := hnone M' hM' hA
          have hz : Rb_odrsuw ownerInfo (agFict ag M') {none} ε T' (pw'.append q') = 0 :=
            Rb_odrsuw_eq_zero_of_pathSum _ _ ε _ fun τ r => pathSum_hole_zero _ _ _ pw' q' (by
              rw [hAlong']; exact fun b hb h => hA' b hb ((agFict_mem_iff ag M' b).1 h))
              (by rw [hs2, hu']; intro z hz; cases hz)
          simp only [hz]
          linarith
      linarith

/-! ## What (CALb⁰) and (SEQ) force -/

namespace Examples.TwoStage

/-- the repeated risk: `i` chooses safe (`0`) or risk (`1`); after risk, harm with probability
`p`, otherwise `i` decides again (safe, or risk: harm with probability `p`).  Outcomes:
`0` safe, `1` harm after the first risk, `2` safe after luck, `3` harm after the second risk,
`4` no harm after the second risk -/
abbrev Sg : Sig := { Y := Fin 2, ys := [0, 1], mem_ys := by decide, act := fun _ => .fin 1 }

def ag : Sg.Y → Unit := fun _ => ()
def G : Finset Unit := {()}
def ε (o : Fin 5) : Prop := o = 1 ∨ o = 3
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 1 ∨ o = 3))

/-- the second decision -/
abbrev u (p : K) : GTree Sg (Fin 5) K :=
  .decision 1 ![.outcome 2, .chance (.fin 1) ![p, 1 - p] ![.outcome 3, .outcome 4]]
abbrev T (p : K) : GTree Sg (Fin 5) K :=
  .decision 0 ![.outcome 0, .chance (.fin 1) ![p, 1 - p] ![.outcome 1, u p]]
/-- the second decision replaced by its optimal lottery (safe) -/
abbrev T' (p : K) : GTree Sg (Fin 5) K :=
  .decision 0 ![.outcome 0, .chance (.fin 1) ![p, 1 - p] ![.outcome 1, .outcome 2]]
/-- safe everywhere -/
def σ₀ : Profile Sg := fun _ => (0 : Fin 2)

def gc (p : K) : (j : Fin 2) → Graft (u p) ((u p).play σ₀)
    (![GTree.outcome 1, u p] j) (![GTree.outcome 1, GTree.outcome 2] j)
  | 0 => .outcome 1
  | 1 => .here

def gch (p : K) : (a : Fin 2) → Graft (u p) ((u p).play σ₀)
    (![GTree.outcome 0, GTree.chance (.fin 1) ![p, 1 - p] ![GTree.outcome 1, u p]] a)
    (![GTree.outcome 0, GTree.chance (.fin 1) ![p, 1 - p] ![GTree.outcome 1, GTree.outcome 2]] a)
  | 0 => .outcome 0
  | 1 => .chance (.fin 1) ![p, 1 - p] (gc p)

def g (p : K) : Graft (u p) ((u p).play σ₀) (T p) (T' p) :=
  Graft.decision (S := Sg) (O := Fin 5) (u := u p) (u' := (u p).play σ₀) (0 : Fin 2) (gch p)

def pw (p : K) : Path (T p) := .cons (.dec 1) (.cons (.chn 1) .here)
def pw' (p : K) : Path (T' p) := .cons (.dec 1) (.cons (.chn 1) .here)
/-- risk, harm -/
def h1 (p : K) : Path (T p) := .cons (.dec 1) (.cons (.chn 0) .here)
/-- risk, lucky, safe -/
def s2 (p : K) : Path (T p) := .cons (.dec 1) (.cons (.chn 1) (.cons (.dec 0) .here))
/-- risk, lucky, risk, harm -/
def h2 (p : K) : Path (T p) :=
  .cons (.dec 1) (.cons (.chn 1) (.cons (.dec 1) (.cons (.chn 0) .here)))

theorem isHole (p : K) : (g p).IsHole (pw p) (pw' p) :=
  Graft.IsHole.decision (S := Sg) (O := Fin 5) (u := u p) (u' := (u p).play σ₀) (y := (0 : Fin 2))
    (h := gch p) (1 : Fin 2)
    (Graft.IsHole.chance (S := Sg) (O := Fin 5) (u := u p) (u' := (u p).play σ₀) (ι := .fin 1)
      (pr := ![p, 1 - p]) (h := gc p) (1 : Fin 2) Graft.IsHole.here)

theorem wfT (p : K) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : (T p).WF := by
  have h1 : 0 ≤ 1 - p := by linarith
  simp [u, GTree.WF, GTree.wfB, GTree.countLabel, positionsWithLabel, Ix.elems,
    List.finRange, hp0, h1]
  all_goals (repeat' constructor)

theorem wfT' (p : K) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : (T' p).WF := by
  have h1 : 0 ≤ 1 - p := by linarith
  simp [GTree.WF, GTree.wfB, GTree.countLabel, positionsWithLabel, Ix.elems,
    List.finRange, hp0, h1]
  all_goals (repeat' constructor)

theorem wfu (p : K) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : (u p).WF := by
  have h1 : 0 ≤ 1 - p := by linarith
  simp [GTree.WF, GTree.wfB, GTree.countLabel, positionsWithLabel, Ix.elems,
    List.finRange, hp0, h1]
  all_goals (repeat' constructor)

theorem lotP_risk (p : K) :
    lotP ε (GTree.chance (S := Sg) (O := Fin 5) (.fin 1) ![p, 1 - p] ![.outcome 1, .outcome 2]) =
      p := by
  simp [lotP, Ix.elems, List.finRange, ε]

theorem lotP_risk2 (p : K) :
    lotP ε (GTree.chance (S := Sg) (O := Fin 5) (.fin 1) ![p, 1 - p] ![.outcome 3, .outcome 4]) =
      p := by
  simp [lotP, Ix.elems, List.finRange, ε]

end Examples.TwoStage

namespace Examples.TwoStage

/-- (SEQ) in the repeated risk, at the three outcomes -/
theorem seq_values (R : RF K) (hS : R.SEQ) (p : K) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    R.Rb Sg ag (T p) ε G (h1 p) = R.Rb Sg ag (T' p) ε G (.cons (.dec 1) (.cons (.chn 0) .here)) ∧
    R.Rb Sg ag (T p) ε G (s2 p) = R.Rb Sg ag (T' p) ε G (.cons (.dec 1) (.cons (.chn 1) .here)) +
      R.Rb Sg ag (u p) ε G (.cons (.dec 0) .here) ∧
    R.Rb Sg ag (T p) ε G (h2 p) = R.Rb Sg ag (T' p) ε G (.cons (.dec 1) (.cons (.chn 1) .here)) +
      R.Rb Sg ag (u p) ε G (.cons (.dec 1) (.cons (.chn 0) .here)) := by
  have hopt : ∀ (σ : Profile Sg) (r : Res (u p)), wlike ε σ₀ (u p) r ≤ wlike ε σ (u p) r := by
    intro σ r
    show (0 : K) ≤ _
    simp only [wlike]
    generalize σ 1 = a
    fin_cases a
    · simp [wlike, ε]
    · simp [wlike, ε, Ix.elems, List.finRange, hp0]
  have hS2 : ∀ (x : Path (T p)) (z : Sg.Y), x.subtree.label? = some z → z ∈ (u p).decLabels →
      ∃ q : Path (pw p).subtree, x = (pw p).append q := by
    intro x z hx hz
    have hz1 : z = 1 := by
      simp [GTree.decLabels, Ix.elems, List.finRange] at hz; exact hz
    subst hz1
    have hmem := (mem_positionsWithLabel 1 x).2 hx
    have hpos : positionsWithLabel 1 (T p) = [pw p] := rfl
    rw [hpos, List.mem_singleton] at hmem
    exact ⟨.here, hmem⟩
  have hclean : Path.clean ag {()} (pw p) = true := by
    have h1 : (0 : K) < 1 - p := by linarith
    show (decide (ag 0 ∈ ({()} : Finset Unit)) && (decide ((0 : K) < ![p, 1 - p] 1) && true)) = true
    simp [h1]
  obtain ⟨hi, hii⟩ := hS Sg ag G () ε (T p) (T' p) (u p) σ₀ (g p) (pw p) (pw' p) (isHole p)
    (wfT p hp0 hp1.le) (Finset.mem_singleton_self _) rfl (fun _ _ => rfl) rfl hopt
    (by intro z hz hz'; simp [GTree.decLabels, Ix.elems, List.finRange] at hz hz'
        rw [hz] at hz'; exact absurd hz' (by decide)) hS2 hclean
  exact ⟨(hi (.cons (.dec 1) (.cons (.chn 0) .here)) (by rfl) rfl).symm,
    hii (.cons (.dec 0) .here) .here rfl rfl,
    hii (.cons (.dec 1) (.cons (.chn 0) .here)) .here rfl rfl⟩

end Examples.TwoStage

namespace RF

variable (R : RF K)

open Examples.TwoStage in
/-- **(CALb⁰) and (SEQ) force the values of the repeated risk**: `p` after the first risk
(harm, or luck followed by the safe choice) and `2p` after the second risk -/
theorem CALb0_SEQ_twoStage (hC : R.CALb0) (hS : R.SEQ) (p : K) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    R.Rb Sg ag (T p) ε G (h1 p) = p ∧ R.Rb Sg ag (T p) ε G (s2 p) = p ∧
      R.Rb Sg ag (T p) ε G (h2 p) = 2 * p := by
  have hG : ag 0 ∈ G := Finset.mem_singleton_self _
  have hG1 : ag 1 ∈ G := Finset.mem_singleton_self _
  have hmin : min 0 p = 0 := min_eq_left hp0
  -- (CALb⁰) in `T'`
  have hT' : ∀ q : Path (GTree.chance (S := Sg) (O := Fin 5) (.fin 1) ![p, 1 - p]
      ![.outcome 1, .outcome 2]), q.subtree.isOutcome = true →
      R.Rb Sg ag (T' p) ε G (.cons (.dec 1) q) = p := by
    intro q hq
    refine (hC Sg ag 0 _ ε G (wfT' p hp0 hp1.le) (fun c => by fin_cases c <;> rfl) hG 1 q hq).trans ?_
    show lotP ε (GTree.chance (S := Sg) (O := Fin 5) (.fin 1) ![p, 1 - p]
      ![.outcome 1, .outcome 2]) - lmin _ _ = p
    simp only [lmin, Ix.elems, List.finRange, lotP_risk]
    simp [lotP, ε, Ix.elems, List.finRange, hp0]
  -- (CALb⁰) in `u`
  have hu : ∀ (a : Fin 2) (q : Path (![GTree.outcome (S := Sg) (2 : Fin 5),
      GTree.chance (.fin 1) ![p, 1 - p] ![.outcome 3, .outcome 4]] a)), q.subtree.isOutcome = true →
      R.Rb Sg ag (u p) ε G (.cons (.dec a) q) = if a = 1 then p else 0 := by
    intro a q hq
    refine (hC Sg ag 1 _ ε G (wfu p hp0 hp1.le) (fun c => by fin_cases c <;> rfl) hG1 a q hq).trans ?_
    fin_cases a
    · show lotP ε (GTree.outcome (S := Sg) (2 : Fin 5)) - lmin _ _ = _
      simp only [lmin, Ix.elems, List.finRange]
      simp [lotP, ε, Ix.elems, List.finRange, hp0]
    · show lotP ε (GTree.chance (S := Sg) (O := Fin 5) (.fin 1) ![p, 1 - p]
        ![.outcome 3, .outcome 4]) - lmin _ _ = _
      simp only [lmin, Ix.elems, List.finRange, lotP_risk2]
      simp [lotP, ε, Ix.elems, List.finRange, hp0]
  obtain ⟨hi1, hi2, hi3⟩ := Examples.TwoStage.seq_values R hS p hp0 hp1
  have hA1 : R.Rb Sg ag (T' p) ε G (.cons (.dec 1) (.cons (.chn 0) .here)) = p :=
    hT' (.cons (.chn 0) .here) rfl
  have hA2 : R.Rb Sg ag (T' p) ε G (.cons (.dec 1) (.cons (.chn 1) .here)) = p :=
    hT' (.cons (.chn 1) .here) rfl
  have hB0 : R.Rb Sg ag (u p) ε G (.cons (.dec 0) .here) = 0 := hu 0 .here rfl
  have hB1 : R.Rb Sg ag (u p) ε G (.cons (.dec 1) (.cons (.chn 0) .here)) = p :=
    hu 1 (.cons (.chn 0) .here) rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hi1, hA1]
  · rw [hi2, hA2, hB0, add_zero]
  · rw [hi3, hA2, hB1, two_mul]

end RF

open Examples.TwoStage in
/-- odrsuw.t gives `p`, `p`, `2p` in the repeated risk -/
theorem odrsuw_t_twoStage (p : K) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    (odrsuw_t K).Rb Sg ag (T p) ε G (h1 p) = p ∧ (odrsuw_t K).Rb Sg ag (T p) ε G (s2 p) = p ∧
      (odrsuw_t K).Rb Sg ag (T p) ε G (h2 p) = 2 * p :=
  RF.CALb0_SEQ_twoStage _ odrsuw_t_CALb0 odrsuw_t_SEQ p hp0 hp1

open Examples.TwoStage in
/-- **odrsuw.i fails (SEQ)**: in the repeated risk with `p = 1/3` it charges the first risk
`5/9 = 2p − p²` (the later `i` as a stranger who may take the second risk), whereas (SEQ)(i)
asks for the value `1/3` of the tree in which the second decision is played optimally -/
theorem odrsuw_i_not_SEQ : ¬ (odrsuw_i ℚ).SEQ := by
  intro h
  have e := (seq_values (odrsuw_i ℚ) h (1 / 3) (by norm_num) (by norm_num)).1
  have h1 : (odrsuw_i ℚ).Rb Sg ag (T (1 / 3)) ε G (h1 (1 / 3)) = 5 / 9 := by decide +kernel
  revert e
  rw [h1]
  decide +kernel

/-! ## Variant 7 (odrsuw.g) and variant 8 (odrsuw.i) -/

namespace Graft

/-- a decision position of the new tree whose label is not along the path to the hole sees no
label of the hole below it -/
theorem noL_of_hole {u T T' : GTree S O K} {σ₀ : Profile S} {g : Graft u (u.play σ₀) T T'}
    {pw : Path T} {pw' : Path T'} (hp : g.IsHole pw pw') {y0 : S.Y} (hy0 : u.label? = some y0)
    (hctx : ∀ z ∈ T'.decLabels, z ∉ u.decLabels)
    (hS2 : ∀ (x : Path T) (z : S.Y), x.subtree.label? = some z → z ∈ u.decLabels →
      ∃ q : Path pw.subtree, x = pw.append q)
    (x : Path T') {z : S.Y} (hx : x.subtree.label? = some z) (hzA : z ∉ pw.decLabelsAlong) :
    ∀ z' ∈ (g.back x).subtree.decLabels, z' ∉ u.decLabels := by
  obtain ⟨hs1, -⟩ := hp.subtree
  have hy0L : y0 ∈ u.decLabels := GTree.mem_decLabels_of_label (Path.here : Path u) hy0
  have hy0pw : pw.subtree.label? = some y0 := by rw [hs1]; exact hy0
  have hxo := out_of_label (GTree.decLabels_play σ₀ u) g x hx
  have hzu : z ∉ u.decLabels := hctx z (GTree.mem_decLabels_of_label x hx)
  have hbx : (g.back x).subtree.label? = some z := by rw [label_back g x hxo]; exact hx
  intro z' hz' hz'L
  obtain ⟨w, hw⟩ := GTree.exists_path_of_mem_decLabels hz'
  have hw' : ((g.back x).append w).subtree.label? = some z' := by
    rw [Path.subtree_append]; exact hw
  obtain ⟨qb, hqb⟩ := hS2 _ z' hw' hz'L
  rcases Path.append_eq_append _ _ _ _ hqb with ⟨v, hv⟩ | ⟨v, hv⟩
  · cases v with
    | here =>
      have e : pw.subtree = (g.back x).subtree := by rw [hv, Path.subtree_append]; rfl
      rw [e, hbx] at hy0pw
      exact hzu ((Option.some.inj hy0pw) ▸ hy0L)
    | cons s v0 =>
      have h1 := Path.label_mem_decLabelsAlong (g.back x) s v0 hbx
      rw [← hv] at h1
      exact hzA h1
  · have e : (g.back x).subtree.label? = v.subtree.label? := by rw [hv, Path.subtree_append]
    have := GTree.mem_decLabels_of_label v (e ▸ hbx)
    rw [hs1] at this
    exact hzu this

end Graft

/-- **odrsuw.g satisfies (SEQ)**: a subgroup containing `i` owns the hole and the path (case of
variant 6), a subgroup without `i` owns neither -/
theorem odrsuw_g_SEQ : (odrsuw_g (ownerInfos K)).SEQ := by
  intro I O _ S ag G i ε _ T T' u σ₀ g pw pw' hp hwf hi hdec hown hamb hopt hctx hS2 hclean
  obtain ⟨hs1, hs2⟩ := hp.subtree
  have hu' : (u.play σ₀).decLabels = [] := GTree.decLabels_play σ₀ u
  obtain ⟨y0, hy0⟩ := GTree.label?_of_isDecision hdec
  have huL : u.decLabels ≠ [] :=
    List.ne_nil_of_mem (GTree.mem_decLabels_of_label (Path.here : Path u) hy0)
  have hLpw : ∀ z, z ∈ pw.subtree.decLabels ↔ z ∈ u.decLabels := fun z => by rw [hs1]
  have hagA : ∀ b ∈ pw.decLabelsAlong, ag b = i := Path.ag_of_clean ag i pw hclean
  have hAlong' : pw'.decLabelsAlong = pw.decLabelsAlong := hp.decLabelsAlong
  have caseA : ∀ H : Group I, i ∈ H →
      (∀ q' : Path T', g.out q' = true →
        Rb_odrsuw ownerInfo ag H ε T' q' = Rb_odrsuw ownerInfo ag H ε T (g.back q')) ∧
      (∀ (q : Path pw.subtree) (q' : Path pw'.subtree),
        Rb_odrsuw ownerInfo ag H ε T (pw.append q) =
          Rb_odrsuw ownerInfo ag H ε T' (pw'.append q') + Rb_odrsuw ownerInfo ag H ε pw.subtree q) :=
    fun H hiH => Graft.Rb_odrsuw_seq ag H ε σ₀ g hp hwf hamb (fun z hz => (hown z hz).symm ▸ hiH) hopt
      hctx hS2 (Path.clean_mono ag {i} (Finset.singleton_subset_iff.2 hiH) pw hclean)
  have caseBi : ∀ H : Group I, i ∉ H → ∀ q' : Path T', g.out q' = true →
      Rb_odrsuw ownerInfo ag H ε T' q' = Rb_odrsuw ownerInfo ag H ε T (g.back q') := by
    intro H hiH q' hq
    refine (Graft.Rb_odrsuw_back g hu' hctx ?_ q' (Graft.out_outP g q' hq)).symm
    intro x z hx hzH τ r r' hrel a
    have hzA : z ∉ pw.decLabelsAlong := fun h => hiH (hagA z h ▸ hzH)
    have hnoL := Graft.noL_of_hole hp hy0 hctx hS2 x hx hzA
    have hxo := Graft.out_of_label hu' g x hx
    exact ⟨pmin_congr fun σ => Graft.likeAt_back_of_noL _ _ ε huL _ τ g x r r' hxo hrel hnoL,
      pmin_congr fun σ => Graft.likeAt_back_of_noL _ _ ε huL _ τ g x r r' hxo hrel hnoL⟩
  have caseBii : ∀ H : Group I, i ∉ H → ∀ (q : Path pw.subtree) (q' : Path pw'.subtree),
      Rb_odrsuw ownerInfo ag H ε T (pw.append q) = 0 ∧ Rb_odrsuw ownerInfo ag H ε T' (pw'.append q') = 0 ∧
        Rb_odrsuw ownerInfo ag H ε pw.subtree q = 0 := by
    intro H hiH q q'
    have hA1 : ∀ b ∈ pw.decLabelsAlong, ag b ∉ H := fun b hb h => hiH (hagA b hb ▸ h)
    have hL1 : ∀ z ∈ pw.subtree.decLabels, ag z ∉ H := fun z hz h =>
      hiH (hown z ((hLpw z).1 hz) ▸ h)
    exact ⟨Rb_odrsuw_eq_zero_of_pathSum _ _ ε _ fun τ r => pathSum_hole_zero _ _ _ pw q hA1 hL1,
      Rb_odrsuw_eq_zero_of_pathSum _ _ ε _ fun τ r => pathSum_hole_zero _ _ _ pw' q' (by
        rw [hAlong']; exact hA1) (by rw [hs2, hu']; intro z hz; cases hz),
      Rb_odrsuw_eq_zero_of_noG _ _ ε _ hL1 q⟩
  have hoccS : ∀ H : Group I, i ∈ H → ∀ q : Path pw.subtree,
      Rb_odrsuw ownerInfo ag H ε pw.subtree q = Rb_odrsuw ownerInfo ag G ε pw.subtree q :=
    fun H hiH q => (odrsuw_occOnly S ag ag pw.subtree ε H G (fun y hy => by
      have hyi := hown y ((hLpw y).1 hy)
      exact iff_of_true (hyi ▸ hiH) (hyi ▸ hi)) q).1
  refine ⟨fun q' hq _ => ?_, fun q q' _ _ => ?_⟩
  · show Rb_odrsuw_g ownerInfo ag G ε T' q' = Rb_odrsuw_g ownerInfo ag G ε T (g.back q')
    refine Rb_odrsuw_g_eq_Rb_odrsuw_g ownerInfo ownerInfo ag ag G ε ε fun H _ => ?_
    by_cases hiH : i ∈ H
    · exact (caseA H hiH).1 q' hq
    · exact caseBi H hiH q' hq
  · show Rb_odrsuw_g ownerInfo ag G ε T (pw.append q) =
      Rb_odrsuw_g ownerInfo ag G ε T' (pw'.append q') + Rb_odrsuw_g ownerInfo ag G ε pw.subtree q
    have hB : Rb_odrsuw_g ownerInfo ag G ε pw.subtree q = Rb_odrsuw ownerInfo ag G ε pw.subtree q := by
      apply le_antisymm
      · refine Rb_odrsuw_g_le ownerInfo ag ε _ fun H _ => ?_
        by_cases hiH : i ∈ H
        · rw [hoccS H hiH q]
        · rw [(caseBii H hiH q q').2.2]; exact Rb_odrsuw_nonneg ownerInfo ag G ε q
      · exact Rb_odrsuw_le_Rb_odrsuw_g ownerInfo ag ε _ subset_rfl q
    rw [hB]
    have hnn : 0 ≤ Rb_odrsuw_g ownerInfo ag G ε T' (pw'.append q') :=
      (Rb_odrsuw_nonneg ownerInfo ag ∅ ε _).trans
        (Rb_odrsuw_le_Rb_odrsuw_g ownerInfo ag ε T' (Finset.empty_subset G) _)
    have hB0 := Rb_odrsuw_nonneg ownerInfo ag G ε q
    apply le_antisymm
    · refine Rb_odrsuw_g_le ownerInfo ag ε _ fun H hH => ?_
      by_cases hiH : i ∈ H
      · rw [(caseA H hiH).2 q q', hoccS H hiH q]
        linarith [Rb_odrsuw_le_Rb_odrsuw_g ownerInfo ag ε T' hH (pw'.append q')]
      · rw [(caseBii H hiH q q').1]
        linarith
    · have hall : Rb_odrsuw ownerInfo ag G ε pw.subtree q ≤ Rb_odrsuw_g ownerInfo ag G ε T (pw.append q) := by
        refine le_trans ?_ (Rb_odrsuw_le_Rb_odrsuw_g ownerInfo ag ε T subset_rfl (pw.append q))
        rw [(caseA G hi).2 q q']
        linarith [Rb_odrsuw_nonneg ownerInfo ag G ε (pw'.append q')]
      have key : Rb_odrsuw_g ownerInfo ag G ε T' (pw'.append q') ≤
          Rb_odrsuw_g ownerInfo ag G ε T (pw.append q) - Rb_odrsuw ownerInfo ag G ε pw.subtree q := by
        refine Rb_odrsuw_g_le ownerInfo ag ε _ fun H hH => ?_
        by_cases hiH : i ∈ H
        · have e := (caseA H hiH).2 q q'
          rw [hoccS H hiH q] at e
          linarith [Rb_odrsuw_le_Rb_odrsuw_g ownerInfo ag ε T hH (pw.append q)]
        · rw [(caseBii H hiH q q').2.1]
          linarith
      linarith

/-- **odrsuw.g satisfies (CALb)** -/
theorem odrsuw_g_CALb : (odrsuw_g (ownerInfos K)).CALb := by
  intro I O _ S ag y child ε _ G _ hy hno a q _
  show Rb_odrsuw_g ownerInfo ag G ε _ _ = _
  apply le_antisymm
  · refine Rb_odrsuw_g_le ownerInfo ag ε _ fun H hH => ?_
    by_cases hyH : ag y ∈ H
    · rw [Rb_odrsuw_calb ag y child ε H hyH (fun c z hz hzH => hno c z hz (hH hzH)) a q]
    · rw [Rb_odrsuw_eq_zero_of_noG ag _ ε H (fun z hz hzH => ?_) _]
      · exact calb_value_nonneg y child ε a
      · rcases GTree.mem_decLabels_decision.1 hz with rfl | ⟨c, hc⟩
        · exact hyH hzH
        · exact hno c z hc (hH hzH)
  · rw [← Rb_odrsuw_calb ag y child ε G hy hno a q]
    exact Rb_odrsuw_le_Rb_odrsuw_g ownerInfo ag ε _ subset_rfl _

/-- **odrsuw.i satisfies (CALb)** -/
theorem odrsuw_i_CALb : (odrsuw_i K).CALb := by
  intro I O _ S ag y child ε _ G hwf hy hno a q hq
  have hyM : y ∈ labelsOf ag G := mem_labelsOf.2 hy
  apply le_antisymm
  · refine RF.labelClosure_Rb_le _ ag _ ε fun M hM => ?_
    by_cases hyM' : y ∈ M
    · rw [odrsuw_CALb S (agFict ag M) y child ε {none} hwf ((agFict_mem_iff ag M y).2 hyM')
        (fun c z hz hzM => hno c z hz (mem_labelsOf.1 (hM ((agFict_mem_iff ag M z).1 hzM)))) a q hq]
    · show Rb_odrsuw ownerInfo _ _ ε _ _ ≤ _
      rw [Rb_odrsuw_eq_zero_of_noG _ _ ε {none} (fun z hz hzM => ?_) _]
      · exact calb_value_nonneg y child ε a
      · have hzM' := (agFict_mem_iff ag M z).1 hzM
        rcases GTree.mem_decLabels_decision.1 hz with rfl | ⟨c, hc'⟩
        · exact hyM' hzM'
        · exact hno c z hc' (mem_labelsOf.1 (hM hzM'))
  · rw [← odrsuw_CALb S (agFict ag (labelsOf ag G)) y child ε {none} hwf
      ((agFict_mem_iff ag _ y).2 hyM)
      (fun c z hz hzM => hno c z hz (mem_labelsOf.1 ((agFict_mem_iff ag _ z).1 hzM))) a q hq]
    exact RF.le_labelClosure_Rb _ ag _ ε subset_rfl _

/-! ## Fig. 1(d): (CALb⁰) and (SEQ) give (MAR) -/

namespace Examples.Multiple

/-- the second chance -/
abbrev u : GTree Sg (Fin 7) K := .decision 1 ![.outcome 4, .outcome 5]
/-- the second chance replaced by its optimal lottery (rescue) -/
abbrev T' (p : K) : GTree Sg (Fin 7) K :=
  .decision 0 ![.outcome 3, .chance (.fin 1) ![p, 1 - p] ![.outcome 4, .outcome 6]]
/-- rescue everywhere -/
def σ₀ : Profile Sg := fun _ => (0 : Fin 2)

def gc : (j : Fin 2) → Graft (u (K := K)) ((u (K := K)).play σ₀)
    (![u, GTree.outcome 6] j) (![GTree.outcome 4, GTree.outcome 6] j)
  | 0 => .here
  | 1 => .outcome 6

def gch (p : K) : (a : Fin 2) → Graft u (u.play σ₀)
    (![GTree.outcome 3, GTree.chance (.fin 1) ![p, 1 - p] ![u, GTree.outcome 6]] a)
    (![GTree.outcome 3, GTree.chance (.fin 1) ![p, 1 - p] ![GTree.outcome 4, GTree.outcome 6]] a)
  | 0 => .outcome 3
  | 1 => .chance (.fin 1) ![p, 1 - p] gc

def g (p : K) : Graft u (u.play σ₀) (TK p) (T' p) :=
  Graft.decision (S := Sg) (O := Fin 7) (u := u) (u' := u.play σ₀) (0 : Fin 2) (gch p)

def pw (p : K) : Path (TK p) := .cons (.dec 1) (.cons (.chn 0) .here)
def pw' (p : K) : Path (T' p) := .cons (.dec 1) (.cons (.chn 0) .here)

theorem isHole (p : K) : (g p).IsHole (pw p) (pw' p) :=
  Graft.IsHole.decision (S := Sg) (O := Fin 7) (u := u) (u' := u.play σ₀) (y := (0 : Fin 2))
    (h := gch p) (1 : Fin 2)
    (Graft.IsHole.chance (S := Sg) (O := Fin 7) (u := u) (u' := u.play σ₀) (ι := .fin 1)
      (pr := ![p, 1 - p]) (h := gc) (0 : Fin 2) Graft.IsHole.here)

theorem wfT (p : K) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : (TK p).WF := by
  have h1 : 0 ≤ 1 - p := by linarith
  simp [TK, TK, GTree.WF, GTree.wfB, GTree.countLabel, positionsWithLabel, Ix.elems, List.finRange, hp0, h1]
  all_goals (repeat' constructor)

theorem wfT' (p : K) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : (T' p).WF := by
  have h1 : 0 ≤ 1 - p := by linarith
  simp [GTree.WF, GTree.wfB, GTree.countLabel, positionsWithLabel, Ix.elems, List.finRange, hp0, h1]
  all_goals (repeat' constructor)

theorem wfu : (u (K := K)).WF := rfl

theorem seq_values (R : RF K) (hS : R.SEQ) (p : K) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    R.Rb Sg ag (TK p) ε G (v6K p) = R.Rb Sg ag (T' p) ε G (.cons (.dec 1) (.cons (.chn 1) .here)) ∧
    R.Rb Sg ag (TK p) ε G (v5K p) = R.Rb Sg ag (T' p) ε G (.cons (.dec 1) (.cons (.chn 0) .here)) +
      R.Rb Sg ag u ε G (.cons (.dec 1) .here) := by
  have hopt : ∀ (σ : Profile Sg) (r : Res (u (K := K))), wlike ε σ₀ u r ≤ wlike ε σ u r := by
    intro σ r
    show (0 : K) ≤ _
    simp only [wlike]
    generalize σ 1 = a
    fin_cases a <;> simp [wlike, ε]
  have hS2 : ∀ (x : Path (TK p)) (z : Sg.Y), x.subtree.label? = some z → z ∈ (u (K := K)).decLabels →
      ∃ q : Path (pw p).subtree, x = (pw p).append q := by
    intro x z hx hz
    have hz1 : z = 1 := by
      simp [GTree.decLabels, Ix.elems, List.finRange] at hz; exact hz
    subst hz1
    have hmem := (mem_positionsWithLabel 1 x).2 hx
    have hpos : positionsWithLabel 1 (TK p) = [pw p] := rfl
    rw [hpos, List.mem_singleton] at hmem
    exact ⟨.here, hmem⟩
  have hclean : Path.clean ag {()} (pw p) = true := by
    show (decide (ag 0 ∈ ({()} : Finset Unit)) && (decide ((0 : K) < ![p, 1 - p] 0) && true)) = true
    simp [hp0]
  obtain ⟨hi, hii⟩ := hS Sg ag G () ε (TK p) (T' p) u σ₀ (g p) (pw p) (pw' p) (isHole p)
    (wfT p hp0.le hp1) (Finset.mem_singleton_self _) rfl (fun _ _ => rfl) rfl hopt
    (by intro z hz hz'; simp [GTree.decLabels, Ix.elems, List.finRange] at hz hz'
        rw [hz] at hz'; exact absurd hz' (by decide)) hS2 hclean
  exact ⟨(hi (.cons (.dec 1) (.cons (.chn 1) .here)) (by rfl) rfl).symm,
    hii (.cons (.dec 1) .here) .here rfl rfl⟩

end Examples.Multiple

namespace RF

variable (R : RF K)

open Examples.Multiple in
/-- **(CALb⁰) and (SEQ) give the values of Fig. 1(d)**: `1 − p` after passing when the second
chance does not come, `2 − p` after passing twice -/
theorem CALb0_SEQ_multiple (hC : R.CALb0) (hS : R.SEQ) (p : K) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    R.Rb Sg ag (TK p) ε G (v6K p) = 1 - p ∧ R.Rb Sg ag (TK p) ε G (v5K p) = 2 - p := by
  have hG : ag 0 ∈ G := Finset.mem_singleton_self _
  have hG1 : ag 1 ∈ G := Finset.mem_singleton_self _
  have h1p : 0 ≤ 1 - p := by linarith
  have hT' : ∀ q : Path (GTree.chance (S := Sg) (O := Fin 7) (.fin 1) ![p, 1 - p]
      ![.outcome 4, .outcome 6]), q.subtree.isOutcome = true →
      R.Rb Sg ag (T' p) ε G (.cons (.dec 1) q) = 1 - p := by
    intro q hq
    refine (hC Sg ag 0 _ ε G (wfT' p hp0.le hp1) (fun c => by fin_cases c <;> rfl) hG 1 q hq).trans ?_
    show lotP ε (GTree.chance (S := Sg) (O := Fin 7) (.fin 1) ![p, 1 - p]
      ![.outcome 4, .outcome 6]) - lmin _ _ = 1 - p
    simp [lmin, Ix.elems, List.finRange, lotP, ε, h1p]
  have hA1 : R.Rb Sg ag (T' p) ε G (.cons (.dec 1) (.cons (.chn 1) .here)) = 1 - p :=
    hT' (.cons (.chn 1) .here) rfl
  have hA0 : R.Rb Sg ag (T' p) ε G (.cons (.dec 1) (.cons (.chn 0) .here)) = 1 - p :=
    hT' (.cons (.chn 0) .here) rfl
  have hB : R.Rb Sg ag u ε G (.cons (.dec 1) .here) = 1 := by
    refine (hC Sg ag 1 _ ε G wfu (fun c => by fin_cases c <;> rfl) hG1 1 .here rfl).trans ?_
    show lotP ε (GTree.outcome (S := Sg) (5 : Fin 7)) - lmin _ _ = 1
    simp [lmin, Ix.elems, List.finRange, lotP, ε]
  obtain ⟨e6, e5⟩ := seq_values R hS p hp0 hp1
  refine ⟨by rw [e6, hA1], by rw [e5, hA0, hB]; ring⟩

/-- **(CALb⁰) and (SEQ) imply (MAR)** -/
theorem CALb0_SEQ_MAR (hC : R.CALb0) (hS : R.SEQ) : R.MAR := by
  intro p hp0 hp1
  obtain ⟨h6, h5⟩ := R.CALb0_SEQ_multiple hC hS p hp0 hp1
  rw [h6, h5]
  linarith

end RF

/-! ## Consistency -/

/-- **odrsuw.t has the chain, (GSM), (IGC⁻), (ASM), (IND), (NSR) version (b), (CALb) and
(SEQ)** -/
theorem odrsuw_t_chain_GSM_IGCminus_ASM_IND_NSRdom_CALb_SEQ :
    (odrsuw_t ℚ).Chain ∧ (odrsuw_t ℚ).GSM ∧ (odrsuw_t ℚ).IGCminus ∧ (odrsuw_t ℚ).ASM ∧ (odrsuw_t ℚ).IND ∧ (odrsuw_t ℚ).NSRdom ∧ (odrsuw_t ℚ).CALb ∧
      (odrsuw_t ℚ).SEQ :=
  ⟨odrsuw_t_chain, odrsuw_t_GSM, odrsuw_t_IGCminus, odrsuw_t_ASM, odrsuw_t_IND, odrsuw_t_NSRdom, odrsuw_t_CALb, odrsuw_t_SEQ⟩

end Responsibility

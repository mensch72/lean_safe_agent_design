import Responsibility.Results.OCMVerdicts
import Responsibility.Results.ClaimsHookQik

/-!
# Counting on the others: the sequential two-key tree with a chance key holder

The simplest sequential tree in which agent `1` can prevent the harm after agent `0`
(`Examples.OCMex.T2`): `0` stops (safe) or goes on; then `1` prevents (safe) or not (harm).
In `T2p p` the second key holder's decision is replaced by a chance node that prevents the
harm with probability `p` (the (OCM) rewrite `d2 p`).  At the harmful outcome, for every
`p ∈ [0, 1]` over every ordered field:

* eodpsuw.t (and odrsuw.t, odrsuw) charge the first key holder `1` in `T2`
  (`eodpsuw_t_twoKey_dec`): in the worst case the other does not prevent;
* and `1 - p` in `T2p p` (`eodpsuw_t_twoKey_chance`): a party that counts on the other to prevent
  the harm with probability `p` is charged only the remainder `1 - p`, which tends to `0` as
  `p → 1`;
* so this instance of (OCMci) holds for them (`eodpsuw_t_twoKey_OCM_inst`), although (OCMci) fails
  in general (`eodpsuw_t_not_OCMci_K`).
-/

set_option linter.unusedSectionVars false

namespace Responsibility

namespace Examples.OCMex

section two
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- the second key holder's node: prevent (safe) or not (harm) -/
abbrev ch2 : Fin 2 → GTree Sg Bool K := ![.outcome false, .decision 1 ![.outcome false, .outcome true]]
/-- the sequential two-key tree -/
abbrev T2 : GTree Sg Bool K := .decision 0 ch2

/-- the second key holder replaced by a chance node preventing the harm with probability `p` -/
abbrev ch2p (p : K) : Fin 2 → GTree Sg Bool K :=
  ![.outcome false, .chance (Sg.act 1) ![p, 1 - p] ![.outcome false, .outcome true]]
abbrev T2p (p : K) : GTree Sg Bool K := .decision 0 (ch2p p)

def d2 (p : K) : Ctx (SigHom.id Sg) OCM (T2 (K := K)) (T2p p) :=
  @Ctx.decision Sg Sg Bool K (SigHom.id Sg) OCM 0 _ _ fun (a : Fin 2) =>
    match a with
    | 0 => Ctx.outcome false
    | 1 => .here (OCM.toChn (S := Sg) 1 ![p, 1 - p] ![.outcome false, .outcome true])

/-- the harmful outcome: going on, no prevention -/
def q2 : Path (T2 (K := K)) := .cons (.dec 1) (.cons (.dec 1) .here)
/-- the harmful outcome of the chance version -/
def q2p (p : K) : Path (T2p p) := .cons (.dec 1) (.cons (.chn 1) .here)

/-- the first key holder going on -/
def s0p (p : K) : Step (T2p p) := Step.dec 1
def s0 : Step (T2 (K := K)) := Step.dec 1

theorem d2_back (p : K) : (d2 p).back OCM.bk (q2p p) = q2 := rfl

theorem wfT2 : (T2 (K := K)).WF := rfl

theorem wfT2p (p : K) (h0 : 0 ≤ p) (h1 : p ≤ 1) : (T2p p).WF := by
  refine GTree.wf_decision_iff.2 ⟨fun a => ?_, fun a => ?_⟩
  · fin_cases a <;> rfl
  · fin_cases a
    · exact GTree.wf_outcome _
    · refine GTree.wf_chance_iff.2 ⟨fun i => ?_, ?_, fun i => ?_⟩
      · fin_cases i
        · exact h0
        · show (0 : K) ≤ 1 - p
          linarith
      · show ((List.finRange 2).map (![p, 1 - p] : Fin 2 → K)).sum = 1
        simp [List.finRange_succ]
      · fin_cases i <;> exact GTree.wf_outcome _

theorem ncsT2p (p : K) : (T2p p).noChanceSplit = true := rfl

theorem hasChanceT2 : (T2 (K := K)).hasChance = false := rfl

variable {J : Type} [DecidableEq J] (ag' : Fin 3 → J) (G' : Finset J)

theorem like_ch2p (p : K) (σ τ : Profile Sg) : ∀ (a : Fin 2) (r : Res (ch2p p a)),
    like ag' G' ε σ τ (ch2p p a) r = (![0, 1 - p] : Fin 2 → K) a := by
  intro a r
  fin_cases a
  · show (if ε false then (1 : K) else 0) = 0
    exact if_neg (by decide)
  · show ((List.finRange 2).map fun i => (![p, 1 - p] : Fin 2 → K) i *
      like ag' G' ε σ τ ((![.outcome false, .outcome true] : Fin 2 → GTree Sg Bool K) i) (r i)).sum
        = 1 - p
    simp [List.finRange_succ, like, ε]

theorem like_T2p (p : K) (σ τ : Profile Sg) (r : Res (T2p p)) :
    like ag' G' ε σ τ (T2p p) r =
      (![0, 1 - p] : Fin 2 → K) (if ag' 0 ∈ G' then σ 0 else τ 0) :=
  like_ch2p ag' G' p σ τ _ _

theorem like_ch2 (σ τ : Profile Sg) : ∀ (b : Fin 2)
    (r : Res ((![.outcome false, .outcome true] : Fin 2 → GTree Sg Bool K) b)),
    like ag' G' ε σ τ ((![.outcome false, .outcome true] : Fin 2 → GTree Sg Bool K) b) r =
      (![0, 1] : Fin 2 → K) b := by
  intro b r
  fin_cases b
  · show (if ε false then (1 : K) else 0) = 0
    exact if_neg (by decide)
  · show (if ε true then (1 : K) else 0) = 1
    exact if_pos rfl

theorem like_T2 (σ τ : Profile Sg) (r : Res (T2 (K := K)))
    (h0 : ag' 0 ∈ G') (h1 : ag' 1 ∉ G') (hσ : σ 0 = 1) (hτ : τ 1 = 1) :
    like ag' G' ε σ τ (T2 (K := K)) r = 1 := by
  have e0 : (if ag' 0 ∈ G' then σ 0 else τ 0) = 1 := by rw [if_pos h0, hσ]
  have e1 : (if ag' 1 ∈ G' then σ 1 else τ 1) = 1 := by rw [if_neg h1, hτ]
  show like ag' G' ε σ τ (ch2 (if ag' 0 ∈ G' then σ 0 else τ 0))
    (r (if ag' 0 ∈ G' then σ 0 else τ 0)) = 1
  generalize hr : r (if ag' 0 ∈ G' then σ 0 else τ 0) = r'
  revert r'
  rw [e0]
  intro r' _
  show like ag' G' ε σ τ ((![.outcome false, .outcome true] : Fin 2 → GTree Sg Bool K)
    (if ag' 1 ∈ G' then σ 1 else τ 1)) (r' (if ag' 1 ∈ G' then σ 1 else τ 1)) = 1
  rw [like_ch2 ag' G' σ τ _ _, e1]
  rfl

theorem like_T2_le (σ τ : Profile Sg) (r : Res (T2 (K := K))) (h0 : ag' 0 ∈ G') (hσ : σ 0 = 0) :
    like ag' G' ε σ τ (T2 (K := K)) r = 0 := by
  have e0 : (if ag' 0 ∈ G' then σ 0 else τ 0) = 0 := by rw [if_pos h0, hσ]
  show like ag' G' ε σ τ (ch2 (if ag' 0 ∈ G' then σ 0 else τ 0))
    (r (if ag' 0 ∈ G' then σ 0 else τ 0)) = 0
  generalize hr : r (if ag' 0 ∈ G' then σ 0 else τ 0) = r'
  revert r'
  rw [e0]
  intro r' _
  show (if ε false then (1 : K) else 0) = 0
  exact if_neg (by decide)

theorem pathSum_q2p (p : K) (Δ : (x : Path (T2p p)) → Step x.subtree → K) :
    pathSum ag' G' (T2p p) Δ (q2p p) =
      (if decide (ag' 0 ∈ G') = true then Δ Path.here (Step.dec 1) else 0) + (0 + 0) := rfl

theorem pathSum_q2 (Δ : (x : Path (T2 (K := K))) → Step x.subtree → K) :
    pathSum ag' G' (T2 (K := K)) Δ q2 =
      (if decide (ag' 0 ∈ G') = true then Δ Path.here (Step.dec 1) else 0) +
        ((if decide (ag' 1 ∈ G') = true then Δ (Path.cons (Step.dec 1) Path.here) (Step.dec 1)
          else 0) + 0) := rfl

theorem cls_T2p (p : K) :
    (ownerInfo : InfoModel J Sg Bool K).cls (T2p p) ag' G' Path.here = [Path.here, Path.here] := rfl

theorem cls_T2 :
    (ownerInfo : InfoModel J Sg Bool K).cls (T2 (K := K)) ag' G' Path.here = [Path.here, Path.here] :=
  rfl

/-- variant 6 at the harmful outcome of the chance version: at most `1 - p` -/
theorem Rb_odrsuw_T2p_le (p : K) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (odrsuw (ownerInfos K)).Rb Sg ag' (T2p p) ε G' (q2p p) ≤ 1 - p := by
  show Rb_odrsuw (ownerInfo : InfoModel J Sg Bool K) ag' G' ε (T2p p) (q2p p) ≤ 1 - p
  refine pmax_le fun τ => rmax_le fun r => ?_
  rw [pathSum_q2p]
  have hc : (0 : K) ≤ 1 - p := by linarith
  split_ifs
  · have := riskZ_odrsuw_le_of ag' G' ε (wfT2p p h0 h1) τ r Path.here
      (s0p p)
      (y := (0 : Fin 3)) (a := (1 : Fin 2)) (by rfl) (1 - p) hc fun q hq => ⟨τ, ?_⟩
    · rw [add_zero, add_zero]
      exact this
    · have hq' : q = Path.here := by
        rw [cls_T2p] at hq
        simpa using hq
      subst hq'
      show like ag' G' ε (Function.update τ 0 1) τ (T2p p) r ≤ 1 - p
      rw [like_T2p]
      generalize (if ag' 0 ∈ G' then Function.update τ 0 1 0 else τ 0) = a
      fin_cases a
      · exact hc
      · exact le_refl (1 - p)
  · linarith

/-- … and at least `1 - p` when the root belongs to the group -/
theorem Rb_odrsuw_T2p_ge (p : K) (hg : ag' 0 ∈ G') :
    1 - p ≤ (odrsuw (ownerInfos K)).Rb Sg ag' (T2p p) ε G' (q2p p) := by
  show 1 - p ≤ Rb_odrsuw (ownerInfo : InfoModel J Sg Bool K) ag' G' ε (T2p p) (q2p p)
  refine le_trans ?_ (le_pmax _ Sg.defaultProfile)
  refine le_trans ?_ (le_rmax _ (Res.default (T2p p)))
  show 1 - p ≤ pathSum ag' G' (T2p p)
    (riskZ_odrsuw ownerInfo ag' G' ε (T2p p) Sg.defaultProfile (Res.default (T2p p))) (q2p p)
  have hd0 : decide (ag' 0 ∈ G') = true := decide_eq_true hg
  rw [pathSum_q2p, hd0]
  simp only [↓reduceIte, add_zero]
  have hmem : (Path.here : Path (T2p p)) ∈
      ((ownerInfo : InfoModel J Sg Bool K).cls (T2p p) ag' G' Path.here).filter
        fun q => Path.reachable ag' G' Sg.defaultProfile (Res.default (T2p p)) q :=
    List.mem_filter.2 ⟨List.mem_cons_self, rfl⟩
  show 1 - p ≤ lmax (fun q =>
      (pmin fun σ => likeAt ag' G' ε (Function.update σ (0 : Fin 3) (1 : Fin 2)) Sg.defaultProfile
        (T2p p) (Res.default (T2p p)) q) -
      (pmin fun σ => likeAt ag' G' ε σ Sg.defaultProfile (T2p p) (Res.default (T2p p)) q))
    (((ownerInfo : InfoModel J Sg Bool K).cls (T2p p) ag' G' Path.here).filter
      fun q => Path.reachable ag' G' Sg.defaultProfile (Res.default (T2p p)) q)
  refine le_trans ?_ (le_lmax _ hmem)
  have hA : 1 - p ≤ pmin fun σ => likeAt ag' G' ε (Function.update σ 0 1) Sg.defaultProfile
      (T2p p) (Res.default (T2p p)) Path.here := by
    refine le_pmin fun σ => ?_
    show 1 - p ≤ like ag' G' ε (Function.update σ 0 1) Sg.defaultProfile (T2p p) (Res.default _)
    rw [like_T2p, if_pos hg, Function.update_self]
    exact le_refl _
  have hB : (pmin fun σ => likeAt ag' G' ε σ Sg.defaultProfile (T2p p) (Res.default (T2p p))
      Path.here) ≤ 0 := by
    refine le_trans (pmin_le _ (Function.update Sg.defaultProfile 0 0)) ?_
    show like ag' G' ε (Function.update Sg.defaultProfile 0 0) Sg.defaultProfile (T2p p)
      (Res.default _) ≤ 0
    rw [like_T2p, if_pos hg, Function.update_self]
    exact le_refl _
  show 1 - p ≤ (pmin fun σ => likeAt ag' G' ε (Function.update σ 0 1) Sg.defaultProfile
      (T2p p) (Res.default (T2p p)) Path.here) -
    (pmin fun σ => likeAt ag' G' ε σ Sg.defaultProfile (T2p p) (Res.default (T2p p)) Path.here)
  linarith

/-- variant 6 in the original tree: at most `1` when the second node is not the group's -/
theorem Rb_odrsuw_T2_le (h1 : ag' 1 ∉ G') :
    (odrsuw (ownerInfos K)).Rb Sg ag' (T2 (K := K)) ε G' q2 ≤ 1 := by
  show Rb_odrsuw (ownerInfo : InfoModel J Sg Bool K) ag' G' ε (T2 (K := K)) q2 ≤ 1
  refine pmax_le fun τ => rmax_le fun r => ?_
  have hd1 : decide (ag' 1 ∈ G') = false := decide_eq_false h1
  rw [pathSum_q2, hd1]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  split_ifs
  · exact riskZ_odrsuw_le_of ag' G' ε wfT2 τ r Path.here
      s0
      (y := (0 : Fin 3)) (a := (1 : Fin 2)) (by rfl) 1 zero_le_one fun q _ =>
        ⟨τ, likeAt_le_one ag' G' ε _ τ wfT2 r q⟩
  · exact zero_le_one

/-- … and at least `1` when the root is the group's and the second node is not -/
theorem Rb_odrsuw_T2_ge (h0 : ag' 0 ∈ G') (h1 : ag' 1 ∉ G') :
    1 ≤ (odrsuw (ownerInfos K)).Rb Sg ag' (T2 (K := K)) ε G' q2 := by
  show 1 ≤ Rb_odrsuw (ownerInfo : InfoModel J Sg Bool K) ag' G' ε (T2 (K := K)) q2
  let τ1 : Profile Sg := Function.update Sg.defaultProfile 1 1
  refine le_trans ?_ (le_pmax _ τ1)
  refine le_trans ?_ (le_rmax _ (Res.default (T2 (K := K))))
  show 1 ≤ pathSum ag' G' (T2 (K := K))
    (riskZ_odrsuw ownerInfo ag' G' ε (T2 (K := K)) τ1 (Res.default _)) q2
  have hd0 : decide (ag' 0 ∈ G') = true := decide_eq_true h0
  have hd1 : decide (ag' 1 ∈ G') = false := decide_eq_false h1
  rw [pathSum_q2, hd0, hd1]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  have hmem : (Path.here : Path (T2 (K := K))) ∈
      ((ownerInfo : InfoModel J Sg Bool K).cls (T2 (K := K)) ag' G' Path.here).filter
        fun q => Path.reachable ag' G' τ1 (Res.default (T2 (K := K))) q :=
    List.mem_filter.2 ⟨List.mem_cons_self, rfl⟩
  show 1 ≤ lmax (fun q =>
      (pmin fun σ => likeAt ag' G' ε (Function.update σ (0 : Fin 3) (1 : Fin 2)) τ1
        (T2 (K := K)) (Res.default (T2 (K := K))) q) -
      (pmin fun σ => likeAt ag' G' ε σ τ1 (T2 (K := K)) (Res.default (T2 (K := K))) q))
    (((ownerInfo : InfoModel J Sg Bool K).cls (T2 (K := K)) ag' G' Path.here).filter
      fun q => Path.reachable ag' G' τ1 (Res.default (T2 (K := K))) q)
  refine le_trans ?_ (le_lmax _ hmem)
  have hA : 1 ≤ pmin fun σ => likeAt ag' G' ε (Function.update σ 0 1) τ1
      (T2 (K := K)) (Res.default _) Path.here := by
    refine le_pmin fun σ => ?_
    show 1 ≤ like ag' G' ε (Function.update σ 0 1) τ1 (T2 (K := K)) (Res.default _)
    rw [like_T2 ag' G' _ _ _ h0 h1 (Function.update_self _ _ _) (Function.update_self _ _ _)]
  have hB : (pmin fun σ => likeAt ag' G' ε σ τ1 (T2 (K := K)) (Res.default _) Path.here) ≤ 0 := by
    refine le_trans (pmin_le _ (Function.update Sg.defaultProfile 0 0)) ?_
    show like ag' G' ε (Function.update Sg.defaultProfile 0 0) τ1 (T2 (K := K)) (Res.default _) ≤ 0
    rw [like_T2_le ag' G' _ _ _ h0 (Function.update_self _ _ _)]
  show 1 ≤ (pmin fun σ => likeAt ag' G' ε (Function.update σ 0 1) τ1
      (T2 (K := K)) (Res.default _) Path.here) -
    (pmin fun σ => likeAt ag' G' ε σ τ1 (T2 (K := K)) (Res.default _) Path.here)
  linarith

end two

end Examples.OCMex

open Examples.OCMex

section K
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem ag_mem_labels0 : (0 : Sg.Y) ∈ labelsOf (S := Sg) ag ({0} : Finset (Fin 2)) :=
  mem_labelsOf.2 (by decide)

theorem ag_not_mem_labels1 : (1 : Sg.Y) ∉ labelsOf (S := Sg) ag ({0} : Finset (Fin 2)) :=
  fun h => absurd (mem_labelsOf.1 h) (by decide)

/-- odrsuw: `1` in the two-key tree -/
theorem odrsuw_twoKey_dec : (odrsuw (ownerInfos K)).Rb Sg ag (T2 (K := K)) ε {0} q2 = 1 :=
  le_antisymm (Rb_odrsuw_T2_le ag {0} (by decide)) (Rb_odrsuw_T2_ge ag {0} (by decide) (by decide))

/-- odrsuw: `1 - p` when the second key holder prevents with probability `p` -/
theorem odrsuw_twoKey_chance (p : K) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (odrsuw (ownerInfos K)).Rb Sg ag (T2p p) ε {0} (q2p p) = 1 - p :=
  le_antisymm (Rb_odrsuw_T2p_le ag {0} p h0 h1) (Rb_odrsuw_T2p_ge ag {0} p (by decide))

/-- odrsuw.t: `1` in the two-key tree -/
theorem odrsuw_t_twoKey_dec : (odrsuw_t K).Rb Sg ag (T2 (K := K)) ε {0} q2 = 1 := by
  show (odrsuw (ownerInfos K)).atomClosure.Rb Sg ag (T2 (K := K)) ε {0} q2 = 1
  refine le_antisymm (RF.atomClosure_Rb_le (odrsuw (ownerInfos K)) (S := Sg) ag (T2 (K := K)) ε
    fun M hM => ?_) ?_
  · refine Rb_odrsuw_T2_le (agFict ag M) {none} fun h => ag_not_mem_labels1 ?_
    exact (mem_atomSets.1 hM).1 ((agFict_mem_iff ag M 1).1 h)
  · refine le_trans ?_ (RF.le_atomClosure_Rb (odrsuw (ownerInfos K)) (S := Sg) ag (T2 (K := K)) ε
      (RF.labelsOf_mem_atomSets (S := Sg) (ag := ag) (T := (T2 (K := K))) (G := ({0} : Finset (Fin 2)))) q2)
    exact Rb_odrsuw_T2_ge (agFict ag _) {none} ((agFict_mem_iff ag _ 0).2 ag_mem_labels0)
      fun h => ag_not_mem_labels1 ((agFict_mem_iff ag _ 1).1 h)

/-- odrsuw.t: `1 - p` in the chance version -/
theorem odrsuw_t_twoKey_chance (p : K) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (odrsuw_t K).Rb Sg ag (T2p p) ε {0} (q2p p) = 1 - p := by
  show (odrsuw (ownerInfos K)).atomClosure.Rb Sg ag (T2p p) ε {0} (q2p p) = 1 - p
  refine le_antisymm (RF.atomClosure_Rb_le (odrsuw (ownerInfos K)) (S := Sg) ag (T2p p) ε fun M _ =>
    Rb_odrsuw_T2p_le (agFict ag M) {none} p h0 h1) ?_
  refine le_trans ?_ (RF.le_atomClosure_Rb (odrsuw (ownerInfos K)) (S := Sg) ag (T2p p) ε (RF.labelsOf_mem_atomSets (S := Sg) (ag := ag)
    (T := T2p p) (G := ({0} : Finset (Fin 2)))) (q2p p))
  exact Rb_odrsuw_T2p_ge (agFict ag _) {none} p ((agFict_mem_iff ag _ 0).2 ag_mem_labels0)

/-- **eodpsuw.t, the two-key tree**: the first key holder is charged `1` at the harmful outcome
when the second key holder decides -/
theorem eodpsuw_t_twoKey_dec : (eodpsuw_t K).Rb Sg ag (T2 (K := K)) ε {0} q2 = 1 :=
  (eodpsuw_t_eq_odrsuw_t_of_noChance Sg ag T2 wfT2 hasChanceT2 ε {0} q2).1.trans odrsuw_t_twoKey_dec

/-- **eodpsuw.t, counting on the other**: when the second key holder is a chance node preventing
the harm with probability `p`, the first key holder is charged exactly the remainder `1 - p`
(for every `p ∈ [0, 1]`; it tends to `0` as `p → 1`) -/
theorem eodpsuw_t_twoKey_chance (p : K) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (eodpsuw_t K).Rb Sg ag (T2p p) ε {0} (q2p p) = 1 - p :=
  (eodpsuw_t_eq_odrsuw_t_of_noChanceSplit Sg ag (T2p p) (wfT2p p h0 h1) (ncsT2p p) ε {0} (q2p p)).1.trans
    (odrsuw_t_twoKey_chance p h0 h1)

/-- the (OCM) conversion of the second key holder, for `p ∈ (0, 1)`, satisfies the hypotheses
of (OCMci), and eodpsuw.t's values `1 - p ≤ 1` respect it in this instance -/
theorem eodpsuw_t_twoKey_OCM_inst (p : K) (h0 : 0 < p) (h1 : p < 1) :
    (∀ l ∈ (d2 p).locals, ag l.2.2.label ∉ ({0} : Finset (Fin 2)) ∧ l.2.2.Pos ∧
      (T2 (K := K)).countLabel l.2.2.label = 1 ∧ (T2p p).countLabel l.2.2.label = 0) ∧
    (eodpsuw_t K).Rb Sg ag (T2p p) ε {0} (q2p p) = 1 - p ∧
    (eodpsuw_t K).Rb Sg ag (T2 (K := K)) ε {0} ((d2 p).back OCM.bk (q2p p)) = 1 := by
  refine ⟨fun l hl => ?_, eodpsuw_t_twoKey_chance p h0.le h1.le, eodpsuw_t_twoKey_dec⟩
  have e : (d2 p).locals = [⟨_, _, OCM.toChn (S := Sg) 1 ![p, 1 - p]
      ![.outcome false, .outcome true]⟩] := rfl
  rw [e, List.mem_singleton] at hl
  subst hl
  refine ⟨show ag 1 ∉ ({0} : Finset (Fin 2)) from by decide, OCM.pos_iff.2 fun a => ?_, rfl, rfl⟩
  fin_cases a
  · exact h0
  · show (0 : K) < 1 - p
    linarith

end K

/-! ### The ambiguity form (OCMamb) fails too: with (IOAci) it would give (OCMci) -/

section amb
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem not_OCMamb_of (R : RF K) (h1 : R.IOAci) (h2 : ¬ R.OCMci) : ¬ R.OCMamb :=
  fun h => h2 (R.OCMci_of_IOAci_OCMamb h1 h)

theorem lbods_not_OCMamb_K : ¬ (lbods K).OCMamb := not_OCMamb_of _ lbods_IOAci lbods_not_OCMci_K
theorem quwods_not_OCMamb_K : ¬ (quwods (ownerInfos K)).OCMamb :=
  not_OCMamb_of _ quwods_IOAci quwods_not_OCMci_K
theorem odquws_not_OCMamb_K : ¬ (odquws (ownerInfos K)).OCMamb :=
  not_OCMamb_of _ odquws_IOAci odquws_not_OCMci_K
theorem odquwns_not_OCMamb_K : ¬ (odquwns (ownerInfos K)).OCMamb :=
  not_OCMamb_of _ odquwns_IOAci odquwns_not_OCMci_K
theorem odrsuw_not_OCMamb_K : ¬ (odrsuw (ownerInfos K)).OCMamb :=
  not_OCMamb_of _ odrsuw_IOAci odrsuw_not_OCMci_K
theorem odrsuw_t_not_OCMamb_K : ¬ (odrsuw_t K).OCMamb := not_OCMamb_of _ odrsuw_t_IOAci odrsuw_t_not_OCMci_K
theorem eodpsuw_not_OCMamb_K : ¬ (eodpsuw (ownerInfos K)).OCMamb :=
  not_OCMamb_of _ eodpsuw_IOAci eodpsuw_not_OCMci_K
theorem eodpsuw_t_not_OCMamb_K : ¬ (eodpsuw_t K).OCMamb := not_OCMamb_of _ eodpsuw_t_IOAci eodpsuw_t_not_OCMci_K
theorem eodksuw_not_OCMamb_K : ¬ (eodksuw (ownerInfos K)).OCMamb :=
  not_OCMamb_of _ eodksuw_IOAci eodksuw_not_OCMci_K
theorem eodksuw_t_not_OCMamb_K : ¬ (eodksuw_t K).OCMamb := not_OCMamb_of _ eodksuw_t_IOAci eodksuw_t_not_OCMci_K
theorem eodpsuw_v_not_OCMamb_K : ¬ (eodpsuw_v K).OCMamb :=
  not_OCMamb_of _ eodpsuw_v_IOAci eodpsuw_v_not_OCMci_K
theorem eodpsuw_tv_not_OCMamb_K : ¬ (eodpsuw_tv K).OCMamb :=
  not_OCMamb_of _ ((eodpsuw_t K).map_IOAci _ eodpsuw_t_IOAci) eodpsuw_tv_not_OCMci_K
theorem eodksuw_v_not_OCMamb_K : ¬ (eodksuw_v K).OCMamb :=
  not_OCMamb_of _ eodksuw_v_IOAci eodksuw_v_not_OCMci_K
theorem eodksuw_tv_not_OCMamb_K : ¬ (eodksuw_tv K).OCMamb :=
  not_OCMamb_of _ ((eodksuw_t K).map_IOAci _ eodksuw_t_IOAci) eodksuw_tv_not_OCMci_K

end amb

end Responsibility

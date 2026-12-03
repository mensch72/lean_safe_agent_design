import Responsibility.Results.Variant_odrspuw_CI
import Responsibility.Results.RecallGSA
import Responsibility.Results.Atom_odrspuw

/-!
# Variant 6h under perfect group recall

Under perfect group recall (`GTree.PerfectGroupRecall`: positions with the same label of the
group have the same history of the group's decisions) the restriction of variant 6h to class
members consistent with the group's history is vacuous: with the history profile of the
evaluated path every member of a class on the path follows it, because whether a path follows
a profile depends only on its group history (`Path.follows_eq_all`).  So 6h equals variant 6
(`Rb_odrspuw_eq_Rb_odrsuw_of_pgr`), perfect group recall passes to subgroups
(`GTree.PerfectGroupRecall.mono`, `Results/RecallJFR.lean`), and (GSApgr) carries over from variant 6:

* `odrspuw_GSApgr`: odrspuw has (GSApgr);
* `odrspuw_t_GSApgr`: so does its atom closure odrspuw.t (`RF.atomClosure_GSApgr`).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I : Type} [DecidableEq I] {S : Sig} {O : Type}

/-- following a profile depends only on the group history -/
theorem Path.follows_eq_all (ag : OwnerMap S I) (G : Group I) (σ : Profile S) :
    ∀ {t : GTree S O ℚ} (p : Path t),
      p.follows ag G σ = (p.gHist ag G).all fun x => decide (x.2 = σ x.1)
  | _, .here => rfl
  | .decision y _, .cons (.dec a) q => by
      simp only [Path.follows, Path.gHist]
      rw [Path.follows_eq_all ag G σ q]
      by_cases h : ag y ∈ G <;> simp [h]
  | .ambiguity _ _, .cons (.amb _) q => by
      simp only [Path.follows, Path.gHist]; exact Path.follows_eq_all ag G σ q
  | .chance _ _ _, .cons (.chn _) q => by
      simp only [Path.follows, Path.gHist]; exact Path.follows_eq_all ag G σ q

section pgr
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε] {T : GTree S O ℚ}

/-- **under perfect group recall variant 6h equals variant 6** -/
theorem Rb_odrspuw_eq_Rb_odrsuw_of_pgr (hT : T.WF) (hpgr : T.PerfectGroupRecall ag G) (q : Path T) :
    Rb_odrspuw ownerInfo ag G ε T q = Rb_odrsuw ownerInfo ag G ε T q := by
  refine le_antisymm (Rb_odrspuw_le_Rb_odrsuw ownerInfo ag G ε q) ?_
  unfold Rb_odrsuw Rb_odrspuw
  refine pmax_le fun τ => rmax_le fun r => ?_
  refine le_trans (le_of_eq ?_) ((le_pmax _ (q.histProfile τ)).trans
    (le_pmax_rmax (fun τ r => pmax fun π => pathSum ag G T (riskZ_odrspuw ownerInfo ag G ε T τ r π) q)
      τ r))
  unfold pathSum
  congr 1
  refine List.map_congr_left fun x hx => ?_
  split_ifs with hg
  · obtain ⟨y, a, hs⟩ := Step.exists_actAt_of_isGdec hg x.2
    have hy := Step.label_of_actAt x.2 hs
    obtain ⟨y', child, hxt, hy'G⟩ := (GTree.isGdec_eq_true_iff ag G _).1 hg
    have hyy : y' = y := by
      have := hy
      rw [hxt] at this
      exact Option.some.inj this
    subst hyy
    rw [riskZ_odrsuw_eq_dec ownerInfo ag G ε τ r _ _ hs, riskZ_odrspuw_eq_dec τ r _ _ _ hs]
    unfold riskZ_odrsuw_Dec riskZ_odrspuw_Dec
    rw [ite_eq_left_of_eq_true _ _ (eq_true (Path.histProfile_at τ hT q x hx hs).symm)]
    congr 1
    refine List.filter_congr fun w hw => ?_
    have hwl := (ownerInfo_mem_cls ag G hy w).1 hw
    have hx1 : x.1.follows ag G (q.histProfile τ) = true :=
      Path.follows_of_mem_prefixes ag G _ q (Path.follows_histProfile ag G τ hT q) x hx
    have hw1 : w.follows ag G (q.histProfile τ) = true := by
      rw [Path.follows_eq_all] at hx1 ⊢
      rwa [hpgr w x.1 y' hy'G hwl hy]
    simp [hw1]
  · rfl

end pgr

/-- **odrspuw has (GSApgr)**: under perfect group recall of the union (hence of both parts)
it equals odrsuw, which has (GSApgr); the forward part is odrsuw's -/
theorem odrspuw_GSApgr : (odrspuw (ownerInfos ℚ)).GSApgr := by
  intro I O _ S ag T hT ε _ G G' hpgr p
  have h6 := odrsuw_GSApgr S ag T hT ε G G' hpgr p
  refine ⟨?_, h6.2⟩
  show Rb_odrspuw ownerInfo ag (G ∪ G') ε T p ≤ Rb_odrspuw ownerInfo ag G ε T p + Rb_odrspuw ownerInfo ag G' ε T p
  rw [Rb_odrspuw_eq_Rb_odrsuw_of_pgr ag _ ε hT hpgr, Rb_odrspuw_eq_Rb_odrsuw_of_pgr ag _ ε hT (GTree.PerfectGroupRecall.mono (fun y hy => Finset.subset_union_left hy) hpgr),
    Rb_odrspuw_eq_Rb_odrsuw_of_pgr ag _ ε hT (GTree.PerfectGroupRecall.mono (fun y hy => Finset.subset_union_right hy) hpgr)]
  exact h6.1

/-- **odrspuw.t has (GSApgr)** -/
theorem odrspuw_t_GSApgr : (odrspuw_t ℚ).GSApgr := RF.atomClosure_GSApgr _ odrspuw_ownOnly odrspuw_GSApgr

end Responsibility

import Responsibility.Results.IND_odrsuw
import Responsibility.Results.IAT_odrsuw
import Responsibility.Results.IOA_odrsuw
import Responsibility.Results.AMF_odrsuw
import Responsibility.Results.Prop2_odrsuw
import Responsibility.Results.CAM_odrsuw
import Responsibility.Results.Majority

set_option linter.unusedSectionVars false

/-!
# Variant 7: the subgroup closure of variant 6

Variant 6 fails (GSM) because a group containing an agent who can defuse a risk taken by
another member is not held responsible for the risk (`Examples.GSMfail`).  Variant 7 is the
*subgroup closure* of variant 6: the responsibility of a group is the largest variant-6
responsibility of any of its subgroups (the empty subgroup contributes `0`),

  `R⁷(G) = max { R⁶(H) : H ⊆ G }`   (both `R_b` and `R_f`).

It satisfies (GSM) by construction, and every axiom of variant 6 that is stated for a fixed
group transfers subgroup by subgroup: (IND), (IAT), (IOAci), (FIU), (BIL), (CAM), (AMF),
(MBF), (NRV) and the example axioms.  (NUR) still fails (variant 6 fails it for a single
agent).  Variant 7 is characterised as the least function that dominates variant 6 and is
monotone in the group (`Rb_odrsuw_g_le_of_mono`, `odrsuw_g_least`).  What is lost is (NSR), see
`Results/GSMlimit.lean`: no responsibility function satisfies both (GSM) and (NSR) together
with the load-and-shoot axioms.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Further general facts about variant 6 -/

section general6
variable {I : Type} {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable [DecidableEq I] (IM : InfoModel I S O K) (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] {T : GTree S O K}

/-- the likelihood only depends on the group's profile at the labels of group members -/
theorem like_congr_mem {σ σ' : Profile S} (τ : Profile S) (h : ∀ y, ag y ∈ G → σ y = σ' y) :
    ∀ (t : GTree S O K) (r : Res t), like ag G ε σ τ t r = like ag G ε σ' τ t r
  | .outcome _, _ => rfl
  | .decision y child, r => by
      by_cases hy : ag y ∈ G
      · simp only [like]
        rw [if_pos hy, if_pos hy, h y hy]
        exact like_congr_mem τ h (child _) (r _)
      · simp only [like]
        rw [if_neg hy, if_neg hy]
        exact like_congr_mem τ h (child _) (r _)
  | .ambiguity _ child, (i, r) => by
      simp only [like]
      exact like_congr_mem τ h (child i) (r i)
  | .chance _ _ child, r => by
      simp only [like]
      congr 1
      exact List.map_congr_left fun i _ => by rw [like_congr_mem τ h (child i) (r i)]

theorem likeAt_congr_mem {σ σ' : Profile S} (τ : Profile S) (h : ∀ y, ag y ∈ G → σ y = σ' y)
    (r : Res T) (q : Path T) : likeAt ag G ε σ τ T r q = likeAt ag G ε σ' τ T r q :=
  like_congr_mem ag G ε τ h _ _

/-- the per-scenario risk of a step at a node of a non-member is zero -/
theorem riskZ_odrsuw_eq_zero_of_not_mem (τ : Profile S) (r : Res T) (p : Path T) (s : Step p.subtree)
    (h : ∀ y, p.subtree.label? = some y → ag y ∉ G) : riskZ_odrsuw IM ag G ε T τ r p s = 0 := by
  match hs : s.actAt with
  | none => exact riskZ_odrsuw_eq_zero_of_actAt_none IM ag G ε τ r p s hs
  | some ⟨y, a⟩ =>
    have hy := h y (Step.label_of_actAt s hs)
    rw [riskZ_odrsuw_eq_dec IM ag G ε τ r p s hs]
    unfold riskZ_odrsuw_Dec
    have h0 : ∀ q ∈ (IM.cls T ag G p).filter (fun q => Path.reachable ag G τ r q),
        (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r q) -
          (pmin fun σ => likeAt ag G ε σ τ T r q) = 0 := by
      intro q _
      rw [pmin_congr fun σ => likeAt_congr_mem ag G ε τ (fun y' hy' =>
        Function.update_of_ne (fun h : y' = y => hy (h ▸ hy')) a σ) r q, sub_self]
    exact le_antisymm (lmax_le' _ le_rfl fun q hq => (h0 q hq).le)
      (lmax_nonneg' _ fun q hq => (h0 q hq).ge)

theorem rho_odrsuw_eq_zero_of_not_mem (p : Path T) (s : Step p.subtree)
    (h : ∀ y, p.subtree.label? = some y → ag y ∉ G) : rho_odrsuw IM ag G ε T p s = 0 := by
  unfold rho_odrsuw
  rw [pmax_congr fun τ => rmax_congr fun r => riskZ_odrsuw_eq_zero_of_not_mem IM ag G ε τ r p s h,
    Voting.rmax_const, Voting.pmax_const]

theorem rho_odrsuw_nonneg (p : Path T) (s : Step p.subtree) : 0 ≤ rho_odrsuw IM ag G ε T p s := by
  unfold rho_odrsuw
  obtain ⟨τ, hτ⟩ := exists_pmax_eq fun τ => rmax T fun r => riskZ_odrsuw IM ag G ε T τ r p s
  obtain ⟨r, hr⟩ := exists_rmax_eq fun r => riskZ_odrsuw IM ag G ε T τ r p s
  rw [hτ, hr]
  exact riskZ_odrsuw_nonneg IM ag G ε τ r p s

theorem Rf_odrsuw_nonneg (p : Path T) : 0 ≤ Rf_odrsuw IM ag G ε T p :=
  lmax_nonneg' _ fun s _ => rho_odrsuw_nonneg IM ag G ε p s

theorem Rb_odrsuw_nonneg (p : Path T) : 0 ≤ Rb_odrsuw IM ag G ε T p := by
  unfold Rb_odrsuw
  obtain ⟨τ, hτ⟩ := exists_pmax_eq fun τ => rmax T fun r =>
    pathSum ag G T (riskZ_odrsuw IM ag G ε T τ r) p
  obtain ⟨r, hr⟩ := exists_rmax_eq fun r => pathSum ag G T (riskZ_odrsuw IM ag G ε T τ r) p
  rw [hτ, hr]
  exact pathSum_nonneg ag G _ (fun q s _ => riskZ_odrsuw_nonneg IM ag G ε τ r q s) p

/-- forward responsibility at a node of a non-member is zero -/
theorem Rf_odrsuw_eq_zero_of_not_mem (p : Path T) (h : ∀ y, p.subtree.label? = some y → ag y ∉ G) :
    Rf_odrsuw IM ag G ε T p = 0 :=
  le_antisymm (lmax_le' _ le_rfl fun s _ => (rho_odrsuw_eq_zero_of_not_mem IM ag G ε p s h).le)
    (Rf_odrsuw_nonneg IM ag G ε p)

theorem GTree.isGdec_empty (t : GTree S O K) : t.isGdec ag ∅ = false := by
  cases t <;> simp [GTree.isGdec]

theorem pathSum_empty (Δ : (q : Path T) → Step q.subtree → K) (p : Path T) :
    pathSum ag ∅ T Δ p = 0 := by
  unfold pathSum
  refine List.sum_eq_zero ?_
  simp only [List.mem_map, forall_exists_index, and_imp]
  rintro _ x - rfl
  rw [GTree.isGdec_empty]
  rfl

/-- the empty group has no responsibility -/
theorem Rb_odrsuw_empty (p : Path T) : Rb_odrsuw IM ag ∅ ε T p = 0 := by
  unfold Rb_odrsuw
  rw [pmax_congr fun τ => rmax_congr fun r => pathSum_empty ag _ p, Voting.rmax_const, Voting.pmax_const]

theorem Rf_odrsuw_empty (p : Path T) : Rf_odrsuw IM ag ∅ ε T p = 0 :=
  Rf_odrsuw_eq_zero_of_not_mem IM ag ∅ ε p fun _ _ => by simp

end general6

/-! ### Definition -/

section gdefs
variable {I : Type} {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable [DecidableEq I] (IM : InfoModel I S O K) (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] (T : GTree S O K)

/-- variant 7, backward: the largest variant-6 value over the subgroups -/
def Rb_odrsuw_g (p : Path T) : K :=
  G.powerset.sup' ⟨∅, Finset.empty_mem_powerset G⟩ fun H => Rb_odrsuw IM ag H ε T p

/-- variant 7, forward: the largest variant-6 value over the subgroups -/
def Rf_odrsuw_g (p : Path T) : K :=
  G.powerset.sup' ⟨∅, Finset.empty_mem_powerset G⟩ fun H => Rf_odrsuw IM ag H ε T p

end gdefs

section defs
variable {I : Type} {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable [DecidableEq I] (IM : InfoModel I S O K) (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] (T : GTree S O K)

variable {G}

theorem Rb_odrsuw_le_Rb_odrsuw_g {H : Group I} (hH : H ⊆ G) (p : Path T) :
    Rb_odrsuw IM ag H ε T p ≤ Rb_odrsuw_g IM ag G ε T p :=
  Finset.le_sup' (fun H => Rb_odrsuw IM ag H ε T p) (Finset.mem_powerset.mpr hH)

theorem Rf_odrsuw_le_Rf_odrsuw_g {H : Group I} (hH : H ⊆ G) (p : Path T) :
    Rf_odrsuw IM ag H ε T p ≤ Rf_odrsuw_g IM ag G ε T p :=
  Finset.le_sup' (fun H => Rf_odrsuw IM ag H ε T p) (Finset.mem_powerset.mpr hH)

theorem Rb_odrsuw_g_le {p : Path T} {x : K} (h : ∀ H ⊆ G, Rb_odrsuw IM ag H ε T p ≤ x) :
    Rb_odrsuw_g IM ag G ε T p ≤ x :=
  Finset.sup'_le _ _ fun H hH => h H (Finset.mem_powerset.mp hH)

theorem Rf_odrsuw_g_le {p : Path T} {x : K} (h : ∀ H ⊆ G, Rf_odrsuw IM ag H ε T p ≤ x) :
    Rf_odrsuw_g IM ag G ε T p ≤ x :=
  Finset.sup'_le _ _ fun H hH => h H (Finset.mem_powerset.mp hH)

theorem exists_Rb_odrsuw_g_eq (p : Path T) : ∃ H ⊆ G, Rb_odrsuw_g IM ag G ε T p = Rb_odrsuw IM ag H ε T p := by
  obtain ⟨H, hH, h⟩ := Finset.exists_mem_eq_sup' ⟨∅, Finset.empty_mem_powerset G⟩
    fun H => Rb_odrsuw IM ag H ε T p
  exact ⟨H, Finset.mem_powerset.mp hH, h⟩

theorem exists_Rf_odrsuw_g_eq (p : Path T) : ∃ H ⊆ G, Rf_odrsuw_g IM ag G ε T p = Rf_odrsuw IM ag H ε T p := by
  obtain ⟨H, hH, h⟩ := Finset.exists_mem_eq_sup' ⟨∅, Finset.empty_mem_powerset G⟩
    fun H => Rf_odrsuw IM ag H ε T p
  exact ⟨H, Finset.mem_powerset.mp hH, h⟩

theorem Rb_odrsuw_g_nonneg (p : Path T) : 0 ≤ Rb_odrsuw_g IM ag G ε T p :=
  (Rb_odrsuw_nonneg IM ag ∅ ε p).trans (Rb_odrsuw_le_Rb_odrsuw_g IM ag ε T (Finset.empty_subset G) p)

theorem Rf_odrsuw_g_nonneg (p : Path T) : 0 ≤ Rf_odrsuw_g IM ag G ε T p :=
  (Rf_odrsuw_nonneg IM ag ∅ ε p).trans (Rf_odrsuw_le_Rf_odrsuw_g IM ag ε T (Finset.empty_subset G) p)

/-- (GSM) for variant 7 -/
theorem Rb_odrsuw_g_mono {G' : Group I} (hG : G ⊆ G') (p : Path T) :
    Rb_odrsuw_g IM ag G ε T p ≤ Rb_odrsuw_g IM ag G' ε T p :=
  Rb_odrsuw_g_le IM ag ε T fun _ hH => Rb_odrsuw_le_Rb_odrsuw_g IM ag ε T (hH.trans hG) p

theorem Rf_odrsuw_g_mono {G' : Group I} (hG : G ⊆ G') (p : Path T) :
    Rf_odrsuw_g IM ag G ε T p ≤ Rf_odrsuw_g IM ag G' ε T p :=
  Rf_odrsuw_g_le IM ag ε T fun _ hH => Rf_odrsuw_le_Rf_odrsuw_g IM ag ε T (hH.trans hG) p

/-- for a single agent, variants 6 and 7 agree -/
theorem Rb_odrsuw_g_singleton (i : I) (p : Path T) : Rb_odrsuw_g IM ag {i} ε T p = Rb_odrsuw IM ag {i} ε T p := by
  refine le_antisymm (Rb_odrsuw_g_le IM ag ε T fun H hH => ?_) (Rb_odrsuw_le_Rb_odrsuw_g IM ag ε T (subset_refl _) p)
  rcases Finset.subset_singleton_iff.mp hH with rfl | rfl
  · rw [Rb_odrsuw_empty]
    exact Rb_odrsuw_nonneg IM ag _ ε p
  · exact le_rfl

theorem Rf_odrsuw_g_singleton (i : I) (p : Path T) : Rf_odrsuw_g IM ag {i} ε T p = Rf_odrsuw IM ag {i} ε T p := by
  refine le_antisymm (Rf_odrsuw_g_le IM ag ε T fun H hH => ?_) (Rf_odrsuw_le_Rf_odrsuw_g IM ag ε T (subset_refl _) p)
  rcases Finset.subset_singleton_iff.mp hH with rfl | rfl
  · rw [Rf_odrsuw_empty]
    exact Rf_odrsuw_nonneg IM ag _ ε p
  · exact le_rfl

/-! #### The characterisation: the least monotone majorant of variant 6 -/

/-- any function of the group that dominates variant 6 and is monotone in the group
dominates variant 7 -/
theorem Rb_odrsuw_g_le_of_mono (p : Path T) (F : Finset I → K) (hF : ∀ H H', H ⊆ H' → F H ≤ F H')
    (hdom : ∀ H, Rb_odrsuw IM ag H ε T p ≤ F H) : Rb_odrsuw_g IM ag G ε T p ≤ F G :=
  Rb_odrsuw_g_le IM ag ε T fun H hH => (hdom H).trans (hF H G hH)

theorem Rf_odrsuw_g_le_of_mono (p : Path T) (F : Finset I → K) (hF : ∀ H H', H ⊆ H' → F H ≤ F H')
    (hdom : ∀ H, Rf_odrsuw IM ag H ε T p ≤ F H) : Rf_odrsuw_g IM ag G ε T p ≤ F G :=
  Rf_odrsuw_g_le IM ag ε T fun H hH => (hdom H).trans (hF H G hH)

/-- the closure is idempotent: closing variant 7 again changes nothing -/
theorem Rb_odrsuw_g_closure (p : Path T) :
    G.powerset.sup' ⟨∅, Finset.empty_mem_powerset G⟩ (fun H => Rb_odrsuw_g IM ag H ε T p) =
      Rb_odrsuw_g IM ag G ε T p :=
  le_antisymm (Finset.sup'_le _ _ fun _ hH => Rb_odrsuw_g_mono IM ag ε T (Finset.mem_powerset.mp hH) p)
    (Finset.le_sup' (fun H => Rb_odrsuw_g IM ag H ε T p) (Finset.mem_powerset.mpr (subset_refl G)))

end defs

/-! ### Transport along the subgroups -/

section transport
variable {I : Type} [DecidableEq I] {S S' : Sig} {O O' : Type}
  (IM : InfoModel I S O K) (IM' : InfoModel I S' O' K) (ag : OwnerMap S I) (ag' : OwnerMap S' I) (G : Group I)
  (ε : Event O) [DecidablePred ε] (ε' : Event O') [DecidablePred ε']
  {T : GTree S O K} {T' : GTree S' O' K} {p : Path T} {p' : Path T'}

theorem Rb_odrsuw_g_le_Rb_odrsuw_g (h : ∀ H ⊆ G, Rb_odrsuw IM ag H ε T p ≤ Rb_odrsuw IM' ag' H ε' T' p') :
    Rb_odrsuw_g IM ag G ε T p ≤ Rb_odrsuw_g IM' ag' G ε' T' p' :=
  Rb_odrsuw_g_le IM ag ε T fun H hH => (h H hH).trans (Rb_odrsuw_le_Rb_odrsuw_g IM' ag' ε' T' hH p')

theorem Rf_odrsuw_g_le_Rf_odrsuw_g (h : ∀ H ⊆ G, Rf_odrsuw IM ag H ε T p ≤ Rf_odrsuw IM' ag' H ε' T' p') :
    Rf_odrsuw_g IM ag G ε T p ≤ Rf_odrsuw_g IM' ag' G ε' T' p' :=
  Rf_odrsuw_g_le IM ag ε T fun H hH => (h H hH).trans (Rf_odrsuw_le_Rf_odrsuw_g IM' ag' ε' T' hH p')

theorem Rb_odrsuw_g_eq_Rb_odrsuw_g (h : ∀ H ⊆ G, Rb_odrsuw IM ag H ε T p = Rb_odrsuw IM' ag' H ε' T' p') :
    Rb_odrsuw_g IM ag G ε T p = Rb_odrsuw_g IM' ag' G ε' T' p' :=
  le_antisymm (Rb_odrsuw_g_le_Rb_odrsuw_g IM IM' ag ag' G ε ε' fun H hH => (h H hH).le)
    (Rb_odrsuw_g_le_Rb_odrsuw_g IM' IM ag' ag G ε' ε fun H hH => (h H hH).ge)

theorem Rf_odrsuw_g_eq_Rf_odrsuw_g (h : ∀ H ⊆ G, Rf_odrsuw IM ag H ε T p = Rf_odrsuw IM' ag' H ε' T' p') :
    Rf_odrsuw_g IM ag G ε T p = Rf_odrsuw_g IM' ag' G ε' T' p' :=
  le_antisymm (Rf_odrsuw_g_le_Rf_odrsuw_g IM IM' ag ag' G ε ε' fun H hH => (h H hH).le)
    (Rf_odrsuw_g_le_Rf_odrsuw_g IM' IM ag' ag G ε' ε fun H hH => (h H hH).ge)

end transport

/-- variant 7, relative to an information model -/
def odrsuw_g {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (IM : InfoModels K) :
    RF K where
  Rb S ag T ε _ G p := Rb_odrsuw_g (IM S _) ag G ε T p
  Rf S ag T ε _ G p := Rf_odrsuw_g (IM S _) ag G ε T p

/-! ### The axioms -/

theorem odrsuw_g_GSM (IM : InfoModels K) : (odrsuw_g IM).GSM :=
  fun _ ag T _ ε _ _ _ hG p => ⟨Rb_odrsuw_g_mono (IM _ _) ag ε T hG p, Rf_odrsuw_g_mono (IM _ _) ag ε T hG p⟩

/-- variant 7 is the least responsibility function that dominates variant 6 and satisfies
(GSM) -/
theorem odrsuw_g_least (IM : InfoModels K) (R : RF K) (hR : R.GSM)
    (hdom : ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
      (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T),
      (odrsuw IM).Rb S ag T ε G p ≤ R.Rb S ag T ε G p ∧ (odrsuw IM).Rf S ag T ε G p ≤ R.Rf S ag T ε G p) :
    ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
      ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T),
      (odrsuw_g IM).Rb S ag T ε G p ≤ R.Rb S ag T ε G p ∧ (odrsuw_g IM).Rf S ag T ε G p ≤ R.Rf S ag T ε G p :=
  fun S ag T hT ε _ _ p =>
    ⟨Rb_odrsuw_g_le_of_mono (IM S _) ag ε T p (fun H => R.Rb S ag T ε H p)
        (fun H H' hH => (hR S ag T hT ε H H' hH p).1) (fun H => (hdom S ag T ε H p).1),
      Rf_odrsuw_g_le_of_mono (IM S _) ag ε T p (fun H => R.Rf S ag T ε H p)
        (fun H H' hH => (hR S ag T hT ε H H' hH p).2) (fun H => (hdom S ag T ε H p).2)⟩

theorem odrsuw_g_IND : (odrsuw_g (ownerInfos K)).IND := by
  intro I O _ S y' ι ag T T' hT hT' h ε _ G hag c1 c2 c3 c4 c5 q
  exact ⟨fun hq => Rb_odrsuw_g_eq_Rb_odrsuw_g _ _ _ _ G _ _ fun H _ =>
      (odrsuw_IND S y' ι ag hT hT' h ε H hag c1 c2 c3 c4 c5 q).1 hq,
    fun hq hql => Rf_odrsuw_g_eq_Rf_odrsuw_g _ _ _ _ G _ _ fun H _ =>
      (odrsuw_IND S y' ι ag hT hT' h ε H hag c1 c2 c3 c4 c5 q).2 hq hql⟩

theorem odrsuw_g_IATdec : (odrsuw_g (ownerInfos K)).IATdec := by
  intro I O _ S ι κ ag T T' hT hT' h ε _ G hc q
  exact ⟨fun hq => Rb_odrsuw_g_eq_Rb_odrsuw_g _ _ _ _ G _ _ fun H _ =>
      (odrsuw_IATdec S ι κ ag hT hT' h ε H hc q).1 hq,
    fun hq => Rf_odrsuw_g_eq_Rf_odrsuw_g _ _ _ _ G _ _ fun H _ => (odrsuw_IATdec S ι κ ag hT hT' h ε H hc q).2 hq⟩

theorem odrsuw_g_IATchn : (odrsuw_g (ownerInfos K)).IATchn := by
  intro I O _ S ag T T' hT hT' h ε _ G hcond q
  exact ⟨fun hq => Rb_odrsuw_g_eq_Rb_odrsuw_g _ _ _ _ G _ _ fun H _ =>
      (odrsuw_IATchn S ag hT hT' h ε H trivial q).1 hq,
    fun hq => Rf_odrsuw_g_eq_Rf_odrsuw_g _ _ _ _ G _ _ fun H _ => (odrsuw_IATchn S ag hT hT' h ε H trivial q).2 hq⟩

theorem odrsuw_g_IAT : (odrsuw_g (ownerInfos K)).IAT := ⟨odrsuw_g_IATchn, odrsuw_g_IATdec⟩

theorem odrsuw_g_IST : (odrsuw_g (ownerInfos K)).IST := by
  intro I O _ S ag T T' hT hT' h ε _ G hcond q
  exact ⟨fun hq => Rb_odrsuw_g_eq_Rb_odrsuw_g _ _ _ _ G _ _ fun H _ =>
      (odrsuw_IST S ag hT hT' h ε H hcond q).1 hq,
    fun hq => Rf_odrsuw_g_eq_Rf_odrsuw_g _ _ _ _ G _ _ fun H _ => (odrsuw_IST S ag hT hT' h ε H hcond q).2 hq⟩

theorem odrsuw_g_IZP' : (odrsuw_g (ownerInfos K)).IZP' := by
  intro I O _ S ag T T' hT hT' h ε _ G hcond q
  exact ⟨fun hq => Rb_odrsuw_g_eq_Rb_odrsuw_g _ _ _ _ G _ _ fun H _ =>
      (odrsuw_IZP' S ag hT hT' h ε H hcond q).1 hq,
    fun hq => Rf_odrsuw_g_eq_Rf_odrsuw_g _ _ _ _ G _ _ fun H _ => (odrsuw_IZP' S ag hT hT' h ε H hcond q).2 hq⟩

theorem odrsuw_g_ICPs : (odrsuw_g (ownerInfos K)).ICPs := by
  intro I O _ S ag T T' hT hT' h ε _ G _ q
  exact ⟨fun hq => Rb_odrsuw_g_eq_Rb_odrsuw_g _ _ _ _ G _ _ fun H _ =>
      (odrsuw_ICPs S ag hT hT' h ε H trivial q).1 hq,
    fun hq => Rf_odrsuw_g_eq_Rf_odrsuw_g _ _ _ _ G _ _ fun H _ => (odrsuw_ICPs S ag hT hT' h ε H trivial q).2 hq⟩

theorem odrsuw_g_INA : (odrsuw_g (ownerInfos K)).INA := by
  intro I O _ S ag T T' hT hT' h ε _ G _ q
  exact ⟨fun hq => Rb_odrsuw_g_eq_Rb_odrsuw_g _ _ _ _ G _ _ fun H _ =>
      (odrsuw_INA S ag hT hT' h ε H trivial q).1 hq,
    fun hq => Rf_odrsuw_g_eq_Rf_odrsuw_g _ _ _ _ G _ _ fun H _ => (odrsuw_INA S ag hT hT' h ε H trivial q).2 hq⟩

theorem odrsuw_g_INP : (odrsuw_g (ownerInfos K)).INP := by
  intro I O _ S ag T T' hT hT' h ε _ G _ q
  exact ⟨fun hq => Rb_odrsuw_g_eq_Rb_odrsuw_g _ _ _ _ G _ _ fun H _ =>
      (odrsuw_INP S ag hT hT' h ε H trivial q).1 hq,
    fun hq => Rf_odrsuw_g_eq_Rf_odrsuw_g _ _ _ _ G _ _ fun H _ => (odrsuw_INP S ag hT hT' h ε H trivial q).2 hq⟩

theorem odrsuw_g_IOAci : (odrsuw_g (ownerInfos K)).IOAci := by
  intro I O _ S ag T T' hT hT' h ε _ G hcond q
  have hc : ∀ H ⊆ G, ∀ l ∈ h.locals, ag l.2.2.label ∉ H ∧ T.countLabel l.2.2.label = 1 ∧
      T'.countLabel l.2.2.label = 0 :=
    fun H hH l hl => ⟨fun hm => (hcond l hl).1 (hH hm), (hcond l hl).2⟩
  exact ⟨fun hq => Rb_odrsuw_g_eq_Rb_odrsuw_g _ _ _ _ G _ _ fun H hH =>
      (odrsuw_IOAci S ag hT hT' h ε H (hc H hH) q).1 hq,
    fun hq => Rf_odrsuw_g_eq_Rf_odrsuw_g _ _ _ _ G _ _ fun H hH => (odrsuw_IOAci S ag hT hT' h ε H (hc H hH) q).2 hq⟩

theorem odrsuw_g_FIU : (odrsuw_g (ownerInfos K)).FIU := by
  intro I O _ S ag T hT ε _ i y p q hp hq hi
  show Rf_odrsuw_g ownerInfo ag {i} ε T p = Rf_odrsuw_g ownerInfo ag {i} ε T q
  rw [Rf_odrsuw_g_singleton, Rf_odrsuw_g_singleton]
  exact odrsuw_FIU S ag T hT ε i y p q hp hq hi

theorem odrsuw_g_BIL (IM : InfoModels K) : (odrsuw_g IM).BIL := by
  intro I O _ S ag T hT ε _ G p q hp hq hpq
  exact Rb_odrsuw_g_eq_Rb_odrsuw_g _ _ _ _ G _ _ fun H _ => odrsuw_BIL IM S ag T hT ε H p q hp hq hpq

theorem odrsuw_g_AMF : (odrsuw_g (ownerInfos K)).AMF := by
  intro I O _ S ag T T' hT hT' h ε _ G q hq
  exact Rf_odrsuw_g_le_Rf_odrsuw_g _ _ _ _ G _ _ fun H _ => odrsuw_AMF S ag hT hT' h ε H q hq

/-- the local position of a (CAM) derivation carries the fresh label `none` -/
theorem CAM.label_of_localPositions {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {ι : Ix} {T : GTree S O K} {T' : GTree (S.addLabel ι) O K} (h : Ctx (S.addLabelHom ι) (CAM ι) T T') (q : Path T')
    (hloc : h.localPositions = [q]) : q.subtree.label? = some none := by
  obtain ⟨t, t', l, -, hq, -⟩ := Ctx.exists_of_mem_localPositions CAM.bk
    (fun l => by cases l; rfl) h q (hloc ▸ List.mem_singleton_self q)
  cases l with
  | remove y₀ e child => rw [hq]; rfl

theorem odrsuw_g_CAM : (odrsuw_g (ownerInfos K)).CAM := by
  intro I O _ S ι ag y T T' hT hT' h ε _ G q hlab hloc hy hc1
  refine Rf_odrsuw_g_le_Rf_odrsuw_g _ _ _ _ G _ _ fun H hH => ?_
  by_cases hyH : ag y ∈ H
  · exact odrsuw_CAM S ι ag y hT hT' h ε H q hlab hloc hyH hc1
  · show Rf_odrsuw ownerInfo (fun z : Option S.Y => z.elim (ag y) ag) H ε T' q ≤
      Rf_odrsuw ownerInfo ag H ε T (h.back CAM.bk q)
    rw [Rf_odrsuw_eq_zero_of_not_mem ownerInfo _ H ε q fun z hz => by
      rw [CAM.label_of_localPositions h q hloc, Option.some.injEq] at hz
      subst hz
      exact hyH]
    exact Rf_odrsuw_nonneg ownerInfo ag H ε _

theorem odrsuw_g_MBF (IM : InfoModels K) : (odrsuw_g IM).MBF := by
  intro I O _ S ag T hT ε _ G p hp
  obtain ⟨H, hH, hval⟩ := exists_Rf_odrsuw_g_eq (IM S O) ag ε T p
  obtain ⟨s, -, hmax⟩ := exists_lmax_eq (rho_odrsuw (IM S O) ag H ε T p) (Step.all_ne_nil_of_isGdec p hp)
  refine ⟨s.profile S.defaultProfile, .cons s (Path.followTo (s.profile S.defaultProfile) s.target),
    Path.followTo_isOutcome _ _, Step.follows_cons_profile ag G s _, ?_⟩
  show Rf_odrsuw_g (IM S O) ag G ε T p ≤ Rb_odrsuw_g (IM S O) ag G ε T _
  rw [hval]
  refine le_trans ?_ (Rb_odrsuw_le_Rb_odrsuw_g (IM S O) ag ε T hH _)
  by_cases hpH : p.subtree.isGdec ag H = true
  · unfold Rf_odrsuw stepMax
    rw [hmax]
    unfold rho_odrsuw
    obtain ⟨τ, hτ⟩ := exists_pmax_eq fun τ => rmax T fun r => riskZ_odrsuw (IM S O) ag H ε T τ r p s
    obtain ⟨r, hr⟩ := exists_rmax_eq fun r => riskZ_odrsuw (IM S O) ag H ε T τ r p s
    rw [hτ, hr]
    unfold Rb_odrsuw
    refine le_trans ?_ (le_pmax _ τ)
    refine le_trans ?_ (le_rmax _ r)
    exact le_pathSum_of_mem ag H _ (fun q s _ => riskZ_odrsuw_nonneg (IM S O) ag H ε τ r q s) _
      (Path.mem_prefixes_append_cons p s _) hpH
  · rw [Rf_odrsuw_eq_zero_of_not_mem (IM S O) ag H ε p fun y hy hyH => hpH ?_]
    · exact Rb_odrsuw_nonneg (IM S O) ag H ε _
    · obtain ⟨y', child, hpy, -⟩ := (GTree.isGdec_eq_true_iff ag G _).mp hp
      rw [hpy] at hy
      simp only [GTree.label?, Option.some.injEq] at hy
      subst hy
      rw [hpy]
      simpa [GTree.isGdec] using hyH

theorem odrsuw_g_NRV : (odrsuw_g (ownerInfos K)).NRV := by
  intro I O _ S ag T hT ε _ hnu hε q hq
  obtain ⟨G, hG, hpos⟩ := odrsuw_NRV S ag T hT ε hnu hε q hq
  exact ⟨G, hG, hpos.trans_le (Rb_odrsuw_le_Rb_odrsuw_g ownerInfo ag ε T (subset_refl G) q)⟩

/-! ### The example axioms (single agents, where variants 6 and 7 agree) -/

open Examples in
theorem odrsuw_g_NWT : (odrsuw_g (ownerInfos ℚ)).NWT := by
  show Rf_odrsuw_g ownerInfo Shoot.ag {()} Shoot.ε Shoot.T Shoot.v2 = 1
  rw [Rf_odrsuw_g_singleton]; exact Shoot.Rf_odrsuw_v2
open Examples in
theorem odrsuw_g_NUT : (odrsuw_g (ownerInfos ℚ)).NUT := by
  show Rf_odrsuw_g ownerInfo Shoot.ag {()} Shoot.ε Shoot.T Shoot.v1 = 1
  rw [Rf_odrsuw_g_singleton]; exact Shoot.Rf_odrsuw_v1
open Examples in
theorem odrsuw_g_UFR : (odrsuw_g (ownerInfos ℚ)).UFR := by
  show Rb_odrsuw_g ownerInfo Shoot.ag {()} Shoot.ε Shoot.T Shoot.v6 = 1
  rw [Rb_odrsuw_g_singleton]; exact Shoot.Rb_odrsuw_v6
open Examples in
theorem odrsuw_g_CFR : (odrsuw_g (ownerInfos ℚ)).CFR := by
  show Rb_odrsuw_g ownerInfo Shoot.ag {()} Shoot.ε Shoot.T Shoot.v4 = 1
  rw [Rb_odrsuw_g_singleton]; exact Shoot.Rb_odrsuw_v4
open Examples in
theorem odrsuw_g_NFT : (odrsuw_g (ownerInfos ℚ)).NFT := by
  show Rf_odrsuw_g ownerInfo Throw.ag {1} Throw.ε Throw.T Throw.v1 = 1
  rw [Rf_odrsuw_g_singleton]; exact Throw.Rf_odrsuw_v1
open Examples in
theorem odrsuw_g_NUD : (odrsuw_g (ownerInfos ℚ)).NUD := by
  show Rf_odrsuw_g ownerInfo Throw.ag {1} Throw.ε Throw.T Throw.v2 = 1
  rw [Rf_odrsuw_g_singleton]; exact Throw.Rf_odrsuw_v2
open Examples in
theorem odrsuw_g_MFR : (odrsuw_g (ownerInfos ℚ)).MFR := by
  show Rb_odrsuw_g ownerInfo Throw.ag {1} Throw.ε Throw.T Throw.v6 = 1
  rw [Rb_odrsuw_g_singleton]; exact Throw.Rb_odrsuw_v6
open Examples in
theorem odrsuw_g_Norm : (odrsuw_g (ownerInfos ℚ)).Norm := by
  refine ⟨?_, ?_, ?_⟩
  · show Rf_odrsuw_g ownerInfo MinProb.ag {()} MinProb.ε (MinProb.T 0 1) (MinProb.v1 0 1) = 1
    rw [Rf_odrsuw_g_singleton]; exact MinProb.norm_Rf_odrsuw
  · show Rb_odrsuw_g ownerInfo MinProb.ag {()} MinProb.ε (MinProb.T 0 1) (MinProb.v5 0 1) = 1
    rw [Rb_odrsuw_g_singleton]; exact MinProb.norm_Rb_odrsuw
  · show Rb_odrsuw_g ownerInfo MinProb.ag {()} MinProb.ε (MinProb.T 0 1) (MinProb.v2 0 1) = 0
    rw [Rb_odrsuw_g_singleton]; exact MinProb.norm_Rb_odrsuw'

-- the (OPR) and (MAR) values of variant 6 persist (single agents)
open Examples in
theorem MinProb.Rf_odrsuw_g_quarter :
    Rf_odrsuw_g ownerInfo MinProb.ag MinProb.G MinProb.ε (MinProb.T (1/4) (3/4)) (MinProb.v1 _ _) = 1/2 := by
  show Rf_odrsuw_g ownerInfo MinProb.ag {()} _ _ _ = 1/2
  rw [Rf_odrsuw_g_singleton]; exact MinProb.Rf_odrsuw_quarter
open Examples in
theorem MinProb.Rb_odrsuw_g_quarter :
    Rb_odrsuw_g ownerInfo MinProb.ag MinProb.G MinProb.ε (MinProb.T (1/4) (3/4)) (MinProb.v5 _ _) = 1/2 := by
  show Rb_odrsuw_g ownerInfo MinProb.ag {()} _ _ _ = 1/2
  rw [Rb_odrsuw_g_singleton]; exact MinProb.Rb_odrsuw_quarter
open Examples in
theorem Multiple.Rb_odrsuw_g_v5 :
    Rb_odrsuw_g ownerInfo Multiple.ag Multiple.G Multiple.ε (Multiple.T (1/2)) (Multiple.v5 _) = 3/2 := by
  show Rb_odrsuw_g ownerInfo Multiple.ag {()} _ _ _ = 3/2
  rw [Rb_odrsuw_g_singleton]; exact Multiple.Rb_odrsuw_v5
open Examples in
theorem Multiple.Rb_odrsuw_g_v6 :
    Rb_odrsuw_g ownerInfo Multiple.ag Multiple.G Multiple.ε (Multiple.T (1/2)) (Multiple.v6 _) = 1/2 := by
  show Rb_odrsuw_g ownerInfo Multiple.ag {()} _ _ _ = 1/2
  rw [Rb_odrsuw_g_singleton]; exact Multiple.Rb_odrsuw_v6

/-- variant 7 fails (NUR), as variants 3, 5 and 6 do -/
theorem odrsuw_g_not_NUR : ¬ (odrsuw_g (ownerInfos ℚ)).NUR := by
  intro h
  obtain ⟨σ, hσ⟩ := h Examples.Climate.Sg Examples.Climate.ag Examples.Climate.T Examples.Climate.wf
    Examples.Climate.ε Examples.Climate.G
  refine climate_no_avoiding (fun q => Rb_odrsuw_g ownerInfo Examples.Climate.ag Examples.Climate.G
    Examples.Climate.ε Examples.Climate.T q) ?_ ?_ σ hσ
  · show Rb_odrsuw_g ownerInfo Examples.Climate.ag {()} _ _ _ = 1
    rw [Rb_odrsuw_g_singleton]; exact Examples.Climate.Rb_odrsuw_v10
  · show Rb_odrsuw_g ownerInfo Examples.Climate.ag {()} _ _ _ = 1
    rw [Rb_odrsuw_g_singleton]; exact Examples.Climate.Rb_odrsuw_v11

/-- in the (GSM) counterexample, the pair is now held responsible for the risk `i` took -/
theorem GSMfail_Rb_odrsuw_g_ij : 1 ≤ (Rb_odrsuw_g (K := ℚ)) ownerInfo Examples.GSMfail.ag Examples.GSMfail.Gij
    Examples.GSMfail.ε Examples.GSMfail.T Examples.GSMfail.o1 :=
  Examples.GSMfail.Rb_odrsuw_i.symm.le.trans
    (Rb_odrsuw_le_Rb_odrsuw_g ownerInfo _ _ _ Examples.GSMfail.Gi_subset _)

end Responsibility

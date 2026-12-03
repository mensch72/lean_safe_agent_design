import Responsibility.Results.Variant_odrsuw
import Responsibility.Results.Variant_odqsuw

set_option linter.unusedSectionVars false

/-!
# Variant 6: the general proofs

(BIL), (MBF), (FIU) and (NRV) for variant 6.  The arguments are those for variant 5, with
the class maximum replaced by the maximum over the reachable class members, which may be an
empty list (its maximum is `0`); so the list lemmas are needed in a version without the
non-emptiness hypothesis.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Maxima over possibly empty lists -/

section lists
variable {α : Type} {K : Type*} [LinearOrder K] [Zero K] (f : α → K)

theorem lmax_nonneg' {l : List α} (h : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ lmax f l := by
  rcases eq_or_ne l [] with rfl | hl
  · exact le_rfl
  · exact lmax_nonneg f hl h

theorem lmax_le' {l : List α} {y : K} (hy : 0 ≤ y) (h : ∀ a ∈ l, f a ≤ y) : lmax f l ≤ y := by
  rcases eq_or_ne l [] with rfl | hl
  · exact hy
  · exact lmax_le f hl h

/-- maxima over lists with the same members agree -/
theorem lmax_congr_mem {l l' : List α} (h : ∀ a, a ∈ l ↔ a ∈ l') : lmax f l = lmax f l' := by
  rcases eq_or_ne l [] with rfl | hl
  · rcases eq_or_ne l' [] with rfl | hl'
    · rfl
    · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l' hl'
      exact absurd ((h a).2 ha) (by simp)
  · have hl' : l' ≠ [] := by
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l hl
      exact List.ne_nil_of_mem ((h a).1 ha)
    exact le_antisymm (lmax_le f hl fun a ha => le_lmax f ((h a).1 ha))
      (lmax_le f hl' fun a ha => le_lmax f ((h a).2 ha))

/-- the maximum over a list is the maximum over its image under a map onto another list,
if the function factors through the map -/
theorem lmax_eq_of_surj {β : Type} {g : β → K} {l : List α} {l' : List β} (m : β → α)
    (hf : ∀ b ∈ l', g b = f (m b)) (hm : ∀ b ∈ l', m b ∈ l) (hs : ∀ a ∈ l, ∃ b ∈ l', m b = a) :
    lmax g l' = lmax f l := by
  rcases eq_or_ne l' [] with rfl | hl'
  · rcases eq_or_ne l [] with rfl | hl
    · rfl
    · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l hl
      obtain ⟨b, hb, -⟩ := hs a ha
      simp at hb
  · have hl : l ≠ [] := by
      obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil l' hl'
      exact List.ne_nil_of_mem (hm b hb)
    apply le_antisymm
    · exact lmax_le g hl' fun b hb => (hf b hb).le.trans (le_lmax f (hm b hb))
    · refine lmax_le f hl fun a ha => ?_
      obtain ⟨b, hb, rfl⟩ := hs a ha
      exact (hf b hb).ge.trans (le_lmax g hb)

end lists

/-! ### Reachability -/

section reach
variable {I : Type} {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq I] (ag : OwnerMap S I) (G : Group I)

/-- without uncertainty nodes and with every agent in the group, every position is
reachable in every scenario -/
theorem Path.reachable_of_noUncertainty (hall : ∀ y, ag y ∈ G) (τ : Profile S) :
    ∀ {t : GTree S O K}, t.noUncertainty = true → (r : Res t) → (q : Path t) →
      Path.reachable ag G τ r q = true
  | _, _, _, .here => rfl
  | .decision y _, h, r, .cons (.dec a) q => by
      simp only [Path.reachable, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨Or.inl (hall y),
        Path.reachable_of_noUncertainty hall τ (GTree.noUncertainty_decision h a) (r a) q⟩
  | .ambiguity _ _, h, _, .cons (.amb _) _ => by simp [GTree.noUncertainty] at h
  | .chance _ _ _, h, _, .cons (.chn _) _ => by simp [GTree.noUncertainty] at h

/-- the reachability of a position only depends on the tree below the root once the first
step is fixed: a tail of a reachable position is reachable -/
theorem Path.reachable_cons_tail (τ : Profile S) {t : GTree S O K} (r : Res t) (s : Step t)
    (q : Path s.target) (h : Path.reachable ag G τ r (.cons s q) = true) :
    Path.reachable ag G τ (r.step s) q = true := by
  cases s with
  | dec a =>
    simp only [Path.reachable, Bool.and_eq_true] at h
    exact h.2
  | amb i =>
    obtain ⟨_, r⟩ := r
    simp only [Path.reachable, Bool.and_eq_true] at h
    exact h.2
  | chn i =>
    simp only [Path.reachable, Bool.and_eq_true] at h
    exact h.2

end reach

/-! ### General properties of variant 6 -/

section general
variable {I : Type} {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable [DecidableEq I] (IM : InfoModel I S O K) (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] {T : GTree S O K}

/-- the per-scenario risk of a decision step, as a function of its label and action -/
def riskZ_odrsuw_Dec (τ : Profile S) (r : Res T) (p : Path T) (y : S.Y) (a : S.Act y) : K :=
  lmax (fun q =>
      (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r q) -
        (pmin fun σ => likeAt ag G ε σ τ T r q))
    ((IM.cls T ag G p).filter fun q => Path.reachable ag G τ r q)

theorem riskZ_odrsuw_eq_dec (τ : Profile S) (r : Res T) (p : Path T) (s : Step p.subtree) {y : S.Y}
    {a : S.Act y} (hs : s.actAt = some ⟨y, a⟩) :
    riskZ_odrsuw IM ag G ε T τ r p s = riskZ_odrsuw_Dec IM ag G ε τ r p y a := by
  unfold riskZ_odrsuw
  rw [hs]
  rfl

theorem riskZ_odrsuw_eq_zero_of_actAt_none (τ : Profile S) (r : Res T) (p : Path T) (s : Step p.subtree)
    (hs : s.actAt = none) : riskZ_odrsuw IM ag G ε T τ r p s = 0 := by
  unfold riskZ_odrsuw
  rw [hs]

/-- the risk of a decision step, as a function of its label and action -/
def rho_odrsuw_Dec (p : Path T) (y : S.Y) (a : S.Act y) : K :=
  pmax fun τ => rmax T fun r => riskZ_odrsuw_Dec IM ag G ε τ r p y a

theorem rho_odrsuw_eq_dec (p : Path T) (s : Step p.subtree) {y : S.Y} {a : S.Act y}
    (hs : s.actAt = some ⟨y, a⟩) : rho_odrsuw IM ag G ε T p s = rho_odrsuw_Dec IM ag G ε p y a := by
  unfold rho_odrsuw rho_odrsuw_Dec
  exact pmax_congr fun τ => rmax_congr fun r => riskZ_odrsuw_eq_dec IM ag G ε τ r p s hs

/-- the per-scenario risk is nonnegative -/
theorem riskZ_odrsuw_nonneg (τ : Profile S) (r : Res T) (p : Path T) (s : Step p.subtree) :
    0 ≤ riskZ_odrsuw IM ag G ε T τ r p s := by
  unfold riskZ_odrsuw
  split
  · exact lmax_nonneg' _ fun q _ =>
      sub_nonneg.2 (le_pmin fun σ => pmin_le (fun σ => likeAt ag G ε σ τ T r q) _)
  · exact le_rfl

/-- a step with a single action carries no risk -/
theorem riskZ_odrsuw_eq_zero_of_single (τ : Profile S) (r : Res T) (p : Path T) (s : Step p.subtree)
    (h : ∀ (y : S.Y) (a : S.Act y), s.actAt = some ⟨y, a⟩ → ∀ b : S.Act y, b = a) :
    riskZ_odrsuw IM ag G ε T τ r p s = 0 := by
  unfold riskZ_odrsuw
  cases hs : s.actAt with
  | none => rfl
  | some ya =>
    obtain ⟨y, a⟩ := ya
    simp only
    have hz : ∀ q : Path T, (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r q) -
        (pmin fun σ => likeAt ag G ε σ τ T r q) = 0 := fun q => by
      rw [sub_eq_zero]
      exact pmin_congr fun σ => by rw [← h y a hs (σ y), Function.update_eq_self]
    exact le_antisymm (lmax_le' _ le_rfl fun q _ => (hz q).le) (lmax_nonneg' _ fun q _ => (hz q).ge)

/-- (BIL) for variant 6 -/
theorem Rb_odrsuw_eq_of_decPrefixes {p q : Path T} (h : p.decPrefixes = q.decPrefixes) :
    Rb_odrsuw IM ag G ε T p = Rb_odrsuw IM ag G ε T q := by
  unfold Rb_odrsuw
  exact pmax_congr fun τ => rmax_congr fun r => by
    rw [pathSum_eq_decPrefixes, pathSum_eq_decPrefixes, h]

/-- (MBF) for variant 6 -/
theorem Rf_odrsuw_le_Rb_odrsuw (p : Path T) (hp : p.subtree.isGdec ag G = true) :
    ∃ (σ : Profile S) (q : Path p.subtree), q.subtree.isOutcome = true ∧
      q.follows ag G σ = true ∧ Rf_odrsuw IM ag G ε T p ≤ Rb_odrsuw IM ag G ε T (p.append q) := by
  obtain ⟨s, -, hmax⟩ := exists_lmax_eq (rho_odrsuw IM ag G ε T p) (Step.all_ne_nil_of_isGdec p hp)
  refine ⟨s.profile S.defaultProfile, .cons s (Path.followTo (s.profile S.defaultProfile) s.target),
    Path.followTo_isOutcome _ _, Step.follows_cons_profile ag G s _, ?_⟩
  unfold Rf_odrsuw stepMax
  rw [hmax]
  unfold rho_odrsuw
  obtain ⟨τ, hτ⟩ := exists_pmax_eq fun τ => rmax T fun r => riskZ_odrsuw IM ag G ε T τ r p s
  obtain ⟨r, hr⟩ := exists_rmax_eq fun r => riskZ_odrsuw IM ag G ε T τ r p s
  rw [hτ, hr]
  unfold Rb_odrsuw
  refine le_trans ?_ (le_pmax _ τ)
  refine le_trans ?_ (le_rmax _ r)
  exact le_pathSum_of_mem ag G _ (fun q s _ => riskZ_odrsuw_nonneg IM ag G ε τ r q s) _
    (Path.mem_prefixes_append_cons p s _) hp

/-- forward responsibility of variant 6 as a maximum over the actions of the label -/
theorem Rf_odrsuw_eq_lmax (p : Path T) {y : S.Y} (hp : p.subtree.label? = some y) :
    Rf_odrsuw IM ag G ε T p = lmax (rho_odrsuw_Dec IM ag G ε p y) (S.act y).elems :=
  stepMax_eq_lmax_act _ (fun y a => rho_odrsuw_Dec IM ag G ε p y a) p hp fun s _ hs =>
    rho_odrsuw_eq_dec IM ag G ε p s hs

/-- under the paper's information model, the reachable class members of two positions with
the same label are the same -/
theorem riskZ_odrsuw_Dec_ownerInfo_congr {p q : Path T} {y : S.Y} (hp : p.subtree.label? = some y)
    (hq : q.subtree.label? = some y) (τ : Profile S) (r : Res T) (y' : S.Y) (a : S.Act y') :
    riskZ_odrsuw_Dec ownerInfo ag G ε τ r p y' a = riskZ_odrsuw_Dec ownerInfo ag G ε τ r q y' a := by
  unfold riskZ_odrsuw_Dec
  refine lmax_congr_mem _ fun x => ?_
  simp only [List.mem_filter]
  rw [ownerInfo_mem_cls ag G hp, ownerInfo_mem_cls ag G hq]

theorem rho_odrsuw_Dec_ownerInfo_congr {p q : Path T} {y : S.Y} (hp : p.subtree.label? = some y)
    (hq : q.subtree.label? = some y) (y' : S.Y) (a : S.Act y') :
    rho_odrsuw_Dec ownerInfo ag G ε p y' a = rho_odrsuw_Dec ownerInfo ag G ε q y' a := by
  unfold rho_odrsuw_Dec
  exact pmax_congr fun τ => rmax_congr fun r => riskZ_odrsuw_Dec_ownerInfo_congr ag G ε hp hq τ r y' a

/-- (FIU) for variant 6 under the paper's information model -/
theorem Rf_odrsuw_ownerInfo_congr {p q : Path T} {y : S.Y} (hp : p.subtree.label? = some y)
    (hq : q.subtree.label? = some y) : Rf_odrsuw ownerInfo ag G ε T p = Rf_odrsuw ownerInfo ag G ε T q := by
  rw [Rf_odrsuw_eq_lmax ownerInfo ag G ε p hp, Rf_odrsuw_eq_lmax ownerInfo ag G ε q hq]
  exact lmax_congr _ fun a _ => rho_odrsuw_Dec_ownerInfo_congr ag G ε hp hq y a

/-- (NRV): without uncertainty and with the full group, the per-scenario risk of variant 6
dominates the caused increase in guaranteed likelihood -/
theorem dgamma_le_riskZ_odrsuw (hT : T.WF) (hnu : T.noUncertainty = true)
    (hall : ∀ y, ag y ∈ G) (τ : Profile S) (r : Res T) (q : Path T) (s : Step q.subtree)
    (hs : s.isDec = true) : dgamma ag G ε T q s ≤ riskZ_odrsuw ownerInfo ag G ε T τ r q s := by
  cases h : s.actAt with
  | none => exact absurd ((Step.actAt_eq_none_iff s).1 h) (by simp [hs])
  | some ya =>
    obtain ⟨y, a⟩ := ya
    rw [riskZ_odrsuw_eq_dec ownerInfo ag G ε τ r q s h]
    unfold riskZ_odrsuw_Dec
    calc dgamma ag G ε T q s
        = (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r q) -
            (pmin fun σ => likeAt ag G ε σ τ T r q) := by
          rw [pmin_update_eq_gammaT ag G ε hT hnu hall _ _ q s h, pmin_eq_gammaT ag G ε hnu hall]
          rfl
      _ ≤ _ := by
          have hmem : q ∈ ((ownerInfo : InfoModel I S O K).cls T ag G q).filter
              (fun q => Path.reachable ag G τ r q) :=
            List.mem_filter.2 ⟨(ownerInfo : InfoModel I S O K).self_mem T ag G q,
              Path.reachable_of_noUncertainty ag G hall τ hnu r q⟩
          exact le_lmax _ hmem

theorem Rb_lbods_le_Rb_odrsuw (hT : T.WF) (hnu : T.noUncertainty = true)
    (hall : ∀ y, ag y ∈ G) (q : Path T) : Rb_lbods ag G ε T q ≤ Rb_odrsuw ownerInfo ag G ε T q := by
  unfold Rb_odrsuw
  refine le_trans ?_ (le_pmax_rmax (fun τ r => pathSum ag G T (riskZ_odrsuw ownerInfo ag G ε T τ r) q)
    S.defaultProfile (Res.default T))
  unfold Rb_lbods pathSum
  refine List.sum_le_sum fun x _ => ?_
  split_ifs with hx
  · exact dgamma_le_riskZ_odrsuw ag G ε hT hnu hall _ _ x.1 x.2 (Step.isDec_of_isGdec hx x.2)
  · exact le_rfl

end general

theorem odrsuw_FIU : (odrsuw (ownerInfos K)).FIU := fun _ ag _ _ ε _ i _ _ _ hp hq _ =>
  Rf_odrsuw_ownerInfo_congr ag {i} ε hp hq

theorem odrsuw_BIL (IM : InfoModels K) : (odrsuw IM).BIL := fun _ ag _ _ ε _ G _ _ _ _ hpq =>
  Rb_odrsuw_eq_of_decPrefixes (IM _ _) ag G ε hpq

theorem odrsuw_MBF (IM : InfoModels K) : (odrsuw IM).MBF := fun _ ag _ _ ε _ G p hp =>
  Rf_odrsuw_le_Rb_odrsuw (IM _ _) ag G ε p hp

theorem odrsuw_NRV : (odrsuw (ownerInfos K)).NRV := by
  intro I O _ S ag T hT ε _ hnu hε q hq
  refine ⟨allAgents ag S, allAgents_nonempty ag ε hnu hε q hq, ?_⟩
  show 0 < Rb_odrsuw ownerInfo ag (allAgents ag S) ε T q
  calc (0 : K) < 1 := by norm_num
    _ = Rb_lbods ag (allAgents ag S) ε T q := (Rb_lbods_allAgents ag ε hT hnu hε q hq).symm
    _ ≤ Rb_odrsuw ownerInfo ag (allAgents ag S) ε T q :=
        Rb_lbods_le_Rb_odrsuw ag _ ε hT hnu (mem_allAgents ag) q

end Responsibility

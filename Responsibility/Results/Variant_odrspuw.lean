import Responsibility.Results.SubselfBase
import Responsibility.Results.PCont_odrsuw

/-!
# Variant 6h: coherent group histories; its sub-self closure, variant 10h

Variant 6 sums, over the group's decisions on the path, the per-scenario risk of each
decision, maximised over the members of its information set that are reachable under the
scenario.  The scenario fixes the others' strategies and the ambiguity resolution, but not the
group's own earlier choices.  So in Fig. 1(b), where both agents threw, the pair `{i, j}` is
charged for `j`'s throw (risk `1`, in the actual history) *and* for `i`'s throw at the node
where `j` did not throw (risk `1`, through the maximum over `i`'s information set): two
incompatible histories of the pair's own behaviour, together `2` (`Rb_odrsuw_v6_ij`), although each
thrower alone is charged `1`.

Variant 6h makes the group's own history part of the scenario.  A scenario now also fixes a
profile `π` of the group; a decision on the path counts only if its action is the one of `π`,
and the maximum over its information set runs over the members that are reachable under the
scenario and that `π` leads to (`Path.follows`).  The maximum over `π` is taken outside the
path sum, together with those over the others and the ambiguity:

  `R_b^{6h}(v_o) = max_{τ, r, π} Σ_{v ∈ H(v_o) ∩ V_G, π(v) = C_v(v_o)} max_{q ∼ v reachable, q follows π} (ω_a(q) − ω(q))`.

Forward responsibility is variant 6's.  Variant 6h never exceeds variant 6
(`odrspuw_le_odrsuw`), keeps the paradigmatic values (individuals are not affected), and charges the
pair in Fig. 1(b) `1` (`Throw.Rb_odrspuw_v6_ij`).  Restricting the information set to the members
with the group's *actual* earlier choices (the information model `groupRecall`) charges the
pair `1` as well but fails (GSM) (`odrsuw_groupRecall_not_GSM`): when `j`'s actual choice made
`i`'s action harmless, `i` alone is charged for the risk `i` could not rule out, the pair is
not; variant 6h keeps that risk through the history in which `j` chose otherwise.

Variant 10h is the sub-self closure of variant 6h (`Results/SubselfBase.lean`): the greatest
value of variant 6h on the orbit.  It has (OwnOnly), (GSM), (IGC), (IND), (IAT), (IST), (PAM),
(CAM), is invariant under renaming (`odrspuw_h_IsoInv`: (OCon), (Relabel), (ULI)), lies above
variant 6h, below variant 10 (`odrspuw_h_le_odrsuw_h`), and is the least function above variant 6h with
these axioms (`odrspuw_h_isLeast`).

Operator strings (README): backward `odrspuw` (the new letter `p`: maximum over the group's own
past, i.e. its histories), forward `odruwa` as for variant 6; the closure is `odrspuw.h`.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

section defs
variable {I : Type} {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable [DecidableEq I] (IM : InfoModel I S O K) (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] (T : GTree S O K)

/-- the per-scenario risk of variant 6h: the scenario `(τ, r)` together with a history `π` of
the group; a decision counts only if its action is `π`'s, and the class maximum runs over the
members reachable under `(τ, r)` that `π` leads to -/
def riskZ_odrspuw (τ : Profile S) (r : Res T) (π : Profile S) (p : Path T) (s : Step p.subtree) : K :=
  match s.actAt with
  | some ⟨y, a⟩ =>
      if a = π y then
        lmax (fun q =>
          (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r q) -
            (pmin fun σ => likeAt ag G ε σ τ T r q))
          ((IM.cls T ag G p).filter fun q => Path.reachable ag G τ r q && q.follows ag G π)
      else 0
  | none => 0

/-- variant 6h, backward: the largest, over the scenarios and the group's histories, path sum
of the per-scenario risks -/
def Rb_odrspuw (p : Path T) : K :=
  pmax fun τ => rmax T fun r => pmax fun π => pathSum ag G T (riskZ_odrspuw IM ag G ε T τ r π) p

end defs

/-- variant 6h, relative to an information model; forward responsibility is variant 6's -/
def odrspuw {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (IM : InfoModels K) :
    RF K where
  Rb S ag T ε _ G p := Rb_odrspuw (IM S _) ag G ε T p
  Rf S ag T ε _ G p := Rf_odrsuw (IM S _) ag G ε T p

/-! ### Variant 6h lies below variant 6 -/

section general
variable {I : Type} {S : Sig} {O : Type}
variable [DecidableEq I] (IM : InfoModel I S O K) (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] {T : GTree S O K}

theorem shortfall_nonneg (y : S.Y) (a : S.Act y) (τ : Profile S) (r : Res T) (q : Path T) :
    0 ≤ (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r q) -
      (pmin fun σ => likeAt ag G ε σ τ T r q) :=
  sub_nonneg.2 (le_pmin fun σ => pmin_le (fun σ' => likeAt ag G ε σ' τ T r q) (Function.update σ y a))

theorem riskZ_odrspuw_le_riskZ_odrsuw (τ : Profile S) (r : Res T) (π : Profile S) (p : Path T)
    (s : Step p.subtree) : riskZ_odrspuw IM ag G ε T τ r π p s ≤ riskZ_odrsuw IM ag G ε T τ r p s := by
  unfold riskZ_odrspuw riskZ_odrsuw
  cases hs : s.actAt with
  | none => exact le_rfl
  | some ya =>
    obtain ⟨y, a⟩ := ya
    simp only
    split_ifs
    · refine lmax_le' _ (lmax_nonneg' _ fun q _ => shortfall_nonneg ag G ε y a τ r q) fun q hq => ?_
      refine le_lmax _ ?_
      simp only [List.mem_filter, Bool.and_eq_true] at hq ⊢
      exact ⟨hq.1, hq.2.1⟩
    · exact lmax_nonneg' _ fun q _ => shortfall_nonneg ag G ε y a τ r q

theorem pathSum_mono_delta {Δ Δ' : (q : Path T) → Step q.subtree → K}
    (h : ∀ (q : Path T) (s : Step q.subtree), Δ q s ≤ Δ' q s) (p : Path T) :
    pathSum ag G T Δ p ≤ pathSum ag G T Δ' p := by
  unfold pathSum
  refine List.sum_le_sum fun x _ => ?_
  split_ifs
  · exact h _ _
  · exact le_rfl

theorem Rb_odrspuw_le_Rb_odrsuw (p : Path T) : Rb_odrspuw IM ag G ε T p ≤ Rb_odrsuw IM ag G ε T p := by
  unfold Rb_odrspuw Rb_odrsuw
  exact pmax_mono fun τ => rmax_mono fun r => pmax_le fun π =>
    pathSum_mono_delta ag G (fun q s => riskZ_odrspuw_le_riskZ_odrsuw IM ag G ε τ r π q s) p

/-- a step with a single action carries no risk -/
theorem riskZ_odrspuw_eq_zero_of_single (τ : Profile S) (r : Res T) (π : Profile S) (p : Path T)
    (s : Step p.subtree)
    (h : ∀ (y : S.Y) (a : S.Act y), s.actAt = some ⟨y, a⟩ → ∀ b : S.Act y, b = a) :
    riskZ_odrspuw IM ag G ε T τ r π p s = 0 := by
  unfold riskZ_odrspuw
  cases hs : s.actAt with
  | none => rfl
  | some ya =>
    obtain ⟨y, a⟩ := ya
    simp only
    split_ifs
    · have hz : ∀ q : Path T, (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r q) -
          (pmin fun σ => likeAt ag G ε σ τ T r q) = 0 := fun q => by
        rw [sub_eq_zero]
        exact pmin_congr fun σ => by rw [← h y a hs (σ y), Function.update_eq_self]
      exact le_antisymm (lmax_le' _ le_rfl fun q _ => (hz q).le)
        (lmax_nonneg' _ fun q _ => (hz q).ge)
    · rfl

end general

theorem odrspuw_le_odrsuw (c : Config K) : c.val (odrspuw (ownerInfos K)) ≤ c.val (odrsuw (ownerInfos K)) := by
  rcases c with ⟨S, ag, T, ε, G, p, b⟩
  cases b
  · exact Rb_odrspuw_le_Rb_odrsuw ownerInfo ag G ε p
  · exact le_rfl

/-! ### Values on a grid, so the closure exists -/

section values
variable {I : Type} {S : Sig} {O : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I)
  (ε : Event O) [DecidablePred ε] {T : GTree S O ℚ} {K D : ℕ} {M : ℚ}

theorem riskZ_odrspuw_bounds (hM1 : 1 ≤ M) (hK : T.CD K) (hD : T.PD D) (hM : T.MB M)
    (τ : Profile S) (r : Res T) (π : Profile S) (q : Path T) (s : Step q.subtree) :
    OnGrid (D ^ K) (riskZ_odrspuw ownerInfo ag G ε T τ r π q s) ∧
      |riskZ_odrspuw ownerInfo ag G ε T τ r π q s| ≤ 2 * M ^ K := by
  have h2 : (0 : ℚ) ≤ 2 * M ^ K := by have := pow_nonneg (show (0 : ℚ) ≤ M by linarith) K; linarith
  unfold riskZ_odrspuw
  split
  · split_ifs
    · refine lmax_prop _ (fun x => OnGrid (D ^ K) x ∧ |x| ≤ 2 * M ^ K)
        ⟨OnGrid.zero _, by simpa using h2⟩ fun x _ => ?_
      refine pmin_prop _ (fun u => ∀ v : ℚ, OnGrid (D ^ K) v ∧ |v| ≤ M ^ K →
          OnGrid (D ^ K) (u - v) ∧ |u - v| ≤ 2 * M ^ K) (fun σ v hv => ?_) _
        (pmin_prop _ (fun v => OnGrid (D ^ K) v ∧ |v| ≤ M ^ K)
          fun σ => likeAt_bounds ag G ε hM1 hK hD hM σ τ r x)
      obtain ⟨hu1, hu2⟩ := likeAt_bounds ag G ε hM1 hK hD hM (Function.update σ _ _) τ r x
      refine ⟨hu1.sub hv.1, ?_⟩
      calc |likeAt ag G ε (Function.update σ _ _) τ T r x - v|
          ≤ |likeAt ag G ε (Function.update σ _ _) τ T r x| + |v| := abs_sub _ _
        _ ≤ M ^ K + M ^ K := add_le_add hu2 hv.2
        _ = 2 * M ^ K := by ring
    · exact ⟨OnGrid.zero _, by simpa using h2⟩
  · exact ⟨OnGrid.zero _, by simpa using h2⟩

theorem Rb_odrspuw_bounds (hM1 : 1 ≤ M) (hK : T.CD K) (hD : T.PD D) (hM : T.MB M) (p : Path T) :
    OnGrid (D ^ K) (Rb_odrspuw ownerInfo ag G ε T p) ∧
      |Rb_odrspuw ownerInfo ag G ε T p| ≤ T.psi * (2 * M ^ K) := by
  have h2 : (0 : ℚ) ≤ 2 * M ^ K := by have := pow_nonneg (show (0 : ℚ) ≤ M by linarith) K; linarith
  unfold Rb_odrspuw
  refine pmax_prop _ (fun x => OnGrid (D ^ K) x ∧ |x| ≤ T.psi * (2 * M ^ K))
    fun τ => rmax_prop _ (fun x => OnGrid (D ^ K) x ∧ |x| ≤ T.psi * (2 * M ^ K)) fun r =>
      pmax_prop _ (fun x => OnGrid (D ^ K) x ∧ |x| ≤ T.psi * (2 * M ^ K)) fun π => ?_
  exact pathSum_bounds ag G (D ^ K) (2 * M ^ K) h2 _
    (fun q s => riskZ_odrspuw_bounds ag G ε hM1 hK hD hM τ r π q s)
    (fun q s h => riskZ_odrspuw_eq_zero_of_single ownerInfo ag G ε τ r π q s (Step.single_of_length s h)) p

end values

/-- variant 6h's values lie on the grid of the tree's bounds -/
theorem odrspuw_gridBounded : GridBounded (odrspuw (ownerInfos ℚ)) := by
  intro c K D M hM1 hK hD hM
  have h2 : (0 : ℚ) ≤ 2 * M ^ K := by have := pow_nonneg (show (0 : ℚ) ≤ M by linarith) K; linarith
  rcases c with ⟨S, ag, T, ε, G, p, b⟩
  cases b
  · obtain ⟨h1, h3⟩ := Rb_odrspuw_bounds ag G ε hM1 hK hD hM p
    exact ⟨h1, h3.trans (mul_le_mul_of_nonneg_right (by simp) h2)⟩
  · obtain ⟨h1, h3⟩ := Rf_odrsuw_bounds ag G ε hM1 hK hD hM p
    refine ⟨h1, h3.trans ?_⟩
    have : (1 : ℚ) ≤ (T.psi : ℚ) + 1 := by have := Nat.cast_nonneg (α := ℚ) T.psi; linarith
    nlinarith

theorem hasMax_odrspuw_Q : HasMaxOf (odrspuw (ownerInfos ℚ)) := odrspuw_gridBounded.hasMaxOf

/-! ### Values in the finite value sets, over every ordered field -/

section fvalues
variable {I : Type} {S : Sig} {O : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I)
  (ε : Event O) [DecidablePred ε] {T : GTree S O K} {Kn N : ℕ} {V : Set K}

theorem riskZ_odrspuw_fin (hK : T.CD Kn) (hF : T.FB V N) (τ : Profile S) (r : Res T) (π : Profile S)
    (q : Path T) (s : Step q.subtree) : riskZ_odrspuw ownerInfo ag G ε T τ r π q s ∈ riskSet V N Kn := by
  unfold riskZ_odrspuw
  split
  · split_ifs
    · refine lmax_prop _ (· ∈ riskSet V N Kn) (Set.mem_insert _ _) fun x _ => ?_
      refine pmin_prop _ (fun u => ∀ v : K, v ∈ likeSet V N Kn → u - v ∈ riskSet V N Kn)
        (fun σ v hv => ?_) _ (pmin_prop _ (· ∈ likeSet V N Kn) fun σ => likeAt_fin ag G ε hK hF σ τ r x)
      exact Set.mem_insert_of_mem _
        ⟨_, likeAt_fin ag G ε hK hF (Function.update σ _ _) τ r x, v, hv, rfl⟩
    · exact Set.mem_insert _ _
  · exact Set.mem_insert _ _

theorem Rb_odrspuw_fin (hK : T.CD Kn) (hF : T.FB V N) (p : Path T) :
    Rb_odrspuw ownerInfo ag G ε T p ∈ sumSet (riskSet V N Kn) T.psi := by
  unfold Rb_odrspuw
  refine pmax_prop _ (· ∈ sumSet (riskSet V N Kn) T.psi) fun τ =>
    rmax_prop _ (· ∈ sumSet (riskSet V N Kn) T.psi) fun r =>
      pmax_prop _ (· ∈ sumSet (riskSet V N Kn) T.psi) fun π => ?_
  exact pathSum_fin ag G _ (Set.mem_insert _ _) _ (fun q s => riskZ_odrspuw_fin ag G ε hK hF τ r π q s)
    (fun q s h => riskZ_odrspuw_eq_zero_of_single ownerInfo ag G ε τ r π q s (Step.single_of_length s h)) p

end fvalues

/-- variant 6h's values lie in the finite value sets of the tree's bounds -/
theorem odrspuw_finBounded : FinBounded (odrspuw (ownerInfos K)) := by
  intro c Kn N V hK hF
  rcases c with ⟨S, ag, T, ε, G, p, b⟩
  cases b
  · exact Or.inr (Rb_odrspuw_fin ag G ε hK hF p)
  · exact Or.inl (Rf_odrsuw_fin ag G ε hK hF p)

theorem hasMax_odrspuw : HasMaxOf (odrspuw (ownerInfos K)) := odrspuw_finBounded.hasMaxOf

/-! ### Axioms that carry over from variant 6 -/

section transfer
variable {I : Type} {S : Sig} {O : Type}
variable [DecidableEq I] (IM : InfoModel I S O K) (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] {T : GTree S O K}

theorem riskZ_odrspuw_nonneg (τ : Profile S) (r : Res T) (π : Profile S) (p : Path T)
    (s : Step p.subtree) : 0 ≤ riskZ_odrspuw IM ag G ε T τ r π p s := by
  unfold riskZ_odrspuw
  cases hs : s.actAt with
  | none => exact le_rfl
  | some ya =>
    obtain ⟨y, a⟩ := ya
    simp only
    split_ifs
    · exact lmax_nonneg' _ fun q _ => shortfall_nonneg ag G ε y a τ r q
    · exact le_rfl

theorem Rb_odrspuw_nonneg (p : Path T) : 0 ≤ Rb_odrspuw IM ag G ε T p := by
  unfold Rb_odrspuw
  refine le_trans ?_ (le_pmax _ S.defaultProfile)
  refine le_trans ?_ (le_rmax _ (Res.default T))
  refine le_trans ?_ (le_pmax _ S.defaultProfile)
  exact pathSum_nonneg ag G _ (fun q s _ => riskZ_odrspuw_nonneg IM ag G ε _ _ _ q s) p

/-- the path sums only depend on the decisions along the path -/
theorem Rb_odrspuw_eq_of_decPrefixes {p q : Path T} (h : p.decPrefixes = q.decPrefixes) :
    Rb_odrspuw IM ag G ε T p = Rb_odrspuw IM ag G ε T q := by
  unfold Rb_odrspuw
  exact pmax_congr fun τ => rmax_congr fun r => pmax_congr fun π => by
    rw [pathSum_eq_decPrefixes, pathSum_eq_decPrefixes, h]

end transfer

section own
variable {I I' : Type} {S : Sig} {O : Type} [DecidableEq I] [DecidableEq I']
  {ag : OwnerMap S I} {ag' : OwnerMap S I'} {G : Group I} {G' : Group I'}
  (h : ∀ y, ag y ∈ G ↔ ag' y ∈ G') (ε : Event O) [DecidablePred ε] {T : GTree S O K}
include h

theorem riskZ_odrspuw_congr_own (τ : Profile S) (r : Res T) (π : Profile S) (p : Path T)
    (s : Step p.subtree) :
    riskZ_odrspuw ownerInfo ag G ε T τ r π p s = riskZ_odrspuw ownerInfo ag' G' ε T τ r π p s := by
  unfold riskZ_odrspuw
  cases hs : s.actAt with
  | none => rfl
  | some ya =>
    obtain ⟨y, a⟩ := ya
    simp only
    split_ifs
    · have hcls : (ownerInfo : InfoModel I S O K).cls T ag G p =
          (ownerInfo : InfoModel I' S O K).cls T ag' G' p := rfl
      rw [hcls, List.filter_congr fun q _ => by
        rw [Path.reachable_congr_own h τ r q, Path.follows_congr ag ag' G G' h π q]]
      exact lmax_congr _ fun q _ => by
        rw [pmin_congr fun σ => likeAt_congr_own h ε _ τ T r q,
          pmin_congr fun σ => likeAt_congr_own h ε σ τ T r q]
    · rfl

theorem Rb_odrspuw_congr_own (p : Path T) :
    Rb_odrspuw ownerInfo ag G ε T p = Rb_odrspuw ownerInfo ag' G' ε T p := by
  unfold Rb_odrspuw
  exact pmax_congr fun τ => rmax_congr fun r => pmax_congr fun π =>
    (pathSum_congr_own ag G h _ p).trans
      (pathSum_congr ag' G' (fun q s _ => riskZ_odrspuw_congr_own h ε τ r π q s) p)

end own

/-- (OwnOnly): only membership in the group matters -/
theorem odrspuw_ownOnly : (odrspuw (ownerInfos K)).OwnOnly := by
  intro I I' O _ _ S ag ag' T ε _ G G' h p
  exact ⟨Rb_odrspuw_congr_own h ε p, Rf_odrsuw_congr_own h ε p⟩

theorem odrspuw_IGC : (odrspuw (ownerInfos K)).IGC := by
  intro I O _ S ag T _ ε _ G i i' hi hi' p
  exact ⟨(Rb_odrspuw_congr_own (own_iff_merge ag G hi hi') ε p).symm,
    (Rf_odrsuw_congr_own (own_iff_merge ag G hi hi') ε p).symm⟩

theorem odrspuw_BIL (IM : (InfoModels K)) : (odrspuw IM).BIL := fun _ ag _ _ ε _ G _ _ _ _ hpq =>
  Rb_odrspuw_eq_of_decPrefixes _ ag G ε hpq

/-- (NSR): zero values of variant 6 are zero values of variant 6h -/
theorem odrspuw_NSR : (odrspuw (ownerInfos K)).NSR := by
  intro I O _ S ag T hT ε _ G hlab σ hsafe q hq hf
  have h0 : Rb_odrsuw ownerInfo ag G ε T q = 0 := odrsuw_NSR S ag T hT ε G hlab σ hsafe q hq hf
  show Rb_odrspuw ownerInfo ag G ε T q = 0
  exact le_antisymm ((Rb_odrspuw_le_Rb_odrsuw ownerInfo ag G ε q).trans h0.le) (Rb_odrspuw_nonneg ownerInfo ag G ε q)

theorem odrspuw_Anon : (odrspuw (ownerInfos K)).Anon := by
  intro I I' O _ _ S ag T _ ε _ G f hf p
  exact ⟨(Rb_odrspuw_congr_own (own_iff_image ag G f hf) ε p).symm,
    (Rf_odrsuw_congr_own (own_iff_image ag G f hf) ε p).symm⟩

/-! Forward responsibility is variant 6's, so the forward axioms carry over unchanged. -/

theorem odrspuw_FIU : (odrspuw (ownerInfos K)).FIU := odrsuw_FIU
theorem odrspuw_AMF : (odrspuw (ownerInfos K)).AMF := odrsuw_AMF
theorem odrspuw_CAM : (odrspuw (ownerInfos K)).CAM := odrsuw_CAM

open Examples.ZeroProb in
/-- variant 6h violates (PContJ), through its forward responsibility, which is variant 6's -/
theorem odrspuw_not_PContJ : ¬ (odrspuw (ownerInfos ℚ)).PContJ := by
  intro h
  obtain ⟨η, hη, hη'⟩ := h Sg ag (Tp 0) (wf_Tp 0 le_rfl zero_le_one) ε G (pu2 0) (1 / 2)
    (by norm_num)
  set p : ℚ := min (η / 2) (1 / 2) with hp
  have hp0 : 0 < p := lt_min (by linarith) (by norm_num)
  have hp1 : p ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hd : (shape p).dist < η :=
    (dist_shape p hp0.le).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have h2 : |(odrsuw (ownerInfos ℚ)).Rf Sg ag (Tp p) ε G ((shape p).transport (pu2 0)) -
      (odrsuw (ownerInfos ℚ)).Rf Sg ag (Tp 0) ε G (pu2 0)| < 1 / 2 :=
    (hη' (Tp p) (shape p) (wf_Tp p hp0.le hp1) hd).2
  rw [transport_shape, Rf_zero, sub_zero] at h2
  have h3 := one_le_Rf p hp0
  rw [abs_of_nonneg (by linarith)] at h2
  linarith

/-! ### Variant 10h -/

/-- variant 10h, the sub-self closure of variant 6h -/
noncomputable def odrspuw_h (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : RF K := RF.subself (odrspuw (ownerInfos K))

/-- variant 10h satisfies (OwnOnly), (GSM), (IGC), (IND), (IAT), (IST), (PAM) and (CAM) -/
theorem odrspuw_h_axioms :
    (odrspuw_h K).OwnOnly ∧ (odrspuw_h K).GSM ∧ (odrspuw_h K).IGC ∧ (odrspuw_h K).IND ∧ (odrspuw_h K).IAT ∧ (odrspuw_h K).IST ∧ (odrspuw_h K).PAM ∧
      (odrspuw_h K).CAM :=
  ⟨RF.subself_OwnOnly hasMax_odrspuw, RF.subself_GSM hasMax_odrspuw, RF.subself_IGC hasMax_odrspuw,
    RF.subself_IND hasMax_odrspuw, RF.subself_IAT hasMax_odrspuw, RF.subself_IST hasMax_odrspuw,
    RF.subself_PAM hasMax_odrspuw, RF.subself_CAM hasMax_odrspuw⟩

theorem odrspuw_below_odrspuw_h (c : Config K) : c.val (odrspuw (ownerInfos K)) ≤ c.val (odrspuw_h K) :=
  RF.le_subself hasMax_odrspuw c

/-- variant 10h is the least function above variant 6h (on well-formed trees) with (OwnOnly),
(GSM), (IGC), (IND), (IAT), (IST), (PAM), (CAM) and invariance under renaming (`RF.IsoInv`) and
re-indexing (`RF.Reindex`) -/
theorem odrspuw_h_isLeast (R : RF K) (hO : R.OwnOnly) (hG : R.GSM) (hI : R.IGC) (hN : R.IND)
    (hA : R.IAT) (hS : R.IST) (hP : R.PAM) (hC : R.CAM) (hR : R.IsoInv) (hX : R.Reindex)
    (hle : ∀ c : Config K, c.T.WF → c.val (odrspuw (ownerInfos K)) ≤ c.val R)
    (c : Config K) (hc : c.T.WF) : c.val (odrspuw_h K) ≤ c.val R :=
  RF.subself_least hasMax_odrspuw R hO hG hI hN hA hS hP hC hR hX hle c hc

/-- variant 10h never exceeds variant 10 (on well-formed trees) -/
theorem odrspuw_h_le_odrsuw_h (c : Config K) (hc : c.T.WF) : c.val (odrspuw_h K) ≤ c.val (odrsuw_h K) :=
  RF.subself_mono hasMax_odrspuw hasMax (fun c _ => odrspuw_le_odrsuw c) c hc

/-- variant 10h is invariant under renamings: (OCon), (Relabel) (the paper's (ACon)), (ULI) -/
theorem odrspuw_h_IsoInv : (odrspuw_h K).IsoInv := RF.subself_IsoInv hasMax_odrspuw
/-- **variant 10h is invariant under re-indexing**: an equality move of the orbit -/
theorem odrspuw_h_Reindex : (odrspuw_h K).Reindex := RF.subself_Reindex hasMax_odrspuw
theorem odrspuw_h_OCon : (odrspuw_h K).OCon := odrspuw_h_IsoInv.OCon
theorem odrspuw_h_Relabel : (odrspuw_h K).Relabel := odrspuw_h_IsoInv.Relabel
theorem odrspuw_h_ULI : (odrspuw_h K).ULI := odrspuw_h_IsoInv.ULI

/-- orbit steps keep the kind of value (forward or backward) -/
theorem EqStep.fwd_eq {c c' : Config K} (h : EqStep c c') : c'.fwd = c.fwd := by
  cases h <;> rfl

theorem OrbitStep.fwd_eq {c c' : Config K} (h : OrbitStep c c') : c'.fwd = c.fwd := by
  cases h with
  | eq h => exact h.fwd_eq
  | eq' h => exact h.fwd_eq.symm
  | _ => rfl

theorem Deriv.fwd_eq {c c' : Config K} (h : Deriv c c') : c'.fwd = c.fwd := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact hs.fwd_eq.trans ih

theorem val_odrspuw_of_fwd {c : Config K} (hc : c.fwd = true) :
    c.val (odrspuw (ownerInfos K)) = c.val (odrsuw (ownerInfos K)) := by
  rcases c with ⟨S, ag, T, ε, G, p, b⟩
  cases b
  · exact absurd hc Bool.false_ne_true
  · rfl

/-- forward responsibility of variant 10h is variant 10's -/
theorem odrspuw_h_Rf_eq {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) :
    (odrspuw_h K).Rf S ag T ε G p = (odrsuw_h K).Rf S ag T ε G p := by
  have h : orbitOf (odrspuw (ownerInfos K)) (Config.mk S ag T ε G p true) =
      orbitOf (odrsuw (ownerInfos K)) (Config.mk S ag T ε G p true) := by
    ext x
    constructor
    · rintro ⟨c', hd, rfl⟩
      exact ⟨c', hd, val_odrspuw_of_fwd hd.fwd_eq⟩
    · rintro ⟨c', hd, rfl⟩
      exact ⟨c', hd, (val_odrspuw_of_fwd hd.fwd_eq).symm⟩
  show orbitMaxOf _ _ = orbitMaxOf _ _
  unfold orbitMaxOf
  rw [h]

/-! ### Examples -/

namespace Examples

namespace Throw

/-- both threw: the pair is charged `1` (variant 6: `2`, `Rb_odrsuw_v6_ij`) -/
theorem Rb_odrspuw_v6_ij : Rb_odrspuw ownerInfo ag Gij ε T v6 = 1 := by decide +kernel
/-- each thrower alone: `1`, as for variant 6 ((MFR) for `i`) -/
theorem Rb_odrspuw_v6_i : Rb_odrspuw ownerInfo ag Gi ε T v6 = 1 := by decide +kernel
theorem Rb_odrspuw_v6_j : Rb_odrspuw ownerInfo ag Gj ε T v6 = 1 := by decide +kernel

/-- the same moves with the window breaking only when both throw ("two keys"), at the outcome
where `j` did not throw and `i` did -/
def ε2 (o : Fin 7) : Prop := o = 6
instance : DecidablePred ε2 := fun o => inferInstanceAs (Decidable (o = 6))

/-- `i` threw not knowing that `j` had not: `1` for `i` -/
theorem Rb_odrspuw_v4_i : Rb_odrspuw ownerInfo ag Gi ε2 T v4 = 1 := by decide +kernel
/-- and `1` for the pair, through the history in which `j` threw -/
theorem Rb_odrspuw_v4_ij : Rb_odrspuw ownerInfo ag Gij ε2 T v4 = 1 := by decide +kernel
/-- restricting `i`'s information set to the pair's actual history drops that risk -/
theorem Rb_odrsuw_recall_v4_i : Rb_odrsuw groupRecall ag Gi ε2 T v4 = 1 := by decide +kernel
theorem Rb_odrsuw_recall_v4_ij : Rb_odrsuw groupRecall ag Gij ε2 T v4 = 0 := by decide +kernel
/-- … and also charges the pair in Fig. 1(b) only `1` -/
theorem Rb_odrsuw_recall_v6_ij : Rb_odrsuw groupRecall ag Gij ε T v6 = 1 := by decide +kernel

end Throw

namespace Shoot
theorem Rb_odrspuw_v4 : Rb_odrspuw ownerInfo ag G ε T v4 = 1 := by decide +kernel
theorem Rb_odrspuw_v6 : Rb_odrspuw ownerInfo ag G ε T v6 = 1 := by decide +kernel
end Shoot

namespace MinProb
theorem norm_Rb_odrspuw : Rb_odrspuw ownerInfo ag G ε (T 0 1) (v5 0 1) = 1 := by decide +kernel
theorem norm_Rb_odrspuw' : Rb_odrspuw ownerInfo ag G ε (T 0 1) (v2 0 1) = 0 := by decide +kernel
end MinProb

namespace Multiple
theorem Rb_odrspuw_v5 : Rb_odrspuw ownerInfo ag G ε (T (1/2)) (v5 _) = 3/2 := by decide +kernel
theorem Rb_odrspuw_v6 : Rb_odrspuw ownerInfo ag G ε (T (1/2)) (v6 _) = 1/2 := by decide +kernel
end Multiple

namespace GSMfail
theorem Rb_odrspuw_i : (Rb_odrspuw (K := ℚ)) ownerInfo ag Gi ε T (o1 (K := ℚ)) = 1 := by decide +kernel
theorem Rb_odrspuw_ij : (Rb_odrspuw (K := ℚ)) ownerInfo ag Gij ε T (o1 (K := ℚ)) = 0 := by decide +kernel
end GSMfail

namespace Climate
theorem Rb_odrspuw_v10 : (Rb_odrspuw (K := ℚ)) ownerInfo ag G ε T v10 = 1 := by decide +kernel
theorem Rb_odrspuw_v11 : (Rb_odrspuw (K := ℚ)) ownerInfo ag G ε T v11 = 1 := by decide +kernel
end Climate

end Examples

/-! ### The axiom table of variant 6h, as far as it is decided by examples -/

open Examples in
theorem odrspuw_NWT : (odrspuw (ownerInfos ℚ)).NWT := Shoot.Rf_odrsuw_v2
open Examples in
theorem odrspuw_NUT : (odrspuw (ownerInfos ℚ)).NUT := Shoot.Rf_odrsuw_v1
open Examples in
theorem odrspuw_UFR : (odrspuw (ownerInfos ℚ)).UFR := Shoot.Rb_odrspuw_v6
open Examples in
theorem odrspuw_CFR : (odrspuw (ownerInfos ℚ)).CFR := Shoot.Rb_odrspuw_v4
open Examples in
theorem odrspuw_NFT : (odrspuw (ownerInfos ℚ)).NFT := Throw.Rf_odrsuw_v1
open Examples in
theorem odrspuw_NUD : (odrspuw (ownerInfos ℚ)).NUD := Throw.Rf_odrsuw_v2
open Examples in
theorem odrspuw_MFR : (odrspuw (ownerInfos ℚ)).MFR := Throw.Rb_odrspuw_v6_i
open Examples in
theorem odrspuw_Norm : (odrspuw (ownerInfos ℚ)).Norm :=
  ⟨MinProb.norm_Rf_odrsuw, MinProb.norm_Rb_odrspuw, MinProb.norm_Rb_odrspuw'⟩

/-- variant 6h fails (GSM), as variant 6 does (variant 10h repairs it) -/
theorem odrspuw_not_GSM : ¬ (odrspuw (ownerInfos ℚ)).GSM := by
  intro h
  have := (h Examples.GSMfail.Sg Examples.GSMfail.ag Examples.GSMfail.T Examples.GSMfail.wf
    Examples.GSMfail.ε Examples.GSMfail.Gi Examples.GSMfail.Gij Examples.GSMfail.Gi_subset
    Examples.GSMfail.o1).1
  have h1 : (1 : ℚ) ≤ 0 := by
    simpa [odrspuw, ownerInfos, Examples.GSMfail.Rb_odrspuw_i, Examples.GSMfail.Rb_odrspuw_ij] using this
  norm_num at h1

/-- variant 6h fails (NUR), as variant 6 does -/
theorem odrspuw_not_NUR : ¬ (odrspuw (ownerInfos ℚ)).NUR := by
  intro h
  obtain ⟨σ, hσ⟩ := h Examples.Climate.Sg Examples.Climate.ag Examples.Climate.T Examples.Climate.wf
    Examples.Climate.ε Examples.Climate.G
  exact climate_no_avoiding (fun q => Rb_odrspuw ownerInfo Examples.Climate.ag Examples.Climate.G
    Examples.Climate.ε Examples.Climate.T q) Examples.Climate.Rb_odrspuw_v10 Examples.Climate.Rb_odrspuw_v11 σ hσ

/-- restricting information sets to the group's actual history (the information model
`groupRecall`) fails (GSM): the pair is charged less than `i` alone -/
theorem odrsuw_groupRecall_not_GSM : ¬ (odrsuw (groupRecalls ℚ)).GSM := by
  intro h
  have hsub : Examples.Throw.Gi ⊆ Examples.Throw.Gij := by decide
  have := (h Examples.Throw.Sg Examples.Throw.ag Examples.Throw.T Examples.Throw.wf
    Examples.Throw.ε2 Examples.Throw.Gi Examples.Throw.Gij hsub Examples.Throw.v4).1
  have h1 : (1 : ℚ) ≤ 0 := by
    simpa [odrsuw, groupRecalls, Examples.Throw.Rb_odrsuw_recall_v4_i, Examples.Throw.Rb_odrsuw_recall_v4_ij]
      using this
  norm_num at h1

end Responsibility

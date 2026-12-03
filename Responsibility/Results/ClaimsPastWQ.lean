import Responsibility.Results.PastWeighted

/-!
# The likelihood-weighted measure on the (AMF) example for every `p` (`paper_v2/CLAIMS.md`
§2.1 item 9, the PContJ paragraph of `paper_v2/snippets/sec2_desiderata.md`)

`Examples.PastW.amfT p`: an unknown fact `w` (ambiguity) with possibilities `A` (node `q1`,
both actions harmless) and `B` (chance: with probability `p` node `q2`, where action `x` is
harmful, else safe); `q1`, `q2` form one information set.  `amfT' p` has `A` removed.

* `Rf_eodksuw_amf_q2`: eodksuw's forward responsibility at `q2` is `p`, for every `p ∈ (0, 1]`
  (membership `p` of the possibility `B`, shortfall `1`);
* `Rf_eodksuw_amf_q2'`: after removing `A` it is `1` (membership `1`);
* `Rf_eodksuw_t_amf_q2`, `Rf_eodksuw_t_amf_q2'`: the same for eodksuw.t (one label).

So removing the first possibility raises the value from `p` to `1` for every `p ∈ (0, 1)`
(before only at `p = 1/4`, `amf_Rf_eodksuw_q2`, `amf_Rf_eodksuw_q2'`).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace Examples.PastW

/-! ### The fuzzy maximum of a doubled pair -/

theorem fuzzyMax_pair (x : K × K) (hx : 0 ≤ x.2) : fuzzyMax [x, x] = x.1 * x.2 := by
  unfold fuzzyMax
  have : [x, x].insertionSort fstLe = [x, x] := by
    simp [List.insertionSort, List.orderedInsert, fstLe]
  rw [this]
  simp only [fzFold, sndMax, List.foldr_cons, List.foldr_nil]
  rw [max_eq_left hx, sub_self, max_self, sub_zero, max_eq_right hx]
  ring

theorem allProfiles_len : Sg1.allProfiles.length = 2 := by decide

theorem map_const_pair (f : Profile Sg1 → K × K) (x : K × K) (h : ∀ σ, f σ = x) :
    Sg1.allProfiles.map f = [x, x] := by
  rw [List.map_congr_left (fun σ _ => h σ), List.map_const', allProfiles_len]
  rfl

/-! ### Cells -/

theorem cls_q2 (p : K) :
    ((ownerInfo : InfoModel (Fin 1) Sg1 Bool K).cls (amfT p) ag1 G1 (pq2 p)).dedup = [pq1 p, pq2 p] :=
  rfl

theorem cellE_none (p : K) (τ h : Profile Sg1) (rs : (j : (Ix.opt (.fin 0)).T) → Res (amfChild p j)) :
    cellE ownerInfo ag1 G1 (amfT p) τ h (none, rs) (pq2 p) = [pq1 p] := by
  unfold cellE
  rw [cls_q2]
  have e1 : Path.reachP (t := amfT p) (combine ag1 G1 h τ) (none, rs) (pq1 p) = true := rfl
  have e2 : Path.reachP (t := amfT p) (combine ag1 G1 h τ) (none, rs) (pq2 p) = false := rfl
  rw [List.filter_cons, List.filter_cons, List.filter_nil, e1, e2]
  rfl

theorem cellE_some (p : K) (hp : 0 < p) (τ h : Profile Sg1)
    (rs : (j : (Ix.opt (.fin 0)).T) → Res (amfChild p j)) (k : Fin 1) :
    cellE ownerInfo ag1 G1 (amfT p) τ h (some k, rs) (pq2 p) = [pq2 p] := by
  unfold cellE
  rw [cls_q2]
  have hk : k = 0 := Subsingleton.elim _ _
  subst hk
  have e1 : Path.reachP (t := amfT p) (combine ag1 G1 h τ) (some 0, rs) (pq1 p) = false := rfl
  have e2 : Path.reachP (t := amfT p) (combine ag1 G1 h τ) (some 0, rs) (pq2 p) = true := by
    show (decide ((some 0 : Option (Fin 1)) = some 0) && (decide (0 < (![p, 1 - p] : Fin 2 → K) 0) &&
      true)) = true
    simp [hp]
  rw [List.filter_cons, List.filter_cons, List.filter_nil, e1, e2]
  rfl

theorem cellMass_none (p : K) (τ h : Profile Sg1) (rs : (j : (Ix.opt (.fin 0)).T) → Res (amfChild p j)) :
    cellMass ownerInfo ag1 G1 (amfT p) τ h (none, rs) (pq2 p) = 1 := by
  unfold cellMass; rw [cellE_none]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; rfl

theorem cellMass_some (p : K) (hp : 0 < p) (τ h : Profile Sg1)
    (rs : (j : (Ix.opt (.fin 0)).T) → Res (amfChild p j)) (k : Fin 1) :
    cellMass ownerInfo ag1 G1 (amfT p) τ h (some k, rs) (pq2 p) = p := by
  unfold cellMass; rw [cellE_some p hp]
  show (![p, 1 - p] : Fin 2 → K) 0 * 1 + 0 = p
  simp

theorem zStar_q2 (p : K) (hp : 0 < p) (hp1 : p ≤ 1) : zStar ownerInfo ag1 G1 (amfT p) (pq2 p) = 1 := by
  refine le_antisymm (pmax_le fun τ => rmax_le fun r => pmax_le fun h => ?_) ?_
  · obtain ⟨i, rs⟩ := r
    cases i with
    | none => rw [cellMass_none]
    | some k => rw [cellMass_some p hp]; exact hp1
  · refine le_trans ?_ (le_pmax _ Sg1.defaultProfile)
    refine le_trans ?_ (le_rmax (T := amfT p) _ (none, fun j => Res.default _))
    refine le_trans ?_ (le_pmax _ Sg1.defaultProfile)
    rw [cellMass_none]

/-! ### Likelihoods and shortfalls -/

theorem like_dec1 (σ τ : Profile Sg1) (child : Sg1.Act 0 → GTree Sg1 Bool K)
    (r : Res (.decision (0 : Sg1.Y) child)) (b : Sg1.Act 0)
    (hb : (if ag1 0 ∈ G1 then σ 0 else τ 0) = b) :
    like ag1 G1 ε σ τ (.decision 0 child) r = like ag1 G1 ε σ τ (child b) (r b) := by
  subst hb
  rfl

theorem like_q2 (σ τ : Profile Sg1) (rr : Res (q2 (K := K))) :
    like ag1 G1 ε σ τ q2 rr = if σ 0 = 0 then 1 else 0 := by
  refine (like_dec1 σ τ _ rr (σ 0) (if_pos (by decide))).trans ?_
  generalize σ 0 = b
  fin_cases b <;> rfl

theorem like_q1 (σ τ : Profile Sg1) (rr : Res (q1 (K := K))) : like ag1 G1 ε σ τ q1 rr = 0 := by
  refine (like_dec1 σ τ _ rr (σ 0) (if_pos (by decide))).trans ?_
  generalize σ 0 = b
  fin_cases b <;> rfl

theorem pmin_upd (a : Sg1.Act 0) :
    (pmin fun σ : Profile Sg1 => if Function.update σ 0 a 0 = 0 then (1 : K) else 0) =
      if a = 0 then 1 else 0 := by
  simp only [Function.update_self]
  exact le_antisymm (pmin_le _ Sg1.defaultProfile) (le_pmin fun _ => le_rfl)

theorem pmin_q2 : (pmin fun σ : Profile Sg1 => if σ 0 = 0 then (1 : K) else 0) = 0 := by
  refine le_antisymm ((pmin_le _ fun _ => 1).trans (le_of_eq ?_)) (le_pmin fun σ => ?_)
  · rfl
  · split_ifs <;> norm_num

theorem shortW_none (p : K) (τ h : Profile Sg1) (rs : (j : (Ix.opt (.fin 0)).T) → Res (amfChild p j))
    (a : Sg1.Act 0) : shortW ownerInfo ag1 G1 ε (amfT p) τ h (none, rs) (pq2 p) 0 a = 0 := by
  unfold shortW
  simp only [cellLike_singleton ownerInfo ag1 G1 ε (cellE_none p τ h rs)]
  have e : ∀ σ, likeAt ag1 G1 ε σ τ (amfT p) (none, rs) (pq1 p) = 0 := fun σ => like_q1 σ τ _
  simp only [e, sub_self]

theorem shortW_some (p : K) (hp : 0 < p) (τ h : Profile Sg1)
    (rs : (j : (Ix.opt (.fin 0)).T) → Res (amfChild p j)) (k : Fin 1) (a : Sg1.Act 0) :
    shortW ownerInfo ag1 G1 ε (amfT p) τ h (some k, rs) (pq2 p) 0 a = if a = 0 then 1 else 0 := by
  unfold shortW
  simp only [cellLike_singleton ownerInfo ag1 G1 ε (cellE_some p hp τ h rs k)]
  have e : ∀ σ, likeAt ag1 G1 ε σ τ (amfT p) (some k, rs) (pq2 p) = if σ 0 = 0 then 1 else 0 :=
    fun σ => like_q2 σ τ _
  simp only [e, pmin_upd, pmin_q2, sub_zero]

/-! ### The value `p` at `q2` -/

theorem risk_q2 (p : K) (hp : 0 < p) (hp1 : p ≤ 1) (τ : Profile Sg1) (i : Option (Fin 1))
    (rs : (j : (Ix.opt (.fin 0)).T) → Res (amfChild p j)) (a : Sg1.Act 0) :
    riskZ_eodksuw_Dec ownerInfo ag1 G1 ε (amfT p) τ (i, rs) (pq2 p) 0 a ≤ (if a = 0 then p else 0) ∧
      (i = some 0 → riskZ_eodksuw_Dec ownerInfo ag1 G1 ε (amfT p) τ (i, rs) (pq2 p) 0 a =
        if a = 0 then p else 0) := by
  unfold riskZ_eodksuw_Dec
  cases i with
  | none =>
    rw [map_const_pair _ (1, 0) fun h => by
      simp only [membW, zStar_q2 p hp hp1, div_one]
      rw [cellMass_none, shortW_none]]
    rw [fuzzyMax_pair _ le_rfl]
    refine ⟨?_, fun h => absurd h (by simp)⟩
    split_ifs <;> simp [hp.le]
  | some k =>
    rw [map_const_pair _ (p, if a = 0 then 1 else 0) fun h => by
      simp only [membW, zStar_q2 p hp hp1, div_one]
      rw [cellMass_some p hp, shortW_some p hp]]
    rw [fuzzyMax_pair _ (by dsimp only; split_ifs <;> norm_num)]
    have : p * (if a = 0 then (1 : K) else 0) = if a = 0 then p else 0 := by
      split_ifs <;> ring
    exact ⟨this.le, fun _ => this⟩

theorem rho_q2 (p : K) (hp : 0 < p) (hp1 : p ≤ 1) (a : Sg1.Act 0) :
    rho_eodksuw_Dec ownerInfo ag1 G1 ε (pq2 p) 0 a = if a = 0 then p else 0 := by
  refine le_antisymm (pmax_le fun τ => rmax_le fun r => ?_) ?_
  · obtain ⟨i, rs⟩ := r
    exact (risk_q2 p hp hp1 τ i rs a).1
  refine le_trans ?_ (le_pmax _ Sg1.defaultProfile)
  refine le_trans (le_of_eq ?_) (le_rmax (T := amfT p) _ (some 0, fun j => Res.default _))
  exact ((risk_q2 p hp hp1 _ (some 0) (fun j => Res.default _) a).2 rfl).symm

/-- **eodksuw at `q2`: `p`**, for every `p ∈ (0, 1]` -/
theorem Rf_eodksuw_amf_q2 (p : K) (hp : 0 < p) (hp1 : p ≤ 1) :
    Rf_eodksuw ownerInfo ag1 G1 ε (amfT p) (pq2 p) = p := by
  rw [Rf_eodksuw_eq_lmax ownerInfo ag1 G1 ε (pq2 p) (rfl : (pq2 p).subtree.label? = some 0)]
  refine le_antisymm (lmax_le _ (Ix.elems_ne_nil _) fun a _ => ?_) ?_
  · rw [rho_q2 p hp hp1]; split_ifs <;> linarith
  · refine le_trans (le_of_eq ?_) (le_lmax _ (Ix.mem_elems _ (0 : Sg1.Act 0)))
    rw [rho_q2 p hp hp1, if_pos rfl]

/-! ### The value `1` after removing `A` -/

theorem cls_q2' (p : K) :
    ((ownerInfo : InfoModel (Fin 1) Sg1 Bool K).cls (amfT' p) ag1 G1 (pq2' p)).dedup = [pq2' p] :=
  rfl

theorem cellE' (p : K) (hp : 0 < p) (τ h : Profile Sg1) (k : Fin 1)
    (rs : (j : Fin 1) → Res (amfChild p (some j))) :
    cellE ownerInfo ag1 G1 (amfT' p) τ h (k, rs) (pq2' p) = [pq2' p] := by
  unfold cellE
  rw [cls_q2']
  have hk : k = 0 := Subsingleton.elim _ _
  subst hk
  have e2 : Path.reachP (t := amfT' p) (combine ag1 G1 h τ) (0, rs) (pq2' p) = true := by
    show (decide ((0 : Fin 1) = 0) && (decide (0 < (![p, 1 - p] : Fin 2 → K) 0) && true)) = true
    simp [hp]
  rw [List.filter_cons, List.filter_nil, e2]
  rfl

theorem cellMass' (p : K) (hp : 0 < p) (τ h : Profile Sg1) (k : Fin 1)
    (rs : (j : Fin 1) → Res (amfChild p (some j))) :
    cellMass ownerInfo ag1 G1 (amfT' p) τ h (k, rs) (pq2' p) = p := by
  unfold cellMass; rw [cellE' p hp]
  show (![p, 1 - p] : Fin 2 → K) 0 * 1 + 0 = p
  simp

theorem zStar_q2' (p : K) (hp : 0 < p) : zStar ownerInfo ag1 G1 (amfT' p) (pq2' p) = p := by
  refine le_antisymm (pmax_le fun τ => rmax_le fun r => pmax_le fun h => ?_) ?_
  · obtain ⟨k, rs⟩ := r
    rw [cellMass' p hp]
  · refine le_trans ?_ (le_pmax _ Sg1.defaultProfile)
    refine le_trans ?_ (le_rmax (T := amfT' p) _ (0, fun j => Res.default _))
    refine le_trans ?_ (le_pmax _ Sg1.defaultProfile)
    rw [cellMass' p hp]

theorem shortW' (p : K) (hp : 0 < p) (τ h : Profile Sg1) (k : Fin 1)
    (rs : (j : Fin 1) → Res (amfChild p (some j))) (a : Sg1.Act 0) :
    shortW ownerInfo ag1 G1 ε (amfT' p) τ h (k, rs) (pq2' p) 0 a = if a = 0 then 1 else 0 := by
  unfold shortW
  simp only [cellLike_singleton ownerInfo ag1 G1 ε (cellE' p hp τ h k rs)]
  have e : ∀ σ, likeAt ag1 G1 ε σ τ (amfT' p) (k, rs) (pq2' p) = if σ 0 = 0 then 1 else 0 :=
    fun σ => like_q2 σ τ _
  simp only [e, pmin_upd, pmin_q2, sub_zero]

theorem risk_q2' (p : K) (hp : 0 < p) (τ : Profile Sg1) (k : Fin 1)
    (rs : (j : Fin 1) → Res (amfChild p (some j))) (a : Sg1.Act 0) :
    riskZ_eodksuw_Dec ownerInfo ag1 G1 ε (amfT' p) τ (k, rs) (pq2' p) 0 a = if a = 0 then 1 else 0 := by
  unfold riskZ_eodksuw_Dec
  rw [map_const_pair _ (1, if a = 0 then 1 else 0) fun h => by
    simp only [membW, zStar_q2' p hp]
    rw [cellMass' p hp, shortW' p hp, div_self hp.ne']]
  rw [fuzzyMax_pair _ (by dsimp only; split_ifs <;> norm_num), one_mul]

theorem rho_q2' (p : K) (hp : 0 < p) (a : Sg1.Act 0) :
    rho_eodksuw_Dec ownerInfo ag1 G1 ε (pq2' p) 0 a = if a = 0 then 1 else 0 := by
  refine le_antisymm (pmax_le fun τ => rmax_le fun r => ?_) ?_
  · obtain ⟨k, rs⟩ := r
    exact (risk_q2' p hp τ k rs a).le
  refine le_trans ?_ (le_pmax _ Sg1.defaultProfile)
  refine le_trans (le_of_eq ?_) (le_rmax (T := amfT' p) _ (0, fun j => Res.default _))
  exact (risk_q2' p hp _ 0 (fun j => Res.default _) a).symm

/-- **eodksuw after removing the possibility `A`: `1`**, for every `p ∈ (0, 1]` -/
theorem Rf_eodksuw_amf_q2' (p : K) (hp : 0 < p) :
    Rf_eodksuw ownerInfo ag1 G1 ε (amfT' p) (pq2' p) = 1 := by
  rw [Rf_eodksuw_eq_lmax ownerInfo ag1 G1 ε (pq2' p) (rfl : (pq2' p).subtree.label? = some 0)]
  refine le_antisymm (lmax_le _ (Ix.elems_ne_nil _) fun a _ => ?_) ?_
  · rw [rho_q2' p hp]; split_ifs <;> norm_num
  · refine le_trans (le_of_eq ?_) (le_lmax _ (Ix.mem_elems _ (0 : Sg1.Act 0)))
    rw [rho_q2' p hp, if_pos rfl]

theorem labels1 : (labelsOf ag1 G1).card ≤ 1 := by decide

/-- **(S8)** eodksuw: `p` at `q2`, and `1` once the first possibility is removed -/
theorem Rf_eodksuw_amf (p : K) (hp : 0 < p) (hp1 : p ≤ 1) :
    Rf_eodksuw ownerInfo ag1 G1 ε (amfT p) (pq2 p) = p ∧ Rf_eodksuw ownerInfo ag1 G1 ε (amfT' p) (pq2' p) = 1 :=
  ⟨Rf_eodksuw_amf_q2 p hp hp1, Rf_eodksuw_amf_q2' p hp⟩

/-- **(S8)** the same for eodksuw.t -/
theorem Rf_eodksuw_t_amf (p : K) (hp : 0 < p) (hp1 : p ≤ 1) :
    (eodksuw_t K).Rf Sg1 ag1 (amfT p) ε G1 (pq2 p) = p ∧ (eodksuw_t K).Rf Sg1 ag1 (amfT' p) ε G1 (pq2' p) = 1 :=
  ⟨(RF.atomClosure_Rf_card _ eodksuw_ownOnly (eodksuw_tame _) ag1 _ ε labels1 _).trans
      (Rf_eodksuw_amf_q2 p hp hp1),
    (RF.atomClosure_Rf_card _ eodksuw_ownOnly (eodksuw_tame _) ag1 _ ε labels1 _).trans
      (Rf_eodksuw_amf_q2' p hp)⟩

end Examples.PastW

end Responsibility

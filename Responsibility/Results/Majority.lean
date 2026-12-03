import Responsibility.Results.Voting
import Responsibility.Results.AddLabel
import Responsibility.Results.NRV

/-!
# Two-option majority voting for all `N`: the corrected row of Table 2

General theorems for the Fig. 6 model `Voting.majority2 N m` (any `N`, `m`, not only odd
`N`): the closed forms checked for small `N` in `Voting.lean`.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace Voting

variable (N m : ℕ)

theorem ind_of_true {P : Prop} [Decidable P] (h : P) : (ind P : K) = 1 := if_pos h
theorem ind_of_false {P : Prop} [Decidable P] (h : ¬ P) : (ind P : K) = 0 := if_neg h

/-- the decision node after `v` votes of the others, as an explicit path -/
abbrev dnode (v : Fin (N - m + 1)) : Path (majority2 (K := K) N m) := .cons (.amb v) .here

theorem dnode_subtree (v : Fin (N - m + 1)) :
    ((dnode (K := K)) N m v).subtree =
      .decision () fun u : Fin (m + 1) => .outcome (decide (2 * (u.val + v.val) > N)) := rfl

theorem gammaT_outcome_bad (b : Bool) :
    gammaT (S := VSig m) vag {()} bad (.outcome b : GTree (VSig m) Bool K) = ind (b = true) := by
  rw [gammaT_outcome]; rfl

theorem gammaT_dnode (v : Fin (N - m + 1)) :
    gammaT vag {()} bad ((dnode (K := K)) N m v).subtree = ind (2 * v.val > N) := by
  apply le_antisymm
  · have h := gammaT_decision_le vag {()} bad (((wf (K := K)) N m).subtree ((dnode (K := K)) N m v)) (0 : Fin (m + 1))
    refine h.trans ?_
    show gammaT vag {()} bad (.outcome (decide (2 * ((0 : Fin (m + 1)).val + v.val) > N))) ≤ _
    rw [gammaT_outcome_bad]
    unfold ind
    split_ifs <;> simp_all
  · unfold gammaT
    refine le_pmin fun σ => le_pmin fun τ => le_rmin fun r => ?_
    show ind (2 * v.val > N) ≤ like vag {()} bad σ τ (.decision () fun u : Fin (m + 1) =>
      .outcome (decide (2 * (u.val + v.val) > N))) r
    simp only [like]
    generalize (if vag () ∈ ({()} : Finset Unit) then σ () else τ ()) = a
    by_cases hv : 2 * v.val > N
    · rw [ind_of_true hv]
      have : 2 * (a.val + v.val) > N := by omega
      simp [bad, this]
    · rw [ind_of_false hv]
      split_ifs <;> norm_num

theorem certain_dnode (v : Fin (N - m + 1)) :
    ((dnode (K := K)) N m v).subtree.certain bad = decide (2 * v.val > N) := by
  show ((List.finRange (m + 1)).all fun u : Fin (m + 1) =>
    decide (bad (decide (2 * (u.val + v.val) > N)))) = decide (2 * v.val > N)
  rw [Bool.eq_iff_iff, List.all_eq_true]
  simp only [decide_eq_true_eq, bad]
  constructor
  · intro h
    have := h 0 (List.mem_finRange 0)
    simpa using this
  · intro h u _
    omega

theorem Rb_lbods_formula (v : Fin (N - m + 1)) (u : Fin (m + 1)) :
    Rb_lbods vag {()} bad ((majority2 (K := K)) N m) ((opos (K := K)) N m v u) =
      ind (2 * v.val ≤ N ∧ N < 2 * (u.val + v.val)) := by
  unfold Rb_lbods pathSum
  simp only [opos, Path.prefixes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have h0 : (Path.here : Path (majority2 (K := K) N m)).subtree.isGdec vag {()} = false := rfl
  have h1 : ((dnode (K := K)) N m v).subtree.isGdec vag {()} = true := rfl
  rw [h0, h1]
  simp only [Bool.false_eq_true, ite_false, ite_true, zero_add, add_zero]
  unfold dgamma dgammaT
  rw [gammaT_dnode]
  show gammaT vag {()} bad (.outcome (decide (2 * (u.val + v.val) > N))) - _ = _
  rw [gammaT_outcome_bad]
  unfold ind
  split_ifs <;> simp_all <;> omega

theorem Rb_clbodm_formula (v : Fin (N - m + 1)) (u : Fin (m + 1)) :
    Rb_clbodm vag {()} bad ((majority2 (K := K)) N m) ((opos (K := K)) N m v u) =
      ind (2 * v.val ≤ N ∧ N < 2 * (u.val + v.val)) := by
  unfold Rb_clbodm
  simp only [opos, Path.prefixes, List.map_cons, List.map_nil, List.any_cons, List.any_nil]
  have h0 : (Path.here : Path (majority2 (K := K) N m)).subtree.isGdec vag {()} = false := rfl
  have h1 : ((dnode (K := K)) N m v).subtree.isGdec vag {()} = true := rfl
  rw [h0, h1, certain_dnode]
  simp only [Bool.false_and, Bool.false_or, Bool.true_and, Bool.or_false, Step.target,
    GTree.certain, bad]
  unfold ind
  split_ifs <;> simp_all <;> omega

theorem Rf_lbods_formula (v : Fin (N - m + 1)) :
    Rf_lbods vag {()} bad ((majority2 (K := K)) N m) ((dnode (K := K)) N m v) = ind (2 * v.val ≤ N ∧ N < 2 * (m + v.val)) := by
  unfold Rf_lbods
  rw [stepMax_eq_lmax_act' _ ((dnode (K := K)) N m v)
    (fun u : Fin (m + 1) =>
      gammaT (S := VSig m) vag {()} bad (.outcome (decide (2 * (u.val + v.val) > N))) -
        gammaT vag {()} bad ((dnode (K := K)) N m v).subtree) rfl]
  · rw [lmax_eq_iff _ (Ix.elems_ne_nil ((VSig m).act ()))]
    refine ⟨fun u _ => ?_, Fin.last m, Ix.mem_elems _ _, ?_⟩
    · rw [gammaT_dnode, gammaT_outcome_bad]
      unfold ind
      have := u.isLt
      split_ifs <;> simp_all <;> omega
    · rw [gammaT_dnode, gammaT_outcome_bad]
      unfold ind
      simp only [Fin.val_last]
      split_ifs <;> simp_all <;> omega
  · intro s a hs
    unfold dgamma dgammaT
    rw [Step.target_eq_of_actAt (dnode_subtree N m v) s hs]

end Voting
end Responsibility

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace Voting

variable (N m : ℕ)

/-! ### Variant 2 -/

theorem ind_mono {P Q : Prop} [Decidable P] [Decidable Q] (h : P → Q) : (ind P : K) ≤ ind Q := by
  unfold ind
  split_ifs with hP hQ
  · exact le_rfl
  · exact absurd (h hP) hQ
  · norm_num
  · exact le_rfl

theorem pmin_const {S : Sig} {K : Type} [LinearOrder K] [Zero K] (c : K) : pmin (fun _ : Profile S => c) = c :=
  le_antisymm (pmin_le _ S.defaultProfile) (le_pmin fun _ => le_rfl)
theorem pmax_const {S : Sig} {K : Type} [LinearOrder K] [Zero K] (c : K) : pmax (fun _ : Profile S => c) = c :=
  le_antisymm (pmax_le fun _ => le_rfl) (le_pmax _ S.defaultProfile)
theorem rmax_const {S : Sig} {O : Type} {K : Type} [LinearOrder K] [Zero K] (T : GTree S O K) (c : K) : rmax T (fun _ => c) = c :=
  le_antisymm (rmax_le fun _ => le_rfl) (le_rmax _ (Res.default T))

/-- the only positions carrying a label are the decision nodes -/
theorem eq_dnode_of_label (q : Path (majority2 (K := K) N m)) (h : q.subtree.label? = some ()) :
    ∃ v', q = (dnode (K := K)) N m v' := by
  cases q with
  | here => exact absurd h (by simp [majority2, Path.subtree, GTree.label?])
  | cons s q₁ =>
    cases s with
    | amb v' =>
      cases q₁ with
      | here => exact ⟨v', rfl⟩
      | cons s₂ q₂ =>
        cases s₂ with
        | dec u =>
          cases q₂ with
          | here => exact absurd h (by simp [Path.subtree, GTree.label?, Step.target])
          | cons s₃ _ => cases s₃

theorem likeAt_dnode (σ τ : Profile (VSig m)) (r : Res ((majority2 (K := K)) N m)) (v' : Fin (N - m + 1)) :
    likeAt vag {()} bad σ τ ((majority2 (K := K)) N m) r ((dnode (K := K)) N m v') =
      ind (2 * ((σ ()).val + v'.val) > N) := by
  show like vag {()} bad σ τ (.decision () fun u : Fin (m + 1) =>
    .outcome (decide (2 * (u.val + v'.val) > N))) _ = _
  simp only [like]
  rw [if_pos (Finset.mem_singleton_self ())]
  show (if bad (decide (2 * ((σ ()).val + v'.val) > N)) then (1 : K) else 0) = _
  simp only [bad, decide_eq_true_eq, ind]

theorem cmax_dnode (v : Fin (N - m + 1)) (σ τ : Profile (VSig m)) (r : Res ((majority2 (K := K)) N m)) :
    cmax ownerInfo vag {()} ((majority2 (K := K)) N m) ((dnode (K := K)) N m v)
      (fun q => likeAt vag {()} bad σ τ ((majority2 (K := K)) N m) r q) =
      ind (2 * ((σ ()).val + (N - m)) > N) := by
  unfold cmax
  rw [lmax_eq_iff _ (InfoModel.cls_ne_nil _ _ _ _ _)]
  refine ⟨fun q hq => ?_, (dnode (K := K)) N m (Fin.last (N - m)),
    (ownerInfo_mem_cls vag {()} rfl _).2 rfl, ?_⟩
  · obtain ⟨v', rfl⟩ := eq_dnode_of_label N m q ((ownerInfo_mem_cls vag {()} rfl q).1 hq)
    rw [likeAt_dnode]
    have := v'.isLt
    exact ind_mono (by omega)
  · rw [likeAt_dnode]
    simp only [Fin.val_last]

theorem lam_dnode (v : Fin (N - m + 1)) (σ : Profile (VSig m)) :
    lam ownerInfo vag {()} bad ((majority2 (K := K)) N m) ((dnode (K := K)) N m v) σ =
      ind (2 * ((σ ()).val + (N - m)) > N) := by
  unfold lam
  rw [pmax_congr fun τ => rmax_congr fun r => cmax_dnode N m v σ τ r, rmax_const, pmax_const]

theorem mu_dnode (v : Fin (N - m + 1)) :
    mu ownerInfo vag {()} bad ((majority2 (K := K)) N m) ((dnode (K := K)) N m v) = ind (2 * (N - m) > N) := by
  unfold mu
  rw [pmin_congr fun σ => lam_dnode N m v σ]
  apply le_antisymm
  · refine (pmin_le _ (fun _ => (0 : Fin (m + 1)))).trans ?_
    simp
  · exact le_pmin fun σ => ind_mono (by omega)

theorem muActDec_dnode (v : Fin (N - m + 1)) (u : Fin (m + 1)) :
    muActDec ownerInfo vag {()} bad ((majority2 (K := K)) N m) ((dnode (K := K)) N m v) () u =
      ind (2 * (u.val + (N - m)) > N) := by
  unfold muActDec
  rw [pmin_congr fun σ => by rw [lam_dnode, Function.update_self]]
  exact pmin_const _

theorem Rb_quwods_formula (hmN : m ≤ N) (v : Fin (N - m + 1)) (u : Fin (m + 1)) :
    Rb_quwods ownerInfo vag {()} bad ((majority2 (K := K)) N m) ((opos (K := K)) N m v u) =
      ind (N ≤ 2 * m ∧ 2 * m < 2 * u.val + N) := by
  unfold Rb_quwods pathSum
  simp only [opos, Path.prefixes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have h0 : (Path.here : Path (majority2 (K := K) N m)).subtree.isGdec vag {()} = false := rfl
  have h1 : ((dnode (K := K)) N m v).subtree.isGdec vag {()} = true := rfl
  rw [h0, h1]
  simp only [Bool.false_eq_true, ite_false, ite_true, zero_add, add_zero]
  unfold dmu muAct
  simp only [Step.actAt]
  rw [muActDec_dnode, mu_dnode]
  unfold ind
  split_ifs <;> simp_all <;> omega

theorem Rf_quwods_formula (hm : 1 ≤ m) (hmN : m ≤ N) (v : Fin (N - m + 1)) :
    Rf_quwods ownerInfo vag {()} bad ((majority2 (K := K)) N m) ((dnode (K := K)) N m v) = ind (N ≤ 2 * m) := by
  unfold Rf_quwods
  rw [stepMax_eq_lmax_act' _ ((dnode (K := K)) N m v)
    (fun u : Fin (m + 1) => ind (2 * (u.val + (N - m)) > N) - ind (2 * (N - m) > N)) rfl ?_]
  · rw [lmax_eq_iff _ (Ix.elems_ne_nil ((VSig m).act ()))]
    refine ⟨fun u _ => ?_, Fin.last m, Ix.mem_elems _ _, ?_⟩
    · have := u.isLt
      unfold ind
      split_ifs <;> simp_all <;> omega
    · simp only [Fin.val_last]
      unfold ind
      split_ifs <;> simp_all <;> omega
  · intro s a hs
    unfold dmu muAct
    rw [hs]
    simp only
    rw [muActDec_dnode, mu_dnode]

end Voting
end Responsibility

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace Voting

variable (N m : ℕ)

/-! ### Variants 3 and 4 -/

theorem pmin_val (c : ℕ) :
    pmin (fun σ : Profile (VSig m) => (ind (2 * ((σ ()).val + c) > N) : K)) = ind (2 * c > N) := by
  apply le_antisymm
  · refine (pmin_le _ (fun _ => (0 : Fin (m + 1)))).trans ?_
    simp
  · exact le_pmin fun σ => ind_mono (by omega)

theorem pmax_val (c : ℕ) :
    pmax (fun σ : Profile (VSig m) => (ind (2 * ((σ ()).val + c) > N) : K)) = ind (2 * (m + c) > N) := by
  apply le_antisymm
  · exact pmax_le fun σ => ind_mono (by have := (σ ()).isLt; omega)
  · refine le_trans ?_ (le_pmax _ (fun _ => Fin.last m))
    simp

/-- the risk of committing to `u` at a decision node -/
theorem rhoDec_dnode (hmN : m ≤ N) (v : Fin (N - m + 1)) (u : Fin (m + 1)) :
    rhoDec ownerInfo vag {()} bad ((majority2 (K := K)) N m) ((dnode (K := K)) N m v) () u =
      ind (0 < u.val ∧ 2 * m < 2 * u.val + N) := by
  unfold rhoDec
  have key : ∀ (τ : Profile (VSig m)) (r : Res ((majority2 (K := K)) N m)),
      cmax ownerInfo vag {()} ((majority2 (K := K)) N m) ((dnode (K := K)) N m v) (fun q =>
        (pmin fun σ => likeAt vag {()} bad (Function.update σ () u) τ ((majority2 (K := K)) N m) r q) -
          (pmin fun σ => likeAt vag {()} bad σ τ ((majority2 (K := K)) N m) r q)) =
        ind (0 < u.val ∧ 2 * m < 2 * u.val + N) := by
    intro τ r
    unfold cmax
    have hval : ∀ v' : Fin (N - m + 1),
        (pmin fun σ => likeAt vag {()} bad (Function.update σ () u) τ ((majority2 (K := K)) N m) r ((dnode (K := K)) N m v')) -
          (pmin fun σ => likeAt vag {()} bad σ τ ((majority2 (K := K)) N m) r ((dnode (K := K)) N m v')) =
        ind (2 * (u.val + v'.val) > N) - ind (2 * v'.val > N) := by
      intro v'
      rw [pmin_congr fun σ => by rw [likeAt_dnode, Function.update_self],
        pmin_congr fun σ => likeAt_dnode N m σ τ r v', pmin_const, pmin_val]
    apply le_antisymm
    · refine lmax_le _ (InfoModel.cls_ne_nil _ _ _ _ _) fun q hq => ?_
      obtain ⟨v', rfl⟩ := eq_dnode_of_label N m q ((ownerInfo_mem_cls vag {()} rfl q).1 hq)
      rw [hval]
      have := v'.isLt
      unfold ind
      split_ifs <;> (try simp only [Fin.val_mk] at *) <;> first | (exfalso; omega) | norm_num
    · by_cases hc : 0 < u.val ∧ 2 * m < 2 * u.val + N
      · refine le_trans ?_ (le_lmax _ ((ownerInfo_mem_cls vag {()} rfl
          ((dnode (K := K)) N m ⟨min (N - m) (N / 2), by omega⟩)).2 rfl))
        rw [hval, ind_of_true hc]
        unfold ind
        split_ifs <;> (try simp only [Fin.val_mk] at *) <;> first | (exfalso; omega) | norm_num
      · refine le_trans ?_ (le_lmax _ ((ownerInfo_mem_cls vag {()} rfl
          ((dnode (K := K)) N m ⟨0, by omega⟩)).2 rfl))
        rw [hval, ind_of_false hc]
        unfold ind
        split_ifs <;> (try simp only [Fin.val_mk] at *) <;> first | (exfalso; omega) | norm_num
  rw [pmax_congr fun τ => rmax_congr fun r => key τ r, rmax_const, pmax_const]

theorem rho_dnode (hmN : m ≤ N) (v : Fin (N - m + 1)) (u : Fin (m + 1)) :
    rho ownerInfo vag {()} bad ((majority2 (K := K)) N m) ((dnode (K := K)) N m v) (.dec u) =
      ind (0 < u.val ∧ 2 * m < 2 * u.val + N) := by
  show rhoDec ownerInfo vag {()} bad ((majority2 (K := K)) N m) ((dnode (K := K)) N m v) () u = _
  exact rhoDec_dnode N m hmN v u

theorem rhoMin_dnode (hmN : m ≤ N) (v : Fin (N - m + 1)) :
    rhoMin ownerInfo vag {()} bad ((majority2 (K := K)) N m) ((dnode (K := K)) N m v) = 0 := by
  unfold rhoMin
  rw [lmin_eq_iff (rho ownerInfo vag {()} bad ((majority2 (K := K)) N m) ((dnode (K := K)) N m v))
    (l := Step.all ((dnode (K := K)) N m v).subtree) (List.ne_nil_of_mem
      (Step.mem_all (t := ((dnode (K := K)) N m v).subtree) (.dec (⟨0, by omega⟩ : Fin (m + 1)))))]
  refine ⟨fun s hs => ?_, Step.dec (⟨0, by omega⟩ : Fin (m + 1)), Step.mem_all _, ?_⟩
  · obtain ⟨u, -, rfl⟩ := List.mem_map.1 hs
    rw [rho_dnode N m hmN]
    unfold ind
    split_ifs <;> norm_num
  · rw [rho_dnode N m hmN]
    simp [ind]

theorem Rb_odquws_formula (hmN : m ≤ N) (v : Fin (N - m + 1)) (u : Fin (m + 1)) :
    Rb_odquws ownerInfo vag {()} bad ((majority2 (K := K)) N m) ((opos (K := K)) N m v u) =
      ind (0 < u.val ∧ 2 * m < 2 * u.val + N) := by
  unfold Rb_odquws pathSum
  simp only [opos, Path.prefixes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have h0 : (Path.here : Path (majority2 (K := K) N m)).subtree.isGdec vag {()} = false := rfl
  have h1 : ((dnode (K := K)) N m v).subtree.isGdec vag {()} = true := rfl
  rw [h0, h1]
  simp only [Bool.false_eq_true, ite_false, ite_true, zero_add, add_zero]
  exact rho_dnode N m hmN v u

theorem Rb_odquwns_formula (hmN : m ≤ N) (v : Fin (N - m + 1)) (u : Fin (m + 1)) :
    Rb_odquwns ownerInfo vag {()} bad ((majority2 (K := K)) N m) ((opos (K := K)) N m v u) =
      ind (0 < u.val ∧ 2 * m < 2 * u.val + N) := by
  unfold Rb_odquwns pathSum
  simp only [opos, Path.prefixes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have h0 : (Path.here : Path (majority2 (K := K) N m)).subtree.isGdec vag {()} = false := rfl
  have h1 : ((dnode (K := K)) N m v).subtree.isGdec vag {()} = true := rfl
  rw [h0, h1]
  simp only [Bool.false_eq_true, ite_false, ite_true, zero_add, add_zero]
  unfold drho
  rw [rho_dnode N m hmN, rhoMin_dnode N m hmN, sub_zero]

theorem Rf_odquwns_formula (hm : 1 ≤ m) (hmN : m ≤ N) (v : Fin (N - m + 1)) :
    Rf_odquwns ownerInfo vag {()} bad ((majority2 (K := K)) N m) ((dnode (K := K)) N m v) = 1 := by
  unfold Rf_odquwns
  rw [stepMax_eq_lmax_act' _ ((dnode (K := K)) N m v)
    (fun u : Fin (m + 1) => ind (0 < u.val ∧ 2 * m < 2 * u.val + N)) rfl ?_]
  · rw [lmax_eq_iff _ (Ix.elems_ne_nil ((VSig m).act ()))]
    refine ⟨fun u _ => ?_, Fin.last m, Ix.mem_elems _ _, ?_⟩
    · unfold ind; split_ifs <;> norm_num
    · simp only [Fin.val_last]
      exact ind_of_true ⟨hm, by omega⟩
  · intro s a hs
    unfold drho rho
    rw [hs]
    simp only
    rw [rhoDec_dnode N m hmN, rhoMin_dnode N m hmN, sub_zero]

theorem Rf_odquws_formula (hm : 1 ≤ m) (hmN : m ≤ N) (v : Fin (N - m + 1)) :
    Rf_odquws ownerInfo vag {()} bad ((majority2 (K := K)) N m) ((dnode (K := K)) N m v) = 1 := by
  unfold Rf_odquws influence
  have key : ∀ (τ : Profile (VSig m)) (r : Res ((majority2 (K := K)) N m)),
      cmax ownerInfo vag {()} ((majority2 (K := K)) N m) ((dnode (K := K)) N m v) (fun q =>
        (pmax fun σ => likeAt vag {()} bad σ τ ((majority2 (K := K)) N m) r q) -
          (pmin fun σ => likeAt vag {()} bad σ τ ((majority2 (K := K)) N m) r q)) = 1 := by
    intro τ r
    unfold cmax
    have hval : ∀ v' : Fin (N - m + 1),
        (pmax fun σ => likeAt vag {()} bad σ τ ((majority2 (K := K)) N m) r ((dnode (K := K)) N m v')) -
          (pmin fun σ => likeAt vag {()} bad σ τ ((majority2 (K := K)) N m) r ((dnode (K := K)) N m v')) =
        ind (2 * (m + v'.val) > N) - ind (2 * v'.val > N) := by
      intro v'
      rw [pmax_congr fun σ => likeAt_dnode N m σ τ r v', pmin_congr fun σ => likeAt_dnode N m σ τ r v',
        pmax_val, pmin_val]
    apply le_antisymm
    · refine lmax_le _ (InfoModel.cls_ne_nil _ _ _ _ _) fun q hq => ?_
      obtain ⟨v', rfl⟩ := eq_dnode_of_label N m q ((ownerInfo_mem_cls vag {()} rfl q).1 hq)
      rw [hval]
      unfold ind
      split_ifs <;> norm_num
    · refine le_trans ?_ (le_lmax _ ((ownerInfo_mem_cls vag {()} rfl
        ((dnode (K := K)) N m ⟨min (N - m) (N / 2), by omega⟩)).2 rfl))
      rw [hval]
      unfold ind
      split_ifs <;> (try simp only [Fin.val_mk] at *) <;> first | (exfalso; omega) | norm_num
  rw [pmax_congr fun τ => rmax_congr fun r => key τ r, rmax_const, pmax_const]

end Voting
end Responsibility

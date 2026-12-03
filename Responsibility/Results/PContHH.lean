import Responsibility.Results.SweepPCont
import Responsibility.Results.SweepP2b
import Responsibility.Results.PCont_odrsuw
import Responsibility.Results.NoPContAMF
import Responsibility.Results.GapsBPCont
import Responsibility.Results.Variant_odrspuw
import Responsibility.Results.ProtoMisc
import Responsibility.Results.Interior
import Responsibility.Results.ClaimsEPCont
import Responsibility.Results.ClaimsDCap

/-!
# H&H's (PCont): continuity in one chance node's distribution at a time

`RF.PCont` (`Axioms/Axioms.lean`) is the (PCont) of H&H (`eap_responsibility.tex`, l. 1571):
the perturbed tree differs from the given one in the probability vector of at most one chance
node (`GTree.SameShape.nodesChanged ≤ 1`).  The joint form (PContJ) (`RF.PContJ`, all chance
nodes at once, formerly called (PCont)) implies it (`RF.PCont_of_PContJ`).  Both are stated on
rational probabilities (Lean's trees carry `ℚ`); see the docstring of `RF.PCont` for the gap to
H&H's real probabilities.

* **Positive** (from (PContJ)): variants 0–4, 5, 2^c, 5^c (`clbodm_PCont` … `odqsuw_g_PCont`).
* **Negative**: every failure of (PContJ) in the repository perturbs the single chance node at
  the root of its witness (`ZeroProb.Tp`, `ZeroReach.T`, `ZeroReach.L`; all three shapes are
  `.chance … fun _ => refl _`, so `nodesChanged ≤ 1`, `nodesChanged_chance_refl`).  So the same
  witnesses refute H&H's (PCont):
  - `ZeroProb.Tp` (`not_PCont_of_Tp`): variant 6, 6^c, 6^n, 6h, the interiors 6^o, 6^l;
  - `ZeroReach.T` (`not_PCont_of_T`): odrsuw.t, odrsuw.tv, and, although their failure of
    (PContJ) was derived through (PContReach), eodpsuw, eodpsuw.t, eodpsuw.v, eodpsuw.tv (the
    (PContReach) witness also varies one node only); the impossibility theorems
    `no_PCont_IZP_Loc_Norm`, `no_PCont_IZPn_LocPos_Norm` and `RF.ZeroBlind.not_PCont`;
  - `ZeroReach.L` (`not_PCont_of_L`): eodksuw, eodksuw.t, eodksuw.tv and eodksuw.v
    (`eodksuw_v_not_PCont`, also a new failure of (PContJ): `eodksuw_v_not_PContJ`).
-/

namespace Responsibility

variable {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace GTree.SameShape

theorem nodesChanged_refl : (t : GTree S O K) → (refl t).nodesChanged = 0
  | .outcome _ => rfl
  | .decision y child => by
      have ih := fun a => nodesChanged_refl (child a)
      simp only [refl, nodesChanged, ih, List.map_const', List.sum_replicate, smul_zero]
  | .ambiguity ι child => by
      have ih := fun i => nodesChanged_refl (child i)
      simp only [refl, nodesChanged, ih, List.map_const', List.sum_replicate, smul_zero]
  | .chance ι q child => by
      have ih := fun i => nodesChanged_refl (child i)
      simp only [refl, nodesChanged, ih, List.map_const', List.sum_replicate, smul_zero,
        decide_true, List.all_eq_true, implies_true, ite_true, add_zero]

/-- a perturbation of the root chance node alone changes at most one node -/
theorem nodesChanged_chance_refl (ι : Ix) (p p' : ι.T → K) (c : ι.T → GTree S O K) :
    (GTree.SameShape.chance ι p p' fun i => refl (c i)).nodesChanged ≤ 1 := by
  simp only [nodesChanged, nodesChanged_refl, List.map_const', List.sum_replicate, smul_zero,
    add_zero]
  split <;> omega

end GTree.SameShape

namespace RF

/-- the joint form implies H&H's (PCont) -/
theorem PCont_of_PContJ (R : RF K) (h : R.PContJ) : R.PCont :=
  fun S ag T hT ε _ G p δ hδ => by
    obtain ⟨η, hη, H⟩ := h S ag T hT ε G p δ hδ
    exact ⟨η, hη, fun T' h' hT' _ hd => H T' h' hT' hd⟩

end RF

/-! ### Positive results -/

theorem clbodm_PCont : (clbodm K).PCont := (clbodm K).PCont_of_PContJ clbodm_PContJ
theorem lbods_PCont : (lbods K).PCont := (lbods K).PCont_of_PContJ lbods_PContJ
theorem quwods_PCont : (quwods (ownerInfos K)).PCont := RF.PCont_of_PContJ _ quwods_PContJ
theorem odquws_PCont : (odquws (ownerInfos K)).PCont := RF.PCont_of_PContJ _ odquws_PContJ
theorem odquwns_PCont : (odquwns (ownerInfos K)).PCont := RF.PCont_of_PContJ _ odquwns_PContJ
theorem odqsuw_PCont : (odqsuw (ownerInfos K)).PCont := RF.PCont_of_PContJ _ odqsuw_PContJ
theorem quwods_g_PCont : (quwods (ownerInfos K)).closure.PCont := RF.PCont_of_PContJ _ quwods_g_PContJ
theorem odqsuw_g_PCont : (odqsuw (ownerInfos K)).closure.PCont := RF.PCont_of_PContJ _ odqsuw_g_PContJ

/-! Over the reals -/

theorem clbodm_PCont_real : (clbodm ℝ).PCont := clbodm_PCont
theorem lbods_PCont_real : (lbods ℝ).PCont := lbods_PCont
theorem quwods_PCont_real : (quwods (ownerInfos ℝ)).PCont := quwods_PCont
theorem odquws_PCont_real : (odquws (ownerInfos ℝ)).PCont := odquws_PCont
theorem odquwns_PCont_real : (odquwns (ownerInfos ℝ)).PCont := odquwns_PCont
theorem odqsuw_PCont_real : (odqsuw (ownerInfos ℝ)).PCont := odqsuw_PCont
theorem quwods_g_PCont_real : (quwods (ownerInfos ℝ)).closure.PCont := quwods_g_PCont
theorem odqsuw_g_PCont_real : (odqsuw (ownerInfos ℝ)).closure.PCont := odqsuw_g_PCont

/-! ### The three witness families -/

namespace Examples.ZeroProb

theorem nodesChanged_shape (p : ℚ) : (shape p).nodesChanged ≤ 1 := by
  have e : (shape p).nodesChanged =
      (GTree.SameShape.chance (.fin 1) ![0, 1 - 0] ![p, 1 - p]
        fun i => refl' ((![u1, u2] : Fin 2 → GTree Sg Bool ℚ) i)).nodesChanged := rfl
  have h0 : ∀ t : GTree Sg Bool ℚ, (refl' t).nodesChanged = 0 := by
    intro t
    have : refl' t = GTree.SameShape.refl t := by
      induction t with
      | outcome o => rfl
      | decision y child ih => simp only [refl', GTree.SameShape.refl, ih]
      | ambiguity ι child ih => simp only [refl', GTree.SameShape.refl, ih]
      | chance ι q child ih => simp only [refl', GTree.SameShape.refl, ih]
    rw [this]; exact GTree.SameShape.nodesChanged_refl t
  rw [e]
  simp only [GTree.SameShape.nodesChanged, h0, List.map_const', List.sum_replicate, smul_zero,
    add_zero]
  split <;> omega

end Examples.ZeroProb

open Examples.ZeroProb in
/-- a function whose forward value at `u2` in `Tp p` is variant 6's fails H&H's (PCont): the
witness of `odrsuw_not_PContJ` varies the one chance node -/
theorem not_PCont_of_Tp {R : RF ℚ}
    (e : ∀ p : ℚ, R.Rf Sg ag (Tp p) ε G (pu2 p) = (odrsuw (ownerInfos ℚ)).Rf Sg ag (Tp p) ε G (pu2 p)) :
    ¬ R.PCont := by
  intro h
  obtain ⟨η, hη, hη'⟩ := h Sg ag (Tp 0) (wf_Tp 0 le_rfl zero_le_one) ε G (pu2 0) (1 / 2)
    (by norm_num)
  set p : ℚ := min (η / 2) (1 / 2) with hp
  have hp0 : 0 < p := lt_min (by linarith) (by norm_num)
  have hp1 : p ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hd : (shape p).dist < η :=
    (dist_shape p hp0.le).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have h2 := (hη' (Tp p) (shape p) (wf_Tp p hp0.le hp1) (nodesChanged_shape p) hd).2
  rw [transport_shape, e, e, Rf_zero, sub_zero] at h2
  have h3 := one_le_Rf p hp0
  rw [abs_of_nonneg (by linarith)] at h2
  linarith

namespace Examples.ZeroReach

theorem nodesChanged_shape (p : K) : (shape p).nodesChanged ≤ 1 :=
  GTree.SameShape.nodesChanged_chance_refl _ _ _ _

theorem nodesChanged_shapeL (p : K) : (shapeL p).nodesChanged ≤ 1 :=
  GTree.SameShape.nodesChanged_chance_refl _ _ _ _

/-- H&H's (PCont) carries a uniform positive lower bound for `p ∈ (0, 1)` at `u2` of the
zero-reach tree to `p = 0` (the analogue of `PContJ_pos`) -/
theorem PCont_pos (R : RF K) (hP : R.PCont) (c : K) (hc : 0 < c)
    (hL : ∀ p : K, 0 < p → p < 1 → c ≤ R.Rf Sg ag (T p) MinProb.ε G (vu2 p)) :
    c / 2 < R.Rf Sg ag (T 0) MinProb.ε G (vu2 0) := by
  obtain ⟨η, hη, hη'⟩ := hP Sg ag (T 0) (wfT (0 : K) le_rfl zero_le_one) MinProb.ε G (vu2 0) (c / 2) (by linarith)
  set p : K := min (η / 2) (1 / 2) with hp
  have hp0 : 0 < p := lt_min (by linarith) (by norm_num)
  have hp1 : p < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hd : (shape p).dist < η :=
    (dist_shape p hp0.le).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have h2 := (hη' (T p) (shape p) (wfT p hp0.le hp1.le) (nodesChanged_shape p) hd).2
  rw [transport_shape] at h2
  have h3 := hL p hp0 hp1
  have h4 := (abs_lt.1 h2).2
  linarith

/-- the same at the lone node `U1` of `L p` -/
theorem PCont_pos_L (R : RF K) (hP : R.PCont) (c : K) (hc : 0 < c)
    (hL : ∀ p : K, 0 < p → p < 1 → c ≤ R.Rf Sg ag (L p) MinProb.ε G (vU1L p)) :
    c / 2 < R.Rf Sg ag (L 0) MinProb.ε G (vU1L 0) := by
  obtain ⟨η, hη, hη'⟩ := hP Sg ag (L 0) (wfL 0 le_rfl zero_le_one) MinProb.ε G (vU1L 0) (c / 2)
    (by linarith)
  set p : K := min (η / 2) (1 / 2) with hp
  have hp0 : 0 < p := lt_min (by linarith) (by norm_num)
  have hp1 : p < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hd : (shapeL p).dist < η :=
    (dist_shapeL p hp0.le).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have h2 := (hη' (L p) (shapeL p) (wfL p hp0.le hp1.le) (nodesChanged_shapeL p) hd).2
  rw [transport_shapeL] at h2
  have h3 := hL p hp0 hp1
  have h4 := (abs_lt.1 h2).2
  linarith

end Examples.ZeroReach

open Examples Examples.ZeroReach in
/-- a uniform lower bound at `u2` of the zero-reach tree for `p ∈ (0, 1)` and the value `0` at
`p = 0` contradict H&H's (PCont) -/
theorem not_PCont_of_T (R : RF K) (c : K) (hc : 0 < c)
    (hL : ∀ p : K, 0 < p → p < 1 → c ≤ R.Rf Sg ag (T p) MinProb.ε G (vu2 p))
    (h0 : R.Rf Sg ag (T 0) MinProb.ε G (vu2 0) ≤ 0) : ¬ R.PCont := fun hP => by
  have := PCont_pos R hP c hc hL
  linarith

open Examples Examples.ZeroReach in
/-- the same at the lone node -/
theorem not_PCont_of_L (R : RF K) (c : K) (hc : 0 < c)
    (hL : ∀ p : K, 0 < p → p < 1 → c ≤ R.Rf Sg ag (L p) MinProb.ε G (vU1L p))
    (h0 : R.Rf Sg ag (L 0) MinProb.ε G (vU1L 0) ≤ 0) : ¬ R.PCont := fun hP => by
  have := PCont_pos_L R hP c hc hL
  linarith

/-! ### The impossibility theorems for H&H's (PCont) -/

open Examples Examples.ZeroReach in
/-- `no_PContJ_IZP_loneNode` for H&H's (PCont) -/
theorem no_PCont_IZP_loneNode (R : RF K) (hP : R.PCont) (hZ : R.IZP) (hIOAci : R.IOAci)
    (hF : R.FIU) (hA : R.AMF) (hS : R.IST) (hM : R.MBF) (hN : R.NSR) (c : K) (hc : 0 < c)
    (hL : ∀ p : K, 0 < p → p < 1 → c ≤ R.Rf Sg ag (L p) MinProb.ε G (vU1L p)) : False :=
  not_PCont_of_T R c hc (Rf_T_ge R hIOAci hF hA hS c hL) (Rf_T0_le_zero R hZ hM hN) hP

open Examples Examples.ZeroReach in
/-- **`no_PContJ_IZP_Loc_Norm` for H&H's (PCont).**  No responsibility function satisfies
(PCont), (IZP), (IOAci), (FIU), (AMF), (IST), (MBF), (NSR), (Loc), (Norm), (Reindex), (Anon) and
(ULI). -/
theorem no_PCont_IZP_Loc_Norm (R : RF K) (hP : R.PCont) (hZ : R.IZP) (hIOAci : R.IOAci)
    (hF : R.FIU) (hA : R.AMF) (hS : R.IST) (hM : R.MBF) (hN : R.NSR) (hLoc : R.Loc)
    (hNorm : R.Norm) (hRe : R.Reindex) (hAn : R.Anon) (hU : R.ULI) : False :=
  no_PCont_IZP_loneNode R hP hZ hIOAci hF hA hS hM hN 1 one_pos
    (lone_of_Loc R hLoc 1 (Rf_U1_of_Norm R hNorm hRe (R.IZP'_of_IZP hZ) hS hAn hU).ge)

open Examples Examples.ZeroReach in
/-- `no_PContJ_IZPn_loneNode` for H&H's (PCont) -/
theorem no_PCont_IZPn_loneNode (R : RF K) (hP : R.PCont) (hZ : R.IZPn) (hIOAci : R.IOAci)
    (hF : R.FIU) (hA : R.AMFn) (hS : R.ISTna) (hM : R.MBF) (hN : R.NSRdom) (c : K) (hc : 0 < c)
    (hL : ∀ p : K, 0 < p → p < 1 → c ≤ R.Rf Sg ag (L p) MinProb.ε G (vU1L p)) : False :=
  not_PCont_of_T R c hc (Rf_T_ge' R hIOAci hF hA hS c hL) (Rf_T0_le_zero_dom R hZ hM hN) hP

open Examples Examples.ZeroReach in
/-- **`no_PContJ_IZPn_LocPos_Norm` for H&H's (PCont)** (the yellow area of the radar
figures): no responsibility function satisfies (PCont), (IZPn), (IOAci), (FIU), (AMFn),
(ISTna), (MBF), (NSRdom), (LocPos), (Norm), (Reindex), (Anon) and (ULI). -/
theorem no_PCont_IZPn_LocPos_Norm (R : RF K) (hP : R.PCont) (hZ : R.IZPn) (hIOAci : R.IOAci)
    (hF : R.FIU) (hA : R.AMFn) (hS : R.ISTna) (hM : R.MBF) (hN : R.NSRdom) (hLoc : R.LocPos)
    (hNorm : R.Norm) (hRe : R.Reindex) (hAn : R.Anon) (hU : R.ULI) : False :=
  no_PCont_IZPn_loneNode R hP hZ hIOAci hF hA hS hM hN 1 one_pos
    (lone_of_LocPos R hLoc 1 (Rf_U1_of_Norm' R hNorm hRe hZ hS hAn hU).ge)

/-- every member of the class `RF.ZeroBlind` fails H&H's (PCont) -/
theorem RF.ZeroBlind.not_PCont {R : RF K} (h : R.ZeroBlind) : ¬ R.PCont := fun hP =>
  no_PCont_IZPn_LocPos_Norm R hP h.IZPn h.IOAci h.FIU h.AMFn h.ISTna h.MBF h.NSRdom h.LocPos
    h.Norm h.Reindex h.Anon h.ULI

/-! ### Failures for the variants -/

open Examples.ZeroProb in
theorem odrsuw_not_PCont : ¬ (odrsuw (ownerInfos ℚ)).PCont := not_PCont_of_Tp fun _ => rfl

open Examples.ZeroProb in
theorem odrspuw_not_PCont : ¬ (odrspuw (ownerInfos ℚ)).PCont := not_PCont_of_Tp fun _ => rfl

open Examples.ZeroProb in
theorem odrsuw_g_not_PCont : ¬ (odrsuw_g (ownerInfos ℚ)).PCont :=
  not_PCont_of_Tp fun _ => Rf_odrsuw_g_singleton _ ag ε _ 0 _

open Examples.ZeroProb in
theorem odrsuw_i_not_PCont : ¬ (odrsuw_i ℚ).PCont :=
  not_PCont_of_Tp fun p =>
    (odrsuw (ownerInfos ℚ)).labelClosure_Rf_card odrsuw_ownOnly (odrsuw_tame _) ag (Tp p) ε
      (by decide : (labelsOf ag G).card ≤ 1) (pu2 p)

open Examples.ZeroProb in
theorem odrsuw_o_not_PCont : ¬ (odrsuw_o (K := ℚ)).PCont :=
  not_PCont_of_Tp fun p => (odrsuw (ownerInfos ℚ)).interior_Rf_of_allAgents ag (Tp p) ε (by decide) (pu2 p)

open Examples.ZeroProb in
theorem odrsuw_l_not_PCont : ¬ (odrsuw_l (K := ℚ)).PCont :=
  not_PCont_of_Tp fun p =>
    (odrsuw (ownerInfos ℚ)).labelInterior_Rf_of_all ag (Tp p) ε odrsuw_ownOnly (by decide) (pu2 p)

open Examples Examples.ZeroReach in
theorem odrsuw_t_not_PCont : ¬ (odrsuw_t ℚ).PCont :=
  not_PCont_of_T (odrsuw_t ℚ) 1 one_pos
    (fun p hp0 hp1 => (odrsuw_t_Rf_eq (vu2 p)).symm ▸ odrsuw_zeroReach_lower p hp0 hp1)
    ((odrsuw_t_Rf_eq (vu2 0)).trans odrsuw_zeroReach_zero).le

open Examples Examples.ZeroReach in
theorem odrsuw_tv_not_PCont : ¬ (odrsuw_tv ℚ).PCont :=
  not_PCont_of_T (odrsuw_tv ℚ) 1 one_pos
    (fun p hp0 hp1 => le_min ((odrsuw_t_Rf_eq (vu2 p)).symm ▸ odrsuw_zeroReach_lower p hp0 hp1) le_rfl)
    ((min_le_left _ _).trans ((odrsuw_t_Rf_eq (vu2 0)).trans odrsuw_zeroReach_zero).le)

open Examples Examples.ZeroReach in
/-- eodpsuw fails H&H's (PCont): the (PContReach) witness varies one chance node -/
theorem eodpsuw_not_PCont : ¬ (eodpsuw (ownerInfos ℚ)).PCont :=
  not_PCont_of_T _ 1 one_pos (fun p hp _ => one_le_Rf_eodpsuw_zeroReach p hp) Rf_eodpsuw_zeroReach_zero.le

open Examples Examples.ZeroReach in
theorem eodpsuw_t_not_PCont : ¬ (eodpsuw_t ℚ).PCont :=
  not_PCont_of_T _ 1 one_pos
    (fun p hp _ => (RF.atomClosure_Rf_card _ eodpsuw_ownOnly (eodpsuw_tame _) ag (T p) MinProb.ε
      labels_card (vu2 p)).symm ▸ one_le_Rf_eodpsuw_zeroReach p hp)
    ((RF.atomClosure_Rf_card _ eodpsuw_ownOnly (eodpsuw_tame _) ag (T (0 : ℚ)) MinProb.ε labels_card
      (vu2 (0 : ℚ))).trans Rf_eodpsuw_zeroReach_zero).le

open Examples Examples.ZeroReach in
theorem eodpsuw_v_not_PCont : ¬ (eodpsuw_v ℚ).PCont :=
  not_PCont_of_T _ 1 one_pos (fun p hp _ => le_min (one_le_Rf_eodpsuw_zeroReach p hp) le_rfl)
    ((min_le_left _ _).trans Rf_eodpsuw_zeroReach_zero.le)

open Examples Examples.ZeroReach in
theorem eodpsuw_tv_not_PCont : ¬ (eodpsuw_tv ℚ).PCont :=
  not_PCont_of_T _ 1 one_pos
    (fun p hp _ => le_min ((RF.atomClosure_Rf_card _ eodpsuw_ownOnly (eodpsuw_tame _) ag (T p)
      MinProb.ε labels_card (vu2 p)).symm ▸ one_le_Rf_eodpsuw_zeroReach p hp) le_rfl)
    ((min_le_left _ _).trans ((RF.atomClosure_Rf_card _ eodpsuw_ownOnly (eodpsuw_tame _) ag (T (0 : ℚ))
      MinProb.ε labels_card (vu2 (0 : ℚ))).trans Rf_eodpsuw_zeroReach_zero).le)

open Examples Examples.ZeroReach in
theorem eodksuw_not_PCont : ¬ (eodksuw (ownerInfos ℚ)).PCont :=
  not_PCont_of_L _ 1 one_pos one_le_Rf_eodksuw_L Rf_eodksuw_L0.le

open Examples Examples.ZeroReach in
theorem eodksuw_t_not_PCont : ¬ (eodksuw_t ℚ).PCont :=
  not_PCont_of_L _ 1 one_pos
    (fun p hp0 hp1 => (eodksuw_t_Rf_eq (vU1L p)).symm ▸ one_le_Rf_eodksuw_L p hp0 hp1)
    ((eodksuw_t_Rf_eq (vU1L 0)).trans Rf_eodksuw_L0).le

open Examples Examples.ZeroReach in
theorem eodksuw_tv_not_PCont : ¬ (eodksuw_tv ℚ).PCont :=
  not_PCont_of_L _ 1 one_pos
    (fun p hp0 hp1 => le_min ((eodksuw_t_Rf_eq (vU1L p)).symm ▸ one_le_Rf_eodksuw_L p hp0 hp1) le_rfl)
    ((min_le_left _ _).trans ((eodksuw_t_Rf_eq (vU1L 0)).trans Rf_eodksuw_L0).le)

open Examples Examples.ZeroReach in
/-- eodksuw.v fails H&H's (PCont) at the lone node (the jump from `1` to `0` survives the cap) -/
theorem eodksuw_v_not_PCont : ¬ (eodksuw_v ℚ).PCont :=
  not_PCont_of_L _ 1 one_pos (fun p hp0 hp1 => le_min (one_le_Rf_eodksuw_L p hp0 hp1) le_rfl)
    ((min_le_left _ _).trans Rf_eodksuw_L0.le)

open Examples Examples.ZeroReach in
/-- and so (PContJ) (open before) -/
theorem eodksuw_v_not_PContJ : ¬ (eodksuw_v ℚ).PContJ := fun h =>
  eodksuw_v_not_PCont (RF.PCont_of_PContJ _ h)

end Responsibility

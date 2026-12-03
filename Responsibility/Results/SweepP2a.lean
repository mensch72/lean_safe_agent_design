import Responsibility.Results.SweepLoc
import Responsibility.Results.Cap
import Responsibility.Results.Interior

/-!
# Sweep, P2: odrsuw.g (7), odrsuw.i (8), odrspuw (6h)

* **(IZP), hence (IZPn), for odrsuw.g and odrsuw.i** (`odrsuw_g_IZP`, `odrsuw_i_IZP`, `odrsuw_g_IZPn`,
  `odrsuw_i_IZPn`): (IZP) has no side condition, so both closures inherit odrsuw's (IZP)
  (`odrsuw_IZP`, `Results/GapsA1.lean`) by `RF.closure_InvariantUnder`,
  `RF.labelClosure_InvariantUnder`.
* **(LocPos) for odrsuw.g, odrsuw.i, odrspuw** (`odrsuw_g_LocPos`, `odrsuw_i_LocPos`, `odrspuw_LocPos`):
  odrsuw is local at complete-information nodes for every group and every agent assignment
  (`Rf_odrsuw_local`, `Results/SweepLoc.lean`), so every maximum of it over groups or fictitious
  groups indexed by the group alone is local; odrspuw's forward part is odrsuw's.
* **(PContReach) fails for odrsuw.g, odrsuw.i, odrspuw** (`odrsuw_g_not_PContReach`,
  `odrsuw_i_not_PContReach`, `odrspuw_not_PContReach`): the zero-reach witness of `odrsuw_t_not_PContReach`
  has a group with one agent and one label, where both closures equal odrsuw.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
theorem odrsuw_g_IZP : (odrsuw_g (ownerInfos K)).IZP :=
  RF.closure_InvariantUnder _ (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) odrsuw_IZP

theorem odrsuw_i_IZP : (odrsuw_i K).IZP :=
  RF.labelClosure_InvariantUnder _ (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) odrsuw_IZP

theorem odrsuw_g_IZPn : (odrsuw_g (ownerInfos K)).IZPn := RF.IZPn_of_IZP _ odrsuw_g_IZP
theorem odrsuw_i_IZPn : (odrsuw_i K).IZPn := RF.IZPn_of_IZP _ odrsuw_i_IZP

theorem odrsuw_g_LocPos : (odrsuw_g (ownerInfos K)).LocPos := by
  intro I O _ S ag T hT hpos ε _ G p y hy _ hc
  exact RF.closure_Rf_eq_closure_Rf (odrsuw (ownerInfos K)) ag ag G ε ε fun H _ =>
    Rf_odrsuw_local ag H ε hT hpos p hy hc

theorem odrsuw_i_LocPos : (odrsuw_i K).LocPos := by
  intro I O _ S ag T hT hpos ε _ G p y hy _ hc
  exact RF.labelClosure_Rf_eq_of (odrsuw (ownerInfos K)) ag G ε ε fun M _ =>
    Rf_odrsuw_local (agFict ag M) {none} ε hT hpos p hy hc

theorem odrspuw_LocPos : (odrspuw (ownerInfos K)).LocPos := odrsuw_LocPos

open Examples Examples.ZeroReach in
theorem odrsuw_g_not_PContReach : ¬ (odrsuw_g (ownerInfos ℚ)).PContReach := fun hR =>
  not_PContReach_of_values (odrsuw_g (ownerInfos ℚ)) hR 1 one_pos
    (fun p hp0 hp1 => ((odrsuw (ownerInfos ℚ)).closure_Rf_singleton ag (T p) MinProb.ε (odrsuw_tame _) 0
      (vu2 p)).symm ▸ odrsuw_zeroReach_lower p hp0 hp1)
    (((odrsuw (ownerInfos ℚ)).closure_Rf_singleton ag (T (0 : ℚ)) MinProb.ε (odrsuw_tame _) 0 (vu2 (0 : ℚ))).trans
      odrsuw_zeroReach_zero).le

open Examples Examples.ZeroReach in
theorem odrsuw_i_not_PContReach : ¬ (odrsuw_i ℚ).PContReach := fun hR =>
  not_PContReach_of_values (odrsuw_i ℚ) hR 1 one_pos
    (fun p hp0 hp1 => ((odrsuw (ownerInfos ℚ)).labelClosure_Rf_card odrsuw_ownOnly (odrsuw_tame _) ag (T p)
      MinProb.ε labels_card (vu2 p)).symm ▸ odrsuw_zeroReach_lower p hp0 hp1)
    (((odrsuw (ownerInfos ℚ)).labelClosure_Rf_card odrsuw_ownOnly (odrsuw_tame _) ag (T (0 : ℚ)) MinProb.ε
      labels_card (vu2 (0 : ℚ))).trans odrsuw_zeroReach_zero).le

open Examples Examples.ZeroReach in
theorem odrspuw_not_PContReach : ¬ (odrspuw (ownerInfos ℚ)).PContReach := fun hR =>
  not_PContReach_of_values (odrspuw (ownerInfos ℚ)) hR 1 one_pos
    (fun p hp0 hp1 => odrsuw_zeroReach_lower p hp0 hp1) odrsuw_zeroReach_zero.le

theorem odrsuw_o_LocPos : (odrsuw_o (K := K)).LocPos := by
  intro I O _ S ag T hT hpos ε _ G p y hy _ hc
  exact Finset.inf'_congr ⟨∅, Finset.empty_mem_powerset _⟩ rfl fun H _ =>
    Rf_odrsuw_local ag (G ∪ H) ε hT hpos p hy hc

/-! ### (ICT): the witness of `odrsuw_not_ICT` has one agent with one label -/

open Examples.ICTfail in
theorem odrspuw_not_ICT : ¬ (odrspuw (ownerInfos ℚ)).ICT := by
  intro hax
  have h1 := (hax Examples.IATfail.Sg0 (.fin 0) (.fin 1) Examples.IATfail.ag wf wf' h ε {()} count
    admissible c0).2 rfl
  have h1 : (Rf_odrsuw (K := ℚ)) ownerInfo Examples.IATfail.ag {()} ε T' c0 =
      Rf_odrsuw ownerInfo Examples.IATfail.ag {()} ε T (h.back ICTdec.bk c0) := h1
  rw [Rf_odrsuw_T', Rf_odrsuw_T] at h1
  norm_num at h1

namespace Examples.ICTfail
theorem Rf_odrsuw_g_T : (odrsuw_g (ownerInfos ℚ)).Rf Sg Examples.IATfail.ag T ε {()} (h.back ICTdec.bk c0) = 1/2 := by
  decide +kernel
theorem Rf_odrsuw_g_T' : (odrsuw_g (ownerInfos ℚ)).Rf Sg Examples.IATfail.ag T' ε {()} c0 = 3/4 := by decide +kernel
theorem Rf_odrsuw_i_T : (odrsuw_i ℚ).Rf Sg Examples.IATfail.ag T ε {()} (h.back ICTdec.bk c0) = 1/2 := by
  decide +kernel
theorem Rf_odrsuw_i_T' : (odrsuw_i ℚ).Rf Sg Examples.IATfail.ag T' ε {()} c0 = 3/4 := by decide +kernel
theorem Rf_odrsuw_o_T : (odrsuw_o (K := ℚ)).Rf Sg Examples.IATfail.ag T ε {()} (h.back ICTdec.bk c0) = 1/2 := by
  decide +kernel
theorem Rf_odrsuw_o_T' : (odrsuw_o (K := ℚ)).Rf Sg Examples.IATfail.ag T' ε {()} c0 = 3/4 := by decide +kernel
end Examples.ICTfail

open Examples.ICTfail in
theorem odrsuw_g_not_ICT : ¬ (odrsuw_g (ownerInfos ℚ)).ICT := by
  intro hax
  have h1 := (hax Examples.IATfail.Sg0 (.fin 0) (.fin 1) Examples.IATfail.ag wf wf' h ε {()} count
    admissible c0).2 rfl
  rw [Rf_odrsuw_g_T', Rf_odrsuw_g_T] at h1
  norm_num at h1

open Examples.ICTfail in
theorem odrsuw_i_not_ICT : ¬ (odrsuw_i ℚ).ICT := by
  intro hax
  have h1 := (hax Examples.IATfail.Sg0 (.fin 0) (.fin 1) Examples.IATfail.ag wf wf' h ε {()} count
    admissible c0).2 rfl
  rw [Rf_odrsuw_i_T', Rf_odrsuw_i_T] at h1
  norm_num at h1

open Examples.ICTfail in
theorem odrsuw_o_not_ICT : ¬ (odrsuw_o (K := ℚ)).ICT := by
  intro hax
  have h1 := (hax Examples.IATfail.Sg0 (.fin 0) (.fin 1) Examples.IATfail.ag wf wf' h ε {()} count
    admissible c0).2 rfl
  rw [Rf_odrsuw_o_T', Rf_odrsuw_o_T] at h1
  norm_num at h1

/-! ### (PCont⁺) for the information-set closure and the interior -/

theorem RF.labelClosure_PContPos (R : RF ℚ) (hR : R.PContPos) : R.labelClosure.PContPos :=
  R.labelClosure.PContPos_of_tendsto fun S ag T hT hP ε _ _ p =>
    ⟨Filter.Tendsto.finset_sup'_nhds_apply ⟨∅, Finset.empty_mem_powerset _⟩ fun M _ =>
        (R.tendsto_of_PContPos hR S (agFict ag M) T hT hP ε {none} p).1,
      Filter.Tendsto.finset_sup'_nhds_apply ⟨∅, Finset.empty_mem_powerset _⟩ fun M _ =>
        (R.tendsto_of_PContPos hR S (agFict ag M) T hT hP ε {none} p).2⟩

theorem RF.interior_PContPos (R : RF ℚ) (hR : R.PContPos) : R.interior.PContPos :=
  R.interior.PContPos_of_tendsto fun S ag T hT hP ε _ G p =>
    ⟨Filter.Tendsto.finset_inf'_nhds_apply ⟨∅, Finset.empty_mem_powerset _⟩ fun H _ =>
        (R.tendsto_of_PContPos hR S ag T hT hP ε (G ∪ H) p).1,
      Filter.Tendsto.finset_inf'_nhds_apply ⟨∅, Finset.empty_mem_powerset _⟩ fun H _ =>
        (R.tendsto_of_PContPos hR S ag T hT hP ε (G ∪ H) p).2⟩

theorem odrsuw_i_PContPos : (odrsuw_i ℚ).PContPos := RF.labelClosure_PContPos _ odrsuw_PContPos
theorem odrsuw_o_PContPos : (odrsuw_o (K := ℚ)).PContPos := RF.interior_PContPos _ odrsuw_PContPos

end Responsibility

import Responsibility.Results.OrbitA7
import Responsibility.Results.OrbitB_K
import Responsibility.Results.ICT
import Responsibility.Results.GapsA4
import Responsibility.Results.Open2Easy
import Responsibility.Results.SweepDom
import Responsibility.Results.Gaps233L
import Responsibility.Results.Variant_odrspuw_CI

/-!
# Orbit 10C: failures of variants 10 and 10h transferred from variant 6

Two classes of configurations on which the orbit maximum is variant 6:

* `OrbitA.odrsuw_h_val_eq_odrsuw_C`: well formed, every ambiguity node with at most one successor,
  every multi-action label of the group occurring at most once, one such label, at most two
  actions;
* `OrbitB.odrsuw_h_Rf_eq_odrsuw_of_card`: no multi-action label of the group occurs exactly once,
  and the group owns one label.

In addition `odrsuw ≤ odrsuw_h` everywhere and `odrsuw_h.Rf ≤ 1` on well-formed trees, and `odrspuw_h.Rf =
odrsuw_h.Rf`.  Each witness below is a forward value of variant 6 on trees in these classes (or a
value `1` of variant 6, which the bound `≤ 1` pins), so it is a witness for 10 and 10h:

* **(ICT)** on Choosing probabilities (`Examples.ICTfail`): `1/2` becomes `3/4`; before the pull
  the decision node is complete-information, after it the two copies form one information set;
* **(IOA)** on `Examples.Fig9`: `2/3` (complete information for the group) becomes `1`;
* **(Loc)** on the lone node behind a zero-probability branch (`Examples.ZeroReach.L 0`): `0`
  there, `1` for the node alone;
* **(PContReach)** on the zero-reach tree `Examples.ZeroReach.T p`: at least `1` for `p ∈ (0, 1)`
  (lower bound of variant 6), `0` at `p = 0` (the information set of `i` has two nodes there and
  `i` owns one label).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace OrbitC

open OrbitA OrbitB

variable {I O : Type} [DecidableEq I]

/-- on the complete-information class the forward value of 10 is variant 6's -/
theorem odrsuw_h_Rf_eq_C (S : Sig) (ag : OwnerMap S I) (T : GTree S O ℚ) (ε : Event O) [DecidablePred ε]
    (G : Group I) (hwf : T.WF) (hamb : T.ambLe1 = true) (hci : CIm ag G T)
    (hone : OneMulti ag G T) (htwo : TwoG ag G T) (p : Path T) :
    (odrsuw_h ℚ).Rf S ag T ε G p = (odrsuw (ownerInfos ℚ)).Rf S ag T ε G p :=
  odrsuw_h_val_eq_odrsuw_C (c := Config.mk S ag T ε G p true) hwf hamb hci hone htwo

/-- a forward value `1` of variant 6 is the value of 10 -/
theorem odrsuw_h_Rf_eq_one (S : Sig) (ag : OwnerMap S I) (T : GTree S O ℚ) (ε : Event O) [DecidablePred ε]
    (G : Group I) (hwf : T.WF) (p : Path T) (h : (odrsuw (ownerInfos ℚ)).Rf S ag T ε G p = 1) :
    (odrsuw_h ℚ).Rf S ag T ε G p = 1 :=
  le_antisymm (odrsuw_h_Rf_le_one S ag T ε G hwf p)
    (h ▸ odrsuw_below_odrsuw_h (Config.mk S ag T ε G p true))

/-! ### (ICT) -/

section ict
open Examples.ICTfail

theorem ict_amb : (T (K := ℚ)).ambLe1 = true := rfl
theorem ict_amb' : (T' (K := ℚ)).ambLe1 = true := rfl
theorem ict_ci : CIm Examples.IATfail.ag {()} (T (K := ℚ)) := by
  intro y _ _; cases y with
  | none => decide
  | some k => exact k.elim0
theorem ict_one : OneMulti Examples.IATfail.ag {()} (T (K := ℚ)) := by
  intro y y' _ _ _ _ _ _
  cases y with
  | none => cases y' with
    | none => rfl
    | some k => exact k.elim0
  | some k => exact k.elim0
theorem ict_two : TwoG Examples.IATfail.ag {()} (T (K := ℚ)) := by
  intro y _ _; cases y with
  | none => decide
  | some k => exact k.elim0
theorem ict_kc : KC Examples.IATfail.ag {()} (T' (K := ℚ)) := by
  intro y _ _; cases y with
  | none => decide
  | some k => exact k.elim0
theorem ict_card : (labelsOf (S := Sg) Examples.IATfail.ag ({()} : Finset Unit)).card ≤ 1 := by
  decide

theorem odrsuw_h_ICT_T : (odrsuw_h ℚ).Rf Sg Examples.IATfail.ag T ε {()} (h.back ICTdec.bk c0) = 1/2 :=
  (odrsuw_h_Rf_eq_C _ _ _ _ _ wf ict_amb ict_ci ict_one ict_two _).trans Rf_odrsuw_T

theorem odrsuw_h_ICT_T' : (odrsuw_h ℚ).Rf Sg Examples.IATfail.ag T' ε {()} c0 = 3/4 :=
  (odrsuw_h_Rf_eq_odrsuw_of_card _ _ _ _ _ wf' ict_amb' ict_kc ict_card _).trans Rf_odrsuw_T'

end ict

open Examples.ICTfail in
/-- **odrsuw.h fails (ICT)**: `1/2` becomes `3/4` (Choosing probabilities) -/
theorem odrsuw_h_not_ICT : ¬ (odrsuw_h ℚ).ICT := by
  intro hax
  have h1 := (hax Examples.IATfail.Sg0 (.fin 0) (.fin 1) Examples.IATfail.ag wf wf' h ε {()} count
    admissible c0).2 rfl
  rw [odrsuw_h_ICT_T', odrsuw_h_ICT_T] at h1
  norm_num at h1

open Examples.ICTfail in
/-- **odrspuw.h fails (ICT)** (its forward value is that of 10) -/
theorem odrspuw_h_not_ICT : ¬ (odrspuw_h ℚ).ICT := by
  intro hax
  have h1 := (hax Examples.IATfail.Sg0 (.fin 0) (.fin 1) Examples.IATfail.ag wf wf' h ε {()} count
    admissible c0).2 rfl
  have e1 := odrspuw_h_Rf_eq (K := ℚ) Sg Examples.IATfail.ag T' ε {()} c0
  have e2 := odrspuw_h_Rf_eq (K := ℚ) Sg Examples.IATfail.ag T ε {()} (h.back ICTdec.bk c0)
  rw [e1, e2, odrsuw_h_ICT_T', odrsuw_h_ICT_T] at h1
  norm_num at h1

/-! ### (IOA) -/

section ioa
open Examples.Fig9

theorem ioa_ci : CIm ag {1} (To (K := ℚ)) := by
  intro y hy _; fin_cases y
  · exact absurd hy (by decide)
  · decide +kernel
theorem ioa_one : OneMulti ag {1} (To (K := ℚ)) := by
  intro y y' hy hy' _ _ _ _
  have e : ∀ z : Fin 2, ag z ∈ ({1} : Finset (Fin 2)) → z = 1 := by decide
  rw [e y hy, e y' hy']
theorem ioa_two : TwoG ag {1} (To (K := ℚ)) := by
  intro y _ _; fin_cases y <;> decide +kernel

theorem odrsuw_h_To : (odrsuw_h ℚ).Rf Sg ag To ε {1} (ho.back IOA.bk .here) = 2/3 :=
  (odrsuw_h_Rf_eq_C _ _ _ _ _ wfo rfl ioa_ci ioa_one ioa_two _).trans Rf_odrsuw_To

theorem odrsuw_h_To' : (odrsuw_h ℚ).Rf Sg ag To' ε {1} .here = 1 :=
  odrsuw_h_Rf_eq_one _ _ _ _ _ wfo' _ Rf_odrsuw_To'

end ioa

/-- **odrsuw.h fails H&H's (IOA)** (`Examples.Fig9`: `2/3` becomes `1`) -/
theorem odrsuw_h_not_IOA : ¬ (odrsuw_h ℚ).IOA := not_IOA_of_values _ odrsuw_h_To' odrsuw_h_To

/-- **odrspuw.h fails H&H's (IOA)** -/
theorem odrspuw_h_not_IOA : ¬ (odrspuw_h ℚ).IOA :=
  not_IOA_of_values _ ((odrspuw_h_Rf_eq _ _ _ _ _ _).trans odrsuw_h_To')
    ((odrspuw_h_Rf_eq _ _ _ _ _ _).trans odrsuw_h_To)

/-! ### (Loc) and (PContReach) on the zero-reach trees -/

section zero
open Examples Examples.ZeroReach

theorem L_ci : CIm ag G (L (0 : ℚ)) := by
  intro y _ _; fin_cases y <;> decide +kernel
theorem L_one : OneMulti ag G (L (0 : ℚ)) := by
  intro y y' hy hy' _ _ _ _
  have e : ∀ z : Sg.Y, ag z ∈ G → z = some 0 := by decide
  rw [e y hy, e y' hy']
theorem L_two : TwoG ag G (L (0 : ℚ)) := by
  intro y _ _; fin_cases y <;> decide +kernel

theorem odrsuw_h_L0 : (odrsuw_h ℚ).Rf Sg ag (L (0 : ℚ)) MinProb.ε G (vU1L (0 : ℚ)) =
    (odrsuw (ownerInfos ℚ)).Rf Sg ag (L (0 : ℚ)) MinProb.ε G (vU1L (0 : ℚ)) :=
  odrsuw_h_Rf_eq_C _ _ _ _ _ (wfL 0 le_rfl zero_le_one) rfl L_ci L_one L_two _

theorem odrsuw_L0 : (odrsuw (ownerInfos ℚ)).Rf Sg ag (L (0 : ℚ)) MinProb.ε G (vU1L (0 : ℚ)) = 0 := by decide +kernel
theorem odrsuw_U1 : (odrsuw (ownerInfos ℚ)).Rf Sg ag U1 MinProb.ε G .here = 1 := by decide +kernel
theorem wfU1 : (U1 : GTree Sg (Fin 6) ℚ).WF := by decide +kernel

theorem odrsuw_h_U1 : (odrsuw_h ℚ).Rf Sg ag U1 MinProb.ε G .here = 1 :=
  odrsuw_h_Rf_eq_one _ _ _ _ _ wfU1 _ odrsuw_U1

theorem T0_kc : KC ag G (T (0 : ℚ)) := by
  intro y hy _; fin_cases y
  · exact absurd hy (by decide)
  · decide +kernel
theorem T0_card : (labelsOf (S := Sg) ag G).card ≤ 1 := by decide

theorem odrsuw_h_T0 : (odrsuw_h ℚ).Rf Sg ag (T (0 : ℚ)) MinProb.ε G (vu2 (0 : ℚ)) = 0 :=
  (odrsuw_h_Rf_eq_odrsuw_of_card _ _ _ _ _ (wfT 0 le_rfl zero_le_one) rfl T0_kc T0_card _).trans
    odrsuw_zeroReach_zero

theorem odrsuw_h_T_lower (p : ℚ) (hp0 : 0 < p) (hp1 : p < 1) :
    1 ≤ (odrsuw_h ℚ).Rf Sg ag (T p) MinProb.ε G (vu2 p) :=
  (odrsuw_zeroReach_lower p hp0 hp1).trans (odrsuw_below_odrsuw_h (Config.mk Sg ag (T p) MinProb.ε G (vu2 p) true))

end zero

open Examples Examples.ZeroReach in
/-- **odrsuw.h fails (Loc)**: the lone node behind a zero-probability branch gets `0`, the
node alone `1` -/
theorem odrsuw_h_not_Loc : ¬ (odrsuw_h ℚ).Loc := not_Loc_of_zeroReach _ (by rw [odrsuw_h_L0, odrsuw_L0, odrsuw_h_U1]; norm_num)

open Examples Examples.ZeroReach in
/-- **odrspuw.h fails (Loc)** -/
theorem odrspuw_h_not_Loc : ¬ (odrspuw_h ℚ).Loc := not_Loc_of_zeroReach _ (by
  rw [odrspuw_h_Rf_eq Sg ag (L (0 : ℚ)) MinProb.ε G (vU1L (0 : ℚ)), odrspuw_h_Rf_eq Sg ag U1 MinProb.ε G .here,
    odrsuw_h_L0, odrsuw_L0, odrsuw_h_U1]; norm_num)

open Examples Examples.ZeroReach in
/-- **odrsuw.h fails (PContReach)** (zero-reach tree: `≥ 1` for `p ∈ (0, 1)`, `0` at `p = 0`) -/
theorem odrsuw_h_not_PContReach : ¬ (odrsuw_h ℚ).PContReach := fun hR =>
  not_PContReach_of_values (odrsuw_h ℚ) hR 1 one_pos odrsuw_h_T_lower odrsuw_h_T0.le

open Examples Examples.ZeroReach in
/-- **odrspuw.h fails (PContReach)** -/
theorem odrspuw_h_not_PContReach : ¬ (odrspuw_h ℚ).PContReach := fun hR =>
  not_PContReach_of_values (odrspuw_h ℚ) hR 1 one_pos
    (fun p hp0 hp1 => by
      rw [odrspuw_h_Rf_eq Sg ag (T p) MinProb.ε G (vu2 p)]; exact odrsuw_h_T_lower p hp0 hp1)
    (by rw [odrspuw_h_Rf_eq Sg ag (T (0 : ℚ)) MinProb.ε G (vu2 (0 : ℚ)), odrsuw_h_T0])

/-! ### Variant 8 below 10: the fictitious groups are on the orbit

`(ag, G)` is renamed (an (OwnOnly) move) to the agents "one per label" with the group's labels,
passed to a subgroup `M` of labels (GSM), and renamed again to `agFict ag M` with `{none}`. -/

theorem deriv_fict {S : Sig} (ag : OwnerMap S I) {T : GTree S O K} (hT : T.WF) (ε : Event O)
    [DecidablePred ε] (G : Group I) {M : Finset S.Y} (hM : M ⊆ labelsOf ag G) (p : Path T)
    (b : Bool) :
    Deriv (Config.mk S ag T ε G p b) (Config.mk S (agFict ag M) T ε {none} p b) := by
  have h1 : OrbitStep (Config.mk S ag T ε G p b) (Config.mk S (fun y : S.Y => y) T ε (labelsOf ag G) p b) :=
    OrbitStep.eq (EqStep.own S ag (fun y : S.Y => y) T ε G (labelsOf ag G)
      (fun y => mem_labelsOf.symm) p b)
  have h2 : OrbitStep (Config.mk S (fun y : S.Y => y) T ε (labelsOf ag G) p b)
      (Config.mk S (fun y : S.Y => y) T ε M p b) :=
    OrbitStep.sub S (fun y : S.Y => y) T hT ε (labelsOf ag G) M hM p b
  have h3 : OrbitStep (Config.mk S (fun y : S.Y => y) T ε M p b)
      (Config.mk S (agFict ag M) T ε {none} p b) :=
    OrbitStep.eq (EqStep.own S (fun y : S.Y => y) (agFict ag M) T ε M {none}
      (fun y => by simp [agFict]) p b)
  exact ((Deriv.single h1).trans (Deriv.single h2)).trans (Deriv.single h3)

theorem odrsuw_i_le_odrsuw_h_Rb {S : Sig} (ag : OwnerMap S I) {T : GTree S O K} (hT : T.WF) (ε : Event O)
    [DecidablePred ε] (G : Group I) (p : Path T) :
    (odrsuw_i K).Rb S ag T ε G p ≤ (odrsuw_h K).Rb S ag T ε G p :=
  Finset.sup'_le ⟨∅, Finset.empty_mem_powerset _⟩ _ fun M hM =>
    le_odrsuw_h_of_deriv (deriv_fict ag hT ε G (Finset.mem_powerset.1 hM) p false)

theorem odrsuw_i_le_odrsuw_h_Rf {S : Sig} (ag : OwnerMap S I) {T : GTree S O K} (hT : T.WF) (ε : Event O)
    [DecidablePred ε] (G : Group I) (p : Path T) :
    (odrsuw_i K).Rf S ag T ε G p ≤ (odrsuw_h K).Rf S ag T ε G p :=
  Finset.sup'_le ⟨∅, Finset.empty_mem_powerset _⟩ _ fun M hM =>
    le_odrsuw_h_of_deriv (deriv_fict ag hT ε G (Finset.mem_powerset.1 hM) p true)

/-- on a tree with complete information variant 8 lies below 10h as well (6h = 6 there) -/
theorem odrsuw_i_le_odrspuw_h_Rb_ci {S : Sig} (ag : OwnerMap S I) {T : GTree S O K} (hT : T.WF) (ε : Event O)
    [DecidablePred ε] (G : Group I) (hc : ∀ y, T.countLabel y ≤ 1) (p : Path T) :
    (odrsuw_i K).Rb S ag T ε G p ≤ (odrspuw_h K).Rb S ag T ε G p :=
  Finset.sup'_le ⟨∅, Finset.empty_mem_powerset _⟩ _ fun M hM => by
    have e : (odrsuw (ownerInfos K)).Rb S (agFict ag M) T ε {none} p =
        (odrspuw (ownerInfos K)).Rb S (agFict ag M) T ε {none} p :=
      (Rb_odrspuw_eq_Rb_odrsuw_of_complete (agFict ag M) {none} ε hT (fun y _ => hc y) p).symm
    rw [e]
    exact le_odrspuw_h_of_deriv (deriv_fict ag hT ε G (Finset.mem_powerset.1 hM) p false)

/-! ### (NSRrob), (DomZeroCI): the hand-over tree with `j` merged into `i` -/

section merged
open Examples RF.ShootIAT GSMlimit NSRweak

theorem odrsuw_h_merged_o1 : 1 ≤ (odrsuw_h ℚ).Rb S'' NSRweak.agM V ε' {false} o1 :=
  odrsuw_i_merged_o1 ▸ odrsuw_i_le_odrsuw_h_Rb NSRweak.agM wfV ε' {false} o1

theorem odrspuw_h_merged_o1 : 1 ≤ (odrspuw_h ℚ).Rb S'' NSRweak.agM V ε' {false} o1 :=
  odrsuw_i_merged_o1 ▸ odrsuw_i_le_odrspuw_h_Rb_ci NSRweak.agM wfV ε' {false}
    (fun y => complete y (Finset.mem_univ _)) o1

end merged

open Examples RF.ShootIAT GSMlimit NSRweak in
/-- a function charging the merged agent at least `1` at "go, safe" fails (NSRrob) -/
theorem not_NSRrob_of_merged (R : RF ℚ) (h1 : 1 ≤ R.Rb S'' NSRweak.agM V ε' {false} o1) :
    ¬ R.NSRrob := by
  intro h
  have hsafe : SafeFor NSRweak.agM (V (K := ℚ)) ε' {false} σV := by
    unfold SafeFor
    exact Path.forall_of_all (by decide +kernel)
  have := h S'' NSRweak.agM V wfV ε' {false} (fun y _ => complete y (Finset.mem_univ _)) σV
    ⟨hsafe, fun i hi => by rw [Finset.mem_singleton.1 hi]; exact hsafe⟩ o1 rfl (by decide +kernel)
  rw [this] at h1
  norm_num at h1

open Examples RF.ShootIAT GSMlimit NSRweak in
/-- and (DomZeroCI) -/
theorem not_DomZeroCI_of_merged (R : RF ℚ) (h1 : 1 ≤ R.Rb S'' NSRweak.agM V ε' {false} o1) :
    ¬ R.DomZeroCI := by
  intro h
  have := h S'' NSRweak.agM V wfV ε' {false} (fun y _ => complete y (Finset.mem_univ _)) σV
    (fun H hH hne => by
      rw [(Finset.Nonempty.subset_singleton_iff hne).1 hH]
      exact rootDom_of_check (by decide +kernel)) o1 rfl (by decide +kernel)
  rw [this] at h1
  norm_num at h1

/-- **odrsuw.h fails (NSRrob)** -/
theorem odrsuw_h_not_NSRrob : ¬ (odrsuw_h ℚ).NSRrob := not_NSRrob_of_merged _ odrsuw_h_merged_o1
/-- **odrspuw.h fails (NSRrob)** -/
theorem odrspuw_h_not_NSRrob : ¬ (odrspuw_h ℚ).NSRrob := not_NSRrob_of_merged _ odrspuw_h_merged_o1
/-- **odrsuw.h fails (DomZeroCI)** -/
theorem odrsuw_h_not_DomZeroCI : ¬ (odrsuw_h ℚ).DomZeroCI := not_DomZeroCI_of_merged _ odrsuw_h_merged_o1
/-- **odrspuw.h fails (DomZeroCI)** -/
theorem odrspuw_h_not_DomZeroCI : ¬ (odrspuw_h ℚ).DomZeroCI := not_DomZeroCI_of_merged _ odrspuw_h_merged_o1

end OrbitC

end Responsibility

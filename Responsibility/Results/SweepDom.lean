import Responsibility.Results.RecallDom
import Responsibility.Results.Cap

/-!
# Sweep: (DomZero-ci) for odrsuw, odrsuw.t and the caps; (PContReach) for odrsuw

**(DomZero-ci)** (`RF.DomZeroCI`, `Results/RecallDom.lean`).  Under complete information of the
group, odrsuw and eodpsuw agree (`eodpsuw_eq_odrsuw_of_ci`), so odrsuw inherits eodpsuw's
(DomZero-ci) (`odrsuw_DomZeroCI`).  The fictitious groups of the atom closure own subsets of the
group's labels, so they have complete information too, and odrsuw.t equals eodpsuw.t there
(`odrsuw_t_eq_eodpsuw_t_of_ci`): `odrsuw_t_DomZeroCI`.  (odrsuw and odrsuw.t fail the perfect-group-recall
form, `odrsuw_not_DomZeroPGR`, `odrsuw_t_not_DomZeroPGR`.)  A pointwise map with `f 0 = 0` keeps
(DomZero-ci) and (DomZero-pgr) (`RF.map_DomZeroCI`, `RF.map_DomZeroPGR`), so the three caps
have it (`odrsuw_tv_DomZeroCI`, `eodpsuw_tv_DomZeroCI`, `eodksuw_tv_DomZeroCI`), and eodpsuw.tv and
eodksuw.tv also the perfect-group-recall form (`eodpsuw_tv_DomZeroPGR`, `eodksuw_tv_DomZeroPGR`).

**(PContReach)** fails for odrsuw (`odrsuw_not_PContReach`): the witness of `odrsuw_t_not_PContReach`
(`Results/Cap.lean`) is variant 6's own (`odrsuw_zeroReach_lower`, `odrsuw_zeroReach_zero`).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **odrsuw has (DomZero-ci)**: under complete information it is eodpsuw -/
theorem odrsuw_DomZeroCI : (odrsuw (ownerInfos K)).DomZeroCI := by
  intro I O _ S ag T hT ε _ G hci σ hσ q hq hf
  rw [← (eodpsuw_eq_odrsuw_of_ci S ag T hT ε G hci q).1]
  exact candidates_DomZeroCI.1 S ag T hT ε G hci σ hσ q hq hf

/-- under complete information of the group, odrsuw.t is eodpsuw.t -/
theorem odrsuw_t_eq_eodpsuw_t_of_ci {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (hT : T.WF) (ε : Event O) [DecidablePred ε] (G : Group I)
    (hci : ∀ y, ag y ∈ G → T.countLabel y ≤ 1) (p : Path T) :
    (odrsuw_t K).Rb S ag T ε G p = (eodpsuw_t K).Rb S ag T ε G p ∧ (odrsuw_t K).Rf S ag T ε G p = (eodpsuw_t K).Rf S ag T ε G p := by
  have hci' : ∀ M ∈ atomSets ag T G, ∀ y, agFict ag M y ∈ ({none} : Finset (Option I)) →
      T.countLabel y ≤ 1 := fun M hM y hy =>
    hci y (mem_labelsOf.1 ((mem_atomSets.1 hM).1 ((agFict_mem_iff ag M y).1 hy)))
  constructor
  · exact Finset.sup'_congr ⟨∅, empty_mem_atomSets ag T G⟩ rfl fun M hM =>
      ((eodpsuw_eq_odrsuw_of_ci S (agFict ag M) T hT ε {none} (hci' M hM) p).1).symm
  · exact Finset.sup'_congr ⟨∅, empty_mem_atomSets ag T G⟩ rfl fun M hM =>
      ((eodpsuw_eq_odrsuw_of_ci S (agFict ag M) T hT ε {none} (hci' M hM) p).2).symm

/-- **odrsuw.t has (DomZero-ci)** -/
theorem odrsuw_t_DomZeroCI : (odrsuw_t K).DomZeroCI := by
  intro I O _ S ag T hT ε _ G hci σ hσ q hq hf
  rw [(odrsuw_t_eq_eodpsuw_t_of_ci S ag T hT ε G hci q).1]
  exact candidates_DomZeroCI.2.1 S ag T hT ε G hci σ hσ q hq hf

/-- a pointwise map with `f 0 = 0` keeps (DomZero-ci) -/
theorem RF.map_DomZeroCI (R : RF K) (f : K → K) (hf0 : f 0 = 0) (h : R.DomZeroCI) :
    (R.map f).DomZeroCI := fun S ag T hT ε _ G hci σ hσ q hq hf => by
  show f (R.Rb S ag T ε G q) = 0
  rw [h S ag T hT ε G hci σ hσ q hq hf, hf0]

/-- and (DomZero-pgr) -/
theorem RF.map_DomZeroPGR (R : RF K) (f : K → K) (hf0 : f 0 = 0) (h : R.DomZeroPGR) :
    (R.map f).DomZeroPGR := fun S ag T hT ε _ G hpgr σ hσ q hq hf => by
  show f (R.Rb S ag T ε G q) = 0
  rw [h S ag T hT ε G hpgr σ hσ q hq hf, hf0]

theorem odrsuw_tv_DomZeroCI : (odrsuw_tv ℚ).DomZeroCI :=
  RF.map_DomZeroCI (odrsuw_t ℚ) (fun x => min x 1) (by norm_num) odrsuw_t_DomZeroCI
theorem eodpsuw_tv_DomZeroCI : (eodpsuw_tv ℚ).DomZeroCI :=
  RF.map_DomZeroCI (eodpsuw_t ℚ) (fun x => min x 1) (by norm_num) candidates_DomZeroCI.2.1
theorem eodksuw_tv_DomZeroCI : (eodksuw_tv ℚ).DomZeroCI :=
  RF.map_DomZeroCI (eodksuw_t ℚ) (fun x => min x 1) (by norm_num) candidates_DomZeroCI.2.2.2
theorem eodpsuw_tv_DomZeroPGR : (eodpsuw_tv ℚ).DomZeroPGR :=
  RF.map_DomZeroPGR (eodpsuw_t ℚ) (fun x => min x 1) (by norm_num) eodpsuw_t_DomZeroPGR
theorem eodksuw_tv_DomZeroPGR : (eodksuw_tv ℚ).DomZeroPGR :=
  RF.map_DomZeroPGR (eodksuw_t ℚ) (fun x => min x 1) (by norm_num) eodksuw_t_DomZeroPGR

open Examples Examples.ZeroReach in
/-- **odrsuw fails (PContReach)** -/
theorem odrsuw_not_PContReach : ¬ (odrsuw (ownerInfos ℚ)).PContReach := fun hR =>
  not_PContReach_of_values (odrsuw (ownerInfos ℚ)) hR 1 one_pos
    (fun p hp0 hp1 => odrsuw_zeroReach_lower p hp0 hp1) odrsuw_zeroReach_zero.le

end Responsibility

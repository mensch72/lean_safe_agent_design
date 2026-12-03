import Responsibility.Results.Cap

/-!
# (GSA) fails for the capped closures; PLW = eodpsuw = odrsuw without chance splits

**Agreement.**  On a well-formed tree in which no chance node has one label below two of its
children (`GTree.noChanceSplit`) and the nodes of each label have one path probability, every
cell has at most one member, of that probability, so PLW's memberships are crisp and PLW =
eodpsuw = odrsuw for every group (`eodksuw_eq_odrsuw_of_ncs`); hence PLW.t = eodpsuw.t = odrsuw.t
(`eodksuw_t_eq_odrsuw_t_of_ncs`).  This extends `eodksuw_eq_eodpsuw_of_noChance` to trees with chance nodes
below the information sets.

**(GSA) for the caps.**  The (GSA) witness of `Results/WeightedFail.lean`
(`Examples.GSAfail`, values `1`, `0`, `2`) does not survive the cap (`1 ≤ 1 + 0`).  Here each
harmful outcome is replaced by a fair coin (harm or no harm): `j` chooses between two copies
of `i`'s information set, and at "`j`: x, `i`: y, x, harm" the values are `1/2` (`{i}`), `0`
(`{j}`) and `1` (`{i, j}`) for odrsuw.t, eodpsuw.t and PLW.t, so the caps odrsuw.tv,
eodpsuw.tv and PLW.tv violate (GSA) (`1 > 1/2 + 0`).
-/

namespace Responsibility

section agree
variable {I O : Type} [DecidableEq I] {S : Sig}

/-- with no chance split and one path probability per label, PLW's memberships are crisp -/
theorem crispAt_of_ncs (ag : OwnerMap S I) (G : Group I) {T : GTree S O ℚ} (hT : T.WF)
    (hc : T.noChanceSplit = true)
    (hpr : ∀ y, ∀ q ∈ positionsWithLabel y T, ∀ q' ∈ positionsWithLabel y T, q.prob = q'.prob)
    (p : Path T) : CrispAt ownerInfo ag G p :=
  crispAt_of_single ownerInfo ag G p.prob
    (fun τ h r => cellE_single_of_noChanceSplit ag G hT hc τ h r p)
    fun τ h r q hq => by
      rcases (mem_ownerInfo_cls_iff ag G p q).1 ((mem_cellE ownerInfo ag G).1 hq).1 with
        rfl | ⟨y, hp, hy⟩
      · rfl
      · exact hpr y q ((mem_positionsWithLabel y q).2 hy) p ((mem_positionsWithLabel y p).2 hp)

/-- **PLW = eodpsuw = odrsuw** without chance splits and with one path probability per label -/
theorem eodksuw_eq_odrsuw_of_ncs (S : Sig) (ag : OwnerMap S I) (T : GTree S O ℚ) (hT : T.WF)
    (hc : T.noChanceSplit = true)
    (hpr : ∀ y, ∀ q ∈ positionsWithLabel y T, ∀ q' ∈ positionsWithLabel y T, q.prob = q'.prob)
    (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) :
    (eodksuw (ownerInfos ℚ)).Rb S ag T ε G p = (odrsuw (ownerInfos ℚ)).Rb S ag T ε G p ∧
      (eodksuw (ownerInfos ℚ)).Rf S ag T ε G p = (odrsuw (ownerInfos ℚ)).Rf S ag T ε G p := by
  have e := eodpsuw_eq_odrsuw_of_noChanceSplit S ag T hT hc ε G p
  refine ⟨Eq.trans ?_ e.1, Eq.trans ?_ e.2⟩
  · exact Rb_eodksuw_eq_of_crisp ownerInfo ag G ε (fun q _ => crispAt_of_ncs ag G hT hc hpr q) p
  · exact Rf_eodksuw_eq_of_crisp ownerInfo ag G ε (crispAt_of_ncs ag G hT hc hpr p)

/-- and PLW.t = odrsuw.t (= eodpsuw.t, `eodpsuw_t_eq_odrsuw_t_of_noChanceSplit`) -/
theorem eodksuw_t_eq_odrsuw_t_of_ncs (S : Sig) (ag : OwnerMap S I) (T : GTree S O ℚ) (hT : T.WF)
    (hc : T.noChanceSplit = true)
    (hpr : ∀ y, ∀ q ∈ positionsWithLabel y T, ∀ q' ∈ positionsWithLabel y T, q.prob = q'.prob)
    (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) :
    (eodksuw_t ℚ).Rb S ag T ε G p = (odrsuw_t ℚ).Rb S ag T ε G p ∧ (eodksuw_t ℚ).Rf S ag T ε G p = (odrsuw_t ℚ).Rf S ag T ε G p := by
  refine ⟨Finset.sup'_congr ⟨∅, empty_mem_atomSets ag T G⟩ rfl fun M _ => ?_,
    Finset.sup'_congr ⟨∅, empty_mem_atomSets ag T G⟩ rfl fun M _ => ?_⟩
  · exact (eodksuw_eq_odrsuw_of_ncs S (agFict ag M) T hT hc hpr ε {none} p).1
  · exact (eodksuw_eq_odrsuw_of_ncs S (agFict ag M) T hT hc hpr ε {none} p).2

end agree

namespace Examples.GSAcoin

/-- labels `0` (`j`'s root), `1` (`i`'s information set), `2`, `3` (`i` below it) -/
abbrev Sg : Sig := { Y := Fin 4, ys := [0, 1, 2, 3], mem_ys := by decide, act := fun _ => .fin 1 }

/-- agents: `0` is `i`, `1` is `j` -/
def ag : Sg.Y → Fin 2 := ![1, 0, 0, 0]

def ε (b : Bool) : Prop := b = true
instance : DecidablePred ε := fun b => inferInstanceAs (Decidable (b = true))

/-- a fair coin: harm or no harm -/
def K : GTree Sg Bool ℚ := .chance (.fin 1) ![1 / 2, 1 / 2] ![.outcome true, .outcome false]

/-- `Examples.GSAfail` with every harmful outcome replaced by `K` -/
def T : GTree Sg Bool ℚ :=
  .decision 0 ![.decision 1 ![.outcome false, .decision 2 ![K, .outcome false]],
    .decision 1 ![.decision 3 ![K, .outcome false], K]]

/-- `j`: x, `i`: y, x, harm -/
def o5 : Path T := .cons (.dec 0) (.cons (.dec 1) (.cons (.dec 0) (.cons (.chn 0) .here)))

def Gi : Finset (Fin 2) := {0}
def Gj : Finset (Fin 2) := {1}

theorem wf : T.WF := by decide +kernel
theorem ncs : T.noChanceSplit = true := by decide +kernel
theorem hpr :
    ∀ y, ∀ q ∈ positionsWithLabel y T, ∀ q' ∈ positionsWithLabel y T, q.prob = q'.prob := by
  decide +kernel

theorem odrsuw_t_i : (odrsuw_t ℚ).Rb Sg ag T ε Gi o5 = 1 / 2 := by decide +kernel
theorem odrsuw_t_j : (odrsuw_t ℚ).Rb Sg ag T ε Gj o5 = 0 := by decide +kernel
theorem odrsuw_t_ij : (odrsuw_t ℚ).Rb Sg ag T ε (Gi ∪ Gj) o5 = 1 := by decide +kernel

theorem eodpsuw_t_i : (eodpsuw_t ℚ).Rb Sg ag T ε Gi o5 = 1 / 2 :=
  (eodpsuw_t_eq_odrsuw_t_of_noChanceSplit Sg ag T wf ncs ε Gi o5).1.trans odrsuw_t_i
theorem eodpsuw_t_j : (eodpsuw_t ℚ).Rb Sg ag T ε Gj o5 = 0 :=
  (eodpsuw_t_eq_odrsuw_t_of_noChanceSplit Sg ag T wf ncs ε Gj o5).1.trans odrsuw_t_j
theorem eodpsuw_t_ij : (eodpsuw_t ℚ).Rb Sg ag T ε (Gi ∪ Gj) o5 = 1 :=
  (eodpsuw_t_eq_odrsuw_t_of_noChanceSplit Sg ag T wf ncs ε _ o5).1.trans odrsuw_t_ij
theorem eodksuw_t_i : (eodksuw_t ℚ).Rb Sg ag T ε Gi o5 = 1 / 2 :=
  (eodksuw_t_eq_odrsuw_t_of_ncs Sg ag T wf ncs hpr ε Gi o5).1.trans odrsuw_t_i
theorem eodksuw_t_j : (eodksuw_t ℚ).Rb Sg ag T ε Gj o5 = 0 :=
  (eodksuw_t_eq_odrsuw_t_of_ncs Sg ag T wf ncs hpr ε Gj o5).1.trans odrsuw_t_j
theorem eodksuw_t_ij : (eodksuw_t ℚ).Rb Sg ag T ε (Gi ∪ Gj) o5 = 1 :=
  (eodksuw_t_eq_odrsuw_t_of_ncs Sg ag T wf ncs hpr ε _ o5).1.trans odrsuw_t_ij

/-- a cap whose base has the values `1/2`, `0`, `1` violates (GSA) -/
theorem not_GSA_cap (R : RF ℚ) (h1 : R.Rb Sg ag T ε Gi o5 = 1 / 2) (h2 : R.Rb Sg ag T ε Gj o5 = 0)
    (h3 : R.Rb Sg ag T ε (Gi ∪ Gj) o5 = 1) : ¬ R.cap.GSA := fun h => by
  have e := (h Sg ag T wf ε Gi Gj o5).1
  change min (R.Rb Sg ag T ε (Gi ∪ Gj) o5) 1 ≤
    min (R.Rb Sg ag T ε Gi o5) 1 + min (R.Rb Sg ag T ε Gj o5) 1 at e
  rw [h1, h2, h3] at e
  norm_num at e

end Examples.GSAcoin

open Examples.GSAcoin in
/-- **odrsuw.tv violates (GSA)** -/
theorem odrsuw_tv_not_GSA : ¬ (odrsuw_tv ℚ).GSA := not_GSA_cap _ odrsuw_t_i odrsuw_t_j odrsuw_t_ij

open Examples.GSAcoin in
/-- **eodpsuw.tv violates (GSA)** -/
theorem eodpsuw_tv_not_GSA : ¬ (eodpsuw_tv ℚ).GSA := not_GSA_cap _ eodpsuw_t_i eodpsuw_t_j eodpsuw_t_ij

open Examples.GSAcoin in
/-- **PLW.tv violates (GSA)** -/
theorem eodksuw_tv_not_GSA : ¬ (eodksuw_tv ℚ).GSA := not_GSA_cap _ eodksuw_t_i eodksuw_t_j eodksuw_t_ij

end Responsibility

import Responsibility.Results.RecallPAMt

/-!
# Round 4 (agent C): (PAMci) for variant 8 (odrsuw.i)

`RF.labelClosure_PAMci`: the label closure of a function with (OccOnly), (PAMci) and the
outsiders' form (PAMoutci) has (PAMci), as the atom closure does (`RF.atomClosure_PAMci`), and
more simply: under complete information a set of labels of the new tree is the image of a set
of labels of the old tree (the rewritten node's label `none` standing for `y`), and the
fictitious group owning it either owns the rewritten node (PAMci) or not (PAMoutci).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {S : Sig} {O : Type} {ι : Ix}

namespace RF

theorem labelClosure_PAMci (R : RF K) (hO : R.OccOnly) (hP : R.PAMci) (hQ : R.PAMoutci) :
    R.labelClosure.PAMci := by
  intro I O _ S ι ag y T T' hT hT' h ε _ G q hlab hpos hy hc1 hU r hr
  classical
  have hUT : UniqM (fun _ => True) T := UniqM.of_countLabel fun z _ => hU z
  have H0 := RecallPAMt.CAM.some_y_not_mem h q hlab hpos hUT
  refine R.labelClosure_Rb_le _ T' ε fun M' hM' => ?_
  let M : Finset S.Y := (labelsOf ag G).filter fun z => if z = y then none ∈ M' else some z ∈ M'
  have hM : M ⊆ labelsOf ag G := Finset.filter_subset _ _
  have hkey : ∀ z' ∈ T'.decLabels, (agFict (fun z : Option S.Y => z.elim (ag y) ag) M' z' ∈
      ({none} : Finset (Option I)) ↔ Responsibility.CAM.ag' (agFict ag M) y z' ∈ ({none} : Finset (Option I))) := by
    intro z' hz'
    rw [agFict_mem_iff]
    cases z' with
    | none =>
      show none ∈ M' ↔ agFict ag M y ∈ ({none} : Finset (Option I))
      rw [agFict_mem_iff]
      simp only [M, Finset.mem_filter, mem_labelsOf]
      exact ⟨fun h' => ⟨hy, h'⟩, fun h' => h'.2⟩
    | some z =>
      show some z ∈ M' ↔ agFict ag M z ∈ ({none} : Finset (Option I))
      rw [agFict_mem_iff]
      have hzy : z ≠ y := fun e => H0 (e ▸ hz')
      simp only [M, Finset.mem_filter, mem_labelsOf, if_neg hzy]
      refine ⟨fun h' => ⟨?_, h'⟩, fun h' => h'.2⟩
      have := mem_labelsOf.1 (hM' h')
      exact this
  have o := (hO _ (agFict (fun z : Option S.Y => z.elim (ag y) ag) M') (CAM.ag' (agFict ag M) y) T' ε
    {none} {none} hkey (q.append r)).1
  rw [o]
  refine le_trans ?_ (R.le_labelClosure_Rb ag T ε hM _)
  by_cases hyM : y ∈ M
  · exact hP S ι (agFict ag M) y hT hT' h ε {none} q hlab hpos ((agFict_mem_iff ag M y).2 hyM) hc1 hU r hr
  · exact hQ S ι (agFict ag M) y hT hT' h ε {none} q hlab hpos
      (fun h' => hyM ((agFict_mem_iff ag M y).1 h')) hc1 hU r hr

end RF

/-- **6^n = variant 8 has (PAMci)** -/
theorem odrsuw_i_PAMci : (odrsuw_i K).PAMci := RF.labelClosure_PAMci _ odrsuw_occOnly odrsuw_PAMci odrsuw_PAMoutci

end Responsibility

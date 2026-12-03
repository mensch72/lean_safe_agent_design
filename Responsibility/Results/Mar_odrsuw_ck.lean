import Responsibility.Results.Sweep12R
import Responsibility.Results.B6nrv

/-!
# (MAR) for odrsuw.ck (7mn)

In Fig. 1(d) (`Examples.Multiple.T p`) the two labels of `i` are nested, so they form one
atom: the atom maximum is the (NUR)-corrected variant 6 for the whole group (`atomMax_Rb_oneAtom`).
Rescuing at the first node is safe and, under complete information, variant 6 charges its only
outcome `0` (`odrsuw_NSR`), so nothing is unavoidable and the correction removes nothing
(`Multiple.unavoidable_odrsuw`).  Hence odrsuw.ck takes odrsuw's values there, and (MAR) passes from
odrsuw (`odrsuw_MAR`): `odrsuw_ck_MAR`.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace RF

variable (R : RF ℚ)

/-- if the group's labels form one atom, the atom maximum is the base for the group -/
theorem atomMax_Rb_oneAtom (hO : R.OwnOnly) (hT : R.Tame) {I O : Type} [DecidableEq I]
    {S : Sig} (ag : OwnerMap S I) (T : GTree S O ℚ) (ε : Event O) [DecidablePred ε] {G : Group I}
    (h1 : ∀ y ∈ labelsOf ag G, atomOf ag T G y = labelsOf ag G) (p : Path T) :
    R.atomMax.Rb S ag T ε G p = R.Rb S ag T ε G p := by
  have e := hO S (agFict ag (labelsOf ag G)) ag T ε {none} G
    (fun y => by rw [agFict_mem_iff, mem_labelsOf]) p
  have e0 := hO S (agFict ag ∅) ag T ε {none} ∅
    (fun y => by rw [agFict_mem_iff]; simp) p
  refine le_antisymm (R.atomMax_Rb_le ag T ε fun M hM => ?_) ?_
  · rcases mem_atomFam.1 hM with rfl | ⟨y, hy, rfl⟩
    · rw [e0.1, hT.Rb_empty]; exact hT.Rb_nonneg _ _ _ _ _ _
    · rw [h1 y hy, e.1]
  · rw [← e.1]
    rcases (labelsOf ag G).eq_empty_or_nonempty with he | ⟨y, hy⟩
    · exact R.le_atomMax_Rb ag T ε (he ▸ empty_mem_atomFam) p
    · exact R.le_atomMax_Rb ag T ε (mem_atomFam.2 (Or.inr ⟨y, hy, h1 y hy⟩)) p

end RF

namespace Examples.Multiple

theorem wf_of (p : ℚ) (hp : 0 ≤ p) (hp1 : p ≤ 1) : (T p).WF := by
  have h1 : 0 ≤ 1 - p := by linarith
  simp [T, TK, GTree.WF, GTree.wfB, GTree.countLabel, positionsWithLabel, Ix.elems, List.finRange,
    hp, h1]
  exact ⟨rfl, rfl⟩

theorem ci (p : ℚ) : ∀ y, ag y ∈ G → (T p).countLabel y ≤ 1 := by
  intro y _
  fin_cases y <;> simp [T, TK, GTree.countLabel, positionsWithLabel, Ix.elems, List.finRange] <;>
    first | exact ⟨rfl, rfl⟩ | decide | rfl

theorem nest01 (p : ℚ) : ((0 : Sg.Y), (1 : Sg.Y)) ∈ (T p).nestPairs := by
  simp [T, TK, GTree.nestPairs, Ix.elems, List.finRange, GTree.decLabels]

theorem atom (p : ℚ) : ∀ y ∈ labelsOf ag G, atomOf ag (T p) G y = labelsOf ag G := by
  have hall : ∀ z : Sg.Y, z ∈ labelsOf ag G := fun z => mem_labelsOf.2 (Finset.mem_singleton_self _)
  have key : ∀ M ∈ atomSets ag (T p) G, ((0 : Sg.Y) ∈ M ↔ (1 : Sg.Y) ∈ M) := fun M hM =>
    (mem_atomSets.1 hM).2 _ (nest01 p) rfl
  intro y _
  refine Finset.Subset.antisymm (atomOf_subset_labelsOf y) fun z _ => mem_atomOf.2 ⟨hall z, fun M hM hyM => ?_⟩
  fin_cases y <;> fin_cases z
  · exact hyM
  · exact (key M hM).1 hyM
  · exact (key M hM).2 hyM
  · exact hyM

/-- rescuing at the first node is safe, so nothing is unavoidable for odrsuw -/
theorem unavoidable_odrsuw (p : ℚ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (odrsuw (ownerInfos ℚ)).unavoidable ag (T p) ε G = 0 := by
  refine ((odrsuw (ownerInfos ℚ)).unavoidable_eq_zero_iff _ _ _ _
    fun x => (odrsuw_tame _).Rb_nonneg _ _ _ _ _ x).2 ⟨fun _ => 0, fun x hx hf => ?_⟩
  refine odrsuw_NSR Sg ag (T p) (wf_of p hp hp1) ε G (ci p) (fun _ => 0) ?_ x hx hf
  intro q hq hfq
  cases q with
  | here => simp [T, TK, GTree.isOutcome] at hq
  | cons s q' =>
    cases s with
    | dec a =>
      have hf' : ((!decide (ag 0 ∈ G) || decide (a = 0)) &&
          q'.follows ag G (fun _ => 0)) = true := hfq
      have ha : a = 0 := by
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          decide_eq_true_eq] at hf'
        rcases hf'.1 with h | h
        · exact absurd (Finset.mem_singleton_self _) h
        · exact h
      subst ha
      cases q' with
      | here =>
        simp only [Path.inEvent, Path.outcome?, ε]
        rintro ⟨o, ho, h5⟩
        change some (3 : Fin 7) = some o at ho
        cases ho
        revert h5; decide
      | cons s _ => cases s

end Examples.Multiple

open Examples in
theorem odrsuw_ck_Multiple (p : ℚ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (x : Path (Multiple.T p)) :
    (odrsuw_ck (K := ℚ)).Rb Multiple.Sg Multiple.ag (Multiple.T p) Multiple.ε Multiple.G x =
      (odrsuw (ownerInfos ℚ)).Rb Multiple.Sg Multiple.ag (Multiple.T p) Multiple.ε Multiple.G x := by
  show (odrsuw_c (K := ℚ)).atomMax.Rb _ _ _ _ _ _ = _
  rw [RF.atomMax_Rb_oneAtom _ (RF.nurCorrect_OwnOnly _ odrsuw_ownOnly) odrsuw_c_tame _ _ _
      (Multiple.atom p), RF.nurCorrect_Rb, Multiple.unavoidable_odrsuw p hp hp1, sub_zero,
    max_eq_left ((odrsuw_tame _).Rb_nonneg _ _ _ _ _ _)]

/-- **odrsuw.ck has (MAR)** -/
theorem odrsuw_ck_MAR : (odrsuw_ck (K := ℚ)).MAR := by
  intro p hp0 hp1
  rw [odrsuw_ck_Multiple p hp0.le hp1, odrsuw_ck_Multiple p hp0.le hp1]
  exact odrsuw_MAR p hp0 hp1

end Responsibility

import Responsibility.Results.OrbitA7
import Responsibility.Results.Cap
import Responsibility.Results.CalbSeq

/-!
# (Norm) and (OPR) for variants 10 and 10h

Choosing probabilities (`Examples.MinProb.T p q`) has one label, with two actions, at the root;
it lies in the class of `Results/OrbitA7.lean`, so variant 10 is variant 6 there at every
position (`MinProbC.odrsuw_h_eq`), and so is variant 10h (between variant 6h, which is variant 6
under complete information, and variant 10).  Hence `odrsuw_h_Norm`, `odrsuw_h_OPR`, `odrspuw_h_Norm`,
`odrspuw_h_OPR` from `odrsuw_Norm`, `odrsuw_OPR`.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace OrbitA

open OrbitB Examples

namespace MinProbC

open MinProb

theorem two : TwoAct Sg := fun y => by fin_cases y; decide
theorem amb (p q : ℚ) : (T p q).ambLe1 = true := rfl
theorem twoG (p q : ℚ) : TwoG ag G (T p q) := fun y _ _ => two y
theorem cnt (p q : ℚ) (y : Sg.Y) : (T p q).countLabel y ≤ 1 := by
  fin_cases y
  simp [MinProb.T, MinProb.TK, GTree.countLabel, positionsWithLabel, Ix.elems, List.finRange]
  exact ⟨rfl, rfl⟩
theorem ci (p q : ℚ) : CIm ag G (T p q) := fun y _ _ => cnt p q y
theorem one (p q : ℚ) : OneMulti ag G (T p q) := fun y y' _ _ _ _ _ _ => Subsingleton.elim y y'

theorem odrsuw_h_Rb (p q : ℚ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (v : Path (T p q)) :
    (odrsuw_h ℚ).Rb Sg ag (T p q) ε G v = (odrsuw (ownerInfos ℚ)).Rb Sg ag (T p q) ε G v :=
  odrsuw_h_val_eq_odrsuw_C (c := Config.mk Sg ag (T p q) ε G v false) (wf_of p q hp hp1 hq hq1) (amb p q)
    (ci p q) (one p q) (twoG p q)

theorem odrsuw_h_Rf (p q : ℚ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (v : Path (T p q)) :
    (odrsuw_h ℚ).Rf Sg ag (T p q) ε G v = (odrsuw (ownerInfos ℚ)).Rf Sg ag (T p q) ε G v :=
  odrsuw_h_val_eq_odrsuw_C (c := Config.mk Sg ag (T p q) ε G v true) (wf_of p q hp hp1 hq hq1) (amb p q)
    (ci p q) (one p q) (twoG p q)

theorem odrspuw_h_Rb (p q : ℚ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (v : Path (T p q)) :
    (odrspuw_h ℚ).Rb Sg ag (T p q) ε G v = (odrsuw (ownerInfos ℚ)).Rb Sg ag (T p q) ε G v := by
  have hT := wf_of p q hp hp1 hq hq1
  refine le_antisymm ((odrspuw_h_le_odrsuw_h (Config.mk Sg ag (T p q) ε G v false) hT).trans
    (le_of_eq (odrsuw_h_Rb p q hp hp1 hq hq1 v))) ?_
  refine le_of_eq_of_le ?_ (odrspuw_below_odrspuw_h (Config.mk Sg ag (T p q) ε G v false))
  exact (Rb_odrspuw_eq_Rb_odrsuw_of_complete ag G ε hT (fun y _ => cnt p q y) v).symm

theorem odrspuw_h_Rf (p q : ℚ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (v : Path (T p q)) :
    (odrspuw_h ℚ).Rf Sg ag (T p q) ε G v = (odrsuw (ownerInfos ℚ)).Rf Sg ag (T p q) ε G v :=
  (odrspuw_h_Rf_eq _ _ _ _ _ _).trans (odrsuw_h_Rf p q hp hp1 hq hq1 v)

end MinProbC

theorem odrsuw_h_Norm : (odrsuw_h ℚ).Norm := by
  obtain ⟨h1, h2, h3⟩ := odrsuw_Norm
  exact ⟨(MinProbC.odrsuw_h_Rf 0 1 le_rfl zero_le_one zero_le_one le_rfl _).trans h1,
    (MinProbC.odrsuw_h_Rb 0 1 le_rfl zero_le_one zero_le_one le_rfl _).trans h2,
    (MinProbC.odrsuw_h_Rb 0 1 le_rfl zero_le_one zero_le_one le_rfl _).trans h3⟩

theorem odrspuw_h_Norm : (odrspuw_h ℚ).Norm := by
  obtain ⟨h1, h2, h3⟩ := odrsuw_Norm
  exact ⟨(MinProbC.odrspuw_h_Rf 0 1 le_rfl zero_le_one zero_le_one le_rfl _).trans h1,
    (MinProbC.odrspuw_h_Rb 0 1 le_rfl zero_le_one zero_le_one le_rfl _).trans h2,
    (MinProbC.odrspuw_h_Rb 0 1 le_rfl zero_le_one zero_le_one le_rfl _).trans h3⟩

theorem odrsuw_h_OPR : (odrsuw_h ℚ).OPR := by
  intro p q p' q' hp hpq hq1 hc
  have hp' : 0 ≤ p' ∧ p' ≤ 1 ∧ 0 ≤ q' ∧ q' ≤ 1 := by
    rcases hc with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨h1, h2⟩ := odrsuw_OPR p q p' q' hp hpq hq1 hc
  rw [MinProbC.odrsuw_h_Rf p q hp (by linarith) (by linarith) hq1,
    MinProbC.odrsuw_h_Rf p' q' hp'.1 hp'.2.1 hp'.2.2.1 hp'.2.2.2,
    MinProbC.odrsuw_h_Rb p q hp (by linarith) (by linarith) hq1,
    MinProbC.odrsuw_h_Rb p' q' hp'.1 hp'.2.1 hp'.2.2.1 hp'.2.2.2]
  exact ⟨h1, h2⟩

theorem odrspuw_h_OPR : (odrspuw_h ℚ).OPR := by
  intro p q p' q' hp hpq hq1 hc
  have hp' : 0 ≤ p' ∧ p' ≤ 1 ∧ 0 ≤ q' ∧ q' ≤ 1 := by
    rcases hc with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨h1, h2⟩ := odrsuw_OPR p q p' q' hp hpq hq1 hc
  rw [MinProbC.odrspuw_h_Rf p q hp (by linarith) (by linarith) hq1,
    MinProbC.odrspuw_h_Rf p' q' hp'.1 hp'.2.1 hp'.2.2.1 hp'.2.2.2,
    MinProbC.odrspuw_h_Rb p q hp (by linarith) (by linarith) hq1,
    MinProbC.odrspuw_h_Rb p' q' hp'.1 hp'.2.1 hp'.2.2.1 hp'.2.2.2]
  exact ⟨h1, h2⟩

end OrbitA

end Responsibility

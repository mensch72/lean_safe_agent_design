import Responsibility.Results.Sweep12H
import Responsibility.Results.Open2Calb
import Responsibility.Results.ClaimsMisc

/-!
# Sweep, round 3: (OPR) for odrsuw.ck (7mn)

In Fig. 1(c) the group owns one label, so the atom maximum is the (NUR)-corrected variant 6
(`RF.atomMax_Rb_card`, `RF.atomMax_Rf_card`), and the correction removes nothing: choosing the
less risky lottery leads only to outcomes with value `p − min(p, q) = 0` (variant 6's (CALb⁰)
value), so the unavoidable responsibility is `0`.  Hence (OPR) passes from odrsuw.
-/

namespace Responsibility

open Examples

theorem MinProb.unavoidable_odrsuw (p q : ℚ) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    (odrsuw (ownerInfos ℚ)).unavoidable MinProb.ag (MinProb.T p q) MinProb.ε MinProb.G = 0 := by
  refine ((odrsuw (ownerInfos ℚ)).unavoidable_eq_zero_iff _ _ _ _
    fun x => (odrsuw_tame _).Rb_nonneg _ _ _ _ _ x).2 ⟨fun _ => 0, fun x hx hf => ?_⟩
  cases x with
  | here => simp [MinProb.T, MinProb.TK, GTree.isOutcome] at hx
  | cons s x' =>
    cases s with
    | dec a =>
      have hf' : ((!decide (MinProb.ag 0 ∈ MinProb.G) || decide (a = 0)) &&
          x'.follows MinProb.ag MinProb.G (fun _ => 0)) = true := hf
      have ha : a = 0 := by
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          decide_eq_true_eq] at hf'
        rcases hf'.1 with h | h
        · exact absurd MinProb.hG h
        · exact h
      subst ha
      have e := RF.CALb_CALb0 _ odrsuw_CALb MinProb.Sg MinProb.ag 0 (MinProb.C p q) MinProb.ε MinProb.G
        (MinProb.wf_of p q hp (by linarith) (by linarith) hq) (MinProb.isLottery_child p q)
        MinProb.hG 0 x' hx
      rw [MinProb.lotP_C0, MinProb.lmin_C, min_eq_right hpq, sub_self] at e
      exact e

theorem odrsuw_ck_OPR : (odrsuw_ck (K := ℚ)).OPR := by
  intro p q p' q' hp hpq hq hc
  have hb' : 0 ≤ p' ∧ p' < q' ∧ q' ≤ 1 := by
    rcases hc with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
    · exact ⟨hp, by linarith, h2⟩
    · exact ⟨h1, by linarith, hq⟩
  have hc1 : (labelsOf MinProb.ag MinProb.G).card ≤ 1 := by decide
  have hO : (odrsuw_c (K := ℚ)).OwnOnly := RF.nurCorrect_OwnOnly _ odrsuw_ownOnly
  have eb : ∀ a b : ℚ, 0 ≤ a → a ≤ b → b ≤ 1 → ∀ x : Path (MinProb.T a b),
      (odrsuw_ck (K := ℚ)).Rb MinProb.Sg MinProb.ag (MinProb.T a b) MinProb.ε MinProb.G x =
        (odrsuw (ownerInfos ℚ)).Rb MinProb.Sg MinProb.ag (MinProb.T a b) MinProb.ε MinProb.G x :=
    fun a b h1 h2 h3 x => by
      show (odrsuw_c (K := ℚ)).atomMax.Rb _ _ _ _ _ _ = _
      rw [RF.atomMax_Rb_card _ hO odrsuw_c_tame _ _ _ hc1, RF.nurCorrect_Rb, MinProb.unavoidable_odrsuw a b h1 h2 h3,
        sub_zero, max_eq_left ((odrsuw_tame _).Rb_nonneg _ _ _ _ _ _)]
  have ef : ∀ a b : ℚ, ∀ x : Path (MinProb.T a b),
      (odrsuw_ck (K := ℚ)).Rf MinProb.Sg MinProb.ag (MinProb.T a b) MinProb.ε MinProb.G x =
        (odrsuw (ownerInfos ℚ)).Rf MinProb.Sg MinProb.ag (MinProb.T a b) MinProb.ε MinProb.G x :=
    fun a b x => RF.atomMax_Rf_card _ hO odrsuw_c_tame _ _ _ hc1 x
  rw [eb p q hp hpq.le hq, eb p' q' hb'.1 hb'.2.1.le hb'.2.2, ef, ef]
  exact odrsuw_OPR p q p' q' hp hpq hq hc

end Responsibility

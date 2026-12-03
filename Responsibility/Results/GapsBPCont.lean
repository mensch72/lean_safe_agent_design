import Responsibility.Results.Cap

set_option linter.unusedSectionVars false

/-!
# (PContJ) fails for PLW, PLW.t and PLW.tv

(eodpsuw and eodpsuw.t fail (PContJ) through (PContReach): `eodpsuw_not_PContJ`, `eodpsuw_t_not_PContJ`
in `Results/GapsA4.lean`.)

* **PLW, PLW.t, PLW.tv**: they have (PContReach), so the jump must sit at a position of
  probability `0`.  The lone node (`Examples.ZeroReach.L p`: chance `p → U1`, `1 − p →` safe;
  `U1` of `i` with one safe and one harmful action): `R_f(U1) ≥ 1` for every `p ∈ (0, 1)` and
  `R_f(U1) = 0` at `p = 0`, where `U1` has probability `0` (prototype, `PAST_WEIGHTING.md`
  §2.3: PLW "jumps at a node whose own probability tends to `0`").  `U1` is a
  complete-information node and `i` owns one label, so for `p > 0` PLW = eodpsuw = odrsuw
  there (`crispAt_of_ci`, `eodpsuw_eq_odrsuw_of_ci`) and odrsuw's lone-node value is `1`
  (`one_le_Rf_odrsuw_L`); the value at `p = 0` is a kernel computation.
-/

namespace Responsibility

open Examples Examples.ZeroReach

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace Examples.ZeroReach

/-- the trees `L 0` and `L p` have the same shape -/
def shapeL (p : K) : (L (0 : K)).SameShape (L p) :=
  .chance (.opt (.fin 0)) (pv 0) (pv p) fun _ => GTree.SameShape.refl _

theorem transport_shapeL (p : K) : (shapeL p).transport (vU1L 0) = vU1L p := rfl

theorem dist_refl_out4 : (GTree.SameShape.refl (GTree.outcome 4 : GTree Sg (Fin 6) K)).dist = 0 :=
  GTree.SameShape.dist_refl _

theorem dist_shapeL (p : K) (h0 : 0 ≤ p) : (shapeL p).dist ≤ p := by
  show max (lmax (fun j => |pv 0 j - pv p j|) (Ix.opt (.fin 0)).elems)
    (lmax (fun j : (Ix.opt (.fin 0)).T =>
      (GTree.SameShape.refl ((fun k => Option.elim k U1 fun _ => GTree.outcome 4) j)).dist)
      (Ix.opt (.fin 0)).elems) ≤ p
  refine max_le (lmax_le _ (Ix.elems_ne_nil (.opt (.fin 0))) fun j _ => ?_)
    (lmax_le _ (Ix.elems_ne_nil (.opt (.fin 0))) fun j _ => ?_)
  · rcases j with _ | _
    · show |(0 : K) - p| ≤ p
      rw [zero_sub, abs_neg, abs_of_nonneg h0]
    · show |(1 - 0 : K) - (1 - p)| ≤ p
      rw [sub_zero, sub_sub_cancel, abs_of_nonneg h0]
  · rcases j with _ | _
    · exact (le_of_eq dist_refl_U1).trans h0
    · exact (le_of_eq dist_refl_out4).trans h0

/-- a uniform lower bound at the lone node for `p ∈ (0, 1)` and the value `0` at `p = 0`
contradict (PContJ) -/
theorem not_PContJ_of_lone (R : RF K) (hP : R.PContJ) (c : K) (hc : 0 < c)
    (hL : ∀ p : K, 0 < p → p < 1 → c ≤ R.Rf Sg ag (L p) MinProb.ε G (vU1L p))
    (h0 : R.Rf Sg ag (L 0) MinProb.ε G (vU1L 0) ≤ 0) : False := by
  obtain ⟨η, hη, hη'⟩ := hP Sg ag (L 0) (wfL 0 le_rfl zero_le_one) MinProb.ε G (vU1L 0) (c / 2)
    (by linarith)
  set p : K := min (η / 2) (1 / 2) with hp
  have hp0 : 0 < p := lt_min (by linarith) (by norm_num)
  have hp1 : p < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hd : (shapeL p).dist < η :=
    (dist_shapeL p hp0.le).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have h2 := (hη' (L p) (shapeL p) (wfL p hp0.le hp1.le) hd).2
  rw [transport_shapeL] at h2
  have h3 := hL p hp0 hp1
  have h4 := (abs_lt.1 h2).2
  linarith

theorem count_L (p : ℚ) : ∀ y, ag y ∈ G → (L p).countLabel y ≤ 1 := by
  intro y _
  rcases y with _ | y
  · exact Nat.le_of_ble_eq_true rfl
  · fin_cases y; exact Nat.le_of_ble_eq_true rfl

/-- PLW is odrsuw at the lone node -/
theorem Rf_eodksuw_L (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (eodksuw (ownerInfos ℚ)).Rf Sg ag (L p) MinProb.ε G (vU1L p) =
      (odrsuw (ownerInfos ℚ)).Rf Sg ag (L p) MinProb.ε G (vU1L p) :=
  (Rf_eodksuw_eq_of_crisp ownerInfo ag G MinProb.ε
    (crispAt_of_ci ag G (rfl : (vU1L p).subtree.label? = some (some 0)) (count_L p _ (by decide)))).trans
    (eodpsuw_eq_odrsuw_of_ci Sg ag (L p) (wfL p h0 h1) MinProb.ε G (count_L p) (vU1L p)).2

theorem Rf_eodksuw_L0 : (eodksuw (ownerInfos ℚ)).Rf Sg ag (L 0) MinProb.ε G (vU1L 0) = 0 := by
  decide +kernel

theorem eodksuw_t_Rf_eq {t : GTree Sg (Fin 6) ℚ} (q : Path t) :
    (eodksuw_t ℚ).Rf Sg ag t MinProb.ε G q = (eodksuw (ownerInfos ℚ)).Rf Sg ag t MinProb.ε G q :=
  RF.atomClosure_Rf_card _ eodksuw_ownOnly (eodksuw_tame _) ag t MinProb.ε labels_card q

theorem one_le_Rf_eodksuw_L (p : ℚ) (hp0 : 0 < p) (hp1 : p < 1) :
    1 ≤ (eodksuw (ownerInfos ℚ)).Rf Sg ag (L p) MinProb.ε G (vU1L p) :=
  (Rf_eodksuw_L p hp0.le hp1.le).symm ▸ one_le_Rf_odrsuw_L p hp0

end Examples.ZeroReach

/-- **PLW violates (PContJ)** at the lone node, a position of probability `0` -/
theorem eodksuw_not_PContJ : ¬ (eodksuw (ownerInfos ℚ)).PContJ := fun hP =>
  not_PContJ_of_lone _ hP 1 one_pos one_le_Rf_eodksuw_L Rf_eodksuw_L0.le

/-- **PLW.t violates (PContJ)** -/
theorem eodksuw_t_not_PContJ : ¬ (eodksuw_t ℚ).PContJ := fun hP =>
  not_PContJ_of_lone _ hP 1 one_pos
    (fun p hp0 hp1 => (eodksuw_t_Rf_eq (vU1L p)).symm ▸ one_le_Rf_eodksuw_L p hp0 hp1)
    ((eodksuw_t_Rf_eq (vU1L 0)).trans Rf_eodksuw_L0).le

/-- **PLW.tv violates (PContJ)**: the jump is from `1` to `0` -/
theorem eodksuw_tv_not_PContJ : ¬ (eodksuw_tv ℚ).PContJ := fun hP =>
  not_PContJ_of_lone _ hP 1 one_pos
    (fun p hp0 hp1 => le_min ((eodksuw_t_Rf_eq (vU1L p)).symm ▸ one_le_Rf_eodksuw_L p hp0 hp1) le_rfl)
    ((min_le_left _ _).trans ((eodksuw_t_Rf_eq (vU1L 0)).trans Rf_eodksuw_L0).le)

end Responsibility

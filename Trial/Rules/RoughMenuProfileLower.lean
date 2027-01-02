import Trial.Rules.RoughCapThreeBridge

/-!
# Lower bounds from the one-versus-many menu profile

For one entry `q = 1` and `N` entries `q = 1 / t`, this module computes the
menu coefficients exactly.  It proves the lower-bound half of the proposed
closed form, including its supremum over `0 < t < 1`.  The reverse inequality
and attainment of the supremum are not asserted here.
-/

open scoped Real
open Finset

namespace SafeAgents.Rough.MenuProfileM7

open SafeAgents.Rough
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.SharpBudget

/-- The profile with one entry `1` and `N` entries `1 / t`. -/
noncomputable def profileQ (N : ℕ) (t : ℝ) : Fin (N + 1) → ℝ :=
  fun i => if i = 0 then 1 else 1 / t

/-- The scalar profile value `M` from the proposed menu closed form. -/
noncomputable def profileM (N : ℕ) (s t : ℝ) : ℝ :=
  (s - 1) * (N : ℝ) * t ^ (s - 1) / (1 + (N : ℝ) * t ^ (s - 1)) -
    s * (N : ℝ) * t ^ s / (1 + (N : ℝ) * t ^ s)

/-- The common coefficient of each of the `N` non-head entries. -/
noncomputable def profileTail (N : ℕ) (s t : ℝ) : ℝ :=
  s * t ^ s / (1 + (N : ℝ) * t ^ s) -
    (s - 1) * t ^ (s - 1) / (1 + (N : ℝ) * t ^ (s - 1))

lemma inv_rpow_eq_neg {t : ℝ} (ht : 0 < t) (r : ℝ) :
    t⁻¹ ^ r = t ^ (-r) := by
  rw [Real.inv_rpow ht.le, Real.rpow_neg ht.le]

lemma profileQ_pos {N : ℕ} {t : ℝ} (ht : 0 < t) (i : Fin (N + 1)) :
    0 < profileQ N t i := by
  unfold profileQ
  split_ifs <;> positivity

lemma profile_sum_den (N : ℕ) (s t : ℝ) (ht : 0 < t) :
    (∑ i : Fin (N + 1), profileQ N t i ^ (-s)) = 1 + (N : ℝ) * t ^ s := by
  simp [profileQ, Fin.sum_univ_succ, inv_rpow_eq_neg ht]

lemma profile_sum_num (N : ℕ) (s t : ℝ) (ht : 0 < t) :
    (∑ i : Fin (N + 1), profileQ N t i ^ (1 - s)) =
      1 + (N : ℝ) * t ^ (s - 1) := by
  simp [profileQ, Fin.sum_univ_succ, inv_rpow_eq_neg ht]

lemma profileCoeff_zero (N : ℕ) (s t : ℝ) (ht : 0 < t) :
    menuCoeff (Finset.univ : Finset (Fin (N + 1))) s (profileQ N t) 0 =
      1 + profileM N s t := by
  have hD : 0 < 1 + (N : ℝ) * t ^ s := by
    have := Real.rpow_pos_of_pos ht s
    positivity
  have hU : 0 < 1 + (N : ℝ) * t ^ (s - 1) := by
    have := Real.rpow_pos_of_pos ht (s - 1)
    positivity
  unfold menuCoeff menuDenWeight menuNumWeight
  rw [profile_sum_den N s t ht, profile_sum_num N s t ht]
  simp [profileQ, profileM]
  field_simp [hD.ne', hU.ne']
  ring

lemma profileCoeff_succ (N : ℕ) (s t : ℝ) (ht : 0 < t) (i : Fin N) :
    menuCoeff (Finset.univ : Finset (Fin (N + 1))) s (profileQ N t) i.succ =
      profileTail N s t := by
  unfold menuCoeff menuDenWeight menuNumWeight
  rw [profile_sum_den N s t ht, profile_sum_num N s t ht]
  simp [profileQ, profileTail, inv_rpow_eq_neg ht]
  ring

lemma profileTail_mul (N : ℕ) (s t : ℝ) :
    (N : ℝ) * profileTail N s t = -profileM N s t := by
  unfold profileTail profileM
  ring

/-- On the sign regime `0 ≤ M`, the profile absolute coefficient sum is exactly `1 + 2M`. -/
lemma profile_sum_abs {N : ℕ} (hN : 0 < N) {s t : ℝ}
    (ht : 0 < t) (hM : 0 ≤ profileM N s t) :
    (∑ i : Fin (N + 1),
      |menuCoeff (Finset.univ : Finset (Fin (N + 1))) s (profileQ N t) i|) =
        1 + 2 * profileM N s t := by
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have htail : profileTail N s t ≤ 0 := by
    by_contra! h
    have hpos : 0 < (N : ℝ) * profileTail N s t := mul_pos hNR h
    rw [profileTail_mul] at hpos
    linarith
  have hhead : 0 ≤ 1 + profileM N s t := by linarith
  have habs (i : Fin N) :
      |menuCoeff (Finset.univ : Finset (Fin (N + 1))) s (profileQ N t) i.succ| =
        -profileTail N s t := by
    rw [profileCoeff_succ N s t ht, abs_of_nonpos htail]
  rw [Fin.sum_univ_succ, profileCoeff_zero N s t ht, abs_of_nonneg hhead]
  simp_rw [habs]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmul := profileTail_mul N s t
  nlinarith

/-- Every admissible universal menu coefficient dominates `1 + 2M` for this profile. -/
lemma one_add_two_mul_profileM_le_of_universalMenuBound {N : ℕ} (hN : 0 < N)
    {s t d : ℝ} (_hs : 1 < s) (ht : 0 < t) (_ht1 : t < 1)
    (hd : UniversalMenuBound (N + 1) s d) :
    1 + 2 * profileM N s t ≤ d := by
  rcases le_total 0 (profileM N s t) with hM | hM
  · have hle := coeffSum_le_of_menuMeanBound (Ar := Fin (N + 1)) (K := N + 1)
      (s := s) (t := Finset.univ) (by simp) (by simp) (q := profileQ N t)
      (fun i _ => profileQ_pos ht i) (hd (Fin (N + 1)))
    have hle' : (∑ i : Fin (N + 1),
        |menuCoeff (Finset.univ : Finset (Fin (N + 1))) s (profileQ N t) i|) ≤ d := by
      simpa using hle
    rwa [profile_sum_abs hN ht hM] at hle'
  · have hd1 : 1 ≤ d := one_le_of_universalMenuBound (K := N + 1) (by omega) hd
    linarith

/-- The explicit one-versus-`N` profile lower-bounds the sharp menu constant. -/
lemma one_add_two_mul_profileM_le_sharpMenuConstant {N : ℕ} (hN : 0 < N)
    {s t : ℝ} (hs : 1 < s) (ht : 0 < t) (ht1 : t < 1) :
    1 + 2 * profileM N s t ≤ sharpMenuConstant (N + 1) s := by
  apply le_sharpMenuConstant_of_lowerBound (K := N + 1) hs.le
  intro d hd
  exact one_add_two_mul_profileM_le_of_universalMenuBound hN hs ht ht1 hd

/-- The supremum of the profile values over `0 < t < 1`; attainment is not assumed. -/
noncomputable def profileSup (N : ℕ) (s : ℝ) : ℝ :=
  sSup (profileM N s '' Set.Ioo 0 1)

/-- Lower-bound half of the proposed closed form, with `M` replaced by its supremum. -/
lemma one_add_two_mul_profileSup_le_sharpMenuConstant {N : ℕ} (hN : 0 < N)
    {s : ℝ} (hs : 1 < s) :
    1 + 2 * profileSup N s ≤ sharpMenuConstant (N + 1) s := by
  apply le_sharpMenuConstant_of_lowerBound (K := N + 1) hs.le
  intro d hd
  have hpoint : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 1 + 2 * profileM N s t ≤ d := by
    intro t ht
    exact one_add_two_mul_profileM_le_of_universalMenuBound hN hs ht.1 ht.2 hd
  have hsup : sSup (profileM N s '' Set.Ioo 0 1) ≤ (d - 1) / 2 := by
    apply csSup_le
    · refine ⟨profileM N s (1 / 2), ?_⟩
      refine ⟨1 / 2, ?_, rfl⟩
      constructor <;> norm_num
    · rintro y ⟨t, ht, rfl⟩
      have h := hpoint t ht
      linarith
  unfold profileSup
  linarith

/-- The profile-supremum lower bound in HANDOVER's `K ≥ 2`, `N = K − 1` notation. -/
lemma one_add_two_mul_profileSup_le_sharpMenuConstant_of_two_le {K : ℕ} (hK : 2 ≤ K)
    {s : ℝ} (hs : 1 < s) :
    1 + 2 * profileSup (K - 1) s ≤ sharpMenuConstant K s := by
  have h := one_add_two_mul_profileSup_le_sharpMenuConstant (N := K - 1) (by omega) hs
  simpa only [Nat.sub_add_cancel (show 1 ≤ K by omega)] using h

end SafeAgents.Rough.MenuProfileM7

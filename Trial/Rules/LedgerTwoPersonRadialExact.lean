import Trial.Rules.LedgerTwoPersonRadialTwo
import Trial.Rules.LedgerTwoPersonThreeStep

/-!
# The exact two-step value on the nonzero centred line

The origin case is already proved in `LedgerTwoPersonSmallHorizons`.  Here we
compute the value at every other centred state.  For `0 < h ≤ G`, an explicit
offer matches the quadratic upper certificate in `LedgerTwoPersonRadialTwo`.
For `h ≥ G`, the value is `h`: the upper bound follows from the case `h = G`
and 1-Lipschitz continuity, and the lower bound is the terminal cost.
-/

namespace SafeAgents.Ledger.TwoPersonRadialExact

open Finset SafeAgents.Ledger SafeAgents.Ledger.TwoPersonOffers
  SafeAgents.Ledger.TwoPersonValue SafeAgents.Ledger.TwoPersonSmallHorizons
  SafeAgents.Ledger.TwoPersonMetric SafeAgents.Ledger.TwoPersonRadialTwo
  SafeAgents.Ledger.TwoPersonValue.SqrtHalf

/-- The offer attaining the two-step radial value in the nondegenerate regime.
Here `u = √(3 - 2h/G)` and `1 ≤ u ≤ 2`. -/
noncomputable def radialTwoOffer (G u : ℝ) : Offer Bool Bool :=
  shiftOffer (2 - u) (G * (u - 1) ^ 2) (-G * (2 - u) * (u - 1))
    (-G * (u - 1)) (G * (2 - u))

/-- The common value of the two one-step continuations. -/
noncomputable def radialTwoConstant (G u : ℝ) : ℝ :=
  G * (u ^ 2 - 4 * u + 5) / 2

lemma radialTwo_weighted_x (G u : ℝ) :
    (2 - u) * (G * (u - 1) ^ 2) +
      (1 - (2 - u)) * (-G * (2 - u) * (u - 1)) = 0 := by
  ring

lemma radialTwo_weighted_y (G u : ℝ) :
    (2 - u) * (-G * (u - 1)) + (1 - (2 - u)) * (G * (2 - u)) = 0 := by
  ring

lemma radialTwoOffer_within {G u : ℝ} (hG : 0 ≤ G) (hu1 : 1 ≤ u) (hu2 : u ≤ 2) :
    (radialTwoOffer G u).Within G := by
  unfold radialTwoOffer
  refine shiftOffer_within hG (by linarith) (by linarith)
    (radialTwo_weighted_x G u) (radialTwo_weighted_y G u) ?_ ?_ ?_ ?_
  · nlinarith [mul_nonneg hG (show 0 ≤ 2 - u by linarith)]
  · nlinarith [mul_nonneg hG (show 0 ≤ u - 1 by linarith)]
  · nlinarith
  · nlinarith

lemma radialTwoOffer_move_false (G u h : ℝ) :
    move (h, -h) (radialTwoOffer G u) false =
      (h + G * (u - 1) ^ 2, -h - G * (u - 1)) := by
  unfold radialTwoOffer
  simpa [sub_eq_add_neg] using
    (move_shiftOffer_false (p := 2 - u) (xf := G * (u - 1) ^ 2)
      (xt := -G * (2 - u) * (u - 1)) (yf := -G * (u - 1)) (yt := G * (2 - u))
      (h, -h) (radialTwo_weighted_x G u) (radialTwo_weighted_y G u))

lemma radialTwoOffer_move_true (G u h : ℝ) :
    move (h, -h) (radialTwoOffer G u) true =
      (h - G * (2 - u) * (u - 1), -h + G * (2 - u)) := by
  unfold radialTwoOffer
  simpa [sub_eq_add_neg] using
    (move_shiftOffer_true (p := 2 - u) (xf := G * (u - 1) ^ 2)
      (xt := -G * (2 - u) * (u - 1)) (yf := -G * (u - 1)) (yt := G * (2 - u))
      (h, -h) (radialTwo_weighted_x G u) (radialTwo_weighted_y G u))

lemma value_one_radialTwoOffer_false {G u h : ℝ} (hG : 0 ≤ G)
    (hh : h = G * (3 - u ^ 2) / 2) (_hu1 : 1 ≤ u) (hu2 : u ≤ 2) :
    value G 1 (move (h, -h) (radialTwoOffer G u) false) = radialTwoConstant G u := by
  rw [value_one_eq_oneValue hG, radialTwoOffer_move_false, oneValue_eq_mid_add_max]
  have hmid : mid (h + G * (u - 1) ^ 2, -h - G * (u - 1)) =
      G * (u - 1) * (u - 2) / 2 := by
    simp only [mid]
    ring
  have hhalf : halfDiff (h + G * (u - 1) ^ 2, -h - G * (u - 1)) =
      G * (3 - u) / 2 := by
    simp only [halfDiff]
    rw [hh]
    ring
  rw [hmid, hhalf]
  have hA0 : 0 ≤ G * (3 - u) / 2 := by
    exact div_nonneg (mul_nonneg hG (by linarith)) (by norm_num)
  have hAC : G / 2 ≤ G * (3 - u) / 2 := by
    nlinarith [mul_nonneg hG (show 0 ≤ 2 - u by linarith)]
  rw [abs_of_nonneg hA0, max_eq_left hAC]
  unfold radialTwoConstant
  ring

lemma value_one_radialTwoOffer_true {G u h : ℝ} (hG : 0 ≤ G)
    (hh : h = G * (3 - u ^ 2) / 2) (hu1 : 1 ≤ u) (hu2 : u ≤ 2) :
    value G 1 (move (h, -h) (radialTwoOffer G u) true) = radialTwoConstant G u := by
  rw [value_one_eq_oneValue hG, radialTwoOffer_move_true, oneValue_eq_mid_add_max]
  have hmid : mid (h - G * (2 - u) * (u - 1), -h + G * (2 - u)) =
      G * (2 - u) ^ 2 / 2 := by
    simp only [mid]
    ring
  have hhalf : halfDiff (h - G * (2 - u) * (u - 1), -h + G * (2 - u)) =
      G * (3 - 2 * u) / 2 := by
    simp only [halfDiff]
    rw [hh]
    ring
  rw [hmid, hhalf]
  have hB : |G * (3 - 2 * u) / 2| ≤ G / 2 := by
    rw [abs_le]
    constructor <;>
      nlinarith [mul_nonneg hG (show 0 ≤ u - 1 by linarith),
        mul_nonneg hG (show 0 ≤ 2 - u by linarith)]
  rw [max_eq_right hB]
  unfold radialTwoConstant
  ring

lemma radialTwoConstant_mem_nextValues {G u h : ℝ} (hG : 0 ≤ G)
    (hh : h = G * (3 - u ^ 2) / 2) (hu1 : 1 ≤ u) (hu2 : u ≤ 2) :
    radialTwoConstant G u ∈ nextValues G (value G 1) (h, -h) := by
  refine ⟨radialTwoOffer G u, radialTwoOffer_within hG hu1 hu2, ?_⟩
  rw [value_one_radialTwoOffer_false hG hh hu1 hu2,
    value_one_radialTwoOffer_true hG hh hu1 hu2, min_self]

/-- The explicit offer gives the matching lower bound. -/
lemma radialTwoConstant_le_value_two {G u h : ℝ} (hG : 0 ≤ G)
    (hh : h = G * (3 - u ^ 2) / 2) (hu1 : 1 ≤ u) (hu2 : u ≤ 2) :
    radialTwoConstant G u ≤ value G 2 (h, -h) := by
  change radialTwoConstant G u ≤ sSup (nextValues G (value G 1) (h, -h))
  exact le_csSup (nextValues_bddAbove hG 1 (h, -h))
    (radialTwoConstant_mem_nextValues hG hh hu1 hu2)

/-- The quadratic certificate bounds every offer's two one-step continuations. -/
lemma min_value_one_move_center_le_of_certificate {G K h : ℝ}
    (hG : 0 < G) (hh : 0 ≤ h) (hKh : h ≤ K) (hKG : G / 2 ≤ K)
    (hcert : (K + h) ^ 2 = 4 * G * (2 * K - G))
    (o : Offer Bool Bool) (ho : o.Within G) :
    min (value G 1 (move (h, -h) o false)) (value G 1 (move (h, -h) o true)) ≤ K := by
  simp only [value_one_eq_oneValue hG.le, move]
  apply min_oneValue_center_le_of_certificate
    (p := o.lot false) (q := o.lot true)
    (xf := shiftMean o false true) (xt := shiftMean o true true)
    (yf := shiftMean o false false) (yt := shiftMean o true false)
    hG hh hKh hKG (ho.law.1 false) (ho.law.1 true)
    (by simpa only [Fintype.sum_bool, add_comm] using ho.law.2) hcert
    (weighted_shiftMean o ho.law true) (weighted_shiftMean o ho.law false)
    (shiftMean_sub_le ho false true true) (shiftMean_sub_le ho true false true)
    (shiftMean_sub_le ho false true false) (shiftMean_sub_le ho true false false)

/-- A centred-line quadratic certificate gives a two-step upper bound. -/
lemma value_two_center_le_of_certificate {G K h : ℝ}
    (hG : 0 < G) (hh : 0 ≤ h) (hKh : h ≤ K) (hKG : G / 2 ≤ K)
    (hcert : (K + h) ^ 2 = 4 * G * (2 * K - G)) :
    value G 2 (h, -h) ≤ K := by
  change sSup (nextValues G (value G 1) (h, -h)) ≤ K
  apply csSup_le (nextValues_nonempty hG.le _ _)
  rintro x ⟨o, ho, rfl⟩
  exact min_value_one_move_center_le_of_certificate hG hh hKh hKG hcert o ho

lemma radialTwo_certificate {G u h : ℝ}
    (hh : h = G * (3 - u ^ 2) / 2) :
    (radialTwoConstant G u + h) ^ 2 =
      4 * G * (2 * radialTwoConstant G u - G) := by
  rw [hh]
  unfold radialTwoConstant
  ring

lemma center_le_radialTwoConstant {G u h : ℝ} (hG : 0 ≤ G)
    (hh : h = G * (3 - u ^ 2) / 2) : h ≤ radialTwoConstant G u := by
  rw [hh]
  unfold radialTwoConstant
  nlinarith [mul_nonneg hG (sq_nonneg (u - 1))]

lemma half_le_radialTwoConstant {G u : ℝ} (hG : 0 ≤ G) :
    G / 2 ≤ radialTwoConstant G u := by
  unfold radialTwoConstant
  nlinarith [mul_nonneg hG (sq_nonneg (2 - u))]

/-- The exact two-step value at a positive centred state no larger than `G`. -/
theorem value_two_center_eq_of_pos_of_le {G h : ℝ} (hG : 0 < G) (hh : 0 < h)
    (hhG : h ≤ G) :
    value G 2 (h, -h) = 4 * G - h - 2 * G * Real.sqrt (3 - 2 * (h / G)) := by
  let u := Real.sqrt (3 - 2 * (h / G))
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hdiv0 : 0 ≤ h / G := div_nonneg hh.le hG.le
  have hdiv1 : h / G ≤ 1 := (div_le_one hG).2 hhG
  have harg : 0 ≤ 3 - 2 * (h / G) := by linarith
  have hu_sq : u ^ 2 = 3 - 2 * (h / G) := Real.sq_sqrt harg
  have hu1 : 1 ≤ u := by nlinarith
  have hu2 : u ≤ 2 := by nlinarith
  have hhu : h = G * (3 - u ^ 2) / 2 := by
    rw [hu_sq]
    field_simp [hG.ne']
    ring
  have hK : radialTwoConstant G u = 4 * G - h - 2 * G * u := by
    rw [hhu]
    unfold radialTwoConstant
    ring
  rw [← hK]
  apply le_antisymm
  · exact value_two_center_le_of_certificate hG hh.le
      (center_le_radialTwoConstant hG.le hhu) (half_le_radialTwoConstant hG.le)
      (radialTwo_certificate hhu)
  · exact radialTwoConstant_le_value_two hG.le hhu hu1 hu2

/-- At `h = G`, the exact two-step centred value is `G`. -/
theorem value_two_center_diagonal {G : ℝ} (hG : 0 < G) :
    value G 2 (G, -G) = G := by
  have h := value_two_center_eq_of_pos_of_le (G := G) (h := G) hG hG le_rfl
  rw [div_self hG.ne'] at h
  norm_num at h
  linarith

/-- For centred states beyond `G`, the two-step value is just the terminal cost. -/
theorem value_two_center_eq_of_ge {G h : ℝ} (hG : 0 < G) (hhG : G ≤ h) :
    value G 2 (h, -h) = h := by
  apply le_antisymm
  · have hlip : |value G 2 (h, -h) - value G 2 (G, -G)| ≤ |h - G| := by
      simpa only [radialValue] using
        (radialValue_abs_sub_le (G := G) hG.le 2 h G)
    have hdiff : value G 2 (h, -h) - value G 2 (G, -G) ≤ |h - G| :=
      (le_abs_self _).trans hlip
    rw [abs_of_nonneg (sub_nonneg.2 hhG), value_two_center_diagonal hG] at hdiff
    linarith
  · have hmax := max_le_value hG.le 2 (h, -h)
    have hh : 0 ≤ h := hG.le.trans hhG
    rw [max_eq_left (show -h ≤ h by linarith)] at hmax
    exact hmax

/-- The exact two-step value at every nonzero centred state.  The excluded
origin case is `value_two_origin_pos` in `LedgerTwoPersonSmallHorizons`. -/
theorem value_two_center_eq_of_ne {G h : ℝ} (hG : 0 < G) (hh : h ≠ 0) :
    value G 2 (h, -h) =
      if |h| ≤ G then 4 * G - |h| - 2 * G * Real.sqrt (3 - 2 * (|h| / G)) else |h| := by
  rcases lt_or_gt_of_ne hh with hneg | hpos
  · have hswap : value G 2 (h, -h) = value G 2 (-h, -(-h)) := by
      simpa using (SafeAgents.Ledger.TwoPersonStructure.value_swapState (G := G) 2 (-h) h)
    rw [hswap, abs_of_neg hneg]
    have hnpos : 0 < -h := by linarith
    split_ifs with hle
    · exact value_two_center_eq_of_pos_of_le hG hnpos hle
    · exact value_two_center_eq_of_ge hG (by linarith)
  · rw [abs_of_pos hpos]
    split_ifs with hle
    · exact value_two_center_eq_of_pos_of_le hG hpos hle
    · exact value_two_center_eq_of_ge hG (by linarith)

/-- The same exact formula in the repository's `radialValue` notation. -/
theorem radialValue_two_eq_of_ne {G h : ℝ} (hG : 0 < G) (hh : h ≠ 0) :
    radialValue G 2 h =
      if |h| ≤ G then 4 * G - |h| - 2 * G * Real.sqrt (3 - 2 * (|h| / G)) else |h| := by
  simpa only [radialValue] using value_two_center_eq_of_ne hG hh

end SafeAgents.Ledger.TwoPersonRadialExact

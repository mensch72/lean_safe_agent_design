import Trial.Rules.LedgerTwoPersonSmallHorizons

/-!
# A three-step lower bound for the two-person shortfall value
-/

namespace SafeAgents.Ledger.TwoPersonThreeStep

open Finset SafeAgents.Ledger.TwoPersonOffers SafeAgents.Ledger.TwoPersonValue
  SafeAgents.Ledger.TwoPersonSmallHorizons

/-- The constant attained by the explicit three-step construction. -/
noncomputable def threeConstant : ℝ := 7 / 2 - 2 * Real.sqrt 2

/-- The smaller lot probability and the smaller own-gain factor. -/
noncomputable def sqrtTwoQ : ℝ := Real.sqrt 2 - 1

/-- The larger lot probability. -/
noncomputable def sqrtTwoP : ℝ := 2 - Real.sqrt 2

/-- The lot for the second offer in the three-step construction. -/
noncomputable def sqrtTwoLot (a : Bool) : ℝ :=
  if a then sqrtTwoQ else sqrtTwoP

/-- The own-gains for the second offer: the false person gets `G`, and the
true person gets `sqrtTwoQ * G`. -/
noncomputable def sqrtTwoGain (G : ℝ) (j : Bool) : ℝ :=
  if j then sqrtTwoQ * G else G

/-- The second offer used after the fair first offer leaves `(G/2, -G/2)`. -/
noncomputable def sqrtTwoOffer (G : ℝ) : Offer Bool Bool :=
  own sqrtTwoLot (sqrtTwoGain G)

/-- The action-and-person mirror of `sqrtTwoOffer`, used after the fair first
offer leaves `(-G/2, G/2)`. -/
noncomputable def sqrtTwoOfferMirror (G : ℝ) : Offer Bool Bool :=
  own (fun a => if a then sqrtTwoP else sqrtTwoQ)
    (fun j => if j then G else sqrtTwoQ * G)

lemma sqrt_two_gt_one : 1 < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
  norm_num

lemma sqrt_two_lt_two : Real.sqrt 2 < 2 := by
  rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]
  norm_num

lemma sqrt_two_sq : (Real.sqrt 2) ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num)

lemma sqrtTwoQ_nonneg : 0 ≤ sqrtTwoQ := by
  dsimp [sqrtTwoQ]
  linarith [sqrt_two_gt_one]

lemma sqrtTwoQ_le_one : sqrtTwoQ ≤ 1 := by
  dsimp [sqrtTwoQ]
  linarith [sqrt_two_lt_two]

lemma sqrtTwoP_nonneg : 0 ≤ sqrtTwoP := by
  dsimp [sqrtTwoP]
  linarith [sqrt_two_lt_two]

lemma sqrtTwoP_le_one : sqrtTwoP ≤ 1 := by
  dsimp [sqrtTwoP]
  linarith [sqrt_two_gt_one]

lemma sqrtTwoOffer_within {G : ℝ} (hG : 0 ≤ G) : (sqrtTwoOffer G).Within G := by
  unfold sqrtTwoOffer
  apply own_within
  · constructor
    · intro a
      cases a <;> simp [sqrtTwoLot, sqrtTwoP_nonneg, sqrtTwoQ_nonneg]
    · simp only [sqrtTwoLot, Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false]
      dsimp [sqrtTwoP, sqrtTwoQ]
      ring
  · intro j
    cases j
    · simp [sqrtTwoGain, hG]
    · simp only [sqrtTwoGain, Bool.false_eq_true, ite_true]
      exact ⟨mul_nonneg sqrtTwoQ_nonneg hG,
        (mul_le_mul_of_nonneg_right sqrtTwoQ_le_one hG).trans_eq (one_mul G)⟩

lemma sqrtTwoOfferMirror_within {G : ℝ} (hG : 0 ≤ G) :
    (sqrtTwoOfferMirror G).Within G := by
  unfold sqrtTwoOfferMirror
  apply own_within
  · constructor
    · intro a
      cases a <;> simp [sqrtTwoP_nonneg, sqrtTwoQ_nonneg]
    · simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false]
      dsimp [sqrtTwoP, sqrtTwoQ]
      ring
  · intro j
    cases j
    · simp only [Bool.false_eq_true, ite_false]
      exact ⟨mul_nonneg sqrtTwoQ_nonneg hG,
        (mul_le_mul_of_nonneg_right sqrtTwoQ_le_one hG).trans_eq (one_mul G)⟩
    · simp [hG]

/-- The two moves from `(G/2, -G/2)` under `sqrtTwoOffer`. -/
lemma sqrtTwoOffer_move_false (G : ℝ) :
    move (G / 2, -G / 2) (sqrtTwoOffer G) false =
      (threeConstant * G, (1 / 2 - Real.sqrt 2) * G) := by
  apply Prod.ext <;>
    simp [move, sqrtTwoOffer, sqrtTwoLot, sqrtTwoGain, sqrtTwoP, sqrtTwoQ,
      threeConstant, shiftMean, Offer.mean, own, Fintype.sum_bool] <;>
    ring_nf <;> rw [sqrt_two_sq] <;> ring

lemma sqrtTwoOffer_move_true (G : ℝ) :
    move (G / 2, -G / 2) (sqrtTwoOffer G) true =
      ((3 * (3 - 2 * Real.sqrt 2) / 2) * G,
        ((3 - 2 * Real.sqrt 2) / 2) * G) := by
  apply Prod.ext <;>
    simp [move, sqrtTwoOffer, sqrtTwoLot, sqrtTwoGain, sqrtTwoP, sqrtTwoQ,
      shiftMean, Offer.mean, own, Fintype.sum_bool] <;>
    ring_nf <;> rw [sqrt_two_sq] <;> ring

/-- The two moves from `(-G/2, G/2)` under the mirrored offer. -/
lemma sqrtTwoOfferMirror_move_false (G : ℝ) :
    move (-G / 2, G / 2) (sqrtTwoOfferMirror G) false =
      (((3 - 2 * Real.sqrt 2) / 2) * G,
        (3 * (3 - 2 * Real.sqrt 2) / 2) * G) := by
  apply Prod.ext <;>
    simp [move, sqrtTwoOfferMirror, sqrtTwoP, sqrtTwoQ,
      shiftMean, Offer.mean, own, Fintype.sum_bool] <;>
    ring_nf <;> rw [sqrt_two_sq] <;> ring

lemma sqrtTwoOfferMirror_move_true (G : ℝ) :
    move (-G / 2, G / 2) (sqrtTwoOfferMirror G) true =
      ((1 / 2 - Real.sqrt 2) * G, threeConstant * G) := by
  apply Prod.ext <;>
    simp [move, sqrtTwoOfferMirror, sqrtTwoP, sqrtTwoQ, threeConstant,
      shiftMean, Offer.mean, own, Fintype.sum_bool] <;>
    ring_nf <;> rw [sqrt_two_sq] <;> ring

/-- The fair first offer leaves the two opposite half-difference states. -/
lemma extreme_move_origin_false (G : ℝ) :
    move (0, 0) (extreme G) false = (G / 2, -G / 2) := by
  apply Prod.ext <;>
    simp [move, extreme, shiftMean, Offer.mean, own, Fintype.sum_bool] <;> ring

lemma extreme_move_origin_true (G : ℝ) :
    move (0, 0) (extreme G) true = (-G / 2, G / 2) := by
  apply Prod.ext <;>
    simp [move, extreme, shiftMean, Offer.mean, own, Fintype.sum_bool] <;> ring

/-- The first continuation after the explicit second offer has the target
value as its first coordinate. -/
lemma threeConstant_le_value_one_left_false {G : ℝ} (hG : 0 ≤ G) :
    threeConstant * G ≤
      value G 1 (move (G / 2, -G / 2) (sqrtTwoOffer G) false) := by
  rw [value_one_eq_oneValue hG, sqrtTwoOffer_move_false]
  exact le_max_left _ _

/-- In the second continuation, the averaged threshold is the target. -/
lemma threeConstant_le_value_one_left_true {G : ℝ} (hG : 0 ≤ G) :
    threeConstant * G ≤
      value G 1 (move (G / 2, -G / 2) (sqrtTwoOffer G) true) := by
  rw [value_one_eq_oneValue hG, sqrtTwoOffer_move_true]
  unfold oneValue
  have hthird :
      ((3 * (3 - 2 * Real.sqrt 2) / 2) * G +
        ((3 - 2 * Real.sqrt 2) / 2) * G + G) / 2 = threeConstant * G := by
    dsimp [threeConstant]
    ring
  rw [hthird]
  exact (le_max_right _ _).trans (le_max_right _ _)

lemma threeConstant_le_value_one_mirror_false {G : ℝ} (hG : 0 ≤ G) :
    threeConstant * G ≤
      value G 1 (move (-G / 2, G / 2) (sqrtTwoOfferMirror G) false) := by
  rw [value_one_eq_oneValue hG, sqrtTwoOfferMirror_move_false]
  unfold oneValue
  have hthird :
      (((3 - 2 * Real.sqrt 2) / 2) * G +
        (3 * (3 - 2 * Real.sqrt 2) / 2) * G + G) / 2 = threeConstant * G := by
    dsimp [threeConstant]
    ring
  rw [hthird]
  exact (le_max_right _ _).trans (le_max_right _ _)

lemma threeConstant_le_value_one_mirror_true {G : ℝ} (hG : 0 ≤ G) :
    threeConstant * G ≤
      value G 1 (move (-G / 2, G / 2) (sqrtTwoOfferMirror G) true) := by
  rw [value_one_eq_oneValue hG, sqrtTwoOfferMirror_move_true]
  exact (le_max_left _ _).trans (le_max_right _ _)

/-- The explicit second offer certifies the target two-step value from the
first fair-offer state. -/
lemma threeConstant_le_value_two_left {G : ℝ} (hG : 0 ≤ G) :
    threeConstant * G ≤ value G 2 (G / 2, -G / 2) := by
  change threeConstant * G ≤
    sSup (nextValues G (value G 1) (G / 2, -G / 2))
  have hmem : min
      (value G 1 (move (G / 2, -G / 2) (sqrtTwoOffer G) false))
      (value G 1 (move (G / 2, -G / 2) (sqrtTwoOffer G) true)) ∈
      nextValues G (value G 1) (G / 2, -G / 2) :=
    ⟨sqrtTwoOffer G, sqrtTwoOffer_within hG, rfl⟩
  have hle : threeConstant * G ≤ min
      (value G 1 (move (G / 2, -G / 2) (sqrtTwoOffer G) false))
      (value G 1 (move (G / 2, -G / 2) (sqrtTwoOffer G) true)) :=
    le_min (threeConstant_le_value_one_left_false hG)
      (threeConstant_le_value_one_left_true hG)
  exact hle.trans (le_csSup (nextValues_bddAbove hG 1 (G / 2, -G / 2)) hmem)

/-- The mirrored second offer certifies the same bound from the opposite
state. -/
lemma threeConstant_le_value_two_right {G : ℝ} (hG : 0 ≤ G) :
    threeConstant * G ≤ value G 2 (-G / 2, G / 2) := by
  change threeConstant * G ≤
    sSup (nextValues G (value G 1) (-G / 2, G / 2))
  have hmem : min
      (value G 1 (move (-G / 2, G / 2) (sqrtTwoOfferMirror G) false))
      (value G 1 (move (-G / 2, G / 2) (sqrtTwoOfferMirror G) true)) ∈
      nextValues G (value G 1) (-G / 2, G / 2) :=
    ⟨sqrtTwoOfferMirror G, sqrtTwoOfferMirror_within hG, rfl⟩
  have hle : threeConstant * G ≤ min
      (value G 1 (move (-G / 2, G / 2) (sqrtTwoOfferMirror G) false))
      (value G 1 (move (-G / 2, G / 2) (sqrtTwoOfferMirror G) true)) :=
    le_min (threeConstant_le_value_one_mirror_false hG)
      (threeConstant_le_value_one_mirror_true hG)
  exact hle.trans (le_csSup (nextValues_bddAbove hG 1 (-G / 2, G / 2)) hmem)

/-- **An improved horizon-three lower bound.**  The fair offer followed by
the explicit `sqrtTwoOffer` (or its mirror) proves
`value G 3 (0,0) ≥ (7/2 - 2*sqrt 2) * G`. -/
theorem value_three_origin_lower {G : ℝ} (hG : 0 ≤ G) :
    threeConstant * G ≤ value G 3 (0, 0) := by
  change threeConstant * G ≤ sSup (nextValues G (value G 2) (0, 0))
  have hmem : min
      (value G 2 (move (0, 0) (extreme G) false))
      (value G 2 (move (0, 0) (extreme G) true)) ∈
      nextValues G (value G 2) (0, 0) :=
    ⟨extreme G, extreme_within hG, rfl⟩
  have hleft : threeConstant * G ≤ value G 2 (move (0, 0) (extreme G) false) := by
    rw [extreme_move_origin_false]
    exact threeConstant_le_value_two_left hG
  have hright : threeConstant * G ≤ value G 2 (move (0, 0) (extreme G) true) := by
    rw [extreme_move_origin_true]
    exact threeConstant_le_value_two_right hG
  exact (le_min hleft hright).trans
    (le_csSup (nextValues_bddAbove hG 2 (0, 0)) hmem)


/-- The normalized form of the horizon-three lower bound. -/
theorem value_three_origin_lower_normalized {G : ℝ} (hG : 0 ≤ G) :
    (threeConstant / Real.sqrt 3) * G * Real.sqrt 3 ≤ value G 3 (0, 0) := by
  have h := value_three_origin_lower hG
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  convert h using 1 <;> field_simp [h3] <;> ring

lemma sqrt_two_gt_707_500 : (707 / 500 : ℝ) < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 707 / 500)]
  norm_num

lemma sqrt_three_lt_26_15 : Real.sqrt 3 < (26 / 15 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 26 / 15)]
  norm_num

/-- The new horizon-three ratio is strictly larger than the old horizon-two
ratio `(4 - 2*sqrt 3)/sqrt 2`. -/
lemma old_constant_lt_three_normalized :
    (4 - 2 * Real.sqrt 3) / Real.sqrt 2 < threeConstant / Real.sqrt 3 := by
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h2sq : (Real.sqrt 2) ^ 2 = 2 := sqrt_two_sq
  have h3sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [div_lt_div_iff₀ h2pos h3pos]
  have hleft : (4 - 2 * Real.sqrt 3) * Real.sqrt 3 =
      4 * Real.sqrt 3 - 6 := by
    linear_combination -2 * h3sq
  have hright : threeConstant * Real.sqrt 2 =
      (7 / 2) * Real.sqrt 2 - 4 := by
    dsimp [threeConstant]
    linear_combination -2 * h2sq
  rw [hleft, hright]
  nlinarith [sqrt_two_gt_707_500, sqrt_three_lt_26_15]


end SafeAgents.Ledger.TwoPersonThreeStep

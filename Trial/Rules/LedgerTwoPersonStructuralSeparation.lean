import Trial.Rules.LedgerTwoPersonNormalForm
import Trial.Rules.LedgerTwoPersonRadialExact
import Trial.Rules.LedgerTwoPersonThreeStep
import Trial.Rules.LedgerTwoPersonStructure

/-!
# Restricted first offers in the two-person shortfall game

This file separates several natural restrictions on the first adversarial
offer from the unrestricted value.  At horizon two, requiring a fair lot,
person-swap symmetry, or a first move that stays on the centred line caps the
value at `G / 2`, strictly below the exact unrestricted value
`(4 - 2 * sqrt 3) * G`.  At horizon three the same is true for person-swap
symmetric offers (their exact restricted value is the horizon-two origin
value), while fair and centred first offers attain the current three-step
lower bound `(7 / 2 - 2 * sqrt 2) * G`.
-/

namespace SafeAgents.Ledger.TwoPersonStructuralSeparation

open Finset SafeAgents.Ledger SafeAgents.Ledger.TwoPersonOffers
  SafeAgents.Ledger.TwoPersonValue SafeAgents.Ledger.TwoPersonSmallHorizons
  SafeAgents.Ledger.TwoPersonMetric SafeAgents.Ledger.TwoPersonStructure
  SafeAgents.Ledger.TwoPersonRadialExact SafeAgents.Ledger.TwoPersonThreeStep
  SafeAgents.Ledger.TwoPersonValue.SqrtHalf

/-! ## Basic structural lemmas -/

/-- A fair first offer puts probability `1 / 2` on each action. -/
def FairLot (o : Offer Bool Bool) : Prop :=
  o.lot false = 1 / 2

/-- A person-swap symmetric offer is fixed by swapping the two persons. -/
def PersonSymmetric (o : Offer Bool Bool) : Prop :=
  swapOffer o = o

/-- A first offer from the origin is radial/centred when both of its moves
remain on the centred line `(x, -x)`. -/
def CenteredFirst (o : Offer Bool Bool) : Prop :=
  ∀ a : Bool, (move (0, 0) o a).1 + (move (0, 0) o a).2 = 0

/-- `zeroOffer` has a fair lot. -/
lemma fairLot_zeroOffer : FairLot zeroOffer := rfl

/-- `zeroOffer` is person-swap symmetric. -/
lemma personSymmetric_zeroOffer : PersonSymmetric zeroOffer := by
  unfold PersonSymmetric swapOffer zeroOffer
  congr 1
  funext a j
  cases j <;> rfl

/-- `zeroOffer` keeps the origin on the centred line. -/
lemma centeredFirst_zeroOffer : CenteredFirst zeroOffer := by
  intro a
  rw [move_zeroOffer]
  norm_num

/-- Weighted average form of the action shifts, in the two-action notation. -/
lemma weighted_shiftMean_two {G : ℝ} {o : Offer Bool Bool} (ho : o.Within G)
    (j : Bool) :
    o.lot false * shiftMean o false j + o.lot true * shiftMean o true j = 0 :=
  weighted_shiftMean o ho.law j

/-- At least one of the two action shifts in a coordinate is nonpositive. -/
lemma min_shiftMean_le_zero {G : ℝ} {o : Offer Bool Bool} (ho : o.Within G)
    (j : Bool) :
    min (shiftMean o false j) (shiftMean o true j) ≤ 0 := by
  have hw := weighted_shiftMean_two ho j
  have hp0 := ho.law.1 false
  have hq0 := ho.law.1 true
  have hsum : o.lot false + o.lot true = 1 := by
    simpa only [Fintype.sum_bool, add_comm] using ho.law.2
  by_contra h
  have hpos : 0 < min (shiftMean o false j) (shiftMean o true j) :=
    lt_of_not_ge h
  have hf : 0 < shiftMean o false j :=
    lt_of_lt_of_le hpos (min_le_left _ _)
  have ht : 0 < shiftMean o true j :=
    lt_of_lt_of_le hpos (min_le_right _ _)
  have hprod : 0 < o.lot false * shiftMean o false j +
      o.lot true * shiftMean o true j := by
    rcases eq_or_lt_of_le hp0 with hp | hp
    · have hpf : o.lot false = 0 := hp.symm
      have hq : o.lot true = 1 := by linarith
      rw [hpf, zero_mul, zero_add, hq, one_mul]
      exact ht
    · have hterm : 0 < o.lot false * shiftMean o false j := mul_pos hp hf
      have hnonneg : 0 ≤ o.lot true * shiftMean o true j :=
        mul_nonneg hq0 ht.le
      linarith
  linarith

/-- Bounds on the two shifts in one coordinate in terms of the opposite lot
probability. -/
lemma abs_shift_le_lot_mul {G : ℝ} (_hG : 0 ≤ G) {o : Offer Bool Bool}
    (ho : o.Within G) (j : Bool) :
    |shiftMean o false j| ≤ o.lot true * G ∧
      |shiftMean o true j| ≤ o.lot false * G := by
  let p := o.lot false
  let q := o.lot true
  let x := shiftMean o false j
  let y := shiftMean o true j
  have hp0 : 0 ≤ p := ho.law.1 false
  have hq0 : 0 ≤ q := ho.law.1 true
  have hpq : p + q = 1 := by
    dsimp only [p, q]
    simpa only [Fintype.sum_bool, add_comm] using ho.law.2
  have hx : p * x + q * y = 0 := by
    simpa only [p, q, x, y] using weighted_shiftMean_two ho j
  have hxy : x - y ≤ G := shiftMean_sub_le ho false true j
  have hyx : y - x ≤ G := shiftMean_sub_le ho true false j
  have hx_le : x ≤ q * G := fst_le_of_weighted hpq hx hq0 hxy
  have hy_le : y ≤ p * G := snd_le_of_weighted hpq hx hp0 hyx
  have hxneg : p * (-x) + q * (-y) = 0 := by linarith
  have hnegx_le : -x ≤ q * G :=
    fst_le_of_weighted hpq hxneg hq0 (by linarith : -x - -y ≤ G)
  have hnegy_le : -y ≤ p * G :=
    snd_le_of_weighted hpq hxneg hp0 (by linarith : -y - -x ≤ G)
  constructor
  · rw [abs_le]
    exact ⟨by linarith, hx_le⟩
  · rw [abs_le]
    exact ⟨by linarith, hy_le⟩

/-- Consequently, for every coordinate one of the two action shifts is at most
`G / 2` in absolute value. -/
lemma exists_abs_shift_le_half {G : ℝ} (hG : 0 ≤ G) {o : Offer Bool Bool}
    (ho : o.Within G) (j : Bool) :
    |shiftMean o false j| ≤ G / 2 ∨ |shiftMean o true j| ≤ G / 2 := by
  have hbounds := abs_shift_le_lot_mul hG ho j
  have hp0 := ho.law.1 false
  have hq0 := ho.law.1 true
  have hsum : o.lot false + o.lot true = 1 := by
    simpa only [Fintype.sum_bool, add_comm] using ho.law.2
  rcases le_total (o.lot true) (1 / 2) with hq | hq
  · left
    calc
      |shiftMean o false j| ≤ o.lot true * G := hbounds.1
      _ ≤ (1 / 2) * G := mul_le_mul_of_nonneg_right hq hG
      _ = G / 2 := by ring
  · right
    have hp : o.lot false ≤ 1 / 2 := by linarith
    calc
      |shiftMean o true j| ≤ o.lot false * G := hbounds.2
      _ ≤ (1 / 2) * G := mul_le_mul_of_nonneg_right hp hG
      _ = G / 2 := by ring

/-- In a fair offer, the true-action shift is the negative of the
false-action shift in each coordinate. -/
lemma fair_shift_true_eq_neg_false {G : ℝ} {o : Offer Bool Bool}
    (ho : o.Within G) (hfair : FairLot o) (j : Bool) :
    shiftMean o true j = - shiftMean o false j := by
  have hw := weighted_shiftMean_two ho j
  have hsum : o.lot false + o.lot true = 1 := by
    simpa only [Fintype.sum_bool, add_comm] using ho.law.2
  have hq : o.lot true = 1 / 2 := by
    dsimp only [FairLot] at hfair
    linarith
  dsimp only [FairLot] at hfair
  rw [hfair, hq] at hw
  linarith

/-- In a fair offer, every false-action shift in either coordinate is bounded
by `G / 2`. -/
lemma fair_abs_shift_false_le_half {G : ℝ} (hG : 0 ≤ G) {o : Offer Bool Bool}
    (ho : o.Within G) (hfair : FairLot o) (j : Bool) :
    |shiftMean o false j| ≤ G / 2 := by
  have hb := (abs_shift_le_lot_mul hG ho j).1
  have hq : o.lot true = 1 / 2 := by
    have hsum : o.lot false + o.lot true = 1 := by
      simpa only [Fintype.sum_bool, add_comm] using ho.law.2
    dsimp only [FairLot] at hfair
    linarith
  rw [hq] at hb
  calc
    |shiftMean o false j| ≤ (1 / 2) * G := hb
    _ = G / 2 := by ring

/-- In a person-swap symmetric offer, the shifts in the two coordinates of a
fixed action are equal. -/
lemma personSymmetric_shift_eq {o : Offer Bool Bool} (hsym : PersonSymmetric o)
    (a : Bool) :
    shiftMean o a true = shiftMean o a false := by
  have h := shiftMean_swapOffer o a true
  dsimp only [PersonSymmetric] at hsym
  rw [hsym] at h
  simpa using h

/-- A person-swap symmetric offer moves every diagonal state along the
diagonal. -/
lemma move_diag_of_personSymmetric {o : Offer Bool Bool} (hsym : PersonSymmetric o)
    (t : ℝ) (a : Bool) :
    move (t, t) o a =
      (t + shiftMean o a true, t + shiftMean o a true) := by
  apply Prod.ext
  · rfl
  · simp only [move]
    rw [personSymmetric_shift_eq hsym a]

/-! ## Restricted first-offer values -/

/-- The continuation values after one restricted valid first offer from the
origin, for a remaining horizon `n`. -/
noncomputable def restrictedFirstSet (G : ℝ) (n : ℕ)
    (P : Offer Bool Bool → Prop) : Set ℝ :=
  {x | ∃ o : Offer Bool Bool, o.Within G ∧ P o ∧
    x = min (value G n (move (0, 0) o false))
      (value G n (move (0, 0) o true))}

/-- The best value obtainable by a restricted first offer. -/
noncomputable def restrictedFirstValue (G : ℝ) (n : ℕ)
    (P : Offer Bool Bool → Prop) : ℝ :=
  sSup (restrictedFirstSet G n P)

/-- A generic exact-value lemma for a restricted first offer at horizon two,
when every restricted offer is bounded by `G / 2` and `zeroOffer` is allowed. -/
lemma restrictedFirstValue_one_eq_half {G : ℝ} (hG : 0 ≤ G)
    {P : Offer Bool Bool → Prop} (hzero : P zeroOffer)
    (hbound : ∀ o : Offer Bool Bool, o.Within G → P o →
      min (value G 1 (move (0, 0) o false))
        (value G 1 (move (0, 0) o true)) ≤ G / 2) :
    restrictedFirstValue G 1 P = G / 2 := by
  have hmem : G / 2 ∈ restrictedFirstSet G 1 P := by
    refine ⟨zeroOffer, zeroOffer_within hG, hzero, ?_⟩
    rw [move_zeroOffer, move_zeroOffer, value_one_origin hG, min_self]
  apply le_antisymm
  · apply csSup_le
    · exact ⟨G / 2, hmem⟩
    · rintro x ⟨o, ho, hP, rfl⟩
      exact hbound o ho hP
  · have hbdd : BddAbove (restrictedFirstSet G 1 P) := by
      refine ⟨G / 2, ?_⟩
      rintro x ⟨o, ho, hP, rfl⟩
      exact hbound o ho hP
    exact le_csSup hbdd hmem

/-! ### Horizon two: fair lots -/

/-- A fair first offer cannot reach the two-step origin value. -/
theorem fair_first_two_step_le_half {G : ℝ} (hG : 0 ≤ G) {o : Offer Bool Bool}
    (ho : o.Within G) (hfair : FairLot o) :
    min (value G 1 (move (0, 0) o false))
      (value G 1 (move (0, 0) o true)) ≤ G / 2 := by
  let x := shiftMean o false true
  let y := shiftMean o false false
  have hx : |x| ≤ G / 2 := by
    simpa only [x] using fair_abs_shift_false_le_half hG ho hfair true
  have hy : |y| ≤ G / 2 := by
    simpa only [y] using fair_abs_shift_false_le_half hG ho hfair false
  have htrue_true : shiftMean o true true = -x := by
    simpa only [x] using fair_shift_true_eq_neg_false ho hfair true
  have htrue_false : shiftMean o true false = -y := by
    simpa only [y] using fair_shift_true_eq_neg_false ho hfair false
  have hmove_false : move (0, 0) o false = (x, y) := by
    apply Prod.ext <;> simp [move, x, y]
  have hmove_true : move (0, 0) o true = (-x, -y) := by
    apply Prod.ext <;> simp [move, x, y, htrue_true, htrue_false]
  have hd : |(x - y) / 2| ≤ G / 2 := by
    have hsub : |x - y| ≤ |x| + |y| := abs_sub x y
    have hhalf : |(x - y) / 2| = |x - y| / 2 := by
      rw [abs_div]
      norm_num
    have hsum : |x| + |y| ≤ G := by linarith
    rw [hhalf]
    linarith
  have hval_false : value G 1 (move (0, 0) o false) =
      (x + y) / 2 + max |(x - y) / 2| (G / 2) := by
    rw [hmove_false, value_one_eq_oneValue hG, oneValue_eq_mid_add_max]
    simp only [mid, halfDiff]
  have hval_true : value G 1 (move (0, 0) o true) =
      -(x + y) / 2 + max |(x - y) / 2| (G / 2) := by
    rw [hmove_true, value_one_eq_oneValue hG, oneValue_eq_mid_add_max]
    simp only [mid, halfDiff]
    rw [show (-x - -y) / 2 = -((x - y) / 2) by ring, abs_neg]
    ring
  rw [hval_false, hval_true]
  have hM : max |(x - y) / 2| (G / 2) = G / 2 := max_eq_right hd
  rw [hM]
  by_cases hm : (x + y) / 2 ≤ 0
  · exact (min_le_left _ _).trans (by linarith)
  · have hmpos : 0 < (x + y) / 2 := lt_of_not_ge hm
    have hm' : -(x + y) / 2 ≤ 0 := by linarith
    exact (min_le_right _ _).trans (by linarith)

/-- The exact best value of a fair first offer at horizon two is `G / 2`. -/
theorem fairFirstValue_two_eq_half {G : ℝ} (hG : 0 ≤ G) :
    restrictedFirstValue G 1 FairLot = G / 2 :=
  restrictedFirstValue_one_eq_half hG fairLot_zeroOffer
    (fun _o ho hP => fair_first_two_step_le_half hG ho hP)

/-- At positive gain, every fair first offer is strictly suboptimal already at
horizon two. -/
theorem fair_first_two_step_strictly_suboptimal {G : ℝ} (hG : 0 < G)
    {o : Offer Bool Bool} (ho : o.Within G) (hfair : FairLot o) :
    min (value G 1 (move (0, 0) o false))
      (value G 1 (move (0, 0) o true)) < value G 2 (0, 0) := by
  have hle := fair_first_two_step_le_half hG.le ho hfair
  have hstrict : G / 2 < value G 2 (0, 0) := by
    rw [value_two_origin_pos hG]
    have := half_lt_two_constant
    nlinarith
  exact hle.trans_lt hstrict



/-! ### Person-swap symmetric first offers -/

/-- Value at a diagonal state is the origin value plus the common coordinate. -/
lemma value_diag_origin_add {G : ℝ} (hG : 0 ≤ G) (n : ℕ) (s : ℝ) :
    value G n (s, s) = value G n (0, 0) + s := by
  have h := value_translate hG n (0, 0) s
  have ht : TwoPersonMetric.translate s (0, 0) = (s, s) := by
    ext <;> change (0 : ℝ) + s = s <;> ring
  rw [ht] at h
  simpa using h

/-- A person-swap symmetric first offer is capped by `G / 2` at horizon two. -/
theorem personSymmetric_first_two_step_le_half {G : ℝ} (hG : 0 ≤ G)
    {o : Offer Bool Bool} (ho : o.Within G) (hsym : PersonSymmetric o) :
    min (value G 1 (move (0, 0) o false))
      (value G 1 (move (0, 0) o true)) ≤ G / 2 := by
  let sf := shiftMean o false true
  let st := shiftMean o true true
  have hvf : value G 1 (move (0, 0) o false) = G / 2 + sf := by
    have hm : move (0, 0) o false = (sf, sf) := by
      simpa only [sf, zero_add] using move_diag_of_personSymmetric hsym 0 false
    rw [hm, value_diag_origin_add hG 1 sf, value_one_origin hG]
  have hvt : value G 1 (move (0, 0) o true) = G / 2 + st := by
    have hm : move (0, 0) o true = (st, st) := by
      simpa only [st, zero_add] using move_diag_of_personSymmetric hsym 0 true
    rw [hm, value_diag_origin_add hG 1 st, value_one_origin hG]
  rw [hvf, hvt]
  have hmin : min sf st ≤ 0 := by
    simpa only [sf, st] using min_shiftMean_le_zero ho true
  rcases (min_le_iff.mp hmin) with hsf | hst
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

/-- The exact best person-symmetric first offer at horizon two is `G / 2`. -/
theorem personSymmetricFirstValue_two_eq_half {G : ℝ} (hG : 0 ≤ G) :
    restrictedFirstValue G 1 PersonSymmetric = G / 2 :=
  restrictedFirstValue_one_eq_half hG personSymmetric_zeroOffer
    (fun _o ho hP => personSymmetric_first_two_step_le_half hG ho hP)

/-- A person-swap symmetric first offer is capped by the horizon-two origin
value when three steps remain. -/
theorem personSymmetric_first_three_step_le_two {G : ℝ} (hG : 0 ≤ G)
    {o : Offer Bool Bool} (ho : o.Within G) (hsym : PersonSymmetric o) :
    min (value G 2 (move (0, 0) o false))
      (value G 2 (move (0, 0) o true)) ≤ value G 2 (0, 0) := by
  let sf := shiftMean o false true
  let st := shiftMean o true true
  have hvf : value G 2 (move (0, 0) o false) = value G 2 (0, 0) + sf := by
    have hm : move (0, 0) o false = (sf, sf) := by
      simpa only [sf, zero_add] using move_diag_of_personSymmetric hsym 0 false
    rw [hm, value_diag_origin_add hG 2 sf]
  have hvt : value G 2 (move (0, 0) o true) = value G 2 (0, 0) + st := by
    have hm : move (0, 0) o true = (st, st) := by
      simpa only [st, zero_add] using move_diag_of_personSymmetric hsym 0 true
    rw [hm, value_diag_origin_add hG 2 st]
  rw [hvf, hvt]
  have hmin : min sf st ≤ 0 := by
    simpa only [sf, st] using min_shiftMean_le_zero ho true
  rcases (min_le_iff.mp hmin) with hsf | hst
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

/-- A generic exact-value lemma: if `K` is attained by a restricted first
offer and bounds all restricted first offers, it is the restricted value. -/
lemma restrictedFirstValue_eq_of_mem {G : ℝ} {n : ℕ} {K : ℝ}
    {P : Offer Bool Bool → Prop}
    (hmem : K ∈ restrictedFirstSet G n P)
    (hbound : ∀ x ∈ restrictedFirstSet G n P, x ≤ K) :
    restrictedFirstValue G n P = K := by
  apply le_antisymm
  · exact csSup_le ⟨K, hmem⟩ hbound
  · exact le_csSup ⟨K, hbound⟩ hmem

/-- The exact best person-symmetric first offer at horizon three is the
horizon-two origin value. -/
theorem personSymmetricFirstValue_three_eq_two {G : ℝ} (hG : 0 ≤ G) :
    restrictedFirstValue G 2 PersonSymmetric = value G 2 (0, 0) := by
  have hmem : value G 2 (0, 0) ∈ restrictedFirstSet G 2 PersonSymmetric := by
    refine ⟨zeroOffer, zeroOffer_within hG, personSymmetric_zeroOffer, ?_⟩
    rw [move_zeroOffer, move_zeroOffer, min_self]
  exact restrictedFirstValue_eq_of_mem hmem
    (by
      rintro x ⟨o, ho, hP, rfl⟩
      exact personSymmetric_first_three_step_le_two hG ho hP)

/-! ### Comparing the two- and three-step constants -/

lemma sqrt_two_lt_three_halves : Real.sqrt 2 < (3 / 2 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < (3 / 2 : ℝ))]
  norm_num

/-- The exact two-step origin constant is strictly below the current
three-step lower constant. -/
lemma two_constant_lt_threeConstant :
    (4 - 2 * Real.sqrt 3) < threeConstant := by
  have h2lt : Real.sqrt 2 < 2 := sqrt_two_lt_two
  have h3lt : Real.sqrt 3 < 2 := sqrt_three_lt_two
  have h2sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hprod : (Real.sqrt 3 - Real.sqrt 2) * (Real.sqrt 3 + Real.sqrt 2) = 1 := by
    nlinarith [h2sq, h3sq]
  have hsum_lt : Real.sqrt 3 + Real.sqrt 2 < 4 := by linarith
  have hdiff_pos : 0 < Real.sqrt 3 - Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 3, Real.sqrt_nonneg 2, h2sq, h3sq]
  have hdiff_mul := mul_lt_mul_of_pos_left hsum_lt hdiff_pos
  have hdiff : (1 / 4 : ℝ) < Real.sqrt 3 - Real.sqrt 2 := by
    nlinarith [hprod, hdiff_mul]
  dsimp only [threeConstant]
  linarith

/-- At horizon three, a person-swap symmetric first offer is strictly
suboptimal whenever the unrestricted three-step lower bound is available. -/
theorem personSymmetric_first_three_step_strictly_suboptimal {G : ℝ} (hG : 0 < G)
    {o : Offer Bool Bool} (ho : o.Within G) (hsym : PersonSymmetric o) :
    min (value G 2 (move (0, 0) o false))
      (value G 2 (move (0, 0) o true)) < value G 3 (0, 0) := by
  have hle := personSymmetric_first_three_step_le_two hG.le ho hsym
  have hlt : value G 2 (0, 0) < value G 3 (0, 0) := by
    calc
      value G 2 (0, 0) < threeConstant * G := by
        rw [value_two_origin_pos hG]
        exact mul_lt_mul_of_pos_right two_constant_lt_threeConstant hG
      _ ≤ value G 3 (0, 0) := value_three_origin_lower hG.le
  exact hle.trans_lt hlt

/-! ### Radial helpers used by fair and centred first offers -/

/-- Scalar inequality behind the upper bound on the two-step radial value on
`[0, G / 2]`. -/
lemma radial_scalar_le_threeConstant {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    4 - t - 2 * Real.sqrt (3 - 2 * t) ≤ 7 / 2 - 2 * Real.sqrt 2 := by
  let δ := 1 / 2 - t
  have hδ0 : 0 ≤ δ := by dsimp only [δ]; linarith
  have hδle : δ ≤ 1 / 2 := by dsimp only [δ]; linarith
  have hsqrt2 : Real.sqrt 2 < (3 / 2 : ℝ) := sqrt_two_lt_three_halves
  have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcoef : Real.sqrt 2 + δ / 4 ≤ 2 := by linarith
  have hprod : δ * (Real.sqrt 2 + δ / 4) ≤ δ * 2 :=
    mul_le_mul_of_nonneg_left hcoef hδ0
  have hsquare : (Real.sqrt 2 + δ / 2) ^ 2 ≤ 2 + 2 * δ := by
    have hexp : (Real.sqrt 2 + δ / 2) ^ 2 =
        2 + δ * (Real.sqrt 2 + δ / 4) := by
      have h1 : (Real.sqrt 2 + δ / 2) ^ 2 =
          (Real.sqrt 2) ^ 2 + δ * Real.sqrt 2 + δ ^ 2 / 4 := by ring
      rw [h1, hsqrt2_sq]
      ring
    rw [hexp]
    linarith [hprod]
  have harg : 3 - 2 * t = 2 + 2 * δ := by dsimp only [δ]; ring
  have hleft0 : 0 ≤ Real.sqrt 2 + δ / 2 :=
    add_nonneg (Real.sqrt_nonneg 2) (div_nonneg hδ0 (by norm_num : (0 : ℝ) ≤ 2))
  have hright0 : 0 ≤ 2 + 2 * δ := by linarith
  have hle : Real.sqrt 2 + δ / 2 ≤ Real.sqrt (3 - 2 * t) := by
    rw [harg, Real.le_sqrt hleft0 hright0]
    exact hsquare
  have hle' : Real.sqrt 2 + (1 / 2 - t) / 2 ≤ Real.sqrt (3 - 2 * t) := by
    simpa only [δ] using hle
  linarith

/-- The two-step radial value on `|h| ≤ G / 2` is at most the current
three-step constant. -/
lemma radialValue_two_le_threeConstant_of_abs_le_half {G h : ℝ} (hG : 0 < G)
    (hh : |h| ≤ G / 2) :
    radialValue G 2 h ≤ threeConstant * G := by
  by_cases hzero : h = 0
  · subst h
    unfold radialValue
    simp only [neg_zero]
    rw [value_two_origin_pos hG]
    exact mul_le_mul_of_nonneg_right two_constant_lt_threeConstant.le hG.le
  · rw [radialValue_two_eq_of_ne hG hzero]
    have hleG : |h| ≤ G := by linarith
    rw [if_pos hleG]
    let t := |h| / G
    have ht0 : 0 ≤ t := div_nonneg (abs_nonneg h) hG.le
    have ht : t ≤ 1 / 2 := by
      dsimp only [t]
      rw [div_le_iff₀ hG]
      linarith
    have habs : |h| = G * t := by
      dsimp only [t]
      field_simp [hG.ne']
    have hscalar := radial_scalar_le_threeConstant ht0 ht
    have hleft : 4 * G - |h| - 2 * G * Real.sqrt (3 - 2 * (|h| / G)) =
        G * (4 - t - 2 * Real.sqrt (3 - 2 * t)) := by
      have ht_eq : |h| / G = t := rfl
      rw [ht_eq, habs]
      ring
    rw [hleft]
    have hright : threeConstant * G = G * (7 / 2 - 2 * Real.sqrt 2) := by
      dsimp only [threeConstant]
      ring
    rw [hright]
    exact mul_le_mul_of_nonneg_left hscalar hG.le

/-! ### Centred (radial-preserving) first offers -/

lemma centered_shift_eq_neg {o : Offer Bool Bool} (hc : CenteredFirst o) (a : Bool) :
    shiftMean o a false = - shiftMean o a true := by
  have h := hc a
  simp only [move, zero_add] at h
  linarith

lemma centered_move_eq {o : Offer Bool Bool} (hc : CenteredFirst o) (a : Bool) :
    move (0, 0) o a = (shiftMean o a true, -shiftMean o a true) := by
  apply Prod.ext
  · simp only [move, zero_add]
  · simp only [move, zero_add]
    rw [centered_shift_eq_neg hc a]

/-- A centred first offer is capped by `G / 2` at horizon two. -/
theorem centered_first_two_step_le_half {G : ℝ} (hG : 0 ≤ G)
    {o : Offer Bool Bool} (ho : o.Within G) (hc : CenteredFirst o) :
    min (value G 1 (move (0, 0) o false))
      (value G 1 (move (0, 0) o true)) ≤ G / 2 := by
  rcases exists_abs_shift_le_half hG ho true with hf | ht
  · have hm : move (0, 0) o false =
        (shiftMean o false true, -shiftMean o false true) := centered_move_eq hc false
    have hv : value G 1 (move (0, 0) o false) =
        radialValue G 1 (shiftMean o false true) := by
      rw [hm]
      rfl
    rw [hv, radialValue_one hG]
    have hmax : max |shiftMean o false true| (G / 2) ≤ G / 2 :=
      max_le hf le_rfl
    exact (min_le_left _ _).trans hmax
  · have hm : move (0, 0) o true =
        (shiftMean o true true, -shiftMean o true true) := centered_move_eq hc true
    have hv : value G 1 (move (0, 0) o true) =
        radialValue G 1 (shiftMean o true true) := by
      rw [hm]
      rfl
    rw [hv, radialValue_one hG]
    have hmax : max |shiftMean o true true| (G / 2) ≤ G / 2 :=
      max_le ht le_rfl
    exact (min_le_right _ _).trans hmax

/-- The exact best centred first offer at horizon two is `G / 2`. -/
theorem centeredFirstValue_two_eq_half {G : ℝ} (hG : 0 ≤ G) :
    restrictedFirstValue G 1 CenteredFirst = G / 2 :=
  restrictedFirstValue_one_eq_half hG centeredFirst_zeroOffer
    (fun _o ho hP => centered_first_two_step_le_half hG ho hP)

/-- A centred first offer is capped by the current three-step constant at
horizon three. -/
theorem centered_first_three_step_le_threeConstant {G : ℝ} (hG : 0 < G)
    {o : Offer Bool Bool} (ho : o.Within G) (hc : CenteredFirst o) :
    min (value G 2 (move (0, 0) o false))
      (value G 2 (move (0, 0) o true)) ≤ threeConstant * G := by
  rcases exists_abs_shift_le_half hG.le ho true with hf | ht
  · have hm : move (0, 0) o false =
        (shiftMean o false true, -shiftMean o false true) := centered_move_eq hc false
    have hv : value G 2 (move (0, 0) o false) =
        radialValue G 2 (shiftMean o false true) := by
      rw [hm]
      rfl
    rw [hv]
    have hrad := radialValue_two_le_threeConstant_of_abs_le_half hG hf
    exact (min_le_left _ _).trans hrad
  · have hm : move (0, 0) o true =
        (shiftMean o true true, -shiftMean o true true) := centered_move_eq hc true
    have hv : value G 2 (move (0, 0) o true) =
        radialValue G 2 (shiftMean o true true) := by
      rw [hm]
      rfl
    rw [hv]
    have hrad := radialValue_two_le_threeConstant_of_abs_le_half hG ht
    exact (min_le_right _ _).trans hrad

end SafeAgents.Ledger.TwoPersonStructuralSeparation

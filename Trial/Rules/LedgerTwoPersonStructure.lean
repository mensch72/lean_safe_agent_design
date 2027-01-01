import Trial.Rules.LedgerTwoPersonHalf
import Trial.Rules.LedgerTwoPersonSmallHorizons

/-!
# Structural properties of the two-person shortfall value

This file collects structural facts about `SafeAgents.Ledger.TwoPersonValue.value`:
symmetry under swapping the two persons, translation equivariance in the common
coordinate, scaling/homogeneity, and the exact parameterization of the admissible
one-step moves.  Together these reduce the two-dimensional Bellman recursion to a
one-dimensional even operator on `halfDiff`.
-/

namespace SafeAgents.Ledger.TwoPersonStructure

open Finset SafeAgents.Ledger.TwoPersonOffers SafeAgents.Ledger.TwoPersonValue
open SafeAgents.Ledger.TwoPersonValue.SqrtHalf (mid halfDiff)
open SafeAgents.Ledger.TwoPersonSmallHorizons

/-! ## Swap symmetry -/

/-- Swap the two persons in a shortfall pair. -/
def swapState (D : ℝ × ℝ) : ℝ × ℝ := (D.2, D.1)

/-- Swap the two persons in an offer, keeping the lot on the actions. -/
noncomputable def swapOffer (o : Offer Bool Bool) : Offer Bool Bool where
  lot := o.lot
  gain a j := if j then o.gain a false else o.gain a true

theorem swapState_involutive (D : ℝ × ℝ) : swapState (swapState D) = D := rfl

@[simp] theorem swapOffer_lot (o : Offer Bool Bool) (a : Bool) :
    (swapOffer o).lot a = o.lot a := rfl

theorem swapOffer_gain (o : Offer Bool Bool) (a j : Bool) :
    (swapOffer o).gain a j = if j then o.gain a false else o.gain a true := rfl

theorem swapOffer_swapOffer (o : Offer Bool Bool) : swapOffer (swapOffer o) = o := by
  cases o with
  | mk lot gain =>
    simp only [swapOffer]
    congr
    funext a j
    cases j <;> rfl

theorem swapOffer_within {G : ℝ} {o : Offer Bool Bool} (ho : o.Within G) :
    (swapOffer o).Within G := by
  rcases ho with ⟨hlaw, hnonneg, hle⟩
  refine ⟨hlaw, ?_, ?_⟩
  · intro a j
    cases j <;> simp [swapOffer, hnonneg]
  · intro a j
    cases j <;> simp [swapOffer, hle]

theorem mean_swapOffer (o : Offer Bool Bool) (j : Bool) :
    (swapOffer o).mean j = if j then o.mean false else o.mean true := by
  cases j
  · unfold Offer.mean
    simp [swapOffer]
  · unfold Offer.mean
    simp [swapOffer]

theorem shiftMean_swapOffer (o : Offer Bool Bool) (a j : Bool) :
    shiftMean (swapOffer o) a j = if j then shiftMean o a false else shiftMean o a true := by
  unfold shiftMean
  rw [mean_swapOffer]
  cases j <;> simp [swapOffer]

theorem move_swapState (D : ℝ × ℝ) (o : Offer Bool Bool) (a : Bool) :
    move (swapState D) (swapOffer o) a = swapState (move D o a) := by
  apply Prod.ext <;> simp [move, swapState, shiftMean_swapOffer]

/-! ## Translation equivariance in the common coordinate -/

theorem move_add_const (D : ℝ × ℝ) (o : Offer Bool Bool) (a : Bool) (c : ℝ) :
    move (D.1 + c, D.2 + c) o a = ((move D o a).1 + c, (move D o a).2 + c) := by
  apply Prod.ext <;> simp [move] <;> ring

theorem value_swap {G : ℝ} (n : ℕ) (D : ℝ × ℝ) :
    value G n (swapState D) = value G n D := by
  induction n generalizing D with
  | zero =>
    change max D.2 D.1 = max D.1 D.2
    exact max_comm _ _
  | succ n ih =>
    change sSup (nextValues G (value G n) (swapState D)) =
      sSup (nextValues G (value G n) D)
    have hset : nextValues G (value G n) (swapState D) =
        nextValues G (value G n) D := by
      ext x
      constructor
      · rintro ⟨o, ho, rfl⟩
        refine ⟨swapOffer o, swapOffer_within ho, ?_⟩
        have hmove : ∀ a, move (swapState D) o a =
            swapState (move D (swapOffer o) a) := by
          intro a
          have h := move_swapState D (swapOffer o) a
          rw [swapOffer_swapOffer] at h
          exact h
        simp only [hmove, ih]
      · rintro ⟨o, ho, rfl⟩
        refine ⟨swapOffer o, swapOffer_within ho, ?_⟩
        have hmove : ∀ a, move (swapState D) (swapOffer o) a =
            swapState (move D o a) := fun a => move_swapState D o a
        simp only [hmove, ih]
    rw [hset]

theorem value_swapState {G : ℝ} (n : ℕ) (a b : ℝ) :
    value G n (b, a) = value G n (a, b) := by
  change value G n (swapState (a, b)) = value G n (a, b)
  exact value_swap n (a, b)

/-! ## Translation equivariance -/

lemma csSup_add_const {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddAbove S) (c : ℝ) :
    sSup {x : ℝ | ∃ y ∈ S, x = y + c} = sSup S + c := by
  set T : Set ℝ := {x : ℝ | ∃ y ∈ S, x = y + c}
  have hTne : T.Nonempty := by
    rcases hne with ⟨y, hy⟩
    exact ⟨y + c, y, hy, rfl⟩
  have hTbdd : BddAbove T := by
    rcases hbdd with ⟨B, hB⟩
    refine ⟨B + c, ?_⟩
    rintro x ⟨y, hy, rfl⟩
    linarith [hB hy]
  apply le_antisymm
  · apply csSup_le hTne
    rintro x ⟨y, hy, rfl⟩
    linarith [le_csSup hbdd hy]
  · have hle : sSup S ≤ sSup T - c := by
      apply csSup_le hne
      intro y hy
      have hmem : y + c ∈ T := ⟨y, hy, rfl⟩
      have h : y + c ≤ sSup T := le_csSup hTbdd hmem
      linarith
    linarith

theorem value_add_const {G : ℝ} (hG : 0 ≤ G) (n : ℕ) (D : ℝ × ℝ) (c : ℝ) :
    value G n (D.1 + c, D.2 + c) = value G n D + c := by
  induction n generalizing D with
  | zero =>
    change max (D.1 + c) (D.2 + c) = max D.1 D.2 + c
    rw [max_add_add_right]
  | succ n ih =>
    change sSup (nextValues G (value G n) (D.1 + c, D.2 + c)) =
      sSup (nextValues G (value G n) D) + c
    have hset : nextValues G (value G n) (D.1 + c, D.2 + c) =
        {x : ℝ | ∃ y ∈ nextValues G (value G n) D, x = y + c} := by
      ext x
      constructor
      · rintro ⟨o, ho, rfl⟩
        refine ⟨min (value G n (move D o false)) (value G n (move D o true)),
          ⟨o, ho, rfl⟩, ?_⟩
        have hf : value G n (move (D.1 + c, D.2 + c) o false) =
            value G n (move D o false) + c := by
          rw [move_add_const, ih]
        have ht : value G n (move (D.1 + c, D.2 + c) o true) =
            value G n (move D o true) + c := by
          rw [move_add_const, ih]
        rw [hf, ht, min_add_add_right]
      · rintro ⟨y, ⟨o, ho, rfl⟩, rfl⟩
        refine ⟨o, ho, ?_⟩
        have hf : value G n (move (D.1 + c, D.2 + c) o false) =
            value G n (move D o false) + c := by
          rw [move_add_const, ih]
        have ht : value G n (move (D.1 + c, D.2 + c) o true) =
            value G n (move D o true) + c := by
          rw [move_add_const, ih]
        rw [hf, ht, min_add_add_right]
    rw [hset, csSup_add_const (nextValues_nonempty hG _ _)
      (nextValues_bddAbove hG n D) c]


/-! ## Reduction to a one-dimensional even function of `halfDiff` -/

/-- The value at a state with zero mean, i.e. state `(h, -h)`. -/
noncomputable def centerValue (G : ℝ) (n : ℕ) (h : ℝ) : ℝ :=
  value G n (h, -h)

theorem centerValue_even (G : ℝ) (n : ℕ) (h : ℝ) :
    centerValue G n (-h) = centerValue G n h := by
  unfold centerValue
  rw [neg_neg]
  exact (value_swapState n (-h) h).symm

/-- The two-person value depends only on the mean and the half-difference:
`value G n D = mid D + centerValue G n (halfDiff D)`. -/
theorem value_eq_mid_add_center {G : ℝ} (hG : 0 ≤ G) (n : ℕ) (D : ℝ × ℝ) :
    value G n D = mid D + centerValue G n (halfDiff D) := by
  let E : ℝ × ℝ := (halfDiff D, -halfDiff D)
  have hD : D = (E.1 + mid D, E.2 + mid D) := by
    apply Prod.ext <;>
      simp [E, mid, halfDiff] <;> ring
  calc
    value G n D = value G n (E.1 + mid D, E.2 + mid D) := by
      conv_lhs => rw [hD]
    _ = value G n E + mid D := value_add_const hG n E (mid D)
    _ = mid D + centerValue G n (halfDiff D) := by
      unfold centerValue E
      ring

theorem centerValue_zero (G : ℝ) (h : ℝ) :
    centerValue G 0 h = |h| := by
  unfold centerValue value
  rw [abs_eq_max_neg]

theorem centerValue_one {G : ℝ} (hG : 0 ≤ G) (h : ℝ) :
    centerValue G 1 h = max |h| (G / 2) := by
  unfold centerValue
  rw [value_one_eq_oneValue hG]
  unfold oneValue
  have hG2 : (h + -h + G) / 2 = G / 2 := by ring
  rw [hG2, ← max_assoc, abs_eq_max_neg]

theorem value_one_mid {G : ℝ} (hG : 0 ≤ G) (D : ℝ × ℝ) :
    value G 1 D = mid D + max |halfDiff D| (G / 2) := by
  rw [value_eq_mid_add_center hG 1 D, centerValue_one hG]


/-! ## Scaling and homogeneity -/

/-- Scale a shortfall pair by `c`. -/
def scaleState (c : ℝ) (D : ℝ × ℝ) : ℝ × ℝ := (c * D.1, c * D.2)

/-- Scale all gains of an offer by `c`, keeping its lot. -/
noncomputable def scaleOffer (c : ℝ) (o : Offer Bool Bool) : Offer Bool Bool where
  lot := o.lot
  gain a j := c * o.gain a j

theorem mean_scaleOffer (c : ℝ) (o : Offer Bool Bool) (j : Bool) :
    (scaleOffer c o).mean j = c * o.mean j := by
  unfold Offer.mean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [scaleOffer]
  ring

theorem shiftMean_scaleOffer (c : ℝ) (o : Offer Bool Bool) (a j : Bool) :
    shiftMean (scaleOffer c o) a j = c * shiftMean o a j := by
  unfold shiftMean
  rw [mean_scaleOffer]
  simp only [scaleOffer]
  ring

theorem move_scaleState (c : ℝ) (D : ℝ × ℝ) (o : Offer Bool Bool) (a : Bool) :
    move (scaleState c D) (scaleOffer c o) a = scaleState c (move D o a) := by
  apply Prod.ext <;> simp [move, scaleState, shiftMean_scaleOffer] <;> ring

theorem scaleOffer_within {c G : ℝ} (hc : 0 ≤ c) {o : Offer Bool Bool}
    (ho : o.Within G) : (scaleOffer c o).Within (c * G) := by
  rcases ho with ⟨hlaw, hnonneg, hle⟩
  refine ⟨hlaw, ?_, ?_⟩
  · intro a j
    exact mul_nonneg hc (hnonneg a j)
  · intro a j
    exact mul_le_mul_of_nonneg_left (hle a j) hc

theorem scaleOffer_within_inv {c G : ℝ} (hc : 0 < c) {o : Offer Bool Bool}
    (ho : o.Within (c * G)) : (scaleOffer c⁻¹ o).Within G := by
  rcases ho with ⟨hlaw, hnonneg, hle⟩
  refine ⟨hlaw, ?_, ?_⟩
  · intro a j
    exact mul_nonneg (inv_nonneg.2 hc.le) (hnonneg a j)
  · intro a j
    calc
      c⁻¹ * o.gain a j ≤ c⁻¹ * (c * G) :=
        mul_le_mul_of_nonneg_left (hle a j) (inv_nonneg.2 hc.le)
      _ = G := by
        rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

lemma csSup_mul_const {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddAbove S) {c : ℝ}
    (hc : 0 < c) :
    sSup {x : ℝ | ∃ y ∈ S, x = c * y} = c * sSup S := by
  set T : Set ℝ := {x : ℝ | ∃ y ∈ S, x = c * y}
  have hTne : T.Nonempty := by
    rcases hne with ⟨y, hy⟩
    exact ⟨c * y, y, hy, rfl⟩
  have hTbdd : BddAbove T := by
    rcases hbdd with ⟨B, hB⟩
    refine ⟨c * B, ?_⟩
    rintro x ⟨y, hy, rfl⟩
    exact mul_le_mul_of_nonneg_left (hB hy) hc.le
  apply le_antisymm
  · apply csSup_le hTne
    rintro x ⟨y, hy, rfl⟩
    exact mul_le_mul_of_nonneg_left (le_csSup hbdd hy) hc.le
  · have hle : sSup S ≤ c⁻¹ * sSup T := by
      apply csSup_le hne
      intro y hy
      have hmem : c * y ∈ T := ⟨y, hy, rfl⟩
      have h1 : c * y ≤ sSup T := le_csSup hTbdd hmem
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hc.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h2
    calc
      c * sSup S ≤ c * (c⁻¹ * sSup T) := mul_le_mul_of_nonneg_left hle hc.le
      _ = sSup T := by
        rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

theorem value_scale {G : ℝ} (hG : 0 ≤ G) (n : ℕ) (D : ℝ × ℝ) {c : ℝ} (hc : 0 < c) :
    value (c * G) n (scaleState c D) = c * value G n D := by
  induction n generalizing D with
  | zero =>
    change max (c * D.1) (c * D.2) = c * max D.1 D.2
    rw [mul_max_of_nonneg D.1 D.2 hc.le]
  | succ n ih =>
    change sSup (nextValues (c * G) (value (c * G) n) (scaleState c D)) =
      c * sSup (nextValues G (value G n) D)
    have hset : nextValues (c * G) (value (c * G) n) (scaleState c D) =
        {x : ℝ | ∃ y ∈ nextValues G (value G n) D, x = c * y} := by
      ext x
      constructor
      · rintro ⟨o', ho', rfl⟩
        let o : Offer Bool Bool := scaleOffer c⁻¹ o'
        have ho : o.Within G := scaleOffer_within_inv hc ho'
        refine ⟨min (value G n (move D o false)) (value G n (move D o true)),
          ⟨o, ho, rfl⟩, ?_⟩
        have hmove : ∀ a, move (scaleState c D) o' a = scaleState c (move D o a) := by
          intro a
          have hshift : ∀ j, shiftMean o' a j = c * shiftMean o a j := by
            intro j
            have h := shiftMean_scaleOffer c⁻¹ o' a j
            rw [show shiftMean o a j = c⁻¹ * shiftMean o' a j from h]
            rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
          apply Prod.ext <;> simp [move, scaleState, hshift] <;> ring
        have hf : value (c * G) n (move (scaleState c D) o' false) =
            c * value G n (move D o false) := by
          rw [hmove false]
          exact ih _
        have ht : value (c * G) n (move (scaleState c D) o' true) =
            c * value G n (move D o true) := by
          rw [hmove true]
          exact ih _
        rw [hf, ht, mul_min_of_nonneg _ _ hc.le]
      · rintro ⟨y, ⟨o, ho, rfl⟩, rfl⟩
        refine ⟨scaleOffer c o, scaleOffer_within hc.le ho, ?_⟩
        have hf : value (c * G) n (move (scaleState c D) (scaleOffer c o) false) =
            c * value G n (move D o false) := by
          rw [move_scaleState]
          exact ih _
        have ht : value (c * G) n (move (scaleState c D) (scaleOffer c o) true) =
            c * value G n (move D o true) := by
          rw [move_scaleState]
          exact ih _
        rw [hf, ht, mul_min_of_nonneg _ _ hc.le]
    rw [hset, csSup_mul_const (nextValues_nonempty hG _ _) (nextValues_bddAbove hG n D) hc]

/-- At the origin the value is homogeneous of degree one in `G`. -/
theorem value_scale_origin {G : ℝ} (hG : 0 ≤ G) (n : ℕ) {c : ℝ} (hc : 0 < c) :
    value (c * G) n (0, 0) = c * value G n (0, 0) := by
  simpa [scaleState] using value_scale hG n (0, 0) hc

end SafeAgents.Ledger.TwoPersonStructure

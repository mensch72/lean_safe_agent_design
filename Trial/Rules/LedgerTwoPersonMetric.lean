import Trial.Rules.LedgerTwoPersonHalf
import Trial.Rules.LedgerTwoPersonSmallHorizons

/-!
# Metric and one-dimensional structure of the two-person value

The value is equivariant under adding the same constant to both shortfalls.
Together with coordinatewise monotonicity this gives a sup-norm Lipschitz
estimate.  Centering a state at its mid therefore reduces the value to a
one-dimensional radial value, with an explicit grid-approximation error.
-/

namespace SafeAgents.Ledger.TwoPersonMetric

open SafeAgents.Ledger.TwoPersonOffers SafeAgents.Ledger.TwoPersonValue
open SafeAgents.Ledger.TwoPersonValue.SqrtHalf
open SafeAgents.Ledger.TwoPersonSmallHorizons

/-- Add the same constant to both accumulated shortfalls. -/
def translate (t : ℝ) (D : ℝ × ℝ) : ℝ × ℝ := (D.1 + t, D.2 + t)

/-- The supremum-norm distance between two shortfall states. -/
noncomputable def dist (D E : ℝ × ℝ) : ℝ := max |D.1 - E.1| |D.2 - E.2|

/-- The value on the centered line `(h, -h)`. -/
noncomputable def radialValue (G : ℝ) (n : ℕ) (h : ℝ) : ℝ :=
  value G n (h, -h)

/-- The value normalized by the gain bound. -/
noncomputable def normalizedValue (G : ℝ) (n : ℕ) (D : ℝ × ℝ) : ℝ :=
  value G n D / G

/-- The exact one-step value in centered coordinates. -/
theorem oneValue_eq_mid_add_max (G : ℝ) (D : ℝ × ℝ) :
    oneValue G D = mid D + max |halfDiff D| (G / 2) := by
  have h₁ : D.1 = mid D + halfDiff D := by
    simp only [mid, halfDiff]
    ring
  have h₂ : D.2 = mid D + -halfDiff D := by
    simp only [mid, halfDiff]
    ring
  have h₃ : (D.1 + D.2 + G) / 2 = mid D + G / 2 := by
    simp only [mid]
    ring
  unfold oneValue
  rw [h₃, h₁, h₂]
  simp only [max_add_add_left]
  rw [abs_eq_max_neg, max_assoc]

/-- On the centered line the exact one-step value is just the larger of the
current absolute half-difference and `G / 2`. -/
theorem radialValue_one {G : ℝ} (hG : 0 ≤ G) (h : ℝ) :
    radialValue G 1 h = max |h| (G / 2) := by
  rw [radialValue, value_one_eq_oneValue hG, oneValue_eq_mid_add_max]
  simp only [mid, halfDiff, add_neg_cancel, zero_div, zero_add, sub_neg_eq_add]
  congr 2
  ring

theorem move_translate (D : ℝ × ℝ) (o : Offer Bool Bool) (a : Bool) (t : ℝ) :
    move (translate t D) o a = translate t (move D o a) := by
  apply Prod.ext <;> simp only [move, translate] <;> ring

/-- Adding a common shortfall translates the finite-horizon value by that
same constant. -/
theorem value_translate {G : ℝ} (hG : 0 ≤ G) (n : ℕ) (D : ℝ × ℝ) (t : ℝ) :
    value G n (translate t D) = value G n D + t := by
  induction n generalizing D with
  | zero => simp only [value, translate, max_add_add_right]
  | succ n ih =>
      let S := nextValues G (value G n) D
      let T := nextValues G (value G n) (translate t D)
      change sSup T = sSup S + t
      apply le_antisymm
      · apply csSup_le (nextValues_nonempty hG _ _)
        rintro x ⟨o, ho, rfl⟩
        rw [move_translate, move_translate, ih, ih, min_add_add_right]
        have hmem : min (value G n (move D o false)) (value G n (move D o true)) ∈ S :=
          ⟨o, ho, rfl⟩
        have hle := le_csSup (nextValues_bddAbove hG n D) hmem
        dsimp only [S] at hle ⊢
        linarith
      · have hbound : ∀ y ∈ S, y ≤ sSup T - t := by
          rintro y ⟨o, ho, rfl⟩
          have hmem : min (value G n (move (translate t D) o false))
              (value G n (move (translate t D) o true)) ∈ T := ⟨o, ho, rfl⟩
          have hle := le_csSup (nextValues_bddAbove hG n (translate t D)) hmem
          rw [move_translate, move_translate, ih, ih, min_add_add_right] at hle
          dsimp only [T] at hle ⊢
          linarith
        have hle := csSup_le (nextValues_nonempty hG (value G n) D) hbound
        linarith

theorem fst_le_add_dist (D E : ℝ × ℝ) : D.1 ≤ E.1 + dist D E := by
  have h₁ : D.1 - E.1 ≤ |D.1 - E.1| := le_abs_self _
  have h₂ : |D.1 - E.1| ≤ dist D E := le_max_left _ _
  linarith

theorem snd_le_add_dist (D E : ℝ × ℝ) : D.2 ≤ E.2 + dist D E := by
  have h₁ : D.2 - E.2 ≤ |D.2 - E.2| := le_abs_self _
  have h₂ : |D.2 - E.2| ≤ dist D E := le_max_right _ _
  linarith

theorem dist_comm (D E : ℝ × ℝ) : dist D E = dist E D := by
  simp only [dist, abs_sub_comm]

/-- One-sided form of the sup-norm Lipschitz estimate. -/
theorem value_le_value_add_dist {G : ℝ} (hG : 0 ≤ G) (n : ℕ) (D E : ℝ × ℝ) :
    value G n D ≤ value G n E + dist D E := by
  calc
    value G n D ≤ value G n (translate (dist D E) E) :=
      value_mono hG n (fst_le_add_dist D E) (snd_le_add_dist D E)
    _ = value G n E + dist D E := value_translate hG n E (dist D E)

/-- The finite-horizon value is `1`-Lipschitz in the supremum norm. -/
theorem value_abs_dist_le {G : ℝ} (hG : 0 ≤ G) (n : ℕ) (D E : ℝ × ℝ) :
    |value G n D - value G n E| ≤ dist D E := by
  rw [abs_le]
  constructor
  · have h := value_le_value_add_dist hG n E D
    rw [dist_comm] at h
    linarith
  · have h := value_le_value_add_dist hG n D E
    linarith

/-- An explicit error bound for approximating the value on a grid. -/
theorem value_grid_error {G : ℝ} (hG : 0 ≤ G) (n : ℕ) {D E : ℝ × ℝ} {ε : ℝ}
    (h : dist D E ≤ ε) : |value G n D - value G n E| ≤ ε :=
  (value_abs_dist_le hG n D E).trans h

theorem translate_mid_center (D : ℝ × ℝ) :
    translate (mid D) (halfDiff D, -halfDiff D) = D := by
  apply Prod.ext <;> simp only [translate, mid, halfDiff] <;> ring

/-- Centering at the mid reduces the two-dimensional state to the radial
coordinate `halfDiff D`. -/
theorem value_eq_mid_add_radialValue {G : ℝ} (hG : 0 ≤ G) (n : ℕ) (D : ℝ × ℝ) :
    value G n D = mid D + radialValue G n (halfDiff D) := by
  have h := value_translate hG n (halfDiff D, -halfDiff D) (mid D)
  rw [translate_mid_center] at h
  dsimp only [radialValue]
  linarith

theorem dist_center (x y : ℝ) : dist (x, -x) (y, -y) = |x - y| := by
  have h : -x - -y = -(x - y) := by ring
  simp only [dist, h, abs_neg, max_self]

/-- The centered one-dimensional value is `1`-Lipschitz. -/
theorem radialValue_abs_sub_le {G : ℝ} (hG : 0 ≤ G) (n : ℕ) (x y : ℝ) :
    |radialValue G n x - radialValue G n y| ≤ |x - y| := by
  have h := value_abs_dist_le hG n (x, -x) (y, -y)
  rwa [dist_center] at h

/-- Grid approximation on the centered line has error at most the grid
spacing. -/
theorem radialValue_grid_error {G : ℝ} (hG : 0 ≤ G) (n : ℕ) {x y ε : ℝ}
    (h : |x - y| ≤ ε) : |radialValue G n x - radialValue G n y| ≤ ε :=
  (radialValue_abs_sub_le hG n x y).trans h

/-- Scale all gains of an offer, leaving its lot unchanged. -/
def scaleOffer (c : ℝ) (o : Offer Bool Bool) : Offer Bool Bool where
  lot := o.lot
  gain a j := c * o.gain a j

/-- Scale both coordinates of a shortfall state. -/
def scaleState (c : ℝ) (D : ℝ × ℝ) : ℝ × ℝ := (c * D.1, c * D.2)

theorem scaleOffer_within {c G : ℝ} (hc : 0 ≤ c) {o : Offer Bool Bool}
    (ho : o.Within G) : (scaleOffer c o).Within (c * G) := by
  refine ⟨ho.law, ?_, ?_⟩
  · intro a j
    exact mul_nonneg hc (ho.nonneg a j)
  · intro a j
    exact mul_le_mul_of_nonneg_left (ho.le a j) hc

theorem scaleOffer_mean (c : ℝ) (o : Offer Bool Bool) (j : Bool) :
    (scaleOffer c o).mean j = c * o.mean j := by
  simp only [Offer.mean, scaleOffer]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem scaleOffer_shiftMean (c : ℝ) (o : Offer Bool Bool) (a j : Bool) :
    shiftMean (scaleOffer c o) a j = c * shiftMean o a j := by
  rw [shiftMean, shiftMean, scaleOffer_mean]
  simp only [scaleOffer]
  ring

theorem move_scaleOffer (c : ℝ) (D : ℝ × ℝ) (o : Offer Bool Bool) (a : Bool) :
    move (scaleState c D) (scaleOffer c o) a = scaleState c (move D o a) := by
  apply Prod.ext <;> simp only [move, scaleState, scaleOffer_shiftMean] <;> ring

theorem scaleOffer_inv {c : ℝ} (hc : c ≠ 0) (o : Offer Bool Bool) :
    scaleOffer c (scaleOffer c⁻¹ o) = o := by
  cases o with
  | mk lot gain =>
      simp only [scaleOffer]
      congr
      funext a j
      field_simp

/-- Joint positive homogeneity in the gain bound and the shortfall state. -/
theorem value_scale {G c : ℝ} (hG : 0 ≤ G) (hc : 0 < c) (n : ℕ) (D : ℝ × ℝ) :
    value (c * G) n (scaleState c D) = c * value G n D := by
  induction n generalizing D with
  | zero =>
      simp only [value, scaleState]
      exact (mul_max_of_nonneg D.1 D.2 hc.le).symm
  | succ n ih =>
      let S := nextValues G (value G n) D
      let T := nextValues (c * G) (value (c * G) n) (scaleState c D)
      change sSup T = c * sSup S
      apply le_antisymm
      · apply csSup_le (nextValues_nonempty (mul_nonneg hc.le hG) _ _)
        rintro x ⟨o, ho, rfl⟩
        let o₀ := scaleOffer c⁻¹ o
        have ho₀' : o₀.Within (c⁻¹ * (c * G)) :=
          scaleOffer_within (inv_nonneg.mpr hc.le) ho
        have hcG : c⁻¹ * (c * G) = G := by field_simp
        have ho₀ : o₀.Within G := by rwa [hcG] at ho₀'
        have hoscale : scaleOffer c o₀ = o := scaleOffer_inv (ne_of_gt hc) o
        rw [← hoscale, move_scaleOffer, move_scaleOffer, ih, ih,
          ← mul_min_of_nonneg _ _ hc.le]
        have hmem : min (value G n (move D o₀ false)) (value G n (move D o₀ true)) ∈ S :=
          ⟨o₀, ho₀, rfl⟩
        have hle := le_csSup (nextValues_bddAbove hG n D) hmem
        exact mul_le_mul_of_nonneg_left hle hc.le
      · have hbound : ∀ y ∈ S, y ≤ sSup T / c := by
          rintro y ⟨o, ho, rfl⟩
          have hmem : min (value (c * G) n
              (move (scaleState c D) (scaleOffer c o) false))
              (value (c * G) n (move (scaleState c D) (scaleOffer c o) true)) ∈ T :=
            ⟨scaleOffer c o, scaleOffer_within hc.le ho, rfl⟩
          have hle := le_csSup
            (nextValues_bddAbove (mul_nonneg hc.le hG) n (scaleState c D)) hmem
          rw [move_scaleOffer, move_scaleOffer, ih, ih,
            ← mul_min_of_nonneg _ _ hc.le] at hle
          apply (le_div_iff₀ hc).2
          convert hle using 1
          ring
        have hle := csSup_le (nextValues_nonempty hG (value G n) D) hbound
        calc
          c * sSup S ≤ c * (sSup T / c) := mul_le_mul_of_nonneg_left hle hc.le
          _ = sSup T := by field_simp

/-- Normalized values are invariant under joint positive scaling. -/
theorem normalizedValue_scale {G c : ℝ} (hG : 0 < G) (hc : 0 < c)
    (n : ℕ) (D : ℝ × ℝ) :
    normalizedValue (c * G) n (scaleState c D) = normalizedValue G n D := by
  unfold normalizedValue
  rw [value_scale hG.le hc]
  field_simp [hc.ne', hG.ne']

/-- Every positive gain bound reduces to the unit gain bound on the inversely
scaled state. -/
theorem normalizedValue_eq_unit {G : ℝ} (hG : 0 < G) (n : ℕ) (D : ℝ × ℝ) :
    normalizedValue G n D = normalizedValue 1 n (scaleState G⁻¹ D) := by
  have h := normalizedValue_scale (G := G) (c := G⁻¹) hG (inv_pos.mpr hG) n D
  rw [inv_mul_cancel₀ hG.ne'] at h
  exact h.symm

/-- At the origin, normalization reduces every positive gain bound to `G = 1`
without changing the state. -/
theorem normalizedValue_origin_eq_unit {G : ℝ} (hG : 0 < G) (n : ℕ) :
    normalizedValue G n (0, 0) = normalizedValue 1 n (0, 0) := by
  have h := normalizedValue_eq_unit hG n (0, 0)
  simpa only [scaleState, mul_zero] using h

/-- The radial value obeys the same positive homogeneity. -/
theorem radialValue_scale {G c : ℝ} (hG : 0 ≤ G) (hc : 0 < c) (n : ℕ) (h : ℝ) :
    radialValue (c * G) n (c * h) = c * radialValue G n h := by
  have hs := value_scale hG hc n (h, -h)
  simpa only [radialValue, scaleState, mul_neg] using hs

/-- With zero gain bound the origin value is zero. -/
theorem value_zero_gain_origin (n : ℕ) : value 0 n (0, 0) = 0 := by
  have h := value_bounds (G := 0) (by norm_num) n (0, 0)
  norm_num [TwoPersonValue.norm] at h
  exact le_antisymm h.2 h.1

/-- The universal square-root bound for all nonnegative gain bounds is
equivalent to its unit-gain specialization. -/
theorem value_le_constant_iff_unit (c : ℝ) :
    (∀ (G : ℝ), 0 ≤ G → ∀ n : ℕ,
      value G n (0, 0) ≤ c * G * Real.sqrt n) ↔
    ∀ n : ℕ, value 1 n (0, 0) ≤ c * Real.sqrt n := by
  constructor
  · intro h n
    simpa using h 1 (by norm_num) n
  · intro h G hG n
    by_cases hG0 : G = 0
    · subst G
      rw [value_zero_gain_origin]
      simp
    · have hGpos : 0 < G := lt_of_le_of_ne hG (Ne.symm hG0)
      have hs := value_scale (G := 1) (c := G) (by norm_num) hGpos n (0, 0)
      simp only [mul_one, scaleState, mul_zero] at hs
      rw [hs]
      calc
        G * value 1 n (0, 0) ≤ G * (c * Real.sqrt n) :=
          mul_le_mul_of_nonneg_left (h n) hGpos.le
        _ = c * G * Real.sqrt n := by ring

end SafeAgents.Ledger.TwoPersonMetric

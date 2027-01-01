import Trial.Rules.LedgerTwoPersonMetric

/-!
# A slack criterion for the two-person shortfall game

If both coordinates of `D` lie below `K` and the total slack
`(K - D.1) + (K - D.2)` is at least `n * G`, then the `n`-step value is at
most `K`.  On the centred line this gives the exact saturation of the radial
value at `|h|` once `n * G ≤ 2 * |h|`.
-/

namespace SafeAgents.Ledger.TwoPersonSlack

open Finset SafeAgents.Ledger.TwoPersonOffers SafeAgents.Ledger.TwoPersonValue
open SafeAgents.Ledger.TwoPersonSmallHorizons SafeAgents.Ledger.TwoPersonMetric

/-- A total-slack sufficient condition for an upper bound on the finite-horizon
value.  The induction reserves part of the current slack for each remaining
step, then uses the two-action safe-action lemma. -/
theorem value_le_of_slack {G K : ℝ} (hG : 0 ≤ G) (n : ℕ) (D : ℝ × ℝ)
    (h1 : D.1 ≤ K) (h2 : D.2 ≤ K)
    (hslack : (n : ℝ) * G ≤ (K - D.1) + (K - D.2)) :
    value G n D ≤ K := by
  induction n generalizing D K with
  | zero => exact max_le h1 h2
  | succ n ih =>
    change sSup (nextValues G (value G n) D) ≤ K
    apply csSup_le (nextValues_nonempty hG _ _)
    rintro x ⟨o, ho, rfl⟩
    let A := K - D.1
    let B := K - D.2
    let N := (n : ℝ) * G
    let r := min N A
    have hN : 0 ≤ N := mul_nonneg (Nat.cast_nonneg n) hG
    have hA : 0 ≤ A := sub_nonneg.mpr h1
    have hB : 0 ≤ B := sub_nonneg.mpr h2
    have hr0 : 0 ≤ r := le_min hN hA
    have hrN : r ≤ N := min_le_left _ _
    have hrA : r ≤ A := min_le_right _ _
    have hNB : N ≤ A + B := by
      dsimp only [N]
      push_cast at hslack
      nlinarith
    have hNrem : N - r ≤ B := by
      rcases le_total N A with hNA | hAN
      · rw [show r = N from min_eq_left hNA]
        simpa using hB
      · rw [show r = A from min_eq_right hAN]
        linarith
    have hGslack : G ≤ (A - r) + (B - (N - r)) := by
      dsimp only [N] at hNB ⊢
      push_cast at hslack
      nlinarith
    obtain hsafe | hsafe := exists_safe_action
      (G := G) (p := o.lot false) (q := o.lot true)
      (xf := shiftMean o false true) (xt := shiftMean o true true)
      (yf := shiftMean o false false) (yt := shiftMean o true false)
      (A := A - r) (B := B - (N - r))
      (ho.law.1 false) (ho.law.1 true)
      (by simpa only [Fintype.sum_bool, add_comm] using ho.law.2)
      (weighted_shiftMean o ho.law true) (weighted_shiftMean o ho.law false)
      (shiftMean_sub_le ho false true true) (shiftMean_sub_le ho true false true)
      (shiftMean_sub_le ho false true false) (shiftMean_sub_le ho true false false)
      (sub_nonneg.mpr hrA) (sub_nonneg.mpr hNrem) hGslack
    · have hmove1 : (move D o false).1 ≤ K := by
        dsimp only [move]
        dsimp only [A] at hsafe ⊢
        linarith [hsafe.1, hr0]
      have hmove2 : (move D o false).2 ≤ K := by
        dsimp only [move]
        dsimp only [B] at hsafe ⊢
        linarith [hsafe.2, hrN]
      have hcont : (n : ℝ) * G ≤
          (K - (move D o false).1) + (K - (move D o false).2) := by
        dsimp only [move]
        dsimp only [N, A, B] at hsafe ⊢
        linarith [hsafe.1, hsafe.2]
      exact (min_le_left _ _).trans (ih (move D o false) (K := K) hmove1 hmove2 hcont)
    · have hmove1 : (move D o true).1 ≤ K := by
        dsimp only [move]
        dsimp only [A] at hsafe ⊢
        linarith [hsafe.1, hr0]
      have hmove2 : (move D o true).2 ≤ K := by
        dsimp only [move]
        dsimp only [B] at hsafe ⊢
        linarith [hsafe.2, hrN]
      have hcont : (n : ℝ) * G ≤
          (K - (move D o true).1) + (K - (move D o true).2) := by
        dsimp only [move]
        dsimp only [N, A, B] at hsafe ⊢
        linarith [hsafe.1, hsafe.2]
      exact (min_le_right _ _).trans (ih (move D o true) (K := K) hmove1 hmove2 hcont)

/-- On the centred line, a sufficiently large initial lead is never caught:
the radial value is exactly the current absolute half-difference. -/
theorem radialValue_eq_abs_of_slack {G : ℝ} (hG : 0 ≤ G) (n : ℕ) (h : ℝ)
    (hslack : (n : ℝ) * G ≤ 2 * |h|) :
    radialValue G n h = |h| := by
  apply le_antisymm
  · change value G n (h, -h) ≤ |h|
    apply value_le_of_slack hG n (h, -h) (le_abs_self h) (neg_le_abs h)
    convert hslack using 1 <;> ring
  · change |h| ≤ value G n (h, -h)
    rw [abs_eq_max_neg]
    exact max_le_value hG n (h, -h)

/-- The slack criterion also gives a linear-in-horizon radial upper bound,
which can be combined with the quadratic square-root bound. -/
theorem radialValue_le_max_abs_horizon {G : ℝ} (hG : 0 ≤ G) (n : ℕ) (h : ℝ) :
    radialValue G n h ≤ max |h| ((n : ℝ) * G / 2) := by
  let K := max |h| ((n : ℝ) * G / 2)
  change value G n (h, -h) ≤ K
  apply value_le_of_slack hG n (h, -h)
  · exact (le_abs_self h).trans (le_max_left _ _)
  · exact (neg_le_abs h).trans (le_max_left _ _)
  · have hK : (n : ℝ) * G ≤ 2 * K := by
      have h := le_max_right |h| ((n : ℝ) * G / 2)
      dsimp only [K]
      linarith
    convert hK using 1 <;> ring

end SafeAgents.Ledger.TwoPersonSlack

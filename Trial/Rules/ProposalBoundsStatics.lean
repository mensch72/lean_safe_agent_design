import Trial.Rules.ProposalBoundsTail

/-!
# Question 10: comparative statics of the steerability certificates

The numerical allowance in `Held.play_steer_tail` grows with the one-choice budget and with the
number of steps, and shrinks as the steer strength grows.  This file proves those comparisons and
uses them to give one certificate uniformly for every strength above a positive floor `K`.

It also caps the prevention-failure probability by one and proves the complementary lower bound
for the good event whose indicator is `preventionGuarantee`.  These are bounds on the certificates;
when comparing different strengths, they do not assert that the underlying behaviours or events
are the same.
-/

namespace SafeAgents.Constrained.Question10

open SafeAgents
open SafeAgents.Constrained
open SafeAgents.Constrained.Proposal

variable {S : Type}

/-- The expectation of a nonnegative function remains nonnegative along a stopped probabilistic
chain. -/
theorem laterOf_nonneg {ended : S → Bool} {step : S → FinDist ℝ S}
    (hs : ∀ s, ended s = false → (step s).IsProb) {f : S → ℝ} (hf : ∀ s, 0 ≤ f s) :
    ∀ k s, 0 ≤ laterOf ended step f k s := by
  intro k
  induction k with
  | zero => exact hf
  | succ k ih =>
      intro s
      cases ho : ended s with
      | true => simpa [laterOf, ho] using hf s
      | false =>
          simp only [laterOf, ho, Bool.false_eq_true, ite_false]
          exact le_expect_of_charged (hs s ho) fun t _ => ih t

/-- The expectation of a function bounded by one remains bounded by one along a stopped
probabilistic chain. -/
theorem laterOf_le_one {ended : S → Bool} {step : S → FinDist ℝ S}
    (hs : ∀ s, ended s = false → (step s).IsProb) {f : S → ℝ} (hf : ∀ s, f s ≤ 1) :
    ∀ k s, laterOf ended step f k s ≤ 1 := by
  intro k
  induction k with
  | zero => exact hf
  | succ k ih =>
      intro s
      cases ho : ended s with
      | true => simpa [laterOf, ho] using hf s
      | false =>
          simp only [laterOf, ho, Bool.false_eq_true, ite_false]
          exact expect_le_of_charged (hs s ho) fun t _ => ih t

/-- Increasing the one-choice budget cannot decrease the steerability allowance. -/
theorem steer_tail_allowance_mono_budget {M C D K : ℝ} (hK : 0 < K) (hCD : C ≤ D) (k : ℕ) :
    M + k * (C / K) ≤ M + k * (D / K) := by
  apply add_le_add (le_refl M)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
  exact div_le_div_of_nonneg_right hCD hK.le

/-- A larger steer strength gives a smaller allowance.  Here `K ≤ L`, so the certificate with
strength `L` is at most the more conservative certificate with strength `K`. -/
theorem steer_tail_allowance_antitone_strength {M C K L : ℝ}
    (hC : 0 ≤ C) (hK : 0 < K) (hKL : K ≤ L) (k : ℕ) :
    M + k * (C / L) ≤ M + k * (C / K) := by
  apply add_le_add (le_refl M)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
  exact div_le_div_of_nonneg_left hC hK hKL

/-- With a nonnegative per-step charge, the allowance is monotone in the number of steps. -/
theorem steer_tail_allowance_mono_steps {M C K : ℝ} (hCK : 0 ≤ C / K)
    {j k : ℕ} (hjk : j ≤ k) :
    M + j * (C / K) ≤ M + k * (C / K) := by
  apply add_le_add (le_refl M)
  apply mul_le_mul_of_nonneg_right _ hCK
  exact_mod_cast hjk

/-- A numerical two-strength example: at initial deficit `1/4`, budget `2` and three steps,
strength `4` gives allowance `7/4`, while strength `2` gives `13/4`. -/
theorem steer_tail_allowance_two_strengths_example :
    (1 / 4 : ℝ) + 3 * (2 / 4) = 7 / 4 ∧
      (1 / 4 : ℝ) + 3 * (2 / 2) = 13 / 4 ∧
      (1 / 4 : ℝ) + 3 * (2 / 4) ≤ (1 / 4 : ℝ) + 3 * (2 / 2) := by
  norm_num

namespace Proposal

variable {n : ℕ} {St Ar Ah Γ Θ : Type}
variable {D : Proposal n St Ar Ah Γ Θ}

/-- **A uniform tail certificate for all steer strengths above a floor.**  If `0 < K ≤ b.steer`,
the usual tail bound implies the more conservative bound with `b.steer` replaced by `K`. -/
theorem Held.play_steer_tail_of_strength_ge {b : Strengths} {v : Versions St Ar}
    {p : St → Ar → ℝ} (hH : D.Held b v p) {U : ℝ} (hU : 0 ≤ U) {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ s, D.model.terminal s = false → ∃ a, D.KeepsAll v (D.policy p) U N s a)
    (hc : ∀ s, v.cap (D.policy p) s ≤ v.steer (D.policy p) s)
    {κ : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hv : v.steer (D.policy p) = D.unprevented κ ε (D.policy p))
    {K : ℝ} (hK : 0 < K) (hKb : K ≤ b.steer) (B : ℝ) (k : ℕ) (s : St) :
    B * laterOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint)
        (fun t => if B < D.unprevented κ ε (D.policy p) t then 1 else 0) k s ≤
      D.unprevented κ ε (D.policy p) s +
        k * ((b.alpha * U + Real.log N) / K) := by
  have hbs : 0 < b.steer := hK.trans_le hKb
  have hC : 0 ≤ b.alpha * U + Real.log N :=
    add_nonneg (mul_nonneg hH.alpha hU) (Real.log_nonneg (by exact_mod_cast hN))
  calc
    B * laterOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint)
        (fun t => if B < D.unprevented κ ε (D.policy p) t then 1 else 0) k s ≤
      D.unprevented κ ε (D.policy p) s +
        k * ((b.alpha * U + Real.log N) / b.steer) :=
      Held.play_steer_tail hH hU hN h hbs hc hε hε1 hv B k s
    _ ≤ D.unprevented κ ε (D.policy p) s +
        k * ((b.alpha * U + Real.log N) / K) :=
      steer_tail_allowance_antitone_strength hC hK hKb k

/-- **A uniform prevention-failure probability certificate for all strengths above `K`.** -/
theorem Held.play_steer_prevention_probability_of_strength_ge {b : Strengths} {v : Versions St Ar}
    {p : St → Ar → ℝ} (hH : D.Held b v p) {U : ℝ} (hU : 0 ≤ U) {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ s, D.model.terminal s = false → ∃ a, D.KeepsAll v (D.policy p) U N s a)
    (hc : ∀ s, v.cap (D.policy p) s ≤ v.steer (D.policy p) s)
    {κ : ℕ} (hκ : κ ≠ 0) {ε B δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (hεδ : ε < δ) (hδB : (B + 1) * δ ^ κ ≤ 1)
    (hv : v.steer (D.policy p) = D.unprevented κ ε (D.policy p))
    {K : ℝ} (hK : 0 < K) (hKb : K ≤ b.steer) (hB : 0 < B) (k : ℕ) (s : St) :
    laterOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint)
        (preventionFailure D (D.policy p) δ) k s ≤
      (D.unprevented κ ε (D.policy p) s +
        k * ((b.alpha * U + Real.log N) / K)) / B := by
  have hbs : 0 < b.steer := hK.trans_le hKb
  have hC : 0 ≤ b.alpha * U + Real.log N :=
    add_nonneg (mul_nonneg hH.alpha hU) (Real.log_nonneg (by exact_mod_cast hN))
  have hallow : D.unprevented κ ε (D.policy p) s +
      k * ((b.alpha * U + Real.log N) / b.steer) ≤
      D.unprevented κ ε (D.policy p) s +
        k * ((b.alpha * U + Real.log N) / K) :=
    steer_tail_allowance_antitone_strength hC hK hKb k
  calc
    laterOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint)
        (preventionFailure D (D.policy p) δ) k s ≤
      (D.unprevented κ ε (D.policy p) s +
        k * ((b.alpha * U + Real.log N) / b.steer)) / B :=
      Held.play_steer_prevention_probability hH hU hN h hbs hc hκ hε hε1 hδ hεδ hδB hv hB k s
    _ ≤ (D.unprevented κ ε (D.policy p) s +
        k * ((b.alpha * U + Real.log N) / K)) / B :=
      div_le_div_of_nonneg_right hallow hB.le

/-- **The failure-probability certificate is capped at one.**  This is useful when the numerical
Markov bound is greater than one. -/
theorem Held.play_steer_prevention_probability_capped {b : Strengths} {v : Versions St Ar}
    {p : St → Ar → ℝ} (hH : D.Held b v p) {U : ℝ} (hU : 0 ≤ U) {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ s, D.model.terminal s = false → ∃ a, D.KeepsAll v (D.policy p) U N s a)
    (hK : 0 < b.steer) (hc : ∀ s, v.cap (D.policy p) s ≤ v.steer (D.policy p) s)
    {κ : ℕ} (hκ : κ ≠ 0) {ε B δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (hεδ : ε < δ) (hδB : (B + 1) * δ ^ κ ≤ 1)
    (hv : v.steer (D.policy p) = D.unprevented κ ε (D.policy p))
    (hB : 0 < B) (k : ℕ) (s : St) :
    laterOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint)
        (preventionFailure D (D.policy p) δ) k s ≤
      min 1 ((D.unprevented κ ε (D.policy p) s +
        k * ((b.alpha * U + Real.log N) / b.steer)) / B) := by
  classical
  refine le_min ?_ (Held.play_steer_prevention_probability
    hH hU hN h hK hc hκ hε hε1 hδ hεδ hδB hv hB k s)
  apply laterOf_le_one (fun _ ht => hH.step_isProb ht)
  intro t
  unfold preventionFailure
  split <;> norm_num

/-- **Two-sided bounds for the complementary good event.**  The probability that the deficit is
at most `B` after `k` choices lies between `max 0 (1 - A/B)` and one, where `A` is the usual
steerability allowance.  In particular, `1 - A/B` is a lower bound whenever it is nonnegative. -/
theorem Held.play_steer_guarantee_probability_bounds {b : Strengths} {v : Versions St Ar}
    {p : St → Ar → ℝ} (hH : D.Held b v p) {U : ℝ} (hU : 0 ≤ U) {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ s, D.model.terminal s = false → ∃ a, D.KeepsAll v (D.policy p) U N s a)
    (hK : 0 < b.steer) (hc : ∀ s, v.cap (D.policy p) s ≤ v.steer (D.policy p) s)
    {κ : ℕ} {ε B : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hv : v.steer (D.policy p) = D.unprevented κ ε (D.policy p))
    (hB : 0 < B) (k : ℕ) (s : St) :
    max 0 (1 - (D.unprevented κ ε (D.policy p) s +
        k * ((b.alpha * U + Real.log N) / b.steer)) / B) ≤
      laterOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint)
        (preventionGuarantee D (D.policy p) κ ε B) k s ∧
    laterOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint)
        (preventionGuarantee D (D.policy p) κ ε B) k s ≤ 1 := by
  have htail := Held.play_steer_tail hH hU hN h hK hc hε hε1 hv B k s
  have hsum := laterOf_deficitTail_add_preventionGuarantee
    (D := D) (π := D.policy p) (ended := D.model.terminal)
    (step := D.model.stepLaw (D.policy p) D.model.joint)
    (fun _ ht => hH.step_isProb ht) κ ε B k s
  have hdiv : laterOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint)
      (deficitTail D (D.policy p) κ ε B) k s ≤
      (D.unprevented κ ε (D.policy p) s +
        k * ((b.alpha * U + Real.log N) / b.steer)) / B := by
    apply (le_div_iff₀ hB).2
    rw [mul_comm]
    exact htail
  have hlower : 1 - (D.unprevented κ ε (D.policy p) s +
      k * ((b.alpha * U + Real.log N) / b.steer)) / B ≤
      laterOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint)
        (preventionGuarantee D (D.policy p) κ ε B) k s := by
    linarith
  constructor
  · refine max_le ?_ hlower
    apply laterOf_nonneg (fun _ ht => hH.step_isProb ht)
    intro t
    unfold preventionGuarantee
    split <;> norm_num
  · apply laterOf_le_one (fun _ ht => hH.step_isProb ht)
    intro t
    unfold preventionGuarantee
    split <;> norm_num

end Proposal

end SafeAgents.Constrained.Question10

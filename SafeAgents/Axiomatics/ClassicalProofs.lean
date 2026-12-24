import SafeAgents.Axiomatics.Classical

/-!
# Proofs of named hypotheses: Q3 (`AdditiveOuter`)

The named hypotheses of `SafeAgents/Axiomatics/Classical.lean` stay as they are (plan rule 8a).
This file proves the one that is elementary, so that results can also be stated without it
(ruling 112, variant): `additiveOuter_holds : AdditiveOuter`.

The proof: with `g t = G (e^t)`, `g` is additive and strictly increasing on the real line; an
additive map is linear on the rationals, and a monotone one is then linear on the reals
(`additive_strictMono_linear`); back through `t = log x`.
-/

namespace SafeAgents

/-- A strictly increasing additive function on the real line is linear with a positive slope.

* `g`: the function;
* `hmono`: `g` is strictly increasing;
* `hadd`: `g (s + t) = g s + g t` for all real `s`, `t`.

The result: `0 < g 1`, and `g t = g 1 * t` for every real `t`. -/
theorem additive_strictMono_linear (g : ℝ → ℝ) (hmono : StrictMono g)
    (hadd : ∀ s t : ℝ, g (s + t) = g s + g t) :
    0 < g 1 ∧ ∀ t : ℝ, g t = g 1 * t := by
  have h0 : g 0 = 0 := by
    have := hadd 0 0
    simp only [add_zero] at this
    linarith
  have hc : 0 < g 1 := by
    have := hmono (zero_lt_one : (0 : ℝ) < 1)
    rwa [h0] at this
  have hq : ∀ q : ℚ, g (q : ℝ) = g 1 * q := by
    intro q
    have := map_rat_smul (AddMonoidHom.mk' g hadd) q (1 : ℝ)
    simp only [AddMonoidHom.mk'_apply, Rat.smul_def, mul_one] at this
    rw [this, mul_comm]
  refine ⟨hc, fun t => ?_⟩
  rcases lt_trichotomy (g t) (g 1 * t) with h | h | h
  · exfalso
    have h1 : g t / g 1 < t := by rw [div_lt_iff₀ hc]; linarith
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h1
    have h2 := hmono hq2
    rw [hq q] at h2
    rw [div_lt_iff₀ hc] at hq1
    linarith
  · exact h
  · exfalso
    have h1 : t < g t / g 1 := by rw [lt_div_iff₀ hc]; linarith
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h1
    have h2 := hmono hq1
    rw [hq q] at h2
    rw [lt_div_iff₀ hc] at hq2
    linarith

/-- **Q3 holds**: the named hypothesis `AdditiveOuter` is a theorem.  A strictly increasing
function on the positive reals that turns products into sums is a positive multiple of the
logarithm to the base 2.

No parameters.  The result: the closed statement `AdditiveOuter`; the multiple is
`λ = G e · log 2` (`G (Real.exp 1) * Real.log 2`). -/
theorem additiveOuter_holds : AdditiveOuter := by
  intro G hG hmul
  have hmono : StrictMono fun t : ℝ => G (Real.exp t) := fun s t hst =>
    hG (Real.exp_pos s) (Real.exp_pos t) (Real.exp_lt_exp.mpr hst)
  have hadd : ∀ s t : ℝ, G (Real.exp (s + t)) = G (Real.exp s) + G (Real.exp t) := fun s t => by
    rw [Real.exp_add]; exact hmul _ _ (Real.exp_pos s) (Real.exp_pos t)
  obtain ⟨hc, hlin⟩ := additive_strictMono_linear (fun t : ℝ => G (Real.exp t)) hmono hadd
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨G (Real.exp 1) * Real.log 2, mul_pos hc hlog2, fun x hx => ?_⟩
  have := hlin (Real.log x)
  simp only [Real.exp_log hx] at this
  rw [this, Real.logb, mul_assoc, mul_div_cancel₀ _ hlog2.ne']

end SafeAgents

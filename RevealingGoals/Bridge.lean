import RevealingGoals.FanoFloor
import RevealingGoals.SatFloor
import RevealingGoals.Massey
import RevealingGoals.Feasibility
import RevealingGoals.Capability

/-!
# Theorem 1 assembled for the interaction model

`B(s) ≤ Rev(s) ≤ I(A_h → ξ | s) ≤ 𝔈(s)`, the two-gap decomposition, Lemma 1 phrased for
capability profiles, and Theorem 2 for the model's trajectory laws.
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RevealingGoals

variable {S Ah 𝒢 : Type*} [Fintype S] [Fintype Ah] [Fintype 𝒢] {T : ℕ}

namespace Game

variable (G : Game S Ah 𝒢 T)

/-- The upper two inequalities of Theorem 1 hold for any goal prior and any family of goals. -/
theorem upper_chain : G.rev ≤ G.dirInfo ∧ G.dirInfo ≤ G.empow :=
  ⟨G.rev_le_dirInfo, G.dirInfo_le_empow⟩

/-- **Theorem 1 (capacity, revelation, attainment), Equation bridge-chain.**
For a Markov robot policy (folded into `G.κ`), any history-dependent goal-conditioned human
policy, the uniform prior, pairwise disjoint satisfaction sets, capabilities per
Equation capability-def with `0 ≤ γ ≤ 1`, and `ζ ≥ 1`:
`B(s) ≤ Rev(s) ≤ I(A_h → ξ | s) ≤ 𝔈(s)`. -/
theorem bridge_chain [Nonempty 𝒢] (hprior : G.prior = uniform 𝒢)
    (sat : 𝒢 → Finset (Fin (T + 1) → S))
    (hdisj : ∀ g g', g ≠ g' → Disjoint (sat g) (sat g'))
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {ζ : ℝ} (hζ : 1 ≤ ζ) :
    floorB ζ (G.capability sat γ) ≤ G.rev ∧ G.rev ≤ G.dirInfo ∧ G.dirInfo ≤ G.empow := by
  refine ⟨?_, G.rev_le_dirInfo, G.dirInfo_le_empow⟩
  have h := fano_floor G.trajLaw sat hdisj (G.capability sat γ)
    (fun g => (G.capability_bounds sat hγ0 hγ1 g).1)
    (fun g => (G.capability_bounds sat hγ0 hγ1 g).2.1) ζ hζ
  simpa [Game.rev, hprior] using h

/-- **Equation two-gaps.** The distance from capacity to revelation is the capacity margin
plus the goal-blind influence, and both are nonnegative. -/
theorem two_gaps :
    G.empow - G.rev = (G.empow - G.dirInfo) + G.dirInfoGivenGoal ∧
      0 ≤ G.empow - G.dirInfo ∧ 0 ≤ G.dirInfoGivenGoal := by
  refine ⟨?_, sub_nonneg.mpr G.dirInfo_le_empow, G.dirInfoGivenGoal_nonneg⟩
  rw [G.massey_identity]
  ring

/-- **Theorem 2** for the interaction model: the satisfaction floor for any family of
trajectory goals, possibly overlapping. -/
theorem sat_floor [Nonempty 𝒢] (hprior : G.prior = uniform 𝒢)
    (sat : 𝒢 → Finset (Fin (T + 1) → S)) :
    dbin (efficacy (uniform 𝒢) G.trajLaw sat)
        (specificity (uniform 𝒢) G.trajLaw sat / Fintype.card 𝒢) ≤ G.rev := by
  have h := RevealingGoals.sat_floor G.trajLaw sat
  simpa [Game.rev, hprior] using h

end Game

/-- **Lemma 1** phrased for capability profiles: among profiles with nonnegative individual
power, a strictly larger individual power gives a strictly larger floor. -/
theorem floorB_lt_of_indPower_lt [Nonempty 𝒢] (hN : 2 ≤ Fintype.card 𝒢) {ζ : ℝ} (hζ : 1 ≤ ζ)
    (c c' : 𝒢 → ℝ) (hc0 : ∀ g, 0 ≤ c g) (hc1 : ∀ g, c g ≤ 1) (hc0' : ∀ g, 0 ≤ c' g)
    (hc1' : ∀ g, c' g ≤ 1) (hpos : 0 < ∑ g, c g ^ ζ) (hpos' : 0 < ∑ g, c' g ^ ζ)
    (h0 : 0 ≤ indPower ζ c) (hlt : indPower ζ c < indPower ζ c') :
    floorB ζ c < floorB ζ c' := by
  rw [floorB_eq_floorOfPower ζ c hpos, floorB_eq_floorOfPower ζ c' hpos']
  have hζ0 : (0 : ℝ) ≤ ζ := by linarith
  exact floorOfPower_strictMonoOn hN
    ⟨h0, indPower_le_log_card ζ hζ0 c hc0 hc1⟩
    ⟨h0.trans hlt.le, indPower_le_log_card ζ hζ0 c' hc0' hc1'⟩ hlt

/-- The Bayesian reading of individual power (Section 3.2): with the success likelihood
`p(O = 1 | g) = C(g)^ζ` under the uniform prior, `I_h = log₂ N + log₂ p(O = 1)`. -/
theorem indPower_eq_log_evidence [Nonempty 𝒢] (ζ : ℝ) (c : 𝒢 → ℝ) (hpos : 0 < ∑ g, c g ^ ζ) :
    indPower ζ c = log2 (Fintype.card 𝒢) + log2 (∑ g, (uniform 𝒢).p g * c g ^ ζ) := by
  have hN : (0 : ℝ) < Fintype.card 𝒢 := by exact_mod_cast Fintype.card_pos
  have h : ∑ g, (uniform 𝒢).p g * c g ^ ζ = (∑ g, c g ^ ζ) / Fintype.card 𝒢 := by
    simp [uniform, ← Finset.mul_sum, div_eq_inv_mul]
  rw [h]
  simp only [indPower, log2]
  rw [Real.logb_div hpos.ne' hN.ne']
  ring

end RevealingGoals

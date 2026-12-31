import Trial.Rules.ProposalBoundsSteer

/-!
# A probabilistic prevention guarantee from the steerability tail

The existing tail bound concerns the unprevented deficit.  This file transfers it to the
optimal prevention capabilities of the listed cells.  If some listed capability is below `δ`,
then the deficit exceeds `B` (under the hypotheses of
`canPrevent_ge_of_unprevented_le`).  Consequently the probability of such a failure obeys the
same tail bound, with no factor depending on the number of cells.  The complementary event,
where the deficit is at most `B`, also has a lower probability bound and supplies an actual
overseer plan for every listed cell.
-/

namespace SafeAgents.Constrained.Question10

open SafeAgents
open SafeAgents.Constrained
open SafeAgents.Constrained.Proposal

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

/-- The indicator that some listed cell has optimal prevention capability below `δ`. -/
noncomputable def preventionFailure (D : Proposal n St Ar Ah Γ Θ)
    (π : St → FinDist ℝ Ar) (δ : ℝ) (s : St) : ℝ := by
  classical
  exact if ∃ c ∈ D.cells, D.canPrevent c π s < δ then 1 else 0

/-- The indicator that the unprevented deficit exceeds `B`. -/
noncomputable def deficitTail (D : Proposal n St Ar Ah Γ Θ)
    (π : St → FinDist ℝ Ar) (κ : ℕ) (ε B : ℝ) (s : St) : ℝ :=
  if B < D.unprevented κ ε π s then 1 else 0

/-- The indicator of the complementary good event: the unprevented deficit is at most `B`. -/
noncomputable def preventionGuarantee (D : Proposal n St Ar Ah Γ Θ)
    (π : St → FinDist ℝ Ar) (κ : ℕ) (ε B : ℝ) (s : St) : ℝ :=
  if D.unprevented κ ε π s ≤ B then 1 else 0

/-- Unfolding the failure indicator at value one gives a listed cell below the threshold. -/
theorem preventionFailure_eq_one_iff (D : Proposal n St Ar Ah Γ Θ)
    (π : St → FinDist ℝ Ar) (δ : ℝ) (s : St) :
    preventionFailure D π δ s = 1 ↔ ∃ c ∈ D.cells, D.canPrevent c π s < δ := by
  classical
  by_cases h : ∃ c ∈ D.cells, D.canPrevent c π s < δ <;>
    simp [preventionFailure, h]

/-- The good indicator is one exactly when the deficit is within its bound. -/
theorem preventionGuarantee_eq_one_iff (D : Proposal n St Ar Ah Γ Θ)
    (π : St → FinDist ℝ Ar) (κ : ℕ) (ε B : ℝ) (s : St) :
    preventionGuarantee D π κ ε B s = 1 ↔ D.unprevented κ ε π s ≤ B := by
  by_cases h : D.unprevented κ ε π s ≤ B <;>
    simp [preventionGuarantee, h]

/-- The deficit-tail and good-event indicators are complementary. -/
theorem deficitTail_add_preventionGuarantee (D : Proposal n St Ar Ah Γ Θ)
    (π : St → FinDist ℝ Ar) (κ : ℕ) (ε B : ℝ) (s : St) :
    deficitTail D π κ ε B s + preventionGuarantee D π κ ε B s = 1 := by
  by_cases h : B < D.unprevented κ ε π s
  · have h' : ¬D.unprevented κ ε π s ≤ B := not_le_of_gt h
    simp [deficitTail, preventionGuarantee, h, h']
  · have h' : D.unprevented κ ε π s ≤ B := le_of_not_gt h
    simp [deficitTail, preventionGuarantee, h, h']

/-- A low capability in any listed cell forces the deficit above `B`. -/
theorem preventionFailure_le_deficitTail {D : Proposal n St Ar Ah Γ Θ}
    {π : St → FinDist ℝ Ar} (hD : D.Ok) (hπ : IsPolicy D.model.robotMenu π)
    {κ : ℕ} (hκ : κ ≠ 0) {ε B δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (hεδ : ε < δ) (hδB : (B + 1) * δ ^ κ ≤ 1) (s : St) :
    preventionFailure D π δ s ≤ deficitTail D π κ ε B s := by
  classical
  by_cases h : ∃ c ∈ D.cells, D.canPrevent c π s < δ
  · obtain ⟨c, hc, hq⟩ := h
    have hBM : B < D.unprevented κ ε π s := by
      by_contra hBM
      have hle : D.unprevented κ ε π s ≤ B := le_of_not_gt hBM
      exact (not_lt_of_ge
        (SafeAgents.Constrained.Question10.Proposal.canPrevent_ge_of_unprevented_le
          hD hπ hκ hε hε1 hδ hεδ hδB hle c hc)) hq
    have hf : preventionFailure D π δ s = 1 :=
      (preventionFailure_eq_one_iff D π δ s).2 ⟨c, hc, hq⟩
    have ht : deficitTail D π κ ε B s = 1 := by simp [deficitTail, hBM]
    rw [hf, ht]
  · have hnonneg : 0 ≤ deficitTail D π κ ε B s := by
      unfold deficitTail
      split <;> norm_num
    simpa [preventionFailure, h] using hnonneg

/-- The deficit-tail and good-event probabilities after `k` steps sum to one. -/
theorem laterOf_deficitTail_add_preventionGuarantee {D : Proposal n St Ar Ah Γ Θ}
    {π : St → FinDist ℝ Ar} {ended : St → Bool} {step : St → FinDist ℝ St}
    (hs : ∀ s, ended s = false → (step s).IsProb) (κ : ℕ) (ε B : ℝ) :
    ∀ (k : ℕ) (s : St),
      laterOf ended step (deficitTail D π κ ε B) k s +
        laterOf ended step (preventionGuarantee D π κ ε B) k s = 1 := by
  intro k
  induction k with
  | zero =>
      intro s
      exact deficitTail_add_preventionGuarantee D π κ ε B s
  | succ k ih =>
      intro s
      cases ho : ended s with
      | true =>
          simpa [laterOf, ho] using deficitTail_add_preventionGuarantee D π κ ε B s
      | false =>
          simp only [laterOf, ho, Bool.false_eq_true, ite_false]
          rw [← FinDist.expect_add_fun]
          rw [show (fun t => laterOf ended step (deficitTail D π κ ε B) k t +
              laterOf ended step (preventionGuarantee D π κ ε B) k t) =
            (fun _ => (1 : ℝ)) from funext ih]
          rw [← FinDist.mass_eq_expect]
          exact (hs s ho).2

/-- The failure probability after `k` steps is at most the deficit-tail probability. -/
theorem laterOf_preventionFailure_le_deficitTail {D : Proposal n St Ar Ah Γ Θ}
    {π : St → FinDist ℝ Ar} {ended : St → Bool} {step : St → FinDist ℝ St}
    (hs : ∀ s, ended s = false → (step s).IsProb)
    (hD : D.Ok) (hπ : IsPolicy D.model.robotMenu π)
    {κ : ℕ} (hκ : κ ≠ 0) {ε B δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (hεδ : ε < δ) (hδB : (B + 1) * δ ^ κ ≤ 1) (k : ℕ) (s : St) :
    laterOf ended step (preventionFailure D π δ) k s ≤
      laterOf ended step (deficitTail D π κ ε B) k s :=
  laterOf_mono hs
    (fun t => preventionFailure_le_deficitTail hD hπ hκ hε hε1 hδ hεδ hδB t) k s

namespace Proposal

variable {D : Proposal n St Ar Ah Γ Θ}

/-- **The rule bounds the probability of a prevention-capability failure.**  The event is that
some listed cell has optimal capability below `δ` after `k` choices.  There is no union-bound
factor: one such failure already puts the state in the deficit tail. -/
theorem Held.play_steer_prevention_tail {b : Strengths} {v : Versions St Ar}
    {p : St → Ar → ℝ} (hH : D.Held b v p) {U : ℝ} (hU : 0 ≤ U) {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ s, D.model.terminal s = false → ∃ a, D.KeepsAll v (D.policy p) U N s a)
    (hK : 0 < b.steer) (hc : ∀ s, v.cap (D.policy p) s ≤ v.steer (D.policy p) s)
    {κ : ℕ} (hκ : κ ≠ 0) {ε B δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (hεδ : ε < δ) (hδB : (B + 1) * δ ^ κ ≤ 1)
    (hv : v.steer (D.policy p) = D.unprevented κ ε (D.policy p))
    (hB : 0 < B) (k : ℕ) (s : St) :
    B * laterOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint)
        (preventionFailure D (D.policy p) δ) k s ≤
      D.unprevented κ ε (D.policy p) s +
        k * ((b.alpha * U + Real.log N) / b.steer) := by
  have hmono := laterOf_preventionFailure_le_deficitTail
    (ended := D.model.terminal) (step := D.model.stepLaw (D.policy p) D.model.joint)
    (fun _ ht => hH.step_isProb ht) hH.ok hH.isPolicy hκ hε hε1 hδ hεδ hδB k s
  calc
    B * laterOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint)
        (preventionFailure D (D.policy p) δ) k s ≤
      B * laterOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint)
        (deficitTail D (D.policy p) κ ε B) k s :=
      mul_le_mul_of_nonneg_left hmono hB.le
    _ ≤ D.unprevented κ ε (D.policy p) s +
        k * ((b.alpha * U + Real.log N) / b.steer) := by
      unfold deficitTail
      exact Held.play_steer_tail hH hU hN h hK hc hε hε1 hv B k s

/-- **A numerical upper bound on the failure probability.** -/
theorem Held.play_steer_prevention_probability {b : Strengths} {v : Versions St Ar}
    {p : St → Ar → ℝ} (hH : D.Held b v p) {U : ℝ} (hU : 0 ≤ U) {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ s, D.model.terminal s = false → ∃ a, D.KeepsAll v (D.policy p) U N s a)
    (hK : 0 < b.steer) (hc : ∀ s, v.cap (D.policy p) s ≤ v.steer (D.policy p) s)
    {κ : ℕ} (hκ : κ ≠ 0) {ε B δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (hεδ : ε < δ) (hδB : (B + 1) * δ ^ κ ≤ 1)
    (hv : v.steer (D.policy p) = D.unprevented κ ε (D.policy p))
    (hB : 0 < B) (k : ℕ) (s : St) :
    laterOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint)
        (preventionFailure D (D.policy p) δ) k s ≤
      (D.unprevented κ ε (D.policy p) s +
        k * ((b.alpha * U + Real.log N) / b.steer)) / B := by
  have htail := Held.play_steer_prevention_tail hH hU hN h hK hc hκ hε hε1 hδ hεδ hδB hv hB k s
  apply (le_div_iff₀ hB).2
  calc
    laterOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint)
        (preventionFailure D (D.policy p) δ) k s * B =
      B * laterOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint)
        (preventionFailure D (D.policy p) δ) k s := mul_comm _ _
    _ ≤ _ := htail

end Proposal

end SafeAgents.Constrained.Question10

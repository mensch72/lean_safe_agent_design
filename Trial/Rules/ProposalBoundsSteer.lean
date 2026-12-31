import SafeAgents.Rules.ProposalBoundsParts
import SafeAgents.Steer.StrategicProps
import Trial.Rules.OverseerPlansRound

/-!
# What the proposed rule promises about retained steerability

`Proposal.Held.play_steer` bounds the *expected* future unprevented deficit.  This file derives
two consequences without strengthening that average bound to a statewise bound:

* `laterOf_markov` and `Proposal.Held.play_steer_tail` bound the probability that the deficit
  exceeds a threshold, using the rule's budget `α * U + log N` and steer strength `b.steer`;
* `Proposal.canPrevent_ge_of_unprevented_le` converts a statewise deficit bound into a lower
  bound on every listed prevention capability.  The floor `ε` is explicit: the actual capability
  is bounded below only at thresholds strictly above `ε`.
* `Proposal.exists_overseer_plan_prevention_ge` uses `canPrevent_isGreatest` to turn the latter
  numerical bound into an actual overseer strategy attaining at least that prevention probability.

No repository definition is changed.
-/

namespace SafeAgents.Constrained.Question10

open SafeAgents
open SafeAgents.Constrained
open SafeAgents.Constrained.Proposal

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

/-! ### Expectation over a stopped finite chain -/

/-- `laterOf` preserves a pointwise inequality. -/
theorem laterOf_mono {S : Type} {ended : S → Bool} {step : S → FinDist ℝ S}
    (hs : ∀ s, ended s = false → (step s).IsProb) {f g : S → ℝ} (h : ∀ s, f s ≤ g s) :
    ∀ k s, laterOf ended step f k s ≤ laterOf ended step g k s := by
  intro k
  induction k with
  | zero => exact fun s => h s
  | succ k ih =>
      intro s
      cases ho : ended s with
      | true => simpa [laterOf, ho] using h s
      | false =>
          simp only [laterOf, ho, Bool.false_eq_true, ite_false]
          exact FinDist.domQB_expect_mono (step s) (hs s ho).1 _ _ fun t _ => ih t

/-- A constant factor comes out of `laterOf`. -/
theorem laterOf_const_mul {S : Type} (ended : S → Bool) (step : S → FinDist ℝ S)
    (c : ℝ) (f : S → ℝ) :
    ∀ k s, laterOf ended step (fun t => c * f t) k s = c * laterOf ended step f k s := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih =>
      intro s
      cases ho : ended s with
      | true => simp [laterOf, ho]
      | false =>
          simp only [laterOf, ho, Bool.false_eq_true, ite_false]
          rw [show laterOf ended step (fun t => c * f t) k =
            fun t => c * laterOf ended step f k t from funext ih]
          exact FinDist.expect_const_mul (step s) (laterOf ended step f k) c

/-- **Markov's inequality at a fixed time of a stopped chain.**  The middle expression is the
probability that `f` exceeds `B` at that time, since the indicator is integrated by `laterOf`. -/
theorem laterOf_markov {S : Type} {ended : S → Bool} {step : S → FinDist ℝ S}
    (hs : ∀ s, ended s = false → (step s).IsProb) {f : S → ℝ} (hf : ∀ s, 0 ≤ f s)
    (B : ℝ) : ∀ k s,
      B * laterOf ended step (fun t => if B < f t then 1 else 0) k s ≤
        laterOf ended step f k s := by
  intro k s
  rw [← laterOf_const_mul ended step B (fun t => if B < f t then 1 else 0) k s]
  apply laterOf_mono hs _ k s
  intro t
  by_cases hBt : B < f t
  · rw [if_pos hBt, mul_one]
    exact hBt.le
  · rw [if_neg hBt, mul_zero]
    exact hf t

/-! ### From a deficit bound to prevention power -/

/-- A purely algebraic form of the capability bound, with no roots or real powers.  If
`x⁻¹ ^ κ ≤ B + 1` and `(B + 1) * δ ^ κ ≤ 1`, then `δ ≤ x` (for `κ ≠ 0`). -/
theorem le_of_inv_pow_le_of_mul_pow_le {x B δ : ℝ} {κ : ℕ} (hκ : κ ≠ 0)
    (hx : 0 < x) (hδ : 0 < δ) (hinv : x⁻¹ ^ κ ≤ B + 1)
    (hδB : (B + 1) * δ ^ κ ≤ 1) : δ ≤ x := by
  have hBle : B + 1 ≤ δ⁻¹ ^ κ := by
    calc
      B + 1 ≤ 1 / δ ^ κ := (le_div_iff₀ (pow_pos hδ κ)).2 hδB
      _ = δ⁻¹ ^ κ := by rw [one_div, inv_pow]
  by_contra! hxt
  have hi : δ⁻¹ < x⁻¹ := (inv_lt_inv₀ hδ hx).2 hxt
  have hp : δ⁻¹ ^ κ < x⁻¹ ^ κ :=
    pow_lt_pow_left₀ hi (inv_nonneg.2 hδ.le) hκ
  exact (not_lt_of_ge (hinv.trans hBle)) hp

namespace Proposal

variable {D : Proposal n St Ar Ah Γ Θ} {π : St → FinDist ℝ Ar}

/-- One summand of the unprevented deficit bounds every listed floored capability. -/
theorem inv_pow_le_of_unprevented_le (hD : D.Ok) (hπ : IsPolicy D.model.robotMenu π)
    (κ : ℕ) {ε B : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {s : St}
    (hM : D.unprevented κ ε π s ≤ B) (c : St → Bool) (hc : c ∈ D.cells) :
    (max ε (D.canPrevent c π s))⁻¹ ^ κ ≤ B + 1 := by
  have hcaps : ∀ x ∈ D.cells.map (fun c => max ε (D.canPrevent c π s)), 0 < x ∧ x ≤ 1 := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
    exact ⟨hε.trans_le (le_max_left _ _),
      max_le hε1 (canPrevent_range hD hπ d s).2⟩
  have hterms : ∀ y ∈ (D.cells.map (fun c => max ε (D.canPrevent c π s))).map
      (fun x => x⁻¹ ^ κ - 1), 0 ≤ y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact sub_nonneg.2 (one_le_pow₀ ((one_le_inv₀ (hcaps x hx).1).2 (hcaps x hx).2))
  have hmem : (max ε (D.canPrevent c π s))⁻¹ ^ κ - 1 ∈
      (D.cells.map (fun c => max ε (D.canPrevent c π s))).map (fun x => x⁻¹ ^ κ - 1) :=
    List.mem_map.2 ⟨_, List.mem_map.2 ⟨c, hc, rfl⟩, rfl⟩
  have hsingle := List.single_le_sum hterms _ hmem
  simp only [unprevented, Steerability.deficit] at hM
  linarith

/-- **Retained prevention power at a state with bounded deficit.**  For every listed cell `c`,
if `M(s) ≤ B`, `ε < δ`, and `(B + 1) * δ ^ κ ≤ 1`, then the overseer's actual optimal prevention
probability is at least `δ`.  Equivalently, the floored capability obeys the inverse-power bound
`max ε q ≥ (B + 1)⁻¹/κ`; the strict condition `ε < δ` removes the floor. -/
theorem canPrevent_ge_of_unprevented_le (hD : D.Ok) (hπ : IsPolicy D.model.robotMenu π)
    {κ : ℕ} (hκ : κ ≠ 0) {ε B δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (hεδ : ε < δ) (hδB : (B + 1) * δ ^ κ ≤ 1) {s : St}
    (hM : D.unprevented κ ε π s ≤ B) (c : St → Bool) (hc : c ∈ D.cells) :
    δ ≤ D.canPrevent c π s := by
  have hinv := inv_pow_le_of_unprevented_le hD hπ κ hε hε1 hM c hc
  have hx : 0 < max ε (D.canPrevent c π s) := hε.trans_le (le_max_left _ _)
  have hδmax : δ ≤ max ε (D.canPrevent c π s) :=
    le_of_inv_pow_le_of_mul_pow_le hκ hx hδ hinv hδB
  rcases le_total ε (D.canPrevent c π s) with heq | hqε
  · rwa [max_eq_right heq] at hδmax
  · rw [max_eq_left hqε] at hδmax
    linarith

/-- **An actual overseer strategy retains the promised prevention probability.**  The strategy
may randomise and read the past, but not the robot's present action, exactly as in
`canPrevent_isGreatest`. -/
theorem exists_overseer_plan_prevention_ge (hD : D.Ok) (x₀ : Ah)
    (hπ : IsPolicy D.model.robotMenu π) {κ : ℕ} (hκ : κ ≠ 0) {ε B δ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hεδ : ε < δ)
    (hδB : (B + 1) * δ ^ κ ≤ 1) {s : St} (hM : D.unprevented κ ε π s ≤ B)
    (c : St → Bool) (hc : c ∈ D.cells) (past : List (St × Ar)) :
    ∃ σ, D.CanFollow σ ∧
      δ ≤ D.prevents c (D.steeredBy σ) π (D.model.rank s) past s := by
  have hq := canPrevent_ge_of_unprevented_le hD hπ hκ hε hε1 hδ hεδ hδB hM c hc
  have hg := canPrevent_isGreatest hD x₀ hπ c past s
  obtain ⟨σ, hσ, hval⟩ := hg.1
  exact ⟨σ, hσ, by rwa [← hval]⟩

/-- **The rule's steerability promise as a tail bound.**  Under the hypotheses of
`Held.play_steer`, and when its steer measure is `D.unprevented κ ε`, the probability that the
deficit after `k` choices exceeds `B` is multiplied by `B` and bounded by the rule's existing
allowance `M(s) + k * (α * U + log N) / b.steer`.

This is deliberately a tail statement: `play_steer` alone does not imply a statewise capability
bound at every possible future state. -/
theorem Held.play_steer_tail {b : Strengths} {v : Versions St Ar} {p : St → Ar → ℝ}
    (hH : D.Held b v p) {U : ℝ} (hU : 0 ≤ U) {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ s, D.model.terminal s = false → ∃ a, D.KeepsAll v (D.policy p) U N s a)
    (hK : 0 < b.steer) (hc : ∀ s, v.cap (D.policy p) s ≤ v.steer (D.policy p) s)
    {κ : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hv : v.steer (D.policy p) = D.unprevented κ ε (D.policy p))
    (B : ℝ) (k : ℕ) (s : St) :
    B * laterOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint)
        (fun t => if B < D.unprevented κ ε (D.policy p) t then 1 else 0) k s ≤
      D.unprevented κ ε (D.policy p) s +
        k * ((b.alpha * U + Real.log N) / b.steer) := by
  have hmarkov := laterOf_markov (ended := D.model.terminal)
    (step := D.model.stepLaw (D.policy p) D.model.joint)
    (f := D.unprevented κ ε (D.policy p)) (fun _ ht => hH.step_isProb ht)
    (fun t => unprevented_nonneg hH.ok hH.isPolicy κ hε hε1 t) B k s
  have hplay := Held.play_steer hH hU hN h hK hc k s
  rw [hv] at hplay
  exact hmarkov.trans hplay

end Proposal

end SafeAgents.Constrained.Question10

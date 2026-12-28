import Trial.Rules.RoughLimits

/-!
# If it is not known which world holds, only the forecast counts

The bounds of `Trial/Rules/RoughLimits.lean` are for one world that the robot's model describes
roughly, and all errors of the model may go in the same direction. Here it is not known which of
several worlds holds, and each has a weight. In any single world the model may be far off.

* `Events.likely`: how likely the past is in a world.
* `Events.forecast`: **the forecast** of somebody who does not know the world but has seen the past.
  Its chances for the next situation are those of the worlds, each weighed by its weight and by how
  likely it makes the past (Bayes' rule).
* **What happens on average over the worlds is what happens in the world of the forecasts**
  (`Events.mean_endIn`), for the mean of every number at the end of the play.
* So on average over the worlds a robot keeps its promises as well as its model agrees with the
  forecast (`HierProposal.KeepsLimits.harm_unknown`, and all theorems on one world apply to the
  forecast, too). Errors of the single worlds that cancel in the forecast do not count.
* The forecast may depend on the whole past, since the past can tell something about the world. What
  this means for errors that hang together, and for errors that do not, is in
  `Trial/Rules/RoughApart.lean`.
-/

namespace SafeAgents

open Hierarchy Constrained

variable {H A Ar ι : Type} {St : ι → Type}

/-- A mean as a sum over any finite set that contains all possible results.

* `α`, `μ`: the possible results and their weights (implicit)
* `T`, `h`: a finite set that contains them
* `f`: the number for each result

The result is the equation. -/
theorem expect_over {α : Type} {μ : Meas ℝ α} {T : Finset α} (h : μ.support ⊆ T) (f : α → ℝ) :
    Meas.expect μ f = ∑ x ∈ T, μ x * f x :=
  Finsupp.sum_of_support_subset μ h _ fun _ _ => zero_smul ℝ _

namespace Events

/-- **How likely the past is in a world**: the product of the chances of all steps so far. Where the
play is over a world may contain any numbers; negative ones count as 0.

* `ι`: the names of the models (implicit)
* `St`: the states of each model (implicit)
* `E`: the law of the next situation

The result is a number. -/
noncomputable def likely (E : Events ι St) : List (Sit ι St) → Sit ι St → ℝ
  | [], _ => 1
  | s :: past, s' => likely E past s * max 0 (E past s s')

/-- This number is not negative.

* `ι`: the names of the models (implicit)
* `St`: the states of each model (implicit)
* `E`: the law of the next situation
* `past`: the situations so far, the last one first
* `s`: the present situation

The result is the inequality. -/
theorem likely_nonneg (E : Events ι St) (past : List (Sit ι St)) (s : Sit ι St) :
    0 ≤ likely E past s := by
  induction past generalizing s with
  | nil => exact zero_le_one
  | cons s' past ih => exact mul_nonneg (ih s') (le_max_left _ _)

variable {Ω : Type} [Fintype Ω]

/-- How likely the past is if it is not known which world holds.

* `ι`: the names of the models (implicit)
* `St`: the states of each model (implicit)
* `Ω`: the possible worlds (implicit)
* `[Fintype Ω]`: finitely many worlds
* `w`: the weight of each world
* `E`: the law of the next situation in each world
* `past`: the situations so far, the last one first
* `s`: the present situation

The result is a number. -/
noncomputable def likelyAll (w : Ω → ℝ) (E : Ω → Events ι St) (past : List (Sit ι St))
    (s : Sit ι St) : ℝ := ∑ ω, w ω * likely (E ω) past s

open Classical in
/-- **The forecast of somebody who does not know the world but has seen the past**: the chances of
the next situation in each world, weighed by the weight of the world and by how likely it makes the
past. After a past that no world allows the weights alone are used.

* `ι`: the names of the models (implicit)
* `St`: the states of each model (implicit)
* `Ω`: the possible worlds (implicit)
* `[Fintype Ω]`: finitely many worlds
* `w`: the weight of each world
* `E`: the law of the next situation in each world

The result is the law of the next situation, for each past and situation. -/
noncomputable def forecast (w : Ω → ℝ) (E : Ω → Events ι St) : Events ι St := fun past s =>
  if likelyAll w E past s = 0 then ∑ ω, w ω • E ω past s
  else ∑ ω, ((likelyAll w E past s)⁻¹ * (w ω * likely (E ω) past s)) • E ω past s

variable {w : Ω → ℝ} {E : Ω → Events ι St} {N : OpenHier H A Ar ι St} {n k : Sit ι St → ℕ}

/-- The weight of each world in the forecast. They are chances.

* `ι`, `St`, `Ω`, `[Fintype Ω]`, `w`, `E`, `past`, `s`: as in `likelyAll`
* `hw`, `h1`: the weights are not negative and add up to 1

The result is that the weights are chances. -/
theorem forecast_weights (hw : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1) (past : List (Sit ι St))
    (s : Sit ι St) : ∃ v : Ω → ℝ, (∀ ω, 0 ≤ v ω) ∧ ∑ ω, v ω = 1 ∧
      forecast w E past s = ∑ ω, v ω • E ω past s := by
  have h0 : 0 ≤ likelyAll w E past s :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (hw ω) (likely_nonneg _ _ _)
  by_cases h : likelyAll w E past s = 0
  · exact ⟨w, hw, h1, by unfold forecast; exact ite_eq_left h⟩
  · refine ⟨fun ω => (likelyAll w E past s)⁻¹ * (w ω * likely (E ω) past s), fun ω =>
      mul_nonneg (inv_nonneg.2 h0) (mul_nonneg (hw ω) (likely_nonneg _ _ _)), ?_, by
        unfold forecast
        exact ite_eq_right h⟩
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ h

/-- What the forecast takes to be possible is possible in some world.

* `ι`, `St`, `Ω`, `[Fintype Ω]`, `w`, `E`, `past`, `s`: as in `likelyAll`
* `hw`, `h1`: the weights are not negative and add up to 1
* `s'`: the next situation (implicit)
* `h`: the forecast takes the next situation to be possible

The result is a world in which the next situation is possible. -/
theorem forecast_support (hw : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1) {past : List (Sit ι St)}
    {s s' : Sit ι St} (h : s' ∈ (forecast w E past s).support) :
    ∃ ω, s' ∈ (E ω past s).support := by
  obtain ⟨v, -, -, h2⟩ := forecast_weights (E := E) hw h1 past s
  by_contra h3
  push Not at h3
  refine Finsupp.mem_support_iff.1 h ?_
  rw [h2, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun ω _ => by
    rw [Finsupp.smul_apply, Finsupp.notMem_support_iff.1 (h3 ω), smul_zero]

/-- In the world of the forecasts every play ends, too, if it does in each world.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `Ω`, `[Fintype Ω]`, `w`, `E`: as in `likelyAll`
* `N`: the hierarchy (implicit)
* `n`: how many steps are left at most (implicit)
* `hw`, `h1`: the weights are not negative and add up to 1
* `hE`: in each world every play ends

The result is that every play ends. -/
theorem forecast_runs (hw : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1) (hE : ∀ ω, N.Runs (E ω) n) :
    N.Runs (forecast w E) n where
  prob past s h := by
    obtain ⟨v, hv, h2, h3⟩ := forecast_weights (E := E) hw h1 past s
    rw [h3]
    refine ⟨fun s' => ?_, ?_⟩
    · show 0 ≤ (∑ ω, v ω • E ω past s) s'
      rw [Finsupp.finsetSum_apply]
      exact Finset.sum_nonneg fun ω _ => mul_nonneg (hv ω) (((hE ω).prob past s h).1 s')
    · rw [Meas.mass_eq_expect, compound_expect_sum]
      refine Eq.trans (Finset.sum_congr rfl fun ω _ => ?_) h2
      rw [Meas.expect_smul, ← Meas.mass_eq_expect, ((hE ω).prob past s h).2, smul_eq_mul, mul_one]
  shorter past s h s' hs' := by
    obtain ⟨ω, hω⟩ := forecast_support hw h1 hs'
    exact (hE ω).shorter past s h s' hω

/-- In the world of the forecasts there are no more choices than in the worlds.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `Ω`, `[Fintype Ω]`, `w`, `E`: as in `likelyAll`
* `N`: the hierarchy (implicit)
* `k`: how many choices are still to come (implicit)
* `hw`, `h1`: the weights are not negative and add up to 1
* `hE`: in each world there are at most this many choices

The result is the bound on the number of choices. -/
theorem forecast_counts (hw : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1) (hE : ∀ ω, N.Counts (E ω) k) :
    N.Counts (forecast w E) k where
  hand past s μ hμ s' hs' := by
    obtain ⟨ω, hω⟩ := forecast_support hw h1 hs'
    exact (hE ω).hand past s μ hμ s' hω
  move past s hs s' hs' := by
    obtain ⟨ω, hω⟩ := forecast_support hw h1 hs'
    exact (hE ω).move past s hs s' hω

/-- **Bayes' rule**: the chance of the past times the forecast of the next situation is the chance
of the longer past.

* `ι`: the names of the models (implicit)
* `St`: the states of each model (implicit)
* `Ω`: the possible worlds (implicit)
* `[Fintype Ω]`: finitely many worlds
* `w`: the weight of each world (implicit)
* `E`: the law of the next situation in each world (implicit)
* `hw`: the weights are not negative and add up to 1
* `past`: the situations so far, the last one first (implicit)
* `s`: the present situation (implicit)
* `h`: no chance is negative
* `s'`: the next situation

The result is the equation. -/
theorem likely_step (hw : ∀ ω, 0 ≤ w ω) {past : List (Sit ι St)} {s : Sit ι St}
    (h : ∀ ω, Meas.NonNeg (E ω past s)) (s' : Sit ι St) :
    likelyAll w E past s * forecast w E past s s' = likelyAll w E (s :: past) s' := by
  have h2 : likelyAll w E (s :: past) s' = ∑ ω, w ω * likely (E ω) past s * E ω past s s' :=
    Finset.sum_congr rfl fun ω _ => by
      show w ω * (likely (E ω) past s * max 0 (E ω past s s')) = _
      rw [max_eq_right (show (0 : ℝ) ≤ _ from h ω s'), mul_assoc]
  rw [h2]
  by_cases h0 : likelyAll w E past s = 0
  · rw [h0, zero_mul]
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun ω _ =>
      mul_nonneg (hw ω) (likely_nonneg (E ω) past s)).1 h0
    exact (Finset.sum_eq_zero fun ω hω => by rw [h3 ω hω, zero_mul]).symm
  · have h3 : forecast w E past s = ∑ ω, ((likelyAll w E past s)⁻¹ *
        (w ω * likely (E ω) past s)) • E ω past s := by
      unfold forecast
      exact ite_eq_right h0
    rw [h3, Finsupp.finsetSum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finsupp.smul_apply, smul_eq_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]

/-- **Only the forecast counts**: let one of several worlds hold, each with its weight. After every
past the mean of a number at the end of the play, averaged over the worlds, is the one in the world
of the forecasts. Each world is weighed by how likely it makes the past.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `Ω`: the possible worlds (implicit)
* `[Fintype Ω]`: finitely many worlds
* `w`: the weight of each world (implicit)
* `E`: the law of the next situation in each world (implicit)
* `N`: the hierarchy (implicit)
* `n`: how many steps are left at most (implicit)
* `hw`, `h1`: the weights are not negative and add up to 1
* `hE`: in each world every play ends
* `e`: the number at the end of the play
* `s`: the present situation
* `past`: the situations so far, the last one first

The result is the equation. -/
theorem mean_endIn_past (hw : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1) (hE : ∀ ω, N.Runs (E ω) n)
    (e : Sit ι St → ℝ) (s : Sit ι St) : ∀ past,
    ∑ ω, w ω * likely (E ω) past s * N.endIn (E ω) n e s past =
      likelyAll w E past s * N.endIn (forecast w E) n e s past := by
  classical
  have hF := forecast_runs hw h1 hE
  induction hk : n s using Nat.strong_induction_on generalizing s with
  | _ m ih =>
    intro past
    cases h : N.ended s with
    | true =>
      simp only [OpenHier.endIn_ended e h]
      rw [← Finset.sum_mul]
      rfl
    | false =>
      obtain ⟨T, hT⟩ : ∃ T, T = Finset.univ.biUnion fun ω => (E ω past s).support := ⟨_, rfl⟩
      have h2 : ∀ ω, (E ω past s).support ⊆ T := fun ω s' hs' => by
        rw [hT]
        exact Finset.mem_biUnion.2 ⟨ω, Finset.mem_univ ω, hs'⟩
      have h3 : (forecast w E past s).support ⊆ T := fun s' hs' => by
        obtain ⟨ω, hω⟩ := forecast_support hw h1 hs'
        exact h2 ω hω
      have h4 : ∀ s' ∈ T, n s' < m := fun s' hs' => by
        rw [hT] at hs'
        obtain ⟨ω, -, hω⟩ := Finset.mem_biUnion.1 hs'
        exact hk ▸ (hE ω).shorter past s h s' hω
      rw [OpenHier.endIn_step hF e h, expect_over h3, Finset.mul_sum]
      have h5 : ∀ ω, w ω * likely (E ω) past s * N.endIn (E ω) n e s past = ∑ s' ∈ T,
          w ω * likely (E ω) (s :: past) s' * N.endIn (E ω) n e s' (s :: past) := fun ω => by
        rw [OpenHier.endIn_step (hE ω) e h, expect_over (h2 ω), Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ => ?_
        show _ = w ω * (likely (E ω) past s * max 0 (E ω past s s')) * _
        rw [max_eq_right (show (0 : ℝ) ≤ _ from ((hE ω).prob past s h).1 s')]
        ring
      rw [Finset.sum_congr rfl fun ω _ => h5 ω, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' hs' => ?_
      rw [ih _ (h4 s' hs') s' rfl, ← mul_assoc,
        likely_step hw (fun ω => ((hE ω).prob past s h).1)]

/-- **Only the forecast counts, from the start of the play**: the mean of a number at the end,
averaged over the worlds with their weights, is the one in the world of the forecasts.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `Ω`: the possible worlds (implicit)
* `[Fintype Ω]`: finitely many worlds
* `w`: the weight of each world (implicit)
* `E`: the law of the next situation in each world (implicit)
* `N`: the hierarchy (implicit)
* `n`: how many steps are left at most (implicit)
* `hw`, `h1`: the weights are not negative and add up to 1
* `hE`: in each world every play ends
* `e`: the number at the end of the play
* `s`: the present situation

The result is the equation. -/
theorem mean_endIn (hw : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1) (hE : ∀ ω, N.Runs (E ω) n)
    (e : Sit ι St → ℝ) (s : Sit ι St) :
    ∑ ω, w ω * N.endIn (E ω) n e s [] = N.endIn (forecast w E) n e s [] := by
  have h2 := mean_endIn_past hw h1 hE e s []
  have h3 : likelyAll w E [] s = 1 := by
    unfold likelyAll likely
    simp only [mul_one, h1]
  rw [h3, one_mul] at h2
  rw [← h2]
  exact Finset.sum_congr rfl fun ω _ => by
    show _ = w ω * 1 * _
    rw [mul_one]

end Events

namespace HierProposal

variable {B Γ Θ : Type} {D : HierProposal H A Ar B Γ Θ ι St} [Fintype H] {b : Strengths} {κ : ℕ}
  {ε : ℝ} {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ} {p : Sit ι St → Ar → ℝ} {U : ℝ} {j : ℕ}
  {n k : Sit ι St → ℕ} {δ : ℝ} {Ω : Type} [Fintype Ω] {w : Ω → ℝ} {E : Ω → Events ι St}

/-- **The limit on harm in a world that is not known**: let one of several worlds hold, each with
its weight, and let the robot's model misplace at most the chance `δ` in each step, against the
forecast of somebody who knows the weights and the past. Then on average over the worlds the chance
of harm is at most the least one in the model plus `k (α U + ln j)/b_R` plus `1 − (1 − δ)^n`. In a
single world the model may be far off.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, their actions, the robot's actions, the
  names of the models, the states of each model, the parts of a proposal (outcomes to be helped
  with, present goals, tasks of an overseer) (implicit)
* `p`, `U`, `j`: what the robot does; a bound on what assistance is worth to it, and on the number
  of its actions at a choice (implicit)
* `D`: the hierarchy with what the robot wants to keep (implicit)
* `[Fintype H]`: finitely many players
* `b`: the strengths of the limits (implicit)
* `κ`, `ε`: the horizon and the error rate for the present goal (implicit)
* `r`, `m`: the references for long-term power and for what an overseer cannot prevent (implicit)
* `n`: how many steps are left at most (implicit)
* `k`: how many choices of the robot are still to come (implicit)
* `δ`, `hδ0`, `hδ1`: a chance, between 0 and 1
* `Ω`: the possible worlds (implicit)
* `[Fintype Ω]`: finitely many worlds
* `w`: the weight of each world (implicit)
* `E`: the law of the next situation in each world (implicit)
* `h`: the robot keeps the limits
* `hb`: the limit on harm has a positive strength
* `hD`: the hierarchy is well formed
* `hS`: all chances are chances
* `hw`, `h1`: the weights are not negative and add up to 1
* `hE`: in each world every play ends
* `hk`: at most this many choices of the robot are still to come
* `hc`: the robot's model misplaces at most this chance in each step against the forecast
* `s`: the present situation

The result is the inequality. -/
theorem KeepsLimits.harm_unknown (h : D.KeepsLimits b κ ε D.harmLeast r m p U j) (hb : 0 < b.harm)
    (hD : D.Ok) (hS : D.hier.Sound) (hw : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1)
    (hE : ∀ ω, D.hier.Runs (E ω) n) (hk : ∀ ω, D.hier.Counts (E ω) k) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hc : D.hier.Close (Events.forecast w E) (fun _ => p) δ) (s : Sit ι St) :
    ∑ ω, w ω * D.harmIn (E ω) n s [] ≤
      D.leastHarm s + k s * (budget b U j / b.harm) + (1 - (1 - δ) ^ n s) := by
  have h2 := h.harm_world hb hD hS (Events.forecast_runs hw h1 hE) (Events.forecast_counts hw h1 hk)
    hδ0 hδ1 hc s []
  unfold harmIn at h2 ⊢
  rw [Events.mean_endIn hw h1 hE]
  exact h2

end HierProposal

end SafeAgents

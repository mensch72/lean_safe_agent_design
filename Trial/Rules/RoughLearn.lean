import Trial.Rules.RoughForecast

/-!
# A robot that learns keeps its harm limit on average, not in each world

A robot **learns** which world it is in if its chances for the next situation are those of the
forecast (`Events.forecast`: the chances in the worlds, weighed by Bayes' rule). Then the model
misplaces no chance against the forecast, so the extra term of
`HierProposal.KeepsLimits.harm_unknown` is 0.

* **On average over the worlds** it keeps the limit exactly as if the world were known
  (`KeepsLimits.harm_learner`).
* **In a single world** that it gave the weight `w`, the chance of harm is at most `1/w` times that
  number (`KeepsLimits.harm_learner_single`). So learning alone promises little about a world that
  the robot held to be very unlikely. The same holds with a model that is only roughly right
  (`KeepsLimits.harm_unknown_single`).
-/

namespace SafeAgents

open Hierarchy Constrained

variable {H A Ar ι : Type} {St : ι → Type}

namespace HierProposal

variable {B Γ Θ : Type} {D : HierProposal H A Ar B Γ Θ ι St} [Fintype H] {b : Strengths} {κ : ℕ}
  {ε : ℝ} {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ} {p : Sit ι St → Ar → ℝ} {U : ℝ} {j : ℕ}
  {n k : Sit ι St → ℕ} {δ : ℝ} {Ω : Type} [Fintype Ω] {w : Ω → ℝ} {E : Ω → Events ι St}

omit [Fintype H] in
/-- A chance of harm is not negative.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the types of the data, as in `HierProposal` (implicit)
* `D`: the hierarchy with what the robot wants to keep (implicit)
* `n`: how many steps are left at most (implicit)
* `F`, `hF`: a world in which every play ends (the world is implicit)
* `s`, `past`: the present situation and the situations before

The result is the inequality. -/
theorem harmIn_nonneg {F : Events ι St} (hF : D.hier.Runs F n) (s : Sit ι St)
    (past : List (Sit ι St)) : 0 ≤ D.harmIn F n s past := by
  have h := D.hier.endIn_mono hF (e := fun _ => 0) (e' := D.harmEnd)
    (fun s _ => by unfold harmEnd; split <;> norm_num) s past
  have h0 := D.hier.endIn_neg hF (fun _ => 0) s past
  simp only [neg_zero] at h0
  unfold harmIn
  linarith

/-- **In a single world** with the weight `w ω`, the chance of harm is at most `1/w ω` times the
bound on the average (`KeepsLimits.harm_unknown`).

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`, `p`, `U`, `j`, `D`, `[Fintype H]`, `b`, `κ`, `ε`, `r`,
  `m`, `n`, `k`, `δ`, `Ω`, `[Fintype Ω]`, `w`, `E`: as in `KeepsLimits.harm_unknown` (implicit)
* `h`: the robot keeps the limits
* `hb`: the limit on harm has a positive strength
* `hD`, `hS`: the hierarchy is well formed and all chances are chances
* `hw`, `h1`: the weights are not negative and add up to 1
* `hE`, `hk`: in each world every play ends, with at most `k` choices of the robot to come
* `hδ0`, `hδ1`: `δ` is a chance
* `hc`: the model misplaces at most the chance `δ` in each step against the forecast
* `s`: the present situation
* `ω`, `hω`: a world with a positive weight

The result is the inequality. -/
theorem KeepsLimits.harm_unknown_single (h : D.KeepsLimits b κ ε D.harmLeast r m p U j)
    (hb : 0 < b.harm) (hD : D.Ok) (hS : D.hier.Sound) (hw : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1)
    (hE : ∀ ω, D.hier.Runs (E ω) n) (hk : ∀ ω, D.hier.Counts (E ω) k) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hc : D.hier.Close (Events.forecast w E) (fun _ => p) δ) (s : Sit ι St) (ω : Ω)
    (hω : 0 < w ω) :
    D.harmIn (E ω) n s [] ≤
      (D.leastHarm s + k s * (budget b U j / b.harm) + (1 - (1 - δ) ^ n s)) / w ω := by
  rw [le_div_iff₀ hω, mul_comm]
  refine le_trans ?_ (h.harm_unknown hb hD hS hw h1 hE hk hδ0 hδ1 hc s)
  exact Finset.single_le_sum (f := fun ω => w ω * D.harmIn (E ω) n s [])
    (fun ω' _ => mul_nonneg (hw ω') (harmIn_nonneg (hE ω') s [])) (Finset.mem_univ ω)

/-- **A robot that learns keeps the limit on harm on average over the worlds**, with no extra term.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`, `p`, `U`, `j`, `D`, `[Fintype H]`, `b`, `κ`, `ε`, `r`,
  `m`, `n`, `k`, `Ω`, `[Fintype Ω]`, `w`, `E`: as in `KeepsLimits.harm_unknown` (implicit)
* `h`, `hb`, `hD`, `hS`, `hw`, `h1`, `hE`, `hk`: as in `KeepsLimits.harm_unknown_single`
* `hc`: the robot learns: its chances are those of the forecast
* `s`: the present situation

The result is the inequality. -/
theorem KeepsLimits.harm_learner (h : D.KeepsLimits b κ ε D.harmLeast r m p U j)
    (hb : 0 < b.harm) (hD : D.Ok) (hS : D.hier.Sound) (hw : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1)
    (hE : ∀ ω, D.hier.Runs (E ω) n) (hk : ∀ ω, D.hier.Counts (E ω) k)
    (hc : D.hier.Close (Events.forecast w E) (fun _ => p) 0) (s : Sit ι St) :
    ∑ ω, w ω * D.harmIn (E ω) n s [] ≤ D.leastHarm s + k s * (budget b U j / b.harm) := by
  simpa using h.harm_unknown hb hD hS hw h1 hE hk le_rfl zero_le_one hc s

/-- **A robot that learns, in a single world**: at most `1/w ω` times the bound on the average.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`, `p`, `U`, `j`, `D`, `[Fintype H]`, `b`, `κ`, `ε`, `r`,
  `m`, `n`, `k`, `Ω`, `[Fintype Ω]`, `w`, `E`: as in `KeepsLimits.harm_unknown` (implicit)
* `h`, `hb`, `hD`, `hS`, `hw`, `h1`, `hE`, `hk`, `hc`, `s`: as in `KeepsLimits.harm_learner`
* `ω`, `hω`: a world with a positive weight

The result is the inequality. -/
theorem KeepsLimits.harm_learner_single (h : D.KeepsLimits b κ ε D.harmLeast r m p U j)
    (hb : 0 < b.harm) (hD : D.Ok) (hS : D.hier.Sound) (hw : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1)
    (hE : ∀ ω, D.hier.Runs (E ω) n) (hk : ∀ ω, D.hier.Counts (E ω) k)
    (hc : D.hier.Close (Events.forecast w E) (fun _ => p) 0) (s : Sit ι St) (ω : Ω)
    (hω : 0 < w ω) :
    D.harmIn (E ω) n s [] ≤ (D.leastHarm s + k s * (budget b U j / b.harm)) / w ω := by
  simpa using h.harm_unknown_single hb hD hS hw h1 hE hk le_rfl zero_le_one hc s ω hω

end HierProposal

end SafeAgents

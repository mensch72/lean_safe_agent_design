import Trial.Rules.HierTeamArranged

/-!
# Joint power, steerability, and harm bounds for an arranged team

The protected harm reading is the arranged charge of each robot.  The main
theorems combine it with the actual long-term power and overseer capability of
the joint behaviour.
-/

namespace SafeAgents

open Hierarchy Constrained Finset
open Constrained.TeamRule (together)

namespace Team

variable {H A Rb Act B Γ Θ ι : Type} {St : ι → Type}
  {T : Team H A Rb Act B Γ Θ ι St}
  [Fintype Rb] [DecidableEq Rb] [DecidableEq Act]

/-- The mean arranged charge of one robot at one choice. -/
noncomputable def meanHarmCharge (T : Team H A Rb Act B Γ Θ ι St)
    (c : Sit ι St → Rb → Act) (p : Sit ι St → Rb → Act → ℝ)
    (s : Sit ι St) (i : Rb) : ℝ :=
  ∑ x ∈ T.menu s i, p s i x *
    T.chargeFor c ((T.robot i).harmChance (arranged c)) s i x

variable [Fintype H] {κ : ℕ} {ε : ℝ}
  {r m : Rb → (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → ℝ}
  {U : Rb → ℝ} {n : Rb → ℕ} {p : Sit ι St → Rb → Act → ℝ}
  {c : Sit ι St → Rb → Act}

/-- A robot that vouches for a choice has the explicit arranged-charge bound. -/
theorem meanHarmCharge_le
    (hp : ∀ s, T.hier.Moves s → p s ∈ lawsOf (T.menu s)) {s : Sit ι St} {i : Rb}
    (hs : T.hier.Moves s)
    (hv : T.Vouches κ ε (T.harmArranged c) r m U n p s i)
    (hb : NonnegStrengths (T.strengths i)) (hb0 : 0 < (T.strengths i).harm) :
    meanHarmCharge T c p s i ≤ T.budget U n i / (T.strengths i).harm := by
  have h := hv.mean_part_le hb.alpha (hp s hs) hb0
    (ℓ := fun x => T.harmArranged c (together p) s (p s) i x) (fun x hx => by
      have h3 := mul_nonneg (hb.power (r i (together p) s))
        (le_max_left 0 (r i (together p) s - T.ownQ (together p) s (p s) i x))
      have h4 := mul_nonneg hb.aspire (le_max_left 0 ((T.robot i).enough s -
        meanIf (T.menu s) (p s) i x ((T.robot i).reach (together p) s)))
      have h5 := mul_nonneg hb.steer (le_max_left 0 (meanIf (T.menu s) (p s) i x
        ((T.robot i).unpreventedAfter κ ε (together p) s) - m i (together p) s))
      unfold cost harmArranged
      linarith)
  simpa only [meanHarmCharge, harmArranged, chargeFor] using h

/-- The sum of the robots' arranged charges has the sum of their budgets as a bound. -/
theorem sum_meanHarmCharge_le
    (hp : ∀ s, T.hier.Moves s → p s ∈ lawsOf (T.menu s))
    (hv : ∀ s, T.hier.Moves s → ∀ i, T.Vouches κ ε (T.harmArranged c) r m U n p s i)
    (hb : ∀ i, NonnegStrengths (T.strengths i))
    (hb0 : ∀ i, 0 < (T.strengths i).harm) {s : Sit ι St} (hs : T.hier.Moves s) :
    ∑ i, meanHarmCharge T c p s i ≤
      ∑ i, T.budget U n i / (T.strengths i).harm :=
  Finset.sum_le_sum fun i _ => meanHarmCharge_le hp hs (hv s hs i) (hb i) (hb0 i)

/-- If every robot vouches at every choice, their joint behaviour follows the team rule. -/
theorem obeys_of_vouches [DecidableEq (Sit ι St)]
    (hp : ∀ s, T.hier.Moves s → p s ∈ lawsOf (T.menu s))
    (hv : ∀ s, T.hier.Moves s → ∀ i, T.Vouches κ ε (T.harmArranged c) r m U n p s i) :
    T.Obeys κ ε (T.harmArranged c) r m p := by
  rw [Team.obeys_iff]
  exact fun s hs => ⟨hp s hs, fun i x hx => (hv s hs i).rule x hx⟩

/-- The three soft-assist constraints, with their explicit quantitative bounds.

* `power`: aggregate long-term power falls by at most the play sum of the
  vouching robot's power budget.
* `steer`: the overseer's unprevented measure rises by at most the play sum of
  the vouching robot's steerability budget.
* `responsibility`: at every choice, the sum of the robots' arranged harm
  readings is at most the sum of their harm budgets.
* `harm`: actual harm is at most its arranged baseline plus `k` times that sum. -/
structure JointBounds [Fintype H] (T : Team H A Rb Act B Γ Θ ι St)
    (κ : ℕ) (ε : ℝ) (c : Sit ι St → Rb → Act) (U : Rb → ℝ) (n : Rb → ℕ)
    (p : Sit ι St → Rb → Act → ℝ) (g : Sit ι St → Rb) (o : Rb) (β : Rb → ℝ)
    (k : Sit ι St → ℕ) (s : Sit ι St) : Prop where
  power : T.hier.L (together p) s - T.hier.endMean (T.hier.L (together p)) (together p) s ≤
    T.hier.playSum (fun s _ => T.budget U n (g s) / β (g s)) (together p) s
  steer : T.hier.endMean ((T.robot o).unprevented κ ε (together p)) (together p) s ≤
    (T.robot o).unprevented κ ε (together p) s + T.hier.playSum
      (fun s _ => T.budget U n (g s) / (T.strengths (g s)).steer) (together p) s
  responsibility : ∀ s', T.hier.Moves s' →
    ∑ i, meanHarmCharge T c p s' i ≤ ∑ i, T.budget U n i / (T.strengths i).harm
  harm : (T.robot o).harmChance (together p) s ≤
    (T.robot o).harmChance (arranged c) s +
      k s * ∑ i, T.budget U n i / (T.strengths i).harm

/-- Every behaviour for which all robots vouch satisfies all three constraints
with the bounds in `JointBounds`. -/
theorem jointBounds_of_vouches [Nonempty H]
    (hT : T.Ok) (hS : T.hier.Sound) (hη : 0 < T.hier.par.η)
    (hp : ∀ s, T.hier.Moves s → p s ∈ lawsOf (T.menu s))
    (hc : ∀ s, T.hier.Moves s → ∀ i, c s i ∈ T.menu s i)
    (hv : ∀ s, T.hier.Moves s → ∀ i, T.Vouches κ ε (T.harmArranged c) r m U n p s i)
    (hb : ∀ i, NonnegStrengths (T.strengths i))
    {g : Sit ι St → Rb} {β : Rb → ℝ} (hβ0 : ∀ i, 0 < β i)
    (hβ : ∀ s, T.hier.Moves s → ∀ x, β (g s) ≤ (T.strengths (g s)).power x)
    (hr : ∀ s, T.hier.Moves s → T.hier.L (together p) s ≤ r (g s) (together p) s)
    (hs0 : ∀ s, T.hier.Moves s → 0 < (T.strengths (g s)).steer)
    {o : Rb}
    (hoS : ∀ s, T.hier.Moves s → (T.robot (g s)).unprevented κ ε (together p) =
      (T.robot o).unprevented κ ε (together p))
    (hm : ∀ s, T.hier.Moves s →
      m (g s) (together p) s ≤ (T.robot o).unprevented κ ε (together p) s)
    (hh : ∀ s μ, T.hier.base.hand s = some μ → Meas.expect μ
      ((T.robot o).unprevented κ ε (together p)) ≤
        (T.robot o).unprevented κ ε (together p) s)
    (hb0 : ∀ i, 0 < (T.strengths i).harm) (hU : ∀ i, 0 ≤ U i)
    (hoH : ∀ i, (T.robot i).harmful = (T.robot o).harmful)
    {k : Sit ι St → ℕ} (hk : T.hier.Choices k) (s : Sit ι St) :
    T.JointBounds κ ε c U n p g o β k s := by
  have hρ : ∀ s, T.hier.Moves s → ∀ i, ∀ x ∈ T.menu s i,
      0 ≤ T.harmArranged c (together p) s (p s) i x := by
    intro s hs i x hx
    exact chargeArranged_nonneg _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := play_power (T := T) (harm := T.harmArranged c) (g := g)
      hT hS hη hp (fun s hs => hv s hs (g s)) (fun s hs => hb (g s))
      (fun s hs => hρ s hs (g s)) hβ0 hβ hr s
    linarith
  · exact play_steer (T := T) (harm := T.harmArranged c) (g := g) (o := o)
      hT hS hp (fun s hs => hv s hs (g s)) (fun s hs => hb (g s)) hs0
      (fun s hs => hρ s hs (g s)) hoS hm hh s
  · intro s' hs'
    exact sum_meanHarmCharge_le hp hv hb hb0 hs'
  · exact play_harm_arranged (T := T) (o := o) hT hS hp hc hv hb hb0 hU hoH hk s

/-- On the turns/later-reference class, two behaviours for which every robot
vouches have the same choices at every situation with a choice. -/
theorem vouches_unique_of_turns [DecidableEq (Sit ι St)] [Nonempty H]
    (hT : T.Ok) (hS : T.hier.Sound)
    (hbcont : ∀ i, Continuous (T.strengths i).power)
    (hrlater : ∀ i, T.hier.LaterOnly fun p s _ => r i p s)
    (hmlater : ∀ i, T.hier.LaterOnly fun p s _ => m i p s)
    {who : Sit ι St → Rb}
    (ht : ∀ s, T.hier.Moves s → ∀ j, j ≠ who s → ∃ a, T.menu s j = {a})
    {p' : Sit ι St → Rb → Act → ℝ}
    (hp : ∀ s, T.hier.Moves s → p s ∈ lawsOf (T.menu s))
    (hp' : ∀ s, T.hier.Moves s → p' s ∈ lawsOf (T.menu s))
    (hv : ∀ s, T.hier.Moves s → ∀ i, T.Vouches κ ε (T.harmArranged c) r m U n p s i)
    (hv' : ∀ s, T.hier.Moves s → ∀ i, T.Vouches κ ε (T.harmArranged c) r m U n p' s i) :
    ∀ s, T.hier.Moves s → p' s = p s := by
  obtain ⟨_, _, hu⟩ := obeys_exactly_one (T := T) (harm := T.harmArranged c)
    hT hS κ ε (isCharge_arranged (T := T) c) hbcont hrlater hmlater ht
  have hpo : T.Obeys κ ε (T.harmArranged c) r m p := obeys_of_vouches hp hv
  have hp'o : T.Obeys κ ε (T.harmArranged c) r m p' := obeys_of_vouches hp' hv'
  intro s hs
  exact (hu p' hp'o s hs).trans (hu p hpo s hs).symm

end Team

end SafeAgents

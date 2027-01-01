import Trial.Rules.EndlessSelfReferentialLevel
import Trial.Rules.EndlessRoom

/-!
# The boundary `η = 0`: levels disappear, while the move rule can remain unique

At zero exponent `lowValues 0 L` is constantly one.  Consequently a coupled solution can be
re-indexed by an arbitrary level family without changing any of its equations.  The concrete room
below also shows the other side of the boundary precisely: its policy on move situations is still
forced to be uniform, so the failure is uniqueness of `L`, not a false claim of policy
nonuniqueness.
-/

namespace SafeAgents.OpenHier.CoupledZeroEta

open Hierarchy Constrained
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.WholeLow

variable {H A Ar ι : Type} {St : ι → Type}
variable {N : OpenHier H A Ar ι St} {F : Finset (Sit ι St)}

/-- At zero exponent, replacing the level family by any other family preserves `Coupled`.
The policy and counts are literally unchanged. -/
theorem coupled_zero_eta_congr [Fintype H] {p : Sit ι St → Ar → ℝ}
    {V : H → Sit ι St → ℝ} {L : Sit ι St → ℝ} (hη : N.par.η = 0)
    (h : Coupled N F p V L) (L' : Sit ι St → ℝ) : Coupled N F p V L' := by
  have hlow : lowValues N.par.η L = lowValues N.par.η L' := by
    funext s
    simp [lowValues, hη, lowOf]
  refine ⟨h.counts, ?_, ?_⟩
  · apply levelRecursion_iff_lowsOn.2
    rw [← hlow]
    exact levelRecursion_iff_lowsOn.1 h.levels
  · intro s hs hm a
    rw [h.rule s hs hm a]
    rw [ruleOfLevels_eq_ruleOf (N := N), ruleOfLevels_eq_ruleOf (N := N), hlow]

/-- Metric parameters with `η = 0` and unit discount rate. -/
noncomputable abbrev metric : MetricPar := ⟨1, 1, 0, 1, 1, 1, 1⟩

/-- Point-mass aim laws at zero duration. -/
noncomputable abbrev aim : Bool → Meas ℝ ℝ := fun _ => Meas.pure 0

/-- A one-room model at the zero-exponent boundary. -/
noncomputable abbrev data : OpenHier Unit Unit Bool Unit EndlessRoom.Room :=
  EndlessRoom.roomData metric 1 ∅ aim 1 1

/-- The uniform policy on the two actions. -/
noncomputable def policy : Sit Unit EndlessRoom.Room → Bool → ℝ := fun _ _ => 1 / 2

/-- The forced unit goal counts. -/
noncomputable abbrev counts : Unit → Sit Unit EndlessRoom.Room → ℝ :=
  fun _ => EndlessRoom.vals 1 1

/-- The constant-one long-term count function. -/
noncomputable abbrev values : Sit Unit EndlessRoom.Room → ℝ := EndlessRoom.vals 1 1

/-- Every level family has the same zero-exponent low values, namely the constant-one function. -/
theorem lowValues_zero (L : Sit Unit EndlessRoom.Room → ℝ) : lowValues 0 L = values := by
  funext s
  simp only [lowValues, values]
  rw [show lowOf 0 (L s) = 1 by simp [lowOf]]
  unfold EndlessRoom.vals
  split <;> rfl

/-- The discount and the staying contribution add to one at unit rate and duration. -/
theorem stay_add_disc : stayExp 1 1 + expFactor 1 1 = 1 := by
  simp [stayExp]

/-- The uniform policy with unit counts and unit values is steady in the zero-exponent room. -/
theorem steady : data.Steady EndlessRoom.places policy counts values := by
  refine EndlessRoom.steady_mk (m := metric) (d := 1) (y := ∅) (aim := aim) (e := 1) (v := 1)
    (p := policy) (c := 1) (w := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_
  · simp [EndlessRoom.goalsAdd]
  · unfold EndlessRoom.lowStepRoom
    simp only [policy, metric]
    norm_num
    ring_nf
    rw [stay_add_disc]
  · intro a
    change policy EndlessRoom.home a =
      (EndlessRoom.roomData metric 1 ∅ aim 1 1).ruleOf (EndlessRoom.vals 1 1)
        EndlessRoom.home a
    have h1 : 0 < (EndlessRoom.vals 1 1 : Sit Unit EndlessRoom.Room → ℝ)
        EndlessRoom.home := by
      norm_num [EndlessRoom.home, EndlessRoom.vals]
    have h2 : 0 < (EndlessRoom.vals 1 1 : Sit Unit EndlessRoom.Room → ℝ)
        EndlessRoom.away := by
      norm_num [EndlessRoom.away, EndlessRoom.vals]
    rw [EndlessRoom.rule_home (m := metric) (d := 1) (aim := aim) (e := 1) (v := 1)
      h1 h2 a]
    norm_num [policy, metric, EndlessRoom.home, EndlessRoom.away, EndlessRoom.vals]

/-- The metric exponent of the concrete boundary model is zero. -/
theorem eta_zero : data.par.η = 0 := by
  norm_num [data, metric, EndlessRoom.roomData]

/-- The room situation is a move situation in the boundary model. -/
theorem moves_home : data.Moves EndlessRoom.home := by
  simpa [data] using
    (EndlessRoom.moves_home (m := metric) (d := 1) (y := ∅) (aim := aim) (e := 1) (v := 1))

/-- The all-zero level family. -/
noncomputable abbrev zeroLevel : Sit Unit EndlessRoom.Room → ℝ := fun _ => 0

/-- The all-one level family. -/
noncomputable abbrev oneLevel : Sit Unit EndlessRoom.Room → ℝ := fun _ => 1

/-- The explicit zero-level coupled solution. -/
theorem coupled_zero : Coupled data EndlessRoom.places policy counts zeroLevel := by
  have hlow : lowValues data.par.η zeroLevel = values := by
    rw [eta_zero]
    exact lowValues_zero zeroLevel
  refine ⟨steady.counts, levelRecursion_iff_lowsOn.2 ?_, ?_⟩
  · rw [hlow]
    exact steady.lows
  · intro s hs hm a
    calc
      policy s a = data.ruleOf values s a := steady.rule s hs hm a
      _ = data.ruleOf (lowValues data.par.η zeroLevel) s a := by rw [hlow]
      _ = ruleOfLevels data zeroLevel s a :=
        (ruleOfLevels_eq_ruleOf (N := data) zeroLevel s a).symm

/-- The all-one level family gives a second coupled solution with exactly the same policy. -/
theorem coupled_one : Coupled data EndlessRoom.places policy counts oneLevel :=
  coupled_zero_eta_congr eta_zero coupled_zero oneLevel

/-- **Level uniqueness fails at `η = 0`**, even with the policy and counts fixed. -/
theorem zero_eta_levels_not_unique :
    ∃ L L', Coupled data EndlessRoom.places policy counts L ∧
      Coupled data EndlessRoom.places policy counts L' ∧ L EndlessRoom.home ≠ L' EndlessRoom.home := by
  refine ⟨zeroLevel, oneLevel, coupled_zero, coupled_one, ?_⟩
  norm_num [zeroLevel, oneLevel]

/-- Every coupled policy in this boundary room is uniform at home. -/
theorem policy_home_eq_of_coupled {p : Sit Unit EndlessRoom.Room → Bool → ℝ}
    {V : Unit → Sit Unit EndlessRoom.Room → ℝ} {L : Sit Unit EndlessRoom.Room → ℝ}
    (h : Coupled data EndlessRoom.places p V L) (a : Bool) :
    p EndlessRoom.home a = policy EndlessRoom.home a := by
  have hlow : lowValues data.par.η L = values := by
    rw [eta_zero]
    exact lowValues_zero L
  calc
    p EndlessRoom.home a = ruleOfLevels data L EndlessRoom.home a :=
      h.rule EndlessRoom.home EndlessRoom.home_mem moves_home a
    _ = data.ruleOf (lowValues data.par.η L) EndlessRoom.home a :=
      ruleOfLevels_eq_ruleOf (N := data) L EndlessRoom.home a
    _ = data.ruleOf values EndlessRoom.home a := by rw [hlow]
    _ = policy EndlessRoom.home a :=
      (steady.rule EndlessRoom.home EndlessRoom.home_mem moves_home a).symm

/-- Thus the zero-exponent failure is specifically level nonuniqueness: policies still agree
wherever the robot moves in this model. -/
theorem policy_unique_on_moves {p p' : Sit Unit EndlessRoom.Room → Bool → ℝ}
    {V V' : Unit → Sit Unit EndlessRoom.Room → ℝ} {L L' : Sit Unit EndlessRoom.Room → ℝ}
    (h : Coupled data EndlessRoom.places p V L)
    (h' : Coupled data EndlessRoom.places p' V' L') :
    ∀ s ∈ EndlessRoom.places, data.Moves s → ∀ a, p s a = p' s a := by
  intro s hs hm a
  have hs_home : s = EndlessRoom.home := EndlessRoom.eq_home hs hm
  subst s
  rw [policy_home_eq_of_coupled h a, policy_home_eq_of_coupled h' a]

end SafeAgents.OpenHier.CoupledZeroEta

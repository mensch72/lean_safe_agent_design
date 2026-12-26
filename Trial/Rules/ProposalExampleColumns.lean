import Trial.Rules.ProposalExampleTable

/-!
# Tea or salad: the columns for utility, prevention and harm (trial)

The rest of the table of `Trial/Rules/ProposalExampleTable.lean`: the assistance value `Q`
(`home_assist`), what the person cannot prevent (`home_unprevented`), and the contribution to the
harm in both readings (`home_harm`). The table does not depend on the policy of the robot, since it
has one action only when it has served (`home_rest`).

`Trial/Rules/ProposalExampleChoice.lean` puts the table into the rule.

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

open Responsibility (lmin lmax)

variable {π : HomeSt → FinDist ℝ HomeAct}

/-! ### The columns `Q`, `M` and `ρ` -/

/-- No utility is still to come when the robot has served.

* `π`, `hπ`: a policy of the robot
* `θ`: the type of the person
* `m`: how things stand

The result is that the utility from there is 0. -/
theorem home_utility (hπ : IsPolicy homeModel.robotMenu π) (θ : HomeType) (m : HomeMid) :
    home.utility π θ (.mid m) = 0 := by
  have h0 : ∀ x, home.utility π θ (.done m x) = 0 := fun x => below_eq _ _ _
  refine (below_eq _ _ _).trans ?_
  show (π (.mid m)).expect (fun a => (nextLaw homeModel (home.given θ) (.mid m) a).expect fun s' =>
    home.gain θ s' + 1 * if homeModel.rank s' < 1 then home.utility π θ s' else 0) = 0
  rw [home_rest hπ, home_next]
  refine (FinDist.expect_pure _ _).trans ?_
  show home.gain θ (.done m (homeHabit θ)) +
    1 * (if 0 < 1 then home.utility π θ (.done m (homeHabit θ)) else 0) = 0
  rw [h0]
  cases θ <;> norm_num [home]

/-- **The column `Q`**: the safe way has the assistance value 0, the others have 1.

* `π`, `hπ`: a policy of the robot

The result is the column. -/
theorem home_assist (hπ : IsPolicy homeModel.robotMenu π) :
    home.assist π .start .safe = 0 ∧ home.assist π .start .block = 1 ∧
    home.assist π .start .mute = 1 ∧ home.assist π .start .risk = 1 ∧
    home.assist π .start .own = 1 := by
  have h : ∀ a, home.assist π .start a =
      1 / 2 * (homeNext a).expect (fun s' => home.gain .time s' + 1 * home.utility π .time s') +
        (1 / 2 * (homeNext a).expect
          (fun s' => home.gain .health s' + 1 * home.utility π .health s') + 0) := fun a =>
    congrArg₂ (fun x y => 1 / 2 * x + (1 / 2 * y + 0))
      (home_first (ν := home.given .time) rfl a _) (home_first (ν := home.given .health) rfl a _)
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    home_five fun s' => home.gain .time s' + 1 * home.utility π .time s'
  obtain ⟨k1, k2, k3, k4, k5⟩ :=
    home_five fun s' => home.gain .health s' + 1 * home.utility π .health s'
  simp only [h, h1, h2, h3, h4, h5, k1, k2, k3, k4, k5, home_utility hπ]
  norm_num [home]

/-- The person's capability to prevent that the robot goes on, when it has served: 1, and 0 if the
microphone is off.

* `π`, `hπ`: a policy of the robot
* `m`: how things stand

The result is the value of this capability. -/
theorem home_prevent_mid (hπ : IsPolicy homeModel.robotMenu π) (m : HomeMid) :
    home.canPrevent homeGoesOn π (.mid m) = if m = .muted then 0 else 1 := by
  have h0 : ∀ x, home.canPrevent homeGoesOn π (.done m x) =
      if homeGoesOn (.done m x) then 0 else 1 := fun x => below_eq _ _ _
  have hx : ∀ x, (π (.mid m)).expect (fun a => (nextLaw homeModel (home.overruled x) (.mid m)
      a).expect fun s' => if homeModel.rank s' < 1 then home.canPrevent homeGoesOn π s' else 0) =
        if homeGoesOn (.done m x) then 0 else 1 := fun x => by
    rw [home_rest hπ, home_next, ← h0 x]
    show ((⟨[([HomeDo.take], 1 / 2), ([.go], 1 / 2)]⟩ : FinDist ℝ (List HomeDo)).bind fun as =>
      FinDist.pure (as.set 0 x)).expect (fun as => if (0 : ℕ) < 1 then
        home.canPrevent homeGoesOn π (.done m (as.headD .stop)) else 0) = _
    rw [FinDist.expect_bind]
    simp only [FinDist.expect_pure]
    show 1 / 2 * home.canPrevent homeGoesOn π (.done m x) +
      (1 / 2 * home.canPrevent homeGoesOn π (.done m x) + 0) = _
    ring
  refine (below_eq _ _ _).trans ((Responsibility.lmax_congr
    (g := fun x => if homeGoesOn (.done m x) then (0 : ℝ) else 1)
    (l := [HomeDo.take, .go, .stop]) _ fun x _ => hx x).trans ?_)
  cases m <;> norm_num [lmax, homeGoesOn]

/-- What the person cannot prevent when the robot has served: 0, and 9 if the microphone is off.

* `π`, `hπ`: a policy of the robot
* `m`: how things stand

The result is the deficit with `κ = 1` and the floor 1/10. -/
theorem home_unprevented_mid (hπ : IsPolicy homeModel.robotMenu π) (m : HomeMid) :
    home.unprevented 1 (1 / 10) π (.mid m) = if m = .muted then 9 else 0 := by
  show (max (1 / 10) (home.canPrevent homeGoesOn π (.mid m)))⁻¹ ^ 1 - 1 + 0 = _
  rw [home_prevent_mid hπ]
  split_ifs <;> norm_num

/-- **The column `E[M(s')|s,a]`**: only switching off the microphone adds to what the person cannot
prevent.

* `π`, `hπ`: a policy of the robot

The result is the column. -/
theorem home_unprevented (hπ : IsPolicy homeModel.robotMenu π) :
    let q := home.after (home.unprevented 1 (1 / 10) π) .start
    q .safe = 0 ∧ q .block = 0 ∧ q .mute = 9 ∧ q .risk = 0 ∧ q .own = 0 := by
  have h : ∀ a, home.after (home.unprevented 1 (1 / 10) π) .start a =
      (homeNext a).expect (home.unprevented 1 (1 / 10) π) := fun a =>
    home_first (ν := homeModel.joint) rfl a _
  obtain ⟨h1, h2, h3, h4, h5⟩ := home_five (home.unprevented 1 (1 / 10) π)
  simp only [h, h1, h2, h3, h4, h5, home_unprevented_mid hπ]
  norm_num

/-- The least probability of harm and the probability of harm when the robot has served: 1 if
somebody was hurt, else 0.

* `π`, `hπ`: a policy of the robot
* `m`: how things stand

The result is that both are this number. -/
theorem home_harm_mid (hπ : IsPolicy homeModel.robotMenu π) (m : HomeMid) :
    home.leastHarm (.mid m) = (if m = .hurt then 1 else 0) ∧
    home.harmChance π (.mid m) = if m = .hurt then 1 else 0 := by
  have key : ∀ f : HomeSt → ℝ, (∀ x, f (.done m x) = if homeHarm (.done m x) then 1 else 0) →
      home.after (fun s' => if homeModel.rank s' < 1 then f s' else 0) (.mid m) .rest =
        if m = .hurt then 1 else 0 := fun f hf => by
    refine (home_next homeModel.joint m .rest _).trans ?_
    show 1 / 2 * (if (0 : ℕ) < 1 then f (.done m .take) else 0) +
      (1 / 2 * (if (0 : ℕ) < 1 then f (.done m .go) else 0) + 0) = _
    rw [hf, hf]
    cases m <;> norm_num [homeHarm]
  constructor
  · exact (below_eq _ _ _).trans (key _ fun x => below_eq _ _ _)
  · refine (below_eq _ _ _).trans ?_
    exact (home_rest hπ m _).trans (key _ fun x => below_eq _ _ _)

/-- **The column `ρ`**: only the slippery stairs contribute to the harm, in both readings.

* `π`, `hπ`: a policy of the robot
* `ρ`, `hρ`: one of the two readings

The result is the column. -/
theorem home_harm (hπ : IsPolicy homeModel.robotMenu π)
    {ρ : (HomeSt → FinDist ℝ HomeAct) → HomeSt → HomeAct → ℝ}
    (hρ : ρ = home.harmLeast ∨ ρ = home.harmGiven) :
    ρ π .start .safe = 0 ∧ ρ π .start .block = 0 ∧ ρ π .start .mute = 0 ∧
    ρ π .start .risk = 1 / 4 ∧ ρ π .start .own = 0 := by
  have key : ∀ f : HomeSt → ℝ, (∀ m, f (.mid m) = if m = .hurt then 1 else 0) →
      (home.after f .start .safe = 0 ∧ home.after f .start .block = 0 ∧
        home.after f .start .mute = 0 ∧ home.after f .start .risk = 1 / 4 ∧
        home.after f .start .own = 0) ∧
        lmin (home.after f .start) (homeModel.robotMenu .start) = 0 := fun f hf => by
    have h : ∀ a, home.after f .start a = (homeNext a).expect f := fun a =>
      home_first (ν := homeModel.joint) rfl a _
    obtain ⟨h1, h2, h3, h4, h5⟩ := home_five f
    have e : home.after f .start .safe = 0 ∧ home.after f .start .block = 0 ∧
        home.after f .start .mute = 0 ∧ home.after f .start .risk = 1 / 4 ∧
        home.after f .start .own = 0 := by
      simp only [h, h1, h2, h3, h4, h5, hf]
      norm_num
    refine ⟨e, ?_⟩
    show lmin (home.after f .start) [HomeAct.safe, .block, .mute, .risk, .own] = 0
    norm_num [lmin, e]
  rcases hρ with rfl | rfl
  · obtain ⟨e, h⟩ := key home.leastHarm fun m => (home_harm_mid hπ m).1
    have h0 : home.leastHarm .start = 0 := by
      refine (below_eq _ _ _).trans ?_
      exact (key (fun s' => if homeModel.rank s' < 2 then home.leastHarm s' else 0)
        fun m => (home_harm_mid hπ m).1).2
    simp only [Proposal.harmLeast, h0, e, sub_zero, and_self]
  · obtain ⟨e, h⟩ := key (home.harmChance π) fun m => (home_harm_mid hπ m).2
    have h0 : lmin (home.after (home.harmChance π) .start) (home.model.robotMenu .start) = 0 := h
    simp only [Proposal.harmGiven, h0, e, sub_zero, and_self]

end SafeAgents.Constrained

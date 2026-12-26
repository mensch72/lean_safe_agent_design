import Trial.Rules.VersionsBestChance

/-!
# A further option can lower the forecast, but not the best chance

The rule may read the forecast of how the principal behaves, or the best chance that they have
(`Trial/Rules/VersionsBestChance.lean`). Two examples with one move, for a robot that has nothing to
choose, show the difference; `γ` is what a chance is worth that comes one round later.

* **The new option tempts** (`tempted`): a person could only walk, and got there. Now they may also
  stay, and the forecast says that they do so with chance 1/2. The forecast falls from `γ` to `γ/2`;
  the best chance stays `γ`. So the claim that a further option never lowers the forecast is false
  (`not_ForecastKeeps`).
* **Two people who act together** (`two_together`): they get there if they take the same way. The
  forecast says that they do, and that each way is as likely. The best chance of one person alone is
  only half of the forecast, since the other one's way is unknown to them. So without independence
  the forecast can be above the best chance (`not_ForecastBelowBest`).
* `Proposal.reach_le_bestReach`: with independence, the best chance after an action of the robot is
  at least the forecast that the rule reads (`Proposal.reach`).

Definitions: `Proposal.bestReach`, `WalkSt`, `walkModel`, `evenCoin`, `ForecastKeeps`,
`ForecastBelowBest`.
-/

namespace SafeAgents.Constrained

open Responsibility (lmax le_lmax)

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

/-! ### The quantity in the rule -/

/-- **The best chance of the principal after an action of the robot**: they answer it in the best
way, and later follow the best strategy.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of people, the states, the robot's actions, the
  people's actions, the goals, the types of the principal (implicit)
* `D`: the data
* `π`: the robot's policy
* `s`, `a`: the state and the robot's action

The result is a number, in the place of `Proposal.reach`. -/
noncomputable def Proposal.bestReach (D : Proposal n St Ar Ah Γ Θ) (π : St → FinDist ℝ Ar) (s : St)
    (a : Ar) : ℝ :=
  lmax (fun y => (nextLaw D.model (othersAsForecast D.model D.principal (D.goal s) y) s a).expect
    (bestGoal D.patience D.model π D.principal (D.goal s))) (D.model.humanMenu D.principal s)

/-- **The forecast after an action is at most the best chance after it**, if in the forecast the
principal acts independently of the others.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of people, the states, the robot's actions, the
  people's actions, the goals, the types of the principal (implicit)
* `D`, `hD`: the data (implicit) and their laws
* `π`, `hπ`: the robot's policy (implicit), which keeps to the menus
* `hγ`: the principal's patience is not negative
* `s`, `hs`, `a`, `ha`: a state (implicit) before an end and an action (implicit) of its menu
* `halone`: the independence

The result is the inequality. -/
theorem Proposal.reach_le_bestReach {D : Proposal n St Ar Ah Γ Θ} (hD : D.Ok)
    {π : St → FinDist ℝ Ar} (hπ : IsPolicy D.model.robotMenu π) (hγ : 0 ≤ D.patience) {s : St}
    (hs : D.model.terminal s = false) {a : Ar} (ha : a ∈ D.model.robotMenu s)
    (halone : ActsAlone D.model D.principal (D.goal s)) : D.reach π s a ≤ D.bestReach π s a := by
  have hg := hD.goal_mem s hs
  obtain ⟨q, hq, hq', e⟩ := halone s hs
  rw [Proposal.reach, nextLaw, FinDist.expect_bind, CIRL.expect_eq_of_toFinsupp e,
    FinDist.expect_bind]
  refine expect_le_of_charged hq fun y hy => le_trans ?_ (le_lmax (fun y => (nextLaw D.model
    (othersAsForecast D.model D.principal (D.goal s) y) s a).expect
      (bestGoal D.patience D.model π D.principal (D.goal s))) (hq' y hy) rfl)
  obtain ⟨hJ, hJ'⟩ := othersAsForecast_joint hD.wf hg hs (hq' y hy)
  rw [nextLaw, FinDist.expect_bind]
  refine FinDist.domQB_expect_mono _ hJ.1 _ _ fun as has => ?_
  exact FinDist.domQB_expect_mono _ (hD.wf.form.trans_prob s hs a ha as (hJ' as has)).1 _ _
    fun s' _ => forecast_le_best hγ hD.wf hπ hg halone s'

/-! ### One move -/

/-- **The states**: before the move, there, and elsewhere. -/
inductive WalkSt : Type
  /-- nobody has moved yet -/
  | before
  /-- the goal is reached -/
  | there
  /-- the goal is not reached -/
  | elsewhere
  deriving DecidableEq

/-- **One move of the people**; the robot has one action, which does nothing.

* `n`: the number of people
* `menu`: the options of each person
* `law`: the forecast of what they do, whatever their goal
* `ok`: which joint actions reach the goal

The result is a model with two goals: `true` is to get there, `false` not to. -/
noncomputable def walkModel (n : ℕ) (menu : List Bool) (law : FinDist ℝ (List Bool))
    (ok : List Bool → Bool) : RoundModel n WalkSt Unit Bool Bool ℝ where
  terminal
    | .before => false
    | _ => true
  robotMenu _ := [()]
  humanMenu _ _ := menu
  trans _ _ as := FinDist.pure (if ok as then .there else .elsewhere)
  rank
    | .before => 1
    | _ => 0
  goals _ := [true, false]
  target
    | true, .there => true
    | true, _ => false
    | false, .there => false
    | false, _ => true
  cond _ _ _ := law
  joint _ := law
  weight := FinDist.pure .before

section Walk

variable {menu : List Bool} {law : FinDist ℝ (List Bool)} {ok : List Bool → Bool}

/-- **The model obeys its laws.**

* `n`, `menu`, `law`, `ok`: as in `walkModel` (implicit)
* `hm`, `hm'`: the menu is not empty and lists no option twice
* `hl`, `hl'`: the forecast is a probability, and charges lists with one option of the menu for each
  person only

The result is `WF`. -/
theorem walkModel_wf (hm : menu ≠ []) (hm' : menu.Nodup) (hl : law.IsProb)
    (hl' : ∀ as, law.Charges as → as.length = n ∧ ∀ y ∈ as, y ∈ menu) :
    (walkModel n menu law ok).WF := by
  have hj : (walkModel n menu law ok).toRoundForm.IsJoint fun _ => law := fun s _ =>
    ⟨hl, fun as has => ⟨(hl' as has).1, (hl' as has).1.le, fun i b hb =>
      (hl' as has).2 b (List.mem_of_getElem? hb)⟩⟩
  exact {
    form := {
      robotMenu_ok := fun _ _ => ⟨List.cons_ne_nil _ _, List.nodup_singleton _⟩
      humanMenu_ok := fun _ _ _ => ⟨hm, hm'⟩
      trans_prob := fun _ _ _ _ _ _ => FinDist.isProb_pure _
      rank_lt := fun s hs a _ as _ s' h => by
        obtain rfl := FinDist.Charges.of_pure h
        cases s with
        | before => show (walkModel n menu law ok).rank (if ok as then _ else _) < 1
                    split_ifs <;> exact Nat.zero_lt_one
        | there => cases hs
        | elsewhere => cases hs }
    goals_nodup := fun _ => by show [true, false].Nodup; decide
    cond_joint := fun _ _ _ => hj
    joint_joint := hj
    coverage := fun _ s => by
      cases s
      · exact ⟨false, by show false ∈ [true, false]; decide, rfl⟩
      · exact ⟨true, by show true ∈ [true, false]; decide, rfl⟩
      · exact ⟨false, by show false ∈ [true, false]; decide, rfl⟩ }

/-- the robot does the only thing that it can do.

The result is its policy. -/
noncomputable def walkIdle : WalkSt → FinDist ℝ Unit := fun _ => FinDist.pure ()

/-- this policy keeps to the menus.

* `n`, `menu`, `law`, `ok`: as in `walkModel` (implicit)

The result is `IsPolicy`. -/
theorem walkIdle_policy : IsPolicy (walkModel n menu law ok).robotMenu walkIdle := fun _ =>
  ⟨fun _ _ => List.mem_singleton.2 rfl, fun _ => FinDist.isProb_pure _⟩

/-- **The forecast**: the chance that the people do what reaches the goal.

* `n`, `menu`, `law`, `ok`: as in `walkModel` (implicit)
* `γ`: what a chance is worth that comes one round later
* `h`: the person
* `hM`: the laws of the model

The result is the equation, for the state before the move. -/
theorem walk_forecast (γ : ℝ) (h : Fin n) (hM : (walkModel n menu law ok).WF) :
    (paperC γ).val (walkModel n menu law ok) walkIdle h true .before =
      γ * law.expect fun as => if ok as then 1 else 0 := by
  have hA : Adm (roundDomain ℝ) (walkModel n menu law ok) walkIdle := ⟨hM, walkIdle_policy⟩
  have hg : true ∈ (walkModel n menu law ok).goals h := by show true ∈ [true, false]; decide
  rw [paperC_step hA hg rfl rfl, RoundForm.stepLaw, FinDist.expect_bind, walkIdle,
    FinDist.expect_pure, FinDist.expect_bind]
  refine congrArg (γ * ·) (FinDist.expect_congr _ _ _ fun as _ _ => ?_)
  refine (FinDist.expect_pure _ _).trans ?_
  by_cases ho : ok as.1 = true
  · rw [ite_eq_left ho, ite_eq_left ho]; exact paperC_target hA hg (s := .there) rfl
  · rw [ite_eq_right ho, ite_eq_right ho]
    exact paperC_terminal (M := walkModel n menu law ok) (g := true) (s := .elsewhere) rfl rfl

/-- **The best chance**: the person takes the option with which the goal is reached most likely,
while the others do what is forecast.

* `n`, `menu`, `law`, `ok`: as in `walkModel` (implicit)
* `γ`: what a chance is worth that comes one round later
* `h`: the person
* `hM`: the laws of the model

The result is the equation, for the state before the move. -/
theorem walk_best (γ : ℝ) (h : Fin n) (hM : (walkModel n menu law ok).WF) :
    bestGoal γ (walkModel n menu law ok) walkIdle h true .before =
      γ * lmax (fun y => law.expect fun as => if ok (as.set h y) then 1 else 0) menu := by
  have hg : true ∈ (walkModel n menu law ok).goals h := by show true ∈ [true, false]; decide
  rw [bestGoal_step hM hg walkIdle_policy rfl rfl]
  refine congrArg (γ * ·) (Responsibility.lmax_congr _ fun y _ => ?_)
  rw [walkIdle, FinDist.expect_pure, nextLaw, FinDist.expect_bind, othersAsForecast,
    FinDist.expect_bind]
  refine FinDist.expect_congr _ _ _ fun as _ _ => ?_
  refine ((FinDist.expect_pure _ _).trans (FinDist.expect_pure _ _)).trans ?_
  by_cases ho : ok (as.1.set h y) = true
  · rw [ite_eq_left ho, ite_eq_left ho]
    exact bestGoal_target (γ := γ) (M := walkModel n menu law ok) (π := walkIdle) (h := h)
      (g := true) (s := .there) rfl
  · rw [ite_eq_right ho, ite_eq_right ho]
    exact bestGoal_end (γ := γ) (M := walkModel n menu law ok)
      (π := walkIdle) (h := h) (g := true) (s := .elsewhere) rfl rfl

end Walk

/-! ### Two examples -/

/-- **Two things that are equally likely.**

* `b`, `c`: the two

The result is a law. -/
noncomputable def evenCoin (b c : List Bool) : FinDist ℝ (List Bool) := ⟨[(b, 1 / 2), (c, 1 / 2)]⟩

/-- the mean over two things that are equally likely.

* `[AddCommMonoid V]`, `[Module ℝ V]`: they can be added and multiplied by numbers
* `V`: numbers or vectors (implicit)
* `b`, `c`: the two
* `f`: a function

The result is the equation. -/
theorem expect_evenCoin {V : Type} [AddCommMonoid V] [Module ℝ V] (b c : List Bool)
    (f : List Bool → V) :
    (evenCoin b c).expect f = (1 / 2 : ℝ) • f b + (1 / 2 : ℝ) • f c := by
  simp [evenCoin, FinDist.expect]

/-- it is a probability, and charges the two things only.

* `b`, `c`: the two

The result is the conjunction. -/
theorem evenCoin_ok (b c : List Bool) :
    (evenCoin b c).IsProb ∧ ∀ as, (evenCoin b c).Charges as → as = b ∨ as = c := by
  refine ⟨⟨fun p hp => ?_, ?_⟩, fun as ⟨w, hw, _⟩ => ?_⟩
  · rcases List.mem_cons.1 hp with rfl | hp
    · norm_num
    · rw [List.mem_singleton.1 hp]; norm_num
  · rw [FinDist.mass_eq_expect, expect_evenCoin]; norm_num
  · rcases List.mem_cons.1 hw with h | h
    · exact Or.inl (Prod.mk.inj h).1
    · exact Or.inr (Prod.mk.inj (List.mem_singleton.1 h)).1

/-- **A new option that tempts.** One person wants to get there; walking (`true`) gets them there.
In the first model they can only walk. In the second one they may also stay (`false`), and the
forecast says that they do so with chance 1/2.

* `γ`: what a chance is worth that comes one round later

The result: both models obey their laws; the person has more options in the second; the forecast is
`γ` in the first and `γ/2` in the second; the best chance is `γ` in both. -/
theorem tempted (γ : ℝ) :
    let M := walkModel 1 [true] (FinDist.pure [true]) fun as => as.headD false
    let M' := walkModel 1 [true, false] (evenCoin [true] [false]) fun as => as.headD false
    M.WF ∧ M'.WF ∧ MoreOptions M M' 0 true ∧
      (paperC γ).val M walkIdle 0 true .before = γ ∧
      (paperC γ).val M' walkIdle 0 true .before = γ / 2 ∧
      bestGoal γ M walkIdle 0 true .before = γ ∧ bestGoal γ M' walkIdle 0 true .before = γ := by
  intro M M'
  have hM : M.WF := walkModel_wf (by decide) (by decide) (FinDist.isProb_pure _) fun as has => by
    obtain rfl := FinDist.Charges.of_pure has
    exact ⟨rfl, by decide⟩
  have hM' : M'.WF := walkModel_wf (by decide) (by decide) (evenCoin_ok _ _).1 fun as has => by
    rcases (evenCoin_ok _ _).2 as has with rfl | rfl <;> exact ⟨rfl, by decide⟩
  refine ⟨hM, hM', ⟨rfl, rfl, rfl, rfl, fun _ => by show [true] ⊆ [true, false]; decide,
    fun s y => ?_⟩, ?_, ?_, ?_, ?_⟩
  · -- the only person acts as they like
    show ((evenCoin [true] [false]).bind fun bs => FinDist.pure (bs.set 0 y)).toFinsupp =
      ((FinDist.pure [true]).bind fun bs => FinDist.pure (bs.set 0 y)).toFinsupp
    rw [FinDist.toFinsupp, FinDist.toFinsupp, FinDist.expect_bind, FinDist.expect_bind,
      expect_evenCoin, FinDist.expect_pure, FinDist.expect_pure, FinDist.expect_pure,
      FinDist.expect_pure]
    show (1 / 2 : ℝ) • Finsupp.single [y] (1 : ℝ) + (1 / 2 : ℝ) • Finsupp.single [y] 1 =
      Finsupp.single [y] 1
    rw [← add_smul]
    norm_num
  · refine (walk_forecast γ 0 hM).trans ?_
    rw [FinDist.expect_pure]
    simp
  · refine (walk_forecast γ 0 hM').trans ?_
    rw [expect_evenCoin]
    simp
    ring
  · refine (walk_best γ 0 hM).trans ?_
    simp [lmax, FinDist.expect_pure]
  · refine (walk_best γ 0 hM').trans ?_
    simp [lmax, expect_evenCoin]
    ring

/-- **Two people who act together.** They get there if they take the same way. The forecast says
that they do, and each of the two ways is as likely.

* `γ`: what a chance is worth that comes one round later

The result: the model obeys its laws; the forecast is `γ`; the best chance of the first person is
`γ/2`, since they do not know the other one's way. -/
theorem two_together (γ : ℝ) :
    let M := walkModel 2 [true, false] (evenCoin [true, true] [false, false])
      fun as => as.headD false == as.getD 1 false
    M.WF ∧ (paperC γ).val M walkIdle 0 true .before = γ ∧
      bestGoal γ M walkIdle 0 true .before = γ / 2 := by
  intro M
  have hM : M.WF := walkModel_wf (by decide) (by decide) (evenCoin_ok _ _).1 fun as has => by
    rcases (evenCoin_ok _ _).2 as has with rfl | rfl <;> exact ⟨rfl, by decide⟩
  refine ⟨hM, ?_, ?_⟩
  · refine (walk_forecast γ 0 hM).trans ?_
    rw [expect_evenCoin]
    simp
    ring
  · refine (walk_best γ 0 hM).trans ?_
    simp [lmax, expect_evenCoin]
    ring

/-- **A claim that is false**: a further option of the person never lowers the forecast, for a given
policy of the robot.

The result is a proposition; it is refuted by `not_ForecastKeeps`, and `bestGoal_le_more` says what
holds for the best chance. -/
def ForecastKeeps : Prop := ∀ (n : ℕ) (St Ar Ah Γ : Type) (M M' : RoundModel n St Ar Ah Γ ℝ)
  (π : St → FinDist ℝ Ar) (h : Fin n) (g : Γ) (γ : ℝ), 0 ≤ γ → M.WF → M'.WF →
    IsPolicy M.robotMenu π → g ∈ M.goals h → g ∈ M'.goals h → MoreOptions M M' h g →
      ∀ s, (paperC γ).val M π h g s ≤ (paperC γ).val M' π h g s

/-- **A further option can lower the forecast**: the option that tempts.

The result is the negation. -/
theorem not_ForecastKeeps : ¬ ForecastKeeps := fun H => by
  obtain ⟨hM, hM', hmore, h1, h2, -⟩ := tempted 1
  have hg : true ∈ [true, false] := by decide
  have := H 1 _ _ _ _ _ _ walkIdle 0 true 1 zero_le_one hM hM' walkIdle_policy hg hg hmore .before
  rw [h1, h2] at this
  norm_num at this

/-- **A claim that is false**: the forecast is never above the best chance of the person, whatever
the forecast says about how the people act together.

The result is a proposition; it is refuted by `not_ForecastBelowBest`, and `forecast_le_best` says
when it holds. -/
def ForecastBelowBest : Prop := ∀ (n : ℕ) (St Ar Ah Γ : Type) (M : RoundModel n St Ar Ah Γ ℝ)
  (π : St → FinDist ℝ Ar) (h : Fin n) (g : Γ) (γ : ℝ), 0 ≤ γ → M.WF →
    IsPolicy M.robotMenu π → g ∈ M.goals h →
      ∀ s, (paperC γ).val M π h g s ≤ bestGoal γ M π h g s

/-- **The forecast can be above the best chance**: two people who act together.

The result is the negation. -/
theorem not_ForecastBelowBest : ¬ ForecastBelowBest := fun H => by
  obtain ⟨hM, h1, h2⟩ := two_together 1
  have hg : true ∈ [true, false] := by decide
  have := H 2 _ _ _ _ _ walkIdle 0 true 1 zero_le_one hM walkIdle_policy hg .before
  rw [h1, h2] at this
  norm_num at this

end SafeAgents.Constrained

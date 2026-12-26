import SafeAgents.CIRL.BeliefAlg
import SafeAgents.Power.Axioms.PaperC
import SafeAgents.Rules.ProposalHarm

/-!
# The best chance of a person to reach a goal, for a given behaviour of the robot

The rule asks whether the principal can still reach their goal. In the proposal the principal
behaves as the model believes that people with this goal behave: the chance is a forecast
(`Constrained.Proposal.reach`, `paperC`). This file has the version in which they do whatever gives
the best chance, in rounds and for a given policy of the robot.

* **`bestGoal_isGreatest`: `bestGoal`, which is computed backwards, is the greatest chance over all
  strategies of the person.** A strategy may be random and may read the whole past, but not the
  robot's present action. The other people behave as forecast for this goal.
* **`bestGoal_le_more`: a further option never lowers it**, if the others behave as before.
* `forecast_le_best`: if in the forecast the person acts independently of the others, the forecast
  is at most the best chance.

`Trial/Rules/VersionsBestChanceExample.lean` shows that a further option can lower the forecast, and
that the last statement needs the independence.

Definitions: `othersAsForecast`, `bestGoal`, `MayFollow`, `pursue`, `MoreOptions`, `ActsAlone`.
-/

namespace SafeAgents.Constrained

open Responsibility (lmax lmax_le le_lmax exists_lmax_eq)

variable {n : ℕ} {St Ar Ah Γ : Type}

/-- **How the people behave if one of them does `y`** and the others do what is forecast for the
goal of this person.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of people, the states, the robot's actions, the people's
  actions, the goals (implicit)
* `M`: the model
* `h`, `g`: the person and their goal
* `y`: the action of this person
* `s`: the state

The result is a law on joint actions. -/
noncomputable def othersAsForecast (M : RoundModel n St Ar Ah Γ ℝ) (h : Fin n) (g : Γ) (y : Ah)
    (s : St) : FinDist ℝ (List Ah) :=
  (M.cond h g s).bind fun as => FinDist.pure (as.set h y)

/-- **The best chance of a person to reach a goal**, computed backwards: 1 in the goal, 0 at an end
outside it; before, the person takes the action that gives the best chance afterwards, on average
over the robot's action and the others' actions.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of people, the states, the robot's actions, the people's
  actions, the goals (implicit)
* `γ`: what a chance is worth that comes one round later
* `M`: the model
* `π`: the robot's policy
* `h`, `g`: the person and their goal

The result is a number for each state. -/
noncomputable def bestGoal (γ : ℝ) (M : RoundModel n St Ar Ah Γ ℝ) (π : St → FinDist ℝ Ar)
    (h : Fin n) (g : Γ) : St → ℝ :=
  below M.rank fun s f => if M.target g s then 1 else if M.terminal s then 0 else
    γ * lmax (fun y => (π s).expect fun a => (nextLaw M (othersAsForecast M h g y) s a).expect f)
      (M.humanMenu h s)

/-- **A strategy that the person may follow**: it gives probabilities on the person's menu.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of people, the states, the robot's actions, the people's
  actions, the goals (implicit)
* `M`: the model
* `h`: the person
* `σ`: the strategy: for the past, a list of the earlier states with the robot's actions there, and
  the present state a law on the person's actions

The result is a proposition on the states before an end. -/
def MayFollow (M : RoundModel n St Ar Ah Γ ℝ) (h : Fin n)
    (σ : List (St × Ar) → St → FinDist ℝ Ah) : Prop :=
  ∀ past s, M.terminal s = false →
    (σ past s).IsProb ∧ ∀ y, (σ past s).Charges y → y ∈ M.humanMenu h s

/-- **The chance to reach the goal under a strategy.**

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of people, the states, the robot's actions, the people's
  actions, the goals (implicit)
* `γ`, `M`, `π`, `h`, `g`: as in `bestGoal`
* `σ`: the strategy
* the number of rounds that are still looked at; as many as the rank says are enough
* the past
* the present state

The result is a number. -/
noncomputable def pursue (γ : ℝ) (M : RoundModel n St Ar Ah Γ ℝ) (π : St → FinDist ℝ Ar)
    (h : Fin n) (g : Γ) (σ : List (St × Ar) → St → FinDist ℝ Ah) : ℕ → List (St × Ar) → St → ℝ
  | 0, _, s => if M.target g s then 1 else 0
  | k + 1, past, s => if M.target g s then 1 else if M.terminal s then 0 else
      γ * (π s).expect fun a => (σ past s).expect fun y =>
        (nextLaw M (othersAsForecast M h g y) s a).expect (pursue γ M π h g σ k ((s, a) :: past))

section Best

variable {γ : ℝ} {M M' : RoundModel n St Ar Ah Γ ℝ} {π : St → FinDist ℝ Ar} {h : Fin n} {g : Γ}

/-- if one person takes an action of their menu instead, the people still take a joint action.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of people, the states, the robot's and the people's
  actions, the goals (implicit)
* `M`, `hM`: the model (implicit) and its laws
* `h`, `g`, `hg`: the person and one of their goals (the first two implicit)
* `s`, `hs`: a state (implicit) before an end
* `y`, `hy`: an action (implicit) of the person's menu

The result: the law is a probability, and it charges joint actions only. -/
theorem othersAsForecast_joint (hM : M.WF) (hg : g ∈ M.goals h) {s : St}
    (hs : M.terminal s = false) {y : Ah} (hy : y ∈ M.humanMenu h s) :
    (othersAsForecast M h g y s).IsProb ∧
      ∀ as, (othersAsForecast M h g y s).Charges as → M.toRoundForm.JointAction s as := by
  obtain ⟨h1, h2⟩ := hM.cond_joint h g hg s hs
  refine ⟨h1.bind fun _ _ _ => FinDist.isProb_pure _, fun as has => ?_⟩
  obtain ⟨bs, hbs, h'⟩ := FinDist.Charges.of_bind has
  have e : as = bs.set h y := FinDist.Charges.of_pure h'
  obtain ⟨hl, -, hm⟩ := h2 bs hbs
  have hl' : as.length = n := by rw [e, List.length_set, hl]
  refine ⟨hl', hl'.le, fun i b hb => ?_⟩
  rw [e, List.getElem?_set] at hb
  by_cases hi : h.val = i.val
  · have hi' : h = i := Fin.ext hi
    have hlt : i.val < bs.length := hl ▸ i.2
    simp only [hi, ite_true, hlt, Option.some.injEq] at hb
    rw [← hb, ← hi']
    exact hy
  · rw [ite_eq_right hi] at hb
    exact hm i b hb

/-- in the goal the best chance is 1.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of people, the states, the robot's actions, the people's
  actions, the goals (implicit)
* `γ`, `M`, `π`, `h`, `g`: as in `bestGoal` (implicit)
* `s`, `ht`: a state (implicit) in the goal

The result is the equation. -/
theorem bestGoal_target {s : St} (ht : M.target g s = true) : bestGoal γ M π h g s = 1 := by
  rw [bestGoal, below_eq, ite_eq_left ht]

/-- at an end outside the goal the best chance is 0.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of people, the states, the robot's actions, the people's
  actions, the goals (implicit)
* `γ`, `M`, `π`, `h`, `g`: as in `bestGoal` (implicit)
* `s`, `ht`, `hs`: an end (implicit) outside the goal

The result is the equation. -/
theorem bestGoal_end {s : St} (ht : M.target g s = false) (hs : M.terminal s = true) :
    bestGoal γ M π h g s = 0 := by
  rw [bestGoal, below_eq, ite_eq_right (by rw [ht]; exact Bool.false_ne_true), ite_eq_left hs]

/-- before an end the person takes the best action.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of people, the states, the robot's actions, the people's
  actions, the goals (implicit)
* `γ`, `M`, `π`, `h`, `g`: as in `bestGoal` (implicit)
* `hM`, `hg`, `hπ`: the laws of the model; the goal is one of the person's; the policy keeps to the
  menus
* `s`, `ht`, `hs`: a state (implicit) before an end and outside the goal

The result is the equation. -/
theorem bestGoal_step (hM : M.WF) (hg : g ∈ M.goals h) (hπ : IsPolicy M.robotMenu π) {s : St}
    (ht : M.target g s = false) (hs : M.terminal s = false) :
    bestGoal γ M π h g s = γ * lmax (fun y => (π s).expect fun a =>
      (nextLaw M (othersAsForecast M h g y) s a).expect (bestGoal γ M π h g))
        (M.humanMenu h s) := by
  have hf : ∀ b : Bool, b = false → ¬ b = true := fun b hb => by rw [hb]; exact Bool.false_ne_true
  rw [bestGoal, below_eq, ite_eq_right (hf _ ht), ite_eq_right (hf _ hs)]
  refine congrArg (γ * ·) (Responsibility.lmax_congr _ fun y hy => ?_)
  refine FinDist.expect_congr _ _ _ fun a ha h0 => ?_
  refine FinDist.expect_congr _ _ _ fun s' hs' h1 => ite_eq_left ?_
  obtain ⟨as, has, h'⟩ := FinDist.Charges.of_bind (d := othersAsForecast M h g y s)
    (f := fun as => M.trans s a.1 as) ⟨s'.2, hs', h1⟩
  exact hM.form.rank_lt s hs a.1 ((hπ s).1 _ ⟨a.2, ha, h0⟩) as
    ((othersAsForecast_joint hM hg hs hy).2 as has) s'.1 h'

/-- at the rank 0 the play has ended.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of people, the states, the robot's actions, the people's
  actions, the goals (implicit)
* `M`, `hM`: the model (implicit) and its laws
* `π`, `hπ`: the robot's policy (implicit), which keeps to the menus
* `h`, `g`, `hg`: the person and one of their goals (the first two implicit)
* `s`, `hk`: a state (implicit) of rank 0

The result is that `s` is terminal. -/
theorem terminal_of_rank_zero (hM : M.WF) (hπ : IsPolicy M.robotMenu π) (hg : g ∈ M.goals h)
    {s : St} (hk : M.rank s ≤ 0) : M.terminal s = true := by
  by_contra hs
  rw [Bool.not_eq_true] at hs
  exact absurd (RoundModel.rank_pos hM hπ (hM.cond_joint h g hg) hs) (by omega)

/-! ### The best chance is the greatest over all strategies -/

/-- **No strategy gives more than the best chance.**

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of people, the states, the robot's actions, the people's
  actions, the goals (implicit)
* `γ`, `M`, `π`, `h`, `g`: as in `bestGoal` (implicit)
* `hγ`, `hM`, `hπ`, `hg`: `γ` is not negative; the laws of the model; the policy keeps to the menus;
  the goal is one of the person's
* `σ`, `hσ`: a strategy (implicit) that the person may follow
* `k`, `past`, `s`: the number of rounds that are looked at, the past, and a state whose rank is at
  most this number

The result is the inequality. -/
theorem pursue_le (hγ : 0 ≤ γ) (hM : M.WF) (hπ : IsPolicy M.robotMenu π) (hg : g ∈ M.goals h)
    {σ : List (St × Ar) → St → FinDist ℝ Ah} (hσ : MayFollow M h σ) :
    ∀ (k : ℕ) (past : List (St × Ar)) (s : St), M.rank s ≤ k →
      pursue γ M π h g σ k past s ≤ bestGoal γ M π h g s
  | 0, past, s, hk => by
    cases ht : M.target g s with
    | true => rw [bestGoal_target ht, pursue, ite_eq_left ht]
    | false =>
      rw [bestGoal_end ht (terminal_of_rank_zero hM hπ hg hk), pursue, ht]
      exact le_rfl
  | k + 1, past, s, hk => by
    cases ht : M.target g s with
    | true => rw [bestGoal_target ht, pursue, ite_eq_left ht]
    | false =>
      cases hs : M.terminal s with
      | true => rw [bestGoal_end ht hs, pursue, ht, hs]; exact le_rfl
      | false =>
        have hp := (hπ s).2 (hM.form.robotMenu_ok s hs).1
        obtain ⟨h1, h2⟩ := hσ past s hs
        rw [bestGoal_step hM hg hπ ht hs, pursue, ht, hs]
        refine mul_le_mul_of_nonneg_left ?_ hγ
        have one : ∀ a, (π s).Charges a → ((σ past s).expect fun y =>
            (nextLaw M (othersAsForecast M h g y) s a).expect
              (pursue γ M π h g σ k ((s, a) :: past))) ≤ (σ past s).expect fun y =>
                (nextLaw M (othersAsForecast M h g y) s a).expect (bestGoal γ M π h g) :=
          fun a ha' => by
            have ha := (hπ s).1 a ha'
            refine FinDist.domQB_expect_mono _ h1.1 _ _ fun y hy => ?_
            obtain ⟨hJ, hJ'⟩ := othersAsForecast_joint hM hg hs (h2 y hy)
            rw [nextLaw, FinDist.expect_bind, FinDist.expect_bind]
            refine FinDist.domQB_expect_mono _ hJ.1 _ _ fun as has => ?_
            refine FinDist.domQB_expect_mono _ (hM.form.trans_prob s hs a ha as (hJ' as has)).1 _ _
              fun s' hs' => pursue_le hγ hM hπ hg hσ k _ s' ?_
            have := hM.form.rank_lt s hs a ha as (hJ' as has) s' hs'
            omega
        refine (FinDist.domQB_expect_mono _ hp.1 _ _ one).trans ?_
        rw [CIRL.expect_comm]
        exact expect_le_of_charged h1 fun y hy => le_lmax (fun y => (π s).expect fun a =>
          (nextLaw M (othersAsForecast M h g y) s a).expect (bestGoal γ M π h g)) (h2 y hy) rfl

/-- **A plan that names one action for each state reaches the best chance**, at all states at once.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of people, the states, the robot's actions, the people's
  actions, the goals (implicit)
* `γ`, `M`, `π`, `h`, `g`: as in `bestGoal` (implicit)
* `hM`, `hπ`, `hg`: the laws of the model; the policy keeps to the menus; the goal is one of the
  person's
* `y₀`: any action, for the states where nothing is to be chosen

The result is such a plan: for every state, every past and every number of rounds after which the
play has ended, the chance is the best one. -/
theorem exists_pursuit (hM : M.WF) (hπ : IsPolicy M.robotMenu π) (hg : g ∈ M.goals h) (y₀ : Ah) :
    ∃ y : St → Ah, (∀ s, M.terminal s = false → y s ∈ M.humanMenu h s) ∧
      ∀ (k : ℕ) (past : List (St × Ar)) (s : St), M.rank s ≤ k →
        pursue γ M π h g (fun _ s => FinDist.pure (y s)) k past s = bestGoal γ M π h g s := by
  have h1 : ∀ s, ∃ y : Ah, M.terminal s = false → y ∈ M.humanMenu h s ∧
      lmax (fun y => (π s).expect fun a => (nextLaw M (othersAsForecast M h g y) s a).expect
        (bestGoal γ M π h g)) (M.humanMenu h s) = (π s).expect fun a =>
          (nextLaw M (othersAsForecast M h g y) s a).expect (bestGoal γ M π h g) := fun s => by
    cases hs : M.terminal s with
    | true => exact ⟨y₀, fun h => Bool.noConfusion h⟩
    | false =>
      obtain ⟨y, hy, e⟩ := exists_lmax_eq (fun y => (π s).expect fun a =>
        (nextLaw M (othersAsForecast M h g y) s a).expect (bestGoal γ M π h g))
          (hM.form.humanMenu_ok s hs h).1
      exact ⟨y, fun _ => ⟨hy, e⟩⟩
  choose y hy using h1
  refine ⟨y, fun s hs => (hy s hs).1, fun k => ?_⟩
  induction k with
  | zero =>
    intro past s hk
    cases ht : M.target g s with
    | true => rw [bestGoal_target ht, pursue, ite_eq_left ht]
    | false =>
      rw [bestGoal_end ht (terminal_of_rank_zero hM hπ hg hk), pursue, ht]
      exact ite_eq_right Bool.false_ne_true
  | succ k ih =>
    intro past s hk
    cases ht : M.target g s with
    | true => rw [bestGoal_target ht, pursue, ite_eq_left ht]
    | false =>
      cases hs : M.terminal s with
      | true => rw [bestGoal_end ht hs, pursue, ht, hs]; rfl
      | false =>
        rw [bestGoal_step hM hg hπ ht hs, (hy s hs).2, pursue, ht, hs]
        show γ * _ = γ * _
        refine congrArg (γ * ·) (FinDist.expect_congr _ _ _ fun a ha h0 => ?_)
        rw [FinDist.expect_pure, nextLaw, FinDist.expect_bind, FinDist.expect_bind]
        refine FinDist.expect_congr _ _ _ fun as has h2 => ?_
        refine FinDist.expect_congr _ _ _ fun s' hs' h3 => ih _ s'.1 ?_
        have := hM.form.rank_lt s hs a.1 ((hπ s).1 _ ⟨a.2, ha, h0⟩) as.1
          ((othersAsForecast_joint hM hg hs (hy s hs).1).2 _ ⟨as.2, has, h2⟩) s'.1 ⟨s'.2, hs', h3⟩
        omega

/-- **The best chance is the greatest chance over all strategies of the person**, for a given policy
of the robot.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of people, the states, the robot's actions, the people's
  actions, the goals (implicit)
* `γ`, `M`, `π`, `h`, `g`: as in `bestGoal` (implicit)
* `hγ`, `hM`, `hπ`, `hg`: `γ` is not negative; the laws of the model; the policy keeps to the menus;
  the goal is one of the person's
* `y₀`: any action
* `past`, `s`: the past and the present state

The result is that `bestGoal` is a greatest element. -/
theorem bestGoal_isGreatest (hγ : 0 ≤ γ) (hM : M.WF) (hπ : IsPolicy M.robotMenu π)
    (hg : g ∈ M.goals h) (y₀ : Ah) (past : List (St × Ar)) (s : St) :
    IsGreatest {v | ∃ σ, MayFollow M h σ ∧ v = pursue γ M π h g σ (M.rank s) past s}
      (bestGoal γ M π h g s) := by
  obtain ⟨y, hy, e⟩ := exists_pursuit (γ := γ) hM hπ hg y₀
  refine ⟨⟨fun _ s => FinDist.pure (y s), fun _ s hs => ⟨FinDist.isProb_pure _, fun z hz => ?_⟩,
    (e _ past s le_rfl).symm⟩, ?_⟩
  · rw [FinDist.Charges.of_pure hz]
    exact hy s hs
  · rintro _ ⟨σ, hσ, rfl⟩
    exact pursue_le hγ hM hπ hg hσ _ past s le_rfl

/-! ### A further option -/

/-- **The person has more options in the second model**, and everything else is the same: the world,
the robot's menus, and how the others behave.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of people, the states, the robot's actions, the people's
  actions, the goals (implicit)
* `M`, `M'`: the two models
* `h`, `g`: the person and the goal

The result is a proposition. The forecast for the person themselves may differ. -/
structure MoreOptions (M M' : RoundModel n St Ar Ah Γ ℝ) (h : Fin n) (g : Γ) : Prop where
  /-- the play ends in the same states -/
  terminal : M'.terminal = M.terminal
  /-- the goal is the same set of states -/
  target : M'.target g = M.target g
  /-- the world moves in the same way -/
  trans : M'.trans = M.trans
  /-- the robot has the same options -/
  robotMenu : M'.robotMenu = M.robotMenu
  /-- no option of the person is lost

  * `s`: the state -/
  menu : ∀ s, M.humanMenu h s ⊆ M'.humanMenu h s
  /-- the others behave as before, for each action of the person

  * `s`, `y`: the state and the action -/
  others : ∀ s y, (othersAsForecast M' h g y s).toFinsupp = (othersAsForecast M h g y s).toFinsupp

/-- **A further option never lowers the best chance**, for a given policy of the robot.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of people, the states, the robot's actions, the people's
  actions, the goals (implicit)
* `γ`, `M`, `M'`, `π`, `h`, `g`: as in `bestGoal`, with the two models (implicit)
* `hγ`, `hM`, `hM'`, `hπ`, `hg`, `hg'`: `γ` is not negative; the laws of the two models; the policy
  keeps to the menus; the goal is one of the person's in both
* `hmore`: the person has more options in the second model
* `s`: the state

The result is the inequality. -/
theorem bestGoal_le_more (hγ : 0 ≤ γ) (hM : M.WF) (hM' : M'.WF) (hπ : IsPolicy M.robotMenu π)
    (hg : g ∈ M.goals h) (hg' : g ∈ M'.goals h) (hmore : MoreOptions M M' h g) (s : St) :
    bestGoal γ M π h g s ≤ bestGoal γ M' π h g s := by
  induction hk : M.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    cases ht : M.target g s with
    | true => rw [bestGoal_target ht, bestGoal_target (by rw [hmore.target, ht])]
    | false =>
      have ht' : M'.target g s = false := by rw [hmore.target, ht]
      cases hs : M.terminal s with
      | true => rw [bestGoal_end ht hs, bestGoal_end ht' (by rw [hmore.terminal, hs])]
      | false =>
        rw [bestGoal_step hM hg hπ ht hs, bestGoal_step hM' hg' (by rwa [hmore.robotMenu]) ht'
          (by rw [hmore.terminal, hs])]
        refine mul_le_mul_of_nonneg_left (lmax_le _ (hM.form.humanMenu_ok s hs h).1
          fun y hy => ?_) hγ
        refine le_trans ?_ (le_lmax (fun y => (π s).expect fun a =>
          (nextLaw M' (othersAsForecast M' h g y) s a).expect (bestGoal γ M' π h g))
            (hmore.menu s hy) rfl)
        have hp := (hπ s).2 (hM.form.robotMenu_ok s hs).1
        refine FinDist.domQB_expect_mono _ hp.1 _ _ fun a ha' => ?_
        have ha := (hπ s).1 a ha'
        obtain ⟨hJ, hJ'⟩ := othersAsForecast_joint hM hg hs hy
        rw [nextLaw, nextLaw, FinDist.expect_bind, FinDist.expect_bind,
          CIRL.expect_eq_of_toFinsupp (hmore.others s y), hmore.trans]
        refine FinDist.domQB_expect_mono _ hJ.1 _ _ fun as has => ?_
        refine FinDist.domQB_expect_mono _ (hM.form.trans_prob s hs a ha as (hJ' as has)).1 _ _
          fun s' hs' => ih _ (hk ▸ hM.form.rank_lt s hs a ha as (hJ' as has) s' hs') s' rfl

/-! ### The forecast -/

/-- **In the forecast the person acts independently of the others**: their action is drawn on its
own, and the others behave in the same way for each of them.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of people, the states, the robot's actions, the people's
  actions, the goals (implicit)
* `M`: the model
* `h`, `g`: the person and the goal

The result is a proposition on the states before an end. -/
def ActsAlone (M : RoundModel n St Ar Ah Γ ℝ) (h : Fin n) (g : Γ) : Prop :=
  ∀ s, M.terminal s = false → ∃ q : FinDist ℝ Ah, q.IsProb ∧
    (∀ y, q.Charges y → y ∈ M.humanMenu h s) ∧
      (M.cond h g s).toFinsupp = (q.bind fun y => othersAsForecast M h g y s).toFinsupp

/-- **The forecast is at most the best chance**, if the person acts independently of the others in
it.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of people, the states, the robot's actions, the people's
  actions, the goals (implicit)
* `γ`, `M`, `π`, `h`, `g`: as in `bestGoal` (implicit)
* `hγ`, `hM`, `hπ`, `hg`: `γ` is not negative; the laws of the model; the policy keeps to the menus;
  the goal is one of the person's
* `halone`: the independence
* `s`: the state

The result is the inequality. -/
theorem forecast_le_best (hγ : 0 ≤ γ) (hM : M.WF) (hπ : IsPolicy M.robotMenu π)
    (hg : g ∈ M.goals h) (halone : ActsAlone M h g) (s : St) :
    (paperC γ).val M π h g s ≤ bestGoal γ M π h g s := by
  induction hk : M.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    cases ht : M.target g s with
    | true => rw [paperC_target ⟨hM, hπ⟩ hg ht, bestGoal_target ht]
    | false =>
      cases hs : M.terminal s with
      | true => rw [paperC_terminal hs ht, bestGoal_end ht hs]
      | false =>
        have hp := (hπ s).2 (hM.form.robotMenu_ok s hs).1
        obtain ⟨q, hq, hq', e⟩ := halone s hs
        rw [paperC_step ⟨hM, hπ⟩ hg hs ht, bestGoal_step hM hg hπ ht hs]
        refine mul_le_mul_of_nonneg_left ?_ hγ
        rw [RoundForm.stepLaw, FinDist.expect_bind]
        have one : ∀ a, (π s).Charges a → ((M.cond h g s).bind fun as => M.trans s a as).expect
            ((paperC γ).val M π h g) ≤ q.expect fun y =>
              (nextLaw M (othersAsForecast M h g y) s a).expect (bestGoal γ M π h g) :=
          fun a ha' => by
            have ha := (hπ s).1 a ha'
            rw [FinDist.expect_bind, CIRL.expect_eq_of_toFinsupp e, FinDist.expect_bind]
            refine FinDist.domQB_expect_mono _ hq.1 _ _ fun y hy => ?_
            obtain ⟨hJ, hJ'⟩ := othersAsForecast_joint hM hg hs (hq' y hy)
            rw [nextLaw, FinDist.expect_bind]
            refine FinDist.domQB_expect_mono _ hJ.1 _ _ fun as has => ?_
            refine FinDist.domQB_expect_mono _ (hM.form.trans_prob s hs a ha as (hJ' as has)).1 _ _
              fun s' hs' => ih _ (hk ▸ hM.form.rank_lt s hs a ha as (hJ' as has) s' hs') s' rfl
        refine (FinDist.domQB_expect_mono _ hp.1 _ _ one).trans ?_
        rw [CIRL.expect_comm]
        exact expect_le_of_charged hq fun y hy => le_lmax (fun y => (π s).expect fun a =>
          (nextLaw M (othersAsForecast M h g y) s a).expect (bestGoal γ M π h g)) (hq' y hy) rfl

end Best

end SafeAgents.Constrained

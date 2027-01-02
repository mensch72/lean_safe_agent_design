import Trial.Rules.FleetChecker
import Trial.Rules.HierTeamAccount
import Trial.Rules.RoughWorld

/-!
# The small checker for robots with a hierarchy of models, and for several candidate models

`Trial/Rules/FleetChecker.lean` has the checker and its promise for any table of risks. Here the
tables and the prices come from the models of this project. Several robots act at the same time in a
hierarchy of models (`Trial/Rules/HierTeam.lean`), and an arrangement says what each of them does if
nothing speaks against it. Nobody knows which model is right. There are several **candidates**: they
have the same situations and the same actions, but other chances.

* `OpenHier.nextLaw`: the law of the next situation in a hierarchy of models.
* **`OpenHier.worstPlanned`**: the table. It says how likely the harm is if all robots keep to the
  arrangement and if in each step the worst of the candidates holds, which may be another one each
  time. For a single model this is the usual chance of the harm under the arrangement
  (`OpenHier.worstPlanned_one`). `Team.planned_attained`: the table does not exaggerate. In a world
  that always follows the worst candidate this is what happens.
* `Team.Covers`: prices that are at least each robot's share: the most that it can raise the table
  by leaving its part of the arrangement, whatever the others do (`Team.share`).
  **`Team.exists_covers`**: there are such prices, as rational numbers, as near to the shares as one
  likes.
* **`Team.Covers.harm_le`**: with checkers that use these prices, each harm is at most as likely as
  the table says at the start, plus the sum of the robots' allowances, for every black box that
  makes the proposals. The world may follow any mixture of the candidates, another one at each
  moment and for all that is hidden. `Team.Covers.planned_le`: the same for the table, at each
  moment. `Team.Covers.harm_le_one`: one model, which is right.

So there is no term that grows with the number of robots or steps, unlike in
`Trial/Rules/RoughAccount.lean`, where each step adds an error `δ`. The price for this is that the
truth has to be among the mixtures of the candidates at each moment, also given what the black box
knows, and that a wide choice of candidates makes the table and the prices higher.
-/

namespace SafeAgents

open Hierarchy Constrained Finset

open HierProposal (meanAct)

namespace OpenHier

variable {H A Ar ι κ : Type} {St : ι → Type}

/-- **The law of the next situation** in a hierarchy of models: where a model is entered or left,
and after an action. If the play has ended, the situation stays.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models
* `s`: the situation
* `a`: what the robots do; it counts only where they choose

The result is a law. -/
noncomputable def nextLaw (N : OpenHier H A Ar ι St) (s : Sit ι St) (a : Ar) : Meas ℝ (Sit ι St) :=
  match N.base.hand s with
  | some μ => μ
  | none => if N.base.atEdge s then Meas.pure s else N.asWorld.move [] s a

variable {N : OpenHier H A Ar ι St}

/-- What follows where a model is entered or left.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `s`, `μ`, `hμ`: a situation in which a model is entered or left, and what follows
* `a`: what the robots do

The result is an equation. -/
theorem nextLaw_hand {s : Sit ι St} {μ : Meas ℝ (Sit ι St)} (hμ : N.base.hand s = some μ) (a : Ar) :
    N.nextLaw s a = μ := by
  simp only [nextLaw, hμ]

/-- If the play has ended, the situation stays.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `s`, `hs`: a situation in which the play has ended
* `a`: what the robots do

The result is an equation. -/
theorem nextLaw_ended {s : Sit ι St} (hs : N.ended s = true) (a : Ar) :
    N.nextLaw s a = Meas.pure s := by
  have h := ended_iff.1 hs
  simp only [nextLaw, h.1, h.2, ite_true]

/-- The mean of a number after an action.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `s`, `hs`: a situation with a choice
* `a`: what the robots do
* `f`: the number

The result is an equation. -/
theorem expect_nextLaw {s : Sit ι St} (hs : N.Moves s) (a : Ar) (f : Sit ι St → ℝ) :
    Meas.expect (N.nextLaw s a) f = N.after f s a := by
  simp only [nextLaw, hs.1, hs.2, Bool.false_eq_true, ite_false]
  exact expect_asWorld [] s a f

/-- The chances are probabilities.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `hN`, `hS`: the hierarchy of models; it is well formed, and its chances are probabilities
* `s`, `a`, `ha`: the situation, and what the robots do; where they choose, it is on the menu

The result is a proposition. -/
theorem nextLaw_isProb (hN : N.Ok) (hS : N.Sound) {s : Sit ι St} {a : Ar}
    (ha : N.Moves s → a ∈ N.base.menuAt s) : Meas.IsProb (N.nextLaw s a) := by
  have hr := asWorld_runs hN hS (N := N) ⟨fun _ => Iff.rfl, fun _ => rfl, fun _ => rfl⟩
  cases hμ : N.base.hand s with
  | some μ =>
    rw [nextLaw_hand hμ]
    exact hS.handed s μ hμ
  | none =>
    cases he : N.base.atEdge s with
    | true =>
      rw [nextLaw_ended (ended_iff.2 ⟨hμ, he⟩)]
      exact Meas.isProb_pure s
    | false =>
      simp only [nextLaw, hμ, he, Bool.false_eq_true, ite_false]
      exact (hr.move [] s ⟨hμ, he⟩ a (ha ⟨hμ, he⟩)).1

/-- Each step leads to a situation with a lower rank, as long as the play has not ended.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `hN`, `hS`: the hierarchy of models; it is well formed, and its chances are probabilities
* `s`, `hs`: the situation; the play has not ended
* `a`, `ha`: what the robots do; where they choose, it is on the menu

The result is a statement on all situations that can follow. -/
theorem nextLaw_rank (hN : N.Ok) (hS : N.Sound) {s : Sit ι St} (hs : N.ended s = false) {a : Ar}
    (ha : N.Moves s → a ∈ N.base.menuAt s) :
    ∀ s' ∈ (N.nextLaw s a).support, N.base.rank s' < N.base.rank s := by
  have hr := asWorld_runs hN hS (N := N) ⟨fun _ => Iff.rfl, fun _ => rfl, fun _ => rfl⟩
  rcases hand_or_moves hs with ⟨μ, hμ⟩ | hm
  · rw [nextLaw_hand hμ]
    exact hN.hand s μ hμ
  · simp only [nextLaw, hm.1, hm.2, Bool.false_eq_true, ite_false]
    exact (hr.move [] s hm a (ha hm)).2

/-! ### several candidates -/

/-- **Several candidates for the right model.** They differ in their chances only.

* `H`, `A`, `Ar`, `ι`, `κ`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the candidates, the states of each model (implicit)
* `N`: a hierarchy of models that fixes the situations, the menus and the ends of the plays
* `C`: the candidates

The result is a statement with four parts. -/
structure Candidates (N : OpenHier H A Ar ι St) (C : κ → OpenHier H A Ar ι St) : Prop where
  /-- each candidate is well formed -/
  ok : ∀ k, (C k).Ok
  /-- the chances of each candidate are probabilities -/
  sound : ∀ k, (C k).Sound
  /-- models are entered and left in the same situations, the plays end in the same ones, and the
  menus are the same -/
  frame : ∀ k, SameFrame N (C k)
  /-- the steps are counted in the same way -/
  rank : ∀ k, (C k).base.rank = N.base.rank

variable {C : κ → OpenHier H A Ar ι St} {d : Sit ι St → Ar}

/-- The plays end in the same situations.

* `H`, `A`, `Ar`, `ι`, `κ`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the candidates, the states of each model (implicit)
* `N`, `C`, `hC`: the hierarchy that fixes the situations, and the candidates
* `k`, `s`: a candidate and a situation

The result is an equation. -/
theorem Candidates.ended (hC : N.Candidates C) (k : κ) (s : Sit ι St) :
    (C k).ended s = N.ended s := by
  have h := hC.frame k
  rw [Bool.eq_iff_iff, ended_iff, ended_iff, h.atEdge, ← h.hand_none]

/-- The robots choose in the same situations.

* `H`, `A`, `Ar`, `ι`, `κ`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the candidates, the states of each model (implicit)
* `N`, `C`, `hC`: the hierarchy that fixes the situations, and the candidates
* `k`, `s`: a candidate and a situation

The result is an equivalence. -/
theorem Candidates.moves (hC : N.Candidates C) (k : κ) {s : Sit ι St} :
    (C k).Moves s ↔ N.Moves s := by
  have h := hC.frame k
  unfold Moves
  rw [h.atEdge, ← h.hand_none]

/-- The chances of each candidate are probabilities.

* `H`, `A`, `Ar`, `ι`, `κ`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the candidates, the states of each model (implicit)
* `N`, `C`, `hC`: the hierarchy that fixes the situations, and the candidates
* `k`, `s`: a candidate and a situation
* `a`, `ha`: what the robots do; where they choose, it is on the menu

The result is a proposition. -/
theorem Candidates.isProb (hC : N.Candidates C) (k : κ) {s : Sit ι St} {a : Ar}
    (ha : N.Moves s → a ∈ N.base.menuAt s) : Meas.IsProb ((C k).nextLaw s a) :=
  nextLaw_isProb (hC.ok k) (hC.sound k) fun h => by
    rw [(hC.frame k).menuAt]
    exact ha ((hC.moves k).1 h)

/-- With each candidate, a step leads to a situation with a lower rank.

* `H`, `A`, `Ar`, `ι`, `κ`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the candidates, the states of each model (implicit)
* `N`, `C`, `hC`: the hierarchy that fixes the situations, and the candidates
* `k`, `s`, `hs`: a candidate and a situation in which the play has not ended
* `a`, `ha`: what the robots do; where they choose, it is on the menu

The result is a statement on all situations that can follow. -/
theorem Candidates.lower (hC : N.Candidates C) (k : κ) {s : Sit ι St} (hs : N.ended s = false)
    {a : Ar} (ha : N.Moves s → a ∈ N.base.menuAt s) :
    ∀ s' ∈ ((C k).nextLaw s a).support, N.base.rank s' < N.base.rank s := by
  rw [← hC.rank k]
  refine nextLaw_rank (hC.ok k) (hC.sound k) ((hC.ended k s).trans hs) fun h => ?_
  rw [(hC.frame k).menuAt]
  exact ha ((hC.moves k).1 h)

/-- **A mixture of what the candidates say** about the next situation.

* `H`, `A`, `Ar`, `ι`, `κ`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the candidates, the states of each model (implicit)
* `[Fintype κ]`: finitely many candidates
* `C`: the candidates
* `s`, `a`: the situation and what the robots do
* `μ`: a law of the next situation

The result is a proposition. -/
def MixNext [Fintype κ] (C : κ → OpenHier H A Ar ι St) (s : Sit ι St) (a : Ar)
    (μ : Meas ℝ (Sit ι St)) : Prop :=
  ∃ w : κ → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ μ = ∑ k, w k • (C k).nextLaw s a

/-- The mean of a number for a weighted sum of laws.

* `κ`, `α`: the names of the laws, the results (implicit)
* `[Fintype κ]`: finitely many laws
* `w`, `μ`: the weights and the laws
* `f`: the number

The result is an equation. -/
theorem expect_mix [Fintype κ] {α : Type} (w : κ → ℝ) (μ : κ → Meas ℝ α) (f : α → ℝ) :
    Meas.expect (∑ k, w k • μ k) f = ∑ k, w k * Meas.expect (μ k) f := by
  classical
  refine Finset.induction_on (univ : Finset κ) (by simp [Meas.expect]) fun k t hk ih => ?_
  rw [Finset.sum_insert hk, Finset.sum_insert hk, Meas.expect_add, Meas.expect_smul, ih,
    smul_eq_mul]

variable [Fintype κ] [Nonempty κ]

/-- **The greatest mean of a number after an action**, over all candidates.

* `H`, `A`, `Ar`, `ι`, `κ`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the candidates, the states of each model (implicit)
* `[Fintype κ]`, `[Nonempty κ]`: finitely many candidates, at least one
* `C`: the candidates
* `v`: the number, for each situation
* `s`, `a`: the situation and what the robots do

The result is a number. -/
noncomputable def worstNext (C : κ → OpenHier H A Ar ι St) (v : Sit ι St → ℝ) (s : Sit ι St)
    (a : Ar) : ℝ :=
  univ.sup' univ_nonempty fun k => Meas.expect ((C k).nextLaw s a) v

/-- **How bad the end is on average if the robots keep to the plan and the worst candidate holds in
each step.** It may be another candidate each time. This is the table of a harm, if 1 is counted for
it at the end.

* `H`, `A`, `Ar`, `ι`, `κ`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the candidates, the states of each model (implicit)
* `[Fintype κ]`, `[Nonempty κ]`: finitely many candidates, at least one
* `N`: the hierarchy that fixes the situations
* `C`: the candidates
* `e`: what is counted at the end
* `d`: the plan: one action for each situation

The result is a number for each situation. -/
noncomputable def worstPlanned (N : OpenHier H A Ar ι St) (C : κ → OpenHier H A Ar ι St)
    (e : Sit ι St → ℝ) (d : Sit ι St → Ar) : Sit ι St → ℝ :=
  rankFix N.base.rank (fun s v => if N.ended s then e s else
    worstNext C (fun s' => if N.base.rank s' < N.base.rank s then v s' else 0) s (d s)) fun _ => 0

/-- No candidate gives more.

* `H`, `A`, `Ar`, `ι`, `κ`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the candidates, the states of each model (implicit)
* `[Fintype κ]`, `[Nonempty κ]`: finitely many candidates, at least one
* `C`: the candidates (implicit)
* `v`, `s`, `a`: the number, the situation and what the robots do
* `k`: a candidate

The result is an inequality. -/
theorem le_worstNext (v : Sit ι St → ℝ) (s : Sit ι St) (a : Ar) (k : κ) :
    Meas.expect ((C k).nextLaw s a) v ≤ worstNext C v s a :=
  Finset.le_sup' (fun k => Meas.expect ((C k).nextLaw s a) v) (mem_univ k)

/-- No mixture of the candidates gives more.

* `H`, `A`, `Ar`, `ι`, `κ`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the candidates, the states of each model (implicit)
* `[Fintype κ]`, `[Nonempty κ]`: finitely many candidates, at least one
* `C`: the candidates (implicit)
* `s`, `a`: the situation and what the robots do (implicit)
* `μ`, `h`: a mixture
* `v`: the number

The result is an inequality. -/
theorem MixNext.le_worstNext {s : Sit ι St} {a : Ar} {μ : Meas ℝ (Sit ι St)} (h : MixNext C s a μ)
    (v : Sit ι St → ℝ) : Meas.expect μ v ≤ worstNext C v s a := by
  obtain ⟨w, h0, h1, rfl⟩ := h
  rw [expect_mix]
  refine (Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (OpenHier.le_worstNext v s a k) (h0 k)).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, h1, one_mul]

/-- The equation for the table.

* `H`, `A`, `Ar`, `ι`, `κ`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the candidates, the states of each model (implicit)
* `[Fintype κ]`, `[Nonempty κ]`: finitely many candidates, at least one
* `N`, `C`, `hC`: the hierarchy that fixes the situations, and the candidates
* `d`, `hd`: the plan; its action is on the menu
* `e`, `s`: what is counted at the end, and the situation

The result is an equation. -/
theorem worstPlanned_eq (hC : N.Candidates C) (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s)
    (e : Sit ι St → ℝ) (s : Sit ι St) :
    N.worstPlanned C e d s = if N.ended s then e s else
      worstNext C (N.worstPlanned C e d) s (d s) := by
  have h1 := rankFix_eq (rank := N.base.rank) (F := fun s v => if N.ended s then e s else
    worstNext C (fun s' => if N.base.rank s' < N.base.rank s then v s' else 0) s (d s))
    (fun s v v' h => ?_) (fun _ => 0) s
  · refine h1.trans ?_
    cases hs : N.ended s with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine Finset.sup'_congr _ rfl fun k _ => Meas.expect_congr fun s' hs' => ?_
      exact ite_eq_left (hC.lower k hs (hd s) s' hs')
  · have h2 : (fun s' => if N.base.rank s' < N.base.rank s then v s' else 0) =
        fun s' => if N.base.rank s' < N.base.rank s then v' s' else 0 := funext fun s' => by
      split_ifs with h'
      · exact h s' h'
      · rfl
    simp only [h2]

/-- Where the play has ended, the table says what is counted.

* `H`, `A`, `Ar`, `ι`, `κ`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the candidates, the states of each model (implicit)
* `[Fintype κ]`, `[Nonempty κ]`: finitely many candidates, at least one
* `N`, `C`, `hC`: the hierarchy that fixes the situations, and the candidates
* `d`, `hd`: the plan; its action is on the menu
* `e`: what is counted at the end
* `s`, `hs`: a situation in which the play has ended

The result is an equation. -/
theorem worstPlanned_ended (hC : N.Candidates C) (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s)
    (e : Sit ι St → ℝ) {s : Sit ι St} (hs : N.ended s = true) : N.worstPlanned C e d s = e s := by
  rw [worstPlanned_eq hC hd, hs]
  rfl

/-- As long as the robots keep to the plan, the worst candidate leaves the mean of the table as it
is. Where they do not choose, this holds whatever they do.

* `H`, `A`, `Ar`, `ι`, `κ`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the candidates, the states of each model (implicit)
* `[Fintype κ]`, `[Nonempty κ]`: finitely many candidates, at least one
* `N`, `C`, `hC`: the hierarchy that fixes the situations, and the candidates
* `d`, `hd`: the plan; its action is on the menu
* `e`: what is counted at the end
* `s`, `a`, `ha`: the situation and what the robots do: the action of the plan, or anything if they
  do not choose there

The result is an equation. -/
theorem worstPlanned_next (hC : N.Candidates C) (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s)
    (e : Sit ι St → ℝ) {s : Sit ι St} {a : Ar} (ha : ¬ N.Moves s ∨ a = d s) :
    worstNext C (N.worstPlanned C e d) s a = N.worstPlanned C e d s := by
  cases hs : N.ended s with
  | true =>
    have h1 : ∀ k, Meas.expect ((C k).nextLaw s a) (N.worstPlanned C e d) =
        N.worstPlanned C e d s := fun k => by
      rw [nextLaw_ended ((hC.ended k s).trans hs), Meas.expect_pure]
    unfold worstNext
    simp only [h1, Finset.sup'_const]
  | false =>
    rw [worstPlanned_eq hC hd e s, hs]
    simp only [Bool.false_eq_true, ite_false]
    rcases ha with ha | rfl
    · rcases hand_or_moves hs with ⟨μ, hμ⟩ | hm
      · unfold worstNext
        refine Finset.sup'_congr _ rfl fun k _ => ?_
        cases h2 : (C k).base.hand s with
        | some μ' => rw [nextLaw_hand h2, nextLaw_hand h2]
        | none =>
          rw [((hC.frame k).hand_none s).2 h2] at hμ
          exact absurd hμ (by simp)
      · exact absurd hm ha
    · rfl

/-- The table is not negative if nothing negative is counted.

* `H`, `A`, `Ar`, `ι`, `κ`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the candidates, the states of each model (implicit)
* `[Fintype κ]`, `[Nonempty κ]`: finitely many candidates, at least one
* `N`, `C`, `hC`: the hierarchy that fixes the situations, and the candidates
* `d`, `hd`: the plan; its action is on the menu
* `e`, `he`: what is counted at the end; it is not negative
* `s`: the situation

The result is an inequality. -/
theorem worstPlanned_nonneg (hC : N.Candidates C) (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s)
    {e : Sit ι St → ℝ} (he : ∀ s, 0 ≤ e s) (s : Sit ι St) : 0 ≤ N.worstPlanned C e d s := by
  induction hk : N.base.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    rw [worstPlanned_eq hC hd]
    cases hs : N.ended s with
    | true => simpa using he s
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      obtain ⟨k₀⟩ := ‹Nonempty κ›
      exact (Meas.expect_nonneg (hC.isProb k₀ (hd s)).1 fun s' hs' =>
        ih _ (hk ▸ hC.lower k₀ hs (hd s) s' hs') s' rfl).trans (le_worstNext _ s _ k₀)

/-- There is a worst candidate in each situation.

* `H`, `A`, `Ar`, `ι`, `κ`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the candidates, the states of each model (implicit)
* `[Fintype κ]`, `[Nonempty κ]`: finitely many candidates, at least one
* `N`, `C`, `hC`: the hierarchy that fixes the situations, and the candidates
* `d`, `hd`: the plan; its action is on the menu
* `e`: what is counted at the end

The result is a candidate for each situation, for which the mean of the table stays as it is if the
robots keep to the plan. -/
theorem exists_worst_candidate (hC : N.Candidates C) (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s)
    (e : Sit ι St → ℝ) : ∃ k : Sit ι St → κ, ∀ s,
      Meas.expect ((C (k s)).nextLaw s (d s)) (N.worstPlanned C e d) = N.worstPlanned C e d s := by
  have h1 : ∀ s, ∃ k, Meas.expect ((C k).nextLaw s (d s)) (N.worstPlanned C e d) =
      N.worstPlanned C e d s := fun s => by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := κ)) fun k =>
      Meas.expect ((C k).nextLaw s (d s)) (N.worstPlanned C e d)
    exact ⟨k, hk.symm.trans (worstPlanned_next hC hd e (Or.inr rfl))⟩
  exact ⟨fun s => (h1 s).choose, fun s => (h1 s).choose_spec⟩

omit [Fintype κ] [Nonempty κ] in
/-- A single model that is well formed is a list of candidates.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `hN`, `hS`: the hierarchy of models; it is well formed, and its chances are probabilities

The result is a proposition. -/
theorem Candidates.one (hN : N.Ok) (hS : N.Sound) : N.Candidates fun _ : Unit => N :=
  ⟨fun _ => hN, fun _ => hS, fun _ => ⟨fun _ => Iff.rfl, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩

omit [Fintype κ] [Nonempty κ] in
/-- **For a single model the table is the usual mean at the end under the plan.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `hN`, `hS`: the hierarchy of models; it is well formed, and its chances are probabilities
* `d`, `hd`: the plan; its action is on the menu
* `e`, `s`: what is counted at the end, and the situation

The result is an equation. -/
theorem worstPlanned_one (hN : N.Ok) (hS : N.Sound) (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s)
    (e : Sit ι St → ℝ) (s : Sit ι St) :
    N.worstPlanned (fun _ : Unit => N) e d s = N.endMean e (keepTo d) s := by
  have hC := Candidates.one hN hS
  have h0 : ∀ v s a, worstNext (fun _ : Unit => N) v s a = Meas.expect (N.nextLaw s a) v :=
    fun v s a => Finset.sup'_const _ _
  refine hier_induction hN (T := fun s => N.worstPlanned (fun _ : Unit => N) e d s =
    N.endMean e (keepTo d) s) (fun s μ hμ ih => ?_) (fun s h1 h2 => ?_) (fun s hs ih => ?_) s
  · have h1 : N.endMean e (keepTo d) s = Meas.expect μ (N.endMean e (keepTo d)) :=
      back_hand hN e _ (keepTo d) hμ
    rw [worstPlanned_eq hC hd, ended_hand hμ, h1]
    simp only [Bool.false_eq_true, ite_false, h0, nextLaw_hand hμ]
    exact Meas.expect_congr ih
  · rw [worstPlanned_ended hC hd e (ended_iff.2 ⟨h1, h2⟩)]
    exact (back_edge (N := N) e _ (keepTo d) h1 h2).symm
  · rw [worstPlanned_eq hC hd, ended_move hs, endMean_move hN e _ hs, meanAct_keepTo (hd s hs)]
    simp only [Bool.false_eq_true, ite_false, h0, expect_nextLaw hs]
    exact mean_congr (leads_move hN hs (hd s hs)) fun _ s' h => ih s' h

end OpenHier

namespace Team

variable {H A Rb Act B Γ Θ ι κ J Ω : Type} {St : ι → Type} {T : Team H A Rb Act B Γ Θ ι St}
  [Fintype Rb] [DecidableEq Rb] [Fintype κ] [Nonempty κ]
  {C : κ → OpenHier H A (Rb → Act) ι St} {e : J → Sit ι St → ℝ} {d : Sit ι St → Rb → Act}
  {P : Prices (Sit ι St) Rb Act J}

variable (T C e d) in
/-- **How much a joint action can raise the table of a limit**, over all candidates.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `J`, `St`: the players, their actions, the robots,
  the actions of one robot, the parts of a proposal (tasks of an overseer, present goals, types of
  the principal), the names of the models, of the candidates and of the limits, the states of each
  model (implicit)
* `T`: the team
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: finitely many robots and
  candidates, equality of robots is decided, and there is a candidate
* `C`: the candidates
* `e`: what is counted at the end for each limit
* `d`: the arrangement: what each robot does in each situation
* `j`, `s`, `a`: the limit, the situation, and what the robots do

The result is a number. -/
noncomputable def worstRise (j : J) (s : Sit ι St) (a : Rb → Act) : ℝ :=
  OpenHier.worstNext C (T.hier.worstPlanned C (e j) d) s a - T.hier.worstPlanned C (e j) d s

variable (T C e d P) in
/-- **Prices that cover what each robot can do.**

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `J`, `St`: the players, their actions, the robots,
  the actions of one robot, the parts of a proposal (tasks of an overseer, present goals, types of
  the principal), the names of the models, of the candidates and of the limits, the states of each
  model (implicit)
* `T`: the team
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: finitely many robots and
  candidates, equality of robots is decided, and there is a candidate
* `C`: the candidates
* `e`: what is counted at the end for each limit
* `d`: the arrangement: what each robot does in each situation
* `P`: the prices, as rational numbers

The result is a statement with five parts. -/
structure Covers : Prop where
  /-- a robot whose wish does not pass does its part of the arrangement -/
  plan : P.plan = d
  /-- this costs nothing -/
  free : ∀ j s i, P.price j s i (d s i) = 0
  /-- no price is negative -/
  nonneg : ∀ j s i x, 0 ≤ P.price j s i x
  /-- only actions of the menu have a price -/
  known : ∀ s i x, T.hier.Moves s → P.known s i x = true → x ∈ T.menu s i
  /-- the price is at least the robot's share: the most that it can raise the table by this action,
  whatever the others do -/
  share : ∀ j s i x, T.hier.Moves s → P.known s i x = true →
    T.share d (T.worstRise C e d j) s i x ≤ P.price j s i x

/-- A joint action that the checkers can let happen raises the table by at most the sum of the
prices, for each candidate.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `J`, `St`: the players, their actions, the robots,
  the actions of one robot, the parts of a proposal (tasks of an overseer, present goals, types of
  the principal), the names of the models, of the candidates and of the limits, the states of each
  model (implicit)
* `T`, `C`, `e`, `d`, `P`, `hP`: the team, the candidates, what is counted, the arrangement, the
  prices; they cover what each robot can do
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: finitely many robots and
  candidates, equality of robots is decided, and there is a candidate
* `hT`, `hC`, `hd`: the team is well formed, the candidates fit to it, and the arrangement is on the
  menu
* `j`: the limit
* `s`, `a`, `ha`: the situation and a joint action that the checkers can let happen

The result is an inequality. -/
theorem Covers.step (hT : T.Ok) (hC : T.hier.Candidates C)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) (hP : T.Covers C e d P) (j : J)
    {s : Sit ι St} {a : Rb → Act} (ha : P.Allowed s a) :
    OpenHier.worstNext C (T.hier.worstPlanned C (e j) d) s a ≤
      T.hier.worstPlanned C (e j) d s + ∑ i, (P.price j s i (a i) : ℝ) := by
  by_cases hs : T.hier.Moves s
  · have h1 : ∀ i, a i ∈ T.menu s i ∧ T.share d (T.worstRise C e d j) s i (a i) ≤
        P.price j s i (a i) := fun i => by
      rcases ha i with h | h
      · exact ⟨hP.known s i _ hs h, hP.share j s i _ hs h⟩
      · have h2 := hd s hs
        rw [hT.menu s hs, Fintype.mem_piFinset] at h2
        rw [h, hP.plan, share_own hT hs, hP.free]
        exact ⟨h2 i, by simp⟩
    have h3 : a ∈ T.hier.base.menuAt s := by
      rw [hT.menu s hs, Fintype.mem_piFinset]
      exact fun i => (h1 i).1
    have h4 := le_sum_share (X := T.worstRise C e d j) hT hs (hd s hs)
      (sub_eq_zero.2 (OpenHier.worstPlanned_next hC hd (e j) (Or.inr rfl))) h3
    have h5 := h4.trans (Finset.sum_le_sum fun i _ => (h1 i).2)
    unfold worstRise at h5
    linarith
  · rw [OpenHier.worstPlanned_next hC hd (e j) (Or.inl hs)]
    have h1 : 0 ≤ ∑ i, (P.price j s i (a i) : ℝ) :=
      Finset.sum_nonneg fun i _ => by exact_mod_cast hP.nonneg j s i (a i)
    linarith

variable [Fintype J] {propose : Ω → (Rb → J → ℚ) → Sit ι St → Meas ℝ (Ω × (Rb → Act))}
  {world : Ω → Sit ι St → (Rb → Act) → Meas ℝ (Ω × Sit ι St)}

/-- **The promise for the table, at each moment.** The table says how likely the harm is from a
situation on if all robots keep to the arrangement from then on, for the worst candidates. On
average it is never higher than at the start by more than the sum of the allowances, whenever one
looks.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `J`, `St`: the players, their actions, the robots,
  the actions of one robot, the parts of a proposal (tasks of an overseer, present goals, types of
  the principal), the names of the models, of the candidates and of the limits, the states of each
  model (implicit)
* `Ω`: what the black box remembers, and what is hidden in the world (implicit)
* `T`, `C`, `e`, `d`, `P`, `hP`: the team, the candidates, what is counted, the arrangement, the
  prices; they cover what each robot can do
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: finitely many robots and
  candidates, equality of robots is decided, and there is a candidate
* `[Fintype J]`: finitely many limits
* `hT`, `hC`, `hd`: the team is well formed, the candidates fit to it, and the arrangement is on the
  menu
* `propose`, `hp`: the black box; its chances are probabilities
* `world`, `hw`: what follows; for each past, and for all that the black box knows, its chances are
  probabilities, and the law of the next situation is a mixture of the candidates
* `m`, `hm`: the allowance of each robot for each limit; none is negative
* `ω`, `s`: what the black box knows at the start, and the situation
* `n`, `j`: the number of turns and the limit

The result is an inequality. -/
theorem Covers.planned_le (hT : T.Ok) (hC : T.hier.Candidates C)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) (hP : T.Covers C e d P)
    (hp : ∀ ω m s, Meas.IsProb (propose ω m s))
    (hw : ∀ ω s a, P.Allowed s a → Meas.IsProb (world ω s a) ∧
      OpenHier.MixNext C s a (Meas.map Prod.snd (world ω s a)))
    {m : Rb → J → ℚ} (hm : ∀ i j, 0 ≤ m i j) (ω : Ω) (s : Sit ι St) (n : ℕ) (j : J) :
    Meas.expect ((P.guard propose world).play n (ω, m) s)
      (fun z => T.hier.worstPlanned C (e j) d z.2) ≤
        T.hier.worstPlanned C (e j) d s + ∑ i, (m i j : ℝ) := by
  refine Prices.guard_le (fun j s i => (by rw [hP.plan, hP.free])) hp
    (fun ω s a ha => (hw ω s a ha).1) (fun _ => le_rfl) (fun ω s a ha => ?_) hm ω s n
  have h1 := (hw ω s a ha).2.le_worstNext (T.hier.worstPlanned C (e j) d)
  rw [Meas.expect_map] at h1
  exact h1.trans (hP.step hT hC hd j ha)

/-- **The promise for a black box with checkers, if several models may be right.** Each harm is at
most as likely as the table says at the start, plus the sum of the robots' allowances.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `J`, `St`: the players, their actions, the robots,
  the actions of one robot, the parts of a proposal (tasks of an overseer, present goals, types of
  the principal), the names of the models, of the candidates and of the limits, the states of each
  model (implicit)
* `Ω`: what the black box remembers, and what is hidden in the world (implicit)
* `T`, `C`, `e`, `d`, `P`, `hP`: the team, the candidates, what is counted, the arrangement, the
  prices; they cover what each robot can do
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: finitely many robots and
  candidates, equality of robots is decided, and there is a candidate
* `[Fintype J]`: finitely many limits
* `hT`, `hC`, `hd`: the team is well formed, the candidates fit to it, and the arrangement is on the
  menu
* `he`: nothing negative is counted
* `propose`, `hp`: the black box; its chances are probabilities
* `world`, `hw`: what follows; for each past, and for all that the black box knows, its chances are
  probabilities, and the law of the next situation is a mixture of the candidates
* `m`, `hm`: the allowance of each robot for each limit; none is negative
* `ω`, `s`: what the black box knows at the start, and the situation
* `n`, `j`: the number of turns and the limit

The result is an inequality for the mean of what is counted in the plays that have ended by then. -/
theorem Covers.harm_le (hT : T.Ok) (hC : T.hier.Candidates C)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) (hP : T.Covers C e d P)
    (he : ∀ j s, 0 ≤ e j s) (hp : ∀ ω m s, Meas.IsProb (propose ω m s))
    (hw : ∀ ω s a, P.Allowed s a → Meas.IsProb (world ω s a) ∧
      OpenHier.MixNext C s a (Meas.map Prod.snd (world ω s a)))
    {m : Rb → J → ℚ} (hm : ∀ i j, 0 ≤ m i j) (ω : Ω) (s : Sit ι St) (n : ℕ) (j : J) :
    Meas.expect ((P.guard propose world).play n (ω, m) s)
      (fun z => if T.hier.ended z.2 then e j z.2 else 0) ≤
        T.hier.worstPlanned C (e j) d s + ∑ i, (m i j : ℝ) := by
  refine Prices.guard_le (v := T.hier.worstPlanned C (e j) d)
    (fun j s i => (by rw [hP.plan, hP.free])) hp
    (fun ω s a ha => (hw ω s a ha).1) (u := fun s => if T.hier.ended s then e j s else 0)
    (fun s => ?_) (fun ω s a ha => ?_) hm ω s n
  · cases hs : T.hier.ended s with
    | true => simpa using (OpenHier.worstPlanned_ended hC hd (e j) hs).ge
    | false => simpa using OpenHier.worstPlanned_nonneg hC hd (he j) s
  · have h1 := (hw ω s a ha).2.le_worstNext (T.hier.worstPlanned C (e j) d)
    rw [Meas.expect_map] at h1
    exact h1.trans (hP.step hT hC hd j ha)

/-- **The same if there is one model and it is right**: each harm is at most as likely as under the
arrangement, plus the sum of the robots' allowances.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the players, their actions, the robots,
  the actions of one robot, the parts of a proposal (tasks of an overseer, present goals, types of
  the principal), the names of the models and of the limits, the states of each
  model (implicit)
* `Ω`: what the black box remembers, and what is hidden in the world (implicit)
* `T`, `hT`, `hS`: the team; it is well formed, and its chances are probabilities
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype J]`: finitely many robots and limits; equality of
  robots is decided
* `d`, `hd`: the arrangement; it is on the menu
* `e`, `he`: what is counted at the end for each limit; nothing negative is counted
* `P`, `hP`: prices that cover what each robot can do
* `propose`, `hp`: the black box; its chances are probabilities
* `world`, `hw`: what follows; for each past, and for all that the black box knows, its chances are
  probabilities, and the next situation has the law that the model gives
* `m`, `hm`: the allowance of each robot for each limit; none is negative
* `ω`, `s`: what the black box knows at the start, and the situation
* `n`, `j`: the number of turns and the limit

The result is an inequality for the mean of what is counted in the plays that have ended by then. -/
theorem Covers.harm_le_one (hT : T.Ok) (hS : T.hier.Sound)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s)
    (hP : T.Covers (fun _ : Unit => T.hier) e d P)
    (he : ∀ j s, 0 ≤ e j s) (hp : ∀ ω m s, Meas.IsProb (propose ω m s))
    (hw : ∀ ω s a, P.Allowed s a → Meas.IsProb (world ω s a) ∧
      Meas.map Prod.snd (world ω s a) = T.hier.nextLaw s a)
    {m : Rb → J → ℚ} (hm : ∀ i j, 0 ≤ m i j) (ω : Ω) (s : Sit ι St) (n : ℕ) (j : J) :
    Meas.expect ((P.guard propose world).play n (ω, m) s)
      (fun z => if T.hier.ended z.2 then e j z.2 else 0) ≤
        T.hier.endMean (e j) (OpenHier.keepTo d) s + ∑ i, (m i j : ℝ) := by
  have h := hP.harm_le hT (OpenHier.Candidates.one hT.hier hS) hd he hp
    (fun ω s a ha => ⟨(hw ω s a ha).1, fun _ => 1, fun _ => zero_le_one, by simp, by
      rw [(hw ω s a ha).2]; simp⟩) hm ω s n j
  rwa [OpenHier.worstPlanned_one hT.hier hS hd] at h

/-- **The table does not exaggerate.** There is a world that always follows one of the candidates,
in which the mean of the table stays as it is at each moment if all robots keep to the arrangement.
At the end of the play the table is what is counted.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `J`, `St`: the players, their actions, the robots,
  the actions of one robot, the parts of a proposal (tasks of an overseer, present goals, types of
  the principal), the names of the models, of the candidates and of the limits, the states of each
  model (implicit)
* `T`, `C`, `e`, `d`, `P`, `hP`: the team, the candidates, what is counted, the arrangement, the
  prices; they cover what each robot can do
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: finitely many robots and
  candidates, equality of robots is decided, and there is a candidate
* `[Fintype J]`: finitely many limits
* `hC`, `hd`: the candidates fit to the team, and the arrangement is on the menu
* `j`: the limit

The result is a candidate for each situation, with an equation for each allowance, number of turns
and situation at the start. -/
theorem planned_attained (hC : T.hier.Candidates C)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) (hP : T.Covers C e d P) (j : J) :
    ∃ k : Sit ι St → κ, ∀ (m : Rb → J → ℚ) (n : ℕ) (s : Sit ι St),
      Meas.expect ((P.guard (fun (_ : Unit) _ s => Meas.pure ((), d s)) fun _ s a =>
        Meas.map (fun s' => ((), s')) ((C (k s)).nextLaw s a)).play n ((), m) s)
          (fun z => T.hier.worstPlanned C (e j) d z.2) = T.hier.worstPlanned C (e j) d s := by
  obtain ⟨k, hk⟩ := OpenHier.exists_worst_candidate hC hd (e j)
  refine ⟨k, fun m n => ?_⟩
  have h1 : ∀ s, P.checkAll s m (d s) = (d s, m) := fun s => by
    have h2 := Prices.checkAll_plan (P := P) (fun j s i => (by rw [hP.plan, hP.free])) s m
    rwa [hP.plan] at h2
  induction n with
  | zero => exact fun s => by simp [Fleet.play]
  | succ n ih =>
    intro s
    rw [Fleet.play_succ]
    simp only [Prices.guard, Meas.expect_map, Meas.expect_pure, h1] at ih ⊢
    exact (Meas.expect_congr fun s' _ => ih s').trans (hk s)

omit [Fintype J] in
open Classical in
/-- **There are such prices**, as rational numbers and as near to the shares as one likes.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `J`, `St`: the players, their actions, the robots,
  the actions of one robot, the parts of a proposal (tasks of an overseer, present goals, types of
  the principal), the names of the models, of the candidates and of the limits, the states of each
  model (implicit)
* `T`, `hT`: the team; it is well formed
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: finitely many robots and
  candidates, equality of robots is decided, and there is a candidate
* `C`, `e`: the candidates, and what is counted at the end for each limit (implicit)
* `d`: the arrangement (implicit)
* `η`, `hη`: how much more than the share a price may be at most

The result is prices with three properties: they cover what each robot can do; all actions of the
menu have a price; and no price exceeds the share by more than `η`. -/
theorem exists_covers (hT : T.Ok) {η : ℝ} (hη : 0 < η) :
    ∃ P : Prices (Sit ι St) Rb Act J, T.Covers C e d P ∧
      (∀ s i x, T.hier.Moves s → (P.known s i x = true ↔ x ∈ T.menu s i)) ∧
      ∀ j s i x, (P.price j s i x : ℝ) ≤ T.share d (T.worstRise C e d j) s i x + η := by
  have h1 : ∀ j s i x, ∃ q : ℚ, T.share d (T.worstRise C e d j) s i x < q ∧
      (q : ℝ) < T.share d (T.worstRise C e d j) s i x + η := fun j s i x =>
    exists_rat_btwn (by linarith)
  choose q hq hq' using h1
  refine ⟨⟨d, fun s i x => decide (x ∈ T.menu s i), fun j s i x => if x = d s i then 0 else
    q j s i x⟩, ⟨rfl, fun j s i => ite_eq_left rfl, fun j s i x => ?_, fun s i x _ h => by
    simpa using h, fun j s i x hs _ => ?_⟩, fun s i x _ => by simp, fun j s i x => ?_⟩
  · show 0 ≤ if x = d s i then 0 else q j s i x
    split_ifs
    · exact le_rfl
    · exact_mod_cast (share_nonneg s i x).trans (hq j s i x).le
  · show _ ≤ (((if x = d s i then 0 else q j s i x : ℚ)) : ℝ)
    split_ifs with h
    · rw [h, share_own hT hs]
      simp
    · exact (hq j s i x).le
  · show (((if x = d s i then 0 else q j s i x : ℚ)) : ℝ) ≤ _
    split_ifs with h
    · have h2 := share_nonneg (T := T) (d := d) (X := T.worstRise C e d j) s i x
      push_cast
      linarith
    · exact (hq' j s i x).le

end Team

end SafeAgents

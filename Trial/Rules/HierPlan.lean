import Trial.Rules.HierAccountDegree

/-!
# Limits that are measured from a default plan

The promises of a robot that helps within limits (`SafeAgents/Rules/HierPlay.lean`,
`Trial/Rules/HierAccount.lean`) need a condition: in every situation some action breaks no limit.
There need not be such an action, since each limit alone may ask for another one. Here the limits
are measured in another way, and the condition disappears.

Take a *default plan* `d`, which names one action for every situation, for example "do nothing". For
each number that a play adds up (`Tally`), for example the chance of harm or a discounted average,
the plan has a value in every situation (`planned`). An action is charged by how much more the play
adds up to if the robot takes it once and keeps to the plan afterwards (`excess`). So **the action
of the plan costs nothing, whatever is counted** (`excess_plan`), and it is always there.

* **`KeepsAccount.planned_le`**: a robot that keeps an account for these charges adds up to at most
  the value of the default plan plus what was in the account at the start.
* **`Thrifty.keeps_plan`**: a robot with allowances keeps all its accounts at the same time. Nothing
  is asked of the situations; only what speaks for another action than the one of the plan has to be
  bounded. A hard limit can always be kept, too (`FreePlan.exists_covered`).
* **`steady_planned_le`**: with constant strengths `b j` the numbers are at most those of the plan
  plus `k·C/b j`, for `k` choices, again without a condition on the situations.

The robot is compared with the plan, and not with the best that it could do. So the promise is as
good as the plan is. `Trial/Rules/HierPlanRule.lean` applies this to the three limits of the rule.

Baselines of this kind are used in penalties for side effects of artificial agents and in learning
under constraints; `notes/proposed-rule.md`, Section 9.9, names the papers.
-/

namespace SafeAgents

open Hierarchy Constrained Finset Responsibility

open HierProposal (meanAct)

variable {H A Ar C ι J M : Type} {St : ι → Type}

namespace OpenHier

variable (N : OpenHier H A Ar ι St)

/-! ### Numbers that a play adds up -/

/-- **A number that is collected over a play.**

* `ι`: the names of the models
* `St`: the states of each model
* `Ar`: the robot's actions

The result is a kind of number that a play can add up. -/
structure Tally (ι : Type) (St : ι → Type) (Ar : Type) where
  /-- what a move adds, given the situation, the action and the duration -/
  during : Sit ι St → Ar → ℝ → ℝ
  /-- the factor by which all that comes later counts less after a duration -/
  fade : ℝ → ℝ
  /-- what the end of the play adds -/
  atEnd : Sit ι St → ℝ

/-- The mean, over one move, of a number that reads the duration and the situation after it.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models
* `g`: the numbers whose means are taken; they read the duration and the situation after the move
* `s`: the situation
* `a`: an action of the menu

The result is a mean. -/
noncomputable def moveMean (g : ℝ → Sit ι St → ℝ) (s : Sit ι St) (a : Ar) : ℝ :=
  mean (fun i x => (N.base.model i).moveLawOf x a) g s

/-- **What a play adds up to on average**, for a robot whose behaviour reads a memory.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the hierarchy of models
* `c`: the number that is collected over the play
* `up`: how the memory changes after a choice, given the situation and the action
* `q`: the behaviour of the robot, for each content of the memory

The result is the mean, for each situation and each content of the memory at the start. -/
noncomputable def total (c : Tally ι St Ar) (up : M → Sit ι St → Ar → M)
    (q : M → Sit ι St → Ar → ℝ) : Sit ι St → M → ℝ :=
  rankFix N.base.rank (fun s v m => match N.base.hand s with
    | some μ => Meas.expect μ fun s' => if N.base.rank s' < N.base.rank s then v s' m else 0
    | none => if N.base.atEdge s then c.atEnd s else meanAct (N.base.menuAt s) (q m s) fun a =>
        N.moveMean (fun D s' => c.during s a D + c.fade D *
          if N.base.rank s' < N.base.rank s then v s' (up m s a) else 0) s a)
    fun _ _ => 0

variable {N} {c : Tally ι St Ar} {up : M → Sit ι St → Ar → M} {q : M → Sit ι St → Ar → ℝ}

/-- The recursion of the number that is collected.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`, `c`, `up`, `q`: as in `total`
* `s`: the situation
* `m`: the content of the memory

The result is an equation. -/
theorem total_eq (s : Sit ι St) (m : M) :
    N.total c up q s m = match N.base.hand s with
      | some μ => Meas.expect μ fun s' =>
          if N.base.rank s' < N.base.rank s then N.total c up q s' m else 0
      | none => if N.base.atEdge s then c.atEnd s else meanAct (N.base.menuAt s) (q m s) fun a =>
          N.moveMean (fun D s' => c.during s a D + c.fade D *
            if N.base.rank s' < N.base.rank s then N.total c up q s' (up m s a) else 0) s a := by
  refine congrFun (rankFix_eq (fun s v v' h => funext fun m => ?_) _ s) m
  have h1 : ∀ m', (fun s' => if N.base.rank s' < N.base.rank s then v s' m' else 0) =
      fun s' => if N.base.rank s' < N.base.rank s then v' s' m' else 0 :=
    fun m' => funext fun s' => by
    split_ifs with hs'
    · rw [h s' hs']
    · rfl
  have h2 : ∀ m' s', (if N.base.rank s' < N.base.rank s then v s' m' else 0) =
      if N.base.rank s' < N.base.rank s then v' s' m' else 0 := fun m' s' => congrFun (h1 m') s'
  simp only [h2]

/-- At the end of the play its value there is added.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`, `c`, `up`, `q`: as in `total`
* `s`: the situation (implicit)
* `hs`: no model hands over there
* `he`: the play ends there
* `m`: the content of the memory

The result is an equation. -/
theorem total_edge {s : Sit ι St} (hs : N.base.hand s = none) (he : N.base.atEdge s = true)
    (m : M) : N.total c up q s m = c.atEnd s := by
  rw [total_eq, hs]
  simp only [he, ite_true]

/-- A hand-over between models adds nothing.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`, `c`, `up`, `q`: as in `total`
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `s`: the situation (implicit)
* `μ`, `hμ`: a hand-over between models, and its law
* `m`: the content of the memory

The result is an equation. -/
theorem total_hand (hN : N.Ok) {s : Sit ι St} {μ : Meas ℝ (Sit ι St)}
    (hμ : N.base.hand s = some μ) (m : M) :
    N.total c up q s m = Meas.expect μ fun s' => N.total c up q s' m := by
  rw [total_eq, hμ]
  exact Meas.expect_congr fun s' hs' => ite_eq_left (hN.hand s μ hμ s' hs')

/-- What the play adds up to where the robot acts: the mean over its action and the move.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`, `c`, `up`, `q`: as in `total`
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `s`: the situation (implicit)
* `hs`: the robot chooses there
* `m`: the content of the memory

The result is an equation. -/
theorem total_move (hN : N.Ok) {s : Sit ι St} (hs : N.Moves s) (m : M) :
    N.total c up q s m = meanAct (N.base.menuAt s) (q m s) fun a =>
      N.moveMean (fun D s' => c.during s a D + c.fade D * N.total c up q s' (up m s a)) s a := by
  rw [total_eq, hs.1]
  simp only [hs.2, Bool.false_eq_true, ite_false]
  exact Finset.sum_congr rfl fun a ha => congrArg (q m s a * ·)
    (mean_congr (leads_move hN hs ha) fun _ s' h => by rw [ite_eq_left h])

/-- Two numbers whose difference is bounded at every possible result of a move.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `hS`: the signs of the metric, and all chances are probabilities
* `s`: the situation (implicit)
* `hs`: the robot chooses there
* `a`, `ha`: an action of the menu
* `g`, `g'`: the numbers whose means are taken; they read the duration and the situation after the
  move (implicit)
* `k`, `h`: a bound on their difference at every possible result of the move

The result is a bound on the mean over one move. -/
theorem moveMean_le (hS : N.Sound) {s : Sit ι St} (hs : N.Moves s) {a : Ar}
    (ha : a ∈ N.base.menuAt s) {g g' : ℝ → Sit ι St → ℝ} {k : ℝ} (h : ∀ ix up', s = ix :: up' →
      ∀ m ∈ ((N.base.model ix.1).moveLawOf ix.2 a).support, 0 ≤ m.1 →
        g m.1 ((⟨ix.1, m.2⟩ : Σ i, St i) :: up') ≤ g' m.1 ((⟨ix.1, m.2⟩ : Σ i, St i) :: up') + k) :
    N.moveMean g s a ≤ N.moveMean g' s a + k :=
  match s, hs, ha, h with
  | [], hs, _, _ => absurd hs.2 (by simp [atEdge])
  | ix :: up', hs, ha, h => by
    have hp := hS.move ix.1 ix.2 hs.2 a ha
    have h1 := Meas.expect_mono hp.1 (f := fun m : ℝ × St ix.1 =>
      g m.1 ((⟨ix.1, m.2⟩ : Σ i, St i) :: up')) (g := fun m : ℝ × St ix.1 =>
        g' m.1 ((⟨ix.1, m.2⟩ : Σ i, St i) :: up') + k) fun m hm =>
          h ix up' rfl m hm (hS.dur ix.1 ix.2 hs.2 a ha m hm)
    rw [Meas.expect_add_fun, compound_expect_const, hp.2, mul_one] at h1
    exact h1

/-- **What a behaviour with an account collects**: at most the reference `f` plus what is left in
the account.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `c`: the number that is collected over the play (implicit)
* `up`: how the memory changes after a choice, given the situation and the action (implicit)
* `q`: the behaviour of the robot, for each content of the memory (implicit)
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: the signs of the metric, and all chances are probabilities
* `hc`: what comes later counts at most fully
* `I`: which contents of the memory are admissible, for example accounts that are not empty
  (implicit)
* `y`: what an action costs, for a content of the memory and a situation (implicit)
* `left`: what is left in the account, for each content of the memory (implicit)
* `h`: the account is kept
* `f`: the reference: a number of the situations with which the play is compared (implicit)
* `h0`: at the end of the play the reference is not exceeded
* `h1`: at a hand-over the reference does not rise on average
* `h2`: what one move adds, together with the reference afterwards, is at most the reference before
  plus what the action costs
* `s`: the situation
* `m`: the content of the memory

The result is a bound for each admissible memory at the start. -/
theorem KeepsAccount.total_le (hN : N.Ok) (hS : N.Sound)
    (hc : ∀ D, 0 ≤ D → 0 ≤ c.fade D ∧ c.fade D ≤ 1) {I : M → Prop} {y : M → Sit ι St → Ar → ℝ}
    {left : M → ℝ} (h : N.KeepsAccount up q I y left) {f : Sit ι St → ℝ}
    (h0 : ∀ s, N.base.hand s = none → N.base.atEdge s = true → c.atEnd s ≤ f s)
    (h1 : ∀ s μ, N.base.hand s = some μ → Meas.expect μ f ≤ f s)
    (h2 : ∀ s m, I m → N.Moves s → ∀ a ∈ N.base.menuAt s,
      N.moveMean (fun D s' => c.during s a D + c.fade D * f s') s a ≤ f s + y m s a)
    (s : Sit ι St) : ∀ m, I m → N.total c up q s m ≤ f s + left m := by
  refine hier_induction hN (T := fun s => ∀ m, I m → N.total c up q s m ≤ f s + left m)
    (fun s μ hμ ih m hm => ?_) (fun s hs he m hm => ?_) (fun s hs ih m hm => ?_) s
  · rw [total_hand hN hμ m]
    refine (Meas.expect_mono (hS.handed s μ hμ).1 fun s' hs' => ih s' hs' m hm).trans ?_
    rw [Meas.expect_add_fun, compound_expect_const, (hS.handed s μ hμ).2, mul_one]
    linarith [h1 s μ hμ]
  · rw [total_edge hs he m]
    linarith [h0 s hs he, h.nonneg m hm]
  · have hq := h.laws m s hm hs
    have h3 : N.total c up q s m ≤ meanAct (N.base.menuAt s) (q m s)
        fun a => 1 * (y m s a + left (up m s a)) + 1 * f s := by
      rw [total_move hN hs m]
      refine Finset.sum_le_sum fun a ha => ?_
      by_cases h4 : q m s a = 0
      · rw [h4, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ?_ (hq.1 a)
        have hm' := h.stays m s hm hs a ha h4
        have h5 := moveMean_le hS hs ha (k := left (up m s a))
          (g := fun D s' => c.during s a D + c.fade D * N.total c up q s' (up m s a))
          (g' := fun D s' => c.during s a D + c.fade D * f s') fun ix up' e m' hr hD => by
            subst e
            have h6 := mul_le_mul_of_nonneg_left (ih _ (hN.act ix.1 ix.2 up' hs.1 hs.2 a ha m' hr) _
              hm') (hc _ hD).1
            have h7 := mul_le_mul_of_nonneg_right (hc _ hD).2 (h.nonneg _ hm')
            linarith
        linarith [h2 s m hm hs a ha]
    rw [meanAct_lin, meanAct_const hq, one_mul, one_mul] at h3
    linarith [h.pays m s hm hs]

/-! ### The default plan -/

variable (N) in
/-- **What the play adds up to if the robot keeps to its default plan** `d`, which names one action
for every situation.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models
* `c`: the number that is collected over the play
* `d`: the default plan: one action for every situation

The result is a number for each situation. -/
noncomputable def planned (c : Tally ι St Ar) (d : Sit ι St → Ar) : Sit ι St → ℝ :=
  rankFix N.base.rank (fun s v => match N.base.hand s with
    | some μ => Meas.expect μ fun s' => if N.base.rank s' < N.base.rank s then v s' else 0
    | none => if N.base.atEdge s then c.atEnd s else
        N.moveMean (fun D s' => c.during s (d s) D + c.fade D *
          if N.base.rank s' < N.base.rank s then v s' else 0) s (d s))
    fun _ => 0

variable {d : Sit ι St → Ar}

/-- The recursion of the value of the default plan.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `c`: the number that is collected over the play (implicit)
* `d`: the default plan: one action for every situation (implicit)
* `s`: the situation

The result is an equation. -/
theorem planned_eq (s : Sit ι St) :
    N.planned c d s = match N.base.hand s with
      | some μ => Meas.expect μ fun s' =>
          if N.base.rank s' < N.base.rank s then N.planned c d s' else 0
      | none => if N.base.atEdge s then c.atEnd s else
          N.moveMean (fun D s' => c.during s (d s) D + c.fade D *
            if N.base.rank s' < N.base.rank s then N.planned c d s' else 0) s (d s) := by
  refine rankFix_eq (fun s v v' h => ?_) _ s
  have h1 : ∀ s', (if N.base.rank s' < N.base.rank s then v s' else 0) =
      if N.base.rank s' < N.base.rank s then v' s' else 0 := fun s' => by
    split_ifs with hs'
    · rw [h s' hs']
    · rfl
  simp only [h1]

/-- The value of the default plan at the end of the play.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `c`, `d`, `s`: as in `planned_eq`
* `hs`: no model hands over there
* `he`: the play ends there

The result is an equation. -/
theorem planned_edge {s : Sit ι St} (hs : N.base.hand s = none) (he : N.base.atEdge s = true) :
    N.planned c d s = c.atEnd s := by
  rw [planned_eq, hs]
  simp only [he, ite_true]

/-- The value of the default plan at a hand-over between models.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `c`, `hN`, `s`: as in `total_le`
* `d`: the default plan: one action for every situation (implicit)
* `μ`, `hμ`: a hand-over between models, and its law

The result is an equation. -/
theorem planned_hand (hN : N.Ok) {s : Sit ι St} {μ : Meas ℝ (Sit ι St)}
    (hμ : N.base.hand s = some μ) : N.planned c d s = Meas.expect μ (N.planned c d) := by
  rw [planned_eq, hμ]
  exact Meas.expect_congr fun s' hs' => ite_eq_left (hN.hand s μ hμ s' hs')

/-- The value of the default plan where the robot acts.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `c`, `hN`, `s`: as in `total_le`
* `d`: the default plan: one action for every situation (implicit)
* `hs`: the robot chooses there
* `hd`: the action of the plan is on the menu

The result is an equation. -/
theorem planned_move (hN : N.Ok) {s : Sit ι St} (hs : N.Moves s) (hd : d s ∈ N.base.menuAt s) :
    N.planned c d s = N.moveMean (fun D s' => c.during s (d s) D + c.fade D * N.planned c d s') s
      (d s) := by
  rw [planned_eq, hs.1]
  simp only [hs.2, Bool.false_eq_true, ite_false]
  exact mean_congr (leads_move hN hs hd) fun _ s' h => by rw [ite_eq_left h]

variable (N) in
/-- **What an action costs compared with the default plan**: how much more the play adds up to if
the robot takes this action once and keeps to the plan afterwards.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models
* `c`: the number that is collected over the play
* `d`: the default plan: one action for every situation
* `s`: the situation
* `a`: an action of the menu

The result is a number, at least 0. -/
noncomputable def excess (c : Tally ι St Ar) (d : Sit ι St → Ar) (s : Sit ι St) (a : Ar) : ℝ :=
  max 0 (N.moveMean (fun D s' => c.during s a D + c.fade D * N.planned c d s') s a -
    N.planned c d s)

/-- **The action of the plan costs nothing**, whatever is counted.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `c`, `hN`, `s`: as in `total_le`
* `d`: the default plan: one action for every situation (implicit)
* `hs`: the robot chooses there
* `hd`: the action of the plan is on the menu

The result is an equation. -/
theorem excess_plan (hN : N.Ok) {s : Sit ι St} (hs : N.Moves s) (hd : d s ∈ N.base.menuAt s) :
    N.excess c d s (d s) = 0 := by
  rw [excess, ← planned_move hN hs hd, sub_self, max_self]

/-- No action has a negative cost.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `c`, `d`, `s`, `a`: as in `excess`

The result is an inequality. -/
theorem excess_nonneg (s : Sit ι St) (a : Ar) : 0 ≤ N.excess c d s a := le_max_left _ _

/-- One step, compared with the default plan.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `c`, `d`, `s`, `a`: as in `excess`

The result is a bound on the mean over one move. -/
theorem step_le_excess (s : Sit ι St) (a : Ar) :
    N.moveMean (fun D s' => c.during s a D + c.fade D * N.planned c d s') s a ≤
      N.planned c d s + N.excess c d s a := by
  have h1 := le_max_right 0 (N.moveMean (fun D s' => c.during s a D +
    c.fade D * N.planned c d s') s a - N.planned c d s)
  have h2 : N.excess c d s a = max 0 _ := rfl
  linarith

/-- **What an account for the excess over the plan promises.**

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `c`: the number that is collected over the play (implicit)
* `up`: how the memory changes after a choice, given the situation and the action (implicit)
* `q`: the behaviour of the robot, for each content of the memory (implicit)
* `d`: the default plan: one action for every situation (implicit)
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: the signs of the metric, and all chances are probabilities
* `hc`: what comes later counts at most fully
* `I`: which contents of the memory are admissible, for example accounts that are not empty
  (implicit)
* `left`: what is left in the account, for each content of the memory (implicit)
* `h`: the account is kept, for what an action costs compared with the default plan
* `s`: the situation
* `m`: the content of the memory
* `hm`: the memory is admissible at the start

The result is a bound that does not contain the number of choices. -/
theorem KeepsAccount.planned_le (hN : N.Ok) (hS : N.Sound)
    (hc : ∀ D, 0 ≤ D → 0 ≤ c.fade D ∧ c.fade D ≤ 1) {I : M → Prop} {left : M → ℝ}
    (h : N.KeepsAccount up q I (fun _ => N.excess c d) left) (s : Sit ι St) (m : M) (hm : I m) :
    N.total c up q s m ≤ N.planned c d s + left m :=
  h.total_le hN hS hc (fun _ hs he => (planned_edge hs he).ge)
    (fun _ _ hμ => (planned_hand hN hμ).ge) (fun s _ _ _ a _ => step_le_excess s a) s m hm

/-! ### The promises, without any condition on the situations -/

variable (N) in
/-- **The default plan is free**: every charge is at least 0, and 0 for the action of the plan.

* `H`, `A`, `Ar`, `ι`, `J`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the limits, the states of each model (implicit)
* `N`: the hierarchy of models
* `d`: the default plan: one action for every situation
* `y`: what an action costs, for each limit

The result is a condition on the charges. -/
def FreePlan (d : Sit ι St → Ar) (y : J → Sit ι St → Ar → ℝ) : Prop :=
  ∀ j s, N.Moves s → (∀ a ∈ N.base.menuAt s, 0 ≤ y j s a) ∧ y j s (d s) = 0

/-- The excess over the plan is such a charge, for any numbers that are collected.

* `H`, `A`, `Ar`, `ι`, `J`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the limits, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `d`: the default plan: one action for every situation (implicit)
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hd`: the action of the plan is on the menu
* `c`: the numbers that are collected, one for each limit

The result is that these charges are free for the plan. -/
theorem freePlan_excess (hN : N.Ok) (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s)
    (c : J → Tally ι St Ar) : N.FreePlan d fun j => N.excess (c j) d :=
  fun _ s hs => ⟨fun _ _ => excess_nonneg _ _, excess_plan hN hs (hd s hs)⟩

open Classical in
/-- **With a free plan a hard limit can always be kept**, too: some behaviour never takes an action
that costs more than what is left in one of the accounts, and it chooses softly among the others, by
any scores.

* `H`, `A`, `Ar`, `ι`, `J`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the limits, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `d`: the default plan: one action for every situation (implicit)
* `y`: what an action costs, for each limit (implicit)
* `h`: the action of the plan costs nothing
* `hd`: the action of the plan is on the menu
* `σ`: the scores, for each content of the accounts, the situation and the action

The result is the existence of such a behaviour. -/
theorem FreePlan.exists_covered {y : J → Sit ι St → Ar → ℝ} (h : N.FreePlan d y)
    (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s) (σ : (J → ℝ) → Sit ι St → Ar → ℝ) :
    ∃ q, N.Covered y q ∧ ∀ m s, (∀ j, 0 ≤ m j) → N.Moves s → ∀ a ∈ N.base.menuAt s,
      (∀ j, y j s a ≤ m j) → q m s a = Real.exp (σ m s a) /
        ∑ c ∈ (N.base.menuAt s).filter (fun c => ∀ j, y j s c ≤ m j), Real.exp (σ m s c) :=
  OpenHier.exists_covered (fun s hs => ⟨d s, hd s hs, fun j => (h j s hs).2.le⟩) σ

/-- **With a free plan a robot with allowances keeps every account.** Nothing is asked of the
situations, except that the wish for another action than the one of the plan is at most `U`.

* `H`, `A`, `Ar`, `ι`, `J`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the limits, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `d`: the default plan: one action for every situation (implicit)
* `[Fintype J]`: finitely many limits
* `hd`: the action of the plan is on the menu
* `y`, `hy`: what an action costs, for each limit; the action of the plan costs nothing
* `w`: what speaks for an action apart from the limits; it may depend on the accounts (implicit)
* `K`: the constant from which the strength of each limit is made (implicit)
* `q`: the behaviour, for each content of the accounts (implicit)
* `h`: the robot chooses softly, with the strengths `K j` divided by what is left
* `U`, `hU`: what another action can be worth more, at least 0
* `hw`: no action is worth more than `U` above the one of the default plan
* `n`, `hn`: a bound on the number of actions
* `hK`: each constant is greater than what one choice can cost, `C`
* `j`: one of the limits

The result is that the account of each limit is kept. -/
theorem Thrifty.keeps_plan [Fintype J] (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s)
    {y : J → Sit ι St → Ar → ℝ} (hy : N.FreePlan d y) {w : (J → ℝ) → Sit ι St → Ar → ℝ}
    {K : J → ℝ} {q : (J → ℝ) → Sit ι St → Ar → ℝ} (h : N.Thrifty w (fun j _ => y j) K q) {U : ℝ}
    (hU : 0 ≤ U) (hw : ∀ m s, (∀ j, 0 < m j) → N.Moves s → ∀ a ∈ N.base.menuAt s,
      w m s a - w m s (d s) ≤ U) {n : ℕ} (hn : ∀ s, N.Moves s → (N.base.menuAt s).card ≤ n)
    (hK : ∀ j, U + Real.log n < K j) (j : J) :
    N.KeepsAccount (N.pay (fun j _ => y j) q) q (fun m => ∀ j, 0 < m j) (fun _ => y j)
      fun m => m j :=
  h.keeps hU hK (fun m s hm hs => ⟨fun j => (hy j s hs).1, hn s hs, d s, hd s hs,
    fun j => (hy j s hs).2, hw m s hm hs⟩) j

/-- **The same with constant strengths**: then the promise grows with the number `k` of choices, but
it needs no condition on the situations either.

* `H`, `A`, `Ar`, `ι`, `J`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the limits, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `d`: the default plan: one action for every situation (implicit)
* `[Fintype J]`: finitely many limits
* `c`: the numbers that are collected, one for each limit (implicit)
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: the signs of the metric, and all chances are probabilities
* `hc`: what comes later counts at most fully
* `hd`: the action of the plan is on the menu
* `w`: what speaks for an action apart from the limits (implicit)
* `b`, `hb`: the strength of each limit, a positive number
* `p`, `h`: the behaviour: a soft choice with these strengths
* `U`, `hU`: what another action can be worth more, at least 0
* `hw`: no action is worth more than `U` above the one of the default plan
* `n`, `h1`, `hn`: a bound on the number of actions, at least 1
* `k`, `hk`: a bound on the number of choices to come
* `j`: one of the limits
* `s`: the situation

The result is a bound that grows with the number of choices to come. -/
theorem steady_planned_le [Fintype J] {c : J → Tally ι St Ar} (hN : N.Ok) (hS : N.Sound)
    (hc : ∀ j D, 0 ≤ D → 0 ≤ (c j).fade D ∧ (c j).fade D ≤ 1)
    (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s) {w : Sit ι St → Ar → ℝ} {b : J → ℝ}
    (hb : ∀ j, 0 < b j) {p : Sit ι St → Ar → ℝ} (h : ∀ s, N.Moves s →
      p s ∈ lawsOn (N.base.menuAt s).toList ∧ ∀ a ∈ N.base.menuAt s,
        p s a = Real.exp (w s a - ∑ j, b j * N.excess (c j) d s a) /
          ∑ x ∈ N.base.menuAt s, Real.exp (w s x - ∑ j, b j * N.excess (c j) d s x)) {U : ℝ}
    (hU : 0 ≤ U) (hw : ∀ s, N.Moves s → ∀ a ∈ N.base.menuAt s, w s a - w s (d s) ≤ U) {n : ℕ}
    (h1 : 1 ≤ n) (hn : ∀ s, N.Moves s → (N.base.menuAt s).card ≤ n) {k : Sit ι St → ℕ}
    (hk : N.Choices k) (j : J) (s : Sit ι St) :
    N.total (c j) (fun _ _ _ => ()) (fun _ => p) s () ≤
      N.planned (c j) d s + k s * ((U + Real.log n) / b j) := by
  classical
  have hC : 0 ≤ (U + Real.log n) / b j :=
    div_nonneg (add_nonneg hU (Real.log_nonneg (by exact_mod_cast h1))) (hb j).le
  have h2 : N.KeepsAccount (fun _ _ _ => ()) (fun _ : Unit => p) (fun _ => True)
      (fun _ s a => N.excess (c j) d s a - (U + Real.log n) / b j) fun _ => 0 :=
    { laws := fun _ s _ hs => (h s hs).1
      stays := fun _ _ _ _ _ _ _ => trivial
      nonneg := fun _ _ => le_rfl
      pays := fun _ s _ hs => by
        have e : ∀ x, w s x - ∑ j', b j' * N.excess (c j') d s x =
            w s x - ∑ j' ∈ univ.erase j, b j' * N.excess (c j') d s x -
              b j * N.excess (c j) d s x := fun x => by
          rw [← Finset.add_sum_erase univ (fun j' => b j' * N.excess (c j') d s x) (mem_univ j)]
          ring
        have h3 := soft_charge_le (w := fun x => w s x -
          ∑ j' ∈ univ.erase j, b j' * N.excess (c j') d s x) (h s hs).1 (hb j) (fun x hx => by
            rw [(h s hs).2 x hx, e x]
            exact congrArg _ (sum_congr rfl fun y _ => by rw [e y])) (hd s hs)
              (excess_plan hN hs (hd s hs)) (U := U) (fun x hx => by
                have h4 : 0 ≤ ∑ j' ∈ univ.erase j, b j' * N.excess (c j') d s x :=
                  sum_nonneg fun j' _ => mul_nonneg (hb j').le (excess_nonneg _ _)
                have h5 : ∑ j' ∈ univ.erase j, b j' * N.excess (c j') d s (d s) = 0 :=
                  sum_eq_zero fun j' _ => by rw [excess_plan hN hs (hd s hs), mul_zero]
                simp only [h5]
                linarith [hw s hs x hx]) (hn s hs)
        have h6 := meanAct_lin (N.base.menuAt s) (p s) (N.excess (c j) d s) (fun _ => 1) 1
          (-((U + Real.log n) / b j))
        rw [meanAct_const (h s hs).1] at h6
        refine (le_of_eq ((congrArg _ (funext fun a => ?_)).trans h6)).trans ?_
        · show N.excess (c j) d s a - (U + Real.log n) / b j + 0 = _
          ring
        · have h7 : meanAct (N.base.menuAt s) (p s) (N.excess (c j) d s) ≤
            (U + Real.log n) / b j := h3
          linarith }
  have h8 := h2.total_le (c := c j) hN hS (hc j)
    (f := fun s => N.planned (c j) d s + k s * ((U + Real.log n) / b j))
    (fun s hs he => by
      rw [planned_edge hs he]
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (k s)) hC])
    (fun s μ hμ => by
      refine (Meas.expect_mono (hS.handed s μ hμ).1 (g := fun s' => N.planned (c j) d s' +
        k s * ((U + Real.log n) / b j)) fun s' hs' => ?_).trans ?_
      · have h9 : (k s' : ℝ) ≤ k s := by exact_mod_cast hk.hand s μ hμ s' hs'
        have h10 := mul_le_mul_of_nonneg_right h9 hC
        linarith
      · rw [Meas.expect_add_fun, compound_expect_const, (hS.handed s μ hμ).2, mul_one,
          planned_hand hN hμ])
    (fun s _ _ hs a ha => by
      have h9 := moveMean_le hS hs ha (k := (k s - 1) * ((U + Real.log n) / b j))
        (g := fun D s' => (c j).during s a D + (c j).fade D *
          (N.planned (c j) d s' + k s' * ((U + Real.log n) / b j)))
        (g' := fun D s' => (c j).during s a D + (c j).fade D * N.planned (c j) d s')
          fun ix up' e' m hm hD => by
            subst e'
            have h10 : (k ((⟨ix.1, m.2⟩ : Σ i, St i) :: up') : ℝ) + 1 ≤ k (ix :: up') := by
              exact_mod_cast hk.move ix up' hs a ha m hm
            have h11 := mul_le_mul_of_nonneg_right (sub_le_sub_right h10 1) hC
            have h12 := mul_le_mul_of_nonneg_right (hc j _ hD).2 (mul_nonneg
              (Nat.cast_nonneg (α := ℝ) (k ((⟨ix.1, m.2⟩ : Σ i, St i) :: up'))) hC)
            linarith
      linarith [step_le_excess (N := N) (c := c j) (d := d) s a]) s () trivial
  simpa using h8

end OpenHier

end SafeAgents

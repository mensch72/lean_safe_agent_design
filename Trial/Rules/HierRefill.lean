import Trial.Rules.HierPlanRule

/-!
# Accounts that are filled up while time passes

A robot that keeps an account for each limit (`Trial/Rules/HierAccount.lean`) has one allowance for
its whole life.  When most of it is used up, the robot hardly dares anything any more.  A designer
may prefer an allowance per unit of time: at most one broken vase in ten years.  Then something is
paid into each account while time passes.  This file proves what is promised then.

* **`KeepsAccount.fill`**: an account that is kept for the costs `y` and into which at most `g` is
  paid in addition is kept for the costs `y − g`.  So it may also have an upper limit, and several
  robots may give each other parts of their allowances.
* **`KeepsAccount.total_le_filled`**: the promise then contains, besides the allowance at the start,
  a number `G s` that bounds what can still be paid in.
* **For an outcome** an allowance `ρ` per unit of time gives `ρ` times the longest mean time that is
  left (`restTime`, `le_restTime`).
* **For numbers that are added up with a discount rate `ω`**, such as long-term power and the
  overseer's number, it gives at most `ρ/ω`, however long the play is (`fade_add_stay`): a later
  loss counts less.  Here the time that is paid for is the discounted one, `(1 − e^(−ω t))/ω`, which
  is nearly `t` for a short step.
* **`HierProposal.HelpsBesides.promise_filled`**: the three promises together, for a robot with a
  default plan: compared with the plan, long-term power, control and the chance of the outcome get
  worse by at most the allowance at the start plus these numbers, for any number of choices.

The promises hold from every moment on, with what is in the account then.  So a robot that has saved
much may use it all at once; an upper limit of the account prevents this.
-/

namespace SafeAgents

open Hierarchy Constrained Finset

open HierProposal (meanAct)

open Responsibility (lmax le_lmax)

variable {H A Ar ι J M : Type} {St : ι → Type}

namespace OpenHier

variable {N : OpenHier H A Ar ι St} {up up' : M → Sit ι St → Ar → M} {q : M → Sit ι St → Ar → ℝ}
  {c : Tally ι St Ar} {d : Sit ι St → Ar}

/-! ### Something is paid in -/

/-- **An account into which something is paid**: if it is kept for the costs `y`, and at most `g` is
paid in at each choice, it is kept for the costs `y − g`.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `up`, `up'`: how the memory changes after a choice, without and with what is paid in (implicit)
* `q`: the behaviour of the robot, for each content of the memory (implicit)
* `I`: which contents of the memory are admissible, for example accounts that are not empty
  (implicit)
* `y`: what an action costs, for a content of the memory and a situation (implicit)
* `g`, `h1`: what is paid in at most, for a content of the memory, a situation and an action
* `left`: what is left in the account, for each content of the memory (implicit)
* `h`: the account is kept without what is paid in
* `h2`: the memory stays admissible

The result is that the account is kept for the costs minus what is paid in. -/
theorem KeepsAccount.fill {I : M → Prop} {y g : M → Sit ι St → Ar → ℝ} {left : M → ℝ}
    (h : N.KeepsAccount up q I y left) (h1 : ∀ m s, I m → N.Moves s → ∀ a ∈ N.base.menuAt s,
      left (up' m s a) ≤ left (up m s a) + g m s a)
    (h2 : ∀ m s, I m → N.Moves s → ∀ a ∈ N.base.menuAt s, q m s a ≠ 0 → I (up' m s a)) :
    N.KeepsAccount up' q I (fun m s a => y m s a - g m s a) left where
  laws := h.laws
  stays := h2
  nonneg := h.nonneg
  pays m s hm hs := (Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
    (by linarith [h1 m s hm hs a ha]) ((h.laws m s hm hs).1 a)).trans (h.pays m s hm hs)

variable (N) in
/-- The mean over a move of a sum is the sum of the means.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models
* `g`, `g'`: the two numbers; they read the duration and the situation after the move
* `s`: the situation
* `a`: an action of the menu

The result is an equation. -/
theorem moveMean_add (g g' : ℝ → Sit ι St → ℝ) (s : Sit ι St) (a : Ar) :
    N.moveMean (fun D s' => g D s' + g' D s') s a = N.moveMean g s a + N.moveMean g' s a :=
  match s with
  | [] => (add_zero 0).symm
  | _ :: _ => Meas.expect_add_fun _ _ _

variable (N) in
/-- A factor can be taken out of a mean over a move.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `g`, `s`, `a`: as in `moveMean_add`
* `k`: the factor

The result is an equation. -/
theorem moveMean_mul (k : ℝ) (g : ℝ → Sit ι St → ℝ) (s : Sit ι St) (a : Ar) :
    N.moveMean (fun D s' => k * g D s') s a = k * N.moveMean g s a :=
  match s with
  | [] => (mul_zero k).symm
  | _ :: _ => Meas.expect_smul_fun _ k _

/-- The mean over a move of a number that depends on nothing is this number.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `hS`: the signs of the metric, and all chances are probabilities
* `s`: the situation (implicit)
* `hs`: the robot chooses there
* `a`, `ha`: an action of the menu
* `k`: the number

The result is an equation. -/
theorem moveMean_const (hS : N.Sound) {s : Sit ι St} (hs : N.Moves s) {a : Ar}
    (ha : a ∈ N.base.menuAt s) (k : ℝ) : N.moveMean (fun _ _ => k) s a = k :=
  match s, hs, ha with
  | [], hs, _ => absurd hs.2 (by simp [atEdge])
  | ix :: _, hs, ha => by
    refine (compound_expect_const _ k).trans ?_
    rw [(hS.move ix.1 ix.2 hs.2 a ha).2, mul_one]

/-- **The promise of an account into which something is paid.** Let `G s` bound what can still be
paid in from the situation `s` on, seen from there: over a move, its mean after the move, faded,
plus what is paid in is at most `G s`. Then what the play adds up to is on average at most
`f s + G s` plus what is in the account.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `up`: how the memory changes after a choice, given the situation and the action (implicit)
* `q`: the behaviour of the robot, for each content of the memory (implicit)
* `c`: the number that is collected over the play (implicit)
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: the signs of the metric, and all chances are probabilities
* `hc`: what comes later counts at most fully
* `I`: which contents of the memory are admissible, for example accounts that are not empty
  (implicit)
* `y`: what an action costs, for a content of the memory and a situation (implicit)
* `g`: what is paid in at most, for a content of the memory, a situation and an action (implicit)
* `left`: what is left in the account, for each content of the memory (implicit)
* `h`: the account is kept for the costs minus what is paid in
* `G`, `g0`, `g1`, `g2`: a bound on what can still be paid in, for each situation: not negative at
  the end, on average not greater after a hand-over, and before a move at least what is paid in plus
  the faded mean of the bound after it
* `f`, `h0`, `h1`, `h2`: the reference: a number of the situations with which the play is compared;
  at the end it is not exceeded, at a hand-over it does not rise on average, and what one move adds,
  together with the reference afterwards, is at most the reference before plus what the action costs
* `s`: the situation
* `m`, `hm`: the memory at the start; it is admissible

The result is a bound that does not contain the number of choices. -/
theorem KeepsAccount.total_le_filled (hN : N.Ok) (hS : N.Sound)
    (hc : ∀ D, 0 ≤ D → 0 ≤ c.fade D ∧ c.fade D ≤ 1) {I : M → Prop} {y g : M → Sit ι St → Ar → ℝ}
    {left : M → ℝ} (h : N.KeepsAccount up q I (fun m s a => y m s a - g m s a) left)
    {G : Sit ι St → ℝ} (g0 : ∀ s, N.base.hand s = none → N.base.atEdge s = true → 0 ≤ G s)
    (g1 : ∀ s μ, N.base.hand s = some μ → Meas.expect μ G ≤ G s)
    (g2 : ∀ s m, I m → N.Moves s → ∀ a ∈ N.base.menuAt s,
      N.moveMean (fun D s' => c.fade D * G s') s a + g m s a ≤ G s) {f : Sit ι St → ℝ}
    (h0 : ∀ s, N.base.hand s = none → N.base.atEdge s = true → c.atEnd s ≤ f s)
    (h1 : ∀ s μ, N.base.hand s = some μ → Meas.expect μ f ≤ f s)
    (h2 : ∀ s m, I m → N.Moves s → ∀ a ∈ N.base.menuAt s,
      N.moveMean (fun D s' => c.during s a D + c.fade D * f s') s a ≤ f s + y m s a)
    (s : Sit ι St) (m : M) (hm : I m) : N.total c up q s m ≤ f s + G s + left m := by
  refine h.total_le hN hS hc (f := fun s => f s + G s) (fun s hs he => ?_) (fun s μ hμ => ?_)
    (fun s m hm hs a ha => ?_) s m hm
  · linarith [h0 s hs he, g0 s hs he]
  · rw [Meas.expect_add_fun]
    exact add_le_add (h1 s μ hμ) (g1 s μ hμ)
  · have e : (fun D s' => c.during s a D + c.fade D * (f s' + G s')) =
        fun D s' => (c.during s a D + c.fade D * f s') + c.fade D * G s' :=
      funext fun D => funext fun s' => by ring
    rw [e, moveMean_add]
    linarith [h2 s m hm hs a ha, g2 s m hm hs a ha]

/-- The promise of an account into which something is paid, compared with a default plan.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `up`: how the memory changes after a choice, given the situation and the action (implicit)
* `q`: the behaviour of the robot, for each content of the memory (implicit)
* `c`: the number that is collected over the play (implicit)
* `d`: the default plan: one action for every situation (implicit)
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: the signs of the metric, and all chances are probabilities
* `hc`: what comes later counts at most fully
* `I`: which contents of the memory are admissible, for example accounts that are not empty
  (implicit)
* `g`: what is paid in at most, for a content of the memory, a situation and an action (implicit)
* `left`: what is left in the account, for each content of the memory (implicit)
* `h`: the account is kept for the costs minus what is paid in
* `G`, `g0`, `g1`, `g2`: a bound on what can still be paid in, for each situation: not negative at
  the end, on average not greater after a hand-over, and before a move at least what is paid in plus
  the faded mean of the bound after it
* `s`: the situation
* `m`, `hm`: the memory at the start; it is admissible

The result is a bound that does not contain the number of choices. -/
theorem KeepsAccount.planned_le_filled (hN : N.Ok) (hS : N.Sound)
    (hc : ∀ D, 0 ≤ D → 0 ≤ c.fade D ∧ c.fade D ≤ 1) {I : M → Prop} {g : M → Sit ι St → Ar → ℝ}
    {left : M → ℝ} (h : N.KeepsAccount up q I (fun m s a => N.excess c d s a - g m s a) left)
    {G : Sit ι St → ℝ} (g0 : ∀ s, N.base.hand s = none → N.base.atEdge s = true → 0 ≤ G s)
    (g1 : ∀ s μ, N.base.hand s = some μ → Meas.expect μ G ≤ G s)
    (g2 : ∀ s m, I m → N.Moves s → ∀ a ∈ N.base.menuAt s,
      N.moveMean (fun D s' => c.fade D * G s') s a + g m s a ≤ G s) (s : Sit ι St) (m : M)
    (hm : I m) : N.total c up q s m ≤ N.planned c d s + G s + left m :=
  h.total_le_filled (y := fun _ s a => N.excess c d s a) hN hS hc g0 g1 g2
    (fun _ hs he => (planned_edge hs he).ge) (fun _ _ hμ => (planned_hand hN hμ).ge)
    (fun s _ _ _ a _ => step_le_excess s a) s m hm

/-! ### An allowance per unit of time -/

variable (N) in
/-- The mean time that an action takes.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models
* `s`: the situation
* `a`: an action of the menu

The result is a number. -/
noncomputable def meanTime (s : Sit ι St) (a : Ar) : ℝ := N.moveMean (fun D _ => D) s a

variable (N) in
/-- The mean time that an action takes, discounted with the rate `ω`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models
* `ω`: the discount rate, positive in the theorems
* `s`: the situation
* `a`: an action of the menu

The result is a number. -/
noncomputable def meanStay (ω : ℝ) (s : Sit ι St) (a : Ar) : ℝ :=
  N.moveMean (fun D _ => stayExp ω D) s a

variable (N) in
/-- **The longest mean time that is left**, over all behaviours of the robot.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models

The result is a number. -/
noncomputable def restTime : Sit ι St → ℝ :=
  N.back (fun _ => 0) (fun _ s v => lmax (fun a => N.moveMean (fun D s' => D + v s') s a)
    (N.base.menuAt s).toList) fun _ _ => 0

/-- At the end no time is left.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `s`: the situation (implicit)
* `hs`: no model hands over there
* `he`: the play ends there

The result is an equation. -/
theorem restTime_edge {s : Sit ι St} (hs : N.base.hand s = none) (he : N.base.atEdge s = true) :
    N.restTime s = 0 := back_edge _ _ _ hs he

/-- At a hand-over the time that is left is the mean over the situations after it.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `s`: the situation (implicit)
* `μ`, `hμ`: a hand-over between models, and its law

The result is an equation. -/
theorem restTime_hand (hN : N.Ok) {s : Sit ι St} {μ : Meas ℝ (Sit ι St)}
    (hμ : N.base.hand s = some μ) : N.restTime s = Meas.expect μ N.restTime := back_hand hN _ _ _ hμ

/-- **The mean time of an action plus the mean time that is left after it** is at most the time that
is left before it.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `s`, `hs`, `a`, `ha`: as in `moveMean_const`
* `hN`: the hierarchy is well formed: every step leads to a lower rank

The result is an inequality. -/
theorem le_restTime (hN : N.Ok) {s : Sit ι St} (hs : N.Moves s) {a : Ar}
    (ha : a ∈ N.base.menuAt s) :
    N.moveMean (fun _ s' => N.restTime s') s a + N.meanTime s a ≤ N.restTime s := by
  have h1 : N.restTime s = lmax (fun a => N.moveMean (fun D s' => D +
      if N.base.rank s' < N.base.rank s then N.restTime s' else 0) s a) (N.base.menuAt s).toList :=
    back_move _ _ _ hs
  rw [h1, add_comm, meanTime, ← moveMean_add]
  refine le_trans (le_of_eq ?_) (le_lmax _ (Finset.mem_toList.2 ha))
  exact mean_congr (leads_move hN hs ha) fun _ s' h => by rw [ite_eq_left h]

/-- The time that is left is not negative.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `hN`, `hS`, `s`: as in `total_le_filled`

The result is an inequality. -/
theorem restTime_nonneg (hN : N.Ok) (hS : N.Sound) (s : Sit ι St) : 0 ≤ N.restTime s := by
  refine hier_induction hN (T := fun s => 0 ≤ N.restTime s) (fun s μ hμ ih => ?_)
    (fun s hs he => (restTime_edge hs he).ge) (fun s hs ih => ?_) s
  · rw [restTime_hand hN hμ]
    exact Meas.expect_nonneg (hS.handed s μ hμ).1 ih
  · obtain ⟨a, ha⟩ := hN.menu s hs.1 hs.2
    refine le_trans ?_ (le_restTime hN hs ha)
    match s, hs, ih, ha with
    | [], hs, _, _ => exact absurd hs.2 (by simp [atEdge])
    | ix :: up', hs, ih, ha =>
      have h1 := hS.move ix.1 ix.2 hs.2 a ha
      exact add_nonneg
        (Meas.expect_nonneg h1.1 fun m hm => ih _ (hN.act ix.1 ix.2 up' hs.1 hs.2 a ha m hm))
        (Meas.expect_nonneg h1.1 fun m hm => hS.dur ix.1 ix.2 hs.2 a ha m hm)

/-- **What fades and what is paid in balance**: with the rate `ω`, the number `ρ/ω` faded over a
move plus `ρ` times the discounted mean time of the move is `ρ/ω` again.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `hS`: the signs of the metric, and all chances are probabilities
* `ω`, `hω`: the discount rate, positive in the theorems
* `ρ`: what is paid in per unit of time
* `s`: the situation (implicit)
* `hs`: the robot chooses there
* `a`, `ha`: an action of the menu

The result is an equation. -/
theorem fade_add_stay (hS : N.Sound) {ω : ℝ} (hω : 0 < ω) (ρ : ℝ) {s : Sit ι St} (hs : N.Moves s)
    {a : Ar} (ha : a ∈ N.base.menuAt s) :
    N.moveMean (fun D _ => expFactor ω D * (ρ / ω)) s a + ρ * N.meanStay ω s a = ρ / ω := by
  rw [meanStay, ← moveMean_mul, ← moveMean_add]
  refine Eq.trans (congrArg (fun g => N.moveMean g s a) (funext fun D => funext fun _ => ?_))
    (moveMean_const hS hs ha (ρ / ω))
  unfold stayExp
  field_simp
  ring

/-- **Long-term power above a bound of the sum**: if what the play adds up to is at most the number
of the default plan plus `x`, the level of long-term power is at least the one of the plan minus
`(1/η) · log₂ (1 + x/V)`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `d`: the default plan: one action for every situation (implicit)
* `[Fintype H]`: finitely many players
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: the signs of the metric, and all chances are probabilities
* `hη`: the exponent for the time is positive
* `hd`: the action of the plan is on the menu
* `s`: the situation (implicit)
* `x`, `hx`: by how much the sum may exceed the one of the plan, at least 0
* `v`, `hv`, `h`: a positive number that is at most the sum of the plan plus `x`

The result is a bound from below on a level. -/
theorem level_ge_of_le [Fintype H] (hN : N.Ok) (hS : N.Sound) (hη : 0 < N.par.η)
    (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s) {s : Sit ι St} {x v : ℝ} (hx : 0 ≤ x)
    (hv : 0 < v) (h : v ≤ N.VL (keepTo d) s + x) :
    N.L (keepTo d) s - 1 / N.par.η * Real.logb 2 (1 + x / N.VL (keepTo d) s) ≤
      levelL N.par.η v := by
  have h2 := VL_pos hN hS (keepTo_laws hd) s
  have h4 : 0 < 1 + x / N.VL (keepTo d) s := add_pos_of_pos_of_nonneg one_pos (div_nonneg hx h2.le)
  have h5 : N.VL (keepTo d) s * (1 + x / N.VL (keepTo d) s) = N.VL (keepTo d) s + x := by
    field_simp
  have h6 := (WholeAgg.levelL_le_iff hη (h5 ▸ mul_pos h2 h4) hv).2 h
  rw [← h5, WholeAgg.levelL_mul _ h2 h4] at h6
  have h7 : N.L (keepTo d) s = levelL N.par.η (N.VL (keepTo d) s) := rfl
  have h8 : levelL N.par.η (1 + x / N.VL (keepTo d) s) =
    -(1 / N.par.η) * Real.logb 2 (1 + x / N.VL (keepTo d) s) := rfl
  rw [h8] at h6
  rw [h7]
  linarith

end OpenHier

/-! ### The rule with a default plan and accounts that are filled up -/

namespace HierProposal

open OpenHier

variable {B Γ Θ : Type} {D : HierProposal H A Ar B Γ Θ ι St} [Fintype H] {κ : ℕ} {ε : ℝ}
  {d : Sit ι St → Ar} {w : (Limit → ℝ) → Sit ι St → Ar → ℝ} {K : Limit → ℝ}
  {q : (Limit → ℝ) → Sit ι St → Ar → ℝ}

variable (D) in
omit [Fintype H] in
/-- What is paid into the three accounts at a choice, with an allowance `ρ` per unit of time: for
long-term power and the overseer `ρ` times the discounted mean time of the action, for the outcome
`ρ` times its mean time.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, their actions, the robot's actions, the
  parts of a proposal (tasks of an overseer, present goals, types of the principal), the names of
  the models, the states of each model (implicit)
* `D`: the data of the rule
* `ρ`: what is paid into each account per unit of time, at least 0

The result is a number for each limit, situation and action. -/
noncomputable def filling (ρ : Limit → ℝ) : Limit → Sit ι St → Ar → ℝ
  | .power => fun s a => ρ .power * D.hier.meanStay D.hier.par.ωr s a
  | .steer => fun s a => ρ .steer * D.hier.meanStay D.hier.par.ωr s a
  | .harm => fun s a => ρ .harm * D.hier.meanTime s a

/-- **The promise of accounts that are filled up**, whoever keeps them. Compared with the default
plan, long-term power, control and the chance of the outcome get worse by at most what is in the
accounts at the start plus what the accounts can still get: `ρ/ω` for the first two, and for the
outcome `ρ` times the longest mean time that is left.

* `H`, `A`, `Ar`, `ι`, `M`, `St`, `B`, `Γ`, `Θ`: the players, their actions, the robot's actions,
  the names of the models, what the memory can hold, the states of each model, and the parts of a
  proposal: tasks of an overseer, present goals, types of the principal (implicit)
* `D`: the data of the rule (implicit)
* `[Fintype H]`: finitely many players
* `κ`, `ε`: the exponent and the floor in what the overseer cannot prevent (implicit)
* `d`: the default plan: one action for every situation (implicit)
* `hD`: the laws of the data
* `hS`: the signs of the metric, and all chances are probabilities
* `hη`: the exponent for the time is positive
* `hd`: the action of the plan is on the menu
* `ρ`, `hρ`: what is paid into each account per unit of time, at least 0
* `I`: which contents of the memory are admissible (implicit)
* `up`: how the memory changes after a choice, given the situation and the action (implicit)
* `q`: the behaviour of the robot, for each content of the memory (implicit)
* `left`, `h`: what is left for each limit; for each limit the account is kept for the costs beside
  the plan minus what is paid in
* `s`: the situation
* `m`, `hm`: the memory at the start; it is admissible

The result has three parts: long-term power, what the overseer cannot prevent, and the chance of the
outcome. -/
theorem promise_of_filled (hD : D.Ok) (hS : D.hier.Sound) (hη : 0 < D.hier.par.η)
    (hd : ∀ s, D.hier.Moves s → d s ∈ D.hier.base.menuAt s) {ρ : Limit → ℝ} (hρ : ∀ j, 0 ≤ ρ j)
    {I : M → Prop} {up : M → Sit ι St → Ar → M} {q : M → Sit ι St → Ar → ℝ} {left : Limit → M → ℝ}
    (h : ∀ j, D.hier.KeepsAccount up q I (fun _ s a => D.hier.excess (D.concern κ ε d j) d s a -
      D.filling ρ j s a) (left j)) (s : Sit ι St) {m : M} (hm : I m) :
    D.hier.L (keepTo d) s - 1 / D.hier.par.η *
        Real.logb 2 (1 + (ρ .power / D.hier.par.ωr + left .power m) / D.hier.VL (keepTo d) s) ≤
        levelL D.hier.par.η (D.hier.total (.power D.hier d) up q s m) ∧
      D.hier.total (D.concern κ ε d .steer) up q s m ≤
        D.hier.planned (D.concern κ ε d .steer) d s + ρ .steer / D.hier.par.ωr + left .steer m ∧
      D.hier.endMem up q D.harmEnd s m ≤
        D.harmChance (keepTo d) s + ρ .harm * D.hier.restTime s + left .harm m := by
  have hω := hS.rate
  have flat : ∀ r : ℝ, ∀ s μ, D.hier.base.hand s = some μ →
      Meas.expect μ (fun _ : Sit ι St => r) ≤ r := fun r s μ hμ => by
    rw [compound_expect_const, (hS.handed s μ hμ).2, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · have h1 := (h .power).planned_le_filled hD.hier hS (fade_concern hS .power)
      (G := fun _ => ρ .power / D.hier.par.ωr) (fun _ _ _ => div_nonneg (hρ _) hω.le) (flat _)
      (fun s _ _ hs a ha => (fade_add_stay hS hω (ρ .power) hs ha).le) s m hm
    have h2 : D.concern κ ε d .power = .power D.hier d := rfl
    rw [h2, planned_power hD.hier hd, add_assoc] at h1
    exact level_ge_of_le hD.hier hS hη hd (add_nonneg (div_nonneg (hρ _) hω.le)
      ((h .power).nonneg m hm)) ((h .power).total_power_pos (d := d) hD.hier hS s m hm) h1
  · exact (h .steer).planned_le_filled hD.hier hS (fade_concern hS .steer)
      (G := fun _ => ρ .steer / D.hier.par.ωr) (fun _ _ _ => div_nonneg (hρ _) hω.le) (flat _)
      (fun s _ _ hs a ha => (fade_add_stay hS hω (ρ .steer) hs ha).le) s m hm
  · have h1 := (h .harm).planned_le_filled hD.hier hS (fade_concern hS .harm)
      (G := fun s => ρ .harm * D.hier.restTime s)
      (fun s hs he => by rw [restTime_edge hs he, mul_zero])
      (fun s μ hμ => by
        have h3 := Meas.expect_smul_fun μ (ρ .harm) D.hier.restTime
        simp only [smul_eq_mul] at h3
        rw [h3, restTime_hand hD.hier hμ])
      (fun s _ _ hs a ha => by
        have h3 : (fun (D' : ℝ) s' => (D.concern κ ε d .harm).fade D' *
            (ρ .harm * D.hier.restTime s')) = fun _ s' => ρ .harm * D.hier.restTime s' :=
          funext fun _ => funext fun _ => one_mul _
        rw [h3, moveMean_mul]
        show _ + ρ .harm * D.hier.meanTime s a ≤ _
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (le_restTime hD.hier hs ha) (hρ _)) s m hm
    have h2 : D.concern κ ε d .harm = .last D.harmEnd := rfl
    rw [h2, total_last hD.hier, planned_last hD.hier hd] at h1
    exact h1

/-- **The three promises with an allowance per unit of time**, for one robot with a default plan and
for any number of choices. Into each account at most `ρ` per unit of time is paid; it may be less,
for example because the account has an upper limit.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, their actions, the robot's actions, the
  parts of a proposal (tasks of an overseer, present goals, types of the principal), the names of
  the models, the states of each model (implicit)
* `D`: the data of the rule (implicit)
* `[Fintype H]`: finitely many players
* `κ`, `ε`: the exponent and the floor in what the overseer cannot prevent (implicit)
* `d`: the default plan: one action for every situation (implicit)
* `w`: what speaks for an action apart from the limits; it may depend on the accounts (implicit)
* `K`: the constant from which the strength of each limit is made (implicit)
* `q`: the behaviour, for each content of the accounts (implicit)
* `h`: the robot follows the rule with allowances and a default plan
* `hD`: the laws of the data
* `hS`: the signs of the metric, and all chances are probabilities
* `hη`: the exponent for the time is positive
* `hd`: the action of the plan is on the menu
* `U`: what another action can be worth more, at least 0 (implicit)
* `hw`: no action is worth more than `U` above the one of the default plan
* `n`, `hn`: a bound on the number of actions
* `C`, `hC`: a budget of one choice for `U` and `n`
* `hK`: each constant is greater than what one choice can cost, `C`
* `ρ`, `hρ`: what is paid into each account per unit of time, at least 0
* `up`, `hu`: how the accounts change after a choice: they do not become empty, and at most what is
  paid in is added
* `s`: the situation
* `m`, `hm`: what each robot has in each account, a positive number

The result has three parts: long-term power, what the overseer cannot prevent, and the chance of the
outcome. -/
theorem HelpsBesides.promise_filled (h : D.HelpsBesides w κ ε d K q) (hD : D.Ok) (hS : D.hier.Sound)
    (hη : 0 < D.hier.par.η) (hd : ∀ s, D.hier.Moves s → d s ∈ D.hier.base.menuAt s) {U : ℝ}
    (hw : ∀ m s, (∀ j, 0 < m j) → D.hier.Moves s → ∀ a ∈ D.hier.base.menuAt s,
      w m s a - w m s (d s) ≤ U) {n : ℕ}
    (hn : ∀ s, D.hier.Moves s → (D.hier.base.menuAt s).card ≤ n) {C : ℝ} (hC : IsBudget U n C)
    (hK : ∀ j, C < K j) {ρ : Limit → ℝ} (hρ : ∀ j, 0 ≤ ρ j)
    {up : (Limit → ℝ) → Sit ι St → Ar → Limit → ℝ} (hu : ∀ m s, (∀ j, 0 < m j) → D.hier.Moves s →
      ∀ a ∈ D.hier.base.menuAt s, ∀ j, 0 < up m s a j ∧
        up m s a j ≤ D.hier.pay (D.besides κ ε d) q m s a j + D.filling ρ j s a)
    (s : Sit ι St) {m : Limit → ℝ} (hm : ∀ j, 0 < m j) :
    D.hier.L (keepTo d) s - 1 / D.hier.par.η *
        Real.logb 2 (1 + (ρ .power / D.hier.par.ωr + m .power) / D.hier.VL (keepTo d) s) ≤
        levelL D.hier.par.η (D.hier.total (.power D.hier d) up q s m) ∧
      D.hier.total (D.concern κ ε d .steer) up q s m ≤
        D.hier.planned (D.concern κ ε d .steer) d s + ρ .steer / D.hier.par.ωr + m .steer ∧
      D.hier.endMem up q D.harmEnd s m ≤
        D.harmChance (keepTo d) s + ρ .harm * D.hier.restTime s + m .harm := by
  have key : ∀ j, D.hier.KeepsAccount up q (fun m => ∀ j, 0 < m j)
      (fun _ s a => D.hier.excess (D.concern κ ε d j) d s a - D.filling ρ j s a) fun m => m j :=
    fun j => (Thrifty.keeps_plan hd (freePlan_excess hD.hier hd (D.concern κ ε d)) h hw hn hC hK
      j).fill (fun m s hm hs a ha => (hu m s hm hs a ha j).2) fun m s hm hs a ha _ i =>
        (hu m s hm hs a ha i).1
  have h1 := promise_of_filled (κ := κ) (ε := ε) (d := d) (up := up) (q := q)
    (I := fun m => ∀ j, 0 < m j) (left := fun j m => m j) hD hS hη hd hρ key s (m := m) hm
  exact h1

end HierProposal

end SafeAgents

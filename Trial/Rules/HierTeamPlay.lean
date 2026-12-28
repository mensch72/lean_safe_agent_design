import Trial.Rules.HierTeam

/-!
# What several robots that assist within limits do over a whole play

Each robot limits what it contributes itself. This file shows what that gives for all of them
together, on a hierarchy of models. A robot *vouches* for a choice (`Team.Vouches`) if it follows
its rule there and, given what the others do now, has an action that breaks no limit. Its budget is
`C_i = alpha_i U_i + ln n_i` (`Team.budget`): what the harmless action loses in assistance, and the
logarithm of the number of its actions.

* **One robot that vouches is enough for a choice.** `g s` names a robot that vouches at `s`, with a
  budget as small as possible. Over the play the long-term power falls on average by at most the sum
  of `C_{g s}/b_L` (**`play_power`**), and the number `M` of the overseer rises by at most the sum
  of `C_{g s}/b_S` (**`play_steer`**; the robots `g s` must have the same overseer).
  *Reason:* averaged over a robot's own choice, what it expects is the mean over the joint actions.
* **Harm by the forecast** (`harmNow`): the chance of harm is at most the least one plus the sum of
  `C_{g s}/b_R` *plus what the robot could not change alone* (**`play_harm`**). This remainder is 0
  if the robots take turns, and then the budgets of all robots add up, each times its number of
  choices (**`play_harm_turns`**); or if one robot can always keep the least chance alone
  (**`play_harm_guard`**: this one robot suffices, whatever the others do). Without such a
  condition it can be nearly 1 (`Trial/Rules/TeamExcuse.lean`).
* **Harm with help** (`harmJoined`): the budgets of all robots add up over the choices, if the rise
  of each joint action is at most the sum of the single charges (**`play_harm_joined`**).

If the robots have an arrangement, their budgets add up without any condition on how harm comes
about (`Trial/Rules/HierTeamArranged.lean`).

The first part of the file has the sums over a play for one choice per situation, in general.
-/

namespace SafeAgents

open Hierarchy Constrained Finset
open Constrained.TeamRule (together)

namespace OpenHier

open HierProposal (meanAct)

variable {H A Ar ι : Type} {St : ι → Type} {N : OpenHier H A Ar ι St}

/-- A sum over the play is at most another one if this holds at each choice on average.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `hN`: the hierarchy; it is well formed, and its laws are probabilities, where this is needed
* `hS`: the team; it is well formed, and its laws are probabilities, where this is needed
* `p`, `hp`: the behaviour; it consists of probabilities
* `ℓ`, `c`, `h`: the amounts for each action, and a number for each situation that is at least their
  mean
* `s`: the situation; it is one with a choice where this is needed

The result is an inequality. -/
theorem playSum_le_mean (hN : N.Ok) (hS : N.Sound) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p)
    {ℓ : Sit ι St → Ar → ℝ} {c : Sit ι St → ℝ}
    (h : ∀ s, N.Moves s → meanAct (N.base.menuAt s) (p s) (ℓ s) ≤ c s) (s : Sit ι St) :
    N.playSum ℓ p s ≤ N.playSum (fun s _ => c s) p s := by
  refine hier_induction hN (T := fun s => N.playSum ℓ p s ≤ N.playSum (fun s _ => c s) p s)
    (fun s μ hμ ih => ?_) (fun s hs he => ?_) (fun s hs ih => ?_) s
  · rw [playSum, back_hand hN _ _ p hμ, playSum, back_hand hN _ _ p hμ]
    exact Meas.expect_mono (hS.handed s μ hμ).1 fun s' hs' => ih s' hs'
  · rw [playSum, back_edge _ _ p hs he, playSum, back_edge _ _ p hs he]
  · have hq := hp s hs
    rw [playSum_move hN ℓ p hs, playSum_move hN (fun s _ => c s) p hs]
    have h1 := meanAct_lin (N.base.menuAt s) (p s) (ℓ s) (N.after (N.playSum ℓ p) s) 1 1
    have h2 := meanAct_lin (N.base.menuAt s) (p s) (fun _ => c s)
      (N.after (N.playSum (fun s _ => c s) p) s) 1 1
    simp only [one_mul] at h1 h2
    rw [h1, h2, meanAct_const hq]
    refine add_le_add (h s hs) (meanAct_mono hq fun a ha => ?_)
    refine after_mono hS hs ha fun ix up e m hm => ?_
    subst e
    exact ih _ (hN.act ix.1 ix.2 up hs.1 hs.2 a ha m hm)

/-- **A number that falls on average by at most `c s` at each choice** falls over the play by at
most the mean sum of these amounts.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `hN`: the hierarchy; it is well formed, and its laws are probabilities, where this is needed
* `hS`: the team; it is well formed, and its laws are probabilities, where this is needed
* `p`, `hp`: the behaviour; it consists of probabilities
* `f`, `c`, `h1`, `h2`: the number, the one that counts at the edge, and the amounts: the first one
  changes by people and chance only in the good direction, and at a choice on average by at most
  `c s` in the bad one
* `s`: the situation; it is one with a choice where this is needed

The result is an inequality. -/
theorem le_endMean_choice (hN : N.Ok) (hS : N.Sound) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p)
    {f c : Sit ι St → ℝ} (h1 : ∀ s μ, N.base.hand s = some μ → f s ≤ Meas.expect μ f)
    (h2 : ∀ s, N.Moves s → f s ≤ meanAct (N.base.menuAt s) (p s) (N.after f s) + c s)
    (s : Sit ι St) : f s ≤ N.endMean f p s + N.playSum (fun s _ => c s) p s := by
  have h3 := le_endMean_add hN hS hp (f := f) (e := f) (ℓ := fun s a => f s - N.after f s a)
    (fun _ _ _ => le_rfl) h1 (fun s _ a _ => by linarith) s
  have h4 := playSum_le_mean hN hS hp (ℓ := fun s a => f s - N.after f s a) (c := c)
    (fun s hs => by
      have h5 := meanAct_lin (N.base.menuAt s) (p s) (fun _ => f s) (N.after f s) 1 (-1)
      rw [meanAct_const (hp s hs)] at h5
      have e : (fun a => 1 * f s + -1 * N.after f s a) = fun a => f s - N.after f s a :=
        funext fun a => by ring
      rw [e] at h5
      linarith [h2 s hs]) s
  linarith

/-- **A number that rises on average by at most `c s` at each choice** rises over the play by at
most the mean sum of these amounts.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `hN`: the hierarchy; it is well formed, and its laws are probabilities, where this is needed
* `hS`: the team; it is well formed, and its laws are probabilities, where this is needed
* `p`, `hp`: the behaviour; it consists of probabilities
* `f`, `e`, `c`, `h0`, `h1`, `h2`: the number, the one that counts at the edge, and the amounts: the
  first one changes by people and chance only in the good direction, and at a choice on average by
  at most `c s` in the bad one
* `s`: the situation; it is one with a choice where this is needed

The result is an inequality. -/
theorem endMean_le_choice (hN : N.Ok) (hS : N.Sound) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p)
    {f e c : Sit ι St → ℝ}
    (h0 : ∀ s, N.base.hand s = none → N.base.atEdge s = true → e s ≤ f s)
    (h1 : ∀ s μ, N.base.hand s = some μ → Meas.expect μ f ≤ f s)
    (h2 : ∀ s, N.Moves s → meanAct (N.base.menuAt s) (p s) (N.after f s) ≤ f s + c s)
    (s : Sit ι St) : N.endMean e p s ≤ f s + N.playSum (fun s _ => c s) p s := by
  have h3 := endMean_le_add hN hS hp (f := f) (e := e) (ℓ := fun s a => N.after f s a - f s) h0 h1
    (fun s _ a _ => by linarith) s
  have h4 := playSum_le_mean hN hS hp (ℓ := fun s a => N.after f s a - f s) (c := c)
    (fun s hs => by
      have h5 := meanAct_lin (N.base.menuAt s) (p s) (N.after f s) (fun _ => f s) 1 (-1)
      rw [meanAct_const (hp s hs)] at h5
      have e : (fun a => 1 * N.after f s a + -1 * f s) = fun a => N.after f s a - f s :=
        funext fun a => by ring
      rw [e] at h5
      linarith [h2 s hs]) s
  linarith

/-- **How many turns each robot still has at most**, if robot `g s` has the turn in situation `s`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `Rb`: the robots (implicit)
* `N`: the hierarchy; it is well formed, and its laws are probabilities, where this is needed
* `g`: the robot whose turn it is
* `k`: the number of turns that each robot still has at most

Its fields are the conditions. -/
structure TurnsLeft {Rb : Type} (N : OpenHier H A Ar ι St) (g : Sit ι St → Rb)
    (k : Rb → Sit ι St → ℕ) : Prop where
  /-- where people act or chance decides, no turns are added -/
  hand : ∀ i s μ, N.base.hand s = some μ → ∀ s' ∈ μ.support, k i s' ≤ k i s
  /-- no robot gains turns by a step -/
  keep : ∀ i (ix : Σ i, St i) (up : Sit ι St), N.Moves (ix :: up) → ∀ a ∈ N.base.menuAt (ix :: up),
    ∀ m ∈ ((N.base.model ix.1).moveLawOf ix.2 a).support,
      k i ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) ≤ k i (ix :: up)
  /-- the robot whose turn it is uses one up -/
  move : ∀ (ix : Σ i, St i) (up : Sit ι St), N.Moves (ix :: up) → ∀ a ∈ N.base.menuAt (ix :: up),
    ∀ m ∈ ((N.base.model ix.1).moveLawOf ix.2 a).support,
      k (g (ix :: up)) ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) < k (g (ix :: up)) (ix :: up)

/-- **The amounts of a play, robot by robot**: a sum in which each turn of robot `i` counts at most
`C i` is at most the number of its turns times `C i`, summed over the robots.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `hN`: the hierarchy; it is well formed, and its laws are probabilities, where this is needed
* `Rb`: the robots (implicit)
* `hS`: the team; it is well formed, and its laws are probabilities, where this is needed
* `p`, `hp`: the behaviour; it consists of probabilities
* `g`: the robot whose turn it is (implicit)
* `k`, `hk`: the number of turns that each robot still has at most
* `C`, `hC`: an amount for each robot, not negative
* `s`: the situation; it is one with a choice where this is needed

The result is an inequality. -/
theorem playSum_turns_le {Rb : Type} [Fintype Rb] [DecidableEq Rb] (hN : N.Ok) (hS : N.Sound)
    {p : Sit ι St → Ar → ℝ} (hp : N.Laws p) {g : Sit ι St → Rb} {k : Rb → Sit ι St → ℕ}
    (hk : N.TurnsLeft g k) {C : Rb → ℝ} (hC : ∀ i, 0 ≤ C i) (s : Sit ι St) :
    N.playSum (fun s _ => C (g s)) p s ≤ ∑ i, k i s * C i := by
  refine hier_induction hN (T := fun s => N.playSum (fun s _ => C (g s)) p s ≤ ∑ i, k i s * C i)
    (fun s μ hμ ih => ?_) (fun s hs he => ?_) (fun s hs ih => ?_) s
  · rw [playSum, back_hand hN _ _ p hμ]
    refine (Meas.expect_mono (hS.handed s μ hμ).1 (g := fun _ => ∑ i, k i s * C i) fun s' hs' =>
      (ih s' hs').trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (by exact_mod_cast hk.hand i s μ hμ s' hs') (hC i))).trans (le_of_eq ?_)
    rw [compound_expect_const, (hS.handed s μ hμ).2, mul_one]
  · rw [playSum, back_edge _ _ p hs he]
    exact sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hC i)
  · have hq := hp s hs
    have h1 : N.playSum (fun s _ => C (g s)) p s ≤ meanAct (N.base.menuAt s) (p s) fun _ =>
        ∑ i, k i s * C i := by
      rw [playSum_move hN _ p hs]
      refine meanAct_mono hq fun a ha => ?_
      have h2 := after_mono hS hs ha (f := N.playSum (fun s _ => C (g s)) p)
        (g := fun _ => ∑ i, k i s * C i - C (g s)) fun ix up e m hm => by
          subst e
          refine (ih _ (hN.act ix.1 ix.2 up hs.1 hs.2 a ha m hm)).trans ?_
          rw [le_sub_iff_add_le, ← Finset.add_sum_erase univ _ (mem_univ (g (ix :: up))),
            ← Finset.add_sum_erase univ _ (mem_univ (g (ix :: up)))]
          have h3 : (k (g (ix :: up)) ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) : ℝ) + 1 ≤
              k (g (ix :: up)) (ix :: up) := by exact_mod_cast hk.move ix up hs a ha m hm
          have h4 := mul_le_mul_of_nonneg_right h3 (hC (g (ix :: up)))
          have h5 := sum_le_sum fun i (_ : i ∈ univ.erase (g (ix :: up))) =>
            mul_le_mul_of_nonneg_right (show (k i ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) : ℝ) ≤
              k i (ix :: up) by exact_mod_cast hk.keep i ix up hs a ha m hm) (hC i)
          linarith
      rw [after_const hS hs ha] at h2
      linarith
    exact h1.trans (meanAct_const hq _).le

end OpenHier

namespace Team

open HierProposal (meanAct)

variable {H A Rb Act B Γ Θ ι : Type} {St : ι → Type} {T : Team H A Rb Act B Γ Θ ι St}
  [Fintype Rb] [DecidableEq Rb] [DecidableEq Act]

/-- The robot's level of a mean is at most the mean of the levels.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`: the robots (implicit)
* `Act`: the actions of one robot (implicit)
* `t`: the menu of each robot (implicit)
* `q`: what the robots do now; where there are two of them, only robot `i` differs (implicit)
* `hq`: the choices are probabilities on the menus
* `i`: the robot (implicit)
* `x`, `hx`: its action
* `X`, `hX`, `η`: a positive number for each joint action, and the exponent of the level, positive
* `hη`: `η` is positive

The result is an inequality. -/
theorem levelL_meanIf_le {t : Rb → Finset Act} {q : Rb → Act → ℝ} (hq : q ∈ lawsOf t) {i : Rb}
    {x : Act} (hx : x ∈ t i) {X : (Rb → Act) → ℝ} (hX : ∀ a ∈ Fintype.piFinset t, 0 < X a) {η : ℝ}
    (hη : 0 < η) : levelL η (meanIf t q i x X) ≤ meanIf t q i x fun a => levelL η (X a) := by
  have hm := meanIf_pos hq hx hX
  set m := meanIf t q i x X with hmd
  have h1 := meanIf_mono hq hx (f := fun a => 1 * (levelL η m + 1 / (η * Real.log 2)) +
    -(1 / (η * Real.log 2 * m)) * X a) (g := fun a => levelL η (X a)) fun a ha _ => by
      have h2 := Real.log_le_sub_one_of_pos (div_pos (hX a ha) hm)
      rw [Real.log_div (hX a ha).ne' hm.ne'] at h2
      have hl := Real.log_pos one_lt_two
      rw [levelL, levelL, Real.logb, Real.logb]
      have h3 : -(1 / η) * (Real.log (X a) / Real.log 2) - (1 * (-(1 / η) *
          (Real.log m / Real.log 2) + 1 / (η * Real.log 2)) + -(1 / (η * Real.log 2 * m)) * X a) =
          1 / (η * Real.log 2) * (X a / m - 1 - (Real.log (X a) - Real.log m)) := by
        field_simp
        ring
      have h4 : 0 ≤ 1 / (η * Real.log 2) * (X a / m - 1 - (Real.log (X a) - Real.log m)) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
  rw [meanIf_lin, meanIf_const hq hx, ← hmd] at h1
  have h5 : -(1 / (η * Real.log 2 * m)) * m = -(1 / (η * Real.log 2)) := by
    have hl := Real.log_pos one_lt_two
    field_simp
  linarith

/-- The long-term power that a robot expects after an action is at most the mean over what the
others do of the power after the joint action.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `hT`, `hS`: the team; it is well formed, and its laws are probabilities, where this is needed
* `hη`: `η` is positive
* `P`, `hP`: what the robots do together in all situations; it consists of probabilities
* `s`: the situation; it is one with a choice where this is needed (implicit)
* `hs`: it is one with a choice
* `q`: what the robots do now; where there are two of them, only robot `i` differs (implicit)
* `hq`: the choices are probabilities on the menus
* `i`: the robot (implicit)
* `x`, `hx`: its action

The result is an inequality. -/
theorem ownQ_le_after [Fintype H] [Nonempty H] (hT : T.Ok) (hS : T.hier.Sound)
    (hη : 0 < T.hier.par.η) {P : Sit ι St → (Rb → Act) → ℝ} (hP : T.hier.Laws P) {s : Sit ι St}
    (hs : T.hier.Moves s) {q : Rb → Act → ℝ} (hq : q ∈ lawsOf (T.menu s)) {i : Rb} {x : Act}
    (hx : x ∈ T.menu s i) :
    T.ownQ P s q i x ≤ meanIf (T.menu s) q i x (T.hier.after (T.hier.L P) s) := by
  refine (levelL_meanIf_le hq hx (fun a ha => after_pos hT hS hP hs ha) hη).trans
    (meanIf_mono hq hx fun a ha _ => ?_)
  have ha' : a ∈ T.hier.base.menuAt s := hT.menu s hs ▸ ha
  have h := OpenHier.Q_le_after hT.hier hS hη hP hs ha'
  rw [OpenHier.Q_eq_mean hT.hier P hs a] at h
  exact h

/-- **No strength is negative.**

* `b`: the strengths of a robot

Its fields are the conditions. -/
structure NonnegStrengths (b : Strengths) : Prop where
  /-- the weight of assistance -/
  alpha : 0 ≤ b.alpha
  /-- the limit for the present goal -/
  aspire : 0 ≤ b.aspire
  /-- the limit for long-term power -/
  power : ∀ x, 0 ≤ b.power x
  /-- the limit for the overseer -/
  steer : 0 ≤ b.steer
  /-- the limit for the contribution to harm -/
  harm : 0 ≤ b.harm

/-- **The budget of a robot at one choice**: what an action that breaks no limit can lose in
assistance, times its weight, plus the logarithm of the number of actions.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`: the team; it is well formed, and its laws are probabilities, where this is needed
* `U`: what the action that breaks no limit loses in assistance at most, for each robot; not
  negative where this is needed
* `n`: the number of actions of each robot, at most
* `i`: the robot

The result is a number. -/
noncomputable def budget (T : Team H A Rb Act B Γ Θ ι St) (U : Rb → ℝ) (n : Rb → ℕ) (i : Rb) : ℝ :=
  (T.strengths i).alpha * U i + Real.log (n i)

/-- **A robot vouches for a choice**: it follows its rule there, and, given what the others do now,
it has an action that breaks no limit and loses at most `U i` in assistance.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `[Fintype H]`: finitely many players
* `T`: the team; it is well formed, and its laws are probabilities, where this is needed
* `κ`: the exponent in the measure of what the overseer cannot prevent
* `ε`: the floor of the capabilities in it; it is positive where this is needed
* `harm`: the way to count the contribution to harm
* `r`: the references for long-term power, one for each robot
* `m`: the references for the overseers, one for each robot
* `U`: what the action that breaks no limit loses in assistance at most, for each robot; not
  negative where this is needed
* `n`: the number of actions of each robot, at most
* `p`: the behaviour of all robots
* `s`: the situation; it is one with a choice where this is needed
* `i`: the robot

Its fields are the conditions. -/
structure Vouches [Fintype H] (T : Team H A Rb Act B Γ Θ ι St) (κ : ℕ) (ε : ℝ)
    (harm : (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → (Rb → Act → ℝ) → Rb → Act → ℝ)
    (r m : Rb → (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → ℝ) (U : Rb → ℝ) (n : Rb → ℕ)
    (p : Sit ι St → Rb → Act → ℝ) (s : Sit ι St) (i : Rb) : Prop where
  /-- the robot follows its rule in this situation -/
  rule : ∀ x ∈ T.menu s i, p s i x = Real.exp (T.score κ ε harm r m (together p) s (p s) i x) /
    ∑ c ∈ T.menu s i, Real.exp (T.score κ ε harm r m (together p) s (p s) i c)
  /-- some action breaks no limit and loses at most `U i` in assistance -/
  keeps : ∃ x ∈ T.menu s i, T.cost κ ε harm r m (together p) s (p s) i x = 0 ∧
    ∀ c ∈ T.menu s i, meanIf (T.menu s) (p s) i c ((T.robot i).assist (together p) s) -
      meanIf (T.menu s) (p s) i x ((T.robot i).assist (together p) s) ≤ U i
  /-- the robot has at most `n i` actions -/
  count : (T.menu s i).card ≤ n i

section Vouch

variable [Fintype H] {κ : ℕ} {ε : ℝ}
  {harm : (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → (Rb → Act → ℝ) → Rb → Act → ℝ}
  {r m : Rb → (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → ℝ} {U : Rb → ℝ} {n : Rb → ℕ}
  {p : Sit ι St → Rb → Act → ℝ} {s : Sit ι St} {i : Rb}

/-- **The mean of what the limits take off is at most the budget** of a robot that vouches.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `[Fintype H]`, `κ`, `ε`, `harm`, `r`, `m`, `U`, `n`, `p`, `s`, `i`: as in `Vouches`
* `h`: the robot vouches; over a play the robots in question vouch for every choice
* `hα`: the weight of assistance is not negative
* `hq`: the choices are probabilities on the menus

The result is an inequality. -/
theorem Vouches.mean_cost_le (h : T.Vouches κ ε harm r m U n p s i)
    (hα : 0 ≤ (T.strengths i).alpha) (hq : p s ∈ lawsOf (T.menu s)) :
    ∑ x ∈ T.menu s i, p s i x * T.cost κ ε harm r m (together p) s (p s) i x ≤ T.budget U n i := by
  obtain ⟨a, ha, h0, hU⟩ := h.keeps
  have h1 := soft_regret (hq i) h.rule ha
  have h2 : ∑ x ∈ T.menu s i, p s i x * (T.cost κ ε harm r m (together p) s (p s) i x -
      (T.strengths i).alpha * U i) ≤ ∑ x ∈ T.menu s i, p s i x *
        (T.score κ ε harm r m (together p) s (p s) i a -
          T.score κ ε harm r m (together p) s (p s) i x) := by
    refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ ((hq i).1 x)
    have h3 := mul_le_mul_of_nonneg_left (hU x hx) hα
    unfold score
    linarith
  simp only [mul_sub] at h2
  rw [sum_sub_distrib, ← Finset.sum_mul, lawsOf_sum hq i, one_mul] at h2
  simp only [mul_sub] at h1
  have h4 : Real.log (T.menu s i).card ≤ Real.log (n i) :=
    Real.log_le_log (by exact_mod_cast Finset.card_pos.2 ⟨a, ha⟩) (by exact_mod_cast h.count)
  unfold budget
  linarith

/-- The same for each part: a loss that is weighed with strength `b` is on average at most the
budget divided by `b`.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `[Fintype H]`, `κ`, `ε`, `harm`, `r`, `m`, `U`, `n`, `p`, `s`, `i`: as in `Vouches`
* `h`: the robot vouches; over a play the robots in question vouch for every choice
* `hα`: the weight of assistance is not negative
* `hq`: the choices are probabilities on the menus
* `b`, `hb`, `ℓ`, `hℓ`: a part of what the limits take off: the strength `b`, positive, times the
  loss `ℓ`

The result is an inequality. -/
theorem Vouches.mean_part_le (h : T.Vouches κ ε harm r m U n p s i)
    (hα : 0 ≤ (T.strengths i).alpha) (hq : p s ∈ lawsOf (T.menu s)) {b : ℝ} (hb : 0 < b)
    {ℓ : Act → ℝ}
    (hℓ : ∀ x ∈ T.menu s i, b * ℓ x ≤ T.cost κ ε harm r m (together p) s (p s) i x) :
    ∑ x ∈ T.menu s i, p s i x * ℓ x ≤ T.budget U n i / b := by
  rw [le_div_iff₀ hb, Finset.sum_mul]
  refine (sum_le_sum fun x hx => ?_).trans (h.mean_cost_le hα hq)
  rw [mul_assoc, mul_comm (ℓ x)]
  exact mul_le_mul_of_nonneg_left (hℓ x hx) ((hq i).1 x)

omit [Fintype H] in
/-- The mean over the joint actions, computed from the choice of one robot.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `s`, `hT`, `hs`, `q`, `i`: as in `ownQ_le_after`
* `f`: a number for each joint action; positive, or equal to another one, on the joint menu

The result is an equation. -/
theorem meanAct_joint (hT : T.Ok) (hs : T.hier.Moves s) (q : Rb → Act → ℝ) (i : Rb)
    (f : (Rb → Act) → ℝ) : meanAct (T.hier.base.menuAt s) (joint q) f =
      ∑ x ∈ T.menu s i, q i x * meanIf (T.menu s) q i x f := by
  rw [sum_meanIf, hT.menu s hs]
  rfl

/-- **Long-term power at one choice**: it falls on average by at most the budget of a robot that
vouches, divided by the strength of its limit.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `κ`, `ε`, `harm`, `r`, `m`, `U`, `n`, `p`, `s`, `i`: as in `Vouches`
* `hT`, `hS`: the team; it is well formed, and its laws are probabilities, where this is needed
* `hη`: `η` is positive
* `hp`: it consists of probabilities
* `hs`: it is one with a choice
* `h`: the robot vouches; over a play the robots in question vouch for every choice
* `hb`: no strength is negative
* `hρ`: no contribution to harm is negative
* `β`, `hβ0`, `hβ`: a positive number that is at most the strength of the limit on power
* `hr`: the reference for power is at least its present level

The result is an inequality. -/
theorem Vouches.power [Nonempty H] (hT : T.Ok) (hS : T.hier.Sound) (hη : 0 < T.hier.par.η)
    (hp : ∀ s, T.hier.Moves s → p s ∈ lawsOf (T.menu s)) (hs : T.hier.Moves s)
    (h : T.Vouches κ ε harm r m U n p s i) (hb : NonnegStrengths (T.strengths i))
    (hρ : ∀ x ∈ T.menu s i, 0 ≤ harm (together p) s (p s) i x) {β : ℝ} (hβ0 : 0 < β)
    (hβ : β ≤ (T.strengths i).power (r i (together p) s))
    (hr : T.hier.L (together p) s ≤ r i (together p) s) :
    T.hier.L (together p) s ≤ meanAct (T.hier.base.menuAt s) (together p s)
      (T.hier.after (T.hier.L (together p)) s) + T.budget U n i / β := by
  have hP : T.hier.Laws (together p) := fun s hs => hT.laws hs (hp s hs)
  have h1 := h.mean_part_le hb.alpha (hp s hs) hβ0
    (ℓ := fun x => max 0 (r i (together p) s - T.ownQ (together p) s (p s) i x)) fun x hx => by
      have h2 := mul_le_mul_of_nonneg_right hβ
        (le_max_left 0 (r i (together p) s - T.ownQ (together p) s (p s) i x))
      have h3 := mul_nonneg hb.aspire (le_max_left 0 ((T.robot i).enough s -
        meanIf (T.menu s) (p s) i x ((T.robot i).reach (together p) s)))
      have h4 := mul_nonneg hb.steer (le_max_left 0 (meanIf (T.menu s) (p s) i x
        ((T.robot i).unpreventedAfter κ ε (together p) s) - m i (together p) s))
      have h5 := mul_nonneg hb.harm (hρ x hx)
      unfold cost
      linarith
  have h2 : ∑ x ∈ T.menu s i, p s i x * (T.hier.L (together p) s -
      meanIf (T.menu s) (p s) i x (T.hier.after (T.hier.L (together p)) s)) ≤
        ∑ x ∈ T.menu s i, p s i x *
          max 0 (r i (together p) s - T.ownQ (together p) s (p s) i x) := by
    refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ ((hp s hs i).1 x)
    have h3 := ownQ_le_after hT hS hη hP hs (hp s hs) hx
    have h4 := le_max_right 0 (r i (together p) s - T.ownQ (together p) s (p s) i x)
    linarith
  simp only [mul_sub] at h2
  rw [sum_sub_distrib, ← Finset.sum_mul, lawsOf_sum (hp s hs) i, one_mul,
    ← meanAct_joint hT hs (p s) i] at h2
  show _ ≤ meanAct _ (joint (p s)) _ + _
  linarith

/-- **The overseer at one choice**: what the overseer can no longer prevent rises on average by at
most the budget of a robot that vouches, divided by the strength of its limit.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `[Fintype H]`, `κ`, `ε`, `harm`, `r`, `m`, `U`, `n`, `p`, `s`, `i`: as in `Vouches`
* `hT`: the team; it is well formed, and its laws are probabilities, where this is needed
* `hp`: it consists of probabilities
* `hs`: it is one with a choice
* `h`: the robot vouches; over a play the robots in question vouch for every choice
* `hb`: no strength is negative
* `hρ`: no contribution to harm is negative
* `hb0`: the limit in question has a positive strength
* `hm`: the reference for the overseer is at most its present level

The result is an inequality. -/
theorem Vouches.steer (hT : T.Ok) (hp : ∀ s, T.hier.Moves s → p s ∈ lawsOf (T.menu s))
    (hs : T.hier.Moves s) (h : T.Vouches κ ε harm r m U n p s i)
    (hb : NonnegStrengths (T.strengths i))
    (hρ : ∀ x ∈ T.menu s i, 0 ≤ harm (together p) s (p s) i x) (hb0 : 0 < (T.strengths i).steer)
    (hm : m i (together p) s ≤ (T.robot i).unprevented κ ε (together p) s) :
    meanAct (T.hier.base.menuAt s) (together p s)
      (T.hier.after ((T.robot i).unprevented κ ε (together p)) s) ≤
        (T.robot i).unprevented κ ε (together p) s + T.budget U n i / (T.strengths i).steer := by
  have h1 := h.mean_part_le hb.alpha (hp s hs) hb0 (ℓ := fun x => max 0 (meanIf (T.menu s) (p s) i x
    ((T.robot i).unpreventedAfter κ ε (together p) s) - m i (together p) s)) fun x hx => by
      have h2 := mul_nonneg (hb.power (r i (together p) s))
        (le_max_left 0 (r i (together p) s - T.ownQ (together p) s (p s) i x))
      have h3 := mul_nonneg hb.aspire (le_max_left 0 ((T.robot i).enough s -
        meanIf (T.menu s) (p s) i x ((T.robot i).reach (together p) s)))
      have h5 := mul_nonneg hb.harm (hρ x hx)
      unfold cost
      linarith
  have h2 : ∑ x ∈ T.menu s i, p s i x * (meanIf (T.menu s) (p s) i x
      (T.hier.after ((T.robot i).unprevented κ ε (together p)) s) -
        (T.robot i).unprevented κ ε (together p) s) ≤ ∑ x ∈ T.menu s i, p s i x *
          max 0 (meanIf (T.menu s) (p s) i x ((T.robot i).unpreventedAfter κ ε (together p) s) -
            m i (together p) s) := by
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ((hp s hs i).1 x)
    refine le_trans ?_ (le_max_right 0 _)
    exact sub_le_sub_left hm _
  simp only [mul_sub] at h2
  rw [sum_sub_distrib, ← Finset.sum_mul, lawsOf_sum (hp s hs) i, one_mul,
    ← meanAct_joint hT hs (p s) i] at h2
  show meanAct _ (joint (p s)) _ ≤ _
  linarith

omit [Fintype H] [DecidableEq Act] in
/-- The least chance of harm in a situation is the least one over the joint actions.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `s`, `hT`, `hs`, `i`: as in `ownQ_le_after`

The result is an equation. -/
theorem leastJoint_table (hT : T.Ok) (hs : T.hier.Moves s) (i : Rb) :
    leastJoint (T.menu s) (T.table i s) = (T.robot i).leastHarm s := by
  have h1 : (T.robot i).leastHarm s = _ := OpenHier.back_move (N := T.hier) _ _ _ hs
  rw [h1, leastJoint, ← hT.menu s hs]
  refine Responsibility.lmin_congr _ fun a ha => ?_
  exact OpenHier.mean_congr (f := fun _ => (T.robot i).leastHarm)
    (OpenHier.leads_move hT.hier hs (Finset.mem_toList.1 ha)) fun _ _ h => (ite_eq_left h).symm

/-- **Harm at one choice, by the forecast**: the least chance of harm rises on average by at most
the budget of a robot that vouches, divided by the strength of its limit, plus what this robot
cannot change alone.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `[Fintype H]`, `κ`, `ε`, `r`, `m`, `U`, `n`, `p`, `s`, `i`: as in `Vouches`
* `hT`: the team; it is well formed, and its laws are probabilities, where this is needed
* `hp`: it consists of probabilities
* `hs`: it is one with a choice
* `h`: the robot vouches; over a play the robots in question vouch for every choice
* `hb`: no strength is negative
* `hb0`: the limit in question has a positive strength

The result is an inequality. -/
theorem Vouches.harmNow (hT : T.Ok) (hp : ∀ s, T.hier.Moves s → p s ∈ lawsOf (T.menu s))
    (hs : T.hier.Moves s) (h : T.Vouches κ ε T.harmNow r m U n p s i)
    (hb : NonnegStrengths (T.strengths i))
    (hb0 : 0 < (T.strengths i).harm) :
    meanAct (T.hier.base.menuAt s) (together p s) (T.hier.after (T.robot i).leastHarm s) ≤
      (T.robot i).leastHarm s +
        (T.budget U n i / (T.strengths i).harm + dueToOthers (T.menu s) (T.table i s) (p s) i) := by
  have h1 := h.mean_part_le hb.alpha (hp s hs) hb0
    (ℓ := chargeGiven (T.menu s) (T.table i s) (p s) i) fun x _ => by
      have h2 := mul_nonneg (hb.power (r i (together p) s))
        (le_max_left 0 (r i (together p) s - T.ownQ (together p) s (p s) i x))
      have h3 := mul_nonneg hb.aspire (le_max_left 0 ((T.robot i).enough s -
        meanIf (T.menu s) (p s) i x ((T.robot i).reach (together p) s)))
      have h4 := mul_nonneg hb.steer (le_max_left 0 (meanIf (T.menu s) (p s) i x
        ((T.robot i).unpreventedAfter κ ε (together p) s) - m i (together p) s))
      unfold cost Team.harmNow
      linarith
  have h2 := mean_eq_charge_add_others (T.table i s) (hp s hs) i
  rw [leastJoint_table hT hs i] at h2
  have h3 : meanAct (T.hier.base.menuAt s) (together p s) (T.hier.after (T.robot i).leastHarm s) =
      ∑ a ∈ Fintype.piFinset (T.menu s), joint (p s) a * T.table i s a := by
    rw [hT.menu s hs]
    rfl
  rw [h3, h2]
  linarith

/-- The mean charge with help of a robot that vouches is at most its budget divided by the strength
of its limit.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `[Fintype H]`, `κ`, `ε`, `r`, `m`, `U`, `n`, `p`, `s`, `i`: as in `Vouches`
* `h`: the robot vouches; over a play the robots in question vouch for every choice
* `hp`: it consists of probabilities
* `hb`: no strength is negative
* `hb0`: the limit in question has a positive strength

The result is an inequality. -/
theorem Vouches.harmJoined (h : T.Vouches κ ε T.harmJoined r m U n p s i)
    (hp : p s ∈ lawsOf (T.menu s)) (hb : NonnegStrengths (T.strengths i))
    (hb0 : 0 < (T.strengths i).harm) :
    ∑ x ∈ T.menu s i, p s i x * chargeHelped (T.menu s) (T.table i s) i x ≤
      T.budget U n i / (T.strengths i).harm :=
  h.mean_part_le hb.alpha hp hb0 fun x _ => by
    have h2 := mul_nonneg (hb.power (r i (together p) s))
      (le_max_left 0 (r i (together p) s - T.ownQ (together p) s (p s) i x))
    have h3 := mul_nonneg hb.aspire (le_max_left 0 ((T.robot i).enough s -
      meanIf (T.menu s) (p s) i x ((T.robot i).reach (together p) s)))
    have h4 := mul_nonneg hb.steer (le_max_left 0 (meanIf (T.menu s) (p s) i x
      ((T.robot i).unpreventedAfter κ ε (together p) s) - m i (together p) s))
    unfold cost Team.harmJoined
    linarith

end Vouch

omit [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] in
/-- Robots with the same harmful outcomes have the same least chance of harm.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`: the team; it is well formed, and its laws are probabilities, where this is needed (implicit)
* `i`: the robot (implicit)
* `o`: a robot whose harmful outcomes, or whose overseer, are those of all robots in question
  (implicit)
* `h`: both robots have the same harmful outcomes

The result is an equation. -/
theorem leastHarm_congr {i o : Rb} (h : (T.robot i).harmful = (T.robot o).harmful) :
    (T.robot i).leastHarm = (T.robot o).leastHarm := by
  unfold HierProposal.leastHarm
  rw [h]
  rfl

omit [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] in
/-- A budget is not negative.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `U`, `i`, `n`: as in `budget`
* `hα`: the weight of assistance is not negative
* `hU`: what the action that breaks no limit loses in assistance at most, for each robot; not
  negative where this is needed

The result is an inequality with 0. -/
theorem budget_nonneg {U : Rb → ℝ} {i : Rb} (hα : 0 ≤ (T.strengths i).alpha) (hU : 0 ≤ U i)
    (n : Rb → ℕ) : 0 ≤ T.budget U n i :=
  add_nonneg (mul_nonneg hα hU) (Real.log_natCast_nonneg _)

section Play

variable [Fintype H] {κ : ℕ} {ε : ℝ}
  {harm : (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → (Rb → Act → ℝ) → Rb → Act → ℝ}
  {r m : Rb → (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → ℝ} {U : Rb → ℝ} {n : Rb → ℕ}
  {p : Sit ι St → Rb → Act → ℝ} {g : Sit ι St → Rb}

/-- **Long-term power over a play with several robots**: it falls on average by at most the sum of
the budgets of the robots that vouch, each divided by the strength of its limit.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `hT`, `hS`: the team; it is well formed, and its laws are probabilities, where this is needed
* `κ`: the exponent in the measure of what the overseer cannot prevent (implicit)
* `ε`: the floor of the capabilities in it; it is positive where this is needed (implicit)
* `harm`: the way to count the contribution to harm (implicit)
* `r`: the references for long-term power, one for each robot (implicit)
* `m`: the references for the overseers, one for each robot (implicit)
* `U`: what the action that breaks no limit loses in assistance at most, for each robot; not
  negative where this is needed (implicit)
* `n`: the number of actions of each robot, at most (implicit)
* `p`: the behaviour of all robots (implicit)
* `g`: a robot that vouches, for each situation (implicit)
* `hη`: `η` is positive
* `hp`: it consists of probabilities
* `hv`: the robot vouches; over a play the robots in question vouch for every choice
* `hb`: no strength is negative
* `hρ`: no contribution to harm is negative
* `β`, `hβ0`, `hβ`: a positive number that is at most the strength of the limit on power
* `hr`: the reference for power is at least its present level
* `s`: the situation; it is one with a choice where this is needed

The result is an inequality. -/
theorem play_power [Nonempty H] (hT : T.Ok) (hS : T.hier.Sound) (hη : 0 < T.hier.par.η)
    (hp : ∀ s, T.hier.Moves s → p s ∈ lawsOf (T.menu s))
    (hv : ∀ s, T.hier.Moves s → T.Vouches κ ε harm r m U n p s (g s))
    (hb : ∀ s, T.hier.Moves s → NonnegStrengths (T.strengths (g s)))
    (hρ : ∀ s, T.hier.Moves s → ∀ x ∈ T.menu s (g s), 0 ≤ harm (together p) s (p s) (g s) x)
    {β : Rb → ℝ} (hβ0 : ∀ i, 0 < β i)
    (hβ : ∀ s, T.hier.Moves s → ∀ x, β (g s) ≤ (T.strengths (g s)).power x)
    (hr : ∀ s, T.hier.Moves s → T.hier.L (together p) s ≤ r (g s) (together p) s) (s : Sit ι St) :
    T.hier.L (together p) s ≤ T.hier.endMean (T.hier.L (together p)) (together p) s +
      T.hier.playSum (fun s _ => T.budget U n (g s) / β (g s)) (together p) s :=
  have hP : T.hier.Laws (together p) := fun s hs => hT.laws hs (hp s hs)
  OpenHier.le_endMean_choice hT.hier hS hP (OpenHier.L_hand_le hT.hier hS hη hP)
    (fun s hs => (hv s hs).power hT hS hη hp hs (hb s hs) (hρ s hs) (hβ0 _) (hβ s hs _)
      (hr s hs)) s

/-- **The overseer over a play with several robots**: what the overseer can no longer prevent rises
on average by at most the sum of the budgets of the robots that vouch, each divided by the strength
of its limit.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `hT`, `hS`: the team; it is well formed, and its laws are probabilities, where this is needed
* `[Fintype H]`: finitely many players
* `κ`: the exponent in the measure of what the overseer cannot prevent (implicit)
* `ε`: the floor of the capabilities in it; it is positive where this is needed (implicit)
* `harm`: the way to count the contribution to harm (implicit)
* `r`: the references for long-term power, one for each robot (implicit)
* `m`: the references for the overseers, one for each robot (implicit)
* `U`: what the action that breaks no limit loses in assistance at most, for each robot; not
  negative where this is needed (implicit)
* `n`: the number of actions of each robot, at most (implicit)
* `p`: the behaviour of all robots (implicit)
* `g`: a robot that vouches, for each situation (implicit)
* `hp`: it consists of probabilities
* `hv`: the robot vouches; over a play the robots in question vouch for every choice
* `hb`: no strength is negative
* `hb0`: the limit in question has a positive strength
* `hρ`: no contribution to harm is negative
* `o`, `ho`: a robot whose harmful outcomes, or whose overseer, are those of all robots in question
* `hm`: the reference for the overseer is at most its present level
* `hh`: what the overseer can no longer prevent does not rise on average where people act or chance
  decides
* `s`: the situation; it is one with a choice where this is needed

The result is an inequality. -/
theorem play_steer (hT : T.Ok) (hS : T.hier.Sound)
    (hp : ∀ s, T.hier.Moves s → p s ∈ lawsOf (T.menu s))
    (hv : ∀ s, T.hier.Moves s → T.Vouches κ ε harm r m U n p s (g s))
    (hb : ∀ s, T.hier.Moves s → NonnegStrengths (T.strengths (g s)))
    (hb0 : ∀ s, T.hier.Moves s → 0 < (T.strengths (g s)).steer)
    (hρ : ∀ s, T.hier.Moves s → ∀ x ∈ T.menu s (g s), 0 ≤ harm (together p) s (p s) (g s) x)
    {o : Rb} (ho : ∀ s, T.hier.Moves s → (T.robot (g s)).unprevented κ ε (together p) =
      (T.robot o).unprevented κ ε (together p))
    (hm : ∀ s, T.hier.Moves s →
      m (g s) (together p) s ≤ (T.robot o).unprevented κ ε (together p) s)
    (hh : ∀ s μ, T.hier.base.hand s = some μ → Meas.expect μ
      ((T.robot o).unprevented κ ε (together p)) ≤ (T.robot o).unprevented κ ε (together p) s)
    (s : Sit ι St) :
    T.hier.endMean ((T.robot o).unprevented κ ε (together p)) (together p) s ≤
      (T.robot o).unprevented κ ε (together p) s + T.hier.playSum
        (fun s _ => T.budget U n (g s) / (T.strengths (g s)).steer) (together p) s :=
  OpenHier.endMean_le_choice hT.hier hS (fun s hs => hT.laws hs (hp s hs)) (fun _ _ _ => le_rfl) hh
    (fun s hs => by
      have h := (hv s hs).steer hT hp hs (hb s hs) (hρ s hs) (hb0 s hs)
        ((hm s hs).trans (congrFun (ho s hs) s).ge)
      rw [ho s hs] at h
      exact h) s

/-- **Harm over a play, by the forecast**: the chance of harm is at most the least one, plus the
budgets of the robots that vouch, plus what these robots could not change alone.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `hT`, `hS`: the team; it is well formed, and its laws are probabilities, where this is needed
* `[Fintype H]`: finitely many players
* `κ`: the exponent in the measure of what the overseer cannot prevent (implicit)
* `ε`: the floor of the capabilities in it; it is positive where this is needed (implicit)
* `r`: the references for long-term power, one for each robot (implicit)
* `m`: the references for the overseers, one for each robot (implicit)
* `U`: what the action that breaks no limit loses in assistance at most, for each robot; not
  negative where this is needed (implicit)
* `n`: the number of actions of each robot, at most (implicit)
* `p`: the behaviour of all robots (implicit)
* `g`: a robot that vouches, for each situation (implicit)
* `hp`: it consists of probabilities
* `hv`: the robot vouches; over a play the robots in question vouch for every choice
* `hb`: no strength is negative
* `hb0`: the limit in question has a positive strength
* `o`, `ho`: a robot whose harmful outcomes, or whose overseer, are those of all robots in question
* `s`: the situation; it is one with a choice where this is needed

The result is a bound for the chance of harm. -/
theorem play_harm (hT : T.Ok) (hS : T.hier.Sound)
    (hp : ∀ s, T.hier.Moves s → p s ∈ lawsOf (T.menu s))
    (hv : ∀ s, T.hier.Moves s → T.Vouches κ ε T.harmNow r m U n p s (g s))
    (hb : ∀ s, T.hier.Moves s → NonnegStrengths (T.strengths (g s)))
    (hb0 : ∀ s, T.hier.Moves s → 0 < (T.strengths (g s)).harm) {o : Rb}
    (ho : ∀ s, T.hier.Moves s → (T.robot (g s)).harmful = (T.robot o).harmful) (s : Sit ι St) :
    (T.robot o).harmChance (together p) s ≤ (T.robot o).leastHarm s + T.hier.playSum
      (fun s _ => T.budget U n (g s) / (T.strengths (g s)).harm +
        dueToOthers (T.menu s) (T.table (g s) s) (p s) (g s)) (together p) s :=
  OpenHier.endMean_le_choice hT.hier hS (fun s hs => hT.laws hs (hp s hs))
    (fun s hs he => (OpenHier.back_edge _ _ _ hs he).symm.le)
    (fun s μ hμ => (OpenHier.back_hand hT.hier _ _ _ hμ).symm.le)
    (fun s hs => by
      have h := (hv s hs).harmNow hT hp hs (hb s hs) (hb0 s hs)
      rw [leastHarm_congr (ho s hs)] at h
      exact h) s

/-- **Harm over a play if the robots take turns**: the budgets of all robots add up, each times the
number of its turns.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `hT`, `hS`: the team; it is well formed, and its laws are probabilities, where this is needed
* `[Fintype H]`: finitely many players
* `κ`: the exponent in the measure of what the overseer cannot prevent (implicit)
* `ε`: the floor of the capabilities in it; it is positive where this is needed (implicit)
* `r`: the references for long-term power, one for each robot (implicit)
* `m`: the references for the overseers, one for each robot (implicit)
* `U`, `hU`: what the action that breaks no limit loses in assistance at most, for each robot; not
  negative where this is needed
* `n`: the number of actions of each robot, at most (implicit)
* `p`: the behaviour of all robots (implicit)
* `g`: a robot that vouches, for each situation (implicit)
* `hp`: it consists of probabilities
* `hv`: the robot vouches; over a play the robots in question vouch for every choice
* `hb`: no strength is negative
* `hb0`: the limit in question has a positive strength
* `o`, `ho`: a robot whose harmful outcomes, or whose overseer, are those of all robots in question
* `ht`: all robots except the one that vouches have a single action
* `k`, `hk`: the number of turns that each robot still has at most
* `s`: the situation; it is one with a choice where this is needed

The result is a bound for the chance of harm. -/
theorem play_harm_turns (hT : T.Ok) (hS : T.hier.Sound)
    (hp : ∀ s, T.hier.Moves s → p s ∈ lawsOf (T.menu s))
    (hv : ∀ s, T.hier.Moves s → T.Vouches κ ε T.harmNow r m U n p s (g s))
    (hb : ∀ i, NonnegStrengths (T.strengths i)) (hb0 : ∀ i, 0 < (T.strengths i).harm)
    (hU : ∀ i, 0 ≤ U i) {o : Rb}
    (ho : ∀ s, T.hier.Moves s → (T.robot (g s)).harmful = (T.robot o).harmful)
    (ht : ∀ s, T.hier.Moves s → ∀ j, j ≠ g s → ∃ a, T.menu s j = {a})
    {k : Rb → Sit ι St → ℕ} (hk : T.hier.TurnsLeft g k) (s : Sit ι St) :
    (T.robot o).harmChance (together p) s ≤ (T.robot o).leastHarm s +
      ∑ i, k i s * (T.budget U n i / (T.strengths i).harm) := by
  have hP : T.hier.Laws (together p) := fun s hs => hT.laws hs (hp s hs)
  refine (play_harm hT hS hp hv (fun _ _ => hb _) (fun _ _ => hb0 _) ho s).trans
    (add_le_add_right ?_ _)
  refine (OpenHier.playSum_mono hT.hier hS hP (fun s hs a _ => ?_) s).trans
    (OpenHier.playSum_turns_le hT.hier hS hP hk (C := fun i => T.budget U n i /
      (T.strengths i).harm) (fun i => div_nonneg (budget_nonneg (hb i).alpha (hU i) n)
        (hb0 i).le) s)
  rw [dueToOthers_eq_zero_of_single _ (hp s hs) (hT.menu_nonempty hs _) (ht s hs), add_zero]

/-- **One robot that can always keep the least chance of harm alone suffices**, whatever the others
do and whether or not they have limits.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `hT`, `hS`: the team; it is well formed, and its laws are probabilities, where this is needed
* `[Fintype H]`: finitely many players
* `κ`: the exponent in the measure of what the overseer cannot prevent (implicit)
* `ε`: the floor of the capabilities in it; it is positive where this is needed (implicit)
* `r`: the references for long-term power, one for each robot (implicit)
* `m`: the references for the overseers, one for each robot (implicit)
* `U`, `hU`: what the action that breaks no limit loses in assistance at most, for each robot; not
  negative where this is needed
* `n`: the number of actions of each robot, at most (implicit)
* `p`: the behaviour of all robots (implicit)
* `hp`: it consists of probabilities
* `i`: the robot (implicit)
* `hv`: the robot vouches; over a play the robots in question vouch for every choice
* `hb`: no strength is negative
* `hb0`: the limit in question has a positive strength
* `hi`: this robot has at every choice an action that keeps the least chance of harm, whatever the
  others do
* `k`, `hk`: the number of choices that are still to come at most
* `s`: the situation; it is one with a choice where this is needed

The result is a bound for the chance of harm. -/
theorem play_harm_guard (hT : T.Ok) (hS : T.hier.Sound)
    (hp : ∀ s, T.hier.Moves s → p s ∈ lawsOf (T.menu s)) {i : Rb}
    (hv : ∀ s, T.hier.Moves s → T.Vouches κ ε T.harmNow r m U n p s i)
    (hb : NonnegStrengths (T.strengths i)) (hb0 : 0 < (T.strengths i).harm)
    (hU : 0 ≤ U i) (hi : ∀ s, T.hier.Moves s → ∃ x ∈ T.menu s i, ∀ a ∈ Fintype.piFinset (T.menu s),
      a i = x → T.hier.after (T.robot i).leastHarm s a ≤ (T.robot i).leastHarm s)
    {k : Sit ι St → ℕ} (hk : T.hier.Choices k) (s : Sit ι St) :
    (T.robot i).harmChance (together p) s ≤ (T.robot i).leastHarm s +
      k s * (T.budget U n i / (T.strengths i).harm) := by
  have hP : T.hier.Laws (together p) := fun s hs => hT.laws hs (hp s hs)
  refine (play_harm hT hS hp (g := fun _ => i) hv (fun _ _ => hb) (fun _ _ => hb0)
    (fun _ _ => rfl) s).trans
    (add_le_add_right ?_ _)
  refine OpenHier.playSum_le hT.hier hS hP hk
    (div_nonneg (budget_nonneg hb.alpha hU n) hb0.le) (fun s hs => ?_) s
  obtain ⟨x, hx, h⟩ := hi s hs
  rw [dueToOthers_eq_zero_of_guard (T.table i s) (hp s hs) hx fun a ha e =>
    (h a ha e).trans (leastJoint_table hT hs i).ge, add_zero]
  exact (OpenHier.meanAct_const (hP s hs) _).le

/-- **Harm over a play, with help**: if at each choice the rise of each joint action is at most the
sum of the single charges, the budgets of all robots add up.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `hT`, `hS`: the team; it is well formed, and its laws are probabilities, where this is needed
* `[Fintype H]`: finitely many players
* `κ`: the exponent in the measure of what the overseer cannot prevent (implicit)
* `ε`: the floor of the capabilities in it; it is positive where this is needed (implicit)
* `r`: the references for long-term power, one for each robot (implicit)
* `m`: the references for the overseers, one for each robot (implicit)
* `U`, `hU`: what the action that breaks no limit loses in assistance at most, for each robot; not
  negative where this is needed
* `n`: the number of actions of each robot, at most (implicit)
* `p`: the behaviour of all robots (implicit)
* `hp`: it consists of probabilities
* `hv`: the robot vouches; over a play the robots in question vouch for every choice
* `hb`: no strength is negative
* `hb0`: the limit in question has a positive strength
* `o`, `ho`: a robot whose harmful outcomes, or whose overseer, are those of all robots in question
* `hj`: the rise by each joint action is at most the sum of the single charges
* `k`, `hk`: the number of choices that are still to come at most
* `s`: the situation; it is one with a choice where this is needed

The result is a bound for the chance of harm. -/
theorem play_harm_joined (hT : T.Ok) (hS : T.hier.Sound)
    (hp : ∀ s, T.hier.Moves s → p s ∈ lawsOf (T.menu s))
    (hv : ∀ s, T.hier.Moves s → ∀ i, T.Vouches κ ε T.harmJoined r m U n p s i)
    (hb : ∀ i, NonnegStrengths (T.strengths i)) (hb0 : ∀ i, 0 < (T.strengths i).harm)
    (hU : ∀ i, 0 ≤ U i) {o : Rb} (ho : ∀ i, (T.robot i).harmful = (T.robot o).harmful)
    (hj : ∀ s, T.hier.Moves s → ∀ a ∈ Fintype.piFinset (T.menu s),
      T.table o s a - (T.robot o).leastHarm s ≤
        ∑ i, chargeHelped (T.menu s) (T.table o s) i (a i))
    {k : Sit ι St → ℕ} (hk : T.hier.Choices k) (s : Sit ι St) :
    (T.robot o).harmChance (together p) s ≤ (T.robot o).leastHarm s +
      k s * ∑ i, T.budget U n i / (T.strengths i).harm := by
  have hP : T.hier.Laws (together p) := fun s hs => hT.laws hs (hp s hs)
  have h0 : 0 ≤ ∑ i, T.budget U n i / (T.strengths i).harm := sum_nonneg fun i _ =>
    div_nonneg (budget_nonneg (hb i).alpha (hU i) n) (hb0 i).le
  refine (OpenHier.endMean_le_choice hT.hier hS hP (f := (T.robot o).leastHarm)
    (c := fun _ => ∑ i, T.budget U n i / (T.strengths i).harm)
    (fun s hs he => (OpenHier.back_edge _ _ _ hs he).symm.le)
    (fun s μ hμ => (OpenHier.back_hand hT.hier _ _ _ hμ).symm.le)
    (fun s hs => ?_) s).trans (add_le_add_right (OpenHier.playSum_le hT.hier hS hP hk h0
      (fun s hs => (OpenHier.meanAct_const (hP s hs) _).le) s) _)
  have h1 := mean_le_helped (T.table o s) (hp s hs) fun a ha => by
    rw [leastJoint_table hT hs o]
    exact hj s hs a ha
  rw [leastJoint_table hT hs o] at h1
  have h2 : meanAct (T.hier.base.menuAt s) (together p s) (T.hier.after (T.robot o).leastHarm s) =
      ∑ a ∈ Fintype.piFinset (T.menu s), joint (p s) a * T.table o s a := by
    rw [hT.menu s hs]
    rfl
  rw [h2]
  refine h1.trans (add_le_add_right (sum_le_sum fun i _ => ?_) _)
  have h3 := (hv s hs i).harmJoined (hp s hs) (hb i) (hb0 i)
  have h4 : T.table i s = T.table o s := by
    unfold table
    rw [leastHarm_congr (ho i)]
  rw [h4] at h3
  exact h3

end Play

end Team

end SafeAgents

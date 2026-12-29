import Trial.Rules.HierHours
import Trial.Rules.HierTeamBeside

/-!
# Several robots, each with an account in hours

A robot can pay for the loss of long-term power in units of the present lack of power, so that its
account holds a time (`OpenHier.KeepsAccount.hours_le` in `Trial/Rules/HierHours.lean`). Here
several robots choose at the same time, and each has such accounts of its own
(`notes/proposed-rule.md`, Section 9.11).

* **`Team.Thrifty.hours`**: the sum over the play exceeds the one of the arrangement by at most a
  bound on the units times what the accounts of all robots together hold. So the hours add up.
-/

namespace SafeAgents

open Hierarchy Constrained Finset

namespace Team

variable {H A Rb Act B Γ Θ ι J : Type} {St : ι → Type} {T : Team H A Rb Act B Γ Θ ι St}
  [Fintype Rb] [DecidableEq Rb] [DecidableEq Act]

/-- **The accounts of several robots in hours add up**: each robot pays for its share in what a
    joint
action adds to the sum over the play, divided by a unit that depends on the situation, for example
the present lack of power. Then the sum exceeds the one of the arrangement by at most the greatest
unit times what all accounts together hold, for any number of choices.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the players, their actions, the robots, the
  actions of one robot, the parts of a proposal (tasks of an overseer, present goals, types of the
  principal), the names of the models, the names of the limits, the states of each model (implicit)
* `T`: the team (implicit)
* `[Fintype Rb]`, `[Fintype J]`: finitely many robots and limits
* `[DecidableEq Rb]`, `[DecidableEq Act]`: equality of robots and of actions is decided
* `hT`: the team is well formed
* `[Nonempty Rb]`: at least one robot
* `hS`: the signs of the metric, and all chances are probabilities
* `c`, `hc`: what a play adds up for each limit; later parts count at most fully
* `d`, `hd`: the arrangement: the part of each robot in every situation; it is available
* `u`, `hu`: the unit of each limit in each situation: a positive number, at most `b`
* `b`, `hb`: a bound on the units of each limit, not negative
* `w`: what speaks for an action of a robot apart from the limits (implicit)
* `K`: how strongly each robot reads each of its accounts (implicit)
* `q`, `h`: what each robot does, given its own accounts: the soft choice with these accounts
* `U`, `n`, `hw`: no action is liked more than the arranged part by more than `U`, and there are at
  most `n` actions
* `C`, `hC`, `hK`: a budget of one choice for each robot; its constants are greater
* `j`: one of the limits
* `s`: the situation
* `m`, `hm`: what the accounts hold, positive numbers

The result is an inequality. -/
theorem Thrifty.hours [Fintype J] [Nonempty Rb] (hT : T.Ok) (hS : T.hier.Sound)
    {c : J → OpenHier.Tally ι St (Rb → Act)}
    (hc : ∀ j D, 0 ≤ D → 0 ≤ (c j).fade D ∧ (c j).fade D ≤ 1) {d : Sit ι St → Rb → Act}
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) {u : J → Sit ι St → ℝ} {b : J → ℝ}
    (hu : ∀ j s, T.hier.Moves s → 0 < u j s ∧ u j s ≤ b j) (hb : ∀ j, 0 ≤ b j)
    {w : Rb → (J → ℝ) → Sit ι St → Act → ℝ} {K : Rb → J → ℝ}
    {q : Rb → (J → ℝ) → Sit ι St → Act → ℝ} {U C : Rb → ℝ} {n : Rb → ℕ}
    (h : T.Thrifty w (fun j => T.share d fun s a => T.hier.excess (c j) d s a / u j s) K q)
    (hw : T.WishesWithin d w U n) (hC : ∀ i, IsBudget (U i) (n i) (C i))
    (hK : ∀ i j, C i < K i j) (j : J) (s : Sit ι St) {m : Rb → J → ℝ} (hm : ∀ i j, 0 < m i j) :
    T.hier.total (c j)
        (T.payEach (fun j => T.share d fun s a => T.hier.excess (c j) d s a / u j s) q) (withOwn q)
          s m ≤ T.hier.planned (c j) d s + b j * ∑ i, m i j :=
  ((h.keeps_sum hT (freeParts_share hT d _) hw hC hK j).mono
    (y' := fun _ s a => T.hier.excess (c j) d s a / u j s) fun _ s _ hs a ha =>
      le_sum_share hT hs (hd s hs)
        (by rw [OpenHier.excess_plan hT.hier hs (hd s hs), zero_div]) ha).hours_le hT.hier hS (hc j)
          (hb j) (hu j) s m hm

end Team

end SafeAgents

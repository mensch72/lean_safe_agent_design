import SafeAgents.Rules.HierProposal
import SafeAgents.Steer.SequentialAux
import Trial.Rules.ProposalRange

/-!
# Counting only whether the robot can be stopped

The measure `M` of the proposed rule asks of some given sets of end states how surely the overseer
can keep the play out of each. Another version counts only whether the overseer can switch the robot
off. In the present definitions it is the case of one set, ‘the robot was not stopped’, where the
end state shows whether it was. This file compares the two versions, in rounds and on hierarchies of
models.

* **`Proposal.canPrevent_anti`**, **`HierProposal.canPrevent_anti`**: the smaller a set is, the more
  surely it can be prevented.
* **`Proposal.stop_le_iff`**, **`HierProposal.stop_le_iff`**: a set can everywhere be prevented at
  least as surely as the robot can be stopped if and only if a stopped robot never ends in it.
* **`Proposal.unprevented_le_stopOnly`**, **`HierProposal.unprevented_le_stopOnly`**: if a stopped
  robot ends in none of `k` sets, `M` is at most `k` times the measure that counts only whether the
  robot can be stopped (`stopOnly`). So `M` is 0 where the robot can be stopped for sure.

`Trial/Rules/VersionsStoppedExample.lean` has examples of both differences.
-/

namespace SafeAgents

open Hierarchy Constrained
open Responsibility (lmax lmax_mono)

/-! ### What a capability costs -/

/-- An end that lies in the smaller of two sets is prevented in neither.

* `b`, `b'`, `h`: whether the end lies in the smaller set, and whether it lies in the greater one

The result is an inequality of the two chances, 0 or 1. -/
theorem endChance_anti {b b' : Bool} (h : b = true → b' = true) :
    (if b' = true then (0 : ℝ) else 1) ≤ if b = true then 0 else 1 := by
  cases b <;> cases b' <;> simp at h ⊢

/-- What cannot be prevented costs less, the greater the capability is.

* `κ`: the exponent
* `ε`, `hε`: the floor of the capabilities, a positive number
* `x`, `y`, `h`: two capabilities, the first one not greater

The result is an inequality of the two costs. -/
theorem lackCost_anti (κ : ℕ) {ε : ℝ} (hε : 0 < ε) {x y : ℝ} (h : x ≤ y) :
    (max ε y)⁻¹ ^ κ - 1 ≤ (max ε x)⁻¹ ^ κ - 1 := by
  have hx : 0 < max ε x := hε.trans_le (le_max_left _ _)
  have hy : 0 < max ε y := hε.trans_le (le_max_left _ _)
  exact sub_le_sub_right (pow_le_pow_left₀ (inv_nonneg.2 hy.le)
    (inv_anti₀ hx (max_le_max_left ε h)) κ) 1

/-- The costs of several capabilities, compared with one that is at most as great as each.

* `X`: the names of the capabilities (implicit)
* `κ`: the exponent
* `ε`, `hε`: the floor of the capabilities, a positive number
* `l`: the list of the names
* `q`: the capabilities
* `x`, `h`: a number that is at most each of them

The result is that the deficit is at most the number of the capabilities times the cost of `x`. -/
theorem deficit_le_stop {X : Type} (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (l : List X) (q : X → ℝ) {x : ℝ}
    (h : ∀ c ∈ l, x ≤ q c) :
    Steerability.deficit κ (l.map fun c => max ε (q c)) ≤
      l.length * ((max ε x)⁻¹ ^ κ - 1) := by
  unfold Steerability.deficit
  rw [List.map_map]
  refine (List.sum_le_length_nsmul _ ((max ε x)⁻¹ ^ κ - 1) fun y hy => ?_).trans ?_
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
    exact lackCost_anti κ hε (h c hc)
  · rw [List.length_map, nsmul_eq_mul]

/-! ### In rounds -/

namespace Constrained.Proposal

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

variable {D : Proposal n St Ar Ah Γ Θ} {π : St → FinDist ℝ Ar}

/-- At the end a cell is prevented exactly if the play is not in it.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: as in `Proposal` (implicit)
* `D`: the data (implicit)
* `c`: the cell
* `π`: the robot's policy
* `s`, `hs`: a terminal state

The result is an equation. -/
theorem canPrevent_done (c : St → Bool) (π : St → FinDist ℝ Ar) {s : St}
    (hs : D.model.terminal s = true) : D.canPrevent c π s = if c s then 0 else 1 := by
  refine (below_eq _ _ _).trans ?_
  simp only [hs, ite_true]

/-- **The smaller a set is, the more surely it can be prevented.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: as in `Proposal` (implicit)
* `D`, `hD`: the data and their laws
* `π`, `hπ`: a policy of the robot
* `c`, `c'`, `h`: two cells; the first one is a part of the second one, as far as end states go
* `s`: the state

The result is that the first cell can be prevented at least as surely as the second one. -/
theorem canPrevent_anti (hD : D.Ok) (hπ : IsPolicy D.model.robotMenu π) {c c' : St → Bool}
    (h : ∀ s, D.model.terminal s = true → c s = true → c' s = true) (s : St) :
    D.canPrevent c' π s ≤ D.canPrevent c π s := by
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    cases hs : D.model.terminal s with
    | true =>
      rw [canPrevent_done c' π hs, canPrevent_done c π hs]
      exact endChance_anti (h s hs)
    | false =>
      have e : ∀ d : St → Bool, D.canPrevent d π s = lmax (fun x => (π s).expect fun a =>
          (nextLaw D.model (D.overruled x) s a).expect fun s' =>
            if D.model.rank s' < D.model.rank s then D.canPrevent d π s' else 0)
          (D.model.humanMenu D.overseer s) := fun d => by
        refine (below_eq _ _ _).trans ?_
        simp only [hs, Bool.false_eq_true, ite_false]
        rfl
      have hP := (hπ s).2 (hD.wf.form.robotMenu_ok s hs).1
      rw [e c', e c]
      refine lmax_mono _ (hD.wf.form.humanMenu_ok s hs D.overseer).1 fun x hx => ?_
      refine Steerability.expect_mono_of_charges _ hP.1 _ _ fun a ha => ?_
      refine Steerability.expect_mono_of_charges _ (overruled_next hD hs hx ((hπ s).1 a ha)).1 _ _
        fun s' _ => ?_
      split_ifs with h'
      · exact ih _ h' s' rfl
      · exact le_rfl

/-- **The version that counts only whether the robot can be stopped**: the one cell to be prevented
is ‘the robot was not stopped’.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: as in `Proposal` (implicit)
* `D`: the data
* `stopped`: the end states in which the robot was stopped

The result is the data with this cell in the place of the given ones. -/
def stopOnly (D : Proposal n St Ar Ah Γ Θ) (stopped : St → Bool) : Proposal n St Ar Ah Γ Θ :=
  { D with cells := [fun s => !stopped s] }

/-- What this version counts.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: as in `Proposal` (implicit)
* `D`: the data
* `stopped`: the end states in which the robot was stopped
* `κ`, `ε`: the exponent and the floor
* `π`: the robot's policy
* `s`: the state

The result is an equation: the cost of the greatest chance to have the robot stopped. -/
theorem unprevented_stopOnly (D : Proposal n St Ar Ah Γ Θ) (stopped : St → Bool) (κ : ℕ) (ε : ℝ)
    (π : St → FinDist ℝ Ar) (s : St) : (D.stopOnly stopped).unprevented κ ε π s =
      (max ε (D.canPrevent (fun s => !stopped s) π s))⁻¹ ^ κ - 1 := add_zero _

/-- **A set can be prevented at least as surely as the robot can be stopped if and only if a stopped
robot does not end in it.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: as in `Proposal` (implicit)
* `D`, `hD`: the data and their laws
* `π`, `hπ`: a policy of the robot
* `stopped`: the end states in which the robot was stopped
* `c`: the cell

The result is an equivalence. On the left the comparison is made in every state; on the right only
end states are read, and the policy does not matter. -/
theorem stop_le_iff (hD : D.Ok) (hπ : IsPolicy D.model.robotMenu π) (stopped c : St → Bool) :
    (∀ s, D.canPrevent (fun s => !stopped s) π s ≤ D.canPrevent c π s) ↔
      ∀ s, D.model.terminal s = true → stopped s = true → c s = false := by
  constructor
  · intro h s hs hst
    have h1 := h s
    rw [canPrevent_done _ π hs, canPrevent_done _ π hs, hst] at h1
    cases hc : c s with
    | false => rfl
    | true =>
      rw [hc] at h1
      norm_num at h1
  · intro h s
    refine canPrevent_anti hD hπ (fun s' hs' hc => ?_) s
    cases hst : stopped s' with
    | false => rfl
    | true => exact absurd ((h s' hs' hst).symm.trans hc) Bool.false_ne_true

/-- **If a stopped robot ends in none of the sets, `M` is at most their number times the measure
that counts only whether the robot can be stopped.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: as in `Proposal` (implicit)
* `D`, `hD`: the data and their laws
* `π`, `hπ`: a policy of the robot
* `stopped`, `h`: the end states in which the robot was stopped; none of them is in a cell
* `κ`: the exponent
* `ε`, `hε`: the floor, a positive number
* `s`: the state

The result is an inequality. -/
theorem unprevented_le_stopOnly (hD : D.Ok) (hπ : IsPolicy D.model.robotMenu π)
    {stopped : St → Bool}
    (h : ∀ c ∈ D.cells, ∀ s, D.model.terminal s = true → stopped s = true → c s = false) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (s : St) :
    D.unprevented κ ε π s ≤ D.cells.length * (D.stopOnly stopped).unprevented κ ε π s := by
  rw [unprevented_stopOnly]
  exact deficit_le_stop κ hε D.cells _ fun c hc => (stop_le_iff hD hπ stopped c).2 (h c hc) s

end Constrained.Proposal

/-! ### On a hierarchy of models -/

namespace HierProposal

variable {H A Ar B Γ Θ ι : Type} {St : ι → Type} {D : HierProposal H A Ar B Γ Θ ι St}

variable (D) in
/-- **Weights are not negative**: those of the hand-overs, and those of the moves under an order.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data

The result is a proposition. -/
structure OrderSigns : Prop where
  /-- the laws of the hand-overs have weights of at least 0

  * `s`, `μ`: a situation where a hand-over is due, and its law -/
  hand : ∀ s μ, D.hier.base.hand s = some μ → Meas.NonNeg μ
  /-- the laws of the moves under an order have weights of at least 0

  * `i`, `x`: a model and its state
  * `a`, `b`: the robot's action and the order -/
  order : ∀ i x a b, Meas.NonNeg (D.ordered i x a b)

/-- **The smaller a set is, the more surely it can be prevented.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`, `hN`, `hO`: the data, the laws of the hierarchy, and the signs of the weights
* `p`, `hp`: a policy of the robot; its weights are not negative
* `c`, `c'`, `h`: two cells; the first one is a part of the second one, as far as settled situations
  at the edge go
* `s`: the situation

The result is that the first cell can be prevented at least as surely as the second one. -/
theorem canPrevent_anti (hN : D.hier.Ok) (hO : D.OrderSigns) {p : Sit ι St → Ar → ℝ}
    (hp : ∀ s, D.hier.Moves s → ∀ a, 0 ≤ p s a) {c c' : Sit ι St → Bool}
    (h : ∀ s, D.hier.base.hand s = none → D.hier.base.atEdge s = true → c s = true → c' s = true)
    (s : Sit ι St) : D.canPrevent c' p s ≤ D.canPrevent c p s := by
  induction hk : D.hier.base.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hk
    unfold canPrevent at ih ⊢
    cases hμ : D.hier.base.hand s with
    | some μ =>
      rw [OpenHier.back_hand hN _ _ p hμ, OpenHier.back_hand hN _ _ p hμ]
      exact Meas.expect_mono (hO.hand s μ hμ) fun s' hs' => ih _ (hN.hand s μ hμ s' hs') s' rfl
    | none =>
      cases he : D.hier.base.atEdge s with
      | true =>
        rw [OpenHier.back_edge _ _ p hμ he, OpenHier.back_edge _ _ p hμ he]
        exact endChance_anti (h s hμ he)
      | false =>
        rw [OpenHier.back_move _ _ p ⟨hμ, he⟩, OpenHier.back_move _ _ p ⟨hμ, he⟩]
        by_cases h0 : D.ordersAt s = []
        · have e : ∀ f : B → ℝ, lmax f [] = 0 := fun _ => rfl
          rw [h0, e, e]
        · refine lmax_mono _ h0 fun x _ => Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left ?_ (hp s ⟨hμ, he⟩ a)
          cases s with
          | nil => exact absurd he (by simp [atEdge])
          | cons ix up =>
            refine Meas.expect_mono (hO.order ix.1 ix.2 a x) fun m _ => ?_
            dsimp only
            split_ifs with h'
            · exact ih _ h' _ rfl
            · exact le_rfl

/-- **The version that counts only whether the robot can be stopped**: the one cell to be prevented
is ‘the robot was not stopped’.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `stopped`: the situations at the edge in which the robot was stopped

The result is the data with this cell in the place of the given ones. -/
def stopOnly (D : HierProposal H A Ar B Γ Θ ι St) (stopped : Sit ι St → Bool) :
    HierProposal H A Ar B Γ Θ ι St := { D with cells := [fun s => !stopped s] }

/-- What this version counts.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `stopped`: the situations at the edge in which the robot was stopped
* `κ`, `ε`: the exponent and the floor
* `p`: the policy
* `s`: the situation

The result is an equation: the cost of the greatest chance to have the robot stopped. -/
theorem unprevented_stopOnly (D : HierProposal H A Ar B Γ Θ ι St) (stopped : Sit ι St → Bool)
    (κ : ℕ) (ε : ℝ) (p : Sit ι St → Ar → ℝ) (s : Sit ι St) :
    (D.stopOnly stopped).unprevented κ ε p s =
      (max ε (D.canPrevent (fun s => !stopped s) p s))⁻¹ ^ κ - 1 := add_zero _

/-- **A set can be prevented at least as surely as the robot can be stopped if and only if a stopped
robot does not end in it.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`, `hN`, `hO`: the data, the laws of the hierarchy, and the signs of the weights
* `p`, `hp`: a policy of the robot; its weights are not negative
* `stopped`: the situations at the edge in which the robot was stopped
* `c`: the cell

The result is an equivalence. On the left the comparison is made in every situation; on the right
only settled situations at the edge are read, and the policy does not matter. -/
theorem stop_le_iff (hN : D.hier.Ok) (hO : D.OrderSigns) {p : Sit ι St → Ar → ℝ}
    (hp : ∀ s, D.hier.Moves s → ∀ a, 0 ≤ p s a) (stopped c : Sit ι St → Bool) :
    (∀ s, D.canPrevent (fun s => !stopped s) p s ≤ D.canPrevent c p s) ↔
      ∀ s, D.hier.base.hand s = none → D.hier.base.atEdge s = true → stopped s = true →
        c s = false := by
  constructor
  · intro h s hμ he hst
    have h1 := h s
    unfold canPrevent at h1
    rw [OpenHier.back_edge _ _ p hμ he, OpenHier.back_edge _ _ p hμ he] at h1
    simp only [hst] at h1
    cases hc : c s with
    | false => rfl
    | true =>
      rw [hc] at h1
      norm_num at h1
  · intro h s
    refine canPrevent_anti hN hO hp (fun s' hμ he hc => ?_) s
    cases hst : stopped s' with
    | false => rfl
    | true => exact absurd ((h s' hμ he hst).symm.trans hc) Bool.false_ne_true

/-- **If a stopped robot ends in none of the sets, `M` is at most their number times the measure
that counts only whether the robot can be stopped.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`, `hN`, `hO`: the data, the laws of the hierarchy, and the signs of the weights
* `p`, `hp`: a policy of the robot; its weights are not negative
* `stopped`, `h`: the situations at the edge in which the robot was stopped; none is in a cell
* `κ`: the exponent
* `ε`, `hε`: the floor, a positive number
* `s`: the situation

The result is an inequality. -/
theorem unprevented_le_stopOnly (hN : D.hier.Ok) (hO : D.OrderSigns) {p : Sit ι St → Ar → ℝ}
    (hp : ∀ s, D.hier.Moves s → ∀ a, 0 ≤ p s a) {stopped : Sit ι St → Bool}
    (h : ∀ c ∈ D.cells, ∀ s, D.hier.base.hand s = none → D.hier.base.atEdge s = true →
      stopped s = true → c s = false) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (s : Sit ι St) :
    D.unprevented κ ε p s ≤ D.cells.length * (D.stopOnly stopped).unprevented κ ε p s := by
  rw [unprevented_stopOnly]
  exact deficit_le_stop κ hε D.cells _ fun c hc =>
    (stop_le_iff hN hO hp stopped c).2 (h c hc) s

end HierProposal

end SafeAgents

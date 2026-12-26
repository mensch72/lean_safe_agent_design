import Trial.Rules.Losses
import Trial.Rules.ProposalPlus

/-!
# The proposed rule with several overseers

In `Trial/Rules/Proposal.lean` one human, the overseer, can stop the robot, and `M(s)` measures what
this overseer cannot prevent. Let now several humans `o` be overseers, and let `M_o(s)` be the
measure for each of them (`Proposal.unpreventedBy`): what `o` cannot prevent alone, if all others
act as the model predicts. An action changes these numbers. The change for `o` is

    x_o = E[M_o(s') | s,a] − m_o(s),

with a level `m_o(s)` for each overseer (`Proposal.overseerLoss`).

**Versions.** Three ways to charge for a list of changes stand side by side in
`Trial/Rules/Losses.lean`: each loss for itself, only the greatest loss, and the sum of the changes.
The first two are further costs of the rule. The third one is the old rule with the weighted sum
`Σ_o w_o·M_o` in the place of `M` (`netLoss_overseers`). Two more versions, "one is enough" and
"together", are other measures `M`, and stand in `Trial/Rules/OverseersGroup.lean`.

**Results.**

* `overseers_exactly_one`: for every charge, exactly one behaviour follows the rule, if the levels
  read later choices only, as the least level does (`Proposal.leastLevel`).
* `Held.play_overseer`: a bound over a play for each single overseer. If the charge is at least `K`
  for each unit that `o` loses, if some action keeps everything at every state, and if the level of
  `o` is at most the present value of `M_o`, then after `k` choices `M_o` is on average at most
  `M_o(s) + k·C/K`. This covers the first two versions (`Held.play_each`, `Held.play_greatest`).
* For the sum of the changes only the weighted sum is bounded (`Proposal.Held.play_steer`). A single
  overseer may lose everything: see the example in `Trial/Rules/OverseersExample.lean`.

The versions stand side by side; nothing is adopted (rulings 91, 109 and 119).

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

namespace Proposal

variable (D : Proposal n St Ar Ah Γ Θ)

/-- **The data with another overseer.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `o`: the human who can stop the robot now

The result is the data; everything else is as before. -/
def watchedBy (o : Fin n) : Proposal n St Ar Ah Γ Θ := { D with overseer := o }

/-- **`M_o(s)`, what one overseer cannot prevent**, if all others act as the model predicts.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `κ`, `ε`: the exponent and the floor of the capabilities, as in `Proposal.unprevented`
* `o`: the overseer
* `π`: the robot's policy
* `s`: the state

The result is a real number. -/
noncomputable def unpreventedBy (κ : ℕ) (ε : ℝ) (o : Fin n) (π : St → FinDist ℝ Ar) (s : St) : ℝ :=
  (D.watchedBy o).unprevented κ ε π s

/-- the measure for the overseer of the data is the old one.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `κ`, `ε`: the exponent and the floor

The result is the equation. -/
theorem unpreventedBy_overseer (κ : ℕ) (ε : ℝ) :
    D.unpreventedBy κ ε D.overseer = D.unprevented κ ε := rfl

/-- **What each overseer loses by an action**: the expected value of `M_o` at the next state less
the level `m_o(s)`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `κ`, `ε`: the exponent and the floor
* `m`: the level for each overseer, for a policy and a state
* `π`: the robot's policy
* `s`: the state
* `a`: the action

The result is a number for each human; a negative one is a gain. -/
noncomputable def overseerLoss (κ : ℕ) (ε : ℝ) (m : (St → FinDist ℝ Ar) → St → Fin n → ℝ)
    (π : St → FinDist ℝ Ar) (s : St) (a : Ar) : Fin n → ℝ :=
  fun o => D.after (D.unpreventedBy κ ε o π) s a - m π s o

/-- **The least level for each overseer**: the least expected value of `M_o` after an action.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `κ`, `ε`: the exponent and the floor
* `π`: the robot's policy; only the later choices are read
* `s`: the state
* `o`: the overseer

The result is a real number. The least values for two overseers may belong to different actions. -/
noncomputable def leastLevel (κ : ℕ) (ε : ℝ) (π : St → FinDist ℝ Ar) (s : St) (o : Fin n) : ℝ :=
  D.capLeast (D.unpreventedBy κ ε o) π s

variable {D}

/-- what one overseer cannot prevent reads the choices from the state on.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `κ`, `ε`, `o`: the exponent, the floor and the overseer
* `π`, `π'`, `s`, `h`: two policies that agree at the state and at every state of lower rank

The result is that both values agree. -/
theorem unpreventedBy_reads (κ : ℕ) (ε : ℝ) (o : Fin n) {π π' : St → FinDist ℝ Ar} {s : St}
    (h : ∀ s', D.model.rank s' < D.model.rank s ∨ s' = s → π s' = π' s') :
    D.unpreventedBy κ ε o π s = D.unpreventedBy κ ε o π' s :=
  unprevented_reads (D := D.watchedBy o) κ ε h

/-- **The least levels read later choices only.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `hD`: the laws of the data
* `κ`, `ε`, `o`: the exponent, the floor and the overseer

The result is `Later`. -/
theorem leastLevel_later (hD : D.Ok) (κ : ℕ) (ε : ℝ) (o : Fin n) :
    D.Later fun π s => D.leastLevel κ ε π s o := fun _ _ _ _ _ hs h =>
  Responsibility.lmin_congr _ fun _ ha => after_reads hD hs ha fun _ hs' =>
    unpreventedBy_reads κ ε o fun s'' h' => h s'' (h'.elim (fun e => e.trans hs') fun e => e ▸ hs')

/-- **The charge for what the overseers lose reads later choices only.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `hD`: the laws of the data
* `κ`, `ε`: the exponent and the floor
* `m`, `hm`: the levels, and what they read
* `C`: the charge, for example `eachLoss b`

The result is `CostLater`. -/
theorem overseers_later (hD : D.Ok) (κ : ℕ) (ε : ℝ) {m : (St → FinDist ℝ Ar) → St → Fin n → ℝ}
    (hm : ∀ o, D.Later fun π s => m π s o) (C : (Fin n → ℝ) → ℝ) :
    D.CostLater fun π s a => C (D.overseerLoss κ ε m π s a) := by
  have h : ∀ o, D.CostLater fun π s a => D.overseerLoss κ ε m π s a o := fun o =>
    excess_later (M := D.unpreventedBy κ ε o) (m := fun π s => m π s o) hD
      (fun _ _ _ _ _ h => unpreventedBy_reads κ ε o h) (hm o)
  exact CostLater.comp h C

/-- **Exactly one behaviour follows the rule with several overseers**, for every charge.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`: equality in `St` can be decided
* `D`, `hD`: the data and their laws
* `b`: how strongly the other parts count
* `v`, `hv`, `hr`, `hc`: the versions, and what their measures and levels read
* `κ`, `ε`: the exponent and the floor
* `m`, `hm`: the levels of the overseers, and what they read
* `C`: the charge for what they lose

The result is a behaviour that follows the rule, and every other one agrees with it at every state
that is not terminal. -/
theorem overseers_exactly_one [DecidableEq St] (hD : D.Ok) (b : Strengths) {v : Versions St Ar}
    (hv : v.Fits D) (hr : D.Later v.ref) (hc : D.Later v.cap) (κ : ℕ) (ε : ℝ)
    {m : (St → FinDist ℝ Ar) → St → Fin n → ℝ} (hm : ∀ o, D.Later fun π s => m π s o)
    (C : (Fin n → ℝ) → ℝ) :
    ∃ p, D.ObeysWith b v (fun π s a => C (D.overseerLoss κ ε m π s a)) p ∧
      ∀ p', D.ObeysWith b v (fun π s a => C (D.overseerLoss κ ε m π s a)) p' →
        ∀ s, D.model.terminal s = false → p' s = p s :=
  with_exactly_one hD b hv hr hc (overseers_later hD κ ε hm C)

/-! ### Bounds over a play -/

variable {b : Strengths} {v : Versions St Ar} {p : St → Ar → ℝ}

/-- **What one overseer cannot prevent stays bounded**, if the charge is at least `K` for each unit
that this overseer loses.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `b`: the factors of the rule (implicit)
* `v`: the versions: reference, level and contribution to harm (implicit)
* `p`: a number for every state and action of the robot (implicit)
* `C`, `K`, `hK`, `o`, `hC`: the charge, and the strength with which it counts the loss of `o`
* `κ`, `ε`, `m`: the exponent, the floor and the levels
* `hH`, `hρ`: the setting, for the rule with the charge as a further cost; no contribution to harm
  is negative
* `U`, `hU`, `N`, `hN`: the bounds of one choice
* `h`: at every state that is not terminal some action keeps everything, for all overseers
* `hm`: the level of `o` is at most the present value of `M_o`
* `k`, `s`: the number of choices and the start state

The result: after `k` choices `M_o` is on average at most `M_o(s) + k·(α·U + log N)/K`. -/
theorem Held.play_overseer {C : (Fin n → ℝ) → ℝ} {K : ℝ} (hK : 0 < K) {o : Fin n}
    (hC : ∀ x : Fin n → ℝ, K * max 0 (x o) ≤ C x) {κ : ℕ} {ε : ℝ}
    {m : (St → FinDist ℝ Ar) → St → Fin n → ℝ}
    (hH : D.Held b.plus (v.plus b.harm fun π s a => C (D.overseerLoss κ ε m π s a)) p)
    (hρ : ∀ s, D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s,
      0 ≤ b.harm * v.harm (D.policy p) s a) {U : ℝ} (hU : 0 ≤ U) {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ s, D.model.terminal s = false →
      ∃ a, D.KeepsAll (v.plus b.harm fun π s a => C (D.overseerLoss κ ε m π s a))
        (D.policy p) U N s a)
    (hm : ∀ s, m (D.policy p) s o ≤ D.unpreventedBy κ ε o (D.policy p) s) (k : ℕ) (s : St) :
    laterOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint)
      (D.unpreventedBy κ ε o (D.policy p)) k s ≤
        D.unpreventedBy κ ε o (D.policy p) s + k * ((b.alpha * U + Real.log N) / K) :=
  hH.play_change hρ hU hN h hK hm (fun s _ a _ =>
    (mul_le_mul_of_nonneg_left (le_max_right 0 _) hK.le).trans
      (hC (D.overseerLoss κ ε m (D.policy p) s a))) k s

/-- **Each loss for itself: every overseer keeps their means**, up to the budget.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `b`: the factors of the rule (implicit)
* `v`: the versions: reference, level and contribution to harm (implicit)
* `p`: a number for every state and action of the robot (implicit)
* `κ`, `N`: a natural number (implicit)
* `ε`, `U`: a number (implicit)
* `m`: the level for each overseer, for a policy and a state (implicit)
* `k`: a natural number
* `s`: the state
* `hU`, `hN`: `0 ≤ U`; `1 ≤ N`
* `hH`: `D.Held b.plus (v.plus b.harm fun π s a ↦ Constrained.eachLoss w (D.overseerLoss κ ε m π s
  a)) p`
* `hρ`: `∀ (s : St), D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s, 0 ≤ b.harm * v.harm
  (D.policy p) s a`
* `h`: `∀ (s : St), D.model.terminal s = false → ∃ a, D.KeepsAll (v.plus b.harm fun π s a ↦
  Constrained.eachLoss w (D.overseerLoss κ ε m π s a)) (D.policy p) U N s a`
* `hm`: `∀ (s : St), m (D.policy p) s o ≤ D.unpreventedBy κ ε o (D.policy p) s`
* `w`, `hw`, `o`, `ho`: the strengths, none negative, and an overseer who counts
* the other arguments: as in `Held.play_overseer`, with the charge `eachLoss w`

The result: after `k` choices `M_o` is on average at most `M_o(s) + k·(α·U + log N)/w_o`. -/
theorem Held.play_each {w : Fin n → ℝ} (hw : ∀ o, 0 ≤ w o) {o : Fin n} (ho : 0 < w o) {κ : ℕ}
    {ε : ℝ} {m : (St → FinDist ℝ Ar) → St → Fin n → ℝ}
    (hH : D.Held b.plus (v.plus b.harm fun π s a => eachLoss w (D.overseerLoss κ ε m π s a)) p)
    (hρ : ∀ s, D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s,
      0 ≤ b.harm * v.harm (D.policy p) s a) {U : ℝ} (hU : 0 ≤ U) {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ s, D.model.terminal s = false →
      ∃ a, D.KeepsAll (v.plus b.harm fun π s a => eachLoss w (D.overseerLoss κ ε m π s a))
        (D.policy p) U N s a)
    (hm : ∀ s, m (D.policy p) s o ≤ D.unpreventedBy κ ε o (D.policy p) s) (k : ℕ) (s : St) :
    laterOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint)
      (D.unpreventedBy κ ε o (D.policy p)) k s ≤
        D.unpreventedBy κ ε o (D.policy p) s + k * ((b.alpha * U + Real.log N) / w o) :=
  hH.play_overseer ho (fun x => Finset.single_le_sum (f := fun o => w o * max 0 (x o))
    (fun o _ => mul_nonneg (hw o) (le_max_left _ _)) (Finset.mem_univ o)) hρ hU hN h hm k s

/-- **The greatest loss only: every overseer keeps their means**, up to the budget.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `b`: the factors of the rule (implicit)
* `v`: the versions: reference, level and contribution to harm (implicit)
* `p`: a number for every state and action of the robot (implicit)
* `κ`, `N`: a natural number (implicit)
* `ε`, `U`: a number (implicit)
* `m`: the level for each overseer, for a policy and a state (implicit)
* `k`: a natural number
* `s`: the state
* `hU`, `hN`: `0 ≤ U`; `1 ≤ N`
* `hH`: `D.Held b.plus (v.plus b.harm fun π s a ↦ Constrained.greatestLoss w (D.overseerLoss κ ε m π
  s a)) p`
* `hρ`: `∀ (s : St), D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s, 0 ≤ b.harm * v.harm
  (D.policy p) s a`
* `h`: `∀ (s : St), D.model.terminal s = false → ∃ a, D.KeepsAll (v.plus b.harm fun π s a ↦
  Constrained.greatestLoss w (D.overseerLoss κ ε m π s a)) (D.policy p) U N s a`
* `hm`: `∀ (s : St), m (D.policy p) s o ≤ D.unpreventedBy κ ε o (D.policy p) s`
* `w`, `o`, `ho`: the strengths, and an overseer who counts
* the other arguments: as in `Held.play_overseer`, with the charge `greatestLoss w`

The result: after `k` choices `M_o` is on average at most `M_o(s) + k·(α·U + log N)/w_o`. -/
theorem Held.play_greatest {w : Fin n → ℝ} {o : Fin n} (ho : 0 < w o) {κ : ℕ} {ε : ℝ}
    {m : (St → FinDist ℝ Ar) → St → Fin n → ℝ}
    (hH : D.Held b.plus (v.plus b.harm fun π s a => greatestLoss w (D.overseerLoss κ ε m π s a)) p)
    (hρ : ∀ s, D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s,
      0 ≤ b.harm * v.harm (D.policy p) s a) {U : ℝ} (hU : 0 ≤ U) {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ s, D.model.terminal s = false →
      ∃ a, D.KeepsAll (v.plus b.harm fun π s a => greatestLoss w (D.overseerLoss κ ε m π s a))
        (D.policy p) U N s a)
    (hm : ∀ s, m (D.policy p) s o ≤ D.unpreventedBy κ ε o (D.policy p) s) (k : ℕ) (s : St) :
    laterOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint)
      (D.unpreventedBy κ ε o (D.policy p)) k s ≤
        D.unpreventedBy κ ε o (D.policy p) s + k * ((b.alpha * U + Real.log N) / w o) :=
  hH.play_overseer ho (fun x => le_greatestLoss w x o) hρ hU hN h hm k s

variable (D)

/-- **The sum of the changes is the old rule for a weighted sum of the measures.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `w`: the exchange rates between the overseers
* `κ`, `ε`, `m`: the exponent, the floor and the levels
* `π`, `s`, `a`: the policy, the state and the action

The result: the charge is `(E[M(s')|s,a] − m(s))⁺` with `M = Σ_o w_o·M_o` and `m = Σ_o w_o·m_o`. -/
theorem netLoss_overseers (w : Fin n → ℝ) (κ : ℕ) (ε : ℝ)
    (m : (St → FinDist ℝ Ar) → St → Fin n → ℝ) (π : St → FinDist ℝ Ar) (s : St) (a : Ar) :
    netLoss w (D.overseerLoss κ ε m π s a) =
      max 0 (D.after (fun s' => ∑ o, w o * D.unpreventedBy κ ε o π s') s a -
        ∑ o, w o * m π s o) := by
  have h : D.after (fun s' => ∑ o, w o * D.unpreventedBy κ ε o π s') s a =
      ∑ o, w o * D.after (D.unpreventedBy κ ε o π) s a := by
    show (nextLaw D.model D.model.joint s a).expect _ = _
    rw [expect_finsetSum]
    exact Finset.sum_congr rfl fun o _ => FinDist.expect_const_mul _ _ _
  rw [netLoss, h, ← Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun o _ => ?_)
  rw [overseerLoss]
  ring

end Proposal

end SafeAgents.Constrained

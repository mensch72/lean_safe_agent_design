import Trial.Rules.AppraisalHarms
import Trial.Rules.DamageRule

/-!
# Several harms in the proposed rule, whatever the humans do

The proposed rule of the robot (`SafeAgents/Rules/Proposal.lean`) has one place for the contribution
to harm. Here it is a charge for a list of damages (`AppraisalHarms.lean`), with any appraisal.

* `charge_exactly_one`, `charge_own_exactly_one`: exactly one behaviour follows the rule, under the
  same conditions as for one harm.
* `play_charge`: a bound for the rating of each damage of the list over a whole play.
* `play_people`: with the worst case the bound holds for the expected damage, whatever the humans
  do.

What is bounded depends on the way of charging. Let `C` be the budget of one choice, `(α U + log
N)/b_R`, and `k` the rank of the start.

* `play_each`: one by one, each harm alone stays within its own bound `W_j(start) + k C/β_j`. Here
  `W_j` is the least probability of this harm that the robot can promise.
* `play_all`: together, the expected total damage is at most `W(start) + k C`, with `W` the least
  total damage that the robot can promise.
* `play_both`: with both charges both bounds hold.

In each case some action has to keep everything at every state, so it must be free of charge.
-/

namespace SafeAgents.Constrained

open scoped NNReal

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

namespace Appraisal

variable {D : Proposal n St Ar Ah Γ Θ} {O : Appraisal D} {b : Strengths} {v : Versions St Ar}
  {p : St → Ar → ℝ}

/-- **Exactly one behaviour follows the rule** with a charge for a list of damages, for references
that are read later in the play.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `v`: the versions of the rule (implicit)
* `[DecidableEq St]`: it can be decided whether two states are the same
* `hD`: the laws of the data
* `b`: the strengths of the rule
* `hL`: the metric of long-term power fits (`LPFits`)
* `κ`: the number of the overseer's orders that are looked at (implicit)
* `ε`: the floor for what cannot be prevented (implicit)
* `hM`: the version of what the overseer cannot prevent
* `l`: the damages with their strengths (implicit)
* `hh`: the contribution to harm is the charge for these damages
* `hr`: the reference for power reads the behaviour later in the play only
* `hm`: so does the level for the overseer

The result is a behaviour that follows the rule, and that every other one is the same at the states
before the end. -/
theorem charge_exactly_one [DecidableEq St] (hD : D.Ok) (b : Strengths) (hL : LPFits v.lp)
    {κ : ℕ} {ε : ℝ} (hM : v.steer = D.unprevented κ ε) {l : Damages St}
    (hh : v.harm = fun _ => O.charge l) (hr : D.Later v.ref) (hm : D.Later v.cap) :
    ∃ p, D.Obeys b v p ∧ ∀ p', D.Obeys b v p' →
      ∀ s, D.model.terminal s = false → p' s = p s :=
  SafeAgents.Constrained.const_exactly_one hD b hL hM (fun _ _ => by rw [hh]) hr hm

/-- **Exactly one behaviour follows the rule** with a charge for a list of damages and with the
robot's own values as references, if a rule picks one of the solutions.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `b`: the strengths of the rule (implicit)
* `v`: the versions of the rule (implicit)
* `[Finite St]`: finitely many states
* `[Finite Ar]`: finitely many actions
* `hD`: the laws of the data
* `hb`: the strength for power is continuous
* `hL`: the metric of long-term power is continuous in the policy (`LPCont`)
* `hL'`: the metric of long-term power fits (`LPFits`)
* `hr`: the reference for power is the robot's own value
* `κ`: the number of the overseer's orders that are looked at (implicit)
* `ε`: the floor for what cannot be prevented (implicit)
* `hε`: the floor is positive
* `hM`: the version of what the overseer cannot prevent
* `hm`: the level for the overseer is the robot's own value
* `l`: the damages with their strengths (implicit)
* `hh`: the contribution to harm is the charge for these damages
* `k`: the way to pick one of several solutions (implicit)
* `hk`: the laws of this way (`Pick.Ok`)

The result is this behaviour, and that every other one is the same at the states before the end. -/
theorem charge_own_exactly_one [Finite St] [Finite Ar] (hD : D.Ok) (hb : Continuous b.power)
    (hL : LPCont v.lp) (hL' : LPFits v.lp) (hr : v.ref = D.refOwn v.lp) {κ : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hM : v.steer = D.unprevented κ ε) (hm : v.cap = v.steer) {l : Damages St}
    (hh : v.harm = fun _ => O.charge l) {k : Pick} (hk : k.Ok) :
    ∃ p, D.Picked b v k p ∧ ∀ p', D.Picked b v k p' →
      ∀ s, D.model.terminal s = false → p' s = p s :=
  SafeAgents.Constrained.own_const_exactly_one hD hb hL hL' hr hε hM hm (fun _ _ => by rw [hh]) hk

/-- **A bound for each damage of the list over a whole play**, in terms of the appraisal.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `b`: the strengths of the rule (implicit)
* `v`: the versions of the rule (implicit)
* `p`: the behaviour: the probability of each action at each state (implicit)
* `hH`: the laws hold, and the behaviour follows the rule (`Proposal.Held`)
* `U`: how much more help another action gives at most (implicit)
* `hU`: this number is not negative
* `N`: the greatest number of actions (implicit)
* `hN`: there is at least one action
* `h`: at every state before the end some action keeps everything (`Proposal.KeepsAll`)
* `hK`: the strength for harm is positive
* `l`: the damages with their strengths (implicit)
* `hv`: the contribution to harm is the charge for these damages
* `x`: one entry of the list (implicit)
* `hx`: it is on the list
* `s`: the state

The result is the inequality. -/
theorem play_charge (hH : D.Held b v p) {U : ℝ} (hU : 0 ≤ U) {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ s, D.model.terminal s = false → ∃ a, D.KeepsAll v (D.policy p) U N s a)
    (hK : 0 < b.harm) {l : Damages St} (hv : v.harm = fun _ => O.charge l)
    {x : ℝ≥0 × (St → ℝ)} (hx : x ∈ l) (s : St) :
    (x.1 : ℝ) * O.run x.2 (fun _ _ => 0) (D.policy p) s ≤ (x.1 : ℝ) * O.least x.2 s +
      D.model.rank s * ((b.alpha * U + Real.log N) / b.harm) := by
  have hB := hH.budget_nonneg hU hN hK
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ x.1) with h0 | h0
  · rw [← h0, NNReal.coe_zero, zero_mul, zero_mul, zero_add]
    exact mul_nonneg (Nat.cast_nonneg _) hB
  · have h0' : (0 : ℝ) < x.1 := NNReal.coe_pos.2 h0
    have h1 := run_le (O := O) hH.ok (h := x.2) (Φ := O.least x.2) (fun _ hs => least_end _ hs)
      hH.isPolicy (div_nonneg hB h0'.le) (fun s hs => by
        rw [le_div_iff₀ h0', mul_comm, ← FinDist.expect_const_mul]
        obtain ⟨a, ha⟩ := h s hs
        refine hH.part_le hs ha hK fun c hc => (mul_le_mul_of_nonneg_left
          ((charge_ge l hs hc).2 x hx) hK.le).trans ?_
        have h1 := (hH.parts hs hc).2.2.2
        rwa [hv] at h1) s
    have h2 := mul_le_mul_of_nonneg_left h1 h0'.le
    refine h2.trans (le_of_eq ?_)
    field_simp

/-- **A bound for each damage of the list, whatever the humans do**, if the charge uses the worst
case.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `b`: the strengths of the rule (implicit)
* `v`: the versions of the rule (implicit)
* `p`: the behaviour: the probability of each action at each state (implicit)
* `could`: what the humans may do at each state (implicit)
* `hC`: the laws of this list (`Proposal.May`)
* `hH`: the laws hold, and the behaviour follows the rule (`Proposal.Held`)
* `U`: how much more help another action gives at most (implicit)
* `hU`: this number is not negative
* `N`: the greatest number of actions (implicit)
* `hN`: there is at least one action
* `h`: at every state before the end some action keeps everything (`Proposal.KeepsAll`)
* `hK`: the strength for harm is positive
* `l`: the damages with their strengths (implicit)
* `hv`: the contribution to harm is the charge for these damages, by the worst case
* `x`: one entry of the list (implicit)
* `hx`: it is on the list
* `ν`: what the humans really do (implicit)
* `hν`: the humans keep to the list
* `k`: the number of rounds that are played at most (implicit)
* `past`: the states and actions so far, the newest first
* `s`: the state (implicit)
* `hk`: so many rounds are enough to end the play

The result is the inequality. -/
theorem play_people {could : St → List (List Ah)} (hC : D.May could) (hH : D.Held b v p) {U : ℝ}
    (hU : 0 ≤ U) {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ s, D.model.terminal s = false → ∃ a, D.KeepsAll v (D.policy p) U N s a)
    (hK : 0 < b.harm) {l : Damages St} (hv : v.harm = fun _ => (worst hH.ok hC).charge l)
    {x : ℝ≥0 × (St → ℝ)} (hx : x ∈ l) {ν : People St Ar Ah} (hν : D.Within could ν) {k : ℕ}
    (past : List (St × Ar)) {s : St} (hk : D.model.rank s ≤ k) :
    (x.1 : ℝ) * D.endIf x.2 (fun _ _ => 0) ν (D.policy p) k past s ≤
      (x.1 : ℝ) * (worst hH.ok hC).least x.2 s +
        D.model.rank s * ((b.alpha * U + Real.log N) / b.harm) :=
  (mul_le_mul_of_nonneg_left (endIf_le hH.ok hC x.2 _ hν hH.isPolicy k past s hk) x.1.2).trans
    (play_charge hH hU hN h hK hv hx s)

/-- **One by one, each harm stays within its own bound**, whatever the humans do.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `b`: the strengths of the rule (implicit)
* `v`: the versions of the rule (implicit)
* `p`: the behaviour: the probability of each action at each state (implicit)
* `could`: what the humans may do at each state (implicit)
* `hC`: the laws of this list (`Proposal.May`)
* `hH`: the laws hold, and the behaviour follows the rule (`Proposal.Held`)
* `U`: how much more help another action gives at most (implicit)
* `hU`: this number is not negative
* `N`: the greatest number of actions (implicit)
* `hN`: there is at least one action
* `h`: at every state before the end some action keeps everything (`Proposal.KeepsAll`)
* `hK`: the strength for harm is positive
* `l`: the harms with their strengths (implicit)
* `hv`: the harms are charged one by one, by the worst case
* `x`: one entry of the list (implicit)
* `hx`: it is on the list
* `ν`: what the humans really do (implicit)
* `hν`: the humans keep to the list
* `k`: the number of rounds that are played at most (implicit)
* `past`: the states and actions so far, the newest first
* `s`: the state (implicit)
* `hk`: so many rounds are enough to end the play

The result is the inequality. -/
theorem play_each {could : St → List (List Ah)} (hC : D.May could) (hH : D.Held b v p) {U : ℝ}
    (hU : 0 ≤ U) {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ s, D.model.terminal s = false → ∃ a, D.KeepsAll v (D.policy p) U N s a)
    (hK : 0 < b.harm) {l : Harms St} (hv : v.harm = fun _ => (worst hH.ok hC).each l)
    {x : ℝ≥0 × (St → Bool)} (hx : x ∈ l) {ν : People St Ar Ah} (hν : D.Within could ν) {k : ℕ}
    (past : List (St × Ar)) {s : St} (hk : D.model.rank s ≤ k) :
    (x.1 : ℝ) * D.endIf (inSet x.2) (fun _ _ => 0) ν (D.policy p) k past s ≤
      (x.1 : ℝ) * (worst hH.ok hC).least (inSet x.2) s +
        D.model.rank s * ((b.alpha * U + Real.log N) / b.harm) :=
  play_people hC hH hU hN h hK hv (x := (x.1, inSet x.2)) (List.mem_map.2 ⟨x, hx, rfl⟩) hν past hk

/-- **Together, the expected total damage stays within its bound**, whatever the humans do.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `b`: the strengths of the rule (implicit)
* `v`: the versions of the rule (implicit)
* `p`: the behaviour: the probability of each action at each state (implicit)
* `could`: what the humans may do at each state (implicit)
* `hC`: the laws of this list (`Proposal.May`)
* `hH`: the laws hold, and the behaviour follows the rule (`Proposal.Held`)
* `U`: how much more help another action gives at most (implicit)
* `hU`: this number is not negative
* `N`: the greatest number of actions (implicit)
* `hN`: there is at least one action
* `h`: at every state before the end some action keeps everything (`Proposal.KeepsAll`)
* `hK`: the strength for harm is positive
* `l`: the harms with their strengths (implicit)
* `hv`: the harms are charged together, by the worst case
* `ν`: what the humans really do (implicit)
* `hν`: the humans keep to the list
* `k`: the number of rounds that are played at most (implicit)
* `past`: the states and actions so far, the newest first
* `s`: the state (implicit)
* `hk`: so many rounds are enough to end the play

The result is the inequality. -/
theorem play_all {could : St → List (List Ah)} (hC : D.May could) (hH : D.Held b v p) {U : ℝ}
    (hU : 0 ≤ U) {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ s, D.model.terminal s = false → ∃ a, D.KeepsAll v (D.policy p) U N s a)
    (hK : 0 < b.harm) {l : Harms St} (hv : v.harm = fun _ => (worst hH.ok hC).all l)
    {ν : People St Ar Ah} (hν : D.Within could ν) {k : ℕ} (past : List (St × Ar)) {s : St}
    (hk : D.model.rank s ≤ k) :
    D.endIf (totalDamage l) (fun _ _ => 0) ν (D.policy p) k past s ≤
      (worst hH.ok hC).least (totalDamage l) s +
        D.model.rank s * ((b.alpha * U + Real.log N) / b.harm) := by
  have := play_people hC hH hU hN h hK hv (x := (1, totalDamage l)) List.mem_cons_self hν past hk
  simpa only [NNReal.coe_one, one_mul] using this

/-- **With both charges, both bounds hold**, whatever the humans do.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `b`: the strengths of the rule (implicit)
* `v`: the versions of the rule (implicit)
* `p`: the behaviour: the probability of each action at each state (implicit)
* `could`: what the humans may do at each state (implicit)
* `hC`: the laws of this list (`Proposal.May`)
* `hH`: the laws hold, and the behaviour follows the rule (`Proposal.Held`)
* `U`: how much more help another action gives at most (implicit)
* `hU`: this number is not negative
* `N`: the greatest number of actions (implicit)
* `hN`: there is at least one action
* `h`: at every state before the end some action keeps everything (`Proposal.KeepsAll`)
* `hK`: the strength for harm is positive
* `l`: the harms with their strengths (implicit)
* `hv`: both charges are used, by the worst case
* `ν`: what the humans really do (implicit)
* `hν`: the humans keep to the list
* `k`: the number of rounds that are played at most (implicit)
* `past`: the states and actions so far, the newest first
* `s`: the state (implicit)
* `hk`: so many rounds are enough to end the play

The result is the bound for the total damage and the one for each harm. -/
theorem play_both {could : St → List (List Ah)} (hC : D.May could) (hH : D.Held b v p) {U : ℝ}
    (hU : 0 ≤ U) {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ s, D.model.terminal s = false → ∃ a, D.KeepsAll v (D.policy p) U N s a)
    (hK : 0 < b.harm) {l : Harms St} (hv : v.harm = fun _ => (worst hH.ok hC).both l)
    {ν : People St Ar Ah} (hν : D.Within could ν) {k : ℕ} (past : List (St × Ar)) {s : St}
    (hk : D.model.rank s ≤ k) :
    D.endIf (totalDamage l) (fun _ _ => 0) ν (D.policy p) k past s ≤
        (worst hH.ok hC).least (totalDamage l) s +
          D.model.rank s * ((b.alpha * U + Real.log N) / b.harm) ∧
      ∀ x ∈ l, (x.1 : ℝ) * D.endIf (inSet x.2) (fun _ _ => 0) ν (D.policy p) k past s ≤
        (x.1 : ℝ) * (worst hH.ok hC).least (inSet x.2) s +
          D.model.rank s * ((b.alpha * U + Real.log N) / b.harm) := by
  refine ⟨?_, fun x hx => play_people hC hH hU hN h hK hv (x := (x.1, inSet x.2))
    (List.mem_cons_of_mem _ (List.mem_map.2 ⟨x, hx, rfl⟩)) hν past hk⟩
  have := play_people hC hH hU hN h hK hv (x := (1, totalDamage l)) List.mem_cons_self hν past hk
  simpa only [NNReal.coe_one, one_mul] using this

end Appraisal

end SafeAgents.Constrained

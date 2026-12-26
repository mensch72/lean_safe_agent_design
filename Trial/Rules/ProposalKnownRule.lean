import Trial.Rules.ProposalKnown
import Trial.Rules.ProposalBrouwer
import Trial.Rules.ProposalPick
import Trial.Rules.ProposalWorst

/-!
# The proposed rule with any contribution to harm that does not read the policy (trial)

The proposed rule (`Trial/Rules/Proposal.lean`) subtracts `b_R` times the robot's own contribution
to a harm. Several readings of this contribution do not depend on the robot's policy: the first one
(`Proposal.harmLeast`), the third one (`Proposal.harmWorst`), and the three of
`Trial/Rules/ProposalKnown.lean` (`Proposal.harmHelped`, `.harmRisk`, `.harmNegligence`). For every
reading of this kind:

* **`const_exactly_one`**: if the reference and the level read later choices only, exactly one
  behaviour follows the rule;
* **`own_const_exists`**, **`own_const_exactly_one`**: if they are the robot's own values `L(s)` and
  `M(s)`, some behaviour follows it, and a pick leaves exactly one.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. No new definition.
-/

namespace SafeAgents.Constrained

variable {n : ℕ} {St Ar Ah Γ Θ : Type} {D : Proposal n St Ar Ah Γ Θ} {v : Versions St Ar}
  {could : St → List (List Ah)}

/-- **The third reading does not depend on the policy.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state, as lists of joint actions (implicit)
* `π`, `π'`: two policies
* `s`, `a`: a state and an action

The result is an equation. -/
theorem Proposal.harmWorst_const (π π' : St → FinDist ℝ Ar) (s : St) (a : Ar) :
    D.harmWorst could π s a = D.harmWorst could π' s a := rfl

/-- **The readings with help, by risk and by negligence do not depend on the policy.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state, as lists of joint actions (implicit)
* `π`, `π'`: two policies

The result is a conjunction of three equations. -/
theorem Proposal.known_const (π π' : St → FinDist ℝ Ar) :
    D.harmHelped could π = D.harmHelped could π' ∧ D.harmRisk could π = D.harmRisk could π' ∧
      D.harmNegligence could π = D.harmNegligence could π' := ⟨rfl, rfl, rfl⟩

/-- **The measures of the project fit the induction** with every such reading.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `v`: the versions: reference, level and contribution to harm (implicit)
* `hD`: the laws of the data
* `hL`: the measure of long-term power fits the induction, for example `paperLP_fits`
* `κ`, `ε`, `hM`: what the overseer cannot prevent is measured by the deficit
* `hh`: the contribution to harm does not depend on the policy

The result is `v.Fits D`. -/
theorem const_fits (hD : D.Ok) (hL : LPFits v.lp) {κ : ℕ} {ε : ℝ}
    (hM : v.steer = D.unprevented κ ε) (hh : ∀ π π', v.harm π = v.harm π') : v.Fits D where
  lp := hL
  steer := (measures_fit (v := { v with harm := D.harmLeast }) hD hL hM (.inl rfl)).steer
  harm _ _ _ _ _ _ _ _ _ := by rw [hh]

/-- **The measures of the project are continuous** with every such reading and the own references.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `v`: the versions: reference, level and contribution to harm (implicit)
* `hD`: the laws of the data
* `hL`: the measure of long-term power is continuous, for example `paperLP_cont`
* `hr`, `hm`: the reference is `L(s)`, and the level is `M(s)`
* `κ`, `ε`, `hε`, `hM`: what the overseer cannot prevent is measured by the deficit, with a
  positive floor
* `hh`: the contribution to harm does not depend on the policy

The result is `v.ContIn D`. -/
theorem const_cont (hD : D.Ok) (hL : LPCont v.lp) (hr : v.ref = D.refOwn v.lp) {κ : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hM : v.steer = D.unprevented κ ε) (hm : v.cap = v.steer)
    (hh : ∀ π π', v.harm π = v.harm π') : v.ContIn D := by
  have h := measures_cont (v := { v with harm := D.harmLeast }) hD hL hr hε hM hm (.inl rfl)
  refine ⟨h.lp, h.ref, h.steer, h.cap, fun a => ?_⟩
  intro X _ p hB hp s
  exact (continuous_const (y := v.harm (fun _ => uniformTie []) s a)).congr fun x =>
    congrFun (congrFun (hh _ _) s) a

variable {b : Strengths}

/-- **Exactly one behaviour follows the rule** with every such reading, if the reference and the
level read later choices only.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`: equality in `St` can be decided
* `D`: the data of the rule (implicit)
* `v`: the versions: reference, level and contribution to harm (implicit)
* `hD`: the laws of the data
* `b`: the strengths
* `hL`: the measure of long-term power fits the induction, for example `paperLP_fits`
* `κ`, `ε`, `hM`: what the overseer cannot prevent is measured by the deficit
* `hh`: the contribution to harm does not depend on the policy
* `hr`, `hm`: the reference and the level read later choices only

The result is such a behaviour, and every other one agrees with it at every state before the end. -/
theorem const_exactly_one [DecidableEq St] (hD : D.Ok) (b : Strengths) (hL : LPFits v.lp) {κ : ℕ}
    {ε : ℝ} (hM : v.steer = D.unprevented κ ε) (hh : ∀ π π', v.harm π = v.harm π')
    (hr : D.Later v.ref) (hm : D.Later v.cap) : ∃ p, D.Obeys b v p ∧ ∀ p', D.Obeys b v p' →
      ∀ s, D.model.terminal s = false → p' s = p s :=
  obeys_exactly_one hD b (const_fits hD hL hM hh) hr hm

/-- **Some behaviour follows the rule** with every such reading and the robot's own values as
references.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[Finite St]`, `[Finite Ar]`: `St` is finite; `Ar` is finite
* `D`: the data of the rule (implicit)
* `v`: the versions: reference, level and contribution to harm (implicit)
* `b`: the strengths (implicit)
* `hD`: the laws of the data
* `hb`: the strength for long-term power is a continuous function of the reference
* `hL`: the measure of long-term power is continuous, for example `paperLP_cont`
* `hr`, `hm`: the reference is `L(s)`, and the level is `M(s)`
* `κ`, `ε`, `hε`, `hM`: what the overseer cannot prevent is measured by the deficit, with a
  positive floor
* `hh`: the contribution to harm does not depend on the policy

The result is a behaviour. -/
theorem own_const_exists [Finite St] [Finite Ar] (hD : D.Ok) (hb : Continuous b.power)
    (hL : LPCont v.lp) (hr : v.ref = D.refOwn v.lp) {κ : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hM : v.steer = D.unprevented κ ε) (hm : v.cap = v.steer)
    (hh : ∀ π π', v.harm π = v.harm π') : ∃ p, D.Obeys b v p :=
  obeys_exists hD hb (const_cont hD hL hr hε hM hm hh)

/-- **With a pick exactly one behaviour is left**, with every such reading and the robot's own
values.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[Finite St]`, `[Finite Ar]`: `St` is finite; `Ar` is finite
* `D`: the data of the rule (implicit)
* `v`: the versions: reference, level and contribution to harm (implicit)
* `b`: the strengths (implicit)
* `hD`: the laws of the data
* `hb`: the strength for long-term power is a continuous function of the reference
* `hL`, `hL'`: the measure of long-term power is continuous and fits the induction
* `hr`, `hm`: the reference is `L(s)`, and the level is `M(s)`
* `κ`, `ε`, `hε`, `hM`: what the overseer cannot prevent is measured by the deficit, with a
  positive floor
* `hh`: the contribution to harm does not depend on the policy
* `k`, `hk`: a pick that names both numbers, for example `Pick.powerFirst`

The result is a behaviour that follows the rule and is picked, and every other one agrees with it at
every state before the end. -/
theorem own_const_exactly_one [Finite St] [Finite Ar] (hD : D.Ok) (hb : Continuous b.power)
    (hL : LPCont v.lp) (hL' : LPFits v.lp) (hr : v.ref = D.refOwn v.lp) {κ : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hM : v.steer = D.unprevented κ ε) (hm : v.cap = v.steer)
    (hh : ∀ π π', v.harm π = v.harm π') {k : Pick} (hk : k.Ok) :
    ∃ p, D.Picked b v k p ∧ ∀ p', D.Picked b v k p' →
      ∀ s, D.model.terminal s = false → p' s = p s := by
  obtain ⟨h1, h2⟩ := own_fromNow hD hL' κ ε
  exact picked_exactly_one hD hb (const_cont hD hL hr hε hM hm hh) (const_fits hD hL' hM hh)
    (hr ▸ h1) (by rw [hm, hM]; exact h2) hk

end SafeAgents.Constrained

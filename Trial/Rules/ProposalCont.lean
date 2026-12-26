import Trial.Rules.ProposalExists

/-!
# The quantities of the proposed rule depend continuously on the behaviour (trial)

Every quantity in the score of `Trial/Rules/Proposal.lean` is a continuous function of the robot's
choice probabilities: the assistance value `Q`, the capability `G` for the present goal, the
long-term human power `L` (`LPCont`; the paper's metric with `ρ = 1` has it), the measure `M` of
what the overseer cannot prevent, and both readings of the contribution to harm. The own references
`r(s) = L(s)` and `m(s) = M(s)` are continuous as well, and so is the long-term power at a fixed
start state.

`Versions.ContIn` collects this for a version; `measures_cont` proves it for the measures of the
project; `score_cont` is the result for the score. `Trial/Rules/ProposalBrouwer.lean` uses it to
show that the rule has a solution for every such version.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. The definitions are
for review (plan rule 37).
-/

namespace SafeAgents.Constrained

open Responsibility (lmin lmax)

variable {n : ℕ} {St Ar Ah Γ Θ A X : Type}

/-! ### Devices -/

/-- The least and the greatest value over a list are continuous, if each value is.

* `A`, `X`: the points and the parameters
* `[TopologicalSpace X]`: the topology of the parameters
* `l`: the list
* `f`, `h`: a function of the point for each parameter, continuous in the parameter on the list

The result is the continuity of both. -/
theorem continuous_lminmax [TopologicalSpace X] {l : List A} {f : X → A → ℝ}
    (h : ∀ a ∈ l, Continuous fun x => f x a) :
    (Continuous fun x => lmin (f x) l) ∧ Continuous fun x => lmax (f x) l := by
  cases l with
  | nil => exact ⟨continuous_const, continuous_const⟩
  | cons a l =>
    have h0 := h a List.mem_cons_self
    have h1 : ∀ b ∈ l, Continuous fun x => f x b := fun b hb => h b (List.mem_cons_of_mem _ hb)
    clear h
    show (Continuous fun x => l.foldr (fun b m => min (f x b) m) (f x a)) ∧
      Continuous fun x => l.foldr (fun b m => max (f x b) m) (f x a)
    induction l with
    | nil => exact ⟨h0, h0⟩
    | cons b l ih =>
      obtain ⟨i1, i2⟩ := ih fun c hc => h1 c (List.mem_cons_of_mem _ hc)
      exact ⟨(h1 b List.mem_cons_self).min i1, (h1 b List.mem_cons_self).max i2⟩

/-- **Backward induction is continuous**, if the step keeps continuity.

* `St`, `X`: the states and the parameters
* `[TopologicalSpace X]`: the topology of the parameters
* `rank`: the rank of each state
* `F`, `h`: a step for each parameter; applied to values that are continuous in the parameter it
  gives values that are
* `s`: the state

The result is the continuity of the value at `s`. -/
theorem below_cont [TopologicalSpace X] {rank : St → ℕ} {F : X → St → (St → ℝ) → ℝ}
    (h : ∀ s (f : X → St → ℝ), (∀ s', Continuous fun x => f x s') →
      Continuous fun x => F x s (f x)) (s : St) : Continuous fun x => below rank (F x) s := by
  induction hr : rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    refine (h s (fun x s' => if rank s' < rank s then below rank (F x) s' else 0)
      fun s' => ?_).congr fun x => (below_eq rank (F x) s).symm
    by_cases hs' : rank s' < rank s
    · simpa only [hs', ite_true] using ih _ hs' s' rfl
    · simpa only [hs', ite_false] using continuous_const

/-! ### Continuity in the behaviour -/

/-- **A level that depends continuously on the behaviour.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: as in `Proposal`
* `D`: the data
* `f`: the level, as a function of the policy and the state

The result is a proposition: along every family of behaviours whose probabilities are continuous in
a parameter, the level at every state is continuous in the parameter. -/
def Proposal.ContLevel (D : Proposal n St Ar Ah Γ Θ) (f : (St → FinDist ℝ Ar) → St → ℝ) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (p : X → St → Ar → ℝ),
    (∀ x s, D.model.terminal s = false → p x s ∈ lawsOn (D.model.robotMenu s)) →
    (∀ s a, Continuous fun x => p x s a) → ∀ s, Continuous fun x => f (D.policy (p x)) s

/-- **A version that depends continuously on the behaviour.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: as in `Proposal`
* `v`: the version
* `D`: the data

The result is a proposition. -/
structure Versions.ContIn (v : Versions St Ar) (D : Proposal n St Ar Ah Γ Θ) : Prop where
  /-- the long-term power is continuous -/
  lp : LPCont v.lp
  /-- the reference is continuous -/
  ref : D.ContLevel v.ref
  /-- the measure of what the overseer cannot prevent is continuous -/
  steer : D.ContLevel v.steer
  /-- its level is continuous -/
  cap : D.ContLevel v.cap
  /-- the contribution to harm is continuous, for every action

  * `a`: the action -/
  harm : ∀ a, D.ContLevel fun π s => v.harm π s a

namespace Proposal

variable {D : Proposal n St Ar Ah Γ Θ} [TopologicalSpace X] {p : X → St → Ar → ℝ}

/-- The expected value over the robot's present choice is continuous.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[TopologicalSpace X]`: the topology of `X`
* `D`: the data
* `X`, `p`, `hp`: a family of behaviours, continuous in the parameter
* `s`: the state
* `f`, `hf`: a function of the action for each parameter, continuous in the parameter

The result is the continuity of `x ↦ E_{a ∼ p_x(s)} f_x(a)`. -/
theorem expect_policy_cont (hp : ∀ s a, Continuous fun x => p x s a) (s : St) {f : X → Ar → ℝ}
    (hf : ∀ a, Continuous fun x => f x a) :
    Continuous fun x => (D.policy (p x) s).expect (f x) := by
  by_cases hs : D.model.terminal s = true
  · simp only [policy, hs, ite_true]
    exact continuous_expect _ fun a _ => hf a
  · simp only [policy, hs]
    show Continuous fun x => (((D.model.robotMenu s).map fun a => (a, p x s a)).map
      fun y => y.2 • f x y.1).sum
    simp only [List.map_map]
    exact continuous_list_sum _ fun a _ => (hp s a).smul (hf a)

/-- **The expected value at the next state** is continuous, if the values are.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[TopologicalSpace X]`: the topology of `X`
* `D`, `X`: as in `expect_policy_cont`
* `f`, `hf`: a function of the state for each parameter, continuous in the parameter
* `s`, `a`: the state and the action

The result is the continuity of `x ↦ E[f_x(s')|s,a]`. -/
theorem after_cont {f : X → St → ℝ} (hf : ∀ s, Continuous fun x => f x s) (s : St) (a : Ar) :
    Continuous fun x => D.after (f x) s a := continuous_expect _ fun y _ => hf y

/-- **The assistance value** is continuous in the behaviour.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[TopologicalSpace X]`: the topology of `X`
* `D`, `X`, `p`, `hp`: as in `expect_policy_cont`
* `s`, `a`: the state and the action

The result is the continuity of `Q(s,a)`. -/
theorem assist_cont (hp : ∀ s a, Continuous fun x => p x s a) (s : St) (a : Ar) :
    Continuous fun x => D.assist (D.policy (p x)) s a := by
  have hU : ∀ θ s, Continuous fun x => D.utility (D.policy (p x)) θ s := fun θ =>
    below_cont fun s f hf => by
      by_cases hs : D.model.terminal s = true
      · simp only [hs, ite_true]
        exact continuous_const
      · simp only [hs]
        exact expect_policy_cont hp s (f := fun x a => (nextLaw D.model (D.given θ) s a).expect
          fun s' => D.gain θ s' + D.discount * f x s') fun a => continuous_expect _ fun y _ =>
            continuous_const.add (continuous_const.mul (hf y))
  exact continuous_expect _ fun θ _ => continuous_expect _ fun y _ =>
    continuous_const.add (continuous_const.mul (hU θ y))

/-- **The measure of what the overseer cannot prevent** is continuous in the behaviour.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `κ`, `ε`, `hε`: the exponent and the floor, a positive number

The result is the continuity of `M(s)`. -/
theorem unprevented_cont (D : Proposal n St Ar Ah Γ Θ) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    D.ContLevel (D.unprevented κ ε) := by
  intro X _ p _ hp s
  have hq : ∀ c : St → Bool, Continuous fun x => D.canPrevent c (D.policy (p x)) s := fun c =>
    below_cont (fun s f hf => by
      by_cases hs : D.model.terminal s = true
      · simp only [hs, ite_true]
        exact continuous_const
      · simp only [hs]
        exact (continuous_lminmax fun x _ => expect_policy_cont hp s fun a =>
          continuous_expect _ fun y _ => hf y).2) s
  show Continuous fun x => ((D.cells.map fun c => max ε (D.canPrevent c (D.policy (p x)) s)).map
    fun q => q⁻¹ ^ κ - 1).sum
  simp only [List.map_map]
  exact continuous_list_sum _ fun c _ => (((continuous_const.max (hq c)).inv₀ fun x =>
    (hε.trans_le (le_max_left _ _)).ne').pow κ).sub continuous_const

/-- **Both readings of the contribution to harm** are continuous in the behaviour.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `a`: the action

The result is the continuity of both. -/
theorem harm_cont (D : Proposal n St Ar Ah Γ Θ) (a : Ar) :
    (D.ContLevel fun π s => D.harmLeast π s a) ∧ D.ContLevel fun π s => D.harmGiven π s a := by
  refine ⟨fun _ _ _ _ => continuous_const, fun p _ hp s => ?_⟩
  have hH : ∀ s, Continuous fun x => D.harmChance (D.policy (p x)) s :=
    below_cont fun s f hf => by
      by_cases hs : D.model.terminal s = true
      · simp only [hs, ite_true]
        exact continuous_const
      · simp only [hs]
        exact expect_policy_cont hp s fun a => after_cont hf s a
  exact (after_cont hH s a).sub (continuous_lminmax fun b _ => after_cont hH s b).1

end Proposal

/-- **The long-term power is a level that is continuous in the behaviour**, at the present state
(the own reference) and at a fixed start state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `L`, `hL`: a measure of long-term power that is continuous
* `s₀`: the start state

The result is the continuity of `L(s)` and of `L(s₀)`. -/
theorem refOwn_cont {D : Proposal n St Ar Ah Γ Θ} (hD : D.Ok) {L : RoundLPObject ℝ}
    (hL : LPCont L) (s₀ : St) :
    D.ContLevel (D.refOwn L) ∧ D.ContLevel fun π _ => D.refOwn L π s₀ := by
  have h : D.ContLevel (D.refOwn L) := fun p hB hp s =>
    hL (D.whole fun _ _ _ => 0) hD.wf hD.nodup hD.ne_nil p hB s fun s' _ _ a => hp s' a
  exact ⟨h, fun p hB hp _ => h p hB hp s₀⟩

/-- **The measures of the project are continuous**, with the own references.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `v`: the versions
* `hL`: the measure of long-term power is continuous, for example `paperLP_cont`
* `hr`: the reference is the own one
* `κ`, `ε`, `hε`, `hM`: what the overseer cannot prevent is measured by the deficit
* `hm`: the level is the own one
* `hh`: the contribution to harm is one of the two readings

The result is `v.ContIn D`. -/
theorem measures_cont {D : Proposal n St Ar Ah Γ Θ} (hD : D.Ok) {v : Versions St Ar}
    (hL : LPCont v.lp) (hr : v.ref = D.refOwn v.lp) {κ : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hM : v.steer = D.unprevented κ ε) (hm : v.cap = v.steer)
    (hh : v.harm = D.harmLeast ∨ v.harm = D.harmGiven) : v.ContIn D := by
  have hS : D.ContLevel v.steer := hM ▸ Proposal.unprevented_cont D κ hε
  refine ⟨hL, ?_, hS, ?_, fun a => ?_⟩
  · intro X _ p hB hp s
    rw [hr]
    exact (refOwn_cont hD hL s).1 p hB hp s
  · rw [hm]
    exact hS
  · intro X _ p hB hp s
    rcases hh with e | e
    · rw [e]
      exact (Proposal.harm_cont D a).1 p hB hp s
    · rw [e]
      exact (Proposal.harm_cont D a).2 p hB hp s

/-- **The score is continuous in the behaviour.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `X`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have, the points of the
  parameter space (implicit)
* `[TopologicalSpace X]`: the topology of `X`
* `p`: an element of `X → St → Ar → ℝ`
* `D`, `hD`: the data and their laws
* `b`, `hb`: how strongly each part counts; the strength of the restraint of power depends
  continuously on the reference
* `v`, `hv`: a version that is continuous
* `s`, `hs`: a state that is not terminal
* `a`: the action

The result is the continuity of the score of `a` at `s`. -/
theorem Proposal.score_cont {D : Proposal n St Ar Ah Γ Θ} (hD : D.Ok) {b : Strengths}
    (hb : Continuous b.power) {v : Versions St Ar} (hv : v.ContIn D) {s : St}
    (hs : D.model.terminal s = false) (a : Ar) : ∀ {X : Type} [TopologicalSpace X]
    (p : X → St → Ar → ℝ),
    (∀ x s, D.model.terminal s = false → p x s ∈ lawsOn (D.model.robotMenu s)) →
    (∀ s a, Continuous fun x => p x s a) →
    Continuous fun x => D.score b v (D.policy (p x)) s a := by
  intro X _ p hB hp
  have hG : Continuous fun x => D.reach (D.policy (p x)) s a := continuous_expect _ fun y _ =>
    paperC_cont (W := D.whole fun _ _ _ => 0) hD.wf _ hB (hD.goal_mem s hs) y
      fun s' _ _ a => hp s' a
  have hL : ∀ s, Continuous fun x => v.lp.val D.model (D.policy (p x)) D.who s :=
    (refOwn_cont hD hv.lp s).1 p hB hp
  have hr := hv.ref p hB hp s
  exact ((((continuous_const.mul (assist_cont hp s a)).sub (continuous_const.mul
    (continuous_const.max (continuous_const.sub hG)))).sub ((hb.comp hr).mul
      (continuous_const.max (hr.sub (after_cont hL s a))))).sub (continuous_const.mul
        (continuous_const.max ((after_cont (hv.steer p hB hp) s a).sub (hv.cap p hB hp s))))).sub
          (continuous_const.mul (hv.harm a p hB hp s))

end SafeAgents.Constrained

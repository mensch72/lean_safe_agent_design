import Trial.Rules.ProposalBoundsParts
import Trial.Rules.ProposalExists
import Trial.Rules.ProposalRefs

/-!
# The proposed rule with further parts

The rule of `Trial/Rules/Proposal.lean` knows one principal, one overseer and one harm. With several
of them the score of an action gets further parts. This file adds one further cost `extra(s,a)`,
which may itself be a sum:

    score(s,a) = the score of the rule − extra(s,a).

`Proposal.ObeysWith` is the rule. It is the old rule for other versions: the further cost is written
into the slot of the contribution to harm (`Versions.plus`, `score_plus`). So what is proved for the
old rule holds for the new one.

* If the further cost, the reference and the level read later choices only, exactly one behaviour
  follows the rule (`with_exactly_one`).
* The budget of a choice stays the same. So over a play every loss that is part of the further cost
  is bounded as the losses of the old rule are (`Held.play_change` for a function of the state,
  `Held.play_sum` for a number per choice).

Uses: several overseers (`Trial/Rules/Overseers.lean`), several principals
(`Trial/Rules/PrincipalsRule.lean`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

/-- a mean of sums over a finite set is the sum of the means.

* `α`, `d`: a distribution
* `ι`, `t`: a finite set
* `f`: a number for each element of the set and each point

The result is the equation. -/
theorem expect_finsetSum {α ι : Type} (d : FinDist ℝ α) (t : Finset ι) (f : ι → α → ℝ) :
    (d.expect fun a => ∑ i ∈ t, f i a) = ∑ i ∈ t, d.expect (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa using FinDist.expect_const_mul d (fun _ => (1 : ℝ)) 0
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    rw [FinDist.expect_add_fun, ih]

/-- **The strengths for a further cost**: the slot of harm gets the strength 1, since the further
cost stands there together with the contribution to harm (`Versions.plus`).

* `b`: how strongly each part counts

The result is the list of strengths. -/
def Strengths.plus (b : Strengths) : Strengths := { b with harm := 1 }

/-- **The versions for a further cost**: the slot of harm holds `B·ρ(s,a) + extra(s,a)`.

* `St`, `Ar`: the states, the robot's actions (implicit)
* `v`: the versions of the quantities
* `B`: the strength with which contributions to harm are avoided
* `extra`: the further cost, for a policy, a state and an action

The result is the list of versions. -/
noncomputable def Versions.plus (v : Versions St Ar) (B : ℝ)
    (extra : (St → FinDist ℝ Ar) → St → Ar → ℝ) : Versions St Ar :=
  { v with harm := fun π s a => B * v.harm π s a + extra π s a }

namespace Proposal

variable (D : Proposal n St Ar Ah Γ Θ)

/-- **The proposed rule with a further cost.** The robot takes each action with a probability
proportional to `exp(score − extra)` (`score_plus`).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `b`: how strongly each part counts
* `v`: the versions of the quantities
* `extra`: the further cost, for a policy, a state and an action
* `p`: the behaviour: a probability for every state and action

The result is a proposition. -/
def ObeysWith (b : Strengths) (v : Versions St Ar) (extra : (St → FinDist ℝ Ar) → St → Ar → ℝ)
    (p : St → Ar → ℝ) : Prop := D.Obeys b.plus (v.plus b.harm extra) p

/-- **The score with a further cost** is the score of the rule less this cost.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `b`, `v`, `extra`: the data, the strengths, the versions and the further cost
* `π`, `s`, `a`: the policy, the state and the action

The result is the equation. -/
theorem score_plus (b : Strengths) (v : Versions St Ar)
    (extra : (St → FinDist ℝ Ar) → St → Ar → ℝ) (π : St → FinDist ℝ Ar) (s : St) (a : Ar) :
    D.score b.plus (v.plus b.harm extra) π s a = D.score b v π s a - extra π s a := by
  simp only [score, Strengths.plus, Versions.plus]
  ring

/-- **The cost with a further cost** is the sum of both.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `b`, `v`, `extra`, `π`, `s`, `a`: as in `score_plus`

The result is the equation. -/
theorem cost_plus (b : Strengths) (v : Versions St Ar)
    (extra : (St → FinDist ℝ Ar) → St → Ar → ℝ) (π : St → FinDist ℝ Ar) (s : St) (a : Ar) :
    D.cost b.plus (v.plus b.harm extra) π s a = D.cost b v π s a + extra π s a := by
  simp only [cost, Strengths.plus, Versions.plus]
  ring

/-- **What the rule with a further cost gives.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `b`, `v`, `extra`: the data, the strengths, the versions and the further cost
* `p`, `hp`: a behaviour that follows the rule
* `s`, `hs`: a state that is not terminal
* `a`, `ha`: an action of its menu

The result: the probability of the action is proportional to `exp(score − extra)`. -/
theorem with_prob {b : Strengths} {v : Versions St Ar}
    {extra : (St → FinDist ℝ Ar) → St → Ar → ℝ} {p : St → Ar → ℝ} (hp : D.ObeysWith b v extra p)
    {s : St} (hs : D.model.terminal s = false) {a : Ar} (ha : a ∈ D.model.robotMenu s) :
    p s a = Real.exp (D.score b v (D.policy p) s a - extra (D.policy p) s a) /
      ((D.model.robotMenu s).map fun c =>
        Real.exp (D.score b v (D.policy p) s c - extra (D.policy p) s c)).sum := by
  rw [(hp s hs).2 a ha]
  simp only [score_plus]

/-- **A cost that reads later choices only.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `extra`: the cost, for a policy, a state and an action

The result is a proposition: at a state that is not terminal, two policies that agree at every state
of lower rank give one value for every action of the menu. -/
def CostLater (extra : (St → FinDist ℝ Ar) → St → Ar → ℝ) : Prop :=
  ∀ π π', IsPolicy D.model.robotMenu π → IsPolicy D.model.robotMenu π' → ∀ s,
    D.model.terminal s = false → (∀ s', D.model.rank s' < D.model.rank s → π s' = π' s') →
    ∀ a ∈ D.model.robotMenu s, extra π s a = extra π' s a

variable {D}

/-- a function of several costs that read later choices only is such a cost, too.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `O`: the index of the costs
* `x`, `h`: the costs, each of which reads later choices only
* `C`: the function

The result is `CostLater`. -/
theorem CostLater.comp {O : Type} {x : (St → FinDist ℝ Ar) → St → Ar → O → ℝ}
    (h : ∀ o, D.CostLater fun π s a => x π s a o) (C : (O → ℝ) → ℝ) :
    D.CostLater fun π s a => C (x π s a) := fun π π' hπ hπ' s hs hl a ha =>
  congrArg C (funext fun o => h o π π' hπ hπ' s hs hl a ha)

/-- **The expected excess of a measure over a level** reads later choices only, if the measure reads
the choices from the state on and the level later choices only.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `M`, `hM`: the measure, and what it reads
* `m`, `hm`: the level, and what it reads

The result is `CostLater` for `E[M(s')|s,a] − m(s)`. -/
theorem excess_later (hD : D.Ok) {M m : (St → FinDist ℝ Ar) → St → ℝ}
    (hM : ∀ π π', IsPolicy D.model.robotMenu π → IsPolicy D.model.robotMenu π' → ∀ s,
      (∀ s', D.model.rank s' < D.model.rank s ∨ s' = s → π s' = π' s') → M π s = M π' s)
    (hm : D.Later m) : D.CostLater fun π s a => D.after (M π) s a - m π s :=
  fun π π' hπ hπ' s hs hl a ha => by
    show D.after (M π) s a - m π s = D.after (M π') s a - m π' s
    rw [hm π π' hπ hπ' s hs hl, after_reads hD hs ha fun s' hs' => hM π π' hπ hπ' s' fun s'' h' =>
      hl s'' (h'.elim (fun e => e.trans hs') fun e => e ▸ hs')]

/-- the versions with a further cost fit the induction.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `v`, `hv`: the versions, and what their measures read
* `B`: the strength for harm
* `extra`, `hx`: the further cost reads later choices only

The result is `Fits`. -/
theorem plus_fits {v : Versions St Ar} (hv : v.Fits D) (B : ℝ)
    {extra : (St → FinDist ℝ Ar) → St → Ar → ℝ} (hx : D.CostLater extra) :
    (v.plus B extra).Fits D where
  lp := hv.lp
  steer := hv.steer
  harm π π' hπ hπ' s hs hl a ha := by
    show B * v.harm π s a + extra π s a = B * v.harm π' s a + extra π' s a
    rw [hv.harm π π' hπ hπ' s hs hl a ha, hx π π' hπ hπ' s hs hl a ha]

/-- **Exactly one behaviour follows the proposed rule with a further cost**, if the reference, the
level of the overseer and the further cost read later choices only.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`: equality in `St` can be decided
* `D`, `hD`: the data and their laws
* `b`: how strongly each part counts; any real numbers
* `v`, `hv`, `hr`, `hm`: the versions, and what their measures and levels read
* `extra`, `hx`: the further cost, and what it reads

The result is a behaviour that follows the rule, and every other one agrees with it at every state
that is not terminal. -/
theorem with_exactly_one [DecidableEq St] (hD : D.Ok) (b : Strengths) {v : Versions St Ar}
    (hv : v.Fits D) (hr : D.Later v.ref) (hm : D.Later v.cap)
    {extra : (St → FinDist ℝ Ar) → St → Ar → ℝ} (hx : D.CostLater extra) :
    ∃ p, D.ObeysWith b v extra p ∧ ∀ p', D.ObeysWith b v extra p' →
      ∀ s, D.model.terminal s = false → p' s = p s :=
  obeys_exactly_one hD b.plus (plus_fits hv b.harm hx) hr hm

/-! ### Bounds over a play -/

variable {b : Strengths} {v : Versions St Ar} {p : St → Ar → ℝ}

/-- **A function of the state whose rise is charged.** If every unit by which the function is
expected to rise above a level costs at least `K`, its mean after `k` choices is at most its present
value plus `k·C/K`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `b`: how strongly each part counts (implicit)
* `v`: the versions of the quantities (implicit)
* `p`: the behaviour: a probability for every state and action (implicit)
* `hH`: the setting
* `U`, `hU`, `N`, `hN`: the bounds, with `0 ≤ U` and `1 ≤ N`
* `h`: at every state that is not terminal some action keeps everything
* `K`, `hK`: the strength
* `f`, `m`, `hm`: the function, and a level that is at most its value
* `hf`: what the cost of an action is at least
* `k`, `s`: the number of choices and the start state

The result is the inequality, with `C = α·U + log N`. -/
theorem Held.play_level (hH : D.Held b v p) {U : ℝ} (hU : 0 ≤ U) {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ s, D.model.terminal s = false → ∃ a, D.KeepsAll v (D.policy p) U N s a) {K : ℝ}
    (hK : 0 < K) {f m : St → ℝ} (hm : ∀ s, m s ≤ f s)
    (hf : ∀ s, D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s,
      K * (D.after f s a - m s) ≤ D.cost b v (D.policy p) s a) (k : ℕ) (s : St) :
    laterOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint) f k s ≤
      f s + k * ((b.alpha * U + Real.log N) / K) := by
  have hp : ∀ s, D.model.terminal s = false →
    (D.model.stepLaw (D.policy p) D.model.joint s).IsProb := fun _ hs => hH.step_isProb hs
  have h1 := laterOf_ge hp (f := fun s => -f s)
    (g := fun _ => (b.alpha * U + Real.log N) / K) (fun s hs => by
      obtain ⟨a, ha⟩ := h s hs
      have hq := (hH.isPolicy s).2 (hH.ok.wf.form.robotMenu_ok s hs).1
      have h2 := hH.part_le hs ha hK (f := fun c => D.after f s c + (-m s)) fun c hc => by
        rw [← sub_eq_add_neg]
        exact hf s hs c hc
      rw [expect_add_const hq] at h2
      have e : (D.model.stepLaw (D.policy p) D.model.joint s).expect (fun s => -f s) =
          -(D.policy p s).expect (D.after f s) := by
        rw [← step_expect, ← neg_one_mul, ← FinDist.expect_const_mul]
        exact congrArg _ (funext fun _ => (neg_one_mul _).symm)
      rw [e]
      linarith [hm s]) k s
  rw [laterOf_neg] at h1
  linarith [sumOf_le hp (hH.budget_nonneg hU hN hK) (fun _ _ => le_rfl) k s]

/-- a further cost is at most the whole cost, if no contribution to harm is negative.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `b`: how strongly each part counts (implicit)
* `v`: the versions of the quantities (implicit)
* `p`: the behaviour: a probability for every state and action (implicit)
* `extra`: the further cost, for a policy, a state and an action (implicit)
* `hH`: the setting, for the rule with the further cost
* `hρ`: no contribution to harm is negative
* `s`, `hs`, `a`, `ha`: a state that is not terminal and an action of its menu

The result is the inequality. -/
theorem Held.extra_le {extra : (St → FinDist ℝ Ar) → St → Ar → ℝ}
    (hH : D.Held b.plus (v.plus b.harm extra) p)
    (hρ : ∀ s, D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s,
      0 ≤ b.harm * v.harm (D.policy p) s a) {s : St} (hs : D.model.terminal s = false) {a : Ar}
    (ha : a ∈ D.model.robotMenu s) :
    extra (D.policy p) s a ≤ D.cost b.plus (v.plus b.harm extra) (D.policy p) s a := by
  refine le_trans ?_ (hH.parts hs ha).2.2.2
  show _ ≤ 1 * (b.harm * v.harm (D.policy p) s a + extra (D.policy p) s a)
  linarith [hρ s hs a ha]

/-- **A function of the state whose rise is part of the further cost** is, after `k` choices, on
average at most its present value plus `k·C/K`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `b`: how strongly each part counts (implicit)
* `v`: the versions of the quantities (implicit)
* `p`: the behaviour: a probability for every state and action (implicit)
* `extra`: the further cost, for a policy, a state and an action (implicit)
* `hH`, `hρ`: as in `Held.extra_le`
* `U`, `hU`, `N`, `hN`, `h`: as in `Held.play_level`; an action that keeps everything has, in
  particular, no further cost
* `K`, `hK`, `f`, `m`, `hm`: as in `Held.play_level`
* `hf`: the further cost is at least `K` for each unit by which `f` is expected to rise above `m`
* `k`, `s`: the number of choices and the start state

The result is the inequality, with `C = α·U + log N`. -/
theorem Held.play_change {extra : (St → FinDist ℝ Ar) → St → Ar → ℝ}
    (hH : D.Held b.plus (v.plus b.harm extra) p)
    (hρ : ∀ s, D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s,
      0 ≤ b.harm * v.harm (D.policy p) s a) {U : ℝ} (hU : 0 ≤ U) {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ s, D.model.terminal s = false →
      ∃ a, D.KeepsAll (v.plus b.harm extra) (D.policy p) U N s a) {K : ℝ} (hK : 0 < K)
    {f m : St → ℝ} (hm : ∀ s, m s ≤ f s)
    (hf : ∀ s, D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s,
      K * (D.after f s a - m s) ≤ extra (D.policy p) s a) (k : ℕ) (s : St) :
    laterOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint) f k s ≤
      f s + k * ((b.alpha * U + Real.log N) / K) :=
  hH.play_level hU hN h hK hm (fun s hs a ha => (hf s hs a ha).trans (hH.extra_le hρ hs ha)) k s

/-- **A number per choice that is part of the further cost** sums up, over `k` choices, to at most
`k·C/K` on average.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `b`: how strongly each part counts (implicit)
* `v`: the versions of the quantities (implicit)
* `p`: the behaviour: a probability for every state and action (implicit)
* `extra`: the further cost, for a policy, a state and an action (implicit)
* `hH`, `hρ`: as in `Held.extra_le`
* `U`, `hU`, `N`, `hN`, `h`: as in `Held.play_change`
* `K`, `hK`: the strength
* `g`, `hg`: the number for a state and an action; the further cost is at least `K` times as great
* `k`, `s`: the number of choices and the start state

The result is the inequality, with `C = α·U + log N`. -/
theorem Held.play_sum {extra : (St → FinDist ℝ Ar) → St → Ar → ℝ}
    (hH : D.Held b.plus (v.plus b.harm extra) p)
    (hρ : ∀ s, D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s,
      0 ≤ b.harm * v.harm (D.policy p) s a) {U : ℝ} (hU : 0 ≤ U) {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ s, D.model.terminal s = false →
      ∃ a, D.KeepsAll (v.plus b.harm extra) (D.policy p) U N s a) {K : ℝ} (hK : 0 < K)
    {g : St → Ar → ℝ} (hg : ∀ s, D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s,
      K * g s a ≤ extra (D.policy p) s a) (k : ℕ) (s : St) :
    sumOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint)
      (fun s => (D.policy p s).expect (g s)) k s ≤ k * ((b.alpha * U + Real.log N) / K) :=
  sumOf_le (fun _ hs => hH.step_isProb hs) (hH.budget_nonneg hU hN hK) (fun s hs => by
    obtain ⟨a, ha⟩ := h s hs
    exact hH.part_le hs ha hK fun c hc => (hg s hs c hc).trans (hH.extra_le hρ hs hc)) k s

end Proposal

end SafeAgents.Constrained

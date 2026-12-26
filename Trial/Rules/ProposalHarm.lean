import Trial.Rules.PlayBounds
import Trial.Rules.ProposalLocal

/-!
# The contributions to harm, summed over a play (trial)

`Trial/Rules/Proposal.lean` has two readings of the robot's contribution `ρ(s,a)` to a specified
harm. This file says what their sums over a play mean.

* **First reading** (`harmLeast`): by how much `a` raises the least probability of harm that the
  robot can still reach. Its sum over a play is, on average, **exactly** the part of the probability
  of harm that the robot could have avoided: `harmChance_eq_sum`,
  `P(harm) = V(s₀) + E Σ ρ(s_j, a_j)`, with `V(s₀)` the least probability of harm that some policy
  reaches (`leastHarm_le`, `leastHarm_reached`).
* **Second reading** (`harmGiven`): how much more likely harm is after `a` than after the best
  action now, given what the robot will really do later. Its sum over a play is neither an upper nor
  a lower bound of that part (`Trial/Rules/ProposalHarmLate.lean`). But if at every state its mean
  is at most `c`, then `P(harm) ≤ V(s₀) + rank(s₀)·c` (`harm_le_of_given`).

How they relate to the backward degrees of the responsibility library: the first reading is in
`Trial/Rules/ProposalDegree.lean` and `Trial/Rules/ProposalStrict.lean`, the second one in
`Trial/Rules/ProposalOneChoice.lean`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

open Responsibility (lmin lmin_le exists_lmin_eq lmin_congr)

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

/-! ### Two facts on expected values -/

/-- A number that is at most every charged value is at most the expected value.

* `α`: the points
* `d`, `hd`: a probability
* `f`: a function
* `c`, `h`: a number that is at most `f` at every charged point

The result is `c ≤ E f`. -/
theorem le_expect_of_charged {α : Type} {d : FinDist ℝ α} (hd : d.IsProb) {f : α → ℝ} {c : ℝ}
    (h : ∀ a, d.Charges a → c ≤ f a) : c ≤ d.expect f := by
  have h1 := FinDist.domQB_expect_mono d hd.1 (fun _ => c) f h
  rwa [FinDist.domQB_expect_const, hd.2, one_smul] at h1

/-- A number that is at least every charged value is at least the expected value.

* `α`, `d`, `hd`, `f`, `c`, `h`: as in `le_expect_of_charged`, with the inequality reversed

The result is `E f ≤ c`. -/
theorem expect_le_of_charged {α : Type} {d : FinDist ℝ α} (hd : d.IsProb) {f : α → ℝ} {c : ℝ}
    (h : ∀ a, d.Charges a → f a ≤ c) : d.expect f ≤ c := by
  have h1 := FinDist.domQB_expect_mono d hd.1 f (fun _ => c) h
  rwa [FinDist.domQB_expect_const, hd.2, one_smul] at h1

namespace Proposal

variable {D : Proposal n St Ar Ah Γ Θ}

/-! ### The equations -/

/-- The law of the next state after an action of the menu is a probability.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `s`, `hs`: a state that is not terminal
* `a`, `ha`: an action of the menu

The result is `IsProb`. -/
theorem nextLaw_isProb (hD : D.Ok) {s : St} (hs : D.model.terminal s = false) {a : Ar}
    (ha : a ∈ D.model.robotMenu s) : (nextLaw D.model D.model.joint s a).IsProb :=
  (hD.wf.joint_joint s hs).1.bind fun q hq h0 =>
    hD.wf.form.trans_prob s hs a ha q.1 ((hD.wf.joint_joint s hs).2 q.1 ⟨q.2, hq, h0⟩)

/-- At the end, the least probability of harm and the probability of harm are 1 or 0.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `π`: the robot's policy
* `s`, `hs`: a terminal state

The result is the value of both. -/
theorem harm_end (π : St → FinDist ℝ Ar) {s : St} (hs : D.model.terminal s = true) :
    D.leastHarm s = (if D.harmful s then 1 else 0) ∧
      D.harmChance π s = if D.harmful s then 1 else 0 := by
  constructor
  · rw [leastHarm, below_eq]
    simp only [hs, ite_true]
  · rw [harmChance, below_eq]
    simp only [hs, ite_true]

/-- **The least probability of harm, step by step**: before the end it is the least expected value
at the next state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `s`, `hs`: a state that is not terminal

The result is `V(s) = min_a E[V(s')|s,a]`. -/
theorem leastHarm_step (hD : D.Ok) {s : St} (hs : D.model.terminal s = false) :
    D.leastHarm s = lmin (D.after D.leastHarm s) (D.model.robotMenu s) := by
  refine (below_eq _ _ _).trans ?_
  simp only [hs, Bool.false_eq_true, ite_false]
  exact lmin_congr _ fun a ha => after_reads hD hs ha fun s' hs' => ite_eq_left hs'

/-- **The probability of harm, step by step.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `π`, `hπ`: a policy of the robot
* `s`, `hs`: a state that is not terminal

The result is `H(s) = E_{a ∼ π(s)} E[H(s')|s,a]`. -/
theorem harmChance_step (hD : D.Ok) {π : St → FinDist ℝ Ar} (hπ : IsPolicy D.model.robotMenu π)
    {s : St} (hs : D.model.terminal s = false) :
    D.harmChance π s = (π s).expect (D.after (D.harmChance π) s) := by
  refine (below_eq _ _ _).trans ?_
  simp only [hs, Bool.false_eq_true, ite_false]
  exact FinDist.expect_congr _ _ _ fun a ha h0 =>
    after_reads hD hs ((hπ s).1 a.1 ⟨a.2, ha, h0⟩) fun s' hs' => ite_eq_left hs'

/-! ### The least probability of harm is the least one -/

/-- **No policy has a smaller probability of harm.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `π`, `hπ`: a policy of the robot
* `s`: the state

The result is `V(s) ≤ H(s)`. -/
theorem leastHarm_le (hD : D.Ok) {π : St → FinDist ℝ Ar} (hπ : IsPolicy D.model.robotMenu π)
    (s : St) : D.leastHarm s ≤ D.harmChance π s := by
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    cases hs : D.model.terminal s with
    | true => rw [(harm_end π hs).1, (harm_end π hs).2]
    | false =>
      rw [leastHarm_step hD hs, harmChance_step hD hπ hs]
      refine le_expect_of_charged ((hπ s).2 (hD.wf.form.robotMenu_ok s hs).1) fun a ha => ?_
      have ha' := (hπ s).1 a ha
      exact (lmin_le _ ha').trans (FinDist.domQB_expect_mono _ (nextLaw_isProb hD hs ha').1 _ _
        fun s' hs' => ih _ (nextLaw_rank_lt hD.wf hD.wf.joint_joint hs ha' hs') s' rfl)

/-- **Some policy reaches the least probability of harm**, at every state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws

The result is a policy with `H = V`. -/
theorem leastHarm_reached (hD : D.Ok) :
    ∃ π, IsPolicy D.model.robotMenu π ∧ ∀ s, D.harmChance π s = D.leastHarm s := by
  have h : ∀ s, ∃ d : FinDist ℝ Ar, ((∀ a, d.Charges a → a ∈ D.model.robotMenu s) ∧
      (D.model.robotMenu s ≠ [] → d.IsProb)) ∧ (D.model.terminal s = false →
        d.expect (D.after D.leastHarm s) = D.leastHarm s) := fun s => by
    cases hs : D.model.terminal s with
    | true => exact ⟨uniformTie (D.model.robotMenu s), ⟨uniformTie_isTie.onList _,
        uniformTie_isTie.prob _⟩, fun h => Bool.noConfusion h⟩
    | false =>
      obtain ⟨a, ha, e⟩ := exists_lmin_eq (D.after D.leastHarm s) (hD.wf.form.robotMenu_ok s hs).1
      refine ⟨FinDist.pure a, ⟨fun b hb => ?_, fun _ => FinDist.isProb_pure _⟩, fun _ => ?_⟩
      · obtain rfl : b = a := FinDist.Charges.of_pure hb
        exact ha
      · rw [FinDist.expect_pure, leastHarm_step hD hs, e]
  choose π hπ hv using h
  refine ⟨π, hπ, fun s => ?_⟩
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    cases hs : D.model.terminal s with
    | true => rw [(harm_end π hs).1, (harm_end π hs).2]
    | false =>
      rw [harmChance_step hD hπ hs, ← hv s hs]
      exact FinDist.expect_congr _ _ _ fun a ha h0 =>
        after_reads hD hs ((hπ s).1 a.1 ⟨a.2, ha, h0⟩) fun s' hs' => ih _ hs' s' rfl

/-- **Both contributions are at least 0** for every action of the menu.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `π`: the robot's policy
* `s`, `hs`: a state that is not terminal
* `a`, `ha`: an action of the menu

The result is this for both readings. -/
theorem harm_nonneg (hD : D.Ok) (π : St → FinDist ℝ Ar) {s : St}
    (hs : D.model.terminal s = false) {a : Ar} (ha : a ∈ D.model.robotMenu s) :
    0 ≤ D.harmLeast π s a ∧ 0 ≤ D.harmGiven π s a := by
  refine ⟨?_, sub_nonneg.2 (lmin_le _ ha)⟩
  rw [harmLeast, leastHarm_step hD hs]
  exact sub_nonneg.2 (lmin_le _ ha)

/-! ### The first reading: the sum over a play -/

/-- **One step of the first reading**: the mean contribution is the mean rise of the least
probability of harm.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `π`, `hπ`: a policy of the robot
* `s`, `hs`: a state that is not terminal

The result is `E[V(s')|s] = V(s) + E_{a ∼ π(s)} ρ(s,a)`. -/
theorem leastHarm_mean (hD : D.Ok) {π : St → FinDist ℝ Ar} (hπ : IsPolicy D.model.robotMenu π)
    {s : St} (hs : D.model.terminal s = false) :
    (D.model.stepLaw π D.model.joint s).expect D.leastHarm =
      D.leastHarm s + (π s).expect (D.harmLeast π s) := by
  have hp := (hπ s).2 (hD.wf.form.robotMenu_ok s hs).1
  have e : (π s).expect (D.after D.leastHarm s) =
      (π s).expect fun a => D.harmLeast π s a + D.leastHarm s := by
    refine congrArg _ (funext fun a => ?_)
    rw [harmLeast, sub_add_cancel]
  show ((π s).bind fun a => nextLaw D.model D.model.joint s a).expect D.leastHarm = _
  rw [FinDist.expect_bind]
  exact e.trans ((expect_add_const hp _ _).trans (add_comm _ _))

/-- **The sum of the contributions over `k` steps** is, on average, the rise of the least
probability of harm.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `π`, `hπ`: a policy of the robot
* `k`: the number of steps
* `s`: the start state

The result is `E V(s_k) = V(s) + E Σ_{j<k} ρ(s_j, a_j)`. -/
theorem harm_sum (hD : D.Ok) {π : St → FinDist ℝ Ar} (hπ : IsPolicy D.model.robotMenu π) :
    ∀ (k : ℕ) (s : St), laterOf D.model.terminal (D.model.stepLaw π D.model.joint) D.leastHarm k s =
      D.leastHarm s + sumOf D.model.terminal (D.model.stepLaw π D.model.joint)
        (fun s => (π s).expect (D.harmLeast π s)) k s := by
  intro k
  induction k with
  | zero => exact fun s => (add_zero _).symm
  | succ k ih =>
    intro s
    cases hs : D.model.terminal s with
    | true => simp only [laterOf, sumOf, hs, ite_true, add_zero]
    | false =>
      simp only [laterOf, sumOf, hs, Bool.false_eq_true, ite_false]
      rw [show laterOf D.model.terminal (D.model.stepLaw π D.model.joint) D.leastHarm k = fun s =>
        D.leastHarm s + sumOf D.model.terminal (D.model.stepLaw π D.model.joint)
          (fun s => (π s).expect (D.harmLeast π s)) k s from funext ih, FinDist.expect_add_fun,
        leastHarm_mean hD hπ hs, add_assoc]

/-- **The probability of harm is the unavoidable part plus the sum of the robot's contributions**,
in the first reading.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `π`, `hπ`: a policy of the robot
* `k`, `s`, `hk`: a number of steps that is at least the rank of the start state, so that every
  play has ended

The result is `P(harm) = V(s) + E Σ_j ρ(s_j, a_j)`. -/
theorem harmChance_eq_sum (hD : D.Ok) {π : St → FinDist ℝ Ar}
    (hπ : IsPolicy D.model.robotMenu π) {k : ℕ} {s : St} (hk : D.model.rank s ≤ k) :
    D.harmChance π s = D.leastHarm s +
      sumOf D.model.terminal (D.model.stepLaw π D.model.joint)
        (fun s => (π s).expect (D.harmLeast π s)) k s := by
  rw [← harm_sum hD hπ]
  induction k generalizing s with
  | zero =>
    cases hs : D.model.terminal s with
    | true => exact (harm_end π hs).2.trans (harm_end π hs).1.symm
    | false =>
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hD.wf.form.robotMenu_ok s hs).1
      obtain ⟨s', hs'⟩ := exists_charged (nextLaw_isProb hD hs ha)
      have := nextLaw_rank_lt hD.wf hD.wf.joint_joint hs ha hs'
      omega
  | succ k ih =>
    cases hs : D.model.terminal s with
    | true =>
      simp only [laterOf, hs, ite_true]
      exact (harm_end π hs).2.trans (harm_end π hs).1.symm
    | false =>
      simp only [laterOf, hs, Bool.false_eq_true, ite_false]
      rw [harmChance_step hD hπ hs]
      show _ = ((π s).bind fun a => nextLaw D.model D.model.joint s a).expect _
      rw [FinDist.expect_bind]
      refine FinDist.expect_congr _ _ _ fun a ha h0 => after_reads hD hs
        ((hπ s).1 a.1 ⟨a.2, ha, h0⟩) fun s' hs' => ih (by omega)

/-! ### The second reading: a bound -/

/-- **The second reading bounds the probability of harm**, if its mean is small at every state: also
at states that this policy does not visit.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `π`, `hπ`: a policy of the robot
* `c`, `hc`, `h`: a bound of the mean contribution at every state that is not terminal
* `s`: the start state

The result is `P(harm) ≤ V(s) + rank(s)·c`. -/
theorem harm_le_of_given (hD : D.Ok) {π : St → FinDist ℝ Ar} (hπ : IsPolicy D.model.robotMenu π)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ s, D.model.terminal s = false →
      (π s).expect (D.harmGiven π s) ≤ c) (s : St) :
    D.harmChance π s ≤ D.leastHarm s + D.model.rank s * c := by
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    cases hs : D.model.terminal s with
    | true =>
      rw [(harm_end π hs).1, (harm_end π hs).2]
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hc)
    | false =>
      have hp := (hπ s).2 (hD.wf.form.robotMenu_ok s hs).1
      -- the action that the least probability of harm would take
      obtain ⟨a, ha, e⟩ := exists_lmin_eq (D.after D.leastHarm s) (hD.wf.form.robotMenu_ok s hs).1
      have h1 : D.harmChance π s = lmin (D.after (D.harmChance π) s) (D.model.robotMenu s) +
          (π s).expect (D.harmGiven π s) := by
        rw [harmChance_step hD hπ hs, add_comm, ← expect_add_const hp]
        refine congrArg _ (funext fun b => ?_)
        rw [harmGiven, sub_add_cancel]
      have h2 : D.after (D.harmChance π) s a ≤
          D.after D.leastHarm s a + (D.model.rank s - 1) * c := by
        rw [after, after, ← expect_add_const (nextLaw_isProb hD hs ha)]
        refine FinDist.domQB_expect_mono _ (nextLaw_isProb hD hs ha).1 _ _ fun s' hs' => ?_
        have hlt := nextLaw_rank_lt hD.wf hD.wf.joint_joint hs ha hs'
        have h3 : (D.model.rank s' : ℝ) ≤ D.model.rank s - 1 := by
          have : D.model.rank s' + 1 ≤ D.model.rank s := hlt
          have h4 : ((D.model.rank s' + 1 : ℕ) : ℝ) ≤ D.model.rank s := Nat.cast_le.2 this
          push_cast at h4
          linarith
        have := mul_le_mul_of_nonneg_right h3 hc
        linarith [ih _ hlt s' rfl]
      have h3 := lmin_le (D.after (D.harmChance π) s) ha
      rw [h1, leastHarm_step hD hs, e]
      linarith [h s hs]

end Proposal

end SafeAgents.Constrained

import SafeAgents.Power.Axioms.C
import SafeAgents.Power.Axioms.I

/-!
# Realisation on the Round domain

Steps R1 to R3 of `notes/phase-a-gac-ip.md`, Section 9 (the closure lemmas of step R0,
`RoundModel.prodStatic_wf` and `RoundModel.gadget_wf`, are beside their operations in
`SafeAgents/Power/Axioms/Gadgets.lean`). The four realising models of Section 2 of the note,
with their well-formedness: `succModel` (R1), `lawModel` (R2), `profileModel` (R3) and
`staticModel` (R4); the simulation lemma `GACSim` with its instances; and the facts `LemmaV1` to
`LemmaV5`, on the Round domain `roundDomain ℝ` under the readings (C2a), (C3), (C4a) and (C5a).
Specification: `notes/phase-a-gac-ip.md`, Section 2. Beside the laws of the step: the law of the
trajectories over an ordered semiring, with the conditioning on the first step
(`RoundModel.trajCond`), step U3 of `notes/phase-a-ip-findings.md`, Section 7.
-/

namespace SafeAgents

/-! ### Laws of the step of a model of the Round domain -/

namespace RoundModel

variable {n : ℕ} {St Ar Ah Γ K : Type}

/-- a state charged by the step law at a state that is not terminal has a lower rank, for a
policy on the menus and a joint law.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars of the model (implicit)
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of the weights
* `M`: the model (implicit)
* `hM`: `M` satisfies the laws of the Round domain (`WF`)
* `π`: the robot's policy (implicit)
* `hπ`: `π` is a policy on the robot's menus
* `ν`: the joint law of the humans' joint action at each state (implicit)
* `hν`: `ν` is a joint law (`IsJoint`)
* `s`: the state (implicit)
* `hs`: `s` is not terminal
* `y`: the next state (implicit)
* `hy`: the step law `M.stepLaw π ν s` charges `y`

The result is `M.rank y < M.rank s`. -/
theorem stepLaw_rank_lt [Semiring K] [PartialOrder K] {M : RoundModel n St Ar Ah Γ K}
    (hM : M.WF) {π : St → FinDist K Ar} (hπ : IsPolicy M.robotMenu π)
    {ν : St → FinDist K (List Ah)} (hν : M.toRoundForm.IsJoint ν) {s : St}
    (hs : M.terminal s = false) {y : St} (hy : (M.stepLaw π ν s).Charges y) :
    M.rank y < M.rank s := by
  obtain ⟨ar, har, hy₁⟩ := FinDist.Charges.of_bind hy
  obtain ⟨as, has, hy₂⟩ := FinDist.Charges.of_bind hy₁
  exact hM.form.rank_lt s hs ar ((hπ s).1 ar har) as ((hν s hs).2 as has) y hy₂

/-- the step law at a state that is not terminal is a probability, for a policy on the menus and
a joint law.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars of the model (implicit)
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the weights form an ordered semiring
* `M`: the model (implicit)
* `hM`: `M` satisfies the laws of the Round domain
* `π`: the robot's policy (implicit)
* `hπ`: `π` is a policy on the robot's menus
* `ν`: the joint law of the humans (implicit)
* `hν`: `ν` is a joint law
* `s`: the state (implicit)
* `hs`: `s` is not terminal

The result is that `M.stepLaw π ν s` is a probability (`IsProb`). -/
theorem stepLaw_isProb [Semiring K] [PartialOrder K] [IsOrderedRing K]
    {M : RoundModel n St Ar Ah Γ K} (hM : M.WF) {π : St → FinDist K Ar}
    (hπ : IsPolicy M.robotMenu π) {ν : St → FinDist K (List Ah)} (hν : M.toRoundForm.IsJoint ν)
    {s : St} (hs : M.terminal s = false) : (M.stepLaw π ν s).IsProb :=
  FinDist.IsProb.bind ((hπ s).2 (hM.form.robotMenu_ok s hs).1) fun p hp hp0 =>
    FinDist.IsProb.bind (hν s hs).1 fun q hq hq0 =>
      hM.form.trans_prob s hs p.1 ((hπ s).1 p.1 ⟨p.2, hp, hp0⟩) q.1 ((hν s hs).2 q.1 ⟨q.2, hq, hq0⟩)

end RoundModel

namespace RoundForm

variable {n : ℕ} {St Ar Ah K : Type}

/-- at a terminal state no further state follows.

* `n`, `St`, `Ar`, `Ah`, `K`: the number of humans, the states, the robot's and the humans'
  actions and the scalars of the model (implicit)
* `[One K]`, `[Mul K]`: the 1 and the product of the weights
* `F`: the round form
* `πr`: the robot's policy
* `ν`: the joint law of the humans
* `k`: the bound on the number of further steps
* `s`: the state (implicit)
* `hs`: `s` is terminal

The result is that the law of the following states (`restLawAux`) is the point mass on `[]`. -/
theorem restLawAux_terminal [One K] [Mul K] (F : RoundForm n St Ar Ah K)
    (πr : St → FinDist K Ar) (ν : St → FinDist K (List Ah)) (k : ℕ) {s : St}
    (hs : F.terminal s = true) : F.restLawAux πr ν k s = FinDist.pure [] := by
  cases k <;> simp [restLawAux, hs]

/-- at a terminal state the probability of reaching a set is 1 or 0, as the state lies in it or
not.

* `n`, `St`, `Ar`, `Ah`, `K`: the number of humans, the states, the robot's and the humans'
  actions and the scalars of the model (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `F`: the round form
* `πr`: the robot's policy
* `ν`: the joint law of the humans
* `t`: the set of states to reach
* `s`: the state (implicit)
* `hs`: `s` is terminal

The result is `F.reachProb πr ν t s = if t s then 1 else 0`. -/
theorem reachProb_terminal [Semiring K] (F : RoundForm n St Ar Ah K) (πr : St → FinDist K Ar)
    (ν : St → FinDist K (List Ah)) (t : St → Bool) {s : St} (hs : F.terminal s = true) :
    F.reachProb πr ν t s = if t s then 1 else 0 := by
  simp [reachProb, restLaw, restLawAux_terminal F πr ν _ hs]

/-- under the point masses on a robot action and on a joint action, the step law denotes the
transition law at these actions.

* `n`, `St`, `Ar`, `Ah`, `K`: the number of humans, the states, the robot's and the humans'
  actions and the scalars of the model (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `F`: the round form
* `ar`: the robot's action, played surely
* `ν`: the joint law of the humans
* `as`: the joint action of the humans
* `s`: the state
* `hν`: `ν s` is the point mass on `as`

The result is the equation of the two laws as finite measures (`toFinsupp`). -/
theorem stepLaw_pure_toFinsupp [Semiring K] (F : RoundForm n St Ar Ah K) (ar : Ar)
    (ν : St → FinDist K (List Ah)) (as : List Ah) (s : St) (hν : ν s = FinDist.pure as) :
    (F.stepLaw (fun _ => FinDist.pure ar) ν s).toFinsupp = (F.trans s ar as).toFinsupp := by
  rw [stepLaw, hν, FinDist.toFinsupp_bind, FinDist.toFinsupp_pure, Meas.pure_bind,
    FinDist.toFinsupp_bind, FinDist.toFinsupp_pure, Meas.pure_bind]

/-- a one-human joint action is the action of that human, from its menu.

* `St`, `Ar`, `Ah`, `K`: the states, the robot's and the humans' actions and the scalars of
  the model (implicit)
* `F`: a round form with one human
* `s`: the state
* `a`: the human's action (implicit)
* `ha`: `a` is on the human's menu at `s`

The result is that `[a]` is a joint action at `s`. -/
theorem jointAction_singleton (F : RoundForm 1 St Ar Ah K) (s : St) {a : Ah}
    (ha : a ∈ F.humanMenu 0 s) : F.JointAction s [a] := by
  refine ⟨rfl, le_refl _, fun h a' ha' => ?_⟩
  obtain rfl : h = 0 := Subsingleton.elim h 0
  simp only [Fin.val_zero, List.getElem?_cons_zero, Option.some.injEq] at ha'
  exact ha' ▸ ha

/-- the point mass on the action `a` of the one human is a joint law if `a` is on the menu at
every state that is not terminal.

* `St`, `Ar`, `Ah`, `K`: the states, the robot's and the humans' actions and the scalars of
  the model (implicit)
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the weights form an ordered semiring
* `F`: a round form with one human
* `a`: the human's action at each state (implicit)
* `ha`: `a s` is on the menu at every state `s` that is not terminal

The result is that `s ↦ δ_{[a s]}` is a joint law (`IsJoint`). -/
theorem isJoint_pure_singleton [Semiring K] [PartialOrder K] [IsOrderedRing K]
    (F : RoundForm 1 St Ar Ah K) {a : St → Ah}
    (ha : ∀ s, F.terminal s = false → a s ∈ F.humanMenu 0 s) :
    F.IsJoint fun s => FinDist.pure [a s] := fun s hs =>
  ⟨FinDist.isProb_pure _, fun _ has => (FinDist.Charges.of_pure has) ▸
    F.jointAction_singleton s (ha s hs)⟩

end RoundForm

/-! ### The law of the trajectories over an ordered semiring (step U3)

Step U3 of `notes/phase-a-ip-findings.md`, Section 7: the lemmas on the law of the trajectories
that Section 5 of the note needs, over any ordered semiring `K` instead of ℝ, and the
conditioning on the first step (`RoundModel.trajCond`). -/

namespace FinDist

/-- a probability charges some point, over any nontrivial ordered semiring.

* `K`: the scalars (implicit)
* `α`: the points (implicit)
* `[Semiring K]`, `[LE K]`: the arithmetic and order of the weights
* `[Nontrivial K]`: `0 ≠ 1` in `K`
* `d`: the weighted list (implicit)
* `hd`: `d` is a probability (weights `≥ 0`, total mass 1)

The result is that some point `a` is charged by `d` (an entry with a weight other than 0). -/
theorem trajExists_charges_of_isProb {K α : Type} [Semiring K] [LE K] [Nontrivial K]
    {d : FinDist K α} (hd : d.IsProb) : ∃ a, d.Charges a := by
  by_contra hne
  have hne : ∀ a, ¬ d.Charges a := not_exists.1 hne
  have h0 : d.mass = 0 := by
    unfold FinDist.mass
    refine List.sum_eq_zero fun w hw => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
    by_contra h0
    exact hne p.1 ⟨p.2, hp, h0⟩
  rw [hd.2] at h0
  exact one_ne_zero h0

end FinDist

namespace RoundModel

variable {n : ℕ} {St Ar Ah Γ K : Type}

section Traj

variable [Semiring K] [PartialOrder K] [IsOrderedRing K] [Nontrivial K]
  {M : RoundModel n St Ar Ah Γ K} {π : St → FinDist K Ar} {ν : St → FinDist K (List Ah)}

/-- a state that is not terminal has a positive rank.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars of the model (implicit)
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the weights form an ordered semiring
* `[Nontrivial K]`: `0 ≠ 1` in `K`
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `ν`: the joint law of the humans' joint action at each state (implicit)
* `hM`: `M` satisfies the laws of the Round domain (`WF`)
* `hπ`: `π` is a policy on the robot's menus
* `hν`: `ν` is a joint law (`IsJoint`)
* `s`: the state (implicit)
* `hs`: `s` is not terminal

The result is `0 < M.rank s`. -/
theorem trajRank_pos (hM : M.WF) (hπ : IsPolicy M.robotMenu π) (hν : M.toRoundForm.IsJoint ν)
    {s : St} (hs : M.terminal s = false) : 0 < M.rank s := by
  obtain ⟨y, hy⟩ := FinDist.trajExists_charges_of_isProb (stepLaw_isProb hM hπ hν hs)
  exact Nat.zero_lt_of_lt (stepLaw_rank_lt hM hπ hν hs hy)

omit [Nontrivial K] in
/-- the law of the trajectories, cut after any number of steps, is a probability.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars of the model (implicit)
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the weights form an ordered semiring
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `ν`: the joint law of the humans' joint action at each state (implicit)
* `hM`: `M` satisfies the laws of the Round domain (`WF`)
* `hπ`: `π` is a policy on the robot's menus
* `hν`: `ν` is a joint law (`IsJoint`)
* `k`: the cut, the number of steps after which the law is cut off
* `s`: the start state

The result is that `M.restLawAux π ν k s` is a probability, for every cut `k` and start
state `s`. -/
theorem trajRestLawAux_isProb (hM : M.WF) (hπ : IsPolicy M.robotMenu π)
    (hν : M.toRoundForm.IsJoint ν) : ∀ k s, (M.restLawAux π ν k s).IsProb
  | 0, _ => FinDist.isProb_pure _
  | k + 1, s => by
    cases hs : M.terminal s
    · simp only [RoundForm.restLawAux, hs, Bool.false_eq_true, ↓reduceIte]
      exact FinDist.IsProb.bind (stepLaw_isProb hM hπ hν hs) fun p _ _ =>
        (trajRestLawAux_isProb hM hπ hν k p.1).map _
    · simp only [RoundForm.restLawAux, hs, ↓reduceIte]
      exact FinDist.isProb_pure _

omit [Nontrivial K] in
/-- the law of the trajectories is a probability.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars of the model (implicit)
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the weights form an ordered semiring
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `ν`: the joint law of the humans' joint action at each state (implicit)
* `hM`: `M` satisfies the laws of the Round domain (`WF`)
* `hπ`: `π` is a policy on the robot's menus
* `hν`: `ν` is a joint law (`IsJoint`)
* `s`: the start state

The result is that `M.restLaw π ν s` is a probability. -/
theorem trajRestLaw_isProb (hM : M.WF) (hπ : IsPolicy M.robotMenu π)
    (hν : M.toRoundForm.IsJoint ν) (s : St) : (M.restLaw π ν s).IsProb :=
  trajRestLawAux_isProb hM hπ hν _ s

/-- one more step of the cut changes nothing once the cut reaches the rank.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars of the model (implicit)
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the weights form an ordered semiring
* `[Nontrivial K]`: `0 ≠ 1` in `K`
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `ν`: the joint law of the humans' joint action at each state (implicit)
* `hM`: `M` satisfies the laws of the Round domain (`WF`)
* `hπ`: `π` is a policy on the robot's menus
* `hν`: `ν` is a joint law (`IsJoint`)
* `k`: the cut, the number of steps after which the law is cut off
* `s`: the start state; the unnamed hypothesis after it is `M.rank s ≤ k`

The result is that, for every `k ≥ M.rank s`, the cuts after `k + 1` and after `k` steps from
`s` have the same denotation. -/
theorem trajRestLawAux_succ (hM : M.WF) (hπ : IsPolicy M.robotMenu π)
    (hν : M.toRoundForm.IsJoint ν) :
    ∀ k s, M.rank s ≤ k →
      (M.restLawAux π ν (k + 1) s).toFinsupp = (M.restLawAux π ν k s).toFinsupp := by
  intro k
  induction k with
  | zero =>
    intro s hk
    cases hs : M.terminal s
    · exact absurd (trajRank_pos hM hπ hν hs) (by omega)
    · rw [RoundForm.restLawAux_terminal _ _ _ _ hs, RoundForm.restLawAux_terminal _ _ _ _ hs]
  | succ k ih =>
    intro s hk
    cases hs : M.terminal s
    · simp only [RoundForm.restLawAux, hs, Bool.false_eq_true, ↓reduceIte]
      refine FinDist.toFinsupp_bind_congr _ fun y hy => ?_
      have hy' := stepLaw_rank_lt hM hπ hν hs hy
      rw [FinDist.toFinsupp_map, FinDist.toFinsupp_map]
      exact congrArg _ (ih y (by omega))
    · rw [RoundForm.restLawAux_terminal _ _ _ _ hs, RoundForm.restLawAux_terminal _ _ _ _ hs]

/-- a cut at or beyond the rank denotes the law of the trajectories.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars of the model (implicit)
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the weights form an ordered semiring
* `[Nontrivial K]`: `0 ≠ 1` in `K`
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `ν`: the joint law of the humans' joint action at each state (implicit)
* `hM`: `M` satisfies the laws of the Round domain (`WF`)
* `hπ`: `π` is a policy on the robot's menus
* `hν`: `ν` is a joint law (`IsJoint`)
* `k`: the cut, the number of steps after which the law is cut off
* `s`: the start state; the unnamed hypothesis after it is `M.rank s ≤ k`

The result is that, for every `k ≥ M.rank s`, the cut after `k` steps from `s` and
`M.restLaw π ν s` have the same denotation. -/
theorem trajRestLawAux_eq_restLaw (hM : M.WF) (hπ : IsPolicy M.robotMenu π)
    (hν : M.toRoundForm.IsJoint ν) :
    ∀ k s, M.rank s ≤ k → (M.restLawAux π ν k s).toFinsupp = (M.restLaw π ν s).toFinsupp := by
  intro k
  induction k with
  | zero =>
    intro s hk
    have : M.rank s = 0 := by omega
    rw [RoundForm.restLaw, this]
  | succ k ih =>
    intro s hk
    rcases Nat.le_succ_iff.1 hk with hk | hk
    · rw [trajRestLawAux_succ hM hπ hν k s hk, ih s hk]
    · rw [RoundForm.restLaw, hk]

/-- **the law of the trajectories, one step at a time**: at a state that is not terminal, an
expectation over the trajectories is the expectation over the next state of the expectation over
the trajectories from there.  In a formula:
`E_{rest ∼ R(s)}[F(rest)] = E_{y ∼ T(s)} E_{rest ∼ R(y)}[F(y :: rest)]`, with `R` the law of the
trajectories (`restLaw`) and `T` the law of the next state (`stepLaw`).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars of the model (implicit)
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the weights form an ordered semiring
* `[Nontrivial K]`: `0 ≠ 1` in `K`
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `ν`: the joint law of the humans' joint action at each state (implicit)
* `hM`: `M` satisfies the laws of the Round domain (`WF`)
* `hπ`: `π` is a policy on the robot's menus
* `hν`: `ν` is a joint law (`IsJoint`)
* `s`: the state (implicit)
* `hs`: `s` is not terminal
* `F`: the integrand, a function of the list of the later states

The result is that equation. -/
theorem trajExpect_restLaw_step (hM : M.WF) (hπ : IsPolicy M.robotMenu π)
    (hν : M.toRoundForm.IsJoint ν) {s : St} (hs : M.terminal s = false) (F : List St → K) :
    (M.restLaw π ν s).expect F =
      (M.stepLaw π ν s).expect fun y => (M.restLaw π ν y).expect fun rest => F (y :: rest) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt (trajRank_pos hM hπ hν hs)
  rw [RoundForm.restLaw, hr, zero_add]
  simp only [RoundForm.restLawAux, hs, Bool.false_eq_true, ↓reduceIte]
  rw [FinDist.expect_bind]
  refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
  have hy := stepLaw_rank_lt hM hπ hν hs ⟨p.2, hp, hp0⟩
  rw [FinDist.expect_map, ← FinDist.expect_toFinsupp,
    trajRestLawAux_eq_restLaw hM hπ hν r p.1 (by omega), FinDist.expect_toFinsupp]

omit [PartialOrder K] [IsOrderedRing K] [Nontrivial K] in
/-- at a terminal state the law of the trajectories is the point mass on the empty list.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars of the model (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `ν`: the joint law of the humans' joint action at each state (implicit)
* `s`: the state (implicit)
* `hs`: `s` is terminal

The result is `M.restLaw π ν s = FinDist.pure []`. -/
theorem trajRestLaw_terminal {s : St} (hs : M.terminal s = true) :
    M.restLaw π ν s = FinDist.pure [] :=
  RoundForm.restLawAux_terminal _ _ _ _ hs

omit [PartialOrder K] [IsOrderedRing K] [Nontrivial K] in
/-- the expectation of a function that is 0 off one point: the weight of the point times the
value there.  In a formula: `E_μ[1{a = y} c] = μ(y) c`.

* `K`: the scalars (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `α`: the points (implicit)
* `[DecidableEq α]`: equality of points is decidable
* `μ`: the finite measure
* `y`: the point
* `c`: the value at `y`

The result is that equation. -/
private theorem trajExpect_ite {α : Type} [DecidableEq α] (μ : Meas K α) (y : α) (c : K) :
    Meas.expect μ (fun a => if a = y then c else 0) = μ y * c := by
  unfold Meas.expect
  simp only [smul_eq_mul, mul_ite, mul_zero, Finsupp.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, zero_mul]

/-- **the weight of a trajectory, one step at a time**: at a state that is not terminal, the
weight of `y :: rest` in the law of the trajectories is the weight of `y` in the law of the next
state times the weight of `rest` in the law of the trajectories from `y`.  In a formula:
`R(s)(y :: rest) = T(s)(y) R(y)(rest)`, as denotations (`toFinsupp`).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars of the model (implicit)
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the weights form an ordered semiring
* `[Nontrivial K]`: `0 ≠ 1` in `K`
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `ν`: the joint law of the humans' joint action at each state (implicit)
* `hM`: `M` satisfies the laws of the Round domain (`WF`)
* `hπ`: `π` is a policy on the robot's menus
* `hν`: `ν` is a joint law (`IsJoint`)
* `s`: the state (implicit)
* `hs`: `s` is not terminal
* `y`: the next state
* `rest`: the later states

The result is that equation. -/
theorem trajWeight_cons (hM : M.WF) (hπ : IsPolicy M.robotMenu π)
    (hν : M.toRoundForm.IsJoint ν) {s : St} (hs : M.terminal s = false) (y : St)
    (rest : List St) :
    (M.restLaw π ν s).toFinsupp (y :: rest) =
      (M.stepLaw π ν s).toFinsupp y * (M.restLaw π ν y).toFinsupp rest := by
  classical
  rw [FinDist.toFinsupp_apply, FinDist.weight_eq_expect, trajExpect_restLaw_step hM hπ hν hs,
    ← FinDist.expect_toFinsupp, ← trajExpect_ite]
  refine Meas.expect_congr fun y' _ => ?_
  simp only [List.cons.injEq]
  split_ifs with h
  · subst h
    rw [FinDist.toFinsupp_apply, FinDist.weight_eq_expect]
    exact FinDist.expect_congr _ _ _ fun p _ _ => by simp
  · simp [h, FinDist.expect]

/-- at a state that is not terminal the law of the trajectories gives the empty list weight 0.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars of the model (implicit)
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the weights form an ordered semiring
* `[Nontrivial K]`: `0 ≠ 1` in `K`
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `ν`: the joint law of the humans' joint action at each state (implicit)
* `hM`: `M` satisfies the laws of the Round domain (`WF`)
* `hπ`: `π` is a policy on the robot's menus
* `hν`: `ν` is a joint law (`IsJoint`)
* `s`: the state (implicit)
* `hs`: `s` is not terminal

The result is `(M.restLaw π ν s).toFinsupp [] = 0`. -/
theorem trajWeight_nil (hM : M.WF) (hπ : IsPolicy M.robotMenu π)
    (hν : M.toRoundForm.IsJoint ν) {s : St} (hs : M.terminal s = false) :
    (M.restLaw π ν s).toFinsupp [] = 0 := by
  classical
  rw [FinDist.toFinsupp_apply, FinDist.weight_eq_expect, trajExpect_restLaw_step hM hπ hν hs]
  simp [FinDist.expect]

/-- at a state that is not terminal the law of the next state is the image of the law of the
trajectories under the first entry.  In a formula: `T(s)(y) = E_{l ∼ R(s)}[1{head l = y}]`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars of the model (implicit)
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the weights form an ordered semiring
* `[Nontrivial K]`: `0 ≠ 1` in `K`
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `ν`: the joint law of the humans' joint action at each state (implicit)
* `[DecidableEq St]`: equality of states is decidable
* `hM`: `M` satisfies the laws of the Round domain (`WF`)
* `hπ`: `π` is a policy on the robot's menus
* `hν`: `ν` is a joint law (`IsJoint`)
* `s`: the state (implicit)
* `hs`: `s` is not terminal
* `y`: the next state

The result is that equation, with the denotations (`toFinsupp`). -/
private theorem trajStep_weight [DecidableEq St] (hM : M.WF) (hπ : IsPolicy M.robotMenu π)
    (hν : M.toRoundForm.IsJoint ν) {s : St} (hs : M.terminal s = false) (y : St) :
    (M.stepLaw π ν s).toFinsupp y =
      Meas.expect (M.restLaw π ν s).toFinsupp fun l => if l.head? = some y then (1 : K) else 0 := by
  rw [FinDist.expect_toFinsupp, trajExpect_restLaw_step hM hπ hν hs, FinDist.toFinsupp_apply,
    FinDist.weight_eq_expect]
  refine FinDist.expect_congr _ _ _ fun p _ _ => ?_
  simp only [List.head?_cons, Option.some.injEq]
  split_ifs with h
  · rw [← FinDist.mass_eq_expect, (trajRestLaw_isProb hM hπ hν p.1).2]
  · simp [FinDist.expect]

end Traj

section TrajTwo

variable {n₁ n₂ : ℕ} {Ar₁ Ah₁ Γ₁ Ar₂ Ah₂ Γ₂ : Type} [Semiring K] [PartialOrder K]
  [IsOrderedRing K] {M₁ : RoundModel n₁ St Ar₁ Ah₁ Γ₁ K} {π₁ : St → FinDist K Ar₁}
  {ν₁ : St → FinDist K (List Ah₁)} {M₂ : RoundModel n₂ St Ar₂ Ah₂ Γ₂ K}
  {π₂ : St → FinDist K Ar₂} {ν₂ : St → FinDist K (List Ah₂)}

/-- two models on the same states with the same law of the trajectories from `s`: if `s` is
terminal in the first, it is terminal in the second (the law there is the point mass on `[]`,
which a state that is not terminal gives weight 0).

* `St`, `K`: the states and the scalars of both models (implicit)
* `n₁`, `n₂`: the numbers of humans of the two models (implicit)
* `Ar₁`, `Ah₁`, `Γ₁`, `Ar₂`, `Ah₂`, `Γ₂`: the robot's and the humans' actions and the goal
  labels of the two models (implicit)
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the weights form an ordered semiring
* `M₁`, `π₁`, `ν₁`: the first model, its robot's policy and its joint law (implicit)
* `M₂`, `π₂`, `ν₂`: the second model, its robot's policy and its joint law (implicit)
* `[Nontrivial K]`: `0 ≠ 1` in `K`
* `hM₂`: `M₂` satisfies the laws of the Round domain (`WF`)
* `hπ₂`: `π₂` is a policy on the robot's menus of `M₂`
* `hν₂`: `ν₂` is a joint law of `M₂` (`IsJoint`)
* `s`: the state (implicit)
* `h`: the two laws of the trajectories from `s` have the same denotation (`toFinsupp`)
* `hs`: `s` is terminal in `M₁`

The result is `M₂.terminal s = true`. -/
theorem trajTerminal_of_eq [Nontrivial K] (hM₂ : M₂.WF) (hπ₂ : IsPolicy M₂.robotMenu π₂)
    (hν₂ : M₂.toRoundForm.IsJoint ν₂) {s : St}
    (h : (M₁.restLaw π₁ ν₁ s).toFinsupp = (M₂.restLaw π₂ ν₂ s).toFinsupp)
    (hs : M₁.terminal s = true) : M₂.terminal s = true := by
  cases hs₂ : M₂.terminal s
  · have h0 := trajWeight_nil hM₂ hπ₂ hν₂ hs₂
    rw [← h, trajRestLaw_terminal hs, FinDist.toFinsupp_pure] at h0
    exact absurd h0 (by simp [Meas.pure])
  · rfl

/-- **the conditioning on the first step**: two models on the same states with the same law of
the trajectories from a state `s` that is terminal in neither have the same law of the next
state at `s`, and the same law of the trajectories from every next state of positive weight.
In a formula: `R₁(s) = R₂(s)` gives `T₁(s) = T₂(s)` and `R₁(y) = R₂(y)` for `T₁(s)(y) ≠ 0`,
since `R(s)(y :: rest) = T(s)(y) R(y)(rest)` (`trajWeight_cons`); all as denotations.

* `St`, `K`: the states and the scalars of both models (implicit)
* `n₁`, `n₂`: the numbers of humans of the two models (implicit)
* `Ar₁`, `Ah₁`, `Γ₁`, `Ar₂`, `Ah₂`, `Γ₂`: the robot's and the humans' actions and the goal
  labels of the two models (implicit)
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the weights form an ordered semiring
* `M₁`, `π₁`, `ν₁`: the first model, its robot's policy and its joint law (implicit)
* `M₂`, `π₂`, `ν₂`: the second model, its robot's policy and its joint law (implicit)
* `[IsDomain K]`: `K` has no zero divisors and `0 ≠ 1` (a field, for instance)
* `hM₁`, `hM₂`: the two models satisfy the laws of the Round domain (`WF`)
* `hπ₁`, `hπ₂`: the two policies are on the robot's menus
* `hν₁`, `hν₂`: the two joint laws are joint laws (`IsJoint`)
* `s`: the state (implicit)
* `hs₁`, `hs₂`: `s` is terminal in neither model
* `h`: the two laws of the trajectories from `s` have the same denotation (`toFinsupp`)

The result is the conjunction: the two laws of the next state at `s` have the same denotation,
and so do the two laws of the trajectories from every `y` of weight other than 0 in the first. -/
theorem trajCond [IsDomain K] (hM₁ : M₁.WF) (hπ₁ : IsPolicy M₁.robotMenu π₁)
    (hν₁ : M₁.toRoundForm.IsJoint ν₁) (hM₂ : M₂.WF) (hπ₂ : IsPolicy M₂.robotMenu π₂)
    (hν₂ : M₂.toRoundForm.IsJoint ν₂) {s : St} (hs₁ : M₁.terminal s = false)
    (hs₂ : M₂.terminal s = false)
    (h : (M₁.restLaw π₁ ν₁ s).toFinsupp = (M₂.restLaw π₂ ν₂ s).toFinsupp) :
    (M₁.stepLaw π₁ ν₁ s).toFinsupp = (M₂.stepLaw π₂ ν₂ s).toFinsupp ∧
      ∀ y, (M₁.stepLaw π₁ ν₁ s).toFinsupp y ≠ 0 →
        (M₁.restLaw π₁ ν₁ y).toFinsupp = (M₂.restLaw π₂ ν₂ y).toFinsupp := by
  classical
  have hT : (M₁.stepLaw π₁ ν₁ s).toFinsupp = (M₂.stepLaw π₂ ν₂ s).toFinsupp := by
    ext y
    rw [trajStep_weight hM₁ hπ₁ hν₁ hs₁, trajStep_weight hM₂ hπ₂ hν₂ hs₂, h]
  refine ⟨hT, fun y hy => ?_⟩
  ext rest
  have h1 := trajWeight_cons hM₁ hπ₁ hν₁ hs₁ y rest
  rw [h, trajWeight_cons hM₂ hπ₂ hν₂ hs₂ y rest, ← hT] at h1
  exact (mul_left_cancel₀ hy h1).symm

end TrajTwo

end RoundModel

/-- the policy of a robot with the one action `()`.

* `St`: the states (implicit)
* `K`: the scalars (implicit)
* `[One K]`: the weight 1 of the point mass

The result is the policy that plays `()` surely at every state. -/
def unitPolicy {St K : Type} [One K] : St → FinDist K Unit := fun _ => FinDist.pure ()

/-- **`unitPolicy` is a policy** on every menu that offers `()` alone.

* `St`: the states (implicit)
* `K`: the scalars (implicit)
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the weights form an ordered semiring
* `menu`: the robot's menu at each state
* `hm`: the menu is `[()]` at every state

The result is `IsPolicy menu unitPolicy`. -/
theorem unitPolicy_isPolicy {St K : Type} [Semiring K] [PartialOrder K] [IsOrderedRing K]
    (menu : St → List Unit) (hm : ∀ s, menu s = [()]) : IsPolicy menu (unitPolicy (K := K)) :=
  fun s => ⟨fun a _ => by rw [hm s]; exact List.mem_singleton.2 rfl,
    fun _ => FinDist.isProb_pure _⟩

/-- the denotation of a list of two weighted points.

* `K`: the scalars (implicit)
* `α`: the outcomes (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `a`, `b`: the two points
* `p`, `r`: their weights

The result is the equation of the denotation with `p δ_a + r δ_b`. -/
theorem FinDist.toFinsupp_pair {K α : Type} [Semiring K] (a b : α) (p r : K) :
    (⟨[(a, p), (b, r)]⟩ : FinDist K α).toFinsupp = Finsupp.single a p + Finsupp.single b r := by
  simp [FinDist.toFinsupp, FinDist.expect, Finsupp.smul_single]

/-- a list of two weighted points with weights `q` and `1 - q`, `0 ≤ q ≤ 1`, is a probability.

* `K`: the scalars (implicit)
* `α`: the outcomes (implicit)
* `[Ring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the weights form an ordered ring
* `a`, `b`: the two points
* `q`: the weight of `a` (implicit)
* `hq0`, `hq1`: `0 ≤ q` and `q ≤ 1`

The result is that the list is a probability (`IsProb`). -/
theorem FinDist.isProb_pair {K α : Type} [Ring K] [PartialOrder K] [IsOrderedRing K] (a b : α)
    {q : K} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : (⟨[(a, q), (b, 1 - q)]⟩ : FinDist K α).IsProb := by
  refine ⟨fun e he => ?_, by simp [FinDist.mass]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact hq0
  · exact sub_nonneg.2 hq1

/-! ### R1: one step that reaches the goal with probability `q` -/

/-- the states of the realisation R1: the root, the goal state, and the terminal state outside the
goal.

The result is the type of the three states; its constructors are below. -/
inductive SuccSt : Type
  /-- the root, where the one step starts -/
  | root
  /-- the goal state, terminal -/
  | win
  /-- the terminal state outside the goal -/
  | lose
  deriving DecidableEq

/-- **The realisation R1** (`notes/phase-a-gac-ip.md`, Section 2): one human, one robot action;
the root moves to the goal state `win` with probability `q` and to the terminal state `lose`
otherwise.  The label `some ()` is the goal `{win}`, the label `none` the goal of all states (for
coverage).
The robot and the human each have the single action `()`; the goal labels are `Option Unit`.

* `q`: the probability of reaching `win` from the root

The result is a model of the Round domain over ℝ with one human. -/
def succModel (q : ℝ) : RoundModel 1 SuccSt Unit Unit (Option Unit) ℝ where
  terminal := fun
    | .root => false
    | _ => true
  robotMenu := fun _ => [()]
  humanMenu := fun _ _ => [()]
  trans := fun x _ _ =>
    match x with
    | .root => ⟨[(.win, q), (.lose, 1 - q)]⟩
    | _ => FinDist.zero
  rank := fun
    | .root => 1
    | _ => 0
  goals := fun _ => [some (), none]
  target := fun g x =>
    match g with
    | some _ => decide (x = .win)
    | none => true
  cond := fun _ _ _ => FinDist.pure [()]
  joint := fun _ => FinDist.pure [()]
  weight := countingWeight [.root, .win, .lose]

/-- **R1 lies in the Round domain** for `0 ≤ q ≤ 1`.

* `q`: the probability of R1 (implicit)
* `hq0`, `hq1`: `0 ≤ q` and `q ≤ 1`

The result is that `succModel q` satisfies the laws of the Round domain (`WF`). -/
theorem succModel_wf {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : (succModel q).WF := by
  have hj : (succModel q).toRoundForm.IsJoint fun _ => FinDist.pure [()] :=
    (succModel q).toRoundForm.isJoint_pure_singleton (a := fun _ => ())
      fun _ _ => List.mem_singleton.2 rfl
  refine ⟨⟨fun _ _ => ⟨List.cons_ne_nil _ _, List.nodup_singleton _⟩,
    fun _ _ _ => ⟨List.cons_ne_nil _ _, List.nodup_singleton _⟩, ?_, ?_⟩,
    fun _ => by simp [succModel], fun _ _ _ => hj, hj, fun _ _ => ⟨none, by simp [succModel], rfl⟩⟩
  · rintro (_ | _ | _) hs ar _ as _
    · exact FinDist.isProb_pair _ _ hq0 hq1
    all_goals simp [succModel] at hs
  · rintro (_ | _ | _) hs ar _ as _ y hy
    · obtain ⟨w, hw, -⟩ := hy
      simp only [succModel, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hw
      rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [succModel]
    all_goals simp [succModel] at hs

/-- the robot's policy of R1 is a policy.

* `q`: the probability of R1

The result is that `unitPolicy` is a policy on the robot's menus of `succModel q`. -/
theorem succModel_isPolicy (q : ℝ) : IsPolicy (succModel q).robotMenu (unitPolicy (K := ℝ)) :=
  unitPolicy_isPolicy _ fun _ => rfl

/-- R1 with its robot's policy is an admissible pair of the Round domain.

* `q`: the probability of R1 (implicit)
* `hq0`, `hq1`: `0 ≤ q` and `q ≤ 1`

The result is `Adm (roundDomain ℝ) (succModel q) unitPolicy`. -/
theorem succModel_adm {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Adm (roundDomain ℝ) (succModel q) unitPolicy :=
  ⟨succModel_wf hq0 hq1, succModel_isPolicy q⟩

/-- the step law at the root of R1 under the goal `{win}`, denoted.

* `q`: the probability of R1

The result is that the step law at the root denotes `q δ_win + (1 − q) δ_lose`. -/
theorem succModel_stepLaw (q : ℝ) :
    ((succModel q).stepLaw unitPolicy ((succModel q).cond 0 (some ())) .root).toFinsupp =
      Finsupp.single SuccSt.win q + Finsupp.single SuccSt.lose (1 - q) := by
  exact (RoundForm.stepLaw_pure_toFinsupp (succModel q).toRoundForm ()
    ((succModel q).cond 0 (some ())) [()] .root rfl).trans (FinDist.toFinsupp_pair _ _ _ _)

/-- the probability of reaching the goal `{win}` from the root of R1 is `q`.

* `q`: the probability of R1

The result is `reachProb … (target (some ())) .root = q`. -/
theorem succModel_reachProb (q : ℝ) :
    (succModel q).reachProb unitPolicy ((succModel q).cond 0 (some ()))
      ((succModel q).target (some ())) .root = q := by
  have hr : (succModel q).restLaw unitPolicy ((succModel q).cond 0 (some ())) .root =
      ((succModel q).stepLaw unitPolicy ((succModel q).cond 0 (some ())) .root).bind
        fun s' => (FinDist.pure []).map fun rest => s' :: rest := rfl
  rw [RoundForm.reachProb, hr, FinDist.expect_bind]
  simp only [RoundForm.stepLaw, FinDist.expect_bind, FinDist.expect_map, FinDist.expect_pure,
    unitPolicy]
  simp [succModel, FinDist.expect, FinDist.pure]

/-! ### R2: one step to a given law of values -/

/-- the states of the realisation R2: the root, the goal state, the terminal state outside the
goal, and the root `br q` of a branch as in R1 for each `q ∈ [0, 1]`.

The result is the type of these states; its constructors are below. -/
inductive LawSt : Type
  /-- the root, where the step to the law of values starts -/
  | root
  /-- the goal state, terminal -/
  | win
  /-- the terminal state outside the goal -/
  | lose
  /-- the root of a branch as in R1, which reaches `win` with the probability `q ∈ [0, 1]`

  * `q`: the probability of reaching `win`, a point of `[0, 1]` -/
  | br (q : Set.Icc (0 : ℝ) 1)

/-- the state to which the root of R2 moves for the value `v`: the goal state for `v = 1`, the
branch with the probability `qOf v` otherwise.

* `qOf`: the choice of a probability for each value (in `LemmaV2`, `gacInv C`)
* `v`: the value (a capability)

The result is a state of R2. -/
noncomputable def lawLeaf (qOf : ℝ → Set.Icc (0 : ℝ) 1) (v : ℝ) : LawSt :=
  if v = 1 then .win else .br (qOf v)

/-- **The realisation R2** (`notes/phase-a-gac-ip.md`, Section 2): one human, one robot action;
the root moves with the weight `ℓ v` to `lawLeaf qOf v`, for each `v` of the support of `ℓ`; the
branch `br q` moves to the goal state with probability `q` and to `lose` otherwise.  The labels
are those of R1.
The weights of the states are 1 at `root`, `win` and `lose`.

* `ℓ`: the law of the values of the next capability to be realised, a finite measure on ℝ
* `qOf`: the probability chosen for each value, so that `br (qOf v)` has the capability `v`

The result is a model of the Round domain over ℝ with one human. -/
noncomputable def lawModel (ℓ : Meas ℝ ℝ) (qOf : ℝ → Set.Icc (0 : ℝ) 1) :
    RoundModel 1 LawSt Unit Unit (Option Unit) ℝ where
  terminal := fun
    | .root => false
    | .br _ => false
    | _ => true
  robotMenu := fun _ => [()]
  humanMenu := fun _ _ => [()]
  trans := fun x _ _ =>
    match x with
    | .root => ⟨ℓ.support.toList.map fun v => (lawLeaf qOf v, ℓ v)⟩
    | .br q => ⟨[(.win, q.1), (.lose, 1 - q.1)]⟩
    | _ => FinDist.zero
  rank := fun
    | .root => 2
    | .br _ => 1
    | _ => 0
  goals := fun _ => [some (), none]
  target := fun g x =>
    match g, x with
    | some _, .win => true
    | some _, _ => false
    | none, _ => true
  cond := fun _ _ _ => FinDist.pure [()]
  joint := fun _ => FinDist.pure [()]
  weight := ⟨[(.root, 1), (.win, 1), (.lose, 1)]⟩

/-- the transition law at the root of R2 denotes the image of `ℓ` under `lawLeaf qOf`.

* `ℓ`: the law of values of R2
* `qOf`: the probability chosen for each value
* `ar`: the robot's action (the only one, `()`)
* `as`: the humans' joint action

The result is the equation of the transition law at the root with `Meas.map (lawLeaf qOf) ℓ`. -/
theorem lawModel_trans_root (ℓ : Meas ℝ ℝ) (qOf : ℝ → Set.Icc (0 : ℝ) 1) (ar : Unit)
    (as : List Unit) :
    ((lawModel ℓ qOf).trans .root ar as).toFinsupp = Meas.map (lawLeaf qOf) ℓ := by
  simp only [lawModel, FinDist.toFinsupp, FinDist.expect, List.map_map, Function.comp_def,
    Finsupp.smul_single, smul_eq_mul, mul_one, Finset.sum_map_toList]
  rfl

/-- **R2 lies in the Round domain** if `ℓ` is a probability.

* `ℓ`: the law of values of R2 (implicit)
* `hℓ`: `ℓ` is a probability (`Meas.IsProb`)
* `qOf`: the probability chosen for each value

The result is that `lawModel ℓ qOf` satisfies the laws of the Round domain. -/
theorem lawModel_wf {ℓ : Meas ℝ ℝ} (hℓ : Meas.IsProb ℓ) (qOf : ℝ → Set.Icc (0 : ℝ) 1) :
    (lawModel ℓ qOf).WF := by
  have hj : (lawModel ℓ qOf).toRoundForm.IsJoint fun _ => FinDist.pure [()] :=
    (lawModel ℓ qOf).toRoundForm.isJoint_pure_singleton (a := fun _ => ())
      fun _ _ => List.mem_singleton.2 rfl
  refine ⟨⟨fun _ _ => ⟨List.cons_ne_nil _ _, List.nodup_singleton _⟩,
    fun _ _ _ => ⟨List.cons_ne_nil _ _, List.nodup_singleton _⟩, ?_, ?_⟩,
    fun _ => by simp [lawModel], fun _ _ _ => hj, hj, fun _ _ => ⟨none, by simp [lawModel], rfl⟩⟩
  · rintro (_ | _ | _ | q) hs ar _ as _
    · refine ⟨fun e he => ?_, ?_⟩
      · obtain ⟨v, -, rfl⟩ := List.mem_map.1 he
        exact (Meas.nonNeg_iff ℓ).1 hℓ.1 v
      · simp only [lawModel, FinDist.mass, List.map_map, Function.comp_def,
          Finset.sum_map_toList]
        exact hℓ.2
    · simp [lawModel] at hs
    · simp [lawModel] at hs
    · exact FinDist.isProb_pair _ _ q.2.1 q.2.2
  · rintro (_ | _ | _ | q) hs ar _ as _ y hy
    · obtain ⟨w, hw, -⟩ := hy
      simp only [lawModel, List.mem_map, Prod.mk.injEq] at hw
      obtain ⟨v, -, rfl, -⟩ := hw
      unfold lawLeaf
      split_ifs <;> simp [lawModel]
    · simp [lawModel] at hs
    · simp [lawModel] at hs
    · obtain ⟨w, hw, -⟩ := hy
      simp only [lawModel, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hw
      rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [lawModel]

/-- R2 with its robot's policy is an admissible pair of the Round domain.

* `ℓ`: the law of values of R2 (implicit)
* `hℓ`: `ℓ` is a probability
* `qOf`: the probability chosen for each value

The result is `Adm (roundDomain ℝ) (lawModel ℓ qOf) unitPolicy`. -/
theorem lawModel_adm {ℓ : Meas ℝ ℝ} (hℓ : Meas.IsProb ℓ) (qOf : ℝ → Set.Icc (0 : ℝ) 1) :
    Adm (roundDomain ℝ) (lawModel ℓ qOf) unitPolicy :=
  ⟨lawModel_wf hℓ qOf, unitPolicy_isPolicy _ fun _ => rfl⟩

/-! ### R3: one step at which the human chooses the goal it pursues -/

/-- the states of the realisation R3 for `k` values: the root, the terminal state outside the
goals, and a goal state `win i` for each value.

* `k`: the number of values (in R3, `vs.length`)

The result is the type of these states; its constructors are below. -/
inductive ProfSt (k : ℕ) : Type
  /-- the root, where the human chooses the goal it pursues -/
  | root
  /-- the terminal state outside the goals -/
  | lose
  /-- the goal state of the entry `i`, terminal

  * `i`: the entry of the list of values whose goal state this is -/
  | win (i : Fin k)
  deriving DecidableEq

/-- **The realisation R3** (`notes/phase-a-gac-ip.md`, Section 2): one human, one robot action;
the human's actions are `none` and `some i` for each entry `i` of `vs`.  The label `none` is the
goal of all states, the label `some i` the goal `{win i}`, or the goal of all states if
`vs[i] = 1`; the believed behaviour under a goal is the action of the same name.  At the root the
action `some i` leads to `win i` with probability `qOf vs[i]` and to `lose` otherwise; the action
`none` leads to `lose`.
The weights of the states are 1 at `root` and `lose`.

* `vs`: the list of the capabilities to be realised, one goal `some i` for each entry
* `qOf`: the probability chosen for each value, as in R2

The result is a model of the Round domain over ℝ with one human. -/
noncomputable def profileModel (vs : List ℝ) (qOf : ℝ → Set.Icc (0 : ℝ) 1) :
    RoundModel 1 (ProfSt vs.length) Unit (Option (Fin vs.length)) (Option (Fin vs.length)) ℝ where
  terminal := fun
    | .root => false
    | _ => true
  robotMenu := fun _ => [()]
  humanMenu := fun _ _ => none :: (List.finRange vs.length).map some
  trans := fun x _ as =>
    match x, as with
    | .root, [some i] => ⟨[(.win i, (qOf vs[i]).1), (.lose, 1 - (qOf vs[i]).1)]⟩
    | .root, _ => FinDist.pure .lose
    | _, _ => FinDist.zero
  rank := fun
    | .root => 1
    | _ => 0
  goals := fun _ => none :: (List.finRange vs.length).map some
  target := fun g x =>
    match g with
    | none => true
    | some i => if vs[i] = 1 then true else decide (x = .win i)
  cond := fun _ g _ => FinDist.pure [g]
  joint := fun _ => FinDist.pure [none]
  weight := ⟨[(.root, 1), (.lose, 1)]⟩

/-- **R3 lies in the Round domain**.

* `vs`: the list of the values of R3
* `qOf`: the probability chosen for each value

The result is that `profileModel vs qOf` satisfies the laws of the Round domain. -/
theorem profileModel_wf (vs : List ℝ) (qOf : ℝ → Set.Icc (0 : ℝ) 1) :
    (profileModel vs qOf).WF := by
  have hmenu : ∀ (g : Option (Fin vs.length)) (s : ProfSt vs.length),
      g ∈ (profileModel vs qOf).humanMenu 0 s := fun g _ => by
    cases g <;> simp [profileModel]
  refine ⟨⟨fun _ _ => ⟨List.cons_ne_nil _ _, List.nodup_singleton _⟩,
    fun _ _ _ => ⟨List.cons_ne_nil _ _, ?_⟩, ?_, ?_⟩, fun _ => ?_,
    fun _ g _ => (profileModel vs qOf).toRoundForm.isJoint_pure_singleton (a := fun _ => g)
      fun s _ => hmenu g s,
    (profileModel vs qOf).toRoundForm.isJoint_pure_singleton (a := fun _ => none)
      fun s _ => hmenu none s, fun _ _ => ⟨none, by simp [profileModel], rfl⟩⟩
  · exact List.nodup_cons.2 ⟨by simp, (List.nodup_finRange _).map (Option.some_injective _)⟩
  · rintro (_ | _ | _) hs ar _ as has
    · obtain ⟨hl, -⟩ := has
      match as, hl with
      | [none], _ => exact FinDist.isProb_pure _
      | [some i], _ => exact FinDist.isProb_pair _ _ (qOf vs[i]).2.1 (qOf vs[i]).2.2
    all_goals simp [profileModel] at hs
  · rintro (_ | _ | _) hs ar _ as has y hy
    · obtain ⟨hl, -⟩ := has
      match as, hl with
      | [none], _ =>
        obtain rfl := FinDist.Charges.of_pure hy
        simp [profileModel]
      | [some i], _ =>
        obtain ⟨w, hw, -⟩ := hy
        simp only [profileModel, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
          or_false] at hw
        rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [profileModel]
    all_goals simp [profileModel] at hs
  · exact List.nodup_cons.2 ⟨by simp, (List.nodup_finRange _).map (Option.some_injective _)⟩

/-- R3 with its robot's policy is an admissible pair of the Round domain.

* `vs`: the list of the values of R3
* `qOf`: the probability chosen for each value

The result is `Adm (roundDomain ℝ) (profileModel vs qOf) unitPolicy`. -/
theorem profileModel_adm (vs : List ℝ) (qOf : ℝ → Set.Icc (0 : ℝ) 1) :
    Adm (roundDomain ℝ) (profileModel vs qOf) unitPolicy :=
  ⟨profileModel_wf vs qOf, unitPolicy_isPolicy _ fun _ => rfl⟩

/-! ### R4: a static model -/

/-- **The realisation R4** (`notes/phase-a-gac-ip.md`, Section 2): one state, terminal, which
lies in each of the `k` goals of every one of the `n` humans.

* `K`: the scalars
* `[One K]`: the weight 1 of the point masses and of the state
* `n`: the number of humans
* `k`: the number of goals of each human

The result is a model of the Round domain on the single state `()`. -/
def staticModel (K : Type) [One K] (n k : ℕ) : RoundModel n Unit Unit Unit (Fin k) K where
  terminal := fun _ => true
  robotMenu := fun _ => [()]
  humanMenu := fun _ _ => [()]
  trans := fun _ _ _ => FinDist.zero
  rank := fun _ => 0
  goals := fun _ => List.finRange k
  target := fun _ _ => true
  cond := fun _ _ _ => FinDist.pure (List.replicate n ())
  joint := fun _ => FinDist.pure (List.replicate n ())
  weight := ⟨[((), 1)]⟩

/-- **R4 lies in the Round domain** if it has a goal.

* `K`: the scalars (implicit)
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of the weights
* `n`: the number of humans
* `k`: the number of goals (implicit)
* `hk`: `0 < k`

The result is that `staticModel K n k` satisfies the laws of the Round domain. -/
theorem staticModel_wf {K : Type} [Semiring K] [PartialOrder K] (n : ℕ) {k : ℕ} (hk : 0 < k) :
    (staticModel K n k).WF where
  form := ⟨fun _ hs => by simp [staticModel] at hs, fun _ hs => by simp [staticModel] at hs,
    fun _ hs => by simp [staticModel] at hs, fun _ hs => by simp [staticModel] at hs⟩
  goals_nodup := fun _ => List.nodup_finRange k
  cond_joint := fun _ _ _ _ hs => by simp [staticModel] at hs
  joint_joint := fun _ hs => by simp [staticModel] at hs
  coverage := fun _ _ => ⟨⟨0, hk⟩, List.mem_finRange _, rfl⟩

/-- R4 is static.

* `K`: the scalars
* `[One K]`: the weight 1
* `n`, `k`: the numbers of humans and of goals

The result is `(staticModel K n k).IsStatic`. -/
theorem staticModel_isStatic (K : Type) [One K] (n k : ℕ) : (staticModel K n k).IsStatic :=
  fun _ => rfl

/-- the state of R4 lies in all `k` goals of every human.

* `K`: the scalars
* `[One K]`: the weight 1
* `n`, `k`: the numbers of humans and of goals
* `h`: the human

The result is `(staticModel K n k).goalCount h () = k`. -/
theorem staticModel_goalCount (K : Type) [One K] (n k : ℕ) (h : Fin n) :
    (staticModel K n k).goalCount h () = k := by
  simp [RoundModel.goalCount, staticModel]

/-- **A static model with given goal counts** (step W9 of `notes/phase-a-ptl-findings.md`): one
state, terminal; the human `h` has the goals `0, …, ks h − 1`, and the state lies in all of them.
R4 (`staticModel`) is the case of equal counts, up to the labels.

* `K`: the scalars
* `[One K]`: the weight 1 of the point masses and of the state
* `n`: the number of humans (implicit)
* `ks`: the number of goals of each human

The result is a model of the Round domain on the single state `()`, with the goal labels `ℕ`. -/
def staticCountsModel (K : Type) [One K] {n : ℕ} (ks : Fin n → ℕ) :
    RoundModel n Unit Unit Unit ℕ K where
  terminal := fun _ => true
  robotMenu := fun _ => [()]
  humanMenu := fun _ _ => [()]
  trans := fun _ _ _ => FinDist.zero
  rank := fun _ => 0
  goals := fun h => List.range (ks h)
  target := fun _ _ => true
  cond := fun _ _ _ => FinDist.pure (List.replicate n ())
  joint := fun _ => FinDist.pure (List.replicate n ())
  weight := ⟨[((), 1)]⟩

/-- **The static model with given goal counts lies in the Round domain** if every human has a
goal.

* `K`: the scalars (implicit)
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of the weights
* `n`: the number of humans (implicit)
* `ks`: the number of goals of each human (implicit)
* `hk`: every human has at least one goal

The result is that `staticCountsModel K ks` satisfies the laws of the Round domain. -/
theorem staticCountsModel_wf {K : Type} [Semiring K] [PartialOrder K] {n : ℕ} {ks : Fin n → ℕ}
    (hk : ∀ h, 0 < ks h) : (staticCountsModel K ks).WF where
  form := ⟨fun _ hs => by simp [staticCountsModel] at hs,
    fun _ hs => by simp [staticCountsModel] at hs,
    fun _ hs => by simp [staticCountsModel] at hs,
    fun _ hs => by simp [staticCountsModel] at hs⟩
  goals_nodup := fun h => List.nodup_range
  cond_joint := fun _ _ _ _ hs => by simp [staticCountsModel] at hs
  joint_joint := fun _ hs => by simp [staticCountsModel] at hs
  coverage := fun h _ => ⟨0, List.mem_range.2 (hk h), rfl⟩

/-- The static model with given goal counts is static.

* `K`: the scalars
* `[One K]`: the weight 1
* `n`: the number of humans (implicit)
* `ks`: the number of goals of each human

The result is `(staticCountsModel K ks).IsStatic`. -/
theorem staticCountsModel_isStatic (K : Type) [One K] {n : ℕ} (ks : Fin n → ℕ) :
    (staticCountsModel K ks).IsStatic :=
  fun _ => rfl

/-- The state of the static model with given goal counts lies in all `ks h` goals of the human
`h`.

* `K`: the scalars
* `[One K]`: the weight 1
* `n`: the number of humans (implicit)
* `ks`: the number of goals of each human
* `h`: the human

The result is `(staticCountsModel K ks).goalCount h () = ks h`. -/
theorem staticCountsModel_goalCount (K : Type) [One K] {n : ℕ} (ks : Fin n → ℕ) (h : Fin n) :
    (staticCountsModel K ks).goalCount h () = ks h := by
  simp [RoundModel.goalCount, staticCountsModel]

/-! ### The simulation lemma -/

section Sim

variable {C : RoundGACObject ℝ}

/-- **the capability is 1 in the goal** ((C3)).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h3`: (C3) for `C` on the Round domain
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans'
  actions, and the goal labels of the model (implicit)
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `s`: the state (implicit)
* `hM`: `(M, π)` is an admissible pair of the Round domain
* `hg`: `g` is a goal of `h`
* `ht`: `s` is in the goal `g`

The result is `C.val M π h g s = 1`. -/
theorem gac_target (h3 : AxiomC3 C (roundDomain ℝ)) {n : ℕ} {St Ar Ah Γ : Type}
    {M : RoundModel n St Ar Ah Γ ℝ} {π : St → FinDist ℝ Ar} {h : Fin n} {g : Γ} {s : St}
    (hM : Adm (roundDomain ℝ) M π) (hg : g ∈ M.goals h) (ht : M.target g s = true) :
    C.val M π h g s = 1 :=
  (h3 M π h g s hM hg).1 ht

/-- **the capability is 0 at a terminal state outside the goal** ((C2a)).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans'
  actions, and the goal labels of the model (implicit)
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `s`: the state (implicit)
* `hM`: `(M, π)` is an admissible pair of the Round domain
* `hg`: `g` is a goal of `h`
* `hs`: `s` is terminal
* `ht`: `s` is not in the goal `g`

The result is `C.val M π h g s = 0`. -/
theorem gac_terminal (h2 : AxiomC2a C (roundDomain ℝ)) {n : ℕ} {St Ar Ah Γ : Type}
    {M : RoundModel n St Ar Ah Γ ℝ} {π : St → FinDist ℝ Ar} {h : Fin n} {g : Γ} {s : St}
    (hM : Adm (roundDomain ℝ) M π) (hg : g ∈ M.goals h) (hs : M.terminal s = true)
    (ht : M.target g s = false) : C.val M π h g s = 0 := by
  refine (h2 M π h g s hM hg).2 ?_
  rw [RoundForm.reachProb_terminal _ _ _ _ hs, ht]
  simp

/-- **The simulation lemma `GACSim`** (`notes/phase-a-gac-ip.md`, Section 2): let `ψ` map the
states of `M` in a set `R` to those of `M'`, keep terminality, map the goal `g` to `g'`, and, at
the states of `R` that are not terminal and lie outside the goal, map the step law under
`cond h g` to that under `cond h' g'`; let `R` contain the states that these step laws charge.
Then the capabilities agree on `R`.  By induction on the rank: (C3) in the goal, (C2a) at the
terminal states outside it, (C4a) elsewhere, the two laws of the next capability being equal by
the induction hypothesis.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans'
  actions, and the goal labels of the model (implicit)
* `M`, `π`, `h`, `g`: the first model, its robot's policy, the human and the goal (implicit)
* `n'`, `St'`, `Ar'`, `Ah'`, `Γ'`: the parameters of the second model (implicit)
* `M'`, `π'`, `h'`, `g'`: the second model, its robot's policy, the human and the goal
  (implicit)
* `hM`, `hM'`: `(M, π)` and `(M', π')` are admissible pairs of the Round domain
* `hg`, `hg'`: `g` is a goal of `h` in `M`, and `g'` of `h'` in `M'`
* `R`: the set of states of `M` on which the capabilities are compared
* `ψ`: the map of the states of `M` to those of `M'`
* `hterm`: `ψ` keeps terminality on `R`
* `htarget`: `ψ` maps the goal `g` to `g'` on `R`
* `hstep`: at the states of `R` not terminal and outside `g`, the step law of `M'` under
  `cond h' g'` at `ψ x` is the image under `ψ` of that of `M` under `cond h g` at `x`
* `hclosed`: these step laws charge states of `R` only
* `x`: the state of `M`; the unnamed hypothesis after it says `R x`

The result is `C.val M' π' h' g' (ψ x) = C.val M π h g x` for every `x ∈ R`. -/
theorem GACSim (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) {n : ℕ} {St Ar Ah Γ : Type}
    {M : RoundModel n St Ar Ah Γ ℝ} {π : St → FinDist ℝ Ar} {h : Fin n} {g : Γ} {n' : ℕ}
    {St' Ar' Ah' Γ' : Type} {M' : RoundModel n' St' Ar' Ah' Γ' ℝ} {π' : St' → FinDist ℝ Ar'}
    {h' : Fin n'} {g' : Γ'} (hM : Adm (roundDomain ℝ) M π) (hM' : Adm (roundDomain ℝ) M' π')
    (hg : g ∈ M.goals h) (hg' : g' ∈ M'.goals h') (R : St → Prop) (ψ : St → St')
    (hterm : ∀ x, R x → M'.terminal (ψ x) = M.terminal x)
    (htarget : ∀ x, R x → M'.target g' (ψ x) = M.target g x)
    (hstep : ∀ x, R x → M.terminal x = false → M.target g x = false →
      (M'.stepLaw π' (M'.cond h' g') (ψ x)).toFinsupp =
        Meas.map ψ (M.stepLaw π (M.cond h g) x).toFinsupp)
    (hclosed : ∀ x, R x → M.terminal x = false → M.target g x = false →
      ∀ y, (M.stepLaw π (M.cond h g) x).Charges y → R y) :
    ∀ x, R x → C.val M' π' h' g' (ψ x) = C.val M π h g x := by
  suffices H : ∀ k x, M.rank x = k → R x → C.val M' π' h' g' (ψ x) = C.val M π h g x from
    fun x hx => H _ x rfl hx
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro x hk hx
  cases hta : M.target g x
  · cases hte : M.terminal x
    · have hℓ : valueLaw (M'.stepLaw π' (M'.cond h' g') (ψ x)) (C.val M' π' h' g') =
          valueLaw (M.stepLaw π (M.cond h g) x) (C.val M π h g) := by
        simp only [valueLaw, FinDist.toFinsupp_map]
        rw [hstep x hx hte hta, Meas.map_map]
        unfold Meas.map
        refine Finsupp.mapDomain_congr fun y hy => ?_
        have hc := FinDist.charges_of_mem_support hy
        exact ih _ (hk ▸ RoundModel.stepLaw_rank_lt hM.1 hM.2 (hM.1.cond_joint h g hg) hte hc) y
          rfl (hclosed x hx hte hta y hc)
      exact h4 _ _ _ ⟨n', St', Ar', Ah', Γ', M', π', h', g', ψ x, hM', hg',
        (htarget x hx).trans hta, (hterm x hx).trans hte, hℓ, rfl⟩
        ⟨n, St, Ar, Ah, Γ, M, π, h, g, x, hM, hg, hta, hte, rfl, rfl⟩
    · rw [gac_terminal h2 hM' hg' ((hterm x hx).trans hte) ((htarget x hx).trans hta),
        gac_terminal h2 hM hg hte hta]
  · rw [gac_target h3 hM' hg' ((htarget x hx).trans hta), gac_target h3 hM hg hta]

/-- **`GACSim`, first instance: the old goals under `addGoal`** keep their capabilities at every
state (the map is the identity).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans'
  actions, and the goal labels of the model (implicit)
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `hM`: `(M, π)` is an admissible pair of the Round domain
* `h₀`: the human who gets the new goal
* `t`: the target of the new goal
* `σ`: the joint law of the humans while `h₀` has the new goal (implicit)
* `hσ`: `σ` is a joint law
* `h`: the human whose old goal is compared (implicit)
* `g`: the old goal (implicit)
* `hg`: `g` is a goal of `h` in `M`
* `x`: the state

The result is `C.val (M.addGoal h₀ t σ) π h (some g) x = C.val M π h g x`. -/
theorem GACSim.addGoal (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) {n : ℕ} {St Ar Ah Γ : Type}
    {M : RoundModel n St Ar Ah Γ ℝ} {π : St → FinDist ℝ Ar} (hM : Adm (roundDomain ℝ) M π)
    (h₀ : Fin n) (t : St → Bool) {σ : St → FinDist ℝ (List Ah)} (hσ : M.toRoundForm.IsJoint σ)
    {h : Fin n} {g : Γ} (hg : g ∈ M.goals h) (x : St) :
    C.val (M.addGoal h₀ t σ) π h (some g) x = C.val M π h g x :=
  GACSim h2 h3 h4 hM ⟨M.addGoal_wf hM.1 h₀ t hσ, hM.2⟩ hg
    (List.mem_append_left _ (List.mem_map_of_mem hg)) (fun _ => True) id (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ _ => by rw [Meas.map, Finsupp.mapDomain_id]; rfl)
    (fun _ _ _ _ _ _ => trivial) x trivial

/-- the robot's policy on the product with a static model is a policy.

* `K`: the scalars (implicit)
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of the weights
* `n`: the number of humans, common to both components (implicit)
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the states, actions and goal labels of
  the two components (implicit)
* `M₁`: the first component (implicit)
* `M₂`: the second component
* `π₁`: the robot's policy on the first component (implicit)
* `hπ`: `π₁` is a policy on the robot's menus of `M₁`

The result is that `RoundModel.staticPolicy π₁` is a policy on the menus of the product. -/
theorem staticPolicy_isPolicy {K : Type} [Semiring K] [PartialOrder K] {n : ℕ}
    {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type} {M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K}
    (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K) {π₁ : St₁ → FinDist K Ar₁}
    (hπ : IsPolicy M₁.robotMenu π₁) :
    IsPolicy (M₁.prodStatic M₂).robotMenu (RoundModel.staticPolicy π₁) :=
  fun s => hπ s.1

/-- the step law of the product with a static model at a pair of states is that of the first
component, with the second state kept.

* `K`: the scalars (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `n`: the number of humans, common to both components (implicit)
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the states, actions and goal labels of
  the two components (implicit)
* `M₁`, `M₂`: the two components
* `π₁`: the robot's policy on the first component
* `h`: the human
* `g`: the pair goal
* `x`: the state of the first component
* `t₂`: the state of the second component

The result is the equation of the step law of the product at `(x, t₂)` with the image of that of
`M₁` at `x` under `s ↦ (s, t₂)`. -/
theorem prodStatic_stepLaw {K : Type} [Semiring K] {n : ℕ}
    {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type} (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K)
    (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K) (π₁ : St₁ → FinDist K Ar₁) (h : Fin n) (g : Γ₁ × Γ₂)
    (x : St₁) (t₂ : St₂) :
    (M₁.prodStatic M₂).stepLaw (RoundModel.staticPolicy π₁) ((M₁.prodStatic M₂).cond h g)
      (x, t₂) = (M₁.stepLaw π₁ (M₁.cond h g.1) x).map fun s => (s, t₂) := by
  simp [RoundForm.stepLaw, RoundModel.prodStatic, RoundModel.staticPolicy, FinDist.bind,
    FinDist.map, List.map_flatMap, List.map_map, Function.comp_def]

/-- **`GACSim`, second instance: the pair goals of `prodStatic`** whose second goal contains the
second state have the capabilities of the first goal (`ψ x = (x, t₂)`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `n`: the number of humans, common to both components (implicit)
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the states, actions and goal labels of
  the two components (implicit)
* `M₁`, `M₂`: the two components (implicit)
* `π₁`: the robot's policy on the first component (implicit)
* `hM₁`: `(M₁, π₁)` is an admissible pair of the Round domain
* `hM₂`: `M₂` satisfies the laws of the Round domain
* `h`: the human (implicit)
* `g₁`, `g₂`: the two parts of the pair goal (implicit)
* `hg₁`, `hg₂`: they are goals of `h` in `M₁` and `M₂`
* `t₂`: the state of the second component (implicit)
* `ht₂`: `t₂` is in the goal `g₂`
* `x`: the state of the first component

The result is the equation of the capability of `(g₁, g₂)` at `(x, t₂)` with that of `g₁` at `x`. -/
theorem GACSim.prodStatic (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) {n : ℕ} {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
    {M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ} {M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ}
    {π₁ : St₁ → FinDist ℝ Ar₁} (hM₁ : Adm (roundDomain ℝ) M₁ π₁) (hM₂ : M₂.WF) {h : Fin n}
    {g₁ : Γ₁} {g₂ : Γ₂} (hg₁ : g₁ ∈ M₁.goals h) (hg₂ : g₂ ∈ M₂.goals h) {t₂ : St₂}
    (ht₂ : M₂.target g₂ t₂ = true) (x : St₁) :
    C.val (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) h (g₁, g₂) (x, t₂) =
      C.val M₁ π₁ h g₁ x :=
  GACSim h2 h3 h4 hM₁ ⟨M₁.prodStatic_wf M₂ hM₁.1 hM₂, staticPolicy_isPolicy M₂ hM₁.2⟩ hg₁
    (List.pair_mem_product.2 ⟨hg₁, hg₂⟩) (fun _ => True) (fun x => (x, t₂)) (fun _ _ => rfl)
    (fun x _ => by simp [RoundModel.prodStatic, ht₂])
    (fun x _ _ _ => by rw [prodStatic_stepLaw, FinDist.toFinsupp_map])
    (fun _ _ _ _ _ _ => trivial) x trivial

/-- the robot's policy on the model with a gadget is a policy.

* `K`: the scalars (implicit)
* `[Ring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the weights form an ordered ring
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans'
  actions, and the goal labels of the model (implicit)
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `hπ`: `π` is a policy on the robot's menus of `M`
* `s₀`: the state before which the gadget delays
* `p`, `q`: the probabilities of the gadget
* `ar`, `ah`: the single actions of the robot and of the humans at the new states

The result is that `RoundModel.gadgetPolicy π ar` is a policy on the menus of the gadget model. -/
theorem gadgetPolicy_isPolicy {K : Type} [Ring K] [PartialOrder K] [IsOrderedRing K] {n : ℕ}
    {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ K} {π : St → FinDist K Ar}
    (hπ : IsPolicy M.robotMenu π) (s₀ : St) (p q : K) (ar : Ar) (ah : Ah) :
    IsPolicy (M.gadget s₀ p q ar ah).robotMenu (RoundModel.gadgetPolicy π ar) := by
  rintro (s | i)
  · exact hπ s
  · exact ⟨fun a ha => (FinDist.Charges.of_pure ha) ▸ List.mem_singleton.2 rfl,
      fun _ => FinDist.isProb_pure _⟩

/-- the step law of the model with a gadget at an old state is that of the model.

* `K`: the scalars (implicit)
* `[Ring K]`: the arithmetic of the weights
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans'
  actions, and the goal labels of the model (implicit)
* `M`: the model
* `π`: the robot's policy
* `s₀`, `p`, `q`, `ar`, `ah`: the data of the gadget, as in `RoundModel.gadget`
* `h`: the human
* `g`: the old goal
* `x`: the old state

The result is the equation of the step law at `inl x` with the image of that of `M` at `x`
under `Sum.inl`. -/
theorem gadget_stepLaw {K : Type} [Ring K] {n : ℕ} {St Ar Ah Γ : Type}
    (M : RoundModel n St Ar Ah Γ K) (π : St → FinDist K Ar) (s₀ : St) (p q : K) (ar : Ar)
    (ah : Ah) (h : Fin n) (g : Γ) (x : St) :
    (M.gadget s₀ p q ar ah).stepLaw (RoundModel.gadgetPolicy π ar)
      ((M.gadget s₀ p q ar ah).cond h (.inl g)) (.inl x) =
      (M.stepLaw π (M.cond h g) x).map Sum.inl := by
  simp [RoundForm.stepLaw, RoundModel.gadget, RoundModel.gadgetPolicy, FinDist.bind,
    FinDist.map, List.map_flatMap, List.map_map, Function.comp_def]

/-- **`GACSim`, third instance: the old states under `gadget`** keep the capabilities of the old
goals (`ψ = Sum.inl`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans'
  actions, and the goal labels of the model (implicit)
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `hM`: `(M, π)` is an admissible pair of the Round domain
* `s₀`: the state before which the gadget delays
* `p`, `q`: the probabilities of the gadget (implicit)
* `hp`, `hq`: `0 ≤ p` and `0 ≤ q`
* `hpq`: `p + q ≤ 1`
* `ar`, `ah`: the single actions at the new states
* `h`: the human (implicit)
* `g`: the old goal (implicit)
* `hg`: `g` is a goal of `h` in `M`
* `x`: the old state

The result is the equation of the capability of `inl g` at `inl x` with that of `g` at `x`. -/
theorem GACSim.gadget (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) {n : ℕ} {St Ar Ah Γ : Type}
    {M : RoundModel n St Ar Ah Γ ℝ} {π : St → FinDist ℝ Ar} (hM : Adm (roundDomain ℝ) M π)
    (s₀ : St) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) (ar : Ar) (ah : Ah)
    {h : Fin n} {g : Γ} (hg : g ∈ M.goals h) (x : St) :
    C.val (M.gadget s₀ p q ar ah) (RoundModel.gadgetPolicy π ar) h (.inl g) (.inl x) =
      C.val M π h g x :=
  GACSim h2 h3 h4 hM ⟨M.gadget_wf hM.1 s₀ hp hq hpq ar ah,
    gadgetPolicy_isPolicy hM.2 s₀ p q ar ah⟩ hg
    (List.mem_append_left _ (List.mem_map_of_mem hg)) (fun _ => True) Sum.inl (fun _ _ => rfl)
    (fun _ _ => rfl) (fun x _ _ _ => by rw [gadget_stepLaw, FinDist.toFinsupp_map])
    (fun _ _ _ _ _ _ => trivial) x trivial

/-- **The capability curve** `c(q)` of `LemmaV1`: the capability of the goal `{win}` at the root
of R1.

* `C`: the capability object (level C) on the Round domain over ℝ
* `q`: the probability of R1

The result is the real number `C.val (succModel q) unitPolicy 0 (some ()) .root`. -/
noncomputable def gacCurve (C : RoundGACObject ℝ) (q : ℝ) : ℝ :=
  C.val (succModel q) unitPolicy 0 (some ()) .root

/-- the image of the step law of R1 under a map that sends `win` and `lose` to `w` and `z`.

* `X`: the target states (implicit)
* `q`: the probability of R1
* `ψ`: the map of the states of R1

The result is the equation of the image with `q δ_{ψ win} + (1 − q) δ_{ψ lose}`. -/
theorem map_succModel_stepLaw {X : Type} (q : ℝ) (ψ : SuccSt → X) :
    Meas.map ψ ((succModel q).stepLaw unitPolicy ((succModel q).cond 0 (some ()))
      .root).toFinsupp = Finsupp.single (ψ .win) q + Finsupp.single (ψ .lose) (1 - q) := by
  rw [succModel_stepLaw, Meas.map, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
    Finsupp.mapDomain_single]

/-- **`GACSim`, fourth instance (R2 against R1)**: the branch `br q` of R2 has the capability
`gacCurve C q`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `ℓ`: the law of values of R2 (implicit)
* `hℓ`: `ℓ` is a probability
* `qOf`: the probability chosen for each value
* `q`: the branch, a probability in `[0, 1]`

The result is the equation of the capability of `{win}` at `br q` with `gacCurve C q`. -/
theorem GACSim.lawBranch (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) {ℓ : Meas ℝ ℝ} (hℓ : Meas.IsProb ℓ)
    (qOf : ℝ → Set.Icc (0 : ℝ) 1) (q : Set.Icc (0 : ℝ) 1) :
    C.val (lawModel ℓ qOf) unitPolicy 0 (some ()) (.br q) = gacCurve C q.1 := by
  let ψ : SuccSt → LawSt := fun
    | .root => .br q
    | .win => .win
    | .lose => .lose
  refine GACSim h2 h3 h4 (succModel_adm q.2.1 q.2.2) (lawModel_adm hℓ qOf)
    (by simp [succModel]) (by simp [lawModel]) (fun _ => True) ψ (fun x _ => by cases x <;> rfl)
    (fun x _ => by cases x <;> rfl) (fun x _ hx _ => ?_) (fun _ _ _ _ _ _ => trivial) .root trivial
  cases x
  · rw [map_succModel_stepLaw]
    exact (RoundForm.stepLaw_pure_toFinsupp (lawModel ℓ qOf).toRoundForm ()
      ((lawModel ℓ qOf).cond 0 (some ())) [()] (.br q) rfl).trans (FinDist.toFinsupp_pair _ _ _ _)
  all_goals simp [succModel] at hx

/-- **`GACSim`, fourth instance (R3 against R1)**: the goal `some i` of R3 with `vs[i] ≠ 1` has at
the root the capability `gacCurve C (qOf vs[i])`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `vs`: the list of the values of R3
* `qOf`: the probability chosen for each value
* `i`: the entry
* `hi`: `vs[i] ≠ 1`

The result is the equation of the capability of `some i` at the root with
`gacCurve C (qOf vs[i])`. -/
theorem GACSim.profileBranch (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (vs : List ℝ) (qOf : ℝ → Set.Icc (0 : ℝ) 1)
    (i : Fin vs.length) (hi : vs[i] ≠ 1) :
    C.val (profileModel vs qOf) unitPolicy 0 (some i) .root = gacCurve C (qOf vs[i]).1 := by
  let ψ : SuccSt → ProfSt vs.length := fun
    | .root => .root
    | .win => .win i
    | .lose => .lose
  refine GACSim h2 h3 h4 (succModel_adm (qOf vs[i]).2.1 (qOf vs[i]).2.2)
    (profileModel_adm vs qOf) (by simp [succModel]) (by simp [profileModel]) (fun _ => True) ψ
    (fun x _ => by cases x <;> rfl)
    (fun x _ => by cases x <;> simp [profileModel, succModel, ψ] <;> exact hi)
    (fun x _ hx _ => ?_) (fun _ _ _ _ _ _ => trivial) .root trivial
  cases x
  · rw [map_succModel_stepLaw]
    exact (RoundForm.stepLaw_pure_toFinsupp (profileModel vs qOf).toRoundForm ()
      ((profileModel vs qOf).cond 0 (some i)) [some i] .root rfl).trans
      (FinDist.toFinsupp_pair _ _ _ _)
  all_goals simp [succModel] at hx

end Sim

/-! ### Lemma V -/

section V

variable {C : RoundGACObject ℝ}

/-- **R1 realises the law `q δ₁ + (1 − q) δ₀`** of the next capability at its root ((C3) at
`win`, (C2a) at `lose`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `q`: the probability of R1 (implicit)
* `hq0`, `hq1`: `0 ≤ q` and `q ≤ 1`

The result is the equation of the law of the next capability with `successLaw q`. -/
theorem succModel_valueLaw (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    valueLaw ((succModel q).stepLaw unitPolicy ((succModel q).cond 0 (some ())) .root)
      (C.val (succModel q) unitPolicy 0 (some ())) = successLaw q := by
  rw [valueLaw, FinDist.toFinsupp_map, map_succModel_stepLaw,
    gac_target h3 (succModel_adm hq0 hq1) (by simp [succModel]) rfl,
    gac_terminal h2 (succModel_adm hq0 hq1) (by simp [succModel]) rfl rfl]
  rfl

/-- R1 realises the step from the law `q δ₁ + (1 − q) δ₀` to `gacCurve C q`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `q`: the probability of R1 (implicit)
* `hq0`, `hq1`: `0 ≤ q` and `q ≤ 1`

The result is `GACStep C (roundDomain ℝ) (successLaw q) (gacCurve C q)`. -/
theorem gacCurve_gacStep (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    GACStep C (roundDomain ℝ) (successLaw q) (gacCurve C q) :=
  ⟨1, SuccSt, Unit, Unit, Option Unit, succModel q, unitPolicy, 0, some (), .root,
    succModel_adm hq0 hq1, by simp [succModel], rfl, rfl, succModel_valueLaw h2 h3 hq0 hq1, rfl⟩

/-- `gacCurve C 0 = 0` ((C2a): from the root of R1 with `q = 0` the goal is not reached).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain

The result is `gacCurve C 0 = 0`. -/
theorem gacCurve_zero (h2 : AxiomC2a C (roundDomain ℝ)) : gacCurve C 0 = 0 :=
  (h2 (succModel 0) unitPolicy 0 (some ()) .root (succModel_adm le_rfl zero_le_one)
    (by simp [succModel])).2 (by rw [succModel_reachProb]; exact lt_irrefl 0)

/-- `gacCurve C q < 1` (the strict part of (C3)).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h3`: (C3) for `C` on the Round domain
* `q`: the probability (implicit)
* `hq0`, `hq1`: `0 ≤ q` and `q ≤ 1`

The result is `gacCurve C q < 1`. -/
theorem gacCurve_lt_one (h3 : AxiomC3 C (roundDomain ℝ)) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    gacCurve C q < 1 :=
  (h3 (succModel q) unitPolicy 0 (some ()) .root (succModel_adm hq0 hq1)
    (by simp [succModel])).2 rfl

/-- moving the mass `q' − q` from 0 to 1 raises `q δ₁ + (1 − q) δ₀` to `q' δ₁ + (1 − q') δ₀`.

* `q`, `q'`: the two probabilities (implicit)
* `h`: `q < q'`

The result is `RaisesLaw (successLaw q) (successLaw q')`. -/
theorem raisesLaw_successLaw {q q' : ℝ} (h : q < q') :
    RaisesLaw (successLaw q) (successLaw q') := by
  refine ⟨Finsupp.single 1 q + Finsupp.single 0 (1 - q'), q' - q, 0, 1, sub_pos.2 h,
    zero_lt_one, ?_, ?_⟩
  · rw [add_assoc, ← Finsupp.single_add, show 1 - q' + (q' - q) = 1 - q by ring]
    rfl
  · rw [add_right_comm, ← Finsupp.single_add, show q + (q' - q) = q' by ring]
    rfl

/-- **`gacCurve C` is strictly increasing on `[0, 1]`** (the monotone part of (C5a)).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain

The result is that `gacCurve C` is strictly increasing on `[0, 1]`. -/
theorem gacCurve_strictMonoOn (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) : StrictMonoOn (gacCurve C) (Set.Icc 0 1) :=
  fun _ ha _ hb hab => h5.1 _ _ _ _ (gacCurve_gacStep h2 h3 ha.1 ha.2)
    (gacCurve_gacStep h2 h3 hb.1 hb.2) (raisesLaw_successLaw hab)

/-- the distribution function of `q δ₁ + (1 − q) δ₀`.

* `q`: the weight of 1
* `t`: the point at which the distribution function is read

The result is `cdf (successLaw q) t` as a sum of two cases. -/
theorem cdf_successLaw (q t : ℝ) :
    cdf (successLaw q) t = (if 1 ≤ t then q else 0) + (if 0 ≤ t then 1 - q else 0) := by
  rw [cdf, successLaw, Finsupp.sum_add_index' (fun _ => by simp)
    (fun _ _ _ => by split_ifs <;> simp), Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp)]

/-- the laws `q δ₁ + (1 − q) δ₀` and `q' δ₁ + (1 − q') δ₀` are within `δ` in the Lévy distance if
`|q' − q| < δ`.

* `q`, `q'`, `δ`: the two probabilities and the distance (implicit)
* `hq0`, `hq1`: `0 ≤ q` and `q ≤ 1`
* `h`: `|q' − q| < δ`

The result is `NearLaw δ (successLaw q) (successLaw q')`. -/
theorem nearLaw_successLaw {q q' δ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (h : |q' - q| < δ) :
    NearLaw δ (successLaw q) (successLaw q') := by
  intro t
  rw [cdf_successLaw, cdf_successLaw, cdf_successLaw]
  obtain ⟨h₁, h₂⟩ := abs_lt.1 h
  constructor <;> split_ifs <;> linarith

/-- **`gacCurve C` is continuous on `[0, 1]`** (the continuous part of (C5a)).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain

The result is that `gacCurve C` is continuous on `[0, 1]`. -/
theorem gacCurve_continuousOn (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) : ContinuousOn (gacCurve C) (Set.Icc 0 1) := by
  refine Metric.continuousOn_iff.2 fun b hb ε hε => ?_
  obtain ⟨δ, hδ, H⟩ := h5.2 _ _ (gacCurve_gacStep h2 h3 hb.1 hb.2) ε hε
  refine ⟨δ, hδ, fun a ha hab => ?_⟩
  rw [Real.dist_eq] at hab ⊢
  exact H _ _ (gacCurve_gacStep h2 h3 ha.1 ha.2) (nearLaw_successLaw hb.1 hb.2 hab)

/-- **`γ_C`**: the capability one step before a sure success, `gacCurve C 1`.

* `C`: the capability object (level C) on the Round domain over ℝ

The result is the real number `γ_C`. -/
noncomputable def gacGap (C : RoundGACObject ℝ) : ℝ := gacCurve C 1

/-- **the capabilities `V₀ = [0, γ_C] ∪ {1}`** that occur on the Round domain (`LemmaV3`).

* `C`: the capability object (level C) on the Round domain over ℝ

The result is the set `V₀` of reals. -/
noncomputable def gacValues (C : RoundGACObject ℝ) : Set ℝ := Set.Icc 0 (gacGap C) ∪ {1}

/-- **Lemma V1** (`notes/phase-a-gac-ip.md`, Section 2): `c q = gacCurve C q`, realised by R1
for the law `q δ₁ + (1 − q) δ₀`, has `c 0 = 0`, `0 < c 1 = γ_C < 1`, is strictly increasing and
continuous on `[0, 1]`, and its values fill `[0, γ_C]`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain

The result is the conjunction of these facts, with `GACStep C (roundDomain ℝ) (successLaw q)
(gacCurve C q)` for every `q ∈ [0, 1]`. -/
theorem LemmaV1 (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) :
    gacCurve C 0 = 0 ∧ 0 < gacGap C ∧ gacGap C < 1 ∧
      StrictMonoOn (gacCurve C) (Set.Icc 0 1) ∧ ContinuousOn (gacCurve C) (Set.Icc 0 1) ∧
      gacCurve C '' Set.Icc 0 1 = Set.Icc 0 (gacGap C) ∧
      ∀ q ∈ Set.Icc (0 : ℝ) 1, GACStep C (roundDomain ℝ) (successLaw q) (gacCurve C q) := by
  have hmono := gacCurve_strictMonoOn h2 h3 h5
  have h0 := gacCurve_zero h2 (C := C)
  refine ⟨h0, ?_, gacCurve_lt_one h3 zero_le_one le_rfl, hmono,
    gacCurve_continuousOn h2 h3 h5, ?_, fun q hq => gacCurve_gacStep h2 h3 hq.1 hq.2⟩
  · rw [gacGap, ← h0]
    exact hmono (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_lt_one
  · have h₁ := hmono.monotoneOn.image_Icc_subset
    have h₂ := intermediate_value_Icc zero_le_one (gacCurve_continuousOn h2 h3 h5)
    rw [h0] at h₁ h₂
    exact Set.Subset.antisymm h₁ h₂

/-- `0 < γ_C < 1`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain

The result is `0 < γ_C`. -/
theorem gacGap_pos (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) : 0 < gacGap C :=
  (LemmaV1 h2 h3 h5).2.1

/-- `γ_C < 1` (the strict part of (C3), at `q = 1`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h3`: (C3) for `C` on the Round domain

The result is `gacGap C < 1`. -/
theorem gacGap_lt_one (h3 : AxiomC3 C (roundDomain ℝ)) : gacGap C < 1 :=
  gacCurve_lt_one h3 zero_le_one le_rfl

open Classical in
/-- **a probability `q ∈ [0, 1]` with `gacCurve C q = v`**, where there is one, and 0
otherwise.

* `C`: the capability object (level C) on the Round domain over ℝ
* `v`: the value

The result is a probability in `[0, 1]` (classical choice). -/
noncomputable def gacInv (C : RoundGACObject ℝ) (v : ℝ) : Set.Icc (0 : ℝ) 1 :=
  if h : ∃ q ∈ Set.Icc (0 : ℝ) 1, gacCurve C q = v then ⟨h.choose, h.choose_spec.1⟩
  else ⟨0, Set.left_mem_Icc.2 zero_le_one⟩

/-- `gacInv C` is a right inverse of `gacCurve C` on `[0, γ_C]` (`LemmaV1`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `v`: the value (implicit)
* `hv`: `v ∈ [0, γ_C]`

The result is `gacCurve C (gacInv C v) = v`. -/
theorem gacCurve_gacInv (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) {v : ℝ} (hv : v ∈ Set.Icc 0 (gacGap C)) :
    gacCurve C (gacInv C v).1 = v := by
  have hex : ∃ q ∈ Set.Icc (0 : ℝ) 1, gacCurve C q = v := by
    rw [← (LemmaV1 h2 h3 h5).2.2.2.2.2.1] at hv
    exact hv
  unfold gacInv
  split_ifs
  exact hex.choose_spec.2

/-- the values of `[0, γ_C]` are not 1.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h3`: (C3) for `C` on the Round domain
* `v`: the value (implicit)
* `hv`: `v ∈ [0, γ_C]`

The result is `v ≠ 1`. -/
theorem gacValues_ne_one (h3 : AxiomC3 C (roundDomain ℝ)) {v : ℝ}
    (hv : v ∈ Set.Icc 0 (gacGap C)) : v ≠ 1 :=
  fun h => absurd (h ▸ hv.2) (not_le.2 (gacGap_lt_one h3))

/-- `0 ∈ V₀`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain

The result is `0 ∈ gacValues C`. -/
theorem zero_mem_gacValues (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) : (0 : ℝ) ∈ gacValues C :=
  Or.inl ⟨le_rfl, (gacGap_pos h2 h3 h5).le⟩

/-- `1 ∈ V₀`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)

The result is `1 ∈ gacValues C`. -/
theorem one_mem_gacValues : (1 : ℝ) ∈ gacValues C := Or.inr rfl

/-- the values of `V₀` lie in `[0, 1]`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h3`: (C3) for `C` on the Round domain
* `v`: the value (implicit)
* `hv`: `v ∈ V₀`

The result is `0 ≤ v ∧ v ≤ 1`. -/
theorem gacValues_bounds (h3 : AxiomC3 C (roundDomain ℝ)) {v : ℝ} (hv : v ∈ gacValues C) :
    0 ≤ v ∧ v ≤ 1 := by
  rcases hv with hv | hv
  · exact ⟨hv.1, hv.2.trans (gacGap_lt_one h3).le⟩
  · rw [Set.mem_singleton_iff.1 hv]
    exact ⟨zero_le_one, le_rfl⟩

/-- **R2 realises every law on `V₀`**: at the root of `lawModel ℓ (gacInv C)` the law of the
next capability is `ℓ`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `ℓ`: the law to be realised (implicit)
* `hℓ`: `ℓ` is a probability
* `hs`: every value charged by `ℓ` lies in `V₀` (`gacValues C`)

The result is the equation of the law of the next capability at the root with `ℓ`. -/
theorem lawModel_valueLaw (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ)) {ℓ : Meas ℝ ℝ}
    (hℓ : Meas.IsProb ℓ) (hs : ∀ v ∈ ℓ.support, v ∈ gacValues C) :
    valueLaw ((lawModel ℓ (gacInv C)).stepLaw unitPolicy ((lawModel ℓ (gacInv C)).cond 0 (some ()))
      .root) (C.val (lawModel ℓ (gacInv C)) unitPolicy 0 (some ())) = ℓ := by
  have hst : ((lawModel ℓ (gacInv C)).stepLaw unitPolicy
      ((lawModel ℓ (gacInv C)).cond 0 (some ())) .root).toFinsupp =
      Meas.map (lawLeaf (gacInv C)) ℓ :=
    (RoundForm.stepLaw_pure_toFinsupp (lawModel ℓ (gacInv C)).toRoundForm () _ [()] .root
      rfl).trans (lawModel_trans_root _ _ _ _)
  rw [valueLaw, FinDist.toFinsupp_map, hst, Meas.map_map]
  calc Meas.map (C.val (lawModel ℓ (gacInv C)) unitPolicy 0 (some ()) ∘ lawLeaf (gacInv C)) ℓ
      = Meas.map id ℓ := Finsupp.mapDomain_congr fun v hv => ?_
    _ = ℓ := Finsupp.mapDomain_id
  rcases hs v hv with hv' | hv'
  · have hl : lawLeaf (gacInv C) v = .br (gacInv C v) := by
      simp [lawLeaf, gacValues_ne_one h3 hv']
    simp only [Function.comp, id, hl]
    rw [GACSim.lawBranch h2 h3 h4 hℓ, gacCurve_gacInv h2 h3 h5 hv']
  · rw [Set.mem_singleton_iff.1 hv']
    have hl : lawLeaf (gacInv C) 1 = .win := by simp [lawLeaf]
    simp only [Function.comp, id, hl]
    exact gac_target h3 (lawModel_adm hℓ _) (by simp [lawModel]) rfl

/-- **Lemma V2** (`notes/phase-a-gac-ip.md`, Section 2): every law with finite support on `V₀`
is realised (R2 with `LemmaV1` and `GACSim`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `ℓ`: the law (implicit)
* `hℓ`: `ℓ` is a probability
* `hs`: every value charged by `ℓ` lies in `V₀`

The result is the existence of `c` with `GACStep C (roundDomain ℝ) ℓ c`. -/
theorem LemmaV2 (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ)) {ℓ : Meas ℝ ℝ}
    (hℓ : Meas.IsProb ℓ) (hs : ∀ v ∈ ℓ.support, v ∈ gacValues C) :
    ∃ c, GACStep C (roundDomain ℝ) ℓ c :=
  ⟨_, 1, LawSt, Unit, Unit, Option Unit, lawModel ℓ (gacInv C), unitPolicy, 0, some (), .root,
    lawModel_adm hℓ _, by simp [lawModel], rfl, rfl, lawModel_valueLaw h2 h3 h4 h5 hℓ hs, rfl⟩

/-! #### Chains of raises (for `LemmaV3`) -/

/-- the total mass of a sum of two measures.

* `d`, `e`: the two finite measures on ℝ

The result is `mass (d + e) = mass d + mass e`. -/
theorem Meas.mass_add' (d e : Meas ℝ ℝ) : Meas.mass (d + e) = Meas.mass d + Meas.mass e :=
  Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl

/-- the total mass of a point mass with the weight `w`.

* `x`: the point
* `w`: the weight

The result is `mass (w δ_x) = w`. -/
theorem Meas.mass_single' (x w : ℝ) : Meas.mass (Finsupp.single x w) = w :=
  Finsupp.sum_single_index rfl

/-- the measure of a list of weights at values: non-negative, of the total weight, and supported
by the values.

* `V`: the set of values
* `f`: the value of each triple
* `L`: the list of triples `(w, ·, ·)`; the unnamed hypothesis after it says `w > 0` and
  `f t ∈ V` for every triple `t` of `L`

The result is, for every list `L` of triples `(w, ·, ·)` with `w > 0` and `f t ∈ V`, that
`∑_{t ∈ L} w_t δ_{f t}` is non-negative, of mass `∑ w_t`, and supported in `V`. -/
theorem listMeas_facts (V : Set ℝ) (f : ℝ × ℝ × ℝ → ℝ) :
    ∀ L : List (ℝ × ℝ × ℝ), (∀ t ∈ L, 0 < t.1 ∧ f t ∈ V) →
      Meas.NonNeg (L.map fun t => Finsupp.single (f t) t.1).sum ∧
      Meas.mass (L.map fun t => Finsupp.single (f t) t.1).sum = (L.map Prod.fst).sum ∧
      ∀ v ∈ ((L.map fun t => Finsupp.single (f t) t.1).sum).support, v ∈ V
  | [], _ => ⟨le_rfl, rfl, fun v hv => by simp at hv⟩
  | t :: L, hL => by
    obtain ⟨h₁, h₂, h₃⟩ := listMeas_facts V f L fun u hu => hL u (List.mem_cons_of_mem _ hu)
    obtain ⟨ht, hft⟩ := hL t List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    classical
    refine ⟨add_nonneg (Finsupp.single_nonneg.2 ht.le) h₁, by
      rw [Meas.mass_add', Meas.mass_single', h₂], fun v hv => ?_⟩
    rcases Finset.mem_union.1 (Finsupp.support_add hv) with hv | hv
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hv)]
      exact hft
    · exact h₃ v hv

/-- **a chain of raises**: if the realised laws on `V` are realised, a law that arises from
another by moving each of finitely many atoms `(w, x)` to `(w, y)` with `x ≤ y` within `V` has a
capability at least as large ((C4a) for the atoms that stay, the monotone part of (C5a) for the
others; every intermediate law lies on `V`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `𝒟`: the domain (implicit)
* `h4`: (C4a) for `C` on `𝒟`
* `h5`: the monotone part of (C5a) (`GACRaises`) on `𝒟`
* `V`: the set of values
* `hreal`: every probability with support in `V` is realised (`GACStep` for some `c`)
* `L`: the list of atoms `(w, x, y)`, each of the weight `w` moved from `x` to `y`
* `μ`: the part of the law that stays; the unnamed hypotheses after it are those on `L` and `μ`
  below, then the two capabilities `c`, `c'` and the two `GACStep` facts that define them

The result is, for every list `L` of atoms `(w, x, y)` (`w > 0`, `x ≤ y`, both in `V`) and every
non-negative `μ` on `V` with total mass 1 together, that the capability `c` of
`μ + ∑ w δ_x` is at most the capability `c'` of `μ + ∑ w δ_y`. -/
theorem gacStep_le_of_chain {𝒟 : RoundDomain ℝ} (h4 : AxiomC4a C 𝒟) (h5 : GACRaises C 𝒟)
    (V : Set ℝ)
    (hreal : ∀ ℓ : Meas ℝ ℝ, Meas.IsProb ℓ → (∀ v ∈ ℓ.support, v ∈ V) → ∃ c, GACStep C 𝒟 ℓ c) :
    ∀ (L : List (ℝ × ℝ × ℝ)) (μ : Meas ℝ ℝ),
      (∀ t ∈ L, 0 < t.1 ∧ t.2.1 ≤ t.2.2 ∧ t.2.1 ∈ V ∧ t.2.2 ∈ V) →
      Meas.NonNeg μ → (∀ v ∈ μ.support, v ∈ V) → Meas.mass μ + (L.map Prod.fst).sum = 1 →
      ∀ c c', GACStep C 𝒟 (μ + (L.map fun t => Finsupp.single t.2.1 t.1).sum) c →
        GACStep C 𝒟 (μ + (L.map fun t => Finsupp.single t.2.2 t.1).sum) c' → c ≤ c'
  | [], μ, _, _, _, _, c, c', hc, hc' => by
    simp only [List.map_nil, List.sum_nil, add_zero] at hc hc'
    exact (h4 _ _ _ hc hc').le
  | (w, x, y) :: L, μ, hL, hμ, hμV, hm, c, c', hc, hc' => by
    classical
    obtain ⟨hw, hxy, hx, hy⟩ := hL (w, x, y) List.mem_cons_self
    simp only at hw hxy hx hy
    have hL' : ∀ t ∈ L, 0 < t.1 ∧ t.2.1 ≤ t.2.2 ∧ t.2.1 ∈ V ∧ t.2.2 ∈ V :=
      fun t ht => hL t (List.mem_cons_of_mem _ ht)
    simp only [List.map_cons, List.sum_cons] at hc hc' hm
    set hi := (L.map fun t => Finsupp.single t.2.2 t.1).sum
    obtain ⟨hhi₁, hhi₂, hhi₃⟩ := listMeas_facts V (fun t => t.2.2) L
      fun t ht => ⟨(hL' t ht).1, (hL' t ht).2.2.2⟩
    have hμ' : Meas.NonNeg (μ + Finsupp.single x w) :=
      add_nonneg hμ (Finsupp.single_nonneg.2 hw.le)
    have hμV' : ∀ v ∈ (μ + Finsupp.single x w).support, v ∈ V := fun v hv => by
      rcases Finset.mem_union.1 (Finsupp.support_add hv) with hv | hv
      · exact hμV v hv
      · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hv)]
        exact hx
    have hm' : Meas.mass (μ + Finsupp.single x w) + (L.map Prod.fst).sum = 1 := by
      rw [Meas.mass_add', Meas.mass_single', add_assoc]
      exact hm
    obtain ⟨cB, hcB⟩ := hreal (μ + Finsupp.single x w + hi)
      ⟨add_nonneg hμ' hhi₁, by rw [Meas.mass_add', hhi₂]; exact hm'⟩ fun v hv => by
        rcases Finset.mem_union.1 (Finsupp.support_add hv) with hv | hv
        · exact hμV' v hv
        · exact hhi₃ v hv
    have h₁ : c ≤ cB := gacStep_le_of_chain h4 h5 V hreal L _ hL' hμ' hμV' hm' c cB
      (by rw [add_assoc]; exact hc) hcB
    have h₂ : cB ≤ c' := by
      rcases hxy.lt_or_eq with hlt | rfl
      · refine (h5 _ _ _ _ hcB hc' ⟨μ + hi, w, x, y, hw, hlt, ?_, ?_⟩).le
        · abel
        · abel
      · exact (h4 _ _ _ hcB (by rw [← add_assoc] at hc'; exact hc')).le
    exact h₁.trans h₂

/-- **the bounds of the capability on the laws of `V₀`**: `0 = Φ δ₀ ≤ Φ ℓ ≤ Φ δ₁ = γ_C`, by the
chains of raises from `δ₀` to `ℓ` and from `ℓ` to `δ₁` (`gacStep_le_of_chain`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `ℓ`: the law (implicit)
* `hℓ`: `ℓ` is a probability
* `hs`: every value charged by `ℓ` lies in `V₀`
* `c`: the capability (implicit)
* `hc`: `GACStep C (roundDomain ℝ) ℓ c`

The result is `c ∈ [0, γ_C]`. -/
theorem gacStep_bounds (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ)) {ℓ : Meas ℝ ℝ}
    (hℓ : Meas.IsProb ℓ) (hs : ∀ v ∈ ℓ.support, v ∈ gacValues C) {c : ℝ}
    (hc : GACStep C (roundDomain ℝ) ℓ c) : c ∈ Set.Icc 0 (gacGap C) := by
  have hreal : ∀ ℓ : Meas ℝ ℝ, Meas.IsProb ℓ → (∀ v ∈ ℓ.support, v ∈ gacValues C) →
      ∃ c, GACStep C (roundDomain ℝ) ℓ c := fun ℓ hℓ hs => LemmaV2 h2 h3 h4 h5 hℓ hs
  have hw : ∀ v ∈ ℓ.support, 0 < ℓ v := fun v hv =>
    lt_of_le_of_ne ((Meas.nonNeg_iff ℓ).1 hℓ.1 v) (Finsupp.mem_support_iff.1 hv).symm
  have hsum : ∀ g : ℝ → ℝ × ℝ, ((ℓ.support.toList.map fun v => (ℓ v, g v)).map
      Prod.fst).sum = 1 := fun g => by
    rw [List.map_map, Function.comp_def, Finset.sum_map_toList]
    exact hℓ.2
  have hpoint : ∀ x : ℝ, (ℓ.support.toList.map fun v => Finsupp.single x (ℓ v)).sum =
      Finsupp.single x 1 := fun x => by
    rw [Finset.sum_map_toList, ← Finsupp.single_finsetSum]
    exact congrArg (Finsupp.single x) hℓ.2
  have hself : (ℓ.support.toList.map fun v => Finsupp.single v (ℓ v)).sum = ℓ := by
    rw [Finset.sum_map_toList]
    exact Finsupp.sum_single ℓ
  constructor
  · -- from `δ₀` to `ℓ`
    have := gacStep_le_of_chain h4 h5.1 (gacValues C) hreal
      (ℓ.support.toList.map fun v => (ℓ v, 0, v)) 0 (fun t ht => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ht
        have hv' := hs v (Finset.mem_toList.1 hv)
        exact ⟨hw v (Finset.mem_toList.1 hv), (gacValues_bounds h3 hv').1,
          zero_mem_gacValues h2 h3 h5, hv'⟩) le_rfl (fun v hv => by simp at hv)
      (by rw [show Meas.mass (0 : Meas ℝ ℝ) = 0 from rfl, zero_add]; exact hsum fun v => (0, v))
      (gacCurve C 0) c
      (by
        simp only [List.map_map, Function.comp_def, zero_add]
        rw [hpoint 0, show (Finsupp.single (0 : ℝ) (1 : ℝ) : Meas ℝ ℝ) = successLaw 0 by
          simp [successLaw]]
        exact gacCurve_gacStep h2 h3 le_rfl zero_le_one)
      (by simp only [List.map_map, Function.comp_def, zero_add]; rw [hself]; exact hc)
    rwa [gacCurve_zero h2] at this
  · -- from `ℓ` to `δ₁`
    exact gacStep_le_of_chain h4 h5.1 (gacValues C) hreal
      (ℓ.support.toList.map fun v => (ℓ v, v, 1)) 0 (fun t ht => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ht
        have hv' := hs v (Finset.mem_toList.1 hv)
        exact ⟨hw v (Finset.mem_toList.1 hv), (gacValues_bounds h3 hv').2, hv',
          one_mem_gacValues⟩) le_rfl (fun v hv => by simp at hv)
      (by rw [show Meas.mass (0 : Meas ℝ ℝ) = 0 from rfl, zero_add]; exact hsum fun v => (v, 1))
      c (gacCurve C 1)
      (by simp only [List.map_map, Function.comp_def, zero_add]; rw [hself]; exact hc)
      (by
        simp only [List.map_map, Function.comp_def, zero_add]
        rw [hpoint 1, show (Finsupp.single (1 : ℝ) (1 : ℝ) : Meas ℝ ℝ) = successLaw 1 by
          simp [successLaw]]
        exact gacCurve_gacStep h2 h3 zero_le_one le_rfl)

/-- the law of the next capability at a state of an admissible pair that is not terminal is a
probability.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans'
  actions, and the goal labels of the model (implicit)
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `hM`: `(M, π)` is an admissible pair of the Round domain
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of `h`
* `s`: the state (implicit)
* `hs`: `s` is not terminal
* `v`: the values at the states (for example the capability)

The result is that `valueLaw (M.stepLaw π (M.cond h g) s) v` is a probability. -/
theorem valueLaw_isProb {n : ℕ} {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ}
    {π : St → FinDist ℝ Ar} (hM : Adm (roundDomain ℝ) M π) {h : Fin n} {g : Γ}
    (hg : g ∈ M.goals h) {s : St} (hs : M.terminal s = false) (v : St → ℝ) :
    Meas.IsProb (valueLaw (M.stepLaw π (M.cond h g) s) v) :=
  ((RoundModel.stepLaw_isProb hM.1 hM.2 (hM.1.cond_joint h g hg) hs).map v).toFinsupp

/-- **Lemma V3** (`notes/phase-a-gac-ip.md`, Section 2): every capability on the Round domain
lies in `V₀ = [0, γ_C] ∪ {1}`.  By induction on the rank: 1 in the goal, 0 at a terminal state
outside it, and elsewhere the law of the next capability lies on `V₀`, so the capability lies
in `[0, γ_C]` (`gacStep_bounds`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans'
  actions, and the goal labels of the model (implicit)
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `hM`: `(M, π)` is an admissible pair of the Round domain
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of `h`
* `s`: the state

The result is `C.val M π h g s ∈ gacValues C`. -/
theorem LemmaV3 (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ)) {n : ℕ}
    {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ} {π : St → FinDist ℝ Ar}
    (hM : Adm (roundDomain ℝ) M π) {h : Fin n} {g : Γ} (hg : g ∈ M.goals h) (s : St) :
    C.val M π h g s ∈ gacValues C := by
  suffices H : ∀ k s, M.rank s = k → C.val M π h g s ∈ gacValues C from H _ s rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro s hk
  cases hta : M.target g s
  · cases hte : M.terminal s
    · refine Or.inl (gacStep_bounds h2 h3 h4 h5 (valueLaw_isProb hM hg hte _) (fun v hv => ?_)
        ⟨n, St, Ar, Ah, Γ, M, π, h, g, s, hM, hg, hta, hte, rfl, rfl⟩)
      obtain ⟨y, hy, rfl⟩ := FinDist.charges_map_iff.1 (FinDist.charges_of_mem_support hv)
      exact ih _ (hk ▸ RoundModel.stepLaw_rank_lt hM.1 hM.2 (hM.1.cond_joint h g hg) hte hy) y rfl
    · rw [gac_terminal h2 hM hg hte hta]
      exact zero_mem_gacValues h2 h3 h5
  · rw [gac_target h3 hM hg hta]
    exact one_mem_gacValues

/-- **R3 realises every profile `{1} + vs` on `V₀`** at its root: the goal of all states has the
capability 1, the goal `some i` the capability `vs[i]` (`GACSim.profileBranch` and `LemmaV1`, or
(C3) if `vs[i] = 1`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `vs`: the list of the values
* `hvs`: every entry of `vs` lies in `V₀`

The result is the equation of the profile of capabilities at the root of
`profileModel vs (gacInv C)` with `1 ::ₘ vs`. -/
theorem profileModel_capProfile (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) (vs : List ℝ) (hvs : ∀ v ∈ vs, v ∈ gacValues C) :
    capProfile C (profileModel vs (gacInv C)) unitPolicy 0 .root = 1 ::ₘ (vs : Multiset ℝ) := by
  have hadm := profileModel_adm vs (gacInv C)
  have hone : C.val (profileModel vs (gacInv C)) unitPolicy 0 none .root = 1 :=
    gac_target h3 hadm (by simp [profileModel]) rfl
  have hi : ∀ i : Fin vs.length,
      C.val (profileModel vs (gacInv C)) unitPolicy 0 (some i) .root = vs[i] := by
    intro i
    by_cases h1 : vs[i] = 1
    · rw [h1]
      exact gac_target h3 hadm (by simp [profileModel]) (by simp [profileModel]; exact h1)
    · rw [GACSim.profileBranch h2 h3 h4 vs _ i h1]
      exact gacCurve_gacInv h2 h3 h5 ((hvs vs[i] (List.getElem_mem _)).resolve_right h1)
  have hg : (profileModel vs (gacInv C)).goals 0 =
      none :: (List.finRange vs.length).map some := rfl
  have hmap : List.map ((fun g => C.val (profileModel vs (gacInv C)) unitPolicy 0 g .root) ∘ some)
      (List.finRange vs.length) = vs :=
    (List.map_congr_left fun i _ => hi i).trans (List.map_getElem_finRange vs)
  rw [capProfile, hg, List.map_cons, List.map_map, hone, hmap]
  rfl

/-- **Lemma V4** (`notes/phase-a-gac-ip.md`, Section 2): every multiset `{1} + m` with `m` on
`V₀` is a realised profile (R3), and every realised profile is of this form (coverage, (C3) and
`LemmaV3`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `I`: the individual power object (level I)

The result is the conjunction: every `1 ::ₘ m` with `m` on `V₀` is realised (`IPAt` with some
`v`), and every realised profile is `1 ::ₘ m'` with `m'` on `V₀`. -/
theorem LemmaV4 (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ)) (I : RoundIPObject ℝ) :
    (∀ m : Multiset ℝ, (∀ x ∈ m, x ∈ gacValues C) → ∃ v, IPAt C I (roundDomain ℝ) (1 ::ₘ m) v) ∧
      ∀ (m : Multiset ℝ) (v : ℝ), IPAt C I (roundDomain ℝ) m v →
        ∃ m', m = 1 ::ₘ m' ∧ ∀ x ∈ m', x ∈ gacValues C := by
  refine ⟨fun m hm => ?_, fun m v hmv => ?_⟩
  · refine ⟨_, 1, ProfSt m.toList.length, Unit, Option (Fin m.toList.length),
      Option (Fin m.toList.length), profileModel m.toList (gacInv C), unitPolicy, 0, .root,
      profileModel_adm _ _, ?_, rfl⟩
    rw [profileModel_capProfile h2 h3 h4 h5 _ fun v hv => hm v (Multiset.mem_toList.1 hv),
      Multiset.coe_toList]
  · obtain ⟨n, St, Ar, Ah, Γ, M, π, h, s, hM, rfl, -⟩ := hmv
    obtain ⟨g, hg, hgs⟩ := hM.1.coverage h s
    have h1 : (1 : ℝ) ∈ capProfile C M π h s := by
      rw [capProfile, Multiset.mem_coe]
      exact List.mem_map.2 ⟨g, hg, gac_target h3 hM hg hgs⟩
    classical
    refine ⟨(capProfile C M π h s).erase 1, (Multiset.cons_erase h1).symm, fun x hx => ?_⟩
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 (Multiset.mem_of_mem_erase hx))
    exact LemmaV3 h2 h3 h4 h5 hM hg' s

/-- **a goal that no state of an invariant set reaches is reached with probability 0**: if the
states of `R` lie outside `t` and `R` contains the states that the step laws at its states that
are not terminal charge, then from a state of `R` the probability of reaching `t` is 0.

* `n`, `St`, `Ar`, `Ah`: the number of humans, the states, the robot's and the humans' actions
  of the model (implicit)
* `K`: the scalars (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `F`: the round form
* `πr`: the robot's policy
* `ν`: the joint law of the humans
* `t`: the set of states to reach
* `R`: the invariant set
* `hR`: the states of `R` lie outside `t`
* `hclosed`: the step laws at the states of `R` that are not terminal charge states of `R`
  only
* `s`: the start state (implicit)
* `hs`: `s ∈ R`

The result is `F.reachProb πr ν t s = 0`. -/
theorem RoundForm.reachProb_eq_zero_of_invariant {n : ℕ} {St Ar Ah K : Type} [Semiring K]
    (F : RoundForm n St Ar Ah K) (πr : St → FinDist K Ar) (ν : St → FinDist K (List Ah))
    (t : St → Bool) (R : St → Prop) (hR : ∀ x, R x → t x = false)
    (hclosed : ∀ x, R x → F.terminal x = false → ∀ y, (F.stepLaw πr ν x).Charges y → R y)
    {s : St} (hs : R s) : F.reachProb πr ν t s = 0 := by
  have key : ∀ k x, R x → ∀ rest, (F.restLawAux πr ν k x).Charges rest → ∀ y ∈ rest, R y := by
    intro k
    induction k with
    | zero =>
      intro x _ rest hr y hy
      rw [FinDist.Charges.of_pure hr] at hy
      simp at hy
    | succ k ih =>
      intro x hx rest hr y hy
      unfold RoundForm.restLawAux at hr
      split_ifs at hr with hte
      · rw [FinDist.Charges.of_pure hr] at hy
        simp at hy
      · obtain ⟨s', hs', hr'⟩ := FinDist.Charges.of_bind hr
        obtain ⟨rest', hrest', rfl⟩ := FinDist.charges_map_iff.1 hr'
        have hRs' := hclosed x hx (by simpa using hte) s' hs'
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hRs'
        · exact ih s' hRs' rest' hrest' y hy
  unfold RoundForm.reachProb
  rw [FinDist.expect_congr _ _ (fun _ => (0 : K)) fun p hp hp0 => ?_]
  · simp [FinDist.expect]
  · have hall : (s :: p.1).any t = false := List.any_eq_false.2 fun y hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · rw [hR y hs]
        simp
      · rw [hR y (key _ s hs p.1 ⟨p.2, hp, hp0⟩ y hy)]
        simp
    simp [hall]

/-- **the pair goals of `prodStatic` whose second goal does not contain the second state have the
capability 0** ((C2a): the second component never moves).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `n`: the number of humans, common to both components (implicit)
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the states, actions and goal labels of
  the two components (implicit)
* `M₁`, `M₂`: the two components (implicit)
* `π₁`: the robot's policy on the first component (implicit)
* `hM₁`: `(M₁, π₁)` is an admissible pair of the Round domain
* `hM₂`: `M₂` satisfies the laws of the Round domain
* `h`: the human (implicit)
* `g₁`, `g₂`: the two parts of the pair goal (implicit)
* `hg₁`, `hg₂`: they are goals of `h` in `M₁` and `M₂`
* `t₂`: the state of the second component (implicit)
* `ht₂`: `t₂` is not in the goal `g₂`
* `x`: the state of the first component

The result is the equation of the capability of `(g₁, g₂)` at `(x, t₂)` with 0. -/
theorem prodStatic_gac_off (h2 : AxiomC2a C (roundDomain ℝ)) {n : ℕ}
    {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type} {M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ}
    {M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ} {π₁ : St₁ → FinDist ℝ Ar₁}
    (hM₁ : Adm (roundDomain ℝ) M₁ π₁) (hM₂ : M₂.WF) {h : Fin n} {g₁ : Γ₁} {g₂ : Γ₂}
    (hg₁ : g₁ ∈ M₁.goals h) (hg₂ : g₂ ∈ M₂.goals h) {t₂ : St₂} (ht₂ : M₂.target g₂ t₂ = false)
    (x : St₁) :
    C.val (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) h (g₁, g₂) (x, t₂) = 0 := by
  refine (h2 _ _ h (g₁, g₂) (x, t₂)
    ⟨M₁.prodStatic_wf M₂ hM₁.1 hM₂, staticPolicy_isPolicy M₂ hM₁.2⟩
    (List.pair_mem_product.2 ⟨hg₁, hg₂⟩)).2 ?_
  rw [RoundForm.reachProb_eq_zero_of_invariant _ _ _ _ (fun y => y.2 = t₂)
    (fun y hy => ?_) (fun y hy _ z hz => ?_) rfl]
  · exact lt_irrefl 0
  · simp [RoundModel.prodStatic, hy, ht₂]
  · obtain ⟨y₁, y₂⟩ := y
    simp only at hy
    subst hy
    rw [prodStatic_stepLaw] at hz
    obtain ⟨z', -, rfl⟩ := FinDist.charges_map_iff.1 hz
    rfl

/-- the multiset of a list of values `a` or 0, by a test: `k` entries `a` and the rest 0.

* `α`: the elements of the list (implicit)
* `l`: the list
* `T`: the test
* `a`: the value where the test holds

The result is the equation of the multiset with `k • {a}` plus `|l| − k` zeros, `k` the number
of entries that pass the test. -/
theorem coe_map_ite {α : Type} (l : List α) (T : α → Bool) (a : ℝ) :
    ((l.map fun b => if T b then a else 0 : List ℝ) : Multiset ℝ) =
      (l.filter T).length • ({a} : Multiset ℝ) +
        Multiset.replicate (l.length - (l.filter T).length) 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have hle := List.length_filter_le T l
    by_cases hb : T b = true
    · rw [List.map_cons]
      simp only [hb, ↓reduceIte]
      rw [← Multiset.cons_coe, ih, List.filter_cons_of_pos hb,
        List.length_cons, List.length_cons, Nat.add_sub_add_right, succ_nsmul,
        ← Multiset.singleton_add]
      ac_rfl
    · rw [List.map_cons]
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [← Multiset.cons_coe, ih, List.filter_cons_of_neg hb,
        List.length_cons, Nat.succ_sub hle, Multiset.replicate_succ, Multiset.add_cons]

/-- the multiset of the values over a product of two lists, `c` of the first entry where the
test holds of the second and 0 otherwise.

* `α`, `β`: the elements of the two lists (implicit)
* `l₁`, `l₂`: the two lists
* `T`: the test on the second entry
* `c`: the value of the first entry

The result is the equation of the multiset with `k` copies of the values `c` over `l₁`, plus
zeros, `k` the number of entries of `l₂` that pass the test. -/
theorem coe_map_product_ite {α β : Type} (l₁ : List α) (l₂ : List β) (T : β → Bool)
    (c : α → ℝ) :
    (((l₁.product l₂).map fun g => if T g.2 then c g.1 else 0 : List ℝ) : Multiset ℝ) =
      (l₂.filter T).length • ((l₁.map c : List ℝ) : Multiset ℝ) +
        Multiset.replicate (l₁.length * (l₂.length - (l₂.filter T).length)) 0 := by
  induction l₁ with
  | nil => simp [List.product]
  | cons a l ih =>
    have e : (a :: l).product l₂ = l₂.map (Prod.mk a) ++ l.product l₂ := by
      simp [List.product]
    have hrow : (((l₂.map (Prod.mk a)).map fun g => if T g.2 then c g.1 else 0 : List ℝ) :
        Multiset ℝ) = (l₂.filter T).length • ({c a} : Multiset ℝ) +
          Multiset.replicate (l₂.length - (l₂.filter T).length) 0 := by
      rw [List.map_map]
      exact coe_map_ite l₂ T (c a)
    rw [e, List.map_append, ← Multiset.coe_add, ih, hrow, List.map_cons, ← Multiset.cons_coe,
      ← Multiset.singleton_add, nsmul_add, List.length_cons, Nat.succ_mul,
      Multiset.replicate_add]
    ac_rfl

/-- **Lemma V5** (`notes/phase-a-gac-ip.md`, Section 2): the profile of the product
`prodStatic` at `(s, t₂)` is `k` copies of the profile at `s`, `k` the number of the goals of
the human that contain `t₂`, plus entries 0 (`GACSim.prodStatic` for the pair goals whose second
goal contains `t₂`, `prodStatic_gac_off` for the others).  The second component need not be
static: the product never moves it.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `n`: the number of humans, common to both components (implicit)
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the states, actions and goal labels of
  the two components (implicit)
* `M₁`, `M₂`: the two components (implicit)
* `π₁`: the robot's policy on the first component (implicit)
* `hM₁`: `(M₁, π₁)` is an admissible pair of the Round domain
* `hM₂`: `M₂` satisfies the laws of the Round domain
* `h`: the human
* `s`: the state of the first component
* `t₂`: the state of the second component

The result is the equation of the two profiles (`capProfile`). -/
theorem LemmaV5 (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) {n : ℕ} {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
    {M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ} {M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ}
    {π₁ : St₁ → FinDist ℝ Ar₁} (hM₁ : Adm (roundDomain ℝ) M₁ π₁) (hM₂ : M₂.WF) (h : Fin n)
    (s : St₁) (t₂ : St₂) :
    capProfile C (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) h (s, t₂) =
      M₂.goalCount h t₂ • capProfile C M₁ π₁ h s +
        Multiset.replicate ((M₁.goals h).length * ((M₂.goals h).length - M₂.goalCount h t₂)) 0 := by
  have hmap : ((M₁.goals h).product (M₂.goals h)).map
      (fun g => C.val (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) h g (s, t₂)) =
      ((M₁.goals h).product (M₂.goals h)).map
        fun g => if M₂.target g.2 t₂ then C.val M₁ π₁ h g.1 s else 0 := by
    refine List.map_congr_left fun g hg => ?_
    obtain ⟨g₁, g₂⟩ := g
    obtain ⟨hg₁, hg₂⟩ := List.pair_mem_product.1 hg
    cases ht : M₂.target g₂ t₂
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact prodStatic_gac_off h2 hM₁ hM₂ hg₁ hg₂ ht s
    · simp only [↓reduceIte]
      exact GACSim.prodStatic h2 h3 h4 hM₁ hM₂ hg₁ hg₂ ht s
  rw [capProfile, show (M₁.prodStatic M₂).goals h = (M₁.goals h).product (M₂.goals h) from rfl,
    hmap]
  exact coe_map_product_ite _ _ (fun g => M₂.target g t₂) fun g => C.val M₁ π₁ h g s

end V

end SafeAgents

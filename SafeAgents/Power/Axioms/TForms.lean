import SafeAgents.Power.Axioms.TwoState
import SafeAgents.Power.Axioms.Findings

/-!
# The two-state model `A` under the forms of Proposition 5, and values at terminal states

Steps W4, W7 and W14 (its library part) of `notes/phase-a-ptl-findings.md`, Section 7, with the
proofs by hand of Sections 2, 4.1, 4.2, 4.4, 4.5 and 5.1 of that note.

* **The two-state models under `joint`** (W4, Section 2): from `s` the law of the next state is
  the point mass at `t` and the law of the trajectories the point mass at `[t]`, and from
  `(s, s)` in a product the same with `(t, t)` (`twoStateModel_stepLaw_joint`,
  `twoStateModel_restLaw_joint`, `twoStateModel_prod_stepLaw_joint`,
  `twoStateModel_prod_restLaw_joint`); the plays `s, [t]` and `(s, s), [(t, t)]`
  (`twoStateModel_isPlay`, `twoStateModel_prod_isPlay`); the law of a value under a point mass
  (`valueLaw_pure`).
* **The discounted sum** (W7, Section 4): `discSum_nil`, `discSum_cons`, `discSum_singleton`,
  `discSum_append_singleton`, `discSum_nonneg`; a common shift or factor of its entries
  (`discSum_map_add`, `discSum_map_mul`, `discSum_map_pos`), and that every form of Proposition 5
  satisfies (T7d) (`TPForm_axiomT7d`).
* **Values at terminal states** (W14, Section 5.1, the part that names no object of the EMPO
  paper): a pair with a terminal component is terminal in the product
  (`RoundModel.prod_terminal_of_left`); the goals of the product that contain a pair number the
  product of the counts (`RoundModel.prod_goalCount`); the sum of the indicators of the goals is
  the count (`RoundModel.sum_ite_target`), which coverage makes positive
  (`RoundModel.goalCount_pos`); at a terminal state an expectation over the trajectories is the
  value at `[]` (`RoundModel.expect_restLaw_terminal`).
* **The findings of Sections 4.1, 4.2, 4.4 and 4.5**, proved: `FindingT8aForms`, `FindingL5aForms`,
  `FindingT4aForms`, `FindingT4aT8aNoForm`, `FindingT7aExcludesFirst`. In `A` and `A × A` the
  aggregate is 0 at the four states (`tforms_pp_zero`: one profile `{1}` by (C3w), one value by
  (I1a) and (P1a), which (P8a) at `(s, s)` makes 0), so both plays realise the sequence `(0, 0)`
  (`tforms_tpAt_zero`).

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-! ### The two-state models under the believed behaviour without a goal (step W4) -/

/-- **From `s` the next state is `t` surely, under `joint`**: the law of the next state at `s`
under `unitPolicy` and the believed behaviour without a goal is the point mass at `t` (the
believed behaviour without a goal is the point mass on `[()]`, as under every goal).

* `K`: the scalars (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `goals`: the goal labels of the human

The result is `(twoStateModel K goals).stepLaw unitPolicy joint s = FinDist.pure t`. -/
theorem twoStateModel_stepLaw_joint {K : Type} [Semiring K] (goals : List TwoStateGoal) :
    (twoStateModel K goals).stepLaw unitPolicy (twoStateModel K goals).joint .s =
      FinDist.pure .t :=
  twoStateModel_stepLaw goals 0 .both

/-- **The law of the trajectories from `s` under `joint` is the point mass at `[t]`**, under
`unitPolicy` and the believed behaviour without a goal, the law that (L1) to (L5) read.

* `K`: the scalars (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `goals`: the goal labels of the human

The result is `(twoStateModel K goals).restLaw unitPolicy joint s = FinDist.pure [t]`. -/
theorem twoStateModel_restLaw_joint {K : Type} [Semiring K] (goals : List TwoStateGoal) :
    (twoStateModel K goals).restLaw unitPolicy (twoStateModel K goals).joint .s =
      FinDist.pure [.t] :=
  twoStateModel_restLaw goals 0 .both

/-- **From `(s, s)` the product moves to `(t, t)` surely, under `joint`**: under the product of
the robot's policies and the believed behaviour of the product without a goal (`prodJointLaw`
of the components'), the law of the next state at `(s, s)` is the point mass at `(t, t)`.

* `K`: the scalars (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `goals₁`, `goals₂`: the goal labels of the human in the two components

The result is `P.stepLaw π P.joint (s, s) = FinDist.pure (t, t)`, with `P` the product of
`twoStateModel K goals₁` and `twoStateModel K goals₂` and `π = prodPolicy unitPolicy unitPolicy`.
-/
theorem twoStateModel_prod_stepLaw_joint {K : Type} [Semiring K]
    (goals₁ goals₂ : List TwoStateGoal) :
    ((twoStateModel K goals₁).prod (twoStateModel K goals₂)).stepLaw
        (RoundModel.prodPolicy unitPolicy unitPolicy)
        ((twoStateModel K goals₁).prod (twoStateModel K goals₂)).joint (.s, .s) =
      FinDist.pure (.t, .t) :=
  twoStateModel_prod_stepLaw goals₁ goals₂ 0 (.both, .both)

/-- **The law of the trajectories of the product from `(s, s)` under `joint` is the point mass
at `[(t, t)]`**, under the product of the robot's policies and the believed behaviour of the
product without a goal.

* `K`: the scalars (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `goals₁`, `goals₂`: the goal labels of the human in the two components

The result is `P.restLaw π P.joint (s, s) = FinDist.pure [(t, t)]`, with `P` the product of
`twoStateModel K goals₁` and `twoStateModel K goals₂` and `π = prodPolicy unitPolicy unitPolicy`.
-/
theorem twoStateModel_prod_restLaw_joint {K : Type} [Semiring K]
    (goals₁ goals₂ : List TwoStateGoal) :
    ((twoStateModel K goals₁).prod (twoStateModel K goals₂)).restLaw
        (RoundModel.prodPolicy unitPolicy unitPolicy)
        ((twoStateModel K goals₁).prod (twoStateModel K goals₂)).joint (.s, .s) =
      FinDist.pure [(.t, .t)] :=
  twoStateModel_prod_restLaw goals₁ goals₂ 0 (.both, .both)

/-- **`s, [t]` is a play of the two-state model**: `s` is not terminal, the robot's action `()`
and the joint action `[()]` charge `t`, and `t` is terminal.

* `K`: the scalars (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `[Nontrivial K]`: `0 ≠ 1` in `K`, so that the point mass charges its point
* `goals`: the goal labels of the human

The result is `(twoStateModel K goals).IsPlay s [t]`. -/
theorem twoStateModel_isPlay {K : Type} [Semiring K] [Nontrivial K]
    (goals : List TwoStateGoal) : (twoStateModel K goals).IsPlay .s [.t] :=
  ⟨rfl, ⟨(), List.mem_singleton.2 rfl, [()],
    (twoStateModel K goals).toRoundForm.jointAction_singleton _ (List.mem_singleton.2 rfl),
    FinDist.charges_pure _⟩, rfl⟩

/-- **`(s, s), [(t, t)]` is a play of the product of two two-state models**: `(s, s)` is not
terminal, the robot's action `((), ())` and the joint action `[((), ())]` charge `(t, t)` with
the weight `1 · 1`, and `(t, t)` is terminal.

* `K`: the scalars (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `[Nontrivial K]`: `0 ≠ 1` in `K`
* `goals₁`, `goals₂`: the goal labels of the human in the two components

The result is `P.IsPlay (s, s) [(t, t)]`, with `P` the product of `twoStateModel K goals₁` and
`twoStateModel K goals₂`. -/
theorem twoStateModel_prod_isPlay {K : Type} [Semiring K] [Nontrivial K]
    (goals₁ goals₂ : List TwoStateGoal) :
    ((twoStateModel K goals₁).prod (twoStateModel K goals₂)).IsPlay (.s, .s) [(.t, .t)] := by
  refine ⟨rfl, ⟨((), ()), List.pair_mem_product.2 ⟨List.mem_singleton.2 rfl,
    List.mem_singleton.2 rfl⟩, [((), ())], ?_, ?_⟩, rfl⟩
  · exact RoundForm.jointAction_singleton _ _
      (List.pair_mem_product.2 ⟨List.mem_singleton.2 rfl, List.mem_singleton.2 rfl⟩)
  · refine ⟨1 * 1, ?_, by simp⟩
    simp [RoundModel.prod, twoStateModel, FinDist.prod, FinDist.pure, FinDist.bind, FinDist.map]

/-- **The law of a value under a point mass is the point mass at its value**: `v_* δ_a = δ_{v(a)}`.

* `K`: the scalars, which are also the values (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `α`: the outcomes (implicit)
* `a`: the outcome that the point mass charges
* `v`: the value of each outcome

The result is `valueLaw (FinDist.pure a) v = Meas.pure (v a)`. -/
theorem valueLaw_pure {K : Type} [Semiring K] {α : Type} (a : α) (v : α → K) :
    valueLaw (FinDist.pure a : FinDist K α) v = Meas.pure (v a) :=
  FinDist.toFinsupp_pure (v a)

/-! ### The discounted sum (step W7) -/

/-- **The discounted sum of the empty sequence is 0.**

* `K`: the scalars (implicit)
* `[Semiring K]`: the arithmetic of the scalars
* `γ`: the discount factor

The result is `discSum γ [] = 0`. -/
theorem discSum_nil {K : Type} [Semiring K] (γ : K) : discSum γ [] = 0 := rfl

/-- **The discounted sum, one entry at a time**: `∑_u γ^u x_u = x₀ + γ ∑_u γ^u x_{u+1}`.

* `K`: the scalars (implicit)
* `[Semiring K]`: the arithmetic of the scalars
* `γ`: the discount factor
* `x`: the first entry
* `xs`: the later entries

The result is `discSum γ (x :: xs) = x + γ * discSum γ xs`. -/
theorem discSum_cons {K : Type} [Semiring K] (γ x : K) (xs : List K) :
    discSum γ (x :: xs) = x + γ * discSum γ xs := by
  unfold discSum
  rw [List.mapIdx_cons, List.sum_cons, pow_zero, one_mul]
  congr 1
  have : (xs.mapIdx fun i x => γ ^ (i + 1) * x) =
      (xs.mapIdx fun i x => γ ^ i * x).map (γ * ·) := by
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp only [List.getElem_mapIdx, List.getElem_map]
    rw [pow_succ', mul_assoc]
  rw [this, List.sum_map_mul_left]
  simp

/-- **The discounted sum of a sequence of one entry is that entry.**

* `K`: the scalars (implicit)
* `[Semiring K]`: the arithmetic of the scalars
* `γ`: the discount factor
* `x`: the entry

The result is `discSum γ [x] = x`. -/
theorem discSum_singleton {K : Type} [Semiring K] (γ x : K) : discSum γ [x] = x := by
  rw [discSum_cons, discSum_nil, mul_zero, add_zero]

/-- **A further final entry adds its discounted value**: `∑_{u ≤ n} γ^u x_u` with `x_n = y` is
`∑_{u < n} γ^u x_u + γ^n y`, for `n` the length of the sequence before it.

* `K`: the scalars (implicit)
* `[Semiring K]`: the arithmetic of the scalars
* `γ`: the discount factor
* `xs`: the sequence
* `y`: the further final entry

The result is `discSum γ (xs ++ [y]) = discSum γ xs + γ ^ xs.length * y`. -/
theorem discSum_append_singleton {K : Type} [Semiring K] (γ : K) (xs : List K) (y : K) :
    discSum γ (xs ++ [y]) = discSum γ xs + γ ^ xs.length * y := by
  unfold discSum
  rw [List.mapIdx_append, List.sum_append]
  simp

/-- **The discounted sum of entries `≥ 0` with a factor `≥ 0` is `≥ 0`.**

* `K`: the scalars (implicit)
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring
* `γ`: the discount factor (implicit)
* `hγ`: `0 ≤ γ`
* `xs`: the sequence (implicit)
* `hxs`: every entry is `≥ 0`

The result is `0 ≤ discSum γ xs`. -/
theorem discSum_nonneg {K : Type} [Semiring K] [PartialOrder K] [IsOrderedRing K] {γ : K}
    (hγ : 0 ≤ γ) {xs : List K} (hxs : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ discSum γ xs := by
  induction xs with
  | nil => exact le_of_eq (discSum_nil γ).symm
  | cons x xs ih =>
    rw [discSum_cons]
    exact add_nonneg (hxs x (List.mem_cons_self ..))
      (mul_nonneg hγ (ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)))

/-! ### Values at terminal states (step W14, Section 5.1 of the note) -/

/-- **A pair whose first state is terminal is terminal in the product** (the product stops when
one component stops, `RoundModel.prod`).

* `K`: the scalars (implicit)
* `[Mul K]`: the products of weights
* `n`: the number of humans (implicit)
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the states, actions and goal labels of
  the two models (implicit)
* `M₁`, `M₂`: the two models
* `s₁`: the state of the first model (implicit)
* `s₂`: the state of the second model
* `hs₁`: `s₁` is terminal in `M₁`

The result is `(M₁.prod M₂).terminal (s₁, s₂) = true`. -/
theorem RoundModel.prod_terminal_of_left {K : Type} [Mul K] {n : ℕ}
    {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type} (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K)
    (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K) {s₁ : St₁} (s₂ : St₂) (hs₁ : M₁.terminal s₁ = true) :
    (M₁.prod M₂).terminal (s₁, s₂) = true := by
  simp [RoundModel.prod, hs₁]

/-- **The goals of the product that contain a pair number the product of the counts**: a pair
goal `(g₁, g₂)` contains `(s₁, s₂)` exactly if `g₁` contains `s₁` and `g₂` contains `s₂`, so
`k₁ k₂` of the pair goals do (Section 5.1 of the note).

* `K`: the scalars (implicit)
* `[Mul K]`: the products of weights
* `n`: the number of humans (implicit)
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the states, actions and goal labels of
  the two models (implicit)
* `M₁`, `M₂`: the two models
* `h`: the human
* `s₁`, `s₂`: a state of each model

The result is `(M₁.prod M₂).goalCount h (s₁, s₂) = M₁.goalCount h s₁ * M₂.goalCount h s₂`. -/
theorem RoundModel.prod_goalCount {K : Type} [Mul K] {n : ℕ}
    {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type} (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K)
    (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K) (h : Fin n) (s₁ : St₁) (s₂ : St₂) :
    (M₁.prod M₂).goalCount h (s₁, s₂) = M₁.goalCount h s₁ * M₂.goalCount h s₂ := by
  unfold RoundModel.goalCount
  show (((M₁.goals h).product (M₂.goals h)).filter fun g =>
    M₁.target g.1 s₁ && M₂.target g.2 s₂).length = _
  induction M₁.goals h with
  | nil => simp
  | cons a l ih =>
    rw [show (a :: l).product (M₂.goals h) = (M₂.goals h).map (Prod.mk a) ++ l.product (M₂.goals h)
      from rfl, List.filter_append, List.length_append, ih, List.filter_map, List.length_map]
    cases ha : M₁.target a s₁
    · simp [ha, Function.comp_def]
    · simp [ha, Function.comp_def]
      ring

/-- **The sum over the goals of the indicator of the state is the number of goals that contain
it**: `∑_g 1{s ∈ g} = goalCount h s`.

* `K`: the scalars (implicit)
* `[Semiring K]`: the arithmetic of the scalars
* `n`: the number of humans (implicit)
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, the goal labels
  (implicit)
* `M`: the model
* `h`: the human
* `s`: the state

The result is `((M.goals h).map fun g => if M.target g s then 1 else 0).sum = M.goalCount h s`.
-/
theorem RoundModel.sum_ite_target {K : Type} [Semiring K] {n : ℕ} {St Ar Ah Γ : Type}
    (M : RoundModel n St Ar Ah Γ K) (h : Fin n) (s : St) :
    ((M.goals h).map fun g => if M.target g s = true then (1 : K) else 0).sum =
      (M.goalCount h s : K) := by
  unfold RoundModel.goalCount
  induction M.goals h with
  | nil => simp
  | cons a l ih =>
    cases ha : M.target a s <;> simp [ha, ih, add_comm]

/-- **Coverage makes the number of goals that contain a state positive**: in a model of the
Round domain every state lies in a goal of every human ((G1)).

* `K`: the scalars (implicit)
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of the weights
* `n`: the number of humans (implicit)
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, the goal labels
  (implicit)
* `M`: the model (implicit)
* `hM`: `M` lies in the Round domain (`WF`)
* `h`: the human
* `s`: the state

The result is `0 < M.goalCount h s`. -/
theorem RoundModel.goalCount_pos {K : Type} [Semiring K] [PartialOrder K] {n : ℕ}
    {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ K} (hM : M.WF) (h : Fin n) (s : St) :
    0 < M.goalCount h s := by
  obtain ⟨g, hg, hgs⟩ := hM.coverage h s
  exact List.length_pos_of_mem (List.mem_filter.2 ⟨hg, hgs⟩)

/-- **At a terminal state an expectation over the trajectories is the value at `[]`**: the law
of the trajectories is the point mass at `[]` (`RoundModel.trajRestLaw_terminal`), under every
policy and joint law.

* `K`: the scalars (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `n`: the number of humans (implicit)
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, the goal labels
  (implicit)
* `V`: the values of the integrand (implicit)
* `[AddCommMonoid V]`, `[Module K V]`: the values form a module over the scalars
* `M`: the model
* `π`: the robot's policy
* `ν`: the joint law of the humans' joint action at each state
* `s`: the state (implicit)
* `hs`: `s` is terminal
* `f`: the integrand, a function of the list of the later states

The result is `(M.restLaw π ν s).expect f = f []`. -/
theorem RoundModel.expect_restLaw_terminal {K : Type} [Semiring K] {n : ℕ}
    {St Ar Ah Γ V : Type} [AddCommMonoid V] [Module K V]
    (M : RoundModel n St Ar Ah Γ K) (π : St → FinDist K Ar) (ν : St → FinDist K (List Ah))
    {s : St} (hs : M.terminal s = true) (f : List St → V) :
    (M.restLaw π ν s).expect f = f [] := by
  rw [RoundModel.trajRestLaw_terminal hs, FinDist.expect_pure]

/-! ### The aggregate and the plays in `A` and `A × A` -/

/-- **Two two-state models have the same horizon at `s`**: each is one-shot there
(`twoStateModel_oneShotAt`), with the horizon 1.

* `K`: the scalars (implicit)
* `[Zero K]`, `[One K]`: the weights 0 and 1
* `goals₁`, `goals₂`: the goal labels of the human in the two models

The result is `SameHorizon (twoStateModel K goals₁) (twoStateModel K goals₂) s s`. -/
private theorem tforms_sameHorizon {K : Type} [Zero K] [One K]
    (goals₁ goals₂ : List TwoStateGoal) :
    SameHorizon (twoStateModel K goals₁) (twoStateModel K goals₂) .s .s := by
  obtain ⟨T₁, hT₁, e₁⟩ := twoStateModel_oneShotAt (K := K) goals₁
  obtain ⟨T₂, hT₂, e₂⟩ := twoStateModel_oneShotAt (K := K) goals₂
  exact ⟨T₁, T₂, hT₁, hT₂, e₁.trans e₂.symm⟩

section Helpers

/- `K`: the scalars, an ordered field. -/
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **The aggregate is 0 at the four states of `A` and `A × A`** (Section 4.1 of the note): every
state of `A` (`twoStateA`) and of `A × A` lies in the one goal, so by (C3w) the profile of
capabilities is `{1}` at each; by (I1a) the four individual powers are one value, by (P1a) the
four aggregates (the human `0` counted) one value `p`; and (P8a) at `(s, s)`, where both
components have the horizon 1 (`tforms_sameHorizon`), gives `p = p + p`.

* `K`: the scalars (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the object of the goal-attainment capability on the Round domain
* `I`: the object of individual power on the Round domain
* `P`: the object of present aggregate power on the Round domain
* `h3`: (C3w) for `C` on the Round domain
* `h1`: (I1a) for `C` and `I` on the Round domain
* `hP1`: (P1a) for `I` and `P` on the Round domain
* `hP8`: (P8a) for `P` on the Round domain

The result is that `P` with the human `0` counted is 0 at every state of `A` under `unitPolicy`
and at every state of `A × A` under `prodPolicy unitPolicy unitPolicy`. -/
private theorem tforms_pp_zero (C : RoundGACObject K) (I : RoundIPObject K)
    (P : RoundPPObject K) (h3 : AxiomC3w C (roundDomain K)) (h1 : AxiomI1a C I (roundDomain K))
    (hP1 : AxiomP1a I P (roundDomain K)) (hP8 : AxiomP8a P (roundDomain K)) :
    (∀ x, P.val (twoStateA K) unitPolicy [0] x = 0) ∧
    ∀ x, P.val ((twoStateA K).prod (twoStateA K)) (RoundModel.prodPolicy unitPolicy unitPolicy)
      [0] x = 0 := by
  have hA := twoStateA_adm K
  have hAA := twoStateModel_prod_adm (twoStateA_wf K) (twoStateA_wf K)
  have cA : ∀ x, capProfile C (twoStateA K) unitPolicy 0 x = {1} := fun x => by
    show (([C.val (twoStateA K) unitPolicy 0 .both x] : List K) : Multiset K) = _
    rw [(h3 _ _ 0 .both x hA (twoStateModel_mem_goals.2 (List.mem_singleton.2 rfl))).1 rfl]
    rfl
  have cAA : ∀ x, capProfile C ((twoStateA K).prod (twoStateA K))
      (RoundModel.prodPolicy unitPolicy unitPolicy) 0 x = {1} := fun x => by
    show (([C.val ((twoStateA K).prod (twoStateA K)) (RoundModel.prodPolicy unitPolicy unitPolicy)
      0 (.both, .both) x] : List K) : Multiset K) = _
    rw [(h3 _ _ 0 (.both, .both) x hAA (twoStateModel_prod_mem_goals.2 (by decide))).1 rfl]
    rfl
  have iA : ∀ x, I.val (twoStateA K) unitPolicy 0 x = I.val (twoStateA K) unitPolicy 0 .s :=
    fun x => h1 {1} _ _ ⟨1, _, _, _, _, _, _, 0, x, hA, cA x, rfl⟩
      ⟨1, _, _, _, _, _, _, 0, .s, hA, cA .s, rfl⟩
  have iAA : ∀ x, I.val ((twoStateA K).prod (twoStateA K))
      (RoundModel.prodPolicy unitPolicy unitPolicy) 0 x = I.val (twoStateA K) unitPolicy 0 .s :=
    fun x => h1 {1} _ _ ⟨1, _, _, _, _, _, _, 0, x, hAA, cAA x, rfl⟩
      ⟨1, _, _, _, _, _, _, 0, .s, hA, cA .s, rfl⟩
  have pA : ∀ x, P.val (twoStateA K) unitPolicy [0] x = P.val (twoStateA K) unitPolicy [0] .s :=
    fun x => hP1 {I.val (twoStateA K) unitPolicy 0 .s} _ _
      ⟨1, _, _, _, _, _, _, [0], x, hA, List.nodup_singleton _, List.cons_ne_nil _ _,
        by show (([I.val _ _ 0 x] : List K) : Multiset K) = _; rw [iA x]; rfl, rfl⟩
      ⟨1, _, _, _, _, _, _, [0], .s, hA, List.nodup_singleton _, List.cons_ne_nil _ _, rfl, rfl⟩
  have pAA : ∀ x, P.val ((twoStateA K).prod (twoStateA K))
      (RoundModel.prodPolicy unitPolicy unitPolicy) [0] x =
      P.val (twoStateA K) unitPolicy [0] .s :=
    fun x => hP1 {I.val (twoStateA K) unitPolicy 0 .s} _ _
      ⟨1, _, _, _, _, _, _, [0], x, hAA, List.nodup_singleton _, List.cons_ne_nil _ _,
        by show (([I.val _ _ 0 x] : List K) : Multiset K) = _; rw [iAA x]; rfl, rfl⟩
      ⟨1, _, _, _, _, _, _, [0], .s, hA, List.nodup_singleton _, List.cons_ne_nil _ _, rfl, rfl⟩
  have hsum := hP8 _ _ _ _ _ _ hA hA hAA.1 (tforms_sameHorizon _ _)
  rw [pAA] at hsum
  have hp : P.val (twoStateA K) unitPolicy [0] .s = 0 := by linarith
  exact ⟨fun x => (pA x).trans hp, fun x => (pAA x).trans hp⟩

/-- **Both plays of `A` and `A × A` realise the sequence `(0, 0)`** (Section 4.1 of the note):
the plays `s, [t]` of `A` and `(s, s), [(t, t)]` of `A × A` (`twoStateModel_isPlay`,
`twoStateModel_prod_isPlay`), with the human `0` counted, have the values `(0, 0)` of `P`
(`tforms_pp_zero`), so each realises `(0, 0)` with its value of `T` (`TPAt`).

* `K`: the scalars (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the object of the goal-attainment capability on the Round domain
* `I`: the object of individual power on the Round domain
* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `h3`: (C3w) for `C` on the Round domain
* `h1`: (I1a) for `C` and `I` on the Round domain
* `hP1`: (P1a) for `I` and `P` on the Round domain
* `hP8`: (P8a) for `P` on the Round domain

The result is `TPAt P T (roundDomain K) [0, 0] v` for `v` the value of `T` on the play of `A`,
and the same for `A × A`. -/
private theorem tforms_tpAt_zero (C : RoundGACObject K) (I : RoundIPObject K)
    (P : RoundPPObject K) (T : RoundTPObject K) (h3 : AxiomC3w C (roundDomain K))
    (h1 : AxiomI1a C I (roundDomain K)) (hP1 : AxiomP1a I P (roundDomain K))
    (hP8 : AxiomP8a P (roundDomain K)) :
    TPAt P T (roundDomain K) [0, 0] (T.val (twoStateA K) unitPolicy [0] .s [.t]) ∧
    TPAt P T (roundDomain K) [0, 0] (T.val ((twoStateA K).prod (twoStateA K))
      (RoundModel.prodPolicy unitPolicy unitPolicy) [0] (.s, .s) [(.t, .t)]) := by
  obtain ⟨eA, eAA⟩ := tforms_pp_zero C I P h3 h1 hP1 hP8
  refine ⟨⟨1, _, _, _, _, _, _, [0], .s, [.t], twoStateA_adm K, List.nodup_singleton _,
    List.cons_ne_nil _ _, twoStateModel_isPlay _, ?_, rfl⟩,
    ⟨1, _, _, _, _, _, _, [0], (.s, .s), [(.t, .t)],
      twoStateModel_prod_adm (twoStateA_wf K) (twoStateA_wf K), List.nodup_singleton _,
      List.cons_ne_nil _ _, twoStateModel_prod_isPlay _ _, ?_, rfl⟩⟩
  · show [P.val (twoStateA K) unitPolicy [0] TwoStateSt.s,
      P.val (twoStateA K) unitPolicy [0] TwoStateSt.t] = _
    rw [eA, eA]
  · show [P.val ((twoStateA K).prod (twoStateA K)) (RoundModel.prodPolicy unitPolicy unitPolicy)
      [0] (TwoStateSt.s, TwoStateSt.s), P.val ((twoStateA K).prod (twoStateA K))
      (RoundModel.prodPolicy unitPolicy unitPolicy) [0] (TwoStateSt.t, TwoStateSt.t)] = _
    rw [eAA, eAA]

end Helpers

/-- **The sum of a law of values under a point mass**: `∑_y δ_x(y) f(y) = f(x)`, the
expectation that the forms of Proposition 6 read.

* `x`: the point
* `f`: the function of the values

The result is `(Meas.pure x).sum (fun y w => w * f y) = f x`. -/
private theorem tforms_sum_pure (x : ℝ) (f : ℝ → ℝ) :
    (Meas.pure x : Meas ℝ ℝ).sum (fun y w => w * f y) = f x := by
  simp [Meas.pure, Finsupp.sum_single_index]

/-- **The mean of a point mass is its point**: `∑_y δ_x(y) y = x`, the expectation of the first
form of Proposition 6.

* `x`: the point

The result is `(Meas.pure x).sum (fun y w => w * y) = x`. -/
private theorem tforms_sum_pure_id (x : ℝ) :
    (Meas.pure x : Meas ℝ ℝ).sum (fun y w => w * y) = x := by
  simp [Meas.pure, Finsupp.sum_single_index]

/-- **`ld (1 + γ) > 0` for `γ > 0`**, the value `±λ ld(1 + γ_r)` of the second and third forms
of Proposition 5 at the sequence `(0, 0)` up to the factor `λ`.

* `γ`: the discount factor
* `hγ`: `0 < γ`

The result is `0 < Real.logb 2 (1 + γ)`. -/
private theorem tforms_logb_pos {γ : ℝ} (hγ : 0 < γ) : 0 < Real.logb 2 (1 + γ) :=
  Real.logb_pos (by norm_num) (by linarith)

/-- **The sequence `(0, 0)` under the sum of the second and third forms**:
`∑_u γ^u 2^(−η · 0) = 1 + γ`.

* `γ`: the discount factor
* `η`: the weight of `P` in the exponent

The result is `discSum γ ([0, 0].map fun x => 2 ^ (-(η * x))) = 1 + γ`. -/
private theorem tforms_discSum_zero (γ η : ℝ) :
    discSum γ (([0, 0] : List ℝ).map fun x => (2 : ℝ) ^ (-(η * x))) = 1 + γ := by
  simp [discSum_cons, discSum_nil]

/-! ### (T8), (L5), (T4) and (T7) against the forms of Proposition 5 -/

/-- **(T8a) excludes the second and the third form of Proposition 5** [proved].  In the model
`A` (`s → t`, one goal `{s, t}`) and in `A × A` every state has the capability profile `(1)` by
(C3w), so by (I1a) and (P1a) the same `P`, which (P8a) makes `0`.  Both plays have the sequence
`(0, 0)`, and (T8a) gives `Φ(0, 0) = 2 Φ(0, 0)`, so `Φ(0, 0) = 0`; the second and third forms
give `± λ ld(1 + γ_r) ≠ 0`.

* `C`: the object of the goal-attainment capability on the Round domain
* `I`: the object of individual power on the Round domain
* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain; the unnamed hypotheses
  after it are (C3w), (I1a), (P1a), (P8a) and (T8a), on the Round domain over ℝ

The result is that `T` has neither the second nor the third form of Proposition 5 against `P`
(`TPSecondForm`, `TPThirdForm`). -/
theorem FindingT8aForms :
    ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (P : RoundPPObject ℝ) (T : RoundTPObject ℝ),
      AxiomC3w C (roundDomain ℝ) → AxiomI1a C I (roundDomain ℝ) →
      AxiomP1a I P (roundDomain ℝ) → AxiomP8a P (roundDomain ℝ) → AxiomT8a T (roundDomain ℝ) →
      ¬ TPSecondForm P T (roundDomain ℝ) ∧ ¬ TPThirdForm P T (roundDomain ℝ) := by
  intro C I P T h3 h1 hP1 hP8 hT8
  obtain ⟨tA, tAA⟩ := tforms_tpAt_zero C I P T h3 h1 hP1 hP8
  have hsum := hT8 _ _ _ _ _ _ _ _ (twoStateA_adm ℝ) (twoStateA_adm ℝ)
    (RoundModel.prod_wf _ _ (twoStateA_wf ℝ) (twoStateA_wf ℝ)) (twoStateModel_oneShotAt _)
    (twoStateModel_oneShotAt _) (twoStateModel_isPlay _) (twoStateModel_isPlay _)
  have hz : [(TwoStateSt.t, TwoStateSt.t)] = [TwoStateSt.t].zip [TwoStateSt.t] := rfl
  constructor
  · rintro ⟨lam, γ, η, hl, hγ, -, -, hΦ⟩
    have e1 := hΦ _ _ tA
    have e2 := hΦ _ _ tAA
    simp only [tforms_discSum_zero] at e1 e2
    rw [← hz, e2, e1] at hsum
    nlinarith [tforms_logb_pos hγ]
  · rintro ⟨lam, γ, η, hl, hγ, -, -, hΦ⟩
    have e1 := hΦ _ _ tA
    have e2 := hΦ _ _ tAA
    simp only [tforms_discSum_zero] at e1 e2
    rw [← hz, e2, e1] at hsum
    nlinarith [tforms_logb_pos hγ]

/-- **(L5a), with any form of Proposition 6, excludes the second and the third form of
Proposition 5** [proved].  In `A` and `A × A` the law of `T` is the point mass at the same
value `τ` (as in `FindingT8aForms`), so `L(A × A) = L(A)`, and (L5a) gives `L(A) = 0`; each form
of Proposition 6 then gives `τ = 0`, which the second and third forms of Proposition 5
exclude.

* `C`: the object of the goal-attainment capability on the Round domain
* `I`: the object of individual power on the Round domain
* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `L`: the object of long-term aggregate power on the Round domain; the unnamed hypotheses
  after it are (C3w), (I1a), (P1a), (P8a), (L5a) and one of the three forms of Proposition 6
  for `L` against `T` (`LPFirstForm`, `LPSecondForm`, `LPThirdForm`), on the Round domain over ℝ

The result is that `T` has neither the second nor the third form of Proposition 5. -/
theorem FindingL5aForms :
    ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (P : RoundPPObject ℝ) (T : RoundTPObject ℝ)
      (L : RoundLPObject ℝ),
      AxiomC3w C (roundDomain ℝ) → AxiomI1a C I (roundDomain ℝ) →
      AxiomP1a I P (roundDomain ℝ) → AxiomP8a P (roundDomain ℝ) → AxiomL5a L (roundDomain ℝ) →
      (LPFirstForm T L (roundDomain ℝ) ∨ LPSecondForm T L (roundDomain ℝ) ∨
        LPThirdForm T L (roundDomain ℝ)) →
      ¬ TPSecondForm P T (roundDomain ℝ) ∧ ¬ TPThirdForm P T (roundDomain ℝ) := by
  intro C I P T L h3 h1 hP1 hP8 hL5 hLf
  obtain ⟨tA, tAA⟩ := tforms_tpAt_zero C I P T h3 h1 hP1 hP8
  have hA := twoStateA_adm ℝ
  have hAA := twoStateModel_prod_adm (twoStateA_wf ℝ) (twoStateA_wf ℝ)
  have hL := hL5 _ _ _ _ _ _ hA hA hAA.1 (twoStateModel_oneShotAt _) (twoStateModel_oneShotAt _)
  -- the common value `τ` of `T` at both plays is 0, by (L5a) and the form of Proposition 6
  have key : ∀ τ : ℝ, T.val (twoStateA ℝ) unitPolicy [0] .s [.t] = τ →
      T.val ((twoStateA ℝ).prod (twoStateA ℝ)) (RoundModel.prodPolicy unitPolicy unitPolicy) [0]
        (.s, .s) [(.t, .t)] = τ → τ = 0 := by
    intro τ eA eAA
    have lA : LPAt T L (roundDomain ℝ) (Meas.pure τ)
        (L.val (twoStateA ℝ) unitPolicy [0] .s) :=
      ⟨1, _, _, _, _, _, _, [0], .s, hA, List.nodup_singleton _, List.cons_ne_nil _ _,
        by rw [twoStateModel_restLaw_joint, valueLaw_pure, eA], rfl⟩
    have lAA : LPAt T L (roundDomain ℝ) (Meas.pure τ)
        (L.val ((twoStateA ℝ).prod (twoStateA ℝ)) (RoundModel.prodPolicy unitPolicy unitPolicy)
          [0] (.s, .s)) :=
      ⟨1, _, _, _, _, _, _, [0], (.s, .s), hAA, List.nodup_singleton _, List.cons_ne_nil _ _,
        by rw [twoStateModel_prod_restLaw_joint, valueLaw_pure, eAA], rfl⟩
    rcases hLf with ⟨lam, hl, hΨ⟩ | ⟨lam, ρ, hl, hρ, hΨ⟩ | ⟨lam, ρ, hl, hρ, hΨ⟩
    · rw [hΨ _ _ lA, hΨ _ _ lAA] at hL
      beta_reduce at hL
      rw [tforms_sum_pure_id] at hL
      have : lam * τ = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hl
    · rw [hΨ _ _ lA, hΨ _ _ lAA] at hL
      beta_reduce at hL
      rw [tforms_sum_pure τ fun y => (2 : ℝ) ^ (-(ρ * y)),
        Real.logb_rpow (by norm_num) (by norm_num)] at hL
      have : lam * (ρ * τ) = 0 := by linarith
      exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hl)).resolve_left hρ.ne
    · rw [hΨ _ _ lA, hΨ _ _ lAA] at hL
      beta_reduce at hL
      rw [tforms_sum_pure τ fun y => (2 : ℝ) ^ (-(ρ * y)),
        Real.logb_rpow (by norm_num) (by norm_num)] at hL
      have : lam * (ρ * τ) = 0 := by linarith
      exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hl)).resolve_left hρ.ne'
  constructor
  · rintro ⟨lam, γ, η, hl, hγ, -, -, hΦ⟩
    have e1 := hΦ _ _ tA
    have e2 := hΦ _ _ tAA
    simp only [tforms_discSum_zero] at e1 e2
    have := key _ e1 e2
    nlinarith [tforms_logb_pos hγ]
  · rintro ⟨lam, γ, η, hl, hγ, -, -, hΦ⟩
    have e1 := hΦ _ _ tA
    have e2 := hΦ _ _ tAA
    simp only [tforms_discSum_zero] at e1 e2
    have := key _ e1 e2
    nlinarith [tforms_logb_pos hγ]

/-- **(T4a) excludes the first and the second form of Proposition 5** where some realised
sequence has realised extensions by arbitrarily large final values [proved]: the first form
changes by `λ γ_r^n y`, the second by at least `λ ld(1 + γ_r^n 2^(−η y) / S)`, both without
bound in `y`.

* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain; the unnamed hypotheses
  after it are: some realised sequence `xs` (`TPAt`) has realised extensions `xs ++ [y]` with `y`
  above every bound, and (T4a), on the Round domain over ℝ

The result is that `T` has neither the first nor the second form of Proposition 5. -/
theorem FindingT4aForms :
    ∀ (P : RoundPPObject ℝ) (T : RoundTPObject ℝ),
      (∃ (xs : List ℝ) (v : ℝ), TPAt P T (roundDomain ℝ) xs v ∧
        ∀ B : ℝ, ∃ y v' : ℝ, B < y ∧ TPAt P T (roundDomain ℝ) (xs ++ [y]) v') →
      AxiomT4a P T (roundDomain ℝ) →
      ¬ TPFirstForm P T (roundDomain ℝ) ∧ ¬ TPSecondForm P T (roundDomain ℝ) := by
  intro P T ⟨xs, v, hxs, hext⟩ hT4
  obtain ⟨B, hB⟩ := hT4 xs v hxs 1 one_pos
  constructor
  · -- the first form changes by `λ γ^n y`
    rintro ⟨lam, γ, hl, hγ, -, hΦ⟩
    have hc : 0 < lam * γ ^ xs.length := mul_pos hl (pow_pos hγ _)
    obtain ⟨y, v', hy, hv'⟩ := hext (max B (1 / (lam * γ ^ xs.length)))
    have h1 := hB y v' hv' (lt_of_le_of_lt (le_max_left _ _) hy)
    rw [hΦ _ _ hv', hΦ _ _ hxs] at h1
    beta_reduce at h1
    rw [discSum_append_singleton] at h1
    have hy' : 1 / (lam * γ ^ xs.length) < y := lt_of_le_of_lt (le_max_right _ _) hy
    rw [div_lt_iff₀ hc] at hy'
    have : lam * (discSum γ xs + γ ^ xs.length * y) - lam * discSum γ xs =
        lam * γ ^ xs.length * y := by ring
    rw [this, abs_of_pos (by linarith)] at h1
    linarith
  · -- the second form changes by at least `λ (ld(γ^n 2^(−η y)) − ld S)`
    rintro ⟨lam, γ, η, hl, hγ, -, hη, hΦ⟩
    set S := discSum γ (xs.map fun x => (2 : ℝ) ^ (-(η * x)))
    have hS : 0 ≤ S := discSum_nonneg hγ.le fun x hx => by
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
      exact (Real.rpow_pos_of_pos two_pos _).le
    set n := xs.length
    set c := (1 / lam + Real.logb 2 S - n * Real.logb 2 γ) / (-η)
    obtain ⟨y, v', hy, hv'⟩ := hext (max B c)
    have h1 := hB y v' hv' (lt_of_le_of_lt (le_max_left _ _) hy)
    have hyc : c < y := lt_of_le_of_lt (le_max_right _ _) hy
    rw [div_lt_iff₀ (by linarith)] at hyc
    rw [hΦ _ _ hv', hΦ _ _ hxs] at h1
    beta_reduce at h1
    rw [List.map_append, List.map_singleton, discSum_append_singleton, List.length_map] at h1
    change |lam * Real.logb 2 (S + γ ^ n * (2 : ℝ) ^ (-(η * y))) - lam * Real.logb 2 S| < 1 at h1
    have ha : 0 < γ ^ n * (2 : ℝ) ^ (-(η * y)) :=
      mul_pos (pow_pos hγ _) (Real.rpow_pos_of_pos two_pos _)
    have hla : Real.logb 2 (γ ^ n * (2 : ℝ) ^ (-(η * y))) = n * Real.logb 2 γ + -(η * y) := by
      rw [Real.logb_mul (pow_pos hγ _).ne' (Real.rpow_pos_of_pos two_pos _).ne', Real.logb_pow,
        Real.logb_rpow (by norm_num) (by norm_num)]
    have hle : Real.logb 2 (γ ^ n * (2 : ℝ) ^ (-(η * y))) ≤
        Real.logb 2 (S + γ ^ n * (2 : ℝ) ^ (-(η * y))) :=
      Real.logb_le_logb_of_le (by norm_num) ha (by linarith)
    have hlt : 1 < lam * Real.logb 2 (S + γ ^ n * (2 : ℝ) ^ (-(η * y))) -
        lam * Real.logb 2 S := by
      have h2 : 1 / lam < Real.logb 2 (S + γ ^ n * (2 : ℝ) ^ (-(η * y))) - Real.logb 2 S := by
        linarith
      rw [div_lt_iff₀ hl] at h2
      linarith
    have := le_abs_self (lam * Real.logb 2 (S + γ ^ n * (2 : ℝ) ^ (-(η * y))) -
      lam * Real.logb 2 S)
    linarith

/-- **(T4a) and (T8a) together allow no form of Proposition 5** under the hypotheses of
`FindingT8aForms` and `FindingT4aForms` [proved: the conjunction of the two].

* `C`: the object of the goal-attainment capability on the Round domain
* `I`: the object of individual power on the Round domain
* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain; the unnamed hypotheses
  after it are those of `FindingT8aForms` and of `FindingT4aForms`, on the Round domain over ℝ

The result is that `T` has none of the three forms of Proposition 5. -/
theorem FindingT4aT8aNoForm :
    ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (P : RoundPPObject ℝ) (T : RoundTPObject ℝ),
      AxiomC3w C (roundDomain ℝ) → AxiomI1a C I (roundDomain ℝ) →
      AxiomP1a I P (roundDomain ℝ) → AxiomP8a P (roundDomain ℝ) → AxiomT8a T (roundDomain ℝ) →
      (∃ (xs : List ℝ) (v : ℝ), TPAt P T (roundDomain ℝ) xs v ∧
        ∀ B : ℝ, ∃ y v' : ℝ, B < y ∧ TPAt P T (roundDomain ℝ) (xs ++ [y]) v') →
      AxiomT4a P T (roundDomain ℝ) →
      ¬ TPFirstForm P T (roundDomain ℝ) ∧ ¬ TPSecondForm P T (roundDomain ℝ) ∧
        ¬ TPThirdForm P T (roundDomain ℝ) := by
  intro C I P T h3 h1 hP1 hP8 hT8 hext hT4
  exact ⟨(FindingT4aForms P T hext hT4).1, (FindingT8aForms C I P T h3 h1 hP1 hP8 hT8).1,
    (FindingT8aForms C I P T h3 h1 hP1 hP8 hT8).2⟩

/-- **(T7a), read across lengths, excludes the first form of Proposition 5** [proved].  With
`c > 0`, the first form puts `(c)` below `(c, c)`; shifted by `δ = −c` both become sequences of
zeros with the value `0`.  The second and third forms satisfy (T7a); every form satisfies
(T7d) (`TPForm_axiomT7d`).

* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `c`: the positive value of `P` in the test sequences; the unnamed hypotheses after it are
  `0 < c`, that the sequences `(c)`, `(c, c)`, `(0)` and `(0, 0)` of values of `P` are realised
  (`TPAt`), and that `T` has the first form of Proposition 5, on the Round domain over ℝ

The result is that `T` fails (T7a). -/
theorem FindingT7aExcludesFirst :
    ∀ (P : RoundPPObject ℝ) (T : RoundTPObject ℝ) (c : ℝ), 0 < c →
      (∃ v, TPAt P T (roundDomain ℝ) [c] v) → (∃ v, TPAt P T (roundDomain ℝ) [c, c] v) →
      (∃ v, TPAt P T (roundDomain ℝ) [0] v) → (∃ v, TPAt P T (roundDomain ℝ) [0, 0] v) →
      TPFirstForm P T (roundDomain ℝ) → ¬ AxiomT7a P T (roundDomain ℝ) := by
  rintro P T c hc ⟨v₁, h₁⟩ ⟨v₂, h₂⟩ ⟨v₃, h₃⟩ ⟨v₄, h₄⟩ ⟨lam, γ, hl, hγ, -, hΦ⟩ hT7
  have e₁ := hΦ _ _ h₁
  have e₂ := hΦ _ _ h₂
  have e₃ := hΦ _ _ h₃
  have e₄ := hΦ _ _ h₄
  simp only [discSum_cons, discSum_nil] at e₁ e₂ e₃ e₄
  have := hT7 [c] [c, c] (-c) v₁ v₂ v₃ v₄ (by linarith) h₁ h₂ (by simpa using h₃)
    (by simpa using h₄) (by rw [e₁, e₂]; nlinarith [mul_pos hl (mul_pos hγ hc)])
  rw [e₃, e₄] at this
  simp at this

/-- **A common shift of a sequence raises its discounted sum by the shift times the discounts**: adding `c` to every entry adds `c` times `∑ γ^u`, which depends only on the length.

* `γ`: the discount factor
* `c`: the shift
* `xs`: the sequence

The result is the equation. -/
theorem discSum_map_add (γ c : ℝ) (xs : List ℝ) :
    discSum γ (xs.map fun x => x + c) =
      discSum γ xs + c * discSum γ (List.replicate xs.length 1) := by
  induction xs with
  | nil => simp [discSum_nil]
  | cons x xs ih =>
    rw [List.map_cons, discSum_cons, discSum_cons, ih, List.length_cons, List.replicate_succ,
      discSum_cons]
    ring

/-- **A common factor of a sequence comes out of its discounted sum**.

* `γ`: the discount factor
* `c`: the factor
* `xs`: the sequence

The result is the equation. -/
theorem discSum_map_mul (γ c : ℝ) (xs : List ℝ) :
    discSum γ (xs.map fun x => c * x) = c * discSum γ xs := by
  induction xs with
  | nil => simp [discSum_nil]
  | cons x xs ih =>
    rw [List.map_cons, discSum_cons, discSum_cons, ih]
    ring

/-- **The discounted sum of a nonempty sequence of positive numbers is positive**.

* `γ`, `hγ`: the discount factor, positive
* `xs`, `hne`: the sequence, nonempty
* `f`, `hf`: the numbers; every entry of `xs` is positive

The result is an inequality. -/
theorem discSum_map_pos {γ : ℝ} (hγ : 0 < γ) {xs : List ℝ} (hne : xs ≠ [])
    {f : ℝ → ℝ} (hf : ∀ x ∈ xs, 0 < f x) : 0 < discSum γ (xs.map f) := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [List.map_cons, discSum_cons]
  refine add_pos_of_pos_of_nonneg (hf x List.mem_cons_self) (mul_nonneg hγ.le ?_)
  refine discSum_nonneg hγ.le fun y hy => ?_
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
  exact (hf z (List.mem_cons_of_mem _ hz)).le

private theorem sumForm_axiomT7d {P : RoundPPObject ℝ} {T : RoundTPObject ℝ}
    {𝒟 : RoundDomain ℝ} {lam γ : ℝ} (hl : 0 < lam)
    (hseq : TPOfSeq P T 𝒟 fun xs => lam * discSum γ xs) : AxiomT7d P T 𝒟 := by
  intro xs ys δ a b a' b' hδ hlen hxa hyb hxa' hyb' hab
  have e1 : a = lam * discSum γ xs := by simpa using hseq xs a hxa
  have e2 : b = lam * discSum γ ys := by simpa using hseq ys b hyb
  have e3 : a' = lam * discSum γ (xs.map fun x => x + δ) := by
    simpa using hseq (xs.map fun x => x + δ) a' hxa'
  have e4 : b' = lam * discSum γ (ys.map fun y => y + δ) := by
    simpa using hseq (ys.map fun y => y + δ) b' hyb'
  have hX : discSum γ xs < discSum γ ys := by
    rw [e1, e2] at hab
    exact (mul_lt_mul_iff_of_pos_left hl).1 hab
  rw [e3, e4, discSum_map_add, discSum_map_add, hlen]
  exact mul_lt_mul_of_pos_left (by linarith) hl

private theorem logForm_axiomT7d {P : RoundPPObject ℝ} {T : RoundTPObject ℝ}
    {𝒟 : RoundDomain ℝ} {lam γ η : ℝ} (hγ : 0 < γ)
    (hseq : TPOfSeq P T 𝒟 fun xs =>
      lam * Real.logb 2 (discSum γ (xs.map fun x => (2 : ℝ) ^ (-(η * x))))) :
    AxiomT7d P T 𝒟 := by
  intro xs ys δ a b a' b' hδ hlen hxa hyb hxa' hyb' hab
  have hne_xs : xs ≠ [] := by
    intro hnil
    have hnil' : ys = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen, hnil]; rfl)
    subst hnil; subst hnil'
    have e1 := hseq [] a hxa
    have e2 := hseq [] b hyb
    simp [discSum_nil] at e1 e2
    linarith
  have hne_ys : ys ≠ [] := by
    intro hnil
    have hnil' : xs = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, hnil]; rfl)
    exact hne_xs hnil'
  have hpos_x : 0 < discSum γ (xs.map fun x => (2 : ℝ) ^ (-(η * x))) :=
    discSum_map_pos hγ hne_xs fun x _ => Real.rpow_pos_of_pos two_pos _
  have hpos_y : 0 < discSum γ (ys.map fun y => (2 : ℝ) ^ (-(η * y))) :=
    discSum_map_pos hγ hne_ys fun y _ => Real.rpow_pos_of_pos two_pos _
  have hshift : ∀ ws : List ℝ,
      discSum γ ((ws.map fun x => x + δ).map fun x => (2 : ℝ) ^ (-(η * x))) =
        (2 : ℝ) ^ (-(η * δ)) *
          discSum γ (ws.map fun x => (2 : ℝ) ^ (-(η * x))) := by
    intro ws
    have emap : ((ws.map fun x => x + δ).map fun x => (2 : ℝ) ^ (-(η * x))) =
        (ws.map fun x => (2 : ℝ) ^ (-(η * x))).map ((2 : ℝ) ^ (-(η * δ)) * ·) := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun x _ => ?_
      simp only [Function.comp]
      rw [show -(η * (x + δ)) = -(η * x) + -(η * δ) by ring]
      rw [Real.rpow_add two_pos, mul_comm]
    rw [emap, discSum_map_mul]
  have hcpos : (0 : ℝ) < (2 : ℝ) ^ (-(η * δ)) := Real.rpow_pos_of_pos two_pos _
  have e1 : a = lam * Real.logb 2 (discSum γ (xs.map fun x => (2 : ℝ) ^ (-(η * x)))) := by
    simpa using hseq xs a hxa
  have e2 : b = lam * Real.logb 2 (discSum γ (ys.map fun y => (2 : ℝ) ^ (-(η * y)))) := by
    simpa using hseq ys b hyb
  have e3 : a' = lam * Real.logb 2
      (discSum γ ((xs.map fun x => x + δ).map fun x => (2 : ℝ) ^ (-(η * x)))) := by
    simpa using hseq (xs.map fun x => x + δ) a' hxa'
  have e4 : b' = lam * Real.logb 2
      (discSum γ ((ys.map fun y => y + δ).map fun y => (2 : ℝ) ^ (-(η * y)))) := by
    simpa using hseq (ys.map fun y => y + δ) b' hyb'
  rw [e1, e2] at hab
  rw [e3, e4, hshift xs, hshift ys, Real.logb_mul hcpos.ne' hpos_x.ne',
    Real.logb_mul hcpos.ne' hpos_y.ne']
  have h1 : lam * (Real.logb 2 ((2 : ℝ) ^ (-(η * δ))) +
        Real.logb 2 (discSum γ (xs.map fun x => (2 : ℝ) ^ (-(η * x))))) =
      lam * Real.logb 2 (discSum γ (xs.map fun x => (2 : ℝ) ^ (-(η * x)))) +
        lam * Real.logb 2 ((2 : ℝ) ^ (-(η * δ))) := by ring
  have h2 : lam * (Real.logb 2 ((2 : ℝ) ^ (-(η * δ))) +
        Real.logb 2 (discSum γ (ys.map fun y => (2 : ℝ) ^ (-(η * y))))) =
      lam * Real.logb 2 (discSum γ (ys.map fun y => (2 : ℝ) ^ (-(η * y)))) +
        lam * Real.logb 2 ((2 : ℝ) ^ (-(η * δ))) := by ring
  rw [h1, h2]
  linarith [hab]

/-- **The first form of Proposition 5 satisfies (T7d)**: a common shift of equal-length sequences adds the same number to both values.

* `P`, `T`, `𝒟`: the present aggregate power, the trajectory-specific power and the domain
* `h`: `T` has the first form of Proposition 5

The result is `AxiomT7d P T 𝒟`. -/
theorem TPFirstForm.axiomT7d {P : RoundPPObject ℝ} {T : RoundTPObject ℝ}
    {𝒟 : RoundDomain ℝ} (h : TPFirstForm P T 𝒟) : AxiomT7d P T 𝒟 := by
  obtain ⟨lam, γ, hl, -, -, hseq⟩ := h
  exact sumForm_axiomT7d hl hseq

/-- **The second form of Proposition 5 satisfies (T7d)**: a common shift multiplies the discounted sum by a positive factor and adds the same number to both logarithms. -/
theorem TPSecondForm.axiomT7d {P : RoundPPObject ℝ} {T : RoundTPObject ℝ}
    {𝒟 : RoundDomain ℝ} (h : TPSecondForm P T 𝒟) : AxiomT7d P T 𝒟 := by
  obtain ⟨lam, γ, η, hl, hγ, -, hη, hseq⟩ := h
  exact logForm_axiomT7d hγ hseq

/-- **The third form of Proposition 5 satisfies (T7d)**, the same way as the second. -/
theorem TPThirdForm.axiomT7d {P : RoundPPObject ℝ} {T : RoundTPObject ℝ}
    {𝒟 : RoundDomain ℝ} (h : TPThirdForm P T 𝒟) : AxiomT7d P T 𝒟 := by
  obtain ⟨lam, γ, η, hl, hγ, -, hη, hseq⟩ := h
  have hseq' : TPOfSeq P T 𝒟 fun xs =>
      (-lam) * Real.logb 2 (discSum γ (xs.map fun x => (2 : ℝ) ^ (-(η * x)))) := by
    intro xs v hv
    have := hseq xs v hv
    simpa [neg_mul] using this
  exact logForm_axiomT7d hγ hseq'

/-- **Every form of Proposition 5 satisfies (T7d)**.

* `P`, `T`, `𝒟`: the present aggregate power, the trajectory-specific power and the domain
* `h`: `T` has one of the three forms

The result is `AxiomT7d P T 𝒟`. -/
theorem TPForm_axiomT7d {P : RoundPPObject ℝ} {T : RoundTPObject ℝ}
    {𝒟 : RoundDomain ℝ}
    (h : TPFirstForm P T 𝒟 ∨ TPSecondForm P T 𝒟 ∨ TPThirdForm P T 𝒟) : AxiomT7d P T 𝒟 := by
  rcases h with h | h | h
  · exact h.axiomT7d
  · exact h.axiomT7d
  · exact h.axiomT7d

end SafeAgents

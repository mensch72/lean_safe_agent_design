import SafeAgents.Power.Axioms.CountGraph

/-!
# B4 on a graph domain: the goals as states break REC

Step J8 of `notes/phase-a-g-semimarkov.md`, Section 6: the counter-example of B4 of the note's
Section 5.1 on the domain 𝒟₁ of acyclic graphs (`singletonDagDomain`).

* **Chain models** (`FinChain`, `FinChain.chainModel`): one human and one robot without choice,
  a fixed law of the successors at each state, the singletons of all states as goals; they lie
  in 𝒟₁ (`chainModel_singletonDag`), and the aim probability is the law of the successors
  (`chainModel_aimProb`).
* **The count of the goals as states** (`stateGoalCount a ζ`): `∑_g C(s, g)^ζ` with
  `C(s, g)` the probability of reaching the goal's state, discounted by `a` per step
  (`goalVal`); the paths that end in one state merge into one goal.
* **The counter-example** (`diamondChain`, `forkChain`): a chance event at `0` with the branches
  `1`, `2` of probability `½`, then one step; in the diamond both branches go to `3` (case B of
  the note), in the fork to `3` and `4` (case A). The pairs `(½, 1 + a^ζ)` at `0` agree, the
  counts are `1 + 2 (a/2)^ζ + (a²)^ζ` and `1 + 2 (a/2)^ζ + 2 (a²/2)^ζ`. So
  `StateGoalCountFailsREC` (`stateGoalCountFailsREC`): if `stateGoalCount a ζ` meets (CN1) on 𝒟₁
  then `ζ = 1`. The count of the unfolding, N2 summed over the paths (`n2Count`), meets (CN1)
  on 𝒟₁ (`n2Count_axioms`).

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-- **A finite chain of chance events**: finitely many states, at each state a fixed law of the
successors (a probability where there is a successor), and a rank that every step lowers.

* `St`: the states

The result is a structure. -/
structure FinChain (St : Type) where
  /-- all states, each once -/
  all : List St
  /-- no state is listed twice -/
  all_nodup : all.Nodup
  /-- every state is listed -/
  mem_all : ∀ s, s ∈ all
  /-- the law of the successors -/
  next : St → FinDist ℝ St
  /-- a rank that every step lowers -/
  rank : St → ℕ
  /-- the law is a probability where it lists a successor -/
  next_prob : ∀ x, (next x).entries ≠ [] → (next x).IsProb
  /-- every step lowers the rank -/
  rank_lt : ∀ u v, (next u).Charges v → rank v < rank u

namespace FinChain

variable {St : Type} [DecidableEq St]

/-- **The chain model** of `C`: one human and the robot, each with the one action `()`; a state
without listed successors is terminal; the step follows `C.next`; the goals are the singletons
of all states; the weight is the counting measure.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `C`: the chain

The result is a model of the Round domain over ℝ with one human. -/
noncomputable def chainModel (C : FinChain St) : RoundModel 1 St Unit Unit St ℝ where
  terminal x := (C.next x).entries.isEmpty
  robotMenu _ := [()]
  humanMenu _ _ := [()]
  trans x _ _ := C.next x
  rank := C.rank
  goals _ := C.all
  target g x := decide (x = g)
  cond _ _ _ := FinDist.pure [()]
  joint _ := FinDist.pure [()]
  weight := countingWeight C.all

variable {C : FinChain St}

/-- the law `()` of the humans is a joint law of a chain model.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `C`: the chain (implicit)

The result is `C.chainModel.toRoundForm.IsJoint fun _ => FinDist.pure [()]`. -/
theorem chainModel_isJoint : C.chainModel.toRoundForm.IsJoint fun _ => FinDist.pure [()] := by
  intro x _
  refine ⟨FinDist.isProb_pure _, fun as has => ?_⟩
  obtain rfl := FinDist.Charges.of_pure has
  exact ⟨rfl, by simp, fun _ _ _ => List.mem_singleton.2 rfl⟩

/-- **The chain model lies in the Round domain.**

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `C`: the chain (implicit)

The result is `C.chainModel.WF`. -/
theorem chainModel_wf : C.chainModel.WF := by
  refine ⟨⟨fun _ _ => ⟨List.cons_ne_nil _ _, List.nodup_singleton _⟩,
    fun _ _ _ => ⟨List.cons_ne_nil _ _, List.nodup_singleton _⟩, fun x hx _ _ _ _ => ?_,
    fun x _ _ _ _ _ s' hc => C.rank_lt x s' hc⟩, fun _ => C.all_nodup,
    fun _ _ _ => chainModel_isJoint, chainModel_isJoint,
    fun _ s => ⟨s, C.mem_all s, by simp [chainModel]⟩⟩
  exact C.next_prob x (by simpa [chainModel] using hx)

/-- **The successors in a chain model** are the states that the law charges.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `C`: the chain (implicit)
* `x`, `c`: the two states (implicit)

The result is `C.chainModel.IsChild x c ↔ (C.next x).Charges c`. -/
theorem chainModel_isChild {x c : St} : C.chainModel.IsChild x c ↔ (C.next x).Charges c := by
  constructor
  · rintro ⟨-, ar, -, as, -, hc⟩
    exact hc
  · intro hc
    have hne : (C.next x).entries ≠ [] := by
      obtain ⟨w, hw, -⟩ := hc
      exact List.ne_nil_of_mem hw
    exact ⟨by simpa [chainModel] using hne, (), List.mem_singleton.2 rfl, [()],
      ⟨rfl, by simp, fun _ _ _ => List.mem_singleton.2 rfl⟩, hc⟩

/-- the goal labels of a chain model are the singletons of the states with the same name.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `C`: the chain (implicit)
* `g`, `t`: the label and the state (implicit)

The result is `C.chainModel.IsSingletonOf g t ↔ g = t`. -/
theorem chainModel_isSingletonOf {g t : St} : C.chainModel.IsSingletonOf g t ↔ g = t := by
  constructor
  · intro h
    exact (h g).1 (by simp [chainModel])
  · rintro rfl s
    simp [chainModel]

/-- the goals of a chain model are the singletons of all states.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `C`: the chain (implicit)

The result is `C.chainModel.SingletonGoals`. -/
theorem chainModel_singletonGoals : C.chainModel.SingletonGoals := fun _ =>
  ⟨fun g _ => ⟨g, chainModel_isSingletonOf.2 rfl⟩, fun t => ⟨t, ⟨C.mem_all t,
    chainModel_isSingletonOf.2 rfl⟩, fun _ hg => chainModel_isSingletonOf.1 hg.2⟩⟩

/-- **The chain model lies in 𝒟₁**: the believed behaviour is the same under every goal, so
Assumption T holds.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `C`: the chain (implicit)

The result is `C.chainModel.SingletonDag`. -/
theorem chainModel_singletonDag : C.chainModel.SingletonDag := by
  refine ⟨chainModel_wf, chainModel_singletonGoals, fun πr _ h g _ t _ s c _ _ => ?_⟩
  rw [RoundModel.aimProb_eq chainModel_singletonGoals (C.mem_all c)
    (chainModel_isSingletonOf.2 rfl)]
  rfl

/-- the expectation under the step law of a chain model is that under `C.next`.

* `[AddCommMonoid V]`, `[Module ℝ V]`: the elements of `V` can be added; vectors with scalars
* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `C`: the chain (implicit)
* `V`: the values (implicit)
* `g`: the goal
* `x`: the state
* `f`: the function

The result is the equation of the two expectations. -/
theorem chainModel_expect {V : Type} [AddCommMonoid V] [Module ℝ V] (g x : St) (f : St → V) :
    (C.chainModel.stepLaw unitPolicy (C.chainModel.cond 0 g) x).expect f =
      (C.next x).expect f := by
  unfold RoundForm.stepLaw
  simp [FinDist.expect_bind, chainModel, unitPolicy]

/-- **The aim probability in a chain model** is the law of the successors.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `C`: the chain (implicit)
* `x`, `c`: the state and the successor

The result is `C.chainModel.aimProb unitPolicy 0 x c = (C.next x).toFinsupp c`. -/
theorem chainModel_aimProb (x c : St) :
    C.chainModel.aimProb unitPolicy 0 x c = (C.next x).toFinsupp c := by
  rw [RoundModel.aimProb_eq chainModel_singletonGoals (C.mem_all c)
    (chainModel_isSingletonOf.2 rfl)]
  unfold FinDist.toFinsupp
  rw [chainModel_expect]

end FinChain

/-- **The discounted probability of reaching a goal's state**: 1 at the goal's state, else `a`
times its expectation under the believed behaviour while the human has the goal, with the fuel
`k` (0 below the fuel).

* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model
* `πr`: the robot's policy
* `h`: the human
* `a`: the discount per step
* `g`: the goal
* `k`: the fuel
* `s`: the state

The result is a real. -/
noncomputable def goalVal {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ)
    (πr : St → FinDist ℝ Ar) (h : Fin n) (a : ℝ) (g : Γ) : ℕ → St → ℝ
  | 0, s => if M.target g s then 1 else 0
  | k + 1, s => if M.target g s then 1 else
      a * (M.stepLaw πr (M.cond h g) s).expect (goalVal M πr h a g k)

/-- **The count of the goals as states**: `∑_g C(s, g)^ζ` over the goals of the human, with
`C(s, g)` the discounted probability of reaching the goal's state (`goalVal`, with the rank as
the fuel). In a graph the paths that end in one state merge into one goal.

* `a`: the discount per step
* `ζ`: the exponent

The result is a count. -/
noncomputable def stateGoalCount (a ζ : ℝ) : RoundCountObject ℝ where
  val M πr h s := ((M.goals h).map fun g => goalVal M πr h a g (M.rank s) s ^ ζ).sum

/-- **the diamond**: a chance event at `0` with the branches `1`, `2` of probability `½`, both
followed by `3` (case B of the note's Section 5.1).

It has no parameters; the result is a `FinChain (Fin 4)`. -/
noncomputable def diamondChain : FinChain (Fin 4) where
  all := [0, 1, 2, 3]
  all_nodup := by decide
  mem_all := by decide
  next := ![⟨[(1, 1 / 2), (2, 1 / 2)]⟩, ⟨[(3, 1)]⟩, ⟨[(3, 1)]⟩, ⟨[]⟩]
  rank := ![2, 1, 1, 0]
  next_prob x hx := by
    fin_cases x <;> simp_all [FinDist.IsProb, FinDist.NonNeg, FinDist.mass]; norm_num
  rank_lt u v hc := by
    obtain ⟨w, hw, -⟩ := hc
    fin_cases u <;> fin_cases v <;> simp_all

/-- **the fork**: a chance event at `0` with the branches `1`, `2` of probability `½`, followed by
`3` and `4` (case A of the note's Section 5.1).

It has no parameters; the result is a `FinChain (Fin 5)`. -/
noncomputable def forkChain : FinChain (Fin 5) where
  all := [0, 1, 2, 3, 4]
  all_nodup := by decide
  mem_all := by decide
  next := ![⟨[(1, 1 / 2), (2, 1 / 2)]⟩, ⟨[(3, 1)]⟩, ⟨[(4, 1)]⟩, ⟨[]⟩, ⟨[]⟩]
  rank := ![2, 1, 1, 0, 0]
  next_prob x hx := by
    fin_cases x <;> simp_all [FinDist.IsProb, FinDist.NonNeg, FinDist.mass]; norm_num
  rank_lt u v hc := by
    obtain ⟨w, hw, -⟩ := hc
    fin_cases u <;> fin_cases v <;> simp_all

namespace FinChain

variable {St : Type} [DecidableEq St] {C : FinChain St}

/-- the discounted probability of reaching a goal in a chain model, without fuel: 1 at the
goal's state, else 0.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `C`: the chain (implicit)
* `a`: the discount
* `g`, `s`: the goal and the state

The result is `goalVal C.chainModel unitPolicy 0 a g 0 s = if s = g then 1 else 0`. -/
theorem goalVal_chain_zero (a : ℝ) (g s : St) :
    goalVal C.chainModel unitPolicy 0 a g 0 s = if s = g then 1 else 0 := by
  simp [goalVal, chainModel]

/-- the discounted probability of reaching a goal in a chain model, with the fuel `k + 1`: 1 at
the goal's state, else `a` times its expectation under `C.next`.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `C`: the chain (implicit)
* `a`: the discount
* `g`: the goal
* `k`: the fuel
* `s`: the state

The result is the equation of `goalVal` with that value. -/
theorem goalVal_chain_succ (a : ℝ) (g : St) (k : ℕ) (s : St) :
    goalVal C.chainModel unitPolicy 0 a g (k + 1) s =
      if s = g then 1 else a * (C.next s).expect (goalVal C.chainModel unitPolicy 0 a g k) := by
  simp only [goalVal, chainModel_expect]
  simp [chainModel]

end FinChain

section B4

/-- the count of the goals as states at the root of the diamond: the goal `3` merges the two
paths, `1 + 2 (a/2)^ζ + (a²)^ζ`.

* `a`: the discount
* `ζ`: the exponent

The result is that equation. -/
theorem diamond_stateGoalCount_root (a ζ : ℝ) :
    (stateGoalCount a ζ).val diamondChain.chainModel unitPolicy 0 0 =
      1 + 2 * (a / 2) ^ ζ + (a ^ 2) ^ ζ := by
  show (([0, 1, 2, 3] : List (Fin 4)).map fun g =>
    goalVal diamondChain.chainModel unitPolicy 0 a g (1 + 1) 0 ^ ζ).sum = _
  simp [FinChain.goalVal_chain_succ, FinChain.goalVal_chain_zero, FinDist.expect, diamondChain]
  rw [show a * (2⁻¹ * a + 2⁻¹ * a) = a ^ 2 by ring, show a * 2⁻¹ = a / 2 by ring]
  ring

/-- the count of the goals as states at the root of the fork: two goals `3`, `4`, each of
probability `½`, `1 + 2 (a/2)^ζ + 2 (a²/2)^ζ`.

* `a`: the discount
* `ζ`: the exponent

The result is that equation. -/
theorem fork_stateGoalCount_root (a ζ : ℝ) :
    (stateGoalCount a ζ).val forkChain.chainModel unitPolicy 0 0 =
      1 + 2 * (a / 2) ^ ζ + 2 * (a ^ 2 / 2) ^ ζ := by
  show (([0, 1, 2, 3, 4] : List (Fin 5)).map fun g =>
    goalVal forkChain.chainModel unitPolicy 0 a g (1 + 1) 0 ^ ζ).sum = _
  simp [FinChain.goalVal_chain_succ, FinChain.goalVal_chain_zero, FinDist.expect, forkChain]
  rw [show a * (2⁻¹ * a) = a ^ 2 / 2 by ring, show a * 2⁻¹ = a / 2 by ring]
  ring

/-- the count of the goals as states at a branch of the diamond: `1 + a^ζ`.

* `a`: the discount
* `ζ`: the exponent
* `hζ`: `0 < ζ`
* `i`: the branch
* `hi`: `i` is `1` or `2`

The result is that equation. -/
theorem diamond_stateGoalCount_branch (a : ℝ) {ζ : ℝ} (hζ : 0 < ζ) (i : Fin 4)
    (hi : i = 1 ∨ i = 2) :
    (stateGoalCount a ζ).val diamondChain.chainModel unitPolicy 0 i = 1 + a ^ ζ := by
  rcases hi with rfl | rfl
  · show (([0, 1, 2, 3] : List (Fin 4)).map fun g =>
      goalVal diamondChain.chainModel unitPolicy 0 a g (0 + 1) 1 ^ ζ).sum = _
    simp [FinChain.goalVal_chain_succ, FinChain.goalVal_chain_zero, FinDist.expect, diamondChain,
      Real.zero_rpow hζ.ne']
  · show (([0, 1, 2, 3] : List (Fin 4)).map fun g =>
      goalVal diamondChain.chainModel unitPolicy 0 a g (0 + 1) 2 ^ ζ).sum = _
    simp [FinChain.goalVal_chain_succ, FinChain.goalVal_chain_zero, FinDist.expect, diamondChain,
      Real.zero_rpow hζ.ne']

/-- the count of the goals as states at a branch of the fork: `1 + a^ζ`.

* `a`: the discount
* `ζ`: the exponent
* `hζ`: `0 < ζ`
* `i`: the branch
* `hi`: `i` is `1` or `2`

The result is that equation. -/
theorem fork_stateGoalCount_branch (a : ℝ) {ζ : ℝ} (hζ : 0 < ζ) (i : Fin 5)
    (hi : i = 1 ∨ i = 2) :
    (stateGoalCount a ζ).val forkChain.chainModel unitPolicy 0 i = 1 + a ^ ζ := by
  rcases hi with rfl | rfl
  · show (([0, 1, 2, 3, 4] : List (Fin 5)).map fun g =>
      goalVal forkChain.chainModel unitPolicy 0 a g (0 + 1) 1 ^ ζ).sum = _
    simp [FinChain.goalVal_chain_succ, FinChain.goalVal_chain_zero, FinDist.expect, forkChain,
      Real.zero_rpow hζ.ne']
  · show (([0, 1, 2, 3, 4] : List (Fin 5)).map fun g =>
      goalVal forkChain.chainModel unitPolicy 0 a g (0 + 1) 2 ^ ζ).sum = _
    simp [FinChain.goalVal_chain_succ, FinChain.goalVal_chain_zero, FinDist.expect, forkChain,
      Real.zero_rpow hζ.ne']

/-- the pairs at the root of the diamond, for the count of the goals as states: two branches
of the aim probability `½` and the count `1 + a^ζ`.

* `a`: the discount
* `ζ`: the exponent
* `hζ`: `0 < ζ`

The result is that equation of multisets. -/
theorem diamond_childPairs_root (a : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    childPairs (stateGoalCount a ζ) diamondChain.chainModel unitPolicy 0 0 =
      (1 / 2, 1 + a ^ ζ) ::ₘ (1 / 2, 1 + a ^ ζ) ::ₘ 0 := by
  have hch : diamondChain.chainModel.children 0 = {1, 2} := by
    ext c
    rw [RoundModel.mem_children, FinChain.chainModel_isChild]
    fin_cases c <;> simp [FinDist.Charges, diamondChain]
  have ha : ∀ i : Fin 4, i = 1 ∨ i = 2 →
      diamondChain.chainModel.aimProb unitPolicy 0 0 i = 1 / 2 := by
    rintro i (rfl | rfl) <;>
      simp [FinChain.chainModel_aimProb, FinDist.toFinsupp, FinDist.expect, diamondChain]
  unfold childPairs
  rw [hch]
  simp [ha, diamond_stateGoalCount_branch a hζ]

/-- the pairs at the root of the fork, for the count of the goals as states: those of the
diamond (`diamond_childPairs_root`).

* `a`: the discount
* `ζ`: the exponent
* `hζ`: `0 < ζ`

The result is that equation of multisets. -/
theorem fork_childPairs_root (a : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    childPairs (stateGoalCount a ζ) forkChain.chainModel unitPolicy 0 0 =
      (1 / 2, 1 + a ^ ζ) ::ₘ (1 / 2, 1 + a ^ ζ) ::ₘ 0 := by
  have hch : forkChain.chainModel.children 0 = {1, 2} := by
    ext c
    rw [RoundModel.mem_children, FinChain.chainModel_isChild]
    fin_cases c <;> simp [FinDist.Charges, forkChain]
  have ha : ∀ i : Fin 5, i = 1 ∨ i = 2 →
      forkChain.chainModel.aimProb unitPolicy 0 0 i = 1 / 2 := by
    rintro i (rfl | rfl) <;>
      simp [FinChain.chainModel_aimProb, FinDist.toFinsupp, FinDist.expect, forkChain]
  unfold childPairs
  rw [hch]
  simp [ha, fork_stateGoalCount_branch a hζ]

/-- **B4 on a graph domain** (the note's Section 5.1): the count of the goals as states,
`∑_g C(s, g)^ζ`, meets (CN1) on the domain 𝒟₁ of acyclic graphs only if `ζ = 1`. In the diamond
and the fork the pairs at the root agree, but the paths that merge in the diamond make one goal.

**Status**: proved in Lean (`stateGoalCountFailsREC`).

The result is the proposition. -/
def StateGoalCountFailsREC : Prop :=
  ∀ a ζ : ℝ, 0 < a → 0 < ζ → AxiomCN1 (stateGoalCount a ζ) singletonDagDomain → ζ = 1

/-- `StateGoalCountFailsREC` holds: (CN1) at the pairs `(½, 1 + a^ζ)` twice
(`diamond_childPairs_root`, `fork_childPairs_root`) gives `(a²)^ζ = 2 (a²/2)^ζ`
(`diamond_stateGoalCount_root`, `fork_stateGoalCount_root`), so `2^ζ = 2`.

The result is `StateGoalCountFailsREC`. -/
theorem stateGoalCountFailsREC : StateGoalCountFailsREC := by
  intro a ζ ha hζ h1
  have hD : Adm singletonDagDomain diamondChain.chainModel unitPolicy :=
    ⟨FinChain.chainModel_singletonDag, unitPolicy_isPolicy _ fun _ => rfl⟩
  have hF : Adm singletonDagDomain forkChain.chainModel unitPolicy :=
    ⟨FinChain.chainModel_singletonDag, unitPolicy_isPolicy _ fun _ => rfl⟩
  have e := h1 _ _ _ ⟨1, Fin 4, Unit, Unit, Fin 4, diamondChain.chainModel, unitPolicy, 0, 0,
    hD, diamond_childPairs_root a hζ, rfl⟩ ⟨1, Fin 5, Unit, Unit, Fin 5,
    forkChain.chainModel, unitPolicy, 0, 0, hF, fork_childPairs_root a hζ, rfl⟩
  rw [diamond_stateGoalCount_root, fork_stateGoalCount_root,
    Real.div_rpow (x := a ^ 2) (by positivity) (by norm_num)] at e
  have hp : 0 < (a ^ 2) ^ ζ := Real.rpow_pos_of_pos (by positivity) ζ
  have e' : (a ^ 2) ^ ζ = 2 * ((a ^ 2) ^ ζ / 2 ^ ζ) := by linarith
  have h2 : (2 : ℝ) ^ ζ = 2 ^ (1 : ℝ) := by
    have hY : (2 : ℝ) ^ ζ ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) ζ).ne'
    have h3 : (a ^ 2) ^ ζ * 2 ^ ζ = (a ^ 2) ^ ζ * 2 := by
      calc (a ^ 2) ^ ζ * 2 ^ ζ = 2 * ((a ^ 2) ^ ζ / 2 ^ ζ) * 2 ^ ζ := by rw [← e']
        _ = (a ^ 2) ^ ζ * 2 := by field_simp
    rw [Real.rpow_one]
    exact mul_left_cancel₀ hp.ne' h3
  have := congrArg Real.log h2
  rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at this
  exact mul_right_cancel₀ (Real.log_pos (by norm_num)).ne' this

end B4

end SafeAgents

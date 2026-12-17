import SafeAgents.Power.Axioms.Realise

/-!
# The law of the trajectories of a product with a static model

Step W15 of `notes/phase-a-ptl-findings.md`, Section 7 (Section 5.4 of the note).  In
`M₁.prodStatic M₂` the first component moves and the second stays at its state, so the law of the
trajectories from `(x, t₂)` is that of `M₁` from `x`, each state paired with `t₂`
(`prodStatic_restLaw`, by induction on the cut from the step law `prodStatic_stepLaw_fst`), under
every joint law of the humans that reads the first state only: in particular under the joint law
without a goal (`prodStatic_restLaw_joint`) and under the joint laws given a goal
(`prodStatic_restLaw_cond`).  The second component need not be static.  The equations hold for
the weighted lists themselves, not only for their denotations.

**Status**: proved in Lean, with the standard axioms only (`propext`, `Quot.sound`).
-/

namespace SafeAgents

/- `K`: the scalars; `n`: the number of humans, common to both components; `St₁`, `Ar₁`, `Ah₁`,
`Γ₁` and `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the states, the robot's and the humans' actions and the goal
labels of the two components. -/
variable {K : Type} {n : ℕ} {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}

/-- **the step law of the product with a static model under a joint law of the first state**:
at `(x, t₂)` it is that of the first component at `x`, with `t₂` kept (`prodStatic_stepLaw`, for
every joint law of the humans that reads the first state only).

* `K`: the scalars (implicit)
* `n`: the number of humans, common to both components (implicit)
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the states, actions and goal labels of
  the two components (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `M₁`: the first component, which moves
* `M₂`: the second component, which stays at its state
* `π₁`: the robot's policy on the first component
* `ν`: the joint law of the humans' joint action at each state of the first component
* `x`: the state of the first component
* `t₂`: the state of the second component

The result is the equation of the step law of the product under `staticPolicy π₁` and
`fun s => ν s.1` at `(x, t₂)` with the image of the step law of `M₁` under `π₁` and `ν` at `x`
under `s ↦ (s, t₂)`. -/
theorem prodStatic_stepLaw_fst [Semiring K] (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K)
    (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K) (π₁ : St₁ → FinDist K Ar₁)
    (ν : St₁ → FinDist K (List Ah₁)) (x : St₁) (t₂ : St₂) :
    (M₁.prodStatic M₂).stepLaw (RoundModel.staticPolicy π₁) (fun s => ν s.1) (x, t₂) =
      (M₁.stepLaw π₁ ν x).map fun s => (s, t₂) := by
  simp [RoundForm.stepLaw, RoundModel.prodStatic, RoundModel.staticPolicy, FinDist.bind,
    FinDist.map, List.map_flatMap, List.map_map, Function.comp_def]

/-- **the law of the following states of the product with a static model, cut after `k` steps**:
from `(x, t₂)` it is that of the first component from `x`, each state paired with `t₂`.  By
induction on `k`: the terminal states of the product are those of the first component, and a
step of the product is a step of the first component with `t₂` kept (`prodStatic_stepLaw_fst`).

* `K`: the scalars (implicit)
* `n`: the number of humans, common to both components (implicit)
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the states, actions and goal labels of
  the two components (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `M₁`: the first component, which moves
* `M₂`: the second component, which stays at its state
* `π₁`: the robot's policy on the first component
* `ν`: the joint law of the humans' joint action at each state of the first component
* `t₂`: the state of the second component
* `k`: the cut, the number of steps after which the law is cut off
* `x`: the start state of the first component

The result is the equation of the law of the product under `staticPolicy π₁` and
`fun s => ν s.1`, cut after `k` steps, from `(x, t₂)` with the image of that of `M₁` under `π₁`
and `ν` from `x` under `List.map fun s => (s, t₂)`. -/
theorem prodStatic_restLawAux [Semiring K] (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K)
    (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K) (π₁ : St₁ → FinDist K Ar₁)
    (ν : St₁ → FinDist K (List Ah₁)) (t₂ : St₂) :
    ∀ (k : ℕ) (x : St₁),
      (M₁.prodStatic M₂).restLawAux (RoundModel.staticPolicy π₁) (fun s => ν s.1) k (x, t₂) =
        (M₁.restLawAux π₁ ν k x).map (List.map fun s => (s, t₂))
  | 0, _ => by simp [RoundForm.restLawAux, FinDist.pure, FinDist.map]
  | k + 1, x => by
    have hterm : (M₁.prodStatic M₂).terminal (x, t₂) = M₁.terminal x := rfl
    cases hx : M₁.terminal x
    · simp only [RoundForm.restLawAux, hterm, hx, Bool.false_eq_true, ↓reduceIte]
      have hbm : ∀ (d : FinDist K St₁) (g : St₁ × St₂ → FinDist K (List (St₁ × St₂))),
          (d.map fun s => (s, t₂)).bind g = d.bind fun a => g (a, t₂) := by
        intro d g
        simp [FinDist.bind, FinDist.map, List.flatMap_map]
      have hmb : ∀ (d : FinDist K St₁) (g : St₁ → FinDist K (List St₁)),
          (d.bind g).map (List.map fun s => (s, t₂)) =
            d.bind fun a => (g a).map (List.map fun s => (s, t₂)) := by
        intro d g
        simp [FinDist.bind, FinDist.map, List.map_flatMap, List.map_map, Function.comp_def]
      rw [prodStatic_stepLaw_fst, hbm, hmb]
      simp only [prodStatic_restLawAux M₁ M₂ π₁ ν t₂ k]
      simp [FinDist.map, List.map_map, Function.comp_def]
    · simp [RoundForm.restLawAux, hterm, hx, FinDist.pure, FinDist.map]

/-- **The law of the trajectories of the product with a static model** (`prodStatic_restLaw`,
step W15 of `notes/phase-a-ptl-findings.md`, Section 5.4): from `(x, t₂)` it is the law of the
trajectories of the first component from `x`, each state paired with `t₂`, under every joint law
of the humans that reads the first state only.  The ranks of the product are those of the first
component (`prodStatic_restLawAux` at the rank of `x`).

* `K`: the scalars (implicit)
* `n`: the number of humans, common to both components (implicit)
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the states, actions and goal labels of
  the two components (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `M₁`: the first component, which moves
* `M₂`: the second component, which stays at its state
* `π₁`: the robot's policy on the first component
* `ν`: the joint law of the humans' joint action at each state of the first component
* `x`: the start state of the first component
* `t₂`: the state of the second component

The result is `(M₁.prodStatic M₂).restLaw (staticPolicy π₁) (fun s => ν s.1) (x, t₂) =
(M₁.restLaw π₁ ν x).map (List.map fun s => (s, t₂))`. -/
theorem prodStatic_restLaw [Semiring K] (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K)
    (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K) (π₁ : St₁ → FinDist K Ar₁)
    (ν : St₁ → FinDist K (List Ah₁)) (x : St₁) (t₂ : St₂) :
    (M₁.prodStatic M₂).restLaw (RoundModel.staticPolicy π₁) (fun s => ν s.1) (x, t₂) =
      (M₁.restLaw π₁ ν x).map (List.map fun s => (s, t₂)) :=
  prodStatic_restLawAux M₁ M₂ π₁ ν t₂ (M₁.rank x) x

/-- **The law of the trajectories of the product with a static model under the joint law without
a goal**: `prodStatic_restLaw` with the joint law of the first component, which is that of the
product read at the first state.

* `K`: the scalars (implicit)
* `n`: the number of humans, common to both components (implicit)
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the states, actions and goal labels of
  the two components (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `M₁`: the first component, which moves
* `M₂`: the second component, which stays at its state
* `π₁`: the robot's policy on the first component
* `x`: the start state of the first component
* `t₂`: the state of the second component

The result is the equation of the law of the trajectories of the product under `staticPolicy π₁`
and its joint law `(M₁.prodStatic M₂).joint` from `(x, t₂)` with the image of that of `M₁` under
`π₁` and `M₁.joint` from `x` under `List.map fun s => (s, t₂)`. -/
theorem prodStatic_restLaw_joint [Semiring K] (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K)
    (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K) (π₁ : St₁ → FinDist K Ar₁) (x : St₁) (t₂ : St₂) :
    (M₁.prodStatic M₂).restLaw (RoundModel.staticPolicy π₁) (M₁.prodStatic M₂).joint (x, t₂) =
      (M₁.restLaw π₁ M₁.joint x).map (List.map fun s => (s, t₂)) :=
  prodStatic_restLaw M₁ M₂ π₁ M₁.joint x t₂

/-- **The law of the trajectories of the product with a static model under the joint law given a
pair goal**: `prodStatic_restLaw` with the joint law of the first component given the first goal,
which is that of the product given the pair goal, read at the first state.

* `K`: the scalars (implicit)
* `n`: the number of humans, common to both components (implicit)
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the states, actions and goal labels of
  the two components (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `M₁`: the first component, which moves
* `M₂`: the second component, which stays at its state
* `π₁`: the robot's policy on the first component
* `h`: the human
* `g`: the pair goal
* `x`: the start state of the first component
* `t₂`: the state of the second component

The result is the equation of the law of the trajectories of the product under `staticPolicy π₁`
and `(M₁.prodStatic M₂).cond h g` from `(x, t₂)` with the image of that of `M₁` under `π₁` and
`M₁.cond h g.1` from `x` under `List.map fun s => (s, t₂)`. -/
theorem prodStatic_restLaw_cond [Semiring K] (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K)
    (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K) (π₁ : St₁ → FinDist K Ar₁) (h : Fin n) (g : Γ₁ × Γ₂)
    (x : St₁) (t₂ : St₂) :
    (M₁.prodStatic M₂).restLaw (RoundModel.staticPolicy π₁) ((M₁.prodStatic M₂).cond h g)
        (x, t₂) =
      (M₁.restLaw π₁ (M₁.cond h g.1) x).map (List.map fun s => (s, t₂)) :=
  prodStatic_restLaw M₁ M₂ π₁ (M₁.cond h g.1) x t₂

end SafeAgents

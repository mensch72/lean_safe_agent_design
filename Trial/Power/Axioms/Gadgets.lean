import Trial.Power.Axioms.Common

/-!
# Trial: the operations of the corrected forms of part (e) on the Round domain as a type

The corrected forms of the composition and delay axioms (the user's review of the statements of
part (e), 13 December 2026) need two operations on `RoundModel` that `Trial/Power/Operations.lean`
does not have.  They are defined here, beside the axioms that use them; nothing is proved about
them.

* **A static component.**  `RoundModel.IsStatic`: every state is terminal, so nothing ever happens.
  `RoundModel.prodStatic M₁ M₂`: the product of a model with a static one.  The second component
  stays at its state; a goal is a pair of goals, attained where the first part holds at the
  state of the first component and the second part at the state of the second.
  `RoundModel.prod` does not give this product: it stops as soon as one component stops, so with
  a static component every pair of states would be terminal.  `RoundModel.staticPolicy` is the
  robot's policy on the product, which reads the first component only.
  `RoundModel.goalCount M h s`: the number of goals of `h` that contain `s` (the number `k` of
  (P5-S), (P5-SC), (L4-S), (L4-SC)).
* **A delay gadget** (`RoundModel.gadget`): before a state `s₀`, a new state `inr 0` moves under
  nobody's influence to `s₀` with probability `p`, to a new state `inr 1` with probability `q`
  (from which it moves to `s₀` for sure), and to a new terminal state `inr 2` (a dead end) with
  probability `1 − p − q`.  Each new state lies in a new goal of its own, for every human (the
  placement E, which keeps coverage (G1)).  A *sure* gadget has `p = 1` and `q = 0`; chains of
  sure gadgets arise by applying the operation again at its new state.  `RoundModel.gadgetPolicy`
  is the robot's policy on the model with a gadget.  The operation `RoundModel.delay` is the
  sure gadget without the new goal, and it leads out of the Round domain
  (`RoundModel.delay_not_wf`); the gadget does not.
-/

namespace SafeAgents

namespace RoundModel

variable {K : Type} {n : ℕ}

/-! ### A static component -/

section Static

variable {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}

/-- **a static model**: every state is terminal, so no event ever happens -/
def IsStatic {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) : Prop :=
  ∀ s, M.terminal s = true

/-- the number of goals of the human `h` that contain the state `s` -/
def goalCount {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (h : Fin n) (s : St) : ℕ :=
  ((M.goals h).filter fun g => M.target g s).length

/-- **the product of a model with a static model** (meant for `M₂.IsStatic`): the first
component moves, the second stays at its state; a goal is a pair of goals, attained where the
first part holds at the first state and the second part at the second; the believed behaviour
of the humans and the robot's menus are those of the first component; the weight on the states
is the product of the weights -/
def prodStatic [Mul K] (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K) (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K) :
    RoundModel n (St₁ × St₂) Ar₁ Ah₁ (Γ₁ × Γ₂) K where
  terminal := fun s => M₁.terminal s.1
  robotMenu := fun s => M₁.robotMenu s.1
  humanMenu := fun h s => M₁.humanMenu h s.1
  trans := fun s a as => (M₁.trans s.1 a as).map fun s' => (s', s.2)
  rank := fun s => M₁.rank s.1
  goals := fun h => (M₁.goals h).product (M₂.goals h)
  target := fun g s => M₁.target g.1 s.1 && M₂.target g.2 s.2
  cond := fun h g s => M₁.cond h g.1 s.1
  joint := fun s => M₁.joint s.1
  weight := M₁.weight.prod M₂.weight

/-- the robot's policy on the product with a static model: that of the first component -/
def staticPolicy {St₂ : Type} (π₁ : St₁ → FinDist K Ar₁) : St₁ × St₂ → FinDist K Ar₁ :=
  fun s => π₁ s.1

end Static

/-! ### A delay gadget -/

section Gadget

variable {St Ar Ah Γ : Type}

/-- **a delay gadget before the state `s₀`**, with placement E: the new state `inr 0` moves to
`s₀` with probability `p`, to the new state `inr 1` with probability `q` and to the new terminal
state `inr 2` with probability `1 − p − q`; from `inr 1` it moves to `s₀` for sure.  `ar` and
`ah` are the single actions at the new states, and every joint law there is the point mass on
the joint action in which each human plays `ah`.  Every human has three new goals `inr i`, each
attained at the new state `inr i` only; the believed behaviour under a new goal at an old state
is that under no goal.  The new states get the weight 1, as in `RoundModel.delay`. -/
def gadget [Ring K] (M : RoundModel n St Ar Ah Γ K) (s₀ : St) (p q : K) (ar : Ar) (ah : Ah) :
    RoundModel n (St ⊕ Fin 3) Ar Ah (Γ ⊕ Fin 3) K where
  terminal := fun
    | .inl s => M.terminal s
    | .inr i => decide (i = 2)
  robotMenu := fun
    | .inl s => M.robotMenu s
    | .inr _ => [ar]
  humanMenu := fun h => fun
    | .inl s => M.humanMenu h s
    | .inr _ => [ah]
  trans := fun x a as =>
    match x with
    | .inl s => (M.trans s a as).map .inl
    | .inr i =>
      if i = 0 then ⟨[(.inl s₀, p), (.inr 1, q), (.inr 2, 1 - p - q)]⟩
      else if i = 1 then FinDist.pure (.inl s₀)
      else FinDist.pure (.inr 2)
  rank := fun
    | .inl s => M.rank s
    | .inr i => if i = 0 then M.rank s₀ + 2 else if i = 1 then M.rank s₀ + 1 else 0
  goals := fun h => (M.goals h).map .inl ++ [.inr 0, .inr 1, .inr 2]
  target := fun g x =>
    match g, x with
    | .inl g, .inl s => M.target g s
    | .inr i, .inr j => decide (i = j)
    | _, _ => false
  cond := fun h g x =>
    match g, x with
    | .inl g, .inl s => M.cond h g s
    | .inr _, .inl s => M.joint s
    | _, .inr _ => FinDist.pure (List.replicate n ah)
  joint := fun
    | .inl s => M.joint s
    | .inr _ => FinDist.pure (List.replicate n ah)
  weight := ⟨[(.inr 0, 1), (.inr 1, 1), (.inr 2, 1)] ++ (M.weight.map Sum.inl).entries⟩

/-- the robot's policy on the model with a gadget -/
def gadgetPolicy [One K] (πr : St → FinDist K Ar) (ar : Ar) : St ⊕ Fin 3 → FinDist K Ar
  | .inl s => πr s
  | .inr _ => FinDist.pure ar

end Gadget

end RoundModel

end SafeAgents

import SafeAgents.Power.Axioms.RestLaw
import SafeAgents.Power.Axioms.TwoState
import SafeAgents.Power.Axioms.Objects
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Limit statements of the level I for the composition axiom (I7) (plan task 3.11, (a) to (c))

The parts of plan task 3.11 (a) to (c) that name no formula of the EMPO paper;
`Trial/Power/LimitI.lean` applies them to the paper's individual power `paperIP`.

**The product.** `RoundModel.prodStay` is the synchronous product of the task, in which a component
that has ended stays at its last state (`RoundModel.prod` is another reading, task 3.8 (b)); the
believed behaviour under a pair of goals is the product of the two. Its plays are the padded zips
(`limitIPadZip`) of two independent plays (`RoundModel.prodStay_expect_restLaw`).

**Capabilities and counts.** `limitICap` is the expectation of `γ_h^τ` (`limitIHit`), with 0 where
the goal is never met; `limitICount` is `∑_g C(g)^ζ` for a natural `ζ`, the log-free form of
equation (2). They read the laws of the form only (`RoundModel.FormAdm`), not coverage (G1).

* **(b)** (`limitICount_prodStay_terminal`): for goals that are sets of terminal states
  (`RoundModel.GoalsTerminal`) and every play from `sⁱ` of length `T_i`,
  `S(s¹, s²) γ_h^(ζ min(T₁, T₂)) = S(s¹) S(s²)`, over an ordered field.
* **(a)**, per pair of goals (`limitICap_prodStay_persistent`): for absorbing goals
  (`RoundModel.GoalsAbsorbing`) and plays of lengths at most `H_i`,
  `C¹C² ≤ C(g₁, g₂) ≤ C¹C² + (1 − γ_h) min(H₁, H₂)` and `C(g₁, g₂) γ_h^min(H₁, H₂) ≤ C¹C²`;
  summed in `limitI_count_lower`. The fans `limitIFan`: `k` sure branches of length `m + 1`, in
  the Round domain, with absorbing goals (`limitIFan_wf`, `limitIFan_absorbing`, `limitIFan_cap`,
  `limitIFan_capPair`).
* **(c)**: prefix events are absorbing (`RoundModel.limitI_reaches_absorbing`). At `γ_h = 1`, for
  any goals, the product's count is at most the product of the counts
  (`limitICount_prodStay_one_le`). That it is less whenever both trees have height at least 1
  fails as stated (`limitI_swap`: a tree of height 1 with singleton goals whose believed behaviours
  avoid their goals has equality); it holds when a goal below the first start is reached with
  positive probability and a goal of the second model holds at its start only
  (`limitICount_prodStay_one_lt`). With one common height of the two trees the count is
  `∑_k A¹_k A²_k` (`limitICount_prodStay_layers`, layers `limitILayer`); with the heights 1 and 2
  it is not (`limitI_chains_unequal`: 3 against 2).
-/

namespace SafeAgents

/-- **The padded zip of two plays**, in the product in which a component that has ended stays at its
last state: the pairs of the states of the two lists, step by step; once one list has ended, its
last state (at first `a` or `b`) stands beside the rest of the other.

* `α`, `β`: the types of the entries of the two lists (implicit)

The result is a function of the last states `a`, `b` and the two lists, with values the lists of
pairs, as long as the longer list. -/
def limitIPadZip {α β : Type} : α → β → List α → List β → List (α × β)
  | a, _, [], q => q.map fun y => (a, y)
  | _, b, x :: r, [] => (x :: r).map fun x' => (x', b)
  | _, _, x :: r, y :: q => (x, y) :: limitIPadZip x y r q

/-- Once the second list has ended, the first is paired with the last state `b` of the second.

* `α`, `β`: the types of the entries of the two lists (implicit)
* `a`: the last state of the first list
* `b`: the last state of the second list
* `r`: the first list

The result is `limitIPadZip a b r [] = r.map (·, b)`. -/
theorem limitIPadZip_nil_right {α β : Type} (a : α) (b : β) (r : List α) :
    limitIPadZip a b r [] = r.map fun x => (x, b) := by
  cases r <;> simp [limitIPadZip]

/-- **Fubini for finite laws**: two expectations can be exchanged.

* `K`: the scalars
* `α`, `β`: the types of the entries of the two lists (implicit)
* `[CommSemiring K]`: commutative arithmetic of the weights
* `d`: the finite law
* `e`: the second finite law
* `F`: the function of the two points

The result is `E_d E_e F = E_e E_d F`. -/
theorem limitI_expect_comm {K α β : Type} [CommSemiring K] (d : FinDist K α) (e : FinDist K β)
    (F : α → β → K) :
    (d.expect fun a => e.expect fun b => F a b) = e.expect fun b => d.expect fun a => F a b := by
  obtain ⟨l⟩ := d
  obtain ⟨m⟩ := e
  simp only [FinDist.expect, smul_eq_mul]
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, ih, mul_add, List.sum_map_add]
    congr 1
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
    ring

namespace RoundModel
variable {n : ℕ} {K : Type} {St Ar Ah Γ : Type}

/-- The law of a component's action in the product that stays: `none` at a terminal state, the
policy's action under `some` elsewhere.

* `n`: the number of humans
* `K`: the scalars
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions and the goal labels
  (implicit)
* `[One K]`: the weight 1 of the point masses
* `A`: the actions (implicit)
* `M`: the model
* `π`: the robot's policy
* `x`: the component's state

The result is a finite law of `Option A`. -/
def stayLaw [One K] {A : Type} (M : RoundModel n St Ar Ah Γ K) (π : St → FinDist K A)
    (x : St) : FinDist K (Option A) :=
  if M.terminal x then FinDist.pure none else (π x).map some

/-- The humans' joint action of a component in the product that stays: `n` times `none` at a
terminal state, the joint law's actions under `some` elsewhere.

* `n`: the number of humans
* `K`: the scalars
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions and the goal labels
  (implicit)
* `[One K]`: the weight 1 of the point masses
* `M`: the model
* `ν`: the joint law of the humans at each state
* `x`: the component's state

The result is a finite law of lists of `Option Ah`. -/
def stayJointPart [One K] (M : RoundModel n St Ar Ah Γ K) (ν : St → FinDist K (List Ah))
    (x : St) : FinDist K (List (Option Ah)) :=
  if M.terminal x then FinDist.pure (List.replicate n none) else (ν x).map (List.map some)

/-- A component's menu in the product that stays: `[none]` at a terminal state, the menu under
`some` elsewhere.

* `n`: the number of humans
* `K`: the scalars
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions and the goal labels
  (implicit)
* `A`: the actions (implicit)
* `M`: the model
* `menu`: the menu
* `x`: the component's state

The result is a list of `Option A`. -/
def stayMenu {A : Type} (M : RoundModel n St Ar Ah Γ K) (menu : St → List A) (x : St) :
    List (Option A) :=
  if M.terminal x then [none] else (menu x).map some

/-- A component's transition in the product that stays: the point mass at `x` at a terminal state;
elsewhere the kernel at the actions under `some` (the zero law at `none`).

* `n`: the number of humans
* `K`: the scalars
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions and the goal labels
  (implicit)
* `[One K]`: the weight 1 of the point masses
* `M`: the model
* `x`: the component's state
* `a`: the component's robot action
* `as`: the component's humans' actions

The result is a finite law of the next state. -/
def stayTrans [One K] (M : RoundModel n St Ar Ah Γ K) (x : St) (a : Option Ar)
    (as : List (Option Ah)) : FinDist K St :=
  if M.terminal x then FinDist.pure x else
    match a with
    | some a => M.trans x a (as.filterMap id)
    | none => FinDist.zero

/-- A component's step in the product that stays: the point mass at `x` at a terminal state,
`M.stepLaw π ν x` elsewhere.

* `n`: the number of humans
* `K`: the scalars
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions and the goal labels
  (implicit)
* `[One K]`, `[Mul K]`: the weight 1 and the products of weights
* `M`: the model
* `π`: the robot's policy
* `ν`: the joint law of the humans at each state
* `x`: the component's state

The result is a finite law of the next state. -/
def stayStep [One K] [Mul K] (M : RoundModel n St Ar Ah Γ K) (π : St → FinDist K Ar)
    (ν : St → FinDist K (List Ah)) (x : St) : FinDist K St :=
  if M.terminal x then FinDist.pure x else M.stepLaw π ν x
variable {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}

/-- The robot's policy of the product that stays: the product of the two components' `stayLaw`.

* `n`: the number of humans
* `K`: the scalars
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`: those of the first model (implicit)
* `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: those of the second model (implicit)
* `[One K]`, `[Mul K]`: the weight 1 and the products of weights
* `M₁`: the first model
* `M₂`: the second model
* `π₁`: the first model's robot policy
* `π₂`: the second model's robot policy

The result is a finite law of the pair of actions at each pair of states. -/
def prodStayPolicy [One K] [Mul K] (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K)
    (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K) (π₁ : St₁ → FinDist K Ar₁) (π₂ : St₂ → FinDist K Ar₂) :
    St₁ × St₂ → FinDist K (Option Ar₁ × Option Ar₂) := fun s =>
  (M₁.stayLaw π₁ s.1).prod (M₂.stayLaw π₂ s.2)

/-- The humans' joint law of the product that stays: the product of the two components'
`stayJointPart`, zipped human by human.

* `n`: the number of humans
* `K`: the scalars
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`: those of the first model (implicit)
* `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: those of the second model (implicit)
* `[One K]`, `[Mul K]`: the weight 1 and the products of weights
* `M₁`: the first model
* `M₂`: the second model
* `ν₁`: the first model's joint law of the humans
* `ν₂`: the second model's joint law of the humans

The result is a finite law of the lists of pairs of actions at each pair of states. -/
def prodStayJointLaw [One K] [Mul K] (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K)
    (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K) (ν₁ : St₁ → FinDist K (List Ah₁))
    (ν₂ : St₂ → FinDist K (List Ah₂)) :
    St₁ × St₂ → FinDist K (List (Option Ah₁ × Option Ah₂)) := fun s =>
  ((M₁.stayJointPart ν₁ s.1).prod (M₂.stayJointPart ν₂ s.2)).map fun p => p.1.zip p.2

/-- **The synchronous product in which a component that has ended stays at its last state** (plan
task 3.11; `RoundModel.prod` is another reading, task 3.8 (b)). States, actions, goal labels and
weights are pairs; a pair is terminal when both components are; menus and kernels are those of
`stayMenu` and `stayTrans`; the rank is the sum; the goal labels of a human are the pairs of the two
lists, with the conjunction of the targets and the believed behaviour `prodStayJointLaw` of the two.

* `n`: the number of humans
* `K`: the scalars
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`: those of the first model (implicit)
* `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: those of the second model (implicit)
* `[One K]`, `[Mul K]`: the weight 1 and the products of weights
* `M₁`: the first model
* `M₂`: the second model

The result is a model on the pairs of states. -/
def prodStay [One K] [Mul K] (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K)
    (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K) :
    RoundModel n (St₁ × St₂) (Option Ar₁ × Option Ar₂) (Option Ah₁ × Option Ah₂) (Γ₁ × Γ₂) K
    where
  terminal := fun s => M₁.terminal s.1 && M₂.terminal s.2
  robotMenu := fun s => (M₁.stayMenu M₁.robotMenu s.1).product (M₂.stayMenu M₂.robotMenu s.2)
  humanMenu := fun h s =>
    (M₁.stayMenu (M₁.humanMenu h) s.1).product (M₂.stayMenu (M₂.humanMenu h) s.2)
  trans := fun s a as =>
    (M₁.stayTrans s.1 a.1 (as.map Prod.fst)).prod (M₂.stayTrans s.2 a.2 (as.map Prod.snd))
  rank := fun s => M₁.rank s.1 + M₂.rank s.2
  goals := fun h => (M₁.goals h).product (M₂.goals h)
  target := fun g s => M₁.target g.1 s.1 && M₂.target g.2 s.2
  cond := fun h g => prodStayJointLaw M₁ M₂ (M₁.cond h g.1) (M₂.cond h g.2)
  joint := prodStayJointLaw M₁ M₂ M₁.joint M₂.joint
  weight := M₁.weight.prod M₂.weight

/-! ### Expectations -/

/-- The expectation under a product law is the iterated expectation.

* `K`: the scalars
* `[Semiring K]`: the arithmetic of the weights
* `α`, `β`: the types of the entries of the two lists (implicit)
* `d`: the finite law
* `e`: the second finite law
* `F`: the function of the pair

The result is `E_{d ⊗ e} F = E_d E_e F(a, b)`. -/
theorem limitI_expect_prod [Semiring K] {α β : Type} (d : FinDist K α) (e : FinDist K β)
    (F : α × β → K) :
    (d.prod e).expect F = d.expect fun a => e.expect fun b => F (a, b) := by
  rw [FinDist.prod, FinDist.expect_bind]
  simp only [FinDist.expect_map]

/-- The expectation under a component's step in the product, written out over its action, the
humans' joint action and the kernel.

* `n`: the number of humans
* `K`: the scalars
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions and the goal labels
  (implicit)
* `[CommSemiring K]`, `[PartialOrder K]`: commutative arithmetic and the order of a probability
* `M`: the model
* `π`: the robot's policy
* `ν`: the joint law of the humans at each state
* `x`: the component's state
* `H`: the function of the next state

The result is `E_{stayStep} H = E_{stayLaw} E_{stayJointPart} E_{stayTrans} H`. -/
theorem limitI_expect_stayStep [CommSemiring K] [PartialOrder K]
    (M : RoundModel n St Ar Ah Γ K) (π : St → FinDist K Ar) (ν : St → FinDist K (List Ah))
    (x : St) (H : St → K) :
    (M.stayStep π ν x).expect H = (M.stayLaw π x).expect fun a =>
      (M.stayJointPart ν x).expect fun q => (M.stayTrans x a q).expect H := by
  unfold stayStep stayLaw stayJointPart stayTrans
  cases hx : M.terminal x
  · simp only [Bool.false_eq_true, ↓reduceIte, RoundForm.stepLaw, FinDist.expect_bind,
      FinDist.expect_map]
    refine FinDist.expect_congr _ _ _ fun p _ _ => ?_
    refine FinDist.expect_congr _ _ _ fun q _ _ => ?_
    simp [List.filterMap_map]
  · simp

/-- **The step of the product is the product of the steps**: for joint laws of the humans, an
expectation under the product's step law is the iterated expectation under the two components'
`stayStep`.

* `n`: the number of humans
* `K`: the scalars
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`: those of the first model (implicit)
* `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: those of the second model (implicit)
* `[CommSemiring K]`, `[PartialOrder K]`: commutative arithmetic and the order of a probability
* `M₁`: the first model
* `M₂`: the second model
* `π₁`: the first model's robot policy
* `π₂`: the second model's robot policy
* `ν₁`: the first model's joint law of the humans (implicit)
* `ν₂`: the second model's joint law of the humans (implicit)
* `h₁`: `M₁.IsJoint ν₁`
* `h₂`: `M₂.IsJoint ν₂`
* `s`: the pair of states
* `G`: the function of the next pair

The result is the equation of the two expectations. -/
theorem prodStay_expect_stepLaw [CommSemiring K] [PartialOrder K]
    (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K) (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K)
    (π₁ : St₁ → FinDist K Ar₁) (π₂ : St₂ → FinDist K Ar₂)
    {ν₁ : St₁ → FinDist K (List Ah₁)} {ν₂ : St₂ → FinDist K (List Ah₂)}
    (h₁ : M₁.toRoundForm.IsJoint ν₁) (h₂ : M₂.toRoundForm.IsJoint ν₂) (s : St₁ × St₂)
    (G : St₁ × St₂ → K) :
    ((M₁.prodStay M₂).stepLaw (prodStayPolicy M₁ M₂ π₁ π₂) (prodStayJointLaw M₁ M₂ ν₁ ν₂)
      s).expect G
      = (M₁.stayStep π₁ ν₁ s.1).expect fun y₁ => (M₂.stayStep π₂ ν₂ s.2).expect fun y₂ =>
        G (y₁, y₂) := by
  -- lengths of the joint parts
  have hl₁ : ∀ q, (M₁.stayJointPart ν₁ s.1).Charges q → q.length = n := by
    intro q hq
    unfold stayJointPart at hq
    cases hx : M₁.terminal s.1
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hq
      obtain ⟨l, hl, rfl⟩ := FinDist.charges_map_iff.1 hq
      simpa using ((h₁ s.1 hx).2 l hl).1
    · simp only [hx, ↓reduceIte] at hq
      rw [FinDist.Charges.of_pure hq]
      simp
  have hl₂ : ∀ q, (M₂.stayJointPart ν₂ s.2).Charges q → q.length = n := by
    intro q hq
    unfold stayJointPart at hq
    cases hx : M₂.terminal s.2
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hq
      obtain ⟨l, hl, rfl⟩ := FinDist.charges_map_iff.1 hq
      simpa using ((h₂ s.2 hx).2 l hl).1
    · simp only [hx, ↓reduceIte] at hq
      rw [FinDist.Charges.of_pure hq]
      simp
  rw [limitI_expect_stayStep]
  conv_rhs =>
    enter [2, a₁, 2, q₁, 2, y₁]
    rw [limitI_expect_stayStep]
  simp only [RoundForm.stepLaw, FinDist.expect_bind, prodStayPolicy, prodStayJointLaw,
    limitI_expect_prod, FinDist.expect_map]
  refine FinDist.expect_congr _ _ _ fun a₁ _ _ => ?_
  -- LHS: E_{P₂} E_{Q₁} E_{Q₂} E_{T₁ T₂}; RHS: E_{Q₁} E_{T₁} E_{P₂} E_{Q₂} E_{T₂}
  rw [limitI_expect_comm]
  refine FinDist.expect_congr _ _ _ fun q₁ hq₁ hq₁0 => ?_
  have hq₁' : (M₁.stayJointPart ν₁ s.1).Charges q₁.1 := ⟨q₁.2, hq₁, hq₁0⟩
  rw [limitI_expect_comm (M₁.stayTrans s.1 a₁.1 q₁.1)]
  refine FinDist.expect_congr _ _ _ fun a₂ _ _ => ?_
  rw [limitI_expect_comm (M₁.stayTrans s.1 a₁.1 q₁.1)]
  refine FinDist.expect_congr _ _ _ fun q₂ hq₂ hq₂0 => ?_
  have hlen : q₁.1.length = q₂.1.length :=
    (hl₁ _ hq₁').trans (hl₂ _ ⟨q₂.2, hq₂, hq₂0⟩).symm
  show ((M₁.stayTrans s.1 a₁.1 ((q₁.1.zip q₂.1).map Prod.fst)).prod
    (M₂.stayTrans s.2 a₂.1 ((q₁.1.zip q₂.1).map Prod.snd))).expect G = _
  rw [List.map_fst_zip hlen.le, List.map_snd_zip hlen.ge, limitI_expect_prod]

/-- **The plays of the product are the padded zips of independent plays**, for every bound `k` on
the steps.

* `k`: the number of branches
* `s`: the pair of states
* `F`: the function of the product's play
* `n`: the number of humans
* `K`: the scalars
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`: those of the first model (implicit)
* `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: those of the second model (implicit)
* `[CommSemiring K]`, `[PartialOrder K]`: commutative arithmetic and the order of a probability
* `M₁`: the first model
* `M₂`: the second model
* `π₁`: the first model's robot policy
* `π₂`: the second model's robot policy
* `ν₁`: the first model's joint law of the humans (implicit)
* `ν₂`: the second model's joint law of the humans (implicit)
* `h₁`: `M₁.IsJoint ν₁`
* `h₂`: `M₂.IsJoint ν₂`

The result is the equation of the expectation under the product's law of plays from `s` with the
iterated expectation over the two components' plays, through `limitIPadZip`. -/
theorem prodStay_expect_restLawAux [CommSemiring K] [PartialOrder K]
    (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K) (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K)
    (π₁ : St₁ → FinDist K Ar₁) (π₂ : St₂ → FinDist K Ar₂)
    {ν₁ : St₁ → FinDist K (List Ah₁)} {ν₂ : St₂ → FinDist K (List Ah₂)}
    (h₁ : M₁.toRoundForm.IsJoint ν₁) (h₂ : M₂.toRoundForm.IsJoint ν₂) :
    ∀ (k : ℕ) (s : St₁ × St₂) (F : List (St₁ × St₂) → K),
    ((M₁.prodStay M₂).restLawAux (prodStayPolicy M₁ M₂ π₁ π₂) (prodStayJointLaw M₁ M₂ ν₁ ν₂) k
      s).expect F
      = (M₁.restLawAux π₁ ν₁ k s.1).expect fun r₁ => (M₂.restLawAux π₂ ν₂ k s.2).expect
        fun r₂ => F (limitIPadZip s.1 s.2 r₁ r₂)
  | 0, s, F => by simp [RoundForm.restLawAux, limitIPadZip]
  | k + 1, s, F => by
    have ih := prodStay_expect_restLawAux M₁ M₂ π₁ π₂ h₁ h₂ k
    cases hs₁ : M₁.terminal s.1 <;> cases hs₂ : M₂.terminal s.2
    · have hs : (M₁.prodStay M₂).terminal s = false := by simp [prodStay, hs₁, hs₂]
      conv_lhs => rw [RoundForm.restLawAux]
      simp only [hs, Bool.false_eq_true, ↓reduceIte, FinDist.expect_bind, FinDist.expect_map]
      rw [prodStay_expect_stepLaw M₁ M₂ π₁ π₂ h₁ h₂]
      simp only [ih, stayStep, hs₁, hs₂, Bool.false_eq_true, ↓reduceIte, RoundForm.restLawAux,
        FinDist.expect_bind, FinDist.expect_map]
      refine FinDist.expect_congr _ _ _ fun y₁ _ _ => ?_
      rw [limitI_expect_comm (M₂.stepLaw π₂ ν₂ s.2)]
      simp [limitIPadZip]
    · have hs : (M₁.prodStay M₂).terminal s = false := by simp [prodStay, hs₁, hs₂]
      conv_lhs => rw [RoundForm.restLawAux]
      simp only [hs, Bool.false_eq_true, ↓reduceIte, FinDist.expect_bind, FinDist.expect_map]
      rw [prodStay_expect_stepLaw M₁ M₂ π₁ π₂ h₁ h₂]
      simp only [ih, stayStep, hs₁, hs₂, Bool.false_eq_true, ↓reduceIte, FinDist.expect_pure,
        RoundForm.restLawAux_terminal _ _ _ _ hs₂]
      conv_rhs => rw [RoundForm.restLawAux]
      simp only [hs₁, Bool.false_eq_true, ↓reduceIte, FinDist.expect_bind, FinDist.expect_map]
      simp [limitIPadZip_nil_right, limitIPadZip]
    · have hs : (M₁.prodStay M₂).terminal s = false := by simp [prodStay, hs₁, hs₂]
      conv_lhs => rw [RoundForm.restLawAux]
      simp only [hs, Bool.false_eq_true, ↓reduceIte, FinDist.expect_bind, FinDist.expect_map]
      rw [prodStay_expect_stepLaw M₁ M₂ π₁ π₂ h₁ h₂]
      simp only [ih, stayStep, hs₁, hs₂, Bool.false_eq_true, ↓reduceIte, FinDist.expect_pure,
        RoundForm.restLawAux_terminal _ _ _ _ hs₁]
      conv_rhs => rw [RoundForm.restLawAux]
      simp only [hs₂, Bool.false_eq_true, ↓reduceIte, FinDist.expect_bind, FinDist.expect_map]
      simp [limitIPadZip]
    · have hs : (M₁.prodStay M₂).terminal s = true := by simp [prodStay, hs₁, hs₂]
      rw [RoundForm.restLawAux_terminal _ _ _ _ hs, RoundForm.restLawAux_terminal _ _ _ _ hs₁,
        RoundForm.restLawAux_terminal _ _ _ _ hs₂]
      simp [limitIPadZip]

/-! ### Form-level laws of the cut -/

section FormLevel
variable [Semiring K] [PartialOrder K] {M : RoundModel n St Ar Ah Γ K}
  {π : St → FinDist K Ar} {ν : St → FinDist K (List Ah)}

/-- Every charged next state has a lower rank; only the form's laws are used.

* `π`: an element of `St → FinDist K Ar`
* `ν`: the joint law of the humans at each state (implicit)
* `s`: the start state (implicit)
* `y`: a state (implicit)
* `hF`, `hπ`, `hν`, `hs`: `M.WF`; `IsPolicy M.robotMenu π`; `M.IsJoint ν`; `M.terminal s = false`
* `hy`: `(M.stepLaw π ν s).Charges y`
* `n`: the number of humans
* `K`: the scalars
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions and the goal labels
  (implicit)
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of a probability
* `M`: the model

The result is `M.rank y < M.rank s`. -/
theorem limitI_stepLaw_rank_lt (hF : M.toRoundForm.WF) (hπ : IsPolicy M.robotMenu π)
    (hν : M.toRoundForm.IsJoint ν) {s : St} (hs : M.terminal s = false) {y : St}
    (hy : (M.stepLaw π ν s).Charges y) : M.rank y < M.rank s := by
  obtain ⟨ar, har, hy₁⟩ := FinDist.Charges.of_bind hy
  obtain ⟨as, has, hy₂⟩ := FinDist.Charges.of_bind hy₁
  exact hF.rank_lt s hs ar ((hπ s).1 ar har) as ((hν s hs).2 as has) y hy₂
variable [IsOrderedRing K]

/-- The step law at a state that is not terminal is a probability.

* `[IsOrderedRing K]`: sums and products in `K` respect the order
* `π`: an element of `St → FinDist K Ar`
* `ν`: the joint law of the humans at each state (implicit)
* `s`: the start state (implicit)
* `hF`, `hπ`, `hν`, `hs`: `M.WF`; `IsPolicy M.robotMenu π`; `M.IsJoint ν`; `M.terminal s = false`
* `n`: the number of humans
* `K`: the scalars
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions and the goal labels
  (implicit)
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of a probability
* `M`: the model

The result is `(M.stepLaw π ν s).IsProb`. -/
theorem limitI_stepLaw_isProb (hF : M.toRoundForm.WF) (hπ : IsPolicy M.robotMenu π)
    (hν : M.toRoundForm.IsJoint ν) {s : St} (hs : M.terminal s = false) :
    (M.stepLaw π ν s).IsProb :=
  FinDist.IsProb.bind ((hπ s).2 (hF.robotMenu_ok s hs).1) fun p hp hp0 =>
    FinDist.IsProb.bind (hν s hs).1 fun q hq hq0 =>
      hF.trans_prob s hs p.1 ((hπ s).1 p.1 ⟨p.2, hp, hp0⟩) q.1 ((hν s hs).2 q.1 ⟨q.2, hq, hq0⟩)

/-- The law of the plays is a probability, for every bound.

* `[IsOrderedRing K]`: sums and products in `K` respect the order
* `π`: an element of `St → FinDist K Ar`
* `ν`: the joint law of the humans at each state (implicit)
* `k`: the number of branches
* `s`: the start state
* `hF`, `hπ`, `hν`: `M.WF`; `IsPolicy M.robotMenu π`; `M.IsJoint ν`
* `n`: the number of humans
* `K`: the scalars
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions and the goal labels
  (implicit)
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of a probability
* `M`: the model

The result is `(M.restLawAux π ν k s).IsProb`. -/
theorem limitI_restLawAux_isProb (hF : M.toRoundForm.WF) (hπ : IsPolicy M.robotMenu π)
    (hν : M.toRoundForm.IsJoint ν) : ∀ k s, (M.restLawAux π ν k s).IsProb
  | 0, _ => FinDist.isProb_pure _
  | k + 1, s => by
    cases hs : M.terminal s
    · simp only [RoundForm.restLawAux, hs, Bool.false_eq_true, ↓reduceIte]
      exact FinDist.IsProb.bind (limitI_stepLaw_isProb hF hπ hν hs) fun p _ _ =>
        (limitI_restLawAux_isProb hF hπ hν k p.1).map _
    · simp only [RoundForm.restLawAux, hs, ↓reduceIte]
      exact FinDist.isProb_pure _
variable [Nontrivial K]

/-- A state that is not terminal has a positive rank.

* `[IsOrderedRing K]`, `[Nontrivial K]`: sums and products in `K` respect the order; `K` has at
  least two elements
* `π`: an element of `St → FinDist K Ar`
* `ν`: the joint law of the humans at each state (implicit)
* `s`: the start state (implicit)
* `hF`, `hπ`, `hν`, `hs`: `M.WF`; `IsPolicy M.robotMenu π`; `M.IsJoint ν`; `M.terminal s = false`
* `n`: the number of humans
* `K`: the scalars
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions and the goal labels
  (implicit)
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of a probability
* `M`: the model

The result is `0 < M.rank s`. -/
theorem limitI_rank_pos (hF : M.toRoundForm.WF) (hπ : IsPolicy M.robotMenu π)
    (hν : M.toRoundForm.IsJoint ν) {s : St} (hs : M.terminal s = false) : 0 < M.rank s := by
  obtain ⟨y, hy⟩ := FinDist.trajExists_charges_of_isProb (limitI_stepLaw_isProb hF hπ hν hs)
  exact Nat.zero_lt_of_lt (limitI_stepLaw_rank_lt hF hπ hν hs hy)

/-- A bound above the rank does not change the law of the plays.

* `[IsOrderedRing K]`, `[Nontrivial K]`: sums and products in `K` respect the order; `K` has at
  least two elements
* `π`: an element of `St → FinDist K Ar`
* `ν`: the joint law of the humans at each state (implicit)
* `k`: the number of branches
* `s`: the start state
* `hF`, `hπ`, `hν`: `M.WF`; `IsPolicy M.robotMenu π`; `M.IsJoint ν`
* `n`: the number of humans
* `K`: the scalars
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions and the goal labels
  (implicit)
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of a probability
* `M`: the model

The result is for every `k` and `s` with `M.rank s ≤ k`, the laws for the bounds `k + 1` and `k` are
equal as finitely supported functions. -/
theorem limitI_restLawAux_succ (hF : M.toRoundForm.WF) (hπ : IsPolicy M.robotMenu π)
    (hν : M.toRoundForm.IsJoint ν) :
    ∀ k s, M.rank s ≤ k →
      (M.restLawAux π ν (k + 1) s).toFinsupp = (M.restLawAux π ν k s).toFinsupp := by
  intro k
  induction k with
  | zero =>
    intro s hk
    cases hs : M.terminal s
    · exact absurd (limitI_rank_pos hF hπ hν hs) (by omega)
    · rw [RoundForm.restLawAux_terminal _ _ _ _ hs, RoundForm.restLawAux_terminal _ _ _ _ hs]
  | succ k ih =>
    intro s hk
    cases hs : M.terminal s
    · simp only [RoundForm.restLawAux, hs, Bool.false_eq_true, ↓reduceIte]
      refine FinDist.toFinsupp_bind_congr _ fun y hy => ?_
      have hy' := limitI_stepLaw_rank_lt hF hπ hν hs hy
      rw [FinDist.toFinsupp_map, FinDist.toFinsupp_map]
      exact congrArg _ (ih y (by omega))
    · rw [RoundForm.restLawAux_terminal _ _ _ _ hs, RoundForm.restLawAux_terminal _ _ _ _ hs]

/-- Every bound at least the rank gives the law of the plays.

* `[IsOrderedRing K]`, `[Nontrivial K]`: sums and products in `K` respect the order; `K` has at
  least two elements
* `π`: an element of `St → FinDist K Ar`
* `ν`: the joint law of the humans at each state (implicit)
* `k`: the number of branches
* `s`: the start state
* `hF`, `hπ`, `hν`: `M.WF`; `IsPolicy M.robotMenu π`; `M.IsJoint ν`
* `n`: the number of humans
* `K`: the scalars
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions and the goal labels
  (implicit)
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of a probability
* `M`: the model

The result is for every `k` and `s` with `M.rank s ≤ k`,
`(M.restLawAux π ν k s).toFinsupp = (M.restLaw π ν s).toFinsupp`. -/
theorem limitI_restLawAux_eq_restLaw (hF : M.toRoundForm.WF) (hπ : IsPolicy M.robotMenu π)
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
    · rw [limitI_restLawAux_succ hF hπ hν k s hk, ih s hk]
    · rw [RoundForm.restLaw, hk]

/-- Expectations under the law of the plays do not depend on a bound at least the rank.

* `V`: the values (implicit)
* `[IsOrderedRing K]`, `[Nontrivial K]`, `[AddCommMonoid V]`, `[Module K V]`: sums and products in
  `K` respect the order; `K` has at least two elements; the elements of `V` can be added; vectors
  with scalars
* `π`: an element of `St → FinDist K Ar`
* `ν`: the joint law of the humans at each state (implicit)
* `k`: the number of branches (implicit)
* `s`: the start state (implicit)
* `F`: an element of `List St → V`
* `hF`, `hπ`, `hν`, `hk`: `M.WF`; `IsPolicy M.robotMenu π`; `M.IsJoint ν`; `M.rank s ≤ k`
* `n`: the number of humans
* `K`: the scalars
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions and the goal labels
  (implicit)
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of a probability
* `M`: the model

The result is `(M.restLawAux π ν k s).expect F = (M.restLaw π ν s).expect F`. -/
theorem limitI_expect_restLawAux {V : Type} [AddCommMonoid V] [Module K V]
    (hF : M.toRoundForm.WF) (hπ : IsPolicy M.robotMenu π)
    (hν : M.toRoundForm.IsJoint ν) {k : ℕ} {s : St} (hk : M.rank s ≤ k) (F : List St → V) :
    (M.restLawAux π ν k s).expect F = (M.restLaw π ν s).expect F := by
  rw [← FinDist.expect_toFinsupp, limitI_restLawAux_eq_restLaw hF hπ hν k s hk,
    FinDist.expect_toFinsupp]

/-- Every list charged by the law of the plays is a play.

* `[IsOrderedRing K]`, `[Nontrivial K]`: sums and products in `K` respect the order; `K` has at
  least two elements
* `π`: an element of `St → FinDist K Ar`
* `ν`: the joint law of the humans at each state (implicit)
* `k`: the number of branches
* `s`: the start state
* `rest`: a list of states
* `hF`, `hπ`, `hν`: `M.WF`; `IsPolicy M.robotMenu π`; `M.IsJoint ν`
* `n`: the number of humans
* `K`: the scalars
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions and the goal labels
  (implicit)
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of a probability
* `M`: the model

The result is for every `k`, `s`, `rest` with `M.rank s ≤ k` and `rest` charged, `M.IsPlay s rest`.
-/
theorem limitI_restLawAux_isPlay (hF : M.toRoundForm.WF) (hπ : IsPolicy M.robotMenu π)
    (hν : M.toRoundForm.IsJoint ν) :
    ∀ k s rest, M.rank s ≤ k → (M.restLawAux π ν k s).Charges rest → M.IsPlay s rest
  | 0, s, rest, hk, hc => by
    cases hs : M.terminal s
    · exact absurd (limitI_rank_pos hF hπ hν hs) (by omega)
    · rw [RoundForm.restLawAux_terminal _ _ _ _ hs] at hc
      rw [FinDist.Charges.of_pure hc]
      exact hs
  | k + 1, s, rest, hk, hc => by
    cases hs : M.terminal s
    · simp only [RoundForm.restLawAux, hs, Bool.false_eq_true, ↓reduceIte] at hc
      obtain ⟨y, hy, hc⟩ := FinDist.Charges.of_bind hc
      obtain ⟨rest', hrest', rfl⟩ := FinDist.charges_map_iff.1 hc
      obtain ⟨ar, har, hy₁⟩ := FinDist.Charges.of_bind hy
      obtain ⟨as, has, hy₂⟩ := FinDist.Charges.of_bind hy₁
      have hr := limitI_stepLaw_rank_lt hF hπ hν hs hy
      exact ⟨hs, ⟨ar, (hπ s).1 ar har, as, (hν s hs).2 as has, hy₂⟩,
        limitI_restLawAux_isPlay hF hπ hν k y rest' (by omega) hrest'⟩
    · rw [RoundForm.restLawAux_terminal _ _ _ _ hs] at hc
      rw [FinDist.Charges.of_pure hc]
      exact hs
end FormLevel

/-- **The independence of the two plays in the product**: an expectation under the law of the
product's plays from `(s₁, s₂)` is the iterated expectation over the two components' plays, through
`limitIPadZip`.

* `n`: the number of humans
* `K`: the scalars
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`: those of the first model (implicit)
* `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: those of the second model (implicit)
* `[CommSemiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`, `[Nontrivial K]`: an ordered
  commutative semiring with `0 ≠ 1`
* `M₁`: the first model (implicit)
* `M₂`: the second model (implicit)
* `π₁`: the first model's robot policy (implicit)
* `π₂`: the second model's robot policy (implicit)
* `ν₁`: the first model's joint law of the humans (implicit)
* `ν₂`: the second model's joint law of the humans (implicit)
* `hF₁`: the laws of the form of `M₁` (`M₁.toRoundForm.WF`)
* `hF₂`: the laws of the form of `M₂` (`M₂.toRoundForm.WF`)
* `hπ₁`: `IsPolicy M₁.robotMenu π₁`
* `hπ₂`: `IsPolicy M₂.robotMenu π₂`
* `h₁`: `M₁.IsJoint ν₁`
* `h₂`: `M₂.IsJoint ν₂`
* `s₁`: the first model's start state
* `s₂`: the second model's start state
* `F`: the function of the product's play

The result is the equation of the two expectations. -/
theorem prodStay_expect_restLaw [CommSemiring K] [PartialOrder K] [IsOrderedRing K]
    [Nontrivial K]
    {M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K} {M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K}
    {π₁ : St₁ → FinDist K Ar₁} {π₂ : St₂ → FinDist K Ar₂}
    {ν₁ : St₁ → FinDist K (List Ah₁)} {ν₂ : St₂ → FinDist K (List Ah₂)}
    (hF₁ : M₁.toRoundForm.WF) (hF₂ : M₂.toRoundForm.WF) (hπ₁ : IsPolicy M₁.robotMenu π₁)
    (hπ₂ : IsPolicy M₂.robotMenu π₂) (h₁ : M₁.toRoundForm.IsJoint ν₁)
    (h₂ : M₂.toRoundForm.IsJoint ν₂) (s₁ : St₁) (s₂ : St₂) (F : List (St₁ × St₂) → K) :
    ((M₁.prodStay M₂).restLaw (prodStayPolicy M₁ M₂ π₁ π₂) (prodStayJointLaw M₁ M₂ ν₁ ν₂)
      (s₁, s₂)).expect F
      = (M₁.restLaw π₁ ν₁ s₁).expect fun r₁ => (M₂.restLaw π₂ ν₂ s₂).expect fun r₂ =>
        F (limitIPadZip s₁ s₂ r₁ r₂) := by
  rw [RoundForm.restLaw, prodStay_expect_restLawAux M₁ M₂ π₁ π₂ h₁ h₂]
  have e₂ : ∀ r₁, ((M₂.restLawAux π₂ ν₂ ((M₁.prodStay M₂).rank (s₁, s₂)) s₂).expect fun r₂ =>
      F (limitIPadZip s₁ s₂ r₁ r₂)) = (M₂.restLaw π₂ ν₂ s₂).expect fun r₂ =>
        F (limitIPadZip s₁ s₂ r₁ r₂) := fun r₁ =>
    limitI_expect_restLawAux hF₂ hπ₂ h₂ (by simp [prodStay]) _
  simp only [e₂]
  exact limitI_expect_restLawAux hF₁ hπ₁ h₁ (by simp [prodStay]) _
end RoundModel

/-! ### Hits -/

section Hits
variable {K α β : Type}

/-- **The hit value of a list**: `γ^u` for the first index `u` at which `t` holds, and 0 if it never
holds. On `s :: rest` it is `γ_h^τ`, with `τ` the first time at which the goal holds (`s` is time
0).

* `K`: the scalars
* `α`: the type of the entries
* `[Monoid K]`, `[Zero K]`: powers and a 0
* `γ`: the discount factor `γ_h`
* `t`: the target
* `l`: the list

The result is an element of `K`. -/
def limitIHit [Monoid K] [Zero K] (γ : K) (t : α → Bool) (l : List α) : K :=
  (l.findIdx? t).elim 0 fun u => γ ^ u

/-- The target of a pair of goals: both targets hold.

* `α`, `β`: the types of the entries of the two lists (implicit)
* `t₁`: the first target
* `t₂`: the second target
* `p`: the entry

The result is a Boolean of the pair. -/
def limitIPairT (t₁ : α → Bool) (t₂ : β → Bool) (p : α × β) : Bool := t₁ p.1 && t₂ p.2

/-- The target fails at the start state and at every state of the list but the last.

* `α`: the type of the entries
* `t`: the target

The result is a predicate on the start state and the list. -/
def limitIOnlyLast (t : α → Bool) : α → List α → Prop
  | _, [] => True
  | s, x :: r => t s = false ∧ limitIOnlyLast t x r

/-- The target persists along the list: where it holds, it holds at the next state.

* `α`: the type of the entries
* `t`: the target

The result is a predicate on the start state and the list. -/
def limitIPersists (t : α → Bool) : α → List α → Prop
  | _, [] => True
  | s, x :: r => (t s = true → t x = true) ∧ limitIPersists t x r
variable [Monoid K] [Zero K]

/-- The empty list has the hit value 0.

* `K`: the scalars
* `α`: the type of the entries
* `[Monoid K]`, `[Zero K]`: powers and a 0
* `γ`: the discount factor `γ_h`
* `t`: the target

The result is `limitIHit γ t [] = 0`. -/
@[simp] theorem limitIHit_nil (γ : K) (t : α → Bool) : limitIHit γ t [] = 0 := rfl

/-- A list whose head meets the target has the hit value 1.

* `K`: the scalars
* `α`: the type of the entries
* `[Monoid K]`, `[Zero K]`: powers and a 0
* `γ`: the discount factor `γ_h`
* `t`: the target (implicit)
* `a`: the head (implicit)
* `ha`: `t a = true`
* `l`: the tail

The result is `limitIHit γ t (a :: l) = 1`. -/
theorem limitIHit_cons_true (γ : K) {t : α → Bool} {a : α} (ha : t a = true) (l : List α) :
    limitIHit γ t (a :: l) = 1 := by
  simp [limitIHit, List.findIdx?_cons, ha]

/-- A list whose head misses the target has `γ` times the hit value of its tail.

* `α`: the type of the entries
* `K`: the scalars
* `[MonoidWithZero K]`: powers and a 0
* `γ`: the discount factor `γ_h`
* `t`: the target (implicit)
* `a`: the head (implicit)
* `ha`: `t a = false`
* `l`: the tail

The result is `limitIHit γ t (a :: l) = γ * limitIHit γ t l`. -/
theorem limitIHit_cons_false {K : Type} [MonoidWithZero K] (γ : K) {t : α → Bool} {a : α}
    (ha : t a = false) (l : List α) : limitIHit γ t (a :: l) = γ * limitIHit γ t l := by
  simp only [limitIHit, List.findIdx?_cons, ha, Bool.false_eq_true, ↓reduceIte]
  cases l.findIdx? t with
  | none => simp
  | some u => simp [pow_succ']
end Hits

section HitsMWZ
variable {K α β : Type} [MonoidWithZero K]

/-- The pair hit along a list with a fixed first component.

* `l`: a list
* `K`: the scalars
* `α`, `β`: the types of the entries of the two lists (implicit)
* `[MonoidWithZero K]`: powers and a 0
* `γ`: the discount factor `γ_h`
* `t₁`: the first target
* `t₂`: the second target
* `a`: the fixed first component

The result is for every list `l`, the pair hit along `l.map (a, ·)` is `limitIHit γ t₂ l` if `t₁ a`,
else 0. -/
theorem limitIHit_map_left (γ : K) (t₁ : α → Bool) (t₂ : β → Bool) (a : α) :
    ∀ l : List β, limitIHit γ (limitIPairT t₁ t₂) (l.map fun y => (a, y))
      = if t₁ a then limitIHit γ t₂ l else 0
  | [] => by simp
  | y :: l => by
    cases ha : t₁ a <;> cases hy : t₂ y
    · rw [List.map_cons, limitIHit_cons_false γ (by simp [limitIPairT, ha]),
        limitIHit_map_left γ t₁ t₂ a l]
      simp [ha]
    · rw [List.map_cons, limitIHit_cons_false γ (by simp [limitIPairT, ha]),
        limitIHit_map_left γ t₁ t₂ a l]
      simp [ha]
    · rw [List.map_cons, limitIHit_cons_false γ (by simp [limitIPairT, ha, hy]),
        limitIHit_map_left γ t₁ t₂ a l, limitIHit_cons_false γ hy]
      simp [ha]
    · rw [List.map_cons, limitIHit_cons_true γ (by simp [limitIPairT, ha, hy]),
        limitIHit_cons_true γ hy]
      simp

/-- The pair hit along a list with a fixed second component.

* `l`: the list
* `K`: the scalars
* `α`, `β`: the types of the entries of the two lists (implicit)
* `[MonoidWithZero K]`: powers and a 0
* `γ`: the discount factor `γ_h`
* `t₁`: the first target
* `t₂`: the second target
* `b`: the fixed second component

The result is for every list `l`, the pair hit along `l.map (·, b)` is `limitIHit γ t₁ l` if `t₂ b`,
else 0. -/
theorem limitIHit_map_right (γ : K) (t₁ : α → Bool) (t₂ : β → Bool) (b : β) :
    ∀ l : List α, limitIHit γ (limitIPairT t₁ t₂) (l.map fun x => (x, b))
      = if t₂ b then limitIHit γ t₁ l else 0
  | [] => by simp
  | x :: l => by
    cases hb : t₂ b <;> cases hx : t₁ x
    · rw [List.map_cons, limitIHit_cons_false γ (by simp [limitIPairT, hb]),
        limitIHit_map_right γ t₁ t₂ b l]
      simp [hb]
    · rw [List.map_cons, limitIHit_cons_false γ (by simp [limitIPairT, hb]),
        limitIHit_map_right γ t₁ t₂ b l]
      simp [hb]
    · rw [List.map_cons, limitIHit_cons_false γ (by simp [limitIPairT, hb, hx]),
        limitIHit_map_right γ t₁ t₂ b l, limitIHit_cons_false γ hx]
      simp [hb]
    · rw [List.map_cons, limitIHit_cons_true γ (by simp [limitIPairT, hb, hx]),
        limitIHit_cons_true γ hx]
      simp

/-- **A target met at the last state only**: the hit value is `γ^|r|` or 0.

* `s`: the head of the list
* `r`: a list
* `K`: the scalars
* `α`: the type of the entries
* `[MonoidWithZero K]`: powers and a 0
* `γ`: the discount factor `γ_h`
* `t`: the target

The result is for every `s`, `r` with `limitIOnlyLast t s r`,
`limitIHit γ t (s :: r) = if t (r.getLastD s) then γ ^ r.length else 0`. -/
theorem limitIHit_onlyLast (γ : K) (t : α → Bool) :
    ∀ (s : α) (r : List α), limitIOnlyLast t s r →
      limitIHit γ t (s :: r) = if t (r.getLastD s) then γ ^ r.length else 0
  | s, [], _ => by
    cases hs : t s
    · simp [limitIHit, List.findIdx?_cons, hs]
    · simp [limitIHit_cons_true γ hs, hs]
  | s, x :: r, ⟨hs, hr⟩ => by
    rw [limitIHit_cons_false γ hs, limitIHit_onlyLast γ t x r hr]
    simp only [List.getLastD_cons, List.length_cons]
    split_ifs <;> simp [pow_succ']

/-- **Two targets met at the last states only**: the pair hit along the padded zip is
`γ^max(|r₁|, |r₂|)` where both last states meet their targets, and 0 otherwise.

* `s₁`: a point
* `s₂`: an element of `β`
* `r₁`, `r₂`: a list
* `K`: the scalars
* `α`, `β`: the types of the entries of the two lists (implicit)
* `[MonoidWithZero K]`: powers and a 0
* `γ`: the discount factor `γ_h`
* `t₁`: the first target
* `t₂`: the second target

The result is for every `s₁`, `s₂`, `r₁`, `r₂` with `limitIOnlyLast` for both, the pair hit along
`(s₁, s₂) :: limitIPadZip s₁ s₂ r₁ r₂` is `γ ^ max r₁.length r₂.length` if `t₁` holds at
`r₁.getLastD s₁` and `t₂` at `r₂.getLastD s₂`, and 0 otherwise. -/
theorem limitIHit_padZip_onlyLast (γ : K) (t₁ : α → Bool) (t₂ : β → Bool) :
    ∀ (s₁ : α) (s₂ : β) (r₁ : List α) (r₂ : List β), limitIOnlyLast t₁ s₁ r₁ →
      limitIOnlyLast t₂ s₂ r₂ →
      limitIHit γ (limitIPairT t₁ t₂) ((s₁, s₂) :: limitIPadZip s₁ s₂ r₁ r₂)
        = if t₁ (r₁.getLastD s₁) && t₂ (r₂.getLastD s₂) then γ ^ max r₁.length r₂.length
          else 0
  | s₁, s₂, [], r₂, _, h₂ => by
    have e : (s₁, s₂) :: limitIPadZip s₁ s₂ [] r₂ = (s₂ :: r₂).map fun y => (s₁, y) := by
      simp [limitIPadZip]
    rw [e, limitIHit_map_left, limitIHit_onlyLast γ t₂ s₂ r₂ h₂]
    simp only [List.getLastD_nil, List.length_nil, Nat.zero_max]
    cases t₁ s₁ <;> simp
  | s₁, s₂, x :: r, [], h₁, _ => by
    have e : (s₁, s₂) :: limitIPadZip s₁ s₂ (x :: r) [] =
        (s₁ :: x :: r).map fun y => (y, s₂) := by
      simp [limitIPadZip]
    rw [e, limitIHit_map_right, limitIHit_onlyLast γ t₁ s₁ (x :: r) h₁]
    simp only [List.getLastD_nil, List.length_nil, Nat.max_zero]
    cases t₂ s₂ <;> simp
  | s₁, s₂, x :: r, y :: q, ⟨hs₁, h₁⟩, ⟨_, h₂⟩ => by
    have e : limitIPadZip s₁ s₂ (x :: r) (y :: q) = (x, y) :: limitIPadZip x y r q := by
      simp [limitIPadZip]
    rw [e, limitIHit_cons_false γ (by simp [limitIPairT, hs₁]),
      limitIHit_padZip_onlyLast γ t₁ t₂ x y r q h₁ h₂]
    simp only [List.getLastD_cons, List.length_cons]
    split_ifs <;> simp [pow_succ', Nat.succ_max_succ]

/-- An optional index eliminated into the constant 0 gives 0.

* `K`: the scalars
* `[MonoidWithZero K]`: powers and a 0
* `o`: the optional index

The result is `o.elim 0 (fun _ => 0) = 0`. -/
theorem limitI_elim_zero (o : Option ℕ) : (o.elim (0 : K) fun _ => 0) = 0 := by
  cases o <;> rfl

/-- **Two persistent targets**: the pair hit along the padded zip is `γ^max(u, v)`, with `u` and `v`
the first indices at which the two targets hold, and 0 if one never holds.

* `s₁`: a point
* `s₂`: an element of `β`
* `r₁`, `r₂`: a list
* `K`: the scalars
* `α`, `β`: the types of the entries of the two lists (implicit)
* `[MonoidWithZero K]`: powers and a 0
* `γ`: the discount factor `γ_h`
* `t₁`: the first target
* `t₂`: the second target

The result is for every `s₁`, `s₂`, `r₁`, `r₂` with `limitIPersists` for both, the pair hit along
`(s₁, s₂) :: limitIPadZip s₁ s₂ r₁ r₂` is the two first indices eliminated into `γ ^ max u v`. -/
theorem limitIHit_padZip_persists (γ : K) (t₁ : α → Bool) (t₂ : β → Bool) :
    ∀ (s₁ : α) (s₂ : β) (r₁ : List α) (r₂ : List β), limitIPersists t₁ s₁ r₁ →
      limitIPersists t₂ s₂ r₂ →
      limitIHit γ (limitIPairT t₁ t₂) ((s₁, s₂) :: limitIPadZip s₁ s₂ r₁ r₂)
        = ((s₁ :: r₁).findIdx? t₁).elim 0 fun u =>
          ((s₂ :: r₂).findIdx? t₂).elim 0 fun v => γ ^ max u v
  | s₁, s₂, [], r₂, _, _ => by
    have e : (s₁, s₂) :: limitIPadZip s₁ s₂ [] r₂ = (s₂ :: r₂).map fun y => (s₁, y) := by
      simp [limitIPadZip]
    rw [e, limitIHit_map_left]
    cases h1 : t₁ s₁
    · simp [List.findIdx?_cons, h1]
    · simp [List.findIdx?_cons, h1, limitIHit]
  | s₁, s₂, x :: r, [], _, _ => by
    have e : (s₁, s₂) :: limitIPadZip s₁ s₂ (x :: r) [] =
        (s₁ :: x :: r).map fun y => (y, s₂) := by
      simp [limitIPadZip]
    rw [e, limitIHit_map_right]
    have f₂ : [s₂].findIdx? t₂ = if t₂ s₂ then some 0 else none := by
      simp [List.findIdx?_cons]
    rw [f₂]
    cases h2 : t₂ s₂
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.elim_none, limitI_elim_zero]
    · simp only [↓reduceIte, Option.elim_some, Nat.max_zero]
      rfl
  | s₁, s₂, x :: r, y :: q, ⟨p₁, h₁⟩, ⟨p₂, h₂⟩ => by
    have e : limitIPadZip s₁ s₂ (x :: r) (y :: q) = (x, y) :: limitIPadZip x y r q := by
      simp [limitIPadZip]
    rw [e, List.findIdx?_cons (xs := x :: r), List.findIdx?_cons (xs := y :: q)]
    cases a₁ : t₁ s₁ <;> cases a₂ : t₂ s₂
    · rw [limitIHit_cons_false γ (by simp [limitIPairT, a₁]),
        limitIHit_padZip_persists γ t₁ t₂ x y r q h₁ h₂]
      simp only [Bool.false_eq_true, ↓reduceIte]
      generalize (x :: r).findIdx? t₁ = f₁
      generalize (y :: q).findIdx? t₂ = f₂
      cases f₁ <;> cases f₂ <;> simp [pow_succ', Nat.succ_max_succ]
    · have b₂ : (y :: q).findIdx? t₂ = some 0 := by simp [List.findIdx?_cons, p₂ a₂]
      rw [limitIHit_cons_false γ (by simp [limitIPairT, a₁]),
        limitIHit_padZip_persists γ t₁ t₂ x y r q h₁ h₂, b₂]
      simp only [Bool.false_eq_true, ↓reduceIte, Option.elim_some, Nat.max_zero]
      generalize (x :: r).findIdx? t₁ = f₁
      cases f₁ <;> simp [pow_succ']
    · have b₁ : (x :: r).findIdx? t₁ = some 0 := by simp [List.findIdx?_cons, p₁ a₁]
      rw [limitIHit_cons_false γ (by simp [limitIPairT, a₂]),
        limitIHit_padZip_persists γ t₁ t₂ x y r q h₁ h₂, b₁]
      simp only [Bool.false_eq_true, ↓reduceIte, Option.elim_some, Nat.zero_max]
      generalize (y :: q).findIdx? t₂ = f₂
      cases f₂ <;> simp [pow_succ']
    · rw [limitIHit_cons_true γ (by simp [limitIPairT, a₁, a₂])]
      simp
end HitsMWZ

/-- A constant factor on the right comes out of the expectation.

* `K`: the scalars
* `α`: the type of the entries
* `[Semiring K]`: the arithmetic of the weights
* `d`: the finite law
* `f`: the function
* `c`: the constant

The result is `E_d[f · c] = E_d[f] · c`. -/
theorem limitI_expect_mul_right {K α : Type} [Semiring K] (d : FinDist K α) (f : α → K) (c : K) :
    (d.expect fun a => f a * c) = d.expect f * c := by
  simp only [FinDist.expect, smul_eq_mul, ← List.sum_map_mul_right, mul_assoc]

/-- A constant factor on the left comes out of the expectation.

* `K`: the scalars
* `α`: the type of the entries
* `[CommSemiring K]`: commutative arithmetic of the weights
* `d`: the finite law
* `f`: the function
* `c`: the constant

The result is `E_d[c · f] = c · E_d[f]`. -/
theorem limitI_expect_mul_left {K α : Type} [CommSemiring K] (d : FinDist K α) (f : α → K)
    (c : K) : (d.expect fun a => c * f a) = c * d.expect f := by
  simp only [FinDist.expect, smul_eq_mul, ← List.sum_map_mul_left, mul_left_comm]

/-- The sum over the product of two lists of a product of functions of the components is the product
of the sums.

* `K`: the scalars
* `α`, `β`: the types of the entries of the two lists (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `l₁`: the first list
* `l₂`: the second list
* `f`: the function of the first component
* `g`: the function of the second component

The result is `∑_{(a, b)} f a · g b = (∑_a f a) (∑_b g b)`. -/
theorem limitI_sum_product {K α β : Type} [Semiring K] (l₁ : List α) (l₂ : List β)
    (f : α → K) (g : β → K) :
    ((l₁.product l₂).map fun p => f p.1 * g p.2).sum = (l₁.map f).sum * (l₂.map g).sum := by
  induction l₁ with
  | nil => simp [List.product]
  | cons a l ih =>
    simp only [List.product, List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
      List.map_cons, List.sum_cons, add_mul] at ih ⊢
    rw [← ih, ← List.sum_map_mul_left]
    rfl

/-- **Goals that are sets of terminal states**: every listed goal of every human holds at terminal
states only.

* `K`: the scalars
* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions and the goal labels
  (implicit)
* `M`: the model

The result is a proposition. -/
def RoundModel.GoalsTerminal {K : Type} {n : ℕ} {St Ar Ah Γ : Type}
    (M : RoundModel n St Ar Ah Γ K) : Prop :=
  ∀ h, ∀ g ∈ M.goals h, ∀ s, M.target g s = true → M.terminal s = true

/-- Along a play, a goal of terminal states holds at the last state only.

* `s`: the start state
* `r`: a list of states
* `K`: the scalars
* `[Zero K]`: the weight 0
* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions and the goal labels
  (implicit)
* `M`: the model
* `hM`: `M.GoalsTerminal`
* `h`: the human (implicit)
* `g`: the goal label (implicit)
* `hg`: `g ∈ M.goals h`

The result is `limitIOnlyLast (M.target g) s r`. -/
theorem limitI_onlyLast_of_isPlay {K : Type} [Zero K] {n : ℕ} {St Ar Ah Γ : Type}
    {M : RoundModel n St Ar Ah Γ K} (hM : M.GoalsTerminal) {h : Fin n} {g : Γ}
    (hg : g ∈ M.goals h) : ∀ s r, M.IsPlay s r → limitIOnlyLast (M.target g) s r
  | _, [], _ => trivial
  | s, x :: r, ⟨hs, _, hr⟩ => by
    refine ⟨?_, limitI_onlyLast_of_isPlay hM hg x r hr⟩
    cases ht : M.target g s
    · rfl
    · exact absurd (hM h g hg s ht) (by simp [hs])

/-- Along a play, an absorbing goal persists.

* `s`: the start state
* `r`: a list of states
* `K`: the scalars
* `[Zero K]`: the weight 0
* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions and the goal labels
  (implicit)
* `M`: the model
* `hM`: `M.GoalsAbsorbing`
* `h`: the human (implicit)
* `g`: the goal label (implicit)
* `hg`: `g ∈ M.goals h`

The result is `limitIPersists (M.target g) s r`. -/
theorem limitI_persists_of_isPlay {K : Type} [Zero K] {n : ℕ} {St Ar Ah Γ : Type}
    {M : RoundModel n St Ar Ah Γ K} (hM : M.GoalsAbsorbing) {h : Fin n} {g : Γ}
    (hg : g ∈ M.goals h) : ∀ s r, M.IsPlay s r → limitIPersists (M.target g) s r
  | _, [], _ => trivial
  | s, x :: r, ⟨hs, ⟨ar, har, as, has, hx⟩, hr⟩ =>
    ⟨fun ht => hM h g hg s ht hs ar har as has x hx, limitI_persists_of_isPlay hM hg x r hr⟩

/-! ### The capability as the expectation of the hit value -/

section Capability
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **The capability of a goal**: the expectation, under the robot's policy and the believed
behaviour given the goal, of the hit value of the play from `s`: `E[γ_h^τ]`, with 0 where the goal
is never met (it agrees with `paperC`, by definition).

* `K`: the scalars
* `[Field K]`: the arithmetic of a field
* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions and the goal labels
  (implicit)
* `γ`: the discount factor `γ_h`
* `M`: the model
* `πr`: the robot's policy
* `h`: the human
* `g`: the goal label
* `s`: the start state

The result is an element of `K`. -/
def limitICap {n : ℕ} {St Ar Ah Γ : Type} (γ : K) (M : RoundModel n St Ar Ah Γ K)
    (πr : St → FinDist K Ar) (h : Fin n) (g : Γ) (s : St) : K :=
  (M.restLaw πr (M.cond h g) s).expect fun rest => limitIHit γ (M.target g) (s :: rest)

/-- **The count of a human**: `∑_g C(g)^ζ` over the human's listed goals, for a natural exponent
(`2^I` of equation (2), in log-free form).

* `K`: the scalars
* `[Field K]`: the arithmetic of a field
* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions and the goal labels
  (implicit)
* `γ`: the discount factor `γ_h`
* `ζ`: the exponent `ζ`, a natural number
* `M`: the model
* `πr`: the robot's policy
* `h`: the human
* `s`: the start state

The result is an element of `K`. -/
def limitICount {n : ℕ} {St Ar Ah Γ : Type} (γ : K) (ζ : ℕ) (M : RoundModel n St Ar Ah Γ K)
    (πr : St → FinDist K Ar) (h : Fin n) (s : St) : K :=
  ((M.goals h).map fun g => limitICap γ M πr h g s ^ ζ).sum

/-- The laws that the capability reads: the form's laws, a robot policy on the menus, and a joint
law of the humans as the believed behaviour under every listed goal of `h`. No coverage (G1) is
asked.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: a field with a linear order
* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions and the goal labels
  (implicit)
* `M`: the model
* `πr`: the robot's policy
* `h`: the human

The result is a proposition. -/
def RoundModel.FormAdm {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K)
    (πr : St → FinDist K Ar) (h : Fin n) : Prop :=
  M.toRoundForm.WF ∧ IsPolicy M.robotMenu πr ∧ ∀ g ∈ M.goals h, M.toRoundForm.IsJoint (M.cond h g)
variable {n : ℕ} {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}

/-- **The capability of a pair of goals in the product** is the iterated expectation over the two
plays of the pair hit along their padded zip.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `n`: the number of humans
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`: those of the first model (implicit)
* `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: those of the second model (implicit)
* `M₁`: the first model (implicit)
* `M₂`: the second model (implicit)
* `π₁`: the first model's robot policy (implicit)
* `π₂`: the second model's robot policy (implicit)
* `h`: the human (implicit)
* `hA₁`: `M₁.FormAdm π₁ h`
* `hA₂`: `M₂.FormAdm π₂ h`
* `g₁`: a goal label of the first model (implicit)
* `g₂`: a goal label of the second model (implicit)
* `hg₁`: `g₁ ∈ M₁.goals h`
* `hg₂`: `g₂ ∈ M₂.goals h`
* `γ`: the discount factor `γ_h`
* `s₁`: the first model's start state
* `s₂`: the second model's start state

The result is the equation. -/
theorem limitICap_prodStay {M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K}
    {M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K} {π₁ : St₁ → FinDist K Ar₁} {π₂ : St₂ → FinDist K Ar₂}
    {h : Fin n} (hA₁ : M₁.FormAdm π₁ h) (hA₂ : M₂.FormAdm π₂ h) {g₁ : Γ₁} {g₂ : Γ₂}
    (hg₁ : g₁ ∈ M₁.goals h) (hg₂ : g₂ ∈ M₂.goals h) (γ : K) (s₁ : St₁) (s₂ : St₂) :
    limitICap γ (M₁.prodStay M₂) (RoundModel.prodStayPolicy M₁ M₂ π₁ π₂) h (g₁, g₂) (s₁, s₂)
      = (M₁.restLaw π₁ (M₁.cond h g₁) s₁).expect fun r₁ =>
        (M₂.restLaw π₂ (M₂.cond h g₂) s₂).expect fun r₂ =>
          limitIHit γ (limitIPairT (M₁.target g₁) (M₂.target g₂))
            ((s₁, s₂) :: limitIPadZip s₁ s₂ r₁ r₂) :=
  RoundModel.prodStay_expect_restLaw hA₁.1 hA₂.1 hA₁.2.1 hA₂.2.1 (hA₁.2.2 g₁ hg₁)
    (hA₂.2.2 g₂ hg₂) s₁ s₂ _

/-- A list charged by the law of the plays under a listed goal is a play.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions and the goal labels
  (implicit)
* `M`: the model
* `π`: the robot's policy (implicit)
* `h`: the human (implicit)
* `hA`: `M.FormAdm π h`
* `g`: the goal label (implicit)
* `hg`: `g ∈ M.goals h`
* `s`: the start state (implicit)
* `p`: the entry of the law of the plays (implicit)
* `hp`: `p ∈ (M.restLaw π (M.cond h g) s).entries`
* `hp0`: `p.2 ≠ 0`

The result is `M.IsPlay s p.1`. -/
theorem limitI_charges_isPlay {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ K}
    {π : St → FinDist K Ar} {h : Fin n} (hA : M.FormAdm π h) {g : Γ} (hg : g ∈ M.goals h)
    {s : St} {p : List St × K} (hp : p ∈ (M.restLaw π (M.cond h g) s).entries) (hp0 : p.2 ≠ 0) :
    M.IsPlay s p.1 :=
  RoundModel.limitI_restLawAux_isPlay hA.1 hA.2.1 (hA.2.2 g hg) _ s p.1 le_rfl ⟨p.2, hp, hp0⟩

/-- **Plan task 3.11 (b), per pair of goals**: for goals that are sets of terminal states and plays
from `s₁`, `s₂` of the lengths `T₁`, `T₂`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `n`: the number of humans
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`: those of the first model (implicit)
* `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: those of the second model (implicit)
* `M₁`: the first model (implicit)
* `M₂`: the second model (implicit)
* `π₁`: the first model's robot policy (implicit)
* `π₂`: the second model's robot policy (implicit)
* `h`: the human (implicit)
* `hA₁`: `M₁.FormAdm π₁ h`
* `hA₂`: `M₂.FormAdm π₂ h`
* `hT₁`: `M₁.GoalsTerminal`
* `hT₂`: `M₂.GoalsTerminal`
* `s₁`: the first model's start state (implicit)
* `s₂`: the second model's start state (implicit)
* `T₁`: the length of the plays from `s₁` (implicit)
* `T₂`: the length of the plays from `s₂` (implicit)
* `hL₁`: `∀ (r : List St₁), M₁.IsPlay s₁ r → r.length = T₁`
* `hL₂`: `∀ (r : List St₂), M₂.IsPlay s₂ r → r.length = T₂`
* `g₁`: a goal label of the first model (implicit)
* `g₂`: a goal label of the second model (implicit)
* `hg₁`: `g₁ ∈ M₁.goals h`
* `hg₂`: `g₂ ∈ M₂.goals h`
* `γ`: the discount factor `γ_h`

The result is `C(g₁, g₂)(s₁, s₂) · γ^min(T₁, T₂) = C(g₁)(s₁) · C(g₂)(s₂)`. -/
theorem limitICap_prodStay_terminal {M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K}
    {M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K} {π₁ : St₁ → FinDist K Ar₁} {π₂ : St₂ → FinDist K Ar₂}
    {h : Fin n} (hA₁ : M₁.FormAdm π₁ h) (hA₂ : M₂.FormAdm π₂ h) (hT₁ : M₁.GoalsTerminal)
    (hT₂ : M₂.GoalsTerminal) {s₁ : St₁} {s₂ : St₂} {T₁ T₂ : ℕ}
    (hL₁ : ∀ r, M₁.IsPlay s₁ r → r.length = T₁) (hL₂ : ∀ r, M₂.IsPlay s₂ r → r.length = T₂)
    {g₁ : Γ₁} {g₂ : Γ₂} (hg₁ : g₁ ∈ M₁.goals h) (hg₂ : g₂ ∈ M₂.goals h) (γ : K) :
    limitICap γ (M₁.prodStay M₂) (RoundModel.prodStayPolicy M₁ M₂ π₁ π₂) h (g₁, g₂) (s₁, s₂)
      * γ ^ min T₁ T₂ = limitICap γ M₁ π₁ h g₁ s₁ * limitICap γ M₂ π₂ h g₂ s₂ := by
  rw [limitICap_prodStay hA₁ hA₂ hg₁ hg₂, ← limitI_expect_mul_right, limitICap,
    ← limitI_expect_mul_right]
  refine FinDist.expect_congr _ _ _ fun p₁ hp₁ hp₁0 => ?_
  have hP₁ := limitI_charges_isPlay hA₁ hg₁ hp₁ hp₁0
  rw [← limitI_expect_mul_right, limitICap, ← limitI_expect_mul_left]
  refine FinDist.expect_congr _ _ _ fun p₂ hp₂ hp₂0 => ?_
  have hP₂ := limitI_charges_isPlay hA₂ hg₂ hp₂ hp₂0
  rw [limitIHit_padZip_onlyLast γ _ _ s₁ s₂ p₁.1 p₂.1
      (limitI_onlyLast_of_isPlay hT₁ hg₁ s₁ p₁.1 hP₁)
      (limitI_onlyLast_of_isPlay hT₂ hg₂ s₂ p₂.1 hP₂),
    limitIHit_onlyLast γ _ s₁ p₁.1 (limitI_onlyLast_of_isPlay hT₁ hg₁ s₁ p₁.1 hP₁),
    limitIHit_onlyLast γ _ s₂ p₂.1 (limitI_onlyLast_of_isPlay hT₂ hg₂ s₂ p₂.1 hP₂),
    hL₁ _ hP₁, hL₂ _ hP₂]
  cases M₁.target g₁ (p₁.1.getLastD s₁) <;> cases M₂.target g₂ (p₂.1.getLastD s₂) <;>
    simp only [Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
      zero_mul, mul_zero]
  rw [← pow_add, ← pow_add]
  congr 1
  omega

/-- **Plan task 3.11 (b), log-free, over an ordered field**: for goals that are sets of terminal
states and every play from `sⁱ` of length `T_i`, the count of the product times `γ^(ζ min(T₁, T₂))`
is the product of the counts.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `n`: the number of humans
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`: those of the first model (implicit)
* `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: those of the second model (implicit)
* `M₁`: the first model (implicit)
* `M₂`: the second model (implicit)
* `π₁`: the first model's robot policy (implicit)
* `π₂`: the second model's robot policy (implicit)
* `h`: the human (implicit)
* `hA₁`: `M₁.FormAdm π₁ h`
* `hA₂`: `M₂.FormAdm π₂ h`
* `hT₁`: `M₁.GoalsTerminal`
* `hT₂`: `M₂.GoalsTerminal`
* `s₁`: the first model's start state (implicit)
* `s₂`: the second model's start state (implicit)
* `T₁`: the length of the plays from `s₁` (implicit)
* `T₂`: the length of the plays from `s₂` (implicit)
* `hL₁`: `∀ (r : List St₁), M₁.IsPlay s₁ r → r.length = T₁`
* `hL₂`: `∀ (r : List St₂), M₂.IsPlay s₂ r → r.length = T₂`
* `γ`: the discount factor `γ_h`
* `ζ`: the exponent `ζ`

The result is `S(s₁, s₂) · γ^(ζ min(T₁, T₂)) = S(s₁) · S(s₂)`. -/
theorem limitICount_prodStay_terminal {M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K}
    {M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K} {π₁ : St₁ → FinDist K Ar₁} {π₂ : St₂ → FinDist K Ar₂}
    {h : Fin n} (hA₁ : M₁.FormAdm π₁ h) (hA₂ : M₂.FormAdm π₂ h) (hT₁ : M₁.GoalsTerminal)
    (hT₂ : M₂.GoalsTerminal) {s₁ : St₁} {s₂ : St₂} {T₁ T₂ : ℕ}
    (hL₁ : ∀ r, M₁.IsPlay s₁ r → r.length = T₁) (hL₂ : ∀ r, M₂.IsPlay s₂ r → r.length = T₂)
    (γ : K) (ζ : ℕ) :
    limitICount γ ζ (M₁.prodStay M₂) (RoundModel.prodStayPolicy M₁ M₂ π₁ π₂) h (s₁, s₂)
      * γ ^ (ζ * min T₁ T₂) = limitICount γ ζ M₁ π₁ h s₁ * limitICount γ ζ M₂ π₂ h s₂ := by
  unfold limitICount
  rw [← limitI_sum_product, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun G hG => ?_)
  obtain ⟨hg₁, hg₂⟩ := List.mem_product.1 hG
  rw [mul_comm ζ, pow_mul, ← mul_pow,
    limitICap_prodStay_terminal hA₁ hA₂ hT₁ hT₂ hL₁ hL₂ hg₁ hg₂, mul_pow]
end Capability

section Bounds

/-- With `γ ≥ 0` a hit value is nonnegative.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `α`: the type of the entries
* `γ`: the discount factor `γ_h` (implicit)
* `hγ`: `0 ≤ γ`
* `t`: the target
* `l`: the list

The result is `0 ≤ limitIHit γ t l`. -/
theorem limitIHit_nonneg {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {α : Type} {γ : K}
    (hγ : 0 ≤ γ) (t : α → Bool) (l : List α) :
    0 ≤ limitIHit γ t l := by
  unfold limitIHit
  cases l.findIdx? t with
  | none => exact le_refl _
  | some u => exact pow_nonneg hγ u

/-- Under nonnegative weights the expectation of a nonnegative function is nonnegative.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `α`: the type of the entries
* `d`: the finite law (implicit)
* `hd`: `d.NonNeg`
* `f`: the function (implicit)
* `hf`: `∀ (a : α), 0 ≤ f a`

The result is `0 ≤ d.expect f`. -/
theorem limitI_expect_nonneg {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {α : Type} {d : FinDist K α}
    (hd : d.NonNeg) {f : α → K}
    (hf : ∀ a, 0 ≤ f a) : 0 ≤ d.expect f := by
  unfold FinDist.expect
  refine List.sum_nonneg fun z hz => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
  rw [smul_eq_mul]
  exact mul_nonneg (hd p hp) (hf p.1)
variable {n : ℕ} {St Ar Ah Γ St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}

/-- With `γ ≥ 0` a capability is nonnegative.

* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions and the goal labels
  (implicit)
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `M`: the model
* `π`: the robot's policy (implicit)
* `h`: the human (implicit)
* `hA`: `M.FormAdm π h`
* `g`: the goal label (implicit)
* `hg`: `g ∈ M.goals h`
* `γ`: the discount factor `γ_h` (implicit)
* `hγ`: `0 ≤ γ`
* `s`: the start state

The result is `0 ≤ limitICap γ M π h g s`. -/
theorem limitICap_nonneg {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {M : RoundModel n St Ar Ah Γ K}
    {π : St → FinDist K Ar} {h : Fin n} (hA : M.FormAdm π h) {g : Γ} (hg : g ∈ M.goals h)
    {γ : K} (hγ : 0 ≤ γ) (s : St) :
    0 ≤ limitICap γ M π h g s :=
  limitI_expect_nonneg (RoundModel.limitI_restLawAux_isProb hA.1 hA.2.1 (hA.2.2 g hg) _ s).1
    fun _ => limitIHit_nonneg hγ _ _

/-! ### (a): persistent goals -/

/-- The sum of a constant over a list is the length times the constant.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `α`: the type of the entries
* `l`: the list
* `c`: the constant

The result is `∑_{x ∈ l} c = |l| · c`. -/
theorem limitI_sum_const {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {α : Type} (l : List α) (c : K) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp; ring

/-- Under nonnegative weights the expectation is monotone in the function, compared at the charged
points.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `α`: the type of the entries
* `d`: the finite law (implicit)
* `hd`: `d.NonNeg`
* `f`: the smaller function (implicit)
* `g`: the larger function (implicit)
* `h`: the human

The result is `d.expect f ≤ d.expect g`. -/
theorem limitI_expect_mono {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {α : Type} {d : FinDist K α}
    (hd : d.NonNeg) {f g : α → K}
    (h : ∀ p ∈ d.entries, p.2 ≠ 0 → f p.1 ≤ g p.1) : d.expect f ≤ d.expect g := by
  unfold FinDist.expect
  refine List.sum_le_sum fun p hp => ?_
  simp only [smul_eq_mul]
  by_cases hw : p.2 = 0
  · simp [hw]
  · exact mul_le_mul_of_nonneg_left (h p hp hw) (hd p hp)

/-- Under a probability a constant added to the function is added to the expectation.

* `α`: the type of the entries
* `d`: the finite law (implicit)
* `hd`: `d.IsProb`
* `f`: the function
* `c`: the constant

The result is `E_d[f + c] = E_d[f] + c`. -/
theorem limitI_expect_add_const {α : Type} {d : FinDist ℝ α} (hd : d.IsProb) (f : α → ℝ)
    (c : ℝ) : (d.expect fun a => f a + c) = d.expect f + c := by
  rw [FinDist.expect_add_fun]
  congr 1
  have h1 := hd.2
  rw [FinDist.mass_eq_expect] at h1
  calc (d.expect fun _ => c) = d.expect fun _ => c * 1 := by simp
    _ = c * d.expect fun _ => 1 := limitI_expect_mul_left _ _ _
    _ = c := by rw [h1, mul_one]

/-- **`a^ζ − b^ζ ≤ ζ (a − b)`** for `0 ≤ b ≤ a ≤ 1` and `ζ ≥ 1` (by Bernoulli's inequality).

* `a`: the larger number (implicit)
* `b`: the smaller number (implicit)
* `ζ`: the exponent `ζ` (implicit)
* `hb`: `0 ≤ b`
* `hba`: `b ≤ a`
* `ha`: `a ≤ 1`
* `hζ`: `1 ≤ ζ`

The result is `a ^ ζ - b ^ ζ ≤ ζ * (a - b)`. -/
theorem limitI_rpow_sub_le {a b ζ : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ 1) (hζ : 1 ≤ ζ) :
    a ^ ζ - b ^ ζ ≤ ζ * (a - b) := by
  rcases eq_or_lt_of_le (hb.trans hba) with ha0 | ha0
  · have hb0 : b = 0 := le_antisymm (ha0 ▸ hba) hb
    subst hb0
    rw [← ha0]
    simp
  · have hs : -1 ≤ b / a - 1 := by
      have : 0 ≤ b / a := div_nonneg hb ha0.le
      linarith
    have key := one_add_mul_self_le_rpow_one_add hs hζ
    rw [add_sub_cancel, Real.div_rpow hb ha0.le] at key
    have haζ : 0 < a ^ ζ := Real.rpow_pos_of_pos ha0 ζ
    have h1 : a ^ ζ * (1 + ζ * (b / a - 1)) ≤ b ^ ζ := by
      have := mul_le_mul_of_nonneg_left key haζ.le
      rwa [mul_div_cancel₀ _ haζ.ne'] at this
    have haζa : a ^ ζ ≤ a := by
      have := Real.rpow_le_rpow_of_exponent_ge ha0 ha hζ
      rwa [Real.rpow_one] at this
    have e : a ^ ζ * (1 + ζ * (b / a - 1)) = a ^ ζ - ζ * (a ^ ζ / a) * (a - b) := by
      field_simp
      ring
    rw [e] at h1
    have hq : a ^ ζ / a ≤ 1 := (div_le_one ha0).2 haζa
    have hq0 : 0 ≤ a ^ ζ / a := div_nonneg haζ.le ha0.le
    have hζ0 : 0 ≤ ζ := by linarith
    have : ζ * (a ^ ζ / a) * (a - b) ≤ ζ * (a - b) := by
      have := mul_le_mul_of_nonneg_left hq hζ0
      nlinarith
    linarith

/-- **The bounds on `γ^max(u, v)`** for optional first indices `f₁`, `f₂` at most `H₁`, `H₂`:
`γ^max(u,v) ≥ γ^(u+v)`, `γ^max(u,v) ≤ γ^(u+v) + (1 − γ) min(H₁, H₂)` and
`γ^max(u,v) γ^min(H₁, H₂) ≤ γ^(u+v)`, with 0 where an index is missing.

* `γ`: the discount factor `γ_h` (implicit)
* `hγ0`: `0 ≤ γ`
* `hγ1`: `γ ≤ 1`
* `f₁`: the first optional index
* `f₂`: the second optional index
* `H₁`: a bound on the lengths of the plays from `s₁` (implicit)
* `H₂`: a bound on the lengths of the plays from `s₂` (implicit)
* `hf₁`: `∀ (u : ℕ), f₁ = some u → u ≤ H₁`
* `hf₂`: `∀ (v : ℕ), f₂ = some v → v ≤ H₂`

The result is the conjunction of the three bounds. -/
theorem limitI_pairHit_bounds {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (f₁ f₂ : Option ℕ)
    {H₁ H₂ : ℕ} (hf₁ : ∀ u, f₁ = some u → u ≤ H₁) (hf₂ : ∀ v, f₂ = some v → v ≤ H₂) :
    ((f₁.elim 0 fun u => γ ^ u) * f₂.elim 0 fun v => γ ^ v)
        ≤ (f₁.elim 0 fun u => f₂.elim 0 fun v => γ ^ max u v) ∧
      (f₁.elim 0 fun u => f₂.elim 0 fun v => γ ^ max u v)
        ≤ ((f₁.elim 0 fun u => γ ^ u) * f₂.elim 0 fun v => γ ^ v) + (1 - γ) * min H₁ H₂ ∧
      (f₁.elim 0 fun u => f₂.elim 0 fun v => γ ^ max u v) * γ ^ min H₁ H₂
        ≤ ((f₁.elim 0 fun u => γ ^ u) * f₂.elim 0 fun v => γ ^ v) := by
  have hX : 0 ≤ (1 - γ) * (min H₁ H₂ : ℕ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  cases f₁ with
  | none => simpa using hX
  | some u =>
    cases f₂ with
    | none => simpa using hX
    | some v =>
      have hu := hf₁ u rfl
      have hv := hf₂ v rfl
      simp only [Option.elim_some]
      refine ⟨?_, ?_, ?_⟩
      · rw [← pow_add]
        exact pow_le_pow_of_le_one hγ0 hγ1 (by omega)
      · -- γ^max ≤ γ^(u+v) + (1-γ) min H
        have hm : 1 - γ ^ min u v ≤ (min u v : ℕ) * (1 - γ) := by
          have := one_add_mul_sub_le_pow (a := γ) (by linarith) (min u v)
          linarith
        have e : γ ^ u * γ ^ v = γ ^ max u v * γ ^ min u v := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
        have h1 : γ ^ max u v ≤ 1 := pow_le_one₀ hγ0 hγ1
        have h2 : 0 ≤ γ ^ max u v := pow_nonneg hγ0 _
        have h3 : ((min u v : ℕ) : ℝ) ≤ (min H₁ H₂ : ℕ) := by
          exact_mod_cast (by omega : min u v ≤ min H₁ H₂)
        rw [e]
        have h4 : γ ^ max u v - γ ^ max u v * γ ^ min u v ≤ 1 - γ ^ min u v := by
          have h5 : 0 ≤ 1 - γ ^ min u v := by
            have := pow_le_one₀ hγ0 hγ1 (n := min u v)
            linarith
          nlinarith
        have h6 : ((min u v : ℕ) : ℝ) * (1 - γ) ≤ (1 - γ) * (min H₁ H₂ : ℕ) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left h3 (by linarith)
        push_cast at h6 hm ⊢
        linarith
      · rw [← pow_add, ← pow_add]
        exact pow_le_pow_of_le_one hγ0 hγ1 (by omega)

/-- With `0 ≤ γ ≤ 1` a hit value is at most 1.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `α`: the type of the entries
* `γ`: the discount factor `γ_h` (implicit)
* `hγ0`: `0 ≤ γ`
* `hγ1`: `γ ≤ 1`
* `t`: the target
* `l`: the list

The result is `limitIHit γ t l ≤ 1`. -/
theorem limitIHit_le_one {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {α : Type} {γ : K} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (t : α → Bool)
    (l : List α) : limitIHit γ t l ≤ 1 := by
  unfold limitIHit
  cases l.findIdx? t with
  | none => exact zero_le_one
  | some u => exact pow_le_one₀ hγ0 hγ1

/-- Under a probability the expectation of a function at most 1 is at most 1.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `α`: the type of the entries
* `d`: the finite law (implicit)
* `hd`: `d.IsProb`
* `f`: the function (implicit)
* `hf`: `∀ (a : α), f a ≤ 1`

The result is `d.expect f ≤ 1`. -/
theorem limitI_expect_le_one {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {α : Type} {d : FinDist K α}
    (hd : d.IsProb) {f : α → K}
    (hf : ∀ a, f a ≤ 1) : d.expect f ≤ 1 := by
  have h1 := hd.2
  rw [FinDist.mass_eq_expect] at h1
  rw [← h1]
  exact limitI_expect_mono hd.1 fun p _ _ => hf p.1

/-- The first index at which a target holds on `s :: r` is at most `|r|`.

* `α`: the type of the entries
* `t`: the target (implicit)
* `s`: the head of the list (implicit)
* `r`: the list of the following states (implicit)
* `u`: the first index (implicit)
* `h`: the human

The result is `u ≤ r.length`. -/
theorem limitI_findIdx_le {α : Type} {t : α → Bool} {s : α} {r : List α} {u : ℕ}
    (h : (s :: r).findIdx? t = some u) : u ≤ r.length := by
  obtain ⟨hlt, _⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  simp at hlt
  omega

/-- The product of two capabilities is the iterated expectation of the product of the hit values.

* `n`: the number of humans
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`: those of the first model (implicit)
* `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: those of the second model (implicit)
* `M₁`: the first model
* `M₂`: the second model
* `π₁`: the first model's robot policy
* `π₂`: the second model's robot policy
* `h`: the human
* `g₁`: a goal label of the first model
* `g₂`: a goal label of the second model
* `γ`: the discount factor `γ_h`
* `s₁`: the first model's start state
* `s₂`: the second model's start state

The result is the equation. -/
theorem limitICap_mul_eq (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ) (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ)
    (π₁ : St₁ → FinDist ℝ Ar₁) (π₂ : St₂ → FinDist ℝ Ar₂) (h : Fin n) (g₁ : Γ₁) (g₂ : Γ₂)
    (γ : ℝ) (s₁ : St₁) (s₂ : St₂) :
    limitICap γ M₁ π₁ h g₁ s₁ * limitICap γ M₂ π₂ h g₂ s₂
      = (M₁.restLaw π₁ (M₁.cond h g₁) s₁).expect fun r₁ =>
        (M₂.restLaw π₂ (M₂.cond h g₂) s₂).expect fun r₂ =>
          limitIHit γ (M₁.target g₁) (s₁ :: r₁) * limitIHit γ (M₂.target g₂) (s₂ :: r₂) := by
  unfold limitICap
  rw [← limitI_expect_mul_right]
  congr 1
  funext r₁
  rw [← limitI_expect_mul_left]

/-- **Plan task 3.11 (a), per pair of goals**: for absorbing goals and plays of lengths at most
`H₁`, `H₂`.

* `n`: the number of humans
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`: those of the first model (implicit)
* `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: those of the second model (implicit)
* `M₁`: the first model (implicit)
* `M₂`: the second model (implicit)
* `π₁`: the first model's robot policy (implicit)
* `π₂`: the second model's robot policy (implicit)
* `h`: the human (implicit)
* `hA₁`: `M₁.FormAdm π₁ h`
* `hA₂`: `M₂.FormAdm π₂ h`
* `hP₁`: `M₁.GoalsAbsorbing`
* `hP₂`: `M₂.GoalsAbsorbing`
* `s₁`: the first model's start state (implicit)
* `s₂`: the second model's start state (implicit)
* `H₁`: a bound on the lengths of the plays from `s₁` (implicit)
* `H₂`: a bound on the lengths of the plays from `s₂` (implicit)
* `hH₁`: `∀ (r : List St₁), M₁.IsPlay s₁ r → r.length ≤ H₁`
* `hH₂`: `∀ (r : List St₂), M₂.IsPlay s₂ r → r.length ≤ H₂`
* `g₁`: a goal label of the first model (implicit)
* `g₂`: a goal label of the second model (implicit)
* `hg₁`: `g₁ ∈ M₁.goals h`
* `hg₂`: `g₂ ∈ M₂.goals h`
* `γ`: the discount factor `γ_h` (implicit)
* `hγ0`: `0 ≤ γ`
* `hγ1`: `γ ≤ 1`

The result is `C¹C² ≤ C(g₁, g₂)`, `C(g₁, g₂) ≤ C¹C² + (1 − γ) min(H₁, H₂)` and
`C(g₁, g₂) γ^min(H₁, H₂) ≤ C¹C²`, with `Cⁱ = C(gᵢ)(sᵢ)` and `C(g₁, g₂)` at `(s₁, s₂)`. -/
theorem limitICap_prodStay_persistent {M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ}
    {M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ} {π₁ : St₁ → FinDist ℝ Ar₁} {π₂ : St₂ → FinDist ℝ Ar₂}
    {h : Fin n} (hA₁ : M₁.FormAdm π₁ h) (hA₂ : M₂.FormAdm π₂ h) (hP₁ : M₁.GoalsAbsorbing)
    (hP₂ : M₂.GoalsAbsorbing) {s₁ : St₁} {s₂ : St₂} {H₁ H₂ : ℕ}
    (hH₁ : ∀ r, M₁.IsPlay s₁ r → r.length ≤ H₁) (hH₂ : ∀ r, M₂.IsPlay s₂ r → r.length ≤ H₂)
    {g₁ : Γ₁} {g₂ : Γ₂} (hg₁ : g₁ ∈ M₁.goals h) (hg₂ : g₂ ∈ M₂.goals h) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) :
    limitICap γ M₁ π₁ h g₁ s₁ * limitICap γ M₂ π₂ h g₂ s₂
        ≤ limitICap γ (M₁.prodStay M₂) (RoundModel.prodStayPolicy M₁ M₂ π₁ π₂) h (g₁, g₂) (s₁, s₂)
      ∧ limitICap γ (M₁.prodStay M₂) (RoundModel.prodStayPolicy M₁ M₂ π₁ π₂) h (g₁, g₂) (s₁, s₂)
        ≤ limitICap γ M₁ π₁ h g₁ s₁ * limitICap γ M₂ π₂ h g₂ s₂ + (1 - γ) * min H₁ H₂
      ∧ limitICap γ (M₁.prodStay M₂) (RoundModel.prodStayPolicy M₁ M₂ π₁ π₂) h (g₁, g₂) (s₁, s₂)
          * γ ^ min H₁ H₂
        ≤ limitICap γ M₁ π₁ h g₁ s₁ * limitICap γ M₂ π₂ h g₂ s₂ := by
  have hd₁ : (M₁.restLaw π₁ (M₁.cond h g₁) s₁).IsProb :=
    RoundModel.limitI_restLawAux_isProb hA₁.1 hA₁.2.1 (hA₁.2.2 g₁ hg₁) _ s₁
  have hd₂ : (M₂.restLaw π₂ (M₂.cond h g₂) s₂).IsProb :=
    RoundModel.limitI_restLawAux_isProb hA₂.1 hA₂.2.1 (hA₂.2.2 g₂ hg₂) _ s₂
  -- the per-trajectory bounds
  have per : ∀ p₁ ∈ (M₁.restLaw π₁ (M₁.cond h g₁) s₁).entries, p₁.2 ≠ 0 →
      ∀ p₂ ∈ (M₂.restLaw π₂ (M₂.cond h g₂) s₂).entries, p₂.2 ≠ 0 →
      let a := limitIHit γ (M₁.target g₁) (s₁ :: p₁.1) * limitIHit γ (M₂.target g₂) (s₂ :: p₂.1)
      let c := limitIHit γ (limitIPairT (M₁.target g₁) (M₂.target g₂))
        ((s₁, s₂) :: limitIPadZip s₁ s₂ p₁.1 p₂.1)
      a ≤ c ∧ c ≤ a + (1 - γ) * min H₁ H₂ ∧ c * γ ^ min H₁ H₂ ≤ a := by
    intro p₁ hp₁ hp₁0 p₂ hp₂ hp₂0
    have hP₁' := limitI_charges_isPlay hA₁ hg₁ hp₁ hp₁0
    have hP₂' := limitI_charges_isPlay hA₂ hg₂ hp₂ hp₂0
    simp only
    rw [limitIHit_padZip_persists γ _ _ s₁ s₂ p₁.1 p₂.1
      (limitI_persists_of_isPlay hP₁ hg₁ s₁ p₁.1 hP₁')
      (limitI_persists_of_isPlay hP₂ hg₂ s₂ p₂.1 hP₂')]
    exact limitI_pairHit_bounds hγ0 hγ1 _ _
      (fun u hu => (limitI_findIdx_le hu).trans (hH₁ _ hP₁'))
      (fun v hv => (limitI_findIdx_le hv).trans (hH₂ _ hP₂'))
  rw [limitICap_prodStay hA₁ hA₂ hg₁ hg₂, limitICap_mul_eq]
  refine ⟨?_, ?_, ?_⟩
  · exact limitI_expect_mono hd₁.1 fun p₁ hp₁ hp₁0 => limitI_expect_mono hd₂.1
      fun p₂ hp₂ hp₂0 => (per p₁ hp₁ hp₁0 p₂ hp₂ hp₂0).1
  · rw [← limitI_expect_add_const hd₁]
    refine limitI_expect_mono hd₁.1 fun p₁ hp₁ hp₁0 => ?_
    rw [← limitI_expect_add_const hd₂]
    exact limitI_expect_mono hd₂.1 fun p₂ hp₂ hp₂0 => (per p₁ hp₁ hp₁0 p₂ hp₂ hp₂0).2.1
  · rw [← limitI_expect_mul_right]
    refine limitI_expect_mono hd₁.1 fun p₁ hp₁ hp₁0 => ?_
    rw [← limitI_expect_mul_right]
    exact limitI_expect_mono hd₂.1 fun p₂ hp₂ hp₂0 => (per p₁ hp₁ hp₁0 p₂ hp₂ hp₂0).2.2

/-- **The defect of (I7)** for an object `I` of individual power: `Δ_I = I(s₁, s₂) − I(s₁) − I(s₂)`,
with `I(s₁, s₂)` the value at the pair in the product that stays (`RoundModel.prodStay`).

* `n`: the number of humans
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`: those of the first model (implicit)
* `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: those of the second model (implicit)
* `I`: the object of individual power
* `M₁`: the first model
* `π₁`: the first model's robot policy
* `M₂`: the second model
* `π₂`: the second model's robot policy
* `h`: the human
* `s₁`: the first model's start state
* `s₂`: the second model's start state

The result is a real number. -/
noncomputable def limitIDefect (I : RoundIPObject ℝ) (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ)
    (π₁ : St₁ → FinDist ℝ Ar₁) (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ) (π₂ : St₂ → FinDist ℝ Ar₂)
    (h : Fin n) (s₁ : St₁) (s₂ : St₂) : ℝ :=
  I.val (M₁.prodStay M₂) (RoundModel.prodStayPolicy M₁ M₂ π₁ π₂) h (s₁, s₂)
    - I.val M₁ π₁ h s₁ - I.val M₂ π₂ h s₂

/-- With `0 ≤ γ ≤ 1` the capability of a pair of goals is at most 1.

* `n`: the number of humans
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`: those of the first model (implicit)
* `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: those of the second model (implicit)
* `M₁`: the first model (implicit)
* `M₂`: the second model (implicit)
* `π₁`: the first model's robot policy (implicit)
* `π₂`: the second model's robot policy (implicit)
* `h`: the human (implicit)
* `hA₁`: `M₁.FormAdm π₁ h`
* `hA₂`: `M₂.FormAdm π₂ h`
* `g₁`: a goal label of the first model (implicit)
* `g₂`: a goal label of the second model (implicit)
* `hg₁`: `g₁ ∈ M₁.goals h`
* `hg₂`: `g₂ ∈ M₂.goals h`
* `γ`: the discount factor `γ_h` (implicit)
* `hγ0`: `0 ≤ γ`
* `hγ1`: `γ ≤ 1`
* `s₁`: the first model's start state
* `s₂`: the second model's start state

The result is `C(g₁, g₂)(s₁, s₂) ≤ 1`. -/
theorem limitICap_prodStay_le_one {M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ}
    {M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ} {π₁ : St₁ → FinDist ℝ Ar₁} {π₂ : St₂ → FinDist ℝ Ar₂}
    {h : Fin n} (hA₁ : M₁.FormAdm π₁ h) (hA₂ : M₂.FormAdm π₂ h) {g₁ : Γ₁} {g₂ : Γ₂}
    (hg₁ : g₁ ∈ M₁.goals h) (hg₂ : g₂ ∈ M₂.goals h) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (s₁ : St₁) (s₂ : St₂) :
    limitICap γ (M₁.prodStay M₂) (RoundModel.prodStayPolicy M₁ M₂ π₁ π₂) h (g₁, g₂) (s₁, s₂)
      ≤ 1 := by
  rw [limitICap_prodStay hA₁ hA₂ hg₁ hg₂]
  exact limitI_expect_le_one
    (RoundModel.limitI_restLawAux_isProb hA₁.1 hA₁.2.1 (hA₁.2.2 _ hg₁) _ s₁) fun _ =>
      limitI_expect_le_one
        (RoundModel.limitI_restLawAux_isProb hA₂.1 hA₂.2.1 (hA₂.2.2 _ hg₂) _ s₂) fun _ =>
          limitIHit_le_one hγ0 hγ1 _ _

/-- With `γ ≥ 0` the capability of a pair of goals is nonnegative.

* `n`: the number of humans
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`: those of the first model (implicit)
* `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: those of the second model (implicit)
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `M₁`: the first model (implicit)
* `M₂`: the second model (implicit)
* `π₁`: the first model's robot policy (implicit)
* `π₂`: the second model's robot policy (implicit)
* `h`: the human (implicit)
* `hA₁`: `M₁.FormAdm π₁ h`
* `hA₂`: `M₂.FormAdm π₂ h`
* `g₁`: a goal label of the first model (implicit)
* `g₂`: a goal label of the second model (implicit)
* `hg₁`: `g₁ ∈ M₁.goals h`
* `hg₂`: `g₂ ∈ M₂.goals h`
* `γ`: the discount factor `γ_h` (implicit)
* `hγ0`: `0 ≤ γ`
* `s₁`: the first model's start state
* `s₂`: the second model's start state

The result is `0 ≤ C(g₁, g₂)(s₁, s₂)`. -/
theorem limitICap_prodStay_nonneg {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K}
    {M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K} {π₁ : St₁ → FinDist K Ar₁} {π₂ : St₂ → FinDist K Ar₂}
    {h : Fin n} (hA₁ : M₁.FormAdm π₁ h) (hA₂ : M₂.FormAdm π₂ h) {g₁ : Γ₁} {g₂ : Γ₂}
    (hg₁ : g₁ ∈ M₁.goals h) (hg₂ : g₂ ∈ M₂.goals h) {γ : K} (hγ0 : 0 ≤ γ)
    (s₁ : St₁) (s₂ : St₂) :
    0 ≤ limitICap γ (M₁.prodStay M₂) (RoundModel.prodStayPolicy M₁ M₂ π₁ π₂) h (g₁, g₂)
      (s₁, s₂) := by
  rw [limitICap_prodStay hA₁ hA₂ hg₁ hg₂]
  exact limitI_expect_nonneg
    (RoundModel.limitI_restLawAux_isProb hA₁.1 hA₁.2.1 (hA₁.2.2 _ hg₁) _ s₁).1 fun _ =>
      limitI_expect_nonneg
        (RoundModel.limitI_restLawAux_isProb hA₂.1 hA₂.2.1 (hA₂.2.2 _ hg₂) _ s₂).1 fun _ =>
          limitIHit_nonneg hγ0 _ _

/-- With `0 ≤ γ ≤ 1` a capability is at most 1.

* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions and the goal labels
  (implicit)
* `M`: the model
* `π`: the robot's policy (implicit)
* `h`: the human (implicit)
* `hA`: `M.FormAdm π h`
* `g`: the goal label (implicit)
* `hg`: `g ∈ M.goals h`
* `γ`: the discount factor `γ_h` (implicit)
* `hγ0`: `0 ≤ γ`
* `hγ1`: `γ ≤ 1`
* `s`: the start state

The result is `limitICap γ M π h g s ≤ 1`. -/
theorem limitICap_le_one {M : RoundModel n St Ar Ah Γ ℝ} {π : St → FinDist ℝ Ar} {h : Fin n}
    (hA : M.FormAdm π h) {g : Γ} (hg : g ∈ M.goals h) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (s : St) : limitICap γ M π h g s ≤ 1 :=
  limitI_expect_le_one (RoundModel.limitI_restLawAux_isProb hA.1 hA.2.1 (hA.2.2 g hg) _ s)
    fun _ => limitIHit_le_one hγ0 hγ1 _ _

/-- (G1) at `s`: a listed goal that holds at `s` has capability 1, so the sum of the `C^ζ` is at
least 1.

* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions and the goal labels
  (implicit)
* `M`: the model
* `π`: the robot's policy (implicit)
* `h`: the human (implicit)
* `hA`: `M.FormAdm π h`
* `s`: the start state (implicit)
* `g`: the goal label (implicit)
* `hg`: `g ∈ M.goals h`
* `hgs`: `M.target g s = true`
* `γ`: the discount factor `γ_h` (implicit)
* `hγ0`: `0 ≤ γ`
* `ζ`: the exponent `ζ`

The result is `1 ≤ ∑_g C(g)(s)^ζ`. -/
theorem limitI_count_ge_one {M : RoundModel n St Ar Ah Γ ℝ} {π : St → FinDist ℝ Ar} {h : Fin n}
    (hA : M.FormAdm π h) {s : St} {g : Γ} (hg : g ∈ M.goals h) (hgs : M.target g s = true)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (ζ : ℝ) :
    1 ≤ ((M.goals h).map fun g => limitICap γ M π h g s ^ ζ).sum := by
  have hc : limitICap γ M π h g s = 1 := by
    unfold limitICap
    simp only [limitIHit_cons_true γ hgs]
    have h1 := (RoundModel.limitI_restLawAux_isProb hA.1 hA.2.1 (hA.2.2 g hg) (M.rank s) s).2
    rw [FinDist.mass_eq_expect] at h1
    exact h1
  refine le_trans (le_of_eq ?_) (List.single_le_sum (fun x hx => ?_) _
    (List.mem_map.2 ⟨g, hg, rfl⟩))
  · rw [hc, Real.one_rpow]
  · obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hx
    exact Real.rpow_nonneg (limitICap_nonneg hA hg' hγ0 s) _

/-- **The sums for absorbing goals**: `S₁ S₂ ≤ S(s₁, s₂)` and `S(s₁, s₂) γ^(ζ min(H₁, H₂)) ≤ S₁ S₂`,
with `S = ∑_g C(g)^ζ` and real `ζ ≥ 0`.

* `n`: the number of humans
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`: those of the first model (implicit)
* `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: those of the second model (implicit)
* `M₁`: the first model (implicit)
* `M₂`: the second model (implicit)
* `π₁`: the first model's robot policy (implicit)
* `π₂`: the second model's robot policy (implicit)
* `h`: the human (implicit)
* `hA₁`: `M₁.FormAdm π₁ h`
* `hA₂`: `M₂.FormAdm π₂ h`
* `hP₁`: `M₁.GoalsAbsorbing`
* `hP₂`: `M₂.GoalsAbsorbing`
* `s₁`: the first model's start state (implicit)
* `s₂`: the second model's start state (implicit)
* `H₁`: a bound on the lengths of the plays from `s₁` (implicit)
* `H₂`: a bound on the lengths of the plays from `s₂` (implicit)
* `hH₁`: `∀ (r : List St₁), M₁.IsPlay s₁ r → r.length ≤ H₁`
* `hH₂`: `∀ (r : List St₂), M₂.IsPlay s₂ r → r.length ≤ H₂`
* `γ`: the discount factor `γ_h` (implicit)
* `hγ0`: `0 ≤ γ`
* `hγ1`: `γ ≤ 1`
* `ζ`: the exponent `ζ` (implicit)
* `hζ`: `0 ≤ ζ`

The result is the conjunction of the two bounds. -/
theorem limitI_count_lower {M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ}
    {M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ} {π₁ : St₁ → FinDist ℝ Ar₁} {π₂ : St₂ → FinDist ℝ Ar₂}
    {h : Fin n} (hA₁ : M₁.FormAdm π₁ h) (hA₂ : M₂.FormAdm π₂ h) (hP₁ : M₁.GoalsAbsorbing)
    (hP₂ : M₂.GoalsAbsorbing) {s₁ : St₁} {s₂ : St₂} {H₁ H₂ : ℕ}
    (hH₁ : ∀ r, M₁.IsPlay s₁ r → r.length ≤ H₁) (hH₂ : ∀ r, M₂.IsPlay s₂ r → r.length ≤ H₂)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    ((M₁.goals h).map fun g => limitICap γ M₁ π₁ h g s₁ ^ ζ).sum
        * ((M₂.goals h).map fun g => limitICap γ M₂ π₂ h g s₂ ^ ζ).sum
      ≤ (((M₁.prodStay M₂).goals h).map fun G => limitICap γ (M₁.prodStay M₂)
          (RoundModel.prodStayPolicy M₁ M₂ π₁ π₂) h G (s₁, s₂) ^ ζ).sum ∧
    (((M₁.prodStay M₂).goals h).map fun G => limitICap γ (M₁.prodStay M₂)
          (RoundModel.prodStayPolicy M₁ M₂ π₁ π₂) h G (s₁, s₂) ^ ζ).sum
        * γ ^ (ζ * (min H₁ H₂ : ℕ))
      ≤ ((M₁.goals h).map fun g => limitICap γ M₁ π₁ h g s₁ ^ ζ).sum
        * ((M₂.goals h).map fun g => limitICap γ M₂ π₂ h g s₂ ^ ζ).sum := by
  rw [← limitI_sum_product]
  refine ⟨List.sum_le_sum fun G hG => ?_, ?_⟩
  · obtain ⟨hg₁, hg₂⟩ := List.mem_product.1 hG
    have b := (limitICap_prodStay_persistent hA₁ hA₂ hP₁ hP₂ hH₁ hH₂ hg₁ hg₂ hγ0 hγ1).1
    rw [← Real.mul_rpow (limitICap_nonneg hA₁ hg₁ hγ0 s₁) (limitICap_nonneg hA₂ hg₂ hγ0 s₂)]
    exact Real.rpow_le_rpow (mul_nonneg (limitICap_nonneg hA₁ hg₁ hγ0 s₁)
      (limitICap_nonneg hA₂ hg₂ hγ0 s₂)) b hζ
  · rw [← List.sum_map_mul_right]
    refine List.sum_le_sum fun G hG => ?_
    obtain ⟨hg₁, hg₂⟩ := List.mem_product.1 hG
    have b := (limitICap_prodStay_persistent hA₁ hA₂ hP₁ hP₂ hH₁ hH₂ hg₁ hg₂ hγ0 hγ1).2.2
    have h0 := limitICap_prodStay_nonneg hA₁ hA₂ hg₁ hg₂ hγ0 s₁ s₂
    show limitICap γ _ _ h (G.1, G.2) (s₁, s₂) ^ ζ * _ ≤ _
    rw [← Real.mul_rpow (limitICap_nonneg hA₁ hg₁ hγ0 s₁) (limitICap_nonneg hA₂ hg₂ hγ0 s₂),
      mul_comm ζ, Real.rpow_mul hγ0, Real.rpow_natCast,
      ← Real.mul_rpow h0 (pow_nonneg hγ0 _)]
    exact Real.rpow_le_rpow (mul_nonneg h0 (pow_nonneg hγ0 _)) b hζ

/-! ### The chains of two states -/

/-- The two-state model with any goals has the laws that the capability reads.

* `goals`: the goal labels of the human
* `h`: the human

The result is `(twoStateModel ℝ goals).FormAdm unitPolicy h`. -/
theorem limitI_twoState_formAdm (goals : List TwoStateGoal) (h : Fin 1) :
    (twoStateModel ℝ goals).FormAdm unitPolicy h :=
  ⟨(twoStateA_wf ℝ).form, twoStateModel_isPolicy goals,
    fun _ _ => (twoStateA_wf ℝ).cond_joint h .both (by simp [twoStateModel])⟩

/-- The capability in the two-state model at `s` is the hit value along `[s, t]`.

* `goals`: the goal labels of the human
* `h`: the human
* `g`: the goal label
* `γ`: the discount factor `γ_h`

The result is
`limitICap γ (twoStateModel ℝ goals) unitPolicy h g s = limitIHit γ (twoStateTarget g) [s, t]`. -/
theorem limitI_twoState_cap (goals : List TwoStateGoal) (h : Fin 1) (g : TwoStateGoal) (γ : ℝ) :
    limitICap γ (twoStateModel ℝ goals) unitPolicy h g .s
      = limitIHit γ (twoStateTarget g) [.s, .t] := by
  unfold limitICap
  rw [twoStateModel_restLaw]
  simp [twoStateModel]

/-- The capability of a pair of goals in the product of two two-state models at `(s, s)` is the pair
hit along `[(s, s), (t, t)]`.

* `goals₁`: the goal labels of the first model
* `goals₂`: the goal labels of the second model
* `h`: the human
* `g₁`: a goal label of the first model (implicit)
* `g₂`: a goal label of the second model (implicit)
* `hg₁`: `g₁ ∈ goals₁`
* `hg₂`: `g₂ ∈ goals₂`
* `γ`: the discount factor `γ_h`

The result is the equation. -/
theorem limitI_twoState_capPair (goals₁ goals₂ : List TwoStateGoal) (h : Fin 1)
    {g₁ g₂ : TwoStateGoal} (hg₁ : g₁ ∈ goals₁) (hg₂ : g₂ ∈ goals₂) (γ : ℝ) :
    limitICap γ ((twoStateModel ℝ goals₁).prodStay (twoStateModel ℝ goals₂))
        (RoundModel.prodStayPolicy (twoStateModel ℝ goals₁) (twoStateModel ℝ goals₂)
          unitPolicy unitPolicy) h (g₁, g₂) (.s, .s)
      = limitIHit γ (limitIPairT (twoStateTarget g₁) (twoStateTarget g₂))
          [(.s, .s), (.t, .t)] := by
  rw [limitICap_prodStay (limitI_twoState_formAdm goals₁ h) (limitI_twoState_formAdm goals₂ h)
    hg₁ hg₂, twoStateModel_restLaw, twoStateModel_restLaw]
  simp [twoStateModel, limitIPadZip]
end Bounds

/-! ### Fans -/

/-- **The states of the fan**: the root, and `node j r`, the state of branch `j` with `r` steps left
to its leaf.

The result is a type. -/
inductive LimitIFanSt where
  /-- the root -/
  | root
  /-- the state of branch `j` with `r` steps left to its leaf (`r = 0`: the leaf)

  * `j`: the branch
  * `r`: the steps left -/
  | node (j r : ℕ)
  deriving DecidableEq

/-- The targets of the fan's goal labels: `none` is the set of all states, `some j` the leaf
`node j 0` of branch `j`.

The result is a Boolean of the label and the state. -/
def limitIFanTarget : Option ℕ → LimitIFanSt → Bool
  | none, _ => true
  | some _, .root => false
  | some j, .node j' r => decide (j' = j) && decide (r = 0)

/-- **The fan of `k` sure branches of length `m + 1`**: the one human chooses a branch `j < k` at
the root, and the play follows it to its leaf `node j 0`. Goal labels: `none` (all states, so (G1)
holds) and `some j` (the leaf of branch `j`), both closed under successors; the believed behaviour
under `some j` chooses branch `j`, under `none` branch 0.

* `K`: the scalars
* `[One K]`: the weight 1 of the point masses
* `k`: the number of branches
* `m`: the length of the branches minus 1

The result is a model with one human, the states `LimitIFanSt`, the human's actions `ℕ` and the goal
labels `Option ℕ`. -/
def limitIFan (K : Type) [One K] (k m : ℕ) : RoundModel 1 LimitIFanSt Unit ℕ (Option ℕ) K where
  terminal x := match x with
    | .root => false
    | .node _ r => decide (r = 0)
  robotMenu _ := [()]
  humanMenu _ _ := List.range k
  trans x _ as := match x with
    | .root => FinDist.pure (.node (as.headD 0) m)
    | .node j r => FinDist.pure (.node j (r - 1))
  rank x := match x with
    | .root => m + 1
    | .node _ r => r
  goals _ := none :: (List.range k).map some
  target := limitIFanTarget
  cond _ g _ := FinDist.pure [g.getD 0]
  joint _ := FinDist.pure [0]
  weight := FinDist.pure .root

/-- The play of branch `j` from a state with `r` steps left: `[node j (r − 1), …, node j 0]`.

* `j`: the branch

The result is a function of `r`, with values the lists of `r` states. -/
def limitIFanTail (j : ℕ) : ℕ → List LimitIFanSt
  | 0 => []
  | r + 1 => .node j r :: limitIFanTail j r

section FanLaws
variable {K : Type} [Semiring K] [PartialOrder K] [IsOrderedRing K]

/-- **The fan lies in the Round domain** when it has a branch.

* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`, `[Nontrivial K]`: an ordered semiring
  with `0 ≠ 1`
* `k`: the number of branches (implicit)
* `hk`: `1 ≤ k`
* `m`: the length of the branches minus 1

The result is `(limitIFan K k m).WF`. -/
theorem limitIFan_wf [Nontrivial K] {k : ℕ} (hk : 1 ≤ k) (m : ℕ) : (limitIFan K k m).WF where
  form :=
    { robotMenu_ok := fun _ _ => ⟨by simp [limitIFan], by simp [limitIFan]⟩
      humanMenu_ok := fun _ _ _ => ⟨by simp [limitIFan]; omega, List.nodup_range⟩
      trans_prob := fun s _ _ _ _ _ => by
        cases s <;> exact FinDist.isProb_pure _
      rank_lt := fun s hs _ _ _ _ s' hc => by
        cases s with
        | root =>
          obtain rfl := FinDist.Charges.of_pure hc
          simp [limitIFan]
        | node j r =>
          obtain rfl := FinDist.Charges.of_pure hc
          simp only [limitIFan, decide_eq_false_iff_not] at hs ⊢
          omega }
  goals_nodup _ := by
    simp only [limitIFan, List.nodup_cons, List.mem_map, List.mem_range, reduceCtorEq,
      and_false, exists_false, not_false_eq_true, true_and]
    exact List.nodup_range.map fun _ _ h => Option.some_injective _ h
  cond_joint h g hg s _ := by
    refine ⟨FinDist.isProb_pure _, fun as has => ?_⟩
    obtain rfl := FinDist.Charges.of_pure has
    refine ⟨rfl, by simp, fun h' a ha => ?_⟩
    have h0 : h'.val = 0 := by omega
    simp only [h0, List.getElem?_cons_zero, Option.some.injEq] at ha
    subst ha
    simp only [limitIFan, List.mem_cons, List.mem_map, List.mem_range] at hg ⊢
    rcases hg with rfl | ⟨j, hj, rfl⟩
    · simp; omega
    · simpa using hj
  joint_joint s _ := by
    refine ⟨FinDist.isProb_pure _, fun as has => ?_⟩
    obtain rfl := FinDist.Charges.of_pure has
    refine ⟨rfl, by simp, fun h' a ha => ?_⟩
    have h0 : h'.val = 0 := by omega
    simp only [h0, List.getElem?_cons_zero, Option.some.injEq] at ha
    subst ha
    simp [limitIFan]; omega
  coverage _ _ := ⟨none, by simp [limitIFan], rfl⟩

/-- `unitPolicy` is a policy of the fan's robot.

* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring
* `k`: the number of branches
* `m`: the length of the branches minus 1

The result is `IsPolicy (limitIFan K k m).robotMenu unitPolicy`. -/
theorem limitIFan_isPolicy (k m : ℕ) :
    IsPolicy (limitIFan K k m).robotMenu (unitPolicy (K := K)) :=
  unitPolicy_isPolicy _ fun _ => rfl

omit [PartialOrder K] [IsOrderedRing K] in
/-- The fan's goals are absorbing.

* `K`: the scalars
* `[Semiring K]`: the arithmetic of the weights
* `k`: the number of branches
* `m`: the length of the branches minus 1

The result is `(limitIFan K k m).GoalsAbsorbing`. -/
theorem limitIFan_absorbing (k m : ℕ) : (limitIFan K k m).GoalsAbsorbing := by
  intro h g _ s hs hst _ _ _ _ s' _
  cases g with
  | none => rfl
  | some j =>
    cases s with
    | root => exact absurd hs (by simp [limitIFan, limitIFanTarget])
    | node j' r =>
      simp only [limitIFan, limitIFanTarget, Bool.and_eq_true, decide_eq_true_eq] at hs
      simp [limitIFan, hs.2] at hst
end FanLaws

section FanLaw
variable {K : Type} [Semiring K]

/-- Binding a point mass applies the kernel at its point.

* `K`: the scalars
* `[Semiring K]`: the arithmetic of the weights
* `α`, `β`: the types of the entries of the two lists (implicit)
* `a`: the point
* `f`: the kernel

The result is `(FinDist.pure a).bind f = f a`. -/
theorem limitI_pure_bind {α β : Type} (a : α) (f : α → FinDist K β) :
    (FinDist.pure a : FinDist K α).bind f = f a := by
  simp only [FinDist.bind, FinDist.pure, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    one_mul, Prod.mk.eta, List.map_id']

/-- From `node j r`, every bound at least `r` gives the point mass at the branch's play, under a
believed behaviour that always chooses `x`.

* `r`, `c`: a natural number
* `K`: the scalars
* `[Semiring K]`: the arithmetic of the weights
* `k`: the number of branches
* `m`: the length of the branches minus 1
* `x`: the branch that the believed behaviour chooses
* `j`: the branch

The result is for every `r` and `c` with `r ≤ c`, the law of the plays for the bound `c` is
`FinDist.pure (limitIFanTail j r)`. -/
theorem limitIFan_restLawAux_node (k m x j : ℕ) :
    ∀ r c, r ≤ c → (limitIFan K k m).restLawAux unitPolicy (fun _ => FinDist.pure [x]) c
      (.node j r) = FinDist.pure (limitIFanTail j r)
  | 0, 0, _ => rfl
  | 0, c + 1, _ => by
    simp [RoundForm.restLawAux, limitIFan, limitIFanTail]
  | r + 1, c + 1, h => by
    have ih := limitIFan_restLawAux_node k m x j r c (by omega)
    have ht : (limitIFan K k m).terminal (.node j (r + 1)) = false := by simp [limitIFan]
    have hs : (limitIFan K k m).stepLaw unitPolicy (fun _ => FinDist.pure [x]) (.node j (r + 1))
        = FinDist.pure (.node j r) := by
      simp [RoundForm.stepLaw, unitPolicy, FinDist.bind, FinDist.pure, limitIFan]
    simp only [RoundForm.restLawAux, ht, Bool.false_eq_true, ↓reduceIte, hs, limitI_pure_bind,
      ih]
    rfl

/-- The play from the root under the goal label `g` is the branch `g.getD 0` to its leaf.

* `K`: the scalars
* `[Semiring K]`: the arithmetic of the weights
* `k`: the number of branches
* `m`: the length of the branches minus 1
* `h`: the human
* `g`: the goal label

The result is `FinDist.pure (limitIFanTail (g.getD 0) (m + 1))`. -/
theorem limitIFan_restLaw (k m : ℕ) (h : Fin 1) (g : Option ℕ) :
    (limitIFan K k m).restLaw unitPolicy ((limitIFan K k m).cond h g) .root
      = FinDist.pure (limitIFanTail (g.getD 0) (m + 1)) := by
  show (limitIFan K k m).restLawAux unitPolicy (fun _ => FinDist.pure [g.getD 0]) (m + 1) .root
    = _
  have ht : (limitIFan K k m).terminal .root = false := rfl
  have hs : (limitIFan K k m).stepLaw unitPolicy (fun _ => FinDist.pure [g.getD 0]) .root
      = FinDist.pure (.node (g.getD 0) m) := by
    simp [RoundForm.stepLaw, unitPolicy, FinDist.bind, FinDist.pure, limitIFan]
  simp only [RoundForm.restLawAux, ht, Bool.false_eq_true, ↓reduceIte, hs, limitI_pure_bind,
    limitIFan_restLawAux_node k m _ _ m m le_rfl]
  rfl
end FanLaw

/-- The first index at which the leaf of branch `i` holds along the play of branch `x` with `r`
steps.

* `r`: a natural number
* `i`: the leaf's branch
* `x`: the branch of the play

The result is for every `r`, `some (r − 1)` if `i = x` and `r ≠ 0`, and `none` otherwise. -/
theorem limitIFan_findIdx_tail (i x : ℕ) :
    ∀ r, (limitIFanTail x r).findIdx? (limitIFanTarget (some i))
      = if i = x ∧ r ≠ 0 then some (r - 1) else none
  | 0 => by simp [limitIFanTail]
  | r + 1 => by
    rw [limitIFanTail, List.findIdx?_cons, limitIFan_findIdx_tail i x r]
    rcases r with _ | r
    · by_cases hix : i = x <;> simp [limitIFanTarget, hix, eq_comm]
    · by_cases hix : i = x <;> simp [limitIFanTarget, hix]

/-- The first index at which a goal holds along the play from the root of branch `x`.

* `g`: the goal label
* `x`: the branch of the play
* `m`: the length of the branches minus 1

The result is `some 0` for `none`, and for `some i` `some (m + 1)` if `i = x`, `none` otherwise. -/
theorem limitIFan_findIdx (g : Option ℕ) (x m : ℕ) :
    (LimitIFanSt.root :: limitIFanTail x (m + 1)).findIdx? (limitIFanTarget g)
      = match g with
        | none => some 0
        | some i => if i = x then some (m + 1) else none := by
  cases g with
  | none => simp [List.findIdx?_cons, limitIFanTarget]
  | some i =>
    rw [List.findIdx?_cons, limitIFan_findIdx_tail]
    by_cases hix : i = x <;> simp [limitIFanTarget, hix]

/-- The fan's targets persist along a branch's play from a state where they fail.

* `r`: a natural number
* `s`: a state of the example
* `g`: the goal label
* `x`: the branch of the play

The result is for every `r` and `s` where the target fails,
`limitIPersists (limitIFanTarget g) s (limitIFanTail x r)`. -/
theorem limitIFan_persists (g : Option ℕ) (x : ℕ) :
    ∀ r s, limitIFanTarget g s = false → limitIPersists (limitIFanTarget g) s (limitIFanTail x r)
    := by
  intro r
  induction r with
  | zero => intro _ _; trivial
  | succ r ih =>
    intro s hs
    refine ⟨fun h => absurd h (by simp [hs]), ?_⟩
    rcases r with _ | r
    · trivial
    · exact ih _ (by cases g <;> simp_all [limitIFanTarget])

/-- The fan's targets persist along a branch's play from the root.

* `g`: the goal label
* `x`: the branch of the play
* `r`: the number of steps of the play

The result is `limitIPersists (limitIFanTarget g) root (limitIFanTail x r)`. -/
theorem limitIFan_persists_root (g : Option ℕ) (x r : ℕ) :
    limitIPersists (limitIFanTarget g) .root (limitIFanTail x r) := by
  cases g with
  | some i => exact limitIFan_persists _ x r _ rfl
  | none =>
    suffices ∀ (s : LimitIFanSt) (l : List LimitIFanSt),
        limitIPersists (limitIFanTarget none) s l from this _ _
    intro s l
    induction l generalizing s with
    | nil => trivial
    | cons a l ih => exact ⟨fun _ => rfl, ih a⟩

section FanReal

/-- The fan with a branch has the laws that the capability reads.

* `k`: the number of branches (implicit)
* `hk`: `1 ≤ k`
* `m`: the length of the branches minus 1
* `h`: the human

The result is `(limitIFan ℝ k m).FormAdm unitPolicy h`. -/
theorem limitIFan_formAdm {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (h : Fin 1) :
    (limitIFan ℝ k m).FormAdm unitPolicy h :=
  ⟨(limitIFan_wf hk m).form, limitIFan_isPolicy k m,
    fun g hg => (limitIFan_wf hk m).cond_joint h g hg⟩

/-- The capabilities at the fan's root: 1 for `none`, `γ^(m + 1)` for a leaf.

* `k`: the number of branches
* `m`: the length of the branches minus 1
* `h`: the human
* `g`: the goal label
* `γ`: the discount factor `γ_h`

The result is
`limitICap γ (limitIFan ℝ k m) unitPolicy h g root = if g = none then 1 else γ ^ (m + 1)`. -/
theorem limitIFan_cap (k m : ℕ) (h : Fin 1) (g : Option ℕ) (γ : ℝ) :
    limitICap γ (limitIFan ℝ k m) unitPolicy h g .root
      = if g = none then 1 else γ ^ (m + 1) := by
  unfold limitICap
  rw [limitIFan_restLaw, FinDist.expect_pure]
  show ((LimitIFanSt.root :: limitIFanTail (g.getD 0) (m + 1)).findIdx?
    (limitIFanTarget g)).elim 0 (fun u => γ ^ u) = _
  rw [limitIFan_findIdx]
  cases g <;> simp

/-- The capability of a pair of goals in the product of the fan with itself at the pair of roots: 1
for `(none, none)`, `γ^(m + 1)` otherwise (the plays have one length).

* `k`: the number of branches (implicit)
* `hk`: `1 ≤ k`
* `m`: the length of the branches minus 1
* `h`: the human
* `g₁`: a goal label of the first model (implicit)
* `g₂`: a goal label of the second model (implicit)
* `hg₁`: `g₁ ∈ (limitIFan ℝ k m).goals h`
* `hg₂`: `g₂ ∈ (limitIFan ℝ k m).goals h`
* `γ`: the discount factor `γ_h`

The result is `if g₁ = none ∧ g₂ = none then 1 else γ ^ (m + 1)`. -/
theorem limitIFan_capPair {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (h : Fin 1) {g₁ g₂ : Option ℕ}
    (hg₁ : g₁ ∈ (limitIFan ℝ k m).goals h) (hg₂ : g₂ ∈ (limitIFan ℝ k m).goals h) (γ : ℝ) :
    limitICap γ ((limitIFan ℝ k m).prodStay (limitIFan ℝ k m))
        (RoundModel.prodStayPolicy (limitIFan ℝ k m) (limitIFan ℝ k m) unitPolicy unitPolicy)
        h (g₁, g₂) (.root, .root)
      = if g₁ = none ∧ g₂ = none then 1 else γ ^ (m + 1) := by
  rw [limitICap_prodStay (limitIFan_formAdm hk m h) (limitIFan_formAdm hk m h) hg₁ hg₂,
    limitIFan_restLaw, limitIFan_restLaw, FinDist.expect_pure, FinDist.expect_pure]
  show limitIHit γ (limitIPairT (limitIFanTarget g₁) (limitIFanTarget g₂)) _ = _
  rw [limitIHit_padZip_persists γ _ _ _ _ _ _ (limitIFan_persists_root _ _ _)
    (limitIFan_persists_root _ _ _), limitIFan_findIdx, limitIFan_findIdx]
  cases g₁ <;> cases g₂ <;> simp
end FanReal

/-! ### Singleton goals at γ = 1 -/

section PadZipMem
variable {α β : Type}

/-- The first component of a pair of the padded zip lies in `a :: r₁`.

* `a`: a point
* `b`: an element of `β`
* `r₁`, `r₂`: a list
* `p`: the entry
* `α`, `β`: the types of the entries of the two lists (implicit)

The result is for every `a`, `b`, `r₁`, `r₂`, `p` with `p` in the padded zip, `p.1 ∈ a :: r₁`. -/
theorem limitI_padZip_mem_left : ∀ (a : α) (b : β) (r₁ : List α) (r₂ : List β) (p : α × β),
    p ∈ limitIPadZip a b r₁ r₂ → p.1 ∈ a :: r₁
  | a, _, [], q, p, hp => by
    simp only [limitIPadZip, List.mem_map] at hp
    obtain ⟨y, _, rfl⟩ := hp
    simp
  | _, b, x :: r, [], p, hp => by
    simp only [limitIPadZip, List.mem_map] at hp
    obtain ⟨x', hx', rfl⟩ := hp
    exact List.mem_cons_of_mem _ hx'
  | _, _, x :: r, y :: q, p, hp => by
    simp only [limitIPadZip, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp
    · exact List.mem_cons_of_mem _ (limitI_padZip_mem_left x y r q p hp)

/-- The second component of a pair of the padded zip lies in `r₂`, or is `b` if `r₂` is empty.

* `a`: a point
* `b`: an element of `β`
* `r₁`, `r₂`: a list
* `p`: the entry
* `α`, `β`: the types of the entries of the two lists (implicit)

The result is for every `a`, `b`, `r₁`, `r₂`, `p` with `p` in the padded zip,
`p.2 ∈ r₂ ∨ (r₂ = [] ∧ p.2 = b)`. -/
theorem limitI_padZip_mem_right : ∀ (a : α) (b : β) (r₁ : List α) (r₂ : List β) (p : α × β),
    p ∈ limitIPadZip a b r₁ r₂ → p.2 ∈ r₂ ∨ (r₂ = [] ∧ p.2 = b)
  | a, _, [], q, p, hp => by
    simp only [limitIPadZip, List.mem_map] at hp
    obtain ⟨y, hy, rfl⟩ := hp
    exact Or.inl hy
  | _, b, x :: r, [], p, hp => by
    simp only [limitIPadZip, List.mem_map] at hp
    obtain ⟨x', _, rfl⟩ := hp
    exact Or.inr ⟨rfl, rfl⟩
  | _, _, x :: r, y :: q, p, hp => by
    simp only [limitIPadZip, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp
    · rcases limitI_padZip_mem_right x y r q p hp with h | ⟨rfl, h⟩
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inl (by simp [h])
variable {K : Type} [MonoidWithZero K]

/-- A list on which the target never holds has the hit value 0.

* `l`: the list (implicit)
* `α`: the type of the entries
* `K`: the scalars
* `[MonoidWithZero K]`: powers and a 0
* `γ`: the discount factor `γ_h`
* `t`: the target (implicit)

The result is for every list `l` on which `t` fails, `limitIHit γ t l = 0`. -/
theorem limitIHit_eq_zero (γ : K) {t : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, t x = false) → limitIHit γ t l = 0
  | [], _ => rfl
  | x :: l, h => by
    rw [limitIHit_cons_false γ (h x (by simp)),
      limitIHit_eq_zero γ fun y hy => h y (List.mem_cons_of_mem _ hy), mul_zero]

/-- At `γ = 1` the hit value is the indicator that the target holds somewhere.

* `l`: the list
* `α`: the type of the entries
* `K`: the scalars
* `[MonoidWithZero K]`: powers and a 0
* `t`: the target

The result is for every list `l`, `limitIHit 1 t l = if l.any t then 1 else 0`. -/
theorem limitIHit_one_eq (t : α → Bool) :
    ∀ l : List α, limitIHit (1 : K) t l = if l.any t then 1 else 0
  | [] => by simp
  | x :: l => by
    cases hx : t x
    · rw [limitIHit_cons_false 1 hx, limitIHit_one_eq t l, one_mul]
      simp [hx]
    · rw [limitIHit_cons_true 1 hx]
      simp [hx]
end PadZipMem

section SingletonsField
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α β : Type}

/-- At `γ = 1` the pair hit along the padded zip is at most the product of the two hits.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `α`, `β`: the types of the entries of the two lists (implicit)
* `t₁`: the first target
* `t₂`: the second target
* `s₁`: the first model's start state
* `s₂`: the second model's start state
* `r₁`: the first list of following states
* `r₂`: the second list of following states

The result is the inequality. -/
theorem limitIHit_padZip_one_le (t₁ : α → Bool) (t₂ : β → Bool) (s₁ : α) (s₂ : β)
    (r₁ : List α) (r₂ : List β) :
    limitIHit (1 : K) (limitIPairT t₁ t₂) ((s₁, s₂) :: limitIPadZip s₁ s₂ r₁ r₂)
      ≤ limitIHit 1 t₁ (s₁ :: r₁) * limitIHit 1 t₂ (s₂ :: r₂) := by
  rw [limitIHit_one_eq, limitIHit_one_eq, limitIHit_one_eq]
  by_cases hp : ((s₁, s₂) :: limitIPadZip s₁ s₂ r₁ r₂).any (limitIPairT t₁ t₂) = true
  · obtain ⟨p, hpm, hpt⟩ := List.any_eq_true.1 hp
    simp only [limitIPairT, Bool.and_eq_true] at hpt
    have h1 : p.1 ∈ s₁ :: r₁ := by
      rcases List.mem_cons.1 hpm with rfl | hpm
      · simp
      · exact limitI_padZip_mem_left _ _ _ _ _ hpm
    have h2 : p.2 ∈ s₂ :: r₂ := by
      rcases List.mem_cons.1 hpm with rfl | hpm
      · simp
      · rcases limitI_padZip_mem_right _ _ _ _ _ hpm with h | ⟨_, h⟩
        · exact List.mem_cons_of_mem _ h
        · simp [h]
    have e1 : (s₁ :: r₁).any t₁ = true := List.any_eq_true.2 ⟨_, h1, hpt.1⟩
    have e2 : (s₂ :: r₂).any t₂ = true := List.any_eq_true.2 ⟨_, h2, hpt.2⟩
    rw [ite_eq_left hp, ite_eq_left e1, ite_eq_left e2, one_mul]
  · rw [ite_eq_right hp]
    refine mul_nonneg ?_ ?_ <;> split_ifs <;> norm_num
variable {n : ℕ} {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}

/-- **Plan task 3.11 (c) at `γ_h = 1`, per pair of goals, for any goals**: the pair is met only
where both goals are met, and the two plays are independent.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `n`: the number of humans
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`: those of the first model (implicit)
* `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: those of the second model (implicit)
* `M₁`: the first model (implicit)
* `M₂`: the second model (implicit)
* `π₁`: the first model's robot policy (implicit)
* `π₂`: the second model's robot policy (implicit)
* `h`: the human (implicit)
* `hA₁`: `M₁.FormAdm π₁ h`
* `hA₂`: `M₂.FormAdm π₂ h`
* `g₁`: a goal label of the first model (implicit)
* `g₂`: a goal label of the second model (implicit)
* `hg₁`: `g₁ ∈ M₁.goals h`
* `hg₂`: `g₂ ∈ M₂.goals h`
* `s₁`: the first model's start state
* `s₂`: the second model's start state

The result is `C(g₁, g₂)(s₁, s₂) ≤ C(g₁)(s₁) · C(g₂)(s₂)` at `γ = 1`. -/
theorem limitICap_prodStay_one_le {M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K}
    {M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K} {π₁ : St₁ → FinDist K Ar₁} {π₂ : St₂ → FinDist K Ar₂}
    {h : Fin n} (hA₁ : M₁.FormAdm π₁ h) (hA₂ : M₂.FormAdm π₂ h) {g₁ : Γ₁} {g₂ : Γ₂}
    (hg₁ : g₁ ∈ M₁.goals h) (hg₂ : g₂ ∈ M₂.goals h) (s₁ : St₁) (s₂ : St₂) :
    limitICap (1 : K) (M₁.prodStay M₂) (RoundModel.prodStayPolicy M₁ M₂ π₁ π₂) h (g₁, g₂)
        (s₁, s₂)
      ≤ limitICap 1 M₁ π₁ h g₁ s₁ * limitICap 1 M₂ π₂ h g₂ s₂ := by
  have hd₁ := RoundModel.limitI_restLawAux_isProb hA₁.1 hA₁.2.1 (hA₁.2.2 g₁ hg₁) (M₁.rank s₁) s₁
  have hd₂ := RoundModel.limitI_restLawAux_isProb hA₂.1 hA₂.2.1 (hA₂.2.2 g₂ hg₂) (M₂.rank s₂) s₂
  rw [limitICap_prodStay hA₁ hA₂ hg₁ hg₂]
  unfold limitICap
  rw [← limitI_expect_mul_right]
  refine limitI_expect_mono hd₁.1 fun p₁ _ _ => ?_
  rw [← limitI_expect_mul_left]
  exact limitI_expect_mono hd₂.1 fun p₂ _ _ => limitIHit_padZip_one_le _ _ _ _ _ _

/-- **Plan task 3.11 (c) at `γ_h = 1`, the weak form**: for any goals the product's count is at most
the product of the counts.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `n`: the number of humans
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`: those of the first model (implicit)
* `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: those of the second model (implicit)
* `M₁`: the first model (implicit)
* `M₂`: the second model (implicit)
* `π₁`: the first model's robot policy (implicit)
* `π₂`: the second model's robot policy (implicit)
* `h`: the human (implicit)
* `hA₁`: `M₁.FormAdm π₁ h`
* `hA₂`: `M₂.FormAdm π₂ h`
* `ζ`: the exponent `ζ`
* `s₁`: the first model's start state
* `s₂`: the second model's start state

The result is `S(s₁, s₂) ≤ S(s₁) · S(s₂)` at `γ = 1`. -/
theorem limitICount_prodStay_one_le {M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K}
    {M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K} {π₁ : St₁ → FinDist K Ar₁} {π₂ : St₂ → FinDist K Ar₂}
    {h : Fin n} (hA₁ : M₁.FormAdm π₁ h) (hA₂ : M₂.FormAdm π₂ h) (ζ : ℕ) (s₁ : St₁) (s₂ : St₂) :
    limitICount (1 : K) ζ (M₁.prodStay M₂) (RoundModel.prodStayPolicy M₁ M₂ π₁ π₂) h (s₁, s₂)
      ≤ limitICount 1 ζ M₁ π₁ h s₁ * limitICount 1 ζ M₂ π₂ h s₂ := by
  unfold limitICount
  rw [← limitI_sum_product]
  refine List.sum_le_sum fun G hG => ?_
  obtain ⟨hg₁, hg₂⟩ := List.mem_product.1 hG
  rw [← mul_pow]
  exact pow_le_pow_left₀ (limitICap_prodStay_nonneg hA₁ hA₂ hg₁ hg₂ zero_le_one s₁ s₂)
    (limitICap_prodStay_one_le hA₁ hA₂ hg₁ hg₂ s₁ s₂) ζ

/-- **Plan task 3.11 (c) at `γ_h = 1`, the strict form, repaired**: the product's count is less than
the product of the counts if a goal of the second model holds at its start `s₂` only, `s₂` is not
terminal, and a goal of the first model that fails at `s₁` has positive capability. On trees with
singleton goals this holds when both heights are at least 1 and some goal below the first root is
reached with positive probability.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `n`: the number of humans
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`: those of the first model (implicit)
* `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: those of the second model (implicit)
* `M₁`: the first model (implicit)
* `M₂`: the second model (implicit)
* `π₁`: the first model's robot policy (implicit)
* `π₂`: the second model's robot policy (implicit)
* `h`: the human (implicit)
* `hA₁`: `M₁.FormAdm π₁ h`
* `hA₂`: `M₂.FormAdm π₂ h`
* `s₁`: the first model's start state (implicit)
* `s₂`: the second model's start state (implicit)
* `g₁`: a goal label of the first model (implicit)
* `g₂`: a goal label of the second model (implicit)
* `hg₁`: `g₁ ∈ M₁.goals h`
* `hg₂`: `g₂ ∈ M₂.goals h`
* `ht₁`: `M₁.target g₁ s₁ = false`
* `hpos`: `0 < limitICap 1 M₁ π₁ h g₁ s₁`
* `ht₂`: `M₂.target g₂ s₂ = true`
* `hs₂`: `M₂.terminal s₂ = false`
* `hnot`: `∀ (r : List St₂), M₂.IsPlay s₂ r → ∀ x ∈ r, M₂.target g₂ x = false`
* `ζ`: the exponent `ζ` (implicit)
* `hζ`: `1 ≤ ζ`

The result is `S(s₁, s₂) < S(s₁) · S(s₂)` at `γ = 1`. -/
theorem limitICount_prodStay_one_lt {M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K}
    {M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K} {π₁ : St₁ → FinDist K Ar₁} {π₂ : St₂ → FinDist K Ar₂}
    {h : Fin n} (hA₁ : M₁.FormAdm π₁ h) (hA₂ : M₂.FormAdm π₂ h) {s₁ : St₁} {s₂ : St₂}
    {g₁ : Γ₁} {g₂ : Γ₂} (hg₁ : g₁ ∈ M₁.goals h) (hg₂ : g₂ ∈ M₂.goals h)
    (ht₁ : M₁.target g₁ s₁ = false) (hpos : 0 < limitICap 1 M₁ π₁ h g₁ s₁)
    (ht₂ : M₂.target g₂ s₂ = true) (hs₂ : M₂.terminal s₂ = false)
    (hnot : ∀ r, M₂.IsPlay s₂ r → ∀ x ∈ r, M₂.target g₂ x = false) {ζ : ℕ} (hζ : 1 ≤ ζ) :
    limitICount (1 : K) ζ (M₁.prodStay M₂) (RoundModel.prodStayPolicy M₁ M₂ π₁ π₂) h (s₁, s₂)
      < limitICount 1 ζ M₁ π₁ h s₁ * limitICount 1 ζ M₂ π₂ h s₂ := by
  have hd₁ := RoundModel.limitI_restLawAux_isProb hA₁.1 hA₁.2.1 (hA₁.2.2 g₁ hg₁) (M₁.rank s₁) s₁
  have hd₂ := RoundModel.limitI_restLawAux_isProb hA₂.1 hA₂.2.1 (hA₂.2.2 g₂ hg₂) (M₂.rank s₂) s₂
  have hc₂ : limitICap (1 : K) M₂ π₂ h g₂ s₂ = 1 := by
    unfold limitICap
    simp only [limitIHit_cons_true (1 : K) ht₂]
    have h1 := hd₂.2
    rw [FinDist.mass_eq_expect] at h1
    exact h1
  have hc0 : limitICap (1 : K) (M₁.prodStay M₂) (RoundModel.prodStayPolicy M₁ M₂ π₁ π₂) h
      (g₁, g₂) (s₁, s₂) = 0 := by
    rw [limitICap_prodStay hA₁ hA₂ hg₁ hg₂]
    refine le_antisymm ?_ (limitI_expect_nonneg hd₁.1 fun _ =>
      limitI_expect_nonneg hd₂.1 fun _ => limitIHit_nonneg zero_le_one _ _)
    calc _ ≤ (M₁.restLaw π₁ (M₁.cond h g₁) s₁).expect fun _ => (0 : K) := by
          refine limitI_expect_mono hd₁.1 fun p₁ _ _ => ?_
          calc _ ≤ (M₂.restLaw π₂ (M₂.cond h g₂) s₂).expect fun _ => (0 : K) := by
                refine limitI_expect_mono hd₂.1 fun p₂ hp₂ hw₂ => le_of_eq ?_
                have hplay := limitI_charges_isPlay hA₂ hg₂ hp₂ hw₂
                have hne : p₂.1 ≠ [] := by
                  intro he
                  rw [he] at hplay
                  exact absurd (hplay.symm.trans hs₂) (by simp)
                refine limitIHit_eq_zero 1 fun q hq => ?_
                rcases List.mem_cons.1 hq with rfl | hq
                · simp [limitIPairT, ht₁]
                · rcases limitI_padZip_mem_right _ _ _ _ _ hq with h2 | ⟨h2, _⟩
                  · simp [limitIPairT, hnot _ hplay _ h2]
                  · exact absurd h2 hne
            _ = 0 := by simp [FinDist.expect]
      _ = 0 := by simp [FinDist.expect]
  unfold limitICount
  rw [← limitI_sum_product]
  refine List.sum_lt_sum _ _ (fun G hG => ?_) ⟨(g₁, g₂), List.mem_product.2 ⟨hg₁, hg₂⟩, ?_⟩
  · obtain ⟨hg₁', hg₂'⟩ := List.mem_product.1 hG
    rw [← mul_pow]
    exact pow_le_pow_left₀ (limitICap_prodStay_nonneg hA₁ hA₂ hg₁' hg₂' zero_le_one s₁ s₂)
      (limitICap_prodStay_one_le hA₁ hA₂ hg₁' hg₂' s₁ s₂) ζ
  · show limitICap (1 : K) _ _ h (g₁, g₂) (s₁, s₂) ^ ζ < _
    rw [hc0, hc₂, one_pow, mul_one, zero_pow (by omega)]
    exact pow_pos hpos ζ
end SingletonsField

/-! ### The swap: behaviours that avoid their goals -/

/-- **The swap**: a tree of height 1, the root `none` and the leaves `some false`, `some true`,
which the one human chooses; singleton goals of all three states; the believed behaviour under the
goal `{some b}` chooses the other leaf `some !b` (under `{none}`, `some false`).

* `K`: the scalars
* `[One K]`: the weight 1 of the point masses

The result is a model with one human. -/
def limitISwap (K : Type) [One K] : RoundModel 1 (Option Bool) Unit Bool (Option Bool) K where
  terminal s := s.isSome
  robotMenu _ := [()]
  humanMenu _ _ := [false, true]
  trans _ _ as := FinDist.pure (some (as.headD false))
  rank s := if s.isSome then 0 else 1
  goals _ := [none, some false, some true]
  target g s := decide (s = g)
  cond _ g _ := FinDist.pure [!(g.getD true)]
  joint _ := FinDist.pure [false]
  weight := FinDist.pure none

section SwapLaws
variable {K : Type} [Semiring K] [PartialOrder K] [IsOrderedRing K]

/-- The swap lies in the Round domain.

* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`, `[Nontrivial K]`: an ordered semiring
  with `0 ≠ 1`

The result is `(limitISwap K).WF`. -/
theorem limitISwap_wf [Nontrivial K] : (limitISwap K).WF where
  form :=
    { robotMenu_ok := fun _ _ => ⟨by simp [limitISwap], by simp [limitISwap]⟩
      humanMenu_ok := fun _ _ _ => ⟨by simp [limitISwap], by simp [limitISwap]⟩
      trans_prob := fun _ _ _ _ _ _ => FinDist.isProb_pure _
      rank_lt := fun s hs _ _ _ _ s' hc => by
        obtain rfl := FinDist.Charges.of_pure hc
        cases s <;> simp_all [limitISwap] }
  goals_nodup _ := by simp [limitISwap]
  cond_joint h g _ s _ := by
    refine ⟨FinDist.isProb_pure _, fun as has => ?_⟩
    obtain rfl := FinDist.Charges.of_pure has
    refine ⟨rfl, by simp, fun h' a ha => ?_⟩
    have h0 : h'.val = 0 := by omega
    simp only [h0, List.getElem?_cons_zero, Option.some.injEq] at ha
    subst ha
    cases (!g.getD true) <;> simp [limitISwap]
  joint_joint s _ := by
    refine ⟨FinDist.isProb_pure _, fun as has => ?_⟩
    obtain rfl := FinDist.Charges.of_pure has
    refine ⟨rfl, by simp, fun h' a ha => ?_⟩
    have h0 : h'.val = 0 := by omega
    simp only [h0, List.getElem?_cons_zero, Option.some.injEq] at ha
    subst ha
    simp [limitISwap]
  coverage _ s := ⟨s, by rcases s with _ | _ | _ <;> simp [limitISwap], by simp [limitISwap]⟩

/-- `unitPolicy` is a policy of the swap's robot.

* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring

The result is `IsPolicy (limitISwap K).robotMenu unitPolicy`. -/
theorem limitISwap_isPolicy : IsPolicy (limitISwap K).robotMenu (unitPolicy (K := K)) :=
  unitPolicy_isPolicy _ fun _ => rfl
end SwapLaws

section SwapField
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The swap has the laws that the capability reads.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `h`: the human

The result is `(limitISwap K).FormAdm unitPolicy h`. -/
theorem limitISwap_formAdm (h : Fin 1) : (limitISwap K).FormAdm unitPolicy h :=
  ⟨limitISwap_wf.form, limitISwap_isPolicy, fun g hg => limitISwap_wf.cond_joint h g hg⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The play from the root under the goal label `g` goes to the leaf `some !(g.getD true)`.

* `K`: the scalars
* `[Field K]`: the arithmetic of a field
* `h`: the human
* `g`: the goal label

The result is `FinDist.pure [some (!g.getD true)]`. -/
theorem limitISwap_restLaw (h : Fin 1) (g : Option Bool) :
    (limitISwap K).restLaw unitPolicy ((limitISwap K).cond h g) none
      = FinDist.pure [some (!g.getD true)] := by
  show (limitISwap K).restLawAux unitPolicy (fun _ => FinDist.pure [!g.getD true]) 1 none = _
  have ht : (limitISwap K).terminal none = false := rfl
  have hs : (limitISwap K).stepLaw unitPolicy (fun _ => FinDist.pure [!g.getD true]) none
      = FinDist.pure (some (!g.getD true)) := by
    simp [RoundForm.stepLaw, unitPolicy, FinDist.bind, FinDist.pure, limitISwap]
  simp only [RoundForm.restLawAux, ht, Bool.false_eq_true, ↓reduceIte, hs, limitI_pure_bind]
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The capabilities at the swap's root: 1 for the root's goal, 0 for the leaves'.

* `K`: the scalars
* `[Field K]`: the arithmetic of a field
* `h`: the human
* `g`: the goal label
* `γ`: the discount factor `γ_h`

The result is `if g = none then 1 else 0`. -/
theorem limitISwap_cap (h : Fin 1) (g : Option Bool) (γ : K) :
    limitICap γ (limitISwap K) unitPolicy h g none = if g = none then 1 else 0 := by
  unfold limitICap
  rw [limitISwap_restLaw, FinDist.expect_pure]
  rcases g with _ | _ | _ <;> simp [limitIHit, limitISwap, List.findIdx?_cons]

/-- The capability of a pair of goals in the product of the swap with itself at the pair of roots: 1
for the pair of the roots' goals, 0 otherwise.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `h`: the human
* `g₁`: a goal label of the first model (implicit)
* `g₂`: a goal label of the second model (implicit)
* `hg₁`: `g₁ ∈ (limitISwap K).goals h`
* `hg₂`: `g₂ ∈ (limitISwap K).goals h`
* `γ`: the discount factor `γ_h`

The result is `if g₁ = none ∧ g₂ = none then 1 else 0`. -/
theorem limitISwap_capPair (h : Fin 1) {g₁ g₂ : Option Bool} (hg₁ : g₁ ∈ (limitISwap K).goals h)
    (hg₂ : g₂ ∈ (limitISwap K).goals h) (γ : K) :
    limitICap γ ((limitISwap K).prodStay (limitISwap K))
        (RoundModel.prodStayPolicy (limitISwap K) (limitISwap K) unitPolicy unitPolicy) h
        (g₁, g₂) (none, none)
      = if g₁ = none ∧ g₂ = none then 1 else 0 := by
  rw [limitICap_prodStay (limitISwap_formAdm h) (limitISwap_formAdm h) hg₁ hg₂,
    limitISwap_restLaw, limitISwap_restLaw, FinDist.expect_pure, FinDist.expect_pure]
  rcases g₁ with _ | _ | _ <;> rcases g₂ with _ | _ | _ <;>
    simp [limitIHit, limitIPairT, limitISwap, limitIPadZip, List.findIdx?_cons]

/-- **Plan task 3.11 (c), the strict claim as stated is false**: the swap is a tree of height 1 in
the Round domain with singleton goals of all its states, and at `γ_h = 1` the product's count equals
the product of the counts, for every `ζ ≥ 1`. The claim needs behaviours that reach their goals
(`limitICount_prodStay_one_lt`).

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `ζ`: the exponent `ζ` (implicit)
* `hζ`: `1 ≤ ζ`

The result is the conjunction: `WF`, singleton goals, every state a goal, every play from the root
of length 1, and `S(root, root) = S(root) · S(root)` at `γ = 1`. -/
theorem limitI_swap {ζ : ℕ} (hζ : 1 ≤ ζ) :
    (limitISwap K).WF ∧ (∀ g s, (limitISwap K).target g s = true ↔ s = g) ∧
    (∀ s, s ∈ (limitISwap K).goals 0) ∧
    (∀ r, (limitISwap K).IsPlay none r → r.length = 1) ∧
    limitICount (1 : K) ζ ((limitISwap K).prodStay (limitISwap K))
        (RoundModel.prodStayPolicy (limitISwap K) (limitISwap K) unitPolicy unitPolicy) 0
        (none, none)
      = limitICount 1 ζ (limitISwap K) unitPolicy 0 none
        * limitICount 1 ζ (limitISwap K) unitPolicy 0 none := by
  have hz : ζ ≠ 0 := by omega
  refine ⟨limitISwap_wf, fun g s => by simp [limitISwap], fun s => ?_, fun r hr => ?_, ?_⟩
  · rcases s with _ | _ | _ <;> simp [limitISwap]
  · rcases r with _ | ⟨x, r⟩
    · exact absurd hr (by simp [RoundForm.IsPlay, limitISwap])
    · obtain ⟨_, ⟨_, _, _, _, hx⟩, hr⟩ := hr
      obtain rfl := FinDist.Charges.of_pure hx
      rcases r with _ | ⟨y, r⟩
      · rfl
      · exact absurd hr.1 (by simp [limitISwap])
  · have h1 : limitICount (1 : K) ζ (limitISwap K) unitPolicy 0 none = 1 := by
      unfold limitICount
      rw [List.map_congr_left fun g _ => by rw [limitISwap_cap]]
      simp [limitISwap, zero_pow hz]
    have h2 : limitICount (1 : K) ζ ((limitISwap K).prodStay (limitISwap K))
        (RoundModel.prodStayPolicy (limitISwap K) (limitISwap K) unitPolicy unitPolicy) 0
        (none, none) = 1 := by
      unfold limitICount
      rw [List.map_congr_left fun G hG => by
        obtain ⟨hg₁, hg₂⟩ := List.mem_product.1 hG
        show limitICap (1 : K) _ _ 0 (G.1, G.2) _ ^ ζ = _
        rw [limitISwap_capPair 0 hg₁ hg₂]]
      simp [RoundModel.prodStay, limitISwap, List.product, zero_pow hz]
    rw [h1, h2, one_mul]
end SwapField

/-! ### Prefix events (c1) -/

namespace RoundModel
variable {n : ℕ} {St Ar Ah Γ K : Type} [Zero K]

/-- The states reachable from `x`: `x`, and every state charged by a transition at actions of the
menus from a reachable state that is not terminal.

* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions and the goal labels
  (implicit)
* `K`: the scalars
* `[Zero K]`: the weight 0
* `M`: the model
* `x`: the state from which the states are reached

The result is a predicate on states. -/
inductive Reaches (M : RoundModel n St Ar Ah Γ K) (x : St) : St → Prop
  /-- `x` is reachable from itself -/
  | refl : Reaches M x x
  /-- a state charged by a transition from a reachable state that is not terminal

  * `s`: the reachable state (implicit)
  * `s'`: the charged state (implicit)
  * `ar`: the robot's action
  * `as`: the humans' joint action
  * `hx`: `s` is reachable
  * `ht`: `s` is not terminal
  * `hr`: `ar` is on the robot's menu at `s`
  * `ha`: `as` is a joint action at `s`
  * `hs`: the transition can lead to `s'` -/
  | step {s s' : St} (ar : Ar) (as : List Ah) (hx : Reaches M x s) (ht : M.terminal s = false)
      (hr : ar ∈ M.robotMenu s) (ha : M.JointAction s as) (hs : (M.trans s ar as).Charges s') :
      Reaches M x s'

/-- **Prefix events are absorbing**: if every listed goal is the set of the states reachable from
some state (on a tree, the plays that pass through it), the goals are absorbing, so plan task 3.11
(a) applies.

* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions and the goal labels
  (implicit)
* `K`: the scalars
* `[Zero K]`: the weight 0
* `M`: the model
* `hX`: every listed goal of every human is the set of the states reachable from some state

The result is `M.GoalsAbsorbing`. -/
theorem limitI_reaches_absorbing (M : RoundModel n St Ar Ah Γ K)
    (hX : ∀ h, ∀ g ∈ M.goals h, ∃ x, ∀ s, M.target g s = true ↔ M.Reaches x s) :
    M.GoalsAbsorbing := by
  intro h g hg s hs hst ar har as has s' hc
  obtain ⟨x, hx⟩ := hX h g hg
  exact (hx s').2 (.step ar as ((hx s).1 hs) hst har has hc)
end RoundModel

/-! ### Layers at one height (c3) -/

section Layers
variable {α β : Type}

/-- For lists of one length the padded zip is the zip.

* `a`: a point
* `b`: an element of `β`
* `r₁`, `r₂`: a list
* `α`, `β`: the types of the entries of the two lists (implicit)

The result is for every `a`, `b`, `r₁`, `r₂` with `r₁.length = r₂.length`,
`(a, b) :: limitIPadZip a b r₁ r₂ = (a :: r₁).zip (b :: r₂)`. -/
theorem limitI_padZip_eq_zip : ∀ (a : α) (b : β) (r₁ : List α) (r₂ : List β),
    r₁.length = r₂.length → (a, b) :: limitIPadZip a b r₁ r₂ = (a :: r₁).zip (b :: r₂)
  | _, _, [], [], _ => by simp [limitIPadZip]
  | _, _, [], _ :: _, h => by simp at h
  | _, _, _ :: _, [], h => by simp at h
  | a, b, x :: r, y :: q, h => by
    have ih := limitI_padZip_eq_zip x y r q (by simpa using h)
    simp only [List.zip_cons_cons] at ih
    simp only [limitIPadZip, List.zip_cons_cons]
    rw [ih]

/-- The target holds along the list at the index `d` only.

* `α`: the type of the entries
* `t`: the target
* `d`: the index
* `l`: the list

The result is a proposition. -/
def limitIOnlyAt (t : α → Bool) (d : ℕ) (l : List α) : Prop :=
  ∀ i (hi : i < l.length), t l[i] = true → i = d

/-- At `γ = 1`, for two lists of one length on which the targets hold at the indices `d₁`, `d₂`
only, the pair hit along the zip is the product of the hits if `d₁ = d₂`, and 0 otherwise.

* `α`, `β`: the types of the entries of the two lists (implicit)
* `K`: the scalars
* `[MonoidWithZero K]`: powers and a 0
* `t₁`: the first target
* `t₂`: the second target
* `l₁`: the first list (implicit)
* `l₂`: the second list (implicit)
* `hlen`: `l₁.length = l₂.length`
* `d₁`: the depth of the first goal, or of each goal of the first model (implicit)
* `d₂`: the depth of the second goal, or of each goal of the second model (implicit)
* `h₁`: `limitIOnlyAt t₁ d₁ l₁`
* `h₂`: `limitIOnlyAt t₂ d₂ l₂`

The result is `if d₁ = d₂ then limitIHit 1 t₁ l₁ * limitIHit 1 t₂ l₂ else 0`. -/
theorem limitIHit_zip_one {K : Type} [MonoidWithZero K] (t₁ : α → Bool) (t₂ : β → Bool)
    {l₁ : List α} {l₂ : List β} (hlen : l₁.length = l₂.length) {d₁ d₂ : ℕ}
    (h₁ : limitIOnlyAt t₁ d₁ l₁) (h₂ : limitIOnlyAt t₂ d₂ l₂) :
    limitIHit (1 : K) (limitIPairT t₁ t₂) (l₁.zip l₂)
      = if d₁ = d₂ then limitIHit 1 t₁ l₁ * limitIHit 1 t₂ l₂ else 0 := by
  rw [limitIHit_one_eq, limitIHit_one_eq, limitIHit_one_eq]
  have hz : ∀ p ∈ l₁.zip l₂, limitIPairT t₁ t₂ p = true →
      ∃ i, ∃ (hi₁ : i < l₁.length) (hi₂ : i < l₂.length), t₁ l₁[i] = true ∧ t₂ l₂[i] = true := by
    intro p hp hpt
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    rw [List.length_zip] at hi
    refine ⟨i, by omega, by omega, ?_⟩
    simpa [limitIPairT, List.getElem_zip] using hpt
  by_cases hd : d₁ = d₂
  · rw [ite_eq_left hd]
    have e : (l₁.zip l₂).any (limitIPairT t₁ t₂) = (l₁.any t₁ && l₂.any t₂) := by
      apply Bool.eq_iff_iff.2
      simp only [Bool.and_eq_true]
      constructor
      · intro hz'
        obtain ⟨p, hp, hpt⟩ := List.any_eq_true.1 hz'
        have := List.of_mem_zip hp
        simp only [limitIPairT, Bool.and_eq_true] at hpt
        exact ⟨List.any_eq_true.2 ⟨_, this.1, hpt.1⟩, List.any_eq_true.2 ⟨_, this.2, hpt.2⟩⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨x, hx, htx⟩ := List.any_eq_true.1 h1
        obtain ⟨y, hy, hty⟩ := List.any_eq_true.1 h2
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hy
        have ei := h₁ i hi htx
        have ej := h₂ j hj hty
        have hij : i = j := by omega
        subst hij
        refine List.any_eq_true.2 ⟨(l₁[i], l₂[i]), ?_, by simp [limitIPairT, htx, hty]⟩
        rw [List.mem_iff_getElem]
        exact ⟨i, by rw [List.length_zip]; omega, by simp [List.getElem_zip]⟩
    rw [e]
    cases l₁.any t₁ <;> cases l₂.any t₂ <;> simp
  · rw [ite_eq_right hd, ite_eq_right]
    intro hz'
    obtain ⟨p, hp, hpt⟩ := List.any_eq_true.1 hz'
    obtain ⟨i, hi₁, hi₂, ht₁, ht₂⟩ := hz p hp hpt
    exact hd ((h₁ i hi₁ ht₁).symm.trans (h₂ i hi₂ ht₂))

/-- The sum over `k < N` of an indicator of `k = m`.

* `N`: a bound on the depths
* `K`: the scalars
* `[AddCommMonoid K]`: sums of the values
* `m`: the index of the indicator
* `c`: the value

The result is for every `N`, `∑_{k < N} (if k = m then c else 0) = if m < N then c else 0`. -/
theorem limitI_sum_range_ite {K : Type} [AddCommMonoid K] (m : ℕ) (c : K) :
    ∀ N, ((List.range N).map fun k => if k = m then c else 0).sum = if m < N then c else 0
  | 0 => by simp
  | N + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, limitI_sum_range_ite m c N]
    by_cases h : m < N
    · simp [h, show m < N + 1 by omega, show N ≠ m by omega]
    · by_cases h' : m = N
      · subst h'; simp
      · simp [h, show ¬ m < N + 1 by omega, Ne.symm h']

/-- A sum over a filtered list is a sum of the indicator.

* `α`: the type of the entries
* `K`: the scalars
* `[AddCommMonoid K]`: sums of the values
* `l`: the list
* `p`: the predicate
* `[DecidablePred p]`: the predicate is decidable
* `f`: the function

The result is `∑_{a ∈ l, p a} f a = ∑_{a ∈ l} (if p a then f a else 0)`. -/
theorem limitI_sum_filter {K : Type} [AddCommMonoid K] (l : List α) (p : α → Prop)
    [DecidablePred p] (f : α → K) :
    ((l.filter fun a => decide (p a)).map f).sum = (l.map fun a => if p a then f a else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : p a <;> simp [h, ih]

/-- Two sums over lists can be exchanged.

* `α`: the type of the entries
* `K`: the scalars
* `γ`: the type of the entries of the second list (implicit)
* `[AddCommMonoid K]`: sums of the values
* `l`: the first list
* `m`: the second list
* `f`: the function

The result is `∑_a ∑_b f a b = ∑_b ∑_a f a b`. -/
theorem limitI_sum_comm {K γ : Type} [AddCommMonoid K] (l : List α) (m : List γ)
    (f : α → γ → K) :
    (l.map fun a => (m.map fun b => f a b).sum).sum
      = (m.map fun b => (l.map fun a => f a b).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, List.sum_map_add]
end Layers

section LayersField
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {n : ℕ} {St Ar Ah Γ St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}

/-- **The layer `A_k`**: the sum of `C(g)^ζ` over the listed goals of depth `d g = k`. For singleton
goals on a tree at `γ = 1` it is the ζ-weighted number of paths of `k` steps.

* `K`: the scalars
* `[Field K]`: the arithmetic of a field
* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions and the goal labels
  (implicit)
* `γ`: the discount factor `γ_h`
* `ζ`: the exponent `ζ`, a natural number
* `M`: the model
* `πr`: the robot's policy
* `h`: the human
* `d`: the depth of each goal label
* `s`: the start state
* `k`: the depth of the layer

The result is an element of `K`. -/
def limitILayer (γ : K) (ζ : ℕ) (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (h : Fin n) (d : Γ → ℕ) (s : St) (k : ℕ) : K :=
  (((M.goals h).filter fun g => d g = k).map fun g => limitICap γ M πr h g s ^ ζ).sum

/-- At `γ = 1`, for plays of one common length `T` and goals that hold along the plays at the depths
`d₁`, `d₂` only, the capability of the pair is the product of the capabilities if `d₁ = d₂`, and 0
otherwise.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `n`: the number of humans
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`: those of the first model (implicit)
* `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: those of the second model (implicit)
* `M₁`: the first model (implicit)
* `M₂`: the second model (implicit)
* `π₁`: the first model's robot policy (implicit)
* `π₂`: the second model's robot policy (implicit)
* `h`: the human (implicit)
* `hA₁`: `M₁.FormAdm π₁ h`
* `hA₂`: `M₂.FormAdm π₂ h`
* `g₁`: a goal label of the first model (implicit)
* `g₂`: a goal label of the second model (implicit)
* `hg₁`: `g₁ ∈ M₁.goals h`
* `hg₂`: `g₂ ∈ M₂.goals h`
* `s₁`: the first model's start state (implicit)
* `s₂`: the second model's start state (implicit)
* `T`: the common length of the plays (implicit)
* `hT₁`: `∀ (r : List St₁), M₁.IsPlay s₁ r → r.length = T`
* `hT₂`: `∀ (r : List St₂), M₂.IsPlay s₂ r → r.length = T`
* `d₁`: the depth of the first goal, or of each goal of the first model (implicit)
* `d₂`: the depth of the second goal, or of each goal of the second model (implicit)
* `hd₁`: `∀ (r : List St₁), M₁.IsPlay s₁ r → limitIOnlyAt (M₁.target g₁) d₁ (s₁ :: r)`
* `hd₂`: `∀ (r : List St₂), M₂.IsPlay s₂ r → limitIOnlyAt (M₂.target g₂) d₂ (s₂ :: r)`

The result is the equation. -/
theorem limitICap_prodStay_layer {M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K}
    {M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K} {π₁ : St₁ → FinDist K Ar₁} {π₂ : St₂ → FinDist K Ar₂}
    {h : Fin n} (hA₁ : M₁.FormAdm π₁ h) (hA₂ : M₂.FormAdm π₂ h) {g₁ : Γ₁} {g₂ : Γ₂}
    (hg₁ : g₁ ∈ M₁.goals h) (hg₂ : g₂ ∈ M₂.goals h) {s₁ : St₁} {s₂ : St₂} {T : ℕ}
    (hT₁ : ∀ r, M₁.IsPlay s₁ r → r.length = T) (hT₂ : ∀ r, M₂.IsPlay s₂ r → r.length = T)
    {d₁ d₂ : ℕ} (hd₁ : ∀ r, M₁.IsPlay s₁ r → limitIOnlyAt (M₁.target g₁) d₁ (s₁ :: r))
    (hd₂ : ∀ r, M₂.IsPlay s₂ r → limitIOnlyAt (M₂.target g₂) d₂ (s₂ :: r)) :
    limitICap (1 : K) (M₁.prodStay M₂) (RoundModel.prodStayPolicy M₁ M₂ π₁ π₂) h (g₁, g₂)
        (s₁, s₂)
      = if d₁ = d₂ then limitICap 1 M₁ π₁ h g₁ s₁ * limitICap 1 M₂ π₂ h g₂ s₂ else 0 := by
  rw [limitICap_prodStay hA₁ hA₂ hg₁ hg₂]
  have key : ∀ p₁ ∈ (M₁.restLaw π₁ (M₁.cond h g₁) s₁).entries, p₁.2 ≠ 0 →
      ∀ p₂ ∈ (M₂.restLaw π₂ (M₂.cond h g₂) s₂).entries, p₂.2 ≠ 0 →
      limitIHit (1 : K) (limitIPairT (M₁.target g₁) (M₂.target g₂))
          ((s₁, s₂) :: limitIPadZip s₁ s₂ p₁.1 p₂.1)
        = if d₁ = d₂ then limitIHit 1 (M₁.target g₁) (s₁ :: p₁.1)
            * limitIHit 1 (M₂.target g₂) (s₂ :: p₂.1) else 0 := by
    intro p₁ hp₁ hw₁ p₂ hp₂ hw₂
    have hpl₁ := limitI_charges_isPlay hA₁ hg₁ hp₁ hw₁
    have hpl₂ := limitI_charges_isPlay hA₂ hg₂ hp₂ hw₂
    rw [limitI_padZip_eq_zip _ _ _ _ ((hT₁ _ hpl₁).trans (hT₂ _ hpl₂).symm)]
    exact limitIHit_zip_one _ _ (by simp [hT₁ _ hpl₁, hT₂ _ hpl₂]) (hd₁ _ hpl₁) (hd₂ _ hpl₂)
  split_ifs with hd
  · unfold limitICap
    rw [← limitI_expect_mul_right]
    refine FinDist.expect_congr _ _ _ fun p₁ hp₁ hw₁ => ?_
    rw [← limitI_expect_mul_left]
    refine FinDist.expect_congr _ _ _ fun p₂ hp₂ hw₂ => ?_
    rw [key p₁ hp₁ hw₁ p₂ hp₂ hw₂, ite_eq_left hd]
  · rw [FinDist.expect_congr _ _ (fun _ => (0 : K)) fun p₁ hp₁ hw₁ => ?_]
    · simp [FinDist.expect]
    · rw [FinDist.expect_congr _ _ (fun _ => (0 : K)) fun p₂ hp₂ hw₂ => ?_]
      · simp [FinDist.expect]
      · rw [key p₁ hp₁ hw₁ p₂ hp₂ hw₂, ite_eq_right hd]

/-- **Plan task 3.11 (c), the layers, for one common height**: if every play from `s₁` and from `s₂`
has the length `T` and every goal `g` holds along the plays at the depth `dᵢ g` only (singleton
goals on trees whose leaves lie at the height `T`), then at `γ_h = 1` the product's count is
`∑_{k < N} A¹_k A²_k`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `n`: the number of humans
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`: those of the first model (implicit)
* `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: those of the second model (implicit)
* `M₁`: the first model (implicit)
* `M₂`: the second model (implicit)
* `π₁`: the first model's robot policy (implicit)
* `π₂`: the second model's robot policy (implicit)
* `h`: the human (implicit)
* `hA₁`: `M₁.FormAdm π₁ h`
* `hA₂`: `M₂.FormAdm π₂ h`
* `s₁`: the first model's start state (implicit)
* `s₂`: the second model's start state (implicit)
* `T`: the common length of the plays (implicit)
* `hT₁`: `∀ (r : List St₁), M₁.IsPlay s₁ r → r.length = T`
* `hT₂`: `∀ (r : List St₂), M₂.IsPlay s₂ r → r.length = T`
* `d₁`: the depth of the first goal, or of each goal of the first model
* `d₂`: the depth of the second goal, or of each goal of the second model
* `hd₁`: every listed goal `g` of the first model holds along the plays from `s₁` at the index
  `d₁ g` only
* `hd₂`: every listed goal `g` of the second model holds along the plays from `s₂` at the index
  `d₂ g` only
* `N`: a bound on the depths (implicit)
* `hN`: `∀ g ∈ M₁.goals h, d₁ g < N`
* `ζ`: the exponent `ζ` (implicit)
* `hζ`: `1 ≤ ζ`

The result is the equation. -/
theorem limitICount_prodStay_layers {M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K}
    {M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K} {π₁ : St₁ → FinDist K Ar₁} {π₂ : St₂ → FinDist K Ar₂}
    {h : Fin n} (hA₁ : M₁.FormAdm π₁ h) (hA₂ : M₂.FormAdm π₂ h) {s₁ : St₁} {s₂ : St₂} {T : ℕ}
    (hT₁ : ∀ r, M₁.IsPlay s₁ r → r.length = T) (hT₂ : ∀ r, M₂.IsPlay s₂ r → r.length = T)
    (d₁ : Γ₁ → ℕ) (d₂ : Γ₂ → ℕ)
    (hd₁ : ∀ g ∈ M₁.goals h, ∀ r, M₁.IsPlay s₁ r → limitIOnlyAt (M₁.target g) (d₁ g) (s₁ :: r))
    (hd₂ : ∀ g ∈ M₂.goals h, ∀ r, M₂.IsPlay s₂ r → limitIOnlyAt (M₂.target g) (d₂ g) (s₂ :: r))
    {N : ℕ} (hN : ∀ g ∈ M₁.goals h, d₁ g < N) {ζ : ℕ} (hζ : 1 ≤ ζ) :
    limitICount (1 : K) ζ (M₁.prodStay M₂) (RoundModel.prodStayPolicy M₁ M₂ π₁ π₂) h (s₁, s₂)
      = ((List.range N).map fun k =>
          limitILayer 1 ζ M₁ π₁ h d₁ s₁ k * limitILayer 1 ζ M₂ π₂ h d₂ s₂ k).sum := by
  have hR : ∀ k, limitILayer (1 : K) ζ M₁ π₁ h d₁ s₁ k * limitILayer 1 ζ M₂ π₂ h d₂ s₂ k
      = (((M₁.goals h).product (M₂.goals h)).map fun G =>
          if d₁ G.1 = k then (if d₂ G.2 = k then limitICap (1 : K) M₁ π₁ h G.1 s₁ ^ ζ
            * limitICap 1 M₂ π₂ h G.2 s₂ ^ ζ else 0) else 0).sum := by
    intro k
    unfold limitILayer
    rw [limitI_sum_filter, limitI_sum_filter, ← limitI_sum_product]
    refine congrArg List.sum (List.map_congr_left fun G _ => ?_)
    split_ifs <;> simp
  rw [List.map_congr_left fun k _ => hR k, limitI_sum_comm]
  unfold limitICount
  show (((M₁.goals h).product (M₂.goals h)).map fun G =>
    limitICap (1 : K) (M₁.prodStay M₂) (RoundModel.prodStayPolicy M₁ M₂ π₁ π₂) h G (s₁, s₂)
      ^ ζ).sum = _
  refine congrArg List.sum (List.map_congr_left fun G hG => ?_)
  obtain ⟨hg₁, hg₂⟩ := List.mem_product.1 hG
  show limitICap (1 : K) _ _ h (G.1, G.2) _ ^ ζ = _
  rw [limitICap_prodStay_layer hA₁ hA₂ hg₁ hg₂ hT₁ hT₂ (hd₁ _ hg₁) (hd₂ _ hg₂)]
  have e : ∀ k, (if d₁ G.1 = k then (if d₂ G.2 = k then limitICap (1 : K) M₁ π₁ h G.1 s₁ ^ ζ
      * limitICap 1 M₂ π₂ h G.2 s₂ ^ ζ else 0) else 0)
      = if k = d₁ G.1 then (if d₁ G.1 = d₂ G.2 then limitICap (1 : K) M₁ π₁ h G.1 s₁ ^ ζ
        * limitICap 1 M₂ π₂ h G.2 s₂ ^ ζ else 0) else 0 := by
    intro k
    by_cases h1 : d₁ G.1 = k
    · subst h1
      by_cases h2 : d₂ G.2 = d₁ G.1
      · simp [h2]
      · simp [h2, Ne.symm h2]
    · simp [h1, Ne.symm h1]
  rw [List.map_congr_left fun k _ => e k, limitI_sum_range_ite, ite_eq_left (hN _ hg₁)]
  split_ifs with hd
  · rw [mul_pow]
  · exact zero_pow (by omega)
end LayersField

/-! ### Chains of unequal heights -/

/-- **The chain of height `T`**: the states `T, T − 1, …, 0` of `Fin (T + 1)`, each step lowering
the state by one, `0` terminal; singleton goals of all states; no choices.

* `K`: the scalars
* `[One K]`: the weight 1 of the point masses
* `T`: the height

The result is a model with one human. -/
def limitIChain (K : Type) [One K] (T : ℕ) : RoundModel 1 (Fin (T + 1)) Unit Unit (Fin (T + 1)) K
    where
  terminal r := decide (r.val = 0)
  robotMenu _ := [()]
  humanMenu _ _ := [()]
  trans r _ _ := FinDist.pure ⟨r.val - 1, by omega⟩
  rank r := r.val
  goals _ := List.finRange (T + 1)
  target g r := decide (r = g)
  cond _ _ _ := FinDist.pure [()]
  joint _ := FinDist.pure [()]
  weight := FinDist.pure (Fin.last T)

section ChainLaws
variable {K : Type} [Semiring K] [PartialOrder K] [IsOrderedRing K]

/-- The chain lies in the Round domain.

* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`, `[Nontrivial K]`: an ordered semiring
  with `0 ≠ 1`
* `T`: the height

The result is `(limitIChain K T).WF`. -/
theorem limitIChain_wf [Nontrivial K] (T : ℕ) : (limitIChain K T).WF where
  form :=
    { robotMenu_ok := fun _ _ => ⟨by simp [limitIChain], by simp [limitIChain]⟩
      humanMenu_ok := fun _ _ _ => ⟨by simp [limitIChain], by simp [limitIChain]⟩
      trans_prob := fun _ _ _ _ _ _ => FinDist.isProb_pure _
      rank_lt := fun s hs _ _ _ _ s' hc => by
        obtain rfl := FinDist.Charges.of_pure hc
        simp only [limitIChain, decide_eq_false_iff_not] at hs ⊢
        omega }
  goals_nodup _ := List.nodup_finRange _
  cond_joint _ _ _ _ _ := by
    refine ⟨FinDist.isProb_pure _, fun as has => ?_⟩
    obtain rfl := FinDist.Charges.of_pure has
    exact ⟨rfl, by simp, fun _ a _ => by simp [limitIChain]⟩
  joint_joint _ _ := by
    refine ⟨FinDist.isProb_pure _, fun as has => ?_⟩
    obtain rfl := FinDist.Charges.of_pure has
    exact ⟨rfl, by simp, fun _ a _ => by simp [limitIChain]⟩
  coverage _ s := ⟨s, List.mem_finRange s, by simp [limitIChain]⟩

/-- The chain has the laws that the capability reads.

* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`, `[Nontrivial K]`: an ordered semiring
  with `0 ≠ 1`
* `T`: the height
* `h`: the human

The result is the conjunction of the form's laws, the policy and the joint laws. -/
theorem limitIChain_formAdm [Nontrivial K] (T : ℕ) (h : Fin 1) :
    (limitIChain K T).toRoundForm.WF ∧ IsPolicy (limitIChain K T).robotMenu (unitPolicy (K := K))
      ∧ ∀ g ∈ (limitIChain K T).goals h, (limitIChain K T).toRoundForm.IsJoint
        ((limitIChain K T).cond h g) :=
  ⟨(limitIChain_wf T).form, unitPolicy_isPolicy _ fun _ => rfl,
    fun g hg => (limitIChain_wf T).cond_joint h g hg⟩
end ChainLaws

section ChainField
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The play of the chain of height 1 from its top.

* `K`: the scalars
* `[Field K]`: the arithmetic of a field
* `h`: the human
* `g`: the goal label

The result is `FinDist.pure [0]`. -/
theorem limitIChain_restLaw_one (h : Fin 1) (g : Fin 2) :
    (limitIChain K 1).restLaw unitPolicy ((limitIChain K 1).cond h g) (Fin.last 1)
      = FinDist.pure [0] := by
  show (limitIChain K 1).restLawAux unitPolicy (fun _ => FinDist.pure [()]) 1 (Fin.last 1) = _
  have hs : (limitIChain K 1).stepLaw unitPolicy (fun _ => FinDist.pure [()]) (Fin.last 1)
      = FinDist.pure 0 := by
    simp [RoundForm.stepLaw, unitPolicy, limitI_pure_bind, limitIChain]
  simp only [RoundForm.restLawAux, hs, limitI_pure_bind]
  simp [limitIChain]
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The play of the chain of height 2 from its top.

* `K`: the scalars
* `[Field K]`: the arithmetic of a field
* `h`: the human
* `g`: the goal label

The result is `FinDist.pure [1, 0]`. -/
theorem limitIChain_restLaw_two (h : Fin 1) (g : Fin 3) :
    (limitIChain K 2).restLaw unitPolicy ((limitIChain K 2).cond h g) (Fin.last 2)
      = FinDist.pure [1, 0] := by
  show (limitIChain K 2).restLawAux unitPolicy (fun _ => FinDist.pure [()]) 2 (Fin.last 2) = _
  have hs : ∀ x : Fin 3, (limitIChain K 2).stepLaw unitPolicy (fun _ => FinDist.pure [()]) x
      = FinDist.pure ⟨x.val - 1, by omega⟩ := by
    intro x
    simp [RoundForm.stepLaw, unitPolicy, limitI_pure_bind, limitIChain]
  simp only [RoundForm.restLawAux, hs, limitI_pure_bind]
  simp [limitIChain]
  rfl

/-- **Plan task 3.11 (c), the layers need one common height**: for the chains of heights 1 and 2
(each with its leaf at one height) and the depth `T − g`, at `γ_h = 1` the product's count is 3 and
`∑_k A¹_k A²_k` is 2.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `ζ`: the exponent `ζ` (implicit)
* `hζ`: `1 ≤ ζ`

The result is the conjunction of the two values. -/
theorem limitI_chains_unequal {ζ : ℕ} (hζ : 1 ≤ ζ) :
    limitICount (1 : K) ζ ((limitIChain K 1).prodStay (limitIChain K 2))
        (RoundModel.prodStayPolicy (limitIChain K 1) (limitIChain K 2) unitPolicy unitPolicy) 0
        (Fin.last 1, Fin.last 2) = 3 ∧
    ((List.range 3).map fun k =>
        limitILayer (1 : K) ζ (limitIChain K 1) unitPolicy 0 (fun g => 1 - g.val) (Fin.last 1) k
        * limitILayer 1 ζ (limitIChain K 2) unitPolicy 0 (fun g => 2 - g.val) (Fin.last 2) k).sum
      = 2 := by
  have hz : ζ ≠ 0 := by omega
  have c1 : ∀ g : Fin 2, limitICap (1 : K) (limitIChain K 1) unitPolicy 0 g (Fin.last 1) = 1 := by
    intro g
    unfold limitICap
    rw [limitIChain_restLaw_one, FinDist.expect_pure]
    fin_cases g <;> simp [limitIHit, limitIChain, List.findIdx?_cons]
  have c2 : ∀ g : Fin 3, limitICap (1 : K) (limitIChain K 2) unitPolicy 0 g (Fin.last 2) = 1 := by
    intro g
    unfold limitICap
    rw [limitIChain_restLaw_two, FinDist.expect_pure]
    fin_cases g <;> simp [limitIHit, limitIChain, List.findIdx?_cons]
  refine ⟨?_, ?_⟩
  · unfold limitICount
    rw [List.map_congr_left fun G hG => by
      obtain ⟨hg₁, hg₂⟩ := List.mem_product.1 hG
      show limitICap (1 : K) _ _ 0 (G.1, G.2) _ ^ ζ = _
      rw [limitICap_prodStay ⟨(limitIChain_formAdm 1 0).1, (limitIChain_formAdm 1 0).2.1,
          (limitIChain_formAdm 1 0).2.2⟩ ⟨(limitIChain_formAdm 2 0).1,
          (limitIChain_formAdm 2 0).2.1, (limitIChain_formAdm 2 0).2.2⟩ hg₁ hg₂,
        limitIChain_restLaw_one, limitIChain_restLaw_two, FinDist.expect_pure,
        FinDist.expect_pure]]
    simp [RoundModel.prodStay, limitIChain, List.product, List.finRange, limitIHit, limitIPairT,
      limitIPadZip, List.findIdx?_cons, zero_pow hz]
    norm_num
  · have L1 : ∀ k, limitILayer (1 : K) ζ (limitIChain K 1) unitPolicy 0 (fun g => 1 - g.val)
        (Fin.last 1) k
          = (((List.finRange 2).filter fun g : Fin 2 => 1 - g.val = k).length : K) := by
      intro k
      unfold limitILayer
      rw [List.map_congr_left fun g _ => by rw [c1, one_pow]]
      simp
      rfl
    have L2 : ∀ k, limitILayer (1 : K) ζ (limitIChain K 2) unitPolicy 0 (fun g => 2 - g.val)
        (Fin.last 2) k
          = (((List.finRange 3).filter fun g : Fin 3 => 2 - g.val = k).length : K) := by
      intro k
      unfold limitILayer
      rw [List.map_congr_left fun g _ => by rw [c2, one_pow]]
      simp
      rfl
    simp only [L1, L2]
    simp [List.range_succ, List.finRange, List.filter]
    norm_num
end ChainField

end SafeAgents

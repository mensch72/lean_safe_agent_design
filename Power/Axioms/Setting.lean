import Mathlib

/-!
# The setting of the EMPO paper (S-ADT), in its own types

Plan task 3.8 (a), step A1 of `notes/power-axiomatics.md`. The source is the EMPO paper
(Heitzig and Potham 2026, ADT version), section "Measuring, Aggregating, and Softly Maximizing
Human (Em)Power(ment)", paragraphs *Framework* and *Set of possible goals*. Everything is stated
as the paper has it, over a linearly ordered field `K` (plan decision 15). No metric is defined
here, and nothing of the core of this repository is used.

What the paper fixes, and how it is represented:

* a robot and finitely many humans `H`; action sets that may depend on the state
  (`availR`, `availH`), inside finite action types `Ar`, `Ah h`;
* a stochastic game form with a transition kernel `trans s a_r a_H`, finite and acyclic, with a
  set of terminal states (`terminal`; acyclicity is the named predicate `GameForm.Acyclic`);
* for each human a set `𝒢_h` of possible goals, each a set of states (`GoalSets`: labels `G h`
  with a meaning map `goal h : G h → Finset S`); coverage (G1) is the predicate
  `GoalSets.Coverage`;
* a goal-conditioned human policy `π_H(s, g) ∈ Δ(A_H)` for goal profiles `g`, and the robot's
  policy `π_r(s) ∈ Δ(A_r)` (`Profile`).

Readings that the paper leaves open, each named (the axioms that use them will say which they
take):

* **Goal labels.** The paper's `𝒢_h` is a *set* of sets of states, so two goals with the same
  states are one goal. Here goals are labels with a meaning map; `GoalSets.Distinct` says the
  meaning map is injective, which is the paper's reading.
* **Averaging over the other humans' goals** (paper axiom (C1): "`π_{-h}` is averaged over all
  possible goals of `h' ≠ h`"). The averaging law is a parameter `Profile.avg h s`, a law over
  whole goal profiles of which the `h`-component is ignored; the paper's reading is presumably
  the uniform law (`Dist.uniform`), the plan's working default allows any law per state
  (plan task 3.1 (c)).
* **The human's own goal inside the joint policy.** The step law of human `h` pursuing `g_h`
  feeds the profile `Function.update gs h g_h` into the joint policy, with `gs` drawn from the
  averaging law: the paper writes `π_h(g_h)` and `π_{-h}` separately, and this is the reading in
  which both come from the one joint policy `π_H`.
-/

namespace SafeAgents.Power

open Finset

/-! ## Finite probability distributions over an ordered field -/

/-- A probability distribution on a finite type, with weights in a linearly ordered field. -/
structure Dist (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (α : Type*) [Fintype α] where
  /-- the weight of each point -/
  p : α → K
  nonneg : ∀ a, 0 ≤ p a
  sum_one : ∑ a, p a = 1

namespace Dist

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type*} [Fintype α]

/-- The point mass at `a`. -/
def pure [DecidableEq α] (a : α) : Dist K α where
  p b := if b = a then 1 else 0
  nonneg b := by split_ifs <;> simp
  sum_one := by simp

/-- The uniform distribution on a non-empty finite type. -/
def uniform [Nonempty α] : Dist K α where
  p _ := 1 / (Fintype.card α : K)
  nonneg _ := by positivity
  sum_one := by
    have h : (Fintype.card α : K) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp [Finset.card_univ, h]

/-- The support of a distribution: the points of non-zero weight. -/
def support (d : Dist K α) : Set α := {a | d.p a ≠ 0}

theorem p_le_one (d : Dist K α) (a : α) : d.p a ≤ 1 := by
  rw [← d.sum_one]
  exact Finset.single_le_sum (fun b _ => d.nonneg b) (Finset.mem_univ a)

end Dist

/-! ## The game form -/

/-- A stochastic game form of the EMPO paper: one robot, finitely many humans, state-dependent
action sets inside finite action types, a transition kernel and a set of terminal states. The
finiteness and acyclicity that the paper assumes are `Fintype` instances and the predicate
`Acyclic`. -/
structure GameForm (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] where
  /-- the states -/
  S : Type
  [instFintypeS : Fintype S]
  [instDecEqS : DecidableEq S]
  /-- the humans -/
  H : Type
  [instFintypeH : Fintype H]
  [instDecEqH : DecidableEq H]
  /-- the robot's actions -/
  Ar : Type
  [instFintypeAr : Fintype Ar]
  [instDecEqAr : DecidableEq Ar]
  /-- the actions of each human -/
  Ah : H → Type
  [instFintypeAh : ∀ h, Fintype (Ah h)]
  [instDecEqAh : ∀ h, DecidableEq (Ah h)]
  /-- the robot's action set `A_r(s)` -/
  availR : S → Finset Ar
  /-- human `h`'s action set `A_h(s)` -/
  availH : (h : H) → S → Finset (Ah h)
  /-- the terminal states `S^⊤` -/
  terminal : S → Prop
  [decTerminal : DecidablePred terminal]
  /-- the transition kernel `P(s' | s, a_r, a_H)` -/
  trans : S → Ar → ((h : H) → Ah h) → Dist K S

attribute [instance] GameForm.instFintypeS GameForm.instDecEqS GameForm.instFintypeH
  GameForm.instDecEqH GameForm.instFintypeAr GameForm.instDecEqAr GameForm.instFintypeAh
  GameForm.instDecEqAh GameForm.decTerminal

namespace GameForm

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (Γ : GameForm K)

/-- An action profile `(a_r, a_H)` is available at `s`. -/
def Available (s : Γ.S) (ar : Γ.Ar) (aH : (h : Γ.H) → Γ.Ah h) : Prop :=
  ar ∈ Γ.availR s ∧ ∀ h, aH h ∈ Γ.availH h s

/-- Every player has an action at every non-terminal state. -/
def ActionsNonempty : Prop :=
  ∀ s, ¬ Γ.terminal s → (Γ.availR s).Nonempty ∧ ∀ h, (Γ.availH h s).Nonempty

/-- Acyclicity (the paper: "the game form is finite and acyclic"): a rank on the states that
every possible transition from a non-terminal state under available actions strictly lowers. -/
def Acyclic : Prop :=
  ∃ rank : Γ.S → ℕ, ∀ s, ¬ Γ.terminal s → ∀ ar aH, Γ.Available s ar aH →
    ∀ s', (Γ.trans s ar aH).p s' ≠ 0 → rank s' < rank s

end GameForm

/-! ## Goals -/

/-- The humans' possible goals: for each human `h` a finite type of goal labels `G h` and the
meaning of each label, a set of states (`goal h g`, the paper's `g_h ⊆ S`). -/
structure GoalSets {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (Γ : GameForm K) where
  /-- the goal labels of each human -/
  G : Γ.H → Type
  [instFintypeG : ∀ h, Fintype (G h)]
  [instDecEqG : ∀ h, DecidableEq (G h)]
  /-- the set of states in which a goal counts as attained -/
  goal : (h : Γ.H) → G h → Finset Γ.S

attribute [instance] GoalSets.instFintypeG GoalSets.instDecEqG

namespace GoalSets

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {Γ : GameForm K}
variable (𝒢 : GoalSets Γ)

/-- Paper axiom (G1), coverage: every state lies in some goal of every human. -/
def Coverage : Prop := ∀ h s, ∃ g, s ∈ 𝒢.goal h g

/-- The paper's reading of `𝒢_h` as a set of sets of states: distinct labels mean distinct
goals. -/
def Distinct : Prop := ∀ h, Function.Injective (𝒢.goal h)

/-- A goal profile: one goal label for every human. -/
abbrev Profile := (h : Γ.H) → 𝒢.G h

end GoalSets

/-! ## Policies -/

/-- The policies of the setting: the robot's policy `π_r`, the goal-conditioned joint policy of
the humans `π_H(s, g)`, and, per human and state, the law `avg h s` with which the other humans'
goals are averaged (paper axiom (C1)); the `h`-component of a profile drawn from `avg h s` is
ignored. -/
structure Profile {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (Γ : GameForm K) (𝒢 : GoalSets Γ) where
  /-- the robot's policy -/
  πr : Γ.S → Dist K Γ.Ar
  /-- the humans' goal-conditioned joint policy -/
  πH : Γ.S → 𝒢.Profile → Dist K ((h : Γ.H) → Γ.Ah h)
  /-- the law of the other humans' goals, for human `h` at state `s` -/
  avg : Γ.H → Γ.S → Dist K 𝒢.Profile

namespace Profile

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {Γ : GameForm K} {𝒢 : GoalSets Γ} (π : Profile Γ 𝒢)

/-- The policies put weight only on available actions. -/
def Legal : Prop :=
  ∀ s, (∀ ar, (π.πr s).p ar ≠ 0 → ar ∈ Γ.availR s) ∧
    ∀ gs aH, (π.πH s gs).p aH ≠ 0 → ∀ h, aH h ∈ Γ.availH h s

/-- The paper's reading of the averaging in (C1), presumably: the other humans' goals are
averaged uniformly, in every state and for every human. -/
def UniformAveraging [∀ h, Nonempty (𝒢.G h)] : Prop :=
  ∀ h s, π.avg h s = Dist.uniform

/-- The one-step law of the successor `s'` of `s` when human `h` pursues goal `g`, the other
humans' goals are averaged with `avg h s`, and everyone follows `π`: the law of `s' ∼ s, π_h(g),
π_{-h}, π_r` in the paper's recursion for GAC. -/
def stepLaw (h : Γ.H) (g : 𝒢.G h) (s s' : Γ.S) : K :=
  ∑ ar, (π.πr s).p ar * ∑ gs, (π.avg h s).p gs *
    ∑ aH, (π.πH s (Function.update gs h g)).p aH * (Γ.trans s ar aH).p s'

theorem stepLaw_nonneg (h : Γ.H) (g : 𝒢.G h) (s s' : Γ.S) : 0 ≤ π.stepLaw h g s s' :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ((π.πr s).nonneg _) <|
    Finset.sum_nonneg fun _ _ => mul_nonneg ((π.avg h s).nonneg _) <|
      Finset.sum_nonneg fun _ _ => mul_nonneg ((π.πH s _).nonneg _) ((Γ.trans s _ _).nonneg _)

theorem sum_stepLaw (h : Γ.H) (g : 𝒢.G h) (s : Γ.S) : ∑ s', π.stepLaw h g s s' = 1 := by
  unfold stepLaw
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [← (π.πr s).sum_one]
  refine Finset.sum_congr rfl fun ar _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  conv_rhs => rw [← mul_one ((π.πr s).p ar)]
  congr 1
  rw [← (π.avg h s).sum_one]
  refine Finset.sum_congr rfl fun gs _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, (Γ.trans s ar _).sum_one, mul_one, (π.πH s _).sum_one, mul_one]

/-- The one-step law as a distribution. -/
def step (h : Γ.H) (g : 𝒢.G h) (s : Γ.S) : Dist K Γ.S where
  p := π.stepLaw h g s
  nonneg := π.stepLaw_nonneg h g s
  sum_one := π.sum_stepLaw h g s

/-- The probability that human `h`, pursuing `g`, follows the finite trajectory `s₀ s₁ … sₙ`
from `s₀` (1 for a trajectory of one state, 0 for the empty list): the trajectory probabilities
of paper axiom (C1). -/
def pathProb (h : Γ.H) (g : 𝒢.G h) : List Γ.S → K
  | [] => 0
  | [_] => 1
  | s :: s' :: rest => π.stepLaw h g s s' * pathProb h g (s' :: rest)

end Profile

end SafeAgents.Power

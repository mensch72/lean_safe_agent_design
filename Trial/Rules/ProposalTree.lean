import Responsibility.RF
import Trial.Rules.ProposalHarm

/-!
# The play of the proposed rule as a decision tree (trial)

The responsibility library (`Responsibility/`) measures responsibility in decision trees. This file
turns a play of the model of `Trial/Rules/Proposal.lean` into such a tree. The degrees of the
library are computed in it in `Trial/Rules/ProposalDegree.lean`.

**The bridge** (definitions for the user's review):

* `Proposal.playSig`: the robot has one information set per state, with one action per entry of the
  menu. So a strategy of the tree is a policy of the robot that draws nothing by chance.
* `Proposal.robotTree`: at a state that is not terminal the robot decides. Then chance picks the
  next state, with the probabilities of the model. Here chance also stands for **the humans**, since
  the model predicts them by a law. A play ends at a terminal state, which is the outcome.
* `Proposal.harmEvent`: the event is that the outcome is a harmful end state.

There is no ambiguity in this tree, and nobody but the robot decides in it. If the humans were
agents of their own with unknown behaviour, their choices would be decision nodes; that tree is not
treated here.

**Results.**

* **`like_tree`**: the likelihood of harm in the tree is the probability of harm in the model, if
  the robot follows the strategy.
* `like_draw`: the same for the chance node after an action.

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

open Responsibility (GTree Res Sig Event OwnerMap like)

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

/-- Going through a list by the index is going through its entries.

* `α`, `β`: the entries and the values
* `l`, `hl`: a list that is not empty
* `F`: a function of the entry at an index, if there is one

The result: the values at the indices `0, …, length − 1` are the values of the entries. -/
theorem finRange_map_get {α β : Type} (l : List α) (hl : l ≠ []) (F : Option α → β) :
    ((List.finRange (l.length - 1 + 1)).map fun i : Fin (l.length - 1 + 1) => F l[(i : ℕ)]?) =
      l.map fun a => F (some a) := by
  have h : l.length - 1 + 1 = l.length := Nat.succ_pred_eq_of_pos (List.length_pos_iff.2 hl)
  refine List.ext_getElem (by simp [h]) fun i h1 h2 => ?_
  have h3 : i < l.length := by simpa using h2
  simp [h3]

/-- the likelihood at a decision of the group is the likelihood after the action that its strategy
names.

* `[DecidableEq I]`, `[DecidablePred ε]`: equality in `I` can be decided; it can be decided whether
  `ε` holds
* `S`, `O`, `I`: a signature, the outcomes and the agents (implicit)
* `ag`, `G`: the owners of the information sets, and a group
* `ε`: the event
* `σ`, `τ`: the strategies of the group and of the others
* `y`, `child`, `hy`: a decision node that the group owns
* `r`: a resolution of the ambiguity

The result is the equation. -/
theorem like_decision {S : Sig} {O I : Type} [DecidableEq I] {ag : OwnerMap S I}
    {G : Responsibility.Group I} {ε : Event O} [DecidablePred ε] {σ τ : Responsibility.Profile S}
    {y : S.Y} {child : S.Act y → GTree S O ℝ} (hy : ag y ∈ G) (r : Res (.decision y child)) :
    like ag G ε σ τ (.decision y child) r = like ag G ε σ τ (child (σ y)) (r (σ y)) := by
  simp only [like]
  rw [ite_eq_left hy]

namespace Proposal

/-! ### The possible next states -/

open Classical in
/-- **The next states that are possible**, with their probabilities.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `s`: the state
* `a`: the robot's action

The result is the list of the pairs `(s', P(s'|s,a))` with a probability that is not 0. -/
noncomputable def nextList (D : Proposal n St Ar Ah Γ Θ) (s : St) (a : Ar) : List (St × ℝ) :=
  (nextLaw D.model D.model.joint s a).entries.filter fun q => decide (q.2 ≠ 0)

section

variable {D : Proposal n St Ar Ah Γ Θ}

/-- a place of the menu holds an action, at a state that is not terminal.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `s`, `hs`: a state that is not terminal
* `i`: the place

The result is the action at this place. -/
theorem menu_get (hD : D.Ok) {s : St} (hs : D.model.terminal s = false)
    (i : Fin ((D.model.robotMenu s).length - 1 + 1)) :
    ∃ a, (D.model.robotMenu s)[(i : ℕ)]? = some a := by
  have h1 := List.length_pos_iff.2 (hD.wf.form.robotMenu_ok s hs).1
  have h2 : (i : ℕ) < (D.model.robotMenu s).length := by omega
  exact ⟨_, List.getElem?_eq_getElem h2⟩

/-- the expected value at the next state is a sum over the possible next states.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `f`: the function of the state
* `s`, `a`: the state and the action

The result is `E[f(s')|s,a] = Σ P(s'|s,a)·f(s')`, over the list `nextList`. -/
theorem after_nextList (f : St → ℝ) (s : St) (a : Ar) :
    D.after f s a = ((D.nextList s a).map fun q => q.2 * f q.1).sum := by
  classical
  have h : ∀ l : List (St × ℝ), (l.map fun q => q.2 * f q.1).sum =
      ((l.filter fun q => decide (q.2 ≠ 0)).map fun q => q.2 * f q.1).sum := fun l => by
    induction l with
    | nil => rfl
    | cons q l ih =>
      by_cases hq : q.2 = 0
      · simp [hq, ih]
      · simp [hq, ih]
  refine (h _).trans ?_
  rw [nextList]

/-- a possible next state is charged by the law of the next state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `s`, `a`: the state and the action
* `q`, `hq`: an entry of `nextList`

The result: the state is charged, and the entry is one of the law. -/
theorem mem_nextList {s : St} {a : Ar} {q : St × ℝ} (hq : q ∈ D.nextList s a) :
    (nextLaw D.model D.model.joint s a).Charges q.1 ∧
      q ∈ (nextLaw D.model D.model.joint s a).entries := by
  have h := List.mem_filter.1 hq
  exact ⟨⟨q.2, h.1, of_decide_eq_true h.2⟩, h.1⟩

/-- some next state is possible.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `s`, `hs`, `a`, `ha`: a state that is not terminal and an action of its menu

The result: `nextList` is not empty. -/
theorem nextList_ne_nil (hD : D.Ok) {s : St} (hs : D.model.terminal s = false) {a : Ar}
    (ha : a ∈ D.model.robotMenu s) : D.nextList s a ≠ [] := by
  classical
  obtain ⟨s', w, hw, h0⟩ := exists_charged (nextLaw_isProb hD hs ha)
  exact List.ne_nil_of_mem (List.mem_filter.2 ⟨hw, decide_eq_true h0⟩)

/-- a state of rank 0 is terminal.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `s`, `h`: a state of rank 0

The result is that it is terminal. -/
theorem terminal_of_rank (hD : D.Ok) {s : St} (h : D.model.rank s ≤ 0) :
    D.model.terminal s = true := by
  by_contra hs
  rw [Bool.not_eq_true] at hs
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hD.wf.form.robotMenu_ok s hs).1
  obtain ⟨s', hs'⟩ := exists_charged (nextLaw_isProb hD hs ha)
  have := nextLaw_rank_lt hD.wf hD.wf.joint_joint hs ha hs'
  omega

end

/-! ### The tree -/

/-- **The information sets**: one for each state; its actions are the places in the robot's menu.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `[DecidableEq St]`, `[Fintype St]`: there are finitely many states, and they can be told apart

The result is a signature of the responsibility library. -/
noncomputable def playSig [DecidableEq St] [Fintype St] (D : Proposal n St Ar Ah Γ Θ) : Sig where
  Y := St
  ys := Finset.univ.toList
  mem_ys s := Finset.mem_toList.2 (Finset.mem_univ s)
  act s := .fin ((D.model.robotMenu s).length - 1)

variable [DecidableEq St] [Fintype St]

/-- **The chance node after an action**: the next state is drawn, then the tree goes on.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`: the data
* `T`: the tree from each state on
* `s`: the state
* `a`: the robot's action

The result is a chance node with one child for each possible next state. -/
noncomputable def drawTree (D : Proposal n St Ar Ah Γ Θ) (T : St → GTree D.playSig St ℝ) (s : St)
    (a : Ar) : GTree D.playSig St ℝ :=
  .chance (.fin ((D.nextList s a).length - 1))
    (fun j : Fin ((D.nextList s a).length - 1 + 1) =>
      ((D.nextList s a)[(j : ℕ)]?.map Prod.snd).getD 0)
    (fun j : Fin ((D.nextList s a).length - 1 + 1) =>
      ((D.nextList s a)[(j : ℕ)]?.map fun q => T q.1).getD (.outcome s))

/-- **The tree of the play**: the robot decides at each state, and chance picks the next state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`: the data
* the number: a bound of the number of choices; the rank of the start state is enough
* `s`: the start state

The result is a decision tree of the responsibility library; its outcomes are the end states. -/
noncomputable def robotTree (D : Proposal n St Ar Ah Γ Θ) : ℕ → St → GTree D.playSig St ℝ
  | 0, s => .outcome s
  | N + 1, s => if D.model.terminal s then .outcome s else
      .decision s fun i : Fin ((D.model.robotMenu s).length - 1 + 1) =>
        ((D.model.robotMenu s)[(i : ℕ)]?.map fun a => D.drawTree (D.robotTree N) s a).getD
          (.outcome s)

/-- **The event** whose responsibility is measured: the play ends in a harmful end state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data

The result is a set of end states. -/
abbrev harmEvent (D : Proposal n St Ar Ah Γ Θ) : Event St := fun s => D.harmful s = true

/-- **The place in the menu that a strategy names** at a state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`: the data
* `σ`: the strategy
* `s`: the state

The result is a number; the first action has the place 0. -/
def place (D : Proposal n St Ar Ah Γ Θ) (σ : Responsibility.Profile D.playSig) (s : St) : ℕ :=
  @Fin.val ((D.model.robotMenu s).length - 1 + 1) (σ s)

/-- **The policy of a strategy of the tree**: at each state the robot takes the action at the place
that the strategy names.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `s`: the state
* `D`: the data
* `σ`: the strategy

The result is a policy of the robot. -/
noncomputable def strategyPolicy (D : Proposal n St Ar Ah Γ Θ)
    (σ : Responsibility.Profile D.playSig) (s : St) : FinDist ℝ Ar :=
  ((D.model.robotMenu s)[D.place σ s]?.map FinDist.pure).getD (uniformTie (D.model.robotMenu s))

variable {D : Proposal n St Ar Ah Γ Θ}

/-- the policy of a strategy takes the action that the strategy names.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`: the data (implicit)
* `σ`: the strategy
* `s`, `a`, `h`: a state, and the action at the place that the strategy names there

The result is that this action is taken for sure. -/
theorem strategyPolicy_eq {σ : Responsibility.Profile D.playSig} {s : St} {a : Ar}
    (h : (D.model.robotMenu s)[D.place σ s]? = some a) :
    D.strategyPolicy σ s = FinDist.pure a := by
  rw [strategyPolicy, h]
  rfl

/-- the policy of a strategy is a policy of the robot.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`: the data (implicit)
* `σ`: the strategy

The result is `IsPolicy`. -/
theorem strategyPolicy_isPolicy (σ : Responsibility.Profile D.playSig) :
    IsPolicy D.model.robotMenu (D.strategyPolicy σ) := fun s => by
  cases h : (D.model.robotMenu s)[D.place σ s]? with
  | none =>
    have e : D.strategyPolicy σ s = uniformTie (D.model.robotMenu s) := by
      rw [strategyPolicy, h]
      rfl
    rw [e]
    exact ⟨uniformTie_isTie.onList _, uniformTie_isTie.prob _⟩
  | some a =>
    rw [strategyPolicy_eq h]
    exact ⟨fun b hb => FinDist.Charges.of_pure hb ▸ List.mem_of_getElem? h,
      fun _ => FinDist.isProb_pure _⟩

/-- the tree at a terminal state is an outcome.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`: the data (implicit)
* `N`: the bound of the number of choices
* `s`, `hs`: a terminal state

The result is the equation. -/
theorem robotTree_end (N : ℕ) {s : St} (hs : D.model.terminal s = true) :
    D.robotTree N s = .outcome s := by
  cases N with
  | zero => rfl
  | succ N =>
    rw [robotTree]
    exact ite_eq_left hs

/-- the tree at a state that is not terminal starts with a decision of the robot.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`: the data (implicit)
* `N`: one less than the bound of the number of choices
* `s`, `hs`: a state that is not terminal

The result is the equation. -/
theorem robotTree_go (N : ℕ) {s : St} (hs : D.model.terminal s = false) :
    D.robotTree (N + 1) s = .decision s fun i : Fin ((D.model.robotMenu s).length - 1 + 1) =>
      ((D.model.robotMenu s)[(i : ℕ)]?.map fun a => D.drawTree (D.robotTree N) s a).getD
        (.outcome s) := by
  rw [robotTree]
  exact ite_eq_right (by rw [hs]; exact Bool.false_ne_true)

/-! ### The likelihood of harm -/

variable {I : Type} [DecidableEq I] {ag : OwnerMap D.playSig I} {G : Responsibility.Group I}

/-- **The likelihood of harm after an action** is an expected value, if it is known at the possible
next states.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `I`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have, the constraints
  (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq I]`: equality in `St` can be decided; `St` is
  finite; equality in `I` can be decided
* `D`, `hD`: the data and their laws
* `ag`, `G`: the owners of the information sets, and a group
* `σ`, `τ`: the strategies of the group and of the others
* `s`, `hs`, `a`, `ha`: a state that is not terminal and an action of its menu
* `T`, `f`, `h`: the tree from each state on, and its likelihood of harm at the possible next states
* `r`: a resolution of the ambiguity; there is none

The result is `E[f(s')|s,a]`. -/
theorem like_draw (hD : D.Ok) {σ τ : Responsibility.Profile D.playSig} {s : St}
    (hs : D.model.terminal s = false) {a : Ar} (ha : a ∈ D.model.robotMenu s)
    {T : St → GTree D.playSig St ℝ} {f : St → ℝ}
    (h : ∀ q ∈ D.nextList s a, ∀ r, like ag G D.harmEvent σ τ (T q.1) r = f q.1)
    (r : Res (D.drawTree T s a)) :
    like ag G D.harmEvent σ τ (D.drawTree T s a) r = D.after f s a := by
  have key : ∀ o : Option (St × ℝ), (∀ q, o = some q → q ∈ D.nextList s a) →
      ∀ r : Res ((o.map fun q => T q.1).getD (.outcome s)), (o.map Prod.snd).getD 0 *
        like ag G D.harmEvent σ τ ((o.map fun q => T q.1).getD (.outcome s)) r =
          (o.map fun q => q.2 * f q.1).getD 0 := fun o ho r => by
    cases o with
    | none => exact zero_mul _
    | some q => exact congrArg (q.2 * ·) (h q (ho q rfl) r)
  rw [after_nextList]
  exact (congrArg List.sum (List.map_congr_left fun j _ =>
    key _ (fun q hq => List.mem_of_getElem? hq) (r j))).trans (congrArg List.sum
      (finRange_map_get (D.nextList s a) (nextList_ne_nil hD hs ha) fun o =>
        (o.map fun q => q.2 * f q.1).getD 0))

/-- **The likelihood of harm in the tree is the probability of harm in the model.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `I`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have, the constraints
  (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq I]`: equality in `St` can be decided; `St` is
  finite; equality in `I` can be decided
* `D`, `hD`: the data and their laws
* `ag`, `G`, `hG`: the owners of the information sets, and a group that owns all of them
* `σ`, `τ`: the strategies of the group and of the others; the second is not read
* `N`, `s`, `h`: a bound of the number of choices that is at least the rank of the start state

The result holds for every resolution of the ambiguity; there is none. -/
theorem like_tree (hD : D.Ok) (hG : ∀ y, ag y ∈ G) (σ τ : Responsibility.Profile D.playSig) :
    ∀ (N : ℕ) (s : St), D.model.rank s ≤ N → ∀ r : Res (D.robotTree N s),
      like ag G D.harmEvent σ τ (D.robotTree N s) r = D.harmChance (D.strategyPolicy σ) s := by
  have fin : ∀ (N : ℕ) (s : St), D.model.terminal s = true → ∀ r : Res (D.robotTree N s),
      like ag G D.harmEvent σ τ (D.robotTree N s) r = D.harmChance (D.strategyPolicy σ) s :=
    fun N s hs => by
      rw [robotTree_end N hs, (harm_end _ hs).2]
      exact fun _ => rfl
  intro N
  induction N with
  | zero => exact fun s h => fin 0 s (terminal_of_rank hD h)
  | succ N ih =>
    intro s h
    cases hs : D.model.terminal s with
    | true => exact fin _ s hs
    | false =>
      obtain ⟨a, ha⟩ : ∃ a, (D.model.robotMenu s)[D.place σ s]? = some a := menu_get hD hs (σ s)
      have hm := List.mem_of_getElem? ha
      have key : ∀ o : Option Ar, o = some a →
          ∀ r : Res ((o.map fun a => D.drawTree (D.robotTree N) s a).getD (.outcome s)),
            like ag G D.harmEvent σ τ ((o.map fun a => D.drawTree (D.robotTree N) s a).getD
              (.outcome s)) r = D.after (D.harmChance (D.strategyPolicy σ)) s a := by
        rintro _ rfl r
        refine like_draw hD hs hm (fun q hq r => ih q.1 ?_ r) r
        have := nextLaw_rank_lt hD.wf hD.wf.joint_joint hs hm (mem_nextList hq).1
        omega
      rw [robotTree_go N hs, harmChance_step hD (strategyPolicy_isPolicy σ) hs,
        strategyPolicy_eq ha, FinDist.expect_pure]
      exact fun r => (like_decision (hG s) r).trans (key _ ha (r (σ s)))

end Proposal

end SafeAgents.Constrained

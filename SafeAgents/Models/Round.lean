import SafeAgents.Models.Humans

/-!
# The Round domain

The EMPO paper's setting under its coverage condition (G1): discrete time with rounds of equal
length, a state that everyone observes at each round, many humans and one robot, finite and acyclic,
goal sets that cover the states (plan decision 16). It is written twice: as a type (`RoundModel`)
and as a predicate on the general layer (`IsRound`). No metric is defined. The statements on the
interpretation that are not yet proved, and the examples, are trial statements.

Moved from `Trial/Power/Round.lean` in Phase A, step 1 (`notes/phase-a-move.md`), with names,
statements, proofs and documentation comments unchanged. Specification: `notes/model-design.md`,
Sections 8.2 and 8.3, with Sections 2.11 and 3.3.
-/

namespace SafeAgents

/-! ### Additions to the distributions -/

namespace FinDist

variable {K α : Type}

/-- **The product of a list of weighted lists**: the law of the list of independent draws, one
from each entry.  Mathematically `d₁ ⊗ ⋯ ⊗ dₖ`, the product measure on lists of length `k`:
the list `[a₁, …, aₖ]` gets the weight `d₁(a₁) ⋯ dₖ(aₖ)`.

* `K`: the scalars
* `α`: the outcomes of each draw
* `[One K]`, `[Mul K]`: the 1 of the empty product and the products of weights

The result is a function from the list `[d₁, …, dₖ]` of laws to a weighted list of lists. -/
def sequence [One K] [Mul K] : List (FinDist K α) → FinDist K (List α)
  | [] => pure []
  | d :: ds => d.bind fun a => (sequence ds).map fun as => a :: as

/-- The product of probabilities is a probability.  Stated for every list `ds` of weighted lists
each of which is a probability.

* `K`, `α`: the scalars and the outcomes
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring
* `ds`: the list of weighted lists, under the hypothesis (unnamed) that each is a probability

The result is that `sequence ds` is a probability. -/
theorem sequence_isProb [Semiring K] [PartialOrder K] [IsOrderedRing K] :
    ∀ ds : List (FinDist K α), (∀ d ∈ ds, d.IsProb) → (sequence ds).IsProb
  | [], _ => isProb_pure _
  | d :: ds, h => IsProb.bind (h d (by simp)) fun _ _ _ =>
      (sequence_isProb ds fun d' hd' => h d' (by simp [hd'])).map _

/-- A list that the product charges has one entry from each factor, charged by that factor.  Stated
for every list `ds` of weighted lists and every list `as` that `sequence ds` charges.

* `K`, `α`: the scalars and the outcomes
* `[MulZeroOneClass K]`: the 0, 1 and products of weights
* `ds`: the list of weighted lists, the factors
* `as`: the list, under the hypothesis (unnamed) that `sequence ds` charges it

The result is that `as` has the length of `ds` and that entry `i` of `as` is charged by entry `i`
of `ds`, for every `i`. -/
theorem sequence_charges [MulZeroOneClass K] :
    ∀ (ds : List (FinDist K α)) (as : List α), (sequence ds).Charges as →
      as.length = ds.length ∧ ∀ (i : ℕ) (d : FinDist K α) (a : α),
        ds[i]? = some d → as[i]? = some a → d.Charges a
  | [], as, h => by
      obtain rfl := Charges.of_pure h
      exact ⟨rfl, fun i d a hd _ => by simp at hd⟩
  | d :: ds, as, h => by
      obtain ⟨a, ha, hab⟩ := Charges.of_bind h
      obtain ⟨t, ht, rfl⟩ := charges_map_iff.1 hab
      obtain ⟨hl, hrest⟩ := sequence_charges ds t ht
      refine ⟨by simp [hl], fun i d' a' hd' ha' => ?_⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hd' ha'
        subst hd' ha'; exact ha
      | succ i =>
        simp only [List.getElem?_cons_succ] at hd' ha'
        exact hrest i d' a' hd' ha'

/-! #### A joint law as conditional laws of its entries (Section 3.3) -/

/-- The mass that `d` gives to the lists that begin with `as`: `d({l : as is a prefix of l})`.

* `K`, `α`: the scalars and the entries of the lists
* `[AddMonoid K]`: the sums of weights
* `[DecidableEq α]`: equality of entries is decidable, to test the prefix
* `d`: the weighted list of lists
* `as`: the prefix

The result is an element of `K`. -/
def prefixMass [AddMonoid K] [DecidableEq α] (d : FinDist K (List α)) (as : List α) : K :=
  (d.filter fun l => decide (as <+: l)).mass

/-- The mass that `d` gives to the lists whose entry number `k` is `a`: `d({l : l_k = a})`, the law
of the entry `k` alone.

* `K`, `α`: the scalars and the entries of the lists
* `[AddMonoid K]`: the sums of weights
* `[DecidableEq α]`: equality of entries is decidable
* `d`: the weighted list of lists
* `k`: the index of the entry, from 0
* `a`: the value of the entry

The result is an element of `K`. -/
def coordMass [AddMonoid K] [DecidableEq α] (d : FinDist K (List α)) (k : ℕ) (a : α) : K :=
  (d.filter fun l => decide (l[k]? = some a)).mass

/-- **The law of the next entry given the earlier ones**, listed over `menu`; where the earlier
ones have the mass 0, the law of that entry alone (Section 11.1, item 4).  Mathematically
`P(l_j = a | l_0 … l_{j−1} = as) = d(as ++ [a] prefix) / d(as prefix)` with `j` the length of `as`.

* `K`, `α`: the scalars and the entries of the lists
* `[DivisionRing K]`: the division
* `[DecidableEq K]`: the test of the mass 0
* `[DecidableEq α]`: equality of entries
* `d`: the joint law of the lists
* `as`: the earlier entries
* `menu`: the values listed for the next entry

The result is a weighted list over the entries of `menu`. -/
def condNext [DivisionRing K] [DecidableEq K] [DecidableEq α] (d : FinDist K (List α))
    (as : List α) (menu : List α) : FinDist K α :=
  if prefixMass d as = 0 then ⟨menu.map fun a => (a, coordMass d as.length a)⟩
  else ⟨menu.map fun a => (a, prefixMass d (as ++ [a]) / prefixMass d as)⟩

/-- A conditional law charges actions of the menu only.

* `K`, `α`: the scalars and the entries
* `[DivisionRing K]`, `[DecidableEq K]`, `[DecidableEq α]`: as in `condNext`
* `d`: the joint law
* `as`: the earlier entries
* `menu`: the listed values
* `a`: a value
* `h`: the hypothesis that `condNext d as menu` charges `a`

The result is `a ∈ menu`. -/
theorem condNext_charges_mem [DivisionRing K] [DecidableEq K] [DecidableEq α]
    {d : FinDist K (List α)} {as menu : List α} {a : α} (h : (condNext d as menu).Charges a) :
    a ∈ menu := by
  obtain ⟨w, hw, -⟩ := h
  unfold condNext at hw
  split_ifs at hw <;>
  · obtain ⟨a', ha', he⟩ := List.mem_map.1 hw
    cases he
    exact ha'

end FinDist

/-! ### The representation as a type: the paper's stochastic game form -/

/-- **The EMPO paper's stochastic game form**, with one robot and `n` humans, on the core's
weighted lists.  All fields are data; the laws are `RoundForm.WF`.  As in the paper, the form has
no time and no discount factor: a discount factor is a parameter that may occur in a metric,
not a part of a model and not a parameter of the domain (the user's ruling, 3 December 2026).
Mathematically `(𝒮, 𝒮^⊤, 𝒜_r, (𝒜_h)_h, T)` with a rank that witnesses acyclicity.

* `n`: the number of humans; they are `Fin n`
* `St`: the paper's states `𝒮`
* `Ar`: the robot's actions
* `Ah`: the humans' actions, one type for all humans
* `K`: the scalars, the type of the probabilities

The result is the type of such forms. -/
structure RoundForm (n : ℕ) (St Ar Ah K : Type) where
  /-- the terminal states `𝒮^⊤` -/
  terminal : St → Bool
  /-- the robot's actions `𝒜_r(s)` -/
  robotMenu : St → List Ar
  /-- the actions `𝒜_h(s)` of each human -/
  humanMenu : Fin n → St → List Ah
  /-- the transition kernel `T(s′ | s, a)`: the robot's action, and the list of the humans'
  actions in the order of the humans -/
  trans : St → Ar → List Ah → FinDist K St
  /-- a rank that every transition lowers: it witnesses that the form is acyclic -/
  rank : St → ℕ

/-- **A policy of a player with the menu `menu`**, as a function of the state: only actions of the
menu are charged, and where the menu is not empty the policy is a probability.

* `St`: the states
* `A`: the player's actions
* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of a probability
* `menu`: the actions available at each state
* `π`: the policy, a weighted list of actions per state

The result is a proposition. -/
def IsPolicy {St A K : Type} [Semiring K] [PartialOrder K] (menu : St → List A)
    (π : St → FinDist K A) : Prop :=
  ∀ s, (∀ a, (π s).Charges a → a ∈ menu s) ∧ (menu s ≠ [] → (π s).IsProb)

/-- **The product of individual policies, as a joint law** of the humans' joint action: at each
state `s`, the product `⊗_h πh h s` over the humans in their order.

* `n`: the number of humans
* `St`: the states
* `Ah`: the humans' actions
* `K`: the scalars
* `[One K]`, `[Mul K]`: the products of weights
* `πh`: the policy of each human

The result is a joint law per state, a weighted list of lists of actions. -/
def prodJoint {n : ℕ} {St Ah K : Type} [One K] [Mul K] (πh : Fin n → St → FinDist K Ah) :
    St → FinDist K (List Ah) :=
  fun s => FinDist.sequence ((List.finRange n).map fun h => πh h s)

namespace RoundForm

variable {n : ℕ} {St Ar Ah K : Type}

section Laws

variable (F : RoundForm n St Ar Ah K)

/-- The listed actions are actions of the first humans, in their order, each from its menu.

* `n`, `St`, `Ar`, `Ah`, `K`: the number of humans, the states, the robot's and the humans'
  actions, and the scalars
* `F`: the form, read for the humans' menus
* `s`: the state
* `as`: the actions of the first `as.length` humans

The result is a proposition. -/
def OkPrefix (s : St) (as : List Ah) : Prop :=
  as.length ≤ n ∧ ∀ h : Fin n, ∀ a, as[h.val]? = some a → a ∈ F.humanMenu h s

/-- A joint action of the humans at `s`: one action of each human, from that human's menu.

* `n`, `St`, `Ar`, `Ah`, `K`: as in `OkPrefix`
* `F`: the form
* `s`: the state
* `as`: the list of actions, one per human in their order

The result is a proposition. -/
def JointAction (s : St) (as : List Ah) : Prop := as.length = n ∧ F.OkPrefix s as

/-- The Boolean form of `OkPrefix`, which the interpretation evaluates.

* `n`, `St`, `Ar`, `Ah`, `K`: as in `OkPrefix`
* `F`: the form
* `[DecidableEq Ah]`: equality of the humans' actions, to test the menus
* `s`: the state
* `as`: the actions of the first humans

The result is a Boolean. -/
def okPrefix [DecidableEq Ah] (s : St) (as : List Ah) : Bool :=
  decide (as.length ≤ n) && (List.finRange n).all fun h =>
    match as[h.val]? with
    | some a => decide (a ∈ F.humanMenu h s)
    | none => true

/-- The Boolean form agrees with `OkPrefix`.

* `n`, `St`, `Ar`, `Ah`, `K`: as in `OkPrefix`
* `F`: the form
* `[DecidableEq Ah]`: equality of the humans' actions
* `s`: the state
* `as`: the actions of the first humans

The result is `F.okPrefix s as = true ↔ F.OkPrefix s as`. -/
theorem okPrefix_iff [DecidableEq Ah] (s : St) (as : List Ah) :
    F.okPrefix s as = true ↔ F.OkPrefix s as := by
  simp only [okPrefix, OkPrefix, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies]
  refine and_congr_right fun _ => forall_congr' fun h => ?_
  cases as[h.val]? with
  | none => simp
  | some a => simp

/-- **The laws of the paper's stochastic game form.**

* `n`, `St`, `Ar`, `Ah`, `K`: the number of humans, the states, the robot's and the humans'
  actions, and the scalars
* `F`: the form
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of a probability

The result is a proposition, the conjunction of the fields. -/
structure WF [Semiring K] [PartialOrder K] : Prop where
  /-- the robot's menu at a state that is not terminal is non-empty and has no repetitions -/
  robotMenu_ok : ∀ s, F.terminal s = false → F.robotMenu s ≠ [] ∧ (F.robotMenu s).Nodup
  /-- so is every human's -/
  humanMenu_ok : ∀ s, F.terminal s = false →
    ∀ h, F.humanMenu h s ≠ [] ∧ (F.humanMenu h s).Nodup
  /-- the transition kernel is a probability at the actions of the menus -/
  trans_prob : ∀ s, F.terminal s = false → ∀ ar ∈ F.robotMenu s, ∀ as, F.JointAction s as →
    (F.trans s ar as).IsProb
  /-- every transition lowers the rank -/
  rank_lt : ∀ s, F.terminal s = false → ∀ ar ∈ F.robotMenu s, ∀ as, F.JointAction s as →
    ∀ s', (F.trans s ar as).Charges s' → F.rank s' < F.rank s

/-- **A joint law of the humans per state**: at a state that is not terminal, a probability that
charges joint actions only.

* `n`, `St`, `Ar`, `Ah`, `K`: as in `RoundForm.WF`
* `F`: the form
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of a probability
* `ν`: the joint law of the humans' joint action at each state

The result is a proposition. -/
def IsJoint [Semiring K] [PartialOrder K] (ν : St → FinDist K (List Ah)) : Prop :=
  ∀ s, F.terminal s = false →
    (ν s).IsProb ∧ ∀ as, (ν s).Charges as → F.JointAction s as

end Laws

/-- **The law of the next state** under a robot policy and a joint law of the humans: the paper's
`s′ ∼ T(s, π)`, `P(s′) = ∑_{ar, as} πr(ar | s) ν(as | s) T(s′ | s, ar, as)`.

* `n`, `St`, `Ar`, `Ah`, `K`: as in `RoundForm.WF`
* `[Mul K]`: the products of weights
* `F`: the form, read for its transition kernel
* `πr`: the robot's policy
* `ν`: the joint law of the humans per state
* `s`: the current state

The result is a weighted list of next states. -/
def stepLaw [Mul K] (F : RoundForm n St Ar Ah K) (πr : St → FinDist K Ar)
    (ν : St → FinDist K (List Ah)) (s : St) : FinDist K St :=
  (πr s).bind fun ar => (ν s).bind fun as => F.trans s ar as

/-- The step law of a product of individual policies, written out (question C1).

* `n`, `St`, `Ar`, `Ah`, `K`: as in `RoundForm.WF`
* `[Semiring K]`: the arithmetic of the weights
* `F`: the form
* `πr`: the robot's policy
* `πh`: the policy of each human
* `s`: the current state

The result is the equality of the step law under `prodJoint πh` with the bind written out. -/
theorem stepLaw_prodJoint [Semiring K] (F : RoundForm n St Ar Ah K) (πr : St → FinDist K Ar)
    (πh : Fin n → St → FinDist K Ah) (s : St) :
    F.stepLaw πr (prodJoint πh) s = (πr s).bind fun ar =>
      (FinDist.sequence ((List.finRange n).map fun h => πh h s)).bind fun as => F.trans s ar as :=
  rfl

/-- The product of policies on the menus is a joint law.

* `n`, `St`, `Ar`, `Ah`, `K`: as in `RoundForm.WF`
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring
* `F`: the form
* `hF`: the laws of the form
* `πh`: the policy of each human
* `hh`: the hypothesis that each `πh h` is a policy on the menu of `h`

The result is `F.IsJoint (prodJoint πh)`. -/
theorem prodJoint_isJoint [Semiring K] [PartialOrder K] [IsOrderedRing K]
    (F : RoundForm n St Ar Ah K) (hF : F.WF) {πh : Fin n → St → FinDist K Ah}
    (hh : ∀ h, IsPolicy (F.humanMenu h) (πh h)) : F.IsJoint (prodJoint πh) := by
  intro s hs
  refine ⟨FinDist.sequence_isProb _ fun d hd => ?_, fun as has => ?_⟩
  · obtain ⟨h, -, rfl⟩ := List.mem_map.1 hd
    exact (hh h s).2 (hF.humanMenu_ok s hs h).1
  · obtain ⟨hl, hc⟩ := FinDist.sequence_charges _ as has
    have hl' : as.length = n := by simpa using hl
    refine ⟨hl', hl'.le, fun h a ha => ?_⟩
    refine (hh h s).1 a (hc h.val (πh h s) a ?_ ha)
    have hlt : h.val < (List.finRange n).length := by simp
    rw [List.getElem?_map, List.getElem?_eq_getElem hlt, List.getElem_finRange]
    simp

end RoundForm

/-! ### The interpretation: movers, actions, states, information -/

/-- **The movers of the interpreted game form**: the robot, the humans, chance.  There is one event
type per mover, so this is also the type of event types.

* `n`: the number of humans

The result is the type of movers. -/
inductive RoundMover (n : ℕ) : Type
  /-- the robot -/
  | robot
  /-- a human

  * `h`: its index among the `n` humans -/
  | human (h : Fin n)
  /-- chance, which lands each round by the transition kernel -/
  | chance
  deriving DecidableEq

/-- **The actions of the interpreted game form** (the core has one action type for all movers, L3).

* `Ar`: the robot's actions
* `Ah`: the humans' actions

The result is the type of actions. -/
inductive RoundAct (Ar Ah : Type) : Type
  /-- an action of the robot

  * `a`: the action -/
  | r (a : Ar)
  /-- an action of a human

  * `a`: the action -/
  | h (a : Ah)
  /-- the single action of chance -/
  | go
  deriving DecidableEq

/-- **The states of the interpreted game form**: a state of the paper at the start of a round, or
inside a round, with the robot's action and the actions of the humans who have moved.

* `St`: the paper's states
* `Ar`: the robot's actions
* `Ah`: the humans' actions

The result is the type of states. -/
inductive RoundState (St Ar Ah : Type) : Type
  /-- the start of a round

  * `s`: the paper's state -/
  | round (s : St)
  /-- a state inside a round

  * `s`: the paper's state in which the round began
  * `ar`: the robot's action
  * `as`: the actions of the humans who have moved, in their order -/
  | mid (s : St) (ar : Ar) (as : List Ah)
  deriving DecidableEq

namespace RoundState

variable {n : ℕ} {St Ar Ah : Type}

/-- The state of the paper in which the round began.

* `St`, `Ar`, `Ah`: the paper's states and the robot's and the humans' actions

The result is a function from the states of the interpretation to `St`. -/
def base : RoundState St Ar Ah → St
  | round s => s
  | mid s _ _ => s

/-- The number of sub-moves made in the round: 0 at its start, `as.length + 1` inside it.

* `St`, `Ar`, `Ah`: the paper's states and the robot's and the humans' actions

The result is a function from the states of the interpretation to `ℕ`. -/
def stage : RoundState St Ar Ah → ℕ
  | round _ => 0
  | mid _ _ as => as.length + 1

/-- The humans' sub-moves recorded in a state (none at the start of a round).

* `St`, `Ar`, `Ah`: the paper's states and the robot's and the humans' actions

The result is a function from the states of the interpretation to lists of actions. -/
def subs : RoundState St Ar Ah → List Ah
  | round _ => []
  | mid _ _ as => as

/-- **The information map with the own sub-move** (`info'` in the specification): human `k` sees
the state in which the round began and, once it has moved, its own action; the robot and chance
see the state in which the round began.

* `n`: the number of humans
* `St`, `Ar`, `Ah`: the paper's states and the robot's and the humans' actions

The result is a function of a mover and a state, giving the pair (state of the round, own action
if any). -/
def info : RoundMover n → RoundState St Ar Ah → St × Option Ah
  | .human k, y => (y.base, y.subs[k.val]?)
  | _, y => (y.base, none)

/-- A sub-move of one human changes no other human's information.

* `n`, `St`, `Ar`, `Ah`: the number of humans, the states and the actions
* `k`: a human
* `s`: the state in which the round began
* `ar`: the robot's action
* `as`: the humans' actions so far
* `ah`: the action of the human who moves now (number `as.length`)
* `hk`: the hypothesis that `k` is not that human

The result is the equality of the information of `k` before and after the sub-move. -/
theorem info_hidden (k : Fin n) (s : St) (ar : Ar) (as : List Ah) (ah : Ah)
    (hk : k.val ≠ as.length) :
    info (.human k) (mid s ar (as ++ [ah])) = info (.human k) (mid s ar as) := by
  simp only [info, subs, base, Prod.mk.injEq, true_and]
  rcases Nat.lt_or_gt_of_ne hk with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

/-- The robot and chance learn nothing inside a round, and nobody learns the robot's action.

* `n`, `St`, `Ar`, `Ah`: the number of humans, the states and the actions
* `i`: a mover
* `s`: the state in which the round began
* `ar`, `ar'`: two actions of the robot
* `as`: the humans' actions so far

The result is the equality of the information of `i` at the two states inside the round. -/
theorem info_no_robot_action (i : RoundMover n) (s : St) (ar ar' : Ar) (as : List Ah) :
    info i (mid s ar as) = info i (mid s ar' as) := by
  cases i <;> rfl

/-- The tuple of the humans' information states determines the state in which the round began and
the recorded sub-moves.

* `n`, `St`, `Ar`, `Ah`: the number of humans, the states and the actions
* `k₀`: a human, so that there is one (it gives the state of the round)
* `y`, `y'`: two states of the interpretation
* `hy`, `hy'`: the hypotheses that they record at most `n` sub-moves
* `h`: the hypothesis that every human has the same information at `y` and `y'`

The result is that `y` and `y'` have the same base state and the same sub-moves. -/
theorem info_tuple_determines (k₀ : Fin n) (y y' : RoundState St Ar Ah)
    (hy : y.subs.length ≤ n) (hy' : y'.subs.length ≤ n)
    (h : ∀ k : Fin n, info (.human k) y = info (.human k) y') :
    y.base = y'.base ∧ y.subs = y'.subs := by
  refine ⟨(Prod.mk.inj (h k₀)).1, List.ext_getElem? fun i => ?_⟩
  by_cases hi : i < n
  · exact (Prod.mk.inj (h ⟨i, hi⟩)).2
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

end RoundState

/-! ### The interpretation: the game form, profiles and joint laws -/

/-- Every sub-list of the entries of `as` at the indices below `n` is `as`, if `as` is not longer
than `n`: `[as[i]? | i < n]` with the `none`s dropped is `as`.  Stated for every `n` and `as`.

* `α`: the entries
* `n`: the bound on the indices
* `as`: the list, under the hypothesis (unnamed) `as.length ≤ n`

The result is the equality, under the hypothesis `as.length ≤ n`. -/
theorem filterMap_range_getElem? {α : Type} : ∀ (n : ℕ) (as : List α), as.length ≤ n →
    (List.range n).filterMap (fun i => as[i]?) = as
  | 0, as, h => by
      have : as = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 h)
      simp [this]
  | n+1, as, h => by
      rw [List.range_succ, List.filterMap_append]
      by_cases hl : as.length ≤ n
      · rw [filterMap_range_getElem? n as hl]; simp [List.getElem?_eq_none hl]
      · have hlen : as.length = n + 1 := by omega
        obtain ⟨bs, b, rfl⟩ : ∃ bs b, as = bs ++ [b] := by
          rcases List.eq_nil_or_concat as with h0 | ⟨bs, b, h1⟩
          · simp [h0] at hlen
          · exact ⟨bs, b, by simpa using h1⟩
        have hb : bs.length = n := by simpa using hlen
        have h1 : (List.range n).filterMap (fun i => (bs ++ [b])[i]?)
            = (List.range n).filterMap (fun i => bs[i]?) := by
          apply List.filterMap_congr
          intro i hi
          rw [List.getElem?_append_left (by rw [hb]; exact List.mem_range.1 hi)]
        rw [h1, filterMap_range_getElem? n bs (le_of_eq hb)]
        simp [← hb]

/-- The same over `Fin n`.

* `α`: the entries
* `n`: the bound on the indices
* `as`: the list
* `h`: the hypothesis `as.length ≤ n`

The result is the equality of the filtered list of `as[j]?` over `j : Fin n` with `as`. -/
theorem filterMap_finRange_getElem? {α : Type} (n : ℕ) (as : List α) (h : as.length ≤ n) :
    (List.finRange n).filterMap (fun j => as[j.val]?) = as := by
  have e : (List.finRange n).filterMap (fun j => as[j.val]?)
      = ((List.finRange n).map Fin.val).filterMap (fun i => as[i]?) := by
    rw [List.filterMap_map]; rfl
  have r : (List.finRange n).map Fin.val = List.range n := by simp
  rw [e, r]
  exact filterMap_range_getElem? n as h

namespace RoundForm

variable {n : ℕ} {St Ar Ah K : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **The signature of the interpreted game form** (`sig2` in the specification): an information
state is the state of the paper in which the round began and the mover's own sub-move of the
round, if it has made one; a menu reads the first component.

* `n`, `St`, `Ar`, `Ah`, `K`: the number of humans, the states, the robot's and the humans'
  actions, and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: equality of states and actions is
  decidable, as a signature asks
* `F`: the form, read for its menus

The result is a game signature. -/
@[reducible] def sig (F : RoundForm n St Ar Ah K) : GameSig where
  M := RoundMover n
  E := RoundMover n
  B := St × Option Ah
  A := RoundAct Ar Ah
  kind := fun
    | .chance => Kind.chance
    | _ => Kind.player
  owner := id
  menu := fun
    | .robot, b => (F.robotMenu b.1).map RoundAct.r
    | .human h, b => (F.humanMenu h b.1).map RoundAct.h
    | .chance, _ => [RoundAct.go]

/-- A state inside a round is *valid* if its round began in a state that is not terminal and the
recorded actions are actions of the menus.  Only valid states have a draw, so the laws of the
paper's form, which speak of the actions of the menus only, give the laws of the game form.

* `n`, `St`, `Ar`, `Ah`, `K`: as in `sig`
* `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of the robot's and the humans'
  actions
* `F`: the form
* `s`: the state in which the round began
* `ar`: the robot's action
* `as`: the humans' actions so far

The result is a Boolean. -/
def validMid (F : RoundForm n St Ar Ah K) (s : St) (ar : Ar) (as : List Ah) : Bool :=
  !F.terminal s && decide (ar ∈ F.robotMenu s) && F.okPrefix s as

/-- **The paper's stochastic game form as an event game form** (plan Section 5.6): from the start
of a round the robot moves, then each human in turn, then chance lands by the transition kernel.
Every sub-move records its action; a human's information state records its own sub-move
(`RoundState.info`); only the landing is a waypoint.  The landing, which ends the round, has the
duration 1 and the sub-moves before it take no time (`notes/model-design.md`, Section 2.11): the
paper counts time in rounds, so every round has the duration 1.

* `n`, `St`, `Ar`, `Ah`, `K`: as in `sig`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `[Semiring K]`: the arithmetic of the weights
* `F`: the paper's form

The result is an event game form over `F.sig` with states `RoundState St Ar Ah`. -/
def toGame [Semiring K] (F : RoundForm n St Ar Ah K) :
    EventGameForm F.sig (RoundState St Ar Ah) K where
  info := RoundState.info
  pre := fun
    | .round s =>
        if F.terminal s then FinDist.zero else FinDist.pure (RoundMover.robot, .round s)
    | .mid s ar as =>
        if F.validMid s ar as then
          if h : as.length < n then FinDist.pure (RoundMover.human ⟨as.length, h⟩, .mid s ar as)
          else FinDist.pure (RoundMover.chance, .mid s ar as)
        else FinDist.zero
  land := fun e y a =>
    match e, y, a with
    | .robot, .round s, .r ar => FinDist.pure (.mid s ar [])
    | .human _, .mid s ar as, .h ah => FinDist.pure (.mid s ar (as ++ [ah]))
    | .chance, .mid s ar as, .go => (F.trans s ar as).map RoundState.round
    | _, _, _ => FinDist.zero
  hold := fun m => if m.e = RoundMover.chance then WaitLaw.fixed 1 else WaitLaw.none
  wp := fun e _ => decide (e = RoundMover.chance)
  rank := fun
    | .round s => (n + 2) * F.rank s + (n + 1)
    | .mid s _ as => (n + 2) * F.rank s + (n - as.length)

/-- The move that ends a round has the duration 1.

* `n`, `St`, `Ar`, `Ah`, `K`: as in `sig`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `[Semiring K]`: the arithmetic of the weights
* `F`: the form
* `m`: a move of the interpretation
* `h`: the hypothesis that `m` is a waypoint move

The result is `F.toGame.hold m = WaitLaw.fixed 1`. -/
theorem toGame_hold_waypoint [Semiring K] (F : RoundForm n St Ar Ah K)
    (m : Move F.sig (RoundState St Ar Ah)) (h : F.toGame.wp m.e m.y = true) :
    F.toGame.hold m = WaitLaw.fixed 1 := by
  have : m.e = RoundMover.chance := by simpa [toGame] using h
  simp [toGame, this]

/-- The sub-moves before it take no time.

* `n`, `St`, `Ar`, `Ah`, `K`: as in `sig`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `[Semiring K]`: the arithmetic of the weights
* `F`: the form
* `m`: a move of the interpretation
* `h`: the hypothesis that `m` is not a waypoint move

The result is `F.toGame.hold m = WaitLaw.none`. -/
theorem toGame_hold_sub [Semiring K] (F : RoundForm n St Ar Ah K)
    (m : Move F.sig (RoundState St Ar Ah)) (h : F.toGame.wp m.e m.y = false) :
    F.toGame.hold m = WaitLaw.none := by
  have : m.e ≠ RoundMover.chance := by simpa [toGame] using h
  simp [toGame, this]

/-- The law of the waiting time of every move of the image is well-formed.

* `n`, `St`, `Ar`, `Ah`, `K`: as in `sig`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring
* `F`: the form
* `m`: a move

The result is `(F.toGame.hold m).WF`. -/
theorem toGame_hold_wf [Semiring K] [PartialOrder K] [IsOrderedRing K]
    (F : RoundForm n St Ar Ah K) (m : Move F.sig (RoundState St Ar Ah)) :
    (F.toGame.hold m).WF := by
  by_cases h : m.e = RoundMover.chance
  · simp only [toGame, h, ite_true]; exact WaitLaw.fixed_wf zero_le_one
  · simp only [toGame, h, ite_false]; exact WaitLaw.none_wf

/-- **Statement 1, continued.**  The sub-moves of the image are instantaneous, with no
hypothesis.

* `n`, `St`, `Ar`, `Ah`, `K`: as in `sig`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `[Semiring K]`: the arithmetic of the weights
* `F`: the form

The result is `F.toGame.InstantSubmoves`. -/
theorem toGame_instantSubmoves [Semiring K] (F : RoundForm n St Ar Ah K) :
    F.toGame.InstantSubmoves := by
  intro m hm hwp
  refine ⟨toGame_hold_sub F m hwp, ?_⟩
  obtain ⟨src, e, y, a, dst⟩ := m
  obtain ⟨-, -, hland⟩ := hm
  intro p hp
  simp only at hland hwp hp ⊢
  have hdst : ∃ s ar as, dst = RoundState.mid s ar as := by
    obtain ⟨w, hw, -⟩ := hland
    cases e with
    | chance => simp [toGame] at hwp
    | robot =>
      cases y <;> cases a <;>
        simp [toGame, FinDist.pure, FinDist.zero] at hw
      exact ⟨_, _, _, hw.1⟩
    | human h =>
      cases y <;> cases a <;>
        simp [toGame, FinDist.pure, FinDist.zero] at hw
      exact ⟨_, _, _, hw.1⟩
  obtain ⟨s, ar, as, rfl⟩ := hdst
  obtain ⟨w, hw, -⟩ := hp
  simp only [toGame] at hw
  split_ifs at hw <;> simp [FinDist.pure, FinDist.zero] at hw <;> exact hw.1 ▸ rfl

/-- **A robot policy and one policy per human, as a profile** of the interpreted game form: an
individual policy reads the first component of the information state.

* `n`, `St`, `Ar`, `Ah`, `K`: as in `sig`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `[One K]`: the weight 1 of chance's single action
* `F`: the form
* `πr`: the robot's policy, per state of the paper
* `πh`: the policy of each human, per state of the paper

The result is a profile of `F.sig`. -/
def toProfile [One K] (F : RoundForm n St Ar Ah K) (πr : St → FinDist K Ar)
    (πh : Fin n → St → FinDist K Ah) : Profile F.sig K := fun e b =>
  match e with
  | .robot => (πr b.1).map RoundAct.r
  | .human h => (πh h b.1).map RoundAct.h
  | .chance => FinDist.pure RoundAct.go

/-- **Statement 2.**  Policies on the menus are carried to a profile that is a policy.

* `n`, `St`, `Ar`, `Ah`, `K`: as in `sig`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring
* `F`: the form
* `πr`: the robot's policy
* `πh`: the policy of each human
* `hr`: the hypothesis that `πr` is a policy on the robot's menu
* `hh`: the hypothesis that each `πh h` is a policy on the menu of `h`

The result is `(F.toProfile πr πh).IsPolicy`. -/
theorem toProfile_isPolicy [Semiring K] [PartialOrder K] [IsOrderedRing K]
    (F : RoundForm n St Ar Ah K) {πr : St → FinDist K Ar} {πh : Fin n → St → FinDist K Ah}
    (hr : IsPolicy F.robotMenu πr) (hh : ∀ h, IsPolicy (F.humanMenu h) (πh h)) :
    (F.toProfile πr πh).IsPolicy := by
  refine ⟨fun e b a ha => ?_, fun e b hne => ?_⟩
  · cases e with
    | robot =>
      obtain ⟨a', ha', rfl⟩ := FinDist.charges_map_iff.1 ha
      exact List.mem_map.2 ⟨a', (hr b.1).1 a' ha', rfl⟩
    | human h =>
      obtain ⟨a', ha', rfl⟩ := FinDist.charges_map_iff.1 ha
      exact List.mem_map.2 ⟨a', (hh h b.1).1 a' ha', rfl⟩
    | chance =>
      rw [FinDist.Charges.of_pure ha]
      exact List.mem_singleton.2 rfl
  · cases e with
    | robot => exact ((hr b.1).2 fun h0 => hne (by simp [h0])).map _
    | human h => exact ((hh h b.1).2 fun h0 => hne (by simp [h0])).map _
    | chance => exact FinDist.isProb_pure _

/-! #### A joint law of the humans as a policy that reads the tuple of information states -/

/-- The sub-moves that a tuple of information states records, in the order of the humans.

* `n`, `St`, `Ar`, `Ah`, `K`: as in `sig`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `F`: the form
* `t`: the tuple of information states (`none` for movers outside the group)

The result is the list of the recorded actions of the humans. -/
def recorded (F : RoundForm n St Ar Ah K) (t : F.sig.M → Option F.sig.B) : List Ah :=
  (List.finRange n).filterMap fun j => (t (RoundMover.human j)).bind Prod.snd

/-- **A joint law per state, as a policy of the humans**: human `k` draws from the conditional law
of entry `k` given the recorded sub-moves (`FinDist.condNext`), over its menu.

* `n`, `St`, `Ar`, `Ah`, `K`: as in `sig`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `[DivisionRing K]`, `[DecidableEq K]`: the division and the test of the mass 0 of `condNext`
* `F`: the form
* `ν`: the joint law of the humans' joint action, per state of the paper

The result is a joint policy that reads the tuple of information states. -/
def toInfoPolicy [DivisionRing K] [DecidableEq K] (F : RoundForm n St Ar Ah K)
    (ν : St → FinDist K (List Ah)) : InfoPolicy F.sig K := fun e t =>
  match e with
  | .human k =>
      match t (RoundMover.human k) with
      | some b => (FinDist.condNext (ν b.1) (F.recorded t) (F.humanMenu k b.1)).map RoundAct.h
      | none => FinDist.zero
  | _ => FinDist.zero

end RoundForm

/-- The believed players of the Round domain: all players but the robot.

* `n`, `St`, `Ar`, `Ah`, `K`: as in `RoundForm.sig`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `F`: the form

The result is the indicator of the believed movers. -/
abbrev roundBelieved {n : ℕ} {St Ar Ah K : Type} [DecidableEq St] [DecidableEq Ar]
    [DecidableEq Ah] (F : RoundForm n St Ar Ah K) : F.sig.M → Bool :=
  believed F.sig fun i => decide (i = RoundMover.robot)

namespace RoundForm

variable {n : ℕ} {St Ar Ah K : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- At a state of a round with `as.length ≤ n`, the tuple of the humans' information states
records exactly the sub-moves made.

* `n`, `St`, `Ar`, `Ah`, `K`: as in `sig`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `[Semiring K]`: the arithmetic of the weights
* `F`: the form
* `s`: the state in which the round began
* `ar`: the robot's action
* `as`: the humans' actions so far
* `has`: the hypothesis `as.length ≤ n`

The result is the equality of the recorded list with `as`. -/
theorem recorded_infoTuple [Semiring K] (F : RoundForm n St Ar Ah K) (s : St) (ar : Ar)
    (as : List Ah) (has : as.length ≤ n) :
    F.recorded (F.toGame.infoTuple (roundBelieved F) (RoundState.mid s ar as)) = as := by
  unfold recorded
  have hb : ∀ j : Fin n, roundBelieved F (RoundMover.human j) = true := fun j => by
    simp [believed]
  have step : ∀ j : Fin n, (F.toGame.infoTuple (roundBelieved F) (RoundState.mid s ar as)
      (RoundMover.human j)).bind Prod.snd = as[j.val]? := fun j => by
    simp [EventGameForm.infoTuple, hb j, toGame, RoundState.info, RoundState.subs]
  simp only [step]
  exact filterMap_finRange_getElem? n as has

/-- **The hypothesis of the laws of the record**: at the draws of the humans the interpreted
policy is a probability.

* `n`, `St`, `Ar`, `Ah`, `K`: as in `sig`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `[DivisionRing K]`, `[DecidableEq K]`, `[PartialOrder K]`: the arithmetic of `condNext` and
  the order of a probability
* `F`: the form
* `ν`: the joint law of the humans, per state

The result is a proposition. -/
def ProbAtDraws [DivisionRing K] [DecidableEq K] [PartialOrder K] (F : RoundForm n St Ar Ah K)
    (ν : St → FinDist K (List Ah)) : Prop :=
  ∀ x p, (F.toGame.pre x).Charges p → roundBelieved F p.1 = true →
    (F.toGame.liftInfo (roundBelieved F) (F.toInfoPolicy ν) p.1 p.2).IsProb

/-- The interpreted policy is on the menu at every pair of a human's event type and a state.

* `n`, `St`, `Ar`, `Ah`, `K`: as in `sig`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `[DivisionRing K]`, `[DecidableEq K]`: the arithmetic of `condNext`
* `F`: the form
* `ν`: the joint law of the humans
* `e`: an event type
* `he`: the hypothesis that the owner of `e` is believed
* `y`: a state
* `a`: an action
* `ha`: the hypothesis that the lifted policy charges `a` at `(e, y)`

The result is that `a` is on the menu of `e` at `y`. -/
theorem toInfoPolicy_onMenu [DivisionRing K] [DecidableEq K] (F : RoundForm n St Ar Ah K)
    (ν : St → FinDist K (List Ah)) (e : F.sig.E) (he : roundBelieved F e = true)
    (y : RoundState St Ar Ah) (a : F.sig.A)
    (ha : (F.toGame.liftInfo (roundBelieved F) (F.toInfoPolicy ν) e y).Charges a) :
    a ∈ F.toGame.menuAt e y := by
  cases e with
  | robot => simp [believed] at he
  | chance => simp [believed] at he
  | human k =>
    have hb : roundBelieved F (RoundMover.human k) = true := he
    simp only [EventGameForm.liftInfo, EventGameForm.infoTuple, toInfoPolicy, hb, ite_true] at ha
    obtain ⟨a', ha', rfl⟩ := FinDist.charges_map_iff.1 ha
    exact List.mem_map.2 ⟨a', FinDist.condNext_charges_mem ha', rfl⟩

/-- Given `ProbAtDraws`, the interpreted policy is a policy on the believed players.

* `n`, `St`, `Ar`, `Ah`, `K`: as in `sig`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `[DivisionRing K]`, `[DecidableEq K]`, `[PartialOrder K]`: as in `ProbAtDraws`
* `F`: the form
* `ν`: the joint law of the humans
* `h`: the hypothesis `F.ProbAtDraws ν`

The result is `IsPolicyOn` of `F.toInfoPolicy ν` on `F.toGame` and the believed players. -/
theorem toInfoPolicy_isPolicyOn [DivisionRing K] [DecidableEq K] [PartialOrder K]
    (F : RoundForm n St Ar Ah K) {ν : St → FinDist K (List Ah)} (h : F.ProbAtDraws ν) :
    (F.toInfoPolicy ν).IsPolicyOn F.toGame (roundBelieved F) :=
  ⟨fun e he y a ha => toInfoPolicy_onMenu F ν e he y a ha, fun x p hp hg _ => h x p hp hg⟩

end RoundForm

/-! ### The model: the form with the data that the metrics read -/

/-- **A model of the Round domain, as a type**: the paper's stochastic game form with the goal
sets, the two kinds of believed behaviour of the humans, and the weight on the states.  The
robot's policy is not part of the model; it is the parameter of decision 13.  The form is
inherited as the field `toRoundForm`.

* `n`: the number of humans
* `St`: the paper's states
* `Ar`, `Ah`: the robot's and the humans' actions
* `Γ`: the goal labels
* `K`: the scalars

The result is the type of such models. -/
structure RoundModel (n : ℕ) (St Ar Ah Γ K : Type) extends RoundForm n St Ar Ah K where
  /-- the labels of the goal set `𝒢_h` of each human -/
  goals : Fin n → List Γ
  /-- the set of states of each goal label: a reach goal -/
  target : Γ → St → Bool
  /-- `π_H(g_h)`: the joint law of the humans' joint action, per state, while `h` has the goal
  `g` (rulings 4 and 22) -/
  cond : Fin n → Γ → St → FinDist K (List Ah)
  /-- `π⁰_H`: the joint law of the humans' joint action, per state, when no goal is conditioned
  on -/
  joint : St → FinDist K (List Ah)
  /-- the model's weight on its states (ruling 25); its default is the counting measure -/
  weight : FinDist K St

/-- The counting measure on a list of states: the default weight of a model of the Round
domain; each listed state gets the weight 1.

* `St`, `K`: the states and the scalars
* `[One K]`: the weight 1
* `states`: the listed states

The result is a weighted list of states. -/
def countingWeight {St K : Type} [One K] (states : List St) : FinDist K St :=
  ⟨states.map fun s => (s, 1)⟩

/-- The law of the actions of the humans other than `h`: entry `h` of the joint action is left
out (the image of `d` under erasing entry `h`).

* `n`: the number of humans
* `Ah`, `K`: the humans' actions and the scalars
* `h`: the human left out
* `d`: the joint law of the humans' joint action

The result is a weighted list of lists of actions. -/
def dropHuman {n : ℕ} {Ah K : Type} (h : Fin n) (d : FinDist K (List Ah)) :
    FinDist K (List Ah) :=
  d.map fun as => as.eraseIdx h.val

namespace RoundModel

variable {n : ℕ} {St Ar Ah Γ K : Type}

/-- **The laws of a model of the Round domain**, with the coverage condition (G1).  Nothing is
asked of `weight`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `RoundModel`
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of a probability
* `M`: the model

The result is a proposition, the conjunction of the fields. -/
structure WF [Semiring K] [PartialOrder K] (M : RoundModel n St Ar Ah Γ K) : Prop where
  /-- the laws of the form -/
  form : M.toRoundForm.WF
  /-- no goal label of a human is listed twice -/
  goals_nodup : ∀ h, (M.goals h).Nodup
  /-- the believed behaviour under every listed goal is a joint law -/
  cond_joint : ∀ h, ∀ g ∈ M.goals h, M.toRoundForm.IsJoint (M.cond h g)
  /-- so is the believed behaviour when no goal is conditioned on -/
  joint_joint : M.toRoundForm.IsJoint M.joint
  /-- **coverage (G1)**: every state lies in a goal of every human -/
  coverage : ∀ h s, ∃ g ∈ M.goals h, M.target g s = true

/-- **The humans other than `h` do not react to the goal of `h`**: at every state that is not
terminal, the law of the others' actions is the same under every two listed goals of `h`, up to
denotation.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `RoundModel`
* `[Semiring K]`: the arithmetic of the denotations
* `M`: the model
* `h`: the human

The result is a proposition. -/
def OthersIgnoreGoal [Semiring K] (M : RoundModel n St Ar Ah Γ K) (h : Fin n) : Prop :=
  ∀ g ∈ M.goals h, ∀ g' ∈ M.goals h, ∀ s, M.terminal s = false →
    (dropHuman h (M.cond h g s)).toFinsupp = (dropHuman h (M.cond h g' s)).toFinsupp

/-- **The humans other than `h` behave as under the law that is not conditioned**: at every state
that is not terminal, the law of the others' actions under each listed goal of `h` is that under
`M.joint`, up to denotation.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `RoundModel`
* `[Semiring K]`: the arithmetic of the denotations
* `M`: the model
* `h`: the human

The result is a proposition. -/
def OthersAsJoint [Semiring K] (M : RoundModel n St Ar Ah Γ K) (h : Fin n) : Prop :=
  ∀ g ∈ M.goals h, ∀ s, M.terminal s = false →
    (dropHuman h (M.cond h g s)).toFinsupp = (dropHuman h (M.joint s)).toFinsupp

/-- If the others behave as under the unconditioned law, they do not react to the goal of `h`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `RoundModel`
* `[Semiring K]`: the arithmetic of the denotations
* `M`: the model
* `h`: the human
* `hM`: the hypothesis `M.OthersAsJoint h`

The result is `M.OthersIgnoreGoal h`. -/
theorem OthersAsJoint.ignoreGoal [Semiring K] {M : RoundModel n St Ar Ah Γ K} {h : Fin n}
    (hM : M.OthersAsJoint h) : M.OthersIgnoreGoal h :=
  fun g hg g' hg' s hs => (hM g hg s hs).trans (hM g' hg' s hs).symm

variable [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **The record of a model of the Round domain**: the robot is the modeller's own mover; the
relevant humans are the `n` humans at every state; every goal is a listed state-set goal with
the volume 1, attained at the start of a round, and its aim is the goal; a joint law becomes a
policy that reads the tuple of the humans' information states.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `RoundModel`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `[Field K]`, `[DecidableEq K]`: the arithmetic of `condNext`
* `M`: the model

The result is a `HumanModel` over the interpreted signature, with listed goal sets. -/
def toHumanModel [Field K] [DecidableEq K] (M : RoundModel n St Ar Ah Γ K) :
    HumanModel M.toRoundForm.sig (GoalSet Γ Γ (RoundState St Ar Ah) K) Γ
      (RoundState St Ar Ah) K where
  own := fun i => decide (i = RoundMover.robot)
  relevant := fun _ => (List.finRange n).map RoundMover.human
  goals := fun i =>
    match i with
    | .human h => GoalSet.listed (M.goals h)
        (fun g x => decide (x.stage = 0) && M.target g x.base) fun _ => 1
    | _ => GoalSet.listed [] (fun _ _ => false) fun _ => 1
  cond := fun i g =>
    match i with
    | .human h => M.toRoundForm.toInfoPolicy (M.cond h g)
    | _ => M.toRoundForm.toInfoPolicy M.joint
  joint := M.toRoundForm.toInfoPolicy M.joint
  weight := fun _ => 1

/-- **The world model of a model of the Round domain**: the interpreted form, and the weight of
the model on the states at which a round starts.  Every round has the duration 1, by the field
`hold` of `toGame`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `RoundModel`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `[Semiring K]`: the arithmetic of the weights
* `M`: the model

The result is a world model over the interpreted signature and states. -/
def toWorld [Semiring K] (M : RoundModel n St Ar Ah Γ K) :
    WorldModel M.toRoundForm.sig (RoundState St Ar Ah) K :=
  { M.toRoundForm.toGame with importance := M.weight.map RoundState.round }

/-- **Statement 3 (the flat case).**  Every goal of the record has the volume 1.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `RoundModel`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `[Field K]`, `[DecidableEq K]`: as in `toHumanModel`
* `M`: the model

The result is `M.toHumanModel.Unweighted`. -/
theorem toHumanModel_unweighted [Field K] [DecidableEq K] (M : RoundModel n St Ar Ah Γ K) :
    M.toHumanModel.Unweighted := by
  intro x h hh g _
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hh
  rfl

/-- **The Round domain is unweighted** (ruling 58): every mover of the record has the weight 1.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `RoundModel`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `[Field K]`, `[DecidableEq K]`: as in `toHumanModel`
* `M`: the model

The result is `M.toHumanModel.UnitWeights`. -/
theorem toHumanModel_unitWeights [Field K] [DecidableEq K] (M : RoundModel n St Ar Ah Γ K) :
    M.toHumanModel.UnitWeights :=
  fun _ _ _ => rfl

/-- **Statement 3 (the laws of the record)**, given that the interpreted joint laws are
probabilities at the draws of the humans (`RoundForm.ProbAtDraws`).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `RoundModel`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `[Field K]`, `[DecidableEq K]`, `[PartialOrder K]`: the arithmetic and the order
* `M`: the model
* `hj`: the hypothesis that the unconditioned joint law is a probability at the draws
* `hc`: the same for the joint law under every listed goal of every human

The result is the laws `HumanModel.WF` of the record at `toGame`, with the goal sets read as goal
families. -/
theorem toHumanModel_wf [Field K] [DecidableEq K] [PartialOrder K]
    (M : RoundModel n St Ar Ah Γ K) (hj : M.toRoundForm.ProbAtDraws M.joint)
    (hc : ∀ h, ∀ g ∈ M.goals h, M.toRoundForm.ProbAtDraws (M.cond h g)) :
    M.toHumanModel.WF M.toRoundForm.toGame GoalSet.toGoalFamily where
  own_player := fun i hi => by
    have : i = RoundMover.robot := by simpa [toHumanModel] using hi
    subst this; rfl
  relevant_nodup := fun _ =>
    (List.nodup_finRange n).map fun a b h => by cases h; rfl
  relevant_believed := fun _ h hh => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hh
    simp [HumanModel.believed, believed, toHumanModel]
  joint_isPolicy := M.toRoundForm.toInfoPolicy_isPolicyOn hj
  cond_isPolicy := fun _ h hh g hg a ha => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hh
    have hg' : g ∈ M.goals j := hg
    have ha' : a = g := by simpa [toHumanModel, GoalSet.listed] using ha
    subst ha'
    exact M.toRoundForm.toInfoPolicy_isPolicyOn (hc j a hg')

end RoundModel

/-! ### The representation as a predicate -/

/-- **The Round domain as a predicate** on a world model and a record of state-set goals: the
EMPO paper's setting under its coverage condition.  `r` is the robot, `humans` the list of the
players of a round in the order of their sub-moves, and `stage x` the number of sub-moves made in
the round of `x` (0 at the start of a round).  The clauses on the round speak of charged draws
and of moves only.  No clause speaks of discounting: a discount factor is a parameter of a
metric, not of the domain.

* `S`: the signature
* `Γ`: the goal labels, which are also the aims
* `X`: the states
* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of the laws
* `W`: the world model
* `H`: the record, with goal sets of state-set goals
* `r`: the robot
* `humans`: the players of a round, in the order of their sub-moves
* `stage`: the number of sub-moves made in the round of each state

The result is a proposition, the conjunction of the fields. -/
structure IsRound {S : GameSig} {Γ X K : Type} [Semiring K] [PartialOrder K]
    (W : WorldModel S X K) (H : HumanModel S (GoalSet Γ Γ X K) Γ X K) (r : S.M)
    (humans : List S.M) (stage : X → ℕ) : Prop where
  /-- the game form is well-formed -/
  gameWF : W.toEventGameForm.WF
  /-- the laws of the record (its joint policies are policies at the draws) and of its goal sets -/
  dataWF : H.WF W.toEventGameForm GoalSet.toGoalFamily ∧ ∀ h ∈ humans, (H.goals h).WF
  /-- the flat case: every goal has the volume 1 -/
  flat : H.Unweighted
  /-- **unweighted players**: every counted player stands for one human (ruling 58) -/
  unitWeights : H.UnitWeights
  /-- the robot is the modeller's one own mover -/
  robot : ∀ i, H.own i = true ↔ i = r
  /-- who counts: the players of a round, at every state -/
  relevant_eq : ∀ x, H.relevant x = humans
  /-- finitely many goals: the goal set of every human is listed -/
  listed : ∀ h ∈ humans, ∃ (goals : List Γ) (target : Γ → X → Bool) (volume : Γ → K),
    H.goals h = GoalSet.listed goals target volume
  /-- a draw does not change the state -/
  draw_same : ∀ x p, (W.pre x).Charges p → p.2 = x
  /-- a round has one move of the robot, one of each human and one of chance -/
  stage_le : ∀ x p, (W.pre x).Charges p → stage x ≤ humans.length + 1
  /-- the robot moves first -/
  owner_robot : ∀ x p, (W.pre x).Charges p → stage x = 0 → S.owner p.1 = r
  /-- then the humans, in the listed order -/
  owner_human : ∀ x p, (W.pre x).Charges p → ∀ k, stage x = k + 1 → k < humans.length →
    humans[k]? = some (S.owner p.1)
  /-- then chance -/
  owner_chance : ∀ x p, (W.pre x).Charges p → stage x = humans.length + 1 →
    S.kind (S.owner p.1) = Kind.chance
  /-- only the landing of chance is a waypoint -/
  wp_iff : ∀ x p, (W.pre x).Charges p → (W.wp p.1 p.2 = true ↔ stage x = humans.length + 1)
  /-- a move leads to the next stage, and the landing of chance to the start of a round -/
  stage_next : ∀ m, W.IsMove m →
    stage m.dst = if stage m.src = humans.length + 1 then 0 else stage m.src + 1
  /-- **a state that everyone observes at each round** -/
  observed : ∀ i x x', stage x = 0 → stage x' = 0 → W.info i x = W.info i x' → x = x'
  /-- **simultaneous moves**: inside a round nobody but the owner of a sub-move learns anything
  from it (this admits forms with and without the record of the own sub-move) -/
  hidden : ∀ i m, W.IsMove m → W.wp m.e m.y = false → i ≠ S.owner m.e →
    W.info i m.dst = W.info i m.src
  /-- the goals are reach goals -/
  reach : ∀ h ∈ humans, ∀ g, (H.goals h).carrier g →
    ∃ t, (H.goals h).meaning g = Meaning.reach t
  /-- **coverage (G1)**: every state at the start of a round lies in a goal of every human -/
  coverage : ∀ h ∈ humans, ∀ x, stage x = 0 →
    ∃ g, (H.goals h).carrier g ∧ ∃ t, (H.goals h).meaning g = Meaning.reach t ∧ t x = true
  /-- **time**: a move that ends a round has the duration 1, every other move takes no time -/
  time : ∀ m, W.IsMove m → W.hold m = if W.wp m.e m.y then WaitLaw.fixed 1 else WaitLaw.none

/-- **Membership in the Round domain**: the witnesses are the robot, the players of a round and
the stage map; `∃ r humans stage, IsRound W H r humans stage`.

* `S`, `Γ`, `X`, `K`: as in `IsRound`
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of the laws
* `W`: the world model
* `H`: the record

The result is a proposition. -/
def InRoundDomain {S : GameSig} {Γ X K : Type} [Semiring K] [PartialOrder K]
    (W : WorldModel S X K) (H : HumanModel S (GoalSet Γ Γ X K) Γ X K) : Prop :=
  ∃ r humans stage, IsRound W H r humans stage

end SafeAgents

import Trial.Rules.ProposalWorst
import Trial.Rules.ProposalDegreeNodes
import Trial.Rules.ProposalStrict

/-!
# The tree of a play in which the humans decide (trial)

`Trial/Rules/ProposalTree.lean` builds the decision tree of a play in which the humans are
predicted, so that they count as chance. This file builds the tree in which the humans **decide**:
at every state the robot takes an action, then the humans take a joint action from the list
`could s` of what they may do, and then chance draws the next state. The humans do not see the
robot's action first: their information set is the state.

* **`Proposal.peopleTree`**: the tree, in the sense of the library `Responsibility/`.
* **`Proposal.risk`**: the chance of harm if the robot plays a strategy of this tree and the humans
  play one. **`like_people`**: it is the library's likelihood of harm at every node where the robot
  decides.
* **`exists_answer`**, **`exists_safe`**: against every strategy of the robot some strategy of the
  humans brings the chance of harm to `W(s)` or more, and some strategy of the robot keeps it at
  `W(s)` or less against all strategies of the humans. Here `W` is `Proposal.worstHarm`. So the
  minimax likelihood of harm at the state is `W(s)`.

`Trial/Rules/ProposalWorstDegree.lean` uses this for the degree of responsibility.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `Proposal.peopleSig`, `chanceOf`, `Proposal.answerTree`, `Proposal.peopleTree`,
`Proposal.risk`.
-/

namespace SafeAgents.Constrained

open Responsibility (Sig GTree Res Event OwnerMap like lmin lmax lmin_le le_lmin exists_lmin_eq
  le_lmax lmax_le exists_lmax_eq)

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

/-! ### A chance node for a law -/

/-- **The chance node of a law on the states**: a state is drawn, then the tree goes on.

* `St`: the states (implicit)
* `S`: the signature
* `q`: the law
* `T`: the tree from each state on
* `s`: a state for the case that the law is empty, which does not occur

The result is a chance node with one child for each entry of the law with a weight that is not 0. -/
noncomputable def chanceOf {S : Sig} (q : FinDist ℝ St) (T : St → GTree S St ℝ) (s : St) :
    GTree S St ℝ :=
  .chance (.fin ((q.entries.filter fun x => decide (x.2 ≠ 0)).length - 1))
    (fun j : Fin ((q.entries.filter fun x => decide (x.2 ≠ 0)).length - 1 + 1) =>
      ((q.entries.filter fun x => decide (x.2 ≠ 0))[(j : ℕ)]?.map Prod.snd).getD 0)
    (fun j : Fin ((q.entries.filter fun x => decide (x.2 ≠ 0)).length - 1 + 1) =>
      ((q.entries.filter fun x => decide (x.2 ≠ 0))[(j : ℕ)]?.map fun x => T x.1).getD (.outcome s))

/-- An entry with a weight that is not 0 is charged.

* `St`: the states (implicit)
* `q`, `x`, `hx`: the law and the entry

The result is `Charges`. -/
theorem charges_of_mem {q : FinDist ℝ St} {x : St × ℝ}
    (hx : x ∈ q.entries.filter fun x => decide (x.2 ≠ 0)) : q.Charges x.1 :=
  have h := List.mem_filter.1 hx
  ⟨x.2, h.1, of_decide_eq_true h.2⟩

/-- A probability has such an entry.

* `St`: the states (implicit)
* `q`, `hq`: the law

The result: the list is not empty. -/
theorem entries_ne_nil {q : FinDist ℝ St} (hq : q.IsProb) :
    (q.entries.filter fun x => decide (x.2 ≠ 0)) ≠ [] := by
  obtain ⟨s', w, hw, h0⟩ := exists_charged hq
  exact List.ne_nil_of_mem (List.mem_filter.2 ⟨hw, decide_eq_true h0⟩)

/-- The mean is the sum over these entries.

* `St`: the states (implicit)
* `q`, `f`: the law and the function

The result is an equation. -/
theorem expect_entries (q : FinDist ℝ St) (f : St → ℝ) : q.expect f =
    ((q.entries.filter fun x => decide (x.2 ≠ 0)).map fun x => x.2 * f x.1).sum := by
  have h : ∀ l : List (St × ℝ), (l.map fun x => x.2 * f x.1).sum =
      ((l.filter fun x => decide (x.2 ≠ 0)).map fun x => x.2 * f x.1).sum := fun l => by
    induction l with
    | nil => rfl
    | cons x l ih =>
      by_cases hx : x.2 = 0
      · simp [hx, ih]
      · simp [hx, ih]
  exact h q.entries

/-- **The likelihood at the chance node of a law** is the mean of the likelihoods from the states
on.

* `St`: the states (implicit)
* `[DecidableEq I]`, `[DecidablePred ε]`: equality in `I` can be decided; it can be decided whether
  `ε` holds
* `S`, `I`, `ag`, `G`, `ε`, `σ`, `τ`: the signature, the agents, the owners of the information sets,
  the group, the event, and the strategies of the group and of the others
* `q`, `hq`, `T`, `s`: the law, a probability, and the parts of the chance node
* `f`, `h`: the likelihood from each charged state on
* `r`: a resolution of the ambiguity

The result is `E_q f`. -/
theorem like_chanceOf {S : Sig} {I : Type} [DecidableEq I] {ag : OwnerMap S I}
    {G : Responsibility.Group I} {ε : Event St} [DecidablePred ε]
    {σ τ : Responsibility.Profile S} {q : FinDist ℝ St} (hq : q.IsProb) {T : St → GTree S St ℝ}
    {s : St} {f : St → ℝ} (h : ∀ s', q.Charges s' → ∀ r, like ag G ε σ τ (T s') r = f s')
    (r : Res (chanceOf q T s)) : like ag G ε σ τ (chanceOf q T s) r = q.expect f := by
  have key : ∀ o : Option (St × ℝ),
      (∀ x, o = some x → x ∈ q.entries.filter fun x => decide (x.2 ≠ 0)) →
      ∀ r : Res ((o.map fun x => T x.1).getD (.outcome s)), (o.map Prod.snd).getD 0 *
        like ag G ε σ τ ((o.map fun x => T x.1).getD (.outcome s)) r =
          (o.map fun x => x.2 * f x.1).getD 0 := fun o ho r => by
    cases o with
    | none => exact zero_mul _
    | some x => exact congrArg (x.2 * ·) (h x.1 (charges_of_mem (ho x rfl)) r)
  rw [expect_entries]
  exact (congrArg List.sum (List.map_congr_left fun j _ =>
    key _ (fun x hx => List.mem_of_getElem? hx) (r j))).trans (congrArg List.sum
      (finRange_map_get (q.entries.filter fun x => decide (x.2 ≠ 0)) (entries_ne_nil hq) fun o =>
        (o.map fun x => x.2 * f x.1).getD 0))

/-- The likelihood at a decision node of another agent: the others' strategy picks the branch.

* `[DecidableEq I]`, `[DecidablePred ε]`: equality in `I` can be decided; it can be decided whether
  `ε` holds
* `S`, `O`, `I`, `ag`, `G`, `ε`, `σ`, `τ`: the signature, the outcomes, the agents, the owners, the
  group, the event, and the strategies of the group and of the others
* `y`, `child`, `hy`: the information set, the branches, and that the group does not own it
* `r`: a resolution of the ambiguity

The result is an equation. -/
theorem like_other {S : Sig} {O I : Type} [DecidableEq I] {ag : OwnerMap S I}
    {G : Responsibility.Group I} {ε : Event O} [DecidablePred ε] {σ τ : Responsibility.Profile S}
    {y : S.Y} {child : S.Act y → GTree S O ℝ} (hy : ag y ∉ G) (r : Res (.decision y child)) :
    like ag G ε σ τ (.decision y child) r = like ag G ε σ τ (child (τ y)) (r (τ y)) := by
  simp only [like]
  rw [ite_eq_right hy]

/-! ### The tree -/

namespace Proposal

section Defs

variable [DecidableEq St] [Fintype St] (D : Proposal n St Ar Ah Γ Θ)
  (could : St → List (List Ah))

/-- **The information sets**: for each state one of the robot (`inl`) and one of the humans (`inr`).
The actions are the places in the robot's menu and in the list of what the humans may do.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: there are finitely many states, and they can be told apart
* `D`: the data
* `could`: what the humans may do

The result is a signature of the responsibility library. -/
noncomputable def peopleSig : Sig where
  Y := St ⊕ St
  ys := (Finset.univ : Finset (St ⊕ St)).toList
  mem_ys y := Finset.mem_toList.2 (Finset.mem_univ y)
  act y := .fin (Sum.elim (fun s => (D.model.robotMenu s).length - 1)
    (fun s => (could s).length - 1) y)

/-- **The humans' decision** after the robot's action, which they do not see.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`, `could`: the data and what the humans may do
* `T`: the tree from each state on
* `s`, `a`: the state and the robot's action

The result is a decision node of the humans; then the next state is drawn. -/
noncomputable def answerTree (T : St → GTree (D.peopleSig could) St ℝ) (s : St) (a : Ar) :
    GTree (D.peopleSig could) St ℝ :=
  .decision (.inr s) fun j : Fin ((could s).length - 1 + 1) =>
    ((could s)[(j : ℕ)]?.map fun as => chanceOf (D.model.trans s a as) T s).getD (.outcome s)

/-- **The tree of the play in which the humans decide.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`, `could`: the data and what the humans may do
* the number: a bound of the number of rounds; the rank of the start state is enough
* `s`: the start state

The result is a decision tree of the responsibility library; its outcomes are the end states. -/
noncomputable def peopleTree : ℕ → St → GTree (D.peopleSig could) St ℝ
  | 0, s => .outcome s
  | N + 1, s => if D.model.terminal s then .outcome s else
      .decision (.inl s) fun i : Fin ((D.model.robotMenu s).length - 1 + 1) =>
        ((D.model.robotMenu s)[(i : ℕ)]?.map fun a =>
          D.answerTree could (peopleTree N) s a).getD (.outcome s)

/-- The place in the robot's menu that a strategy names at a state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`, `could`: the data and what the humans may do
* `σ`, `s`: the strategy and the state

The result is a number; the first action has the place 0. -/
def robotPlace (σ : Responsibility.Profile (D.peopleSig could)) (s : St) : ℕ :=
  @Fin.val ((D.model.robotMenu s).length - 1 + 1) (σ (.inl s))

/-- The place in the list of what the humans may do that a strategy names at a state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`, `could`: the data and what the humans may do
* `τ`, `s`: the strategy and the state

The result is a number; the first joint action has the place 0. -/
def peoplePlace (τ : Responsibility.Profile (D.peopleSig could)) (s : St) : ℕ :=
  @Fin.val ((could s).length - 1 + 1) (τ (.inr s))

/-- **The chance of harm if both sides play strategies of the tree.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`, `could`: the data and what the humans may do
* `σ`, `τ`: the strategy of the robot and the one of the humans

The result is a function of the state. -/
noncomputable def risk (σ τ : Responsibility.Profile (D.peopleSig could)) : St → ℝ :=
  below D.model.rank fun s f => if D.model.terminal s then (if D.harmful s then 1 else 0) else
    ((D.model.robotMenu s)[D.robotPlace could σ s]?.bind fun a =>
      (could s)[D.peoplePlace could τ s]?.map fun as => (D.model.trans s a as).expect f).getD 0

end Defs

variable [DecidableEq St] [Fintype St] {D : Proposal n St Ar Ah Γ Θ}
  {could : St → List (List Ah)}

/-- the tree at an end state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`: the data (implicit)
* `could`: what the humans may do (implicit)
* `N`, `s`, `hs`: any bound, and an end state

The result is an equation. -/
theorem peopleTree_end (N : ℕ) {s : St} (hs : D.model.terminal s = true) :
    D.peopleTree could N s = .outcome s := by
  cases N with
  | zero => rfl
  | succ N =>
    rw [peopleTree]
    exact ite_eq_left hs

/-- the tree at a state before the end.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`: the data (implicit)
* `could`: what the humans may do (implicit)
* `N`, `s`, `hs`: a bound, and a state before the end

The result is an equation. -/
theorem peopleTree_go (N : ℕ) {s : St} (hs : D.model.terminal s = false) :
    D.peopleTree could (N + 1) s =
      .decision (.inl s) fun i : Fin ((D.model.robotMenu s).length - 1 + 1) =>
        ((D.model.robotMenu s)[(i : ℕ)]?.map fun a =>
          D.answerTree could (D.peopleTree could N) s a).getD (.outcome s) := by
  rw [peopleTree]
  exact ite_eq_right (by rw [hs]; exact Bool.false_ne_true)

omit [DecidableEq St] [Fintype St] in
/-- every place of the list of what the humans may do is taken.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `could`: what the humans may do (implicit)
* `hC`, `s`, `hs`: the laws of the list, and a state before the end
* `j`: a place

The result is the joint action there. -/
theorem could_get (hC : D.May could) {s : St} (hs : D.model.terminal s = false)
    (j : Fin ((could s).length - 1 + 1)) : ∃ as, (could s)[(j : ℕ)]? = some as := by
  have h1 := List.length_pos_iff.2 (hC.ne_nil s hs)
  have h2 : (j : ℕ) < (could s).length := by omega
  exact ⟨_, List.getElem?_eq_getElem h2⟩

/-- the chance of harm at an end state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`: the data (implicit)
* `could`: what the humans may do (implicit)
* `σ`, `τ`, `s`, `hs`: the strategies, and an end state

The result is an equation. -/
theorem risk_end (σ τ : Responsibility.Profile (D.peopleSig could)) {s : St}
    (hs : D.model.terminal s = true) : D.risk could σ τ s = if D.harmful s then 1 else 0 := by
  rw [risk, below_eq]
  simp only [hs, ite_true]

/-- the chance of harm before the end: one round.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`: the data (implicit)
* `could`: what the humans may do (implicit)
* `hD`, `hC`: the laws of the data and of the list
* `σ`, `τ`, `s`, `hs`: the strategies, and a state before the end
* `a`, `ha`, `as`, `has`: what the strategies name there

The result is an equation. -/
theorem risk_go (hD : D.Ok) (hC : D.May could) {σ τ : Responsibility.Profile (D.peopleSig could)}
    {s : St} (hs : D.model.terminal s = false) {a : Ar}
    (ha : (D.model.robotMenu s)[D.robotPlace could σ s]? = some a) {as : List Ah}
    (has : (could s)[D.peoplePlace could τ s]? = some as) :
    D.risk could σ τ s = (D.model.trans s a as).expect (D.risk could σ τ) := by
  refine (below_eq _ _ _).trans ?_
  simp only [hs, Bool.false_eq_true, ite_false, ha, has, Option.bind_some, Option.map_some,
    Option.getD_some]
  exact trans_reads hD hC hs (List.mem_of_getElem? ha) (List.mem_of_getElem? has)
    fun s' hs' => ite_eq_left hs'

/-- the chance of harm reads the strategies at the states from here on only.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`: the data (implicit)
* `could`: what the humans may do (implicit)
* `hD`, `hC`: the laws of the data and of the list
* `σ`, `σ'`, `τ`: two strategies of the robot and one of the humans
* `m`, `h`: the strategies of the robot agree at all states whose rank is below `m`
* `s`, `hs`: a state whose rank is below `m`

The result is an equation. -/
theorem risk_congr (hD : D.Ok) (hC : D.May could)
    {σ σ' τ : Responsibility.Profile (D.peopleSig could)} {m : ℕ}
    (h : ∀ s, D.model.rank s < m → σ (.inl s) = σ' (.inl s)) (s : St) (hs : D.model.rank s < m) :
    D.risk could σ τ s = D.risk could σ' τ s := by
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    cases ht : D.model.terminal s with
    | true => rw [risk_end _ _ ht, risk_end _ _ ht]
    | false =>
      obtain ⟨a, ha⟩ := menu_get hD ht (σ (.inl s))
      obtain ⟨as, has⟩ := could_get hC ht (τ (.inr s))
      have ha' : (D.model.robotMenu s)[D.robotPlace could σ' s]? = some a := by
        rw [robotPlace, ← h s hs]
        exact ha
      rw [risk_go hD hC ht ha has, risk_go hD hC ht ha' has]
      exact trans_reads hD hC ht (List.mem_of_getElem? ha) (List.mem_of_getElem? has)
        fun s' hs' => ih _ hs' s' (hs'.trans hs) rfl

/-! ### The likelihood of harm in the tree -/

variable {I : Type} [DecidableEq I] {ag : OwnerMap (D.peopleSig could) I}
  {G : Responsibility.Group I}

/-- **The likelihood of harm in the tree** is the chance of harm for the two strategies.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `I`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have, the constraints
  (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq I]`: equality in `St` can be decided; `St` is
  finite; equality in `I` can be decided
* `D`: the data (implicit)
* `could`: what the humans may do (implicit)
* `hD`, `hC`: the laws of the data and of the list
* `ag`, `G`, `hG`, `hP`: the owners of the information sets, and a group that owns those of the
  robot and none of the humans
* `σ`, `τ`: the strategies of the group and of the others
* `N`, `s`: a bound of the number of rounds that is at least the rank of the start state

The result holds for every resolution of the ambiguity; there is none. -/
theorem like_people (hD : D.Ok) (hC : D.May could) (hG : ∀ s, ag (.inl s) ∈ G)
    (hP : ∀ s, ag (.inr s) ∉ G) (σ τ : Responsibility.Profile (D.peopleSig could)) :
    ∀ (N : ℕ) (s : St), D.model.rank s ≤ N → ∀ r : Res (D.peopleTree could N s),
      like ag G D.harmEvent σ τ (D.peopleTree could N s) r = D.risk could σ τ s := by
  have fin : ∀ (N : ℕ) (s : St), D.model.terminal s = true → ∀ r : Res (D.peopleTree could N s),
      like ag G D.harmEvent σ τ (D.peopleTree could N s) r = D.risk could σ τ s :=
    fun N s hs => by
      rw [peopleTree_end N hs, risk_end _ _ hs]
      exact fun _ => rfl
  intro N
  induction N with
  | zero => exact fun s h => fin 0 s (terminal_of_rank hD h)
  | succ N ih =>
    intro s h
    cases hs : D.model.terminal s with
    | true => exact fin _ s hs
    | false =>
      obtain ⟨a, ha⟩ : ∃ a, (D.model.robotMenu s)[D.robotPlace could σ s]? = some a :=
        menu_get hD hs (σ (.inl s))
      obtain ⟨as, has⟩ : ∃ as, (could s)[D.peoplePlace could τ s]? = some as :=
        could_get hC hs (τ (.inr s))
      have hm := List.mem_of_getElem? ha
      have hj := hC.joint s hs as (List.mem_of_getElem? has)
      have draw : ∀ o : Option (List Ah), o = some as →
          ∀ r : Res ((o.map fun as => chanceOf (D.model.trans s a as)
            (D.peopleTree could N) s).getD (.outcome s)),
            like ag G D.harmEvent σ τ ((o.map fun as => chanceOf (D.model.trans s a as)
              (D.peopleTree could N) s).getD (.outcome s)) r =
                (D.model.trans s a as).expect (D.risk could σ τ) := by
        rintro _ rfl r
        refine like_chanceOf (hD.wf.form.trans_prob s hs a hm as hj) (fun s' hs' r => ih s' ?_ r) r
        have := hD.wf.form.rank_lt s hs a hm as hj s' hs'
        omega
      have key : ∀ o : Option Ar, o = some a →
          ∀ r : Res ((o.map fun a => D.answerTree could (D.peopleTree could N) s a).getD
            (.outcome s)),
            like ag G D.harmEvent σ τ ((o.map fun a =>
              D.answerTree could (D.peopleTree could N) s a).getD (.outcome s)) r =
                (D.model.trans s a as).expect (D.risk could σ τ) := by
        rintro _ rfl r
        exact (like_other (hP s) r).trans (draw _ has (r (τ (.inr s))))
      rw [peopleTree_go N hs, risk_go hD hC hs ha has]
      exact fun r => (like_decision (hG s) r).trans (key _ ha (r (σ (.inl s))))

/-! ### The minimax value -/

/-- **The best answer of the humans**: against every strategy of the robot some strategy of the
humans brings the chance of harm, at every state, to at least the greatest mean of `W` after the
action that the robot's strategy names there. So it brings it to at least `W(s)`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`: the data (implicit)
* `could`: what the humans may do (implicit)
* `hD`, `hC`: the laws of the data and of the list
* `σ`: the strategy of the robot

The result is a strategy of the humans with both properties. -/
theorem exists_answer (hD : D.Ok) (hC : D.May could)
    (σ : Responsibility.Profile (D.peopleSig could)) :
    ∃ τ : Responsibility.Profile (D.peopleSig could),
      (∀ s, D.worstHarm could s ≤ D.risk could σ τ s) ∧
      ∀ s, D.model.terminal s = false → ∀ a,
        (D.model.robotMenu s)[D.robotPlace could σ s]? = some a →
          D.afterWorst could (D.worstHarm could) s a ≤ D.risk could σ τ s := by
  -- at each state the best place in the list against the action that the strategy names
  have h : ∀ s, ∃ j : Fin ((could s).length - 1 + 1), D.model.terminal s = false →
      ∀ a, (D.model.robotMenu s)[D.robotPlace could σ s]? = some a →
        ∃ as, (could s)[(j : ℕ)]? = some as ∧ D.afterWorst could (D.worstHarm could) s a =
          (D.model.trans s a as).expect (D.worstHarm could) := fun s => by
    cases hs : D.model.terminal s with
    | true => exact ⟨0, fun h => Bool.noConfusion h⟩
    | false =>
      obtain ⟨a, ha⟩ : ∃ a, (D.model.robotMenu s)[D.robotPlace could σ s]? = some a :=
        menu_get hD hs (σ (.inl s))
      obtain ⟨as, has, e⟩ := exists_lmax_eq
        (f := fun as => (D.model.trans s a as).expect (D.worstHarm could)) (hC.ne_nil s hs)
      obtain ⟨j, hj, e'⟩ := List.getElem_of_mem has
      refine ⟨⟨j, by omega⟩, fun _ a' ha' => ⟨as, ?_, ?_⟩⟩
      · show (could s)[j]? = some as
        rw [List.getElem?_eq_getElem hj, e']
      · obtain rfl : a = a' := Option.some.inj (ha.symm.trans ha')
        exact e
  choose j hj using h
  let τ : Responsibility.Profile (D.peopleSig could) := fun y => match y with
    | .inl s => (0 : Fin ((D.model.robotMenu s).length - 1 + 1))
    | .inr s => j s
  have main : ∀ s, (D.worstHarm could s ≤ D.risk could σ τ s) ∧ (D.model.terminal s = false →
      ∀ a, (D.model.robotMenu s)[D.robotPlace could σ s]? = some a →
        D.afterWorst could (D.worstHarm could) s a ≤ D.risk could σ τ s) := fun s => by
    induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
    | _ k ih =>
      subst hr
      cases hs : D.model.terminal s with
      | true => exact ⟨le_of_eq ((worstHarm_end could hs).trans (risk_end _ _ hs).symm),
          fun h => Bool.noConfusion h⟩
      | false =>
        have two : ∀ a, (D.model.robotMenu s)[D.robotPlace could σ s]? = some a →
            D.afterWorst could (D.worstHarm could) s a ≤ D.risk could σ τ s := fun a ha => by
          obtain ⟨as, has, e⟩ := hj s hs a ha
          have hm := List.mem_of_getElem? ha
          have hq := hC.joint s hs as (List.mem_of_getElem? has)
          rw [risk_go hD hC hs ha (τ := τ) has, e]
          exact FinDist.domQB_expect_mono _ (hD.wf.form.trans_prob s hs a hm as hq).1 _ _
            fun s' hs' => (ih _ (hD.wf.form.rank_lt s hs a hm as hq s' hs') s' rfl).1
        obtain ⟨a, ha⟩ : ∃ a, (D.model.robotMenu s)[D.robotPlace could σ s]? = some a :=
          menu_get hD hs (σ (.inl s))
        refine ⟨?_, fun _ => two⟩
        rw [worstHarm_step hD hC hs]
        exact (lmin_le _ (List.mem_of_getElem? ha)).trans (two a ha)
  exact ⟨τ, fun s => (main s).1, fun s => (main s).2⟩

/-- **A safe strategy of the robot**: some strategy keeps the chance of harm at `W(s)` or less, at
every state and against every strategy of the humans.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`: the data (implicit)
* `could`: what the humans may do (implicit)
* `hD`, `hC`: the laws of the data and of the list

The result is the strategy. -/
theorem exists_safe (hD : D.Ok) (hC : D.May could) :
    ∃ σ : Responsibility.Profile (D.peopleSig could), ∀ τ s,
      D.risk could σ τ s ≤ D.worstHarm could s := by
  have h : ∀ s, ∃ i : Fin ((D.model.robotMenu s).length - 1 + 1), D.model.terminal s = false →
      ∃ a, (D.model.robotMenu s)[(i : ℕ)]? = some a ∧
        D.afterWorst could (D.worstHarm could) s a = D.worstHarm could s := fun s => by
    cases hs : D.model.terminal s with
    | true => exact ⟨0, fun h => Bool.noConfusion h⟩
    | false =>
      obtain ⟨a, ha, e⟩ := exists_lmin_eq (D.afterWorst could (D.worstHarm could) s)
        (hD.wf.form.robotMenu_ok s hs).1
      obtain ⟨i, hi, e'⟩ := List.getElem_of_mem ha
      refine ⟨⟨i, by omega⟩, fun _ => ⟨a, ?_, ?_⟩⟩
      · show (D.model.robotMenu s)[i]? = some a
        rw [List.getElem?_eq_getElem hi, e']
      · rw [worstHarm_step hD hC hs]
        exact e.symm
  choose i hi using h
  let σ : Responsibility.Profile (D.peopleSig could) := fun y => match y with
    | .inl s => i s
    | .inr s => (0 : Fin ((could s).length - 1 + 1))
  refine ⟨σ, fun τ s => ?_⟩
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    cases hs : D.model.terminal s with
    | true => exact le_of_eq ((risk_end _ _ hs).trans (worstHarm_end could hs).symm)
    | false =>
      obtain ⟨a, ha, e⟩ := hi s hs
      obtain ⟨as, has⟩ : ∃ as, (could s)[D.peoplePlace could τ s]? = some as :=
        could_get hC hs (τ (.inr s))
      have hm := List.mem_of_getElem? ha
      have hq := hC.joint s hs as (List.mem_of_getElem? has)
      rw [risk_go hD hC hs (σ := σ) ha has, ← e]
      exact (FinDist.domQB_expect_mono _ (hD.wf.form.trans_prob s hs a hm as hq).1 _ _
        fun s' hs' => ih _ (hD.wf.form.rank_lt s hs a hm as hq s' hs') s' rfl).trans
          (le_lmax (f := fun as => (D.model.trans s a as).expect (D.worstHarm could))
            (List.mem_of_getElem? has))

end Proposal

end SafeAgents.Constrained

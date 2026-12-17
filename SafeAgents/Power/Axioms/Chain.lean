import SafeAgents.Power.Axioms.ProfileN
import SafeAgents.Power.Axioms.T

/-!
# The chain model with side goals: X7

Step X7 of `notes/phase-a-ptl-findings.md`, Section 7 (the note's Section 6.3): realised
sequences for the level T. Along a play `node 0, …, node L` of a model of the Round domain, where
individual power has the form of `IPLogForm` (which `FirstTheoremIPRound` gives), the individual
powers of the `n + 1` humans at the nodes `u < L` are set independently in `[0, ∞)`; the last
node is terminal, and there the power of `h` is `λ ld (1 + js h)` (`ld = log₂`), for any
`js h ≥ 0`.

* **The model** `chainModel n L vss js qOf` (states `ChainSt n`, actions `ChainAct n`, goal labels
  `ChainGoal n`): at the node `u < L` the human 0 goes on (`go`), quits (`quit`), or takes a side
  branch `(h, i)` of `vss u` (`chainSides`), which leads to the goal state `win u h i` with the
  probability `qOf` of the entry `i` of `vss u h`. The human `h` has the goal of all states, the
  side goals `{win u h i}` (`chainSideGoals`) and `js h` final goals `{node L}`. Under a side goal
  of the node `u` the human 0 is believed to take that branch at `u` and to quit elsewhere; under
  a final goal, to quit (`chainAct0`). With `chainModel_wf`, `chainModel_adm`.
* **The play**: `chainModel_isPlay` (a possible trajectory), `chainModel_restLaw_joint`
  (probability 1 under the law without a goal, in which every human goes on),
  `chainModel_tpAt` (`TPAt` and `TPAtProb` for every `P`, `T` and list of counted humans).
* **Capabilities**: `GACSim.chainSide` (a side branch against R1, `succModel`) and
  `chainModel_cap_quit` (0 where the human 0 quits, by (C2a)).
* **Individual powers**: `chainModel_ip` (`λ ld (1 + ∑ φ(vss u h))` at the node `u < L`) and
  `chainModel_ip_last` (`λ ld (1 + js h)` at the node `L`).
* **X7** `chain_realised`: every family `xs u h ≥ 0` is realised along the play, with the
  entries of `vss u h` made of `j` entries `c ∈ [0, γ_C]`, `1 + j φ(c) = 2^(xs u h / λ)`, as in
  `profileNModel_ip_realised`.

**Status**: every result is proved in Lean, with the standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`). The sketch of the note (Section 6.3, [a sketch]) is followed
for the model; its use for `FirstTheoremTRound` (step X8) is not part of this file.

**Choices made here.** As in `profileNModel`, all humans have the same menu and only the human 0's
action is read. The believed behaviour under a side goal of the node `u` quits at the other
nodes, and under a final goal at every node before the last, so each such goal has a capability
other than 0 at one node of the play only: the side goals of the node `u` set the powers at `u`
and add `φ 0 = 0` elsewhere. The entries are taken in `[0, γ_C]`, not in `V₀ = [0, γ_C] ∪ {1}`:
the entry 1 needs a goal of all states, which would add `φ 1` at every node. At the terminal
last node every capability is 0 or 1 ((C2a), (C3)), so the powers there are `λ ld k`, `k ≥ 1`
the number of goals that hold, the discrete set of the note.
-/

namespace SafeAgents

/-! ### The chain model -/

/-- the states of the chain model: the nodes of the chain, the terminal state outside the goals,
and a goal state for each node, human and entry.

* `n`: one less than the number of humans (the humans are `Fin (n + 1)`)

The result is the type of these states; its constructors are below. -/
inductive ChainSt (n : ℕ) : Type
  /-- the node `u` of the chain, terminal from the length of the chain on

  * `u`: the place of the node in the chain -/
  | node (u : ℕ)
  /-- the terminal state outside the goals -/
  | lose
  /-- the goal state of the side branch `(h, i)` at the node `u`, terminal

  * `u`: the node of the side branch
  * `h`: the human whose goal this state is
  * `i`: the entry of the list of values of `h` at `u` -/
  | win (u : ℕ) (h : Fin (n + 1)) (i : ℕ)
  deriving DecidableEq

/-- the actions of a human in the chain model: go on along the chain, quit, or take a side
branch.

* `n`: one less than the number of humans

The result is the type of these actions; its constructors are below. -/
inductive ChainAct (n : ℕ) : Type
  /-- go on to the next node -/
  | go
  /-- quit, to the terminal state outside the goals -/
  | quit
  /-- take the side branch `(h, i)` of the node

  * `h`: the human of the side branch
  * `i`: the entry of the side branch -/
  | side (h : Fin (n + 1)) (i : ℕ)
  deriving DecidableEq

/-- the goal labels of the chain model: the goal of all states, a side goal for each node, human
and entry, and the final goals, of the last node.

* `n`: one less than the number of humans

The result is the type of these labels; its constructors are below. -/
inductive ChainGoal (n : ℕ) : Type
  /-- the goal of all states -/
  | all
  /-- the side goal `{win u h i}`

  * `u`: the node of the side branch
  * `h`: the human whose goal this is
  * `i`: the entry of the side branch -/
  | side (u : ℕ) (h : Fin (n + 1)) (i : ℕ)
  /-- a final goal, `{node L}` for the length `L` of the chain

  * `i`: the number of the final goal -/
  | final (i : ℕ)
  deriving DecidableEq

/-- the side branches offered at a state of the chain model: at the node `u`, the branches
`(h, i)` of `profileNBranches n (vss u)`; none elsewhere.

* `n`: one less than the number of humans
* `vss`: the list of the capabilities to be realised for each node and human
* `x`: the state

The result is the list of the actions `side h i` offered at `x`. -/
def chainSides (n : ℕ) (vss : ℕ → Fin (n + 1) → List ℝ) : ChainSt n → List (ChainAct n)
  | .node u => (profileNBranches n (vss u)).map fun b => .side b.1 b.2
  | _ => []

/-- the side goals of a human of the chain model: `side u h i` for each node `u < L` and each
entry `i` of `vss u h`.

* `n`: one less than the number of humans
* `L`: the length of the chain
* `vss`: the list of the capabilities to be realised for each node and human
* `h`: the human

The result is the list of these goal labels, node by node. -/
def chainSideGoals (n L : ℕ) (vss : ℕ → Fin (n + 1) → List ℝ) (h : Fin (n + 1)) :
    List (ChainGoal n) :=
  (List.range L).flatMap fun u => (List.range (vss u h).length).map (ChainGoal.side u h)

/-- the action of the human 0 in the believed behaviour under a goal of the chain model: under the
goal of all states it goes on; under the side goal `side u h i` it takes the side branch `(h, i)`
at the node `u` and quits elsewhere; under a final goal it quits.

* `n`: one less than the number of humans (implicit)
* `g`: the goal label
* `x`: the state

The result is that action. -/
def chainAct0 {n : ℕ} : ChainGoal n → ChainSt n → ChainAct n
  | .all, _ => .go
  | .side u h i, x => if x = .node u then .side h i else .quit
  | .final _, _ => .quit

/-- **The chain model with side goals** (step X7 of `notes/phase-a-ptl-findings.md`, Section 7;
its Section 6.3): the nodes `0, …, L` of a chain, the last terminal; one robot action; every
human has the actions `go`, `quit` and, at the node `u`, `side h i` for each branch `(h, i)` of
`vss u`; only the action of the human 0 is read. At a node `u < L`, `go` leads to the node
`u + 1`, `side h i` to `win u h i` with the probability `qOf` of the entry `i` of `vss u h` and
to `lose` otherwise, `quit` to `lose`. The human `h` has the goal `all` of all states, the side
goals `side u h i = {win u h i}` (`chainSideGoals`) and `js h` final goals `{node L}`. Under the
goal `g` the human 0 is believed to play `chainAct0 g`, every other human `go`; the law that is
not conditioned has all humans play `go`. The weights of the states are 1 at the nodes
`0, …, L`.

* `n`: one less than the number of humans
* `L`: the length of the chain
* `vss`: the list of the capabilities to be realised for each node and human
* `js`: the number of final goals of each human
* `qOf`: the probability chosen for each value, as in R2

The result is a model of the Round domain over ℝ with `n + 1` humans. -/
noncomputable def chainModel (n L : ℕ) (vss : ℕ → Fin (n + 1) → List ℝ) (js : Fin (n + 1) → ℕ)
    (qOf : ℝ → Set.Icc (0 : ℝ) 1) :
    RoundModel (n + 1) (ChainSt n) Unit (ChainAct n) (ChainGoal n) ℝ where
  terminal := fun
    | .node u => decide (L ≤ u)
    | _ => true
  robotMenu := fun _ => [()]
  humanMenu := fun _ x => .go :: .quit :: chainSides n vss x
  trans := fun x _ as =>
    match x, as with
    | .node u, .go :: _ => FinDist.pure (.node (u + 1))
    | .node u, .side h i :: _ =>
      ⟨[(.win u h i, (qOf ((vss u h).getD i 0)).1),
        (.lose, 1 - (qOf ((vss u h).getD i 0)).1)]⟩
    | .node _, _ => FinDist.pure .lose
    | _, _ => FinDist.zero
  rank := fun
    | .node u => L - u
    | _ => 0
  goals := fun h => .all :: (chainSideGoals n L vss h ++ (List.range (js h)).map .final)
  target := fun g x =>
    match g with
    | .all => true
    | .side u h i => decide (x = .win u h i)
    | .final _ => decide (x = .node L)
  cond := fun _ g x => FinDist.pure (chainAct0 g x :: List.replicate n .go)
  joint := fun _ => FinDist.pure (List.replicate (n + 1) .go)
  weight := countingWeight ((List.range (L + 1)).map .node)

section Laws

variable {n L : ℕ} {vss : ℕ → Fin (n + 1) → List ℝ} {js : Fin (n + 1) → ℕ}
  {qOf : ℝ → Set.Icc (0 : ℝ) 1}

/-- the goal labels of a human of the chain model.

* `n`, `L`, `vss`, `js`, `qOf`: the data of the chain model (implicit)
* `h`: the human
* `g`: the goal label

The result is that `g` is a goal of `h` exactly when it is `all`, a side goal `side u h i` with
`u < L` and `i < (vss u h).length`, or a final goal `final i` with `i < js h`. -/
theorem chainModel_mem_goals (h : Fin (n + 1)) (g : ChainGoal n) :
    g ∈ (chainModel n L vss js qOf).goals h ↔ g = .all ∨
      (∃ u < L, ∃ i < (vss u h).length, g = .side u h i) ∨ ∃ i < js h, g = .final i := by
  simp only [chainModel, chainSideGoals, List.mem_cons, List.mem_append, List.mem_flatMap,
    List.mem_range, List.mem_map]
  constructor
  · rintro (h0 | ⟨u, hu, i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl h0
    · exact Or.inr (Or.inl ⟨u, hu, i, hi, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, hi, rfl⟩)
  · rintro (h0 | ⟨u, hu, i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl h0
    · exact Or.inr (Or.inl ⟨u, hu, i, hi, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, hi, rfl⟩)

/-- the goal labels of a human of the chain model have no repetitions.

* `n`, `L`, `vss`, `js`, `qOf`: the data of the chain model (implicit)
* `h`: the human

The result is `((chainModel n L vss js qOf).goals h).Nodup`. -/
theorem chainModel_goals_nodup (h : Fin (n + 1)) :
    ((chainModel n L vss js qOf).goals h).Nodup := by
  have hside : (chainSideGoals n L vss h).Nodup := by
    refine List.nodup_flatMap.2 ⟨fun u _ => (List.nodup_range).map fun i j hij =>
      (ChainGoal.side.inj hij).2.2, ?_⟩
    refine (List.nodup_range).pairwise_of_forall_ne fun u _ u' _ hne => ?_
    simp only [List.disjoint_left, List.mem_map, List.mem_range, not_exists, not_and]
    rintro _ ⟨i, -, rfl⟩ j - hji
    exact hne (ChainGoal.side.inj hji).1.symm
  have hfin : ((List.range (js h)).map (ChainGoal.final (n := n))).Nodup :=
    (List.nodup_range).map fun i j hij => ChainGoal.final.inj hij
  refine List.nodup_cons.2 ⟨?_, List.nodup_append.2 ⟨hside, hfin, ?_⟩⟩
  · simp [chainSideGoals]
  · simp only [chainSideGoals, List.mem_flatMap, List.mem_range, List.mem_map]
    rintro _ ⟨u, -, i, -, rfl⟩ _ ⟨j, -, rfl⟩ ⟨⟩

/-- the menu of a human of the chain model has no repetitions.

* `n`, `L`, `vss`, `js`, `qOf`: the data of the chain model (implicit)
* `h`: the human
* `x`: the state

The result is `((chainModel n L vss js qOf).humanMenu h x).Nodup`. -/
theorem chainModel_menu_nodup (h : Fin (n + 1)) (x : ChainSt n) :
    ((chainModel n L vss js qOf).humanMenu h x).Nodup := by
  have hs : (chainSides n vss x).Nodup := by
    cases x with
    | node u =>
      exact (profileNBranches_nodup n (vss u)).map fun b b' hb =>
        Prod.ext (ChainAct.side.inj hb).1 (ChainAct.side.inj hb).2
    | lose => exact List.nodup_nil
    | win _ _ _ => exact List.nodup_nil
  have hgo : ChainAct.go ∉ chainSides n vss x := by
    cases x <;> simp [chainSides]
  have hquit : ChainAct.quit ∉ chainSides n vss x := by
    cases x <;> simp [chainSides]
  exact List.nodup_cons.2 ⟨by simpa using hgo, List.nodup_cons.2 ⟨hquit, hs⟩⟩

/-- the action of the human 0 under a goal of a human of the chain model is on every menu.

* `n`, `L`, `vss`, `js`, `qOf`: the data of the chain model (implicit)
* `h`: the human whose goal it is (implicit)
* `g`: the goal label (implicit)
* `hg`: `g` is a goal of `h`
* `h'`: the human whose menu is read
* `x`: the state

The result is `chainAct0 g x ∈ (chainModel n L vss js qOf).humanMenu h' x`. -/
theorem chainAct0_mem_menu {h : Fin (n + 1)} {g : ChainGoal n}
    (hg : g ∈ (chainModel n L vss js qOf).goals h) (h' : Fin (n + 1)) (x : ChainSt n) :
    chainAct0 g x ∈ (chainModel n L vss js qOf).humanMenu h' x := by
  have hquit : ChainAct.quit ∈ (chainModel n L vss js qOf).humanMenu h' x :=
    List.mem_cons_of_mem _ List.mem_cons_self
  rcases (chainModel_mem_goals h g).1 hg with rfl | ⟨u, -, i, hi, rfl⟩ | ⟨i, -, rfl⟩
  · exact List.mem_cons_self
  · by_cases hx : x = .node u
    · subst hx
      simp only [chainAct0, ↓reduceIte]
      refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
      simp only [chainSides, List.mem_map]
      refine ⟨(h, i), ?_, rfl⟩
      simp only [profileNBranches, List.mem_flatMap, List.mem_finRange, List.mem_map,
        List.mem_range, true_and]
      exact ⟨h, i, hi, rfl⟩
    · simp only [chainAct0, hx, ↓reduceIte]
      exact hquit
  · exact hquit

end Laws

/-- **The chain model lies in the Round domain**.

* `n`: one less than the number of humans
* `L`: the length of the chain
* `vss`: the list of the capabilities to be realised for each node and human
* `js`: the number of final goals of each human
* `qOf`: the probability chosen for each value

The result is that `chainModel n L vss js qOf` satisfies the laws of the Round domain. -/
theorem chainModel_wf (n L : ℕ) (vss : ℕ → Fin (n + 1) → List ℝ) (js : Fin (n + 1) → ℕ)
    (qOf : ℝ → Set.Icc (0 : ℝ) 1) : (chainModel n L vss js qOf).WF := by
  have hgo : ∀ h' x, ChainAct.go ∈ (chainModel n L vss js qOf).humanMenu h' x :=
    fun _ _ => List.mem_cons_self
  -- a point mass on a list of `n + 1` actions of the menus is a joint law
  have hpure : ∀ f : ChainSt n → List (ChainAct n), (∀ x, (f x).length = n + 1) →
      (∀ x, ∀ a ∈ f x, ∀ h', a ∈ (chainModel n L vss js qOf).humanMenu h' x) →
      (chainModel n L vss js qOf).toRoundForm.IsJoint fun x => FinDist.pure (f x) := by
    intro f hl hmem x _
    refine ⟨FinDist.isProb_pure _, fun as' has' => ?_⟩
    obtain rfl := FinDist.Charges.of_pure has'
    exact ⟨hl x, (hl x).le, fun h' a ha => hmem x a (List.mem_of_getElem? ha) h'⟩
  refine ⟨⟨fun _ _ => ⟨List.cons_ne_nil _ _, List.nodup_singleton _⟩,
    fun x _ h => ⟨List.cons_ne_nil _ _, chainModel_menu_nodup h x⟩, ?_, ?_⟩,
    fun h => chainModel_goals_nodup h, fun h g hg => ?_, ?_,
    fun _ _ => ⟨.all, List.mem_cons_self, rfl⟩⟩
  · rintro (u | _ | _) hs ar _ as has
    · obtain ⟨hl, -⟩ := has
      match as, hl with
      | .go :: _, _ => exact FinDist.isProb_pure _
      | .quit :: _, _ => exact FinDist.isProb_pure _
      | .side h i :: _, _ =>
        exact FinDist.isProb_pair _ _ (qOf ((vss u h).getD i 0)).2.1
          (qOf ((vss u h).getD i 0)).2.2
    all_goals simp [chainModel] at hs
  · rintro (u | _ | _) hs ar _ as has y hy
    · have hu : u < L := by simpa [chainModel] using hs
      obtain ⟨hl, -⟩ := has
      match as, hl with
      | .go :: _, _ =>
        obtain rfl := FinDist.Charges.of_pure hy
        simp only [chainModel]
        omega
      | .quit :: _, _ =>
        obtain rfl := FinDist.Charges.of_pure hy
        simp only [chainModel]
        omega
      | .side h i :: _, _ =>
        obtain ⟨w, hw, -⟩ := hy
        simp only [chainModel, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
          or_false] at hw
        rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp only [chainModel] <;> omega
    all_goals simp [chainModel] at hs
  · refine hpure _ (fun _ => by simp) fun x a ha h' => ?_
    rcases List.mem_cons.1 ha with rfl | ha
    · exact chainAct0_mem_menu hg h' x
    · rw [List.eq_of_mem_replicate ha]
      exact hgo h' x
  · refine hpure _ (fun _ => by simp) fun x a ha h' => ?_
    rw [List.eq_of_mem_replicate ha]
    exact hgo h' x

/-- the chain model with its robot's policy is an admissible pair of the Round domain.

* `n`: one less than the number of humans
* `L`: the length of the chain
* `vss`: the list of the capabilities to be realised for each node and human
* `js`: the number of final goals of each human
* `qOf`: the probability chosen for each value

The result is `Adm (roundDomain ℝ) (chainModel n L vss js qOf) unitPolicy`. -/
theorem chainModel_adm (n L : ℕ) (vss : ℕ → Fin (n + 1) → List ℝ) (js : Fin (n + 1) → ℕ)
    (qOf : ℝ → Set.Icc (0 : ℝ) 1) : Adm (roundDomain ℝ) (chainModel n L vss js qOf) unitPolicy :=
  ⟨chainModel_wf n L vss js qOf, unitPolicy_isPolicy _ fun _ => rfl⟩

/-- the joint action in which every human goes on is a joint action of the chain model at a node.

* `n`: one less than the number of humans
* `L`: the length of the chain
* `vss`: the list of the capabilities to be realised for each node and human
* `js`: the number of final goals of each human
* `qOf`: the probability chosen for each value
* `x`: the state

The result is `(chainModel n L vss js qOf).JointAction x (List.replicate (n + 1) .go)`. -/
theorem chainModel_jointAction_go (n L : ℕ) (vss : ℕ → Fin (n + 1) → List ℝ)
    (js : Fin (n + 1) → ℕ) (qOf : ℝ → Set.Icc (0 : ℝ) 1) (x : ChainSt n) :
    (chainModel n L vss js qOf).JointAction x (List.replicate (n + 1) .go) := by
  refine ⟨List.length_replicate, List.length_replicate.le, fun h' a ha => ?_⟩
  rw [List.eq_of_mem_replicate (List.mem_of_getElem? ha)]
  exact List.mem_cons_self

/-- the play along the chain from the node `u`, one step on.

* `n`: one less than the number of humans
* `u`: the start node
* `k`: the number of steps after the first

The result is the equation of the `k + 1` nodes after `u` with the node `u + 1` followed by the
`k` nodes after it. -/
theorem chain_path_succ (n u k : ℕ) :
    (List.range (k + 1)).map (fun v => ChainSt.node (n := n) (u + v + 1)) =
      .node (u + 1) :: (List.range k).map fun v => .node (u + 1 + v + 1) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  refine List.map_congr_left fun v _ => ?_
  simp only [Function.comp, Nat.succ_eq_add_one, ChainSt.node.injEq]
  omega

/-- **the play along the chain** from the node `u` to the last node `L`: a possible trajectory
(`IsPlay`), on which every human goes on.

* `n`: one less than the number of humans
* `L`: the length of the chain
* `vss`: the list of the capabilities to be realised for each node and human
* `js`: the number of final goals of each human
* `qOf`: the probability chosen for each value
* `k`: the number of steps to the last node
* `u`: the start node
* `hk`: `u + k = L`

The result is `(chainModel n L vss js qOf).IsPlay (.node u)
((List.range k).map fun v => .node (u + v + 1))`. -/
theorem chainModel_isPlay_from (n L : ℕ) (vss : ℕ → Fin (n + 1) → List ℝ)
    (js : Fin (n + 1) → ℕ) (qOf : ℝ → Set.Icc (0 : ℝ) 1) (k u : ℕ) (hk : u + k = L) :
    (chainModel n L vss js qOf).IsPlay (.node u)
      ((List.range k).map fun v => .node (u + v + 1)) := by
  induction k generalizing u with
  | zero =>
    simp only [List.range_zero, List.map_nil, RoundForm.IsPlay, chainModel]
    simp only [decide_eq_true_eq]
    omega
  | succ k ih =>
    rw [chain_path_succ]
    exact ⟨by simp only [chainModel, decide_eq_false_iff_not]; omega,
      ⟨(), List.mem_singleton.2 rfl, _, chainModel_jointAction_go n L vss js qOf _,
        FinDist.charges_pure _⟩, ih (u + 1) (by omega)⟩

/-- **the play along the chain** from the node 0 to the last node `L`.

* `n`: one less than the number of humans
* `L`: the length of the chain
* `vss`: the list of the capabilities to be realised for each node and human
* `js`: the number of final goals of each human
* `qOf`: the probability chosen for each value

The result is `(chainModel n L vss js qOf).IsPlay (.node 0)
((List.range L).map fun u => .node (u + 1))`. -/
theorem chainModel_isPlay (n L : ℕ) (vss : ℕ → Fin (n + 1) → List ℝ) (js : Fin (n + 1) → ℕ)
    (qOf : ℝ → Set.Icc (0 : ℝ) 1) :
    (chainModel n L vss js qOf).IsPlay (.node 0) ((List.range L).map fun u => .node (u + 1)) := by
  have := chainModel_isPlay_from n L vss js qOf L 0 (Nat.zero_add L)
  simpa only [Nat.zero_add] using this

/-! ### Capabilities -/

section Sim

variable {C : RoundGACObject ℝ}

/-- **`GACSim`, the chain model against R1**: the side goal `side u h i` of the human `h`, for a
node `u < L` and an entry `i` of `vss u h`, has at the node `u` the capability
`gacCurve C (qOf (vss u h)[i])`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `n`: one less than the number of humans
* `L`: the length of the chain
* `vss`: the list of the capabilities to be realised for each node and human
* `js`: the number of final goals of each human
* `qOf`: the probability chosen for each value
* `u`: the node (implicit)
* `hu`: `u < L`
* `h`: the human
* `i`: the entry (implicit)
* `hi`: `i < (vss u h).length`

The result is the equation of the capability of `side u h i` at the node `u` with
`gacCurve C (qOf ((vss u h).getD i 0))`. -/
theorem GACSim.chainSide (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (n L : ℕ) (vss : ℕ → Fin (n + 1) → List ℝ)
    (js : Fin (n + 1) → ℕ) (qOf : ℝ → Set.Icc (0 : ℝ) 1) {u : ℕ} (hu : u < L) (h : Fin (n + 1))
    {i : ℕ} (hi : i < (vss u h).length) :
    C.val (chainModel n L vss js qOf) unitPolicy h (.side u h i) (.node u) =
      gacCurve C (qOf ((vss u h).getD i 0)).1 := by
  let ψ : SuccSt → ChainSt n := fun
    | .root => .node u
    | .win => .win u h i
    | .lose => .lose
  refine GACSim h2 h3 h4
    (succModel_adm (qOf ((vss u h).getD i 0)).2.1 (qOf ((vss u h).getD i 0)).2.2)
    (chainModel_adm n L vss js qOf) (by simp [succModel])
    ((chainModel_mem_goals h _).2 (Or.inr (Or.inl ⟨u, hu, i, hi, rfl⟩))) (fun _ => True) ψ
    (fun x _ => ?_) (fun x _ => ?_) (fun x _ hx _ => ?_) (fun _ _ _ _ _ _ => trivial) .root trivial
  · cases x <;> simp [chainModel, succModel, ψ, hu]
  · cases x <;> simp [chainModel, succModel, ψ]
  · cases x
    · rw [map_succModel_stepLaw]
      exact (RoundForm.stepLaw_pure_toFinsupp (chainModel n L vss js qOf).toRoundForm ()
        ((chainModel n L vss js qOf).cond h (.side u h i)) (.side h i :: List.replicate n .go)
        (.node u) (by simp [chainModel, chainAct0])).trans (FinDist.toFinsupp_pair _ _ _ _)
    all_goals simp [succModel] at hx

/-- **a goal under which the human 0 quits at a node has the capability 0 there** ((C2a)): from
the node `u` the believed behaviour under such a goal leads to `lose` at once.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `n`, `L`, `vss`, `js`, `qOf`: the data of the chain model (implicit)
* `h`: the human (implicit)
* `g`: the goal label (implicit)
* `hg`: `g` is a goal of `h`
* `u`: the node (implicit)
* `hq`: under `g` the human 0 quits at the node `u`
* `ht`: the node `u` lies outside the goal `g`
* `htl`: `lose` lies outside the goal `g`

The result is `C.val (chainModel n L vss js qOf) unitPolicy h g (.node u) = 0`. -/
theorem chainModel_cap_quit (h2 : AxiomC2a C (roundDomain ℝ)) {n L : ℕ}
    {vss : ℕ → Fin (n + 1) → List ℝ} {js : Fin (n + 1) → ℕ} {qOf : ℝ → Set.Icc (0 : ℝ) 1}
    {h : Fin (n + 1)} {g : ChainGoal n} (hg : g ∈ (chainModel n L vss js qOf).goals h) {u : ℕ}
    (hq : chainAct0 g (.node u) = .quit)
    (ht : (chainModel n L vss js qOf).target g (.node u) = false)
    (htl : (chainModel n L vss js qOf).target g .lose = false) :
    C.val (chainModel n L vss js qOf) unitPolicy h g (.node u) = 0 := by
  refine (h2 _ _ h g _ (chainModel_adm n L vss js qOf) hg).2 fun hpos => ?_
  rw [RoundForm.reachProb_eq_zero_of_invariant _ _ _ _ (fun x => x = .node u ∨ x = .lose)
    ?_ ?_ (Or.inl rfl)] at hpos
  · exact lt_irrefl _ hpos
  · rintro x (rfl | rfl)
    · exact ht
    · exact htl
  · rintro x (rfl | rfl) hx y hy
    · right
      unfold RoundForm.stepLaw at hy
      obtain ⟨ar, -, hy⟩ := FinDist.Charges.of_bind hy
      obtain ⟨as, has, hy⟩ := FinDist.Charges.of_bind hy
      obtain rfl := FinDist.Charges.of_pure has
      rw [hq] at hy
      exact FinDist.Charges.of_pure hy
    · simp [chainModel] at hx

end Sim

/-! ### Individual powers along the chain -/

section IP

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ}

/-- a sum over the blocks of a list of lists, of which only the block `u` has entries other than
0.

* `L`: the number of blocks (implicit)
* `u`: the block (implicit)
* `hu`: `u < L`
* `f`: the blocks
* `hf`: the blocks other than `u` have the entries 0 only

The result is `((List.range L).flatMap f).sum = (f u).sum`. -/
private theorem chain_sum_flatMap {L u : ℕ} (hu : u < L) (f : ℕ → List ℝ)
    (hf : ∀ u' < L, u' ≠ u → ∀ y ∈ f u', y = 0) : ((List.range L).flatMap f).sum = (f u).sum := by
  induction L with
  | zero => omega
  | succ L ih =>
    rw [List.range_succ, List.flatMap_append, List.sum_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu' | rfl
    · rw [ih hu' fun u' hu'' hne => hf u' (by omega) hne,
        List.sum_eq_zero (hf L (by omega) (by omega)), add_zero]
    · rw [List.sum_eq_zero fun y hy => ?_, zero_add]
      obtain ⟨u', hu', hy⟩ := List.mem_flatMap.1 hy
      have hu'' : u' < u := List.mem_range.1 hu'
      exact hf u' (by omega) (by omega) y hy

/-- **the individual power at a node of the chain model**, where individual power has a sum form
`λ ld ∑_g φ(C^g)` with `φ 0 = 0` and `φ 1 = 1` (as in `IPLogForm`): `λ ld (1 + ∑_v φ v)` over the
entries `v` of `vss u h`; the side goals of the other nodes and the final goals add `φ 0 = 0`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `lam`: the factor `λ` of the sum form (implicit)
* `φ`: the generator of the sum form (implicit)
* `hφ0`: `φ 0 = 0`
* `hφ1`: `φ 1 = 1`
* `hform`: `I` has the sum form `λ ld ∑_g φ(C^g)` on the Round domain (`IPSumForm`)
* `n`: one less than the number of humans
* `L`: the length of the chain
* `vss`: the list of the capabilities to be realised for each node and human
* `js`: the number of final goals of each human
* `u`: the node (implicit)
* `hu`: `u < L`
* `h`: the human
* `hvs`: every entry of `vss u h` lies in `[0, γ_C]`

The result is `I.val (chainModel n L vss js (gacInv C)) unitPolicy h (.node u) =
λ ld (1 + ∑_{v ∈ vss u h} φ v)`. -/
theorem chainModel_ip (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ)) {lam : ℝ}
    {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hform : IPSumForm C I (roundDomain ℝ) φ fun y => lam * Real.logb 2 y) (n L : ℕ)
    (vss : ℕ → Fin (n + 1) → List ℝ) (js : Fin (n + 1) → ℕ) {u : ℕ} (hu : u < L)
    (h : Fin (n + 1)) (hvs : ∀ v ∈ vss u h, v ∈ Set.Icc 0 (gacGap C)) :
    I.val (chainModel n L vss js (gacInv C)) unitPolicy h (.node u) =
      lam * Real.logb 2 (1 + ((vss u h).map φ).sum) := by
  have hadm := chainModel_adm n L vss js (gacInv C)
  rw [hform _ _ h _ hadm]
  have hgoals : (chainModel n L vss js (gacInv C)).goals h =
      .all :: (chainSideGoals n L vss h ++ (List.range (js h)).map .final) := rfl
  have hall : φ (C.val (chainModel n L vss js (gacInv C)) unitPolicy h .all (.node u)) = 1 := by
    rw [gac_target h3 hadm List.mem_cons_self rfl, hφ1]
  have hfin : (((List.range (js h)).map ChainGoal.final).map fun g =>
      φ (C.val (chainModel n L vss js (gacInv C)) unitPolicy h g (.node u))).sum = 0 := by
    refine List.sum_eq_zero fun y hy => ?_
    simp only [List.map_map, List.mem_map, List.mem_range, Function.comp] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    rw [chainModel_cap_quit h2 ((chainModel_mem_goals h _).2 (Or.inr (Or.inr ⟨i, hi, rfl⟩)))
      rfl ?_ ?_, hφ0]
    · simp only [chainModel, decide_eq_false_iff_not, ChainSt.node.injEq]
      omega
    · simp [chainModel]
  have hside : ((chainSideGoals n L vss h).map fun g =>
      φ (C.val (chainModel n L vss js (gacInv C)) unitPolicy h g (.node u))).sum =
      ((vss u h).map φ).sum := by
    rw [chainSideGoals, List.map_flatMap, chain_sum_flatMap hu]
    · rw [List.map_map]
      refine congrArg List.sum ((List.map_congr_left fun i hi => ?_).trans
        (by rw [← List.map_map, profileN_map_getD_range]))
      have hi' := List.mem_range.1 hi
      have hmem : (vss u h).getD i 0 ∈ Set.Icc 0 (gacGap C) := by
        rw [List.getD_eq_getElem _ _ hi']
        exact hvs _ (List.getElem_mem _)
      simp only [Function.comp]
      rw [GACSim.chainSide h2 h3 h4 n L vss js _ hu h hi', gacCurve_gacInv h2 h3 h5 hmem]
    · intro u' hu' hne y hy
      simp only [List.map_map, List.mem_map, List.mem_range, Function.comp] at hy
      obtain ⟨i, hi, rfl⟩ := hy
      rw [chainModel_cap_quit h2 ((chainModel_mem_goals h _).2
        (Or.inr (Or.inl ⟨u', hu', i, hi, rfl⟩))) ?_ ?_ ?_, hφ0]
      · simp [chainAct0, Ne.symm hne]
      · simp [chainModel]
      · simp [chainModel]
  rw [hgoals, List.map_cons, List.sum_cons, List.map_append, List.sum_append, hall, hside, hfin,
    add_zero]

/-- **the individual power at the last node of the chain model**, where individual power has a
sum form `λ ld ∑_g φ(C^g)` with `φ 0 = 0` and `φ 1 = 1`: the last node is terminal, in the goal of
all states and in the `js h` final goals, outside the side goals, so the power is
`λ ld (1 + js h)`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `lam`: the factor `λ` of the sum form (implicit)
* `φ`: the generator of the sum form (implicit)
* `hφ0`: `φ 0 = 0`
* `hφ1`: `φ 1 = 1`
* `hform`: `I` has the sum form `λ ld ∑_g φ(C^g)` on the Round domain (`IPSumForm`)
* `n`: one less than the number of humans
* `L`: the length of the chain
* `vss`: the list of the capabilities to be realised for each node and human
* `js`: the number of final goals of each human
* `qOf`: the probability chosen for each value
* `h`: the human

The result is `I.val (chainModel n L vss js qOf) unitPolicy h (.node L) = λ ld (1 + js h)`. -/
theorem chainModel_ip_last (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    {lam : ℝ} {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hform : IPSumForm C I (roundDomain ℝ) φ fun y => lam * Real.logb 2 y) (n L : ℕ)
    (vss : ℕ → Fin (n + 1) → List ℝ) (js : Fin (n + 1) → ℕ) (qOf : ℝ → Set.Icc (0 : ℝ) 1)
    (h : Fin (n + 1)) :
    I.val (chainModel n L vss js qOf) unitPolicy h (.node L) =
      lam * Real.logb 2 (1 + (js h : ℝ)) := by
  have hadm := chainModel_adm n L vss js qOf
  rw [hform _ _ h _ hadm]
  have hgoals : (chainModel n L vss js qOf).goals h =
      .all :: (chainSideGoals n L vss h ++ (List.range (js h)).map .final) := rfl
  have hall : φ (C.val (chainModel n L vss js qOf) unitPolicy h .all (.node L)) = 1 := by
    rw [gac_target h3 hadm List.mem_cons_self rfl, hφ1]
  have hterm : (chainModel n L vss js qOf).terminal (.node L) = true := by simp [chainModel]
  have hside : ((chainSideGoals n L vss h).map fun g =>
      φ (C.val (chainModel n L vss js qOf) unitPolicy h g (.node L))).sum = 0 := by
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hy
    have hg' : g ∈ (chainModel n L vss js qOf).goals h :=
      List.mem_cons_of_mem _ (List.mem_append_left _ hg)
    simp only [chainSideGoals, List.mem_flatMap, List.mem_range, List.mem_map] at hg
    obtain ⟨u, -, i, -, rfl⟩ := hg
    rw [gac_terminal h2 hadm hg' hterm (by simp [chainModel]), hφ0]
  have hfin : (((List.range (js h)).map ChainGoal.final).map fun g =>
      φ (C.val (chainModel n L vss js qOf) unitPolicy h g (.node L))).sum = js h := by
    rw [List.map_map, List.map_congr_left (g := fun _ => (1 : ℝ)) fun i hi => ?_]
    · simp
    · simp only [Function.comp]
      rw [gac_target h3 hadm ((chainModel_mem_goals h _).2
        (Or.inr (Or.inr ⟨i, List.mem_range.1 hi, rfl⟩))) (by simp [chainModel]), hφ1]
  rw [hgoals, List.map_cons, List.sum_cons, List.map_append, List.sum_append, hall, hside, hfin,
    zero_add]

end IP

/-! ### The play under the law without a goal -/

/-- **the law of the trajectories from a node, under the law without a goal**: every human goes
on, so from the node `u`, `L − u` steps before the end, the play along the chain has probability
1.

* `n`: one less than the number of humans
* `L`: the length of the chain
* `vss`: the list of the capabilities to be realised for each node and human
* `js`: the number of final goals of each human
* `qOf`: the probability chosen for each value
* `k`: the number of steps to the last node
* `u`: the start node
* `hk`: `u + k = L`

The result is the equation of the denotation of the law of the trajectories from `u`, cut after
`k` steps, with the point mass on the play `(List.range k).map fun v => .node (u + v + 1)`. -/
theorem chainModel_restLawAux_joint (n L : ℕ) (vss : ℕ → Fin (n + 1) → List ℝ)
    (js : Fin (n + 1) → ℕ) (qOf : ℝ → Set.Icc (0 : ℝ) 1) (k u : ℕ) (hk : u + k = L) :
    ((chainModel n L vss js qOf).restLawAux unitPolicy (chainModel n L vss js qOf).joint k
      (.node u)).toFinsupp = Meas.pure ((List.range k).map fun v => .node (u + v + 1)) := by
  induction k generalizing u with
  | zero =>
    simp only [RoundForm.restLawAux, List.range_zero, List.map_nil]
    exact FinDist.toFinsupp_pure _
  | succ k ih =>
    have hterm : (chainModel n L vss js qOf).terminal (.node u) = false := by
      simp only [chainModel, decide_eq_false_iff_not]
      omega
    have hstep : ((chainModel n L vss js qOf).stepLaw unitPolicy (chainModel n L vss js qOf).joint
        (.node u)).toFinsupp = Meas.pure (.node (u + 1)) :=
      (RoundForm.stepLaw_pure_toFinsupp (chainModel n L vss js qOf).toRoundForm ()
        (chainModel n L vss js qOf).joint (List.replicate (n + 1) ChainAct.go) (.node u) rfl).trans
        (FinDist.toFinsupp_pure _)
    simp only [RoundForm.restLawAux, hterm, Bool.false_eq_true, ↓reduceIte]
    rw [FinDist.toFinsupp_bind, hstep, Meas.pure_bind, FinDist.toFinsupp_map, ih (u + 1) (by omega),
      Meas.map, Meas.pure, Finsupp.mapDomain_single, chain_path_succ]
    rfl

/-- **the play along the chain has probability 1 under the law without a goal**, from the node 0.

* `n`: one less than the number of humans
* `L`: the length of the chain
* `vss`: the list of the capabilities to be realised for each node and human
* `js`: the number of final goals of each human
* `qOf`: the probability chosen for each value

The result is that the denotation of `(chainModel n L vss js qOf).restLaw unitPolicy
(chainModel n L vss js qOf).joint (.node 0)` has the value 1 at
`(List.range L).map fun u => .node (u + 1)`. -/
theorem chainModel_restLaw_joint (n L : ℕ) (vss : ℕ → Fin (n + 1) → List ℝ)
    (js : Fin (n + 1) → ℕ) (qOf : ℝ → Set.Icc (0 : ℝ) 1) :
    ((chainModel n L vss js qOf).restLaw unitPolicy (chainModel n L vss js qOf).joint
      (.node 0)).toFinsupp ((List.range L).map fun u => .node (u + 1)) = 1 := by
  have e := chainModel_restLawAux_joint n L vss js qOf L 0 (Nat.zero_add L)
  simp only [Nat.zero_add] at e
  rw [RoundForm.restLaw, show (chainModel n L vss js qOf).rank (.node 0) = L from Nat.sub_zero L,
    e, Meas.pure, Finsupp.single_eq_same]

/-- **the play along the chain is a realised trajectory for `T`**: for every list of counted
humans without repetitions, not empty, the sequence of the values of `P` along the play and the
value of `T` on it are related by `TPAt`, and by `TPAtProb`.

* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `n`: one less than the number of humans
* `L`: the length of the chain
* `vss`: the list of the capabilities to be realised for each node and human
* `js`: the number of final goals of each human
* `qOf`: the probability chosen for each value
* `who`: the counted humans (implicit)
* `hnd`: `who` has no repetitions
* `hne`: `who` is not empty

The result is `TPAt P T (roundDomain ℝ) xs v ∧ TPAtProb P T (roundDomain ℝ) xs v` for the sequence
`xs` of the values of `P` along the play from the node 0 and the value `v` of `T` on it. -/
theorem chainModel_tpAt (P : RoundPPObject ℝ) (T : RoundTPObject ℝ) (n L : ℕ)
    (vss : ℕ → Fin (n + 1) → List ℝ) (js : Fin (n + 1) → ℕ) (qOf : ℝ → Set.Icc (0 : ℝ) 1)
    {who : List (Fin (n + 1))} (hnd : who.Nodup) (hne : who ≠ []) :
    TPAt P T (roundDomain ℝ)
        (ppSeq P (chainModel n L vss js qOf) unitPolicy who (.node 0)
          ((List.range L).map fun u => .node (u + 1)))
        (T.val (chainModel n L vss js qOf) unitPolicy who (.node 0)
          ((List.range L).map fun u => .node (u + 1))) ∧
      TPAtProb P T (roundDomain ℝ)
        (ppSeq P (chainModel n L vss js qOf) unitPolicy who (.node 0)
          ((List.range L).map fun u => .node (u + 1)))
        (T.val (chainModel n L vss js qOf) unitPolicy who (.node 0)
          ((List.range L).map fun u => .node (u + 1))) :=
  ⟨⟨_, _, _, _, _, _, _, who, _, _, chainModel_adm n L vss js qOf, hnd, hne,
      chainModel_isPlay n L vss js qOf, rfl, rfl⟩,
    ⟨_, _, _, _, _, _, _, who, _, _, chainModel_adm n L vss js qOf, hnd, hne,
      by rw [chainModel_restLaw_joint]; exact one_pos, rfl, rfl⟩⟩

/-! ### X7: individual powers set independently along the chain -/

section Realised

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ}

/-- **X7: the chain model with side goals realises every family of individual powers in
`[0, ∞)` along a play** (step X7 of `notes/phase-a-ptl-findings.md`, Section 7; its Section 6.3):
where individual power has the form of `IPLogForm`, `λ ld ∑_g φ(C^g)`, for every length `L`,
every family `xs u h ≥ 0` of the nodes `u < L` and the humans `h`, and every family `js h` of
numbers of final goals, there are lists of capabilities in `[0, γ_C]` such that in the chain
model the play `node 0, …, node L` is a possible trajectory, of probability 1 under the law
without a goal, the individual power of `h` at the node `u < L` is `xs u h`, and at the last
node, which is terminal, it is `λ ld (1 + js h)`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `lam`: the factor `λ` of the form (implicit)
* `φ`: the generator of the form (implicit)
* `hlam`: `0 < λ`
* `hφc`: `φ` is continuous on `[0, 1]`
* `hφm`: `φ` is strictly increasing on `[0, 1]`
* `hφ0`: `φ 0 = 0`
* `hφ1`: `φ 1 = 1`
* `hform`: `I` has the sum form `λ ld ∑_g φ(C^g)` on the Round domain (`IPSumForm`)
* `n`: one less than the number of humans
* `L`: the length of the chain
* `xs`: the individual power to be realised at each node and for each human
* `hxs`: `xs u h ≥ 0` for every node `u < L` and every human `h`
* `js`: the number of final goals of each human

The result is the existence of lists `vss` of capabilities in `[0, γ_C]` for which
`chainModel n L vss js (gacInv C)` with `unitPolicy` is admissible, the play from the node 0
along the chain is possible and has probability 1 under the law without a goal, and the
individual powers along it are `xs u h` at the nodes `u < L` and `λ ld (1 + js h)` at the node
`L`. -/
theorem chain_realised (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ)) {lam : ℝ} {φ : ℝ → ℝ}
    (hlam : 0 < lam) (hφc : ContinuousOn φ (Set.Icc 0 1)) (hφm : StrictMonoOn φ (Set.Icc 0 1))
    (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hform : IPSumForm C I (roundDomain ℝ) φ fun y => lam * Real.logb 2 y) (n L : ℕ)
    (xs : ℕ → Fin (n + 1) → ℝ) (hxs : ∀ u < L, ∀ h, 0 ≤ xs u h) (js : Fin (n + 1) → ℕ) :
    ∃ vss : ℕ → Fin (n + 1) → List ℝ, (∀ u h, ∀ v ∈ vss u h, v ∈ Set.Icc 0 (gacGap C)) ∧
      Adm (roundDomain ℝ) (chainModel n L vss js (gacInv C)) unitPolicy ∧
      (chainModel n L vss js (gacInv C)).IsPlay (.node 0)
        ((List.range L).map fun u => .node (u + 1)) ∧
      ((chainModel n L vss js (gacInv C)).restLaw unitPolicy
        (chainModel n L vss js (gacInv C)).joint (.node 0)).toFinsupp
        ((List.range L).map fun u => .node (u + 1)) = 1 ∧
      (∀ u < L, ∀ h, I.val (chainModel n L vss js (gacInv C)) unitPolicy h (.node u) = xs u h) ∧
      ∀ h, I.val (chainModel n L vss js (gacInv C)) unitPolicy h (.node L) =
        lam * Real.logb 2 (1 + (js h : ℝ)) := by
  choose j c hc hjc using fun u h =>
    profileN_entries h2 h3 h5 hlam hφc hφm hφ0 (le_max_right (xs u h) 0)
  have hvs : ∀ u h, ∀ v ∈ List.replicate (j u h) (c u h), v ∈ Set.Icc 0 (gacGap C) :=
    fun u h v hv => by
      rw [List.eq_of_mem_replicate hv]
      exact hc u h
  refine ⟨fun u h => List.replicate (j u h) (c u h), hvs, chainModel_adm _ _ _ _ _,
    chainModel_isPlay _ _ _ _ _, chainModel_restLaw_joint _ _ _ _ _, fun u hu h => ?_,
    fun h => chainModel_ip_last h2 h3 hφ0 hφ1 hform _ _ _ _ _ h⟩
  rw [chainModel_ip h2 h3 h4 h5 hφ0 hφ1 hform n L _ js hu h (hvs u h), List.map_replicate,
    List.sum_replicate, nsmul_eq_mul, hjc u h, Real.logb_rpow (by norm_num) (by norm_num),
    max_eq_left (hxs u hu h)]
  field_simp

end Realised

end SafeAgents

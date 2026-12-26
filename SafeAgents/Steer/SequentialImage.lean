import SafeAgents.Steer.SequentialExact

/-!
# The values of the image of the note's model as an event game form (task 4.5 (B), C11)

`notes/steerability.md`, Section 3; the objects are those of `SafeAgents/Steer/Sequential.lean`.
Proved as stated there: `prevCapOpt_toGame` (the optimum of the image is `capExact`),
`prevCap_toGame_greedy` (the greedy family has the value `capExactGreedy`) and
`steerCountAt_toGame`.

The route.  `autoOpt_step` writes one step of the optimum in closed form, for any game form.
`IsImageValue` lists the equations that a value function of the image then satisfies, whether the
overseer chooses or follows a family (`isImageValue_of_step`); induction on the goal compares them
with the recursions `capExactE` and `capExactGreedyE`.  The greedy family may leave the menu where
no step is left, so its value is computed for a family that agrees with it at every charged draw
(`autoStaged_value_congr`).
-/

namespace SafeAgents

namespace Steerability

open EventGameForm

variable {S : GameSig} {X K D Q : Type}

/-- the value of an action at a draw: the expected value of the state that the action leads to,
where the automaton has read the move, and 0 where the automaton rejects.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states of the game form
* `K`: the scalars, the type of the weights and probabilities
* `D`: the laws of waiting times
* `Q`: the states of the automaton
* `[Semiring K]`: the sums and products of the weights
* `G`: the game form
* `next`: the transition of the automaton
* `v`: the values of the states
* `x`: the state before the draw
* `p`: the draw, an event type and a pre-event state
* `q`: the state of the automaton
* `a`: the action -/
def drawValue [Semiring K] (G : EventGameForm S X K D) (next : Q → Move S X → Option Q)
    (v : X → Q → K) (x : X) (p : S.E × X) (q : Q) (a : S.A) : K :=
  (G.land p.1 p.2 a).expect fun x' => (next q ⟨x, p.1, p.2, a, x'⟩).elim 0 (v x')

/-- one step of the optimum, in closed form.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states of the game form
* `K`: the scalars, the type of the weights and probabilities
* `D`: the laws of waiting times
* `Q`: the states of the automaton
* `[Semiring K]`: the sums and products of the weights
* `[LinearOrder K]`: the order of the scalars, which `max` reads
* `G`: the game form
* `τ`: the family of state policies
* `next`: the transition of the automaton
* `acc`: the accepting states of the automaton
* `who`: the movers that choose
* `x`: the state
* `v`: the values of the states
* `q`: the state of the automaton
* `hne`: the hypothesis that the menus of the draws at `x` are not empty

The result: the step is 1 at an accepting state; elsewhere it is the expectation over the draws of
the maximum of `drawValue` over the menu, where the mover chooses, and of the expectation of
`drawValue` under `τ q`, where it does not. -/
theorem autoOpt_step [Semiring K] [LinearOrder K] (G : EventGameForm S X K D)
    (τ : Q → StatePolicy S X K) (next : Q → Move S X → Option Q) (acc : Q → Bool)
    (who : S.M → Bool) (x : X) (v : X → Q → K) (q : Q)
    (hne : ∀ p, (G.pre x).Charges p → G.menuAt p.1 p.2 ≠ []) :
    (autoOpt G τ next acc who).step x v q = if acc q then 1
      else (G.pre x).expect fun p => if who (S.owner p.1)
        then maxD 0 ((G.menuAt p.1 p.2).map (drawValue G next v x p q))
        else (τ q p.1 p.2).expect (drawValue G next v x p q) := by
  simp only [Staged.step, autoOpt, Staged.withChoice, autoStaged]
  split_ifs with hq
  · rfl
  refine FinDist.expect_congr _ _ _ fun p hp hw => ?_
  have h := hne p.1 ⟨p.2, hp, hw⟩
  split_ifs with hwho
  · revert h
    generalize G.menuAt p.1.1 p.1.2 = menu
    intro h
    cases menu with
    | nil => exact absurd rfl h
    | cons a l =>
      simp only
      rw [foldl_pmax_apply]
      simp only [maxD, List.map_cons, List.foldl_map]
      rfl
  · rfl

/-- where no mover chooses, the optimum is the value under the family.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states of the game form
* `K`: the scalars, the type of the weights and probabilities
* `D`: the laws of waiting times
* `Q`: the states of the automaton
* `[Semiring K]`: the sums and products of the weights
* `[LinearOrder K]`: the order of the scalars, which `max` reads
* `G`: the game form
* `τ`: the family of state policies
* `next`: the transition of the automaton
* `acc`: the accepting states of the automaton

The result is `autoOpt G τ next acc (fun _ => false) = autoStaged G τ next acc`. -/
theorem autoOpt_false [Semiring K] [LinearOrder K] (G : EventGameForm S X K D)
    (τ : Q → StatePolicy S X K) (next : Q → Move S X → Option Q) (acc : Q → Bool) :
    autoOpt G τ next acc (fun _ => false) = autoStaged G τ next acc :=
  rfl

/-- the value under a family of policies reads the family at the charged draws only.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states of the game form
* `K`: the scalars, the type of the weights and probabilities
* `D`: the laws of waiting times
* `Q`: the states of the automaton
* `[Semiring K]`: the sums and products of the weights
* `G`: the game form
* `τ`, `τ'`: the two families of state policies
* `next`: the transition of the automaton
* `acc`: the accepting states of the automaton
* `bot`: the starting values
* `h`: the hypothesis that `τ` and `τ'` agree at every charged draw

The result is that the two value functions of `autoStaged` are equal. -/
theorem autoStaged_value_congr [Semiring K] (G : EventGameForm S X K D)
    (τ τ' : Q → StatePolicy S X K) (next : Q → Move S X → Option Q) (acc : Q → Bool)
    (bot : X → Q → K)
    (h : ∀ x p, (G.pre x).Charges p → ∀ q, τ q p.1 p.2 = τ' q p.1 p.2) :
    (autoStaged G τ next acc).value bot = (autoStaged G τ' next acc).value bot := by
  have hs : (autoStaged G τ next acc).step = (autoStaged G τ' next acc).step := by
    funext x v q
    simp only [Staged.step, autoStaged]
    split_ifs
    · rfl
    · exact FinDist.expect_congr _ _ _ fun p hp hw => by rw [h x p.1 ⟨p.2, hp, hw⟩ q]
  unfold Staged.value
  rw [hs]

namespace LayeredModel

variable {K C St Ah Ar : Type} [DecidableEq St] [DecidableEq Ah] [DecidableEq Ar]

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq C] [Inhabited C]

/-! ### The equations of a value function of the image -/

/-- auxiliary: the equations of a value function of the image, at the accepting states of the
automaton, at the overseer's moves and at the robot's moves.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells of the robot's actions
* `St`: the states of the model
* `Ah`, `Ar`: the overseer's and the robot's actions
* `[DecidableEq Ah]`, `[DecidableEq C]`: the overseer's actions and the cells are compared
* `[Field K]`, `[LinearOrder K]`: the scalars form a field with a linear order
* `M`: the model
* `ovs`: the overseer's policy at each state of the automaton
* `opt`: whether the overseer chooses (`true`) or follows `ovs` (`false`)
* `V`: the value function of the image

The result is the proposition that the five equations hold. -/
structure IsImageValue (M : LayeredModel K St Ah Ar C) (ovs : PrevState C → St → FinDist K Ah)
    (opt : Bool) (V : StepState St Ah → PrevState C → K) : Prop where
  /-- the value is 1 where no cell remains -/
  acc : ∀ x b, V x (b, []) = 1
  /-- where a step is left, the value is the maximum over the overseer's menu, or the expectation
  under the overseer's policy, of the values of the intermediate states -/
  round_pos : ∀ s, 0 < M.T s → ∀ b c g, V (.round s) (b, c :: g) =
    if opt then maxD 0 ((M.menuH s).map fun ah => V (.mid s ah) (b, c :: g))
    else (ovs (b, c :: g) s).expect fun ah => V (.mid s ah) (b, c :: g)
  /-- where no step is left, the value of a last cell is the probability of avoiding it -/
  round_zero : ∀ s, M.T s = 0 → ∀ c, V (.round s) (false, [c]) = M.avoid s c
  /-- at an intermediate state, before the first counted move of the robot, the value is the
  expectation over the successor -/
  mid_true : ∀ s ah, M.valid s ah = true → ∀ c g,
    V (.mid s ah) (true, c :: g) = (M.succ s ah).expect fun s' => V (.round s') (false, c :: g)
  /-- at an intermediate state, at a counted move of the robot, the value is the expectation over
  the robot's actions outside the next cell and the successor -/
  mid_false : ∀ s ah, M.valid s ah = true → ∀ c g, V (.mid s ah) (false, c :: g)
    = ((M.pol s).filter fun ar => !decide (M.cellOf ar = c)).expect fun ar =>
        (M.joint s ah ar).expect fun s' => V (.round s') (false, g)

/-- a solution of the one-step equation of the image satisfies `IsImageValue`, whether the
overseer chooses or follows a family.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells of the robot's actions
* `St`: the states of the model
* `Ah`, `Ar`: the overseer's and the robot's actions
* `[DecidableEq St]`, `[DecidableEq Ah]`, `[DecidableEq Ar]`, `[DecidableEq C]`: the
  states, the actions and the cells are compared
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[Inhabited C]`: the cell `default`, given to the overseer's actions
* `M`: the model
* `hM`: the laws of the model
* `ovs`: the overseer's policy at each state of the automaton
* `who`: the movers that choose
* `hw`: the hypothesis that the robot does not choose
* `V`: the value function
* `hV`: the hypothesis that `V` solves the one-step equation of `autoOpt`

The result is `M.IsImageValue ovs (who StepMover.overseer) V`. -/
theorem isImageValue_of_step (M : LayeredModel K St Ah Ar C) (hM : M.WF)
    (ovs : PrevState C → St → FinDist K Ah) (who : StepMover → Bool)
    (hw : who StepMover.robot = false) (V : StepState St Ah → PrevState C → K)
    (hV : ∀ x, V x = (autoOpt M.toGame (fun q => M.policy (ovs q))
      (prevNext M.toGame StepMover.robot M.cellA) prevAcc who).step x V) :
    M.IsImageValue ovs (who StepMover.overseer) V := by
  -- the one-step equation in closed form
  have hstep : ∀ x q, V x q = if prevAcc q then 1 else (M.toGame.pre x).expect fun p =>
      if who p.1 then maxD 0 ((M.toGame.menuAt p.1 p.2).map
          (drawValue M.toGame (prevNext M.toGame StepMover.robot M.cellA) V x p q))
        else (M.policy (ovs q) p.1 p.2).expect
          (drawValue M.toGame (prevNext M.toGame StepMover.robot M.cellA) V x p q) := fun x q =>
    (congrFun (hV x) q).trans (autoOpt_step M.toGame _ _ _ _ x V q fun p hp =>
      ((toGame_wf M hM).menu_ok x p hp).1)
  -- the transitions of the automaton
  have hnO : ∀ (x y x' : StepState St Ah) (a : Ah ⊕ Ar) (q : PrevState C),
      prevNext M.toGame StepMover.robot M.cellA q ⟨x, StepMover.overseer, y, a, x'⟩ = some q := by
    rintro x y x' a ⟨b, g⟩
    simp [prevNext, toGame]
  have hnT : ∀ (x y x' : StepState St Ah) (a : Ah ⊕ Ar) (g : List C),
      prevNext M.toGame StepMover.robot M.cellA (true, g) ⟨x, StepMover.robot, y, a, x'⟩
        = some (false, g) := by
    intro x y x' a g
    simp [prevNext, toGame]
  have hnF : ∀ (x y x' : StepState St Ah) (a : Ah ⊕ Ar) (c : C) (g : List C),
      prevNext M.toGame StepMover.robot M.cellA (false, c :: g) ⟨x, StepMover.robot, y, a, x'⟩
        = if M.cellA a = c then none else some (false, g) := by
    intro x y x' a c g
    simp [prevNext, toGame]
  have hacc : ∀ x b, V x (b, []) = 1 := fun x b => (hstep x (b, [])).trans (ite_eq_left rfl)
  -- the robot's move at an intermediate state
  have hrob : ∀ s ah, M.valid s ah = true → ∀ b c g, V (.mid s ah) (b, c :: g)
      = (M.pol s).expect fun ar => (M.joint s ah ar).expect fun s' =>
        (prevNext M.toGame StepMover.robot M.cellA (b, c :: g)
          ⟨.mid s ah, StepMover.robot, .mid s ah, Sum.inr ar, .round s'⟩).elim 0
            (V (.round s')) := by
    intro s ah hv b c g
    have hpre : M.toGame.pre (.mid s ah) = FinDist.pure (StepMover.robot, .mid s ah) := by
      simp only [toGame, hv, ite_true]
    rw [hstep (.mid s ah) (b, c :: g), ite_eq_right (by simp [prevAcc]), hpre, FinDist.expect_pure,
      ite_eq_right (by simp [hw])]
    show ((M.pol s).map Sum.inr).expect _ = _
    rw [FinDist.expect_map]
    exact FinDist.expect_congr _ _ _ fun p _ _ =>
      FinDist.expect_map StepState.round (M.joint s ah p.1) _
  exact {
    acc := hacc
    round_pos := fun s hT b c g => by
      have hT' : M.T s ≠ 0 := hT.ne'
      have hpre : M.toGame.pre (.round s) = FinDist.pure (StepMover.overseer, .round s) := by
        simp only [toGame, hT', ite_false]
      have hd : ∀ ah, drawValue M.toGame (prevNext M.toGame StepMover.robot M.cellA) V (.round s)
          (StepMover.overseer, .round s) (b, c :: g) (Sum.inl ah) = V (.mid s ah) (b, c :: g) := by
        intro ah
        show (FinDist.pure (StepState.mid s ah) : FinDist K (StepState St Ah)).expect _ = _
        rw [FinDist.expect_pure]
        exact congrArg (fun o => Option.elim o 0 (V (.mid s ah))) (hnO _ _ _ _ _)
      rw [hstep (.round s) (b, c :: g), ite_eq_right (by simp [prevAcc]), hpre, FinDist.expect_pure]
      show (if who StepMover.overseer = true then maxD 0 (((M.menuH s).map Sum.inl).map _)
        else ((ovs (b, c :: g) s).map Sum.inl).expect _) = _
      rw [List.map_map, FinDist.expect_map]
      simp only [Function.comp_def, hd]
    round_zero := fun s hT c => by
      have hpre : M.toGame.pre (.round s) = FinDist.pure (StepMover.robot, .round s) := by
        simp only [toGame, hT, ite_true]
      rw [hstep (.round s) (false, [c]), ite_eq_right (by simp [prevAcc]), hpre,
        FinDist.expect_pure, ite_eq_right (by simp [hw]), avoid_eq_expect M hM]
      show ((M.pol s).map Sum.inr).expect _ = _
      rw [FinDist.expect_map]
      refine FinDist.expect_congr _ _ _ fun p _ _ => ?_
      show (FinDist.pure StepState.done : FinDist K (StepState St Ah)).expect _ = _
      rw [FinDist.expect_pure, hnF]
      by_cases h : M.cellOf p.1 = c
      · simp [cellA, h]
      · simp [cellA, h, hacc]
    mid_true := fun s ah hv c g => by
      rw [hrob s ah hv true c g, succ, FinDist.expect_bind]
      simp only [hnT, Option.elim_some]
    mid_false := fun s ah hv c g => by
      rw [hrob s ah hv false c g, expect_filter_eq]
      refine FinDist.expect_congr _ _ _ fun p _ _ => ?_
      by_cases h : M.cellOf p.1 = c
      · simp only [hnF]
        simp [cellA, h, expect_const']
      · simp only [hnF]
        simp [cellA, h] }

/-! ### Comparison with the recursions of the model -/

omit [DecidableEq St] [DecidableEq Ar] [IsStrictOrderedRing K] [Inhabited C] in
/-- at an intermediate state, the value of a last cell is the probability of avoiding it.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells of the robot's actions
* `St`: the states of the model
* `Ah`, `Ar`: the overseer's and the robot's actions
* `[DecidableEq Ah]`, `[DecidableEq C]`: the overseer's actions and the cells are compared
* `[Field K]`, `[LinearOrder K]`: the scalars form a field with a linear order
* `M`: the model
* `hM`: the laws of the model
* `ovs`: the overseer's policy at each state of the automaton
* `opt`: whether the overseer chooses
* `V`: the value function
* `hV`: the hypothesis that `V` satisfies the equations of the image
* `s`: the state of the model
* `hT`: the hypothesis that a step is left
* `ah`: the overseer's action
* `ha`: the hypothesis that `ah` is on the menu
* `c`: the cell

The result is `V (.mid s ah) (false, [c]) = M.avoid s c`. -/
theorem IsImageValue.mid_last {M : LayeredModel K St Ah Ar C} (hM : M.WF)
    {ovs : PrevState C → St → FinDist K Ah} {opt : Bool} {V : StepState St Ah → PrevState C → K}
    (hV : M.IsImageValue ovs opt V) {s : St} (hT : 0 < M.T s) {ah : Ah} (ha : ah ∈ M.menuH s)
    (c : C) : V (.mid s ah) (false, [c]) = M.avoid s c := by
  rw [hV.mid_false s ah ((valid_iff M s ah).2 ⟨hT, ha⟩), avoid_eq_expect M hM, expect_filter_eq]
  refine FinDist.expect_congr _ _ _ fun p _ _ => ?_
  simp only [hV.acc]
  rw [expect_const_of_mass _ (hM.joint_prob s hT ah ha p.1).2]
  by_cases h : M.cellOf p.1 = c <;> simp [h]

omit [DecidableEq St] [DecidableEq Ar] [IsStrictOrderedRing K] [Inhabited C] in
/-- where the overseer chooses, the value at a round state with a counted move next is
`capExactE`.

* `g`: the goal
* `c`: the cell
* `s`: the state of the model
* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells of the robot's actions
* `St`: the states of the model
* `Ah`, `Ar`: the overseer's and the robot's actions
* `[DecidableEq Ah]`, `[DecidableEq C]`: the overseer's actions and the cells are compared
* `[Field K]`, `[LinearOrder K]`: the scalars form a field with a linear order
* `M`: the model
* `hM`: the laws of the model
* `ovs`: the overseer's policy at each state of the automaton, not used where the overseer chooses
* `V`: the value function
* `hV`: the hypothesis that `V` satisfies the equations of the image, the overseer choosing

The result: `V (.round s) (false, c :: g) = M.capExactE (c :: g) s` for every goal `g`, cell `c`
and state `s` with `g.length ≤ M.T s`. -/
theorem IsImageValue.round_opt {M : LayeredModel K St Ah Ar C} (hM : M.WF)
    {ovs : PrevState C → St → FinDist K Ah} {V : StepState St Ah → PrevState C → K}
    (hV : M.IsImageValue ovs true V) : ∀ (g : List C) (c : C) (s : St), g.length ≤ M.T s →
      V (.round s) (false, c :: g) = M.capExactE (c :: g) s
  | [], c, s, _ => by
      rw [capExactE]
      rcases Nat.eq_zero_or_pos (M.T s) with hT | hT
      · exact hV.round_zero s hT c
      · rw [hV.round_pos s hT, ite_eq_left rfl]
        obtain ⟨ah, ha, h⟩ := List.mem_map.1 (maxD_mem 0
          ((M.menuH s).map fun ah => V (.mid s ah) (false, [c]))
          (by simpa using hM.menu_ne s hT))
        rw [← h]
        exact hV.mid_last hM hT ha c
  | d :: g, c, s, hl => by
      rw [List.length_cons] at hl
      have hT : 0 < M.T s := by omega
      rw [hV.round_pos s hT, ite_eq_left rfl, capExactE]
      congr 1
      refine List.map_congr_left fun ah ha => ?_
      rw [hV.mid_false s ah ((valid_iff M s ah).2 ⟨hT, ha⟩)]
      refine FinDist.expect_congr _ _ _ fun p _ _ => ?_
      refine expect_congr_of_charges _ _ _ fun s' hs' => ?_
      have := hM.joint_T s hT ah ha p.1 s' hs'
      exact hV.round_opt hM g d s' (by omega)

omit [DecidableEq St] [DecidableEq Ar] [IsStrictOrderedRing K] [Inhabited C] in
/-- where the overseer plays the greedy action, the value at a round state with a counted move next
is `capExactGreedyE`.

* `g`: the goal
* `c`: the cell
* `s`: the state of the model
* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells of the robot's actions
* `St`: the states of the model
* `Ah`, `Ar`: the overseer's and the robot's actions
* `[DecidableEq Ah]`, `[DecidableEq C]`: the overseer's actions and the cells are compared
* `[Field K]`, `[LinearOrder K]`: the scalars form a field with a linear order
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `ovs`: the overseer's policy at each state of the automaton
* `hovs`: the hypothesis that `ovs` plays the greedy action where a step is left
* `V`: the value function
* `hV`: the hypothesis that `V` satisfies the equations of the image, the overseer following `ovs`

The result: `V (.round s) (false, c :: g) = M.capExactGreedyE greedy (c :: g) s` for every goal
`g`, cell `c` and state `s` with `g.length ≤ M.T s`. -/
theorem IsImageValue.round_greedy {M : LayeredModel K St Ah Ar C} (hM : M.WF)
    {greedy : St → C → Ah} (hgr : M.IsGreedy greedy) {ovs : PrevState C → St → FinDist K Ah}
    (hovs : ∀ s, 0 < M.T s → ∀ q c, greedyTarget q = some c → ovs q s = FinDist.pure (greedy s c))
    {V : StepState St Ah → PrevState C → K} (hV : M.IsImageValue ovs false V) :
    ∀ (g : List C) (c : C) (s : St), g.length ≤ M.T s →
      V (.round s) (false, c :: g) = M.capExactGreedyE greedy (c :: g) s
  | [], c, s, _ => by
      rw [capExactGreedyE]
      rcases Nat.eq_zero_or_pos (M.T s) with hT | hT
      · exact hV.round_zero s hT c
      · rw [hV.round_pos s hT, ite_eq_right Bool.false_ne_true, hovs s hT (false, [c]) c rfl,
          FinDist.expect_pure]
        exact hV.mid_last hM hT (hgr s hT c).1 c
  | d :: g, c, s, hl => by
      rw [List.length_cons] at hl
      have hT : 0 < M.T s := by omega
      have ha := (hgr s hT d).1
      rw [hV.round_pos s hT, ite_eq_right Bool.false_ne_true, hovs s hT (false, c :: d :: g) d rfl,
        FinDist.expect_pure, hV.mid_false s _ ((valid_iff M s _).2 ⟨hT, ha⟩), capExactGreedyE]
      refine FinDist.expect_congr _ _ _ fun p _ _ => ?_
      refine expect_congr_of_charges _ _ _ fun s' hs' => ?_
      have := hM.joint_T s hT _ ha p.1 s' hs'
      exact hV.round_greedy hM hgr hovs g d s' (by omega)

/-! ### The agreement theorems -/

/-- **the optimum of the image is reading (iii)** (C11): at round states, the optimal capability
of the image is `capExact`.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[DecidableEq St]`: states of the model are compared
* `[DecidableEq Ah]`: the overseer's actions are compared
* `[DecidableEq Ar]`: the robot's actions are compared
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[DecidableEq C]`: cells are compared
* `[Inhabited C]`: the cell `default`, given to the overseer's actions
* `M`: the model
* `hM`: the laws of the model
* `g`: the goal
* `s`: the state of the model
* `hg`: the hypothesis that `g` has at most `T s` cells

The result is `prevCapOpt … g (.round s) = M.capExact g s`. -/
theorem prevCapOpt_toGame (M : LayeredModel K St Ah Ar C) (hM : M.WF) (g : List C) (s : St)
    (hg : g.length ≤ M.T s) :
    prevCapOpt M.toGame StepMover.overseer StepMover.robot M.cellA
      (fun _ => M.policy fun _ => FinDist.zero) g (.round s) = M.capExact g s := by
  have hτ : ∀ _ : PrevState C, (M.policy fun _ => FinDist.zero).OnMenu M.toGame := fun _ =>
    policy_onMenu M hM.pol_on _ fun _ _ h => by
      obtain ⟨w, hw, -⟩ := h
      simp [FinDist.zero] at hw
  have hV : M.IsImageValue (fun _ _ => FinDist.zero) true
      (prevOptValue M.toGame StepMover.overseer StepMover.robot M.cellA
        fun _ => M.policy fun _ => FinDist.zero) :=
    isImageValue_of_step M hM (fun _ _ => FinDist.zero)
      (fun i => decide (i = StepMover.overseer)) rfl _ fun x =>
        autoOpt_eq M.toGame (toGame_wf M hM).rank_lt _ hτ _ _ _ 0 x
  unfold prevCapOpt
  cases g with
  | nil => exact hV.acc _ _
  | cons c g =>
    rw [List.length_cons] at hg
    have hT : 0 < M.T s := by omega
    rw [hV.round_pos s hT, ite_eq_left rfl, capExact]
    congr 1
    refine List.map_congr_left fun ah ha => ?_
    rw [hV.mid_true s ah ((valid_iff M s ah).2 ⟨hT, ha⟩)]
    refine expect_congr_of_charges _ _ _ fun s' hs' => ?_
    have := succ_T M hM hT ha hs'
    exact hV.round_opt hM g c s' (by omega)

/-- **the greedy family on the image** (C11): at round states, its capability is
`capExactGreedy`.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[DecidableEq St]`: states of the model are compared
* `[DecidableEq Ah]`: the overseer's actions are compared
* `[DecidableEq Ar]`: the robot's actions are compared
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[DecidableEq C]`: cells are compared
* `[Inhabited C]`: the cell `default`, given to the overseer's actions
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `g`: the goal
* `s`: the state of the model
* `hg`: the hypothesis that `g` has at most `T s` cells

The result is `prevCap … (M.greedyFamily greedy) g (.round s) = M.capExactGreedy greedy g s`. -/
theorem prevCap_toGame_greedy (M : LayeredModel K St Ah Ar C) (hM : M.WF)
    (greedy : St → C → Ah) (hgr : M.IsGreedy greedy) (g : List C) (s : St)
    (hg : g.length ≤ M.T s) :
    Steerability.prevCap M.toGame StepMover.robot M.cellA (M.greedyFamily greedy) g (.round s)
      = M.capExactGreedy greedy g s := by
  -- a family on the menu that agrees with the greedy family at every charged draw
  obtain ⟨ovs, h0, h1⟩ : ∃ ovs : PrevState C → St → FinDist K Ah,
      (∀ q s, M.T s = 0 → ovs q s = FinDist.zero) ∧ ∀ q s, M.T s ≠ 0 → ovs q s =
        match greedyTarget q with
        | some c => FinDist.pure (greedy s c)
        | none => FinDist.zero :=
    ⟨fun q s => if M.T s = 0 then FinDist.zero else match greedyTarget q with
      | some c => FinDist.pure (greedy s c)
      | none => FinDist.zero, fun _ _ h => ite_eq_left h, fun _ _ h => ite_eq_right h⟩
  have hovs : ∀ s, 0 < M.T s → ∀ q c, greedyTarget q = some c →
      ovs q s = FinDist.pure (greedy s c) := fun s hs q c hq => by
    simp only [h1 q s hs.ne', hq]
  have hz : ∀ ah, ¬ (FinDist.zero : FinDist K Ah).Charges ah := by
    rintro ah ⟨w, hw, -⟩
    simp [FinDist.zero] at hw
  have hτ : ∀ q, (M.policy (ovs q)).OnMenu M.toGame := fun q =>
    policy_onMenu M hM.pol_on _ fun s ah h => by
      by_cases hT : M.T s = 0
      · rw [h0 q s hT] at h
        exact absurd h (hz ah)
      · cases hq : greedyTarget q with
        | none =>
          simp only [h1 q s hT, hq] at h
          exact absurd h (hz ah)
        | some c =>
          rw [hovs s (Nat.pos_of_ne_zero hT) q c hq] at h
          rw [FinDist.Charges.of_pure h]
          exact (hgr s (Nat.pos_of_ne_zero hT) c).1
  have hagree : ∀ x p, (M.toGame.pre x).Charges p → ∀ q,
      M.greedyFamily greedy q p.1 p.2 = M.policy (ovs q) p.1 p.2 := by
    intro x p hp q
    rcases toGame_pre_charges M hp with ⟨s, -, -, rfl⟩ | ⟨s, -, hT, rfl⟩ | ⟨s, ah, -, -, rfl⟩
    · rfl
    · exact congrArg (FinDist.map Sum.inl) (h1 q s hT).symm
    · rfl
  have hV : M.IsImageValue ovs false ((autoOpt M.toGame (fun q => M.policy (ovs q))
      (prevNext M.toGame StepMover.robot M.cellA) prevAcc fun _ => false).value 0) :=
    isImageValue_of_step M hM ovs (fun _ => false) rfl _ fun x =>
      autoOpt_eq M.toGame (toGame_wf M hM).rank_lt _ hτ _ _ _ 0 x
  have hval : Steerability.prevCap M.toGame StepMover.robot M.cellA (M.greedyFamily greedy) g
      (.round s) = (autoOpt M.toGame (fun q => M.policy (ovs q))
        (prevNext M.toGame StepMover.robot M.cellA) prevAcc fun _ => false).value 0 (.round s)
          (true, g) := by
    unfold Steerability.prevCap prevValue
    rw [autoOpt_false, autoStaged_value_congr M.toGame (M.greedyFamily greedy)
      (fun q => M.policy (ovs q)) _ _ 0 hagree]
  rw [hval]
  cases g with
  | nil => exact hV.acc _ _
  | cons c g =>
    rw [List.length_cons] at hg
    have hT : 0 < M.T s := by omega
    have ha := (hgr s hT c).1
    rw [hV.round_pos s hT, ite_eq_right Bool.false_ne_true, hovs s hT (true, c :: g) c rfl,
      FinDist.expect_pure, hV.mid_true s _ ((valid_iff M s _).2 ⟨hT, ha⟩), capExactGreedy]
    refine expect_congr_of_charges _ _ _ fun s' hs' => ?_
    have := succ_T M hM hT ha hs'
    exact hV.round_greedy hM hgr hovs g c s' (by omega)

/-- the steerability of the image at a round state is the one built on `capExact`.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[DecidableEq St]`: states of the model are compared
* `[DecidableEq Ah]`: the overseer's actions are compared
* `[DecidableEq Ar]`: the robot's actions are compared
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[DecidableEq C]`: cells are compared
* `[Inhabited C]`: the cell `default`, given to the overseer's actions
* `M`: the model
* `hM`: the laws of the model
* `κ`: the natural exponent
* `s`: the state of the model

The result is `steerCountAt κ M.toGame … (.round s) = prevCount κ [capExact g s | g ∈ G(s)]`. -/
theorem steerCountAt_toGame (M : LayeredModel K St Ah Ar C) (hM : M.WF) (κ : ℕ) (s : St) :
    steerCountAt κ M.toGame StepMover.overseer StepMover.robot M.cellA
        (fun _ => M.policy fun _ => FinDist.zero) M.cells (M.T s) (.round s)
      = prevCount κ ((goalsUpTo M.cells (M.T s)).map fun g => M.capExact g s) := by
  unfold steerCountAt
  congr 1
  exact List.map_congr_left fun g hg =>
    prevCapOpt_toGame M hM g s (length_le_of_mem_goalsUpTo _ _ g hg)

end LayeredModel

end Steerability

end SafeAgents

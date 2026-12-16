import Trial.Models.Humans
import Trial.Steer.Strategic

/-!
# Trial: steerability over trajectory prevention goals (plan task 2.2, part (B))

The specification is `notes/steerability.md`, Sections 1.2, 3 and 4; the source is the
steerability note (Heitzig 2026a), cited by section, equation and proposition.  Every quantity
here is a candidate (decision 16), not a definition of the library.  The file changes nothing in
the core and in the other trial files.

* **The automaton** (§3.2).  `autoStaged` (a generic `Staged` with values in `Q → K`) with
  `autoStaged_local`, `autoStaged_eq`, `autoStaged_unique`; `autoOpt` (by `withChoice` with the
  pointwise maximum `pmax`) with `autoOpt_local`, `autoOpt_eq`, `autoOpt_unique`;
  `autoStaged_le_autoOpt`; `autoAccepts` and `autoValue_eq_pathLaw` (the value is the mass of the
  accepted histories under `pathLawFrom`), all proved.  Choice 4 of the specification is kept:
  `Shape.autoCap` (`Trial/Power/Shape.lean`) reads only the landing states of waypoint moves,
  cannot lose the goal and takes a weight and a continuation, while prevention goals read the
  mover and the action of every move; `Trial.Power.Shape` is not imported.
* **Prevention goals on any form.**  `PrevState`, `prevAcc`, `prevNext`, `OneRobotMovePerEvent`,
  `prevCap`, `prevCapOpt` with `prevCap_eq`, `prevCapOpt_eq`, `prevCap_le_prevCapOpt` (proved);
  `prevFamily`, `prevCapRecord`; `goalsUpTo` with `goalsUpTo_length` (proved); `steerCountAt`,
  `steerAt`, `steerGivenAt`, `fleetSteerAt`; `Layered`.  Left `sorry`: `prevCapOpt_attained`.
* **The note's model as a type** (§3.4).  `LayeredModel` with `WF`, `succ`, `avoid`, `prevCap` (9),
  `IsGreedy`, `sig`, `sigTilde` (10), `capNote` (11), `capGreedy` (12), `capExact`,
  `capExactGreedy`, `SuccIndepRobot`, `RobotDeterministic`, `goalSum`, `prevKernel`, `prevRec`,
  `prevRecPair`, `worstPath`.  Proved: `prevKernel_rankDecreasing`, `prevRec_eq`, `prevRec_unique`,
  `prevKernelPair_rankDecreasing`, `prevRecPair_eq` (the pair over K × K is (R_e, R_0)),
  `worstPath_local`, `worstPath_eq`.  Left `sorry` (their proofs belong to task 4.5):
  `capExact_eq_capNote`, `capExactGreedy_eq_capGreedy`, `prevRec_zero_eq_card`, `prop3a`,
  `prop3b`, `prop3c_count`, `prop3d_count`, `prop3e`, `prop3c_real`, `prop3d_real`.
* **The image** (§3.1, reading (iii) of question C11).  `StepState`, `toGame` (the overseer first,
  then the robot as a waypoint move), `layer`, `cellA`, `policy`, `greedyFamily`.  Proved:
  `toGame_wf`, `toGame_layered`, `toGame_oneRobotMove`, `toGame_observes`, `policy_onMenu`,
  `worstPathStaged_local`, and `steerCountAt_toGame` from `prevCapOpt_toGame`.  Left `sorry`:
  `prevCapOpt_toGame`, `prevCap_toGame_greedy`, `worstPath_toGame`.
* **Example over ℚ** (`SequentialExample`, question E13), evaluated by the kernel: recursion (11)
  gives 1/4, the exact capability 1/2, and the optimum on the image, by the table evaluator
  `Staged.table_eq`, is 1/2 as well.

Helpers that the specification does not list: `pmax`, `foldl_pmax_apply`, `prevValue`,
`prevOptValue`, `goalsOfLength`, `capExactE`, `capExactGreedyE`, `worstStep`, `goalSumRpow`,
`prevKernelRpow`, `prevRecRpow` (real exponents for Prop. 3(c), (d)), `valid` (intermediate states
whose pending overseer action is on the menu), `toSig` (the signature of the image; the name `sig`
is σ), `greedyTarget`, `worstPathStaged`, and the auxiliary lemmas on expectations.
-/

namespace SafeAgents

namespace Steerability

open EventGameForm

variable {S : GameSig} {X K D Q C : Type}

/-! ### Auxiliary lemmas -/

section Aux

variable {α V : Type}

/-- auxiliary: the expectation under the law of one move, stage by stage.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states of the game form
* `K`: the scalars, the type of the weights and probabilities
* `D`: the laws of waiting times
* `V`: the values of the function whose expectation is taken
* `[Semiring K]`: the sums and products of the weights
* `[AddCommMonoid V]`: the sums of values
* `[Module K V]`: the products of weights and values
* `G`: the game form
* `σ`: the state policy that chooses the actions
* `x`: the state from which the move starts
* `F`: the function of moves whose expectation is taken

The result is the equation that the expectation of `F` under `G.moveLaw σ x` is the nested
expectation `E_{(e,y) ∼ pre x} E_{a ∼ σ e y} E_{x′ ∼ land e y a} F(x, e, y, a, x′)`. -/
theorem expect_moveLaw [Semiring K] [AddCommMonoid V] [Module K V] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (x : X) (F : Move S X → V) :
    (G.moveLaw σ x).expect F = (G.pre x).expect fun p => (σ p.1 p.2).expect fun a =>
      (G.land p.1 p.2 a).expect fun x' => F ⟨x, p.1, p.2, a, x'⟩ := by
  simp only [EventGameForm.moveLaw, FinDist.expect_bind, FinDist.expect_map]

/-- auxiliary: monotonicity of the expectation, read at the listed points of non-zero weight.

* `K`: the scalars, the type of the weights and probabilities
* `α`: the points of the weighted list
* `[Semiring K]`: the sums and products of the weights
* `[PartialOrder K]`: the order of the scalars
* `[IsOrderedRing K]`: the order of the scalars respects sums and products
* `d`: the weighted list
* `hd`: the hypothesis that the weights of `d` are non-negative
* `f`, `g`: the smaller and the larger function
* `h`: the hypothesis `f a ≤ g a` at every listed point `a` of non-zero weight

The result is `d.expect f ≤ d.expect g`. -/
theorem expect_le_of_charges [Semiring K] [PartialOrder K] [IsOrderedRing K] (d : FinDist K α)
    (hd : d.NonNeg) (f g : α → K) (h : ∀ p ∈ d.entries, p.2 ≠ 0 → f p.1 ≤ g p.1) :
    d.expect f ≤ d.expect g := by
  obtain ⟨l⟩ := d
  simp only [FinDist.expect]
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons]
    apply add_le_add
    · by_cases hp : p.2 = 0
      · simp [hp]
      · simp only [smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (h p (by simp) hp) (hd p (by simp))
    · exact ih (fun q hq => hd q (by simp [hq])) (fun q hq hq0 => h q (by simp [hq]) hq0)

/-- auxiliary: the expectation of a constant.

* `K`: the scalars, the type of the weights and probabilities
* `α`: the points of the weighted list
* `[Semiring K]`: the sums and products of the weights
* `d`: the weighted list
* `c`: the constant

The result is `E_d c = mass(d) · c`. -/
theorem expect_const' [Semiring K] (d : FinDist K α) (c : K) :
    (d.expect fun _ => c) = d.mass * c := by
  obtain ⟨l⟩ := d
  simp only [FinDist.expect, FinDist.mass, smul_eq_mul]
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]

/-- auxiliary: an expectation over the product semiring, component by component.

* `K`: the scalars, the type of the weights and probabilities
* `α`: the points of the weighted list
* `[Semiring K]`: the sums and products of the weights
* `d`: the weighted list with weights in `K × K`
* `F`: the function with values in `K × K`

The result is the equation `E_d F = (E_{d₁} F₁, E_{d₂} F₂)`, where `d₁`, `d₂` keep the first and
the second component of the weights. -/
theorem expect_prod [Semiring K] (d : FinDist (K × K) α) (F : α → K × K) :
    d.expect F = ((d.mapK Prod.fst).expect fun a => (F a).1,
      (d.mapK Prod.snd).expect fun a => (F a).2) := by
  obtain ⟨l⟩ := d
  simp only [FinDist.expect, FinDist.mapK, List.map_map]
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply] at ih ⊢
    rw [ih]
    ext <;> simp [smul_eq_mul]

/-- auxiliary: the mass of an event is the expectation of its indicator.

* `K`: the scalars, the type of the weights and probabilities
* `α`: the points of the weighted list
* `[Semiring K]`: the sums and products of the weights
* `d`: the weighted list
* `p`: the event, as a Boolean test

The result is `mass(d restricted to p) = E_d 1_p`. -/
theorem mass_filter_eq_expect [Semiring K] (d : FinDist K α) (p : α → Bool) :
    (d.filter p).mass = d.expect fun a => if p a then 1 else 0 := by
  obtain ⟨l⟩ := d
  simp only [FinDist.mass, FinDist.filter, FinDist.expect]
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a.1 <;> simp [h, ih]

/-- auxiliary: every value of the menu is at most the fold of `max`.

* `K`: the scalars, the type of the weights and probabilities
* `α`: the members of the list
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `f`: the value of each member
* `l`: the list
* `i`: the start value of the fold

The leading ∀ binds `l` and `i`.  The result is that `i` and every `f b` with `b ∈ l` are at most
`l.foldl (fun acc b => max acc (f b)) i`. -/
theorem le_foldl_max [LinearOrder K] (f : α → K) :
    ∀ (l : List α) (i : K), i ≤ l.foldl (fun acc b => max acc (f b)) i ∧
      ∀ b ∈ l, f b ≤ l.foldl (fun acc b => max acc (f b)) i
  | [], i => ⟨le_rfl, by simp⟩
  | b :: l, i => by
      obtain ⟨h1, h2⟩ := le_foldl_max f l (max i (f b))
      refine ⟨(le_max_left _ _).trans h1, ?_⟩
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact (le_max_right _ _).trans h1
      · exact h2 c hc

end Aux

/-! ### The capability of a goal read off the moves by an automaton -/

section Auto

variable [Semiring K]

/-- **Candidate (decision 16).**  The capability of a goal that a deterministic automaton reads
off the moves (L6), with values in `Q → K`: at an accepting automaton state the value is 1;
otherwise the act stage takes the expectation under the policy `τ q` of the current automaton
state, and the land stage passes on the value of the landing state at the next automaton state
`next q m`, which reads the whole move `m`, or 0 if the goal is lost (`none`).  No weight of a
move is read, and a goal not attained at a terminal state has the value 0 (choices 4 and 6).

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states of the game form
* `K`: the scalars, the type of the weights and probabilities
* `D`: the laws of waiting times
* `Q`: the automaton states
* `[Semiring K]`: the sums and products of the weights
* `G`: the game form whose moves the automaton reads
* `τ`: the state policy used at each automaton state
* `next`: the transition of the automaton, `next q m`, with `none` when the goal is lost
* `acc`: the accepting automaton states

The value at `(x, q)` is `v(x, q) = 1` if `acc q`, else
`E_{m ∼ moveLaw (τ q) x} [next q m = some q′] · v(m.dst, q′)`.  The result is the `Staged G` with
values in `Q → K` at all three stages. -/
def autoStaged (G : EventGameForm S X K D) (τ : Q → StatePolicy S X K)
    (next : Q → Move S X → Option Q) (acc : Q → Bool) : Staged G (Q → K) (Q → K) (Q → K) where
  draw x qd q := if acc q then 1 else (G.pre x).expect fun p => qd p.1 p.2 q
  act _ e y qa q := (τ q e y).expect fun a => qa a q
  land x e y a v q := (G.land e y a).expect fun x' => (next q ⟨x, e, y, a, x'⟩).elim 0 (v x')

/-- locality (L12), given that every policy of the family charges menu actions only.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states of the game form
* `K`: the scalars, the type of the weights and probabilities
* `D`: the laws of waiting times
* `Q`: the automaton states
* `[Semiring K]`: the sums and products of the weights
* `G`: the game form
* `τ`: the family of state policies
* `hτ`: the hypothesis that every policy `τ q` charges menu actions only
* `next`: the transition of the automaton
* `acc`: the accepting automaton states

The result is `(autoStaged G τ next acc).Local`. -/
theorem autoStaged_local (G : EventGameForm S X K D) (τ : Q → StatePolicy S X K)
    (hτ : ∀ q, (τ q).OnMenu G) (next : Q → Move S X → Option Q) (acc : Q → Bool) :
    (autoStaged G τ next acc).Local where
  draw x qd qd' h := by
    funext q
    simp only [autoStaged]
    rw [FinDist.expect_congr (G.pre x) (fun p => qd p.1 p.2 q) (fun p => qd' p.1 p.2 q)
      fun p hp hw => by rw [h p.1 ⟨p.2, hp, hw⟩]]
  act x e y qa qa' h := by
    funext q
    simp only [autoStaged]
    exact FinDist.expect_congr _ _ _ fun p hp hw => by rw [h p.1 (hτ q e _ p.1 ⟨p.2, hp, hw⟩)]
  land x e y a v v' h := by
    funext q
    simp only [autoStaged]
    exact FinDist.expect_congr _ _ _ fun p hp hw => by rw [h p.1 ⟨p.2, hp, hw⟩]

/-- the defining equation, by the law of one move.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states of the game form
* `K`: the scalars, the type of the weights and probabilities
* `D`: the laws of waiting times
* `Q`: the automaton states
* `[Semiring K]`: the sums and products of the weights
* `G`: the game form
* `hG`: the rank law of `G`
* `τ`: the family of state policies
* `hτ`: the hypothesis that every policy `τ q` charges menu actions only
* `next`: the transition of the automaton
* `acc`: the accepting automaton states
* `bot`: the starting values of the recursion (irrelevant under the rank law)
* `x`: the state
* `q`: the automaton state

The result is the displayed equation for the value at `(x, q)`. -/
theorem autoStaged_eq (G : EventGameForm S X K D) (hG : G.RankLaw) (τ : Q → StatePolicy S X K)
    (hτ : ∀ q, (τ q).OnMenu G) (next : Q → Move S X → Option Q) (acc : Q → Bool)
    (bot : X → Q → K) (x : X) (q : Q) :
    (autoStaged G τ next acc).value bot x q
      = if acc q then 1
        else (G.moveLaw (τ q) x).expect fun m =>
          (next q m).elim 0 ((autoStaged G τ next acc).value bot m.dst) := by
  rw [Staged.value_eq hG (autoStaged_local G τ hτ next acc) bot x, expect_moveLaw]
  rfl

/-- uniqueness.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states of the game form
* `K`: the scalars, the type of the weights and probabilities
* `D`: the laws of waiting times
* `Q`: the automaton states
* `[Semiring K]`: the sums and products of the weights
* `G`: the game form
* `hG`: the rank law of `G`
* `τ`: the family of state policies
* `hτ`: the hypothesis that every policy `τ q` charges menu actions only
* `next`: the transition of the automaton
* `acc`: the accepting automaton states
* `bot`: the starting values of the recursion
* `v`: the candidate value function
* `hv`: the hypothesis that `v` satisfies the defining equation at every `(x, q)`

The result is `v = (autoStaged G τ next acc).value bot`. -/
theorem autoStaged_unique (G : EventGameForm S X K D) (hG : G.RankLaw)
    (τ : Q → StatePolicy S X K) (hτ : ∀ q, (τ q).OnMenu G) (next : Q → Move S X → Option Q)
    (acc : Q → Bool) (bot : X → Q → K) (v : X → Q → K)
    (hv : ∀ x q, v x q = if acc q then 1
        else (G.moveLaw (τ q) x).expect fun m => (next q m).elim 0 (v m.dst)) :
    v = (autoStaged G τ next acc).value bot :=
  Staged.value_unique hG (autoStaged_local G τ hτ next acc) bot v fun x => by
    funext q
    rw [hv x q, expect_moveLaw]
    rfl

/-- running the automaton from `q` along a history: it reaches an accepting state before it loses
the goal (the histories it accepts are cylinder sets, glossary).

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states of the game form
* `Q`: the automaton states
* `next`: the transition of the automaton
* `acc`: the accepting automaton states

The automaton state and the history are the unnamed arguments, matched by patterns.  The result
is `true` iff the run from the automaton state reaches an accepting state before `next` gives
`none`. -/
def autoAccepts (next : Q → Move S X → Option Q) (acc : Q → Bool) : Q → List (Move S X) → Bool
  | q, [] => acc q
  | q, m :: h => acc q || (next q m).elim false fun q' => autoAccepts next acc q' h

end Auto

section AutoOpt

variable [Semiring K] [LinearOrder K]

/-- the pointwise maximum on `Q → K`.

* `K`: the scalars, the type of the weights and probabilities
* `Q`: the automaton states
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `f`, `g`: the two functions

The result is the function `q ↦ max (f q) (g q)`.
The unnamed third argument is the point `q` at which the maximum is taken. -/
def pmax (f g : Q → K) : Q → K := fun q => max (f q) (g q)

/-- **Candidate (decision 16).**  The optimal capability: the act stage of the movers in `who`
replaced by the pointwise maximum over the menu (`Staged.withChoice`); the value of an optimiser
who observes the state (D11).

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states of the game form
* `K`: the scalars, the type of the weights and probabilities
* `D`: the laws of waiting times
* `Q`: the automaton states
* `[Semiring K]`: the sums and products of the weights
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `G`: the game form
* `τ`: the family of state policies, used at the movers not in `who`
* `next`: the transition of the automaton
* `acc`: the accepting automaton states
* `who`: the movers whose act stage is the maximum over the menu

The result is `(autoStaged G τ next acc).withChoice who pmax`, a `Staged G` with values in
`Q → K`. -/
def autoOpt (G : EventGameForm S X K D) (τ : Q → StatePolicy S X K)
    (next : Q → Move S X → Option Q) (acc : Q → Bool) (who : S.M → Bool) :
    Staged G (Q → K) (Q → K) (Q → K) :=
  (autoStaged G τ next acc).withChoice who pmax

/-- locality, by `withChoice_local`.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states of the game form
* `K`: the scalars, the type of the weights and probabilities
* `D`: the laws of waiting times
* `Q`: the automaton states
* `[Semiring K]`: the sums and products of the weights
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `G`: the game form
* `τ`: the family of state policies
* `hτ`: the hypothesis that every policy `τ q` charges menu actions only
* `next`: the transition of the automaton
* `acc`: the accepting automaton states
* `who`: the optimising movers

The result is `(autoOpt G τ next acc who).Local`. -/
theorem autoOpt_local (G : EventGameForm S X K D) (τ : Q → StatePolicy S X K)
    (hτ : ∀ q, (τ q).OnMenu G) (next : Q → Move S X → Option Q) (acc : Q → Bool)
    (who : S.M → Bool) : (autoOpt G τ next acc who).Local :=
  Staged.withChoice_local (autoStaged_local G τ hτ next acc) who pmax

/-- the defining equation (from `Staged.value_eq`).

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states of the game form
* `K`: the scalars, the type of the weights and probabilities
* `D`: the laws of waiting times
* `Q`: the automaton states
* `[Semiring K]`: the sums and products of the weights
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `G`: the game form
* `hG`: the rank law of `G`
* `τ`: the family of state policies
* `hτ`: the hypothesis that every policy `τ q` charges menu actions only
* `next`: the transition of the automaton
* `acc`: the accepting automaton states
* `who`: the optimising movers
* `bot`: the starting values of the recursion
* `x`: the state

The result is the equation `value bot x = step x (value bot)`. -/
theorem autoOpt_eq (G : EventGameForm S X K D) (hG : G.RankLaw) (τ : Q → StatePolicy S X K)
    (hτ : ∀ q, (τ q).OnMenu G) (next : Q → Move S X → Option Q) (acc : Q → Bool)
    (who : S.M → Bool) (bot : X → Q → K) (x : X) :
    (autoOpt G τ next acc who).value bot x
      = (autoOpt G τ next acc who).step x ((autoOpt G τ next acc who).value bot) :=
  Staged.value_eq hG (autoOpt_local G τ hτ next acc who) bot x

/-- uniqueness.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states of the game form
* `K`: the scalars, the type of the weights and probabilities
* `D`: the laws of waiting times
* `Q`: the automaton states
* `[Semiring K]`: the sums and products of the weights
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `G`: the game form
* `hG`: the rank law of `G`
* `τ`: the family of state policies
* `hτ`: the hypothesis that every policy `τ q` charges menu actions only
* `next`: the transition of the automaton
* `acc`: the accepting automaton states
* `who`: the optimising movers
* `bot`: the starting values of the recursion
* `v`: the candidate value function
* `hv`: the hypothesis `v x = step x v` at every state `x`

The result is `v = (autoOpt G τ next acc who).value bot`. -/
theorem autoOpt_unique (G : EventGameForm S X K D) (hG : G.RankLaw) (τ : Q → StatePolicy S X K)
    (hτ : ∀ q, (τ q).OnMenu G) (next : Q → Move S X → Option Q) (acc : Q → Bool)
    (who : S.M → Bool) (bot : X → Q → K) (v : X → Q → K)
    (hv : ∀ x, v x = (autoOpt G τ next acc who).step x v) :
    v = (autoOpt G τ next acc who).value bot :=
  Staged.value_unique hG (autoOpt_local G τ hτ next acc who) bot v hv

omit [Semiring K] in
/-- the fold of `pmax` evaluated at `q` is the fold of `max` of the values at `q`.

* `K`: the scalars, the type of the weights and probabilities
* `Q`: the automaton states
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `α`: the members of the list
* `F`: the function of each member
* `q`: the automaton state at which the folds are read
* `l`: the list
* `i`: the start value

The leading ∀ binds `l` and `i`.  The result is the equation of the two folds at `q`. -/
theorem foldl_pmax_apply {α : Type} (F : α → Q → K) (q : Q) :
    ∀ (l : List α) (i : Q → K),
      l.foldl (fun acc b => pmax acc (F b)) i q = l.foldl (fun acc b => max acc (F b q)) (i q)
  | [], _ => rfl
  | b :: l, i => foldl_pmax_apply F q l (pmax i (F b))

end AutoOpt

/-- **The state-wise maximum is a ceiling** (D11): for a family of policies that are policies at
the draws of a well-formed form, the value under the family is at most the optimum.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states of the game form
* `K`: the scalars, the type of the weights and probabilities
* `D`: the laws of waiting times
* `Q`: the automaton states
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `G`: the game form
* `[WaitWF D]`: the laws of waiting times are well-formed
* `hG`: the well-formedness of `G`
* `τ`: the family of state policies
* `hτ`: the hypothesis that every `τ q` is a policy at the draws of `G`
* `next`: the transition of the automaton
* `acc`: the accepting automaton states
* `who`: the optimising movers
* `x`: the state
* `q`: the automaton state

The result is `autoStaged … value 0 x q ≤ autoOpt … value 0 x q`. -/
theorem autoStaged_le_autoOpt [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (G : EventGameForm S X K D) [WaitWF D] (hG : G.WF) (τ : Q → StatePolicy S X K)
    (hτ : ∀ q, (τ q).IsPolicyAtDraws G) (next : Q → Move S X → Option Q) (acc : Q → Bool)
    (who : S.M → Bool) (x : X) (q : Q) :
    (autoStaged G τ next acc).value 0 x q ≤ (autoOpt G τ next acc who).value 0 x q := by
  refine rankFix_rel (fun f g : Q → K => ∀ q, f q ≤ g q) G.rank (fun _ _ => le_rfl)
    (fun x v v' hvv => ?_) x q
  intro q
  simp only [Staged.step, autoOpt, Staged.withChoice, autoStaged]
  split_ifs with hq
  · exact le_rfl
  apply expect_le_of_charges _ (hG.pre_nonneg x)
  intro p hp hw
  have hch : (G.pre x).Charges p.1 := ⟨p.2, hp, hw⟩
  obtain ⟨hne, -⟩ := hG.menu_ok x p.1 hch
  -- the land values at menu actions are monotone in the values of the states
  have hland : ∀ a ∈ G.menuAt p.1.1 p.1.2,
      ((G.land p.1.1 p.1.2 a).expect fun x' => (next q ⟨x, p.1.1, p.1.2, a, x'⟩).elim 0 (v x'))
        ≤ (G.land p.1.1 p.1.2 a).expect fun x' =>
          (next q ⟨x, p.1.1, p.1.2, a, x'⟩).elim 0 (v' x') := by
    intro a ha
    apply expect_le_of_charges _ (hG.land_prob x p.1 hch a ha).1
    intro r _ _
    cases next q ⟨x, p.1.1, p.1.2, a, r.1⟩ with
    | none => exact le_rfl
    | some q' => exact hvv r.1 q'
  have hpol := (hτ q).prob x p.1 hch hne
  have hon := (hτ q).onMenu
  have hstep : ((τ q p.1.1 p.1.2).expect fun a => (G.land p.1.1 p.1.2 a).expect fun x' =>
        (next q ⟨x, p.1.1, p.1.2, a, x'⟩).elim 0 (v x'))
      ≤ (τ q p.1.1 p.1.2).expect fun a => (G.land p.1.1 p.1.2 a).expect fun x' =>
        (next q ⟨x, p.1.1, p.1.2, a, x'⟩).elim 0 (v' x') :=
    expect_le_of_charges _ hpol.1 _ _ fun r hr hr0 => hland r.1 (hon _ _ r.1 ⟨r.2, hr, hr0⟩)
  split_ifs with hwho
  · revert hne hon hstep
    generalize hmenu : G.menuAt p.1.1 p.1.2 = menu
    intro hne hon hstep
    cases menu with
    | nil => exact absurd rfl hne
    | cons a l =>
      simp only
      rw [foldl_pmax_apply]
      refine hstep.trans ?_
      calc _ ≤ (τ q p.1.1 p.1.2).expect fun _ =>
              l.foldl (fun acc b => max acc ((G.land p.1.1 p.1.2 b).expect fun x' =>
                (next q ⟨x, p.1.1, p.1.2, b, x'⟩).elim 0 (v' x')))
                ((G.land p.1.1 p.1.2 a).expect fun x' =>
                  (next q ⟨x, p.1.1, p.1.2, a, x'⟩).elim 0 (v' x')) := by
            apply expect_le_of_charges _ hpol.1
            intro r hr hr0
            have hmem : r.1 ∈ a :: l := by
              have := hon _ _ r.1 ⟨r.2, hr, hr0⟩
              rwa [hmenu] at this
            obtain ⟨-, h2⟩ := le_foldl_max (fun b => (G.land p.1.1 p.1.2 b).expect fun x' =>
              (next q ⟨x, p.1.1, p.1.2, b, x'⟩).elim 0 (v' x')) l
              ((G.land p.1.1 p.1.2 a).expect fun x' =>
                (next q ⟨x, p.1.1, p.1.2, a, x'⟩).elim 0 (v' x'))
            rcases List.mem_cons.1 hmem with h | h
            · rw [h]
              exact (le_foldl_max _ l _).1
            · exact h2 r.1 h
        _ = _ := by rw [expect_const', hpol.2, one_mul]
  · exact hstep

/-! ### Trajectory prevention goals on any event game form -/

/-- the automaton states of trajectory prevention goals: a flag "the robot's moves of the current
event are not counted", and the cells still to be avoided.

* `C`: the cells

The result is the type `Bool × List C`: the flag and the cells still to be avoided. -/
abbrev PrevState (C : Type) : Type := Bool × List C

/-- accepting: no cell remains.

* `C`: the cells into which the actions are partitioned
* `q`: the automaton state

The result is `true` iff no cell remains, `q.2 = []`. -/
def prevAcc (q : PrevState C) : Bool := q.2.isEmpty

/-- **the transition of trajectory prevention goals** (§4; D18): a counted move of the robot `r`
(flag clear) with an action in the next cell loses the goal, one outside it removes that cell; a
move of the robot while the flag is set changes nothing; a waypoint move clears the flag.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states of the game form
* `K`: the scalars, the type of the weights and probabilities
* `D`: the laws of waiting times
* `C`: the cells into which the actions are partitioned
* `[DecidableEq C]`: cells are compared
* `G`: the game form, which gives the waypoint flags
* `r`: the robot
* `cellOf`: the cell of each action
* `q`: the automaton state before the move
* `m`: the move

The result is the automaton state after `m`, or `none` if `m` loses the goal. -/
def prevNext [DecidableEq C] (G : EventGameForm S X K D) (r : S.M) (cellOf : S.A → C)
    (q : PrevState C) (m : Move S X) : Option (PrevState C) :=
  if S.owner m.e = r ∧ q.1 = false then
    match q.2 with
    | [] => some (if G.wp m.e m.y then false else q.1, [])
    | c :: cs => if cellOf m.a = c then none else some (if G.wp m.e m.y then false else q.1, cs)
  else some (if G.wp m.e m.y then false else q.1, q.2)

/-- every event of the histories from `x₀` contains exactly one move of the robot `r` (an event
is a run of moves that ends with a waypoint move and starts at `x₀` or after a waypoint move).

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states of the game form
* `K`: the scalars, the type of the weights and probabilities
* `D`: the laws of waiting times
* `[Zero K]`: the zero weight
* `G`: the game form
* `r`: the robot
* `x₀`: the start state of the histories

The result is the proposition that every event of a history from `x₀` has exactly one move whose
owner is `r`. -/
def OneRobotMovePerEvent [Zero K] (G : EventGameForm S X K D) (r : S.M) (x₀ : X) : Prop :=
  ∀ (h₁ ev : List (Move S X)) (m : Move S X), G.IsHistory x₀ (h₁ ++ ev ++ [m]) →
    (∀ l ∈ h₁.getLast?, G.wp l.e l.y = true) → (∀ m' ∈ ev, G.wp m'.e m'.y = false) →
    G.wp m.e m.y = true → (ev ++ [m]).countP (fun m' => decide (S.owner m'.e = r)) = 1

section Prev

variable [DecidableEq C]

/-- the automaton value of trajectory prevention goals under a family of policies.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states of the game form
* `K`: the scalars, the type of the weights and probabilities
* `D`: the laws of waiting times
* `C`: the cells into which the actions are partitioned
* `[DecidableEq C]`: cells are compared
* `[Semiring K]`: the sums and products of the weights
* `G`: the game form
* `r`: the robot
* `cellOf`: the cell of each action
* `τ`: the family of state policies, one per automaton state

The result is the value function `X → PrevState C → K` of `autoStaged` with `prevNext` and
`prevAcc`.
The two unnamed arguments of the result are the state `x` and the automaton state `q`. -/
def prevValue [Semiring K] (G : EventGameForm S X K D) (r : S.M) (cellOf : S.A → C)
    (τ : PrevState C → StatePolicy S X K) : X → PrevState C → K :=
  (autoStaged G τ (prevNext G r cellOf) prevAcc).value 0

/-- **Candidate (decision 16).**  C^g(x) under a given family of policies (linear per goal,
decision 6): the automaton value at `(true, g)`.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states of the game form
* `K`: the scalars, the type of the weights and probabilities
* `D`: the laws of waiting times
* `C`: the cells into which the actions are partitioned
* `[DecidableEq C]`: cells are compared
* `[Semiring K]`: the sums and products of the weights
* `G`: the game form
* `r`: the robot
* `cellOf`: the cell of each action
* `τ`: the family of state policies
* `g`: the goal, the list of cells to be avoided in turn
* `x`: the state

The result is `prevValue G r cellOf τ x (true, g)`, an element of `K`. -/
def prevCap [Semiring K] (G : EventGameForm S X K D) (r : S.M) (cellOf : S.A → C)
    (τ : PrevState C → StatePolicy S X K) (g : List C) (x : X) : K :=
  prevValue G r cellOf τ x (true, g)

/-- the automaton value of the optimum over the overseer `h`'s actions.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states of the game form
* `K`: the scalars, the type of the weights and probabilities
* `D`: the laws of waiting times
* `C`: the cells into which the actions are partitioned
* `[DecidableEq C]`: cells are compared
* `[Semiring K]`: the sums and products of the weights
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `G`: the game form
* `h`: the overseer, whose actions are optimised
* `r`: the robot
* `cellOf`: the cell of each action
* `τ`: the family of state policies of the other movers

The result is the value function of `autoOpt` with `who = (· = h)`.
The two unnamed arguments of the result are the state `x` and the automaton state `q`. -/
def prevOptValue [Semiring K] [LinearOrder K] (G : EventGameForm S X K D) (h r : S.M)
    (cellOf : S.A → C) (τ : PrevState C → StatePolicy S X K) : X → PrevState C → K :=
  (autoOpt G τ (prevNext G r cellOf) prevAcc fun i => decide (i = h)).value 0

/-- **Candidate (decision 16).**  The optimal C^g(x) (11): the maximum over the overseer `h`'s
actions at every move of `h`, at `(true, g)`; q(x, c) is the goal `[c]`.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states of the game form
* `K`: the scalars, the type of the weights and probabilities
* `D`: the laws of waiting times
* `C`: the cells into which the actions are partitioned
* `[DecidableEq C]`: cells are compared
* `[Semiring K]`: the sums and products of the weights
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `G`: the game form
* `h`: the overseer
* `r`: the robot
* `cellOf`: the cell of each action
* `τ`: the family of state policies of the other movers
* `g`: the goal
* `x`: the state

The result is `prevOptValue G h r cellOf τ x (true, g)`, an element of `K`. -/
def prevCapOpt [Semiring K] [LinearOrder K] (G : EventGameForm S X K D) (h r : S.M)
    (cellOf : S.A → C) (τ : PrevState C → StatePolicy S X K) (g : List C) (x : X) : K :=
  prevOptValue G h r cellOf τ x (true, g)

/-- the defining equation of `prevCap` (from `Staged.value_eq`).

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states of the game form
* `K`: the scalars, the type of the weights and probabilities
* `D`: the laws of waiting times
* `C`: the cells into which the actions are partitioned
* `[DecidableEq C]`: cells are compared
* `[Semiring K]`: the sums and products of the weights
* `G`: the game form
* `hG`: the rank law of `G`
* `r`: the robot
* `cellOf`: the cell of each action
* `τ`: the family of state policies
* `hτ`: the hypothesis that every `τ q` charges menu actions only
* `g`: the goal
* `x`: the state

The result is the displayed one-move equation for `prevCap`. -/
theorem prevCap_eq [Semiring K] (G : EventGameForm S X K D) (hG : G.RankLaw) (r : S.M)
    (cellOf : S.A → C) (τ : PrevState C → StatePolicy S X K) (hτ : ∀ q, (τ q).OnMenu G)
    (g : List C) (x : X) :
    prevCap G r cellOf τ g x
      = if g.isEmpty then 1
        else (G.moveLaw (τ (true, g)) x).expect fun m =>
          (prevNext G r cellOf (true, g) m).elim 0 (prevValue G r cellOf τ m.dst) :=
  autoStaged_eq G hG τ hτ _ _ 0 x (true, g)

/-- the defining equation of `prevCapOpt` (from `Staged.value_eq`).

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states of the game form
* `K`: the scalars, the type of the weights and probabilities
* `D`: the laws of waiting times
* `C`: the cells into which the actions are partitioned
* `[DecidableEq C]`: cells are compared
* `[Semiring K]`: the sums and products of the weights
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `G`: the game form
* `hG`: the rank law of `G`
* `h`: the overseer
* `r`: the robot
* `cellOf`: the cell of each action
* `τ`: the family of state policies
* `hτ`: the hypothesis that every `τ q` charges menu actions only
* `g`: the goal
* `x`: the state

The result is the equation of `prevCapOpt` with one step of `autoOpt`. -/
theorem prevCapOpt_eq [Semiring K] [LinearOrder K] (G : EventGameForm S X K D) (hG : G.RankLaw)
    (h r : S.M) (cellOf : S.A → C) (τ : PrevState C → StatePolicy S X K)
    (hτ : ∀ q, (τ q).OnMenu G) (g : List C) (x : X) :
    prevCapOpt G h r cellOf τ g x
      = (autoOpt G τ (prevNext G r cellOf) prevAcc fun i => decide (i = h)).step x
          (prevOptValue G h r cellOf τ) (true, g) := by
  unfold prevCapOpt prevOptValue
  rw [autoOpt_eq G hG τ hτ _ _ _ 0 x]

/-- **the state-wise maximum is a ceiling** (D11): for every family that is a policy at the draws.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states of the game form
* `K`: the scalars, the type of the weights and probabilities
* `D`: the laws of waiting times
* `C`: the cells into which the actions are partitioned
* `[DecidableEq C]`: cells are compared
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[WaitWF D]`: the laws of waiting times are well-formed
* `G`: the game form
* `hG`: the well-formedness of `G`
* `h`: the overseer
* `r`: the robot
* `cellOf`: the cell of each action
* `τ`: the family of state policies
* `hτ`: the hypothesis that every `τ q` is a policy at the draws of `G`
* `g`: the goal
* `x`: the state

The result is `prevCap G r cellOf τ g x ≤ prevCapOpt G h r cellOf τ g x`. -/
theorem prevCap_le_prevCapOpt [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    (G : EventGameForm S X K D) (hG : G.WF) (h r : S.M) (cellOf : S.A → C)
    (τ : PrevState C → StatePolicy S X K) (hτ : ∀ q, (τ q).IsPolicyAtDraws G) (g : List C)
    (x : X) : prevCap G r cellOf τ g x ≤ prevCapOpt G h r cellOf τ g x :=
  autoStaged_le_autoOpt G hG τ hτ _ _ _ x (true, g)

/-- **D11, attainment.**  If the information map of `h` is injective on the pre-event states of
its moves, a family of state policies of `h` that read its information attains the optimum.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states of the game form
* `K`: the scalars, the type of the weights and probabilities
* `D`: the laws of waiting times
* `C`: the cells into which the actions are partitioned
* `[DecidableEq C]`: cells are compared
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[WaitWF D]`: the laws of waiting times are well-formed
* `G`: the game form
* `hG`: the well-formedness of `G`
* `h`: the overseer
* `r`: the robot
* `cellOf`: the cell of each action
* `τ`: the family of state policies
* `hτ`: the hypothesis that every `τ q` is a policy at the draws of `G`
* `hinj`: the hypothesis that the information of `h` determines its pre-event state at its moves
* `g`: the goal
* `x`: the state

The result is a family `τ'` of policies at the draws that read the information of `h`, agree with
`τ` off `h`, and attain `prevCapOpt`.  Stated, not proved: `sorry`. -/
theorem prevCapOpt_attained [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    (G : EventGameForm S X K D) (hG : G.WF) (h r : S.M) (cellOf : S.A → C)
    (τ : PrevState C → StatePolicy S X K) (hτ : ∀ q, (τ q).IsPolicyAtDraws G)
    (hinj : ∀ x x' p p', (G.pre x).Charges p → (G.pre x').Charges p' → S.owner p.1 = h →
      S.owner p'.1 = h → G.info h p.2 = G.info h p'.2 → p.2 = p'.2)
    (g : List C) (x : X) :
    ∃ τ' : PrevState C → StatePolicy S X K, (∀ q, (τ' q).IsPolicyAtDraws G) ∧
      (∀ q, (τ' q).ReadsInfo G fun i => decide (i = h)) ∧
      (∀ q e, S.owner e ≠ h → τ' q e = τ q e) ∧
      prevCap G r cellOf τ' g x = prevCapOpt G h r cellOf τ g x := by
  sorry

/-- the goal family of trajectory prevention goals (model design §5.1; decision 6): the carrier
is the lists of listed cells, the meaning is the list itself, the aim is the goal itself.

* `C`: the cells into which the actions are partitioned
* `cells`: the listed cells

The result is the `GoalFamily` with labels, aims and meanings `List C`. -/
def prevFamily (cells : List C) : GoalFamily (List C) (List C) (List C) where
  carrier g := ∀ c ∈ g, c ∈ cells
  meaning g := g
  aims g := [g]

/-- **Candidate (decision 16), the plan's default (Section 5.7).**  `prevCap` under the constant
family `H.aimed G π h g`, the believed behaviour of the record for the goal `g`.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states of the game form
* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `[DecidableEq C]`: cells are compared
* `[Semiring K]`: the sums and products of the weights
* `F`: the type of the goal families of the record
* `H`: the modeller's record of the other players
* `G`: the game form (with the default laws of waiting times)
* `π`: the profile of the modeller's own movers (and of chance and the ambiguity agent)
* `h`: the human (the overseer) whose aim `g` is conditioned on
* `r`: the robot
* `cellOf`: the cell of each action
* `g`: the goal
* `x`: the state

The result is `prevCap G r cellOf (fun _ => H.aimed G π h g) g x`, an element of `K`. -/
def prevCapRecord [Semiring K] {F : Type} (H : HumanModel S F (List C) X K)
    (G : EventGameForm S X K) (π : Profile S K) (h r : S.M) (cellOf : S.A → C) (g : List C)
    (x : X) : K :=
  prevCap G r cellOf (fun _ => H.aimed G π h g) g x

end Prev

/-! ### The goal set and the steerability at a state -/

/-- all lists of `k` cells.

* `C`: the cells into which the actions are partitioned
* `cells`: the cells

The length `k` is the unnamed argument, matched by patterns.  The result is the list of the
`|cells|^k` lists of `k` cells. -/
def goalsOfLength (cells : List C) : ℕ → List (List C)
  | 0 => [[]]
  | k + 1 => cells.flatMap fun c => (goalsOfLength cells k).map (c :: ·)

/-- G(s) at the horizon `n`: all lists of cells of length at most `n`.

* `C`: the cells into which the actions are partitioned
* `cells`: the cells
* `n`: the horizon

The result is the list of all lists of cells of length at most `n`. -/
def goalsUpTo (cells : List C) (n : ℕ) : List (List C) :=
  (List.range (n + 1)).flatMap (goalsOfLength cells)

/-- the number of lists of `k` cells.

* `C`: the cells into which the actions are partitioned
* `cells`: the cells
* `k`: the length

The leading ∀ binds `k`.  The result is `(goalsOfLength cells k).length = |cells|^k`. -/
theorem goalsOfLength_length (cells : List C) :
    ∀ k, (goalsOfLength cells k).length = cells.length ^ k
  | 0 => rfl
  | k + 1 => by
      simp only [goalsOfLength, List.length_flatMap, List.length_map, goalsOfLength_length cells k,
        List.map_const', List.sum_replicate, smul_eq_mul, pow_succ, mul_comm]

/-- |G(s)| = Σ_{k ≤ n} |cells|^k.

* `C`: the cells into which the actions are partitioned
* `cells`: the cells
* `n`: the horizon

The result is the displayed sum. -/
theorem goalsUpTo_length (cells : List C) (n : ℕ) :
    (goalsUpTo cells n).length = ((List.range (n + 1)).map fun k => cells.length ^ k).sum := by
  simp only [goalsUpTo, List.length_flatMap, goalsOfLength_length]

/-- a member of `goalsOfLength cells k` has length `k`.

* `C`: the cells into which the actions are partitioned
* `cells`: the cells
* `k`: the length
* `g`: the list

The leading ∀ binds `k` and `g`; the membership `g ∈ goalsOfLength cells k` is the unnamed
hypothesis.  The result is `g.length = k`. -/
theorem length_of_mem_goalsOfLength (cells : List C) :
    ∀ k g, g ∈ goalsOfLength cells k → g.length = k
  | 0, g, h => by simp [goalsOfLength] at h; simp [h]
  | k + 1, g, h => by
      simp only [goalsOfLength, List.mem_flatMap, List.mem_map] at h
      obtain ⟨c, -, g', hg', rfl⟩ := h
      simp [length_of_mem_goalsOfLength cells k g' hg']

/-- a member of `goalsUpTo cells n` has length at most `n`.

* `C`: the cells into which the actions are partitioned
* `cells`: the cells
* `n`: the horizon
* `g`: the list
* `h`: the hypothesis `g ∈ goalsUpTo cells n`

The result is `g.length ≤ n`. -/
theorem length_le_of_mem_goalsUpTo (cells : List C) (n : ℕ) (g : List C)
    (h : g ∈ goalsUpTo cells n) : g.length ≤ n := by
  simp only [goalsUpTo, List.mem_flatMap, List.mem_range] at h
  obtain ⟨k, hk, hg⟩ := h
  rw [length_of_mem_goalsOfLength cells k g hg]
  omega

section SteerAt

variable [DecidableEq C]

/-- **Candidate (decision 16).**  2^(−S_r(x)/ζ′) at count level for ζ′ = 1/κ: `prevCount κ` of
the optimal capabilities of the goals of length at most `n`.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states of the game form
* `K`: the scalars, the type of the weights and probabilities
* `D`: the laws of waiting times
* `C`: the cells into which the actions are partitioned
* `[DecidableEq C]`: cells are compared
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `κ`: the natural exponent, `κ = 1/ζ′`
* `G`: the game form
* `h`: the overseer
* `r`: the robot
* `cellOf`: the cell of each action
* `τ`: the family of state policies of the other movers
* `cells`: the cells
* `n`: the horizon
* `x`: the state

The result is `prevCount κ [prevCapOpt … g x | g ∈ goalsUpTo cells n]`, an element of `K`. -/
def steerCountAt [Field K] [LinearOrder K] [IsStrictOrderedRing K] (κ : ℕ)
    (G : EventGameForm S X K D) (h r : S.M) (cellOf : S.A → C)
    (τ : PrevState C → StatePolicy S X K) (cells : List C) (n : ℕ) (x : X) : K :=
  prevCount κ ((goalsUpTo cells n).map fun g => prevCapOpt G h r cellOf τ g x)

/-- **Candidate (decision 16).**  S_r(x) over ℝ at the horizon `n` (under `Layered G L` with one
robot move per event, n = L(x) − 1 at states where an event starts).

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states of the game form
* `D`: the laws of waiting times
* `C`: the cells into which the actions are partitioned
* `[DecidableEq C]`: cells are compared
* `ζ'`: the parameter ζ′ of the functional
* `G`: the game form over ℝ
* `h`: the overseer
* `r`: the robot
* `cellOf`: the cell of each action
* `τ`: the family of state policies of the other movers
* `cells`: the cells
* `n`: the horizon
* `x`: the state

The result is `steer ζ' [prevCapOpt … g x | g ∈ goalsUpTo cells n]`, a real number. -/
noncomputable def steerAt (ζ' : ℝ) (G : EventGameForm S X ℝ D) (h r : S.M) (cellOf : S.A → C)
    (τ : PrevState C → StatePolicy S X ℝ) (cells : List C) (n : ℕ) (x : X) : ℝ :=
  steer ζ' ((goalsUpTo cells n).map fun g => prevCapOpt G h r cellOf τ g x)

/-- **Candidate (decision 16).**  The same for a given family (Ŝ_r(x) for the greedy family).

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states of the game form
* `D`: the laws of waiting times
* `C`: the cells into which the actions are partitioned
* `[DecidableEq C]`: cells are compared
* `ζ'`: the parameter ζ′ of the functional
* `G`: the game form over ℝ
* `r`: the robot
* `cellOf`: the cell of each action
* `τ`: the given family of state policies
* `cells`: the cells
* `n`: the horizon
* `x`: the state

The result is `steer ζ' [prevCap … g x | g ∈ goalsUpTo cells n]`, a real number. -/
noncomputable def steerGivenAt (ζ' : ℝ) (G : EventGameForm S X ℝ D) (r : S.M)
    (cellOf : S.A → C) (τ : PrevState C → StatePolicy S X ℝ) (cells : List C) (n : ℕ)
    (x : X) : ℝ :=
  steer ζ' ((goalsUpTo cells n).map fun g => prevCap G r cellOf τ g x)

/-- **Candidate (decision 16).**  F (5) of the values S_r(x) of several robots, each given by its
mover, its partition and its cells, each computed with the same policies of the others.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states of the game form
* `D`: the laws of waiting times
* `C`: the cells into which the actions are partitioned
* `[DecidableEq C]`: cells are compared
* `ξ'`: the parameter ξ′ of the aggregate `fleet`
* `ζ'`: the parameter ζ′ of each robot's functional
* `G`: the game form over ℝ
* `h`: the overseer
* `τ`: the family of state policies of the other movers
* `robots`: the robots, each a triple of its mover, its cell map and its cells
* `n`: the horizon
* `x`: the state

The result is `fleet ξ' [steerAt ζ' G h r … n x | r ∈ robots]`, a real number. -/
noncomputable def fleetSteerAt (ξ' ζ' : ℝ) (G : EventGameForm S X ℝ D) (h : S.M)
    (τ : PrevState C → StatePolicy S X ℝ) (robots : List (S.M × (S.A → C) × List C)) (n : ℕ)
    (x : X) : ℝ :=
  fleet ξ' (robots.map fun r => steerAt ζ' G h r.1 r.2.1 τ r.2.2 n x)

end SteerAt

/-- **Layering** (question C13, default (a)): the layer function falls by one on every waypoint
move, is kept by every other move, and a state is terminal iff its layer is 0.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states of the game form
* `K`: the scalars, the type of the weights and probabilities
* `D`: the laws of waiting times
* `[Zero K]`: the zero weight
* `G`: the game form
* `L`: the layer function

The result is the proposition `L x′ + [wp] = L x` on every move and `terminal x ↔ L x = 0`. -/
def Layered [Zero K] (G : EventGameForm S X K D) (L : X → ℕ) : Prop :=
  (∀ m, G.IsMove m → L m.dst + (if G.wp m.e m.y then 1 else 0) = L m.src) ∧
    ∀ x, G.isTerminal x = true ↔ L x = 0

/-! ### The note's sequential model as a type (§4) -/

/-- **the note's sequential model** (§4; D18): the number `T s` of remaining steps, the overseer's
menus, the robot's action set, its policy (also where `T s = 0`), the joint kernel
P(s′ | s, a_h, a_r), and the partition `cellOf` of the robot's actions with the list of cells.

* `K`: the scalars, the type of the probabilities
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `C`: the cells of the robot's actions

The result is the type of such models. -/
structure LayeredModel (K St Ah Ar C : Type) where
  /-- the number of remaining steps -/
  T : St → ℕ
  /-- the overseer's menus -/
  menuH : St → List Ah
  /-- the robot's action set -/
  robotActs : List Ar
  /-- the robot's policy -/
  pol : St → FinDist K Ar
  /-- the joint kernel -/
  joint : St → Ah → Ar → FinDist K St
  /-- the cell of each action of the robot -/
  cellOf : Ar → C
  /-- the cells -/
  cells : List C

namespace LayeredModel

variable {St Ah Ar : Type}

/-- the laws of the model.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Semiring K]`: the sums and products of the weights
* `[PartialOrder K]`: the order of the scalars
* `M`: the model

The result is the proposition that all eight laws hold. -/
structure WF [Semiring K] [PartialOrder K] (M : LayeredModel K St Ah Ar C) : Prop where
  /-- the overseer's menu is not empty where a step is left -/
  menu_ne : ∀ s, 0 < M.T s → M.menuH s ≠ []
  /-- the overseer's menus have no duplicates -/
  menu_nodup : ∀ s, (M.menuH s).Nodup
  /-- the robot's action set is not empty -/
  acts_ne : M.robotActs ≠ []
  /-- the robot's action set has no duplicates -/
  acts_nodup : M.robotActs.Nodup
  /-- the robot's policy is a probability law at every state -/
  pol_prob : ∀ s, (M.pol s).IsProb
  /-- the robot's policy charges listed actions only -/
  pol_on : ∀ s a, (M.pol s).Charges a → a ∈ M.robotActs
  /-- the joint kernel is a probability law where a step is left and the overseer's action is
  on the menu -/
  joint_prob : ∀ s, 0 < M.T s → ∀ ah ∈ M.menuH s, ∀ ar, (M.joint s ah ar).IsProb
  /-- every successor that the joint kernel charges has one step fewer -/
  joint_T : ∀ s, 0 < M.T s → ∀ ah ∈ M.menuH s, ∀ ar s', (M.joint s ah ar).Charges s' →
    M.T s' + 1 = M.T s
  /-- the cells have no duplicates -/
  cells_nodup : M.cells.Nodup

section Recursions

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq C]

/-- P(s′ | s, a_h): the joint kernel with the robot's action integrated out.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `M`: the model
* `s`: the state
* `ah`: the overseer's action

The result is the law `Σ_{a_r} π_r(s)(a_r) · P(· | s, a_h, a_r)` on `St`. -/
def succ (M : LayeredModel K St Ah Ar C) (s : St) (ah : Ah) : FinDist K St :=
  (M.pol s).bind fun ar => M.joint s ah ar

/-- 1 − π_r(s)(c): the probability that the robot's action at s lies outside the cell c.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `s`: the state
* `c`: the cell

The result is `1 − π_r(s)(c)`, an element of `K`. -/
def avoid (M : LayeredModel K St Ah Ar C) (s : St) (c : C) : K :=
  1 - ((M.pol s).filter fun ar => decide (M.cellOf ar = c)).mass

/-- **Candidate (decision 16).**  q(s, c) (9): the maximum over the overseer's menu of
Σ_{s′} P(s′ | s, a_h)·avoid(s′, c).

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `s`: the state
* `c`: the cell

The result is `q(s, c)`, an element of `K` (0 for an empty menu). -/
def prevCap (M : LayeredModel K St Ah Ar C) (s : St) (c : C) : K :=
  maxD 0 ((M.menuH s).map fun ah => (M.succ s ah).expect fun s' => M.avoid s' c)

/-- the greedy action, given as data, lies in the menu and attains q(s, c) (questions C12, D11).

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `greedy`: the overseer's chosen action at each state for each cell

The result is the proposition that `greedy s c` is on the menu and attains `q(s, c)` wherever a
step is left. -/
def IsGreedy (M : LayeredModel K St Ah Ar C) (greedy : St → C → Ah) : Prop :=
  ∀ s, 0 < M.T s → ∀ c, greedy s c ∈ M.menuH s ∧
    (M.succ s (greedy s c)).expect (fun s' => M.avoid s' c) = M.prevCap s c

/-- σ(s, c) (10): the law of the successor under the greedy action.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `M`: the model
* `greedy`: the greedy actions
* `s`: the state
* `c`: the cell

The result is the law `σ(s, c) = succ s (greedy s c)` on `St`. -/
def sig (M : LayeredModel K St Ah Ar C) (greedy : St → C → Ah) (s : St) (c : C) : FinDist K St :=
  M.succ s (greedy s c)

/-- σ̃(s, c) (10): σ(s, c) conditional on the robot avoiding c (divides by q(s, c); q > 0 is a
hypothesis of the statements, decision 7).

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `greedy`: the greedy actions
* `s`: the state
* `c`: the cell

The result is the weighted list `σ̃(s, c)(s′) = σ(s, c)(s′) · avoid(s′, c) / q(s, c)` on `St`. -/
def sigTilde (M : LayeredModel K St Ah Ar C) (greedy : St → C → Ah) (s : St) (c : C) :
    FinDist K St :=
  (M.sig greedy s c).reweight fun s' => M.avoid s' c / M.prevCap s c

/-- **Candidate (decision 16).**  C^g(s) by the note's recursion (11).

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[DecidableEq C]`: cells are compared
* `M`: the model

The goal and the state are the unnamed arguments, matched by patterns.  The result is
`C^[](s) = 1` and `C^{c::g}(s) = max_{a_h} Σ_{s′} P(s′ | s, a_h) avoid(s′, c) C^g(s′)`. -/
def capNote (M : LayeredModel K St Ah Ar C) : List C → St → K
  | [], _ => 1
  | c :: g, s => maxD 0 ((M.menuH s).map fun ah =>
      (M.succ s ah).expect fun s' => M.avoid s' c * capNote M g s')

/-- **Candidate (decision 16).**  Ĉ^g(s) by the note's recursion (12).

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `greedy`: the greedy actions

The goal and the state are the unnamed arguments, matched by patterns.  The result is
`Ĉ^[](s) = 1` and `Ĉ^{c::g}(s) = q(s, c) · E_{s′ ∼ σ̃(s, c)} Ĉ^g(s′)`. -/
def capGreedy (M : LayeredModel K St Ah Ar C) (greedy : St → C → Ah) : List C → St → K
  | [], _ => 1
  | c :: g, s => M.prevCap s c * (M.sigTilde greedy s c).expect fun s' => capGreedy M greedy g s'

/-- E^g(s): the probability of the goal event counted from the robot's action at s itself, for
the optimal overseer of the simultaneous step (reading (iii)).

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[DecidableEq C]`: cells are compared
* `M`: the model

The goal and the state are the unnamed arguments, matched by patterns.  The result is `E^g(s)`,
an element of `K`. -/
def capExactE (M : LayeredModel K St Ah Ar C) : List C → St → K
  | [], _ => 1
  | [c], s => M.avoid s c
  | c :: d :: g, s => maxD 0 ((M.menuH s).map fun ah =>
      ((M.pol s).filter fun ar => !decide (M.cellOf ar = c)).expect fun ar =>
        (M.joint s ah ar).expect fun s'' => capExactE M (d :: g) s'')

/-- **Candidate (decision 16).**  The probability of the goal event in the note's simultaneous
step (reading (iii), question C11), for the optimal overseer.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[DecidableEq C]`: cells are compared
* `M`: the model

The goal and the state are the unnamed arguments, matched by patterns.  The result is `1` for the
empty goal, else `max_{a_h} E_{s′ ∼ succ s a_h} E^g(s′)`. -/
def capExact (M : LayeredModel K St Ah Ar C) : List C → St → K
  | [], _ => 1
  | c :: g, s => maxD 0 ((M.menuH s).map fun ah =>
      (M.succ s ah).expect fun s' => M.capExactE (c :: g) s')

/-- E^g(s) for the greedy overseer, which plays the greedy action for the next cell that its
current action can still influence.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `greedy`: the greedy actions

The goal and the state are the unnamed arguments, matched by patterns.  The result is `E^g(s)`
for the greedy overseer, an element of `K`. -/
def capExactGreedyE (M : LayeredModel K St Ah Ar C) (greedy : St → C → Ah) : List C → St → K
  | [], _ => 1
  | [c], s => M.avoid s c
  | c :: d :: g, s => ((M.pol s).filter fun ar => !decide (M.cellOf ar = c)).expect fun ar =>
      (M.joint s (greedy s d) ar).expect fun s'' => capExactGreedyE M greedy (d :: g) s''

/-- **Candidate (decision 16).**  The probability of the goal event for the greedy overseer.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `greedy`: the greedy actions

The goal and the state are the unnamed arguments, matched by patterns.  The result is `1` for the
empty goal, else `E_{s′ ∼ σ(s, c)} E^g(s′)` for the greedy overseer. -/
def capExactGreedy (M : LayeredModel K St Ah Ar C) (greedy : St → C → Ah) : List C → St → K
  | [], _ => 1
  | c :: g, s => (M.succ s (greedy s c)).expect fun s' => M.capExactGreedyE greedy (c :: g) s'

/-- the successor does not depend on the robot's current action (as denotations).

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `M`: the model

The result is the proposition that `P(· | s, a_h, a_r)` does not depend on `a_r` where a step is
left and `a_h` is on the menu. -/
def SuccIndepRobot (M : LayeredModel K St Ah Ar C) : Prop :=
  ∀ s, 0 < M.T s → ∀ ah ∈ M.menuH s, ∀ ar ar',
    (M.joint s ah ar).toFinsupp = (M.joint s ah ar').toFinsupp

/-- the robot's policy is a point mass at every state (reading (i)).

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `M`: the model

The result is the proposition that `π_r(s)` is a point mass at every state `s`. -/
def RobotDeterministic (M : LayeredModel K St Ah Ar C) : Prop :=
  ∀ s, ∃ a, (M.pol s).toFinsupp = (FinDist.pure a : FinDist K Ar).toFinsupp

/-- **C11.**  Under either hypothesis the exact capability satisfies (11).

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `h`: the hypothesis `SuccIndepRobot` or `RobotDeterministic`
* `g`: the goal
* `s`: the state
* `hg`: the hypothesis that `g` has at most `T s` cells

The result is `M.capExact g s = M.capNote g s`.  Stated, not proved: `sorry`. -/
theorem capExact_eq_capNote (M : LayeredModel K St Ah Ar C) (hM : M.WF)
    (h : M.SuccIndepRobot ∨ M.RobotDeterministic) (g : List C) (s : St)
    (hg : g.length ≤ M.T s) : M.capExact g s = M.capNote g s := by
  sorry

/-- **C11.**  Under either hypothesis the exact capability of the greedy overseer satisfies (12).

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `hq`: the hypothesis `q(s, c) > 0` wherever a step is left
* `h`: the hypothesis `SuccIndepRobot` or `RobotDeterministic`
* `g`: the goal
* `s`: the state
* `hg`: the hypothesis that `g` has at most `T s` cells

The result is `M.capExactGreedy greedy g s = M.capGreedy greedy g s`.  Stated, not proved:
`sorry`. -/
theorem capExactGreedy_eq_capGreedy (M : LayeredModel K St Ah Ar C) (hM : M.WF)
    (greedy : St → C → Ah) (hgr : M.IsGreedy greedy)
    (hq : ∀ s, 0 < M.T s → ∀ c, 0 < M.prevCap s c)
    (h : M.SuccIndepRobot ∨ M.RobotDeterministic) (g : List C) (s : St)
    (hg : g.length ≤ M.T s) : M.capExactGreedy greedy g s = M.capGreedy greedy g s := by
  sorry

/-- N_e(s) = Σ_{g ∈ G(s)} cap(g, s)^e for an integer e.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `M`: the model, which gives the cells and the horizon `T s`
* `cap`: the capability of each goal at each state
* `e`: the integer exponent
* `s`: the state

The result is `N_e(s) = Σ_{g ∈ G(s)} cap(g, s)^e`, an element of `K`. -/
def goalSum (M : LayeredModel K St Ah Ar C) (cap : List C → St → K) (e : ℤ) (s : St) : K :=
  ((goalsUpTo M.cells (M.T s)).map fun g => cap g s ^ e).sum

/-- the kernel of (13): Σ_c q(s, c)^e σ̃(s, c); no row where T(s) = 0.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `greedy`: the greedy actions
* `e`: the integer exponent

The result is the kernel `s ↦ Σ_c q(s, c)^e σ̃(s, c)`, zero where `T s = 0`. -/
def prevKernel (M : LayeredModel K St Ah Ar C) (greedy : St → C → Ah) (e : ℤ) :
    FinKernel K St St := fun s =>
  if M.T s = 0 then FinDist.zero
  else (FinDist.ofFn M.cells fun c => M.prevCap s c ^ e).bind (M.sigTilde greedy s)

/-- **Candidate (decision 16).**  R_e (13), by `linSolve` with the rank T.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `greedy`: the greedy actions
* `e`: the integer exponent

The result is the solution `R_e = 1 + K_e R_e` (`K_e` = `prevKernel`), a function `St → K`.
The unnamed argument of the result is the state `s`. -/
noncomputable def prevRec (M : LayeredModel K St Ah Ar C) (greedy : St → C → Ah) (e : ℤ) :
    St → K :=
  linSolve M.T (fun _ => 1) (M.prevKernel greedy e).toKern

/-- the kernel of (13) for the pair (R_e, R_0), over the product semiring K × K, with entries
(q^e σ̃, σ̃).

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `greedy`: the greedy actions
* `e`: the integer exponent

The result is the kernel over `K × K` with the weights `(q^e σ̃, σ̃)`. -/
def prevKernelPair (M : LayeredModel K St Ah Ar C) (greedy : St → C → Ah) (e : ℤ) :
    FinKernel (K × K) St St := fun s =>
  if M.T s = 0 then FinDist.zero
  else (FinDist.ofFn M.cells fun c => (M.prevCap s c ^ e, (1 : K))).bind fun c =>
    (M.sigTilde greedy s c).mapK fun w => (w, w)

/-- **Candidate (decision 16).**  The pair (R_e, R_0) as one linear system over K × K.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `greedy`: the greedy actions
* `e`: the integer exponent

The result is the solution over `K × K` of the pair system, a function `St → K × K`.
The unnamed argument of the result is the state `s`. -/
noncomputable def prevRecPair (M : LayeredModel K St Ah Ar C) (greedy : St → C → Ah) (e : ℤ) :
    St → K × K :=
  linSolve M.T (fun _ => ((1 : K), (1 : K))) (M.prevKernelPair greedy e).toKern

omit [IsStrictOrderedRing K] in
/-- the kernel of (13) lowers T.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `e`: the integer exponent

The result is `RankDecreasingL M.T (M.prevKernel greedy e)`. -/
theorem prevKernel_rankDecreasing (M : LayeredModel K St Ah Ar C) (hM : M.WF)
    (greedy : St → C → Ah) (hgr : M.IsGreedy greedy) (e : ℤ) :
    RankDecreasingL M.T (M.prevKernel greedy e) := by
  intro s s' h
  unfold prevKernel at h
  split_ifs at h with hT
  · obtain ⟨w, hw, -⟩ := h
    simp [FinDist.zero] at hw
  · have hT' : 0 < M.T s := Nat.pos_of_ne_zero hT
    obtain ⟨c, -, hc⟩ := FinDist.Charges.of_bind h
    have h1 := FinDist.charges_reweight hc
    obtain ⟨ar, -, har⟩ := FinDist.Charges.of_bind h1
    have := hM.joint_T s hT' _ (hgr s hT' c).1 ar s' har
    omega

omit [IsStrictOrderedRing K] in
/-- the defining equation of R_e (13).

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `e`: the integer exponent
* `s`: the state

The result is `R_e(s) = 1 + E_{prevKernel s} R_e`. -/
theorem prevRec_eq (M : LayeredModel K St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) (e : ℤ) (s : St) :
    M.prevRec greedy e s = 1 + (M.prevKernel greedy e s).expect (M.prevRec greedy e) := by
  rw [prevRec, linSolve_eq (prevKernel_rankDecreasing M hM greedy hgr e).toKern]
  simp only [FinKernel.toKern, FinDist.expect_toFinsupp]

omit [IsStrictOrderedRing K] in
/-- uniqueness of R_e.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `e`: the integer exponent
* `v`: the candidate solution
* `hv`: the hypothesis that `v` satisfies the defining equation at every state

The result is `v = M.prevRec greedy e`. -/
theorem prevRec_unique (M : LayeredModel K St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) (e : ℤ) (v : St → K)
    (hv : ∀ s, v s = 1 + (M.prevKernel greedy e s).expect v) : v = M.prevRec greedy e :=
  linSolve_unique (prevKernel_rankDecreasing M hM greedy hgr e).toKern _ v fun s => by
    simp only [FinKernel.toKern, FinDist.expect_toFinsupp]
    exact hv s

omit [IsStrictOrderedRing K] in
/-- the kernel of the pair lowers T.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `e`: the integer exponent

The result is `RankDecreasingL M.T (M.prevKernelPair greedy e)`. -/
theorem prevKernelPair_rankDecreasing (M : LayeredModel K St Ah Ar C) (hM : M.WF)
    (greedy : St → C → Ah) (hgr : M.IsGreedy greedy) (e : ℤ) :
    RankDecreasingL M.T (M.prevKernelPair greedy e) := by
  intro s s' h
  unfold prevKernelPair at h
  split_ifs at h with hT
  · obtain ⟨w, hw, -⟩ := h
    simp [FinDist.zero] at hw
  · have hT' : 0 < M.T s := Nat.pos_of_ne_zero hT
    obtain ⟨c, -, hc⟩ := FinDist.Charges.of_bind h
    have hc' : (M.sigTilde greedy s c).Charges s' := by
      obtain ⟨w, hw, hne⟩ := hc
      obtain ⟨p, hp, hq⟩ := List.mem_map.1 hw
      simp only [Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      exact ⟨p.2, hp, fun h0 => hne (by rw [h0]; rfl)⟩
    have h1 := FinDist.charges_reweight hc'
    obtain ⟨ar, -, har⟩ := FinDist.Charges.of_bind h1
    have := hM.joint_T s hT' _ (hgr s hT' c).1 ar s' har
    omega

omit [IsStrictOrderedRing K] in
/-- **the pair is (R_e, R_0)**.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `e`: the integer exponent
* `s`: the state

The result is `M.prevRecPair greedy e s = (R_e(s), R_0(s))`. -/
theorem prevRecPair_eq (M : LayeredModel K St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) (e : ℤ) (s : St) :
    M.prevRecPair greedy e s = (M.prevRec greedy e s, M.prevRec greedy 0 s) := by
  have hfst : ∀ s, (M.prevKernelPair greedy e s).mapK Prod.fst = M.prevKernel greedy e s := by
    intro s
    unfold prevKernelPair prevKernel
    split_ifs
    · rfl
    · rw [show (Prod.fst : K × K → K) = ⇑(RingHom.fst K K) from rfl, FinDist.mapK_bind]
      ext1
      simp [FinDist.bind, FinDist.ofFn, FinDist.mapK, List.map_map, Function.comp_def]
  have hsnd : ∀ s, (M.prevKernelPair greedy e s).mapK Prod.snd = M.prevKernel greedy 0 s := by
    intro s
    unfold prevKernelPair prevKernel
    split_ifs
    · rfl
    · rw [show (Prod.snd : K × K → K) = ⇑(RingHom.snd K K) from rfl, FinDist.mapK_bind]
      ext1
      simp [FinDist.bind, FinDist.ofFn, FinDist.mapK, List.map_map, Function.comp_def]
  have h := linSolve_unique (prevKernelPair_rankDecreasing M hM greedy hgr e).toKern
    (fun _ => ((1 : K), (1 : K))) (fun s => (M.prevRec greedy e s, M.prevRec greedy 0 s))
    (fun s => by
      simp only [FinKernel.toKern, FinDist.expect_toFinsupp]
      rw [expect_prod, hfst, hsnd, prevRec_eq M hM greedy hgr e s,
        prevRec_eq M hM greedy hgr 0 s]
      rfl)
  exact (congrFun h s).symm

/-- **R_0(s) = |G(s)|** (plan Section 5.4, "to be proved"), under the laws of the type and q > 0.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `hq`: the hypothesis `q(s, c) > 0` for listed cells wherever a step is left
* `s`: the state

The result is `R_0(s) = |G(s)|`.  Stated, not proved: `sorry`. -/
theorem prevRec_zero_eq_card (M : LayeredModel K St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) (hq : ∀ s, 0 < M.T s → ∀ c ∈ M.cells, 0 < M.prevCap s c)
    (s : St) : M.prevRec greedy 0 s = (goalsUpTo M.cells (M.T s)).length := by
  sorry

/-- the one-step operator of M(s) (Prop. 3(e)).

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `greedy`: the greedy actions
* `s`: the state
* `v`: the values of the successors

The result is `1` where `T s = 0`, else `min_c q(s, c) · min{v s′ : σ̃(s, c)(s′) ≠ 0}`. -/
def worstStep (M : LayeredModel K St Ah Ar C) (greedy : St → C → Ah) (s : St) (v : St → K) : K :=
  if M.T s = 0 then 1
  else minD 1 (M.cells.map fun c => M.prevCap s c * minD 1 ((M.sigTilde greedy s c).support.map v))

/-- **Derived object (Prop. 3(e)).**  M(s) = 1 where T(s) = 0, otherwise
min_c q(s, c)·min{M(s′) : σ̃(s, c)(s′) > 0}, by the core's recursion on the rank T.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `greedy`: the greedy actions

The result is the function `M : St → K`, the fixed point of `worstStep` on the rank `T`.
The unnamed argument of the result is the state `s`. -/
def worstPath (M : LayeredModel K St Ah Ar C) (greedy : St → C → Ah) : St → K :=
  rankFix M.T (M.worstStep greedy) fun _ => 1

omit [IsStrictOrderedRing K] in
/-- locality of M(s): σ̃(s, c) charges only states of lower T.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy

The result is `RankLocal M.T (M.worstStep greedy)`. -/
theorem worstPath_local (M : LayeredModel K St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) : RankLocal M.T (M.worstStep greedy) := by
  intro s v v' hvv
  unfold worstStep
  split_ifs with hT
  · rfl
  have hT' : 0 < M.T s := Nat.pos_of_ne_zero hT
  congr 1
  apply List.map_congr_left
  intro c _
  congr 2
  apply List.map_congr_left
  intro s' hs'
  apply hvv
  have h1 := FinDist.charges_reweight ((FinDist.mem_support_iff _ _).1 hs')
  obtain ⟨ar, -, har⟩ := FinDist.Charges.of_bind h1
  have := hM.joint_T s hT' _ (hgr s hT' c).1 ar s' har
  omega

omit [IsStrictOrderedRing K] in
/-- the defining equation of M(s).

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `s`: the state

The result is `M(s) = worstStep s M`. -/
theorem worstPath_eq (M : LayeredModel K St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) (s : St) :
    M.worstPath greedy s = M.worstStep greedy s (M.worstPath greedy) :=
  rankFix_eq (worstPath_local M hM greedy hgr) _ s

/-! #### Proposition 3 -/

/-- **Prop. 3(a).**  Ĉ^g(s) ≤ C^g(s).

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `hq`: the hypothesis `q(s, c) > 0` for listed cells wherever a step is left
* `g`: the goal
* `hg`: the hypothesis that every cell of `g` is listed
* `s`: the state
* `hlen`: the hypothesis that `g` has at most `T s` cells

The result is `Ĉ^g(s) ≤ C^g(s)`.  Stated, not proved: `sorry`. -/
theorem prop3a (M : LayeredModel K St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) (hq : ∀ s, 0 < M.T s → ∀ c ∈ M.cells, 0 < M.prevCap s c)
    (g : List C) (hg : ∀ c ∈ g, c ∈ M.cells) (s : St) (hlen : g.length ≤ M.T s) :
    M.capGreedy greedy g s ≤ M.capNote g s := by
  sorry

/-- **Prop. 3(b).**  If e = 1, or if every σ̃(s, c) is a point mass, then R_e = N̂_e.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `hq`: the hypothesis `q(s, c) > 0` for listed cells wherever a step is left
* `e`: the integer exponent
* `h`: the hypothesis `e = 1` or that every `σ̃(s, c)` is a point mass
* `s`: the state

The result is `R_e(s) = N̂_e(s)`.  Stated, not proved: `sorry`. -/
theorem prop3b (M : LayeredModel K St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) (hq : ∀ s, 0 < M.T s → ∀ c ∈ M.cells, 0 < M.prevCap s c) (e : ℤ)
    (h : e = 1 ∨ ∀ s, 0 < M.T s → ∀ c ∈ M.cells,
      ∃ s', (M.sigTilde greedy s c).toFinsupp = (FinDist.pure s' : FinDist K St).toFinsupp)
    (s : St) : M.prevRec greedy e s = M.goalSum (M.capGreedy greedy) e s := by
  sorry

/-- **Prop. 3(c) at count level.**  N̂_e ≤ R_e for integers e ≥ 1 and e ≤ −1.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `hq`: the hypothesis `q(s, c) > 0` for listed cells wherever a step is left
* `e`: the integer exponent
* `he`: the hypothesis `1 ≤ e` or `e ≤ −1`
* `s`: the state

The result is `N̂_e(s) ≤ R_e(s)`.  Stated, not proved: `sorry`. -/
theorem prop3c_count (M : LayeredModel K St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) (hq : ∀ s, 0 < M.T s → ∀ c ∈ M.cells, 0 < M.prevCap s c) (e : ℤ)
    (he : 1 ≤ e ∨ e ≤ -1) (s : St) :
    M.goalSum (M.capGreedy greedy) e s ≤ M.prevRec greedy e s := by
  sorry

/-- **Prop. 3(d) at count level** (κ = 1/ζ′ natural): N_{−κ} ≤ N̂_{−κ} ≤ R_{−κ}, which is (14).

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `hq`: the hypothesis `q(s, c) > 0` for listed cells wherever a step is left
* `κ`: the natural number `1/ζ′`
* `hκ`: the hypothesis `1 ≤ κ`
* `s`: the state

The result is `N_{−κ}(s) ≤ N̂_{−κ}(s) ∧ N̂_{−κ}(s) ≤ R_{−κ}(s)`.  Stated, not proved: `sorry`. -/
theorem prop3d_count (M : LayeredModel K St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) (hq : ∀ s, 0 < M.T s → ∀ c ∈ M.cells, 0 < M.prevCap s c) (κ : ℕ)
    (hκ : 1 ≤ κ) (s : St) :
    M.goalSum M.capNote (-(κ : ℤ)) s ≤ M.goalSum (M.capGreedy greedy) (-(κ : ℤ)) s ∧
      M.goalSum (M.capGreedy greedy) (-(κ : ℤ)) s ≤ M.prevRec greedy (-(κ : ℤ)) s := by
  sorry

/-- **Prop. 3(e).**  M(s) ≤ min_{g ∈ G(s)} Ĉ^g(s) ≤ min_{g ∈ G(s)} C^g(s).

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `hq`: the hypothesis `q(s, c) > 0` for listed cells wherever a step is left
* `s`: the state

The result is the two displayed inequalities.  Stated, not proved: `sorry`. -/
theorem prop3e (M : LayeredModel K St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) (hq : ∀ s, 0 < M.T s → ∀ c ∈ M.cells, 0 < M.prevCap s c)
    (s : St) :
    M.worstPath greedy s ≤ minD 1 ((goalsUpTo M.cells (M.T s)).map fun g => M.capGreedy greedy g s)
      ∧ minD 1 ((goalsUpTo M.cells (M.T s)).map fun g => M.capGreedy greedy g s)
        ≤ minD 1 ((goalsUpTo M.cells (M.T s)).map fun g => M.capNote g s) := by
  sorry

end Recursions

/-! #### Proposition 3 over ℝ (real exponents) -/

section RealExponents

variable [DecidableEq C]

/-- N_e(s) for a real exponent (`rpow`).

* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `M`: the model over ℝ
* `cap`: the capability of each goal at each state
* `e`: the real exponent
* `s`: the state

The result is `Σ_{g ∈ G(s)} cap(g, s)^e`, a real number. -/
noncomputable def goalSumRpow (M : LayeredModel ℝ St Ah Ar C) (cap : List C → St → ℝ) (e : ℝ)
    (s : St) : ℝ :=
  ((goalsUpTo M.cells (M.T s)).map fun g => cap g s ^ e).sum

/-- the kernel of (13) for a real exponent.

* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[DecidableEq C]`: cells are compared
* `M`: the model over ℝ
* `greedy`: the greedy actions
* `e`: the real exponent

The result is the kernel `s ↦ Σ_c q(s, c)^e σ̃(s, c)`, zero where `T s = 0`. -/
noncomputable def prevKernelRpow (M : LayeredModel ℝ St Ah Ar C) (greedy : St → C → Ah)
    (e : ℝ) : FinKernel ℝ St St := fun s =>
  if M.T s = 0 then FinDist.zero
  else (FinDist.ofFn M.cells fun c => M.prevCap s c ^ e).bind (M.sigTilde greedy s)

/-- R_e (13) for a real exponent.

* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[DecidableEq C]`: cells are compared
* `M`: the model over ℝ
* `greedy`: the greedy actions
* `e`: the real exponent

The result is the solution `R_e = 1 + K_e R_e`, a function `St → ℝ`.
The unnamed argument of the result is the state `s`. -/
noncomputable def prevRecRpow (M : LayeredModel ℝ St Ah Ar C) (greedy : St → C → Ah) (e : ℝ) :
    St → ℝ :=
  linSolve M.T (fun _ => 1) (M.prevKernelRpow greedy e).toKern

/-- **Prop. 3(c) over ℝ.**  N̂_e ≤ R_e for e ≥ 1 and e < 0; R_e ≤ N̂_e for 0 < e ≤ 1.

* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[DecidableEq C]`: cells are compared
* `M`: the model over ℝ
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `hq`: the hypothesis `q(s, c) > 0` for listed cells wherever a step is left
* `e`: the real exponent
* `s`: the state

The result is the two displayed implications.  Stated, not proved: `sorry`. -/
theorem prop3c_real (M : LayeredModel ℝ St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) (hq : ∀ s, 0 < M.T s → ∀ c ∈ M.cells, 0 < M.prevCap s c) (e : ℝ)
    (s : St) :
    ((1 ≤ e ∨ e < 0) → M.goalSumRpow (M.capGreedy greedy) e s ≤ M.prevRecRpow greedy e s) ∧
      ((0 < e ∧ e ≤ 1) → M.prevRecRpow greedy e s ≤ M.goalSumRpow (M.capGreedy greedy) e s) := by
  sorry

/-- **Prop. 3(d) over ℝ** for every ζ′ ∈ (0, ∞):
−ζ′ log₂(1 + R_{−1/ζ′}(s) − |G(s)|) ≤ Ŝ_r(s) ≤ S_r(s) (14).

* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[DecidableEq C]`: cells are compared
* `M`: the model over ℝ
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `hq`: the hypothesis `q(s, c) > 0` for listed cells wherever a step is left
* `ζ'`: the parameter ζ′
* `hζ`: the hypothesis `0 < ζ'`
* `s`: the state

The result is the two displayed inequalities (14).  Stated, not proved: `sorry`. -/
theorem prop3d_real (M : LayeredModel ℝ St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) (hq : ∀ s, 0 < M.T s → ∀ c ∈ M.cells, 0 < M.prevCap s c)
    (ζ' : ℝ) (hζ : 0 < ζ') (s : St) :
    -ζ' * Real.logb 2 (1 + M.prevRecRpow greedy (-1 / ζ') s
        - (goalsUpTo M.cells (M.T s)).length)
      ≤ steer ζ' ((goalsUpTo M.cells (M.T s)).map fun g => M.capGreedy greedy g s) ∧
    steer ζ' ((goalsUpTo M.cells (M.T s)).map fun g => M.capGreedy greedy g s)
      ≤ steer ζ' ((goalsUpTo M.cells (M.T s)).map fun g => M.capNote g s) := by
  sorry

end RealExponents

/-! ### The image of the model as an event game form (Section 3.1 of the specification) -/

/-- the movers of the image (also its event types).
It has no parameters.  The result is the type with the two movers `overseer` and `robot`. -/
inductive StepMover : Type
  /-- the overseer -/
  | overseer
  /-- the robot -/
  | robot
  deriving DecidableEq

/-- the states of the image: round states, intermediate states after the overseer's sub-move,
and one terminal state.

* `St`: the states of the model
* `Ah`: the overseer's actions

The result is the type of the states of the image. -/
inductive StepState (St Ah : Type) : Type
  /-- the round state at the state `s` of the model

  * `s`: the state of the model -/
  | round (s : St)
  /-- the intermediate state after the overseer chose `ah` at `s`

  * `s`: the state of the model
  * `ah`: the overseer's action -/
  | mid (s : St) (ah : Ah)
  /-- the terminal state -/
  | done
  deriving DecidableEq

/-- the round state in which a state of the image lies (`none` at the terminal state).

* `St`: the states of the model
* `Ah`: the overseer's actions

The state of the image is the unnamed argument, matched by patterns.  The result is `some s` at
`.round s` and `.mid s ah`, `none` at `.done`. -/
def StepState.base {Ah : Type} : StepState St Ah → Option St
  | .round s => some s
  | .mid s _ => some s
  | .done => none

variable [DecidableEq St] [DecidableEq Ah] [DecidableEq Ar]

/-- the signature of the image: both movers are players and see the round state; the actions are
`Ah ⊕ Ar`.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[DecidableEq St]`: states of the model are compared
* `[DecidableEq Ah]`: the overseer's actions are compared
* `[DecidableEq Ar]`: the robot's actions are compared
* `M`: the model

The result is the `GameSig` with movers and event types `StepMover`, information states
`Option St` and actions `Ah ⊕ Ar`. -/
@[reducible] def toSig (M : LayeredModel K St Ah Ar C) : GameSig where
  M := StepMover
  E := StepMover
  B := Option St
  A := Ah ⊕ Ar
  kind := fun _ => Kind.player
  owner := id
  menu := fun
    | .overseer, some s => (M.menuH s).map Sum.inl
    | .robot, some _ => M.robotActs.map Sum.inr
    | _, none => []

/-- an intermediate state is valid if its round has a step left and its action is on the
overseer's menu; only valid intermediate states have a draw.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[DecidableEq Ah]`: the overseer's actions are compared
* `M`: the model
* `s`: the state of the model
* `ah`: the overseer's action

The result is `true` iff `0 < T s` and `ah ∈ menuH s`. -/
def valid (M : LayeredModel K St Ah Ar C) (s : St) (ah : Ah) : Bool :=
  decide (0 < M.T s) && decide (ah ∈ M.menuH s)

/-- **The image of the model** (Section 3.1 of the specification): at a round state with a step
left, the overseer's sub-move (not a waypoint) lands in the intermediate state; then the robot's
sub-move (a waypoint), which does not see the overseer's action, lands by the joint kernel; where
T(s) = 0 only the robot moves, landing in the terminal state.  The waypoint moves take the fixed
duration 1 and the overseer's sub-move no time, as in `Trial/Power/Round.lean`.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[DecidableEq St]`: states of the model are compared
* `[DecidableEq Ah]`: the overseer's actions are compared
* `[DecidableEq Ar]`: the robot's actions are compared
* `[Semiring K]`: the sums and products of the weights
* `M`: the model

The result is the `EventGameForm M.toSig (StepState St Ah) K`. -/
def toGame [Semiring K] (M : LayeredModel K St Ah Ar C) :
    EventGameForm M.toSig (StepState St Ah) K where
  info := fun _ y => y.base
  pre := fun
    | .round s => if M.T s = 0 then FinDist.pure (StepMover.robot, .round s)
        else FinDist.pure (StepMover.overseer, .round s)
    | .mid s ah => if M.valid s ah then FinDist.pure (StepMover.robot, .mid s ah) else FinDist.zero
    | .done => FinDist.zero
  land := fun e y a =>
    match e, y, a with
    | .overseer, .round s, .inl ah => FinDist.pure (.mid s ah)
    | .robot, .mid s ah, .inr ar => (M.joint s ah ar).map StepState.round
    | .robot, .round _, .inr _ => FinDist.pure .done
    | _, _, _ => FinDist.zero
  hold := fun m => if m.e = StepMover.robot then WaitLaw.fixed 1 else WaitLaw.none
  wp := fun e _ => decide (e = StepMover.robot)
  rank := fun
    | .round s => 2 * M.T s + 2
    | .mid s _ => 2 * M.T s + 1
    | .done => 0

/-- the layer function of the image: T + 1 on round and valid intermediate states.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[DecidableEq Ah]`: the overseer's actions are compared
* `M`: the model

The state of the image is the unnamed argument, matched by patterns.  The result is its layer, a
natural number. -/
def layer (M : LayeredModel K St Ah Ar C) : StepState St Ah → ℕ
  | .round s => M.T s + 1
  | .mid s ah => if M.valid s ah then M.T s + 1 else 0
  | .done => 0

/-- the cell of an action of the image (an overseer action is in the cell `default`, which is
never read).

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Inhabited C]`: the cell `default`, given to the overseer's actions
* `M`: the model

The result is the map `Ah ⊕ Ar → C`: `default` on the left, `cellOf` on the right.
The unnamed argument of the result is the action of the image. -/
def cellA [Inhabited C] (M : LayeredModel K St Ah Ar C) : Ah ⊕ Ar → C :=
  Sum.elim (fun _ => default) M.cellOf

/-- the state policy of the image in which the robot follows π_r and the overseer `ovs`; both read
their information (the round state).

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[DecidableEq St]`: states of the model are compared
* `[DecidableEq Ah]`: the overseer's actions are compared
* `[DecidableEq Ar]`: the robot's actions are compared
* `[Semiring K]`: the sums and products of the weights
* `M`: the model, whose policy `pol` is the robot's
* `ovs`: the overseer's policy at each state of the model

The result is a `StatePolicy` of the image. -/
def policy [Semiring K] (M : LayeredModel K St Ah Ar C) (ovs : St → FinDist K Ah) :
    StatePolicy M.toSig (StepState St Ah) K := fun e y =>
  match e, y.base with
  | .overseer, some s => (ovs s).map Sum.inl
  | .robot, some s => (M.pol s).map Sum.inr
  | _, none => FinDist.zero

/-- the cell that the greedy overseer's current action can still influence: the first cell at
the start of a goal, otherwise the cell after the one that the robot's current action meets.

* `C`: the cells into which the actions are partitioned

The automaton state is the unnamed argument, matched by patterns.  The result is `some c` for the
cell `c` that the greedy overseer aims at, or `none` when no cell remains. -/
def greedyTarget : PrevState C → Option C
  | (true, c :: _) => some c
  | (false, _ :: d :: _) => some d
  | (false, [c]) => some c
  | (_, []) => none

/-- the family of the greedy overseer on the image, indexed by the automaton state.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[DecidableEq St]`: states of the model are compared
* `[DecidableEq Ah]`: the overseer's actions are compared
* `[DecidableEq Ar]`: the robot's actions are compared
* `[Semiring K]`: the sums and products of the weights
* `M`: the model
* `greedy`: the greedy actions

The result is the family `q ↦ M.policy (s ↦ point mass at greedy s c)` for `c = greedyTarget q`
(zero when `none`).
The unnamed argument of the result is the automaton state `q`. -/
def greedyFamily [Semiring K] (M : LayeredModel K St Ah Ar C) (greedy : St → C → Ah) :
    PrevState C → StatePolicy M.toSig (StepState St Ah) K := fun q =>
  M.policy fun s => match greedyTarget q with
    | some c => FinDist.pure (greedy s c)
    | none => FinDist.zero

section Image

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- the draws of the image, by cases.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[DecidableEq St]`: states of the model are compared
* `[DecidableEq Ah]`: the overseer's actions are compared
* `[DecidableEq Ar]`: the robot's actions are compared
* `[Field K]`: the field operations of the scalars
* `M`: the model
* `x`: the state of the image
* `p`: the charged pair of event type and pre-event state
* `hp`: the hypothesis that `M.toGame.pre x` charges `p`

The result is the disjunction of the three cases displayed. -/
theorem toGame_pre_charges (M : LayeredModel K St Ah Ar C) {x : StepState St Ah}
    {p : M.toSig.E × StepState St Ah} (hp : (M.toGame.pre x).Charges p) :
    (∃ s, x = .round s ∧ M.T s = 0 ∧ p = (StepMover.robot, .round s)) ∨
      (∃ s, x = .round s ∧ M.T s ≠ 0 ∧ p = (StepMover.overseer, .round s)) ∨
      (∃ s ah, x = .mid s ah ∧ M.valid s ah = true ∧ p = (StepMover.robot, .mid s ah)) := by
  cases x with
  | round s =>
    by_cases hT : M.T s = 0
    · exact Or.inl ⟨s, rfl, hT, FinDist.Charges.of_pure (by simpa [toGame, hT] using hp)⟩
    · exact Or.inr (Or.inl ⟨s, rfl, hT, FinDist.Charges.of_pure (by simpa [toGame, hT] using hp)⟩)
  | mid s ah =>
    by_cases hv : M.valid s ah = true
    · exact Or.inr (Or.inr ⟨s, ah, rfl, hv,
        FinDist.Charges.of_pure (by simpa [toGame, hv] using hp)⟩)
    · exfalso
      obtain ⟨w, hw, -⟩ := hp
      simp [toGame, hv, FinDist.zero] at hw
  | done =>
    exfalso
    obtain ⟨w, hw, -⟩ := hp
    simp [toGame, FinDist.zero] at hw

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- every listed draw of the image has the weight 1.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[DecidableEq St]`: states of the model are compared
* `[DecidableEq Ah]`: the overseer's actions are compared
* `[DecidableEq Ar]`: the robot's actions are compared
* `[Field K]`: the field operations of the scalars
* `M`: the model
* `x`: the state of the image
* `p`: the listed entry
* `hp`: the hypothesis that `p` is listed in `M.toGame.pre x`

The result is `p.2 = 1`. -/
theorem toGame_pre_entries (M : LayeredModel K St Ah Ar C) (x : StepState St Ah)
    (p : (M.toSig.E × StepState St Ah) × K) (hp : p ∈ (M.toGame.pre x).entries) : p.2 = 1 := by
  cases x with
  | round s => by_cases hT : M.T s = 0 <;> simp [toGame, hT, FinDist.pure] at hp <;> simp [hp]
  | mid s ah =>
    by_cases hv : M.valid s ah = true <;> simp [toGame, hv, FinDist.pure, FinDist.zero] at hp
    simp [hp]
  | done => simp [toGame, FinDist.zero] at hp

omit [DecidableEq St] [DecidableEq Ar] [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
/-- `valid` as a proposition.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[DecidableEq Ah]`: the overseer's actions are compared
* `M`: the model
* `s`: the state of the model
* `ah`: the overseer's action

The result is `M.valid s ah = true ↔ 0 < M.T s ∧ ah ∈ M.menuH s`. -/
theorem valid_iff (M : LayeredModel K St Ah Ar C) (s : St) (ah : Ah) :
    M.valid s ah = true ↔ 0 < M.T s ∧ ah ∈ M.menuH s := by
  simp [valid]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- the moves of the image, by cases.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[DecidableEq St]`: states of the model are compared
* `[DecidableEq Ah]`: the overseer's actions are compared
* `[DecidableEq Ar]`: the robot's actions are compared
* `[Field K]`: the field operations of the scalars
* `M`: the model
* `m`: the move of the image
* `hm`: the hypothesis that `m` is a move of `M.toGame`

The result is the disjunction of the three cases displayed. -/
theorem toGame_isMove (M : LayeredModel K St Ah Ar C) (m : Move M.toSig (StepState St Ah))
    (hm : M.toGame.IsMove m) :
    (∃ s ah, m = ⟨.round s, StepMover.overseer, .round s, Sum.inl ah, .mid s ah⟩ ∧
        0 < M.T s ∧ ah ∈ M.menuH s) ∨
      (∃ s ar, m = ⟨.round s, StepMover.robot, .round s, Sum.inr ar, .done⟩ ∧ M.T s = 0 ∧
        ar ∈ M.robotActs) ∨
      (∃ s ah ar s', m = ⟨.mid s ah, StepMover.robot, .mid s ah, Sum.inr ar, .round s'⟩ ∧
        M.valid s ah = true ∧ ar ∈ M.robotActs ∧ (M.joint s ah ar).Charges s') := by
  obtain ⟨src, e, y, a, dst⟩ := m
  obtain ⟨hpre, hmenu, hland⟩ := hm
  rcases toGame_pre_charges M hpre with ⟨s, rfl, hT, hp⟩ | ⟨s, rfl, hT, hp⟩ |
      ⟨s, ah, rfl, hv, hp⟩
  · simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨ar, har, rfl⟩ := List.mem_map.1 (show a ∈ M.robotActs.map Sum.inr from hmenu)
    have hd : dst = .done := FinDist.Charges.of_pure
      (show (FinDist.pure StepState.done : FinDist K (StepState St Ah)).Charges dst from hland)
    subst hd
    exact Or.inr (Or.inl ⟨s, ar, rfl, hT, har⟩)
  · simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨ah, hah, rfl⟩ := List.mem_map.1 (show a ∈ (M.menuH s).map Sum.inl from hmenu)
    have hd : dst = .mid s ah := FinDist.Charges.of_pure
      (show (FinDist.pure (StepState.mid s ah) : FinDist K (StepState St Ah)).Charges dst
        from hland)
    subst hd
    exact Or.inl ⟨s, ah, rfl, Nat.pos_of_ne_zero hT, hah⟩
  · simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨ar, har, rfl⟩ := List.mem_map.1 (show a ∈ M.robotActs.map Sum.inr from hmenu)
    obtain ⟨s', hs', rfl⟩ := FinDist.charges_map_iff.1
      (show ((M.joint s ah ar).map StepState.round).Charges dst from hland)
    exact Or.inr (Or.inr ⟨s, ah, ar, s', rfl, hv, har, hs'⟩)

/-- **the image is well-formed**.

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
* `M`: the model
* `hM`: the laws of the model

The result is `M.toGame.WF`. -/
theorem toGame_wf (M : LayeredModel K St Ah Ar C) (hM : M.WF) : M.toGame.WF where
  pre_nonneg x p hp := by rw [toGame_pre_entries M x p hp]; exact zero_le_one
  pre_mass x := by
    cases x with
    | round s => right; by_cases hT : M.T s = 0 <;> simp [toGame, hT, FinDist.mass_pure]
    | mid s ah =>
      by_cases hv : M.valid s ah = true
      · right; simp [toGame, hv, FinDist.mass_pure]
      · left; simp [toGame, hv, EventGameForm.isTerminal, FinDist.zero]
    | done => left; simp [toGame, EventGameForm.isTerminal, FinDist.zero]
  menu_ok x p hp := by
    rcases toGame_pre_charges M hp with ⟨s, rfl, -, rfl⟩ | ⟨s, rfl, hT, rfl⟩ |
        ⟨s, ah, rfl, -, rfl⟩
    · exact ⟨show M.robotActs.map Sum.inr ≠ [] by simpa using hM.acts_ne,
        hM.acts_nodup.map Sum.inr_injective⟩
    · exact ⟨show (M.menuH s).map Sum.inl ≠ [] by simpa using hM.menu_ne s (Nat.pos_of_ne_zero hT),
        (hM.menu_nodup s).map Sum.inl_injective⟩
    · exact ⟨show M.robotActs.map Sum.inr ≠ [] by simpa using hM.acts_ne,
        hM.acts_nodup.map Sum.inr_injective⟩
  chance_forced _ _ _ hk := by cases hk
  land_prob x p hp a ha := by
    rcases toGame_pre_charges M hp with ⟨s, rfl, -, rfl⟩ | ⟨s, rfl, -, rfl⟩ |
        ⟨s, ah, rfl, hv, rfl⟩
    · obtain ⟨ar, -, rfl⟩ := List.mem_map.1 (show a ∈ M.robotActs.map Sum.inr from ha)
      exact FinDist.isProb_pure _
    · obtain ⟨ah, -, rfl⟩ := List.mem_map.1 (show a ∈ (M.menuH s).map Sum.inl from ha)
      exact FinDist.isProb_pure _
    · obtain ⟨ar, -, rfl⟩ := List.mem_map.1 (show a ∈ M.robotActs.map Sum.inr from ha)
      obtain ⟨hT, hah⟩ := (valid_iff M s ah).1 hv
      exact (hM.joint_prob s hT ah hah ar).map _
  rank_lt m hm := by
    rcases toGame_isMove M m hm with ⟨s, ah, rfl, -, -⟩ | ⟨s, ar, rfl, -, -⟩ |
        ⟨s, ah, ar, s', rfl, hv, -, hs'⟩
    · show 2 * M.T s + 1 < 2 * M.T s + 2
      omega
    · show 0 < 2 * M.T s + 2
      omega
    · obtain ⟨hT, hah⟩ := (valid_iff M s ah).1 hv
      have := hM.joint_T s hT ah hah ar s' hs'
      show 2 * M.T s' + 2 < 2 * M.T s + 1
      omega
  hold_wf m _ := by
    by_cases h : m.e = StepMover.robot
    · have : M.toGame.hold m = WaitLaw.fixed 1 := by simp [toGame, h]
      rw [this]
      exact WaitLaw.fixed_wf zero_le_one
    · have : M.toGame.hold m = WaitLaw.none := by simp [toGame, h]
      rw [this]
      exact WaitLaw.none_wf

omit [IsStrictOrderedRing K] in
/-- **the image is layered** with the layer function T + 1 (question C13).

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
* `M`: the model
* `hM`: the laws of the model

The result is `Layered M.toGame M.layer`. -/
theorem toGame_layered (M : LayeredModel K St Ah Ar C) (hM : M.WF) :
    Layered M.toGame M.layer := by
  refine ⟨fun m hm => ?_, fun x => ?_⟩
  · rcases toGame_isMove M m hm with ⟨s, ah, rfl, hT, hah⟩ | ⟨s, ar, rfl, hT, -⟩ |
        ⟨s, ah, ar, s', rfl, hv, -, hs'⟩
    · have hv : M.valid s ah = true := (valid_iff M s ah).2 ⟨hT, hah⟩
      simp [layer, toGame, hv]
    · simp [layer, toGame, hT]
    · obtain ⟨hT, hah⟩ := (valid_iff M s ah).1 hv
      have := hM.joint_T s hT ah hah ar s' hs'
      simp [layer, toGame, hv]
      omega
  · cases x with
    | round s =>
      by_cases hT : M.T s = 0 <;> simp [layer, toGame, hT, EventGameForm.isTerminal, FinDist.pure]
    | mid s ah =>
      by_cases hv : M.valid s ah = true <;>
        simp [layer, toGame, hv, EventGameForm.isTerminal, FinDist.pure, FinDist.zero]
    | done => simp [layer, toGame, EventGameForm.isTerminal, FinDist.zero]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **one robot move per event** in the image.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[DecidableEq St]`: states of the model are compared
* `[DecidableEq Ah]`: the overseer's actions are compared
* `[DecidableEq Ar]`: the robot's actions are compared
* `[Field K]`: the field operations of the scalars
* `M`: the model
* `x₀`: the start state of the histories

The result is `OneRobotMovePerEvent M.toGame StepMover.robot x₀`. -/
theorem toGame_oneRobotMove (M : LayeredModel K St Ah Ar C) (x₀ : StepState St Ah) :
    OneRobotMovePerEvent M.toGame StepMover.robot x₀ := by
  intro h₁ ev m _ _ hev hm
  have hm' : m.e = StepMover.robot := by simpa [toGame] using hm
  have hev' : ∀ m' ∈ ev, m'.e ≠ StepMover.robot := fun m' hm'' => by
    simpa [toGame] using hev m' hm''
  rw [List.countP_append, List.countP_eq_zero.2 fun m' hm'' => by simpa using hev' m' hm'']
  simp [hm']

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **the overseer's information determines its pre-event state** (the hypothesis of D11).

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[DecidableEq St]`: states of the model are compared
* `[DecidableEq Ah]`: the overseer's actions are compared
* `[DecidableEq Ar]`: the robot's actions are compared
* `[Field K]`: the field operations of the scalars
* `M`: the model
* `x`, `x'`: the two states
* `p`, `p'`: the charged pairs at `x` and `x'`

The leading ∀ binds `x`, `x'`, `p`, `p'`.  The result is that equal information of the overseer
at two charged overseer pairs gives equal pre-event states.
The five unnamed hypotheses are that `pre x` charges `p`, that `pre x'` charges `p'`, that both
event types are `StepMover.overseer`, and that the overseer's information at `p.2` and `p'.2` is
equal; the result is then `p.2 = p'.2`. -/
theorem toGame_observes (M : LayeredModel K St Ah Ar C) :
    ∀ x x' p p', (M.toGame.pre x).Charges p → (M.toGame.pre x').Charges p' →
      p.1 = StepMover.overseer → p'.1 = StepMover.overseer →
      M.toGame.info StepMover.overseer p.2 = M.toGame.info StepMover.overseer p'.2 →
      p.2 = p'.2 := by
  have aux : ∀ x (p : M.toSig.E × StepState St Ah), (M.toGame.pre x).Charges p →
      p.1 = StepMover.overseer → ∃ s, p.2 = .round s := by
    intro x p hp he
    rcases toGame_pre_charges M hp with ⟨s, -, -, rfl⟩ | ⟨s, -, -, rfl⟩ | ⟨s, ah, -, -, rfl⟩
    · cases he
    · exact ⟨s, rfl⟩
    · cases he
  intro x x' p p' hp hp' he he' hinfo
  obtain ⟨s, hs⟩ := aux x p hp he
  obtain ⟨s', hs'⟩ := aux x' p' hp' he'
  rw [hs, hs'] at hinfo ⊢
  have : s = s' := Option.some.inj hinfo
  rw [this]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- the policies of the image charge menu actions only.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[DecidableEq St]`: states of the model are compared
* `[DecidableEq Ah]`: the overseer's actions are compared
* `[DecidableEq Ar]`: the robot's actions are compared
* `[Field K]`: the field operations of the scalars
* `M`: the model
* `hpol`: the hypothesis that the robot's policy charges listed actions only
* `ovs`: the overseer's policy at each state
* `hovs`: the hypothesis that `ovs s` charges menu actions only

The result is `(M.policy ovs).OnMenu M.toGame`. -/
theorem policy_onMenu (M : LayeredModel K St Ah Ar C) (hpol : ∀ s a, (M.pol s).Charges a →
    a ∈ M.robotActs) (ovs : St → FinDist K Ah)
    (hovs : ∀ s ah, (ovs s).Charges ah → ah ∈ M.menuH s) :
    (M.policy ovs).OnMenu M.toGame := by
  intro e y a ha
  cases hy : y.base with
  | none =>
    exfalso
    unfold policy at ha
    rw [hy] at ha
    cases e <;> (obtain ⟨w, hw, -⟩ := ha; simp [FinDist.zero] at hw)
  | some s =>
    show a ∈ M.toSig.menu e y.base
    unfold policy at ha
    rw [hy] at ha ⊢
    cases e with
    | overseer =>
      obtain ⟨ah, hah, rfl⟩ := FinDist.charges_map_iff.1 ha
      exact List.mem_map.2 ⟨ah, hovs s ah hah, rfl⟩
    | robot =>
      obtain ⟨ar, har, rfl⟩ := FinDist.charges_map_iff.1 ha
      exact List.mem_map.2 ⟨ar, hpol s ar har, rfl⟩

variable [DecidableEq C] [Inhabited C]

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

The result is `prevCapOpt … g (.round s) = M.capExact g s`.  Stated, not proved: `sorry`. -/
theorem prevCapOpt_toGame (M : LayeredModel K St Ah Ar C) (hM : M.WF) (g : List C) (s : St)
    (hg : g.length ≤ M.T s) :
    prevCapOpt M.toGame StepMover.overseer StepMover.robot M.cellA
      (fun _ => M.policy fun _ => FinDist.zero) g (.round s) = M.capExact g s := by
  sorry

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

The result is `prevCap … (M.greedyFamily greedy) g (.round s) = M.capExactGreedy greedy g s`.
Stated, not proved: `sorry`. -/
theorem prevCap_toGame_greedy (M : LayeredModel K St Ah Ar C) (hM : M.WF)
    (greedy : St → C → Ah) (hgr : M.IsGreedy greedy) (g : List C) (s : St)
    (hg : g.length ≤ M.T s) :
    Steerability.prevCap M.toGame StepMover.robot M.cellA (M.greedyFamily greedy) g (.round s)
      = M.capExactGreedy greedy g s := by
  sorry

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

/-- **M(s) as a stage operator on the image** (L12), with values in `Option C → K`: `none` holds
M at round states, `some c` the pending minimum after the greedy action for c; the minimum of
the empty list is 1.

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
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `greedy`: the greedy actions

The result is a `Staged M.toGame` with values in `Option C → K`. -/
def worstPathStaged (M : LayeredModel K St Ah Ar C) (greedy : St → C → Ah) :
    Staged M.toGame (Option C → K) (Option C → K) (Option C → K) where
  draw x qd := match x with
    | .round s => if M.T s = 0 then fun _ => 1 else fun o => match o with
        | none => minD 1 (M.cells.map fun c =>
            M.prevCap s c * qd StepMover.overseer (.round s) (some c))
        | some _ => 1
    | .mid s ah => if M.valid s ah then qd StepMover.robot (.mid s ah) else fun _ => 1
    | .done => fun _ => 1
  act _ e y qa := match e, y with
    | .overseer, .round s => if M.T s = 0 then fun _ => 1 else fun o => match o with
        | some c => qa (Sum.inl (greedy s c)) (some c)
        | none => 1
    | .robot, .mid s _ => fun o => match o with
        | some c => minD 1 ((M.pol s).support.map fun ar => qa (Sum.inr ar) (some c))
        | none => 1
    | _, _ => fun _ => 1
  land _ e y a v := match e, y, a with
    | .overseer, .round s, .inl ah => v (.mid s ah)
    | .robot, .mid s ah, .inr ar => fun o => match o with
        | some c => minD 1 ((((M.joint s ah ar).support.filter fun s' =>
            decide (0 < M.avoid s' c))).map fun s' => v (.round s') none)
        | none => 1
    | _, _, _ => fun _ => 1

omit [Inhabited C] in
/-- locality of `worstPathStaged`: the greedy actions are on the menu and the robot's policy
charges menu actions only.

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
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy

The result is `(M.worstPathStaged greedy).Local`. -/
theorem worstPathStaged_local (M : LayeredModel K St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) : (M.worstPathStaged greedy).Local where
  draw x qd qd' h := by
    cases x with
    | round s =>
      by_cases hT : M.T s = 0
      · simp only [worstPathStaged, hT, ite_true]
      · have hc : (M.toGame.pre (.round s)).Charges (StepMover.overseer, .round s) := by
          simp only [toGame, hT, ite_false]
          exact FinDist.charges_pure _
        simp only [worstPathStaged, hT, ite_false, h _ hc]
    | mid s ah =>
      by_cases hv : M.valid s ah = true
      · have hc : (M.toGame.pre (.mid s ah)).Charges (StepMover.robot, .mid s ah) := by
          simp only [toGame, hv, ite_true]
          exact FinDist.charges_pure _
        simp only [worstPathStaged, hv, ite_true, h _ hc]
      · simp [worstPathStaged, hv]
    | done => rfl
  act x e y qa qa' h := by
    cases e <;> cases y
    case overseer.round s =>
      by_cases hT : M.T s = 0
      · simp only [worstPathStaged, hT, ite_true]
      · simp only [worstPathStaged, hT, ite_false]
        funext o
        cases o with
        | none => rfl
        | some c =>
          simp only
          rw [h _ (List.mem_map.2 ⟨greedy s c, (hgr s (Nat.pos_of_ne_zero hT) c).1, rfl⟩)]
    case robot.mid s ah =>
      simp only [worstPathStaged]
      funext o
      cases o with
      | none => rfl
      | some c =>
        simp only
        congr 1
        apply List.map_congr_left
        intro ar har
        rw [h _ (List.mem_map.2 ⟨ar, hM.pol_on s ar ((FinDist.mem_support_iff _ _).1 har), rfl⟩)]
    all_goals rfl
  land x e y a v v' h := by
    cases e <;> cases y <;> cases a
    case overseer.round.inl s ah =>
      exact h (.mid s ah) (FinDist.charges_pure _)
    case robot.mid.inr s ah ar =>
      simp only [worstPathStaged]
      funext o
      cases o with
      | none => rfl
      | some c =>
        simp only
        congr 1
        apply List.map_congr_left
        intro s' hs'
        exact congrFun (h (.round s') (FinDist.charges_map_iff.2
          ⟨s', (FinDist.mem_support_iff _ _).1 (List.mem_of_mem_filter hs'), rfl⟩)) none
    all_goals rfl

/-- agreement with `worstPath` at round states.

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
* `bot`: the starting values of the recursion
* `s`: the state of the model

The result is `(M.worstPathStaged greedy).value bot (.round s) none = M.worstPath greedy s`.
Stated, not proved: `sorry`. -/
theorem worstPath_toGame (M : LayeredModel K St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) (bot : StepState St Ah → Option C → K) (s : St) :
    (M.worstPathStaged greedy).value bot (.round s) none = M.worstPath greedy s := by
  sorry

end Image

end LayeredModel

/-! ### The meaning of the automaton value -/

/-- **the automaton value is the probability of the accepted histories** under the core's path
law, for a family that does not depend on the automaton state (L6, L14).

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states of the game form
* `K`: the scalars, the type of the weights and probabilities
* `D`: the laws of waiting times
* `Q`: the automaton states
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[WaitWF D]`: the laws of waiting times are well-formed
* `G`: the game form
* `hG`: the well-formedness of `G`
* `σ`: the state policy, the same at every automaton state
* `hσ`: the hypothesis that `σ` is a policy at the draws of `G`
* `next`: the transition of the automaton
* `acc`: the accepting automaton states
* `x`: the start state
* `q`: the start automaton state

The result is the equation of the value with the mass of the accepted histories. -/
theorem autoValue_eq_pathLaw [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    (G : EventGameForm S X K D) (hG : G.WF) (σ : StatePolicy S X K) (hσ : σ.IsPolicyAtDraws G)
    (next : Q → Move S X → Option Q) (acc : Q → Bool) (x : X) (q : Q) :
    (autoStaged G (fun _ => σ) next acc).value 0 x q
      = ((G.pathLawFrom σ x).filter (autoAccepts next acc q)).mass := by
  have hon := hσ.onMenu
  have hrank := hG.rank_lt
  have key : ∀ n x q, G.rank x ≤ n → (autoStaged G (fun _ => σ) next acc).value 0 x q
      = (G.pathLaw σ n x).expect fun h => if autoAccepts next acc q h then (1 : K) else 0 := by
    intro n
    induction n with
    | zero =>
      intro x q hx
      rw [autoStaged_eq G hrank _ (fun _ => hon) next acc 0 x q]
      have hzero : (G.moveLaw σ x).expect (fun m => (next q m).elim 0
          ((autoStaged G (fun _ => σ) next acc).value 0 m.dst)) = 0 := by
        rw [FinDist.expect_congr _ _ (fun _ => (0 : K)) fun p hp hw => by
          have h := G.moveLaw_charges hon ⟨p.2, hp, hw⟩
          have := hrank p.1 h.2.1
          rw [h.1] at this
          omega]
        rw [expect_const', mul_zero]
      rw [hzero]
      by_cases hq : acc q = true <;> simp [EventGameForm.pathLaw, autoAccepts, hq]
    | succ n ih =>
      intro x q hx
      rw [autoStaged_eq G hrank _ (fun _ => hon) next acc 0 x q]
      by_cases hq : acc q = true
      · have hall : ∀ h, autoAccepts next acc q h = true := by
          intro h
          cases h <;> simp [autoAccepts, hq]
        simp only [hq, hall, ite_true]
        rw [expect_const', (G.pathLaw_isProb hG σ hσ (n + 1) x).2, mul_one]
      · simp only [hq, Bool.false_eq_true, ite_false, EventGameForm.pathLaw]
        split_ifs with ht
        · have hpre : (G.pre x).entries = [] := List.isEmpty_iff.1 ht
          rw [expect_moveLaw, FinDist.expect_pure]
          simp [FinDist.expect, hpre, autoAccepts, hq]
        · rw [FinDist.expect_bind]
          apply FinDist.expect_congr
          intro p hp hw
          have h := G.moveLaw_charges hon ⟨p.2, hp, hw⟩
          have hr : G.rank p.1.dst ≤ n := by
            have := hrank p.1 h.2.1
            rw [h.1] at this
            omega
          rw [FinDist.expect_map]
          cases hn : next q p.1 with
          | none => simp [autoAccepts, hq, hn, expect_const']
          | some q' =>
            simp only [Option.elim]
            rw [ih p.1.dst q' hr]
            simp [autoAccepts, hq, hn]
  rw [key (G.rank x) x q le_rfl, mass_filter_eq_expect]
  rfl

/-! ### Example over ℚ: the counterexample of E13 -/

namespace SequentialExample

open LayeredModel

/-- E13: state 0 leads to state 1; there the robot takes action 0 or 1 with probability 1/2 each;
action 0 leads to state 2, where it takes action 2, action 1 to state 3, where it takes action 3.
The overseer has one action.  The cells are the single actions.
It has no parameters.  The result is the model over ℚ with four states, one overseer action and
four robot actions. -/
def M13 : LayeredModel ℚ (Fin 4) Unit (Fin 4) (Fin 4) where
  T s := if s = 0 then 2 else if s = 1 then 1 else 0
  menuH _ := [()]
  robotActs := [0, 1, 2, 3]
  pol s := if s = 1 then ⟨[(0, 1 / 2), (1, 1 / 2)]⟩ else if s = 2 then ⟨[(2, 1)]⟩
    else if s = 3 then ⟨[(3, 1)]⟩ else ⟨[(0, 1)]⟩
  joint s _ ar := if s = 0 then ⟨[(1, 1)]⟩ else if ar = 0 then ⟨[(2, 1)]⟩ else ⟨[(3, 1)]⟩
  cellOf := id
  cells := [0, 1, 2, 3]

/-- the goal (0, 2) (avoid action 0, then action 2): recursion (11) gives 1/4 -/
example : M13.capNote [0, 2] 0 = 1 / 4 := by decide +kernel

/-- the probability of the goal event is 1/2 -/
example : M13.capExact [0, 2] 0 = 1 / 2 := by decide +kernel

/-- the states of the image reachable from the round state 0, by decreasing rank.
It has no parameters.  The result is the list of seven states of the image of `M13`. -/
def xs13 : List (StepState (Fin 4) Unit) :=
  [.round 0, .mid 0 (), .round 1, .mid 1 (), .round 2, .round 3, .done]

/-- every move of the image of `M13` from a state of `xs13` lands on a state listed later and of
lower rank (`closedB`), the hypothesis of the table evaluator.

It has no parameters.  The result is `M13.toGame.closedB xs13 = true`, checked by the kernel. -/
theorem closed13 : M13.toGame.closedB xs13 = true := by decide +kernel

/-- **the image computes the probability of the goal event**, 1/2, by the core's table
evaluator.
It has no parameters.  The result is `prevCapOpt … [0, 2] (.round 0) = 1 / 2`. -/
theorem image13 : prevCapOpt M13.toGame StepMover.overseer StepMover.robot M13.cellA
    (fun _ => M13.policy fun _ => FinDist.zero) [0, 2] (.round 0) = 1 / 2 := by
  have hτ : ∀ q : PrevState (Fin 4), (M13.policy fun _ => FinDist.zero).OnMenu M13.toGame :=
    fun _ => policy_onMenu M13 (by decide +kernel) _ fun _ _ h => by
      obtain ⟨w, hw, -⟩ := h
      simp [FinDist.zero] at hw
  unfold prevCapOpt prevOptValue
  rw [← Staged.table_eq (autoOpt_local _ _ hτ _ _ _) 0 xs13 closed13 (.round 0) (by decide)]
  decide +kernel

end SequentialExample

end Steerability

end SafeAgents

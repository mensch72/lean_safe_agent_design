import SafeAgents.Models.Goals

/-!
# The goal-attainment capability (GAC) and the capability of waypoint sequences

The quantities of the two goal types of `SafeAgents/Models/Goals.lean` (`Meaning`):

* a **reach goal** `g : X → Bool` (a set of states, first-hit semantics): `gac`.  The goal is
  attained by the first *waypoint* move that lands in `g` (F2), or at once if the start state is
  in `g`.  A hit contributes `1` and kills the continuation.
* a **waypoint-sequence goal** `cells : List (X → Bool)`: `seqCap`.  The successive waypoints must
  lie in the successive cells.  It is evaluated leg by leg: a leg (`Leg`) is the state policy in
  force while a cell is the next target, with that cell.  It is a linear system on pairs (state,
  number of cells passed), with boundary values at terminal states by the number of cells
  passed.

Both are linear metrics under state policies, take the weight `w` of every move (the metric's
discounting, usually `G.weight δ`), take continuation values read at terminal states only
(C10), are defined by the
reference solver `linSolve` on denotations, and are evaluated by the table evaluator
(`gac_eq_table`, `seqCap_eq_table`).

Part `Metrics` of the strand library `Power` (plan Section 7.3, decision 17).  Every formula here
is a candidate: no characterisation selects it yet.  The trial of task 2.2 found that the
steerability strand reads none of them.  Moved here from `SafeAgents/Metrics/Goals.lean` by task
2.18, with the statements and names unchanged; the names stay in `SafeAgents.EventGameForm`.
-/

namespace SafeAgents

namespace EventGameForm

/- `S`: the signature; `X`: the states; `K`: the scalars; `D`: the laws of waiting times; `G`:
the event game form (each docstring lists those it uses). -/
variable {S : GameSig} {X K D : Type} (G : EventGameForm S X K D)

/-- the move `m` attains the reach goal `g`: it is a waypoint move and lands in `g`.  In a formula:
`wp(m.e, m.y) ∧ m.dst ∈ g`.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states
* `K`: the scalars
* `D`: the type of the laws of waiting times of the game form
* `G`: the event game form
* `g`: the reach goal, the indicator of its set of states
* `m`: the move

The result is that Boolean. -/
def hit (g : X → Bool) (m : Move S X) : Bool := G.wp m.e m.y && g m.dst

/-! ### Reach goals -/

section GAC

variable [Semiring K]

/-- GAC from a state that does not itself count as a hit: the linear metric with contribution `1`
for a hit, continuation killed on hits, and continuation value `cont` at terminal states.  In a
formula (`gacBelow_eq`): the solution `V` of
`V(x) = 1[x terminal] cont(x) + ∑_m P_σ(m | x) w(m) (1[m hits g] + 1[m does not hit g] V(m.dst))`,
over the moves `m` from `x`.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states
* `K`: the scalars
* `D`: the type of the laws of waiting times of the game form
* `G`: the event game form
* `[Semiring K]`: the scalars form a semiring
* `w`: the weight of every move (the metric's discounting, usually `G.weight δ`)
* `σ`: the state policy under which the moves are drawn
* `g`: the reach goal, the indicator of its set of states
* `cont`: the continuation value at terminal states

The result is the function `V` of the state. -/
noncomputable def gacBelow (w : Move S X → K) (σ : StatePolicy S X K) (g : X → Bool)
    (cont : X → K) : X → K :=
  G.linValue w σ (fun m => if G.hit g m then 1 else 0) (fun m => if G.hit g m then 0 else 1) cont

/-- **Goal-attainment capability** for the reach goal `g` with the weight `w` of every move
under the state policy `σ`, with first-hit semantics; `cont` is read only at terminal states
(C10).  A candidate.  In a formula: `C(x) = 1` if `x ∈ g`, else `gacBelow` at `x`.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states
* `K`: the scalars
* `D`: the type of the laws of waiting times of the game form
* `G`: the event game form
* `[Semiring K]`: the scalars form a semiring
* `w`: the weight of every move (the metric's discounting, usually `G.weight δ`)
* `σ`: the state policy under which the moves are drawn
* `g`: the reach goal, the indicator of its set of states
* `cont`: the continuation value at terminal states
* `x`: the state

The result is the capability `C(x)`, a scalar. -/
noncomputable def gac (w : Move S X → K) (σ : StatePolicy S X K) (g : X → Bool) (cont : X → K)
    (x : X) : K :=
  if g x then 1 else G.gacBelow w σ g cont x

/-- the kernel of GAC, as data: the weighted closed kernel killed on hits.  In a formula (checked
against `linKernel`): from `x`, each move `m` under `σ` goes to `m.dst` with the weight
`P_σ(m | x) w(m) 1[m does not hit g]`.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states
* `K`: the scalars
* `D`: the type of the laws of waiting times of the game form
* `G`: the event game form
* `[Semiring K]`: the scalars form a semiring
* `w`: the weight of every move (the metric's discounting, usually `G.weight δ`)
* `σ`: the state policy under which the moves are drawn
* `g`: the reach goal, the indicator of its set of states

The result is a finite kernel from states to states. -/
abbrev gacKernel (w : Move S X → K) (σ : StatePolicy S X K) (g : X → Bool) : FinKernel K X X :=
  G.linKernel σ fun m => w m * if G.hit g m then 0 else 1

/-- **Defining equation of GAC** below the start state, under the rank law and for a state policy
that charges menu actions only.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states
* `K`: the scalars
* `D`: the type of the laws of waiting times of the game form
* `G`: the event game form
* `[Semiring K]`: the scalars form a semiring
* `hG`: the rank law of `G` (every move lowers the rank)
* `w`: the weight of every move (the metric's discounting, usually `G.weight δ`)
* `σ`: the state policy under which the moves are drawn
* `hσ`: `σ` charges menu actions only
* `g`: the reach goal, the indicator of its set of states
* `cont`: the continuation value at terminal states
* `x`: the state

The result: `gacBelow x = 1[x terminal] cont(x) + E_{m ∼ moveLawAt w σ x}[h(m)]`, with
`h(m) = 1` if `m` hits `g` and `h(m) = gacBelow m.dst` otherwise. -/
theorem gacBelow_eq (hG : G.RankLaw) (w : Move S X → K) (σ : StatePolicy S X K) (hσ : σ.OnMenu G)
    (g : X → Bool) (cont : X → K) (x : X) :
    G.gacBelow w σ g cont x
      = (if G.isTerminal x then cont x else 0)
        + (G.moveLawAt w σ x).expect fun m =>
            if G.hit g m then 1 else G.gacBelow w σ g cont m.dst := by
  unfold gacBelow
  rw [G.linValue_eq hG w σ hσ]
  congr 2
  funext m
  split_ifs <;> simp

/-- **The paper's equation.**  If every move is a waypoint, GAC satisfies
`C(x) = 1[x ∈ g] + 1[x ∉ g] · (cont at terminal states + E^w C(x′))` with the weighted closed
kernel `stepAt w σ`.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states
* `K`: the scalars
* `D`: the type of the laws of waiting times of the game form
* `G`: the event game form
* `[Semiring K]`: the scalars form a semiring
* `hG`: the rank law of `G` (every move lowers the rank)
* `w`: the weight of every move (the metric's discounting, usually `G.weight δ`)
* `σ`: the state policy under which the moves are drawn
* `hσ`: `σ` charges menu actions only
* `g`: the reach goal, the indicator of its set of states
* `cont`: the continuation value at terminal states
* `hwp`: every move is a waypoint move
* `x`: the state

The result is that equation at `x`. -/
theorem gac_eq_paper (hG : G.RankLaw) (w : Move S X → K) (σ : StatePolicy S X K) (hσ : σ.OnMenu G)
    (g : X → Bool) (cont : X → K) (hwp : ∀ e y, G.wp e y = true) (x : X) :
    G.gac w σ g cont x
      = if g x then 1
        else (if G.isTerminal x then cont x else 0)
          + (G.stepAt w σ x).expect (G.gac w σ g cont) := by
  unfold gac
  by_cases hx : g x = true
  · simp [hx]
  · simp only [hx]
    rw [G.gacBelow_eq hG w σ hσ g cont x]
    simp [stepAt, FinDist.expect_map, hit, hwp]

/-- GAC by the staged recursion (the object that is evaluated): the contribution and the factor
of every move are scaled by its weight

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states
* `K`: the scalars
* `D`: the type of the laws of waiting times of the game form
* `G`: the event game form
* `[Semiring K]`: the scalars form a semiring
* `w`: the weight of every move (the metric's discounting, usually `G.weight δ`)
* `σ`: the state policy under which the moves are drawn
* `g`: the reach goal, the indicator of its set of states
* `cont`: the continuation value at terminal states

The result is the staged recursion (`Staged G K K K`). -/
def gacStaged (w : Move S X → K) (σ : StatePolicy S X K) (g : X → Bool) (cont : X → K) :
    Staged G K K K :=
  Staged.linear G σ (fun m => w m • if G.hit g m then 1 else 0)
    (fun m => w m * if G.hit g m then 0 else 1) cont

/-- the staged recursion of GAC is local when the state policy charges menu actions only

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states
* `K`: the scalars
* `D`: the type of the laws of waiting times of the game form
* `G`: the event game form
* `[Semiring K]`: the scalars form a semiring
* `w`: the weight of every move (the metric's discounting, usually `G.weight δ`)
* `σ`: the state policy under which the moves are drawn
* `hσ`: `σ` charges menu actions only
* `g`: the reach goal, the indicator of its set of states
* `cont`: the continuation value at terminal states

The result: `(G.gacStaged w σ g cont).Local`. -/
theorem gacStaged_local (w : Move S X → K) (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (g : X → Bool)
    (cont : X → K) : (G.gacStaged w σ g cont).Local :=
  Staged.linear_local G σ hσ _ _ cont

/-- the table evaluator of GAC on a list of states.  In a formula: 1 if `x ∈ g`, else the value of
`x` read from the table of the staged recursion on `xs`.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states
* `K`: the scalars
* `D`: the type of the laws of waiting times of the game form
* `G`: the event game form
* `[Semiring K]`: the scalars form a semiring
* `[DecidableEq X]`: equality of states is decidable (the table looks states up)
* `w`: the weight of every move (the metric's discounting, usually `G.weight δ`)
* `σ`: the state policy under which the moves are drawn
* `g`: the reach goal, the indicator of its set of states
* `cont`: the continuation value at terminal states
* `xs`: the list of states of the table
* `x`: the state

The result is a scalar. -/
def gacTable [DecidableEq X] (w : Move S X → K) (σ : StatePolicy S X K) (g : X → Bool)
    (cont : X → K) (xs : List X) (x : X) : K :=
  if g x then 1 else tableValue (G.gacStaged w σ g cont).step 0 xs x

end GAC

/-- the value of the staged recursion of GAC is GAC below the start state (`gacBelow`)

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states
* `K`: the scalars
* `D`: the type of the laws of waiting times of the game form
* `[CommSemiring K]`: the scalars form a commutative semiring
* `G`: the event game form
* `w`: the weight of every move (the metric's discounting, usually `G.weight δ`)
* `σ`: the state policy under which the moves are drawn
* `g`: the reach goal, the indicator of its set of states
* `cont`: the continuation value at terminal states

The result: the value of the staged recursion (bottom 0) is `G.gacBelow w σ g cont`. -/
theorem gacStaged_value [CommSemiring K] (G : EventGameForm S X K D) (w : Move S X → K)
    (σ : StatePolicy S X K) (g : X → Bool) (cont : X → K) :
    (G.gacStaged w σ g cont).value 0 = G.gacBelow w σ g cont :=
  Staged.linear_value G w σ _ _ cont

/-- **Agreement lemma for GAC**: after the Boolean check `closedB` on the listed states, the
table computes GAC at every listed state, for every state policy that charges menu actions only.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states
* `K`: the scalars
* `D`: the type of the laws of waiting times of the game form
* `[CommSemiring K]`: the scalars form a commutative semiring
* `[DecidableEq K]`, `[DecidableEq X]`: equality of scalars and of states is decidable
* `G`: the event game form
* `w`: the weight of every move (the metric's discounting, usually `G.weight δ`)
* `σ`: the state policy under which the moves are drawn
* `hσ`: `σ` charges menu actions only
* `g`: the reach goal, the indicator of its set of states
* `cont`: the continuation value at terminal states
* `xs`: the list of states of the table
* `h`: the Boolean check `G.closedB xs` passes
* `x`: the state
* `hx`: `x` is listed in `xs`

The result: `G.gac w σ g cont x = G.gacTable w σ g cont xs x`. -/
theorem gac_eq_table [CommSemiring K] [DecidableEq K] [DecidableEq X] (G : EventGameForm S X K D)
    (w : Move S X → K) (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (g : X → Bool) (cont : X → K)
    (xs : List X) (h : G.closedB xs = true) (x : X) (hx : x ∈ xs) :
    G.gac w σ g cont x = G.gacTable w σ g cont xs x := by
  unfold gac gacTable
  rw [← gacStaged_value, Staged.table_eq (G.gacStaged_local w σ hσ g cont) 0 xs h x hx]

/-- GAC with the action stage of the movers in `who` replaced by the minimum over their menu
(for the ambiguity agent: the minimum over resolutions that may depend on the state); a
candidate

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states
* `K`: the scalars
* `D`: the type of the laws of waiting times of the game form
* `G`: the event game form
* `[Semiring K]`, `[LinearOrder K]`: a semiring with a linear order (for `min`, `max`)
* `who`: the movers whose action stage is replaced by the optimum over their menu
* `w`: the weight of every move (the metric's discounting, usually `G.weight δ`)
* `σ`: the state policy under which the moves are drawn
* `g`: the reach goal, the indicator of its set of states
* `cont`: the continuation value at terminal states
* `x`: the state

The result is that value at `x`, a scalar. -/
def gacMinOver [Semiring K] [LinearOrder K] (who : S.M → Bool) (w : Move S X → K)
    (σ : StatePolicy S X K) (g : X → Bool) (cont : X → K) (x : X) : K :=
  if g x then 1 else ((G.gacStaged w σ g cont).withChoice who min).value 0 x

/-- the same with the maximum

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states
* `K`: the scalars
* `D`: the type of the laws of waiting times of the game form
* `G`: the event game form
* `[Semiring K]`, `[LinearOrder K]`: a semiring with a linear order (for `min`, `max`)
* `who`: the movers whose action stage is replaced by the optimum over their menu
* `w`: the weight of every move (the metric's discounting, usually `G.weight δ`)
* `σ`: the state policy under which the moves are drawn
* `g`: the reach goal, the indicator of its set of states
* `cont`: the continuation value at terminal states
* `x`: the state

The result is that value at `x`, a scalar. -/
def gacMaxOver [Semiring K] [LinearOrder K] (who : S.M → Bool) (w : Move S X → K)
    (σ : StatePolicy S X K) (g : X → Bool) (cont : X → K) (x : X) : K :=
  if g x then 1 else ((G.gacStaged w σ g cont).withChoice who max).value 0 x

/-- the table evaluator of `gacMinOver` (with `op = min`) and `gacMaxOver` (with `op = max`)

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states
* `K`: the scalars
* `D`: the type of the laws of waiting times of the game form
* `G`: the event game form
* `[Semiring K]`: the scalars form a semiring
* `[DecidableEq X]`: equality of states is decidable (the table looks states up)
* `who`: the movers whose action stage is replaced by the optimum over their menu
* `op`: the operation that combines the values of the actions (`min` or `max`)
* `w`: the weight of every move (the metric's discounting, usually `G.weight δ`)
* `σ`: the state policy under which the moves are drawn
* `g`: the reach goal, the indicator of its set of states
* `cont`: the continuation value at terminal states
* `xs`: the list of states of the table
* `x`: the state

The result is a scalar. -/
def gacChoiceTable [Semiring K] [DecidableEq X] (who : S.M → Bool) (op : K → K → K)
    (w : Move S X → K) (σ : StatePolicy S X K) (g : X → Bool) (cont : X → K) (xs : List X)
    (x : X) : K :=
  if g x then 1 else tableValue ((G.gacStaged w σ g cont).withChoice who op).step 0 xs x

/-- agreement lemma for the minimum

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states
* `K`: the scalars
* `D`: the type of the laws of waiting times of the game form
* `G`: the event game form
* `[Semiring K]`, `[LinearOrder K]`: a semiring with a linear order (for `min`, `max`)
* `[DecidableEq X]`: equality of states is decidable (the table looks states up)
* `who`: the movers whose action stage is replaced by the optimum over their menu
* `w`: the weight of every move (the metric's discounting, usually `G.weight δ`)
* `σ`: the state policy under which the moves are drawn
* `hσ`: `σ` charges menu actions only
* `g`: the reach goal, the indicator of its set of states
* `cont`: the continuation value at terminal states
* `xs`: the list of states of the table
* `h`: the Boolean check `G.closedB xs` passes
* `x`: the state
* `hx`: `x` is listed in `xs`

The result: `G.gacMinOver who w σ g cont x = G.gacChoiceTable who min w σ g cont xs x`. -/
theorem gacMinOver_eq_table [Semiring K] [LinearOrder K] [DecidableEq X] (who : S.M → Bool)
    (w : Move S X → K) (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (g : X → Bool) (cont : X → K)
    (xs : List X) (h : G.closedB xs = true) (x : X) (hx : x ∈ xs) :
    G.gacMinOver who w σ g cont x = G.gacChoiceTable who min w σ g cont xs x := by
  unfold gacMinOver gacChoiceTable
  rw [Staged.table_eq (Staged.withChoice_local (G.gacStaged_local w σ hσ g cont) who min)
    0 xs h x hx]

/-- agreement lemma for the maximum

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states
* `K`: the scalars
* `D`: the type of the laws of waiting times of the game form
* `G`: the event game form
* `[Semiring K]`, `[LinearOrder K]`: a semiring with a linear order (for `min`, `max`)
* `[DecidableEq X]`: equality of states is decidable (the table looks states up)
* `who`: the movers whose action stage is replaced by the optimum over their menu
* `w`: the weight of every move (the metric's discounting, usually `G.weight δ`)
* `σ`: the state policy under which the moves are drawn
* `hσ`: `σ` charges menu actions only
* `g`: the reach goal, the indicator of its set of states
* `cont`: the continuation value at terminal states
* `xs`: the list of states of the table
* `h`: the Boolean check `G.closedB xs` passes
* `x`: the state
* `hx`: `x` is listed in `xs`

The result: `G.gacMaxOver who w σ g cont x = G.gacChoiceTable who max w σ g cont xs x`. -/
theorem gacMaxOver_eq_table [Semiring K] [LinearOrder K] [DecidableEq X] (who : S.M → Bool)
    (w : Move S X → K) (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (g : X → Bool) (cont : X → K)
    (xs : List X) (h : G.closedB xs = true) (x : X) (hx : x ∈ xs) :
    G.gacMaxOver who w σ g cont x = G.gacChoiceTable who max w σ g cont xs x := by
  unfold gacMaxOver gacChoiceTable
  rw [Staged.table_eq (Staged.withChoice_local (G.gacStaged_local w σ hσ g cont) who max)
    0 xs h x hx]

/-- **Defining equation of the minimum and the maximum** (from locality; the rank law is the
only law of the game form that is needed)

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states
* `K`: the scalars
* `D`: the type of the laws of waiting times of the game form
* `G`: the event game form
* `[Semiring K]`: the scalars form a semiring
* `hG`: the rank law of `G` (every move lowers the rank)
* `who`: the movers whose action stage is replaced by the optimum over their menu
* `op`: the operation that combines the values of the actions (`min` or `max`)
* `w`: the weight of every move (the metric's discounting, usually `G.weight δ`)
* `σ`: the state policy under which the moves are drawn
* `hσ`: `σ` charges menu actions only
* `g`: the reach goal, the indicator of its set of states
* `cont`: the continuation value at terminal states
* `x`: the state

The result: the value at `x` is the step of the recursion at `x` applied to the value. -/
theorem gacChoice_value_eq [Semiring K] (hG : G.RankLaw) (who : S.M → Bool) (op : K → K → K)
    (w : Move S X → K) (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (g : X → Bool) (cont : X → K)
    (x : X) :
    ((G.gacStaged w σ g cont).withChoice who op).value 0 x
      = ((G.gacStaged w σ g cont).withChoice who op).step x
          (((G.gacStaged w σ g cont).withChoice who op).value 0) :=
  Staged.value_eq hG (Staged.withChoice_local (G.gacStaged_local w σ hσ g cont) who op) 0 x

/-- **Transfer lemma for GAC.**  Along a ring homomorphism `φ : K →+* L`, GAC of the image model
is the image of GAC.  With `φ = Rat.castHom L` a value computed over `ℚ` holds over every ordered
field.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states
* `K`, `L`: the old and the new scalars
* `[Semiring K]`, `[Semiring L]`: both form semirings
* `φ`: the ring homomorphism from `K` to `L`
* `G`: the event game form over `K` (laws of waiting times `WaitLaw K`)
* `w`, `w'`: the weights of the moves over `K` and over `L`
* `hw`: `w'` is the image of `w` under `φ`
* `σ`: the state policy under which the moves are drawn
* `g`: the reach goal, the indicator of its set of states
* `cont`: the continuation value at terminal states
* `x`: the state

The result: GAC of `G.mapK φ` with `w'`, `σ.mapK φ` and `φ ∘ cont` at `x` is `φ` of GAC of `G` at
`x`. -/
theorem gac_mapK {K L : Type} [Semiring K] [Semiring L] (φ : K →+* L)
    (G : EventGameForm S X K) {w : Move S X → K} {w' : Move S X → L} (hw : ∀ m, w' m = φ (w m))
    (σ : StatePolicy S X K) (g : X → Bool) (cont : X → K) (x : X) :
    (G.mapK φ).gac w' (σ.mapK φ) g (fun x => φ (cont x)) x = φ (G.gac w σ g cont x) := by
  unfold gac
  by_cases hx : g x = true
  · simp [hx]
  · simp only [hx]
    have h1 : (fun m => if (G.mapK φ).hit g m then (1 : L) else 0)
        = fun m => φ (if G.hit g m then 1 else 0) := by
      funext m; simp only [hit, mapK]; split_ifs <;> simp
    have h0 : (fun m => if (G.mapK φ).hit g m then (0 : L) else 1)
        = fun m => φ (if G.hit g m then 0 else 1) := by
      funext m; simp only [hit, mapK]; split_ifs <;> simp
    unfold gacBelow
    rw [h1, h0]
    exact G.linValue_mapK φ hw σ _ _ cont x

/-- **Transfer of the choice recursions of GAC**, for any binary operations that correspond
under `φ`

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states
* `K`, `L`: the old and the new scalars
* `[Semiring K]`, `[Semiring L]`: both form semirings
* `φ`: the ring homomorphism from `K` to `L`
* `G`: the event game form over `K` (laws of waiting times `WaitLaw K`)
* `who`: the movers whose action stage is replaced by the optimum over their menu
* `op`: the operation over `K`
* `op'`: the operation over `L`
* `hop`: `φ (op a b) = op' (φ a) (φ b)`
* `w`, `w'`: the weights of the moves over `K` and over `L`
* `hw`: `w'` is the image of `w` under `φ`
* `σ`: the state policy under which the moves are drawn
* `g`: the reach goal, the indicator of its set of states
* `cont`: the continuation value at terminal states
* `x`: the state

The result: the value of the choice recursion of the image is `φ` of that of `G`. -/
theorem gacChoice_mapK {K L : Type} [Semiring K] [Semiring L] (φ : K →+* L)
    (G : EventGameForm S X K) (who : S.M → Bool) (op : K → K → K) (op' : L → L → L)
    (hop : ∀ a b, φ (op a b) = op' (φ a) (φ b)) {w : Move S X → K} {w' : Move S X → L}
    (hw : ∀ m, w' m = φ (w m)) (σ : StatePolicy S X K) (g : X → Bool) (cont : X → K) (x : X) :
    (((G.mapK φ).gacStaged w' (σ.mapK φ) g fun x => φ (cont x)).withChoice who op').value 0 x
      = φ (((G.gacStaged w σ g cont).withChoice who op).value 0 x) := by
  have h1 : (fun m => w' m • if (G.mapK φ).hit g m then (1 : L) else 0)
      = fun m => φ (w m • if G.hit g m then 1 else 0) := by
    funext m
    show (w' m • if G.hit g m then (1 : L) else 0) = φ (w m • if G.hit g m then 1 else 0)
    rw [hw]; cases G.hit g m <;> simp
  have h0 : (fun m => w' m * if (G.mapK φ).hit g m then (0 : L) else 1)
      = fun m => φ (w m * if G.hit g m then 0 else 1) := by
    funext m
    show (w' m * if G.hit g m then (0 : L) else 1) = φ (w m * if G.hit g m then 0 else 1)
    rw [hw]; cases G.hit g m <;> simp
  unfold gacStaged
  rw [h1, h0]
  exact (Staged.value_map
    ((Staged.linear G σ (fun m => w m • if G.hit g m then 1 else 0)
      (fun m => w m * if G.hit g m then 0 else 1) cont).withChoice who op)
    ((Staged.linear (G.mapK φ) (σ.mapK φ) (fun m => φ (w m • if G.hit g m then 1 else 0))
      (fun m => φ (w m * if G.hit g m then 0 else 1)) fun x => φ (cont x)).withChoice who op')
    rfl φ 0 0 (fun _ => map_zero φ)
    (fun x v => Staged.linear_withChoice_step_mapK φ G who op op' hop σ _ _ cont x v) x).symm

/-- **Transfer lemma for `gacMinOver`** along a monotone ring homomorphism between linearly
ordered semirings

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states
* `K`, `L`: the old and the new scalars
* `[Semiring K]`, `[LinearOrder K]`, `[Semiring L]`, `[LinearOrder L]`: linearly ordered semirings
* `φ`: the ring homomorphism from `K` to `L`
* `hφ`: `φ` is monotone
* `G`: the event game form over `K` (laws of waiting times `WaitLaw K`)
* `who`: the movers whose action stage is replaced by the optimum over their menu
* `w`, `w'`: the weights of the moves over `K` and over `L`
* `hw`: `w'` is the image of `w` under `φ`
* `σ`: the state policy under which the moves are drawn
* `g`: the reach goal, the indicator of its set of states
* `cont`: the continuation value at terminal states
* `x`: the state

The result: `gacMinOver` of the image is `φ` of that of `G`. -/
theorem gacMinOver_mapK {K L : Type} [Semiring K] [LinearOrder K] [Semiring L] [LinearOrder L]
    (φ : K →+* L) (hφ : Monotone φ) (G : EventGameForm S X K) (who : S.M → Bool)
    {w : Move S X → K} {w' : Move S X → L} (hw : ∀ m, w' m = φ (w m)) (σ : StatePolicy S X K)
    (g : X → Bool) (cont : X → K) (x : X) :
    (G.mapK φ).gacMinOver who w' (σ.mapK φ) g (fun x => φ (cont x)) x
      = φ (G.gacMinOver who w σ g cont x) := by
  unfold gacMinOver
  by_cases hx : g x = true
  · simp [hx]
  · simp only [hx]
    exact gacChoice_mapK φ G who min min (fun _ _ => hφ.map_min) hw σ g cont x

/-- **Transfer lemma for `gacMaxOver`**

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states
* `K`, `L`: the old and the new scalars
* `[Semiring K]`, `[LinearOrder K]`, `[Semiring L]`, `[LinearOrder L]`: linearly ordered semirings
* `φ`: the ring homomorphism from `K` to `L`
* `hφ`: `φ` is monotone
* `G`: the event game form over `K` (laws of waiting times `WaitLaw K`)
* `who`: the movers whose action stage is replaced by the optimum over their menu
* `w`, `w'`: the weights of the moves over `K` and over `L`
* `hw`: `w'` is the image of `w` under `φ`
* `σ`: the state policy under which the moves are drawn
* `g`: the reach goal, the indicator of its set of states
* `cont`: the continuation value at terminal states
* `x`: the state

The result: `gacMaxOver` of the image is `φ` of that of `G`. -/
theorem gacMaxOver_mapK {K L : Type} [Semiring K] [LinearOrder K] [Semiring L] [LinearOrder L]
    (φ : K →+* L) (hφ : Monotone φ) (G : EventGameForm S X K) (who : S.M → Bool)
    {w : Move S X → K} {w' : Move S X → L} (hw : ∀ m, w' m = φ (w m)) (σ : StatePolicy S X K)
    (g : X → Bool) (cont : X → K) (x : X) :
    (G.mapK φ).gacMaxOver who w' (σ.mapK φ) g (fun x => φ (cont x)) x
      = φ (G.gacMaxOver who w σ g cont x) := by
  unfold gacMaxOver
  by_cases hx : g x = true
  · simp [hx]
  · simp only [hx]
    exact gacChoice_mapK φ G who max max (fun _ _ => hφ.map_max) hw σ g cont x

/-! ### Waypoint-sequence goals -/

/-- one leg of a sequence goal: the state policy in force while the cell is the next target,
with that cell

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states
* `K`: the scalars

The result is the type of pairs (state policy, cell). -/
abbrev Leg (S : GameSig) (X K : Type) : Type := StatePolicy S X K × (X → Bool)

section Seq

variable [Semiring K]

/-- the kernel on pairs (state, number of cells passed): a waypoint move must land in the cell of
the current leg (then the number advances) or the goal is lost; a sub-move keeps the number.
The policy of the current leg is in force.  In a formula: from `(x, j)` with a leg `j` left, each
move `m` under the leg's policy goes with the weight `P(m | x) w(m)` to `(m.dst, j + 1)` if it is a
waypoint move landing in the cell, to `(m.dst, j)` if it is not a waypoint move, and is dropped
otherwise; with no leg left the kernel is 0.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states
* `K`: the scalars
* `D`: the type of the laws of waiting times of the game form
* `G`: the event game form
* `[Semiring K]`: the scalars form a semiring
* `w`: the weight of every move (the metric's discounting, usually `G.weight δ`)
* `legs`: the legs of the sequence goal, in order: for each cell, the state policy in force while it
  is the next target, with the cell

The result is a finite kernel on the pairs (state, number of cells passed). -/
def seqKernel (w : Move S X → K) (legs : List (Leg S X K)) :
    FinKernel K (X × ℕ) (X × ℕ) := fun s =>
  match legs[s.2]? with
  | none => FinDist.zero
  | some st =>
      ((G.moveLawAt w st.1 s.1).reweight fun m =>
        if G.wp m.e m.y && !st.2 m.dst then 0 else 1).map fun m =>
          (m.dst, if G.wp m.e m.y then s.2 + 1 else s.2)

/-- the constant of the waypoint-sequence system: `1` when all `len` cells are passed; the
boundary value `cont x j` at a terminal state `x` when `j` cells are passed and cells are left.  In
a formula: `c(x, j) = 1` if `len ≤ j`, `cont x j` if `x` is terminal, else 0.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states
* `K`: the scalars
* `D`: the type of the laws of waiting times of the game form
* `G`: the event game form
* `[Semiring K]`: the scalars form a semiring
* `len`: the number of cells
* `cont`: the continuation value: `cont x j` at a terminal state `x` when `j` cells are passed
* `s`: the pair (state, number of cells passed)

The result is a scalar. -/
def seqConst (len : ℕ) (cont : X → ℕ → K) (s : X × ℕ) : K :=
  if len ≤ s.2 then 1 else if G.isTerminal s.1 then cont s.1 s.2 else 0

/-- **The capability of a waypoint-sequence goal**, leg by leg: the weighted probability that the
successive waypoints lie in the cells of the successive legs, each under the policy of its leg; a
candidate.  In a formula: `V(x, 0)` for the solution of `V = c + k V` on pairs, with `c = seqConst`
and `k = seqKernel` (`seqSolve_eq`).

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states
* `K`: the scalars
* `D`: the type of the laws of waiting times of the game form
* `G`: the event game form
* `[Semiring K]`: the scalars form a semiring
* `w`: the weight of every move (the metric's discounting, usually `G.weight δ`)
* `legs`: the legs of the sequence goal, in order: for each cell, the state policy in force while it
  is the next target, with the cell
* `cont`: the continuation value: `cont x j` at a terminal state `x` when `j` cells are passed
* `x`: the state

The result is the capability at `x`, a scalar. -/
noncomputable def seqCap (w : Move S X → K) (legs : List (Leg S X K)) (cont : X → ℕ → K)
    (x : X) : K :=
  linSolve (fun s : X × ℕ => G.rank s.1) (G.seqConst legs.length cont)
    (G.seqKernel w legs).toKern (x, 0)

/-- the empty sequence is attained at once

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states
* `K`: the scalars
* `D`: the type of the laws of waiting times of the game form
* `G`: the event game form
* `[Semiring K]`: the scalars form a semiring
* `w`: the weight of every move (the metric's discounting, usually `G.weight δ`)
* `cont`: the continuation value: `cont x j` at a terminal state `x` when `j` cells are passed
* `x`: the state

The result: `G.seqCap w [] cont x = 1`. -/
theorem seqCap_nil (w : Move S X → K) (cont : X → ℕ → K) (x : X) :
    G.seqCap w [] cont x = 1 := by
  unfold seqCap
  rw [linSolve_of_zero]
  · simp [seqConst]
  · simp [seqKernel, FinKernel.toKern]

/-- **Agreement lemma for the waypoint-sequence capability**: the table over a list of pairs
that passes the Boolean check `linClosedB`

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states
* `K`: the scalars
* `D`: the type of the laws of waiting times of the game form
* `G`: the event game form
* `[Semiring K]`: the scalars form a semiring
* `[DecidableEq K]`, `[DecidableEq X]`: equality of scalars and of states is decidable
* `w`: the weight of every move (the metric's discounting, usually `G.weight δ`)
* `legs`: the legs of the sequence goal, in order: for each cell, the state policy in force while it
  is the next target, with the cell
* `cont`: the continuation value: `cont x j` at a terminal state `x` when `j` cells are passed
* `xs`: the list of pairs of the table
* `h`: the Boolean check `linClosedB` passes on `xs`
* `x`: the state
* `hx`: the pair `(x, 0)` is listed in `xs`

The result: `G.seqCap w legs cont x` is the value of the table at `(x, 0)`. -/
theorem seqCap_eq_table [DecidableEq K] [DecidableEq X] (w : Move S X → K)
    (legs : List (Leg S X K)) (cont : X → ℕ → K) (xs : List (X × ℕ))
    (h : linClosedB (fun s : X × ℕ => G.rank s.1) (G.seqKernel w legs) xs = true) (x : X)
    (hx : (x, 0) ∈ xs) :
    G.seqCap w legs cont x
      = linTable (G.seqConst legs.length cont) (G.seqKernel w legs) xs (x, 0) :=
  (linTable_eq _ xs h (x, 0) hx).symm

/-- **the rank law of the waypoint-sequence system**: every charged transition lowers the rank
of the state, for legs whose policies charge menu actions only

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states
* `K`: the scalars
* `D`: the type of the laws of waiting times of the game form
* `G`: the event game form
* `[Semiring K]`: the scalars form a semiring
* `hG`: the rank law of `G` (every move lowers the rank)
* `w`: the weight of every move (the metric's discounting, usually `G.weight δ`)
* `legs`: the legs of the sequence goal, in order: for each cell, the state policy in force while it
  is the next target, with the cell
* `hlegs`: the policy of every leg charges menu actions only

The result: `RankDecreasingL` for the rank of the first component and `G.seqKernel w legs`. -/
theorem seqKernel_rankDecreasing (hG : G.RankLaw) (w : Move S X → K) (legs : List (Leg S X K))
    (hlegs : ∀ l ∈ legs, l.1.OnMenu G) :
    RankDecreasingL (fun s : X × ℕ => G.rank s.1) (G.seqKernel w legs) := by
  intro s t ht
  unfold seqKernel at ht
  cases hc : legs[s.2]? with
  | none =>
    simp only [hc] at ht
    obtain ⟨w, hw, -⟩ := ht
    simp [FinDist.zero] at hw
  | some st =>
    simp only [hc] at ht
    obtain ⟨m, hm, rfl⟩ := FinDist.charges_map_iff.1 ht
    obtain ⟨hs, hmv, -⟩ :=
      G.moveLawAt_charges (hlegs st (List.mem_of_getElem? hc)) (FinDist.charges_reweight hm)
    show G.rank m.dst < G.rank s.1
    exact hs ▸ hG m hmv

/-- **Defining equation of the waypoint-sequence system** on pairs (state, cells passed)

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states
* `K`: the scalars
* `D`: the type of the laws of waiting times of the game form
* `G`: the event game form
* `[Semiring K]`: the scalars form a semiring
* `hG`: the rank law of `G` (every move lowers the rank)
* `w`: the weight of every move (the metric's discounting, usually `G.weight δ`)
* `legs`: the legs of the sequence goal, in order: for each cell, the state policy in force while it
  is the next target, with the cell
* `hlegs`: the policy of every leg charges menu actions only
* `cont`: the continuation value: `cont x j` at a terminal state `x` when `j` cells are passed
* `s`: the pair (state, number of cells passed)

The result: `V(s) = c(s) + E_{k(s)}[V]` for the solution `V`. -/
theorem seqSolve_eq (hG : G.RankLaw) (w : Move S X → K) (legs : List (Leg S X K))
    (hlegs : ∀ l ∈ legs, l.1.OnMenu G) (cont : X → ℕ → K) (s : X × ℕ) :
    linSolve (fun s : X × ℕ => G.rank s.1) (G.seqConst legs.length cont)
        (G.seqKernel w legs).toKern s
      = G.seqConst legs.length cont s + Meas.expect (G.seqKernel w legs s).toFinsupp
          (linSolve (fun s : X × ℕ => G.rank s.1) (G.seqConst legs.length cont)
            (G.seqKernel w legs).toKern) :=
  linSolve_eq (G.seqKernel_rankDecreasing hG w legs hlegs).toKern _ s

/-- **the capability of a goal label's meaning** (F9: both goal types), under an aiming map: a
reach goal is aimed at as a single cell; a sequence goal has a leg for every cell, under the
lifted policy for that cell; the continuation value does not read the number of cells passed; a
candidate.  In a formula: `reach g ↦ G.gac w (lift (aim g)) g cont`;
`waypoints cells ↦ G.seqCap w [(lift (aim c), c) : c ∈ cells] (x, _ ↦ cont x)`.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states
* `K`: the scalars
* `D`: the type of the laws of waiting times of the game form
* `G`: the event game form
* `[Semiring K]`: the scalars form a semiring
* `w`: the weight of every move (the metric's discounting, usually `G.weight δ`)
* `aim`: the aiming map: `aim c` is the profile in force while the cell `c` is aimed at
* `cont`: the continuation value at terminal states

The result is the function that takes the meaning and the state and gives the capability. -/
noncomputable def capability (w : Move S X → K) (aim : AimPolicy S X K) (cont : X → K) :
    Meaning X → X → K
  | .reach g => G.gac w (G.lift (aim g)) g cont
  | .waypoints cells => G.seqCap w (cells.map fun c => (G.lift (aim c), c)) fun x _ => cont x

end Seq

/-- **Transfer lemma for the waypoint-sequence capability** along a ring homomorphism

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states
* `K`, `L`: the old and the new scalars
* `[Semiring K]`, `[Semiring L]`: both form semirings
* `φ`: the ring homomorphism from `K` to `L`
* `G`: the event game form over `K` (laws of waiting times `WaitLaw K`)
* `w`, `w'`: the weights of the moves over `K` and over `L`
* `hw`: `w'` is the image of `w` under `φ`
* `legs`: the legs of the sequence goal, in order: for each cell, the state policy in force while it
  is the next target, with the cell
* `cont`: the continuation value: `cont x j` at a terminal state `x` when `j` cells are passed
* `x`: the state

The result: the sequence capability of the image (legs and `cont` mapped by `φ`) is `φ` of that of
`G`. -/
theorem seqCap_mapK {K L : Type} [Semiring K] [Semiring L] (φ : K →+* L)
    (G : EventGameForm S X K) {w : Move S X → K} {w' : Move S X → L} (hw : ∀ m, w' m = φ (w m))
    (legs : List (Leg S X K)) (cont : X → ℕ → K) (x : X) :
    (G.mapK φ).seqCap w' (legs.map fun l => (l.1.mapK φ, l.2)) (fun x j => φ (cont x j)) x
      = φ (G.seqCap w legs cont x) := by
  have hc : (G.mapK φ).seqConst (legs.map fun l => (l.1.mapK φ, l.2)).length
        (fun x j => φ (cont x j))
      = fun s => φ (G.seqConst legs.length cont s) := by
    funext s
    simp only [seqConst, isTerminal_mapK, List.length_map]
    split_ifs <;> simp
  have hk : ((G.mapK φ).seqKernel w' (legs.map fun l => (l.1.mapK φ, l.2))).toKern
      = fun s => Meas.mapK φ ((G.seqKernel w legs).toKern s) := by
    funext s
    simp only [FinKernel.toKern, seqKernel, List.getElem?_map]
    cases hcs : legs[s.2]? with
    | none =>
      ext a
      simp [FinDist.zero, FinDist.toFinsupp, FinDist.expect, Meas.mapK]
    | some st =>
      have hwp : (fun m : Move S X => if (G.mapK φ).wp m.e m.y && !st.2 m.dst then (0 : L) else 1)
          = fun m => φ (if G.wp m.e m.y && !st.2 m.dst then 0 else 1) := by
        funext m
        show (if G.wp m.e m.y && !st.2 m.dst then (0 : L) else 1)
          = φ (if G.wp m.e m.y && !st.2 m.dst then 0 else 1)
        cases (G.wp m.e m.y && !st.2 m.dst) <;> simp
      simp only [Option.map_some, G.moveLawAt_mapK φ hw, hwp, ← FinDist.mapK_reweight,
        ← FinDist.mapK_map, FinDist.toFinsupp_mapK]
      rfl
  unfold seqCap
  rw [hc, hk]
  exact linSolve_mapK_scalar φ _ _ _ _

/-- **Transfer lemma for the capability of a goal label's meaning**

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states
* `K`, `L`: the old and the new scalars
* `[Semiring K]`, `[Semiring L]`: both form semirings
* `φ`: the ring homomorphism from `K` to `L`
* `G`: the event game form over `K` (laws of waiting times `WaitLaw K`)
* `w`, `w'`: the weights of the moves over `K` and over `L`
* `hw`: `w'` is the image of `w` under `φ`
* `aim`: the aiming map
* `cont`: the continuation value at terminal states
* `γ`: the meaning of the goal
* `x`: the state

The result: the capability of the image is `φ` of that of `G`. -/
theorem capability_mapK {K L : Type} [Semiring K] [Semiring L] (φ : K →+* L)
    (G : EventGameForm S X K) {w : Move S X → K} {w' : Move S X → L} (hw : ∀ m, w' m = φ (w m))
    (aim : AimPolicy S X K) (cont : X → K) (γ : Meaning X) (x : X) :
    (G.mapK φ).capability w' (fun c => (aim c).mapK φ) (fun x => φ (cont x)) γ x
      = φ (G.capability w aim cont γ x) := by
  cases γ with
  | reach g => exact gac_mapK φ G hw (G.lift (aim g)) g cont x
  | waypoints cells =>
    have h := seqCap_mapK φ G hw (cells.map fun c => (G.lift (aim c), c)) (fun x _ => cont x) x
    rw [List.map_map] at h
    exact h

end EventGameForm

end SafeAgents

import Trial.Levels.Hierarchy

/-!
# Trial: policies over options and the behaviour that they induce (plan task 6.2, Stage 6)

`linValueRepl_macro` (`Trial/Levels/Hierarchy.lean`) shows that the macro form with the inputs
`macroInputs` is exact for a linear metric when ONE option is used at every coarse state.  This
file treats a policy over options: at each coarse decision an option is chosen or drawn, its
refinement is followed until the exit, and then the next option is chosen.

* **The behaviour itself**: `EventGameForm.optionForm`, the fine form with the choice of an option
  as a move of the deciding player and the running option as a memory component of the state;
  `MacroSpec.behaviour`, the state policy of that form that a policy over options induces.
* **Its evaluation by the recursion over exits**: `optionsConst`, `optionsKernel`, `optionsValue`.
* **The hypotheses on the inputs**: `InputsAgree`.
* **The theorem**: `linValueRepl_macro_options`, coarse value with inputs = fine value of the
  induced behaviour, at every retained state.
-/

namespace SafeAgents

section OptionForm

variable {S : GameSig} {X K D Xc C Bc O : Type}

/-- **the signature of the fine form with options**: beside the event types of `S` there is one
more, the choice of an option (`none`), owned by the deciding player `who`.  Its actions are the
options (`Sum.inr o`), its menu is the list `opts`; the actions of `S` are `Sum.inl a`.  An
information state is a fine one (`Sum.inl`, while an option runs) or a coarse one (`Sum.inr`,
where an option is chosen), so that the choice reads what the macro model lets it read.

* `S`: the fine signature
* `who`: the player who chooses the option
* `Bc`: the coarse information states
* `O`: the options
* `[DecidableEq Bc]`, `[DecidableEq O]`: as a signature asks
* `opts`: the menu of options

The result is a signature with the movers of `S`. -/
def optionSig (S : GameSig) (who : S.M) (Bc O : Type) [DecidableEq Bc] [DecidableEq O]
    (opts : List O) : GameSig where
  M := S.M
  E := Option S.E
  B := S.B ⊕ Bc
  A := S.A ⊕ O
  kind := S.kind
  owner e := e.elim who S.owner
  menu e b := match e, b with
    | none, .inr _ => opts.map .inr
    | some e, .inl b => (S.menu e b).map .inl
    | _, _ => []

variable [DecidableEq C] [DecidableEq Bc] [DecidableEq O]

/-- the fine move that a move of the fine form with options carries out: `none` for the choice of
an option (and for a pair of an event type and an action that do not belong together).

* `S`: the fine signature
* `X`: the fine states
* `C`, `Bc`, `O`: the cells that end an option, the coarse information states and the options
* `[DecidableEq Bc]`, `[DecidableEq O]`: as in `optionSig`
* `who`: the player who chooses the option
* `opts`: the menu of options
* `m`: the move of the fine form with options

The result is `some (x, e, y, a, x′)`, a move of `S` on `X`, or `none`. -/
def Move.fineOf {who : S.M} {opts : List O}
    (m : Move (optionSig S who Bc O opts) (X × Option (O × C))) : Option (Move S X) :=
  match (show Option S.E from m.e), (show S.A ⊕ O from m.a) with
  | some e, .inl a => some ⟨m.src.1, e, m.y.1, a, m.dst.1⟩
  | _, _ => none

/-- **the fine form with options**: the model in which a policy over options is a policy.  A state
is a fine state with a memory: `none` where an option is to be chosen, `some (o, c)` while the
option `o` runs that was chosen in the cell `c`.  At `(x, none)`, if `x` is not terminal, the
deciding player chooses an option `o`; this takes no time, is no waypoint and leads to
`(x, some (o, cell of x))`.  While `o` runs, the moves are those of `G`; a move that lands in
another cell than `c`, or in a terminal state, ends the option (the memory becomes `none`), as in
`exitKernel`.  The options are not reconsidered before they end; this is what the macro model
forbids (plan Section 5.8).

* `S`: the fine signature
* `X`: the fine states
* `K`: the scalars
* `D`: the laws of waiting times
* `Xc`: the coarse states
* `C`, `Bc`, `O`: the cells that end an option, the coarse information states and the options
* `[DecidableEq C]`: the comparison of the cells
* `[DecidableEq Bc]`, `[DecidableEq O]`: as in `optionSig`
* `[One K]`: the weight 1 of the choice
* `[NoWait D]`: the law of no wait, the time that the choice takes
* `G`: the fine form
* `M`: the data of the elimination, of which the options, the cells, the terminal fine states, the
  deciding player and its information are read (not the refinements)

The result is a form over `optionSig` on the fine states with the memory. -/
def EventGameForm.optionForm [One K] [NoWait D] (G : EventGameForm S X K D)
    (M : MacroSpec S X K Xc C Bc O) :
    EventGameForm (optionSig S M.who Bc O M.opts) (X × Option (O × C)) K D where
  info i z := match z.2 with
    | none => .inr (M.infoC i (M.p z.1))
    | some _ => .inl (G.info i z.1)
  pre z := match z.2 with
    | none => if G.isTerminal z.1 then FinDist.zero else FinDist.pure (none, z)
    | some r => (G.pre z.1).map fun q => (some q.1, (q.2, some r))
  land e z a := match (show Option S.E from e), z.2, (show S.A ⊕ O from a) with
    | none, none, .inr o => FinDist.pure (z.1, some (o, M.cellOf z.1))
    | some e, some r, .inl a => (G.land e z.1 a).map fun x' =>
        (x', if M.cellOf x' = r.2 ∧ M.term x' = false then some r else none)
    | _, _, _ => FinDist.zero
  hold m := (m.fineOf).elim NoWait.noWait G.hold
  wp e z := (show Option S.E from e).elim false fun e => G.wp e z.1
  rank z := match z.2 with
    | none => 2 * G.rank z.1 + 1
    | some _ => 2 * G.rank z.1

/-- **the behaviour that a policy over options induces**, as a state policy of the fine form with
options: where an option is to be chosen, it is drawn by the coarse policy, which reads the coarse
state only; while the option `o` runs, all movers follow its refinement.

* `S`: the fine signature
* `X`: the fine states
* `K`: the scalars
* `Xc`: the coarse states
* `C`, `Bc`, `O`: the cells that end an option, the coarse information states and the options
* `[DecidableEq Bc]`, `[DecidableEq O]`: as in `optionSig`
* `M`: the data of the elimination, of which the refinements and the state map are read
* `σc`: the coarse state policy, a law over options at each coarse state

The result is a state policy of `G.optionForm M`, for every fine form `G`. -/
def MacroSpec.behaviour (M : MacroSpec S X K Xc C Bc O)
    (σc : StatePolicy (macroSig S M.who Bc O M.opts) Xc K) :
    StatePolicy (optionSig S M.who Bc O M.opts) (X × Option (O × C)) K := fun e z =>
  match (show Option S.E from e), z.2 with
  | none, none => (show FinDist K O from σc () (M.p z.1)).map .inr
  | some e, some r => (M.refine r.1 e z.1).map .inl
  | _, _ => FinDist.zero

end OptionForm

section Exactness

variable {S : GameSig} {X K V Xc C Bc O : Type} [Field K] [DecidableEq C] [DecidableEq Bc]
  [DecidableEq O] [AddCommMonoid V] [Module K V]

/-- **the inputs at a coarse state are the data of its retained fine states**, for one linear
metric and every option: the named hypothesis under which the macro model is exact for the metric.
The inputs `macroInputs` are means over the cell weights of the coarse state; the property asks
that at every retained state `y` the mean is the value at `y`.  It holds in particular when the
cell weight of `p y` is the point mass at `y` (`InputsAgree.of_pure`), and when the data do not
depend on the state within the cell (exact lumping).

* `S`: the fine signature
* `X`: the fine states
* `K`, `V`: the scalars and the values
* `Xc`, `C`, `Bc`, `O`: the coarse states, the cells that end an option, the coarse information
  states and the options
* `[Field K]`, `[DecidableEq C]`, `[DecidableEq Bc]`, `[DecidableEq O]`: as in `macroInputs`
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the fine form
* `M`: the data of the elimination
* `w`: the weight of each fine move (the metric's discounting)
* `cm`: the contribution of each fine move
* `κ`: the factor of each fine move on the value of its landing state
* `cont`: the continuation value at the terminal fine states
* `ret`: the retained fine states, those at which an option can start or end

The result is a proposition, the conjunction of the five fields. -/
structure InputsAgree (G : EventGameForm S X K) (M : MacroSpec S X K Xc C Bc O)
    (w : Move S X → K) (cm : Move S X → V) (κ : Move S X → K) (cont : X → V) (ret : X → Prop) :
    Prop where
  /-- the exits of every option from a retained state are retained -/
  exits : ∀ y, ret y → ∀ o ∈ M.opts, ∀ y' ∈ (exitKernel G.rank
    (G.linKernel (M.refine o) fun m => w m * κ m).toKern M.cellOf M.term y).support, ret y'
  /-- what the metric collects along the stretch of an option has at `y` the mean of the cell -/
  const : ∀ y, ret y → G.isTerminal y = false → ∀ o ∈ M.opts,
    (M.μ (M.p y)).expect (fun y' => elimConst G.rank
      (G.linConst (M.refine o) (fun m => w m • cm m) cont)
      (G.linKernel (M.refine o) fun m => w m * κ m).toKern (exitSet M.cellOf M.term y') y')
    = elimConst G.rank (G.linConst (M.refine o) (fun m => w m • cm m) cont)
      (G.linKernel (M.refine o) fun m => w m * κ m).toKern (exitSet M.cellOf M.term y) y
  /-- the coarse image of the weighted exit law of an option has at `y` the mean of the cell -/
  kern : ∀ y, ret y → G.isTerminal y = false → ∀ o ∈ M.opts,
    Meas.bind (M.μ (M.p y)).toFinsupp (fun y' => Meas.map M.p (exitKernel G.rank
      (G.linKernel (M.refine o) fun m => w m * κ m).toKern M.cellOf M.term y'))
    = Meas.map M.p (exitKernel G.rank (G.linKernel (M.refine o) fun m => w m * κ m).toKern
      M.cellOf M.term y)
  /-- the coarse model ends at the image of a retained state exactly if the fine one ends there -/
  term : ∀ y, ret y → M.termC (M.p y) = G.isTerminal y
  /-- at a terminal retained state the continuation has the mean of the cell -/
  bound : ∀ y, ret y → G.isTerminal y = true → (M.μ (M.p y)).expect cont = cont y

variable [DecidableEq K] [DecidableEq Xc]

/-- **the macro model is exact for policies over its options** (plan task 6.2; ruling 16): with
the inputs `macroInputs`, the coarse value of a linear metric under the policy over options `σc`
is, at every retained fine state `y`, the value of the metric under the behaviour that `σc`
induces on the fine form with options, from `y` with an option to be chosen.  The metric reads the
fine moves as before; the choice of an option has weight 1, contributes 0 and passes the factor 1.

* `S`: the fine signature
* `X`: the fine states
* `K`, `V`: the scalars and the values
* `Xc`, `C`, `Bc`, `O`: the coarse states, the cells that end an option, the coarse information
  states and the options
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq C]`, `[DecidableEq Xc]`, `[DecidableEq Bc]`,
  `[DecidableEq O]`: as in `macroForm`
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the fine form
* `M`: the data of the elimination
* `w`: the weight of each fine move (the metric's discounting)
* `cm`: the contribution of each fine move
* `κ`: the factor of each fine move on the value of its landing state
* `cont`: the continuation value at the terminal fine states
* `σc`: the policy over options, a law over options at each coarse state
* `hG`: the rank law of `G`
* `hopt`: the refinement of every option charges menu actions only
* `hσc`: `σc` charges listed options only
* `hc`: the coarse kernel with the inputs lowers the coarse rank
* `ret`: the retained fine states
* `hI`: at the retained states the inputs are the fine data
* `y`: the fine state
* `hy`: `y` is retained

The result is the equation of the coarse value at `p y` and the fine value at `(y, none)`. -/
theorem linValueRepl_macro_options (G : EventGameForm S X K) (M : MacroSpec S X K Xc C Bc O)
    (w : Move S X → K) (cm : Move S X → V) (κ : Move S X → K) (cont : X → V)
    (σc : StatePolicy (macroSig S M.who Bc O M.opts) Xc K)
    (hG : G.RankLaw) (hopt : ∀ o, (M.refine o).OnMenu G) (hσc : σc.OnMenu (G.macroForm M))
    (hc : RankDecreasing M.rankC ((G.macroForm M).replKernel (fun _ => 1)
      (macroInputs G M w cm κ cont) σc (fun _ => 1)).toKern)
    (ret : X → Prop) (hI : InputsAgree G M w cm κ cont ret) (y : X) (hy : ret y) :
    (G.macroForm M).linValueRepl (fun _ => 1) (macroInputs G M w cm κ cont) σc
        (fun _ => 0) (fun _ => 1) (M.p y)
      = (G.optionForm M).linValue (fun m => m.fineOf.elim 1 w) (M.behaviour σc)
          (fun m => m.fineOf.elim 0 cm) (fun m => m.fineOf.elim 1 κ) (fun z => cont z.1)
          (y, none) := by
  sorry

end Exactness

end SafeAgents

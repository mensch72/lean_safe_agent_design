import SafeAgents.Levels.HierarchyOptionsExact

/-!
# Options that end by themselves: the model with a mark

In the library an option ends as soon as the state leaves the cell in which it was chosen.  Here
each option has a rule of its own: `ends o y x'` is the chance that option `o` ends when the state
goes from `y` to `x'`.  Where the play ends every option ends.

This file puts the running option into the actions and a mark into the state, which changes whenever
an option ends (`form`, `spec`).  This gives a model of the present kind.  What an option brings
until it ends (`stopConst`) and the law of the state in which it ends (`stopKernel`) are solutions
of linear equations on the original states, and `coarseValue` is the coarse value that they give.
The theorem is in `Trial/Levels/VersionsStopping.lean`.
-/

namespace SafeAgents

namespace StopRule

variable {S : GameSig} {X K V Xc C Bc O : Type}

section Defs

variable [Field K] [DecidableEq O]

/-- The chance that a running option ends with a step: 1 where the play ends, else by its rule.

* `S`, `X`, `K`, `Xc`, `C`, `Bc`, `O`: the signature, the states, the scalars, the coarse states,
  the cells of the present version, what is known in the coarse states and the options
* `[Field K]`: the arithmetic of the scalars
* `M`: the coarse model
* `ends`: the rule of each option
* `o`: the option
* `y`, `x'`: the states before and after the step

The result is a number. -/
def chance (M : MacroSpec S X K Xc C Bc O) (ends : O → X → X → K) (o : O) (y x' : X) : K :=
  if M.term x' then 1 else ends o y x'

/-- The signature in which each action comes with the name of the running option.

* `O`: the options
* `[DecidableEq O]`: options can be compared
* `S`: the original signature
* `opts`: the options

The result is a signature. -/
def sig (S : GameSig) (opts : List O) : GameSig where
  M := S.M
  E := S.E
  B := S.B
  A := S.A × O
  kind := S.kind
  owner := S.owner
  menu e b := (S.menu e b).product opts

/-- The original move, without option and mark.

* `S`, `X`, `O`: the signature, the states and the options
* `[DecidableEq O]`: options can be compared
* `opts`: the options on the list
* `m`: the move with option and mark

The result is a move of the original model. -/
def under {opts : List O} (m : Move (sig S opts) (X × Bool)) : Move S X :=
  ⟨m.src.1, m.e, m.y.1, (show S.A × O from m.a).1, m.dst.1⟩

/-- **The model with a mark that changes whenever an option ends.**

* `S`, `X`, `K`, `Xc`, `C`, `Bc`, `O`: the signature, the states, the scalars, the coarse states,
  the cells of the present version, what is known in the coarse states and the options
* `[Field K]`: the arithmetic of the scalars
* `[DecidableEq O]`: options can be compared
* `G`: the original model
* `M`: the coarse model
* `ends`: the rule of each option

The result is a model whose states are pairs of a state and the mark. -/
def form (G : EventGameForm S X K) (M : MacroSpec S X K Xc C Bc O) (ends : O → X → X → K) :
    EventGameForm (sig S M.opts) (X × Bool) K where
  info i z := G.info i z.1
  pre z := (G.pre z.1).map fun q => (q.1, (q.2, z.2))
  land e y a := (G.land e y.1 (show S.A × O from a).1).bind fun x' =>
    ⟨[((x', y.2), 1 - chance M ends (show S.A × O from a).2 y.1 x'),
      ((x', !y.2), chance M ends (show S.A × O from a).2 y.1 x')]⟩
  hold m := G.hold (under m)
  wp e y := G.wp e y.1
  rank z := G.rank z.1

/-- The coarse model of the model with a mark: the mark is the cell, so an option ends when it
changes.

* `S`, `X`, `K`, `Xc`, `C`, `Bc`, `O`: the signature, the states, the scalars, the coarse states,
  the cells of the present version, what is known in the coarse states and the options
* `[DecidableEq O]`: options can be compared
* `M`: the original coarse model; its cells are not used

The result is a coarse model whose states are pairs of a coarse state and the mark. -/
def spec (M : MacroSpec S X K Xc C Bc O) :
    MacroSpec (sig S M.opts) (X × Bool) K (Xc × Bool) Bool Bc O where
  who := M.who
  opts := M.opts
  refine o e z := if o ∈ M.opts then (M.refine o e z.1).map fun a => (a, o) else FinDist.zero
  cellOf z := z.2
  term z := M.term z.1
  p z := (M.p z.1, z.2)
  μ z := (M.μ z.1).map fun y => (y, z.2)
  infoC i z := M.infoC i z.1
  termC z := M.termC z.1
  rankC z := M.rankC z.1

variable (G : EventGameForm S X K) (M : MacroSpec S X K Xc C Bc O) (ends : O → X → X → K)
  (w κ : Move S X → K)

/-- Where a step under an option leads if the option goes on, weighted.

* `S`, `X`, `K`, `Xc`, `C`, `Bc`, `O`: the signature, the states, the scalars, the coarse states,
  the cells of the present version, what is known in the coarse states and the options
* `[Field K]`: the arithmetic of the scalars
* `G`, `M`, `ends`: the model, the coarse model and the rules
* `w`, `κ`: the weight of a move and its factor on what follows
* `o`: the option

The result is a kernel on the states. -/
noncomputable def goOn (o : O) : Kern K X X :=
  (G.linKernel (M.refine o) fun m => w m * κ m * (1 - chance M ends o m.y m.dst)).toKern

/-- Where a step under an option leads if the option ends with it, weighted.

* `S`, `X`, `K`, `Xc`, `C`, `Bc`, `O`: the signature, the states, the scalars, the coarse states,
  the cells of the present version, what is known in the coarse states and the options
* `[Field K]`: the arithmetic of the scalars
* `G`, `M`, `ends`: the model, the coarse model and the rules
* `w`, `κ`: the weight of a move and its factor on what follows
* `o`: the option

The result is a kernel on the states. -/
noncomputable def stopAt (o : O) : Kern K X X :=
  (G.linKernel (M.refine o) fun m => w m * κ m * chance M ends o m.y m.dst).toKern

/-- **The law of the state in which an option ends**, weighted: it ends with the next step, or it
goes on and ends later.

* `S`, `X`, `K`, `Xc`, `C`, `Bc`, `O`: the signature, the states, the scalars, the coarse states,
  the cells of the present version, what is known in the coarse states and the options
* `[Field K]`: the arithmetic of the scalars
* `G`, `M`, `ends`: the model, the coarse model and the rules
* `w`, `κ`: the weight of a move and its factor on what follows
* `o`: the option

The result is a kernel on the states. -/
noncomputable def stopKernel (o : O) : Kern K X X :=
  linSolve G.rank (stopAt G M ends w κ o) (goOn G M ends w κ o)

variable [AddCommMonoid V] [Module K V] (cm : Move S X → V) (cont : X → V)

/-- **What an option brings until it ends.**

* `S`, `X`, `K`, `V`, `Xc`, `C`, `Bc`, `O`: the signature, the states, the scalars, the values, the
  coarse states, the cells of the present version, what is known in the coarse states and the
  options
* `[Field K]`: the arithmetic of the scalars
* `[AddCommMonoid V]`: values can be added
* `[Module K V]`: and multiplied by scalars
* `G`, `M`, `ends`: the model, the coarse model and the rules
* `w`, `κ`: the weight of a move and its factor on what follows
* `cm`: what a move brings
* `cont`: the value where the play ends
* `o`: the option

The result is a function of the state in which the option starts. -/
noncomputable def stopConst (o : O) : X → V :=
  linSolve G.rank (G.linConst (M.refine o) (fun m => w m • cm m) cont) (goOn G M ends w κ o)

/-- **The coarse value of a policy over options**, from what the options bring and where they end.

* `S`, `X`, `K`, `V`, `Xc`, `C`, `Bc`, `O`: the signature, the states, the scalars, the values, the
  coarse states, the cells of the present version, what is known in the coarse states and the
  options
* `[Field K]`: the arithmetic of the scalars
* `[AddCommMonoid V]`: values can be added
* `[Module K V]`: and multiplied by scalars
* `G`, `M`, `ends`: the model, the coarse model and the rules
* `w`, `κ`: the weight of a move and its factor on what follows
* `cm`: what a move brings
* `cont`: the value where the play ends
* `law`: the law of the next option for each coarse state

The result is a function of the coarse state. -/
noncomputable def coarseValue (law : Xc → FinDist K O) : Xc → V :=
  linSolve M.rankC
    (fun xc => if M.termC xc then (M.μ xc).expect cont else
      (law xc).expect fun o => (M.μ xc).expect (stopConst G M ends w κ cm cont o))
    fun xc => if M.termC xc then 0 else Meas.bind (law xc).toFinsupp fun o =>
      Meas.bind (M.μ xc).toFinsupp fun y => Meas.map M.p (stopKernel G M ends w κ o y)

/-- **The options look the same from all fine states of a coarse state**, at the states `ret` in
which options may start.

* `S`, `X`, `K`, `V`, `Xc`, `C`, `Bc`, `O`: the signature, the states, the scalars, the values, the
  coarse states, the cells of the present version, what is known in the coarse states and the
  options
* `[Field K]`: the arithmetic of the scalars
* `[AddCommMonoid V]`: values can be added
* `[Module K V]`: and multiplied by scalars
* `G`, `M`, `ends`: the model, the coarse model and the rules
* `w`, `κ`: the weight of a move and its factor on what follows
* `cm`: what a move brings
* `cont`: the value where the play ends
* `ret`: the states in which options may start -/
structure Agree (ret : X → Prop) : Prop where
  /-- Options end in such states. -/
  exits : ∀ y, ret y → ∀ o ∈ M.opts, ∀ y' ∈ (stopKernel G M ends w κ o y).support, ret y'
  /-- What an option brings is the same from the weights of the coarse state. -/
  const : ∀ y, ret y → G.isTerminal y = false → ∀ o ∈ M.opts,
    (M.μ (M.p y)).expect (stopConst G M ends w κ cm cont o) = stopConst G M ends w κ cm cont o y
  /-- The law of the next coarse state is the same from the weights of the coarse state. -/
  kern : ∀ y, ret y → G.isTerminal y = false → ∀ o ∈ M.opts,
    Meas.bind (M.μ (M.p y)).toFinsupp (fun y' => Meas.map M.p (stopKernel G M ends w κ o y'))
      = Meas.map M.p (stopKernel G M ends w κ o y)
  /-- Where the play ends, the weights give the value of the end. -/
  bound : ∀ y, ret y → G.isTerminal y = true → (M.μ (M.p y)).expect cont = cont y
  /-- The play ends in a coarse state where it ends in the fine one. -/
  term : ∀ y, ret y → M.termC (M.p y) = G.isTerminal y

/-- An option that starts in the first state can end in the second.

* `S`, `X`, `K`, `Xc`, `C`, `Bc`, `O`: the signature, the states, the scalars, the coarse states,
  the cells of the present version, what is known in the coarse states and the options
* `[Field K]`: the arithmetic of the scalars
* `G`, `M`, `ends`: the model, the coarse model and the rules
* `o`: the option -/
inductive CanEnd (o : O) : X → X → Prop
  /-- It can end with the next step.

  * `x`, `x'`: the states before and after this step (implicit)
  * `q`, `a`: the event that comes next with the state just before it, and the action (implicit)
  * `hq`, `ha`, `hx`: this event, this action and this next state are possible
  * `he`: the option may end there -/
  | now {x x' : X} {q : S.E × X} {a : S.A} (hq : (G.pre x).Charges q)
      (ha : (M.refine o q.1 q.2).Charges a) (hx : (G.land q.1 q.2 a).Charges x')
      (he : chance M ends o q.2 x' ≠ 0) : CanEnd o x x'
  /-- It can go on after the next step and end later.

  * `x`, `x'`, `z`: the state now, the one after the next step, and the one where the option ends
    (implicit)
  * `q`, `a`: the event that comes next with the state just before it, and the action (implicit)
  * `hq`, `ha`, `hx`: this event, this action and this next state are possible
  * `hg`: the option may go on there
  * `hz`: from there it can end in `z` -/
  | later {x x' z : X} {q : S.E × X} {a : S.A} (hq : (G.pre x).Charges q)
      (ha : (M.refine o q.1 q.2).Charges a) (hx : (G.land q.1 q.2 a).Charges x')
      (hg : chance M ends o q.2 x' ≠ 1) (hz : CanEnd o x' z) : CanEnd o x z

end Defs

end StopRule

end SafeAgents

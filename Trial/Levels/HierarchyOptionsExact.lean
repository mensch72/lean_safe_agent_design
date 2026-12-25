import Trial.Levels.HierarchyOptions

/-!
# Trial: the macro model is exact for policies over its options (plan task 6.2, Stage 6)

The proof has two steps, with the recursion over exits between them.

* **The recursion over exits**: `optionsConst`, `optionsKernel`, `optionsValue` (at a retained
  state an option is drawn; its eliminated constant is collected; at its exit the next option is
  drawn), with the defining equation `optionsValue_eq`.
* **The recursion is the value of the behaviour**: `linValue_optionForm`, for every fine form with
  the rank law, without a hypothesis on the cells.
* **The coarse value is the recursion** at the retained states: `linValueRepl_macro_optionsValue`,
  under `InputsAgree`.
* **The theorem**: `linValueRepl_macro_options`.
-/

namespace SafeAgents

section Recursion

variable {S : GameSig} {X K D V Xc C Bc O : Type}

/-- **one step of a linear metric, written out**: the constant plus the kernel applied to a value
`v` of the landing states is an expectation over the draw, the action and the landing state.

* `S`: the signature
* `X`: the states
* `K`, `V`: the scalars and the values
* `D`: the laws of waiting times
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `G`: the form
* `σ`: the state policy
* `cm`: the contribution of each move
* `κ`: the factor of each move
* `cont`: the continuation value at terminal states
* `v`: the value of the landing states
* `x`: the state

The result is `c(x) + E_{k(x)}[v] = [x terminal] cont x + E[cm m + κ m • v m.dst]`, with the
expectation over the moves `m` from `x` written as three nested sums. -/
theorem EventGameForm.linConst_add_expect [Semiring K] [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (cm : Move S X → V) (κ : Move S X → K)
    (cont : X → V) (v : X → V) (x : X) :
    G.linConst σ cm cont x + Meas.expect ((G.linKernel σ κ).toKern x) v
      = (if G.isTerminal x then cont x else 0)
        + (G.pre x).expect fun q => (σ q.1 q.2).expect fun a => (G.land q.1 q.2 a).expect fun x' =>
            cm ⟨x, q.1, q.2, a, x'⟩ + κ ⟨x, q.1, q.2, a, x'⟩ • v x' := by
  simp only [EventGameForm.linConst, EventGameForm.linKernel, EventGameForm.moveLaw,
    FinKernel.toKern, FinDist.expect_toFinsupp, FinDist.expect_map, FinDist.expect_reweight,
    FinDist.expect_bind, add_assoc, ← FinDist.expect_add_fun]

variable [Semiring K] [AddCommMonoid V] [Module K V] [DecidableEq C]

/-- **the constant of the recursion over exits**: at a terminal state the continuation, else the
mean over the option drawn of what the metric collects until that option ends.

* `S`: the fine signature
* `X`: the fine states
* `K`, `V`: the scalars and the values
* `D`: the laws of waiting times
* `Xc`, `C`, `Bc`, `O`: the coarse states, the cells that end an option, the coarse information
  states and the options
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `[DecidableEq C]`: the comparison of the cells
* `G`: the fine form
* `M`: the data of the elimination
* `w`: the weight of each fine move (the metric's discounting)
* `cm`: the contribution of each fine move
* `κ`: the factor of each fine move on the value of its landing state
* `cont`: the continuation value at the terminal fine states
* `law`: the law of the option at each coarse state
* `y`: the fine state at which an option is chosen

The result is an element of `V`. -/
noncomputable def optionsConst (G : EventGameForm S X K D) (M : MacroSpec S X K Xc C Bc O)
    (w : Move S X → K) (cm : Move S X → V) (κ : Move S X → K) (cont : X → V)
    (law : Xc → FinDist K O) (y : X) : V :=
  if G.isTerminal y then cont y else (law (M.p y)).expect fun o =>
    elimConst G.rank (G.linConst (M.refine o) (fun m => w m • cm m) cont)
      (G.linKernel (M.refine o) fun m => w m * κ m).toKern (exitSet M.cellOf M.term y) y

/-- **the kernel of the recursion over exits**: from a state that is not terminal, the mixture of
the weighted exit laws over the option drawn.

* `S`: the fine signature
* `X`: the fine states
* `K`: the scalars
* `D`: the laws of waiting times
* `Xc`, `C`, `Bc`, `O`: the coarse states, the cells that end an option, the coarse information
  states and the options
* `[Semiring K]`: the scalars form a semiring
* `[DecidableEq C]`: the comparison of the cells
* `G`: the fine form
* `M`: the data of the elimination
* `w`: the weight of each fine move (the metric's discounting)
* `κ`: the factor of each fine move on the value of its landing state
* `law`: the law of the option at each coarse state

The result is a kernel on the fine states. -/
noncomputable def optionsKernel (G : EventGameForm S X K D) (M : MacroSpec S X K Xc C Bc O)
    (w κ : Move S X → K) (law : Xc → FinDist K O) : Kern K X X := fun y =>
  if G.isTerminal y then 0 else Meas.bind (law (M.p y)).toFinsupp fun o =>
    exitKernel G.rank (G.linKernel (M.refine o) fun m => w m * κ m).toKern M.cellOf M.term y

/-- **the value of a policy over options by the recursion over exits**: draw an option, collect
until it ends, and go on from the state of its exit with the next option.  This evaluates the
policy without describing the process that it induces; `linValue_optionForm` shows that it is the
value of that process.

* `S`: the fine signature
* `X`: the fine states
* `K`, `V`: the scalars and the values
* `D`: the laws of waiting times
* `Xc`, `C`, `Bc`, `O`: the coarse states, the cells that end an option, the coarse information
  states and the options
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `[DecidableEq C]`: the comparison of the cells
* `G`: the fine form
* `M`: the data of the elimination
* `w`: the weight of each fine move (the metric's discounting)
* `cm`: the contribution of each fine move
* `κ`: the factor of each fine move on the value of its landing state
* `cont`: the continuation value at the terminal fine states
* `law`: the law of the option at each coarse state

The result is a function from the fine states to `V`. -/
noncomputable def optionsValue (G : EventGameForm S X K D) (M : MacroSpec S X K Xc C Bc O)
    (w : Move S X → K) (cm : Move S X → V) (κ : Move S X → K) (cont : X → V)
    (law : Xc → FinDist K O) : X → V :=
  linSolve G.rank (optionsConst G M w cm κ cont law) (optionsKernel G M w κ law)

/-- where the recursion over exits goes on from `y`: `y` is not terminal, and the state is a
charged exit of an option that the law charges.

* `S`: the fine signature
* `X`: the fine states
* `K`: the scalars
* `D`: the laws of waiting times
* `Xc`, `C`, `Bc`, `O`: the coarse states, the cells that end an option, the coarse information
  states and the options
* `[Semiring K]`: the scalars form a semiring
* `[DecidableEq C]`: the comparison of the cells
* `G`: the fine form
* `M`: the data of the elimination
* `w`, `κ`: the weight and the factor of each fine move
* `law`: the law of the option at each coarse state
* `y`, `y'`: the state at which an option is chosen, and the next such state
* `hy`: `y'` has non-zero weight under `optionsKernel G M w κ law y`

The result is that `y` is not terminal and that an option charged by the law at `p y` has `y'`
among the states charged by its weighted exit law from `y`. -/
theorem mem_support_optionsKernel (G : EventGameForm S X K D) (M : MacroSpec S X K Xc C Bc O)
    (w κ : Move S X → K) (law : Xc → FinDist K O) {y y' : X}
    (hy : y' ∈ (optionsKernel G M w κ law y).support) :
    G.isTerminal y = false ∧ ∃ o, (law (M.p y)).Charges o ∧ y' ∈ (exitKernel G.rank
      (G.linKernel (M.refine o) fun m => w m * κ m).toKern M.cellOf M.term y).support := by
  unfold optionsKernel at hy
  split_ifs at hy with ht
  · simp at hy
  · refine ⟨by simpa using ht, ?_⟩
    rw [Finsupp.mem_support_iff, Meas.bind_apply, Meas.expect, Finsupp.sum] at hy
    obtain ⟨o, ho, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    exact ⟨o, FinDist.charges_of_mem_support ho,
      Finsupp.mem_support_iff.2 fun h0 => hne (by rw [h0, smul_zero])⟩

/-- the kernel of the recursion over exits lowers the rank.

* `S`: the fine signature
* `X`: the fine states
* `K`: the scalars
* `D`: the laws of waiting times
* `Xc`, `C`, `Bc`, `O`: the coarse states, the cells that end an option, the coarse information
  states and the options
* `[Semiring K]`: the scalars form a semiring
* `[DecidableEq C]`: the comparison of the cells
* `G`: the fine form
* `M`: the data of the elimination
* `hG`: the rank law of `G`
* `hopt`: the refinement of every option charges menu actions only
* `w`, `κ`: the weight and the factor of each fine move
* `law`: the law of the option at each coarse state

The result is `RankDecreasing G.rank (optionsKernel G M w κ law)`. -/
theorem optionsKernel_rankDecreasing (G : EventGameForm S X K D) (M : MacroSpec S X K Xc C Bc O)
    (hG : G.RankLaw) (hopt : ∀ o, (M.refine o).OnMenu G) (w κ : Move S X → K)
    (law : Xc → FinDist K O) : RankDecreasing G.rank (optionsKernel G M w κ law) := by
  intro y y' hy
  obtain ⟨-, o, -, ho⟩ := mem_support_optionsKernel G M w κ law hy
  exact (elimKernel_support (exitSet M.cellOf M.term y)
    (G.linKernel_rankDecreasing hG (M.refine o) (hopt o) fun m => w m * κ m).toKern y y' ho).2

/-- **the defining equation of the recursion over exits**: at a terminal state the continuation,
else the mean over the option drawn of the value of its run, with the recursion itself as the
value of the exits.

* `S`: the fine signature
* `X`: the fine states
* `K`, `V`: the scalars and the values
* `D`: the laws of waiting times
* `Xc`, `C`, `Bc`, `O`: the coarse states, the cells that end an option, the coarse information
  states and the options
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `[DecidableEq C]`: the comparison of the cells
* `G`: the fine form
* `M`: the data of the elimination
* `hG`: the rank law of `G`
* `hopt`: the refinement of every option charges menu actions only
* `w`: the weight of each fine move (the metric's discounting)
* `cm`: the contribution of each fine move
* `κ`: the factor of each fine move on the value of its landing state
* `cont`: the continuation value at the terminal fine states
* `law`: the law of the option at each coarse state
* `y`: the fine state at which an option is chosen

The result is the equation of `optionsValue … y` with the mean of `runValue` over the options. -/
theorem optionsValue_eq (G : EventGameForm S X K D) (M : MacroSpec S X K Xc C Bc O)
    (hG : G.RankLaw) (hopt : ∀ o, (M.refine o).OnMenu G) (w : Move S X → K) (cm : Move S X → V)
    (κ : Move S X → K) (cont : X → V) (law : Xc → FinDist K O) (y : X) :
    optionsValue G M w cm κ cont law y
      = if G.isTerminal y then cont y else (law (M.p y)).expect fun o =>
          runValue G.rank (G.linConst (M.refine o) (fun m => w m • cm m) cont)
            (G.linKernel (M.refine o) fun m => w m * κ m).toKern
            (runSet M.cellOf M.term (M.cellOf y)) (optionsValue G M w cm κ cont law) y := by
  conv_lhs => rw [optionsValue, linSolve_eq (optionsKernel_rankDecreasing G M hG hopt w κ law)]
  unfold optionsConst optionsKernel
  split_ifs with ht
  · rw [Meas.expect_zero, add_zero]
  · rw [Meas.expect_bind, FinDist.expect_toFinsupp, ← FinDist.expect_add_fun]
    rfl

/-- **a step of the fine form with options where an option is chosen**: nothing at a terminal
state, else one draw of the policy over options, whose move leads to the same fine state with the
option running.

* `S`: the fine signature
* `X`: the fine states
* `K`, `V`: the scalars and the values
* `D`: the laws of waiting times
* `Xc`, `C`, `Bc`, `O`: the coarse states, the cells that end an option, the coarse information
  states and the options
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `[DecidableEq C]`, `[DecidableEq Bc]`, `[DecidableEq O]`, `[NoWait D]`: as in `optionForm`
* `G`: the fine form
* `M`: the data of the elimination
* `knows`: the movers who know which option runs
* `σc`: the policy over options
* `F`: a function of the moves
* `x`: the fine state

The result is the equation of the sum of `F` over the draw, the action and the landing state from
`(x, none)` and the mean of `F` over the choices of an option. -/
theorem optionForm_expect_none [DecidableEq Bc] [DecidableEq O] [NoWait D]
    (G : EventGameForm S X K D) (M : MacroSpec S X K Xc C Bc O) (knows : S.M → Bool)
    (σc : StatePolicy (macroSig S M.who Bc O M.opts) Xc K)
    (F : Move (optionSig S M.who Bc O M.opts) (X × Option (O × C)) → V) (x : X) :
    ((G.optionForm M knows).pre (x, none)).expect (fun q => (M.behaviour σc q.1 q.2).expect fun a =>
        ((G.optionForm M knows).land q.1 q.2 a).expect fun z => F ⟨(x, none), q.1, q.2, a, z⟩)
      = if G.isTerminal x then 0 else (show FinDist K O from σc () (M.p x)).expect fun o =>
          F ⟨(x, none), none, (x, none), .inr o, (x, some (o, M.cellOf x))⟩ := by
  by_cases ht : G.isTerminal x = true
  · have hp : (G.optionForm M knows).pre (x, none) = FinDist.zero := by
      simp [EventGameForm.optionForm, ht]
    rw [hp, FinDist.expect_zero, ite_eq_left ht]
  · have hp : (G.optionForm M knows).pre (x, none) = FinDist.pure ((none : Option S.E), (x, none)) :=
      ite_eq_right ht
    rw [hp, ite_eq_right ht]
    refine (FinDist.expect_pure _ _).trans ((FinDist.expect_map _ _ _).trans ?_)
    exact FinDist.expect_congr _ _ _ fun o _ _ => FinDist.expect_pure _ _

/-- **a step of the fine form with options while an option runs**: a step of the fine form under
the refinement of the option; the option goes on at the states of `runSet` and ends elsewhere.

* `S`: the fine signature
* `X`: the fine states
* `K`, `V`: the scalars and the values
* `D`: the laws of waiting times
* `Xc`, `C`, `Bc`, `O`: the coarse states, the cells that end an option, the coarse information
  states and the options
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `[DecidableEq C]`, `[DecidableEq Bc]`, `[DecidableEq O]`, `[NoWait D]`: as in `optionForm`
* `G`: the fine form
* `M`: the data of the elimination
* `knows`: the movers who know which option runs
* `σc`: the policy over options (not read while an option runs)
* `F`: a function of the moves
* `x`: the fine state
* `r`: the running option and the cell in which it was chosen

The result is the equation of the sum of `F` over the draw, the action and the landing state from
`(x, some r)` and the same sum for `G` under the refinement. -/
theorem optionForm_expect_some [DecidableEq Bc] [DecidableEq O] [NoWait D]
    (G : EventGameForm S X K D) (M : MacroSpec S X K Xc C Bc O) (knows : S.M → Bool)
    (σc : StatePolicy (macroSig S M.who Bc O M.opts) Xc K)
    (F : Move (optionSig S M.who Bc O M.opts) (X × Option (O × C)) → V) (x : X) (r : O × C) :
    ((G.optionForm M knows).pre (x, some r)).expect (fun q => (M.behaviour σc q.1 q.2).expect fun a =>
        ((G.optionForm M knows).land q.1 q.2 a).expect fun z => F ⟨(x, some r), q.1, q.2, a, z⟩)
      = (G.pre x).expect fun q => (M.refine r.1 q.1 q.2).expect fun a =>
          (G.land q.1 q.2 a).expect fun x' => F ⟨(x, some r), some q.1, (q.2, some r), .inl a,
            (x', if x' ∈ runSet M.cellOf M.term r.2 then some r else none)⟩ := by
  show (FinDist.map (fun q : S.E × X => ((some q.1 : Option S.E), (q.2, some r)))
    (G.pre x)).expect (fun q => (M.behaviour σc q.1 q.2).expect fun a =>
      ((G.optionForm M knows).land q.1 q.2 a).expect fun z => F ⟨(x, some r), q.1, q.2, a, z⟩) = _
  rw [FinDist.expect_map]
  refine FinDist.expect_congr _ _ _ fun q _ _ => ?_
  show (FinDist.map (Sum.inl : S.A → S.A ⊕ O) (M.refine r.1 q.1.1 q.1.2)).expect (fun a =>
    ((G.optionForm M knows).land (some q.1.1) (q.1.2, some r) a).expect fun z =>
      F ⟨(x, some r), some q.1.1, (q.1.2, some r), a, z⟩) = _
  rw [FinDist.expect_map]
  refine FinDist.expect_congr _ _ _ fun a _ _ => ?_
  show (FinDist.map (fun x' => (x', if x' ∈ runSet M.cellOf M.term r.2 then some r else none))
    (G.land q.1.1 q.1.2 a.1)).expect (fun z =>
      F ⟨(x, some r), some q.1.1, (q.1.2, some r), .inl a.1, z⟩) = _
  rw [FinDist.expect_map]

/-- **the recursion over exits is the value of the induced behaviour** (no hypothesis on the
cells, the state map or the cell weights): on the fine form with options, under the behaviour that
the policy over options `σc` induces, a linear metric has at `(x, none)`, where an option is to be
chosen, the value of the recursion over exits, and at `(x, some (o, c))`, where the option `o`
runs that was chosen in the cell `c`, the value of the rest of this run followed by the recursion.
The metric reads the fine moves as before; the choice of an option has weight 1, contributes 0 and
passes the factor 1.

* `S`: the fine signature
* `X`: the fine states
* `K`, `V`: the scalars and the values
* `D`: the laws of waiting times
* `Xc`, `C`, `Bc`, `O`: the coarse states, the cells that end an option, the coarse information
  states and the options
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `[DecidableEq C]`, `[DecidableEq Bc]`, `[DecidableEq O]`, `[NoWait D]`: as in `optionForm`
* `G`: the fine form
* `M`: the data of the elimination
* `knows`: the movers who know which option runs (the values do not depend on it)
* `hG`: the rank law of `G`
* `hopt`: the refinement of every option charges menu actions only
* `σc`: the policy over options
* `hσc`: `σc` charges listed options only
* `w`: the weight of each fine move (the metric's discounting)
* `cm`: the contribution of each fine move
* `κ`: the factor of each fine move on the value of its landing state
* `cont`: the continuation value at the terminal fine states
* `x`: the fine state

The result is the two equations. -/
theorem linValue_optionForm [DecidableEq Bc] [DecidableEq O] [NoWait D] (G : EventGameForm S X K D)
    (M : MacroSpec S X K Xc C Bc O) (knows : S.M → Bool) (hG : G.RankLaw)
    (hopt : ∀ o, (M.refine o).OnMenu G) (σc : StatePolicy (macroSig S M.who Bc O M.opts) Xc K)
    (hσc : ∀ xc o, (σc () xc).Charges o → o ∈ M.opts)
    (w : Move S X → K) (cm : Move S X → V) (κ : Move S X → K) (cont : X → V) (x : X) :
    (G.optionForm M knows).linValue (fun m => m.fineOf.elim 1 w) (M.behaviour σc)
        (fun m => m.fineOf.elim 0 cm) (fun m => m.fineOf.elim 1 κ) (fun z => cont z.1) (x, none)
      = optionsValue G M w cm κ cont (σc ()) x ∧
    ∀ r : O × C, (G.optionForm M knows).linValue (fun m => m.fineOf.elim 1 w) (M.behaviour σc)
        (fun m => m.fineOf.elim 0 cm) (fun m => m.fineOf.elim 1 κ) (fun z => cont z.1) (x, some r)
      = runValue G.rank (G.linConst (M.refine r.1) (fun m => w m • cm m) cont)
          (G.linKernel (M.refine r.1) fun m => w m * κ m).toKern (runSet M.cellOf M.term r.2)
          (optionsValue G M w cm κ cont (σc ())) x := by
  have hk := ((G.optionForm M knows).linKernel_rankDecreasing (G.optionForm_rankLaw M knows hG)
    (M.behaviour σc) (M.behaviour_onMenu G knows σc hopt hσc)
    fun m => m.fineOf.elim 1 w * m.fineOf.elim 1 κ).toKern
  have key := linSolve_unique hk
    ((G.optionForm M knows).linConst (M.behaviour σc)
      (fun m => m.fineOf.elim 1 w • m.fineOf.elim 0 cm) fun z => cont z.1)
    (fun z => match z.2 with
      | none => optionsValue G M w cm κ cont (σc ()) z.1
      | some r => runValue G.rank (G.linConst (M.refine r.1) (fun m => w m • cm m) cont)
          (G.linKernel (M.refine r.1) fun m => w m * κ m).toKern (runSet M.cellOf M.term r.2)
          (optionsValue G M w cm κ cont (σc ())) z.1) ?_
  · unfold EventGameForm.linValue
    rw [← key]
    exact ⟨rfl, fun r => rfl⟩
  · rintro ⟨x, r⟩
    rw [EventGameForm.linConst_add_expect]
    cases r with
    | none =>
      rw [optionForm_expect_none G M knows σc (fun m => m.fineOf.elim 1 w • m.fineOf.elim 0 cm
        + (m.fineOf.elim 1 w * m.fineOf.elim 1 κ) • (match m.dst.2 with
          | none => optionsValue G M w cm κ cont (σc ()) m.dst.1
          | some r => runValue G.rank (G.linConst (M.refine r.1) (fun m => w m • cm m) cont)
            (G.linKernel (M.refine r.1) fun m => w m * κ m).toKern (runSet M.cellOf M.term r.2)
            (optionsValue G M w cm κ cont (σc ())) m.dst.1)) x, EventGameForm.optionForm_isTerminal]
      show optionsValue G M w cm κ cont (σc ()) x = _
      rw [optionsValue_eq G M hG hopt w cm κ cont (σc ()) x]
      split_ifs with h
      · rw [add_zero]
      · rw [zero_add]
        refine FinDist.expect_congr _ _ _ fun o _ _ => ?_
        simp [Move.fineOf]
    | some r =>
      rw [optionForm_expect_some G M knows σc (fun m => m.fineOf.elim 1 w • m.fineOf.elim 0 cm
        + (m.fineOf.elim 1 w * m.fineOf.elim 1 κ) • (match m.dst.2 with
          | none => optionsValue G M w cm κ cont (σc ()) m.dst.1
          | some r => runValue G.rank (G.linConst (M.refine r.1) (fun m => w m • cm m) cont)
            (G.linKernel (M.refine r.1) fun m => w m * κ m).toKern (runSet M.cellOf M.term r.2)
            (optionsValue G M w cm κ cont (σc ())) m.dst.1)) x r,
        EventGameForm.optionForm_isTerminal]
      show runValue G.rank (G.linConst (M.refine r.1) (fun m => w m • cm m) cont)
            (G.linKernel (M.refine r.1) fun m => w m * κ m).toKern (runSet M.cellOf M.term r.2)
            (optionsValue G M w cm κ cont (σc ())) x = _
      rw [runValue_eq (G.linKernel_rankDecreasing hG (M.refine r.1) (hopt r.1) _).toKern,
        EventGameForm.linConst_add_expect]
      congr 1
      refine FinDist.expect_congr _ _ _ fun q _ _ => ?_
      refine FinDist.expect_congr _ _ _ fun a _ _ => ?_
      refine FinDist.expect_congr _ _ _ fun x' _ _ => ?_
      by_cases hz : x'.1 ∈ runSet M.cellOf M.term r.2 <;> simp [Move.fineOf, hz]

end Recursion

section Exactness

variable {S : GameSig} {X K V Xc C Bc O : Type} [Field K] [DecidableEq K] [DecidableEq C]
  [DecidableEq Xc] [DecidableEq Bc] [DecidableEq O] [AddCommMonoid V] [Module K V]

/-- **the coarse value is the recursion over exits**: with the inputs `macroInputs`, the coarse
value under the policy over options `σc` is, at every retained fine state, the value by the
recursion over exits.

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

The result is the equation of the coarse value at `p y` and `optionsValue … y`. -/
theorem linValueRepl_macro_optionsValue (G : EventGameForm S X K)
    (M : MacroSpec S X K Xc C Bc O)
    (w : Move S X → K) (cm : Move S X → V) (κ : Move S X → K) (cont : X → V)
    (σc : StatePolicy (macroSig S M.who Bc O M.opts) Xc K)
    (hG : G.RankLaw) (hopt : ∀ o, (M.refine o).OnMenu G)
    (hσc : ∀ xc o, (σc () xc).Charges o → o ∈ M.opts)
    (hc : RankDecreasing M.rankC ((G.macroForm M).replKernel (fun _ => 1)
      (macroInputs G M w cm κ cont) σc (fun _ => 1)).toKern)
    (ret : X → Prop) (hI : InputsAgree G M w cm κ cont ret) (y : X) (hy : ret y) :
    (G.macroForm M).linValueRepl (fun _ => 1) (macroInputs G M w cm κ cont) σc
        (fun _ => 0) (fun _ => 1) (M.p y)
      = optionsValue G M w cm κ cont (σc ()) y := by
  induction hn : G.rank y using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    have hcst : (G.macroForm M).replConst (fun _ => 1) (macroInputs G M w cm κ cont) σc
        (fun _ => 0) (M.p y) = optionsConst G M w cm κ cont (σc ()) y := by
      unfold optionsConst
      by_cases ht : G.isTerminal y = true
      · have hpc : (G.macroForm M).pre (M.p y) = FinDist.zero := by
          simp [EventGameForm.macroForm, hI.term y hy, ht]
        rw [EventGameForm.replConst, EventGameForm.isTerminal, hpc, ite_eq_left ht,
          FinDist.expect_zero, add_zero]
        exact hI.bound y hy ht
      · have hf : G.isTerminal y = false := by simpa using ht
        have hpc : (G.macroForm M).pre (M.p y)
            = FinDist.pure (α := (macroSig S M.who Bc O M.opts).E × Xc) ((), M.p y) := by
          simp [EventGameForm.macroForm, hI.term y hy, hf]
        rw [EventGameForm.replConst, EventGameForm.isTerminal, hpc, ite_eq_right ht,
          FinDist.expect_pure]
        refine (zero_add _).trans (FinDist.expect_congr _ _ _ fun o ho hne => ?_)
        rw [← hI.const y hy hf o.1 (hσc _ o.1 ⟨o.2, ho, hne⟩)]
        simp [EventGameForm.stepWith, macroInputs, FinDist.expect]
    have hker : ((G.macroForm M).replKernel (fun _ => 1) (macroInputs G M w cm κ cont) σc
        (fun _ => 1)).toKern (M.p y) = Meas.map M.p (optionsKernel G M w κ (σc ()) y) := by
      unfold optionsKernel
      by_cases ht : G.isTerminal y = true
      · have hpc : (G.macroForm M).pre (M.p y) = FinDist.zero := by
          simp [EventGameForm.macroForm, hI.term y hy, ht]
        rw [FinKernel.toKern, EventGameForm.replKernel, hpc, ite_eq_left ht]
        exact (Finsupp.mapDomain_zero).symm
      · have hf : G.isTerminal y = false := by simpa using ht
        have hpc : (G.macroForm M).pre (M.p y)
            = FinDist.pure (α := (macroSig S M.who Bc O M.opts).E × Xc) ((), M.p y) := by
          simp [EventGameForm.macroForm, hI.term y hy, hf]
        rw [FinKernel.toKern, EventGameForm.replKernel, hpc, ite_eq_right ht, Meas.map_bind,
          FinDist.toFinsupp_bind, FinDist.toFinsupp_pure, Meas.pure_bind, FinDist.toFinsupp_bind]
        refine Meas.expect_congr fun o ho => ?_
        rw [← hI.kern y hy hf o (hσc _ o (FinDist.charges_of_mem_support ho))]
        simp only [EventGameForm.stepWith, macroInputs, Option.getD_some,
          FinDist.toFinsupp_reweight, FinDist.toFinsupp_bind, FinDist.toFinsupp_map,
          exitKernelL_toFinsupp]
        exact Meas.bind_pure (K := K) _
    unfold EventGameForm.linValueRepl
    rw [linSolve_eq (rank := (G.macroForm M).rank) hc, hcst, hker, Meas.expect_map]
    refine Eq.trans ?_ (linSolve_eq (optionsKernel_rankDecreasing G M hG hopt w κ (σc ()))
      (optionsConst G M w cm κ cont (σc ())) y).symm
    congr 1
    refine Meas.expect_congr fun y' hy' => ?_
    obtain ⟨-, o, ho, hyo⟩ := mem_support_optionsKernel G M w κ (σc ()) hy'
    exact ih _ (hn ▸ optionsKernel_rankDecreasing G M hG hopt w κ (σc ()) y y' hy') y'
      (hI.exits y hy o (hσc _ o ho) y' hyo) rfl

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
* `knows`: the movers who know which option runs (the values do not depend on it)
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
    (knows : S.M → Bool)
    (w : Move S X → K) (cm : Move S X → V) (κ : Move S X → K) (cont : X → V)
    (σc : StatePolicy (macroSig S M.who Bc O M.opts) Xc K)
    (hG : G.RankLaw) (hopt : ∀ o, (M.refine o).OnMenu G) (hσc : σc.OnMenu (G.macroForm M))
    (hc : RankDecreasing M.rankC ((G.macroForm M).replKernel (fun _ => 1)
      (macroInputs G M w cm κ cont) σc (fun _ => 1)).toKern)
    (ret : X → Prop) (hI : InputsAgree G M w cm κ cont ret) (y : X) (hy : ret y) :
    (G.macroForm M).linValueRepl (fun _ => 1) (macroInputs G M w cm κ cont) σc
        (fun _ => 0) (fun _ => 1) (M.p y)
      = (G.optionForm M knows).linValue (fun m => m.fineOf.elim 1 w) (M.behaviour σc)
          (fun m => m.fineOf.elim 0 cm) (fun m => m.fineOf.elim 1 κ) (fun z => cont z.1)
          (y, none) := by
  rw [linValueRepl_macro_optionsValue G M w cm κ cont σc hG hopt (fun xc o ho => hσc () xc o ho)
    hc ret hI y hy]
  exact (linValue_optionForm G M knows hG hopt σc (fun xc o ho => hσc () xc o ho) w cm κ cont y).1.symm

end Exactness

end SafeAgents

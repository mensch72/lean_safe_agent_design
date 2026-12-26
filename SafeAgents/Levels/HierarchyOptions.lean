import SafeAgents.Levels.Hierarchy

/-!
# Policies over options and the behaviour that they induce (plan task 6.2, Stage 6)

`linValueRepl_macro` (`SafeAgents/Levels/Hierarchy.lean`) shows that the macro form with the inputs
`macroInputs` is exact for a linear metric when ONE option is used at every coarse state.  This
file treats a policy over options: at each coarse decision an option is chosen or drawn, its
refinement is followed until the exit, and then the next option is chosen.

* **The behaviour itself**: `EventGameForm.optionForm`, the fine form with the choice of an option
  as a move of the deciding player and the running option as a memory component of the state;
  `MacroSpec.behaviour`, the state policy of that form that a policy over options induces.  Laws:
  `EventGameForm.optionForm_isMove`, `EventGameForm.optionForm_rankLaw`,
  `MacroSpec.behaviour_onMenu`.
* **The value of a run**: `runValue`, `runValue_eq`.
* **The hypotheses on the inputs**: `InputsAgree`.

The other files: `HierarchyOptionsValue.lean` (the recursion over exits is the value of the
induced behaviour), `HierarchyOptionsExact.lean` (the exactness theorem),
`HierarchyOptionsCells.lean` (when the hypotheses hold), `Trial/Levels/HierarchyOptionsWF.lean` (the
fine form with options is well-formed, and the induced behaviour is a policy and a profile),
`HierarchyOptionsMem.lean` (the variant without a move for the choice),
`SafeAgents/Levels/HierarchyOptionsMean.lean` (exactness on average), `HierarchyOptionsEx.lean` and
`Trial/Levels/HierarchyOptionsExMean.lean` (both theorems on `BldgExample`).
-/

namespace SafeAgents

section OptionForm

variable {S : GameSig} {X K D Xc C Bc O : Type}

/-- the states at which an option goes on that was chosen in the cell `c`: the states of `c` that
are not terminal.  For an option chosen at `x` this is `exitSet cellOf term x`, with
`c = cellOf x`.

* `X`: the states
* `C`: the cells
* `cellOf`: the cell of each state
* `term`: the terminal states
* `c`: the cell in which the option was chosen

The result is the set `{y | cellOf y = c ∧ term y = false}`. -/
def runSet (cellOf : X → C) (term : X → Bool) (c : C) : Set X :=
  {y | cellOf y = c ∧ term y = false}

/-- membership in `runSet` is decidable.

* `X`: the states
* `C`: the cells
* `[DecidableEq C]`: equality of cells
* `cellOf`: the cell of each state
* `term`: the terminal states
* `c`: the cell in which the option was chosen

The result is a decision procedure for `· ∈ runSet cellOf term c`. -/
instance [DecidableEq C] (cellOf : X → C) (term : X → Bool) (c : C) :
    DecidablePred (· ∈ runSet cellOf term c) :=
  fun y => inferInstanceAs (Decidable (cellOf y = c ∧ term y = false))

/-- **the signature of the fine form with options**: beside the event types of `S` there is one
more, the choice of an option (`none`), owned by the deciding player `who`.  Its actions are the
options (`Sum.inr o`), its menu is the list `opts`; the actions of `S` are `Sum.inl a`.  An
information state is a coarse one where an option is chosen (`Sum.inr b`), so that the choice reads
what the macro model lets it read; while an option runs it is a fine one with the running option,
or without it for a mover who is not told (`Sum.inl (b, some o)`, `Sum.inl (b, none)`).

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
  B := (S.B × Option O) ⊕ Bc
  A := S.A ⊕ O
  kind := S.kind
  owner e := e.elim who S.owner
  menu e b := match e, b with
    | none, .inr _ => opts.map .inr
    | some e, .inl b => (S.menu e b.1).map .inl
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
* `knows`: the movers who know which option runs (at least those whose policy depends on it:
  `MacroSpec.behaviour_eq_lift` in `Trial/Levels/HierarchyOptionsWF.lean`); the values of a fixed
  behaviour do not depend on it

The result is a form over `optionSig` on the fine states with the memory. -/
def EventGameForm.optionForm [One K] [NoWait D] (G : EventGameForm S X K D)
    (M : MacroSpec S X K Xc C Bc O) (knows : S.M → Bool) :
    EventGameForm (optionSig S M.who Bc O M.opts) (X × Option (O × C)) K D where
  info i z := match z.2 with
    | none => .inr (M.infoC i (M.p z.1))
    | some r => .inl (G.info i z.1, if knows i then some r.1 else none)
  pre z := match z.2 with
    | none => if G.isTerminal z.1 then FinDist.zero else FinDist.pure (none, z)
    | some r => (G.pre z.1).map fun q => (some q.1, (q.2, some r))
  land e z a := match (show Option S.E from e), z.2, (show S.A ⊕ O from a) with
    | none, none, .inr o => FinDist.pure (z.1, some (o, M.cellOf z.1))
    | some e, some r, .inl a => (G.land e z.1 a).map fun x' =>
        (x', if x' ∈ runSet M.cellOf M.term r.2 then some r else none)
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

The result is a state policy of `G.optionForm M knows`, for every fine form `G`. -/
def MacroSpec.behaviour (M : MacroSpec S X K Xc C Bc O)
    (σc : StatePolicy (macroSig S M.who Bc O M.opts) Xc K) :
    StatePolicy (optionSig S M.who Bc O M.opts) (X × Option (O × C)) K := fun e z =>
  match (show Option S.E from e), z.2 with
  | none, none => (show FinDist K O from σc () (M.p z.1)).map .inr
  | some e, some r => (M.refine r.1 e z.1).map .inl
  | _, _ => FinDist.zero

end OptionForm

/-! ### The value of a run -/

section Run

variable {X K V : Type} [Semiring K] [AddCommMonoid V] [Module K V]

/-- **the value of a run**: what is collected from `x` until the first arrival outside `Z`, plus
the value `u` of the state of arrival: `c̃(x) + E_{K̃(x)}[u]` with the eliminated constant and the
kernel of first arrival.

* `X`: the states
* `K`, `V`: the scalars and the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `rank`: the rank
* `c`: the constant collected at each state
* `k`: the kernel
* `Z`: the states at which the run goes on
* `[DecidablePred (· ∈ Z)]`: membership is decidable
* `u`: the value of the states at which the run stops
* `x`: the state at which the run starts

The result is an element of `V`. -/
noncomputable def runValue (rank : X → ℕ) (c : X → V) (k : Kern K X X) (Z : Set X)
    [DecidablePred (· ∈ Z)] (u : X → V) (x : X) : V :=
  elimConst rank c k Z x + Meas.expect (elimKernel rank k Z x) u

/-- **one step of a run**: collect, move, and go on with the run in `Z` or stop outside.

* `X`: the states
* `K`, `V`: the scalars and the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `rank`: the rank
* `k`: the kernel
* `h`: `k` lowers the rank
* `c`: the constant collected at each state
* `Z`: the states at which the run goes on
* `[DecidablePred (· ∈ Z)]`: membership is decidable
* `u`: the value of the states at which the run stops
* `x`: the state

The result is `runValue x = c x + E_{k x}[x' ↦ if x' ∈ Z then runValue x' else u x']`. -/
theorem runValue_eq {rank : X → ℕ} {k : Kern K X X} (h : RankDecreasing rank k) (c : X → V)
    (Z : Set X) [DecidablePred (· ∈ Z)] (u : X → V) (x : X) :
    runValue rank c k Z u x
      = c x + Meas.expect (k x) fun x' => if x' ∈ Z then runValue rank c k Z u x' else u x' := by
  have hc : elimConst rank c k Z x
      = c x + Meas.expect (k x) fun x' => if x' ∈ Z then elimConst rank c k Z x' else 0 := by
    conv_lhs => rw [elimConst, linSolve_eq (restrictTo_rankDecreasing Z h) c x, expect_restrictTo]
    rfl
  unfold runValue
  rw [hc, elimKernel_eq Z h x, Meas.expect_bind, add_assoc, ← Meas.expect_add_fun]
  congr 1
  refine Meas.expect_congr fun x' _ => ?_
  by_cases hz : x' ∈ Z <;> simp [hz]

end Run

/-! ### The fine form with options: rank law and menus -/

section OptionLaws

variable {S : GameSig} {X K D Xc C Bc O : Type} [DecidableEq C] [DecidableEq Bc] [DecidableEq O]

/-- a state of the fine form with options is terminal exactly if its fine state is, whether an
option runs or is to be chosen.

* `S`: the fine signature
* `X`: the fine states
* `K`: the scalars
* `D`: the laws of waiting times
* `Xc`, `C`, `Bc`, `O`: the coarse states, the cells that end an option, the coarse information
  states and the options
* `[DecidableEq C]`, `[DecidableEq Bc]`, `[DecidableEq O]`, `[One K]`, `[NoWait D]`: as in
  `optionForm`
* `G`: the fine form
* `M`: the data of the elimination
* `knows`: the movers who know which option runs
* `z`: the state with its memory

The result is `(G.optionForm M knows).isTerminal z = G.isTerminal z.1`. -/
theorem EventGameForm.optionForm_isTerminal [One K] [NoWait D] (G : EventGameForm S X K D)
    (M : MacroSpec S X K Xc C Bc O) (knows : S.M → Bool) (z : X × Option (O × C)) :
    (G.optionForm M knows).isTerminal z = G.isTerminal z.1 := by
  obtain ⟨x, r⟩ := z
  cases r with
  | none =>
    show (if G.isTerminal x then (FinDist.zero : FinDist K (Option S.E × (X × Option (O × C))))
      else FinDist.pure (none, (x, none))).entries.isEmpty = G.isTerminal x
    split_ifs with h
    · rw [h]; rfl
    · rw [Bool.not_eq_true] at h
      rw [h]; rfl
  | some r => simp [EventGameForm.isTerminal, EventGameForm.optionForm, FinDist.map]

/-- **the moves of the fine form with options** are of two kinds: the choice of a listed option at
a fine state that is not terminal, and the moves of the fine form while an option runs, with the
option ended or not according to the landing state.

* `S`: the fine signature
* `X`: the fine states
* `K`: the scalars
* `D`: the laws of waiting times
* `Xc`, `C`, `Bc`, `O`: the coarse states, the cells that end an option, the coarse information
  states and the options
* `[DecidableEq C]`, `[DecidableEq Bc]`, `[DecidableEq O]`, `[One K]`, `[NoWait D]`: as in
  `optionForm`
* `[Zero K]`: weights are compared with 0
* `G`: the fine form
* `M`: the data of the elimination
* `knows`: the movers who know which option runs
* `m`: the move
* `hm`: `m` is a move of `G.optionForm M knows`

The result is the disjunction of the two descriptions of `m`. -/
theorem EventGameForm.optionForm_isMove [Zero K] [One K] [NoWait D] (G : EventGameForm S X K D)
    (M : MacroSpec S X K Xc C Bc O) (knows : S.M → Bool)
    (m : Move (optionSig S M.who Bc O M.opts) (X × Option (O × C)))
    (hm : (G.optionForm M knows).IsMove m) :
    (∃ x, ∃ o ∈ M.opts, G.isTerminal x = false ∧
      m = ⟨(x, none), none, (x, none), .inr o, (x, some (o, M.cellOf x))⟩) ∨
    ∃ (m' : Move S X) (r : O × C), G.IsMove m' ∧
      m = ⟨(m'.src, some r), some m'.e, (m'.y, some r), .inl m'.a,
        (m'.dst, if m'.dst ∈ runSet M.cellOf M.term r.2 then some r else none)⟩ := by
  obtain ⟨⟨x, r⟩, e, ⟨y, r'⟩, a, ⟨x', r''⟩⟩ := m
  obtain ⟨hp, ha, hl⟩ := hm
  cases r with
  | none =>
    left
    simp only [EventGameForm.optionForm] at hp
    split_ifs at hp with ht
    · obtain ⟨v, hv, -⟩ := hp
      simp [FinDist.zero] at hv
    · obtain ⟨rfl, h2⟩ := Prod.mk.inj (FinDist.Charges.of_pure hp)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 ha
      have h3 := Prod.mk.inj (FinDist.Charges.of_pure hl)
      dsimp only at h3
      obtain ⟨rfl, rfl⟩ := h3
      exact ⟨_, o, ho, by simpa using ht, rfl⟩
  | some r =>
    right
    obtain ⟨q, hq, hqe⟩ := FinDist.charges_map_iff.1 hp
    obtain ⟨rfl, h2⟩ := Prod.mk.inj hqe
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    obtain ⟨x₁, hx₁, hx₁e⟩ := FinDist.charges_map_iff.1 hl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx₁e
    exact ⟨⟨x, q.1, q.2, b, x₁⟩, r, ⟨hq, hb, hx₁⟩, rfl⟩

/-- **the rank law carries over to the fine form with options**: the choice of an option passes
from the rank `2 r + 1` to `2 r`, and a fine move from `2 r` to at most `2 r' + 1` with `r' < r`.

* `S`: the fine signature
* `X`: the fine states
* `K`: the scalars
* `D`: the laws of waiting times
* `Xc`, `C`, `Bc`, `O`: the coarse states, the cells that end an option, the coarse information
  states and the options
* `[DecidableEq C]`, `[DecidableEq Bc]`, `[DecidableEq O]`, `[One K]`, `[NoWait D]`: as in
  `optionForm`
* `[Zero K]`: weights are compared with 0
* `G`: the fine form
* `M`: the data of the elimination
* `knows`: the movers who know which option runs
* `hG`: the rank law of `G`

The result is `(G.optionForm M knows).RankLaw`. -/
theorem EventGameForm.optionForm_rankLaw [Zero K] [One K] [NoWait D] (G : EventGameForm S X K D)
    (M : MacroSpec S X K Xc C Bc O) (knows : S.M → Bool) (hG : G.RankLaw) :
    (G.optionForm M knows).RankLaw := by
  intro m hm
  obtain ⟨x, o, -, -, rfl⟩ | ⟨m', r, hm', rfl⟩ := G.optionForm_isMove M knows m hm
  · simp [EventGameForm.optionForm]
  · have hlt := hG m' hm'
    simp only [EventGameForm.optionForm]
    split <;> omega

/-- **the behaviour that a policy over options induces is on the menus** of the fine form with
options, when the refinements and the policy over options are on theirs.

* `S`: the fine signature
* `X`: the fine states
* `K`: the scalars
* `D`: the laws of waiting times
* `Xc`, `C`, `Bc`, `O`: the coarse states, the cells that end an option, the coarse information
  states and the options
* `[DecidableEq C]`, `[DecidableEq Bc]`, `[DecidableEq O]`, `[NoWait D]`: as in `optionForm`
* `[Semiring K]`: the scalars form a semiring
* `G`: the fine form
* `M`: the data of the elimination
* `knows`: the movers who know which option runs
* `σc`: the policy over options
* `hopt`: the refinement of every option charges menu actions only
* `hσc`: `σc` charges listed options only

The result is `(M.behaviour σc).OnMenu (G.optionForm M knows)`. -/
theorem MacroSpec.behaviour_onMenu [Semiring K] [NoWait D] (G : EventGameForm S X K D)
    (M : MacroSpec S X K Xc C Bc O) (knows : S.M → Bool)
    (σc : StatePolicy (macroSig S M.who Bc O M.opts) Xc K) (hopt : ∀ o, (M.refine o).OnMenu G)
    (hσc : ∀ xc o, (σc () xc).Charges o → o ∈ M.opts) :
    (M.behaviour σc).OnMenu (G.optionForm M knows) := by
  have h0 : ∀ a, ¬ (FinDist.zero : FinDist K (S.A ⊕ O)).Charges a := by
    rintro a ⟨v, hv, -⟩
    simp [FinDist.zero] at hv
  rintro e ⟨y, r⟩ a ha
  cases e with
  | none =>
    cases r with
    | none =>
      obtain ⟨o, ho, rfl⟩ := FinDist.charges_map_iff.1 ha
      exact List.mem_map.2 ⟨o, hσc _ o ho, rfl⟩
    | some r => exact absurd ha (h0 a)
  | some e =>
    cases r with
    | none => exact absurd ha (h0 a)
    | some r =>
      obtain ⟨b, hb, rfl⟩ := FinDist.charges_map_iff.1 ha
      exact List.mem_map.2 ⟨b, hopt r.1 e y b hb, rfl⟩

end OptionLaws

/-! ### The hypotheses on the inputs -/

section Exactness

variable {S : GameSig} {X K V Xc C Bc O : Type} [Semiring K] [DecidableEq C] [AddCommMonoid V]
  [Module K V]

/-- **the inputs at a coarse state are the data of its retained fine states**, for one linear
metric and every option: the named hypothesis under which the macro model is exact for the metric.
The inputs `macroInputs` are means over the cell weights of the coarse state; the property asks
that at every retained state `y` the mean is the value at `y`.  Three sufficient conditions are
proved in `SafeAgents/Levels/HierarchyOptionsCells.lean`: the data do not depend on the state within
the cell (`InputsAgree.of_cells`); the cell weight of `p y` is the point mass at `y`
(`InputsAgree.of_pure`); the options lump exactly (`InputsAgree.of_lump`).  It is met on an example
in `SafeAgents/Levels/HierarchyOptionsEx.lean` (`BldgExample.effort_inputsAgree`).

* `S`: the fine signature
* `X`: the fine states
* `K`, `V`: the scalars and the values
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
* `ret`: the retained fine states, those at which an option can start or end

The result is a proposition, the conjunction of the five fields. -/
structure InputsAgree (G : EventGameForm S X K) (M : MacroSpec S X K Xc C Bc O)
    (w : Move S X → K) (cm : Move S X → V) (κ : Move S X → K) (cont : X → V) (ret : X → Prop) :
    Prop where
  /-- the exits of every option from a retained state are retained

  * `S`, `X`, `K`, `V`, `Xc`, `C`, `Bc`, `O`, `[Semiring K]`, `[DecidableEq C]`,
    `[AddCommMonoid V]`, `[Module K V]`, `G`, `M`, `w`, `cm`, `κ`, `cont`, `ret`: as in
    `InputsAgree`
  * `self`: the proof that the inputs agree
  * `y`: the retained state
  * `o`: the option
  * `y'`: the exit -/
  exits : ∀ y, ret y → ∀ o ∈ M.opts, ∀ y' ∈ (exitKernel G.rank
    (G.linKernel (M.refine o) fun m => w m * κ m).toKern M.cellOf M.term y).support, ret y'
  /-- what the metric collects along the stretch of an option has at `y` the mean of the cell

  * `S`, `X`, `K`, `V`, `Xc`, `C`, `Bc`, `O`, `[Semiring K]`, `[DecidableEq C]`,
    `[AddCommMonoid V]`, `[Module K V]`, `G`, `M`, `w`, `cm`, `κ`, `cont`, `ret`: as in
    `InputsAgree`
  * `self`: the proof that the inputs agree
  * `y`: the retained state
  * `o`: the option -/
  const : ∀ y, ret y → G.isTerminal y = false → ∀ o ∈ M.opts,
    (M.μ (M.p y)).expect (fun y' => elimConst G.rank
      (G.linConst (M.refine o) (fun m => w m • cm m) cont)
      (G.linKernel (M.refine o) fun m => w m * κ m).toKern (exitSet M.cellOf M.term y') y')
    = elimConst G.rank (G.linConst (M.refine o) (fun m => w m • cm m) cont)
      (G.linKernel (M.refine o) fun m => w m * κ m).toKern (exitSet M.cellOf M.term y) y
  /-- the coarse image of the weighted exit law of an option has at `y` the mean of the cell

  * `S`, `X`, `K`, `V`, `Xc`, `C`, `Bc`, `O`, `[Semiring K]`, `[DecidableEq C]`,
    `[AddCommMonoid V]`, `[Module K V]`, `G`, `M`, `w`, `cm`, `κ`, `cont`, `ret`: as in
    `InputsAgree`
  * `self`: the proof that the inputs agree
  * `y`: the retained state
  * `o`: the option -/
  kern : ∀ y, ret y → G.isTerminal y = false → ∀ o ∈ M.opts,
    Meas.bind (M.μ (M.p y)).toFinsupp (fun y' => Meas.map M.p (exitKernel G.rank
      (G.linKernel (M.refine o) fun m => w m * κ m).toKern M.cellOf M.term y'))
    = Meas.map M.p (exitKernel G.rank (G.linKernel (M.refine o) fun m => w m * κ m).toKern
      M.cellOf M.term y)
  /-- the coarse model ends at the image of a retained state exactly if the fine one ends there

  * `S`, `X`, `K`, `V`, `Xc`, `C`, `Bc`, `O`, `[Semiring K]`, `[DecidableEq C]`,
    `[AddCommMonoid V]`, `[Module K V]`, `G`, `M`, `w`, `cm`, `κ`, `cont`, `ret`: as in
    `InputsAgree`
  * `self`: the proof that the inputs agree
  * `y`: the retained state -/
  term : ∀ y, ret y → M.termC (M.p y) = G.isTerminal y
  /-- at a terminal retained state the continuation has the mean of the cell

  * `S`, `X`, `K`, `V`, `Xc`, `C`, `Bc`, `O`, `[Semiring K]`, `[DecidableEq C]`,
    `[AddCommMonoid V]`, `[Module K V]`, `G`, `M`, `w`, `cm`, `κ`, `cont`, `ret`: as in
    `InputsAgree`
  * `self`: the proof that the inputs agree
  * `y`: the retained state -/
  bound : ∀ y, ret y → G.isTerminal y = true → (M.μ (M.p y)).expect cont = cont y

end Exactness

end SafeAgents

import SafeAgents.Aspiration.Rule
import SafeAgents.Levels.HierarchyOptionsExact

/-!
# The running option as a memory of the fine form (plan task 6.2, Stage 6; variant)

A second reading of "the behaviour that a policy over options induces" (ruling 112), beside
`EventGameForm.optionForm`: no move is added.  The state carries the running option and the cell
in which it was chosen; the landing that ends an option draws the next one.  All moves are moves of
the fine form, over its own signature; in return the draw of an option is a part of the model's
landing law and no move of the deciding player, and the form depends on the policy over options.

* `EventGameForm.augmentLaw`: a form augmented by a memory that the landing writes at random;
  `augmentLaw_pure`: with certain updates it is the existing `EventGameForm.augment`.
* `MacroSpec.nextOption`, `EventGameForm.optionMemory`, `MacroSpec.followOption`.
* `linValue_optionMemory`: the values are again those of the recursion over exits.
* `linValueRepl_macro_optionMemory`: the exactness theorem in this reading;
  `linValueRepl_macro_augment`: for a pure policy over options, on `EventGameForm.augment`.
-/

namespace SafeAgents

section AugmentLaw

variable {S : GameSig} {X K D Mem : Type}

/-- **the form augmented by a memory that the landing writes at random**: as
`EventGameForm.augment`, with a law of the next memory in place of a function, and no update at the
draw.  In a formula the landing is `(e, (y, μ), a) ↦ ∑ L_e(y, a; x′) · u(μ, e, y, a, x′; μ′) ·
δ_{(x′, μ′)}`.

* `S`: the signature
* `X`: the states of the underlying form
* `K`: the scalars
* `D`: the laws of waiting times
* `Mem`: the memory type
* `[Mul K]`: weights are multiplied
* `G`: the underlying form
* `upd`: the law of the next memory, from the memory, the event type, the pre-event state, the
  action and the landing state

The result is a form over `S` with the states `X × Mem`. -/
def EventGameForm.augmentLaw [Mul K] (G : EventGameForm S X K D)
    (upd : Mem → S.E → X → S.A → X → FinDist K Mem) : EventGameForm S (X × Mem) K D where
  info i z := G.info i z.1
  pre z := (G.pre z.1).map fun q => (q.1, (q.2, z.2))
  land e z a := (G.land e z.1 a).bind fun x' => (upd z.2 e z.1 a x').map fun μ => (x', μ)
  hold m := G.hold m.forget
  wp e z := G.wp e z.1
  rank z := G.rank z.1

/-- **with certain updates the memory is that of the existing construction** `augment`.

* `S`: the signature
* `X`: the states of the underlying form
* `K`: the scalars
* `D`: the laws of waiting times
* `Mem`: the memory type
* `[MulOneClass K]`: weights are multiplied, with the unit 1
* `G`: the underlying form
* `u`: the next memory, a function

The result is the equation of `G.augmentLaw` with the point masses of `u` and `G.augment` with
the update `u` at the landing and none at the draw. -/
theorem EventGameForm.augmentLaw_pure [MulOneClass K] (G : EventGameForm S X K D)
    (u : Mem → S.E → X → S.A → X → Mem) :
    (G.augmentLaw fun μ e y a x' => FinDist.pure (u μ e y a x'))
      = G.augment (fun μ _ _ _ => μ) u := by
  have h : ∀ (d : FinDist K X) (f : X → Mem),
      (d.bind fun x' => (FinDist.pure (f x')).map fun μ => (x', μ))
        = d.map fun x' => (x', f x') := by
    rintro ⟨l⟩ f
    simp only [FinDist.bind, FinDist.map, FinDist.pure, List.map_cons, List.map_nil, mul_one,
      FinDist.mk.injEq]
    induction l with
    | nil => rfl
    | cons p l ih => rw [List.flatMap_cons, ih]; rfl
  unfold EventGameForm.augmentLaw EventGameForm.augment
  congr 1
  funext e z a
  exact h _ _

/-- a move of the augmented form is, without the memory, a move of the underlying form.

* `S`: the signature
* `X`: the states of the underlying form
* `K`: the scalars
* `D`: the laws of waiting times
* `Mem`: the memory type
* `[MulZeroClass K]`: weights are multiplied and compared with 0
* `G`: the underlying form
* `upd`: the law of the next memory
* `m`: the move
* `hm`: `m` is a move of `G.augmentLaw upd`

The result is `G.IsMove m.forget`. -/
theorem EventGameForm.augmentLaw_isMove [MulZeroClass K] (G : EventGameForm S X K D)
    (upd : Mem → S.E → X → S.A → X → FinDist K Mem) (m : Move S (X × Mem))
    (hm : (G.augmentLaw upd).IsMove m) : G.IsMove m.forget := by
  obtain ⟨⟨x, μ⟩, e, ⟨y, μ'⟩, a, ⟨x', μ''⟩⟩ := m
  obtain ⟨hp, ha, hl⟩ := hm
  obtain ⟨q, hq, hqe⟩ := FinDist.charges_map_iff.1 hp
  obtain ⟨rfl, h2⟩ := Prod.mk.inj hqe
  have h5 := Prod.mk.inj h2
  dsimp only at h5
  obtain ⟨rfl, rfl⟩ := h5
  obtain ⟨x₁, hx₁, h3⟩ := FinDist.Charges.of_bind hl
  obtain ⟨ν, -, h4⟩ := FinDist.charges_map_iff.1 h3
  obtain ⟨rfl, -⟩ := Prod.mk.inj h4
  exact ⟨hq, ha, hx₁⟩

end AugmentLaw

section OptionMemory

variable {S : GameSig} {X K D V Xc C Bc O : Type} [DecidableEq C]

/-- **the next running option after a landing**: the option runs on at the states of its cell that
are not terminal; elsewhere it ends, and the next one is drawn at the coarse image of the landing
state and starts in the cell of this state.

* `S`: the fine signature
* `X`: the fine states
* `K`: the scalars
* `Xc`, `C`, `Bc`, `O`: the coarse states, the cells that end an option, the coarse information
  states and the options
* `[DecidableEq C]`: the comparison of the cells
* `[One K]`: the weight 1 of an option that runs on
* `M`: the data of the elimination
* `law`: the law of the option at each coarse state
* `r`: the running option and the cell in which it was chosen
* `x'`: the landing state

The result is the law of the next pair of an option and a cell. -/
def MacroSpec.nextOption [One K] (M : MacroSpec S X K Xc C Bc O) (law : Xc → FinDist K O)
    (r : O × C) (x' : X) : FinDist K (O × C) :=
  if x' ∈ runSet M.cellOf M.term r.2 then FinDist.pure r
  else (law (M.p x')).map fun o => (o, M.cellOf x')

/-- **the fine form with the running option as memory** (the variant without a move for the
choice): the states are the fine states with the running option and the cell in which it was
chosen; the landing that ends an option draws the next one by the policy over options.

* `S`: the fine signature
* `X`: the fine states
* `K`: the scalars
* `D`: the laws of waiting times
* `Xc`, `C`, `Bc`, `O`: the coarse states, the cells that end an option, the coarse information
  states and the options
* `[DecidableEq C]`: the comparison of the cells
* `[Semiring K]`: the arithmetic of the weights
* `G`: the fine form
* `M`: the data of the elimination
* `law`: the law of the option at each coarse state

The result is a form over the fine signature. -/
def EventGameForm.optionMemory [Semiring K] (G : EventGameForm S X K D)
    (M : MacroSpec S X K Xc C Bc O) (law : Xc → FinDist K O) : EventGameForm S (X × (O × C)) K D :=
  G.augmentLaw fun r _ _ _ x' => M.nextOption law r x'

/-- the policy with memory that follows the running option: at every move the refinement of the
option in the memory.

* `S`: the fine signature
* `X`: the fine states
* `K`: the scalars
* `Xc`, `C`, `Bc`, `O`: the coarse states, the cells that end an option, the coarse information
  states and the options
* `M`: the data of the elimination, of which the refinements are read

The result is a state policy on the fine states with the running option. -/
def MacroSpec.followOption (M : MacroSpec S X K Xc C Bc O) : StatePolicy S (X × (O × C)) K :=
  fun e z => M.refine z.2.1 e z.1

/-- the mean of a constant under a weighted list of mass 1 is the constant.

* `O`: the points
* `K`, `V`: the scalars and the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `d`: the weighted list
* `a`: the constant
* `hd`: `d` has mass 1

The result is `d.expect (fun _ => a) = a`. -/
theorem optionLaw_expect_const [Semiring K] [AddCommMonoid V] [Module K V] (d : FinDist K O)
    (a : V) (hd : d.mass = 1) : d.expect (fun _ => a) = a := by
  have h2 := congrArg (fun m : Meas K Unit => Meas.expect m fun _ => a)
    (Meas.bind_const d.toFinsupp (Meas.pure () : Meas K Unit))
  simp only [Meas.expect_bind, FinDist.mass_toFinsupp, hd, one_smul, Meas.expect_pure,
    FinDist.expect_toFinsupp] at h2
  exact h2

/-- **the recursion over exits as a mean over the options**, also at terminal states, when the
laws of the options have mass 1: a run that starts at a terminal state collects the continuation.

* `S`: the fine signature
* `X`: the fine states
* `K`, `V`: the scalars and the values
* `D`: the laws of waiting times
* `Xc`, `C`, `Bc`, `O`: the coarse states, the cells that end an option, the coarse information
  states and the options
* `[DecidableEq C]`: the comparison of the cells
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `G`: the fine form
* `M`: the data of the elimination
* `hG`: the rank law of `G`
* `hopt`: the refinement of every option charges menu actions only
* `law`: the law of the option at each coarse state
* `hlaw`: it has mass 1 at every coarse state
* `w`: the weight of each fine move (the metric's discounting)
* `cm`: the contribution of each fine move
* `κ`: the factor of each fine move on the value of its landing state
* `cont`: the continuation value at the terminal fine states
* `x`: the fine state

The result is the equation of `optionsValue … x` with the mean of `runValue` over the options. -/
theorem optionsValue_eq_mean [Semiring K] [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (M : MacroSpec S X K Xc C Bc O) (hG : G.RankLaw)
    (hopt : ∀ o, (M.refine o).OnMenu G) (law : Xc → FinDist K O)
    (hlaw : ∀ xc, (law xc).mass = 1) (w : Move S X → K) (cm : Move S X → V) (κ : Move S X → K)
    (cont : X → V) (x : X) :
    optionsValue G M w cm κ cont law x = (law (M.p x)).expect fun o =>
      runValue G.rank (G.linConst (M.refine o) (fun m => w m • cm m) cont)
        (G.linKernel (M.refine o) fun m => w m * κ m).toKern
        (runSet M.cellOf M.term (M.cellOf x)) (optionsValue G M w cm κ cont law) x := by
  rw [optionsValue_eq G M hG hopt]
  split_ifs with ht
  · have hpre : (G.pre x).entries = [] := by simpa [EventGameForm.isTerminal] using ht
    refine (optionLaw_expect_const _ (cont x) (hlaw _)).symm.trans
      (FinDist.expect_congr _ _ _ fun o _ _ => ?_)
    rw [runValue_eq (G.linKernel_rankDecreasing hG (M.refine o.1) (hopt o.1) _).toKern,
      EventGameForm.linConst_add_expect]
    simp [ht, FinDist.expect, hpre]
  · rfl

/-- **the values of the variant without a move for the choice are those of the recursion over
exits**: while the option `o` runs that was chosen in the cell `c`, a linear metric has the value
of the rest of this run followed by the recursion.  The metric reads the moves of the fine form as
before.  The laws of the options must have mass 1 (they are parts of landing laws here).

* `S`: the fine signature
* `X`: the fine states
* `K`, `V`: the scalars and the values
* `D`: the laws of waiting times
* `Xc`, `C`, `Bc`, `O`: the coarse states, the cells that end an option, the coarse information
  states and the options
* `[DecidableEq C]`: the comparison of the cells
* `[CommSemiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the commutative
  semiring `K`
* `G`: the fine form
* `M`: the data of the elimination
* `hG`: the rank law of `G`
* `hopt`: the refinement of every option charges menu actions only
* `law`: the law of the option at each coarse state
* `hlaw`: it has mass 1 at every coarse state
* `w`: the weight of each fine move (the metric's discounting)
* `cm`: the contribution of each fine move
* `κ`: the factor of each fine move on the value of its landing state
* `cont`: the continuation value at the terminal fine states
* `x`: the fine state
* `r`: the running option and the cell in which it was chosen

The result is the equation of the two values. -/
theorem linValue_optionMemory [CommSemiring K] [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (M : MacroSpec S X K Xc C Bc O) (hG : G.RankLaw)
    (hopt : ∀ o, (M.refine o).OnMenu G) (law : Xc → FinDist K O)
    (hlaw : ∀ xc, (law xc).mass = 1) (w : Move S X → K) (cm : Move S X → V) (κ : Move S X → K)
    (cont : X → V) (x : X) (r : O × C) :
    (G.optionMemory M law).linValue (fun m => w m.forget) M.followOption (fun m => cm m.forget)
        (fun m => κ m.forget) (fun z => cont z.1) (x, r)
      = runValue G.rank (G.linConst (M.refine r.1) (fun m => w m • cm m) cont)
          (G.linKernel (M.refine r.1) fun m => w m * κ m).toKern (runSet M.cellOf M.term r.2)
          (optionsValue G M w cm κ cont law) x := by
  have hkF := fun o => (G.linKernel_rankDecreasing hG (M.refine o) (hopt o)
    fun m => w m * κ m).toKern
  have hexp : ∀ (d : FinDist K O) (a : V) (b : K) (f : O → V), d.mass = 1 →
      d.expect (fun o => a + b • f o) = a + b • d.expect f := by
    intro d a b f hd
    rw [FinDist.expect_add_fun, optionLaw_expect_const d a hd, ← FinDist.expect_toFinsupp,
      ← FinDist.expect_toFinsupp, Meas.expect_smul_fun]
  have hG' : (G.optionMemory M law).RankLaw := fun m hm =>
    hG m.forget (G.augmentLaw_isMove _ m hm)
  have hσ' : M.followOption.OnMenu (G.optionMemory M law) := fun e z a ha => hopt z.2.1 e z.1 a ha
  refine congrFun (linSolve_unique ((G.optionMemory M law).linKernel_rankDecreasing hG'
    M.followOption hσ' fun m => w m.forget * κ m.forget).toKern _
    (fun z => runValue G.rank (G.linConst (M.refine z.2.1) (fun m => w m • cm m) cont)
      (G.linKernel (M.refine z.2.1) fun m => w m * κ m).toKern (runSet M.cellOf M.term z.2.2)
      (optionsValue G M w cm κ cont law) z.1) fun z => ?_).symm (x, r)
  obtain ⟨x, r⟩ := z
  have ht : (G.optionMemory M law).isTerminal (x, r) = G.isTerminal x := by
    simp [EventGameForm.isTerminal, EventGameForm.optionMemory, EventGameForm.augmentLaw,
      FinDist.map]
  rw [EventGameForm.linConst_add_expect, ht]
  dsimp only
  rw [runValue_eq (hkF r.1), EventGameForm.linConst_add_expect]
  congr 1
  show _ = (FinDist.map (fun q : S.E × X => (q.1, (q.2, r))) (G.pre x)).expect fun q =>
    (M.followOption q.1 q.2).expect fun a => ((G.optionMemory M law).land q.1 q.2 a).expect _
  rw [FinDist.expect_map]
  refine FinDist.expect_congr _ _ _ fun q _ _ => FinDist.expect_congr _ _ _ fun a _ _ => ?_
  show _ = ((G.land q.1.1 q.1.2 a.1).bind fun x' =>
    (M.nextOption law r x').map fun μ => (x', μ)).expect _
  rw [FinDist.expect_bind]
  refine FinDist.expect_congr _ _ _ fun x' _ _ => ?_
  rw [FinDist.expect_map]
  unfold MacroSpec.nextOption
  by_cases hz : x'.1 ∈ runSet M.cellOf M.term r.2
  · rw [ite_eq_left hz, ite_eq_left hz, FinDist.expect_pure]
    rfl
  · rw [ite_eq_right hz, ite_eq_right hz, FinDist.expect_map,
      optionsValue_eq_mean G M hG hopt law hlaw w cm κ cont x'.1]
    exact (hexp _ _ _ _ (hlaw _)).symm

end OptionMemory

section MemoryExact

variable {S : GameSig} {X K V Xc C Bc O : Type} [Field K] [DecidableEq K] [DecidableEq C]
  [DecidableEq Xc] [DecidableEq Bc] [DecidableEq O] [AddCommMonoid V] [Module K V]

/-- **the macro model is exact for policies over its options, in the reading without a move for
the choice**: with the inputs `macroInputs`, the coarse value under the policy over options `σc`
is, at every retained fine state `y`, the mean over the first option `o`, drawn by `σc` at `p y`,
of the value of the fine form with the running option as memory from `y` with `o` running.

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
* `hG`, `hGc`: the rank laws of the fine form and of the macro form
* `hopt`: the refinement of every option charges menu actions only
* `hσc`: `σc` charges listed options only
* `hlaw`: `σc` has mass 1 at every coarse state
* `ret`: the retained fine states
* `hI`: at the retained states the inputs are the fine data
* `y`: the fine state
* `hy`: `y` is retained

The result is the equation of the two values. -/
theorem linValueRepl_macro_optionMemory (G : EventGameForm S X K) (M : MacroSpec S X K Xc C Bc O)
    (w : Move S X → K) (cm : Move S X → V) (κ : Move S X → K) (cont : X → V)
    (σc : StatePolicy (macroSig S M.who Bc O M.opts) Xc K)
    (hG : G.RankLaw) (hGc : (G.macroForm M).RankLaw) (hopt : ∀ o, (M.refine o).OnMenu G)
    (hσc : σc.OnMenu (G.macroForm M)) (hlaw : ∀ xc, (σc () xc).mass = 1)
    (ret : X → Prop) (hI : InputsAgree G M w cm κ cont ret) (y : X) (hy : ret y) :
    (G.macroForm M).linValueRepl (fun _ => 1) (macroInputs G M w cm κ cont) σc
        (fun _ => 0) (fun _ => 1) (M.p y)
      = (show FinDist K O from σc () (M.p y)).expect fun o =>
          (G.optionMemory M (σc ())).linValue (fun m => w m.forget) M.followOption
            (fun m => cm m.forget) (fun m => κ m.forget) (fun z => cont z.1)
            (y, (o, M.cellOf y)) := by
  rw [linValueRepl_macro_optionsValue G M w cm κ cont σc hG hopt (fun xc o ho => hσc () xc o ho)
    hGc ret hI y hy]
  refine (optionsValue_eq_mean G M hG hopt (σc ()) hlaw w cm κ cont y).trans ?_
  exact FinDist.expect_congr _ _ _ fun o _ _ =>
    (linValue_optionMemory G M hG hopt (σc ()) hlaw w cm κ cont y (o.1, M.cellOf y)).symm

/-- **the same for a pure policy over options, on the existing augmentation by a memory**: the
option `dec xc` is chosen at the coarse state `xc`; the memory is the running option with the cell
in which it was chosen, and the landing outside `runSet` replaces it by the choice at the coarse
image of the landing state.  The induced behaviour is a policy with memory of the fine form.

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
* `dec`: the pure policy over options, an option for each coarse state
* `hdec`: it chooses listed options
* `hG`, `hGc`: the rank laws of the fine form and of the macro form
* `hopt`: the refinement of every option charges menu actions only
* `ret`: the retained fine states
* `hI`: at the retained states the inputs are the fine data
* `y`: the fine state
* `hy`: `y` is retained

The result is the equation of the two values. -/
theorem linValueRepl_macro_augment (G : EventGameForm S X K) (M : MacroSpec S X K Xc C Bc O)
    (w : Move S X → K) (cm : Move S X → V) (κ : Move S X → K) (cont : X → V) (dec : Xc → O)
    (hdec : ∀ xc, dec xc ∈ M.opts) (hG : G.RankLaw) (hGc : (G.macroForm M).RankLaw)
    (hopt : ∀ o, (M.refine o).OnMenu G) (ret : X → Prop)
    (hI : InputsAgree G M w cm κ cont ret) (y : X) (hy : ret y) :
    (G.macroForm M).linValueRepl (fun _ => 1) (macroInputs G M w cm κ cont)
        (fun _ xc => FinDist.pure (dec xc)) (fun _ => 0) (fun _ => 1) (M.p y)
      = (G.augment (fun r _ _ _ => r) fun r _ _ _ x' =>
            if x' ∈ runSet M.cellOf M.term r.2 then r else (dec (M.p x'), M.cellOf x')).linValue
          (fun m => w m.forget) M.followOption (fun m => cm m.forget) (fun m => κ m.forget)
          (fun z => cont z.1) (y, (dec (M.p y), M.cellOf y)) := by
  have hform : G.optionMemory M (fun xc => FinDist.pure (dec xc))
      = G.augment (fun r _ _ _ => r) fun r _ _ _ x' =>
          if x' ∈ runSet M.cellOf M.term r.2 then r else (dec (M.p x'), M.cellOf x') := by
    rw [← EventGameForm.augmentLaw_pure]
    unfold EventGameForm.optionMemory MacroSpec.nextOption
    congr 1
    funext r _ _ _ x'
    split_ifs <;> rfl
  rw [← hform]
  refine (linValueRepl_macro_optionMemory G M w cm κ cont (fun _ xc => FinDist.pure (dec xc)) hG
    hGc hopt (fun _ xc o ho => by rw [FinDist.Charges.of_pure ho]; exact hdec xc)
    (fun xc => FinDist.mass_pure _) ret hI y hy).trans ?_
  exact FinDist.expect_pure (K := K) (dec (M.p y)) _

end MemoryExact

end SafeAgents

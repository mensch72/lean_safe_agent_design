import Trial.Levels.HierarchyOptionsExact

/-!
# Trial: when the inputs of a macro model are the fine data (plan task 6.2, Stage 6)

The exactness theorem `linValueRepl_macro_options` asks that at every retained state the mixed
inputs are the fine data (`InputsAgree`).  Three sufficient conditions, and one check.

* `InputsAgree.of_cells`: the data of every option are the same at all states that the cell weight
  charges.
* `InputsAgree.of_pure`: the cell weight is the point mass at the retained state.
* `InputsAgree.of_lump`: the weighted one-step kernels and constants of the options lump exactly
  along a map through which the cells, the terminal states and the state map factor.
* `linValue_optionForm_one`: with one option used throughout, the behaviour induced on the fine
  form with options has the value of the refinement of this option on the fine form.
-/

namespace SafeAgents

section Cells

variable {S : GameSig} {X K V Xc C Bc O : Type} [Semiring K] [DecidableEq C] [AddCommMonoid V]
  [Module K V]

/-- **the inputs are the fine data when the data do not depend on the state within the cell**: the
cell weights at the images of the retained states have mass 1, and all the states that they charge
have the same data as the retained state: the continuation at terminal states, and elsewhere, for
every option, what is collected until the exit and the coarse image of the weighted exit law.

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
* `ret`: the retained fine states
* `hexits`: the exits of every option from a retained state are retained
* `hterm`: the coarse model ends at the image of a retained state exactly if the fine one does
* `hmass`: the cell weight of the image of a retained state has mass 1
* `hcont`: at a terminal retained state all charged states have the same continuation
* `hsame`: at the other retained states all charged states have the same data for every option

The result is `InputsAgree G M w cm κ cont ret`. -/
theorem InputsAgree.of_cells (G : EventGameForm S X K) (M : MacroSpec S X K Xc C Bc O)
    (w : Move S X → K) (cm : Move S X → V) (κ : Move S X → K) (cont : X → V) (ret : X → Prop)
    (hexits : ∀ y, ret y → ∀ o ∈ M.opts, ∀ y' ∈ (exitKernel G.rank
      (G.linKernel (M.refine o) fun m => w m * κ m).toKern M.cellOf M.term y).support, ret y')
    (hterm : ∀ y, ret y → M.termC (M.p y) = G.isTerminal y)
    (hmass : ∀ y, ret y → (M.μ (M.p y)).mass = 1)
    (hcont : ∀ y, ret y → G.isTerminal y = true → ∀ y', (M.μ (M.p y)).Charges y' →
      cont y' = cont y)
    (hsame : ∀ y, ret y → G.isTerminal y = false → ∀ o ∈ M.opts, ∀ y',
      (M.μ (M.p y)).Charges y' →
        elimConst G.rank (G.linConst (M.refine o) (fun m => w m • cm m) cont)
          (G.linKernel (M.refine o) fun m => w m * κ m).toKern (exitSet M.cellOf M.term y') y'
        = elimConst G.rank (G.linConst (M.refine o) (fun m => w m • cm m) cont)
          (G.linKernel (M.refine o) fun m => w m * κ m).toKern (exitSet M.cellOf M.term y) y ∧
        Meas.map M.p (exitKernel G.rank (G.linKernel (M.refine o) fun m => w m * κ m).toKern
          M.cellOf M.term y')
        = Meas.map M.p (exitKernel G.rank (G.linKernel (M.refine o) fun m => w m * κ m).toKern
          M.cellOf M.term y)) :
    InputsAgree G M w cm κ cont ret := by
  have key : ∀ (d : FinDist K X) (f : X → V) (v : V), d.mass = 1 → (∀ y', d.Charges y' → f y' = v) →
      d.expect f = v := by
    intro d f v hd h
    rw [FinDist.expect_congr d f (fun _ => v) fun p hp hne => h p.1 ⟨p.2, hp, hne⟩]
    have h2 : ∀ l : List (X × K), (l.map fun p => p.2 • v).sum = (l.map Prod.snd).sum • v := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih => simp [ih, add_smul]
    exact (h2 d.entries).trans (by rw [show (d.entries.map Prod.snd).sum = 1 from hd, one_smul])
  refine ⟨hexits, fun y hy ht o ho => ?_, fun y hy ht o ho => ?_, hterm, fun y hy ht => ?_⟩
  · exact key _ _ _ (hmass y hy) fun y' hy' => (hsame y hy ht o ho y' hy').1
  · rw [Meas.bind_eq_expect, Meas.expect_congr (g := fun _ => Meas.map M.p (exitKernel G.rank
      (G.linKernel (M.refine o) fun m => w m * κ m).toKern M.cellOf M.term y))
      fun y' hy' => (hsame y hy ht o ho y' (FinDist.charges_of_mem_support hy')).2,
      ← Meas.bind_eq_expect, Meas.bind_const, FinDist.mass_toFinsupp, hmass y hy, one_smul]
  · exact key _ _ _ (hmass y hy) fun y' hy' => hcont y hy ht y' hy'

/-- **the inputs are the fine data when each retained state has its coarse state for itself**: the
cell weight of the image of a retained state is the point mass at this state.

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
* `ret`: the retained fine states
* `hexits`: the exits of every option from a retained state are retained
* `hterm`: the coarse model ends at the image of a retained state exactly if the fine one does
* `hμ`: the cell weight of the image of a retained state is the point mass at this state

The result is `InputsAgree G M w cm κ cont ret`. -/
theorem InputsAgree.of_pure (G : EventGameForm S X K) (M : MacroSpec S X K Xc C Bc O)
    (w : Move S X → K) (cm : Move S X → V) (κ : Move S X → K) (cont : X → V) (ret : X → Prop)
    (hexits : ∀ y, ret y → ∀ o ∈ M.opts, ∀ y' ∈ (exitKernel G.rank
      (G.linKernel (M.refine o) fun m => w m * κ m).toKern M.cellOf M.term y).support, ret y')
    (hterm : ∀ y, ret y → M.termC (M.p y) = G.isTerminal y)
    (hμ : ∀ y, ret y → M.μ (M.p y) = FinDist.pure y) :
    InputsAgree G M w cm κ cont ret := by
  have h : ∀ y, ret y → ∀ y', (M.μ (M.p y)).Charges y' → y' = y := fun y hy y' hy' => by
    rw [hμ y hy] at hy'
    exact FinDist.Charges.of_pure hy'
  refine .of_cells G M w cm κ cont ret hexits hterm (fun y hy => ?_)
    (fun y hy _ y' hy' => by rw [h y hy y' hy']) (fun y hy _ o _ y' hy' => ?_)
  · rw [hμ y hy]
    exact FinDist.mass_pure y
  · rw [h y hy y' hy']
    exact ⟨rfl, rfl⟩

/-- **the inputs are the fine data under exact lumping**: along a map `q`, through which the cells,
the terminal states and the state map factor, the weighted one-step kernel and the one-step
constant of every option are read from kernels and constants on the lumps; and the cell weight of
the image of a retained state charges only states of its lump.

* `S`: the fine signature
* `X`, `Y`: the fine states and the lumps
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
* `ret`: the retained fine states
* `q`: the lumping
* `rankY`: the rank of the lumps
* `kY`, `cY`: the kernel and the constant of each option on the lumps
* `cellY`, `termY`, `pY`: the cell, the end and the coarse state of a lump
* `hG`: the rank law of `G`
* `hopt`: the refinement of every option charges menu actions only
* `hkY`: the kernels on the lumps lower their rank
* `hk`, `hc`: the kernels and the constants of the options lump exactly
* `hcell`, `htermY`, `hp`: the cells, the terminal states and the state map factor through `q`
* `hexits`: the exits of every option from a retained state are retained
* `hterm`: the coarse model ends at the image of a retained state exactly if the fine one does
* `hmass`: the cell weight of the image of a retained state has mass 1
* `hμ`: it charges only states of the lump of this state
* `hcont`: at a terminal retained state all charged states have the same continuation

The result is `InputsAgree G M w cm κ cont ret`. -/
theorem InputsAgree.of_lump {Y : Type} (G : EventGameForm S X K) (M : MacroSpec S X K Xc C Bc O)
    (w : Move S X → K) (cm : Move S X → V) (κ : Move S X → K) (cont : X → V) (ret : X → Prop)
    (q : X → Y) (rankY : Y → ℕ) (kY : O → Kern K Y Y) (cY : O → Y → V) (cellY : Y → C)
    (termY : Y → Bool) (pY : Y → Xc) (hG : G.RankLaw) (hopt : ∀ o, (M.refine o).OnMenu G)
    (hkY : ∀ o ∈ M.opts, RankDecreasing rankY (kY o))
    (hk : ∀ o ∈ M.opts, ∀ x,
      Meas.map q ((G.linKernel (M.refine o) fun m => w m * κ m).toKern x) = kY o (q x))
    (hc : ∀ o ∈ M.opts, ∀ x, G.linConst (M.refine o) (fun m => w m • cm m) cont x = cY o (q x))
    (hcell : ∀ x, M.cellOf x = cellY (q x)) (htermY : ∀ x, M.term x = termY (q x))
    (hp : ∀ x, M.p x = pY (q x))
    (hexits : ∀ y, ret y → ∀ o ∈ M.opts, ∀ y' ∈ (exitKernel G.rank
      (G.linKernel (M.refine o) fun m => w m * κ m).toKern M.cellOf M.term y).support, ret y')
    (hterm : ∀ y, ret y → M.termC (M.p y) = G.isTerminal y)
    (hmass : ∀ y, ret y → (M.μ (M.p y)).mass = 1)
    (hμ : ∀ y, ret y → ∀ y', (M.μ (M.p y)).Charges y' → q y' = q y)
    (hcont : ∀ y, ret y → G.isTerminal y = true → ∀ y', (M.μ (M.p y)).Charges y' →
      cont y' = cont y) :
    InputsAgree G M w cm κ cont ret := by
  refine .of_cells G M w cm κ cont ret hexits hterm hmass hcont fun y hy _ o ho y' hy' => ?_
  have hkF := (G.linKernel_rankDecreasing hG (M.refine o) (hopt o) fun m => w m * κ m).toKern
  have hZ : ∀ z, Saturated q (exitSet M.cellOf M.term z) (exitSet cellY termY (q z)) := by
    intro z x
    simp only [exitSet, Set.mem_ofPred_eq, hcell, htermY]
  have h1 : ∀ z, elimConst G.rank (G.linConst (M.refine o) (fun m => w m • cm m) cont)
      (G.linKernel (M.refine o) fun m => w m * κ m).toKern (exitSet M.cellOf M.term z) z
      = elimConst rankY (cY o) (kY o) (exitSet cellY termY (q z)) (q z) := by
    intro z
    rw [show G.linConst (M.refine o) (fun m => w m • cm m) cont = cY o ∘ q from funext (hc o ho),
      elimConst_lump q hkF (hkY o ho) (hk o ho) _ _ (hZ z) (cY o)]
    rfl
  have h2 : ∀ z, Meas.map M.p (exitKernel G.rank
      (G.linKernel (M.refine o) fun m => w m * κ m).toKern M.cellOf M.term z)
      = Meas.map pY (elimKernel rankY (kY o) (exitSet cellY termY (q z)) (q z)) := by
    intro z
    rw [← elimKernel_lump q hkF (hkY o ho) (hk o ho) _ _ (hZ z) z, Meas.map_map,
      show M.p = pY ∘ q from funext hp]
    rfl
  rw [h1 y', h1 y, h2 y', h2 y, hμ y hy y' hy']
  exact ⟨rfl, rfl⟩

end Cells

section OneOption

variable {S : GameSig} {X K D V Xc C Bc O : Type} [Semiring K] [AddCommMonoid V] [Module K V]
  [DecidableEq C] [DecidableEq Bc] [DecidableEq O] [NoWait D]

/-- **with one option used throughout, the induced behaviour is the refinement of this option**,
as far as linear metrics can tell: its value on the fine form with options, where an option is to
be chosen, is the value of the refinement on the fine form.  So the choices of an option add
nothing to a value, and for one option `linValueRepl_macro_options` has the conclusion of
`linValueRepl_macro` (its hypotheses are stronger: they speak of all options, and of the terminal
states in both directions).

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
* `hG`: the rank law of `G`
* `hopt`: the refinement of every option charges menu actions only
* `o`: the option
* `ho`: `o` is listed
* `w`: the weight of each fine move (the metric's discounting)
* `cm`: the contribution of each fine move
* `κ`: the factor of each fine move on the value of its landing state
* `cont`: the continuation value at the terminal fine states
* `x`: the fine state

The result is the equation of the two values. -/
theorem linValue_optionForm_one (G : EventGameForm S X K D) (M : MacroSpec S X K Xc C Bc O)
    (knows : S.M → Bool) (hG : G.RankLaw) (hopt : ∀ o, (M.refine o).OnMenu G) (o : O)
    (ho : o ∈ M.opts) (w : Move S X → K) (cm : Move S X → V) (κ : Move S X → K) (cont : X → V)
    (x : X) :
    (G.optionForm M knows).linValue (fun m => m.fineOf.elim 1 w)
        (M.behaviour fun _ _ => FinDist.pure o) (fun m => m.fineOf.elim 0 cm)
        (fun m => m.fineOf.elim 1 κ) (fun z => cont z.1) (x, none)
      = G.linValue w (M.refine o) cm κ cont x := by
  have hkF := (G.linKernel_rankDecreasing hG (M.refine o) (hopt o) fun m => w m * κ m).toKern
  rw [(linValue_optionForm G M knows hG hopt (fun _ _ => FinDist.pure o)
    (fun _ o' ho' => by rw [FinDist.Charges.of_pure ho']; exact ho) w cm κ cont x).1]
  refine (congrFun (linSolve_unique (optionsKernel_rankDecreasing G M hG hopt w κ _) _ _
    fun y => ?_) x).symm
  unfold optionsConst optionsKernel
  split_ifs with ht
  · rw [Meas.expect_zero, add_zero, G.linValue_eq hG w (M.refine o) (hopt o) cm κ cont y]
    have hpre : (G.pre y).entries = [] := by simpa [EventGameForm.isTerminal] using ht
    simp [FinDist.expect, EventGameForm.moveLawAt, EventGameForm.moveLaw, FinDist.reweight,
      FinDist.bind, hpre, ht]
  · have h1 : ((fun _ => FinDist.pure o : Xc → FinDist K O) (M.p y)).expect (fun o =>
        elimConst G.rank (G.linConst (M.refine o) (fun m => w m • cm m) cont)
          (G.linKernel (M.refine o) fun m => w m * κ m).toKern (exitSet M.cellOf M.term y) y)
        = elimConst G.rank (G.linConst (M.refine o) (fun m => w m • cm m) cont)
          (G.linKernel (M.refine o) fun m => w m * κ m).toKern (exitSet M.cellOf M.term y) y :=
      FinDist.expect_pure o _
    have h2 : Meas.bind ((fun _ => FinDist.pure o : Xc → FinDist K O) (M.p y)).toFinsupp
        (fun o => exitKernel G.rank (G.linKernel (M.refine o) fun m => w m * κ m).toKern M.cellOf
          M.term y) = exitKernel G.rank (G.linKernel (M.refine o) fun m => w m * κ m).toKern
          M.cellOf M.term y := by
      beta_reduce
      rw [FinDist.toFinsupp_pure, Meas.pure_bind]
    exact (elimination_step (exitSet M.cellOf M.term y) hkF _ y).trans
      (congrArg₂ (fun a b => a + Meas.expect b (G.linValue w (M.refine o) cm κ cont)) h1.symm
        h2.symm)

end OneOption

end SafeAgents

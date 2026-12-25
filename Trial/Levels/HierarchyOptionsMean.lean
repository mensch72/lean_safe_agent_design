import Trial.Levels.HierarchyOptionsExact

/-!
# Trial: the macro model is exact on average for policies over its options (task 6.2, Stage 6)

Task 6.2 names two forms of exact aggregation, stated there for the trajectory count: at every
state, and for the averages over cells under unresolvability.  This is the second form for linear
metrics and policies over options.  Where the fine data differ between the retained states of a
cell, `InputsAgree` fails, and the coarse value need not be the fine value at each of them; it is
the mean of the fine values over the cell weights when the options keep the cell weights.

* `CellsKept`: an option that starts from the cell weights of a coarse state ends in the cell
  weights of the coarse states that it reaches.  `CellsKept.of_unresolvable`: it holds when the
  weighted exit kernel of every option is unresolvable.
* `linValueRepl_macro_mean`: the coarse value with the inputs `macroInputs` at `xc` is the mean over
  the cell weight of `xc` of the values of the induced behaviour.
-/

namespace SafeAgents

section Kept

variable {S : GameSig} {X K Xc C Bc O : Type} [Semiring K] [DecidableEq C]

/-- **the options keep the cell weights**, for the weights of one linear metric: a named hypothesis,
which unresolvability at each state implies (`CellsKept.of_unresolvable`) and which does not imply
agreement within the cell (`InputsAgree`; `BldgExample.disc_kept`,
`BldgExample.disc_not_inputsAgree`).
The cell weight of a coarse state charges only fine states of this coarse state,
terminal ones exactly if the coarse state is terminal; and for every option, the weighted law of
the exit state from the cell weight of `xc` is the mixture of the cell weights over the coarse
images of the exits.

* `S`: the fine signature
* `X`: the fine states
* `K`: the scalars
* `Xc`, `C`, `Bc`, `O`: the coarse states, the cells that end an option, the coarse information
  states and the options
* `[Semiring K]`: the arithmetic of the weights
* `[DecidableEq C]`: the comparison of the cells
* `G`: the fine form
* `M`: the data of the elimination
* `w`: the weight of each fine move (the metric's discounting)
* `κ`: the factor of each fine move on the value of its landing state

The result is a proposition, the conjunction of the three fields. -/
structure CellsKept (G : EventGameForm S X K) (M : MacroSpec S X K Xc C Bc O)
    (w κ : Move S X → K) : Prop where
  /-- the cell weight of a coarse state lies on this coarse state

  * `S`, `X`, `K`, `Xc`, `C`, `Bc`, `O`, `[Semiring K]`, `[DecidableEq C]`, `G`, `M`, `w`, `κ`: as
    in `CellsKept`
  * `self`: the proof that the cell weights are kept
  * `xc`: the coarse state
  * `y`: the charged fine state -/
  own : ∀ xc y, (M.μ xc).Charges y → M.p y = xc
  /-- it charges terminal states exactly if the coarse state is terminal

  * `S`, `X`, `K`, `Xc`, `C`, `Bc`, `O`, `[Semiring K]`, `[DecidableEq C]`, `G`, `M`, `w`, `κ`: as
    in `CellsKept`
  * `self`: the proof that the cell weights are kept
  * `xc`: the coarse state
  * `y`: the charged fine state -/
  term : ∀ xc y, (M.μ xc).Charges y → G.isTerminal y = M.termC xc
  /-- from the cell weight of `xc` every option ends in the cell weights of the states it reaches

  * `S`, `X`, `K`, `Xc`, `C`, `Bc`, `O`, `[Semiring K]`, `[DecidableEq C]`, `G`, `M`, `w`, `κ`: as
    in `CellsKept`
  * `self`: the proof that the cell weights are kept
  * `xc`: the coarse state
  * `o`: the option -/
  land : ∀ xc, M.termC xc = false → ∀ o ∈ M.opts,
    Meas.bind (M.μ xc).toFinsupp (exitKernel G.rank
      (G.linKernel (M.refine o) fun m => w m * κ m).toKern M.cellOf M.term)
    = Meas.bind (Meas.bind (M.μ xc).toFinsupp fun y => Meas.map M.p (exitKernel G.rank
        (G.linKernel (M.refine o) fun m => w m * κ m).toKern M.cellOf M.term y))
      fun xc' => (M.μ xc').toFinsupp

/-- **unresolvable options keep the cell weights**: it is enough that the weighted exit law of
every option from every fine state is spread over each coarse state by its cell weight.

* `S`: the fine signature
* `X`: the fine states
* `K`: the scalars
* `Xc`, `C`, `Bc`, `O`: the coarse states, the cells that end an option, the coarse information
  states and the options
* `[Semiring K]`: the arithmetic of the weights
* `[DecidableEq C]`: the comparison of the cells
* `G`: the fine form
* `M`: the data of the elimination
* `w`: the weight of each fine move (the metric's discounting)
* `κ`: the factor of each fine move on the value of its landing state
* `hown`: the cell weight of a coarse state lies on this coarse state
* `hterm`: it charges terminal states exactly if the coarse state is terminal
* `hU`: the weighted exit kernel of every option is unresolvable for the cell weights

The result is `CellsKept G M w κ`. -/
theorem CellsKept.of_unresolvable (G : EventGameForm S X K) (M : MacroSpec S X K Xc C Bc O)
    (w κ : Move S X → K) (hown : ∀ xc y, (M.μ xc).Charges y → M.p y = xc)
    (hterm : ∀ xc y, (M.μ xc).Charges y → G.isTerminal y = M.termC xc)
    (hU : ∀ o ∈ M.opts, Unresolvable M.p (fun xc => (M.μ xc).toFinsupp) (exitKernel G.rank
      (G.linKernel (M.refine o) fun m => w m * κ m).toKern M.cellOf M.term)) :
    CellsKept G M w κ := by
  refine ⟨hown, hterm, fun xc _ o ho => ?_⟩
  rw [Meas.bind_assoc]
  exact Meas.expect_congr fun y _ => hU o ho y

end Kept

section Mean

variable {S : GameSig} {X K V Xc C Bc O : Type} [Field K] [DecidableEq K] [DecidableEq C]
  [DecidableEq Xc] [DecidableEq Bc] [DecidableEq O] [AddCommMonoid V] [Module K V]

/-- **the macro model is exact on average for policies over its options** (plan task 6.2, the form
under unresolvability): when the options keep the cell weights, the coarse value with the inputs
`macroInputs` under the policy over options `σc` is, at every coarse state `xc`, the mean over its
cell weight of the values of the behaviour that `σc` induces on the fine form with options.  The
fine values may differ within the cell.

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
* `hG`, `hGc`: the rank laws of the fine form and of the macro form
* `hopt`: the refinement of every option charges menu actions only
* `hσc`: `σc` charges listed options only
* `hK`: the options keep the cell weights
* `xc`: the coarse state

The result is the equation of the coarse value at `xc` and the mean of the fine values. -/
theorem linValueRepl_macro_mean (G : EventGameForm S X K) (M : MacroSpec S X K Xc C Bc O)
    (knows : S.M → Bool) (w : Move S X → K) (cm : Move S X → V) (κ : Move S X → K) (cont : X → V)
    (σc : StatePolicy (macroSig S M.who Bc O M.opts) Xc K)
    (hG : G.RankLaw) (hGc : (G.macroForm M).RankLaw) (hopt : ∀ o, (M.refine o).OnMenu G)
    (hσc : σc.OnMenu (G.macroForm M)) (hK : CellsKept G M w κ) (xc : Xc) :
    (G.macroForm M).linValueRepl (fun _ => 1) (macroInputs G M w cm κ cont) σc
        (fun _ => 0) (fun _ => 1) xc
      = (M.μ xc).expect fun y => (G.optionForm M knows).linValue (fun m => m.fineOf.elim 1 w)
          (M.behaviour σc) (fun m => m.fineOf.elim 0 cm) (fun m => m.fineOf.elim 1 κ)
          (fun z => cont z.1) (y, none) := by
  have hσ : ∀ xc o, (σc () xc).Charges o → o ∈ M.opts := fun xc o ho => hσc () xc o ho
  have hcomm : ∀ (d : FinDist K X) (e : FinDist K O) (f : X → O → V),
      d.expect (fun a => e.expect (f a)) = e.expect fun b => d.expect fun a => f a b := by
    intro d e f
    simp only [← FinDist.expect_toFinsupp, Meas.expect, Finsupp.smul_sum]
    rw [Finsupp.sum_comm]
    refine Finsupp.sum_congr fun b _ => Finsupp.sum_congr fun a _ => ?_
    rw [smul_comm]
  rw [FinDist.expect_congr _ _ (optionsValue G M w cm κ cont (σc ())) fun y _ _ =>
    (linValue_optionForm G M knows hG hopt σc hσ w cm κ cont y.1).1]
  refine congrFun (linSolve_unique (macroInputs_rankDecreasing G M hGc w cm κ cont σc hσ) _
    (fun xc => (M.μ xc).expect (optionsValue G M w cm κ cont (σc ()))) fun xc => ?_).symm xc
  rw [macro_replConst, macro_replKernel_toKern]
  by_cases ht : M.termC xc = true
  · rw [ite_eq_left ht, ite_eq_left ht, Meas.expect_zero, add_zero]
    refine FinDist.expect_congr _ _ _ fun y hy hne => ?_
    rw [optionsValue_eq G M hG hopt w cm κ cont (σc ()) y.1,
      ite_eq_left ((hK.term xc y.1 ⟨y.2, hy, hne⟩).trans ht)]
  · have hf : M.termC xc = false := by simpa using ht
    rw [ite_eq_right ht, ite_eq_right ht, Meas.expect_bind, FinDist.expect_toFinsupp,
      ← FinDist.expect_add_fun]
    have h1 : (M.μ xc).expect (optionsValue G M w cm κ cont (σc ()))
        = (M.μ xc).expect fun y => (show FinDist K O from σc () xc).expect fun o =>
          runValue G.rank (G.linConst (M.refine o) (fun m => w m • cm m) cont)
            (G.linKernel (M.refine o) fun m => w m * κ m).toKern (exitSet M.cellOf M.term y)
            (optionsValue G M w cm κ cont (σc ())) y := by
      refine FinDist.expect_congr _ _ _ fun y hy hne => ?_
      rw [optionsValue_eq G M hG hopt w cm κ cont (σc ()) y.1,
        ite_eq_right (by rw [hK.term xc y.1 ⟨y.2, hy, hne⟩, hf]; simp),
        hK.own xc y.1 ⟨y.2, hy, hne⟩]
      rfl
    rw [h1, hcomm]
    refine FinDist.expect_congr _ _ _ fun o ho hne => ?_
    unfold runValue
    rw [FinDist.expect_add_fun]
    congr 1
    rw [← FinDist.expect_toFinsupp, ← Meas.expect_bind]
    refine (congrArg (fun d => Meas.expect d (optionsValue G M w cm κ cont (σc ())))
      (hK.land xc hf o.1 (hσ xc o.1 ⟨o.2, ho, hne⟩))).trans ?_
    rw [Meas.expect_bind]
    simp only [FinDist.expect_toFinsupp]

end Mean

end SafeAgents

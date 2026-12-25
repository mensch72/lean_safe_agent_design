import Trial.Levels.HierarchyOptionsValue

/-!
# Trial: the macro model is exact for policies over its options (plan task 6.2, Stage 6)

* **The coarse constant and kernel with inputs** in terms of the fine form: `macro_replConst`,
  `macro_replKernel_toKern`; the kernel obeys the rank law when the macro form does:
  `macroInputs_rankDecreasing`.
* **The coarse value is the recursion over exits** at the retained states:
  `linValueRepl_macro_optionsValue`, under `InputsAgree`.
* **The theorem**: `linValueRepl_macro_options`, coarse value with inputs = fine value of the
  induced behaviour, at every retained state.
-/

namespace SafeAgents

section Charges

variable {X K : Type}

/-- **a kernel that charges less has less to charge at the exits**, on the list copies: if `k`
charges only what `k'` charges, then the first-arrival law of `k` charges only what that of `k'`
charges (no rank law).

* `X`: the states
* `K`: the scalars
* `[Semiring K]`, `[NoZeroDivisors K]`, `[NeZero (1 : K)]`: a product of non-zero weights is not
  zero, and 1 is not 0
* `rank`: the rank
* `k`, `k'`: the kernels given by data
* `keep`: the retained states
* `h`: every state charged by `k x` is charged by `k' x`
* `x`, `y`: the source and the state of arrival
* `hy`: the first-arrival law of `k` from `x` charges `y`

The result is that the first-arrival law of `k'` from `x` charges `y`. -/
theorem elimKernelL_charges_mono [Semiring K] [NoZeroDivisors K] [NeZero (1 : K)] (rank : X → ℕ)
    (k k' : FinKernel K X X) (keep : X → Bool) (h : ∀ x y, (k x).Charges y → (k' x).Charges y)
    (x y : X) (hy : (elimKernelL rank k keep x).Charges y) :
    (elimKernelL rank k' keep x).Charges y :=
  rankFix_rel (fun l l' : FinDist K X => ∀ y, l.Charges y → l'.Charges y) rank
    (fun _ _ h0 => h0)
    (fun x v v' hv y hy => by
      obtain ⟨z, hz, hzy⟩ := FinDist.Charges.of_bind hy
      refine FinDist.charges_bind (h x z hz) ?_
      by_cases hk : keep z = true
      · rw [ite_eq_left hk] at hzy ⊢
        exact hzy
      · rw [ite_eq_right hk] at hzy ⊢
        exact hv z y hzy) x y hy

end Charges

section Exactness

variable {S : GameSig} {X K V Xc C Bc O : Type} [Field K] [DecidableEq K] [DecidableEq C]
  [DecidableEq Xc] [DecidableEq Bc] [DecidableEq O] [AddCommMonoid V] [Module K V]

/-- **the coarse constant with the inputs, in terms of the fine form**: at a terminal coarse state
the mean of the continuation over the cell weights, else the mean, over the option drawn and over
the cell weights, of what the metric collects until the option ends.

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
* `σc`: the policy over options
* `xc`: the coarse state

The result is the equation of the constant and the two means. -/
theorem macro_replConst (G : EventGameForm S X K) (M : MacroSpec S X K Xc C Bc O)
    (w : Move S X → K) (cm : Move S X → V) (κ : Move S X → K) (cont : X → V)
    (σc : StatePolicy (macroSig S M.who Bc O M.opts) Xc K) (xc : Xc) :
    (G.macroForm M).replConst (fun _ => 1) (macroInputs G M w cm κ cont) σc (fun _ => 0) xc
      = if M.termC xc then (M.μ xc).expect cont else (show FinDist K O from σc () xc).expect
          fun o => (M.μ xc).expect fun y => elimConst G.rank
            (G.linConst (M.refine o) (fun m => w m • cm m) cont)
            (G.linKernel (M.refine o) fun m => w m * κ m).toKern (exitSet M.cellOf M.term y) y := by
  by_cases ht : M.termC xc = true
  · have hpc : (G.macroForm M).pre xc = FinDist.zero := by simp [EventGameForm.macroForm, ht]
    rw [EventGameForm.replConst, EventGameForm.isTerminal, hpc, ite_eq_left ht,
      FinDist.expect_zero, add_zero]
    rfl
  · have hf : M.termC xc = false := by simpa using ht
    have hpc : (G.macroForm M).pre xc
        = FinDist.pure (α := (macroSig S M.who Bc O M.opts).E × Xc) ((), xc) := by
      simp [EventGameForm.macroForm, hf]
    rw [EventGameForm.replConst, EventGameForm.isTerminal, hpc, ite_eq_right ht,
      FinDist.expect_pure]
    refine (zero_add _).trans (FinDist.expect_congr _ _ _ fun o _ _ => ?_)
    simp [EventGameForm.stepWith, macroInputs, FinDist.expect]

/-- **the coarse kernel with the inputs, in terms of the fine form**: 0 at a terminal coarse
state, else the mixture, over the option drawn and over the cell weights, of the images of the
weighted exit laws (as `macroKernel`, with the weights of the metric).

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
* `σc`: the policy over options
* `xc`: the coarse state

The result is the equation of the two measures on the coarse states. -/
theorem macro_replKernel_toKern (G : EventGameForm S X K) (M : MacroSpec S X K Xc C Bc O)
    (w : Move S X → K) (cm : Move S X → V) (κ : Move S X → K) (cont : X → V)
    (σc : StatePolicy (macroSig S M.who Bc O M.opts) Xc K) (xc : Xc) :
    ((G.macroForm M).replKernel (fun _ => 1) (macroInputs G M w cm κ cont) σc
        (fun _ => 1)).toKern xc
      = if M.termC xc then 0 else Meas.bind (show FinDist K O from σc () xc).toFinsupp fun o =>
          Meas.bind (M.μ xc).toFinsupp fun y => Meas.map M.p (exitKernel G.rank
            (G.linKernel (M.refine o) fun m => w m * κ m).toKern M.cellOf M.term y) := by
  by_cases ht : M.termC xc = true
  · have hpc : (G.macroForm M).pre xc = FinDist.zero := by simp [EventGameForm.macroForm, ht]
    rw [FinKernel.toKern, EventGameForm.replKernel, hpc, ite_eq_left ht]
    rfl
  · have hf : M.termC xc = false := by simpa using ht
    have hpc : (G.macroForm M).pre xc
        = FinDist.pure (α := (macroSig S M.who Bc O M.opts).E × Xc) ((), xc) := by
      simp [EventGameForm.macroForm, hf]
    rw [FinKernel.toKern, EventGameForm.replKernel, hpc, ite_eq_right ht,
      FinDist.toFinsupp_bind, FinDist.toFinsupp_pure, Meas.pure_bind, FinDist.toFinsupp_bind]
    refine Meas.expect_congr fun o _ => ?_
    simp only [EventGameForm.stepWith, macroInputs, Option.getD_some,
      FinDist.toFinsupp_reweight, FinDist.toFinsupp_bind, FinDist.toFinsupp_map,
      exitKernelL_toFinsupp]
    exact Meas.bind_pure (K := K) _

/-- **the coarse kernel with the inputs lowers the coarse rank** when the macro form obeys the
rank law (which `macroForm_wf` gives): a weight can only remove exits.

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
* `hGc`: the rank law of the macro form
* `w`: the weight of each fine move (the metric's discounting)
* `cm`: the contribution of each fine move
* `κ`: the factor of each fine move on the value of its landing state
* `cont`: the continuation value at the terminal fine states
* `σc`: the policy over options
* `hσc`: `σc` charges listed options only

The result is `RankDecreasing M.rankC` of the coarse kernel with the inputs. -/
theorem macroInputs_rankDecreasing (G : EventGameForm S X K) (M : MacroSpec S X K Xc C Bc O)
    (hGc : (G.macroForm M).RankLaw) (w : Move S X → K) (cm : Move S X → V) (κ : Move S X → K)
    (cont : X → V) (σc : StatePolicy (macroSig S M.who Bc O M.opts) Xc K)
    (hσc : ∀ xc o, (σc () xc).Charges o → o ∈ M.opts) :
    RankDecreasing M.rankC ((G.macroForm M).replKernel (fun _ => 1)
      (macroInputs G M w cm κ cont) σc (fun _ => 1)).toKern := by
  classical
  intro xc xc' h
  rw [macro_replKernel_toKern] at h
  split_ifs at h with ht
  · simp at h
  · rw [Finsupp.mem_support_iff, Meas.bind_apply, Meas.expect, Finsupp.sum] at h
    obtain ⟨o, ho, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 := right_ne_zero_of_smul hne
    rw [Meas.bind_apply, Meas.expect, Finsupp.sum] at h1
    obtain ⟨y, hy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    have h2 := Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 (right_ne_zero_of_smul hne))
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 h2
    have h3 : (exitKernelL G.rank (G.linKernel (M.refine o) fun m => w m * κ m) M.cellOf M.term
        y).Charges x' :=
      FinDist.charges_of_mem_support (by rw [exitKernelL_toFinsupp]; exact hx')
    have h4 : (exitKernelL G.rank (G.step (M.refine o)) M.cellOf M.term y).Charges x' := by
      refine elimKernelL_charges_mono G.rank _ _ _ (fun x z hz => ?_) y x' h3
      obtain ⟨m, hm, rfl⟩ := FinDist.charges_map_iff.1 hz
      exact FinDist.charges_map_iff.2 ⟨m, FinDist.charges_reweight hm, rfl⟩
    refine hGc ⟨xc, (), xc, o, M.p x'⟩ ⟨?_, hσc xc o (FinDist.charges_of_mem_support ho), ?_⟩
    · show (if M.termC xc then (FinDist.zero : FinDist K (Unit × Xc))
        else FinDist.pure ((), xc)).Charges ((), xc)
      rw [ite_eq_right ht]
      exact FinDist.charges_pure _
    · exact FinDist.charges_bind (FinDist.charges_of_mem_support hy)
        (FinDist.charges_map_iff.2 ⟨x', h4, rfl⟩)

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
* `hGc`: the rank law of the macro form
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
    (hσc : ∀ xc o, (σc () xc).Charges o → o ∈ M.opts) (hGc : (G.macroForm M).RankLaw)
    (ret : X → Prop) (hI : InputsAgree G M w cm κ cont ret) (y : X) (hy : ret y) :
    (G.macroForm M).linValueRepl (fun _ => 1) (macroInputs G M w cm κ cont) σc
        (fun _ => 0) (fun _ => 1) (M.p y)
      = optionsValue G M w cm κ cont (σc ()) y := by
  induction hn : G.rank y using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    have hcst : (G.macroForm M).replConst (fun _ => 1) (macroInputs G M w cm κ cont) σc
        (fun _ => 0) (M.p y) = optionsConst G M w cm κ cont (σc ()) y := by
      rw [macro_replConst, hI.term y hy]
      unfold optionsConst
      split_ifs with ht
      · exact hI.bound y hy ht
      · exact FinDist.expect_congr _ _ _ fun o ho hne => hI.const y hy (by simpa using ht) o.1
          (hσc _ o.1 ⟨o.2, ho, hne⟩)
    have hker : ((G.macroForm M).replKernel (fun _ => 1) (macroInputs G M w cm κ cont) σc
        (fun _ => 1)).toKern (M.p y) = Meas.map M.p (optionsKernel G M w κ (σc ()) y) := by
      rw [macro_replKernel_toKern, hI.term y hy]
      unfold optionsKernel
      split_ifs with ht
      · exact (Finsupp.mapDomain_zero).symm
      · rw [Meas.map_bind]
        exact Meas.expect_congr fun o ho => hI.kern y hy (by simpa using ht) o
          (hσc _ o (FinDist.charges_of_mem_support ho))
    have hc := macroInputs_rankDecreasing G M hGc w cm κ cont σc hσc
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
* `hG`, `hGc`: the rank laws of the fine form and of the macro form
* `hopt`: the refinement of every option charges menu actions only
* `hσc`: `σc` charges listed options only
* `ret`: the retained fine states
* `hI`: at the retained states the inputs are the fine data
* `y`: the fine state
* `hy`: `y` is retained

The result is the equation of the coarse value at `p y` and the fine value at `(y, none)`. -/
theorem linValueRepl_macro_options (G : EventGameForm S X K) (M : MacroSpec S X K Xc C Bc O)
    (knows : S.M → Bool)
    (w : Move S X → K) (cm : Move S X → V) (κ : Move S X → K) (cont : X → V)
    (σc : StatePolicy (macroSig S M.who Bc O M.opts) Xc K)
    (hG : G.RankLaw) (hGc : (G.macroForm M).RankLaw) (hopt : ∀ o, (M.refine o).OnMenu G)
    (hσc : σc.OnMenu (G.macroForm M))
    (ret : X → Prop) (hI : InputsAgree G M w cm κ cont ret) (y : X) (hy : ret y) :
    (G.macroForm M).linValueRepl (fun _ => 1) (macroInputs G M w cm κ cont) σc
        (fun _ => 0) (fun _ => 1) (M.p y)
      = (G.optionForm M knows).linValue (fun m => m.fineOf.elim 1 w) (M.behaviour σc)
          (fun m => m.fineOf.elim 0 cm) (fun m => m.fineOf.elim 1 κ) (fun z => cont z.1)
          (y, none) := by
  rw [linValueRepl_macro_optionsValue G M w cm κ cont σc hG hopt (fun xc o ho => hσc () xc o ho)
    hGc ret hI y hy]
  exact (linValue_optionForm G M knows hG hopt σc (fun xc o ho => hσc () xc o ho) w cm κ cont
    y).1.symm

end Exactness

end SafeAgents

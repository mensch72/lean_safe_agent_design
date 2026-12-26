import Trial.Levels.VersionsStoppingLaws

/-!
# Options that end by themselves

In the library an option ends as soon as the state leaves the cell in which it was chosen.  Here
each option has a rule of its own for this: `ends o y x'` is the chance that option `o` ends when
the state goes from `y` to `x'`.  So an option may end when something is reached, or at a time that
the state shows, while others go on in the same states.  Where the play ends every option ends.

* The model with the running option in the actions and a mark in the state, which changes whenever
  an option ends, is one of the present kind (`Trial/Levels/VersionsStoppingForm.lean`).
* So the present theorem on policies over options applies to it.  In terms of the original model it
  says (`coarseValue_eq`): if each option gives the same mean and the same law of coarse states from
  the weights of a coarse state as from its fine states (`Agree`), then the coarse value is the
  value of the behaviour that draws an option, follows it until it ends, and then draws the next.
* The present version is the special case in which an option ends as soon as its cell is left
  (`stopKernel_of_cells`, `stopConst_of_cells`).
-/

namespace SafeAgents

namespace StopRule

variable {S : GameSig} {X K V Xc C Bc O : Type}

section Exact

variable [Field K] [DecidableEq O] (G : EventGameForm S X K) (M : MacroSpec S X K Xc C Bc O)
  (ends : O → X → X → K)

/-- What the list of ends shows can happen.

* `S`, `X`, `K`, `Xc`, `C`, `Bc`, `O`: the signature, the states, the scalars, the coarse states,
  the cells of the present version, what is known in the coarse states and the options
* `[Field K]`: the arithmetic of the scalars
* `[DecidableEq O]`: options can be compared
* `G`, `M`, `ends`: the model, the coarse model with its options and the rule by which each option
  ends
* `o`: the option
* `x₀`, `b`: the state in which it starts, and the mark
* `n`: a bound on the number of steps
* `x`: the present state
* `z`: a state in the list of ends
* `h`: the hypothesis that it is there with some weight

The result is that the option can end there. -/
theorem canEnd_of_charges (o : O) (x₀ : X) (b : Bool) (n : ℕ) : ∀ x z,
    (rankRec (elimStepL ((form G M ends).step ((spec M).refine o)) (exitKeep (spec M).cellOf
      (spec M).term (x₀, b))) (fun _ => FinDist.zero) n (x, b)).Charges z →
    CanEnd G M ends o x z.1 := by
  induction n with
  | zero => rintro x z ⟨c, hc, -⟩; cases hc
  | succ n ih =>
    intro x z h
    rw [rankRec, elimStepL] at h
    obtain ⟨z₁, h1, h2⟩ := FinDist.Charges.of_bind h
    obtain ⟨m, hm, rfl⟩ := FinDist.charges_map_iff.1 h1
    obtain ⟨q', hq', hm⟩ := FinDist.Charges.of_bind hm
    obtain ⟨a, ha, hm⟩ := FinDist.Charges.of_bind hm
    obtain ⟨z₂, hz₂, rfl⟩ := FinDist.charges_map_iff.1 hm
    obtain ⟨q, hq, rfl⟩ := FinDist.charges_map_iff.1 hq'
    change (if o ∈ M.opts then (M.refine o q.1 q.2).map fun a => (a, o)
      else FinDist.zero : FinDist K (S.A × O)).Charges a at ha
    split_ifs at ha with ho
    swap
    · obtain ⟨c, hc, -⟩ := ha; cases hc
    obtain ⟨a', ha', rfl⟩ := FinDist.charges_map_iff.1 ha
    obtain ⟨x', hx', c, hc, hne⟩ := FinDist.Charges.of_bind hz₂
    have hk : ∀ c : Bool, exitKeep (spec M).cellOf (spec M).term (x₀, b) (x', c)
        = (!decide (c = b) || M.term x') := fun c => rfl
    rcases List.mem_cons.1 hc with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      have hne' : chance M ends o q.2 x' ≠ 1 := fun h => hne (by simp [h])
      have ht : M.term x' = false := by
        by_contra ht
        exact hne' (by simp [chance, ht])
      rw [hk, ht] at h2
      simp only [decide_true, Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false] at h2
      exact .later hq ha' hx' hne' (ih x' z h2)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.1 h)
      rw [hk, show (!decide ((!b) = b)) = true by cases b <;> rfl, Bool.true_or,
        ite_eq_left rfl] at h2
      rw [FinDist.Charges.of_pure h2]
      exact .now hq ha' hx' hne

variable [DecidableEq K] [DecidableEq Xc] [DecidableEq Bc]

/-- The coarse model of the model with the mark has a rank that every step lowers.

* `S`, `X`, `K`, `Xc`, `C`, `Bc`, `O`: the signature, the states, the scalars, the coarse states,
  the cells of the present version, what is known in the coarse states and the options
* `[Field K]`: the arithmetic of the scalars
* `[DecidableEq O]`: options can be compared
* `G`, `M`, `ends`: the model, the coarse model with its options and the rule by which each option
  ends
* `[DecidableEq K]`: scalars can be compared
* `[DecidableEq Xc]`: coarse states can be compared
* `[DecidableEq Bc]`: what is known in them can be compared
* `hrank`: the hypothesis that an option leads to coarse states of lower rank

The result is the rank law. -/
theorem macro_rankLaw (hrank : ∀ xc o y y', M.termC xc = false → o ∈ M.opts → (M.μ xc).Charges y →
    CanEnd G M ends o y y' → M.rankC (M.p y') < M.rankC xc) :
    ((form G M ends).macroForm (spec M)).RankLaw := by
  rintro ⟨⟨xc, b⟩, e, y, o, dst⟩ ⟨h1, h2, h3⟩
  change (if M.termC xc then FinDist.zero else FinDist.pure ((), (xc, b)) :
    FinDist K (Unit × Xc × Bool)).Charges (e, y) at h1
  split_ifs at h1 with ht
  · obtain ⟨c, hc, -⟩ := h1; cases hc
  obtain ⟨-, rfl⟩ := Prod.mk.inj (FinDist.Charges.of_pure h1)
  obtain ⟨y', hy', h⟩ := FinDist.Charges.of_bind h3
  obtain ⟨z, hz, rfl⟩ := FinDist.charges_map_iff.1 h
  obtain ⟨y₀, hy₀, rfl⟩ := FinDist.charges_map_iff.1 hy'
  exact hrank xc o y₀ z.1 (by simpa using ht) h2 hy₀ (canEnd_of_charges G M ends o y₀ b _ y₀ z hz)

variable (w κ : Move S X → K) [AddCommMonoid V] [Module K V] (cm : Move S X → V) (cont : X → V)

/-- **The coarse value is the value of the behaviour that draws options which end by themselves.**
If the options look the same from all fine states of a coarse state, then at each state in which
options may start the coarse value is the value of the behaviour that draws an option by the coarse
state, follows it until it ends by its own rule or the play ends, and then draws the next.

* `S`, `X`, `K`, `V`, `Xc`, `C`, `Bc`, `O`: the signature, the states, the scalars, the values, the
  coarse states, the cells of the present version, what is known in the coarse states and the
  options
* `[Field K]`: the arithmetic of the scalars
* `[DecidableEq O]`: options can be compared
* `G`, `M`, `ends`: the model, the coarse model with its options and the rule by which each option
  ends
* `[DecidableEq K]`: scalars can be compared
* `[DecidableEq Xc]`: coarse states can be compared
* `[DecidableEq Bc]`: what is known in them can be compared
* `w`, `κ`: the weight of a move and its factor on what follows
* `[AddCommMonoid V]`: values can be added
* `[Module K V]`: and multiplied by scalars
* `cm`, `cont`: what a move brings and the value where the play ends
* `knows`: who knows which option runs (the values do not depend on it)
* `σc`: the law of the next option for each coarse state
* `hG`: the hypothesis that every move lowers the rank
* `hopt`: the hypothesis that the options do what is on offer
* `hσc`: the hypothesis that only options of the list are drawn
* `hrank`: the hypothesis that an option leads to coarse states of lower rank
* `ret`: the states in which options may start
* `h`: the hypothesis that the options look the same
* `y`, `hy`: such a state
* `b`: the mark at the start, which does not matter

The result is the equality of the coarse value, given by `stopConst` and `stopKernel` of the
original model, and the value of the behaviour in the model that keeps the running option and the
mark. -/
theorem coarseValue_eq (knows : S.M → Bool) (σc : StatePolicy (macroSig S M.who Bc O M.opts) Xc K)
    (hG : G.RankLaw) (hopt : ∀ o ∈ M.opts, (M.refine o).OnMenu G)
    (hσc : ∀ xc o, (σc () xc).Charges o → o ∈ M.opts)
    (hrank : ∀ xc o y y', M.termC xc = false → o ∈ M.opts → (M.μ xc).Charges y →
      CanEnd G M ends o y y' → M.rankC (M.p y') < M.rankC xc)
    {ret : X → Prop} (h : Agree G M ends w κ cm cont ret) (y : X) (hy : ret y) (b : Bool) :
    coarseValue G M ends w κ cm cont (σc ()) (M.p y)
      = ((form G M ends).optionForm (spec M) knows).linValue
          (fun m => m.fineOf.elim 1 fun m => w (under m)) ((spec M).behaviour fun e z => σc e z.1)
          (fun m => m.fineOf.elim 0 fun m => cm (under m))
          (fun m => m.fineOf.elim 1 fun m => κ (under m)) (fun z => cont z.1.1) ((y, b), none) := by
  have hGc := macro_rankLaw G M ends hrank
  rw [← linValueRepl_macro_options (form G M ends) (spec M) knows (fun m => w (under m))
    (fun m => cm (under m)) (fun m => κ (under m)) (fun z => cont z.1) (fun e z => σc e z.1)
    (form_rankLaw G M ends hG) hGc (refine_onMenu G M ends hopt) (fun _ z o ho => hσc z.1 o ho)
    (fun z => ret z.1) (inputsAgree G M ends w κ cm cont hG hopt h) (y, b) hy]
  have hk := macroInputs_rankDecreasing (form G M ends) (spec M) hGc (fun m => w (under m))
    (fun m => cm (under m)) (fun m => κ (under m)) (fun z => cont z.1) (fun e z => σc e z.1)
    fun z o ho => hσc z.1 o ho
  have hE := fun o ho x b => elimKernel_marked G M ends w κ hG hopt o ho b
    (exitSet (spec M).cellOf (spec M).term (x, b)) (fun z => Iff.rfl) _ x (Nat.lt_succ_self _)
  have hC := fun o ho x b => elimConst_marked G M ends w κ cm cont hG hopt o ho b
    (exitSet (spec M).cellOf (spec M).term (x, b)) (fun z => Iff.rfl) _ x (Nat.lt_succ_self _)
  have hp : ∀ z, Meas.map Prod.fst ((((form G M ends).macroForm (spec M)).replKernel (fun _ => 1)
      (macroInputs (form G M ends) (spec M) (fun m => w (under m)) (fun m => cm (under m))
        (fun m => κ (under m)) fun z => cont z.1) (fun e z => σc e z.1) fun _ => 1).toKern z)
      = if M.termC z.1 then 0 else Meas.bind (show FinDist K O from σc () z.1).toFinsupp fun o =>
        Meas.bind (M.μ z.1).toFinsupp fun y => Meas.map M.p (stopKernel G M ends w κ o y) := by
    rintro ⟨xc, b⟩
    refine (congrArg (Meas.map Prod.fst) (macro_replKernel_toKern (form G M ends) (spec M)
      _ _ _ _ _ (xc, b))).trans ?_
    change Meas.map Prod.fst (if M.termC xc then 0 else _) = _
    split_ifs with ht
    · exact Finsupp.mapDomain_zero
    rw [Meas.map_bind]
    refine Meas.expect_congr fun o ho => ?_
    rw [Meas.map_bind]
    change Meas.bind ((M.μ xc).map fun y' => (y', b)).toFinsupp _ = _
    rw [FinDist.toFinsupp_map]
    refine (Meas.expect_map _ _ _).trans (congrArg _ (funext fun y' => ?_))
    rw [exitKernel, hE o (hσc xc o (FinDist.charges_of_mem_support ho)) y' b, Meas.map_map,
      Meas.map_map]
    rfl
  have hc : ∀ z, ((form G M ends).macroForm (spec M)).replConst (fun _ => 1)
      (macroInputs (form G M ends) (spec M) (fun m => w (under m)) (fun m => cm (under m))
        (fun m => κ (under m)) fun z => cont z.1) (fun e z => σc e z.1) (fun _ => 0) z
      = if M.termC z.1 then (M.μ z.1).expect cont else (show FinDist K O from σc () z.1).expect
        fun o => (M.μ z.1).expect (stopConst G M ends w κ cm cont o) := by
    rintro ⟨xc, b⟩
    refine (macro_replConst (form G M ends) (spec M) _ _ _ _ _ (xc, b)).trans ?_
    change (if M.termC xc then _ else _) = _
    split_ifs with ht
    · exact FinDist.expect_map (fun y' => (y', b)) (M.μ xc) _
    refine FinDist.expect_congr _ _ _ fun o ho hne => ?_
    refine (FinDist.expect_map (fun y' => (y', b)) (M.μ xc) _).trans
      (congrArg _ (funext fun y' => ?_))
    exact hC o.1 (hσc xc o.1 ⟨o.2, ho, hne⟩) y' b
  have hk' : RankDecreasing M.rankC fun xc => if M.termC xc then 0 else
      Meas.bind (show FinDist K O from σc () xc).toFinsupp fun o =>
        Meas.bind (M.μ xc).toFinsupp fun y => Meas.map M.p (stopKernel G M ends w κ o y) :=
    fun xc xc' hx => by
      classical
      have hx := (congrArg Finsupp.support (hp (xc, true))).symm ▸ hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hx)
      exact hk (xc, true) z hz
  unfold EventGameForm.linValueRepl
  rw [funext hc]
  exact (congrFun (linSolve_lump Prod.fst hk hk' _ hp) (M.p y, b)).symm

end Exact

/-! ## The present version: an option ends as soon as its cell is left -/

section Cells

variable [Field K] [DecidableEq C] (G : EventGameForm S X K) (M : MacroSpec S X K Xc C Bc O)
  (w κ : Move S X → K) [AddCommMonoid V] [Module K V]

/-- The rule of the present version: an option ends as soon as a step leaves the cell.

* `S`, `X`, `K`, `Xc`, `C`, `Bc`, `O`: the signature, the states, the scalars, the coarse states,
  the cells of the present version, what is known in the coarse states and the options
* `[Field K]`: the arithmetic of the scalars
* `[DecidableEq C]`: cells can be compared
* `M`: the coarse model with its cells

The result is 1 for such a step and 0 for any other. -/
def leaving (M : MacroSpec S X K Xc C Bc O) : O → X → X → K :=
  fun _ y x' => if M.cellOf x' = M.cellOf y then 0 else 1

variable (hpre : ∀ x q, (G.pre x).Charges q → M.cellOf q.2 = M.cellOf x)
include hpre

/-- One step under this rule: it goes on inside the cell and ends outside.

* `S`, `X`, `K`, `V`, `Xc`, `C`, `Bc`, `O`: the signature, the states, the scalars, the values, the
  coarse states, the cells of the present version, what is known in the coarse states and the
  options
* `[Field K]`: the arithmetic of the scalars
* `[DecidableEq C]`: cells can be compared
* `G`, `M`, `w`, `κ`: the model, the coarse model with its options, the weight of a move and its
  factor on what follows
* `[AddCommMonoid V]`: values can be added
* `[Module K V]`: and multiplied by scalars
* `hpre`: the hypothesis that draws do not leave the cell
* `o`: the option
* `x`: the state
* `f`, `g`: what is counted if the option goes on, and if it ends

The result writes both together as one mean over the next states. -/
theorem expect_leaving (o : O) (x : X) (f g : X → V) :
    Meas.expect (goOn G M (leaving M) w κ o x) f + Meas.expect (stopAt G M (leaving M) w κ o x) g
      = Meas.expect ((G.linKernel (M.refine o) fun m => w m * κ m).toKern x) fun x' =>
          if x' ∈ exitSet M.cellOf M.term x then f x' else g x' := by
  rw [goOn, stopAt, expect_step, expect_step, expect_step]
  simp only [← FinDist.expect_add_fun]
  refine FinDist.expect_congr _ _ _ fun q hq hne => ?_
  have hc := hpre x q.1 ⟨q.2, hq, hne⟩
  refine congrArg _ (funext fun a => congrArg _ (funext fun x' => ?_))
  have hZ : x' ∈ exitSet M.cellOf M.term x ↔ M.cellOf x' = M.cellOf x ∧ M.term x' = false := Iff.rfl
  simp only [chance, leaving, hc]
  by_cases h1 : M.cellOf x' = M.cellOf x <;> cases h2 : M.term x' <;> simp [hZ, h1, h2]

variable (hG : G.RankLaw) (hopt : ∀ o ∈ M.opts, (M.refine o).OnMenu G)
include hG hopt

/-- **The law of the end is the present one**, if options end as soon as the cell is left.

* `S`, `X`, `K`, `Xc`, `C`, `Bc`, `O`: the signature, the states, the scalars, the coarse states,
  the cells of the present version, what is known in the coarse states and the options
* `[Field K]`: the arithmetic of the scalars
* `[DecidableEq C]`: cells can be compared
* `G`, `M`, `w`, `κ`: the model, the coarse model with its options, the weight of a move and its
  factor on what follows
* `hpre`: the hypothesis that draws do not leave the cell
* `hG`: the hypothesis that every move lowers the rank
* `hopt`: the hypothesis that the options do what is on offer
* `o`: the option
* `ho`: the hypothesis that it is one of the options
* `x`: the state

The result is the equation. -/
theorem stopKernel_of_cells (o : O) (ho : o ∈ M.opts) (x : X) :
    stopKernel G M (leaving M) w κ o x = exitKernel G.rank
      (G.linKernel (M.refine o) fun m => w m * κ m).toKern M.cellOf M.term x := by
  obtain ⟨r1, -⟩ := step_rank G M (leaving M) w κ hG hopt o ho
  have hk := (G.linKernel_rankDecreasing hG (M.refine o) (hopt o ho) fun m => w m * κ m).toKern
  induction hn : G.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [exitKernel, elimKernel_eq _ hk, Meas.bind_eq_expect, stopKernel, linSolve_eq r1,
      ← stopKernel, add_comm]
    refine (congrArg₂ (· + ·) rfl (Meas.bind_pure (K := K) _).symm).trans
      ((expect_leaving G M w κ hpre o x _ _).trans (Meas.expect_congr fun x' hx' => ?_))
    by_cases h : x' ∈ exitSet M.cellOf M.term x
    · have h1 : exitSet M.cellOf M.term x' = exitSet M.cellOf M.term x := by
        ext z; exact ⟨fun hz => ⟨hz.1.trans h.1, hz.2⟩, fun hz => ⟨hz.1.trans h.1.symm, hz.2⟩⟩
      rw [ite_eq_left h, ite_eq_left h, ih _ (hn ▸ hk x x' hx') x' rfl, exitKernel]
      congr 1
    · rw [ite_eq_right h, ite_eq_right h]

/-- **What an option brings until it ends is the present quantity**, if options end as soon as the
cell is left.

* `S`, `X`, `K`, `V`, `Xc`, `C`, `Bc`, `O`: the signature, the states, the scalars, the values, the
  coarse states, the cells of the present version, what is known in the coarse states and the
  options
* `[Field K]`: the arithmetic of the scalars
* `[DecidableEq C]`: cells can be compared
* `G`, `M`, `w`, `κ`: the model, the coarse model with its options, the weight of a move and its
  factor on what follows
* `[AddCommMonoid V]`: values can be added
* `[Module K V]`: and multiplied by scalars
* `hpre`: the hypothesis that draws do not leave the cell
* `hG`: the hypothesis that every move lowers the rank
* `hopt`: the hypothesis that the options do what is on offer
* `cm`: what a move brings
* `cont`: the value where the play ends
* `o`: the option
* `ho`: the hypothesis that it is one of the options
* `x`: the state

The result is the equation. -/
theorem stopConst_of_cells (cm : Move S X → V) (cont : X → V) (o : O) (ho : o ∈ M.opts) (x : X) :
    stopConst G M (leaving M) w κ cm cont o x = elimConst G.rank
      (G.linConst (M.refine o) (fun m => w m • cm m) cont)
      (G.linKernel (M.refine o) fun m => w m * κ m).toKern (exitSet M.cellOf M.term x) x := by
  obtain ⟨r1, -⟩ := step_rank G M (leaving M) w κ hG hopt o ho
  have hk := (G.linKernel_rankDecreasing hG (M.refine o) (hopt o ho) fun m => w m * κ m).toKern
  induction hn : G.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [elimConst, linSolve_eq (restrictTo_rankDecreasing _ hk), ← elimConst, expect_restrictTo,
      stopConst, linSolve_eq r1, ← stopConst]
    refine congrArg _ (((add_zero _).symm.trans (congrArg₂ (· + ·) rfl
      (by simp [Meas.expect] : Meas.expect (stopAt G M (leaving M) w κ o x) (fun _ => (0 : V)) = 0
        ).symm)).trans ((expect_leaving G M w κ hpre o x _ _).trans
          (Meas.expect_congr fun x' hx' => ?_)))
    by_cases h : x' ∈ exitSet M.cellOf M.term x
    · have h1 : exitSet M.cellOf M.term x' = exitSet M.cellOf M.term x := by
        ext z; exact ⟨fun hz => ⟨hz.1.trans h.1, hz.2⟩, fun hz => ⟨hz.1.trans h.1.symm, hz.2⟩⟩
      rw [ite_eq_left h, ite_eq_left h, ih _ (hn ▸ hk x x' hx') x' rfl]
      congr 1
    · rw [ite_eq_right h, ite_eq_right h]

end Cells

end StopRule

end SafeAgents

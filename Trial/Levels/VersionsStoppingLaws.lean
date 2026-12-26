import Trial.Levels.VersionsStoppingForm

/-!
# Options that end by themselves: the present hypotheses hold for the model with a mark

The model with the running option in the actions and a mark in the state, which changes whenever an
option ends, is one of the present kind (`Trial/Levels/VersionsStoppingForm.lean`).  In it the law
of the state in which an option ends is the one of the original model, with the mark changed
(`elimKernel_marked`), and what an option brings until then is the same (`elimConst_marked`).  So
the hypotheses of the present theorem on policies over options hold if the options look the same
from all fine states of a coarse state (`inputsAgree`).  The theorem itself is in
`Trial/Levels/VersionsStopping.lean`.
-/

namespace SafeAgents

namespace StopRule

variable {S : GameSig} {X K V Xc C Bc O : Type}

section Laws

variable [Field K] [DecidableEq O] (G : EventGameForm S X K) (M : MacroSpec S X K Xc C Bc O)
  (ends : O → X → X → K) (w κ : Move S X → K) [AddCommMonoid V] [Module K V] (cm : Move S X → V)
  (cont : X → V)

/-- The mean over the states to which one weighted step leads.

* `S`, `X`, `K`, `V`: the signature, the states, the scalars and the values
* `[Field K]`: the arithmetic of the scalars
* `G`: the model
* `[AddCommMonoid V]`: values can be added
* `[Module K V]`: and multiplied by scalars
* `σ`: the policy
* `κ`: the factor of each move
* `x`: the state
* `v`: what is counted

The result writes it as a mean over draws, actions and landing states. -/
theorem expect_step (σ : StatePolicy S X K) (x : X) (v : X → V) :
    Meas.expect ((G.linKernel σ κ).toKern x) v
      = (G.pre x).expect fun q => (σ q.1 q.2).expect fun a => (G.land q.1 q.2 a).expect fun x' =>
          κ ⟨x, q.1, q.2, a, x'⟩ • v x' := by
  simp only [EventGameForm.linKernel, EventGameForm.moveLaw, FinKernel.toKern,
    FinDist.expect_toFinsupp, FinDist.expect_map, FinDist.expect_reweight, FinDist.expect_bind]

/-- **One step in the model with the mark**: the option goes on and the mark stays, or it ends and
the mark changes.

* `S`, `X`, `K`, `V`, `Xc`, `C`, `Bc`, `O`: the signature, the states, the scalars, the values, the
  coarse states, the cells of the present version, what is known in the coarse states and the
  options
* `[Field K]`: the arithmetic of the scalars
* `[DecidableEq O]`: options can be compared
* `G`, `M`, `ends`, `w`, `κ`: the model, the coarse model with its options, the rule by which each
  option ends, the weight of a move and its factor on what follows
* `[AddCommMonoid V]`: values can be added
* `[Module K V]`: and multiplied by scalars
* `o`: the option
* `ho`: the hypothesis that it is one of the options
* `x`, `b`: the state and the mark
* `v`: what is counted

The result writes the mean over the next states by `goOn` and `stopAt`. -/
theorem expect_marked (o : O) (ho : o ∈ M.opts) (x : X) (b : Bool) (v : X × Bool → V) :
    Meas.expect (((form G M ends).linKernel ((spec M).refine o)
        fun m => w (under m) * κ (under m)).toKern (x, b)) v
      = Meas.expect (goOn G M ends w κ o x) (fun x' => v (x', b))
        + Meas.expect (stopAt G M ends w κ o x) fun x' => v (x', !b) := by
  rw [goOn, stopAt, expect_step, expect_step, expect_step]
  simp only [form, spec, under, ho, ite_true, FinDist.expect_map, FinDist.expect_bind,
    ← FinDist.expect_add_fun]
  refine congrArg _ (funext fun q => (FinDist.expect_map ..).trans
    (congrArg _ (funext fun a => congrArg _ (funext fun x' => ?_))))
  simp [FinDist.expect, smul_smul, mul_comm]

/-- What one step brings is the same in the model with the mark.

* `S`, `X`, `K`, `V`, `Xc`, `C`, `Bc`, `O`: the signature, the states, the scalars, the values, the
  coarse states, the cells of the present version, what is known in the coarse states and the
  options
* `[Field K]`: the arithmetic of the scalars
* `[DecidableEq O]`: options can be compared
* `G`, `M`, `ends`, `w`: the model, the coarse model with its options, the rule by which each option
  ends and the weight of a move
* `[AddCommMonoid V]`: values can be added
* `[Module K V]`: and multiplied by scalars
* `cm`, `cont`: what a move brings and the value where the play ends
* `o`: the option
* `ho`: the hypothesis that it is one of the options
* `x`, `b`: the state and the mark

The result is the equality. -/
theorem linConst_marked (o : O) (ho : o ∈ M.opts) (x : X) (b : Bool) :
    (form G M ends).linConst ((spec M).refine o) (fun m => w (under m) • cm (under m))
        (fun z => cont z.1) (x, b)
      = G.linConst (M.refine o) (fun m => w m • cm m) cont x := by
  have ht : (form G M ends).isTerminal (x, b) = G.isTerminal x := by
    simp [EventGameForm.isTerminal, form, FinDist.map]
  simp only [EventGameForm.linConst, ht, EventGameForm.moveLaw, FinDist.expect_bind,
    FinDist.expect_map]
  simp only [form, spec, under, ho, ite_true, FinDist.expect_map, FinDist.expect_bind]
  congr 1
  refine congrArg _ (funext fun q => (FinDist.expect_map ..).trans
    (congrArg _ (funext fun a => congrArg _ (funext fun x' => ?_))))
  simp [FinDist.expect, ← add_smul]

omit [DecidableEq O] in
/-- An option goes on only where the play does not end.

* `S`, `X`, `K`, `Xc`, `C`, `Bc`, `O`: the signature, the states, the scalars, the coarse states,
  the cells of the present version, what is known in the coarse states and the options
* `[Field K]`: the arithmetic of the scalars
* `G`, `M`, `ends`, `w`, `κ`: the model, the coarse model with its options, the rule by which each
  option ends, the weight of a move and its factor on what follows
* `o`: the option
* `x`, `x'`: the state and the next one
* `h`: the hypothesis that the option goes on there with some weight

The result is that the play does not end in the next state. -/
theorem term_of_goOn {o : O} {x x' : X} (h : x' ∈ (goOn G M ends w κ o x).support) :
    M.term x' = false := by
  classical
  by_contra ht
  rw [Bool.not_eq_false] at ht
  refine Finsupp.mem_support_iff.1 h ?_
  have h1 : goOn G M ends w κ o x x'
      = Meas.expect (goOn G M ends w κ o x) (fun y => if y = x' then (1 : K) else 0) := by
    simp [Meas.expect, Finsupp.sum_ite_eq']
  rw [h1, goOn, expect_step]
  have h2 : ∀ (q : S.E × X) (a : S.A) (y : X), (w ⟨x, q.1, q.2, a, y⟩ * κ ⟨x, q.1, q.2, a, y⟩
      * (1 - chance M ends o q.2 y)) • (if y = x' then (1 : K) else 0) = 0 := fun q a y => by
    by_cases hy : y = x'
    · rw [chance, hy, ht]; simp
    · simp [hy]
  simp only [h2]
  simp [FinDist.expect]

variable (hG : G.RankLaw) (hopt : ∀ o ∈ M.opts, (M.refine o).OnMenu G)
include hG hopt

omit [DecidableEq O] in
/-- Every step under an option lowers the rank.

* `S`, `X`, `K`, `Xc`, `C`, `Bc`, `O`: the signature, the states, the scalars, the coarse states,
  the cells of the present version, what is known in the coarse states and the options
* `[Field K]`: the arithmetic of the scalars
* `G`, `M`, `ends`, `w`, `κ`: the model, the coarse model with its options, the rule by which each
  option ends, the weight of a move and its factor on what follows
* `hG`: the hypothesis that every move of the original model does
* `hopt`: the hypothesis that the options do what is on offer
* `o`: the option
* `ho`: the hypothesis that it is one of the options

The result is this for `goOn` and `stopAt`. -/
theorem step_rank (o : O) (ho : o ∈ M.opts) : RankDecreasing G.rank (goOn G M ends w κ o)
    ∧ RankDecreasing G.rank (stopAt G M ends w κ o) :=
  ⟨(G.linKernel_rankDecreasing hG (M.refine o) (hopt o ho) _).toKern,
    (G.linKernel_rankDecreasing hG (M.refine o) (hopt o ho) _).toKern⟩

omit hopt in
/-- The model with the mark has a rank that every move lowers.

* `S`, `X`, `K`, `Xc`, `C`, `Bc`, `O`: the signature, the states, the scalars, the coarse states,
  the cells of the present version, what is known in the coarse states and the options
* `[Field K]`: the arithmetic of the scalars
* `[DecidableEq O]`: options can be compared
* `G`, `M`, `ends`: the model, the coarse model with its options and the rule by which each option
  ends
* `hG`: the hypothesis that this holds for the original model

The result is the rank law. -/
theorem form_rankLaw : (form G M ends).RankLaw := by
  rintro ⟨⟨x, b⟩, e, ⟨y, b'⟩, a, z⟩ ⟨h1, h2, h3⟩
  obtain ⟨q, hq, hq'⟩ := FinDist.charges_map_iff.1 h1
  obtain ⟨x', hx', hz⟩ := FinDist.Charges.of_bind h3
  have h4 : z.1 = x' := by
    obtain ⟨c, hc, -⟩ := hz
    rcases List.mem_cons.1 hc with h | h
    · exact congrArg (fun r => r.1.1) h
    · exact congrArg (fun r => r.1.1) (List.mem_singleton.1 h)
  obtain ⟨rfl, h5⟩ := Prod.mk.inj hq'
  obtain ⟨rfl, -⟩ := Prod.mk.inj h5
  change G.rank z.1 < G.rank x
  rw [h4]
  exact hG ⟨x, q.1, q.2, a.1, x'⟩ ⟨hq, (List.pair_mem_product.1 h2).1, hx'⟩

omit hG in
/-- The options do what is on offer in the model with the mark.

* `S`, `X`, `K`, `Xc`, `C`, `Bc`, `O`: the signature, the states, the scalars, the coarse states,
  the cells of the present version, what is known in the coarse states and the options
* `[Field K]`: the arithmetic of the scalars
* `[DecidableEq O]`: options can be compared
* `G`, `M`, `ends`: the model, the coarse model with its options and the rule by which each option
  ends
* `hopt`: the hypothesis that they do so in the original model
* `o`: the option

The result is this fact. -/
theorem refine_onMenu (o : O) : ((spec M).refine o).OnMenu (form G M ends) := by
  intro e z a ha
  simp only [spec] at ha
  split_ifs at ha with ho
  · obtain ⟨a', ha', rfl⟩ := FinDist.charges_map_iff.1 ha
    exact List.pair_mem_product.2 ⟨hopt o ho e z.1 a' ha', ho⟩
  · obtain ⟨c, hc, -⟩ := ha; cases hc

/-- The law of the end of an option, for any description of the states in which it goes on.

* `S`, `X`, `K`, `Xc`, `C`, `Bc`, `O`: the signature, the states, the scalars, the coarse states,
  the cells of the present version, what is known in the coarse states and the options
* `[Field K]`: the arithmetic of the scalars
* `[DecidableEq O]`: options can be compared
* `G`, `M`, `ends`, `w`, `κ`: the model, the coarse model with its options, the rule by which each
  option ends, the weight of a move and its factor on what follows
* `hG`: the hypothesis that every move lowers the rank
* `hopt`: the hypothesis that the options do what is on offer
* `o`: the option
* `ho`: the hypothesis that it is one of the options
* `b`: the mark
* `Z`: the states with this mark in which the play does not end
* `hZ`: the hypothesis that it is this set
* `n`: a number greater than the rank
* `x`: the state
* `hn`: the hypothesis on the number
* `[DecidablePred fun x ↦ x ∈ Z]`: it can be decided whether a state belongs to it

The result is the equation. -/
theorem elimKernel_marked (o : O) (ho : o ∈ M.opts) (b : Bool) (Z : Set (X × Bool))
    [DecidablePred (· ∈ Z)] (hZ : ∀ z, z ∈ Z ↔ z.2 = b ∧ M.term z.1 = false) (n : ℕ) :
    ∀ x, G.rank x < n → elimKernel (form G M ends).rank (((form G M ends).linKernel
        ((spec M).refine o) fun m => w (under m) * κ (under m)).toKern) Z (x, b)
      = Meas.map (fun x' => (x', !b)) (stopKernel G M ends w κ o x) := by
  obtain ⟨r1, r2⟩ := step_rank G M ends w κ hG hopt o ho
  have hk := ((form G M ends).linKernel_rankDecreasing (form_rankLaw G M ends hG)
    ((spec M).refine o) (refine_onMenu G M ends hopt o) fun m => w (under m) * κ (under m)).toKern
  induction n with
  | zero => exact fun x hx => absurd hx (Nat.not_lt_zero _)
  | succ n ih =>
    intro x hx
    rw [elimKernel_eq Z hk, Meas.bind_eq_expect, expect_marked G M ends w κ o ho, stopKernel,
      linSolve_eq r1, ← stopKernel, Meas.map, Finsupp.mapDomain_add, add_comm]
    congr 1
    · have h1 : ∀ x', ((x', !b) : X × Bool) ∉ Z := fun x' h => by simpa using ((hZ _).1 h).1
      simp only [h1, ite_false]
      exact (Meas.map_eq_bind _ _).symm
    · refine Eq.trans (Meas.expect_congr fun x' hx' => ?_) (Meas.map_bind _ _ _).symm
      rw [ite_eq_left ((hZ _).2 ⟨rfl, term_of_goOn G M ends w κ hx'⟩)]
      exact ih x' (by have := r1 x x' hx'; omega)

/-- What an option brings until it ends is the same in the model with the mark.

* `S`, `X`, `K`, `V`, `Xc`, `C`, `Bc`, `O`: the signature, the states, the scalars, the values, the
  coarse states, the cells of the present version, what is known in the coarse states and the
  options
* `[Field K]`: the arithmetic of the scalars
* `[DecidableEq O]`: options can be compared
* `G`, `M`, `ends`, `w`, `κ`: the model, the coarse model with its options, the rule by which each
  option ends, the weight of a move and its factor on what follows
* `[AddCommMonoid V]`: values can be added
* `[Module K V]`: and multiplied by scalars
* `cm`, `cont`: what a move brings and the value where the play ends
* `hG`: the hypothesis that every move lowers the rank
* `hopt`: the hypothesis that the options do what is on offer
* `o`: the option
* `ho`: the hypothesis that it is one of the options
* `b`: the mark
* `Z`: the states with this mark in which the play does not end
* `hZ`: the hypothesis that it is this set
* `n`: a number greater than the rank
* `x`: the state
* `hn`: the hypothesis on the number
* `[DecidablePred fun x ↦ x ∈ Z]`: it can be decided whether a state belongs to it

The result is the equation. -/
theorem elimConst_marked (o : O) (ho : o ∈ M.opts) (b : Bool) (Z : Set (X × Bool))
    [DecidablePred (· ∈ Z)] (hZ : ∀ z, z ∈ Z ↔ z.2 = b ∧ M.term z.1 = false) (n : ℕ) :
    ∀ x, G.rank x < n → elimConst (form G M ends).rank ((form G M ends).linConst ((spec M).refine o)
        (fun m => w (under m) • cm (under m)) fun z => cont z.1) (((form G M ends).linKernel
        ((spec M).refine o) fun m => w (under m) * κ (under m)).toKern) Z (x, b)
      = stopConst G M ends w κ cm cont o x := by
  obtain ⟨r1, -⟩ := step_rank G M ends w κ hG hopt o ho
  have hk := ((form G M ends).linKernel_rankDecreasing (form_rankLaw G M ends hG)
    ((spec M).refine o) (refine_onMenu G M ends hopt o) fun m => w (under m) * κ (under m)).toKern
  induction n with
  | zero => exact fun x hx => absurd hx (Nat.not_lt_zero _)
  | succ n ih =>
    intro x hx
    have h1 : ∀ x', ((x', !b) : X × Bool) ∉ Z := fun x' h => by simpa using ((hZ _).1 h).1
    rw [elimConst, linSolve_eq (restrictTo_rankDecreasing Z hk), ← elimConst, expect_restrictTo,
      linConst_marked G M ends w cm cont o ho, expect_marked G M ends w κ o ho, stopConst,
      linSolve_eq r1, ← stopConst]
    simp only [h1, ite_false]
    congr 1
    refine (congrArg₂ (· + ·) (Meas.expect_congr fun x' hx' => ?_)
      (by simp [Meas.expect])).trans (add_zero _)
    rw [ite_eq_left ((hZ _).2 ⟨rfl, term_of_goOn G M ends w κ hx'⟩)]
    exact ih x' (by have := r1 x x' hx'; omega)

/-- **The present hypotheses hold for the model with the mark**, if the options look the same from
all fine states of a coarse state.

* `S`, `X`, `K`, `V`, `Xc`, `C`, `Bc`, `O`: the signature, the states, the scalars, the values, the
  coarse states, the cells of the present version, what is known in the coarse states and the
  options
* `[Field K]`: the arithmetic of the scalars
* `[DecidableEq O]`: options can be compared
* `G`, `M`, `ends`, `w`, `κ`: the model, the coarse model with its options, the rule by which each
  option ends, the weight of a move and its factor on what follows
* `[AddCommMonoid V]`: values can be added
* `[Module K V]`: and multiplied by scalars
* `cm`, `cont`: what a move brings and the value where the play ends
* `hG`: the hypothesis that every move lowers the rank
* `hopt`: the hypothesis that the options do what is on offer
* `ret`: the states in which options may start
* `h`: the hypothesis that the options look the same

The result is the hypothesis `InputsAgree` of the present theorem. -/
theorem inputsAgree {ret : X → Prop} (h : Agree G M ends w κ cm cont ret) :
    InputsAgree (form G M ends) (spec M) (fun m => w (under m)) (fun m => cm (under m))
      (fun m => κ (under m)) (fun z => cont z.1) fun z => ret z.1 := by
  have hE := fun o ho x b => elimKernel_marked G M ends w κ hG hopt o ho b
    (exitSet (spec M).cellOf (spec M).term (x, b)) (fun z => Iff.rfl) _ x (Nat.lt_succ_self _)
  have hC := fun o ho x b => elimConst_marked G M ends w κ cm cont hG hopt o ho b
    (exitSet (spec M).cellOf (spec M).term (x, b)) (fun z => Iff.rfl) _ x (Nat.lt_succ_self _)
  have ht : ∀ z, (form G M ends).isTerminal z = G.isTerminal z.1 := fun z => by
    simp [EventGameForm.isTerminal, form, FinDist.map]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨y, b⟩ hy o ho z hz
    rw [exitKernel, hE o ho y b] at hz
    classical
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hz)
    exact h.exits y hy o ho y' hy'
  · rintro ⟨y, b⟩ hy hty o ho
    rw [ht] at hty
    rw [hC o ho y b]
    refine (FinDist.expect_map (fun y' => (y', b)) (M.μ (M.p y)) _).trans (Eq.trans ?_
      (h.const y hy hty o ho))
    exact congrArg _ (funext fun y' => hC o ho y' b)
  · rintro ⟨y, b⟩ hy hty o ho
    rw [ht] at hty
    have h1 : ∀ z, exitKernel (form G M ends).rank (((form G M ends).linKernel ((spec M).refine o)
        fun m => w (under m) * κ (under m)).toKern) (spec M).cellOf (spec M).term z
          = Meas.map (fun x' => (x', !z.2)) (stopKernel G M ends w κ o z.1) :=
      fun z => hE o ho z.1 z.2
    have h2 : ∀ x, Meas.map (spec M).p (Meas.map (fun x' => (x', !b)) (stopKernel G M ends w κ o x))
        = Meas.map (fun xc => (xc, !b)) (Meas.map M.p (stopKernel G M ends w κ o x)) := fun x => by
      rw [Meas.map_map, Meas.map_map]; rfl
    simp only [h1]
    rw [h2, ← h.kern y hy hty o ho, Meas.map_bind]
    refine Eq.trans ?_ (congrArg _ (funext h2))
    change Meas.bind ((M.μ (M.p y)).map fun y' => (y', b)).toFinsupp _ = _
    rw [FinDist.toFinsupp_map]
    exact Meas.expect_map _ _ _
  · rintro ⟨y, b⟩ hy
    rw [ht]
    exact h.term y hy
  · rintro ⟨y, b⟩ hy hty
    rw [ht] at hty
    exact (FinDist.expect_map (fun y' => (y', b)) (M.μ (M.p y)) _).trans (h.bound y hy hty)

end Laws

end StopRule

end SafeAgents

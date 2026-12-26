import SafeAgents.Levels.BracketRead

/-!
# One refinement inside a whole coarse model (task 6.5)

A coarse acyclic model has one designated step whose continuation is known only through an input; a
sub-model beneath the step is the refinement.

* `subOpt`: the value at the step when movers of the sub-model optimise too, state by state;
  `subValue`, `subGuar` and `subCeil` of `SafeAgents/Levels/Revision.lean` are cases of it
  (`subOpt_cases`).
* Exactness, `optValue_subInput`: if the sub-model is closed by a fixed policy, its own input
  `subInput` gives every coarse state the refined value, for a linear metric under a fixed policy
  (no optimiser) and also with optimisers in the coarse model.
* `optValue_unreached`: states from which the step is not reached keep their value for every input.
* Optima, `optValue_refine_bracket`: old and new brackets are nested around the refined optimum.

If a mover optimises inside the sub-model as well, no single input is exact
(`RevisionExample.guar_not_input`), and only the bracket remains.
-/

namespace SafeAgents

open EventGameForm (Staged)

variable {S Ss : GameSig} {X Xs K D Ds : Type}

/-! ## The value of a sub-model with optimisers of its own -/

/-- **the value at the step from a sub-model with optimisers**: the mean under the entry law of the
sub-model's state-wise optimum, with the coarse values at the exits as its terminal values.

* `Ss`, `Xs`, `Ds`, `X`, `K`: the sub-model's signature, states and laws, the coarse states and
  the scalars
* `[Semiring K]`, `[LinearOrder K]`: the scalars, a semiring with a linear order
* `Gs`, `entry`, `exit`: the sub-model, its entry law and its exit map, as in `subValue`
* `σs`: the state policy of its movers that do not optimise
* `lows`, `highs`: its movers that minimise and that maximise
* `Rs`: the reading of its steps, for example `Gs.ownRead ws cms κs`, or again one end of a
  bracket if a step of the sub-model is itself unresolved
* `f`: the arrival terms at the coarse states

The result is an element of `K`. -/
def subOpt [Semiring K] [LinearOrder K] (Gs : EventGameForm Ss Xs K Ds) (entry : FinDist K Xs)
    (exit : Xs → X) (σs : StatePolicy Ss Xs K) (lows highs : Ss.M → Bool)
    (Rs : StepReading Ss Xs K) (f : X → K) : K :=
  entry.expect (Gs.optValue σs (fun s => f (exit s)) lows highs Rs)

/-- the value, the guarantee and the ceiling of `SafeAgents/Levels/Revision.lean` are cases of
`subOpt`.

* `[Semiring K]`, `[LinearOrder K]`: `K` is a semiring; `K` is linearly ordered
* `Ss`, `Xs`, `Ds`, `X`, `K`, `Gs`, `entry`, `exit`, `σs`, `f`: as in `subOpt`
* `ws`, `cms`, `κs`: the metric's weight, contribution and factor of each move of the sub-model
* `who`: the movers that optimise in `subGuar` and `subCeil`

The result is the conjunction of the three equations. -/
theorem subOpt_cases [Semiring K] [LinearOrder K] (Gs : EventGameForm Ss Xs K Ds)
    (entry : FinDist K Xs) (exit : Xs → X) (ws : Move Ss Xs → K) (σs : StatePolicy Ss Xs K)
    (cms κs : Move Ss Xs → K) (who : Ss.M → Bool) (f : X → K) :
    subValue Gs entry exit ws σs cms κs f
        = subOpt Gs entry exit σs (fun _ => false) (fun _ => false) (Gs.ownRead ws cms κs) f
      ∧ subGuar Gs entry exit ws σs cms κs who f
        = subOpt Gs entry exit σs who (fun _ => false) (Gs.ownRead ws cms κs) f
      ∧ subCeil Gs entry exit ws σs cms κs who f
        = subOpt Gs entry exit σs (fun _ => false) who (Gs.ownRead ws cms κs) f := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [subValue, subGuar, subCeil, subOpt, EventGameForm.optValue,
        EventGameForm.optStaged, Staged.withChoice_none]
      rfl

/-- **`subOpt` is monotone** in the arrival terms and in the reading of the sub-model's steps; so a
bracket at a step of the sub-model gives a bracket at the coarse step, at any depth.

* `[Semiring K]`, `[LinearOrder K]`: `K` is a semiring; `K` is linearly ordered
* `Ss`, `Xs`, `Ds`, `X`, `K`, `Gs`, `entry`, `exit`, `σs`, `lows`, `highs`: as in `subOpt`
* `[IsOrderedRing K]`, `[WaitWF Ds]`: an ordered semiring; the well-formedness of the laws
* `hGs`, `hen`, `hσ`: `Gs` is well formed, the entry law is not negative and `σs` is a policy at
  the draws of `Gs`
* `Rs`, `Rs'`, `hR`: two readings of the steps of the sub-model, the first below the second
* `f`, `f'`, `hf`: two vectors of arrival terms with `f ≤ f'`

The result is the inequality of the two values. -/
theorem subOpt_mono [Semiring K] [LinearOrder K] [IsOrderedRing K] [WaitWF Ds]
    {Gs : EventGameForm Ss Xs K Ds} (hGs : Gs.WF) {entry : FinDist K Xs} (hen : entry.NonNeg)
    (exit : Xs → X) {σs : StatePolicy Ss Xs K} (hσ : σs.IsPolicyAtDraws Gs)
    (lows highs : Ss.M → Bool) {Rs Rs' : StepReading Ss Xs K} (hR : Gs.ReadsLE Rs Rs')
    {f f' : X → K} (hf : ∀ x, f x ≤ f' x) :
    subOpt Gs entry exit σs lows highs Rs f ≤ subOpt Gs entry exit σs lows highs Rs' f' :=
  expect_le_of_charged hen fun s _ =>
    EventGameForm.optValue_mono lows highs hGs hσ (fun t _ => hf (exit t)) hR s

/-- the arrival terms are monotone in the continuation values.

* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is a semiring; `K` is ordered; sums
  and products in `K` respect the order
* `S`, `X`, `K`: the coarse signature, the states and the scalars, an ordered semiring
* `cm`, `κ`, `x₀`, `e₀`, `y₀`, `a₀`: as in `arrivalAt`
* `hκ`: the factors are not negative
* `v`, `v'`, `hv`, `x`: two vectors with `v ≤ v'` and a landing state

The result is the inequality of the arrival terms at `x`. -/
theorem arrivalAt_mono [Semiring K] [PartialOrder K] [IsOrderedRing K] (cm : Move S X → K)
    {κ : Move S X → K} (hκ : ∀ m, 0 ≤ κ m) (x₀ : X) (e₀ : S.E) (y₀ : X) (a₀ : S.A) {v v' : X → K}
    (hv : ∀ z, v z ≤ v' z) (x : X) :
    arrivalAt cm κ x₀ e₀ y₀ a₀ v x ≤ arrivalAt cm κ x₀ e₀ y₀ a₀ v' x :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (hv x) (hκ _))

/-- the reader of a sub-model reads the coarse values below the step only.

* `[Semiring K]`, `[LinearOrder K]`: `K` is a semiring; `K` is linearly ordered
* `S`, `X`, `K`, `D`, `G`: the signature, the states, the scalars, the laws and the coarse form
* `Ss`, `Xs`, `Ds`, `Gs`, `entry`, `exit`, `σs`, `lows`, `highs`, `Rs`: as in `subOpt`
* `cm`, `κ`, `x₀`, `e₀`, `y₀`, `a₀`: as in `arrivalAt`
* `hex`: every exit is sent below `x₀` (`ExitsBelow`)

The result is `EventGameForm.StepReadsBelow` for the reader. -/
theorem stepReadsBelow_subOpt [Semiring K] [LinearOrder K] {G : EventGameForm S X K D}
    {Gs : EventGameForm Ss Xs K Ds} (entry : FinDist K Xs) {exit : Xs → X} {x₀ : X}
    (hex : ExitsBelow G Gs exit x₀) (σs : StatePolicy Ss Xs K) (lows highs : Ss.M → Bool)
    (Rs : StepReading Ss Xs K) (cm κ : Move S X → K) (e₀ : S.E) (y₀ : X) (a₀ : S.A) :
    G.StepReadsBelow x₀ fun v =>
      subOpt Gs entry exit σs lows highs Rs (arrivalAt cm κ x₀ e₀ y₀ a₀ v) := by
  intro v v' hv
  refine congrArg entry.expect (funext fun s => ?_)
  refine rankFix_rel (· = ·) Gs.rank (fun _ => rfl) (fun t u u' hu => ?_) s
  obtain rfl : u = u' := funext hu
  show (if Gs.isTerminal t then arrivalAt cm κ x₀ e₀ y₀ a₀ v (exit t) else 0) + _
    = (if Gs.isTerminal t then arrivalAt cm κ x₀ e₀ y₀ a₀ v' (exit t) else 0) + _
  congr 1
  split_ifs with ht
  · simp only [arrivalAt, hv _ (hex t ht)]
  · rfl

/-- **the reader of a sub-model is monotone**, and a bracket inside the sub-model gives a bracket at
the coarse step: this supplies the hypotheses of `optValue_refine_bracket`.

* `[Semiring K]`, `[LinearOrder K]`, `[IsOrderedRing K]`: `K` is a semiring; `K` is linearly
  ordered; sums and products in `K` respect the order
* `S`, `X`, `K`, `cm`, `κ`, `hκ`, `x₀`, `e₀`, `y₀`, `a₀`, `v`, `v'`, `hv`: as in `arrivalAt_mono`
* `[WaitWF Ds]`, `Ss`, `Xs`, `Ds`, `Gs`, `hGs`, `entry`, `hen`, `exit`, `σs`, `hσ`, `lows`, `highs`,
  `Rs`, `Rs'`, `hR`: as in `subOpt_mono`; with `Rs' = Rs` the result is the monotonicity

The result is the inequality of the two readers, the first at `v`, the second at `v'`. -/
theorem subOpt_reader_mono [Semiring K] [LinearOrder K] [IsOrderedRing K] [WaitWF Ds]
    {Gs : EventGameForm Ss Xs K Ds} (hGs : Gs.WF) {entry : FinDist K Xs} (hen : entry.NonNeg)
    (exit : Xs → X) {σs : StatePolicy Ss Xs K} (hσ : σs.IsPolicyAtDraws Gs)
    (lows highs : Ss.M → Bool) {Rs Rs' : StepReading Ss Xs K} (hR : Gs.ReadsLE Rs Rs')
    (cm : Move S X → K) {κ : Move S X → K} (hκ : ∀ m, 0 ≤ κ m) (x₀ : X) (e₀ : S.E) (y₀ : X)
    (a₀ : S.A) (v v' : X → K) (hv : ∀ z, v z ≤ v' z) :
    subOpt Gs entry exit σs lows highs Rs (arrivalAt cm κ x₀ e₀ y₀ a₀ v)
      ≤ subOpt Gs entry exit σs lows highs Rs' (arrivalAt cm κ x₀ e₀ y₀ a₀ v') :=
  subOpt_mono hGs hen exit hσ lows highs hR (arrivalAt_mono cm hκ x₀ e₀ y₀ a₀ hv)

/-! ## Exactness, and the states that keep their value -/

/-- **exactness**: the sub-model's own input gives every coarse state the refined value.

* `Xs`, `Ds`: the states of the sub-model, the durations of the sub-model (implicit)
* `Ss`: the signature: who moves at an event, and with which actions (implicit)
* `S`, `X`, `K`, `D`, `G`, `σ`, `bd`, `lows`, `highs`, `R`: the coarse model and its reading, as in
  `EventGameForm.optValue`; for a linear metric under the fixed policy `σ` take `lows` and `highs`
  constantly `false`
* `[CommSemiring K]`, `[LinearOrder K]`, `[DecidableEq X]`, `[DecidableEq K]`: commutative scalars
  with a linear order; equality of states and of scalars
* `x₀`, `e₀`, `y₀`, `a₀`: the designated step
* `cm`, `κ`: the contribution and the factor of each coarse move, read at the exits (`arrivalAt`)
* `Gs`, `hGs`, `entry`, `exit`, `ws`, `cms`, `κs`: the sub-model, its rank law and its data, as in
  `subValue`
* `τ`, `hτ`: the fixed policy inside the sub-model, which charges menu actions only

The result is that the coarse values with the input `subInput … τ …` at the step and with the
sub-model at the step are the same function of the state. -/
theorem optValue_subInput [CommSemiring K] [LinearOrder K] [DecidableEq X] [DecidableEq K]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (bd : X → K) (lows highs : S.M → Bool)
    (R : StepReading S X K) (x₀ : X) (e₀ : S.E) (y₀ : X) (a₀ : S.A) (cm κ : Move S X → K)
    (Gs : EventGameForm Ss Xs K Ds) (hGs : Gs.RankLaw) (entry : FinDist K Xs) (exit : Xs → X)
    (ws : Move Ss Xs → K) {τ : StatePolicy Ss Xs K} (hτ : τ.OnMenu Gs) (cms κs : Move Ss Xs → K) :
    G.optValue σ bd lows highs (R.set x₀ e₀ y₀ a₀ fun v =>
        (subInput Gs entry exit ws τ cms κs).read (arrivalAt cm κ x₀ e₀ y₀ a₀ v))
      = G.optValue σ bd lows highs (R.set x₀ e₀ y₀ a₀ fun v =>
        subValue Gs entry exit ws τ cms κs (arrivalAt cm κ x₀ e₀ y₀ a₀ v)) := by
  simp only [subValue_eq_input Gs hGs entry exit ws hτ cms κs]

/-- a state can be reached from another by moves of the model.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Zero K]`: the weight 0
* `G`: the game form

The result is the relation between two states: some finite sequence of moves, possibly empty,
leads from the first to the second. -/
def EventGameForm.CanReach [Zero K] (G : EventGameForm S X K D) : X → X → Prop :=
  Relation.ReflTransGen fun x x' => ∃ e y a, G.IsMove ⟨x, e, y, a, x'⟩

/-- **states from which the step is not reached keep their value for every input.**

* `[Semiring K]`, `[LinearOrder K]`: `K` is a semiring; `K` is linearly ordered
* `S`, `X`, `K`, `D`, `G`, `σ`, `bd`, `lows`, `highs`: as in `EventGameForm.optValue`
* `[DecidableEq X]`: equality of states
* `hσ`: `σ` charges menu actions only
* `w`, `cm`, `κ`: the weight, the contribution and the factor of each coarse move; every other
  step is the model's own
* `x₀`, `e₀`, `y₀`, `a₀`: the designated step
* `F`, `F'`: two readers of the step, for example an old input and a refinement
* `x`, `hx`: a state from which `x₀` is not reached

The result is the equation of the two values at `x`. -/
theorem optValue_unreached [Semiring K] [LinearOrder K] [DecidableEq X]
    (G : EventGameForm S X K D) {σ : StatePolicy S X K} (hσ : σ.OnMenu G) (bd : X → K)
    (lows highs : S.M → Bool) (w cm κ : Move S X → K) (x₀ : X) (e₀ : S.E) (y₀ : X) (a₀ : S.A)
    (F F' : (X → K) → K) (x : X) (hx : ¬ G.CanReach x x₀) :
    G.optValue σ bd lows highs (StepReading.set (G.ownRead w cm κ) x₀ e₀ y₀ a₀ F) x
      = G.optValue σ bd lows highs (StepReading.set (G.ownRead w cm κ) x₀ e₀ y₀ a₀ F') x := by
  refine EventGameForm.optValue_congr_on lows highs hσ (fun z => ¬ G.CanReach z x₀)
    (fun z hz e y a hs v v' hv => ?_) x hx
  have hne : ¬ (z = x₀ ∧ e = e₀ ∧ y = y₀ ∧ a = a₀) := fun h =>
    hz (h.1 ▸ Relation.ReflTransGen.refl)
  simp only [StepReading.set, ite_eq_right hne]
  refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
  rw [hv p.1 fun h => hz (Relation.ReflTransGen.head ⟨e, y, a, hs.1, hs.2, p.2, hp, hp0⟩ h)]

/-! ## Brackets for optima -/

/-- **the bracket before and after a refinement**: the optimum with the refined step lies between
the values with the new lower and upper input, and these lie inside the old bracket.

* `[Semiring K]`, `[LinearOrder K]`: `K` is a semiring; `K` is linearly ordered
* `S`, `X`, `K`, `D`, `G`, `σ`, `bd`, `lows`, `highs`, `R`: as in `EventGameForm.optValue`; for one
  optimising mover one of the two sets has one member and the other none
* `[IsOrderedRing K]`, `[WaitWF D]`, `[DecidableEq X]`: an ordered semiring, the well-formedness of
  the laws and equality of states
* `hG`, `hσ`: `G` is well formed and `σ` a policy at its draws
* `hR`: the reading of the other steps is monotone (`EventGameForm.readsLE_own` for the model's own)
* `x₀`, `e₀`, `y₀`, `a₀`: the designated step
* `F`, `hF`: the reader of the refined step, monotone; for a sub-model `subOpt` at the arrival
  terms (`subOpt_reader_mono`)
* `lo'`, `hi'`, `hlo'`, `hhi'`: the new inputs, monotone
* `lo`, `hi`: the old inputs
* `h1`, `h2`: the new inputs bracket the refined step, for every vector
* `h3`, `h4`: the old bracket contains the new one, for every vector
* `x`: the coarse state

The result is the chain `old lower ≤ new lower ≤ refined ≤ new upper ≤ old upper` at `x`. -/
theorem optValue_refine_bracket [Semiring K] [LinearOrder K] [IsOrderedRing K] [WaitWF D]
    [DecidableEq X] {G : EventGameForm S X K D} (hG : G.WF) {σ : StatePolicy S X K}
    (hσ : σ.IsPolicyAtDraws G) (bd : X → K) (lows highs : S.M → Bool) {R : StepReading S X K}
    (hR : G.ReadsLE R R) (x₀ : X) (e₀ : S.E) (y₀ : X) (a₀ : S.A) {lo lo' F hi' hi : (X → K) → K}
    (hF : ∀ v v' : X → K, (∀ z, v z ≤ v' z) → F v ≤ F v')
    (hlo' : ∀ v v' : X → K, (∀ z, v z ≤ v' z) → lo' v ≤ lo' v')
    (hhi' : ∀ v v' : X → K, (∀ z, v z ≤ v' z) → hi' v ≤ hi' v') (h1 : ∀ v, lo' v ≤ F v)
    (h2 : ∀ v, F v ≤ hi' v) (h3 : ∀ v, lo v ≤ lo' v) (h4 : ∀ v, hi' v ≤ hi v) (x : X) :
    let V : ((X → K) → K) → K := fun H => G.optValue σ bd lows highs (R.set x₀ e₀ y₀ a₀ H) x
    V lo ≤ V lo' ∧ V lo' ≤ V F ∧ V F ≤ V hi' ∧ V hi' ≤ V hi := by
  intro V
  have key : ∀ {H H' : (X → K) → K}, (∀ v v' : X → K, (∀ z, v z ≤ v' z) → H v ≤ H' v') →
      V H ≤ V H' := fun h =>
    EventGameForm.optValue_mono lows highs hG hσ (fun _ _ => le_rfl) (hR.set x₀ e₀ y₀ a₀ h) x
  exact ⟨key fun v v' hv => (h3 v).trans (hlo' v v' hv),
    key fun v v' hv => (h1 v).trans (hF v v' hv), key fun v v' hv => (hF v v' hv).trans (h2 v'),
    key fun v v' hv => (hhi' v v' hv).trans (h4 v')⟩

end SafeAgents

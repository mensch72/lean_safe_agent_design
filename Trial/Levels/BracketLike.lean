import Trial.Levels.BracketSaddle

/-!
# Trial: brackets for the guaranteed and the minimax likelihood of an outcome set (task 6.4)

The outcome set is a set of terminal states of the coarse model.  Per option profile, the guaranteed
likelihood `γ` is a minimum over the open choices (`coarseGamma`), the minimax likelihood `μ` the
minimum over the choices of a group of the maximum over those of the others (`coarseMu`), both state
by state.

* `coarse_gamma_mu_bracket`: both lie between the values computed with the lower and the upper
  inputs, at every state and after every option.
* `isLeast_coarseGamma`, `isLeast_coarseMu`: where every draw is made from one state (perfect
  information in the form of the library), they are optima over state policies: the least
  likelihood, and the least cap that a policy of the group holds against all policies of the others.
* `RangesDetermineDifference` is false (`not_RangesDetermineDifference`): two refinements inside the
  same bracket give the difference of two likelihoods the values 1/2 and 0.  The degrees of
  responsibility are built from such differences, so the theorem brackets no degree.

What the hypotheses exclude: outcome sets that depend on the path (a state must record what is
needed), movers that observe less than the state (for them the state-wise minimum is a lower bound,
`optValue_le_policy`), likelihoods conditional on an information set, and inputs that bracket the
step for one vector of continuation values only.  The identity of `coarseGamma` with the measure `γ`
of the tree view (`Resp.isLeast_gamma_treeView`) is not stated here.
-/

namespace SafeAgents

variable {S : GameSig} {X K D : Type}

section Like

variable [Semiring K] [LinearOrder K]

/-- **the guaranteed likelihood `γ` of an outcome set in a coarse model**, state by state.

* `S`, `X`, `K`, `D`, `G`: the signature, the states, the scalars, the laws and the coarse form
* `[Semiring K]`, `[LinearOrder K]`: the scalars, a semiring with a linear order
* `σ`: the state policy of the movers whose choices are fixed: chance, believed behaviour, and the
  option profile under study
* `bad`: the outcome set, a set of terminal states
* `who`: the movers whose choices are open (the others, the ambiguity agent; for the measure of the
  responsibility paper all players)
* `R`: the reading of the steps; for a step without an input `G.ownRead 1 0 1`

The result is the function of the coarse state. -/
def EventGameForm.coarseGamma (G : EventGameForm S X K D) (σ : StatePolicy S X K) (bad : X → Bool)
    (who : S.M → Bool) (R : StepReading S X K) : X → K :=
  G.optValue σ (fun x => if bad x then 1 else 0) who (fun _ => false) R

/-- **the minimax likelihood `μ` of an outcome set in a coarse model**, state by state.

* `[Semiring K]`, `[LinearOrder K]`: `K` is a semiring; `K` is linearly ordered
* `S`, `X`, `K`, `D`, `G`, `σ`, `bad`, `R`: as in `EventGameForm.coarseGamma`
* `group`: the group, which minimises
* `others`: the other movers with open choices, among them the ambiguity agent, which maximise

The result is the function of the coarse state. -/
def EventGameForm.coarseMu (G : EventGameForm S X K D) (σ : StatePolicy S X K) (bad : X → Bool)
    (group others : S.M → Bool) (R : StepReading S X K) : X → K :=
  G.optValue σ (fun x => if bad x then 1 else 0) group others R

variable [IsOrderedRing K] [WaitWF D] {G : EventGameForm S X K D} {σ : StatePolicy S X K}

/-- **brackets for `γ` and `μ`**: with a lower and an upper reading of the unresolved steps both lie
between the computed values, at every state and after every option.

* `[Semiring K]`, `[LinearOrder K]`: `K` is a semiring; `K` is linearly ordered
* `S`, `X`, `K`, `D`, `G`, `σ`, `bad`, `who`, `group`, `others`: as in the two definitions
* `[IsOrderedRing K]`, `[WaitWF D]`: an ordered semiring; the well-formedness of the laws
* `hG`, `hσ`: `G` is well formed and `σ` a policy at its draws
* `R`: the reading of the refined model
* `Lo`, `Hi`, `hLR`, `hRH`: the lower and the upper reading, below and above `R`

The result: at every state, and for every step `(x; e, y, a)` for the value after the option `a`,
the chain `lower ≤ refined ≤ upper`, for `γ` and for `μ`. -/
theorem coarse_gamma_mu_bracket (hG : G.WF) (hσ : σ.IsPolicyAtDraws G)
    {R Lo Hi : StepReading S X K} (hLR : G.ReadsLE Lo R) (hRH : G.ReadsLE R Hi) (bad : X → Bool)
    (who group others : S.M → Bool) :
    let γ := G.coarseGamma σ bad who
    let μ := G.coarseMu σ bad group others
    (∀ x, (γ Lo x ≤ γ R x ∧ γ R x ≤ γ Hi x) ∧ μ Lo x ≤ μ R x ∧ μ R x ≤ μ Hi x)
      ∧ ∀ x e y a, G.IsStep x e y a →
        (Lo x e y a (γ Lo) ≤ R x e y a (γ R) ∧ R x e y a (γ R) ≤ Hi x e y a (γ Hi))
          ∧ Lo x e y a (μ Lo) ≤ R x e y a (μ R) ∧ R x e y a (μ R) ≤ Hi x e y a (μ Hi) := by
  intro γ μ
  have h : ∀ (bd : X → K) (l h : S.M → Bool) {R R' : StepReading S X K}, G.ReadsLE R R' →
      ∀ x, G.optValue σ bd l h R x ≤ G.optValue σ bd l h R' x := fun bd l h _ _ hR =>
    EventGameForm.optValue_mono l h hG hσ (fun _ _ => le_rfl) hR
  exact ⟨fun x => ⟨⟨h _ _ _ hLR x, h _ _ _ hRH x⟩, h _ _ _ hLR x, h _ _ _ hRH x⟩,
    fun x e y a hs => ⟨⟨hLR x e y a hs _ _ (h _ _ _ hLR), hRH x e y a hs _ _ (h _ _ _ hRH)⟩,
      hLR x e y a hs _ _ (h _ _ _ hLR), hRH x e y a hs _ _ (h _ _ _ hRH)⟩⟩

/-- **`γ` is the least likelihood over the policies of the open movers**, where every draw is made
from one state.

* `[Semiring K]`, `[LinearOrder K]`, `[IsOrderedRing K]`, `[WaitWF D]`: `K` is a semiring; `K` is
  linearly ordered; sums and products in `K` respect the order; the laws of waits of `D`
* `S`, `X`, `K`, `D`, `G`, `σ`, `bad`, `who`, `R`: as in `EventGameForm.coarseGamma`
* `hG`, `hone`, `hσ`, `hm`, `hR`: `G` is well formed, every draw is made from one state, `σ` is a
  policy at the draws, `R` is monotone and reads states of lower rank only
* `x`: the state

The result is that `γ` at `x` is the least element of the set of the likelihoods under `σ` with a
policy `τ` of the open movers. -/
theorem isLeast_coarseGamma (hG : G.WF) (hone : G.OneSource) (hσ : σ.IsPolicyAtDraws G)
    {R : StepReading S X K} (hm : G.ReadsLE R R) (hR : G.StepsReadBelow R) (bad : X → Bool)
    (who : S.M → Bool) (x : X) :
    IsLeast {c : K | ∃ τ : StatePolicy S X K, (σ.updateGroup who τ).IsPolicyAtDraws G
        ∧ c = G.optValue (σ.updateGroup who τ) (fun x => if bad x then 1 else 0) (fun _ => false)
          (fun _ => false) R x} (G.coarseGamma σ bad who R x) :=
  isLeast_optValue _ who hG hone hσ hm hR x

omit [LinearOrder K] [IsOrderedRing K] [WaitWF D] in
/-- needed to compile: a policy at the draws in which some movers follow another policy at the draws
is a policy at the draws.

* `[Semiring K]`, `[PartialOrder K]`: `K` is a semiring; `K` is ordered
* `S`, `X`, `K`, `D`, `G`: as in `EventGameForm.coarseGamma`; `[PartialOrder K]`: the order
* `α`, `β`, `hα`, `hβ`: two policies at the draws of `G`
* `g`: the movers that follow `β`

The result is the property of `α.updateGroup g β`. -/
private theorem isPolicyAtDraws_updateGroup [PartialOrder K] {α β : StatePolicy S X K}
    (hα : α.IsPolicyAtDraws G) (hβ : β.IsPolicyAtDraws G) (g : S.M → Bool) :
    (α.updateGroup g β).IsPolicyAtDraws G := by
  refine ⟨fun e y b hb => ?_, fun x p hx hne => ?_⟩
  · simp only [StatePolicy.updateGroup] at hb
    split_ifs at hb
    exacts [hβ.onMenu e y b hb, hα.onMenu e y b hb]
  · simp only [StatePolicy.updateGroup]
    split_ifs
    exacts [hβ.prob x p hx hne, hα.prob x p hx hne]

/-- **`μ` is the minimax likelihood over policies**: the least cap that some policy of the group
holds against every policy of the others, where every draw is made from one state.

* `[Semiring K]`, `[LinearOrder K]`, `[IsOrderedRing K]`, `[WaitWF D]`: `K` is a semiring; `K` is
  linearly ordered; sums and products in `K` respect the order; the laws of waits of `D`
* `S`, `X`, `K`, `D`, `G`, `σ`, `bad`, `group`, `others`, `R`: as in `EventGameForm.coarseMu`
* `hG`, `hone`, `hσ`, `hm`, `hR`, `x`: as in `isLeast_coarseGamma`

The result is that `μ` at `x` is the least `c` such that for some policy `α` of the group the
likelihood is at most `c` for every policy `τ` of the others. -/
theorem isLeast_coarseMu (hG : G.WF) (hone : G.OneSource) (hσ : σ.IsPolicyAtDraws G)
    {R : StepReading S X K} (hm : G.ReadsLE R R) (hR : G.StepsReadBelow R) (bad : X → Bool)
    (group others : S.M → Bool) (x : X) :
    IsLeast {c : K | ∃ α : StatePolicy S X K, (σ.updateGroup group α).IsPolicyAtDraws G
        ∧ ∀ τ, ((σ.updateGroup group α).updateGroup others τ).IsPolicyAtDraws G →
          G.optValue ((σ.updateGroup group α).updateGroup others τ)
            (fun x => if bad x then 1 else 0) (fun _ => false) (fun _ => false) R x ≤ c}
      (G.coarseMu σ bad group others R x) := by
  obtain ⟨ρ, -, h1, h2, h3⟩ := optValue_saddle (fun x => if bad x then (1 : K) else 0) group others
    hG hone hσ hm hR
  have e1 : σ.updateGroup group ((σ.updateGroup group ρ).updateGroup others ρ)
      = σ.updateGroup group ρ := by
    funext e
    simp only [StatePolicy.updateGroup]
    split_ifs <;> rfl
  have e2 : ∀ α, (σ.updateGroup group α).updateGroup others
      ((σ.updateGroup group ρ).updateGroup others ρ)
        = (σ.updateGroup group α).updateGroup others ρ := by
    intro α
    funext e
    simp only [StatePolicy.updateGroup]
    split_ifs <;> rfl
  constructor
  · exact ⟨ρ, e1 ▸ isPolicyAtDraws_updateGroup hσ h1 group, fun τ hτ => h2 τ hτ x⟩
  · rintro c ⟨α, hα, hc⟩
    have h4 := e2 α ▸ isPolicyAtDraws_updateGroup hα h1 others
    exact (h3 α h4 x).trans (hc ρ h4)

end Like

/-! ## A range of the likelihood does not determine a difference -/

/-- the claim that **the ranges determine the difference**: two refinements inside the same bracket
give the difference of the guaranteed likelihoods at two states the same value.  It is false
(`not_RangesDetermineDifference`).

* `S`, `X`, `G`, `σ`, `bad`, `who`: a coarse model over ℚ, as in `EventGameForm.coarseGamma`
* `Lo`, `Hi`: the bracket
* `R`, `R'`: the readings of two refinements, each inside the bracket
* `x`, `x'`: two states, for example those to which two options lead

The result is a closed proposition. -/
def RangesDetermineDifference : Prop :=
  ∀ (S : GameSig) (X : Type) (G : EventGameForm S X ℚ) (σ : StatePolicy S X ℚ) (bad : X → Bool)
    (who : S.M → Bool) (Lo Hi R R' : StepReading S X ℚ), G.WF → σ.IsPolicyAtDraws G →
    G.ReadsLE Lo R → G.ReadsLE R Hi → G.ReadsLE Lo R' → G.ReadsLE R' Hi →
    ∀ x x', G.coarseGamma σ bad who R x - G.coarseGamma σ bad who R x'
      = G.coarseGamma σ bad who R' x - G.coarseGamma σ bad who R' x'

namespace DiffExample

/-- the coarse states.  No parameters; the result is the type of states. -/
inductive St
  /-- the decision between two options -/
  | x0
  /-- after the first option, with an unresolved step -/
  | xa
  /-- after the second option, with an unresolved step -/
  | xb
  /-- the undesired outcome -/
  | bad
  /-- the other outcome -/
  | good
  deriving DecidableEq, Repr

/-- the coarse states, enumerated.  No parameters. -/
instance : Enum St :=
  ⟨[.x0, .xa, .xb, .bad, .good], fun x => by cases x <;> decide, by decide⟩

/-- the signature: one player, who decides at the event `true` between the options `true` and
`false`; the event `false` has one action.  No parameters; the result is the signature. -/
def sig : GameSig where
  M := Unit
  E := Bool
  B := Unit
  A := Bool
  kind _ := .player
  owner _ := ()
  menu e _ := if e then [true, false] else [true]

/-- the coarse model: `x0` leads to `xa` or `xb` by choice; both have one step to `bad` or `good`.
No parameters; the result is the form over ℚ. -/
def form : EventGameForm sig St ℚ where
  info _ _ := ()
  pre x := match x with
    | .x0 => FinDist.pure (true, .x0)
    | .xa => FinDist.pure (false, .xa)
    | .xb => FinDist.pure (false, .xb)
    | _ => FinDist.zero
  land e _ a := match e, a with
    | true, true => FinDist.pure .xa
    | true, false => FinDist.pure .xb
    | false, _ => ⟨[(.bad, 1 / 2), (.good, 1 / 2)]⟩
  hold _ := WaitLaw.fixed 1
  wp _ _ := true
  rank x := match x with
    | .x0 => 2
    | .xa => 1
    | .xb => 1
    | _ => 0

/-- a step that ends in `bad` with probability `c` and else in `good`, read at `v`.

* `c`, `v`: the probability and the continuation values

The result is `c v(bad) + (1 − c) v(good)`. -/
def mix (c : ℚ) (v : St → ℚ) : ℚ := c * v .bad + (1 - c) * v .good

/-- a reading of the model: `F` at `xa`, `F'` at `xb`, the model's own step at `x0`.

* `F`, `F'`: the two readers

The result is the reading. -/
def rd (F F' : (St → ℚ) → ℚ) : StepReading sig St ℚ := fun x _ _ a v => match x with
  | .xa => F v
  | .xb => F' v
  | _ => match a with
    | true => v .xa
    | false => v .xb

/-- the lower input: the unresolved choice is the probability 1/4 or 3/4, and is minimised.

* `v`: the continuation values

The result is the minimum of the two means. -/
def lo (v : St → ℚ) : ℚ := min (mix (1 / 4) v) (mix (3 / 4) v)

/-- the upper input: the same with the maximum.

* `v`: the continuation values

The result is the maximum of the two means. -/
def hi (v : St → ℚ) : ℚ := max (mix (1 / 4) v) (mix (3 / 4) v)

/-- every probability between 1/4 and 3/4 lies inside the bracket, for all continuation values.

* `c`, `h1`, `h2`: the probability and its bounds
* `v`, `v'`, `hv`: two vectors with `v ≤ v'`

The result is `lo v ≤ mix c v'` and `mix c v ≤ hi v'`. -/
theorem mix_mem {c : ℚ} (h1 : 1 / 4 ≤ c) (h2 : c ≤ 3 / 4) {v v' : St → ℚ}
    (hv : ∀ z, v z ≤ v' z) : lo v ≤ mix c v' ∧ mix c v ≤ hi v' := by
  have hb := hv .bad
  have hg := hv .good
  have h3 : mix c v ≤ mix c v' := by unfold mix; nlinarith
  have key : ∀ u : St → ℚ, lo u ≤ mix c u ∧ mix c u ≤ hi u := by
    intro u
    rcases le_total (u .bad) (u .good) with h | h
    · exact ⟨(min_le_right _ _).trans (by unfold mix; nlinarith),
        le_trans (by unfold mix; nlinarith) (le_max_left _ _)⟩
    · exact ⟨(min_le_left _ _).trans (by unfold mix; nlinarith),
        le_trans (by unfold mix; nlinarith) (le_max_right _ _)⟩
  exact ⟨(key v).1.trans h3, h3.trans (key v').2⟩

/-- a refinement inside the bracket lies between the two readings.

* `h1`, `h2`, `h1'`, `h2'`: `1 / 4 ≤ c`; `c ≤ 3 / 4`; `1 / 4 ≤ c'`; `c' ≤ 3 / 4`
* `c`, `c'`: the probabilities at `xa` and `xb`, each with its bounds between 1/4 and 3/4

The result is the conjunction of the two orders of readings. -/
theorem rd_mem {c c' : ℚ} (h1 : 1 / 4 ≤ c) (h2 : c ≤ 3 / 4) (h1' : 1 / 4 ≤ c') (h2' : c' ≤ 3 / 4) :
    form.ReadsLE (rd lo lo) (rd (mix c) (mix c'))
      ∧ form.ReadsLE (rd (mix c) (mix c')) (rd hi hi) := by
  constructor <;> intro x e y a _ v v' hv <;> cases x <;> simp only [rd]
  all_goals first
    | exact (mix_mem h1 h2 hv).1
    | exact (mix_mem h1' h2' hv).1
    | exact (mix_mem h1 h2 hv).2
    | exact (mix_mem h1' h2' hv).2
    | (cases a <;> exact hv _)

/-- the guaranteed likelihood of `bad` at a state; the player takes the first option (this matters
at `x0` only).

* `R`, `x`: the reading and the state

The result is a rational number. -/
def γ (R : StepReading sig St ℚ) (x : St) : ℚ :=
  form.coarseGamma (fun _ _ => FinDist.pure true) (fun x => decide (x = .bad)) (fun _ => false) R x

/-- **the numbers**: both options have the range from 1/4 to 3/4; the difference between the second
and the first is 1/2, 0 or −1/2 in three refinements inside the bracket.  No parameters. -/
theorem values : (γ (rd lo lo) .xa = 1 / 4 ∧ γ (rd lo lo) .xb = 1 / 4)
    ∧ (γ (rd hi hi) .xa = 3 / 4 ∧ γ (rd hi hi) .xb = 3 / 4)
    ∧ [((1 : ℚ) / 4, (3 : ℚ) / 4), (1 / 2, 1 / 2), (3 / 4, 1 / 4)].map (fun c =>
        γ (rd (mix c.1) (mix c.2)) .xb - γ (rd (mix c.1) (mix c.2)) .xa) = [1 / 2, 0, -1 / 2] := by
  decide +kernel

end DiffExample

open DiffExample in
/-- **a range of the likelihood does not determine a difference of two likelihoods**:
`RangesDetermineDifference` is false.  No parameters; the witnesses are the refinements with the
probabilities 1/4, 3/4 and 1/2, 1/2 of `DiffExample`. -/
theorem not_RangesDetermineDifference : ¬ RangesDetermineDifference := by
  intro h
  obtain ⟨a1, a2⟩ := rd_mem (c := 1 / 4) (c' := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨b1, b2⟩ := rd_mem (c := 1 / 2) (c' := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h' := h sig St form (fun _ _ => FinDist.pure true) (fun x => decide (x = .bad))
    (fun _ => false) _ _ _ _ (form.wfB_iff.1 (by decide +kernel))
    ⟨fun e b a ha => by
        rw [FinDist.Charges.of_pure ha]
        cases e <;> exact List.Mem.head _,
      fun _ _ _ _ => FinDist.isProb_pure _⟩ a1 a2 b1 b2 .xb .xa
  revert h'
  decide +kernel

end SafeAgents

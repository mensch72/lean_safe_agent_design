import Trial.CIRL.Utility

/-!
# Trial: the AI player's belief about the label, the belief form and route A (plan task 2.4)

The specification is `notes/assistance-games.md`, Sections 2, 3.3, 4, 5 and 6.3, with the answers
of ruling 86 (Section 10 there).  Nothing here changes the core or another trial file.

* **Decidable equality of weighted lists**, by the entries (`finDistDecEq`; finding 2: the core
  states none).
* **The two candidate updating rules** (ruling 86 (b)).  The posterior rule `cirlStep` (likelihood
  `lik`, then normalise; the conditional probability of Section 2: `IsUtilBelief`,
  `cirlStep_exact`, statement, task 5.3), and the tilted rule `tiltStep` (likelihood, weight of
  the wait and stopping factor: `tilt`; Section 3.3).
* **The belief form** (Section 4.2).  `beliefForm` (the world, a memory and the source of the last
  move), `beliefPolicy` (the rule at the own moves, the predictive law elsewhere), `memPolicy`,
  `beliefValue` (the tilted contribution `tiltReward`, factor `tiltFactor` and final value
  `tiltFinal`), `memValue`; `beliefForm_wf`, `beliefPolicy_onMenu`, `memPolicy_onMenu`.
* **The carriers** (Section 4.3).  C0 `histFilter`, C1a `tiltFilter`, C1b `jointFilter`, C2
  `measFilter`, and the posterior's own carrier `postFilter`; `IsTilted`, `RespectsMeaning`,
  `ReadsMeaning`; `histFilter_isTilted`, `tiltFilter_isTilted`, `measFilter_isTilted`,
  `respectsMeaning_of_isTilted`; `memValue_congr`, `beliefValue_congr` (the congruence lemmas
  of L1); `beliefValue_eq_mean` (the reduction).
* **Route A** (Section 5.2).  `UtilMeaning.pullMem`, `DrawKeeps`, `clampTo`, `tiltMemRule`,
  `otherTilt`, `routeAValue`; `tiltMemRule_onMenu`, `routeA_eq_routeM`.

Departures from Section 6.3, found while writing (rule 37): the predictive law and the final value
of the belief form read the *normalised* meaning, so that the reduction holds at every state and
not only where the meaning has mass 1; `jointFilter` is not `IsTilted` for every memory and move,
nor `RespectsMeaning` (its meaning forgets the world component that its update reads; kernel
counterexamples in `Trial/CIRL/Kitchen.lean`); `tiltMemRule` clamps the written belief onto the
listed beliefs `mems`, since `MemRule.OnMenu` asks legality at every memory.
-/

namespace SafeAgents
namespace CIRL

open EventGameForm

variable {S : GameSig} {X K D Γ Mem : Type}

/-! ### Decidable equality of weighted lists (finding 2) -/

/-- two weighted lists are equal if their entries are: decidable where points and weights have
decidable equality (the core states no instance)

* `K`: the weights
* `α`: the points
* `[DecidableEq α]`, `[DecidableEq K]`: points and weights are compared

The result is the decision of `d = d'` for weighted lists `d d' : FinDist K α`, by their lists
of entries. -/
instance finDistDecEq {α : Type} [DecidableEq α] [DecidableEq K] : DecidableEq (FinDist K α) :=
  fun d d' => decidable_of_iff (d.entries = d'.entries) FinDist.ext_iff.symm

/-- expectations read a weighted list through its denotation

* `K`: the scalars
* `[Semiring K]`: the sums and products of the expectation
* `α`: the points
* `V`: the values of the integrand
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `d`, `d'`: the two weighted lists
* `h`: `d` and `d'` denote the same finite measure
* `f`: the integrand

The result is `E_d[f] = E_{d'}[f]`. -/
theorem expect_eq_of_toFinsupp [Semiring K] {α V : Type} [AddCommMonoid V] [Module K V]
    {d d' : FinDist K α} (h : d.toFinsupp = d'.toFinsupp) (f : α → V) :
    d.expect f = d'.expect f := by
  rw [← FinDist.expect_toFinsupp, h, FinDist.expect_toFinsupp]

/-! ### Section 2: the posterior rule -/

/-- **the belief about the label given the memory** (the conditional probability of Section 2, in
product form): for every memory `μ`, `bel μ` is a posterior of the law of the label on the
states with the memory `μ`, the image under `labelOf` of the occupation measure from `x₀`
restricted to those states (`Mind.IsBeliefAt`)

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `Mem`: the memories
* `[Semiring K]`: the sums and products of the occupation measure
* `[DecidableEq Mem]`: memories are compared, to restrict to a memory
* `G`: the event game form (in use, with the label and the memory in the state)
* `σ`: the state policy under which the occupation measure is taken
* `x₀`: the start state
* `mem`: the memory of a state
* `labelOf`: the label of a state
* `bel`: the belief about the label given each memory

The result is a proposition. -/
abbrev IsUtilBelief [Semiring K] [DecidableEq Mem] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (x₀ : X) (mem : X → Mem) (labelOf : X → Γ)
    (bel : Mem → FinDist K Γ) : Prop :=
  Mind.IsBeliefAt G σ x₀ mem labelOf bel

/-- **the likelihood of a move given the label**: the weight of its action under the behaviour
given `θ` at the moves of others than the AI player's own movers; 1 at its own moves.
Mathematically `lik(m, θ) = σ_θ(a | e, y)` for a move `m = (x, e, y, a, x′)` of another mover.

* `S`, `X`, `K`: the signature, the states and the scalars
* `Γ`: the labels
* `[Semiring K]`: the weights 1
* `own`: the AI player's own movers
* `σ`: the behaviour (state policy) given each label
* `m`: the observed move
* `θ`: the label

The result is the likelihood, an element of `K`. -/
def lik [Semiring K] (own : S.M → Bool) (σ : Γ → StatePolicy S X K) (m : Move S X) (θ : Γ) :
    K :=
  if own (S.owner m.e) then 1 else (σ θ m.e m.y).weight m.a

/-- **the posterior rule** (the CIRL update): reweight by the likelihood, then normalise,
`b′(θ) = b(θ) lik(m, θ) / ∑_θ′ b(θ′) lik(m, θ′)`

* `S`, `X`, `K`: the signature, the states and the scalars
* `Γ`: the labels
* `[Field K]`: the division of the normalisation
* `own`: the AI player's own movers
* `σ`: the behaviour given each label
* `b`: the belief before the move
* `m`: the observed move

The result is the belief after the move, a weighted list on the labels. -/
def cirlStep [Field K] (own : S.M → Bool) (σ : Γ → StatePolicy S X K) (b : FinDist K Γ)
    (m : Move S X) : FinDist K Γ :=
  Mind.normalise (b.reweight (lik own σ m))

/-- the AI player's sensor on the form with the label: the world move, not the label (the source
is read as the pre-event state)

* `S`, `X`: the signature and the world states
* `Γ`: the labels

The result is the sensor that reads the move `(y, e, y, a, x′)` of the world from a move of the
form with the label. -/
def worldSensor : Mind.Sensor S (X × Γ) (Move S X) := fun e y a x' => ⟨y.1, e, y.1, a, x'.1⟩

/-- the form with the label and the memory written by the posterior rule

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Field K]`: the division of the posterior rule
* `G`: the event game form of the world
* `own`: the AI player's own movers
* `σ`: the behaviour given each label

The result is the event game form on the states `(X × Γ) × FinDist K Γ` (world, label,
belief), whose landing updates the belief by `cirlStep own σ` (`Mind.withMind`). -/
def cirlForm [Field K] (G : EventGameForm S X K D) (own : S.M → Bool)
    (σ : Γ → StatePolicy S X K) : EventGameForm S ((X × Γ) × FinDist K Γ) K D :=
  Mind.withMind (withLabel G Γ) worldSensor (cirlStep own σ)

/-- statement (task 5.3): **the posterior rule is exact**.  On the form with the label and the
memory written by `cirlStep` from the prior, under the behaviour of the label of the state, the
memory is a posterior of the label: of the image of the occupation measure restricted to the
states with that memory, mixed over the prior.  The own movers behave alike under every label.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `[DecidableEq K]`, `[DecidableEq Γ]`: weights and labels are compared (beliefs as memories)
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form of the world
* `hG`: `G` is well formed
* `own`: the AI player's own movers
* `σ`: the behaviour given each label
* `hσ`: every `σ θ` is a policy at the draws of `G`
* `hown`: the own movers' behaviour does not depend on the label
* `prior`: the prior on the labels, also the first memory
* `hprior`: the prior is a probability
* `x₀`: the start state of the world
* `μ`: a memory (a belief)

The result is that `μ` is a posterior (`Mind.IsPosteriorOf`) of the law of the label on the
states with memory `μ` (open, `sorry`). -/
theorem cirlStep_exact [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    [DecidableEq Γ] [WaitWF D] (G : EventGameForm S X K D) (hG : G.WF) (own : S.M → Bool)
    (σ : Γ → StatePolicy S X K) (hσ : ∀ θ, (σ θ).IsPolicyAtDraws G)
    (hown : ∀ θ θ' e y, own (S.owner e) = true → σ θ e y = σ θ' e y) (prior : FinDist K Γ)
    (hprior : prior.IsProb) (x₀ : X) (μ : FinDist K Γ) :
    Mind.IsPosteriorOf μ.toFinsupp
      (Meas.map (fun z => z.1.2) (Mind.fibre Prod.snd
        (prior.expect fun θ => Mind.occ (cirlForm G own σ) (fun e z => σ z.1.2 e z.1.1)
          ((x₀, θ), prior)) μ)) := by
  sorry

/-! ### Section 3.3: the tilted rule -/

/-- **the tilt of a move given a label**: likelihood, weight of the wait, stopping factor,
`tilt(m, θ) = lik(m, θ) · δ_θ(hold m) · κ_θ(m)`

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Semiring K]`: the products
* `G`: the event game form, read for the law of the wait of `m`
* `𝒰`: the utility family, read for the discount and factor of `θ`
* `own`: the AI player's own movers
* `σ`: the behaviour given each label
* `m`: the observed move
* `θ`: the label

The result is the tilt, an element of `K`. -/
def tilt [Semiring K] (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ) (own : S.M → Bool)
    (σ : Γ → StatePolicy S X K) (m : Move S X) (θ : Γ) : K :=
  lik own σ m θ * (𝒰.meaning θ).disc (G.hold m) * (𝒰.meaning θ).factor m

/-- **the tilted rule**: reweight by the tilt, then normalise,
`b′(θ) = b(θ) tilt(m, θ) / ∑_θ′ b(θ′) tilt(m, θ′)`

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Field K]`: the division of the normalisation
* `G`: the event game form
* `𝒰`: the utility family
* `own`: the AI player's own movers
* `σ`: the behaviour given each label
* `b`: the belief before the move
* `m`: the observed move

The result is the belief after the move, a weighted list on the labels. -/
def tiltStep [Field K] (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ) (own : S.M → Bool)
    (σ : Γ → StatePolicy S X K) (b : FinDist K Γ) (m : Move S X) : FinDist K Γ :=
  Mind.normalise (b.reweight (tilt G 𝒰 own σ m))

/-- c̄ of Section 3.3: the mean reward of a move, weighted by the likelihood and the weight of the
wait, per unit of likelihood,
`c̄(b, m) = ∑_θ b(θ) lik(m, θ) δ_θ(hold m) r_θ(m) / ∑_θ b(θ) lik(m, θ)`

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Field K]`: the division
* `G`: the event game form
* `𝒰`: the utility family
* `own`: the AI player's own movers
* `σ`: the behaviour given each label
* `b`: the belief at the source of the move
* `m`: the move

The result is the mean reward, an element of `K`. -/
def tiltReward [Field K] (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ)
    (own : S.M → Bool) (σ : Γ → StatePolicy S X K) (b : FinDist K Γ) (m : Move S X) : K :=
  (b.expect fun θ => lik own σ m θ * (𝒰.meaning θ).disc (G.hold m) * (𝒰.meaning θ).reward m) /
    b.expect (lik own σ m)

/-- κ̄ of Section 3.3: the mean tilt of a move per unit of likelihood,
`κ̄(b, m) = ∑_θ b(θ) tilt(m, θ) / ∑_θ b(θ) lik(m, θ)`

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Field K]`: the division
* `G`: the event game form
* `𝒰`: the utility family
* `own`: the AI player's own movers
* `σ`: the behaviour given each label
* `b`: the belief at the source of the move
* `m`: the move

The result is the mean factor, an element of `K`. -/
def tiltFactor [Field K] (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ)
    (own : S.M → Bool) (σ : Γ → StatePolicy S X K) (b : FinDist K Γ) (m : Move S X) : K :=
  b.expect (tilt G 𝒰 own σ m) / b.expect (lik own σ m)

/-- the final value of Section 3.3: the mean of the final values, `F̄(b, x) = ∑_θ b(θ) F_θ(x)`

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Semiring K]`: the sums and products
* `𝒰`: the utility family, read for the final value of each label
* `b`: the belief
* `x`: the terminal state

The result is the mean final value, an element of `K`. -/
def tiltFinal [Semiring K] (𝒰 : UtilFamily S X K D Γ) (b : FinDist K Γ) (x : X) : K :=
  b.expect fun θ => (𝒰.meaning θ).final x

/-- the tilted rule reads the belief through its denotation

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Field K]`: the division of the normalisation
* `G`: the event game form
* `𝒰`: the utility family
* `own`: the AI player's own movers
* `σ`: the behaviour given each label
* `b`, `b'`: the two beliefs
* `h`: `b` and `b'` denote the same finite measure
* `m`: the observed move

The result is that the updated beliefs denote the same finite measure. -/
theorem tiltStep_congr [Field K] (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ)
    (own : S.M → Bool) (σ : Γ → StatePolicy S X K) {b b' : FinDist K Γ}
    (h : b.toFinsupp = b'.toFinsupp) (m : Move S X) :
    (tiltStep G 𝒰 own σ b m).toFinsupp = (tiltStep G 𝒰 own σ b' m).toFinsupp := by
  unfold tiltStep
  apply Mind.normalise_congr
  rw [FinDist.toFinsupp_reweight, FinDist.toFinsupp_reweight, h]

/-! ### Section 4.2: the belief form -/

/-- **the belief form**: the world with a memory and the source of the last move; the source is
recorded at the draw, the memory updated by the whole move at the landing; no label.  A state
`(x, (μ, s))` is the world state `x`, the memory `μ` and the source `s` of the last move.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels that the memories are about
* `Mem`: the memories
* `G`: the event game form of the world
* `F`: the filter: the meaning of a memory (a belief about the label) and its update by a move

The result is the event game form on the states `X × (Mem × X)` (by `EventGameForm.augment`). -/
def beliefForm (G : EventGameForm S X K D) (F : Mind.Filter (Move S X) Mem K Γ) :
    EventGameForm S (X × (Mem × X)) K D :=
  G.augment (fun μs x _ _ => (μs.1, x))
    (fun μs e y a x' => (F.upd μs.1 ⟨μs.2, e, y, a, x'⟩, μs.2))

/-- the belief form is well formed if the world form is

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `Mem`: the memories
* `[Semiring K]`, `[PartialOrder K]`, `[WaitWF D]`: the setting of `EventGameForm.WF`
* `G`: the event game form of the world
* `F`: the filter
* `hG`: `G` is well formed

The result is `(beliefForm G F).WF`. -/
theorem beliefForm_wf [Semiring K] [PartialOrder K] [WaitWF D] (G : EventGameForm S X K D)
    (F : Mind.Filter (Move S X) Mem K Γ) (hG : G.WF) : (beliefForm G F).WF :=
  Mind.augment_wf G _ _ hG

/-- **the policy of the belief form**: the AI player's rule on its memory at its own moves, and
the predictive law, the mean over the normalised meaning of the memory of the behaviour given
each label, elsewhere: at `(x, (μ, s))` another mover plays `∑_θ b̂_μ(θ) σ_θ(e, x)` with `b̂_μ`
the normalised `F.bel μ`

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `Mem`: the memories
* `[Field K]`: the division of the normalisation
* `G`: the event game form of the world, read for the information states
* `own`: the AI player's own movers
* `F`: the filter, read for the meaning of the memory
* `σ`: the behaviour given each label
* `rule`: the AI player's rule: a weighted list of actions for each memory, event type and
  information state

The result is a state policy of the belief form. -/
def beliefPolicy [Field K] (G : EventGameForm S X K D) (own : S.M → Bool)
    (F : Mind.Filter (Move S X) Mem K Γ) (σ : Γ → StatePolicy S X K)
    (rule : Mem → S.E → S.B → FinDist K S.A) : StatePolicy S (X × (Mem × X)) K :=
  fun e z => if own (S.owner e) then rule z.2.1 e (G.infoAt e z.1)
    else (Mind.normalise (F.bel z.2.1)).bind fun θ => σ θ e z.1

/-- the policy of the label `θ` on the belief form: the rule at the own moves, σ θ elsewhere

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `Mem`: the memories
* `G`: the event game form of the world, read for the information states
* `own`: the AI player's own movers
* `σ`: the behaviour given each label
* `rule`: the AI player's rule on its memory
* `θ`: the label

The result is a state policy of the belief form. -/
def memPolicy (G : EventGameForm S X K D) (own : S.M → Bool) (σ : Γ → StatePolicy S X K)
    (rule : Mem → S.E → S.B → FinDist K S.A) (θ : Γ) : StatePolicy S (X × (Mem × X)) K :=
  fun e z => if own (S.owner e) then rule z.2.1 e (G.infoAt e z.1) else σ θ e z.1

/-- the rule charges only menu actions

* `S`: the signature, read for its menus
* `K`: the scalars
* `Mem`: the memories
* `[Zero K]`: the zero weight, in which charging is stated
* `rule`: the rule: a weighted list of actions for each memory, event type and information state

The result is the proposition that every action charged by `rule μ e b` is in `S.menu e b`. -/
def RuleOnMenu [Zero K] (rule : Mem → S.E → S.B → FinDist K S.A) : Prop :=
  ∀ μ e b a, (rule μ e b).Charges a → a ∈ S.menu e b

/-- the policy of the belief form charges only menu actions

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `Mem`: the memories
* `[Field K]`: the division of the normalisation
* `G`: the event game form of the world
* `own`: the AI player's own movers
* `F`: the filter
* `σ`: the behaviour given each label
* `hσ`: each `σ θ` charges only menu actions of `G`
* `rule`: the AI player's rule
* `hr`: the rule charges only menu actions

The result is `(beliefPolicy G own F σ rule).OnMenu (beliefForm G F)`. -/
theorem beliefPolicy_onMenu [Field K] (G : EventGameForm S X K D) (own : S.M → Bool)
    (F : Mind.Filter (Move S X) Mem K Γ) {σ : Γ → StatePolicy S X K} (hσ : ∀ θ, (σ θ).OnMenu G)
    {rule : Mem → S.E → S.B → FinDist K S.A} (hr : RuleOnMenu rule) :
    (beliefPolicy G own F σ rule).OnMenu (beliefForm G F) := by
  intro e z a ha
  show a ∈ G.menuAt e z.1
  unfold beliefPolicy at ha
  split_ifs at ha
  · exact hr _ _ _ a ha
  · obtain ⟨θ, -, hθ⟩ := FinDist.Charges.of_bind ha
    exact hσ θ e z.1 a hθ

/-- the policy of a label on the belief form charges only menu actions

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `Mem`: the memories
* `[Zero K]`: the zero weight, in which charging is stated
* `G`: the event game form of the world
* `own`: the AI player's own movers
* `F`: the filter, which fixes the belief form
* `σ`: the behaviour given each label
* `hσ`: each `σ θ` charges only menu actions of `G`
* `rule`: the AI player's rule
* `hr`: the rule charges only menu actions
* `θ`: the label

The result is `(memPolicy G own σ rule θ).OnMenu (beliefForm G F)`. -/
theorem memPolicy_onMenu [Zero K] (G : EventGameForm S X K D) (own : S.M → Bool)
    (F : Mind.Filter (Move S X) Mem K Γ) {σ : Γ → StatePolicy S X K} (hσ : ∀ θ, (σ θ).OnMenu G)
    {rule : Mem → S.E → S.B → FinDist K S.A} (hr : RuleOnMenu rule) (θ : Γ) :
    (memPolicy G own σ rule θ).OnMenu (beliefForm G F) := by
  intro e z a ha
  show a ∈ G.menuAt e z.1
  unfold memPolicy at ha
  split_ifs at ha
  · exact hr _ _ _ a ha
  · exact hσ θ e z.1 a ha

/-- **the value of the belief form**: the linear metric with weight 1, the policy of the belief
form, and the tilted contribution, factor and final value at the normalised meaning of the
memory at the source of each move

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `Mem`: the memories
* `[Field K]`: the division of the normalisation
* `G`: the event game form of the world
* `𝒰`: the utility family
* `own`: the AI player's own movers
* `F`: the filter
* `σ`: the behaviour given each label
* `rule`: the AI player's rule

The result is the value function on the states of the belief form. -/
noncomputable def beliefValue [Field K] (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ)
    (own : S.M → Bool) (F : Mind.Filter (Move S X) Mem K Γ) (σ : Γ → StatePolicy S X K)
    (rule : Mem → S.E → S.B → FinDist K S.A) : X × (Mem × X) → K :=
  (beliefForm G F).linValue (fun _ => 1) (beliefPolicy G own F σ rule)
    (fun m => tiltReward G 𝒰 own σ (Mind.normalise (F.bel m.src.2.1)) m.forget)
    (fun m => tiltFactor G 𝒰 own σ (Mind.normalise (F.bel m.src.2.1)) m.forget)
    (fun z => tiltFinal 𝒰 (Mind.normalise (F.bel z.2.1)) z.1)

/-- **the value of the label `θ` on the belief form**: `θ`'s meaning, pulled back, under the
rule at the own moves and σ θ elsewhere

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `Mem`: the memories
* `[Semiring K]`: the sums and products of the linear metric
* `G`: the event game form of the world
* `𝒰`: the utility family
* `own`: the AI player's own movers
* `F`: the filter
* `σ`: the behaviour given each label
* `rule`: the AI player's rule
* `θ`: the label

The result is the value function on the states of the belief form. -/
noncomputable def memValue [Semiring K] (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ)
    (own : S.M → Bool) (F : Mind.Filter (Move S X) Mem K Γ) (σ : Γ → StatePolicy S X K)
    (rule : Mem → S.E → S.B → FinDist K S.A) (θ : Γ) : X × (Mem × X) → K :=
  utilValue (beliefForm G F) (𝒰.meaning θ).pull (memPolicy G own σ rule θ)

/-! ### Section 4.3: the carriers -/

/-- **a filter follows the tilted rule**, at the level of denotations: the meaning of the
updated memory is the tilted update of the meaning of the memory

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `Mem`: the memories
* `[Field K]`: the division of the normalisation
* `G`: the event game form
* `𝒰`: the utility family
* `own`: the AI player's own movers
* `σ`: the behaviour given each label
* `F`: the filter

The result is the proposition `∀ μ m, F.bel (F.upd μ m) ≅ tiltStep G 𝒰 own σ (F.bel μ) m`, `≅`
equality of the denoted measures. -/
def IsTilted [Field K] (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ) (own : S.M → Bool)
    (σ : Γ → StatePolicy S X K) (F : Mind.Filter (Move S X) Mem K Γ) : Prop :=
  ∀ μ m, (F.bel (F.upd μ m)).toFinsupp = (tiltStep G 𝒰 own σ (F.bel μ) m).toFinsupp

/-- the update gives memories with equal meanings for memories with equal meanings

* `S`, `X`, `K`: the signature, the states and the scalars
* `Γ`: the labels
* `Mem`: the memories
* `[Semiring K]`: the setting of the denotation
* `F`: the filter

The result is a proposition. -/
def RespectsMeaning [Semiring K] (F : Mind.Filter (Move S X) Mem K Γ) : Prop :=
  ∀ μ μ' m, (F.bel μ).toFinsupp = (F.bel μ').toFinsupp →
    (F.bel (F.upd μ m)).toFinsupp = (F.bel (F.upd μ' m)).toFinsupp

/-- the rule reads a memory only through its meaning

* `S`, `X`, `K`: the signature, the states and the scalars
* `Γ`: the labels
* `Mem`: the memories
* `[Semiring K]`: the setting of the denotation
* `F`: the filter, read for the meaning of a memory
* `rule`: the AI player's rule

The result is the proposition: memories whose meanings denote the same measure get the same
weighted lists from `rule`. -/
def ReadsMeaning [Semiring K] (F : Mind.Filter (Move S X) Mem K Γ)
    (rule : Mem → S.E → S.B → FinDist K S.A) : Prop :=
  ∀ μ μ', (F.bel μ).toFinsupp = (F.bel μ').toFinsupp → rule μ = rule μ'

/-- a filter that follows the tilted rule respects meanings

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `Mem`: the memories
* `[Field K]`: the division of the normalisation
* `G`: the event game form
* `𝒰`: the utility family
* `own`: the AI player's own movers
* `σ`: the behaviour given each label
* `F`: the filter
* `hF`: `F` follows the tilted rule

The result is `RespectsMeaning F`. -/
theorem respectsMeaning_of_isTilted [Field K] {G : EventGameForm S X K D}
    {𝒰 : UtilFamily S X K D Γ} {own : S.M → Bool} {σ : Γ → StatePolicy S X K}
    {F : Mind.Filter (Move S X) Mem K Γ} (hF : IsTilted G 𝒰 own σ F) : RespectsMeaning F := by
  intro μ μ' m h
  rw [hF, hF]
  exact tiltStep_congr G 𝒰 own σ h m

/-- **C0**: the history as the memory, with the tilted rule folded from `b₀` as its meaning

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Field K]`: the division of the normalisation
* `G`: the event game form
* `𝒰`: the utility family
* `own`: the AI player's own movers
* `σ`: the behaviour given each label
* `b₀`: the first belief (the prior)

The result is the filter whose memory is the list of the moves so far, updated by appending. -/
def histFilter [Field K] (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ)
    (own : S.M → Bool) (σ : Γ → StatePolicy S X K) (b₀ : FinDist K Γ) :
    Mind.Filter (Move S X) (List (Move S X)) K Γ where
  bel h := h.foldl (tiltStep G 𝒰 own σ) b₀
  upd h m := h ++ [m]

/-- **C1a**: the tilted belief itself, in the shape of the prior

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Field K]`: the division of the normalisation
* `G`: the event game form
* `𝒰`: the utility family
* `own`: the AI player's own movers
* `σ`: the behaviour given each label

The result is the filter whose memory is a belief, its own meaning, updated by `tiltStep`. -/
def tiltFilter [Field K] (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ)
    (own : S.M → Bool) (σ : Γ → StatePolicy S X K) :
    Mind.Filter (Move S X) (FinDist K Γ) K Γ where
  bel := id
  upd := tiltStep G 𝒰 own σ

/-- the carrier of the posterior rule: the posterior itself, in the shape of the prior

* `S`, `X`, `K`: the signature, the states and the scalars
* `Γ`: the labels
* `[Field K]`: the division of the normalisation
* `own`: the AI player's own movers
* `σ`: the behaviour given each label

The result is the filter whose memory is a belief, its own meaning, updated by `cirlStep`. -/
def postFilter [Field K] (own : S.M → Bool) (σ : Γ → StatePolicy S X K) :
    Mind.Filter (Move S X) (FinDist K Γ) K Γ where
  bel := id
  upd := cirlStep own σ

/-- the behaviour with the own movers' action replaced by the observed action `a` (the own
action as an input, as `Mind.bayesStepFree`)

* `S`, `X`, `K`: the signature, the states and the scalars
* `Γ`: the labels
* `[One K]`: the weight 1 of the point mass
* `own`: the AI player's own movers
* `σ`: the behaviour given each label
* `a`: the observed action of an own mover

The result is the behaviour given each label that plays the point mass at `a` at the own moves
and `σ θ` elsewhere. -/
def ownAs [One K] (own : S.M → Bool) (σ : Γ → StatePolicy S X K) (a : S.A) :
    Γ → StatePolicy S X K :=
  fun θ e y => if own (S.owner e) then FinDist.pure a else σ θ e y

/-- the forward step of a joint belief on the form with the label: bind with the law of one move
under the behaviour of the label (the own action as an input), every move weighted by its
label's weight of the wait and stopping factor, keep the moves that are the observed one, map to
the landing state, merge equal points

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Field K]`: the field of the weights
* `[DecidableEq K]`, `[DecidableEq X]`, `[DecidableEq Γ]`: weights, states and labels are
  compared (to filter the moves and merge equal points)
* `G`: the event game form of the world
* `𝒰`: the utility family
* `own`: the AI player's own movers
* `σ`: the behaviour given each label
* `j`: the joint belief on the world state and the label
* `m`: the observed move

The result is the joint belief after the move, unnormalised. -/
def jointStep [Field K] [DecidableEq K] [DecidableEq X] [DecidableEq Γ]
    (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ) (own : S.M → Bool)
    (σ : Γ → StatePolicy S X K) (j : FinDist K (X × Γ)) (m : Move S X) : FinDist K (X × Γ) :=
  (((j.bind fun z => (withLabel G Γ).moveLawAt
      (fun m' => (𝒰.meaning m'.src.2).disc ((withLabel G Γ).hold m') *
        (𝒰.meaning m'.src.2).factor m'.forget)
      (byLabel (ownAs own σ m.a)) z).filter fun m' => decide (m'.forget = m)).map
    Move.dst).normal

/-- **C1b**: a joint belief on the world and the label, with its image on the labels,
normalised, as its meaning

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Field K]`: the division of the normalisation
* `[DecidableEq K]`, `[DecidableEq X]`, `[DecidableEq Γ]`: weights, states and labels are
  compared
* `G`: the event game form of the world
* `𝒰`: the utility family
* `own`: the AI player's own movers
* `σ`: the behaviour given each label

The result is the filter whose memory is a joint belief, updated by `jointStep`. -/
def jointFilter [Field K] [DecidableEq K] [DecidableEq X] [DecidableEq Γ]
    (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ) (own : S.M → Bool)
    (σ : Γ → StatePolicy S X K) : Mind.Filter (Move S X) (FinDist K (X × Γ)) K Γ where
  bel j := Mind.normalise (j.map Prod.snd)
  upd := jointStep G 𝒰 own σ

/-- the tilted rule on the reference layer: `b′ = (∑_θ b(θ) tilt(m, θ))⁻¹ · (tilt(m, ·) b)`

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Field K]`: the division of the normalisation
* `G`: the event game form
* `𝒰`: the utility family
* `own`: the AI player's own movers
* `σ`: the behaviour given each label
* `b`: the belief before the move, a finite measure on the labels
* `m`: the observed move

The result is the belief after the move, a finite measure on the labels. -/
noncomputable def measStep [Field K] (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ)
    (own : S.M → Bool) (σ : Γ → StatePolicy S X K) (b : Meas K Γ) (m : Move S X) : Meas K Γ :=
  (Meas.mass (Meas.reweight (tilt G 𝒰 own σ m) b))⁻¹ • Meas.reweight (tilt G 𝒰 own σ m) b

/-- the support of a measure listed with its weights (noncomputable: `Finset.toList`)

* `K`: the scalars
* `Γ`: the points
* `[Semiring K]`: the setting of the measure
* `b`: the finite measure

The result is the weighted list of the pairs `(θ, b θ)` over the support of `b`. -/
noncomputable def measList [Semiring K] (b : Meas K Γ) : FinDist K Γ :=
  ⟨b.support.toList.map fun θ => (θ, b θ)⟩

/-- the listed support of a measure denotes the measure

* `K`: the scalars
* `Γ`: the points
* `[Semiring K]`: the setting of the denotation
* `b`: the finite measure

The result is `(measList b).toFinsupp = b`. -/
theorem measList_toFinsupp [Semiring K] (b : Meas K Γ) : (measList b).toFinsupp = b := by
  classical
  unfold measList FinDist.toFinsupp FinDist.expect
  rw [List.map_map]
  conv_rhs => rw [← Finsupp.sum_single b]
  rw [Finsupp.sum, ← Finset.sum_map_toList]
  congr 1
  refine List.map_congr_left fun θ _ => ?_
  simp [Finsupp.smul_single]

/-- **C2**: the reference layer, a measure as the memory, its support listed as its meaning

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Field K]`: the division of the normalisation
* `G`: the event game form
* `𝒰`: the utility family
* `own`: the AI player's own movers
* `σ`: the behaviour given each label

The result is the filter whose memory is a finite measure on the labels, updated by `measStep`. -/
noncomputable def measFilter [Field K] (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ)
    (own : S.M → Bool) (σ : Γ → StatePolicy S X K) :
    Mind.Filter (Move S X) (Meas K Γ) K Γ where
  bel := measList
  upd := measStep G 𝒰 own σ

/-- C1a follows the tilted rule

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Field K]`: the division of the normalisation
* `G`: the event game form
* `𝒰`: the utility family
* `own`: the AI player's own movers
* `σ`: the behaviour given each label

The result is `IsTilted G 𝒰 own σ (tiltFilter G 𝒰 own σ)`, by `rfl`. -/
theorem tiltFilter_isTilted [Field K] (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ)
    (own : S.M → Bool) (σ : Γ → StatePolicy S X K) : IsTilted G 𝒰 own σ (tiltFilter G 𝒰 own σ) :=
  fun _ _ => rfl

/-- C0 follows the tilted rule

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Field K]`: the division of the normalisation
* `G`: the event game form
* `𝒰`: the utility family
* `own`: the AI player's own movers
* `σ`: the behaviour given each label
* `b₀`: the first belief

The result is `IsTilted G 𝒰 own σ (histFilter G 𝒰 own σ b₀)`. -/
theorem histFilter_isTilted [Field K] (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ)
    (own : S.M → Bool) (σ : Γ → StatePolicy S X K) (b₀ : FinDist K Γ) :
    IsTilted G 𝒰 own σ (histFilter G 𝒰 own σ b₀) := by
  intro h m
  simp [histFilter, List.foldl_append]

/-- C2 follows the tilted rule

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Field K]`: the division of the normalisation
* `G`: the event game form
* `𝒰`: the utility family
* `own`: the AI player's own movers
* `σ`: the behaviour given each label

The result is `IsTilted G 𝒰 own σ (measFilter G 𝒰 own σ)`. -/
theorem measFilter_isTilted [Field K] (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ)
    (own : S.M → Bool) (σ : Γ → StatePolicy S X K) : IsTilted G 𝒰 own σ (measFilter G 𝒰 own σ) := by
  intro b m
  simp only [measFilter, tiltStep]
  rw [measList_toFinsupp, Mind.normalise_toFinsupp, ← FinDist.mass_toFinsupp,
    FinDist.toFinsupp_reweight, measList_toFinsupp, measStep]

/-! ### The congruence lemmas of L1 (Section 4.5, F2) -/

/-- **the value of a label on the belief form reads the memory only through its meaning**, for a
rule that reads the meaning and an update that respects it (induction on the rank)

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `Mem`: the memories
* `[Field K]`: the field of the scalars
* `G`: the event game form of the world
* `hG`: the rank law of `G`
* `𝒰`: the utility family
* `own`: the AI player's own movers
* `F`: the filter
* `σ`: the behaviour given each label
* `hσ`: each `σ θ` charges only menu actions of `G`
* `rule`: the AI player's rule
* `hr`: the rule charges only menu actions
* `hF`: the update of `F` respects meanings
* `hread`: the rule reads a memory only through its meaning
* `θ`: the label
* `x`: the world state
* `μ`, `μ'`: two memories
* `s`, `s'`: two sources of the last move

The result is the implication: if `F.bel μ` and `F.bel μ'` denote the same measure, then the
values of `θ` at `(x, (μ, s))` and at `(x, (μ', s'))` are equal. -/
theorem memValue_congr [Field K] (G : EventGameForm S X K D) (hG : G.RankLaw)
    (𝒰 : UtilFamily S X K D Γ) (own : S.M → Bool) (F : Mind.Filter (Move S X) Mem K Γ)
    (σ : Γ → StatePolicy S X K) (hσ : ∀ θ, (σ θ).OnMenu G)
    (rule : Mem → S.E → S.B → FinDist K S.A) (hr : RuleOnMenu rule) (hF : RespectsMeaning F)
    (hread : ReadsMeaning F rule) (θ : Γ) :
    ∀ x μ μ' s s', (F.bel μ).toFinsupp = (F.bel μ').toFinsupp →
      memValue G 𝒰 own F σ rule θ (x, (μ, s)) = memValue G 𝒰 own F σ rule θ (x, (μ', s')) := by
  set T := Staged.linear (beliefForm G F) (memPolicy G own σ rule θ)
    (fun m => (beliefForm G F).weight ((𝒰.meaning θ).pull).disc m • ((𝒰.meaning θ).pull).reward m)
    (fun m => (beliefForm G F).weight ((𝒰.meaning θ).pull).disc m * ((𝒰.meaning θ).pull).factor m)
    ((𝒰.meaning θ).pull).final with hT
  have hv : memValue G 𝒰 own F σ rule θ = T.value 0 := (Staged.linear_value _ _ _ _ _ _).symm
  have hon := memPolicy_onMenu G own F hσ hr θ
  have hloc : T.Local := Staged.linear_local _ _ hon _ _ _
  have hrk : (beliefForm G F).RankLaw := G.augment_rankLaw _ _ hG
  intro x
  induction hn : G.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  intro μ μ' s s' hμ
  rw [hv, Staged.value_eq hrk hloc 0 (x, (μ, s)), Staged.value_eq hrk hloc 0 (x, (μ', s'))]
  set V := T.value 0 with hV
  simp only [hT, Staged.step, Staged.linear, beliefForm, augment_isTerminal]
  simp only [EventGameForm.augment, FinDist.expect_map]
  congr 1
  refine FinDist.expect_congr _ _ _ fun p hp hw => ?_
  have hpol : memPolicy G own σ rule θ p.1.1 (p.1.2, (μ, x))
      = memPolicy G own σ rule θ p.1.1 (p.1.2, (μ', x)) := by
    simp only [memPolicy, hread μ μ' hμ]
  rw [hpol]
  refine FinDist.expect_congr _ _ _ fun a ha hwa => ?_
  refine FinDist.expect_congr _ _ _ fun x' hx' hwx' => ?_
  have hmove : G.IsMove ⟨x, p.1.1, p.1.2, a.1, x'.1⟩ :=
    ⟨⟨p.2, hp, hw⟩, hon _ _ a.1 ⟨a.2, ha, hwa⟩, ⟨x'.2, hx', hwx'⟩⟩
  have hlt : G.rank x'.1 < n := hn ▸ hG _ hmove
  have := ih (G.rank x'.1) hlt x'.1 rfl (F.upd μ ⟨x, p.1.1, p.1.2, a.1, x'.1⟩)
    (F.upd μ' ⟨x, p.1.1, p.1.2, a.1, x'.1⟩) x x (hF μ μ' _ hμ)
  rw [hv] at this
  simp only [Move.forget, EventGameForm.weight, UtilMeaning.pull, this]

/-- **the value of the belief form reads the memory only through its meaning**, for a rule that
reads the meaning and an update that respects it (induction on the rank)

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `Mem`: the memories
* `[Field K]`: the division of the normalisation
* `G`: the event game form of the world
* `hG`: the rank law of `G`
* `𝒰`: the utility family
* `own`: the AI player's own movers
* `F`: the filter
* `σ`: the behaviour given each label
* `hσ`: each `σ θ` charges only menu actions of `G`
* `rule`: the AI player's rule
* `hr`: the rule charges only menu actions
* `hF`: the update of `F` respects meanings
* `hread`: the rule reads a memory only through its meaning
* `x`: the world state
* `μ`, `μ'`: two memories
* `s`, `s'`: two sources of the last move

The result is the implication: if `F.bel μ` and `F.bel μ'` denote the same measure, then the
values of the belief form at `(x, (μ, s))` and at `(x, (μ', s'))` are equal. -/
theorem beliefValue_congr [Field K] (G : EventGameForm S X K D) (hG : G.RankLaw)
    (𝒰 : UtilFamily S X K D Γ) (own : S.M → Bool) (F : Mind.Filter (Move S X) Mem K Γ)
    (σ : Γ → StatePolicy S X K) (hσ : ∀ θ, (σ θ).OnMenu G)
    (rule : Mem → S.E → S.B → FinDist K S.A) (hr : RuleOnMenu rule) (hF : RespectsMeaning F)
    (hread : ReadsMeaning F rule) :
    ∀ x μ μ' s s', (F.bel μ).toFinsupp = (F.bel μ').toFinsupp →
      beliefValue G 𝒰 own F σ rule (x, (μ, s)) = beliefValue G 𝒰 own F σ rule (x, (μ', s')) := by
  set T := Staged.linear (beliefForm G F) (beliefPolicy G own F σ rule)
    (fun m => (1 : K) • tiltReward G 𝒰 own σ (Mind.normalise (F.bel m.src.2.1)) m.forget)
    (fun m => (1 : K) * tiltFactor G 𝒰 own σ (Mind.normalise (F.bel m.src.2.1)) m.forget)
    (fun z => tiltFinal 𝒰 (Mind.normalise (F.bel z.2.1)) z.1) with hT
  have hv : beliefValue G 𝒰 own F σ rule = T.value 0 := (Staged.linear_value _ _ _ _ _ _).symm
  have hon := beliefPolicy_onMenu G own F hσ hr
  have hloc : T.Local := Staged.linear_local _ _ hon _ _ _
  have hrk : (beliefForm G F).RankLaw := G.augment_rankLaw _ _ hG
  have hN : ∀ μ μ' : Mem, (F.bel μ).toFinsupp = (F.bel μ').toFinsupp →
      (Mind.normalise (F.bel μ)).toFinsupp = (Mind.normalise (F.bel μ')).toFinsupp :=
    fun μ μ' h => Mind.normalise_congr h
  intro x
  induction hn : G.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  intro μ μ' s s' hμ
  rw [hv, Staged.value_eq hrk hloc 0 (x, (μ, s)), Staged.value_eq hrk hloc 0 (x, (μ', s'))]
  set V := T.value 0 with hV
  simp only [hT, Staged.step, Staged.linear, beliefForm, augment_isTerminal]
  simp only [EventGameForm.augment, FinDist.expect_map]
  congr 1
  · unfold tiltFinal
    rw [expect_eq_of_toFinsupp (hN μ μ' hμ)]
  refine FinDist.expect_congr _ _ _ fun p hp hw => ?_
  -- the landing values agree at every action of the menu
  have hland : ∀ a ∈ G.menuAt p.1.1 p.1.2,
      ((G.land p.1.1 p.1.2 a).expect fun x' =>
        (1 : K) • tiltReward G 𝒰 own σ (Mind.normalise (F.bel μ)) ⟨x, p.1.1, p.1.2, a, x'⟩ +
          ((1 : K) * tiltFactor G 𝒰 own σ (Mind.normalise (F.bel μ)) ⟨x, p.1.1, p.1.2, a, x'⟩) •
            V (x', (F.upd μ ⟨x, p.1.1, p.1.2, a, x'⟩, x)))
      = ((G.land p.1.1 p.1.2 a).expect fun x' =>
        (1 : K) • tiltReward G 𝒰 own σ (Mind.normalise (F.bel μ')) ⟨x, p.1.1, p.1.2, a, x'⟩ +
          ((1 : K) * tiltFactor G 𝒰 own σ (Mind.normalise (F.bel μ')) ⟨x, p.1.1, p.1.2, a, x'⟩) •
            V (x', (F.upd μ' ⟨x, p.1.1, p.1.2, a, x'⟩, x))) := by
    intro a ha
    refine FinDist.expect_congr _ _ _ fun x' hx' hwx' => ?_
    have hmove : G.IsMove ⟨x, p.1.1, p.1.2, a, x'.1⟩ := ⟨⟨p.2, hp, hw⟩, ha, ⟨x'.2, hx', hwx'⟩⟩
    have hlt : G.rank x'.1 < n := hn ▸ hG _ hmove
    have := ih (G.rank x'.1) hlt x'.1 rfl (F.upd μ ⟨x, p.1.1, p.1.2, a, x'.1⟩)
      (F.upd μ' ⟨x, p.1.1, p.1.2, a, x'.1⟩) x x (hF μ μ' _ hμ)
    rw [hv] at this
    rw [this]
    unfold tiltReward tiltFactor
    rw [expect_eq_of_toFinsupp (hN μ μ' hμ), expect_eq_of_toFinsupp (hN μ μ' hμ),
      expect_eq_of_toFinsupp (hN μ μ' hμ)]
  simp only [Move.forget]
  -- the policies have the same denotation
  have hpol : (beliefPolicy G own F σ rule p.1.1 (p.1.2, (μ, x))).toFinsupp
      = (beliefPolicy G own F σ rule p.1.1 (p.1.2, (μ', x))).toFinsupp := by
    unfold beliefPolicy
    split_ifs
    · simp only [hread μ μ' hμ]
    · rw [FinDist.toFinsupp_bind, FinDist.toFinsupp_bind]
      exact congrArg (fun j => Meas.bind j _) (hN μ μ' hμ)
  refine (FinDist.expect_congr _ _ _ fun a ha hwa => ?_).trans (expect_eq_of_toFinsupp hpol _)
  exact hland a.1 (hon p.1.1 (p.1.2, (μ, x)) a.1 ⟨a.2, ha, hwa⟩)

/-- **the reduction** (Section 4.2): if the filter follows the tilted rule, the value of the
belief form at a state is the mean of the values of the labels over the normalised meaning of
its memory, for non-negative data; at the start, with the prior as the first meaning, this is
the value of the assistance game for the rule

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `Mem`: the memories
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `G`: the event game form of the world
* `hG`: the rank law of `G`
* `𝒰`: the utility family
* `own`: the AI player's own movers
* `F`: the filter
* `σ`: the behaviour given each label
* `hσ`: each `σ θ` charges only menu actions of `G`
* `hσn`: each `σ θ` has no negative weight
* `rule`: the AI player's rule
* `hr`: the rule charges only menu actions
* `hpre`: the pre-event kernel of `G` has no negative weight
* `hland`: the landing kernel of `G` has no negative weight
* `hdisc`: every discount of a wait is `≥ 0`, under every label
* `hfac`: every stopping factor is `≥ 0`, under every label
* `hF`: `F` follows the tilted rule
* `z`: the state of the belief form
* `hz`: the meaning of the memory of `z` has no negative weight

The result is `beliefValue … z = ∑_θ b̂(θ) memValue … θ z`, with `b̂` the normalised meaning of
the memory of `z` (open, `sorry`). -/
theorem beliefValue_eq_mean [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (G : EventGameForm S X K D) (hG : G.RankLaw) (𝒰 : UtilFamily S X K D Γ) (own : S.M → Bool)
    (F : Mind.Filter (Move S X) Mem K Γ) (σ : Γ → StatePolicy S X K) (hσ : ∀ θ, (σ θ).OnMenu G)
    (hσn : ∀ θ e y, (σ θ e y).NonNeg) (rule : Mem → S.E → S.B → FinDist K S.A)
    (hr : RuleOnMenu rule) (hpre : ∀ x, (G.pre x).NonNeg) (hland : ∀ e y a, (G.land e y a).NonNeg)
    (hdisc : ∀ θ m, 0 ≤ (𝒰.meaning θ).disc (G.hold m))
    (hfac : ∀ θ m, 0 ≤ (𝒰.meaning θ).factor m) (hF : IsTilted G 𝒰 own σ F)
    (z : X × (Mem × X)) (hz : (F.bel z.2.1).NonNeg) :
    beliefValue G 𝒰 own F σ rule z
      = (Mind.normalise (F.bel z.2.1)).expect fun θ => memValue G 𝒰 own F σ rule θ z := by
  sorry

/-! ### Section 5.2: route A, the rule writes the belief with its action -/

/-- a meaning pulled back to the form that writes memory, along `Move.forgetMem`

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Mem`: the memories
* `who`: the movers whose actions write a memory
* `[DecidableEq Mem]`: memories are compared
* `mems`: the memories that can be written
* `μ₀`: the memory carried by the actions of the other movers
* `u`: the meaning on the world

The result is the meaning on the states `X × Mem` of the signature `S.withMemoryFor who Mem mems
μ₀`, which reads every move and state through its world part. -/
def UtilMeaning.pullMem {who : S.M → Bool} [DecidableEq Mem] {mems : List Mem} {μ₀ : Mem}
    (u : UtilMeaning S X K D) : UtilMeaning (S.withMemoryFor who Mem mems μ₀) (X × Mem) K D where
  reward m := u.reward m.forgetMem
  factor m := u.factor m.forgetMem
  final z := u.final z.1
  disc := u.disc

/-- **draws keep the state**: every charged draw has the pre-event state of its source

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Zero K]`: the zero weight, in which charging is stated
* `G`: the event game form

The result is the proposition `∀ x (e, y), R(x; e, y) charged → y = x`. -/
def DrawKeeps [Zero K] (G : EventGameForm S X K D) : Prop :=
  ∀ x p, (G.pre x).Charges p → p.2 = x

/-- the belief written, kept if it is listed, else the listed `μ₀`

* `α`: the memories
* `[DecidableEq α]`: memories are compared, for the membership test
* `mems`: the listed memories
* `μ₀`: the default memory
* `b`: the memory to be written

The result is `b` if `b ∈ mems`, else `μ₀`. -/
def clampTo {α : Type} [DecidableEq α] (mems : List α) (μ₀ b : α) : α :=
  if b ∈ mems then b else μ₀

/-- the clamped memory is listed, if the default is

* `α`: the memories
* `[DecidableEq α]`: memories are compared
* `mems`: the listed memories
* `μ₀`: the default memory
* `h₀`: `μ₀` is listed
* `b`: the memory to be written

The result is `clampTo mems μ₀ b ∈ mems`. -/
theorem clampTo_mem {α : Type} [DecidableEq α] {mems : List α} {μ₀ : α} (h₀ : μ₀ ∈ mems)
    (b : α) : clampTo mems μ₀ b ∈ mems := by
  unfold clampTo; split_ifs with h
  · exact h
  · exact h₀

/-- the update of the written belief after the moves of others: the tilted rule on the move read
from its pre-event state (the source is not seen: route A sees the pre-event state)

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Field K]`: the division of the normalisation
* `G`: the event game form
* `𝒰`: the utility family
* `own`: the AI player's own movers
* `σ`: the behaviour given each label

The result is the update `(μ, e, y, a, x′) ↦ tiltStep G 𝒰 own σ μ (y, e, y, a, x′)`. -/
def otherTilt [Field K] (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ) (own : S.M → Bool)
    (σ : Γ → StatePolicy S X K) : FinDist K Γ → S.E → X → S.A → X → FinDist K Γ :=
  fun μ e y a x' => tiltStep G 𝒰 own σ μ ⟨y, e, y, a, x'⟩

/-- **route A**: the rule that writes, with its action, the tilted belief after its move; the
landing of an own move is read from `land1` (exact where it is a function of the pre-event state
and the action)

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Field K]`: the division of the normalisation
* `[DecidableEq K]`, `[DecidableEq Γ]`: beliefs are compared, for the clamp
* `G`: the event game form, read for the information states
* `𝒰`: the utility family
* `own`: the AI player's own movers
* `σ`: the behaviour given each label
* `land1`: the landing state of an own move, given its event type, pre-event state and action
* `mems`: the listed beliefs that may be written
* `μ₀`: the default belief of the clamp
* `rule`: the AI player's rule on its belief

The result is a rule that writes memory: with each action `a` of `rule`, the tilted belief after
the move, clamped onto `mems`. -/
def tiltMemRule [Field K] [DecidableEq K] [DecidableEq Γ] (G : EventGameForm S X K D)
    (𝒰 : UtilFamily S X K D Γ) (own : S.M → Bool) (σ : Γ → StatePolicy S X K)
    (land1 : S.E → X → S.A → X) (mems : List (FinDist K Γ)) (μ₀ : FinDist K Γ)
    (rule : FinDist K Γ → S.E → S.B → FinDist K S.A) : Aspiration.MemRule S X K (FinDist K Γ) where
  pol μ e y := (rule μ e (G.infoAt e y)).map fun a =>
    (a, clampTo mems μ₀ (tiltStep G 𝒰 own σ μ ⟨y, e, y, a, land1 e y a⟩))

/-- the rule of route A charges only menu actions and listed beliefs

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Field K]`: the division of the normalisation
* `[DecidableEq K]`, `[DecidableEq Γ]`: beliefs are compared
* `G`: the event game form
* `𝒰`: the utility family
* `own`: the AI player's own movers
* `σ`: the behaviour given each label
* `land1`: the landing state of an own move
* `mems`: the listed beliefs
* `μ₀`: the default belief
* `h₀`: `μ₀` is listed
* `rule`: the AI player's rule
* `hr`: the rule charges only menu actions

The result is `(tiltMemRule G 𝒰 own σ land1 mems μ₀ rule).OnMenu mems G`. -/
theorem tiltMemRule_onMenu [Field K] [DecidableEq K] [DecidableEq Γ] (G : EventGameForm S X K D)
    (𝒰 : UtilFamily S X K D Γ) (own : S.M → Bool) (σ : Γ → StatePolicy S X K)
    (land1 : S.E → X → S.A → X) {mems : List (FinDist K Γ)} {μ₀ : FinDist K Γ}
    (h₀ : μ₀ ∈ mems) {rule : FinDist K Γ → S.E → S.B → FinDist K S.A}
    (hr : ∀ μ e b a, (rule μ e b).Charges a → a ∈ S.menu e b) :
    (tiltMemRule G 𝒰 own σ land1 mems μ₀ rule).OnMenu mems G := by
  intro μ e y a ha
  obtain ⟨b, hb, rfl⟩ := FinDist.charges_map_iff.1 ha
  exact ⟨hr _ _ _ b hb, clampTo_mem h₀ _⟩

/-- **the value of a label on route A**: `θ`'s meaning, pulled back along `Move.forgetMem`, on
the form whose own moves write the belief and whose other moves update it by `otherTilt`

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Field K]`: the division of the normalisation
* `[DecidableEq K]`, `[DecidableEq Γ]`: beliefs are compared
* `G`: the event game form of the world
* `𝒰`: the utility family
* `own`: the AI player's own movers
* `σ`: the behaviour given each label
* `land1`: the landing state of an own move
* `mems`: the listed beliefs
* `μ₀`: the default belief
* `rule`: the AI player's rule
* `θ`: the label

The result is the value function on the states `X × FinDist K Γ` (world, written belief). -/
noncomputable def routeAValue [Field K] [DecidableEq K] [DecidableEq Γ]
    (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ) (own : S.M → Bool)
    (σ : Γ → StatePolicy S X K) (land1 : S.E → X → S.A → X) (mems : List (FinDist K Γ))
    (μ₀ : FinDist K Γ) (rule : FinDist K Γ → S.E → S.B → FinDist K S.A) (θ : Γ) :
    X × FinDist K Γ → K :=
  utilValue (G.writeMem own mems μ₀ (otherTilt G 𝒰 own σ))
    (UtilMeaning.pullMem (who := own) (mems := mems) (μ₀ := μ₀) (𝒰.meaning θ))
    ((tiltMemRule G 𝒰 own σ land1 mems μ₀ rule).policy own mems μ₀ (σ θ))

/-- **the two routes agree** (route A and route M with C1a): under `DrawKeeps`, where the own
moves land by `land1`, at every state of an invariant along which the written belief is listed,
the value of a label on route A is its value on the belief form with the tilted belief

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Field K]`: the division of the normalisation
* `[DecidableEq K]`, `[DecidableEq Γ]`: beliefs are compared
* `G`: the event game form of the world
* `hG`: the rank law of `G`
* `𝒰`: the utility family
* `own`: the AI player's own movers
* `σ`: the behaviour given each label
* `hσ`: each `σ θ` charges only menu actions of `G`
* `land1`: the landing state of an own move
* `mems`: the listed beliefs
* `μ₀`: the default belief
* `h₀`: `μ₀` is listed
* `rule`: the AI player's rule
* `hr`: the rule charges only menu actions
* `hkeep`: draws keep the state (`DrawKeeps G`)
* `hl1`: an own move lands only at `land1 e y a`
* `Inv`: the invariant on pairs of a world state and a belief
* `hinv`: `Inv` is kept by every move, and the tilted belief after an own move is listed
* `θ`: the label
* `x`: the world state
* `μ`: the belief
* `s`: the source of the last move, on the belief form
* `hx`: `Inv x μ` holds

The result is `routeAValue … θ (x, μ) = memValue G 𝒰 own (tiltFilter G 𝒰 own σ) σ rule θ
(x, (μ, s))`. -/
theorem routeA_eq_routeM [Field K] [DecidableEq K] [DecidableEq Γ] (G : EventGameForm S X K D)
    (hG : G.RankLaw) (𝒰 : UtilFamily S X K D Γ) (own : S.M → Bool) (σ : Γ → StatePolicy S X K)
    (hσ : ∀ θ, (σ θ).OnMenu G) (land1 : S.E → X → S.A → X) (mems : List (FinDist K Γ))
    (μ₀ : FinDist K Γ) (h₀ : μ₀ ∈ mems) (rule : FinDist K Γ → S.E → S.B → FinDist K S.A)
    (hr : ∀ μ e b a, (rule μ e b).Charges a → a ∈ S.menu e b) (hkeep : DrawKeeps G)
    (hl1 : ∀ e y a x', own (S.owner e) = true → (G.land e y a).Charges x' → x' = land1 e y a)
    (Inv : X → FinDist K Γ → Prop)
    (hinv : ∀ x μ, Inv x μ → ∀ m, G.IsMove m → m.src = x →
      Inv m.dst (tiltStep G 𝒰 own σ μ m) ∧
        (own (S.owner m.e) = true → tiltStep G 𝒰 own σ μ m ∈ mems))
    (θ : Γ) (x : X) (μ : FinDist K Γ) (s : X) (hx : Inv x μ) :
    routeAValue G 𝒰 own σ land1 mems μ₀ rule θ (x, μ)
      = memValue G 𝒰 own (tiltFilter G 𝒰 own σ) σ (fun μ e b => rule μ e b) θ (x, (μ, s)) := by
  set u := UtilMeaning.pullMem (who := own) (mems := mems) (μ₀ := μ₀) (𝒰.meaning θ) with hu
  set GA := G.writeMem own mems μ₀ (otherTilt G 𝒰 own σ) with hGA
  set πA := (tiltMemRule G 𝒰 own σ land1 mems μ₀ rule).policy own mems μ₀ (σ θ) with hπA
  set TA := Staged.linear GA πA (fun m => GA.weight u.disc m • u.reward m)
    (fun m => GA.weight u.disc m * u.factor m) u.final with hTA
  set F := tiltFilter G 𝒰 own σ with hF
  set u' := (𝒰.meaning θ).pull (Mem := FinDist K Γ × X) with hu'
  set TM := Staged.linear (beliefForm G F) (memPolicy G own σ (fun μ e b => rule μ e b) θ)
    (fun m => (beliefForm G F).weight u'.disc m • u'.reward m)
    (fun m => (beliefForm G F).weight u'.disc m * u'.factor m) u'.final with hTM
  have hvA : routeAValue G 𝒰 own σ land1 mems μ₀ rule θ = TA.value 0 :=
    (Staged.linear_value _ _ _ _ _ _).symm
  have hvM : memValue G 𝒰 own F σ (fun μ e b => rule μ e b) θ = TM.value 0 :=
    (Staged.linear_value _ _ _ _ _ _).symm
  have hmr := tiltMemRule_onMenu G 𝒰 own σ land1 h₀ (rule := rule) hr
  have honA : πA.OnMenu GA := Aspiration.MemRule.policy_onMenu _ own mems μ₀ G _ (σ θ) hmr (hσ θ)
  have honM := memPolicy_onMenu G own F hσ (rule := fun μ e b => rule μ e b) hr θ
  have hlocA : TA.Local := Staged.linear_local _ _ honA _ _ _
  have hlocM : TM.Local := Staged.linear_local _ _ honM _ _ _
  have hrkA : GA.RankLaw := G.writeMem_rankLaw own mems μ₀ _ hG
  have hrkM : (beliefForm G F).RankLaw := G.augment_rankLaw _ _ hG
  rw [hvA, hvM]
  induction hn : G.rank x using Nat.strong_induction_on generalizing x μ s with
  | _ n ih =>
  rw [Staged.value_eq hrkA hlocA 0 (x, μ), Staged.value_eq hrkM hlocM 0 (x, (μ, s))]
  set VA := TA.value 0 with hVA
  set VM := TM.value 0 with hVM
  have htA : GA.isTerminal (x, μ) = G.isTerminal x := by
    simp [EventGameForm.isTerminal, hGA, EventGameForm.writeMem, FinDist.map]
  simp only [hTA, hTM, Staged.step, Staged.linear, beliefForm, augment_isTerminal, htA]
  simp only [hGA, EventGameForm.writeMem, EventGameForm.augment, FinDist.expect_map]
  congr 1
  refine FinDist.expect_congr _ _ _ fun p hp hw => ?_
  obtain ⟨⟨e, y⟩, w⟩ := p
  have hpc : (G.pre x).Charges (e, y) := ⟨w, hp, hw⟩
  obtain rfl : y = x := hkeep x (e, y) hpc
  dsimp only
  by_cases ho : own (S.owner e) = true
  · simp only [hπA, Aspiration.MemRule.policy, ho, ↓reduceIte, tiltMemRule, memPolicy,
      FinDist.expect_map]
    refine FinDist.expect_congr _ _ _ fun a ha hwa => ?_
    refine FinDist.expect_congr _ _ _ fun x' hx' hwx' => ?_
    have hmove : G.IsMove ⟨y, e, y, a.1, x'.1⟩ :=
      ⟨hpc, hr _ _ _ a.1 ⟨a.2, ha, hwa⟩, ⟨x'.2, hx', hwx'⟩⟩
    obtain ⟨hI, hmem⟩ := hinv y μ hx _ hmove rfl
    have hx1 : x'.1 = land1 e y a.1 := hl1 e y a.1 x'.1 ho ⟨x'.2, hx', hwx'⟩
    have hc : clampTo mems μ₀ (tiltStep G 𝒰 own σ μ ⟨y, e, y, a.1, land1 e y a.1⟩)
        = tiltStep G 𝒰 own σ μ ⟨y, e, y, a.1, x'.1⟩ := by
      rw [← hx1]; exact ite_eq_left_of_eq_true _ _ (eq_true (hmem ho))
    have hlt : G.rank x'.1 < n := hn ▸ hG _ hmove
    have := ih (G.rank x'.1) hlt x'.1 _ y hI rfl
    simp only [hc, this, hF, tiltFilter, EventGameForm.weight, Move.forgetMem, Move.forget, hu,
      hu', UtilMeaning.pullMem, UtilMeaning.pull]
  · simp only [hπA, Aspiration.MemRule.policy, ho, Bool.false_eq_true, ↓reduceIte, memPolicy,
      FinDist.expect_map]
    refine FinDist.expect_congr _ _ _ fun a ha hwa => ?_
    refine FinDist.expect_congr _ _ _ fun x' hx' hwx' => ?_
    have hmove : G.IsMove ⟨y, e, y, a.1, x'.1⟩ :=
      ⟨hpc, hσ θ _ _ a.1 ⟨a.2, ha, hwa⟩, ⟨x'.2, hx', hwx'⟩⟩
    obtain ⟨hI, -⟩ := hinv y μ hx _ hmove rfl
    have hlt : G.rank x'.1 < n := hn ▸ hG _ hmove
    have := ih (G.rank x'.1) hlt x'.1 _ y hI rfl
    simp only [this, hF, tiltFilter, otherTilt, EventGameForm.weight, Move.forgetMem, Move.forget,
      hu, hu', UtilMeaning.pullMem, UtilMeaning.pull]

end CIRL
end SafeAgents

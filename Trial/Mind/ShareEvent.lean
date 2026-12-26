import SafeAgents.Mind.BeliefFactor
import SafeAgents.Mind.ShareAgree

/-!
# Sharing between two AI players, stated with the filter (task 5.5)

Two AI players use one form `G` and one state policy; a hypothesis ϑ is a part of the state that no
move changes (`HypFixed`).  They differ in their priors on ϑ and in their sensors.

* **The agreement theorem for the filter.**  `filterLik` is the mass that the filter gives to a
  record from the start state of ϑ.  The belief of the filter after a record, read on ϑ, is
  `postGiven` with this likelihood (`filter_read_hyp`); so the two characterisations of
  `SafeAgents/Mind/ShareAgree.lean` are statements about the filter (`filter_agree_iff_propOn`,
  `filter_agree_iff_scaledOn`), for the joint record with the sensor `bothSee see₁ see₂`.
* **Sharing as an event, variant (V), verifiable** (`shownBy`): at a sharing move the receiver's
  sensor shows the sender's record.  The receiver conditions on this record (`bayesStep_shown`), and
  after a history its belief is the belief given both records (`fwd_shown`).
* **Sharing as an event, variant (M), message** (`toldBy`): the sensor shows the action that the
  sender chose; the receiver filters under a state policy with its own model `talk` of the sender
  (`TalksBy`).  The message multiplies the belief by its probability under this model
  (`bayesStep_told`).  If the model says that the message determines the record, (M) and (V) give
  the same belief (`told_eq_shown`).

Neither variant assumes that messages are costless or truthful (question C20 stays open): costs do
not appear, and truthfulness is a property of the sender's behaviour or of the receiver's model.
Both variants stand side by side.  Examples: `Trial/Mind/ShareEventEx.lean`.
-/

namespace SafeAgents
namespace Mind

open EventGameForm

variable {S : GameSig} {X K D Θ Ω Ω₁ Ω₂ Mem : Type}

/-! ### The belief of the filter, read on the hypothesis -/

/-- **the likelihood of a record under a hypothesis, given by the filter**: the mass of the
unnormalised filter after the record `o` from the start state of ϑ.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Θ`, `Ω`: the hypotheses ϑ and the readings
* `[Semiring K]`, `[DecidableEq Ω]`: the arithmetic and the test of a reading
* `G`, `σ`, `see`: the form, the state policy of all movers and the sensor that writes the record
* `start`: the start state of each hypothesis
* `θ`: the hypothesis
* `o`: the record, a list of readings

The result is a scalar, the probability that the first `|o|` moves show `o`. -/
def filterLik [Semiring K] [DecidableEq Ω] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (see : Sensor S X Ω) (start : Θ → X) (θ : Θ) (o : List Ω) : K :=
  (fwd G σ see (FinDist.pure (start θ)) o).mass

/-- the mean of a constant is the mass times the constant.

* `K`, `[Semiring K]`, `V`, `[AddCommMonoid V]`, `[Module K V]`: values with weights in `K`
* `α`, `d`: the points and the weighted list
* `v`: the constant

The result is `(d.expect fun _ => v) = d.mass • v`. -/
theorem FD.expect_const_smul [Semiring K] {α V : Type} [AddCommMonoid V] [Module K V]
    (d : FinDist K α) (v : V) : (d.expect fun _ => v) = d.mass • v := by
  have h := FD.map_expect (LinearMap.toSpanSingleton K V v) d fun _ => (1 : K)
  simpa only [LinearMap.toSpanSingleton_apply, one_smul, ← FinDist.mass_eq_expect] using h.symm

section Filter

variable [DecidableEq Ω] {G : EventGameForm S X K D} {σ : StatePolicy S X K} {see : Sensor S X Ω}
  {hyp : X → Θ} {start : Θ → X}

/-- the filter keeps the hypothesis: from states with the hypothesis ϑ it charges only such states.

* `x`: a state
* `S`, `X`, `K`, `D`, `Θ`, `Ω`, `[Semiring K]`, `[DecidableEq Ω]`, `G`, `σ`, `see`: as for
  `filterLik`
* `hσ`: σ charges menu actions only
* `hyp`, `hh`: the hypothesis held in each state (implicit); no move changes it
* `θ`: the hypothesis (implicit)
* `o`: the record
* `b`, `hb`: the start belief; it charges states with the hypothesis `θ` only

The result is the same property of the filter after `o`. -/
theorem fwd_charges_hyp [Semiring K] (hσ : σ.OnMenu G) (hh : HypFixed G hyp) {θ : Θ} (o : List Ω)
    (b : FinDist K X) (hb : ∀ x, b.Charges x → hyp x = θ) :
    ∀ x, (fwd G σ see b o).Charges x → hyp x = θ := by
  induction o generalizing b with
  | nil => exact hb
  | cons ω o ih =>
    refine ih _ fun x hx => ?_
    obtain ⟨m, hm, hmv, -, rfl⟩ := bayesStep_charges G σ see hσ hx
    rw [(hh m hmv).1, hb _ hm]

/-- the unnormalised filter, read on ϑ, gives each hypothesis its prior weight times the likelihood
of the record.

* `S`, `X`, `K`, `D`, `Θ`, `Ω`, `[Semiring K]`, `[DecidableEq Ω]`, `G`, `σ`, `see`, `hσ`, `hyp`,
  `hh`: as for `fwd_charges_hyp`
* `start`, `hs`: the start state of each hypothesis (implicit); it has this hypothesis
* `p`: the prior on the hypotheses
* `o`: the record

The result is the equation of the two measures on the hypotheses. -/
theorem fwd_map_hyp [Semiring K] (hσ : σ.OnMenu G) (hh : HypFixed G hyp)
    (hs : ∀ θ, hyp (start θ) = θ) (p : FinDist K Θ) (o : List Ω) :
    ((fwd G σ see (p.map start) o).map hyp).toFinsupp
      = (jointGiven p (filterLik G σ see start) o).toFinsupp := by
  rw [jointGiven, FinDist.toFinsupp_map, fwd_toFinsupp_eq_expect, FinDist.expect_map]
  refine (FD.map_expect (Finsupp.lmapDomain K K hyp) p _).trans ?_
  rw [FinDist.toFinsupp, FinDist.expect_reweight]
  refine congrArg p.expect (funext fun θ => ?_)
  refine (FinDist.toFinsupp_map hyp _).symm.trans ?_
  rw [FinDist.toFinsupp, FinDist.expect_map, filterLik, ← FD.expect_const_smul]
  refine FinDist.expect_congr _ _ _ fun x hx hx0 => ?_
  rw [fwd_charges_hyp hσ hh o _ (fun y hy => ?_) x.1 ⟨x.2, hx, hx0⟩]
  rw [hy.of_pure, hs]

/-- the probability of the record under the filter is that under prior and likelihood.

* all arguments: as for `fwd_map_hyp`

* `X`, `K`, `D`, `Θ`, `Ω`: the states, the scalars, the laws of waiting times of the form, the
  hypotheses, what can be observed (implicit)
* `[DecidableEq Ω]`, `[Semiring K]`: equality in `Ω` can be decided; `K` is a semiring
* `S`: the signature: who moves at an event, and with which actions (implicit)
* `G`: the game form (implicit)
* `σ`: the policy (implicit)
* `see`: an element of `Mind.Sensor S X Ω`
* `hyp`: an element of `X → Θ`
* `start`: the start state of each hypothesis (implicit)
* `hσ`: σ charges menu actions only
* `p`: a law on the hypotheses
* `o`: the record
* `hh`, `hs`: `Mind.HypFixed G hyp`; `∀ (θ : Θ), hyp (start θ) = θ`

The result is the equation of the two masses. -/
theorem fwd_mass_start [Semiring K] (hσ : σ.OnMenu G) (hh : HypFixed G hyp)
    (hs : ∀ θ, hyp (start θ) = θ) (p : FinDist K Θ) (o : List Ω) :
    (fwd G σ see (p.map start) o).mass = (jointGiven p (filterLik G σ see start) o).mass := by
  have h := congrArg Meas.mass (fwd_map_hyp (see := see) hσ hh hs p o)
  rwa [FinDist.mass_toFinsupp, FinDist.mass_toFinsupp, FD.mass_map] at h

/-- **the belief of the filter after a record, read on ϑ, is the posterior of ϑ given the record**,
with the filter's own likelihood.

* `S`, `X`, `K`, `D`, `Θ`, `Ω`, `[DecidableEq Ω]`, `G`, `σ`, `see`, `hσ`, `hyp`, `hh`, `start`,
  `hs`: as for `fwd_map_hyp`
* `[Field K]`: the division in `normalise`
* `p`: the prior of the AI player
* `o`: the record

The result is the equation of the two measures on the hypotheses. -/
theorem filter_read_hyp [Field K] (hσ : σ.OnMenu G) (hh : HypFixed G hyp)
    (hs : ∀ θ, hyp (start θ) = θ) (p : FinDist K Θ) (o : List Ω) :
    ((normalise (fwd G σ see (p.map start) o)).map hyp).toFinsupp
      = (postGiven p (filterLik G σ see start) o).toFinsupp := by
  rw [FinDist.toFinsupp_map, normalise_toFinsupp, postGiven, normalise_toFinsupp,
    ← fwd_mass_start hσ hh hs, ← fwd_map_hyp hσ hh hs, FinDist.toFinsupp_map]
  exact Finsupp.mapDomain_smul _ _

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] {p q : FinDist K Θ}

/-- **agreement of two AI players, a statement about the filter (first reading)**: after every
record that has positive probability under *both* priors the two filters hold the same belief about
ϑ, iff the priors are proportional, without division, on each set of hypotheses that some record
leaves possible.

* `S`, `X`, `K`, `D`, `Θ`, `Ω`, `[DecidableEq Ω]`: as for `filterLik`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: an ordered field, and
  laws of waiting times that can be well formed
* `G`, `σ`, `hG`, `hσ`: the form and the state policy that both AI players use (implicit); the form
  is well formed and σ is a policy at its draws
* `see`: the sensor of the shared record (implicit); for two AI players with the sensors `see₁` and
  `see₂` that share everything it is `bothSee see₁ see₂`
* `hyp`, `hh`, `start`, `hs`: the hypothesis of each state, which no move changes, and the start
  state of each hypothesis
* `p`, `q`, `hp`, `hq`: the two priors (implicit); they are non-negative

The result is the equivalence. -/
theorem filter_agree_iff_propOn (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (hh : HypFixed G hyp)
    (hs : ∀ θ, hyp (start θ) = θ) (hp : p.NonNeg) (hq : q.NonNeg) :
    (∀ o, (fwd G σ see (p.map start) o).mass ≠ 0 → (fwd G σ see (q.map start) o).mass ≠ 0 →
      ((normalise (fwd G σ see (p.map start) o)).map hyp).toFinsupp
        = ((normalise (fwd G σ see (q.map start) o)).map hyp).toFinsupp)
    ↔ ∀ o, PropOn p.toFinsupp q.toFinsupp (leftBy (filterLik G σ see start) o) := by
  simp only [filter_read_hyp hσ.onMenu hh hs, fwd_mass_start hσ.onMenu hh hs]
  exact agree_iff_propOn hp hq fun _ o => FD.mass_nonneg
    (fwd_nonNeg G σ see (moveLaw_nonNeg G σ hG hσ) (FinDist.isProb_pure _).1 o)

/-- **agreement of two AI players, a statement about the filter (second reading)**: after every
record that has positive probability under *at least one* of the priors the two filters hold the
same belief about ϑ, iff the priors are proportional with a non-zero factor on each set of
hypotheses that some record leaves possible.

* all arguments: as for `filter_agree_iff_propOn`

* `X`, `K`, `D`, `Θ`, `Ω`: the states, the scalars, the laws of waiting times of the form, the
  hypotheses, what can be observed (implicit)
* `[DecidableEq Ω]`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`:
  equality in `Ω` can be decided; `K` is a field; `K` is linearly ordered; sums and products in `K`
  respect the order strictly; the laws of waits of `D`
* `S`: the signature: who moves at an event, and with which actions (implicit)
* `G`: the game form (implicit)
* `σ`: the policy (implicit)
* `see`: an element of `Mind.Sensor S X Ω`
* `hyp`: an element of `X → Θ`
* `start`: the start state of each hypothesis (implicit)
* `p`, `q`: a law on the hypotheses (implicit)
* `hG`, `hσ`, `hh`, `hs`: `G.WF`; `σ.IsPolicyAtDraws G`; `Mind.HypFixed G hyp`; `∀ (θ : Θ), hyp
  (start θ) = θ`
* `hp`, `hq`: `p.NonNeg`; `q.NonNeg`

The result is the equivalence. -/
theorem filter_agree_iff_scaledOn (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (hh : HypFixed G hyp)
    (hs : ∀ θ, hyp (start θ) = θ) (hp : p.NonNeg) (hq : q.NonNeg) :
    (∀ o, (fwd G σ see (p.map start) o).mass ≠ 0 ∨ (fwd G σ see (q.map start) o).mass ≠ 0 →
      ((normalise (fwd G σ see (p.map start) o)).map hyp).toFinsupp
        = ((normalise (fwd G σ see (q.map start) o)).map hyp).toFinsupp)
    ↔ ∀ o, ScaledOn p.toFinsupp q.toFinsupp (leftBy (filterLik G σ see start) o) := by
  simp only [filter_read_hyp hσ.onMenu hh hs, fwd_mass_start hσ.onMenu hh hs]
  exact agree_iff_scaledOn hp hq fun _ o => FD.mass_nonneg
    (fwd_nonNeg G σ see (moveLaw_nonNeg G σ hG hσ) (FinDist.isProb_pure _).1 o)

end Filter

/-! ### Sharing as an event: the sensors of the receiver -/

/-- **the joint record**: the sensor that shows both readings of every move.  Its view of a history
is the list of the pairs of the two players' readings.

* `S`, `X`, `Ω₁`, `Ω₂`: the signature, the states and the readings of the two AI players
* `see₁`, `see₂`: their sensors

The result is a sensor with readings in `Ω₁ × Ω₂`. -/
def bothSee (see₁ : Sensor S X Ω₁) (see₂ : Sensor S X Ω₂) : Sensor S X (Ω₁ × Ω₂) :=
  fun e y a x' => (see₁ e y a x', see₂ e y a x')

/-- **sharing, variant (V), verifiable**: at a sharing move the receiver's sensor shows, beside its
own reading, the record that the sender holds when it shares.  The record itself is passed, so the
sender's behaviour does not matter for what is shown.

* `S`, `X`, `Ω₂`, `Mem`: the signature, the states, the receiver's own readings and the records
* `isShare`: the own readings that announce a sharing move
* `see₂`: the receiver's own sensor
* `mem₁`: the sender's record in each state

The result is a sensor; the second component is `none` at the other moves. -/
def shownBy (isShare : Ω₂ → Bool) (see₂ : Sensor S X Ω₂) (mem₁ : X → Mem) :
    Sensor S X (Ω₂ × Option Mem) :=
  fun e y a x' => (see₂ e y a x', if isShare (see₂ e y a x') then some (mem₁ y) else none)

/-- **sharing, variant (M), message**: at a sharing move the receiver's sensor shows, beside its own
reading, the action of the mover.  The alphabet of the messages is the menu at that move; which
message is sent is the sender's behaviour, and nothing here says that it is truthful.

* `S`, `X`, `Ω₂`: the signature, the states and the receiver's own readings
* `isShare`: the own readings that announce a sharing move
* `see₂`: the receiver's own sensor

The result is a sensor; the second component is `none` at the other moves. -/
def toldBy (isShare : Ω₂ → Bool) (see₂ : Sensor S X Ω₂) : Sensor S X (Ω₂ × Option S.A) :=
  fun e y a x' => (see₂ e y a x', if isShare (see₂ e y a x') then some a else none)

/-! ### Variant (V): the belief given both records -/

section Shown

variable [Semiring K] [DecidableEq Ω₂] {G : EventGameForm S X K D} {σ : StatePolicy S X K}
  {see₁ : Sensor S X Ω₁} {see₂ : Sensor S X Ω₂} {isShare : Ω₂ → Bool}

/-- **(V), one sharing move: the receiver conditions on the shown record.**

* `S`, `X`, `K`, `D`, `Ω₂`, `Mem`: the signature, the states, the scalars, the laws of waiting
  times, the receiver's own readings and the records
* `[Semiring K]`, `[DecidableEq Ω₂]`, `[DecidableEq Mem]`: the arithmetic and the tests
* `G`, `σ`, `hσ`: the form and the state policy (implicit); σ charges menu actions only
* `isShare`, `see₂`, `mem₁`: as for `shownBy` (implicit)
* `hd`: the draw of the event keeps the sender's record
* `b`: the receiver's belief before the move
* `ω`, `hω`: its own reading (implicit), which announces a sharing move
* `μ`: the record shown

The result is that the filter after `(ω, some μ)` is its step with the own reading `ω` alone, from
the belief restricted to the states in which the sender holds `μ`. -/
theorem bayesStep_shown [DecidableEq Mem] {mem₁ : X → Mem} (hσ : σ.OnMenu G)
    (hd : ∀ m, G.IsMove m → mem₁ m.y = mem₁ m.src) (b : FinDist K X) {ω : Ω₂}
    (hω : isShare ω = true) (μ : Mem) :
    (bayesStep G σ (shownBy isShare see₂ mem₁) b (ω, some μ)).toFinsupp
      = (bayesStep G σ see₂ (b.filter fun x => decide (mem₁ x = μ)) ω).toFinsupp := by
  rw [FinDist.toFinsupp, FinDist.toFinsupp, bayesStep_expect, bayesStep_expect, FD.expect_filter]
  refine congrArg b.expect (funext fun x => ?_)
  by_cases hx : mem₁ x = μ
  · rw [ite_eq_left (decide_eq_true hx)]
    refine expect_moveLaw_congr G σ hσ x _ _ fun m hm hs => if_congr ?_ rfl rfl
    refine ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h ?_⟩
    show (if isShare (see₂.ofMove m) = true then some (mem₁ m.y) else none) = some μ
    rw [h, ite_eq_left hω, hd m hm, hs, hx]
  · rw [ite_eq_right (by simpa using hx)]
    refine expect_moveLaw_eq_zero G σ hσ x _ fun m hm hs => ite_eq_right fun h => hx ?_
    have h1 : see₂.ofMove m = ω := congrArg Prod.fst h
    have h2 : (if isShare (see₂.ofMove m) = true then some (mem₁ m.y) else none) = some μ :=
      congrArg Prod.snd h
    rw [h1, ite_eq_left hω] at h2
    rw [← hs, ← hd m hm]
    exact Option.some.inj h2

variable [DecidableEq Ω₁] {mem₁ : X → List Ω₁}

/-- one move of a history: the receiver's step, restricted to the states in which the sender holds
the record after the move, is a step of the filter with the joint record.

* `X`, `K`, `D`, `Ω₁`, `Ω₂`: the states, the scalars, the laws of waiting times of the form, what
  the first one observes, what the second one observes (implicit)
* `[Semiring K]`, `[DecidableEq Ω₂]`, `[DecidableEq Ω₁]`: `K` is a semiring; equality in `Ω₂` can be
  decided; equality in `Ω₁` can be decided
* `S`: the signature: who moves at an event, and with which actions (implicit)
* `G`: the game form (implicit)
* `σ`: the policy (implicit)
* `see₂`: the receiver's own sensor (implicit)
* `isShare`: the own readings that announce a sharing move (implicit)
* `hσ`: σ charges menu actions only
* `S`, `X`, `K`, `D`, `Ω₁`, `Ω₂` and their instances, `G`, `σ`, `hσ`, `isShare`, `see₂`: as for
  `bayesStep_shown`
* `see₁`, `mem₁`, `hm`: the sender's sensor and its record (implicit); every move appends the
  sender's reading to the record, as in the form with a mind (`withMind_memoryOf`)
* `b`: the receiver's belief before the move
* `m₀`, `h₀`: the move (implicit), a move of `G`

The result is the equation of the two measures. -/
theorem bayesStep_shown_filter (hσ : σ.OnMenu G)
    (hm : MemoryOf G see₁ mem₁ fun μ ω => μ ++ [ω]) (b : FinDist K X) {m₀ : Move S X}
    (h₀ : G.IsMove m₀) :
    ((bayesStep G σ (shownBy isShare see₂ mem₁) b ((shownBy isShare see₂ mem₁).ofMove m₀)).filter
        fun x => decide (mem₁ x = mem₁ m₀.dst)).toFinsupp
      = (bayesStep G σ (bothSee see₁ see₂) (b.filter fun x => decide (mem₁ x = mem₁ m₀.src))
          ((bothSee see₁ see₂).ofMove m₀)).toFinsupp := by
  rw [FinDist.toFinsupp, FinDist.toFinsupp, FD.expect_filter, bayesStep_expect, bayesStep_expect,
    FD.expect_filter]
  refine congrArg b.expect (funext fun x => ?_)
  have hiff : ∀ m, G.IsMove m → m.src = x →
      (mem₁ m.dst = mem₁ m₀.dst ↔ mem₁ x = mem₁ m₀.src ∧ see₁.ofMove m = see₁.ofMove m₀) :=
    fun m hmv hs => by
      rw [(hm m hmv).2, (hm m₀ h₀).2, (hm m hmv).1, (hm m₀ h₀).1, hs]
      refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
      obtain ⟨h1, h2⟩ := List.append_inj' h rfl
      exact ⟨h1, List.singleton_inj.1 h2⟩
  by_cases hx : mem₁ x = mem₁ m₀.src
  · rw [ite_eq_left (decide_eq_true hx)]
    refine expect_moveLaw_congr G σ hσ x _ _ fun m hmv hs => ?_
    rw [← ite_and]
    refine if_congr ?_ rfl rfl
    rw [decide_eq_true_eq, hiff m hmv hs]
    have hy : mem₁ m.y = mem₁ m₀.y := by rw [(hm m hmv).1, hs, hx, (hm m₀ h₀).1]
    refine ⟨fun h => Prod.ext h.2.2 (congrArg Prod.fst h.1), fun h => ?_⟩
    have h2 : see₂.ofMove m = see₂.ofMove m₀ := congrArg Prod.snd h
    refine ⟨Prod.ext h2 ?_, hx, congrArg Prod.fst h⟩
    show (if isShare (see₂.ofMove m) = true then some (mem₁ m.y) else none)
      = if isShare (see₂.ofMove m₀) = true then some (mem₁ m₀.y) else none
    rw [h2, hy]
  · rw [ite_eq_right (by simpa using hx)]
    refine expect_moveLaw_eq_zero G σ hσ x _ fun m hmv hs => ?_
    rw [← ite_and]
    exact ite_eq_right fun h => hx ((hiff m hmv hs).1 (of_decide_eq_true h.2)).1

/-- a whole history: whatever has been shown on the way, the receiver's belief, restricted to the
states in which the sender holds the record of this history, is the filter with the joint record.

* `X`, `K`, `D`, `Ω₁`, `Ω₂`: the states, the scalars, the laws of waiting times of the form, what
  the first one observes, what the second one observes (implicit)
* `[Semiring K]`, `[DecidableEq Ω₂]`, `[DecidableEq Ω₁]`: `K` is a semiring; equality in `Ω₂` can be
  decided; equality in `Ω₁` can be decided
* `S`: the signature: who moves at an event, and with which actions (implicit)
* `G`: the game form (implicit)
* `σ`: the policy (implicit)
* `see₁`: what is observed (implicit)
* `see₂`: the receiver's own sensor (implicit)
* `isShare`: the own readings that announce a sharing move (implicit)
* `mem₁`: the memory at each state (implicit)
* `hσ`: σ charges menu actions only
* `hm`: `Mind.MemoryOf G see₁ mem₁ fun μ ω ↦ μ ++ [ω]`
* `S`, `X`, `K`, `D`, `Ω₁`, `Ω₂` and their instances, `G`, `σ`, `hσ`, `isShare`, `see₁`, `see₂`,
  `mem₁`, `hm`: as for `bayesStep_shown_filter`
* `h`: the list of moves
* `x₀`, `b`: the state where the history starts and the start belief; the history `h` from `x₀` is
  a history of `G`

The result is the equation of the two measures, from `b` restricted to the states with the
sender's record at `x₀`. -/
theorem fwd_shown_filter (hσ : σ.OnMenu G) (hm : MemoryOf G see₁ mem₁ fun μ ω => μ ++ [ω])
    (h : List (Move S X)) : ∀ (x₀ : X) (b : FinDist K X), G.IsHistory x₀ h →
    ((fwd G σ (shownBy isShare see₂ mem₁) b (view (shownBy isShare see₂ mem₁) h)).filter
        fun x => decide (mem₁ x = mem₁ (endState x₀ h))).toFinsupp
      = (fwd G σ (bothSee see₁ see₂) (b.filter fun x => decide (mem₁ x = mem₁ x₀))
          (view (bothSee see₁ see₂) h)).toFinsupp := by
  induction h with
  | nil => intro x₀ b _; rfl
  | cons m h ih =>
    rintro x₀ b ⟨rfl, hmv, hh⟩
    rw [endState_cons]
    refine (ih m.dst (bayesStep G σ _ b (Sensor.ofMove _ m)) hh).trans ?_
    exact fwd_congr G σ _ (bayesStep_shown_filter hσ hm b hmv) _

/-- **(V), the belief after sharing is the belief given both records**: after a history that ends
with a sharing move `m`, the receiver's filter equals the filter with the joint record of both
players up to `m`, updated by the receiver's own reading of `m`.  Earlier sharing moves are allowed.

* `X`, `K`, `D`, `Ω₁`, `Ω₂`: the states, the scalars, the laws of waiting times of the form, what
  the first one observes, what the second one observes (implicit)
* `[Semiring K]`, `[DecidableEq Ω₂]`, `[DecidableEq Ω₁]`: `K` is a semiring; equality in `Ω₂` can be
  decided; equality in `Ω₁` can be decided
* `S`: the signature: who moves at an event, and with which actions (implicit)
* `G`: the game form (implicit)
* `σ`: the policy (implicit)
* `see₁`: what is observed (implicit)
* `see₂`: the receiver's own sensor (implicit)
* `isShare`: the own readings that announce a sharing move (implicit)
* `mem₁`: the memory at each state (implicit)
* `hσ`: σ charges menu actions only
* `hm`: `Mind.MemoryOf G see₁ mem₁ fun μ ω ↦ μ ++ [ω]`
* `S`, `X`, `K`, `D`, `Ω₁`, `Ω₂` and their instances, `G`, `σ`, `hσ`, `isShare`, `see₁`, `see₂`,
  `mem₁`, `hm`: as for `bayesStep_shown_filter`
* `x₀`, `b₀`, `h₀`: the start state of the history and the start belief (implicit); in every state
  that `b₀` charges the sender holds the same record as in `x₀` (for instance the empty one)
* `h`, `hh`: the moves before the sharing move (implicit), a history from `x₀`
* `m`, `hmv`, `hs`, `hsh`: the sharing move (implicit): a move of `G` from the end of `h` whose own
  reading announces sharing

The result is the equation of the two measures; the normalised beliefs are then equal too. -/
theorem fwd_shown (hσ : σ.OnMenu G) (hm : MemoryOf G see₁ mem₁ fun μ ω => μ ++ [ω]) {x₀ : X}
    {b₀ : FinDist K X} (h₀ : ∀ x, b₀.Charges x → mem₁ x = mem₁ x₀) {h : List (Move S X)}
    (hh : G.IsHistory x₀ h) {m : Move S X} (hmv : G.IsMove m) (hs : m.src = endState x₀ h)
    (hsh : isShare (see₂.ofMove m) = true) :
    (fwd G σ (shownBy isShare see₂ mem₁) b₀
        (view (shownBy isShare see₂ mem₁) (h ++ [m]))).toFinsupp
      = (bayesStep G σ see₂ (fwd G σ (bothSee see₁ see₂) b₀ (view (bothSee see₁ see₂) h))
          (see₂.ofMove m)).toFinsupp := by
  have hr : (shownBy isShare see₂ mem₁).ofMove m = (see₂.ofMove m, some (mem₁ m.y)) :=
    Prod.ext rfl (ite_eq_left hsh)
  rw [view, List.map_append, fwd_append, List.map_singleton, hr]
  refine (bayesStep_shown hσ (fun m hm' => (hm m hm').1) _ hsh _).trans
    (bayesStep_congr G σ see₂ ?_ _)
  rw [(hm m hmv).1, hs]
  refine (fwd_shown_filter hσ hm h x₀ b₀ hh).trans (fwd_congr G σ _ ?_ _)
  rw [FinDist.toFinsupp, FD.expect_filter]
  exact FinDist.expect_congr _ _ _ fun p hp h0 =>
    ite_eq_left (decide_eq_true (h₀ p.1 ⟨p.2, hp, h0⟩))

end Shown

/-! ### Variant (M): the belief given the message under the receiver's model of the sender -/

/-- **the receiver's model of the sender**: under the state policy τ of the receiver's model every
sharing move is a move of `s`, who sends by the law `talk μ` when it holds the record `μ`.  It is a
statement about the receiver's model, not about what the sender does.

* `S`, `X`, `K`, `D`, `Ω₂`, `Mem`, `[Zero K]`: as for `shownBy`, with the scalars and the 0
* `G`, `τ`: the form and the state policy under which the receiver filters
* `isShare`, `see₂`: as for `toldBy`
* `s`, `mem₁`: the sender and its record in each state
* `talk`: the law of the message for each record

The result is a proposition. -/
def TalksBy [Zero K] (G : EventGameForm S X K D) (τ : StatePolicy S X K) (isShare : Ω₂ → Bool)
    (see₂ : Sensor S X Ω₂) (s : S.M) (mem₁ : X → Mem) (talk : Mem → FinDist K S.A) : Prop :=
  ∀ x e y, (G.pre x).Charges (e, y) → (∃ a x', isShare (see₂ e y a x') = true) →
    S.owner e = s ∧ τ e y = talk (mem₁ x)

/-- **the message changes nothing but what is told**: at a draw at which sharing can happen, neither
the law of the landing nor the receiver's own reading depends on the action.

* `S`, `X`, `K`, `D`, `Ω₂`, `[Zero K]`, `G`, `isShare`, `see₂`: as for `TalksBy`

The result is a proposition. -/
def MessageOnly [Zero K] (G : EventGameForm S X K D) (isShare : Ω₂ → Bool)
    (see₂ : Sensor S X Ω₂) : Prop :=
  ∀ x e y, (G.pre x).Charges (e, y) → (∃ a x', isShare (see₂ e y a x') = true) → ∀ a a',
    G.land e y a = G.land e y a' ∧ see₂ e y a = see₂ e y a'

section Told

variable [DecidableEq Ω₂] {G : EventGameForm S X K D} {τ : StatePolicy S X K}
  {isShare : Ω₂ → Bool} {see₂ : Sensor S X Ω₂} {s : S.M} {mem₁ : X → Mem}
  {talk : Mem → FinDist K S.A}

/-- **(M), the belief after a message is the belief given the own record and the message, under the
receiver's model of the sender**: the belief before the message is multiplied by the probability
`talk (mem₁ x) a` of the message in each state; then the move is filtered as if `a` had been sent
for sure.  With (V) the factor is 1 or 0 instead (`bayesStep_shown`).

* `S`, `X`, `K`, `D`, `Ω₂`, `Mem`: as for `TalksBy`
* `[CommSemiring K]`, `[DecidableEq Ω₂]`: the arithmetic and the test of the own reading
* `G`, `τ`, `isShare`, `see₂`, `s`, `mem₁`, `talk`, `ht`: the receiver's model (implicit), in which
  `s` sends by `talk`
* `b`: the receiver's belief before the move, after any record
* `ω`, `hω`: its own reading (implicit), which announces a sharing move
* `a`: the message

The result is the equation of the two measures. -/
theorem bayesStep_told [CommSemiring K] (ht : TalksBy G τ isShare see₂ s mem₁ talk)
    (b : FinDist K X) {ω : Ω₂} (hω : isShare ω = true) (a : S.A) :
    (bayesStep G τ (toldBy isShare see₂) b (ω, some a)).toFinsupp
      = (bayesStep G (τ.update s fun _ _ => FinDist.pure a) see₂
          (b.reweight fun x => (talk (mem₁ x)).weight a) ω).toFinsupp := by
  rw [FinDist.toFinsupp, FinDist.toFinsupp, bayesStep_expect, bayesStep_expect,
    FinDist.expect_reweight]
  refine congrArg b.expect (funext fun x => ?_)
  rw [expect_moveLaw_eq, expect_moveLaw_eq, ← FD.expect_smul_fun]
  refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
  have hn : ∀ a' x', (toldBy isShare see₂).ofMove ⟨x, p.1.1, p.1.2, a', x'⟩ = (ω, some a) ↔
      see₂ p.1.1 p.1.2 a' x' = ω ∧ a' = a := fun a' x' => by
    refine ⟨fun h => ?_, fun h => Prod.ext h.1 ?_⟩
    · have h1 : see₂ p.1.1 p.1.2 a' x' = ω := congrArg Prod.fst h
      have h2 : (if isShare (see₂ p.1.1 p.1.2 a' x') = true then some a' else none) = some a :=
        congrArg Prod.snd h
      rw [h1, ite_eq_left hω] at h2
      exact ⟨h1, Option.some.inj h2⟩
    · show (if isShare (see₂ p.1.1 p.1.2 a' x') = true then some a' else none) = some a
      rw [h.1, ite_eq_left hω, h.2]
  simp only [hn]
  by_cases hex : ∃ a x', isShare (see₂ p.1.1 p.1.2 a x') = true
  · obtain ⟨ho, hτ⟩ := ht x p.1.1 p.1.2 ⟨p.2, hp, hp0⟩ hex
    have hu : (τ.update s fun _ _ => FinDist.pure a) p.1.1 p.1.2 = FinDist.pure a := by
      simp [StatePolicy.update, ho]
    rw [hu, FinDist.expect_pure, hτ, FD.expect_eq_weight_smul _ a _ fun a' ha' => ?_]
    · simp only [and_true]
      rfl
    · exact FD.expect_eq_zero _ _ fun x' _ => ite_eq_right fun h => ha' h.2
  · have h0 : ∀ a' x', see₂.ofMove ⟨x, p.1.1, p.1.2, a', x'⟩ ≠ ω :=
      fun a' x' h => hex ⟨a', x', (congrArg isShare h).trans hω⟩
    rw [FD.expect_eq_zero _ _ fun a' _ => FD.expect_eq_zero _ _ fun x' _ =>
        ite_eq_right fun h => h0 _ _ h.1,
      FD.expect_eq_zero _ _ fun a' _ => FD.expect_eq_zero _ _ fun x' _ => ite_eq_right (h0 a' x'),
      smul_zero]

/-- **(M) equals (V) when the receiver's model says that the message determines the record.**

* `S`, `X`, `K`, `D`, `Ω₂`, `Mem`, `[DecidableEq Ω₂]`, `G`, `τ`, `isShare`, `see₂`, `s`, `mem₁`,
  `talk`, `ht`, `ω`, `hω`: as for `bayesStep_told`
* `[Field K]`, `[DecidableEq Mem]`: the division in `normalise` and the test of a record
* `hσ`: τ charges menu actions only
* `hd`: the draw of the event keeps the sender's record
* `hsil`: the message changes nothing but what is told
* `b`: the receiver's belief before the move (implicit)
* `a`, `μ`: the message and the record (implicit)
* `hdet`: in the states that `b` charges, only a sender with the record `μ` can send `a`
* `hμ`, `h1`: it sends `a` with non-zero probability, by a law of mass 1

The result is that the normalised belief after the message `a` is that after the record `μ` is
shown.  Whether the sender does hold `μ` is not claimed: that depends on the model being right. -/
theorem told_eq_shown [Field K] [DecidableEq Mem] (hσ : τ.OnMenu G)
    (hd : ∀ m, G.IsMove m → mem₁ m.y = mem₁ m.src) (ht : TalksBy G τ isShare see₂ s mem₁ talk)
    (hsil : MessageOnly G isShare see₂) {b : FinDist K X} {ω : Ω₂} (hω : isShare ω = true)
    {a : S.A} {μ : Mem} (hdet : ∀ x, b.Charges x → (talk (mem₁ x)).weight a ≠ 0 → mem₁ x = μ)
    (hμ : (talk μ).weight a ≠ 0) (h1 : (talk μ).mass = 1) :
    (normalise (bayesStep G τ (toldBy isShare see₂) b (ω, some a))).toFinsupp
      = (normalise (bayesStep G τ (shownBy isShare see₂ mem₁) b (ω, some μ))).toFinsupp := by
  have hb : (b.reweight fun x => (talk (mem₁ x)).weight a).toFinsupp
      = (talk μ).weight a • (b.filter fun x => decide (mem₁ x = μ)).toFinsupp := by
    rw [FinDist.toFinsupp, FinDist.toFinsupp, FinDist.expect_reweight, FD.expect_filter,
      ← FD.expect_smul_fun]
    refine FinDist.expect_congr _ _ _ fun x hx hx0 => ?_
    by_cases hxμ : mem₁ x.1 = μ
    · rw [ite_eq_left (decide_eq_true hxμ), hxμ]
    · rw [ite_eq_right (by simpa using hxμ), smul_zero,
        not_not.1 fun h => hxμ (hdet x.1 ⟨x.2, hx, hx0⟩ h), zero_smul]
  have hs : (bayesStep G (τ.update s fun _ _ => FinDist.pure a) see₂
        (b.filter fun x => decide (mem₁ x = μ)) ω).toFinsupp
      = (bayesStep G τ see₂ (b.filter fun x => decide (mem₁ x = μ)) ω).toFinsupp := by
    rw [FinDist.toFinsupp, FinDist.toFinsupp, bayesStep_expect, bayesStep_expect,
      FD.expect_filter, FD.expect_filter]
    refine congrArg b.expect (funext fun x => ?_)
    by_cases hxμ : mem₁ x = μ
    swap
    · rw [ite_eq_right (by simpa using hxμ), ite_eq_right (by simpa using hxμ)]
    rw [ite_eq_left (decide_eq_true hxμ), ite_eq_left (decide_eq_true hxμ), expect_moveLaw_eq,
      expect_moveLaw_eq]
    refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
    by_cases hex : ∃ a x', isShare (see₂ p.1.1 p.1.2 a x') = true
    · obtain ⟨ho, hτ⟩ := ht x p.1.1 p.1.2 ⟨p.2, hp, hp0⟩ hex
      have hu : (τ.update s fun _ _ => FinDist.pure a) p.1.1 p.1.2 = FinDist.pure a := by
        simp [StatePolicy.update, ho]
      have hg : ∀ a', ((G.land p.1.1 p.1.2 a').expect fun x' =>
          if see₂.ofMove ⟨x, p.1.1, p.1.2, a', x'⟩ = ω then Finsupp.single x' (1 : K) else 0)
          = (G.land p.1.1 p.1.2 a).expect fun x' =>
          if see₂.ofMove ⟨x, p.1.1, p.1.2, a, x'⟩ = ω then Finsupp.single x' (1 : K) else 0 :=
        fun a' => by
          have hq := hsil x _ _ ⟨p.2, hp, hp0⟩ hex a' a
          rw [hq.1]
          refine congrArg _ (funext fun x' => if_congr ?_ rfl rfl)
          show see₂ p.1.1 p.1.2 a' x' = ω ↔ _
          rw [hq.2]
          rfl
      rw [hu, FinDist.expect_pure, hτ, hxμ, funext hg, FD.expect_const_smul, h1, one_smul]
    · have h0 : ∀ a' x', see₂.ofMove ⟨x, p.1.1, p.1.2, a', x'⟩ ≠ ω :=
        fun a' x' h => hex ⟨a', x', (congrArg isShare h).trans hω⟩
      have hz : ∀ d : FinDist K S.A, (d.expect fun a' => (G.land p.1.1 p.1.2 a').expect fun x' =>
          if see₂.ofMove ⟨x, p.1.1, p.1.2, a', x'⟩ = ω then Finsupp.single x' (1 : K) else 0) = 0 :=
        fun d => FD.expect_eq_zero _ _ fun a' _ => FD.expect_eq_zero _ _ fun x' _ =>
          ite_eq_right (h0 a' x')
      rw [hz, hz]
  have h : (bayesStep G τ (toldBy isShare see₂) b (ω, some a)).toFinsupp = (talk μ).weight a •
      (bayesStep G τ (shownBy isShare see₂ mem₁) b (ω, some μ)).toFinsupp := by
    rw [bayesStep_told ht b hω a, bayesStep_smul G _ see₂ hb ω, hs, ← bayesStep_shown hσ hd b hω μ]
  have hm := congrArg Meas.mass h
  rw [FinDist.mass_toFinsupp, mass_smul, FinDist.mass_toFinsupp] at hm
  rw [normalise_toFinsupp, normalise_toFinsupp, h, hm, smul_smul, mul_inv, mul_comm _⁻¹,
    mul_assoc, inv_mul_cancel₀ hμ, mul_one]

end Told

end Mind
end SafeAgents

import Trial.Mind.Belief
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Trial: active inference for any updating rule (plan task 2.7)

The specification is `notes/active-inference.md`, Sections 1.1 and 1.3.  Nothing here changes
the core or another trial file.  `r` is the agent whose expected free energy (EFE) is computed,
`G` its own model, `σ` the model's full state policy (the others' believed behaviour and `r`'s
self-model), `see` its sensor and `U` its updating rule, a parameter (ruling 54).  `r`'s memory
is its belief, a weighted list of the states before a draw.  The decision rules and the two EFE
quantities are candidates (ruling 46); by ruling 88 the rule of an AI player is soft, and the
argmin of the EFE is a reference only.

* **The observation model.**  `ownObs` (the law of the reading of `r`'s own move given its
  pre-event state and action), `decBelief` (the belief at a decision), `predLand`, `predObs`;
  `ownObs_isProb`, `decBelief_isPosteriorOf`, `predObs_isProb`.
* **The cost.**  `riskWith`, `entWith`, `efeCostAt`, `efeCost` (generic in a logarithm `lg`),
  `efeCostReal`; `efeCost_split`; the computing forms `riskList`, `entList`, `efeCostList`.
* **The own action as input.**  `UpdateRule.ownInput`, `ownInput_bayes`, `ownInput_bayes_update`.
* **The sophisticated recursion.**  `sophV`, `sophQ`, `sophFixed` for any rule; `soph_update`,
  `sophQ_update`, `soph_update_bayes`; the candidate axiom `BelievesSuccessors` with
  `bayes_believesSuccessors`, `predictOnly_believesSuccessors`,
  `partialBayes_believesSuccessors`; `sophV_fuel`, `sophQ_fuel_le`, `sophPol_consistent`.
* **Decision rules.**  `softWith`, `softWith_isPolicy`, `efeSoftmax`; the reference `efeArgmin`.
* **The rule as a policy.**  `sophPol`, `sophPolicy`, `sophPolicy_readsMind`,
  `sophPolicy_isPolicyAtDraws`.
* **The classical EFE.**  `linList` with `linList_eq`; `ownDraw`, `ownDrawList`,
  `ownDrawList_toFinsupp`, `ownDrawLaw`, `obsAt`, `classicalEFE`.
* **The linear form of a fixed procedure.**  `efeMoveCost`, `fixedValue`,
  `fixedValue_eq_linList`.  That it equals `sophFixed` for every rule is false
  (`not_sophFixedEqLinear`, `InferenceCounter.lean`); repairs in `InferenceFixed.lean` and
  `InferenceBayes.lean`.
* **The occupation measure through linear metrics.**  `linearCombination_occ`, `map_fibre_apply`,
  `mass_map_fibre`, `linList_congr`, `linList_zero`.
* **Examples by the kernel.**  `Forgetful.resetAt_not_believesSuccessors`; the two doors
  (`TwoDoors`), with `TwoDoors.noUpdate_not_believesSuccessors` and
  `TwoDoors.fixed_noUpdate_occ` (without `BelievesSuccessors` the linear form fails).
-/

namespace SafeAgents
namespace Mind

open EventGameForm

variable {S : GameSig} {X K D Ω : Type}

/-! ### The observation model -/

/-- **the law of the reading of `r`'s own move** Ω(·∣y, a): the image of the landing law under
the sensor (plan Section 5.11: derived from the landing kernel).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Semiring K]`: sums and products of weights
* `G`: the form
* `see`: the sensor
* `e`: the event type of the move
* `y`: the pre-event state (the hidden state of the ambiguity term)
* `a`: the action

The result is `(G.land e y a).map (see e y a)`, a weighted list of readings. -/
def ownObs [Semiring K] (G : EventGameForm S X K D) (see : Sensor S X Ω) (e : S.E) (y : X)
    (a : S.A) : FinDist K Ω :=
  (G.land e y a).map (see e y a)

/-- the law of the reading is a probability at a charged draw and an action of the menu.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Semiring K]`, `[PartialOrder K]`: ordered weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `G`: the form
* `see`: the sensor
* `hG`: `G` is well formed
* `x`: the state before the draw
* `p`: the draw, an event type and a pre-event state
* `hp`: `G.pre x` charges `p`
* `a`: the action
* `ha`: `a` is on the menu at `p`

The result is `(ownObs G see p.1 p.2 a).IsProb`. -/
theorem ownObs_isProb [Semiring K] [PartialOrder K] [WaitWF D] (G : EventGameForm S X K D)
    (see : Sensor S X Ω) (hG : G.WF) (x : X) (p : S.E × X) (hp : (G.pre x).Charges p) (a : S.A)
    (ha : a ∈ G.menuAt p.1 p.2) : (ownObs G see p.1 p.2 a).IsProb :=
  (hG.land_prob x p hp a ha).map _

/-- **the belief at a decision**: the pending belief of the draw `(e, β)`, normalised.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Field K]`: the inverse in `normalise`
* `G`: the form
* `b`: the memory, a belief before the draw
* `e`: the event type drawn
* `β`: the information state of `r`

The result is `normalise (pendingBelief G b e β)`, a weighted list of pre-event states. -/
def decBelief [Field K] (G : EventGameForm S X K D) (b : FinDist K X) (e : S.E) (β : S.B) :
    FinDist K X :=
  normalise (pendingBelief G b e β)

/-- the pending belief of a non-negative belief is non-negative.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `G`: the form
* `hG`: `G` is well formed
* `b`: the belief
* `hb`: `b` is non-negative
* `e`: the event type
* `β`: the information state

The result is `(pendingBelief G b e β).NonNeg`. -/
theorem pendingBelief_nonNeg [Semiring K] [PartialOrder K] [IsOrderedRing K] [WaitWF D]
    (G : EventGameForm S X K D) (hG : G.WF) (b : FinDist K X) (hb : b.NonNeg) (e : S.E)
    (β : S.B) : (pendingBelief G b e β).NonNeg :=
  FD.nonNeg_map _ (FD.nonNeg_filter _ (FD.nonNeg_bind hb fun x => hG.pre_nonneg x))

/-- the belief at a decision is a posterior of the pending belief.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `G`: the form
* `hG`: `G` is well formed
* `b`: the memory
* `hb`: `b` is non-negative
* `e`: the event type
* `β`: the information state

The result is `IsPosteriorOf (decBelief G b e β).toFinsupp (pendingBelief G b e β).toFinsupp`. -/
theorem decBelief_isPosteriorOf [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    (G : EventGameForm S X K D) (hG : G.WF) (b : FinDist K X) (hb : b.NonNeg) (e : S.E)
    (β : S.B) :
    IsPosteriorOf (decBelief G b e β).toFinsupp (pendingBelief G b e β).toFinsupp :=
  normalise_isPosteriorOf (pendingBelief_nonNeg G hG b hb e β)

/-- **the predicted landing state** q(x′∣a): the belief at the decision bound with the landing
law of `a`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Field K]`: the inverse in `normalise`
* `G`: the form
* `b`: the memory
* `e`: the event type
* `β`: the information state
* `a`: the action

The result is a weighted list of landing states. -/
def predLand [Field K] (G : EventGameForm S X K D) (b : FinDist K X) (e : S.E) (β : S.B)
    (a : S.A) : FinDist K X :=
  (decBelief G b e β).bind fun y => G.land e y a

/-- **the predicted reading** q(ω∣a): the belief at the decision bound with `ownObs`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`: the inverse in `normalise`
* `G`: the form
* `see`: the sensor
* `b`: the memory
* `e`: the event type
* `β`: the information state
* `a`: the action

The result is a weighted list of readings. -/
def predObs [Field K] (G : EventGameForm S X K D) (see : Sensor S X Ω) (b : FinDist K X)
    (e : S.E) (β : S.B) (a : S.A) : FinDist K Ω :=
  (decBelief G b e β).bind fun y => ownObs G see e y a

/-- the predicted reading is a probability where the pending mass is not 0.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `G`: the form
* `see`: the sensor
* `hG`: `G` is well formed
* `b`: the memory
* `hb`: `b` is non-negative
* `e`: the event type
* `β`: the information state
* `hm`: the pending belief has a mass other than 0
* `a`: the action
* `ha`: `a` is on the menu at the label `(e, β)`

The result is `(predObs G see b e β a).IsProb`. -/
theorem predObs_isProb [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    (G : EventGameForm S X K D) (see : Sensor S X Ω) (hG : G.WF) (b : FinDist K X)
    (hb : b.NonNeg) (e : S.E) (β : S.B) (hm : (pendingBelief G b e β).mass ≠ 0) (a : S.A)
    (ha : a ∈ S.menu e β) : (predObs G see b e β a).IsProb := by
  refine FinDist.IsProb.bind ((normalise_isProb (pendingBelief_nonNeg G hG b hb e β)).2 hm) ?_
  intro q hq hq0
  have hc : (pendingBelief G b e β).Charges q.1 :=
    FinDist.charges_reweight (g := fun _ => (pendingBelief G b e β).mass⁻¹) ⟨q.2, hq, hq0⟩
  obtain ⟨p, hpc, hpq⟩ := FinDist.charges_map_iff.1 hc
  obtain ⟨w, hw, hw0⟩ := hpc
  have hf := (List.mem_filter.1 hw).2
  simp only [decide_eq_true_eq] at hf
  obtain ⟨x, -, hx⟩ := FinDist.Charges.of_bind ⟨w, (List.mem_filter.1 hw).1, hw0⟩
  have hx' : (G.pre x).Charges (e, q.1) := by
    rw [← hpq, ← hf.1]
    exact hx
  have ha' : a ∈ G.menuAt (e, q.1).1 (e, q.1).2 := by
    show a ∈ S.menu e (G.infoAt e q.1)
    rw [← hpq, ← hf.1, hf.2, hf.1]
    exact ha
  exact ownObs_isProb G see hG x (e, q.1) hx' a ha'

/-! ### The cost -/

/-- **the risk term** against preference weights `pref` with a logarithm `lg`: KL[q ‖ p̃] for
`lg = Real.log` (with `Real.log 0 = 0` a weight 0 of `pref` at a reading that `q` charges gives a
finite term: question C39).

* `K`: the scalars
* `[Ring K]`: differences of weights
* `O`: the observations
* `lg`: the logarithm, a parameter
* `pref`: the preference weights p̃
* `q`: the predicted law of the observation

The result is `q.sum fun o w => w * (lg w - lg (pref o))`. -/
noncomputable def riskWith [Ring K] {O : Type} (lg : K → K) (pref : O → K) (q : Meas K O) : K :=
  q.sum fun o w => w * (lg w - lg (pref o))

/-- **the entropy** with a logarithm `lg`.

* `K`: the scalars
* `[Ring K]`: the negation
* `O`: the observations
* `lg`: the logarithm
* `q`: the law

The result is `-(q.sum fun _ w => w * lg w)`. -/
noncomputable def entWith [Ring K] {O : Type} (lg : K → K) (q : Meas K O) : K :=
  -(q.sum fun _ w => w * lg w)

/-- **the cost at a belief on pre-event states**: the risk of the predicted reading plus the
expected entropy of Ω (the ambiguity term).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Ring K]`: differences of weights
* `G`: the form
* `see`: the sensor
* `lg`: the logarithm
* `pref`: the preference weights on the readings
* `e`: the event type
* `d`: the belief on the pre-event states
* `a`: the action

The result is a scalar. -/
noncomputable def efeCostAt [Ring K] (G : EventGameForm S X K D) (see : Sensor S X Ω)
    (lg : K → K) (pref : Ω → K) (e : S.E) (d : FinDist K X) (a : S.A) : K :=
  riskWith lg pref (d.bind fun y => ownObs G see e y a).toFinsupp +
    d.expect fun y => entWith lg (ownObs G see e y a).toFinsupp

/-- **the cost c(b, a) of an action** at the memory `b`: `efeCostAt` at the belief of the
decision.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`: the inverse in `normalise`
* `G`: the form
* `see`: the sensor
* `lg`: the logarithm
* `pref`: the preference weights
* `b`: the memory
* `e`: the event type
* `β`: the information state
* `a`: the action

The result is `efeCostAt G see lg pref e (decBelief G b e β) a`. -/
noncomputable def efeCost [Field K] (G : EventGameForm S X K D) (see : Sensor S X Ω) (lg : K → K)
    (pref : Ω → K) (b : FinDist K X) (e : S.E) (β : S.B) (a : S.A) : K :=
  efeCostAt G see lg pref e (decBelief G b e β) a

/-- the Shannon instance of the cost (decision 7: logarithms live over ℝ).

* `S`, `X`, `D`: the signature, the states and the laws of waiting times of the form
* `Ω`: the readings
* `G`: the form over ℝ
* `see`: the sensor
* `pref`: the preference weights

The result is `efeCost G see Real.log pref`. -/
noncomputable def efeCostReal (G : EventGameForm S X ℝ D) (see : Sensor S X Ω) (pref : Ω → ℝ) :
    FinDist ℝ X → S.E → S.B → S.A → ℝ :=
  efeCost G see Real.log pref

/-- **risk plus ambiguity** is the cross term minus the difference of the entropy of the reading
and the expected entropy of Ω, for every `lg` (with `lg = Real.log`: −E ln p̃ − I(S; O), plan
Section 5.11).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Ring K]`: differences of weights
* `G`: the form
* `see`: the sensor
* `lg`: the logarithm
* `pref`: the preference weights
* `e`: the event type
* `d`: the belief on the pre-event states
* `a`: the action

The result is the equation of `efeCostAt G see lg pref e d a` and that difference. -/
theorem efeCost_split [Ring K] (G : EventGameForm S X K D) (see : Sensor S X Ω) (lg : K → K)
    (pref : Ω → K) (e : S.E) (d : FinDist K X) (a : S.A) :
    efeCostAt G see lg pref e d a
      = -((d.bind fun y => ownObs G see e y a).toFinsupp.sum fun ω w => w * lg (pref ω))
        - (entWith lg (d.bind fun y => ownObs G see e y a).toFinsupp
          - d.expect fun y => entWith lg (ownObs G see e y a).toFinsupp) := by
  unfold efeCostAt riskWith entWith
  have h : ((d.bind fun y => ownObs G see e y a).toFinsupp.sum fun ω w => w * (lg w - lg (pref ω)))
      = ((d.bind fun y => ownObs G see e y a).toFinsupp.sum fun _ w => w * lg w)
        - ((d.bind fun y => ownObs G see e y a).toFinsupp.sum fun ω w => w * lg (pref ω)) := by
    simp only [mul_sub]
    exact Finsupp.sum_sub
  rw [h]
  abel

/-- the risk term on a weighted list: equal points merged before the logarithm.

* `K`: the scalars
* `[Ring K]`: differences of weights
* `O`: the observations
* `[DecidableEq K]`, `[DecidableEq O]`: merging equal points
* `lg`: the logarithm
* `pref`: the preference weights
* `d`: the weighted list

The result is a scalar. -/
def riskList [Ring K] {O : Type} [DecidableEq K] [DecidableEq O] (lg : K → K) (pref : O → K)
    (d : FinDist K O) : K :=
  (d.normal.entries.map fun p => p.2 * (lg p.2 - lg (pref p.1))).sum

/-- the entropy on a weighted list: equal points merged before the logarithm.

* `K`: the scalars
* `[Ring K]`: the negation
* `O`: the observations
* `[DecidableEq K]`, `[DecidableEq O]`: merging equal points
* `lg`: the logarithm
* `d`: the weighted list

The result is a scalar. -/
def entList [Ring K] {O : Type} [DecidableEq K] [DecidableEq O] (lg : K → K) (d : FinDist K O) :
    K :=
  -(d.normal.entries.map fun p => p.2 * lg p.2).sum

/-- a sum over the merged list is a sum over the denotation, for a summand that vanishes at
weight 0.

* `K`: the scalars
* `[Ring K]`: sums of weights
* `O`: the points
* `[DecidableEq K]`, `[DecidableEq O]`: merging equal points
* `d`: the weighted list
* `g`: the summand of a point and a weight
* `hg`: `g o 0 = 0` for every point `o`

The result is the equation of the sum over `d.normal` and `d.toFinsupp.sum g`. -/
theorem normal_sum_eq [Ring K] {O : Type} [DecidableEq K] [DecidableEq O] (d : FinDist K O)
    (g : O → K → K) (hg : ∀ o, g o 0 = 0) :
    (d.normal.entries.map fun p => g p.1 p.2).sum = d.toFinsupp.sum g := by
  have hsub : d.toFinsupp.support ⊆ d.support.dedup.toFinset := by
    intro a ha
    rw [List.mem_toFinset, List.mem_dedup, FinDist.mem_support_iff]
    exact FinDist.charges_of_mem_support ha
  rw [Finsupp.sum_of_support_subset _ hsub _ (fun o _ => hg o), List.sum_toFinset _
    (List.nodup_dedup _)]
  simp only [FinDist.normal, List.map_map, Function.comp_def, FinDist.toFinsupp_apply]

/-- **the risk term on lists agrees with the risk term on measures**.

* `K`: the scalars
* `[Ring K]`: differences of weights
* `O`: the observations
* `[DecidableEq K]`, `[DecidableEq O]`: merging equal points
* `lg`: the logarithm
* `pref`: the preference weights
* `d`: the weighted list

The result is `riskList lg pref d = riskWith lg pref d.toFinsupp`. -/
theorem riskList_eq [Ring K] {O : Type} [DecidableEq K] [DecidableEq O] (lg : K → K)
    (pref : O → K) (d : FinDist K O) : riskList lg pref d = riskWith lg pref d.toFinsupp :=
  normal_sum_eq d (fun o w => w * (lg w - lg (pref o))) fun _ => zero_mul _

/-- **the entropy on lists agrees with the entropy on measures**.

* `K`: the scalars
* `[Ring K]`: the negation
* `O`: the observations
* `[DecidableEq K]`, `[DecidableEq O]`: merging equal points
* `lg`: the logarithm
* `d`: the weighted list

The result is `entList lg d = entWith lg d.toFinsupp`. -/
theorem entList_eq [Ring K] {O : Type} [DecidableEq K] [DecidableEq O] (lg : K → K)
    (d : FinDist K O) : entList lg d = entWith lg d.toFinsupp := by
  rw [entList, entWith, normal_sum_eq d (fun _ w => w * lg w) fun _ => zero_mul _]

/-- the cost on lists: `riskList` and `entList` in place of the measure forms.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`: the inverse in `normalise`
* `[DecidableEq K]`, `[DecidableEq Ω]`: merging equal points
* `G`: the form
* `see`: the sensor
* `lg`: the logarithm
* `pref`: the preference weights
* `b`: the memory
* `e`: the event type
* `β`: the information state
* `a`: the action

The result is a scalar. -/
def efeCostList [Field K] [DecidableEq K] [DecidableEq Ω] (G : EventGameForm S X K D)
    (see : Sensor S X Ω) (lg : K → K) (pref : Ω → K) (b : FinDist K X) (e : S.E) (β : S.B)
    (a : S.A) : K :=
  riskList lg pref (predObs G see b e β a) +
    (decBelief G b e β).expect fun y => entList lg (ownObs G see e y a)

/-- **the cost on lists agrees with the cost**.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`: the inverse in `normalise`
* `[DecidableEq K]`, `[DecidableEq Ω]`: merging equal points
* `G`: the form
* `see`: the sensor
* `lg`: the logarithm
* `pref`: the preference weights
* `b`: the memory
* `e`: the event type
* `β`: the information state
* `a`: the action

The result is `efeCost G see lg pref b e β a = efeCostList G see lg pref b e β a`. -/
theorem efeCost_list [Field K] [DecidableEq K] [DecidableEq Ω] (G : EventGameForm S X K D)
    (see : Sensor S X Ω) (lg : K → K) (pref : Ω → K) (b : FinDist K X) (e : S.E) (β : S.B)
    (a : S.A) : efeCost G see lg pref b e β a = efeCostList G see lg pref b e β a := by
  simp only [efeCost, efeCostAt, efeCostList, predObs, riskList_eq, entList_eq]

/-! ### The own action as an input (question C19) -/

/-- **the rule with the own action as an input**: at a reading that shows an action `a` of `r`,
the rule under σ with `r`'s part the point mass at `a`; elsewhere the rule.  Again a rule.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[One K]`: the weight of the point mass
* `r`: the agent
* `dec`: the decoding of a reading
* `U`: the rule

The result is an updating rule. -/
def UpdateRule.ownInput [One K] (r : S.M) (dec : Ω → Option (S.Label × S.A))
    (U : UpdateRule S X K D Ω) : UpdateRule S X K D Ω := fun G σ see b ω =>
  match dec ω with
  | some (_, a) => U G (σ.update r fun _ _ => FinDist.pure a) see b ω
  | none => U G σ see b ω

/-- `bayes` with the own action as an input is the normalised filter step of `bayesStepFree`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`: the inverse in `normalise`
* `[DecidableEq Ω]`: the test of the reading
* `r`: the agent
* `dec`: the decoding of a reading
* `G`: the form
* `σ`: the state policy
* `see`: the sensor
* `b`: the belief
* `ω`: the reading

The result is `UpdateRule.ownInput r dec bayes G σ see b ω = normalise (bayesStepFree …)`. -/
theorem ownInput_bayes [Field K] [DecidableEq Ω] (r : S.M) (dec : Ω → Option (S.Label × S.A))
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω) (b : FinDist K X)
    (ω : Ω) :
    UpdateRule.ownInput r dec bayes G σ see b ω = normalise (bayesStepFree G σ r see dec b ω) := by
  unfold UpdateRule.ownInput bayesStepFree
  rcases dec ω with _ | ⟨_, a⟩ <;> rfl

/-- **`bayes` with the own action as an input does not read `r`'s self-model**, if the sensor
shows `r` its own play.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`: the inverse in `normalise`
* `[DecidableEq Ω]`: the test of the reading
* `r`: the agent
* `dec`: the decoding of a reading
* `G`: the form
* `σ`: the state policy
* `σ'`: the replacement of `r`'s part
* `see`: the sensor
* `hsee`: the sensor shows `r` its own play, decoded by `dec`
* `b`: the belief
* `ω`: the reading

The result is the equation of the rule under `σ.update r σ'` and under σ. -/
theorem ownInput_bayes_update [Field K] [DecidableEq Ω] (r : S.M)
    (dec : Ω → Option (S.Label × S.A)) (G : EventGameForm S X K D) (σ σ' : StatePolicy S X K)
    (see : Sensor S X Ω) (hsee : SeesOwnPlay G r see dec) (b : FinDist K X) (ω : Ω) :
    UpdateRule.ownInput r dec bayes G (σ.update r σ') see b ω
      = UpdateRule.ownInput r dec bayes G σ see b ω := by
  rw [ownInput_bayes, ownInput_bayes, bayesStepFree_update G σ σ' r see dec hsee]

/-! ### The sophisticated recursion, for any updating rule -/

/-- **the sophisticated value of a memory** with `n` moves (of all movers) to go (plan Section
5.11): 0 for `n = 0`; for `n + 1` the mean, under the draws of the normalised memory, of: at a
draw of `r`, the mean of the action values `sophQ n` under the rule's law; at another draw, the
mean over σ and the landing of the value at the updated memory.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`: the inverse in `normalise`
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the model
* `σ`: the model's full state policy
* `see`: the sensor
* `U`: the updating rule
* `r`: the agent
* `cost`: the cost of an action at a memory, an event type and an information state
* `rule`: the decision rule, reading the memory, the label and the action values

The result is a map from the number of moves and the memory to a value. -/
def sophV [Field K] {V : Type} [AddCommMonoid V] [Module K V] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) (U : UpdateRule S X K D Ω) (r : S.M)
    (cost : FinDist K X → S.E → S.B → S.A → V)
    (rule : FinDist K X → S.E → S.B → (S.A → V) → FinDist K S.A) : ℕ → FinDist K X → V
  | 0, _ => 0
  | n + 1, b => ((normalise b).bind G.pre).expect fun p =>
      if S.owner p.1 = r then
        (rule b p.1 (G.infoAt p.1 p.2) fun a => cost b p.1 (G.infoAt p.1 p.2) a +
            (predObs G see b p.1 (G.infoAt p.1 p.2) a).expect fun ω =>
              sophV G σ see U r cost rule n (U G σ see b ω)).expect
          fun a => cost b p.1 (G.infoAt p.1 p.2) a +
            (predObs G see b p.1 (G.infoAt p.1 p.2) a).expect fun ω =>
              sophV G σ see U r cost rule n (U G σ see b ω)
      else (σ p.1 p.2).expect fun a => (G.land p.1 p.2 a).expect fun x' =>
        sophV G σ see U r cost rule n (U G σ see b (see p.1 p.2 a x'))

/-- **the sophisticated action value** G(a∣b): the cost plus the mean, under the predicted
reading, of the value at the updated memory.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`: the inverse in `normalise`
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the model
* `σ`: the model's full state policy
* `see`: the sensor
* `U`: the updating rule
* `r`: the agent
* `cost`: the cost
* `rule`: the decision rule
* `n`: the number of moves after this one
* `b`: the memory
* `e`: the event type
* `β`: the information state
* `a`: the action

The result is a value. -/
def sophQ [Field K] {V : Type} [AddCommMonoid V] [Module K V] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) (U : UpdateRule S X K D Ω) (r : S.M)
    (cost : FinDist K X → S.E → S.B → S.A → V)
    (rule : FinDist K X → S.E → S.B → (S.A → V) → FinDist K S.A) (n : ℕ) (b : FinDist K X)
    (e : S.E) (β : S.B) (a : S.A) : V :=
  cost b e β a + (predObs G see b e β a).expect fun ω =>
    sophV G σ see U r cost rule n (U G σ see b ω)

/-- the value with no move to go is 0.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`: the inverse in `normalise`
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the model
* `σ`: the state policy
* `see`: the sensor
* `U`: the updating rule
* `r`: the agent
* `cost`: the cost
* `rule`: the decision rule
* `b`: the memory

The result is `sophV G σ see U r cost rule 0 b = 0`. -/
theorem sophV_zero [Field K] {V : Type} [AddCommMonoid V] [Module K V] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) (U : UpdateRule S X K D Ω) (r : S.M)
    (cost : FinDist K X → S.E → S.B → S.A → V)
    (rule : FinDist K X → S.E → S.B → (S.A → V) → FinDist K S.A) (b : FinDist K X) :
    sophV G σ see U r cost rule 0 b = 0 := rfl

/-- **the defining equation of the value** with the action values (value consistency in `r`'s
own predictive law, ruling 94 (a)).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`: the inverse in `normalise`
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the model
* `σ`: the state policy
* `see`: the sensor
* `U`: the updating rule
* `r`: the agent
* `cost`: the cost
* `rule`: the decision rule
* `n`: the number of moves after the next
* `b`: the memory

The result is the equation of `sophV … (n + 1) b` and its unfolding through `sophQ … n`. -/
theorem sophV_succ [Field K] {V : Type} [AddCommMonoid V] [Module K V] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) (U : UpdateRule S X K D Ω) (r : S.M)
    (cost : FinDist K X → S.E → S.B → S.A → V)
    (rule : FinDist K X → S.E → S.B → (S.A → V) → FinDist K S.A) (n : ℕ) (b : FinDist K X) :
    sophV G σ see U r cost rule (n + 1) b = ((normalise b).bind G.pre).expect fun p =>
      if S.owner p.1 = r then
        (rule b p.1 (G.infoAt p.1 p.2)
            (sophQ G σ see U r cost rule n b p.1 (G.infoAt p.1 p.2))).expect
          (sophQ G σ see U r cost rule n b p.1 (G.infoAt p.1 p.2))
      else (σ p.1 p.2).expect fun a => (G.land p.1 p.2 a).expect fun x' =>
        sophV G σ see U r cost rule n (U G σ see b (see p.1 p.2 a x')) := rfl

/-- the defining equation of the action value.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`: the inverse in `normalise`
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the model
* `σ`: the state policy
* `see`: the sensor
* `U`: the updating rule
* `r`: the agent
* `cost`: the cost
* `rule`: the decision rule
* `n`: the number of moves after this one
* `b`: the memory
* `e`: the event type
* `β`: the information state
* `a`: the action

The result is the equation of `sophQ … n b e β a` and its definition. -/
theorem sophQ_eq [Field K] {V : Type} [AddCommMonoid V] [Module K V] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) (U : UpdateRule S X K D Ω) (r : S.M)
    (cost : FinDist K X → S.E → S.B → S.A → V)
    (rule : FinDist K X → S.E → S.B → (S.A → V) → FinDist K S.A) (n : ℕ) (b : FinDist K X)
    (e : S.E) (β : S.B) (a : S.A) :
    sophQ G σ see U r cost rule n b e β a = cost b e β a + (predObs G see b e β a).expect
      fun ω => sophV G σ see U r cost rule n (U G σ see b ω) := rfl

/-- **the sophisticated value of a fixed procedure** that reads the memory and the label.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`: the inverse in `normalise`
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the model
* `σ`: the state policy
* `see`: the sensor
* `U`: the updating rule
* `r`: the agent
* `cost`: the cost
* `pol`: the procedure, a law of actions for each memory, event type and information state
* `n`: the number of moves to go
* `b`: the memory

The result is `sophV` with the rule that ignores the action values. -/
def sophFixed [Field K] {V : Type} [AddCommMonoid V] [Module K V] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) (U : UpdateRule S X K D Ω) (r : S.M)
    (cost : FinDist K X → S.E → S.B → S.A → V) (pol : FinDist K X → S.E → S.B → FinDist K S.A)
    (n : ℕ) (b : FinDist K X) : V :=
  sophV G σ see U r cost (fun b e β _ => pol b e β) n b

/-- **the value does not read `r`'s self-model** where the rule does not.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`: the inverse in `normalise`
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the model
* `σ`: the state policy
* `σ'`: the replacement of `r`'s part
* `see`: the sensor
* `U`: the updating rule
* `r`: the agent
* `cost`: the cost
* `rule`: the decision rule
* `hU`: the rule gives the same belief under `σ.update r σ'` and under σ
* `n`: the number of moves
* `b`: the memory

The result is the equation of the two values. -/
theorem soph_update [Field K] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ σ' : StatePolicy S X K) (see : Sensor S X Ω)
    (U : UpdateRule S X K D Ω) (r : S.M) (cost : FinDist K X → S.E → S.B → S.A → V)
    (rule : FinDist K X → S.E → S.B → (S.A → V) → FinDist K S.A)
    (hU : ∀ b ω, U G (σ.update r σ') see b ω = U G σ see b ω) (n : ℕ) (b : FinDist K X) :
    sophV G (σ.update r σ') see U r cost rule n b = sophV G σ see U r cost rule n b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    simp only [sophV]
    congr 1
    funext p
    split_ifs with h
    · simp only [hU, ih]
    · simp only [StatePolicy.update, h, ↓reduceIte, hU, ih]

/-- the action value does not read `r`'s self-model where the rule does not.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`: the inverse in `normalise`
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the model
* `σ`: the state policy
* `σ'`: the replacement of `r`'s part
* `see`: the sensor
* `U`: the updating rule
* `r`: the agent
* `cost`: the cost
* `rule`: the decision rule
* `hU`: the rule gives the same belief under `σ.update r σ'` and under σ
* `n`: the number of moves after this one
* `b`: the memory
* `e`: the event type
* `β`: the information state
* `a`: the action

The result is the equation of the two action values. -/
theorem sophQ_update [Field K] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ σ' : StatePolicy S X K) (see : Sensor S X Ω)
    (U : UpdateRule S X K D Ω) (r : S.M) (cost : FinDist K X → S.E → S.B → S.A → V)
    (rule : FinDist K X → S.E → S.B → (S.A → V) → FinDist K S.A)
    (hU : ∀ b ω, U G (σ.update r σ') see b ω = U G σ see b ω) (n : ℕ) (b : FinDist K X)
    (e : S.E) (β : S.B) (a : S.A) :
    sophQ G (σ.update r σ') see U r cost rule n b e β a
      = sophQ G σ see U r cost rule n b e β a := by
  simp only [sophQ, hU, soph_update G σ σ' see U r cost rule hU]

/-- **with `bayes` and the own action as an input, the value does not read `r`'s self-model**, if
the sensor shows `r` its own play.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`: the inverse in `normalise`
* `[DecidableEq Ω]`: the test of the reading
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the model
* `σ`: the state policy
* `σ'`: the replacement of `r`'s part
* `see`: the sensor
* `r`: the agent
* `dec`: the decoding of a reading
* `hsee`: the sensor shows `r` its own play, decoded by `dec`
* `cost`: the cost
* `rule`: the decision rule
* `n`: the number of moves
* `b`: the memory

The result is the equation of the two values with the rule `UpdateRule.ownInput r dec bayes`. -/
theorem soph_update_bayes [Field K] [DecidableEq Ω] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ σ' : StatePolicy S X K) (see : Sensor S X Ω) (r : S.M)
    (dec : Ω → Option (S.Label × S.A)) (hsee : SeesOwnPlay G r see dec)
    (cost : FinDist K X → S.E → S.B → S.A → V)
    (rule : FinDist K X → S.E → S.B → (S.A → V) → FinDist K S.A) (n : ℕ) (b : FinDist K X) :
    sophV G (σ.update r σ') see (UpdateRule.ownInput r dec bayes) r cost rule n b
      = sophV G σ see (UpdateRule.ownInput r dec bayes) r cost rule n b :=
  soph_update G σ σ' see _ r cost rule
    (fun b ω => ownInput_bayes_update r dec G σ σ' see hsee b ω) n b

/-! ### A candidate axiom: the rule believes only successors -/

/-- **axiom candidate: the rule believes only successors**: after every reading, every state that
the updated belief charges is one move from a state that the belief charged.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Semiring K]`, `[PartialOrder K]`: ordered weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `U`: the rule

The result is a proposition. -/
def BelievesSuccessors [Semiring K] [PartialOrder K] [WaitWF D] (U : UpdateRule S X K D Ω) :
    Prop :=
  ∀ (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω) (b : FinDist K X)
    (ω : Ω) (x' : X), G.WF → σ.IsPolicyAtDraws G → (U G σ see b ω).Charges x' →
      ∃ x, b.Charges x ∧ G.Succ x x'

/-- the landing of a move charged by the law of the next move is a successor of a charged state.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: sums and products of weights
* `G`: the form
* `σ`: the state policy
* `hσ`: σ charges only actions of the menu
* `b`: the belief
* `m`: the move
* `h`: `b.bind (G.moveLaw σ)` charges `m`

The result is `∃ x, b.Charges x ∧ G.Succ x m.dst`. -/
theorem succ_of_charges_bind [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (hσ : σ.OnMenu G) (b : FinDist K X) (m : Move S X) (h : (b.bind (G.moveLaw σ)).Charges m) :
    ∃ x, b.Charges x ∧ G.Succ x m.dst := by
  obtain ⟨x, hx, hm⟩ := FinDist.Charges.of_bind h
  obtain ⟨hs, hmv, -⟩ := G.moveLaw_charges hσ hm
  exact ⟨x, hx, m, hmv, hs, rfl⟩

/-- a state charged by the prediction step is a successor of a charged state.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: sums and products of weights
* `G`: the form
* `σ`: the state policy
* `hσ`: σ charges only actions of the menu
* `b`: the belief
* `x'`: the state
* `h`: `predict G σ b` charges `x'`

The result is `∃ x, b.Charges x ∧ G.Succ x x'`. -/
theorem succ_of_charges_predict [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (hσ : σ.OnMenu G) (b : FinDist K X) (x' : X) (h : (predict G σ b).Charges x') :
    ∃ x, b.Charges x ∧ G.Succ x x' := by
  obtain ⟨m, hm, rfl⟩ := FinDist.charges_map_iff.1 h
  exact succ_of_charges_bind G σ hσ b m hm

/-- a state charged by the forward step is a successor of a charged state.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Semiring K]`: sums and products of weights
* `[DecidableEq Ω]`: the test of the reading
* `G`: the form
* `σ`: the state policy
* `hσ`: σ charges only actions of the menu
* `see`: the sensor
* `b`: the belief
* `ω`: the reading
* `x'`: the state
* `h`: `bayesStep G σ see b ω` charges `x'`

The result is `∃ x, b.Charges x ∧ G.Succ x x'`. -/
theorem succ_of_charges_bayesStep [Semiring K] [DecidableEq Ω] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (see : Sensor S X Ω) (b : FinDist K X) (ω : Ω)
    (x' : X) (h : (bayesStep G σ see b ω).Charges x') : ∃ x, b.Charges x ∧ G.Succ x x' := by
  obtain ⟨m, hm, rfl⟩ := FinDist.charges_map_iff.1 h
  obtain ⟨w, hw, hw0⟩ := hm
  exact succ_of_charges_bind G σ hσ b m ⟨w, (List.mem_filter.1 hw).1, hw0⟩

/-- **`bayes` believes only successors**.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`: the test of the reading

The result is `BelievesSuccessors bayes`. -/
theorem bayes_believesSuccessors [Field K] [LinearOrder K] [WaitWF D] [DecidableEq Ω] :
    BelievesSuccessors (bayes : UpdateRule S X K D Ω) := by
  intro G σ see b ω x' _ hσ h
  exact succ_of_charges_bayesStep G σ hσ.onMenu see b ω x' (FinDist.charges_reweight h)

/-- **prediction only believes only successors**.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times

The result is `BelievesSuccessors predictOnly`. -/
theorem predictOnly_believesSuccessors [Field K] [LinearOrder K] [WaitWF D] :
    BelievesSuccessors (predictOnly : UpdateRule S X K D Ω) := by
  intro G σ see b ω x' _ hσ h
  exact succ_of_charges_predict G σ hσ.onMenu b x' (FinDist.charges_reweight h)

/-- **partial Bayes believes only successors**, for every weight on the evidence.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`: the test of the reading
* `lam`: the weight λ on the evidence

The result is `BelievesSuccessors (partialBayes lam)`. -/
theorem partialBayes_believesSuccessors [Field K] [LinearOrder K] [WaitWF D] [DecidableEq Ω]
    (lam : K) : BelievesSuccessors (partialBayes lam : UpdateRule S X K D Ω) := by
  intro G σ see b ω x' _ hσ h
  obtain ⟨w, hw, hw0⟩ := FinDist.charges_reweight h
  rcases List.mem_append.1 hw with hw | hw
  · exact succ_of_charges_bayesStep G σ hσ.onMenu see b ω x'
      (FinDist.charges_reweight (g := fun _ => lam) ⟨w, hw, hw0⟩)
  · exact succ_of_charges_predict G σ hσ.onMenu b x'
      (FinDist.charges_reweight (g := fun _ => 1 - lam) ⟨w, hw, hw0⟩)

/-! ### The horizon -/

/-- a non-negative weighted list without a charged point has expectation 0.

* `K`: the scalars
* `α`: the points
* `[Semiring K]`: sums and products of weights
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `d`: the weighted list
* `f`: the integrand
* `h`: `d` charges no point

The result is `d.expect f = 0`. -/
theorem expect_eq_zero_of_not_charges [Semiring K] {α V : Type} [AddCommMonoid V] [Module K V]
    (d : FinDist K α) (f : α → V) (h : ∀ a, ¬ d.Charges a) : d.expect f = 0 := by
  rw [FinDist.expect_congr d f (fun _ => 0) fun p hp hp0 => absurd ⟨p.2, hp, hp0⟩ (h p.1)]
  simp [FinDist.expect]

/-- the rank of a state charged by the updated belief is below the ranks charged before.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Semiring K]`: sums and products of weights
* `G`: the model
* `σ`: the state policy
* `see`: the sensor
* `U`: the updating rule
* `hG`: `G` satisfies the rank law
* `hU`: at `(G, σ, see)` the rule believes only successors
* `n`: the bound
* `b`: the belief
* `hb`: every state charged by `b` has a rank below `n + 1`
* `ω`: the reading
* `x'`: the state
* `hx'`: the updated belief charges `x'`

The result is `G.rank x' < n`. -/
theorem rank_lt_of_believesSuccessors [Semiring K] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) (U : UpdateRule S X K D Ω) (hG : G.RankLaw)
    (hU : ∀ b ω x', (U G σ see b ω).Charges x' → ∃ x, b.Charges x ∧ G.Succ x x') (n : ℕ)
    (b : FinDist K X) (hb : ∀ x, b.Charges x → G.rank x < n + 1) (ω : Ω) (x' : X)
    (hx' : (U G σ see b ω).Charges x') : G.rank x' < n := by
  obtain ⟨x, hx, m, hm, hs, hd⟩ := hU b ω x' hx'
  have h1 := hG m hm
  have h2 := hb x hx
  rw [hs, hd] at h1
  omega

/-- **a horizon that passes every rank charged by the memory does not change the value**, for a
rule that believes only successors at `(G, σ, see)`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`: the inverse in `normalise`
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the model
* `σ`: the state policy
* `see`: the sensor
* `U`: the updating rule
* `r`: the agent
* `cost`: the cost
* `rule`: the decision rule
* `hG`: `G` satisfies the rank law
* `hU`: at `(G, σ, see)` the rule believes only successors
* `n`: the horizon (bound in the result)
* `b`: the memory (bound in the result)

The result is: if every state charged by `b` has a rank below `n`, then
`sophV … n b = sophV … (n + 1) b`. -/
theorem sophV_fuel [Field K] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)
    (U : UpdateRule S X K D Ω) (r : S.M) (cost : FinDist K X → S.E → S.B → S.A → V)
    (rule : FinDist K X → S.E → S.B → (S.A → V) → FinDist K S.A) (hG : G.RankLaw)
    (hU : ∀ b ω x', (U G σ see b ω).Charges x' → ∃ x, b.Charges x ∧ G.Succ x x') :
    ∀ (n : ℕ) (b : FinDist K X), (∀ x, b.Charges x → G.rank x < n) →
      sophV G σ see U r cost rule n b = sophV G σ see U r cost rule (n + 1) b := by
  intro n
  induction n with
  | zero =>
    intro b hb
    rw [sophV_zero, sophV_succ]
    refine (expect_eq_zero_of_not_charges _ _ fun p hp => ?_).symm
    obtain ⟨x, hx, -⟩ := FinDist.Charges.of_bind hp
    exact absurd (hb x (FinDist.charges_reweight hx)) (Nat.not_lt_zero _)
  | succ n ih =>
    intro b hb
    have hq : ∀ e β, sophQ G σ see U r cost rule n b e β
        = sophQ G σ see U r cost rule (n + 1) b e β := by
      intro e β
      funext a
      simp only [sophQ]
      congr 1
      congr 1
      funext ω
      exact ih _ fun x' hx' => rank_lt_of_believesSuccessors G σ see U hG hU n b hb ω x' hx'
    rw [sophV_succ, sophV_succ]
    congr 1
    funext p
    split_ifs
    · rw [hq]
    · congr 1
      funext a
      congr 1
      funext x'
      exact ih _ fun y hy => rank_lt_of_believesSuccessors G σ see U hG hU n b hb _ y hy

/-- the value stays the same for every larger horizon.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`: the inverse in `normalise`
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the model
* `σ`: the state policy
* `see`: the sensor
* `U`: the updating rule
* `r`: the agent
* `cost`: the cost
* `rule`: the decision rule
* `hG`: `G` satisfies the rank law
* `hU`: at `(G, σ, see)` the rule believes only successors
* `n`, `m`: the two horizons
* `hnm`: `n ≤ m`
* `b`: the memory
* `hb`: every state charged by `b` has a rank below `n`

The result is `sophV … n b = sophV … m b`. -/
theorem sophV_fuel_le [Field K] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)
    (U : UpdateRule S X K D Ω) (r : S.M) (cost : FinDist K X → S.E → S.B → S.A → V)
    (rule : FinDist K X → S.E → S.B → (S.A → V) → FinDist K S.A) (hG : G.RankLaw)
    (hU : ∀ b ω x', (U G σ see b ω).Charges x' → ∃ x, b.Charges x ∧ G.Succ x x') (n m : ℕ)
    (hnm : n ≤ m) (b : FinDist K X) (hb : ∀ x, b.Charges x → G.rank x < n) :
    sophV G σ see U r cost rule n b = sophV G σ see U r cost rule m b := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [ih, sophV_fuel G σ see U r cost rule hG hU m b fun x hx => by
      have := hb x hx
      omega]

/-- the action value stays the same for every larger horizon.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`: the inverse in `normalise`
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the model
* `σ`: the state policy
* `see`: the sensor
* `U`: the updating rule
* `r`: the agent
* `cost`: the cost
* `rule`: the decision rule
* `hG`: `G` satisfies the rank law
* `hU`: at `(G, σ, see)` the rule believes only successors
* `n`, `m`: the two horizons
* `hnm`: `n ≤ m`
* `b`: the memory
* `hb`: every state charged by `b` has a rank below `n + 1`

The result is `sophQ … n b = sophQ … m b`. -/
theorem sophQ_fuel_le [Field K] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)
    (U : UpdateRule S X K D Ω) (r : S.M) (cost : FinDist K X → S.E → S.B → S.A → V)
    (rule : FinDist K X → S.E → S.B → (S.A → V) → FinDist K S.A) (hG : G.RankLaw)
    (hU : ∀ b ω x', (U G σ see b ω).Charges x' → ∃ x, b.Charges x ∧ G.Succ x x') (n m : ℕ)
    (hnm : n ≤ m) (b : FinDist K X) (hb : ∀ x, b.Charges x → G.rank x < n + 1) :
    sophQ G σ see U r cost rule n b = sophQ G σ see U r cost rule m b := by
  funext e β a
  simp only [sophQ]
  congr 1
  congr 1
  funext ω
  exact sophV_fuel_le G σ see U r cost rule hG hU n m hnm _
    fun x' hx' => rank_lt_of_believesSuccessors G σ see U hG hU n b hb ω x' hx'

/-! ### Decision rules (candidates) -/

/-- **the soft rule** with an exponential `ex`: on the menu at `(e, β)`, the weights `ex (q a)`
normalised (π(a) ∝ exp(−β G(a)) for `ex t = Real.exp (-(β * t))`).

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Field K]`: the division
* `ex`: the exponential, a parameter
* `_b`: the memory (not read)
* `e`: the event type
* `β`: the information state
* `q`: the action values

The result is a weighted list of the actions of the menu. -/
def softWith [Field K] (ex : K → K) (_b : FinDist K X) (e : S.E) (β : S.B) (q : S.A → K) :
    FinDist K S.A :=
  ⟨(S.menu e β).map fun a => (a, ex (q a) / ((S.menu e β).map fun a' => ex (q a')).sum)⟩

/-- **the soft rule is a policy** where the exponential is positive.

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `ex`: the exponential
* `hex`: `ex` is positive
* `b`: the memory
* `q`: the action values at each label

The result is `Profile.IsPolicy fun e β => softWith ex b e β (q e β)`. -/
theorem softWith_isPolicy [Field K] [LinearOrder K] [IsStrictOrderedRing K] (ex : K → K)
    (hex : ∀ t, 0 < ex t) (b : FinDist K X) (q : S.E → S.B → S.A → K) :
    Profile.IsPolicy fun e β => softWith ex b e β (q e β) := by
  refine ⟨fun e β a ha => ?_, fun e β hne => ?_⟩
  · obtain ⟨w, hw, -⟩ := ha
    simp only [softWith, List.mem_map, Prod.mk.injEq] at hw
    obtain ⟨a', ha', rfl, -⟩ := hw
    exact ha'
  · have hs : 0 < ((S.menu e β).map fun a' => ex (q e β a')).sum := by
      obtain ⟨a₀, l, hl⟩ := List.exists_cons_of_ne_nil hne
      rw [hl, List.map_cons, List.sum_cons]
      exact add_pos_of_pos_of_nonneg (hex _)
        (List.sum_nonneg fun t ht => by
          obtain ⟨a', -, rfl⟩ := List.mem_map.1 ht
          exact (hex _).le)
    refine ⟨fun p hp => ?_, ?_⟩
    · simp only [softWith, List.mem_map] at hp
      obtain ⟨a, -, rfl⟩ := hp
      exact div_nonneg (hex _).le hs.le
    · simp only [FinDist.mass, softWith, List.map_map, Function.comp_def]
      simp only [div_eq_mul_inv]
      rw [List.sum_map_mul_right]
      exact mul_inv_cancel₀ hs.ne'

/-- the softmax rule over ℝ: `softWith` with `t ↦ exp (−β t)`.

* `S`, `X`: the signature and the states
* `β`: the precision

The result is the rule, a map from the memory, the label and the action values to a law. -/
noncomputable def efeSoftmax (β : ℝ) : FinDist ℝ X → S.E → S.B → (S.A → ℝ) → FinDist ℝ S.A :=
  softWith fun t => Real.exp (-(β * t))

/-- the actions of least value in a list, in listed order.

* `K`: the scalars
* `[LinearOrder K]`: the comparison
* `α`: the actions
* `l`: the list
* `f`: the values

The result is the sublist of `l` of the least values. -/
def leastOf [LinearOrder K] {α : Type} (l : List α) (f : α → K) : List α :=
  l.filter fun a => l.all fun b => decide (f a ≤ f b)

/-- **the reference rule** (ruling 88: a reference point, never the rule of a robot): the tie
rule's weight on the actions of the menu of least value, at `r`'s information state (ruling 65).

* `S`, `X`, `K`: the signature, the states and the scalars
* `[LinearOrder K]`: the comparison
* `tie`: the tie rule
* `_b`: the memory (not read)
* `e`: the event type
* `β`: the information state
* `q`: the action values

The result is `tie (leastOf (S.menu e β) q)`. -/
def efeArgmin [LinearOrder K] (tie : List S.A → FinDist K S.A) (_b : FinDist K X) (e : S.E)
    (β : S.B) (q : S.A → K) : FinDist K S.A :=
  tie (leastOf (S.menu e β) q)

/-! ### The rule as a policy of the form with a mind (route M) -/

/-- **the decision procedure** of the rule: the rule at the action values of the memory.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`: the inverse in `normalise`
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the model
* `σ`: the state policy
* `see`: the sensor
* `U`: the updating rule
* `r`: the agent
* `cost`: the cost
* `rule`: the decision rule
* `n`: the horizon of the action values

The result is the procedure `fun b e β => rule b e β (sophQ … n b e β)`. -/
def sophPol [Field K] {V : Type} [AddCommMonoid V] [Module K V] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) (U : UpdateRule S X K D Ω) (r : S.M)
    (cost : FinDist K X → S.E → S.B → S.A → V)
    (rule : FinDist K X → S.E → S.B → (S.A → V) → FinDist K S.A) (n : ℕ) :
    FinDist K X → S.E → S.B → FinDist K S.A := fun b e β =>
  rule b e β (sophQ G σ see U r cost rule n b e β)

/-- **the procedure computed at a later memory is the one computed for it at the start** (ruling
94 (b), soft-plan consistency), at horizons that pass every rank charged by the memory.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`: the inverse in `normalise`
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the model
* `σ`: the state policy
* `see`: the sensor
* `U`: the updating rule
* `r`: the agent
* `cost`: the cost
* `rule`: the decision rule
* `hG`: `G` satisfies the rank law
* `hU`: at `(G, σ, see)` the rule believes only successors
* `n`, `m`: the two horizons
* `hnm`: `n ≤ m`
* `b`: the memory
* `hb`: every state charged by `b` has a rank below `n + 1`

The result is `sophPol … n b = sophPol … m b`. -/
theorem sophPol_consistent [Field K] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)
    (U : UpdateRule S X K D Ω) (r : S.M) (cost : FinDist K X → S.E → S.B → S.A → V)
    (rule : FinDist K X → S.E → S.B → (S.A → V) → FinDist K S.A) (hG : G.RankLaw)
    (hU : ∀ b ω x', (U G σ see b ω).Charges x' → ∃ x, b.Charges x ∧ G.Succ x x') (n m : ℕ)
    (hnm : n ≤ m) (b : FinDist K X) (hb : ∀ x, b.Charges x → G.rank x < n + 1) :
    sophPol G σ see U r cost rule n b = sophPol G σ see U r cost rule m b := by
  funext e β
  simp only [sophPol, sophQ_fuel_le G σ see U r cost rule hG hU n m hnm b hb]

/-- **the rule as a state policy of the form with a mind** `withMind G see (U G σ see)`: the
procedure at `r`'s moves, σ elsewhere.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`: the inverse in `normalise`
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the model
* `σ`: the state policy
* `see`: the sensor
* `U`: the updating rule
* `r`: the agent
* `cost`: the cost
* `rule`: the decision rule
* `n`: the horizon

The result is `mindPolicy G r (sophPol … n) σ`. -/
def sophPolicy [Field K] {V : Type} [AddCommMonoid V] [Module K V] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) (U : UpdateRule S X K D Ω) (r : S.M)
    (cost : FinDist K X → S.E → S.B → S.A → V)
    (rule : FinDist K X → S.E → S.B → (S.A → V) → FinDist K S.A) (n : ℕ) :
    StatePolicy S (X × FinDist K X) K :=
  mindPolicy G r (sophPol G σ see U r cost rule n) σ

/-- the rule's policy reads the state only through the memory and `r`'s information.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`: the inverse in `normalise`
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the model
* `σ`: the state policy
* `see`: the sensor
* `U`: the updating rule
* `r`: the agent
* `cost`: the cost
* `rule`: the decision rule
* `n`: the horizon

The result is `ReadsMind (withMind G see (U G σ see)) r Prod.snd (sophPolicy … n)`. -/
theorem sophPolicy_readsMind [Field K] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)
    (U : UpdateRule S X K D Ω) (r : S.M) (cost : FinDist K X → S.E → S.B → S.A → V)
    (rule : FinDist K X → S.E → S.B → (S.A → V) → FinDist K S.A) (n : ℕ) :
    ReadsMind (withMind G see (U G σ see)) r Prod.snd (sophPolicy G σ see U r cost rule n) :=
  mindPolicy_readsMind G see (U G σ see) r _ σ

/-- the rule's policy is a policy at the draws if the rule gives policies and σ is one.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`, `[PartialOrder K]`: ordered weights with an inverse
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the model
* `σ`: the state policy
* `see`: the sensor
* `U`: the updating rule
* `r`: the agent
* `cost`: the cost
* `rule`: the decision rule
* `n`: the horizon
* `hrule`: for every memory and action values at each label, the rule is a policy
* `hσ`: σ is a policy at the draws of `G`

The result is `(sophPolicy … n).IsPolicyAtDraws (withMind G see (U G σ see))`. -/
theorem sophPolicy_isPolicyAtDraws [Field K] [PartialOrder K] {V : Type} [AddCommMonoid V]
    [Module K V] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)
    (U : UpdateRule S X K D Ω) (r : S.M) (cost : FinDist K X → S.E → S.B → S.A → V)
    (rule : FinDist K X → S.E → S.B → (S.A → V) → FinDist K S.A) (n : ℕ)
    (hrule : ∀ b (q : S.E → S.B → S.A → V), Profile.IsPolicy fun e β => rule b e β (q e β))
    (hσ : σ.IsPolicyAtDraws G) :
    (sophPolicy G σ see U r cost rule n).IsPolicyAtDraws (withMind G see (U G σ see)) :=
  mindPolicy_isPolicyAtDraws G see (U G σ see) r _ σ
    (fun b => hrule b (sophQ G σ see U r cost rule n b)) hσ

/-! ### The classical EFE of a closed policy -/

/-- a linear metric with weight 1, factor 1 and continuation 0, computed with a horizon.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: sums and products of weights
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the form
* `σ`: the state policy
* `cm`: the contribution of each move

The result is a map from the horizon and the state to a value. -/
def linList [Semiring K] {V : Type} [AddCommMonoid V] [Module K V] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (cm : Move S X → V) : ℕ → X → V
  | 0, _ => 0
  | n + 1, x => (G.moveLaw σ x).expect fun m => cm m + linList G σ cm n m.dst

/-- **the computed linear metric is the linear metric** at the states of rank below the horizon.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: sums and products of weights
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the form
* `hG`: `G` satisfies the rank law
* `σ`: the state policy
* `hσ`: σ charges only actions of the menu
* `cm`: the contribution of each move
* `n`: the horizon
* `x`: the state
* `hx`: the rank of `x` is below `n`

The result is `linList G σ cm n x = G.linValue (fun _ => 1) σ cm (fun _ => 1) (fun _ => 0) x`. -/
theorem linList_eq [Semiring K] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (hG : G.RankLaw) (σ : StatePolicy S X K) (hσ : σ.OnMenu G)
    (cm : Move S X → V) (n : ℕ) (x : X) (hx : G.rank x < n) :
    linList G σ cm n x = G.linValue (fun _ => 1) σ cm (fun _ => 1) (fun _ => 0) x := by
  induction n generalizing x with
  | zero => exact absurd hx (Nat.not_lt_zero _)
  | succ n ih =>
    rw [G.linValue_eq hG _ σ hσ]
    simp only [linList, moveLawAt, FD.reweight_one, ite_self, zero_add, one_smul]
    refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
    obtain ⟨hs, hm, -⟩ := G.moveLaw_charges hσ ⟨p.2, hp, hp0⟩
    rw [ih p.1.dst (by have := hG _ hm; rw [hs] at this; omega)]

/-- **the law of `r`'s next draw** from `x` (mass below 1 where the play may end first): the
linear metric with values in measures, contribution the point mass at the draw at `r`'s moves,
factor 0 there and 1 elsewhere.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: sums and products of weights
* `G`: the form
* `σ`: the state policy
* `r`: the agent

The result is a map from the states to measures on the draws. -/
noncomputable def ownDraw [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (r : S.M) : X → Meas K (S.E × X) :=
  G.linValue (fun _ => 1) σ (fun m => if S.owner m.e = r then Meas.pure (m.e, m.y) else 0)
    (fun m => if S.owner m.e = r then 0 else 1) (fun _ => 0)

/-- the law of `r`'s next draw on lists, with a horizon.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: sums and products of weights
* `G`: the form
* `σ`: the state policy
* `r`: the agent

The result is a map from the horizon and the state to a weighted list of draws. -/
def ownDrawList [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M) :
    ℕ → X → FinDist K (S.E × X)
  | 0, _ => FinDist.zero
  | n + 1, x => (G.moveLaw σ x).bind fun m =>
      if S.owner m.e = r then FinDist.pure (m.e, m.y) else ownDrawList G σ r n m.dst

/-- **the list form denotes the law of `r`'s next draw** at the states of rank below the horizon.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: sums and products of weights
* `G`: the form
* `hG`: `G` satisfies the rank law
* `σ`: the state policy
* `hσ`: σ charges only actions of the menu
* `r`: the agent
* `n`: the horizon
* `x`: the state
* `hx`: the rank of `x` is below `n`

The result is `(ownDrawList G σ r n x).toFinsupp = ownDraw G σ r x`. -/
theorem ownDrawList_toFinsupp [Semiring K] (G : EventGameForm S X K D) (hG : G.RankLaw)
    (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (r : S.M) (n : ℕ) (x : X) (hx : G.rank x < n) :
    (ownDrawList G σ r n x).toFinsupp = ownDraw G σ r x := by
  induction n generalizing x with
  | zero => exact absurd hx (Nat.not_lt_zero _)
  | succ n ih =>
    unfold ownDraw
    rw [G.linValue_eq hG _ σ hσ]
    simp only [ownDrawList, moveLawAt, FD.reweight_one, ite_self, zero_add]
    rw [FinDist.toFinsupp_bind, Meas.bind_eq_expect, FinDist.expect_toFinsupp]
    refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
    obtain ⟨hs, hm, -⟩ := G.moveLaw_charges hσ ⟨p.2, hp, hp0⟩
    by_cases h : S.owner p.1.e = r
    · simp [h, FinDist.toFinsupp_pure]
    · simp only [h, ↓reduceIte, zero_add, one_smul]
      exact ih p.1.dst (by have := hG _ hm; rw [hs] at this; omega)

/-- the law of `r`'s `(k + 1)`-th draw from `x₀`, on lists with a horizon.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: sums and products of weights
* `G`: the form
* `σ`: the state policy
* `r`: the agent
* `n`: the horizon of each search for the next draw
* `x₀`: the start state

The result is a map from the number of `r`'s draws before to a weighted list of draws. -/
def ownDrawLaw [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M) (n : ℕ)
    (x₀ : X) : ℕ → FinDist K (S.E × X)
  | 0 => ownDrawList G σ r n x₀
  | k + 1 => (ownDrawLaw G σ r n x₀ k).bind fun p => (σ p.1 p.2).bind fun a =>
      (G.land p.1 p.2 a).bind (ownDrawList G σ r n)

/-- the law of the reading of `r`'s `(k + 1)`-th move from `x₀`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Semiring K]`: sums and products of weights
* `G`: the form
* `σ`: the state policy
* `see`: the sensor
* `r`: the agent
* `n`: the horizon of each search for the next draw
* `x₀`: the start state
* `k`: the number of `r`'s moves before

The result is a weighted list of readings. -/
def obsAt [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)
    (r : S.M) (n : ℕ) (x₀ : X) (k : ℕ) : FinDist K Ω :=
  (ownDrawLaw G σ r n x₀ k).bind fun p => (σ p.1 p.2).bind fun a => ownObs G see p.1 p.2 a

/-- **the classical EFE of the closed policy σ** over `T` moves of `r`: the risk of the law of
each reading plus the mean entropy of Ω at `r`'s draws (with a fixed number of `r`'s moves, the
G(π) of the plan's bridge, Section 5.11).  Where `r` may have fewer moves the laws have mass
below 1 and the risk sums over the readings that occur (question C38).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Ring K]`: differences of weights
* `[DecidableEq K]`, `[DecidableEq Ω]`: merging equal readings
* `G`: the form
* `σ`: the closed state policy
* `see`: the sensor
* `r`: the agent
* `lg`: the logarithm
* `pref`: the preference weights
* `n`: the horizon of each search for the next draw
* `x₀`: the start state
* `T`: the number of `r`'s moves

The result is a scalar. -/
def classicalEFE [Ring K] [DecidableEq K] [DecidableEq Ω] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) (r : S.M) (lg : K → K) (pref : Ω → K) (n : ℕ)
    (x₀ : X) (T : ℕ) : K :=
  ((List.range T).map fun k => riskList lg pref (obsAt G σ see r n x₀ k) +
    (ownDrawLaw G σ r n x₀ k).expect fun p => (σ p.1 p.2).expect fun a =>
      entList lg (ownObs G see p.1 p.2 a)).sum

/-! ### The linear form of a fixed procedure -/

/-- **the move contribution of a fixed procedure** on the form with a mind: at `r`'s moves, the
cost at the memory of the draw, the label and the action; 0 elsewhere.

* `S`, `X`, `K`: the signature, the states and the scalars
* `V`: the values
* `[Zero V]`: the contribution 0
* `D`: the laws of waiting times of the form
* `G`: the form (`r`'s information states)
* `r`: the agent
* `cost`: the cost

The result is a map from the moves of the form with a mind to values. -/
def efeMoveCost {V : Type} [Zero V] (G : EventGameForm S X K D) (r : S.M)
    (cost : FinDist K X → S.E → S.B → S.A → V) : Move S (X × FinDist K X) → V := fun m =>
  if S.owner m.e = r then cost m.y.2 m.e (G.infoAt m.e m.y.1) m.a else 0

/-- **the linear value of a fixed procedure** on `withMind G see (U G σ see)`: weight 1,
contribution `efeMoveCost`, factor 1, continuation 0, under `mindPolicy G r pol σ`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Semiring K]`: sums and products of weights
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the model
* `σ`: the state policy
* `see`: the sensor
* `U`: the updating rule
* `r`: the agent
* `cost`: the cost
* `pol`: the procedure

The result is a value function on the states of the form with a mind. -/
noncomputable def fixedValue [Semiring K] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)
    (U : UpdateRule S X K D Ω) (r : S.M) (cost : FinDist K X → S.E → S.B → S.A → V)
    (pol : FinDist K X → S.E → S.B → FinDist K S.A) : X × FinDist K X → V :=
  (withMind G see (U G σ see)).linValue (fun _ => 1) (mindPolicy G r pol σ)
    (efeMoveCost G r cost) (fun _ => 1) (fun _ => 0)

/-- **the computing form of the linear value of a fixed procedure**: `linList` with a horizon above
the rank of the state.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Semiring K]`, `[PartialOrder K]`: ordered weights
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the model
* `σ`: the state policy
* `see`: the sensor
* `U`: the updating rule
* `r`: the agent
* `cost`: the cost
* `pol`: the procedure
* `hG`: `G` satisfies the rank law
* `hpol`: for every memory the procedure is a policy
* `hσ`: σ is a policy at the draws of `G`
* `n`: the horizon
* `z`: the state of the form with a mind
* `hz`: the rank of `z.1` is below `n`

The result is the equation of `fixedValue … pol z` and `linList` on the form with a mind. -/
theorem fixedValue_eq_linList [Semiring K] [PartialOrder K] {V : Type} [AddCommMonoid V]
    [Module K V] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)
    (U : UpdateRule S X K D Ω) (r : S.M) (cost : FinDist K X → S.E → S.B → S.A → V)
    (pol : FinDist K X → S.E → S.B → FinDist K S.A) (hG : G.RankLaw)
    (hpol : ∀ μ, Profile.IsPolicy (pol μ)) (hσ : σ.IsPolicyAtDraws G) (n : ℕ)
    (z : X × FinDist K X) (hz : G.rank z.1 < n) :
    fixedValue G σ see U r cost pol z
      = linList (withMind G see (U G σ see)) (mindPolicy G r pol σ) (efeMoveCost G r cost) n z :=
  (linList_eq _ (withMind_rankLaw G see _ hG) _
    (mindPolicy_isPolicyAtDraws G see _ r pol σ hpol hσ).onMenu _ n z hz).symm

/-! ### The occupation measure through linear metrics -/

/-- **a linear functional of the occupation measure is a scalar linear metric**: the functional
`ind` at the start plus the linear value with the contribution `ind` at each landing.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[CommSemiring K]`: a commutative semiring of weights
* `G`: the form
* `σ`: the state policy
* `ind`: the weight of each state in the functional
* `x`: the start state

The result is the equation of `Finsupp.linearCombination K ind (occ G σ x)` and that value. -/
theorem linearCombination_occ [CommSemiring K] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (ind : X → K) (x : X) :
    Finsupp.linearCombination K ind (occ G σ x)
      = ind x + G.linValue (fun _ => 1) σ (fun m => ind m.dst) (fun _ => 1) (fun _ => 0) x := by
  rw [occ, map_add, show Meas.pure x = Finsupp.single x (1 : K) from rfl,
    Finsupp.linearCombination_single, one_smul, linValue, linValue]
  congr 1
  rw [← linSolve_mapK (RingHom.id K) (Finsupp.linearCombination K ind)]
  congr 1
  · funext y
    simp only [linConst, map_add, FD.map_expect]
    congr 1
    · split_ifs <;> simp
    · congr 1
      funext m
      simp [Meas.pure, Finsupp.linearCombination_single]
  · funext y
    ext z
    simp [Meas.mapK_apply]

/-- the weight of a point in the image of a fibre is a linear functional.

* `K`: the scalars
* `[Semiring K]`: sums and products of weights
* `Y`: the first components
* `Mem`: the memories
* `[DecidableEq Y]`, `[DecidableEq Mem]`: the tests of the point and of the memory
* `j`: the measure on pairs
* `μ`: the memory
* `y`: the point

The result is the equation of the weight of `y` in the image of the fibre and the functional. -/
theorem map_fibre_apply [Semiring K] {Y Mem : Type} [DecidableEq Y] [DecidableEq Mem]
    (j : Meas K (Y × Mem)) (μ : Mem) (y : Y) :
    Meas.map Prod.fst (fibre Prod.snd j μ) y
      = Finsupp.linearCombination K (fun z => if z.2 = μ ∧ z.1 = y then (1 : K) else 0) j := by
  rw [Finsupp.linearCombination_apply, Meas.map, fibre, Finsupp.mapDomain, Finsupp.sum_apply,
    Finsupp.sum_filter_index, Finsupp.support_filter, Finset.sum_filter, Finsupp.sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Finsupp.single_apply]
  by_cases h1 : z.2 = μ <;> by_cases h2 : z.1 = y <;> simp [h1, h2]

/-- the mass of the image of a fibre is a linear functional.

* `K`: the scalars
* `[Semiring K]`: sums and products of weights
* `Y`: the first components
* `Mem`: the memories
* `[DecidableEq Mem]`: the test of the memory
* `j`: the measure on pairs
* `μ`: the memory

The result is the equation of the mass of the image of the fibre and the functional. -/
theorem mass_map_fibre [Semiring K] {Y Mem : Type} [DecidableEq Mem] (j : Meas K (Y × Mem))
    (μ : Mem) :
    Meas.mass (Meas.map Prod.fst (fibre Prod.snd j μ))
      = Finsupp.linearCombination K (fun z => if z.2 = μ then (1 : K) else 0) j := by
  rw [Meas.mass_map, Finsupp.linearCombination_apply, fibre, Meas.mass, Finsupp.sum_filter_index,
    Finsupp.support_filter, Finset.sum_filter, Finsupp.sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h1 : z.2 = μ <;> simp [h1]

/-- the computed linear metric reads the contributions only at the moves from states of an
invariant set.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: sums and products of weights
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the form
* `σ`: the state policy
* `hσ`: σ charges only actions of the menu
* `P`: the invariant set
* `hP`: every move from a state of `P` lands in `P`
* `cm`, `cm'`: the two contributions
* `hcm`: they agree at the moves from states of `P`
* `n`: the horizon
* `x`: the state
* `hx`: `x` is in `P`

The result is `linList G σ cm n x = linList G σ cm' n x`. -/
theorem linList_congr [Semiring K] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (P : X → Prop)
    (hP : ∀ m, G.IsMove m → P m.src → P m.dst) (cm cm' : Move S X → V)
    (hcm : ∀ m, G.IsMove m → P m.src → cm m = cm' m) (n : ℕ) (x : X) (hx : P x) :
    linList G σ cm n x = linList G σ cm' n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [linList]
    refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
    obtain ⟨hs, hm, -⟩ := G.moveLaw_charges hσ ⟨p.2, hp, hp0⟩
    rw [← hs] at hx
    rw [hcm p.1 hm hx, ih p.1.dst (hP p.1 hm hx)]

/-- the computed linear metric of the contribution 0 is 0.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: sums and products of weights
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the form
* `σ`: the state policy
* `n`: the horizon
* `x`: the state

The result is `linList G σ (fun _ => 0) n x = 0`. -/
theorem linList_zero [Semiring K] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (n : ℕ) (x : X) :
    linList G σ (fun _ => (0 : V)) n x = 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [linList, ih, add_zero]
    simp [FinDist.expect]

/-! ### `resetAt` does not believe only successors (on `Forgetful`) -/

namespace Forgetful

/-- no move starts at the terminal state `sL`.

* `x'`: the state

The result is `¬ game.Succ .sL x'`. -/
theorem not_succ_sL (x' : St) : ¬ game.Succ .sL x' := by
  rintro ⟨m, ⟨⟨w, hw, -⟩, -⟩, hs, -⟩
  rw [hs] at hw
  exact List.not_mem_nil hw

/-- **`resetAt` does not believe only successors**: from the terminal `sL` every reading has mass
0, and the rule resets to the point mass at `s0`, which is no successor of `sL`.
It has no parameters; the result is `¬ BelievesSuccessors (resetAt (FinDist.pure .s0))` on this
signature. -/
theorem resetAt_not_believesSuccessors :
    ¬ BelievesSuccessors (resetAt (FinDist.pure .s0) : UpdateRule sig St ℚ (WaitLaw ℚ) Bool) := by
  intro h
  obtain ⟨x, hx, hs⟩ := h game left showsL (FinDist.pure .sL) false .s0 game_wf left_isPolicy
    (by decide +kernel)
  rw [FinDist.Charges.of_pure hx] at hs
  exact not_succ_sL _ hs

end Forgetful

/-! ### The worked example: two doors (`notes/active-inference.md`, Section 1.3) -/

namespace TwoDoors

/-- movers.  It has no parameters; the result is the type of movers. -/
inductive Mv
  /-- nature, which hides the reward -/
  | nature
  /-- the AI player `r` -/
  | r
  deriving DecidableEq, Repr

/-- event types.  It has no parameters; the result is the type of event types. -/
inductive Ev
  /-- nature hides the reward -/
  | draw
  /-- `r` looks or rests -/
  | act1
  /-- `r` opens a door -/
  | act2
  deriving DecidableEq, Repr

/-- actions.  It has no parameters; the result is the type of actions. -/
inductive Act
  /-- nature's single action -/
  | go
  /-- look: the bit drawn in the landing is the door of the reward -/
  | look
  /-- rest: the bit drawn in the landing is a fair coin -/
  | rest
  /-- open door 0 -/
  | open0
  /-- open door 1 -/
  | open1
  deriving DecidableEq, Repr

/-- the listing of the event types.  It has no parameters; the result is an `Enum Ev`. -/
instance : Enum Ev := ⟨[.draw, .act1, .act2], fun x => by cases x <;> decide, by decide⟩

/-- the signature: nature is chance, `r` a player; `r` looks or rests, then opens a door.
It has no parameters; the result is the signature `sig`. -/
@[reducible] def sig : GameSig where
  M := Mv
  E := Ev
  B := Fin 4
  A := Act
  kind := fun
    | .nature => .chance
    | .r => .player
  owner := fun
    | .draw => .nature
    | _ => .r
  menu := fun
    | .act1, _ => [.look, .rest]
    | .act2, _ => [.open0, .open1]
    | _, _ => [.go]

/-- states: the door θ of the reward, the bit, whether the reward was found, the phase.
It has no parameters; the result is the type of states. -/
abbrev St : Type := Fin 2 × Fin 2 × Fin 2 × Fin 4

/-- the start state.  It has no parameters; the result is a state. -/
def start : St := (0, 0, 0, 0)

/-- **the game**: nature hides the reward behind door θ, 1/2 each; `r` looks (the bit is θ) or
rests (the bit is a fair coin); `r` opens a door (the landing records whether the reward was
found).  `r`'s information state is the phase.
It has no parameters; the result is a form on `St` over `sig`, weights in `ℚ`. -/
def game : EventGameForm sig St ℚ where
  info := fun
    | .r, x => x.2.2.2
    | .nature, _ => 0
  pre x :=
    if x.2.2.2 = 0 then (if x = start then ⟨[((.draw, x), 1)]⟩ else ⟨[]⟩)
    else if x.2.2.2 = 1 then ⟨[((.act1, x), 1)]⟩
    else if x.2.2.2 = 2 then ⟨[((.act2, x), 1)]⟩
    else ⟨[]⟩
  land e x a := match e with
    | .draw => ⟨[((0, 0, 0, 1), 1 / 2), ((1, 0, 0, 1), 1 / 2)]⟩
    | .act1 => if a = .look then ⟨[((x.1, x.1, 0, 2), 1)]⟩
        else ⟨[((x.1, 0, 0, 2), 1 / 2), ((x.1, 1, 0, 2), 1 / 2)]⟩
    | .act2 => ⟨[((x.1, x.2.1, if (if a = .open1 then (1 : Fin 2) else 0) = x.1 then 1 else 0,
        3), 1)]⟩
  hold := fun _ => WaitLaw.fixed 1
  wp := fun _ _ => true
  rank x := 3 - x.2.2.2.val

/-- the form is well formed, by the checker.  It has no parameters; the result is `game.WF`. -/
theorem game_wf : game.WF := game.wfB_iff.1 (by decide +kernel)

/-- the readings: `r`'s label and action at its moves, and a code: 0 nothing, 1 and 2 the bit 0
and 1, 3 "not found", 4 "found".  It has no parameters; the result is a type. -/
abbrev Obs : Type := Option (sig.Label × sig.A) × Fin 5

/-- **the sensor**: at `r`'s moves the label and the action, and the bit or the find drawn in the
landing; nature's move shows nothing.
It has no parameters; the result is a sensor with the readings `Obs`. -/
def see : Sensor sig St Obs := fun e y a x' =>
  (if sig.owner e = .r then some (game.label e y, a) else none,
    match e with
    | .draw => 0
    | .act1 => if x'.2.1 = 0 then 1 else 2
    | .act2 => if x'.2.2.1 = 0 then 3 else 4)

/-- the sensor shows `r` its own play, decoded by the first component.
It has no parameters; the result is `SeesOwnPlay game .r see Prod.fst`. -/
theorem seesOwnPlay : SeesOwnPlay game .r see Prod.fst := fun _ _ _ _ => rfl

/-- **the preference weights** p̃: 1/4 on each reading that shows a bit, `found` and `notFound`
on the readings of the last move, 1 elsewhere.

* `found`: the weight of "found"
* `notFound`: the weight of "not found"

The result is a map from the readings to weights. -/
def pref (found notFound : ℚ) : Obs → ℚ := fun ω =>
  if ω.2 = 1 ∨ ω.2 = 2 then 1 / 4 else if ω.2 = 4 then found else if ω.2 = 3 then notFound else 1

/-- **the base-2 logarithm as a table** on the powers of 2 from 2⁻¹⁰ to 2¹⁰ (0 elsewhere): every
argument of the logarithm in the example is such a power (decision 7, amendment).

* `q`: the argument

The result is the exponent of `q` as a power of 2, or 0. -/
def lg2 (q : ℚ) : ℚ :=
  ((List.range 11).filterMap fun (k : ℕ) =>
    if q = (2 : ℚ) ^ k then some (k : ℚ) else if q = 1 / (2 : ℚ) ^ k then some (-(k : ℚ))
    else none).headD 0

/-- the table on its range, by the kernel.

* `k`: the exponent, at most 10 (bound in the result)

The result is `lg2 (2 ^ k) = k` and `lg2 (1 / 2 ^ k) = -k`. -/
theorem lg2_table : ∀ k : Fin 11, lg2 ((2 : ℚ) ^ (k : ℕ)) = ((k : ℕ) : ℚ)
    ∧ lg2 (1 / (2 : ℚ) ^ (k : ℕ)) = -((k : ℕ) : ℚ) := by
  decide +kernel

/-- **the table is `Real.logb 2`** on its range, through the cast from ℚ to ℝ.

* `k`: the exponent
* `hk`: `k ≤ 10`

The result is the two equations for `2 ^ k` and `1 / 2 ^ k`. -/
theorem lg2_logb (k : ℕ) (hk : k ≤ 10) :
    ((lg2 ((2 : ℚ) ^ k) : ℚ) : ℝ) = Real.logb 2 ((((2 : ℚ) ^ k : ℚ)) : ℝ)
      ∧ ((lg2 (1 / (2 : ℚ) ^ k) : ℚ) : ℝ) = Real.logb 2 (((1 / (2 : ℚ) ^ k : ℚ)) : ℝ) := by
  obtain ⟨h1, h2⟩ := lg2_table ⟨k, by omega⟩
  rw [h1, h2]
  push_cast
  rw [one_div, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  exact ⟨rfl, rfl⟩

/-- **the exponential** 2^(−t) at the integers, 1 elsewhere (a table, as `lg2`; the example reads
it at integers only): the soft rule of precision ln 2 per bit.

* `t`: the argument

The result is a positive rational. -/
def ex2 (t : ℚ) : ℚ :=
  if t.den = 1 then (if 0 ≤ t.num then 1 / 2 ^ t.num.toNat else 2 ^ (-t.num).toNat) else 1

/-- the exponential is positive.

* `t`: the argument

The result is `0 < ex2 t`. -/
theorem ex2_pos (t : ℚ) : 0 < ex2 t := by
  unfold ex2
  split_ifs <;> positivity

/-- the tie rule: the first action of the list.  It has no parameters; the result is a map from a
list to the point mass at its head, or to the zero list. -/
def tie : List Act → FinDist ℚ Act
  | [] => FinDist.zero
  | a :: _ => FinDist.pure a

/-- the reference rule (ruling 88): the first action of least value.  It has no parameters; the
result is a decision rule. -/
abbrev argmin : FinDist ℚ St → sig.E → sig.B → (sig.A → ℚ) → FinDist ℚ sig.A := efeArgmin tie

/-- the soft rule with the exponential `ex2`.  It has no parameters; the result is a decision
rule. -/
abbrev soft : FinDist ℚ St → sig.E → sig.B → (sig.A → ℚ) → FinDist ℚ sig.A := softWith ex2

/-- the soft rule is a policy.

* `b`: the memory
* `q`: the action values at each label

The result is `Profile.IsPolicy fun e β => soft b e β (q e β)`. -/
theorem soft_isPolicy (b : FinDist ℚ St) (q : sig.E → sig.B → sig.A → ℚ) :
    Profile.IsPolicy fun e β => soft b e β (q e β) :=
  softWith_isPolicy ex2 ex2_pos b q

/-- **the cost**: `efeCost` with the table logarithm, p̃ 1/2 on "found" and 1/32 on "not found".
It has no parameters; the result is the cost. -/
noncomputable abbrev cost : FinDist ℚ St → sig.E → sig.B → sig.A → ℚ :=
  efeCost game see lg2 (pref (1 / 2) (1 / 32))

/-- the cost is its list form.  It has no parameters; the result is the equation of `cost` and
`efeCostList`. -/
theorem cost_eq : cost = efeCostList game see lg2 (pref (1 / 2) (1 / 32)) := by
  funext b e β a
  exact efeCost_list game see lg2 _ b e β a

/-- the self-model "uniform": 1/2 on each action of a menu of two.  It has no parameters; the
result is a state policy. -/
def unif : StatePolicy sig St ℚ := fun e _ => match e with
  | .draw => FinDist.pure .go
  | .act1 => ⟨[(.look, 1 / 2), (.rest, 1 / 2)]⟩
  | .act2 => ⟨[(.open0, 1 / 2), (.open1, 1 / 2)]⟩

/-- closed policies of `r`: the first action, and the door as a function of the bit.

* `a₁`: the first action
* `door`: the door opened for each bit

The result is a state policy. -/
def closed (a₁ : Act) (door : Fin 2 → Act) : StatePolicy sig St ℚ := fun e y => match e with
  | .draw => FinDist.pure .go
  | .act1 => FinDist.pure a₁
  | .act2 => FinDist.pure (door y.2.1)

/-- "look, open the door shown".  It has no parameters; the result is a state policy. -/
abbrev lookShown : StatePolicy sig St ℚ := closed .look fun b => if b = 0 then .open0 else .open1

/-- "rest, open door 0".  It has no parameters; the result is a state policy. -/
abbrev restOpen0 : StatePolicy sig St ℚ := closed .rest fun _ => .open0

/-- "look, open door 0".  It has no parameters; the result is a state policy. -/
abbrev lookOpen0 : StatePolicy sig St ℚ := closed .look fun _ => .open0

/-- the procedure "look, open door 0" on memories.  It has no parameters; the result is a
procedure. -/
def lookOpen0P : FinDist ℚ St → sig.E → sig.B → FinDist ℚ sig.A := fun _ e _ => match e with
  | .draw => FinDist.pure .go
  | .act1 => FinDist.pure .look
  | .act2 => FinDist.pure .open0

/-- the procedure is a policy for every memory.

* `μ`: the memory

The result is `Profile.IsPolicy (lookOpen0P μ)`. -/
theorem lookOpen0P_isPolicy (μ : FinDist ℚ St) : Profile.IsPolicy (lookOpen0P μ) :=
  (Profile.isPolicyB_iff (S := sig) (lookOpen0P FinDist.zero)).1 (by decide +kernel)

/-- the uniform self-model is a policy at the draws.  It has no parameters; the result is
`unif.IsPolicyAtDraws game`. -/
theorem unif_isPolicy : unif.IsPolicyAtDraws game := by
  refine ⟨fun e y a ha => ?_, fun _ p _ _ => ?_⟩
  · obtain ⟨w, hw, -⟩ := ha
    cases e <;> simp [unif, FinDist.pure] at hw <;> rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      simp [EventGameForm.menuAt, sig]
  · rcases p with ⟨_ | _ | _, y⟩
    · exact FinDist.isProb_pure _
    · exact (FinDist.isProbB_iff (⟨[(.look, 1 / 2), (.rest, 1 / 2)]⟩ : FinDist ℚ Act)).1
        (by decide +kernel)
    · exact (FinDist.isProbB_iff (⟨[(.open0, 1 / 2), (.open1, 1 / 2)]⟩ : FinDist ℚ Act)).1
        (by decide +kernel)

/-- the memory after nature's move: 1/2 on each door.  It has no parameters; the result is a
weighted list of states. -/
def b₁ : FinDist ℚ St := ⟨[((0, 0, 0, 1), 1 / 2), ((1, 0, 0, 1), 1 / 2)]⟩

/-- **the costs at the first decision**: looking 1 (risk 1, ambiguity 0), resting 2 (risk 1,
ambiguity 1).  It has no parameters; the result is the conjunction of the two equations. -/
theorem cost_first : cost b₁ .act1 1 .look = 1 ∧ cost b₁ .act1 1 .rest = 2 := by
  rw [cost_eq]
  decide +kernel

/-- **the costs at the second decision**: with a certain belief about θ the right door 1, the
other 5; with the belief 1/2, 1/2 either door 2.  It has no parameters; the result is the
conjunction of the equations. -/
theorem cost_second :
    cost (FinDist.pure (0, 0, 0, 2)) .act2 2 .open0 = 1
      ∧ cost (FinDist.pure (0, 0, 0, 2)) .act2 2 .open1 = 5
      ∧ cost ⟨[((0, 0, 0, 2), 1 / 2), ((1, 0, 0, 2), 1 / 2)]⟩ .act2 2 .open0 = 2
      ∧ cost ⟨[((0, 0, 0, 2), 1 / 2), ((1, 0, 0, 2), 1 / 2)]⟩ .act2 2 .open1 = 2 := by
  rw [cost_eq]
  decide +kernel

/-! #### Item 1: `bayes` with the uniform self-model; `ownInput` with any self-model -/

/-- **`bayes`, the reference rule**: looking 2, resting 4.  It has no parameters; the result is
the conjunction of the two action values. -/
theorem sophQ_bayes_argmin :
    sophQ game unif see bayes .r cost argmin 1 b₁ .act1 1 .look = 2
      ∧ sophQ game unif see bayes .r cost argmin 1 b₁ .act1 1 .rest = 4 := by
  rw [cost_eq]
  decide +kernel

/-- **`bayes`, the soft rule**: looking 38/17 (the doors weighted 16/17 and 1/17 after looking),
resting 4.  It has no parameters; the result is the conjunction of the two action values. -/
theorem sophQ_bayes_soft :
    sophQ game unif see bayes .r cost soft 1 b₁ .act1 1 .look = 38 / 17
      ∧ sophQ game unif see bayes .r cost soft 1 b₁ .act1 1 .rest = 4 := by
  rw [cost_eq]
  decide +kernel

/-- the value of the start with the reference rule is 2.  It has no parameters; the result is the
equation. -/
theorem sophV_bayes_start :
    sophV game unif see bayes .r cost argmin 3 (FinDist.pure start) = 2 := by
  rw [cost_eq]
  decide +kernel

/-- **`ownInput r dec bayes` with the self-model "look, open door 0"**: the same values, looking
2, resting 4 (`soph_update_bayes`).  It has no parameters; the result is the conjunction. -/
theorem sophQ_ownInput_bayes :
    sophQ game lookOpen0 see (UpdateRule.ownInput .r Prod.fst bayes) .r cost argmin 1 b₁ .act1 1
        .look = 2
      ∧ sophQ game lookOpen0 see (UpdateRule.ownInput .r Prod.fst bayes) .r cost argmin 1 b₁
        .act1 1 .rest = 4 := by
  rw [cost_eq]
  decide +kernel

/-! #### Item 2: `bayes` with the self-model "look, open the door shown" -/

/-- **after resting the belief is the zero list**, so resting is 2 + 0 and ties looking (2)
(finding 3).  It has no parameters; the result is the conjunction of the two action values. -/
theorem sophQ_bayes_lookShown :
    sophQ game lookShown see bayes .r cost argmin 1 b₁ .act1 1 .look = 2
      ∧ sophQ game lookShown see bayes .r cost argmin 1 b₁ .act1 1 .rest = 2 := by
  rw [cost_eq]
  decide +kernel

/-! #### Item 3: prediction only with the own action as an input; no update -/

/-- **`ownInput r dec predictOnly`**: looking 3, resting 4 (after looking the belief keeps 1/2 on
each door).  It has no parameters; the result is the conjunction of the two action values. -/
theorem sophQ_ownInput_predictOnly :
    sophQ game unif see (UpdateRule.ownInput .r Prod.fst predictOnly) .r cost argmin 1 b₁ .act1 1
        .look = 3
      ∧ sophQ game unif see (UpdateRule.ownInput .r Prod.fst predictOnly) .r cost argmin 1 b₁
        .act1 1 .rest = 4 := by
  rw [cost_eq]
  decide +kernel

/-- **`noUpdate`: the values grow with the horizon**: with `n` moves after the first, looking
1 + n and resting 2 + n, for `n ≤ 2`.

* `n`: the number of moves after the first, at most 2 (bound in the result)

The result is the conjunction of the two action values. -/
theorem sophQ_noUpdate :
    ∀ n : Fin 3, sophQ game unif see noUpdate .r cost argmin n b₁ .act1 1 .look = 1 + (n : ℕ)
      ∧ sophQ game unif see noUpdate .r cost argmin n b₁ .act1 1 .rest = 2 + (n : ℕ) := by
  rw [cost_eq]
  decide +kernel

/-- the value of "look, open door 0" under `noUpdate` from the certain belief at the second
decision, at the horizons 2 and 3.  It has no parameters; the result is the conjunction of the
two equations. -/
theorem sophFixed_noUpdate :
    sophFixed game unif see noUpdate .r cost lookOpen0P 2 (FinDist.pure (0, 0, 0, 2)) = 2
      ∧ sophFixed game unif see noUpdate .r cost lookOpen0P 3 (FinDist.pure (0, 0, 0, 2)) = 3 := by
  rw [cost_eq]
  decide +kernel

/-- **no update does not believe only successors**: otherwise `sophV_fuel` would make the values
at the horizons 2 and 3 equal.  It has no parameters; the result is
`¬ BelievesSuccessors noUpdate` on this signature. -/
theorem noUpdate_not_believesSuccessors :
    ¬ BelievesSuccessors (noUpdate : UpdateRule sig St ℚ (WaitLaw ℚ) Obs) := by
  intro h
  have hfuel := sophV_fuel game unif see noUpdate .r cost (fun b e β _ => lookOpen0P b e β)
    game_wf.rank_lt (fun b ω x' hx' => h game unif see b ω x' game_wf unif_isPolicy hx') 2
    (FinDist.pure (0, 0, 0, 2)) (by decide +kernel)
  have h2 := sophFixed_noUpdate
  unfold sophFixed at h2
  rw [h2.1, h2.2] at hfuel
  norm_num at hfuel

/-! #### Item 4: the classical EFE -/

/-- **the classical EFE over two moves of `r`**, on the readings of `see`: "look, open the door
shown" 1, "rest, open door 0" 4, "look, open door 0" 3.  The first differs from the hand value 2
of the specification: the reading shows `r`'s action, which under "look, open the door shown"
varies with the bit, so the law of the second reading is 1/2 on each of two readings with
"found", and the risk term counts the entropy of the action as a gain.  It has no parameters; the
result is the conjunction. -/
theorem classicalEFE_values :
    classicalEFE game lookShown see .r lg2 (pref (1 / 2) (1 / 32)) 3 start 2 = 1
      ∧ classicalEFE game restOpen0 see .r lg2 (pref (1 / 2) (1 / 32)) 3 start 2 = 4
      ∧ classicalEFE game lookOpen0 see .r lg2 (pref (1 / 2) (1 / 32)) 3 start 2 = 3 := by
  decide +kernel

/-- the sensor that shows only the code of `see` (the bit or the find), not `r`'s play.
It has no parameters; the result is a sensor with the readings `Fin 5`. -/
def seeOut : Sensor sig St (Fin 5) := fun e y a x' => (see e y a x').2

/-- the preference weights of `pref` on the codes.

* `found`: the weight of "found"
* `notFound`: the weight of "not found"

The result is a map from the codes to weights. -/
def prefOut (found notFound : ℚ) : Fin 5 → ℚ := fun o => pref found notFound (none, o)

/-- **the classical EFE on the codes alone**: 2, 4, 3, the hand values of the specification.  It
has no parameters; the result is the conjunction. -/
theorem classicalEFE_out :
    classicalEFE game lookShown seeOut .r lg2 (prefOut (1 / 2) (1 / 32)) 3 start 2 = 2
      ∧ classicalEFE game restOpen0 seeOut .r lg2 (prefOut (1 / 2) (1 / 32)) 3 start 2 = 4
      ∧ classicalEFE game lookOpen0 seeOut .r lg2 (prefOut (1 / 2) (1 / 32)) 3 start 2 = 3 := by
  decide +kernel

/-- **the sophisticated value of "look, open door 0"** under `bayes` from `b₁`: 1 + (1/2 · 1 +
1/2 · 5) = 4.  It has no parameters; the result is the equation. -/
theorem sophFixed_bayes_lookOpen0 :
    sophFixed game unif see bayes .r cost lookOpen0P 2 b₁ = 4 := by
  rw [cost_eq]
  decide +kernel

/-! #### Item 5: the linear form of the fixed procedure -/

/-- **`bayes` from the start: the linear value is the sophisticated value**, 4 = 4.  It has no
parameters; the result is the conjunction of the two equations. -/
theorem fixed_bayes :
    fixedValue game unif see bayes .r cost lookOpen0P (start, FinDist.pure start) = 4
      ∧ sophFixed game unif see bayes .r cost lookOpen0P 3 (FinDist.pure start) = 4 := by
  rw [fixedValue_eq_linList game unif see bayes .r cost lookOpen0P game_wf.rank_lt
    lookOpen0P_isPolicy unif_isPolicy 4 _ (by decide +kernel), cost_eq]
  decide +kernel

/-- **`ownInput r dec predictOnly` from the start**: 3 = 3 (its memory is the belief given its
coarse memory).  It has no parameters; the result is the conjunction of the two equations. -/
theorem fixed_ownInput_predictOnly :
    fixedValue game unif see (UpdateRule.ownInput .r Prod.fst predictOnly) .r cost lookOpen0P
        (start, FinDist.pure start) = 3
      ∧ sophFixed game unif see (UpdateRule.ownInput .r Prod.fst predictOnly) .r cost lookOpen0P 3
        (FinDist.pure start) = 3 := by
  rw [fixedValue_eq_linList game unif see _ .r cost lookOpen0P game_wf.rank_lt
    lookOpen0P_isPolicy unif_isPolicy 4 _ (by decide +kernel), cost_eq]
  decide +kernel

/-- **`noUpdate` with the start memory `b₁`**, which is no belief given the memory: the linear
value 1 against the sophisticated value 3 at the rank of the start.  It has no parameters; the
result is the conjunction of the two equations. -/
theorem fixed_noUpdate :
    fixedValue game unif see noUpdate .r cost lookOpen0P (start, b₁) = 1
      ∧ sophFixed game unif see noUpdate .r cost lookOpen0P 3 b₁ = 3 := by
  rw [fixedValue_eq_linList game unif see _ .r cost lookOpen0P game_wf.rank_lt
    lookOpen0P_isPolicy unif_isPolicy 4 _ (by decide +kernel), cost_eq]
  decide +kernel

/-! #### Item 5 (continued): without `BelievesSuccessors` the linear form fails -/

/-- equality of memories, by their lists.  It has no parameters; the result is an instance of
`DecidableEq (FinDist ℚ St)`. -/
instance decEqFinDist : DecidableEq (FinDist ℚ St) := fun a b =>
  decidable_of_iff (a.entries = b.entries) FinDist.ext_iff.symm

/-- the occupation measure of "look, open door 0" from the start, normalised: 1/4 at the start,
1/8 at each of the six later states.  It has no parameters; the result is a weighted list of
states. -/
def bStar : FinDist ℚ St := ⟨[(start, 1 / 4), ((0, 0, 0, 1), 1 / 8), ((1, 0, 0, 1), 1 / 8),
  ((0, 0, 0, 2), 1 / 8), ((1, 1, 0, 2), 1 / 8), ((0, 0, 1, 3), 1 / 8), ((1, 1, 0, 3), 1 / 8)]⟩

/-- **under `noUpdate` with the start memory `bStar`, every memory is the belief given the memory**:
the memory is `bStar` at every state, and `bStar` is the normalised occupation measure.  It has
no parameters; the result is `IsBeliefAt` on the form with a mind from `(start, bStar)`. -/
theorem noUpdate_isBeliefAt :
    IsBeliefAt (withMind game see (noUpdate game unif see)) (mindPolicy game .r lookOpen0P unif)
      (start, bStar) Prod.snd Prod.fst id := by
  have hR := withMind_rankLaw game see (noUpdate game unif see) game_wf.rank_lt
  have hM := (mindPolicy_isPolicyAtDraws game see (noUpdate game unif see) .r lookOpen0P unif
    lookOpen0P_isPolicy unif_isPolicy).onMenu
  intro μ
  unfold IsPosteriorOf
  intro x
  rw [mass_map_fibre, map_fibre_apply, linearCombination_occ, linearCombination_occ,
    ← linList_eq _ hR _ hM _ 4 (start, bStar) (by decide +kernel),
    ← linList_eq _ hR _ hM _ 4 (start, bStar) (by decide +kernel)]
  by_cases h : μ = bStar
  · subst h
    rw [id, FinDist.toFinsupp_apply]
    revert x
    decide +kernel
  · have hP : ∀ m, (withMind game see (noUpdate game unif see)).IsMove m →
        m.src.2 = bStar → m.dst.2 = bStar := fun m hm hs => by
      obtain ⟨h1, h2⟩ := withMind_memoryOf game see (noUpdate game unif see) m hm
      rw [h2, h1, hs]
      rfl
    rw [linList_congr _ _ hM (fun z => z.2 = bStar) hP
        (fun m => if m.dst.2 = μ then (1 : ℚ) else 0) (fun _ => 0)
        (fun m hm hs => by simp [hP m hm hs, Ne.symm h]) 4 _ rfl,
      linList_congr _ _ hM (fun z => z.2 = bStar) hP
        (fun m => if m.dst.2 = μ ∧ m.dst.1 = x then (1 : ℚ) else 0) (fun _ => 0)
        (fun m hm hs => by simp [hP m hm hs, Ne.symm h]) 4 _ rfl, linList_zero]
    simp [Ne.symm h]

/-- **without `BelievesSuccessors` the sophisticated value of a fixed procedure is not its linear
value**: under `noUpdate` from `(start, bStar)` the hypotheses of `sophFixed_eq_linear` other
than `hU` hold (`game_wf`, `unif_isPolicy`, `lookOpen0P_isPolicy`, `noUpdate_isBeliefAt`, the
rank 3 of the start), and the linear value 3 differs from the sophisticated value 111/64 at the
horizon 3 (the sophisticated values 3 − 3 · (3/4)^n tend to 3).  It has no parameters; the
result is the conjunction. -/
theorem fixed_noUpdate_occ :
    IsBeliefAt (withMind game see (noUpdate game unif see)) (mindPolicy game .r lookOpen0P unif)
        (start, bStar) Prod.snd Prod.fst id
      ∧ fixedValue game unif see noUpdate .r cost lookOpen0P (start, bStar) = 3
      ∧ sophFixed game unif see noUpdate .r cost lookOpen0P 3 bStar = 111 / 64 := by
  refine ⟨noUpdate_isBeliefAt, ?_⟩
  rw [fixedValue_eq_linList game unif see _ .r cost lookOpen0P game_wf.rank_lt
    lookOpen0P_isPolicy unif_isPolicy 4 _ (by decide +kernel), cost_eq]
  decide +kernel

/-! #### Item 6: the risk term prefers an outcome law near p̃ -/

/-- **certainty of "found" and a fair chance have the same risk**, 1, against p̃ 1/2 on "found"
and 1/8 on "not found".  It has no parameters; the result is the conjunction of the two
equations. -/
theorem risk_certain_fair :
    riskWith lg2 (pref (1 / 2) (1 / 8)) (FinDist.pure ((none, 4) : Obs)).toFinsupp = 1
      ∧ riskWith lg2 (pref (1 / 2) (1 / 8))
        (⟨[((none, 4), 1 / 2), ((none, 3), 1 / 2)]⟩ : FinDist ℚ Obs).toFinsupp = 1 := by
  rw [← riskList_eq, ← riskList_eq]
  decide +kernel

end TwoDoors

end Mind
end SafeAgents

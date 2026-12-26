import Trial.Power.WholeMetricNumbers
import Trial.Power.CompoundSingle

/-!
# Trial: the complete weighted metric on models of the Round domain

The characterisation of the complete weighted metric (`Trial/Power/WholeMetricIff.lean`) is about
hierarchies of models. This file says what it means for one model of the Round domain, in which
everybody acts in rounds. Such a model is read as a hierarchy of one model (`RoundModel.hier`): the
waypoints of a human are the next states, the weight of a waypoint is the mass of that state, and
every round takes the time 1.

* `RoundModel.hier_class`: with positive masses, positive numbers of humans and a policy on the
  robot's menus the reading belongs to the class of the axioms.
* `RoundModel.hier_metricV`: the count is N2-w (`n2WeightCount`), with the discount `e^(−ω_H)` per
  round.
* `RoundModel.hier_metricL_edge`, `RoundModel.hier_metricL_move`: with `V_L = 2^(−η L)`,
  `V_L(s) = κ (1 − γ) 2^(−η P(s)) + γ E[V_L(s′)]` for `γ = e^(−ω_r)`, off the terminal states. With
  the unit `κ = 1/(1 − γ)` this is the recursion of the EMPO paper at its exponent `ρ = 1`
  (`hier_metricL_paper`).
* `metricAxiomsUnit_round`: so whoever accepts the axioms on hierarchies has these formulas on every
  model of the Round domain, with the same numbers everywhere.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open WholeAgg WholeLow WholeMetric

namespace RoundModel

variable {n : ℕ} {St Ar Ah Γ : Type}

/-- **A model of the Round domain as a hierarchy of one model** (for review): its reading
`wayModel`, with no refinement.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `RoundModel` (implicit)
* `M`: the model
* `πr`: the robot's policy
* `ω`: the number of humans for whom each player stands

The result is a hierarchy on the tree with one node. -/
noncomputable def hier (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar) (ω : Fin n → ℝ) :
    Hierarchy ℝ ℝ (Fin n) Ah Ar Unit fun _ => St :=
  Hierarchy.single (M.wayModel πr) ω

/-- the edge counts of that reading: 1 at every terminal state.

* `n`, `St`: the players and the states

The result is a count for each situation. -/
def hierBar (n : ℕ) (St : Type) : Fin n → Sit Unit (fun _ => St) → ℝ :=
  Hierarchy.singleBar fun _ _ => 1

/-- **The reading belongs to the class of the axioms.**

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `RoundModel` (implicit)
* `M`: the model (implicit)
* `hM`: its laws
* `πr`: the robot's policy (implicit)
* `hπ`: it is a policy on the robot's menus
* `hmass`: the masses of the states are positive
* `ω`: the numbers of humans (implicit)
* `hω`: they are positive

The result is `MetricClass` for the reading. -/
theorem hier_class {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF) {πr : St → FinDist ℝ Ar}
    (hπ : IsPolicy M.robotMenu πr) (hmass : ∀ s, 0 < M.mass s) {ω : Fin n → ℝ}
    (hω : ∀ h, 0 < ω h) : MetricClass Unit _ (M.hier πr ω) (hierBar n St) where
  timed :=
    { lawful := Hierarchy.single_lawful (wayModel_rankLaw hM.form πr) ω
      sound := Hierarchy.single_sound (wayModel_sound hM hπ hmass) hω
      flow := Hierarchy.single_flowLaw (fun s hs m hm => (wayModel_move hM hπ s hs m hm).2) ω
      wait_nonneg := fun _ s hs m hm => by
        rw [(wayModel_move hM hπ s hs m hm).1]
        exact zero_le_one }
  aim_nonneg _ h s y d hd := by
    change d ∈ (if M.terminal s then (0 : Meas ℝ ℝ)
      else M.aimProb πr h s y.2 • Meas.pure (1 : ℝ)).support at hd
    split_ifs at hd with hs
    · rw [Finsupp.support_zero] at hd
      exact absurd hd (Finset.notMem_empty d)
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset (Finsupp.support_smul hd))]
      exact zero_le_one
  one_le h s := by
    unfold hierBar Hierarchy.singleBar
    split <;> exact le_rfl

/-- **The count of the metric on a Round model is N2-w.**

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `RoundModel` (implicit)
* `M`: the model (implicit)
* `hM`: the laws of its form
* `πr`: the robot's policy
* `ω`: the numbers of humans
* `m`: the parameters of the metric
* `h`: the human
* `s`: the state

The result is `V_h(s)` as the value of `n2WeightCount` with the discount `e^(−ω_H)`. -/
theorem hier_metricV {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.toRoundForm.WF)
    (πr : St → FinDist ℝ Ar) (ω : Fin n → ℝ) (m : MetricPar) (h : Fin n) (s : St) :
    (M.hier πr ω).metricV m (hierBar n St) h [⟨(), s⟩] =
      (n2WeightCount (expFactor m.ωH 1) m.ζ m.p₀).val M πr h s :=
  single_count_eq_n2Weight hM πr ω _ m.ζ m.p₀ _ rfl h s

/-- **Long-term power at a terminal state** is the given value.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `RoundModel` (implicit)
* `M`: the model (implicit)
* `πr`: the robot's policy (implicit)
* `ω`: the numbers of humans (implicit)
* `hC`: the reading belongs to the class
* `m`: the parameters of the metric
* `hη`, `hω`: the exponent and the rate of level L are positive
* `κ`: the unit (implicit)
* `hκ`: it is positive
* `Lbar`: the long-term powers at the edge
* `s`: the state (implicit)
* `hs`: it is terminal

The result is `L(s) = L̄(s)`. -/
theorem hier_metricL_edge {M : RoundModel n St Ar Ah Γ ℝ} {πr : St → FinDist ℝ Ar} {ω : Fin n → ℝ}
    (hC : MetricClass Unit _ (M.hier πr ω) (hierBar n St)) (m : MetricPar) (hη : 0 < m.η)
    (hω : 0 < m.ωr) {κ : ℝ} (hκ : 0 < κ) (Lbar : Sit Unit (fun _ => St) → ℝ) {s : St}
    (hs : M.terminal s = true) :
    (M.hier πr ω).metricLUnit m κ (hierBar n St) Lbar [⟨(), s⟩] = Lbar [⟨(), s⟩] :=
  (metricLUnit_rule hC.timed m hη hω hκ _ Lbar).1 _
    ⟨Hierarchy.single_hand_one (M.wayModel πr) ω ⟨(), s⟩, hs⟩

/-- **The recursion of long-term power on a Round model**: with `V_L = 2^(−η L)` and
`γ = e^(−ω_r)`, `V_L(s) = κ (1 − γ) 2^(−η P(s)) + γ E[V_L(s′)]`, where `s′` is the next state under
the robot's policy and the behaviour of humans who aim at nothing.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `RoundModel` (implicit)
* `M`: the model (implicit)
* `hM`: its laws
* `πr`: the robot's policy (implicit)
* `hπ`: it is a policy on the robot's menus
* `ω`: the numbers of humans (implicit)
* `hC`: the reading belongs to the class
* `m`: the parameters of the metric
* `hη`, `hω`: the exponent and the rate of level L are positive
* `κ`: the unit (implicit)
* `hκ`: it is positive
* `Lbar`: the long-term powers at the edge
* `s`: the state (implicit)
* `hs`: it is not terminal

The result is that equation. -/
theorem hier_metricL_move {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF) {πr : St → FinDist ℝ Ar}
    (hπ : IsPolicy M.robotMenu πr) {ω : Fin n → ℝ}
    (hC : MetricClass Unit _ (M.hier πr ω) (hierBar n St)) (m : MetricPar) (hη : 0 < m.η)
    (hω : 0 < m.ωr) {κ : ℝ} (hκ : 0 < κ) (Lbar : Sit Unit (fun _ => St) → ℝ) {s : St}
    (hs : M.terminal s = false) :
    lowOf m.η ((M.hier πr ω).metricLUnit m κ (hierBar n St) Lbar [⟨(), s⟩]) =
      κ * (1 - expFactor m.ωr 1) *
          lowOf m.η ((M.hier πr ω).metricP m (hierBar n St) [⟨(), s⟩]) +
        expFactor m.ωr 1 * (M.stepLaw πr M.joint s).expect fun s' =>
          lowOf m.η ((M.hier πr ω).metricLUnit m κ (hierBar n St) Lbar [⟨(), s'⟩]) := by
  have hhand : (M.hier πr ω).hand [⟨(), s⟩] = none :=
    Hierarchy.single_hand_one (M.wayModel πr) ω ⟨(), s⟩
  have hedge : ¬ (M.hier πr ω).IsEdge [⟨(), s⟩] := fun h => by
    have h' : M.terminal s = true := h.2
    rw [hs] at h'
    exact Bool.false_ne_true h'
  have hprob : Meas.IsProb (M.stepLaw πr M.joint s).toFinsupp :=
    (stepLaw_isProb hM hπ hM.joint_joint hs).toFinsupp
  have hrule := (metricLUnit_rule hC.timed m hη hω hκ (hierBar n St) Lbar).2 _ hedge
  set L := (M.hier πr ω).metricLUnit m κ (hierBar n St) Lbar
  set P := (M.hier πr ω).metricP m (hierBar n St) [⟨(), s⟩]
  have hdata : (M.hier πr ω).nextData L [⟨(), s⟩] =
      Meas.map (fun s' : St => ((1 : ℝ), L [⟨(), s'⟩])) (M.stepLaw πr M.joint s).toFinsupp := by
    rw [Hierarchy.nextData, Hierarchy.nextLaw_move _ hhand, Meas.map_map]
    show Meas.map _ (Meas.map (fun c => ((1 : ℝ), c)) _) = _
    rw [Meas.map_map]
    rfl
  have hlam := hC.timed.isMoveLaw_nextData le_rfl L hedge
  have hd : IsDisc (expFactor m.ωr) := isDisc_exp hω
  rw [hrule, lowRule, lowOf_levelL hη.ne' (lowMean_pos hd m.η _ hlam), lowMean, hdata,
    Meas.expect_map,
    ← FinDist.expect_toFinsupp]
  have e : ∀ s' : St, (1 - expFactor m.ωr 1) * lowOf m.η (P + levelL m.η κ) +
      expFactor m.ωr 1 * lowOf m.η (L [⟨(), s'⟩]) =
        (κ * (1 - expFactor m.ωr 1) * lowOf m.η P) • (1 : ℝ) +
          expFactor m.ωr 1 • lowOf m.η (L [⟨(), s'⟩]) := fun s' => by
    rw [lowOf_add, lowOf_levelL hη.ne' hκ, smul_eq_mul, smul_eq_mul]
    ring
  rw [show (fun s' : St => (1 - expFactor m.ωr 1) * lowOf m.η (P + levelL m.η κ) +
      expFactor m.ωr 1 * lowOf m.η (L [⟨(), s'⟩])) = _ from funext e, Meas.expect_add_fun,
    Meas.expect_smul_fun, Meas.expect_smul_fun, ← Meas.mass_eq_expect, hprob.2, smul_eq_mul,
    smul_eq_mul, mul_one]

/-- **With the unit `κ = 1/(1 − γ)` it is the recursion of the EMPO paper at `ρ = 1`**:
`V_L(s) = 2^(−η P(s)) + γ E[V_L(s′)]`, with `γ = e^(−ω_r)` as the discount per round.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `RoundModel` (implicit)
* `M`: the model (implicit)
* `hM`: its laws
* `πr`: the robot's policy (implicit)
* `hπ`: it is a policy on the robot's menus
* `ω`: the numbers of humans (implicit)
* `hC`: the reading belongs to the class
* `m`: the parameters of the metric
* `hη`, `hω`: the exponent and the rate of level L are positive
* `Lbar`: the long-term powers at the edge
* `s`: the state (implicit)
* `hs`: it is not terminal

The result is that equation. -/
theorem hier_metricL_paper {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF) {πr : St → FinDist ℝ Ar}
    (hπ : IsPolicy M.robotMenu πr) {ω : Fin n → ℝ}
    (hC : MetricClass Unit _ (M.hier πr ω) (hierBar n St)) (m : MetricPar) (hη : 0 < m.η)
    (hω : 0 < m.ωr) (Lbar : Sit Unit (fun _ => St) → ℝ) {s : St} (hs : M.terminal s = false) :
    lowOf m.η ((M.hier πr ω).metricLUnit m (1 / (1 - expFactor m.ωr 1)) (hierBar n St) Lbar
        [⟨(), s⟩]) =
      lowOf m.η ((M.hier πr ω).metricP m (hierBar n St) [⟨(), s⟩]) +
        expFactor m.ωr 1 * (M.stepLaw πr M.joint s).expect fun s' =>
          lowOf m.η ((M.hier πr ω).metricLUnit m (1 / (1 - expFactor m.ωr 1)) (hierBar n St) Lbar
            [⟨(), s'⟩]) := by
  have hd : IsDisc (expFactor m.ωr) := isDisc_exp hω
  have h1 : 0 < 1 - expFactor m.ωr 1 := sub_pos.2 (hd.lt_one 1 one_pos)
  rw [hier_metricL_move hM hπ hC m hη hω (one_div_pos.2 h1) Lbar hs, one_div_mul_cancel h1.ne',
    one_mul]

end RoundModel

/-- **What the axioms say on the Round domain**: if a power metric on hierarchies meets the axioms
with a free unit, there are six numbers such that on every model of the Round domain with positive
masses, for every policy on the robot's menus, all positive numbers of humans and all given powers
`L̄` at the edge, at every state `s`

* the count is N2-w with the discount `e^(−ω_H)`, and `I_h = (1/ζ) log₂ V_h`;
* the power of all humans now is `P = −(1/ξ) log₂ Σ_h ω_h 2^(−ξ I_h)`;
* long-term power is `L̄(s)` at a terminal state, and elsewhere
  `2^(−η L(s)) = κ (1 − γ) 2^(−η P(s)) + γ E[2^(−η L(s′))]` with `γ = e^(−ω_r)`.

* `Ah`, `Ar`: the actions (implicit)
* `[Nonempty Ar]`: the robot has an action
* `p₀`: the yardstick (implicit)
* `hp`: it is positive
* `M`: the power metric (implicit)
* `h`: it meets the axioms

The result is those numbers with the equations. -/
theorem metricAxiomsUnit_round {Ah Ar : Type} [Nonempty Ar] {p₀ : ℝ} (hp : 0 < p₀)
    {M : HierMetric Ah Ar} (h : MetricAxiomsUnit M p₀) : ∃ q : Numbers, q.Ok ∧
      ∀ (n : ℕ) [NeZero n] (St Γ : Type) (Mo : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
        (ω : Fin n → ℝ), Mo.WF → IsPolicy Mo.robotMenu πr → (∀ s, 0 < Mo.mass s) →
        (∀ h, 0 < ω h) → ∀ (Lbar : Sit Unit (fun _ => St) → ℝ) (s : St),
          (∀ h, M.V (Fin n) Unit _ (Mo.hier πr ω) (RoundModel.hierBar n St) h [⟨(), s⟩] =
            (n2WeightCount (expFactor q.ωH 1) q.ζ p₀).val Mo πr h s) ∧
          (∀ h, M.I (Fin n) Unit _ (Mo.hier πr ω) (RoundModel.hierBar n St) h [⟨(), s⟩] =
            levelI q.ζ ((n2WeightCount (expFactor q.ωH 1) q.ζ p₀).val Mo πr h s)) ∧
          M.P (Fin n) Unit _ (Mo.hier πr ω) (RoundModel.hierBar n St) [⟨(), s⟩] =
            levelP q.ξ ω (fun h =>
              levelI q.ζ ((n2WeightCount (expFactor q.ωH 1) q.ζ p₀).val Mo πr h s)) ∧
          (Mo.terminal s = true →
            M.L (Fin n) Unit _ (Mo.hier πr ω) (RoundModel.hierBar n St) Lbar [⟨(), s⟩] =
              Lbar [⟨(), s⟩]) ∧
          (Mo.terminal s = false →
            lowOf q.η (M.L (Fin n) Unit _ (Mo.hier πr ω) (RoundModel.hierBar n St) Lbar
                [⟨(), s⟩]) =
              q.κ * (1 - expFactor q.ωr 1) *
                  lowOf q.η (M.P (Fin n) Unit _ (Mo.hier πr ω) (RoundModel.hierBar n St)
                    [⟨(), s⟩]) +
                expFactor q.ωr 1 * (Mo.stepLaw πr Mo.joint s).expect fun s' =>
                  lowOf q.η (M.L (Fin n) Unit _ (Mo.hier πr ω) (RoundModel.hierBar n St) Lbar
                    [⟨(), s'⟩])) := by
  obtain ⟨q, ⟨ho, hq⟩, -⟩ := (metricAxiomsUnit_iff_unique hp M).1 h
  refine ⟨q, ho, fun n _ St Γ Mo πr ω hM hπ hmass hω Lbar s => ?_⟩
  have hC := RoundModel.hier_class hM hπ hmass hω
  obtain ⟨eV, eI, eP, eL⟩ := hq (Fin n) Unit _ (Mo.hier πr ω) (RoundModel.hierBar n St) hC
  have hV : ∀ h, (Mo.hier πr ω).metricV (q.par p₀) (RoundModel.hierBar n St) h [⟨(), s⟩] =
      (n2WeightCount (expFactor q.ωH 1) q.ζ p₀).val Mo πr h s := fun h =>
    RoundModel.hier_metricV hM.form πr ω (q.par p₀) h s
  have hI : ∀ h, (Mo.hier πr ω).metricI (q.par p₀) (RoundModel.hierBar n St) h [⟨(), s⟩] =
      levelI q.ζ ((n2WeightCount (expFactor q.ωH 1) q.ζ p₀).val Mo πr h s) := fun h => by
    rw [← hV h]
    rfl
  rw [eV, eI, eP, eL Lbar]
  refine ⟨hV, hI, ?_, fun hs => ?_, fun hs => ?_⟩
  · show levelP q.ξ ω (fun h =>
      (Mo.hier πr ω).metricI (q.par p₀) (RoundModel.hierBar n St) h [⟨(), s⟩]) = _
    exact congrArg (levelP q.ξ ω) (funext hI)
  · exact RoundModel.hier_metricL_edge hC (q.par p₀) ho.η_pos ho.ωr_pos ho.κ_pos Lbar hs
  · exact RoundModel.hier_metricL_move hM hπ hC (q.par p₀) ho.η_pos ho.ωr_pos ho.κ_pos Lbar hs

end SafeAgents

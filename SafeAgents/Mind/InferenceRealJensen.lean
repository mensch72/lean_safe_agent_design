import SafeAgents.Mind.SatisficeTotals
import SafeAgents.Mind.InferenceRealInfo
import SafeAgents.Mind.InferenceOcc

/-!
# The expected free energy with the real logarithm, 4: classical against sophisticated, for
one fixed behaviour (plan task 9.1)

At `r`'s move the agent knows a label (its memory and information state) and has a belief about the
pre-event state.  The sophisticated evaluation of a fixed behaviour takes the mean of the costs
`efeCostAt` at these beliefs; the classical one takes the risk of the mean law of each reading.

* `ExactAtDraws`: the hypothesis that the beliefs are exact: the mean over `r`'s draws of any
  function of label, event type and pre-event state is its mean with the pre-event state drawn from
  the belief.
* `sum_cost_eq_classicalEFE_add_info`: **the mean of the costs is the classical expected free energy
  plus the sum over the steps of the expected information of the reading about label and action**,
  for every function in the place of the logarithm.
* `classicalEFE_le_sum_cost`: so, with the real logarithm and `T` moves that `r` surely makes, the
  classical value is at most the mean of the costs (Jensen), and `classicalEFE_eq_sum_cost_iff`:
  with equality exactly if at every step the law of the reading is the same for all labels, event
  types and actions of positive probability.
-/

namespace SafeAgents
namespace Mind

open EventGameForm

variable {S : GameSig} {X K D Ω L : Type}

/-- **the beliefs at `r`'s draws are exact**: at each of `r`'s first `T` draws, the mean of a
function of the label, the event type and the pre-event state is its mean with the pre-event state
drawn from the belief of the label and the event type.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `L`: the labels (what `r` knows)
* `[Semiring K]`: sums and products of weights
* `G`: the form
* `σ`: the closed state policy
* `r`: the agent
* `n`: the horizon of each search for the next draw
* `x₀`: the start state
* `T`: the number of steps
* `lab`: the label of a draw
* `bel`: the belief on the pre-event states, given the label and the event type

The result is a proposition; it quantifies over all functions with values in a module. -/
def ExactAtDraws [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M) (n : ℕ)
    (x₀ : X) (T : ℕ) (lab : S.E × X → L) (bel : L → S.E → FinDist K X) : Prop :=
  ∀ k < T, ∀ {V : Type} [AddCommMonoid V] [Module K V] (φ : L → S.E → X → V),
    (ownDrawLaw G σ r n x₀ k).expect (fun p => φ (lab p) p.1 p.2)
      = (ownDrawLaw G σ r n x₀ k).expect fun p => (bel (lab p) p.1).expect (φ (lab p) p.1)

/-- the law of the label, the event type and the action at `r`'s `(k + 1)`-th move.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `L`: the labels
* `[Semiring K]`: sums and products of weights
* `G`: the form
* `σ`: the closed state policy
* `r`: the agent
* `n`: the horizon of each search for the next draw
* `x₀`: the start state
* `lab`: the label of a draw
* `k`: the number of `r`'s moves before

The result is a weighted list of triples. -/
def knownLaw [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M) (n : ℕ)
    (x₀ : X) (lab : S.E × X → L) (k : ℕ) : FinDist K (L × S.E × S.A) :=
  (ownDrawLaw G σ r n x₀ k).bind fun p => (σ p.1 p.2).map fun a => (lab p, p.1, a)

/-- the predicted law of the reading, given the label, the event type and the action.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`, `L`: the readings and the labels
* `[Semiring K]`: sums and products of weights
* `G`: the form
* `see`: the sensor
* `bel`: the belief, given the label and the event type
* `i`: the label, the event type and the action

The result is a weighted list of readings. -/
def predFrom [Semiring K] (G : EventGameForm S X K D) (see : Sensor S X Ω)
    (bel : L → S.E → FinDist K X) (i : L × S.E × S.A) : FinDist K Ω :=
  (bel i.1 i.2.1).bind fun y => ownObs G see i.2.1 y i.2.2

/-- **the mean of the costs is the classical expected free energy plus the expected information**:
for
one fixed behaviour that reads the label, and exact beliefs.  For every function in the place of the
logarithm; no hypothesis on the length of the play.

* `hex`: the beliefs are exact at the draws
* `hπ`: `∀ (e : S.E) (y : X), σ e y = π (lab (e, y)) e`
* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`, `L`: the readings and the labels
* `[CommRing K]`, `[DecidableEq K]`, `[DecidableEq Ω]`: arithmetic, and merging equal readings
* `G`: the form
* `σ`: the closed state policy
* `see`: the sensor
* `r`: the agent
* `lg`: the logarithm
* `pref`: the preference weights
* `n`: the horizon of each search for the next draw
* `x₀`: the start state
* `T`: the number of steps
* `lab`: the label of a draw
* `bel`: the belief, given the label and the event type, with `hex`: exact at the draws
* `π`: the behaviour as a function of the label and the event type, with `hπ`: σ is `π` at the label

The result is `∑ k < T, E[efeCostAt … (bel …) a] = classicalEFE … + ∑ k < T, infoWith lg …`. -/
theorem sum_cost_eq_classicalEFE_add_info [CommRing K] [DecidableEq K] [DecidableEq Ω]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω) (r : S.M) (lg : K → K)
    (pref : Ω → K) (n : ℕ) (x₀ : X) (T : ℕ) (lab : S.E × X → L) (bel : L → S.E → FinDist K X)
    (hex : ExactAtDraws G σ r n x₀ T lab bel) (π : L → S.E → FinDist K S.A)
    (hπ : ∀ e y, σ e y = π (lab (e, y)) e) :
    (∑ k ∈ Finset.range T, (ownDrawLaw G σ r n x₀ k).expect fun p => (σ p.1 p.2).expect fun a =>
        efeCostAt G see lg pref p.1 (bel (lab p) p.1) a)
      = classicalEFE G σ see r lg pref n x₀ T
        + ∑ k ∈ Finset.range T, infoWith lg (knownLaw G σ r n x₀ lab k) (predFrom G see bel) := by
  have hL : classicalEFE G σ see r lg pref n x₀ T = ∑ k ∈ Finset.range T,
      (riskList lg pref (obsAt G σ see r n x₀ k) + (ownDrawLaw G σ r n x₀ k).expect fun p =>
        (σ p.1 p.2).expect fun a => entList lg (ownObs G see p.1 p.2 a)) := rfl
  rw [hL, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  have hπ' : ∀ p : S.E × X, σ p.1 p.2 = π (lab p) p.1 := fun p => hπ p.1 p.2
  -- the mean law of the predicted readings is the law of the reading
  have hobs : ((knownLaw G σ r n x₀ lab k).bind (predFrom G see bel)).toFinsupp
      = (obsAt G σ see r n x₀ k).toFinsupp := by
    have h := hex k hk fun l e y => (π l e).expect fun a => (ownObs G see e y a).toFinsupp
    have hr : ∀ (d : FinDist K X) (e : S.E) (a : S.A),
        (d.bind fun y => ownObs G see e y a).toFinsupp = d.expect fun y => (ownObs G see e y
  a).toFinsupp := fun d e a => by
      rw [FinDist.toFinsupp_bind, Meas.bind_eq_expect, FinDist.expect_toFinsupp]
    have ho : (obsAt G σ see r n x₀ k).toFinsupp = (ownDrawLaw G σ r n x₀ k).expect fun p =>
        (π (lab p) p.1).expect fun a => (ownObs G see p.1 p.2 a).toFinsupp := by
      simp only [obsAt, FinDist.toFinsupp_bind, Meas.bind_eq_expect, FinDist.expect_toFinsupp, hπ']
    rw [ho, h, FinDist.toFinsupp_bind, Meas.bind_eq_expect, FinDist.expect_toFinsupp]
    simp only [knownLaw, FinDist.expect_bind, FinDist.expect_map, predFrom, hπ', hr]
    exact expect_congr_charged _ _ _ fun p _ => FD.expect_comm (π (lab p) p.1) (bel (lab p) p.1)
      fun a y => (ownObs G see p.1 y a).toFinsupp
  -- the mean ambiguity at the beliefs is the mean ambiguity at the draws
  have hamb := hex k hk fun l e y => (π l e).expect fun a =>
    entWith lg (ownObs G see e y a).toFinsupp
  have hrisk := expect_riskWith lg pref (knownLaw G σ r n x₀ lab k) (predFrom G see bel)
  rw [hobs] at hrisk
  simp only [knownLaw, FinDist.expect_bind, FinDist.expect_map] at hrisk
  simp only [efeCostAt, FinDist.expect_add_fun, riskList_eq, entList_eq, hπ'] at hrisk ⊢
  rw [hamb]
  have hswap : ∀ p : S.E × X, ((π (lab p) p.1).expect fun a => (bel (lab p) p.1).expect fun y =>
      entWith lg (ownObs G see p.1 y a).toFinsupp) = (bel (lab p) p.1).expect fun y =>
        (π (lab p) p.1).expect fun a => entWith lg (ownObs G see p.1 y a).toFinsupp :=
    fun p => FD.expect_comm (π (lab p) p.1) (bel (lab p) p.1) fun a y =>
      entWith lg (ownObs G see p.1 y a).toFinsupp
  simp only [hswap]
  simp only [predFrom] at hrisk
  rw [hrisk]
  simp only [knownLaw, hπ']
  ring

section Real

variable [DecidableEq Ω] {G : EventGameForm S X ℝ D} {σ : StatePolicy S X ℝ} {see : Sensor S X Ω}
  {r : S.M} {n : ℕ} {x₀ : X} {T : ℕ} {lab : S.E × X → L} {bel : L → S.E → FinDist ℝ X}

/-- **classical at most sophisticated** (Jensen): for one fixed behaviour with exact beliefs the
classical expected free energy is at most the mean of the costs at the beliefs.

* `π`: an element of `L → S.E → FinDist ℝ S.A`
* `hπ`: `∀ (e : S.E) (y : X), σ e y = π (lab (e, y)) e`
* `S`, `X`, `D`: the signature, the states and the laws of waiting times of the form
* `Ω`, `L`: the readings and the labels
* `[DecidableEq Ω]`: merging equal readings
* `G`, `σ`, `see`, `r`, `n`, `x₀`, `T`, `lab`, `bel`: the form, the closed policy, the sensor, the
  agent, the horizon, the start, the number of steps, the labels and the beliefs
* `pref`: the preference weights
* `hex`: the beliefs are exact at the draws
* `π`, with `hπ`: the behaviour as a function of the label and the event type
* `hP`: at every step the law of label, event type and action is a probability
* `hκ`: the predicted reading is a probability at its charged triples

The result is `classicalEFE … ≤ ∑ k < T, E[efeCostAt … (bel …) a]`. -/
theorem classicalEFE_le_sum_cost (pref : Ω → ℝ) (hex : ExactAtDraws G σ r n x₀ T lab bel)
    (π : L → S.E → FinDist ℝ S.A) (hπ : ∀ e y, σ e y = π (lab (e, y)) e)
    (hP : ∀ k < T, (knownLaw G σ r n x₀ lab k).IsProb)
    (hκ : ∀ k < T, ∀ i, (knownLaw G σ r n x₀ lab k).Charges i → (predFrom G see bel i).IsProb) :
    classicalEFE G σ see r Real.log pref n x₀ T
      ≤ ∑ k ∈ Finset.range T, (ownDrawLaw G σ r n x₀ k).expect fun p => (σ p.1 p.2).expect fun a =>
        efeCostAt G see Real.log pref p.1 (bel (lab p) p.1) a := by
  rw [sum_cost_eq_classicalEFE_add_info G σ see r Real.log pref n x₀ T lab bel hex π hπ]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun k hk =>
    infoWith_nonneg _ (hP k (Finset.mem_range.1 hk)) _ (hκ k (Finset.mem_range.1 hk)))

/-- **the case of equality**: the two evaluations agree exactly if, at every step, the predicted law
of the reading is the same for all triples of label, event type and action of weight other than 0
(the law of the reading of that step).

* `S`, `X`, `D`, `Ω`, `L`, `[DecidableEq Ω]`, `G`, `σ`, `see`, `r`, `n`, `x₀`, `T`, `lab`, `bel`,
  `pref`, `hex`, `π`, `hπ`, `hP`, `hκ`: as in `classicalEFE_le_sum_cost`

The result is the equivalence. -/
theorem classicalEFE_eq_sum_cost_iff (pref : Ω → ℝ) (hex : ExactAtDraws G σ r n x₀ T lab bel)
    (π : L → S.E → FinDist ℝ S.A) (hπ : ∀ e y, σ e y = π (lab (e, y)) e)
    (hP : ∀ k < T, (knownLaw G σ r n x₀ lab k).IsProb)
    (hκ : ∀ k < T, ∀ i, (knownLaw G σ r n x₀ lab k).Charges i → (predFrom G see bel i).IsProb) :
    (classicalEFE G σ see r Real.log pref n x₀ T
      = ∑ k ∈ Finset.range T, (ownDrawLaw G σ r n x₀ k).expect fun p => (σ p.1 p.2).expect fun a =>
        efeCostAt G see Real.log pref p.1 (bel (lab p) p.1) a)
      ↔ ∀ k < T, ∀ i, (knownLaw G σ r n x₀ lab k).toFinsupp i ≠ 0 → (predFrom G see bel i).toFinsupp
        = ((knownLaw G σ r n x₀ lab k).bind (predFrom G see bel)).toFinsupp := by
  rw [sum_cost_eq_classicalEFE_add_info G σ see r Real.log pref n x₀ T lab bel hex π hπ,
    left_eq_add, Finset.sum_eq_zero_iff_of_nonneg fun k hk =>
      infoWith_nonneg _ (hP k (Finset.mem_range.1 hk)) _ (hκ k (Finset.mem_range.1 hk))]
  exact ⟨fun h k hk => (infoWith_eq_zero_iff _ (hP k hk) _ (hκ k hk)).1
      (h k (Finset.mem_range.2 hk)),
    fun h k hk => (infoWith_eq_zero_iff _ (hP k (Finset.mem_range.1 hk)) _
      (hκ k (Finset.mem_range.1 hk))).2 (h k (Finset.mem_range.1 hk))⟩

end Real

end Mind
end SafeAgents

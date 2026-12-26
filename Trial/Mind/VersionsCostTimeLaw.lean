import SafeAgents.Mind.InferenceRealJensen

/-!
# The predicted cost of some own moves is at most the mean cost at the beliefs

The library compares two evaluations of a fixed behaviour of an agent: the cost of its `k`-th own
move as predicted at the start, and the mean of the costs that it sees at its beliefs on the way.
Here the same comparison is made for any law `d` of own moves, for example the moves at a certain
time; the sum of `d` may be less than 1 if there is not always such a move.

* `cost_eq`: the mean cost at the beliefs is the predicted cost plus the mean information about what
  the agent knows and does, if the beliefs are right on average (`RightOn`).
* `info_nonneg`: this information is not negative.
* `predicted_le`: so the predicted cost is at most the mean cost at the beliefs.

It is used in `Trial/Mind/VersionsCostTime.lean` for costs that count by time.
-/

namespace SafeAgents

namespace Mind

namespace CostTime

open EventGameForm

variable {S : GameSig} {X K D Ω L : Type}

/-- The cost of some own moves, as predicted from their law: the risk of the law of what is
perceived, plus the mean entropy of what is perceived.

* `S`, `X`, `K`, `D`, `Ω`: the signature, the states, the scalars, the laws of waiting times and
  what is perceived
* `[Ring K]`: the arithmetic of the scalars
* `G`: the model
* `σ`: the behaviour of all
* `see`: what the agent perceives of its moves
* `lg`: the logarithm
* `pref`: the weights that say what the agent prefers to perceive
* `d`: the law of the moves, given by the kind of event and the state

The result is a number. -/
noncomputable def predicted [Ring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (see : Sensor S X Ω) (lg : K → K) (pref : Ω → K) (d : FinDist K (S.E × X)) : K :=
  riskWith lg pref (d.bind fun p => (σ p.1 p.2).bind fun a => ownObs G see p.1 p.2 a).toFinsupp
    + d.expect fun p => (σ p.1 p.2).expect fun a => entWith lg (ownObs G see p.1 p.2 a).toFinsupp

/-- The beliefs are right on average at some moves, given what the agent knows then.

* `S`, `X`, `K`, `L`: the signature, the states, the scalars and what the agent may know
* `[Semiring K]`: the arithmetic of the scalars
* `d`: the law of the moves
* `lab`: what the agent knows at a move
* `bel`: its belief about the state, for each thing that it may know and each kind of event

The result is a statement; for the first `T` own moves it is `ExactAtDraws`. -/
def RightOn [Semiring K] (d : FinDist K (S.E × X)) (lab : S.E × X → L)
    (bel : L → S.E → FinDist K X) : Prop :=
  ∀ {V : Type} [AddCommMonoid V] [Module K V] (φ : L → S.E → X → V),
    d.expect (fun p => φ (lab p) p.1 p.2)
      = d.expect fun p => (bel (lab p) p.1).expect (φ (lab p) p.1)

/-- What the agent knows and does at some moves.

* `S`, `X`, `K`, `L`: the signature, the states, the scalars and what the agent may know
* `[Semiring K]`: the arithmetic of the scalars
* `σ`: the behaviour of all
* `lab`: what the agent knows at a move
* `d`: the law of the moves

The result is the law of what it knows, the kind of event and its action. -/
def known [Semiring K] (σ : StatePolicy S X K) (lab : S.E × X → L) (d : FinDist K (S.E × X)) :
    FinDist K (L × S.E × S.A) :=
  d.bind fun p => (σ p.1 p.2).map fun a => (lab p, p.1, a)

/-- **The mean cost at the beliefs is the predicted cost plus the mean information** about what the
agent knows and does.

* `S`, `X`, `K`, `D`, `Ω`, `L`: the signature, the states, the scalars, the laws of waiting times,
  what is perceived and what the agent may know
* `[CommRing K]`: the arithmetic of the scalars
* `G`, `σ`, `see`, `lg`, `pref`, `lab`, `bel`: the model, the behaviour of all, what the agent
  perceives of its moves, the logarithm, the weights that say what the agent prefers to perceive,
  what the agent knows at a move and its belief about the state, for each thing that it may know and
  each kind of event
* `d`: the law of the moves
* `hex`: the hypothesis that the beliefs are right on average
* `π`, `hπ`: the behaviour in terms of what the agent knows

The result is the equation, for every function in the place of the logarithm. -/
theorem cost_eq [CommRing K] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (see : Sensor S X Ω) (lg : K → K) (pref : Ω → K) (d : FinDist K (S.E × X)) (lab : S.E × X → L)
    (bel : L → S.E → FinDist K X) (hex : RightOn d lab bel) (π : L → S.E → FinDist K S.A)
    (hπ : ∀ e y, σ e y = π (lab (e, y)) e) :
    (d.expect fun p => (σ p.1 p.2).expect fun a => efeCostAt G see lg pref p.1 (bel (lab p) p.1) a)
      = predicted G σ see lg pref d + infoWith lg (known σ lab d) (predFrom G see bel) := by
  have hπ' : ∀ p : S.E × X, σ p.1 p.2 = π (lab p) p.1 := fun p => hπ p.1 p.2
  have hobs : ((known σ lab d).bind (predFrom G see bel)).toFinsupp
      = (d.bind fun p => (σ p.1 p.2).bind fun a => ownObs G see p.1 p.2 a).toFinsupp := by
    have h := hex fun l e y => (π l e).expect fun a => (ownObs G see e y a).toFinsupp
    have hr : ∀ (d : FinDist K X) (e : S.E) (a : S.A),
        (d.bind fun y => ownObs G see e y a).toFinsupp
          = d.expect fun y => (ownObs G see e y a).toFinsupp := fun d e a => by
      rw [FinDist.toFinsupp_bind, Meas.bind_eq_expect, FinDist.expect_toFinsupp]
    have ho : (d.bind fun p => (σ p.1 p.2).bind fun a => ownObs G see p.1 p.2 a).toFinsupp
        = d.expect fun p => (π (lab p) p.1).expect fun a => (ownObs G see p.1 p.2 a).toFinsupp := by
      simp only [FinDist.toFinsupp_bind, Meas.bind_eq_expect, FinDist.expect_toFinsupp, hπ']
    rw [ho, h, FinDist.toFinsupp_bind, Meas.bind_eq_expect, FinDist.expect_toFinsupp]
    simp only [known, FinDist.expect_bind, FinDist.expect_map, predFrom, hπ', hr]
    exact congrArg _ (funext fun p => FD.expect_comm (π (lab p) p.1) (bel (lab p) p.1)
      fun a y => (ownObs G see p.1 y a).toFinsupp)
  have hamb := hex fun l e y => (π l e).expect fun a => entWith lg (ownObs G see e y a).toFinsupp
  have hrisk := expect_riskWith lg pref (known σ lab d) (predFrom G see bel)
  rw [hobs] at hrisk
  simp only [known, FinDist.expect_bind, FinDist.expect_map] at hrisk
  simp only [predicted, efeCostAt, FinDist.expect_add_fun, hπ'] at hrisk ⊢
  rw [hamb]
  have hswap : ∀ p : S.E × X, ((π (lab p) p.1).expect fun a => (bel (lab p) p.1).expect fun y =>
      entWith lg (ownObs G see p.1 y a).toFinsupp) = (bel (lab p) p.1).expect fun y =>
        (π (lab p) p.1).expect fun a => entWith lg (ownObs G see p.1 y a).toFinsupp :=
    fun p => FD.expect_comm (π (lab p) p.1) (bel (lab p) p.1) fun a y =>
      entWith lg (ownObs G see p.1 y a).toFinsupp
  simp only [hswap]
  simp only [predFrom] at hrisk
  rw [hrisk]
  simp only [known, hπ']
  ring

/-- **The mean information is not negative**, also for a law whose sum is less than 1.

* `Ω`, `Y`: what is perceived and what is known
* `d`: the law of what is known
* `hd`, `h1`: the hypotheses that it has no negative weights and a sum of at most 1
* `κ`: the law of what is perceived, for each thing that is known
* `hκ`: the hypothesis that it is a probability

The result is the inequality. -/
theorem info_nonneg {Y : Type} (d : FinDist ℝ Y) (hd : d.NonNeg) (h1 : d.mass ≤ 1)
    (κ : Y → FinDist ℝ Ω) (hκ : ∀ y, d.Charges y → (κ y).IsProb) :
    0 ≤ infoWith Real.log d κ := by
  rw [infoWith_eq_expect_risk, ← FinDist.expect_toFinsupp]
  refine Meas.expect_nonneg hd.toFinsupp fun y hy => ?_
  have hp := (hκ y (FinDist.charges_of_mem_support hy)).toFinsupp
  have h0 : ∀ z o, 0 ≤ d.toFinsupp z * (κ z).toFinsupp o := fun z o => by
    by_cases hz : z ∈ d.toFinsupp.support
    · exact mul_nonneg (hd.toFinsupp z)
        ((hκ z (FinDist.charges_of_mem_support hz)).toFinsupp.1 o)
    · rw [Finsupp.notMem_support_iff.1 hz, zero_mul]
  have hb : ∀ o, (d.bind κ).toFinsupp o = ∑ z ∈ d.toFinsupp.support,
      d.toFinsupp z * (κ z).toFinsupp o := fun o => by
    rw [FinDist.toFinsupp_bind, Meas.bind_apply]; rfl
  have hpos : ∀ o ∈ (κ y).toFinsupp.support, 0 < (d.bind κ).toFinsupp o := fun o ho => by
    rw [hb]
    exact lt_of_lt_of_le (mul_pos
      (lt_of_le_of_ne (hd.toFinsupp y) (Finsupp.mem_support_iff.1 hy).symm)
      (lt_of_le_of_ne (hp.1 o) (Finsupp.mem_support_iff.1 ho).symm))
      (Finset.single_le_sum (f := fun z => d.toFinsupp z * (κ z).toFinsupp o)
        (fun z _ => h0 z o) hy)
  refine riskWith_nonneg _ _ hp hpos (le_trans ?_ h1)
  have h2 : (d.bind κ).mass = d.mass := by
    rw [FinDist.mass_bind, FinDist.mass_eq_expect]
    exact expect_congr_charged _ _ _ fun z hz => (hκ z hz).2
  rw [← h2, ← FinDist.mass_toFinsupp]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun o ho => Finsupp.mem_support_iff.2 (hpos o ho).ne')
    fun o _ _ => by rw [hb]; exact Finset.sum_nonneg fun z _ => h0 z o

/-- What the agent knows at moves whose law sums to at most 1 has such a law, too.

* `S`, `X`, `L`: the signature, the states and what the agent may know
* `σ`: the behaviour of all
* `lab`: what the agent knows at a move
* `d`: the law of the moves
* `hd`, `h1`: the hypotheses that it has no negative weights and a sum of at most 1
* `hσ`: the hypothesis that the behaviour is a probability at these moves

The result is this fact for `known`. -/
theorem known_sub (σ : StatePolicy S X ℝ) (lab : S.E × X → L) (d : FinDist ℝ (S.E × X))
    (hd : d.NonNeg) (h1 : d.mass ≤ 1) (hσ : ∀ p, d.Charges p → (σ p.1 p.2).IsProb) :
    (known σ lab d).NonNeg ∧ (known σ lab d).mass ≤ 1 := by
  constructor
  · intro q hq
    obtain ⟨p, hp, r, hr, rfl⟩ := FinDist.mem_entries_bind.1 hq
    obtain ⟨s, hs, rfl⟩ := FinDist.mem_entries_map.1 hr
    by_cases h0 : p.2 = 0
    · simp [h0]
    · exact mul_nonneg (hd p hp) ((hσ p.1 ⟨p.2, hp, h0⟩).1 s hs)
  · rw [known, FinDist.mass_bind]
    refine le_of_eq_of_le (expect_congr_charged _ _ (fun _ => 1) fun p hp => ?_)
      ((FinDist.mass_eq_expect d).symm.trans_le h1)
    exact ((hσ p hp).map _).2

/-- **The predicted cost is at most the mean cost at the beliefs**, for own moves whose law sums to
at most 1.

* `S`, `X`, `D`, `Ω`, `L`, `G`, `σ`, `see`, `pref`, `lab`, `bel`: the signature, the states, the
  laws of waiting times, what is perceived, what the agent may know, the model, the behaviour of
  all, what the agent perceives of its moves, the weights that say what the agent prefers to
  perceive, what the agent knows at a move and its belief about the state, for each thing that it
  may know and each kind of event
* `d`: the law of the moves
* `hd`, `h1`: the hypotheses that it has no negative weights and a sum of at most 1
* `hσ`: the hypothesis that the behaviour is a probability at these moves
* `hex`: the hypothesis that the beliefs are right on average
* `π`, `hπ`: the behaviour in terms of what the agent knows
* `hκ`: the hypothesis that what the agent expects to perceive is a probability

The result is the inequality. -/
theorem predicted_le (G : EventGameForm S X ℝ D) (σ : StatePolicy S X ℝ) (see : Sensor S X Ω)
    (pref : Ω → ℝ) (d : FinDist ℝ (S.E × X)) (hd : d.NonNeg) (h1 : d.mass ≤ 1)
    (hσ : ∀ p, d.Charges p → (σ p.1 p.2).IsProb) {lab : S.E × X → L} {bel : L → S.E → FinDist ℝ X}
    (hex : RightOn d lab bel) (π : L → S.E → FinDist ℝ S.A) (hπ : ∀ e y, σ e y = π (lab (e, y)) e)
    (hκ : ∀ i, (known σ lab d).Charges i → (predFrom G see bel i).IsProb) :
    predicted G σ see Real.log pref d ≤ d.expect fun p => (σ p.1 p.2).expect fun a =>
      efeCostAt G see Real.log pref p.1 (bel (lab p) p.1) a := by
  obtain ⟨h2, h3⟩ := known_sub σ lab d hd h1 hσ
  rw [cost_eq G σ see Real.log pref d lab bel hex π hπ]
  exact le_add_of_nonneg_right (info_nonneg _ h2 h3 _ hκ)

end CostTime

end Mind

end SafeAgents

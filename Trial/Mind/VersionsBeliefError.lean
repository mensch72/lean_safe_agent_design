import Trial.Mind.VersionsBeliefErrorLaw
import Trial.Mind.VersionsCostTime

/-!
# Beliefs that are a little wrong

The comparison of the two evaluations of a policy asks that the agent's beliefs are right on
average.  Here the agent has other beliefs, and the error is bounded by their distance from the
right ones: the sum over all states of the difference of the two chances, averaged over the agent's
moves.

* At one belief, the predicted cost of an action changes by at most a constant times the distance,
  plus the `slack` at the distance (`cost_sub_le`).  The first part comes from what is linear in the
  belief, the second one from the entropy of what is perceived.
* So the mean cost that the agent computes at its beliefs differs from the one at the right beliefs
  by at most the same, at the mean distance (`mean_cost_sub_le`), and the predicted cost of a policy
  is at most what the agent computes plus this error (`classicalEFE_le_add_error`).
* A bound by a constant times the distance alone does not hold in general; see
  `Trial/Mind/VersionsBeliefErrorLine.lean`, also for a condition under which it does.
-/

namespace SafeAgents

namespace Mind

namespace BeliefError

open EventGameForm CostTime

variable {S : GameSig} {X D Ω L : Type}

/-- The part of the cost that a state adds by itself: the entropy of what is perceived there, minus
the mean logarithm of the preference.

* `Ω`: what is perceived
* `κ`: the law of what is perceived there
* `pref`: the preferences

The result is a number. -/
noncomputable def alone (pref : Ω → ℝ) (κ : Meas ℝ Ω) : ℝ :=
  entWith Real.log κ - Meas.expect κ fun ω => Real.log (pref ω)

/-- **The cost at a belief is the mean of what the states add by themselves, minus the entropy of
what is perceived.**

* `S`, `X`, `D`, `Ω`, `G`, `see`, `pref`: the signature, the states, the laws of waiting times, what
  is perceived, the model, what the agent perceives of its moves and the weights that say what the
  agent prefers to perceive
* `e`, `d`, `a`: the kind of event, the belief and the action

The result is the equation. -/
theorem cost_eq_alone (G : EventGameForm S X ℝ D) (see : Sensor S X Ω) (pref : Ω → ℝ) (e : S.E)
    (d : FinDist ℝ X) (a : S.A) : efeCostAt G see Real.log pref e d a
      = (Meas.expect d.toFinsupp fun y => alone pref (ownObs G see e y a).toFinsupp)
        - entWith Real.log (d.toFinsupp.bind fun y => (ownObs G see e y a).toFinsupp) := by
  have h : ((d.bind fun y => ownObs G see e y a).toFinsupp.sum fun ω w => w * Real.log (pref ω))
      = Meas.expect d.toFinsupp fun y =>
        Meas.expect (ownObs G see e y a).toFinsupp fun ω => Real.log (pref ω) := by
    rw [FinDist.toFinsupp_bind]
    exact Meas.expect_bind _ _ _
  have hs : ∀ f g : X → ℝ, (Meas.expect d.toFinsupp fun y => f y - g y)
      = Meas.expect d.toFinsupp f - Meas.expect d.toFinsupp g := fun f g => by
    simp only [Meas.expect, Finsupp.sum, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
  rw [efeCost_split, h, ← FinDist.expect_toFinsupp, FinDist.toFinsupp_bind]
  simp only [alone, hs]
  ring

/-- What a state adds by itself is bounded.

* `Ω`: what is perceived
* `[Fintype Ω]`: only finitely many things can be perceived
* `pref`, `B`: the weights that say what the agent prefers to perceive and a bound on the logarithms
  of the preferences
* `κ`, `hκ`: the law of what is perceived there, and the hypothesis that it is a probability
* `hB`: the hypothesis that the logarithms of the preferences are at most `B` in absolute value

The result is the bound: `B` plus the logarithm of the number of things that can be perceived. -/
theorem abs_alone_le [Fintype Ω] (pref : Ω → ℝ) {B : ℝ} (hB : ∀ ω, |Real.log (pref ω)| ≤ B)
    {κ : Meas ℝ Ω} (hκ : Meas.IsProb κ) :
    |alone pref κ| ≤ B + Real.log (Fintype.card Ω) := by
  obtain ⟨h1, h2⟩ := entropy_bounds hκ
  have h3 : |Meas.expect κ fun ω => Real.log (pref ω)| ≤ B := by
    have h := weights_of_isProb hκ
    rw [Meas.expect, Finsupp.sum_fintype κ (fun ω w => w • Real.log (pref ω))
      fun _ => zero_smul ℝ _]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ ω, |κ ω • Real.log (pref ω)| ≤ ∑ ω, κ ω * B := Finset.sum_le_sum fun ω _ => by
          rw [smul_eq_mul, abs_mul, abs_of_nonneg (hκ.1 ω)]
          exact mul_le_mul_of_nonneg_left (hB ω) (hκ.1 ω)
      _ = B := by rw [← Finset.sum_mul, h.2, one_mul]
  rw [alone]
  rw [abs_le] at h3 ⊢
  constructor <;> linarith

/-- The two parts of the difference of the costs at two beliefs.

* `S`, `X`, `D`, `Ω`: the signature, the states, the laws of waiting times and what is perceived
* `[Fintype Ω]`: only finitely many things can be perceived
* `G`, `see`, `pref`, `B`: the model, what the agent perceives of its moves, the weights that say
  what the agent prefers to perceive and a bound on the logarithms of the preferences
* `e`, `a`: the kind of event and the action
* `d`, `d'`: the two beliefs
* `hB`: the hypothesis that the logarithms of the preferences are at most `B` in absolute value
* `hκ`: the hypothesis that what is perceived has a probability in every state that one of the
  beliefs charges

The result bounds the difference by a constant times the distance of the beliefs, plus the
difference of the entropies of what is perceived. -/
theorem cost_sub_le_entropy [Fintype Ω] (G : EventGameForm S X ℝ D) (see : Sensor S X Ω)
    (pref : Ω → ℝ) {B : ℝ} (hB : ∀ ω, |Real.log (pref ω)| ≤ B) (e : S.E) (a : S.A)
    (d d' : FinDist ℝ X)
    (hκ : ∀ y, d.toFinsupp y ≠ 0 ∨ d'.toFinsupp y ≠ 0 → (ownObs G see e y a).IsProb) :
    |efeCostAt G see Real.log pref e d a - efeCostAt G see Real.log pref e d' a|
      ≤ (B + Real.log (Fintype.card Ω)) * apart d.toFinsupp d'.toFinsupp
        + |entWith Real.log (d.toFinsupp.bind fun y => (ownObs G see e y a).toFinsupp)
          - entWith Real.log (d'.toFinsupp.bind fun y => (ownObs G see e y a).toFinsupp)| := by
  have h := expect_sub_le d.toFinsupp d'.toFinsupp
    (fun y => alone pref (ownObs G see e y a).toFinsupp) (C := B + Real.log (Fintype.card Ω))
    fun y hy => abs_alone_le pref hB (hκ y hy).toFinsupp
  rw [cost_eq_alone, cost_eq_alone]
  refine le_trans (le_of_eq (congrArg _ ?_)) ((abs_sub _ _).trans (add_le_add_left h _))
  ring

/-- **The cost at a belief that is a little wrong**: it differs from the cost at the right belief by
at most a constant times their distance, plus the slack at the distance.

* `S`, `X`, `D`, `Ω`: the signature, the states, the laws of waiting times and what is perceived
* `[Fintype Ω]`: only finitely many things can be perceived
* `G`, `see`, `pref`, `B`: the model, what the agent perceives of its moves, the weights that say
  what the agent prefers to perceive and a bound on the logarithms of the preferences
* `e`, `a`: the kind of event and the action
* `d`, `d'`, `hd`, `hd'`: the two beliefs, and the hypotheses that they are probabilities
* `hB`: the hypothesis that the logarithms of the preferences are at most `B` in absolute value
* `hκ`: the hypothesis that what is perceived has a probability in every state that one of the
  beliefs charges

The result is the inequality. -/
theorem cost_sub_le [Fintype Ω] (G : EventGameForm S X ℝ D) (see : Sensor S X Ω)
    (pref : Ω → ℝ) {B : ℝ} (hB : ∀ ω, |Real.log (pref ω)| ≤ B) (e : S.E) (a : S.A)
    {d d' : FinDist ℝ X} (hd : d.IsProb) (hd' : d'.IsProb)
    (hκ : ∀ y, d.toFinsupp y ≠ 0 ∨ d'.toFinsupp y ≠ 0 → (ownObs G see e y a).IsProb) :
    |efeCostAt G see Real.log pref e d a - efeCostAt G see Real.log pref e d' a|
      ≤ (B + Real.log (Fintype.card Ω)) * apart d.toFinsupp d'.toFinsupp
        + slack (Fintype.card Ω) (apart d.toFinsupp d'.toFinsupp) := by
  refine (cost_sub_le_entropy G see pref hB e a d d' hκ).trans (add_le_add_right ?_ _)
  have hp : ∀ {b : FinDist ℝ X}, b.IsProb → (∀ y, b.toFinsupp y ≠ 0 →
      (ownObs G see e y a).IsProb) →
      Meas.IsProb (b.toFinsupp.bind fun y => (ownObs G see e y a).toFinsupp) := fun hb h => by
    exact Meas.IsProb.bind hb.toFinsupp fun y hy => (h y (Finsupp.mem_support_iff.1 hy)).toFinsupp
  refine (entropy_sub_le (hp hd fun y hy => hκ y (Or.inl hy))
    (hp hd' fun y hy => hκ y (Or.inr hy))).trans (slack_mono _ (apart_nonneg _ _)
      (apart_bind_le _ _ _ fun y hy => (hκ y hy).toFinsupp)
      (apart_le_two hd.toFinsupp hd'.toFinsupp))

/-! ### On average over the agent's moves -/

/-- The mean cost that the agent sees at its beliefs, over some moves.

* `S`, `X`, `D`, `Ω`, `L`: the signature, the states, the laws of waiting times, what is perceived
  and what the agent may know
* `d`: the law of the moves
* `G`, `σ`, `see`, `pref`: the model, the behaviour of all, what the agent perceives of its move,
  and the weights that say what it prefers
* `lab`, `bel`: what the agent knows just before a move, and its belief about the state for all that
  it may know

The result is a number. -/
noncomputable def meanCost (G : EventGameForm S X ℝ D) (σ : StatePolicy S X ℝ) (see : Sensor S X Ω)
    (pref : Ω → ℝ) (d : FinDist ℝ (S.E × X)) (lab : S.E × X → L) (bel : L → S.E → FinDist ℝ X) :
    ℝ :=
  d.expect fun p => (σ p.1 p.2).expect fun a =>
    efeCostAt G see Real.log pref p.1 (bel (lab p) p.1) a

/-- **The mean distance of the agent's beliefs from the right ones**, over some moves.

* `S`, `X`, `L`: the signature, the states and what the agent may know
* `d`: the law of the moves
* `lab`: what the agent knows just before a move
* `bel'`, `bel`: its beliefs about the state for all that it may know, and the right ones

The result is a number. -/
noncomputable def meanApart (d : FinDist ℝ (S.E × X)) (lab : S.E × X → L)
    (bel' bel : L → S.E → FinDist ℝ X) : ℝ :=
  d.expect fun p => apart (bel' (lab p) p.1).toFinsupp (bel (lab p) p.1).toFinsupp

/-- **The bound on the error**, for a distance `t` of the beliefs from the right ones.

* `B`: a bound on the logarithms of the preferences
* `m`: the number of things that can be perceived
* `t`: the distance

The result is `(B + log m) * t` plus the slack at `t`, that is, a constant times `t` minus
`t * log t`; it tends to 0 with `t`. -/
noncomputable def errorBound (B : ℝ) (m : ℕ) (t : ℝ) : ℝ := (B + Real.log m) * t + slack m t

/-- Two means differ by at most the mean of a bound on the difference.

* `Y`: the points
* `d`, `hd`: a law without negative weights
* `f`, `g`: the two functions
* `h`, `hfg`: the bound, and the hypothesis that it holds at the charged points

The result is the inequality. -/
theorem abs_expect_sub_le {Y : Type} (d : FinDist ℝ Y) (hd : d.NonNeg) {f g h : Y → ℝ}
    (hfg : ∀ y, d.Charges y → |f y - g y| ≤ h y) : |d.expect f - d.expect g| ≤ d.expect h := by
  rw [← FinDist.expect_toFinsupp, ← FinDist.expect_toFinsupp, ← FinDist.expect_toFinsupp,
    Meas.expect, Meas.expect, Meas.expect, Finsupp.sum, Finsupp.sum, Finsupp.sum,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy => ?_)
  rw [← smul_sub, smul_eq_mul, smul_eq_mul, abs_mul, abs_of_nonneg (hd.toFinsupp y)]
  exact mul_le_mul_of_nonneg_left (hfg y (FinDist.charges_of_mem_support hy)) (hd.toFinsupp y)

/-- **The mean cost at beliefs that are a little wrong** differs from the one at the right beliefs
by at most the bound at the mean distance.

* `S`, `X`, `D`, `Ω`, `L`: the signature, the states, the laws of waiting times, what is perceived
  and what the agent may know
* `[Fintype Ω]`: only finitely many things can be perceived
* `G`, `σ`, `see`, `pref`, `B`, `lab`, `bel'`, `bel`: the model, the behaviour of all, what the
  agent perceives of its moves, the weights that say what the agent prefers to perceive, a bound on
  the logarithms of the preferences, what the agent knows at a move, the agent’s own belief, in the
  same form and the right belief about the state, for each thing that the agent may know and each
  kind of event
* `d`, `hd`, `h1`: the law of the moves, with the hypotheses that it has no negative weights and a
  sum of at most 1
* `hB`: the hypothesis that the logarithms of the preferences are at most `B` in absolute value
* `hσ`: the hypothesis that the behaviour is a probability at these moves
* `hb`: the hypothesis that the beliefs are probabilities
* `hκ`: the hypothesis that what is perceived has a probability in every state that one of the
  beliefs charges

The result is the inequality. -/
theorem mean_cost_sub_le [Fintype Ω] (G : EventGameForm S X ℝ D) (σ : StatePolicy S X ℝ)
    (see : Sensor S X Ω) (pref : Ω → ℝ) {B : ℝ} (hB : ∀ ω, |Real.log (pref ω)| ≤ B)
    (d : FinDist ℝ (S.E × X)) (hd : d.NonNeg) (h1 : d.mass ≤ 1)
    (hσ : ∀ p, d.Charges p → (σ p.1 p.2).IsProb) {lab : S.E × X → L}
    {bel' bel : L → S.E → FinDist ℝ X}
    (hb : ∀ p, d.Charges p → (bel' (lab p) p.1).IsProb ∧ (bel (lab p) p.1).IsProb)
    (hκ : ∀ p, d.Charges p → ∀ a y, (bel' (lab p) p.1).Charges y ∨ (bel (lab p) p.1).Charges y →
      (ownObs G see p.1 y a).IsProb) :
    |meanCost G σ see pref d lab bel' - meanCost G σ see pref d lab bel|
      ≤ errorBound B (Fintype.card Ω) (meanApart d lab bel' bel) := by
  have hstep : ∀ p, d.Charges p →
      |((σ p.1 p.2).expect fun a => efeCostAt G see Real.log pref p.1 (bel' (lab p) p.1) a)
        - (σ p.1 p.2).expect fun a => efeCostAt G see Real.log pref p.1 (bel (lab p) p.1) a|
        ≤ errorBound B (Fintype.card Ω)
          (apart (bel' (lab p) p.1).toFinsupp (bel (lab p) p.1).toFinsupp) := fun p hp => by
    refine (abs_expect_sub_le (σ p.1 p.2) (hσ p hp).1 (h := fun _ => errorBound B (Fintype.card Ω)
      (apart (bel' (lab p) p.1).toFinsupp (bel (lab p) p.1).toFinsupp)) fun a _ => ?_).trans
        (le_of_eq ?_)
    · refine cost_sub_le G see pref hB p.1 a (hb p hp).1 (hb p hp).2 fun y hy => hκ p hp a y ?_
      exact hy.imp (fun h => FinDist.charges_of_mem_support (Finsupp.mem_support_iff.2 h))
        fun h => FinDist.charges_of_mem_support (Finsupp.mem_support_iff.2 h)
    · have h := (hσ p hp).2
      simp only [FinDist.mass, FinDist.expect, smul_eq_mul] at h ⊢
      rw [List.sum_map_mul_right (l := (σ p.1 p.2).entries) (f := Prod.snd), h, one_mul]
  refine (abs_expect_sub_le d hd hstep).trans ?_
  simp only [errorBound, FinDist.expect_add_fun]
  refine add_le_add (le_of_eq ?_) (slack_mean _ d hd h1 _ fun p => apart_nonneg _ _)
  exact FD.expect_smul_fun d (B + Real.log (Fintype.card Ω)) _

/-- **What the agent computes, against the predicted cost of its policy.**

* `S`, `X`, `D`, `Ω`, `L`: the signature, the states, the laws of waiting times, what is perceived
  and what the agent may know
* `[Fintype Ω]`: only finitely many things can be perceived
* `[DecidableEq Ω]`: what is perceived can be compared
* `G`, `σ`, `see`, `r`, `pref`, `B`, `n`, `x₀`, `T`, `lab`, `bel'`, `bel`: the model, the behaviour
  of all, what the agent perceives of its moves, the agent, the weights that say what the agent
  prefers to perceive, a bound on the logarithms of the preferences, a bound on the number of all
  moves, the first state, how many own moves are looked at, what the agent knows at a move, the
  agent’s own belief, in the same form and the right belief about the state, for each thing that the
  agent may know and each kind of event
* `hd`: the hypothesis that the laws of the own moves have no negative weights and sums of at most 1
* `hB`: the hypothesis that the logarithms of the preferences are at most `B` in absolute value
* `hσ`: the hypothesis that the behaviour is a probability at these moves
* `hex`: the hypothesis that the beliefs `bel` are right on average
* `hb`: the hypothesis that all beliefs are probabilities
* `hκ`: the hypothesis that what is perceived has a probability in every state that one of the
  beliefs charges
* `π`, `hπ`: the behaviour in terms of what the agent knows

The result: the sum of the mean costs at the agent's own beliefs differs from the predicted cost
plus the mean information about what the agent knows by at most the sum of the bounds at the mean
distances. -/
theorem abs_computed_sub_le [Fintype Ω] [DecidableEq Ω] (G : EventGameForm S X ℝ D)
    (σ : StatePolicy S X ℝ) (see : Sensor S X Ω) (r : S.M) (pref : Ω → ℝ) {B : ℝ}
    (hB : ∀ ω, |Real.log (pref ω)| ≤ B) (n : ℕ) (x₀ : X) (T : ℕ)
    (hd : ∀ k < T, (ownDrawLaw G σ r n x₀ k).NonNeg ∧ (ownDrawLaw G σ r n x₀ k).mass ≤ 1)
    (hσ : ∀ k < T, ∀ p, (ownDrawLaw G σ r n x₀ k).Charges p → (σ p.1 p.2).IsProb)
    {lab : S.E × X → L} {bel' bel : L → S.E → FinDist ℝ X}
    (hex : ExactAtDraws G σ r n x₀ T lab bel)
    (hb : ∀ k < T, ∀ p, (ownDrawLaw G σ r n x₀ k).Charges p →
      (bel' (lab p) p.1).IsProb ∧ (bel (lab p) p.1).IsProb)
    (hκ : ∀ k < T, ∀ p, (ownDrawLaw G σ r n x₀ k).Charges p → ∀ a y,
      (bel' (lab p) p.1).Charges y ∨ (bel (lab p) p.1).Charges y → (ownObs G see p.1 y a).IsProb)
    (π : L → S.E → FinDist ℝ S.A) (hπ : ∀ e y, σ e y = π (lab (e, y)) e) :
    |(∑ k ∈ Finset.range T, meanCost G σ see pref (ownDrawLaw G σ r n x₀ k) lab bel')
        - (classicalEFE G σ see r Real.log pref n x₀ T + ∑ k ∈ Finset.range T,
          infoWith Real.log (knownLaw G σ r n x₀ lab k) (predFrom G see bel))|
      ≤ ∑ k ∈ Finset.range T,
        errorBound B (Fintype.card Ω) (meanApart (ownDrawLaw G σ r n x₀ k) lab bel' bel) := by
  rw [← sum_cost_eq_classicalEFE_add_info G σ see r Real.log pref n x₀ T lab bel hex π hπ,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hk := Finset.mem_range.1 hk
  exact mean_cost_sub_le G σ see pref hB _ (hd k hk).1 (hd k hk).2 (hσ k hk) (hb k hk) (hκ k hk)

/-- **The predicted cost of a policy is at most what the agent computes at its beliefs, plus the
error.**

* `S`, `X`, `D`, `Ω`, `L`: the signature, the states, the laws of waiting times, what is perceived
  and what the agent may know
* `[Fintype Ω]`: only finitely many things can be perceived
* `[DecidableEq Ω]`: what is perceived can be compared
* `G`, `σ`, `see`, `r`, `pref`, `B`, `n`, `x₀`, `T`, `lab`, `bel'`, `bel`: the model, the behaviour
  of all, what the agent perceives of its moves, the agent, the weights that say what the agent
  prefers to perceive, a bound on the logarithms of the preferences, a bound on the number of all
  moves, the first state, how many own moves are looked at, what the agent knows at a move, the
  agent’s own belief, in the same form and the right belief about the state, for each thing that the
  agent may know and each kind of event
* `hd`, `hB`, `hσ`, `hex`, `hb`, `hκ`, `π`, `hπ`: as in `abs_computed_sub_le`
* `hp`: the hypothesis that what the agent expects to perceive at the right beliefs is a probability

The result is the inequality; with right beliefs the error is 0. -/
theorem classicalEFE_le_add_error [Fintype Ω] [DecidableEq Ω] (G : EventGameForm S X ℝ D)
    (σ : StatePolicy S X ℝ) (see : Sensor S X Ω) (r : S.M) (pref : Ω → ℝ) {B : ℝ}
    (hB : ∀ ω, |Real.log (pref ω)| ≤ B) (n : ℕ) (x₀ : X) (T : ℕ)
    (hd : ∀ k < T, (ownDrawLaw G σ r n x₀ k).NonNeg ∧ (ownDrawLaw G σ r n x₀ k).mass ≤ 1)
    (hσ : ∀ k < T, ∀ p, (ownDrawLaw G σ r n x₀ k).Charges p → (σ p.1 p.2).IsProb)
    {lab : S.E × X → L} {bel' bel : L → S.E → FinDist ℝ X}
    (hex : ExactAtDraws G σ r n x₀ T lab bel)
    (hb : ∀ k < T, ∀ p, (ownDrawLaw G σ r n x₀ k).Charges p →
      (bel' (lab p) p.1).IsProb ∧ (bel (lab p) p.1).IsProb)
    (hκ : ∀ k < T, ∀ p, (ownDrawLaw G σ r n x₀ k).Charges p → ∀ a y,
      (bel' (lab p) p.1).Charges y ∨ (bel (lab p) p.1).Charges y → (ownObs G see p.1 y a).IsProb)
    (π : L → S.E → FinDist ℝ S.A) (hπ : ∀ e y, σ e y = π (lab (e, y)) e)
    (hp : ∀ k < T, ∀ i, (knownLaw G σ r n x₀ lab k).Charges i → (predFrom G see bel i).IsProb) :
    classicalEFE G σ see r Real.log pref n x₀ T
      ≤ (∑ k ∈ Finset.range T, meanCost G σ see pref (ownDrawLaw G σ r n x₀ k) lab bel')
        + ∑ k ∈ Finset.range T,
          errorBound B (Fintype.card Ω) (meanApart (ownDrawLaw G σ r n x₀ k) lab bel' bel) := by
  have h := (abs_le.1 (abs_computed_sub_le G σ see r pref hB n x₀ T hd hσ hex hb hκ π hπ)).1
  have h2 : 0 ≤ ∑ k ∈ Finset.range T,
      infoWith Real.log (knownLaw G σ r n x₀ lab k) (predFrom G see bel) := by
    refine Finset.sum_nonneg fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    obtain ⟨h3, h4⟩ := known_sub σ lab _ (hd k hk).1 (hd k hk).2 (hσ k hk)
    exact info_nonneg _ h3 h4 _ (hp k hk)
  linarith

/-- With right beliefs the bound on the error is 0.

* `B`, `m`: a bound on the logarithms of the preferences, and the number of things that can be
  perceived

The result is the value of the bound at the distance 0. -/
theorem errorBound_zero (B : ℝ) (m : ℕ) : errorBound B m 0 = 0 := by
  simp [errorBound, slack]

/-- **The error tends to 0 with the distance.**

* `B`, `m`: a bound on the logarithms of the preferences, and the number of things that can be
  perceived

The result is this fact: the bound is continuous. -/
theorem continuous_errorBound (B : ℝ) (m : ℕ) : Continuous (errorBound B m) := by
  unfold errorBound slack
  exact (continuous_const.mul continuous_id).add
    ((continuous_id.mul continuous_const).add Real.continuous_negMulLog)

end BeliefError

end Mind

end SafeAgents

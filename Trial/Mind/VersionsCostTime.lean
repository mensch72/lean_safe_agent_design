import SafeAgents.Mind.BeliefExact
import SafeAgents.Mind.BeliefFactor
import Trial.Mind.VersionsCostTimeLaw

/-!
# Costs that count by time

In the library the predicted cost of a policy (its expected free energy) adds up the costs of the
agent's first `T` moves, however long they take.  Here it adds up over the units of time: for each
time, the cost of what the agent does and perceives at that time, as predicted at the start, times
`γ` for each unit of time before (`timeEFE`).  The time is shown by the state, so moves may take
different times.

* **The predicted cost is at most the mean cost at the beliefs**, each cost discounted by its time
  (`timeEFE_le`), if the beliefs are right on average, the agent knows the time, and there is on
  average at most one own move at each time.  The latter holds if time passes from each own move to
  the next (`drawsAt_mass_le`).
* The same step shows the present bound, which counts by own moves, also for an agent that may make
  fewer than `T` moves (`classicalEFE_le_of_fewer`).
* The two counts can order two policies differently: `Trial/Mind/VersionsCostTimeEx.lean`.
-/

namespace SafeAgents

namespace Mind

namespace CostTime

open EventGameForm

variable {S : GameSig} {X K D Ω L : Type}

/-- The present predicted cost of a policy is the sum of the predicted costs of the first own moves.

* `S`: the signature
* `X`: the states
* `K`: the scalars
* `D`: the laws of waiting times
* `Ω`: what is perceived
* `[Ring K]`: the arithmetic
* `[DecidableEq K]`, `[DecidableEq Ω]`: scalars and what is perceived can be compared
* `G`: the model
* `σ`: the behaviour of all
* `see`: what the agent perceives of its moves
* `r`: the agent
* `lg`: the logarithm
* `pref`: the weights that say what the agent prefers to perceive
* `n`: a bound on the number of all moves
* `x₀`: the first state
* `T`: how many own moves are looked at

The result is the equation. -/
theorem classicalEFE_eq_sum [Ring K] [DecidableEq K] [DecidableEq Ω] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) (r : S.M) (lg : K → K) (pref : Ω → K) (n : ℕ)
    (x₀ : X) (T : ℕ) : classicalEFE G σ see r lg pref n x₀ T
      = ∑ k ∈ Finset.range T, predicted G σ see lg pref (ownDrawLaw G σ r n x₀ k) := by
  simp only [predicted, ← riskList_eq, ← entList_eq]
  rfl

/-- **The present bound without the hypothesis that the agent surely makes `T` moves.**

* `S`, `X`, `D`, `Ω`, `L`: the signature, the states, the laws of waiting times, what is perceived
  and what the agent may know
* `[DecidableEq Ω]`: what is perceived can be compared
* `G`, `σ`, `see`, `r`, `pref`, `n`, `x₀`, `T`, `lab`, `bel`: the model, the behaviour of all, what
  the agent perceives of its moves, the agent, the weights that say what the agent prefers to
  perceive, a bound on the number of all moves, the first state, how many own moves are looked at,
  what the agent knows at a move and its belief about the state, for each thing that it may know and
  each kind of event
* `hd`: the hypothesis that the laws of the own moves have no negative weights and sums of at most 1
* `hσ`: the hypothesis that the behaviour is a probability at these moves
* `hex`: the hypothesis that the beliefs are right on average
* `π`, `hπ`: the behaviour in terms of what the agent knows
* `hκ`: the hypothesis that what the agent expects to perceive is a probability

The result is the inequality between the two evaluations that count by own moves. -/
theorem classicalEFE_le_of_fewer [DecidableEq Ω] (G : EventGameForm S X ℝ D) (σ : StatePolicy S X ℝ)
    (see : Sensor S X Ω) (r : S.M) (pref : Ω → ℝ) (n : ℕ) (x₀ : X) (T : ℕ)
    (hd : ∀ k < T, (ownDrawLaw G σ r n x₀ k).NonNeg ∧ (ownDrawLaw G σ r n x₀ k).mass ≤ 1)
    (hσ : ∀ k < T, ∀ p, (ownDrawLaw G σ r n x₀ k).Charges p → (σ p.1 p.2).IsProb)
    {lab : S.E × X → L} {bel : L → S.E → FinDist ℝ X} (hex : ExactAtDraws G σ r n x₀ T lab bel)
    (π : L → S.E → FinDist ℝ S.A) (hπ : ∀ e y, σ e y = π (lab (e, y)) e)
    (hκ : ∀ k < T, ∀ i, (knownLaw G σ r n x₀ lab k).Charges i → (predFrom G see bel i).IsProb) :
    classicalEFE G σ see r Real.log pref n x₀ T
      ≤ ∑ k ∈ Finset.range T, (ownDrawLaw G σ r n x₀ k).expect fun p => (σ p.1 p.2).expect fun a =>
        efeCostAt G see Real.log pref p.1 (bel (lab p) p.1) a := by
  rw [sum_cost_eq_classicalEFE_add_info G σ see r Real.log pref n x₀ T lab bel hex π hπ]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun k hk => ?_)
  have hk := Finset.mem_range.1 hk
  obtain ⟨h2, h3⟩ := known_sub σ lab _ (hd k hk).1 (hd k hk).2 (hσ k hk)
  exact info_nonneg _ h2 h3 _ (hκ k hk)

/-! ### Counting by time -/

/-- The own moves at a time, among the first `T` ones.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Semiring K]`: the arithmetic of the scalars
* `G`, `σ`, `r`, `n`, `x₀`: the model, the behaviour of all, the agent, a bound on the number of all
  moves, and the first state
* `T`: how many own moves are looked at
* `time`: the time that each state shows
* `t`: the time

The result is the law of these moves; its sum is the mean number of own moves at the time. -/
def drawsAt [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M) (n : ℕ)
    (x₀ : X) (T : ℕ) (time : X → ℕ) (t : ℕ) : FinDist K (S.E × X) :=
  ⟨(List.range T).flatMap fun k =>
    ((ownDrawLaw G σ r n x₀ k).filter fun p => decide (time p.2 = t)).entries⟩

/-- **The predicted cost of a policy, counted by time**, with a factor for each unit of time.

* `S`, `X`, `K`, `D`, `Ω`: the signature, the states, the scalars, the laws of waiting times and
  what is perceived
* `[Ring K]`: the arithmetic of the scalars
* `G`, `σ`, `see`, `r`: the model, the behaviour of all, the sensor and the agent
* `lg`, `pref`: the logarithm and the preferences
* `n`, `x₀`: a bound on the number of all moves, and the first state
* `T`: how many own moves are looked at
* `time`: the time that each state shows
* `γ`: the factor for each unit of time
* `N`: the number of units of time

The result is a number. -/
noncomputable def timeEFE [Ring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (see : Sensor S X Ω) (r : S.M) (lg : K → K) (pref : Ω → K) (n : ℕ) (x₀ : X) (T : ℕ)
    (time : X → ℕ) (γ : K) (N : ℕ) : K :=
  ∑ t ∈ Finset.range N, γ ^ t * predicted G σ see lg pref (drawsAt G σ r n x₀ T time t)

/-- A mean over the own moves at a time.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Semiring K]`: the arithmetic of the scalars
* `V`: the values
* `[AddCommMonoid V]`: values can be added
* `[Module K V]`: and multiplied by scalars
* `G`, `σ`, `r`, `n`, `x₀`, `T`, `time`, `t`: the model, the behaviour of all, the agent, a bound on
  the number of all moves, the first state, how many own moves are looked at, the time that each
  state shows and the time
* `f`: what is counted

The result writes it by the laws of the first `T` own moves. -/
theorem expect_drawsAt [Semiring K] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M) (n : ℕ) (x₀ : X) (T : ℕ)
    (time : X → ℕ) (t : ℕ) (f : S.E × X → V) : (drawsAt G σ r n x₀ T time t).expect f
      = ∑ k ∈ Finset.range T, (ownDrawLaw G σ r n x₀ k).expect fun p =>
        if time p.2 = t then f p else 0 := by
  have h : ∀ k, ((ownDrawLaw G σ r n x₀ k).filter fun p => decide (time p.2 = t)).expect f
      = (ownDrawLaw G σ r n x₀ k).expect fun p => if time p.2 = t then f p else 0 := fun k => by
    rw [FD.expect_filter]; simp
  simp only [← h]
  induction T with
  | zero => simp [drawsAt, FinDist.expect]
  | succ T ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp [drawsAt, FinDist.expect, List.range_succ]

/-- The own moves at a time have no negative weights if this holds for each own move.

* `S`, `X`, `D`, `G`, `σ`, `r`, `n`, `x₀`, `T`, `time`: the signature, the states, the laws of
  waiting times, the model, the behaviour of all, the agent, a bound on the number of all moves, the
  first state, how many own moves are looked at and the time that each state shows
* `hd`: the hypothesis for the first `T` own moves
* `t`: the time

The result is this fact. -/
theorem drawsAt_nonNeg (G : EventGameForm S X ℝ D) (σ : StatePolicy S X ℝ) (r : S.M) (n : ℕ)
    (x₀ : X) (T : ℕ) (time : X → ℕ) (hd : ∀ k < T, (ownDrawLaw G σ r n x₀ k).NonNeg) (t : ℕ) :
    (drawsAt G σ r n x₀ T time t).NonNeg := by
  intro p hp
  obtain ⟨k, hk, hp⟩ := List.mem_flatMap.1 hp
  exact hd k (List.mem_range.1 hk) p (List.mem_filter.1 hp).1

/-- **At each time there is on average at most one own move, if time passes from each own move to
the next.**

* `S`, `X`, `D`, `G`, `σ`, `r`, `n`, `x₀`, `T`, `time`: the signature, the states, the laws of
  waiting times, the model, the behaviour of all, the agent, a bound on the number of all moves, the
  first state, how many own moves are looked at and the time that each state shows
* `h0`: the hypothesis that the law of the first own move has no negative weights and a sum of at
  most 1
* `hs`: the hypothesis that, after each own move, this holds for the law of the next one, and that
  the next one comes at a later time
* `t`: the time
* `hd`: the hypothesis that the laws of the own moves have no negative weights

The result is that the law of the own moves at the time has a sum of at most 1. -/
theorem drawsAt_mass_le (G : EventGameForm S X ℝ D) (σ : StatePolicy S X ℝ) (r : S.M) (n : ℕ)
    (x₀ : X) (T : ℕ) (time : X → ℕ) (hd : ∀ k < T, (ownDrawLaw G σ r n x₀ k).NonNeg)
    (h0 : (ownDrawLaw G σ r n x₀ 0).mass ≤ 1)
    (hs : ∀ k < T, ∀ p, (ownDrawLaw G σ r n x₀ k).Charges p →
      let next := (σ p.1 p.2).bind fun a => (G.land p.1 p.2 a).bind (ownDrawList G σ r n)
      next.NonNeg ∧ next.mass ≤ 1 ∧ ∀ p', next.Charges p' → time p.2 < time p'.2) (t : ℕ) :
    (drawsAt G σ r n x₀ T time t).mass ≤ 1 := by
  rw [FinDist.mass_eq_expect, expect_drawsAt]
  have key : ∀ k < T, (∑ j ∈ Finset.range (k + 1), (ownDrawLaw G σ r n x₀ j).expect fun p =>
      if time p.2 = t then (1 : ℝ) else 0) + ((ownDrawLaw G σ r n x₀ k).expect fun p =>
        if time p.2 < t then (1 : ℝ) else 0) ≤ 1 := by
    have hadd : ∀ k, ((ownDrawLaw G σ r n x₀ k).expect fun p => if time p.2 = t then (1 : ℝ) else 0)
        + ((ownDrawLaw G σ r n x₀ k).expect fun p => if time p.2 < t then (1 : ℝ) else 0)
          = (ownDrawLaw G σ r n x₀ k).expect fun p => if time p.2 ≤ t then (1 : ℝ) else 0 :=
      fun k => by
        rw [← FinDist.expect_add_fun]
        refine congrArg _ (funext fun p => ?_)
        rcases lt_trichotomy (time p.2) t with h | h | h
        · simp [h, h.ne, h.le]
        · simp [h]
        · simp [h.ne', not_lt.2 h.le, not_le.2 h]
    intro k
    induction k with
    | zero =>
      intro hk
      rw [Finset.sum_range_one, hadd]
      refine le_trans ?_ h0
      rw [FinDist.mass_eq_expect, ← FinDist.expect_toFinsupp, ← FinDist.expect_toFinsupp]
      exact Meas.expect_mono (hd 0 hk).toFinsupp fun p _ => by split_ifs <;> norm_num
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, add_assoc, hadd]
      refine le_trans (add_le_add_right ?_ _) (ih (Nat.lt_of_succ_lt hk))
      rw [ownDrawLaw, FinDist.expect_bind, ← FinDist.expect_toFinsupp, ← FinDist.expect_toFinsupp]
      refine Meas.expect_mono (hd k (Nat.lt_of_succ_lt hk)).toFinsupp fun p hp => ?_
      obtain ⟨h1, h2, h3⟩ := hs k (Nat.lt_of_succ_lt hk) p (FinDist.charges_of_mem_support hp)
      by_cases h : time p.2 < t
      · rw [ite_eq_left h]
        refine le_trans ?_ h2
        rw [FinDist.mass_eq_expect, ← FinDist.expect_toFinsupp, ← FinDist.expect_toFinsupp]
        exact Meas.expect_mono h1.toFinsupp fun p _ => by split_ifs <;> norm_num
      · rw [ite_eq_right h]
        refine le_of_eq ((expect_congr_charged _ _ (fun _ => 0) fun p' hp' => ?_).trans (by
          simp [FinDist.expect]))
        exact ite_eq_right (not_le.2 (lt_of_le_of_lt (not_lt.1 h) (h3 p' hp')))
  cases T with
  | zero => simp
  | succ T =>
    refine le_trans (le_add_of_nonneg_right ?_) (key T (Nat.lt_succ_self T))
    rw [← FinDist.expect_toFinsupp]
    exact Meas.expect_nonneg (hd T (Nat.lt_succ_self T)).toFinsupp fun p _ => by
      split_ifs <;> norm_num

/-- **Counted by time with a discount, the predicted cost of a policy is at most the mean cost at
the beliefs**, each cost discounted by its time.

* `S`, `X`, `D`, `Ω`, `L`, `G`, `σ`, `see`, `r`, `pref`, `n`, `x₀`, `T`, `time`, `lab`, `bel`: the
  signature, the states, the laws of waiting times, what is perceived, what the agent may know, the
  model, the behaviour of all, what the agent perceives of its moves, the agent, the weights that
  say what the agent prefers to perceive, a bound on the number of all moves, the first state, how
  many own moves are looked at, the time that each state shows, what the agent knows at a move and
  its belief about the state, for each thing that it may know and each kind of event
* `γ`, `hγ`: the factor for each unit of time, and the hypothesis that it is not negative
* `N`, `hN`: the number of units of time, and the hypothesis that the looked-at own moves come
  before
* `hd`: the hypothesis that the laws of the own moves have no negative weights
* `h1`: the hypothesis that there is on average at most one own move at each time
  (`drawsAt_mass_le`)
* `hσ`: the hypothesis that the behaviour is a probability at the own moves
* `hex`: the hypothesis that the beliefs are right on average, as in the present version
* `clock`, `hclock`: the hypothesis that the agent knows the time
* `π`, `hπ`: the behaviour in terms of what the agent knows
* `hκ`: the hypothesis that what the agent expects to perceive is a probability

The result is the inequality. -/
theorem timeEFE_le (G : EventGameForm S X ℝ D) (σ : StatePolicy S X ℝ) (see : Sensor S X Ω)
    (r : S.M) (pref : Ω → ℝ) (n : ℕ) (x₀ : X) (T : ℕ) (time : X → ℕ) {γ : ℝ} (hγ : 0 ≤ γ) (N : ℕ)
    (hN : ∀ k < T, ∀ p, (ownDrawLaw G σ r n x₀ k).Charges p → time p.2 < N)
    (hd : ∀ k < T, (ownDrawLaw G σ r n x₀ k).NonNeg)
    (h1 : ∀ t < N, (drawsAt G σ r n x₀ T time t).mass ≤ 1)
    (hσ : ∀ k < T, ∀ p, (ownDrawLaw G σ r n x₀ k).Charges p → (σ p.1 p.2).IsProb)
    {lab : S.E × X → L} {bel : L → S.E → FinDist ℝ X} (hex : ExactAtDraws G σ r n x₀ T lab bel)
    (clock : L → ℕ) (hclock : ∀ p, time p.2 = clock (lab p))
    (π : L → S.E → FinDist ℝ S.A) (hπ : ∀ e y, σ e y = π (lab (e, y)) e)
    (hκ : ∀ k < T, ∀ i, (knownLaw G σ r n x₀ lab k).Charges i → (predFrom G see bel i).IsProb) :
    timeEFE G σ see r Real.log pref n x₀ T time γ N
      ≤ ∑ k ∈ Finset.range T, (ownDrawLaw G σ r n x₀ k).expect fun p => γ ^ time p.2 *
        (σ p.1 p.2).expect fun a => efeCostAt G see Real.log pref p.1 (bel (lab p) p.1) a := by
  have hch : ∀ t p, (drawsAt G σ r n x₀ T time t).Charges p →
      ∃ k < T, (ownDrawLaw G σ r n x₀ k).Charges p := by
    rintro t p ⟨w, hw, hne⟩
    obtain ⟨k, hk, hp⟩ := List.mem_flatMap.1 hw
    exact ⟨k, List.mem_range.1 hk, w, (List.mem_filter.1 hp).1, hne⟩
  have hright : ∀ t, RightOn (drawsAt G σ r n x₀ T time t) lab bel := by
    intro t V _ _ φ
    rw [expect_drawsAt, expect_drawsAt]
    refine Finset.sum_congr rfl fun k hk => ?_
    have h := hex k (Finset.mem_range.1 hk) fun l e y => if clock l = t then φ l e y else 0
    simp only [hclock]
    refine h.trans (congrArg _ (funext fun p => ?_))
    split_ifs
    · rfl
    · simp [FinDist.expect]
  refine le_trans (Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (predicted_le G σ see
    pref (drawsAt G σ r n x₀ T time t) (drawsAt_nonNeg G σ r n x₀ T time hd t)
    (h1 t (Finset.mem_range.1 ht)) (fun p hp => ?_) (hright t) π hπ fun i hi => ?_)
      (pow_nonneg hγ t)) (le_of_eq ?_)
  · obtain ⟨k, hk, hp⟩ := hch t p hp
    exact hσ k hk p hp
  · obtain ⟨p, hp, hi⟩ := FinDist.Charges.of_bind hi
    obtain ⟨k, hk, hp⟩ := hch t p hp
    exact hκ k hk i (FinDist.charges_bind hp hi)
  · simp only [expect_drawsAt, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [← smul_eq_mul, ← FD.expect_smul_fun]
    rw [← FD.expect_finset_sum]
    refine expect_congr_charged _ _ _ fun p hp => ?_
    simp only [smul_ite, smul_zero]
    rw [Finset.sum_ite_eq (Finset.range N) (time p.2),
      ite_eq_left (Finset.mem_range.2 (hN k (Finset.mem_range.1 hk) p hp))]
    exact (FD.expect_smul_fun _ _ _).symm

end CostTime

end Mind

end SafeAgents

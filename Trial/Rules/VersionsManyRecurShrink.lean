import SafeAgents.Power.EndlessMetric
import Trial.Rules.VersionsManyRecur
import Trial.Rules.VersionsManySteps

/-!
# Where each move shrinks what comes after it, some policy fits the note's rule

If infinitely many situations can recur, some policy is consistent with the note's rule, if the
numbers of the metric are uniform limits of cuts (`Trial/Rules/VersionsManyRecur.lean`). Here this
is proved from a condition on single moves: each shrinks what comes after it by a factor `q < 1`
(`ShrinksBy`, `Trial/Rules/VersionsManySteps.lean`).

* `TimeShrinks.low_settles`: where time goes on in each move, the cuts of `V_L` converge uniformly.
* **`ShrinksBy.cuts_settle`**: all cuts converge uniformly.
* **`ShrinksBy.steady_forever`**: so some policy is consistent with the note's rule in all
  situations, however many there are. The numbers that belong to it are the limits of the cuts
  (`countForever`, `lowForever`).

Definitions: `OpenHier.countForever`, `OpenHier.lowForever`.
-/

namespace SafeAgents

open Hierarchy Constrained Filter Topology

namespace OpenHier

variable {H A Ar ι : Type} {St : ι → Type} {N : OpenHier H A Ar ι St}

/-! ### Bounds -/

/-- **A bound of the numbers of goals**, whatever the policy and the number of steps are.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`, `q`, `B`, `h`: the data, whose moves shrink what comes after them (the first three implicit)
* `C`, `hB`, `h1`, `h2`: the bound; it is large enough (the first implicit)
* `hS`: the data are sound
* `p`, `hp`: a policy (the first implicit)
* `k`: the human
* `n`, `s`: the number of steps and the situation

The result is an inequality. -/
theorem ShrinksBy.countWithin_le {q B C : ℝ} (h : N.ShrinksBy q B) (hS : N.Sound) (hB : B ≤ C)
    (h1 : 1 ≤ C) (h2 : 1 + q * C ≤ C) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p) (k : H) :
    ∀ n s, N.countWithin p k n s ≤ C
  | 0, _ => h1
  | n + 1, s => by
    show N.countGiven k s + N.countPart p k (N.countWithin p k n) s ≤ C
    have ih := h.countWithin_le hS hB h1 h2 hp k n
    unfold countGiven countPart
    cases hμ : N.base.hand s with
    | some μ =>
      show 0 + Meas.expect μ (N.countWithin p k n) ≤ C
      have h3 := Meas.expect_mono (hS.handed s μ hμ).1 (g := fun _ => C) fun s' _ => ih s'
      rwa [SafeAgents.expect_const, (hS.handed s μ hμ).2, one_mul, ← zero_add (Meas.expect _ _)]
        at h3
    | none =>
      cases he : N.base.atEdge s with
      | true =>
        simp only [ite_true, add_zero]
        exact (h.edge k s).trans hB
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        match s, hμ, he with
        | [], _, he => exact absurd he (by simp [atEdge])
        | ix :: up, hμ, he =>
          have hm : N.Moves (ix :: up) := ⟨hμ, he⟩
          refine le_trans ?_ h2
          refine add_le_add_right ((Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih _)
            (wayTerm_nonneg hS k y fun a _ => (hp _ hm).1 a)).trans ?_) 1
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (h.goals p hp k ix up hm) (zero_le_one.trans h1)

/-- **The present part of `V_L` is bounded**, whatever the numbers of goals are.

* `[Fintype H]`: there are finitely many players
* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`, `hS`: the data, which are sound (the first implicit)
* `hx`, `he`: `ξ` and `η` are positive

The result is a positive bound. -/
theorem powerOf_le [Fintype H] (hS : N.Sound) (hx : 0 < N.par.ξ) (he : 0 < N.par.η) : ∃ M, 0 < M ∧
    ∀ (V : H → Sit ι St → ℝ), (∀ h s, 1 ≤ V h s) → ∀ s,
      (2 : ℝ) ^ (-(N.par.η * N.powerOf V s)) ≤ M := by
  rcases isEmpty_or_nonempty H with hE | hne
  · refine ⟨_, Real.rpow_pos_of_pos two_pos (-(N.par.η * (-(1 / N.par.ξ) * Real.logb 2 0))),
      fun V _ s => le_of_eq ?_⟩
    unfold powerOf levelP
    rw [Finset.univ_eq_empty, Finset.sum_empty]
  · refine ⟨WholeLow.lowOf N.par.η (0 - 1 / N.par.ξ * Real.logb 2 (∑ h, N.base.humans h)),
      Real.rpow_pos_of_pos two_pos _, fun V hV s => ?_⟩
    refine Endless.lowOf_levelP_le hx he hS.humans fun h => ?_
    exact mul_nonneg (one_div_nonneg.2 hS.zeta.le) (Real.logb_nonneg one_lt_two (hV h s))

/-- **A bound of `V_L`**, whatever the policy and the number of steps are.

* `[Fintype H]`: there are finitely many players
* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`, `hS`: the data, which are sound (the first implicit)
* `C`, `hB`, `hC`, `h0`: the bound; it is large enough (the first implicit)
* `M`, `V`, `hM`: a bound of the present part, for given numbers of goals (the first two implicit)
* `p`, `hp`: a policy (the first implicit)
* `n`, `s`: the number of steps and the situation

The result is an inequality. -/
theorem lowWithin_le [Fintype H] {C M : ℝ} (hS : N.Sound) (hB : ∀ s, N.edgeVL s ≤ C)
    (hC : M / N.par.ωr ≤ C) (h0 : 0 ≤ C) {V : H → Sit ι St → ℝ}
    (hM : ∀ s, (2 : ℝ) ^ (-(N.par.η * N.powerOf V s)) ≤ M) {p : Sit ι St → Ar → ℝ}
    (hp : N.Laws p) : ∀ n s, N.lowWithin p V n s ≤ C
  | 0, _ => h0
  | n + 1, s => by
    show N.lowGiven p V s + N.lowPart p (N.lowWithin p V n) s ≤ C
    have ih := lowWithin_le hS hB hC h0 hM hp n
    cases hμ : N.base.hand s with
    | some μ =>
      unfold lowGiven lowPart
      rw [hμ]
      show 0 + Meas.expect μ (N.lowWithin p V n) ≤ C
      have h3 := Meas.expect_mono (hS.handed s μ hμ).1 (g := fun _ => C) fun s' _ => ih s'
      rwa [SafeAgents.expect_const, (hS.handed s μ hμ).2, one_mul, ← zero_add (Meas.expect _ _)]
        at h3
    | none =>
      cases he : N.base.atEdge s with
      | true =>
        unfold lowGiven lowPart
        rw [hμ]
        simp only [he, ite_true, add_zero]
        exact hB s
      | false =>
        match s, hμ, he with
        | [], _, he => exact absurd he (by simp [atEdge])
        | ix :: up, hμ, he =>
          have hm : N.Moves (ix :: up) := ⟨hμ, he⟩
          have hl := hp _ hm
          have e : N.lowGiven p V (ix :: up) + N.lowPart p (N.lowWithin p V n) (ix :: up) =
              ∑ a ∈ N.base.menuAt (ix :: up), p (ix :: up) a *
                N.lowAfter V (N.lowWithin p V n) ix up a := by
            unfold lowGiven lowPart
            rw [hμ]
            simp only [he, Bool.false_eq_true, ite_false]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← mul_add]
            exact congrArg _ (expect_add' _ _ _).symm
          rw [e]
          refine (Finset.sum_le_sum (g := fun a => p (ix :: up) a * C) fun a ha =>
            mul_le_mul_of_nonneg_left ?_ (hl.1 a)).trans (le_of_eq ?_)
          · have h3 := Meas.expect_mono (hS.move _ _ hm.2 a ha).1 (g := fun _ => C)
              (f := fun m => (2 : ℝ) ^ (-(N.par.η * N.powerOf V (ix :: up))) *
                stayExp N.par.ωr m.1 + expFactor N.par.ωr m.1 *
                  N.lowWithin p V n ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)) fun m hm' => by
                have h4 := disc_le hS.rate (hS.dur _ _ hm.2 a ha m hm')
                have h5 : 0 < expFactor N.par.ωr m.1 := Real.exp_pos _
                have h6 := (stay_nonneg hS.rate (hS.dur _ _ hm.2 a ha m hm')).1
                have h7 : M * stayExp N.par.ωr m.1 = (1 - expFactor N.par.ωr m.1) *
                    (M / N.par.ωr) := by unfold stayExp; ring
                have h8 := mul_le_mul_of_nonneg_right (hM (ix :: up)) h6
                have h9 := mul_le_mul_of_nonneg_left hC (sub_nonneg.2 h4.1)
                have h10 := mul_le_mul_of_nonneg_left (ih ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)) h5.le
                linarith
            rwa [SafeAgents.expect_const, (hS.move _ _ hm.2 a ha).2, one_mul] at h3
          · rw [← Finset.sum_mul, sum_laws hl, one_mul]

/-! ### The cuts converge -/

/-- **The weighted number of goals of a play that may go on for ever**: the limit of the cuts.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data
* `p`: the policy
* `h`: the human
* `s`: the situation

The result is a number; it means something if the cuts converge. -/
noncomputable def countForever (N : OpenHier H A Ar ι St) (p : Sit ι St → Ar → ℝ) (h : H)
    (s : Sit ι St) : ℝ := limUnder atTop fun n => N.countWithin p h n s

/-- **The value of `V_L` of a play that may go on for ever**: the limit of the cuts.

* `[Fintype H]`: there are finitely many players
* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data
* `p`: the policy
* `s`: the situation

The result is a number; it means something if the cuts converge. -/
noncomputable def lowForever [Fintype H] (N : OpenHier H A Ar ι St) (p : Sit ι St → Ar → ℝ)
    (s : Sit ι St) : ℝ := limUnder atTop fun n => N.lowWithin p (N.countForever p) n s

/-- **Where time goes on in each move, the cuts of `V_L` converge uniformly in the policy**, for
any numbers of goals.

* `[Fintype H]`: there are finitely many players
* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`, `q`, `B`, `h`: the data, whose moves take time (the first three implicit)
* `hH`, `hS`: hand-overs lower the rank, and the data are sound
* `hx`, `he`: `ξ` and `η` are positive
* `V`, `hV`: numbers of goals for each policy, which are at least 1 (the first implicit)
* `s`: the situation

The result is uniform convergence. -/
theorem TimeShrinks.low_settles [Fintype H] {q B : ℝ} (h : N.TimeShrinks q B)
    (hH : N.base.HandLaw) (hS : N.Sound) (hx : 0 < N.par.ξ) (he : 0 < N.par.η)
    {V : (Sit ι St → Ar → ℝ) → H → Sit ι St → ℝ} (hV : ∀ p, N.Laws p → ∀ k s, 1 ≤ V p k s)
    (s : Sit ι St) : TendstoUniformlyOn (fun n p => N.lowWithin p (V p) n s)
      (fun p => limUnder atTop fun n => N.lowWithin p (V p) n s) atTop {p | N.Laws p} := by
  obtain ⟨M, hM0, hM⟩ := powerOf_le hS hx he
  have hC : 0 ≤ max B (M / N.par.ωr) := le_max_of_le_right (div_pos hM0 hS.rate).le
  have hl : UniformCauchySeqOn (fun n p => N.lowWithin p (V p) n s) atTop {p | N.Laws p} := by
    refine uniform_of_shrinks (rank := N.base.rank) (c := fun n p s => N.lowWithin p (V p) n s)
      h.nonneg h.lt_one hC (fun n p hp s => ?_) (fun s => ?_) s
    · rw [abs_of_nonneg (lowWithin_nonneg hS hp _ n s)]
      exact lowWithin_le hS (fun s => (h.edgeL s).trans (le_max_left _ _)) (le_max_right _ _) hC
        (hM _ (hV p hp)) hp n s
    · obtain ⟨D, r, hr, hD⟩ := h.lowPart_le hH hS s
      refine ⟨D, r, hr, fun p hp m n e h0 hg => ?_⟩
      have := hD p hp (fun s => -1 * N.lowWithin p (V p) n s + N.lowWithin p (V p) m s) e h0
        fun s' hs' => by
          rw [show -1 * N.lowWithin p (V p) n s' + N.lowWithin p (V p) m s' =
            N.lowWithin p (V p) m s' - N.lowWithin p (V p) n s' by ring]
          exact hg s' hs'
      rw [lowPart_lin] at this
      rwa [show N.lowWithin p (V p) (m + 1) s - N.lowWithin p (V p) (n + 1) s =
        -1 * N.lowPart p (fun s => N.lowWithin p (V p) n s) s +
          N.lowPart p (fun s => N.lowWithin p (V p) m s) s by
        show (N.lowGiven p _ s + N.lowPart p (N.lowWithin p _ m) s) -
          (N.lowGiven p _ s + N.lowPart p (N.lowWithin p _ n) s) = _
        ring]
  exact hl.tendstoUniformlyOn_of_tendsto fun p hp => CauchySeq.tendsto_limUnder (hl.cauchySeq hp)

/-- **Where each move shrinks what comes after it, the cuts converge uniformly in the policy.**

* `[Fintype H]`: there are finitely many players
* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`, `q`, `B`, `h`: the data, whose moves shrink what comes after them (the first three implicit)
* `hH`, `hS`: hand-overs lower the rank, and the data are sound
* `hx`, `he`: `ξ` and `η` are positive

The result is the assumption of `steady_everywhere`. -/
theorem ShrinksBy.cuts_settle [Fintype H] {q B : ℝ} (h : N.ShrinksBy q B) (hH : N.base.HandLaw)
    (hS : N.Sound) (hx : 0 < N.par.ξ) (he : 0 < N.par.η) :
    N.Settles N.countForever N.lowForever := by
  have hq := sub_pos.2 h.lt_one
  have lim : ∀ {c : ℕ → (Sit ι St → Ar → ℝ) → ℝ},
      UniformCauchySeqOn c atTop {p | N.Laws p} →
        TendstoUniformlyOn c (fun p => limUnder atTop fun n => c n p) atTop {p | N.Laws p} :=
    fun h => h.tendstoUniformlyOn_of_tendsto fun p hp =>
      CauchySeq.tendsto_limUnder (h.cauchySeq hp)
  -- the numbers of goals
  obtain ⟨C, hB, h1, h2⟩ : ∃ C, B ≤ C ∧ 1 ≤ C ∧ 1 + q * C ≤ C := by
    refine ⟨max B (1 / (1 - q)), le_max_left _ _, le_max_of_le_right ?_, ?_⟩
    · rw [le_div_iff₀ hq]
      linarith [h.nonneg]
    · have h3 := mul_le_mul_of_nonneg_left (le_max_right B (1 / (1 - q))) hq.le
      rw [mul_one_div_cancel hq.ne'] at h3
      linarith
  have hc : ∀ k s, UniformCauchySeqOn (fun n p => N.countWithin p k n s) atTop
      {p | N.Laws p} := fun k => by
    refine uniform_of_shrinks (rank := N.base.rank) (c := fun n p s => N.countWithin p k n s)
      h.nonneg h.lt_one (zero_le_one.trans h1) (fun n p hp s => ?_) fun s => ?_
    · rw [abs_of_nonneg (zero_le_one.trans (one_le_countWithin hS hp k n s))]
      exact h.countWithin_le hS hB h1 h2 hp k n s
    · obtain ⟨D, r, hr, hD⟩ := h.countPart_le hH hS k s
      refine ⟨D, r, hr, fun p hp m n e h0 hg => ?_⟩
      have := hD p hp (fun s => -1 * N.countWithin p k n s + N.countWithin p k m s) e h0
        fun s' hs' => by
          rw [show -1 * N.countWithin p k n s' + N.countWithin p k m s' =
            N.countWithin p k m s' - N.countWithin p k n s' by ring]
          exact hg s' hs'
      rw [countPart_lin] at this
      rwa [show N.countWithin p k (m + 1) s - N.countWithin p k (n + 1) s =
        -1 * N.countPart p k (fun s => N.countWithin p k n s) s +
          N.countPart p k (fun s => N.countWithin p k m s) s by
        show (N.countGiven k s + N.countPart p k (N.countWithin p k m) s) -
          (N.countGiven k s + N.countPart p k (N.countWithin p k n) s) = _
        ring]
  have hV : ∀ p, N.Laws p → ∀ k s, 1 ≤ N.countForever p k s := fun p hp k s =>
    ge_of_tendsto' ((lim (hc k s)).tendsto_at hp) fun n => one_le_countWithin hS hp k n s
  exact ⟨fun k s => lim (hc k s), h.low_settles hH hS hx he hV⟩

/-- **Where each move shrinks what comes after it, some policy is consistent with the note's rule in
all situations**, however many there are and however often they recur.

* `[Fintype H]`: there are finitely many players
* `[Finite Ar]`: there are finitely many actions of the robot
* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`, `q`, `B`, `h`: the data, whose moves shrink what comes after them (the first three implicit)
* `hH`, `hS`: hand-overs lower the rank, and the data are sound
* `hx`, `he`: `ξ` and `η` are positive
* `hm`: where the robot chooses, some action is available

The result is a policy that is consistent in every finite set of situations, so in all of them. -/
theorem ShrinksBy.steady_forever [Fintype H] [Finite Ar] {q B : ℝ} (h : N.ShrinksBy q B)
    (hH : N.base.HandLaw) (hS : N.Sound) (hx : 0 < N.par.ξ) (he : 0 < N.par.η)
    (hm : ∀ s, N.Moves s → (N.base.menuAt s).Nonempty) :
    ∃ p, N.Laws p ∧ ∀ F, N.Steady F p (N.countForever p) (N.lowForever p) := by
  refine steady_everywhere hH hS (fun F ix up _ hs a ha => Or.inl ?_) hm (h.cuts_settle hH hS hx he)
  by_contra hne
  push Not at hne
  have hq := hS.move ix.1 ix.2 hs.2 a ha
  have h1 : Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) (fun _ => (1 : ℝ)) ≤
      Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun m => expFactor N.par.ωr m.1 :=
    Meas.expect_mono hq.1 fun m hm' => by
      rw [expFactor, Real.one_le_exp_iff]
      exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hS.rate.le (hne m hm'))
  rw [SafeAgents.expect_const, hq.2, one_mul] at h1
  exact absurd (h1.trans (h.time ix up hs a ha)) (not_le.2 h.lt_one)

end OpenHier

end SafeAgents

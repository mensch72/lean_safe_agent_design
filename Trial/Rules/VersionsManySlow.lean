import Trial.Rules.VersionsManyRecurShrink

/-!
# Where the numbers of goals grow slowly, some policy fits the note's rule

Infinitely many situations may be possible, and plays may go on for ever. Some policy is consistent
with the note's rule if the cuts of the numbers converge uniformly in the policy
(`OpenHier.steady_everywhere`, `Trial/Rules/VersionsManyRecur.lean`). Here this is proved from the
size of the numbers of goals alone.

* `countWithin_mono`, `countForever_tendsto`, `countForever_eq`: the cuts of a number of goals grow
  with the number of steps. So they converge if they are bounded, and the limit solves the note's
  recursion.
* **`GrowsSlowly`**: `k` moves away the numbers of goals are at most `C k`, whatever the robot does,
  and the sum of all `1 / C k` is infinite. For example `C k = c (k + 1)`: the numbers grow at most
  linearly with the number of moves.
* **`GrowsSlowly.count_settles`**: then the cuts converge uniformly. The reason: each move adds the
  goal to be where one is, which is worth 1. So if a number of goals is at most `C`, at most the
  share `1 - 1 / C` of it can come from goals that need a further move.
* **`steady_slow`**: so some policy is consistent with the note's rule in all situations, if
  moreover each move takes time (`TimeShrinks`). **`steady_bounded`**: this holds in particular if
  the numbers of goals are bounded.

If the numbers of goals grow faster but stay below a number for each situation that no policy
raises, the answer depends on the exponent `ζ` of the chances: for `ζ < 1` some policy still fits
(`Trial/Rules/VersionsManyCeiling.lean`), for every `ζ ≥ 1` there need not be one
(`Trial/Rules/VersionsManyGarden.lean`).

Definitions: `OpenHier.GrowsSlowly`.
-/

namespace SafeAgents

open Hierarchy Constrained Filter Topology

namespace OpenHier

/-- **A product of shares is 0 in the limit if what is taken away adds up to infinity.**

* `a`: what is taken away in each step (implicit)
* `h0`, `h1`: it is from `[0, 1]`
* `hs`: its sum is infinite

The result is a limit. -/
theorem prod_shares_zero {a : ℕ → ℝ} (h0 : ∀ n, 0 ≤ a n) (h1 : ∀ n, a n ≤ 1)
    (hs : ¬Summable a) :
    Tendsto (fun k => ∏ i ∈ Finset.range k, (1 - a i)) atTop (𝓝 0) := by
  have h2 := (not_summable_iff_tendsto_nat_atTop_of_nonneg h0).1 hs
  refine squeeze_zero (fun k => Finset.prod_nonneg fun i _ => sub_nonneg.2 (h1 i)) (fun k => ?_)
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2)
  show _ ≤ Real.exp (-∑ i ∈ Finset.range k, a i)
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => sub_nonneg.2 (h1 i)) fun i _ => Real.one_sub_le_exp_neg _

variable {H A Ar ι : Type} {St : ι → Type} {N : OpenHier H A Ar ι St}

/-! ### One step in each kind of situation -/

/-- One step of the recursion for the numbers of goals at a hand-over.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `p`, `h`, `f`: the policy, the human, and the numbers after the step
* `s`, `μ`, `hμ`: a situation where a hand-over is due, and its law (the first two implicit)

The result is an equation. -/
theorem step_hand (p : Sit ι St → Ar → ℝ) (h : H) (f : Sit ι St → ℝ) {s : Sit ι St}
    {μ : Meas ℝ (Sit ι St)} (hμ : N.base.hand s = some μ) :
    N.countGiven h s + N.countPart p h f s = Meas.expect μ f := by
  unfold countGiven countPart
  rw [hμ]
  exact zero_add _

/-- One step of the recursion for the numbers of goals at the edge.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `p`, `h`, `f`: the policy, the human, and the numbers after the step
* `s`, `hs`, `he`: a settled situation at the edge (the first implicit)

The result is an equation. -/
theorem step_edge (p : Sit ι St → Ar → ℝ) (h : H) (f : Sit ι St → ℝ) {s : Sit ι St}
    (hs : N.base.hand s = none) (he : N.base.atEdge s = true) :
    N.countGiven h s + N.countPart p h f s = N.edgeV h s := by
  unfold countGiven countPart
  rw [hs]
  simp only [he, ite_true, add_zero]

/-- One step of the recursion for the numbers of goals where the robot chooses.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `p`, `h`, `f`: the policy, the human, and the numbers after the step
* `ix`, `up`, `hm`: a situation where the robot chooses (the first two implicit)

The result is an equation. -/
theorem step_move (p : Sit ι St → Ar → ℝ) (h : H) (f : Sit ι St → ℝ) {ix : Σ i, St i}
    {up : Sit ι St} (hm : N.Moves (ix :: up)) :
    N.countGiven h (ix :: up) + N.countPart p h f (ix :: up) =
      1 + ∑ y ∈ (N.base.model ix.1).ways h ix.2,
        N.wayTerm p h ix up y * f ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) := by
  unfold countGiven countPart
  rw [hm.1]
  simp only [hm.2, Bool.false_eq_true, ite_false]

/-! ### The cuts grow -/

/-- **One step of the recursion for the numbers of goals keeps the order.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`, `hS`: the data, which are sound (the first implicit)
* `p`, `hp`: a policy (the first implicit)
* `h`: the human
* `f`, `g`, `hfg`: numbers after the step, the second at least as great (the first two implicit)
* `s`: the situation

The result is an inequality. -/
theorem countPart_mono (hS : N.Sound) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p) (h : H)
    {f g : Sit ι St → ℝ} (hfg : ∀ s, f s ≤ g s) (s : Sit ι St) :
    N.countPart p h f s ≤ N.countPart p h g s := by
  unfold countPart
  cases hμ : N.base.hand s with
  | some μ => exact Meas.expect_mono (hS.handed s μ hμ).1 fun s' _ => hfg s'
  | none =>
    cases he : N.base.atEdge s with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      match s, hμ, he with
      | [], _, he => exact absurd he (by simp [atEdge])
      | ix :: up, hμ, he =>
        exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hfg _)
          (wayTerm_nonneg hS h y fun a _ => (hp _ ⟨hμ, he⟩).1 a)

/-- **The cuts of the numbers of goals grow** with the number of steps.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`, `hS`: the data, which are sound (the first implicit)
* `p`, `hp`: a policy (the first implicit)
* `h`, `s`: the human and the situation

The result is a proposition. -/
theorem countWithin_mono (hS : N.Sound) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p) (h : H)
    (s : Sit ι St) : Monotone fun n => N.countWithin p h n s := by
  have key : ∀ n s, N.countWithin p h n s ≤ N.countWithin p h (n + 1) s := by
    intro n
    induction n with
    | zero => exact fun s => one_le_countWithin hS hp h 1 s
    | succ n ih => exact fun s => add_le_add_right (countPart_mono hS hp h ih s) _
  exact monotone_nat_of_le_succ fun n => key n s

/-- **The cuts of a number of goals converge if they are bounded.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`, `hS`: the data, which are sound (the first implicit)
* `p`, `hp`: a policy (the first implicit)
* `h`, `s`: the human and the situation (the second implicit)
* `b`, `hb`: a bound of the cuts in this situation (the first implicit)

The result is a limit. -/
theorem countForever_tendsto (hS : N.Sound) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p) (h : H)
    {s : Sit ι St} {b : ℝ} (hb : ∀ n, N.countWithin p h n s ≤ b) :
    Tendsto (fun n => N.countWithin p h n s) atTop (𝓝 (N.countForever p h s)) :=
  tendsto_nhds_limUnder ⟨_, tendsto_atTop_ciSup (countWithin_mono hS hp h s)
    ⟨b, by rintro _ ⟨n, rfl⟩; exact hb n⟩⟩

/-- **The limits of the cuts solve the note's recursion** for the numbers of goals.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`, `hS`: the data, which are sound (the first implicit)
* `p`, `hp`: a policy (the first implicit)
* `h`, `s`: the human and the situation
* `hb`: the cuts are bounded in each situation

The result is an equation. -/
theorem countForever_eq (hS : N.Sound) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p) (h : H)
    (hb : ∀ s, ∃ b, ∀ n, N.countWithin p h n s ≤ b) (s : Sit ι St) :
    N.countForever p h s = N.countGiven h s + N.countPart p h (N.countForever p h) s := by
  have ht : ∀ s, Tendsto (fun n => N.countWithin p h n s) atTop (𝓝 (N.countForever p h s)) :=
    fun s => countForever_tendsto hS hp h (hb s).choose_spec
  have h2 : Continuous fun f : Sit ι St → ℝ => N.countGiven h s + N.countPart p h f s :=
    continuous_const.add (countPart_continuous (q := fun _ => p) hS (fun _ _ => continuous_const)
      h (fun s => continuous_apply s) s)
  exact tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 (ht s))
    ((h2.tendsto _).comp (tendsto_pi_nhds.2 ht))

/-! ### Slow growth -/

/-- **The numbers of goals grow slowly.** Each situation has a distance. A hand-over does not raise
it, and a move raises it by at most 1. At the distance `k` the numbers of goals are at most `C k`,
whatever the robot does, and the sum of all `1 / C k` is infinite.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data
* `far`: the distance of each situation
* `C`: the bound at each distance

The result is a proposition. -/
structure GrowsSlowly (N : OpenHier H A Ar ι St) (far : Sit ι St → ℕ) (C : ℕ → ℝ) : Prop where
  /-- the bounds are at least 1 -/
  one_le : ∀ k, 1 ≤ C k
  /-- the bounds do not fall with the distance -/
  mono : Monotone C
  /-- the sum of all `1 / C k` is infinite -/
  sum : ¬Summable fun k => 1 / C k
  /-- a hand-over does not raise the distance -/
  hand : ∀ s μ, N.base.hand s = some μ → ∀ s' ∈ μ.support, far s' ≤ far s
  /-- a move raises the distance by at most 1 -/
  way : ∀ (ix : Σ i, St i) (up : Sit ι St), N.Moves (ix :: up) → ∀ h,
    ∀ y ∈ (N.base.model ix.1).ways h ix.2,
      far ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) ≤ far (ix :: up) + 1
  /-- the bounds hold for every policy and every number of steps -/
  le : ∀ p, N.Laws p → ∀ h n s, N.countWithin p h n s ≤ C (far s)

/-- **If the numbers of goals grow slowly, their cuts converge uniformly in the policy.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`, `far`, `C`, `hG`: data whose numbers of goals grow slowly (the first three implicit)
* `hH`, `hS`: hand-overs lower the rank, and the data are sound
* `h`, `s`: the human and the situation

The result is uniform convergence. -/
theorem GrowsSlowly.count_settles {far : Sit ι St → ℕ} {C : ℕ → ℝ} (hG : N.GrowsSlowly far C)
    (hH : N.base.HandLaw) (hS : N.Sound) (h : H) (s : Sit ι St) :
    TendstoUniformlyOn (fun n p => N.countWithin p h n s) (fun p => N.countForever p h s) atTop
      {p | N.Laws p} := by
  have ht : ∀ {p}, N.Laws p → ∀ s,
      Tendsto (fun n => N.countWithin p h n s) atTop (𝓝 (N.countForever p h s)) :=
    fun hp s => countForever_tendsto hS hp h fun n => hG.le _ hp h n s
  have hV : ∀ {p}, N.Laws p → ∀ s, 1 ≤ N.countForever p h s := fun hp s =>
    ge_of_tendsto' (ht hp s) fun n => one_le_countWithin hS hp h n s
  have hC : ∀ {p}, N.Laws p → ∀ s, N.countForever p h s ≤ C (far s) := fun hp s =>
    le_of_tendsto' (ht hp s) fun n => hG.le _ hp h n s
  have he : ∀ {p}, N.Laws p → ∀ s,
      N.countForever p h s = N.countGiven h s + N.countPart p h (N.countForever p h) s :=
    fun hp => countForever_eq hS hp h fun s => ⟨_, fun n => hG.le _ hp h n s⟩
  -- the share that can come from goals that need `k` further moves
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℕ → ℝ,
      ∀ k m, P k m = ∏ i ∈ Finset.range k, (1 - 1 / C (m + i)) := ⟨_, fun _ _ => rfl⟩
  have hc : ∀ m, 0 ≤ 1 - 1 / C m := fun m =>
    sub_nonneg.2 ((div_le_one (zero_lt_one.trans_le (hG.one_le m))).2 (hG.one_le m))
  have hP0 : ∀ k m, 0 ≤ P k m := fun k m => by
    rw [hP]
    exact Finset.prod_nonneg fun i _ => hc _
  have hPm : ∀ k {m m'}, m ≤ m' → P k m ≤ P k m' := fun k m m' hm => by
    rw [hP, hP]
    exact Finset.prod_le_prod₀ (fun i _ => hc _) fun i _ => sub_le_sub_left
      (one_div_le_one_div_of_le (zero_lt_one.trans_le (hG.one_le _))
        (hG.mono (Nat.add_le_add_right hm i))) _
  have hPs : ∀ k m, P (k + 1) m = P k (m + 1) * (1 - 1 / C m) := fun k m => by
    rw [hP, hP, Finset.prod_range_succ']
    refine congrArg₂ _ (Finset.prod_congr rfl fun i _ => ?_) rfl
    rw [show m + (i + 1) = m + 1 + i by omega]
  -- a common number of steps for finitely many situations
  have common : ∀ (D : Finset (Sit ι St)) (g : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ),
      (∀ s' ∈ D, ∃ n₀, ∀ n ≥ n₀, ∀ p, N.Laws p →
        N.countForever p h s' - N.countWithin p h n s' ≤ g p s') →
      ∃ n₀, ∀ n ≥ n₀, ∀ p, N.Laws p → ∀ s' ∈ D,
        N.countForever p h s' - N.countWithin p h n s' ≤ g p s' := by
    intro D g hD
    choose! n₀ hn₀ using hD
    exact ⟨D.sup n₀, fun n hn p hp s' hs' => hn₀ s' hs' n ((Finset.le_sup hs').trans hn) p hp⟩
  have key : ∀ (k : ℕ) (s : Sit ι St), ∃ n₀, ∀ n ≥ n₀, ∀ p, N.Laws p →
      N.countForever p h s - N.countWithin p h n s ≤ P k (far s) * N.countForever p h s := by
    intro k
    induction k with
    | zero =>
      refine fun s => ⟨0, fun n _ p hp => ?_⟩
      rw [hP, Finset.range_zero, Finset.prod_empty, one_mul]
      linarith [one_le_countWithin hS hp h n s]
    | succ k ih =>
      have inner : ∀ (j : ℕ) (s : Sit ι St), N.base.rank s = j → ∃ n₀, ∀ n ≥ n₀, ∀ p, N.Laws p →
          N.countForever p h s - N.countWithin p h n s ≤
            P (k + 1) (far s) * N.countForever p h s := by
        intro j
        induction j using Nat.strong_induction_on with
        | _ j ihj =>
          intro s hj
          cases hμ : N.base.hand s with
          | some μ =>
            obtain ⟨n₀, hn₀⟩ := common μ.support _ fun s' hs' =>
              ihj _ (hj ▸ hH s μ hμ s' hs') s' rfl
            refine ⟨n₀ + 1, fun n hn p hp => ?_⟩
            obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le hn)
            have e1 := (he hp s).trans (step_hand p h _ hμ)
            have e2 : N.countWithin p h (n + 1) s = Meas.expect μ (N.countWithin p h n) :=
              step_hand p h _ hμ
            have h1 := Meas.expect_mono (hS.handed s μ hμ).1
              (f := fun s' => N.countForever p h s')
              (g := fun s' => N.countWithin p h n s' + P (k + 1) (far s) * N.countForever p h s')
              fun s' hs' => by
                have h2 := hn₀ n (Nat.le_of_succ_le_succ hn) p hp s' hs'
                have h3 := mul_le_mul_of_nonneg_right (hPm (k + 1) (hG.hand s μ hμ s' hs'))
                  (zero_le_one.trans (hV hp s'))
                linarith
            rw [expect_add', expect_mul', ← e1, ← e2] at h1
            linarith
          | none =>
            cases hs : N.base.atEdge s with
            | true =>
              refine ⟨1, fun n hn p hp => ?_⟩
              obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
              rw [show N.countWithin p h (n + 1) s = N.edgeV h s from step_edge p h _ hμ hs,
                ← step_edge p h (N.countForever p h) hμ hs, ← he hp s, sub_self]
              exact mul_nonneg (hP0 _ _) (zero_le_one.trans (hV hp s))
            | false =>
              match s, hμ, hs with
              | [], _, hs => exact absurd hs (by simp [atEdge])
              | ix :: up, hμ, hs =>
                classical
                have hm : N.Moves (ix :: up) := ⟨hμ, hs⟩
                obtain ⟨n₀, hn₀⟩ := common (((N.base.model ix.1).ways h ix.2).image fun y =>
                  (⟨ix.1, y.2⟩ : Σ i, St i) :: up) _ fun s' _ => ih s'
                refine ⟨n₀ + 1, fun n hn p hp => ?_⟩
                obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le hn)
                have e1 := (he hp (ix :: up)).trans (step_move p h _ hm)
                have e2 : N.countWithin p h (n + 1) (ix :: up) = _ := step_move p h _ hm
                have h1 : ∑ y ∈ (N.base.model ix.1).ways h ix.2, N.wayTerm p h ix up y *
                      N.countForever p h ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) ≤
                    ∑ y ∈ (N.base.model ix.1).ways h ix.2, N.wayTerm p h ix up y *
                      N.countWithin p h n ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) +
                    P k (far (ix :: up) + 1) * ∑ y ∈ (N.base.model ix.1).ways h ix.2,
                      N.wayTerm p h ix up y *
                        N.countForever p h ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) := by
                  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                  refine Finset.sum_le_sum fun y hy => ?_
                  have h2 := hn₀ n (Nat.le_of_succ_le_succ hn) p hp _
                    (Finset.mem_image_of_mem _ hy)
                  have h3 := mul_le_mul_of_nonneg_right (hPm k (hG.way ix up hm h y hy))
                    (zero_le_one.trans (hV hp ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)))
                  have h4 := mul_le_mul_of_nonneg_left (h2.trans h3)
                    (wayTerm_nonneg hS (p := p) (up := up) h y fun a _ => (hp _ hm).1 a)
                  linarith
                have h5 : N.countForever p h (ix :: up) - 1 ≤
                    (1 - 1 / C (far (ix :: up))) * N.countForever p h (ix :: up) := by
                  have h6 := (div_le_one (zero_lt_one.trans_le (hG.one_le _))).2
                    (hC hp (ix :: up))
                  rw [sub_mul, one_mul, one_div, inv_mul_eq_div]
                  linarith
                have h7 := mul_le_mul_of_nonneg_left h5 (hP0 k (far (ix :: up) + 1))
                rw [hPs, mul_assoc]
                rw [e2]
                have e3 : ∑ y ∈ (N.base.model ix.1).ways h ix.2, N.wayTerm p h ix up y *
                    N.countForever p h ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) =
                    N.countForever p h (ix :: up) - 1 := by linarith
                rw [e3] at h1
                linarith
      exact fun s => inner _ s rfl
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  have h1 : Tendsto (fun k => P k (far s) * C (far s)) atTop (𝓝 0) := by
    have h2 := (prod_shares_zero (a := fun i => 1 / C (far s + i))
      (fun i => one_div_nonneg.2 (zero_le_one.trans (hG.one_le _)))
      (fun i => (div_le_one (zero_lt_one.trans_le (hG.one_le _))).2 (hG.one_le _)) fun h3 =>
        hG.sum ((summable_nat_add_iff (far s)).1 (h3.congr fun i => by rw [add_comm]))).mul_const
      (C (far s))
    rw [zero_mul] at h2
    exact h2.congr fun k => by rw [hP]
  obtain ⟨k, hk⟩ := (h1.eventually_lt_const hε).exists
  obtain ⟨n₀, hn₀⟩ := key k s
  filter_upwards [eventually_ge_atTop n₀] with n hn p hp
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2
    ((countWithin_mono hS hp h s).ge_of_tendsto (ht hp s) n))]
  exact ((hn₀ n hn p hp).trans (mul_le_mul_of_nonneg_left (hC hp s) (hP0 _ _))).trans_lt hk

/-- **If the cuts of the numbers of goals converge uniformly and each move takes time, some policy
is consistent with the note's rule in all situations**, however many there are. The numbers that
belong to it are the limits of the cuts.

* `[Fintype H]`, `[Finite Ar]`: finitely many humans, and finitely many actions of the robot
* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `hc`: the cuts of the numbers of goals converge uniformly in the policy
* `q`, `B`, `hT`: each move takes time, and the values at the edge are bounded (the first two
  implicit)
* `hH`, `hS`: hand-overs lower the rank, and the data are sound
* `hx`, `he`: `ξ` and `η` are positive
* `hm`: the robot has some action wherever it chooses

The result is a policy with its numbers. -/
theorem steady_of_counts [Fintype H] [Finite Ar]
    (hc : ∀ h s, TendstoUniformlyOn (fun n p => N.countWithin p h n s)
      (fun p => N.countForever p h s) atTop {p | N.Laws p})
    {q B : ℝ} (hT : N.TimeShrinks q B) (hH : N.base.HandLaw) (hS : N.Sound) (hx : 0 < N.par.ξ)
    (he : 0 < N.par.η) (hm : ∀ s, N.Moves s → (N.base.menuAt s).Nonempty) :
    ∃ p, N.Laws p ∧ ∀ F, N.Steady F p (N.countForever p) (N.lowForever p) := by
  refine steady_everywhere hH hS (fun F ix up _ hs a ha => Or.inl ?_) hm
    ⟨hc, hT.low_settles hH hS hx he fun p hp k s =>
      ge_of_tendsto' ((hc k s).tendsto_at hp) fun n => one_le_countWithin hS hp k n s⟩
  by_contra hne
  push Not at hne
  have hq := hS.move ix.1 ix.2 hs.2 a ha
  have h1 : Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) (fun _ => (1 : ℝ)) ≤
      Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun m => expFactor N.par.ωr m.1 :=
    Meas.expect_mono hq.1 fun m hm' => by
      rw [expFactor, Real.one_le_exp_iff]
      exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hS.rate.le (hne m hm'))
  rw [SafeAgents.expect_const, hq.2, one_mul] at h1
  exact absurd (h1.trans (hT.time ix up hs a ha)) (not_le.2 hT.lt_one)

/-- **Where the numbers of goals grow slowly and each move takes time, some policy is consistent
with the note's rule in all situations**, however many there are.

* `[Fintype H]`, `[Finite Ar]`: finitely many humans, and finitely many actions of the robot
* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`, `far`, `C`, `hG`: data whose numbers of goals grow slowly (the first three implicit)
* `q`, `B`, `hT`: each move takes time, and the values at the edge are bounded (the first two
  implicit)
* `hH`, `hS`: hand-overs lower the rank, and the data are sound
* `hx`, `he`: `ξ` and `η` are positive
* `hm`: the robot has some action wherever it chooses

The result is a policy with its numbers. -/
theorem steady_slow [Fintype H] [Finite Ar] {far : Sit ι St → ℕ} {C : ℕ → ℝ}
    (hG : N.GrowsSlowly far C) {q B : ℝ} (hT : N.TimeShrinks q B) (hH : N.base.HandLaw)
    (hS : N.Sound) (hx : 0 < N.par.ξ) (he : 0 < N.par.η)
    (hm : ∀ s, N.Moves s → (N.base.menuAt s).Nonempty) :
    ∃ p, N.Laws p ∧ ∀ F, N.Steady F p (N.countForever p) (N.lowForever p) :=
  steady_of_counts (hG.count_settles hH hS) hT hH hS hx he hm

/-- **Where the numbers of goals are bounded and each move takes time, some policy is consistent
with the note's rule in all situations**, however many there are.

* `[Fintype H]`, `[Finite Ar]`: finitely many humans, and finitely many actions of the robot
* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `C`, `hC`: a bound of the numbers of goals for every policy and every number of steps (the first
  implicit)
* `q`, `B`, `hT`: each move takes time, and the values at the edge are bounded (the first two
  implicit)
* `hH`, `hS`: hand-overs lower the rank, and the data are sound
* `hx`, `he`: `ξ` and `η` are positive
* `hm`: the robot has some action wherever it chooses

The result is a policy with its numbers. -/
theorem steady_bounded [Fintype H] [Finite Ar] {C : ℝ}
    (hC : ∀ p, N.Laws p → ∀ h n s, N.countWithin p h n s ≤ C) {q B : ℝ} (hT : N.TimeShrinks q B)
    (hH : N.base.HandLaw) (hS : N.Sound) (hx : 0 < N.par.ξ) (he : 0 < N.par.η)
    (hm : ∀ s, N.Moves s → (N.base.menuAt s).Nonempty) :
    ∃ p, N.Laws p ∧ ∀ F, N.Steady F p (N.countForever p) (N.lowForever p) :=
  steady_slow (far := fun _ => 0) (C := fun _ => max C 1)
    { one_le := fun _ => le_max_right _ _
      mono := monotone_const
      sum := fun h => by
        have h1 := (summable_const_iff (β := ℕ) (1 / max C 1)).1 h
        exact absurd h1 (one_div_pos.2 (zero_lt_one.trans_le (le_max_right _ _))).ne'
      hand := fun _ _ _ _ _ => le_rfl
      way := fun _ _ _ _ _ _ => Nat.zero_le _
      le := fun p hp h n s => (hC p hp h n s).trans (le_max_left _ _) } hT hH hS hx he hm

end OpenHier

end SafeAgents

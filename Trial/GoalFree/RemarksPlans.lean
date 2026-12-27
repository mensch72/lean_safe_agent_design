import Trial.GoalFree.VersionsEndStateExamples
import Trial.GoalFree.HitOrMiss
import Trial.GoalFree.OnlyPossibleIff
import Trial.AxiomPool.OptionsLemmas

/-!
# Small examples about plans, coins and states

* `coin_counts`: two ways to count in how many ways a person can go on. Where chance decides what
  comes next, one count takes the mean and gives 3.5, and the other one takes the geometric mean and
  gives 3.
* **`bitsCount_soft`**: the logarithm of the second count obeys the soft recursion of the maximum
  causal entropy: each act has a reward, and what comes later is added as a mean.
* `twoCoins_count`: to be carried to one place for sure counts more than a choice between two coins,
  for `ζ = 2`: 2 against 1.61.
* **`states_too_few`**: if each goal is a single state, the power of the note can be below the
  capacity of `n` rounds: with two sure acts and two states in each round there are only `2 n + 1`
  states.
* **`waits_only_for_goals`**: the same can happen if only the chance to reach a goal is discounted,
  and the information about the next state is not.
* `hitOrMiss_rounded`: the numbers of the example with 1024 plans in bits.
* **`least_threeWays`**, **`most_threeWays`**, `threeWays_numbers`: the least and the greatest power
  that the axioms allow in the example with three acts and three outcomes.
-/

namespace SafeAgents.GoalFree

open Finset Pool

/-- **One act is open, and then a fair coin decides** whether nothing more can be done or three more
acts are open. All volumes are 1, and nothing takes time.

The result is a play. -/
noncomputable def coinThenThree : Tree :=
  .round Bool (Menu.single fun _ => 1 / 2) (fun _ => 1) (fun _ => 0) fun b =>
    if b then .stop else .round (Fin 3) (pickOne (Fin 3)) (fun _ => 1) (fun _ => 0) fun _ => .stop

/-- **The mean of the counts, or their geometric mean**, where chance decides what comes next, for
`ζ = 1` and `r = 0`.

The result: the count of the note is `1 + ½ (1 + 4) = 3.5`, and the count of the regularised version
of Klyubin's empowerment is `1 + √(1 · 4) = 3`. -/
theorem coin_counts : coinThenThree.count 1 0 = 3.5 ∧ bitsCount 1 0 coinThenThree = 3 := by
  have e : expFactor 0 0 = 1 := by simp [expFactor]
  have r3 := (pickOne_ok (Fin 3)).2
  constructor
  · have h : (Tree.round (Fin 3) (pickOne (Fin 3)) (fun _ => 1) (fun _ => 0)
        fun _ => .stop).count 1 0 = 4 := by
      simp [Tree.count, e, r3]
      norm_num
    rw [coinThenThree, Tree.count, Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false, h, reach_single, e]
    norm_num [Tree.count]
  · have g : ∀ p, wayGain 1 0 p 1 0 = 1 := fun p => by simp [wayGain, e]
    have h : bitsCount 1 0 (Tree.round (Fin 3) (pickOne (Fin 3)) (fun _ => 1) (fun _ => 0)
        fun _ => .stop) = 4 := by
      have c : ∑ _i : Fin 3, (1 : ℝ) = 3 := by simp
      simp only [bitsCount, g, one_mul, Real.logb_one, mul_zero, sum_const_zero, Real.rpow_zero]
      exact (congrArg (1 + ·) c).trans (by norm_num)
    have h2 : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, Real.logb_rpow two_pos (by norm_num)]
    have h3 : bitsCount 1 0 coinThenThree = 1 + ∑ _i : Unit, (2 : ℝ) ^ (∑ y : Bool, (1 / 2 : ℝ)
        * Real.logb 2 (wayGain 1 0 (1 / 2) 1 0 * bitsCount 1 0 (if y then .stop else
          .round (Fin 3) (pickOne (Fin 3)) (fun _ => 1) (fun _ => 0) fun _ => .stop))) := rfl
    rw [h3, Fintype.sum_unique, Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false, h, g, one_mul, h2]
    rw [bitsCount, Real.logb_one]
    norm_num

/-- **The soft recursion.** The logarithm of `bitsCount` is that of 1, for "stop here", plus a sum
over the acts of 2 to the power "reward of the act plus mean of what comes later". The reward is the
mean logarithm of the factors of the waypoints.

* `ζ`, `r`: the two numbers of the metric
* `Y`: the waypoints of the first move (implicit)
* `[Fintype Y]`: there are finitely many
* `M`, `hM`: the acts and their laws, all of them probabilities that are not negative (`M` implicit)
* `w`, `hw`: the volume of each waypoint, positive (`w` implicit)
* `d`: the time until each waypoint
* `next`: what comes after each waypoint

The result is the equation. -/
theorem bitsCount_soft (ζ r : ℝ) {Y : Type} [Fintype Y] {M : Menu Y} (hM : ∀ i y, 0 ≤ M.law i y)
    {w : Y → ℝ} (hw : ∀ y, 0 < w y) (d : Y → ℝ) (next : Y → Tree) :
    Real.logb 2 (bitsCount ζ r (.round Y M w d next)) = Real.logb 2 (1 + ∑ i, (2 : ℝ) ^
      ((∑ y, M.law i y * Real.logb 2 (wayGain ζ r (M.law i y) (w y) (d y))) +
        ∑ y, M.law i y * Real.logb 2 (bitsCount ζ r (next y)))) := by
  rw [bitsCount]
  congr 2
  refine sum_congr rfl fun i _ => congrArg _ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rcases (hM i y).eq_or_lt with h | h
  · simp [← h]
  · rw [Real.logb_mul (wayGain_pos ζ r h (hw y) (d y)).ne' (bitsCount_pos ζ r (next y)).ne',
      mul_add]

/-- **A choice between two coins**: a fair one, and one with the chances 0.6 and 0.4.

The result is a menu with two options, over the two sides. -/
noncomputable def twoCoins : Menu Bool where
  Opt := Bool
  law c y := if c then 1 / 2 else if y then 3 / 5 else 2 / 5

/-- **The metric does not measure choice alone**, for `ζ = 2` and volumes 1.

The result: a person who can choose between the two coins has the count `1 + 0.6² + 0.5² = 1.61`,
and one who is carried to one place for sure has the count 2. -/
theorem twoCoins_count :
    (Tree.round Bool twoCoins (fun _ => 1) (fun _ => 0) fun _ => .stop).count 2 0 = 1.61 ∧
      (Tree.round Bool (Menu.single fun y => if y then 1 else 0) (fun _ => 1) (fun _ => 0)
        fun _ => .stop).count 2 0 = 2 := by
  have e : expFactor 0 0 = 1 := by simp [expFactor]
  have r1 : twoCoins.reach true = 3 / 5 := by
    refine le_antisymm (Menu.reach_le fun i => ?_) (Menu.le_reach twoCoins true false)
    cases i
    · exact le_rfl
    · show (1 / 2 : ℝ) ≤ 3 / 5
      norm_num
  have r2 : twoCoins.reach false = 1 / 2 := by
    refine le_antisymm (Menu.reach_le fun i => ?_) (Menu.le_reach twoCoins false true)
    cases i
    · show (2 / 5 : ℝ) ≤ 1 / 2
      norm_num
    · exact le_rfl
  constructor
  · rw [Tree.count, Fintype.sum_bool, r1, r2]
    norm_num [Tree.count, e]
  · rw [Tree.count, Fintype.sum_bool, reach_single, reach_single]
    norm_num [Tree.count, e]

/-- The greatest chance to be in a given state after some rounds.

* `W`: the states (implicit)
* `[Fintype W]`, `[DecidableEq W]`: there are finitely many states, and equality of states can be
  decided
* `A`: the acts (implicit)
* `[Fintype A]`, `[Nonempty A]`: there are finitely many acts, and at least one
* `K`: the chance of each next state, for each state and act
* the next argument: the number of rounds
* the next argument: the present state
* the last argument: the state that is the goal

The result is a number. -/
noncomputable def best {W A : Type} [Fintype W] [DecidableEq W] [Fintype A] [Nonempty A]
    (K : W → A → W → ℝ) : ℕ → W → W → ℝ
  | 0, w, s => if w = s then 1 else 0
  | k + 1, w, s => univ.sup' univ_nonempty fun a => ∑ w', K w a w' * best K k w' s

/-- **The count of a person whose goals are the single states**, one for each state and each number
of rounds from now, each with the volume 1, for `ζ = 1`.

* `W`: the states (implicit)
* `[Fintype W]`, `[DecidableEq W]`: there are finitely many states, and equality of states can be
  decided
* `A`: the acts (implicit)
* `[Fintype A]`, `[Nonempty A]`: there are finitely many acts, and at least one
* `γ`: the discount factor for each round
* `K`: the chance of each next state, for each state and act
* `n`: the number of rounds
* `w`: the present state

The result is the sum of the discounted chances. -/
noncomputable def stateCount {W A : Type} [Fintype W] [DecidableEq W] [Fintype A] [Nonempty A]
    (γ : ℝ) (K : W → A → W → ℝ) (n : ℕ) (w : W) : ℝ :=
  ∑ k ∈ range (n + 1), γ ^ k * ∑ s, best K k w s

/-- If the next state tells which of two acts was taken, each state can be reached for sure.

* `k`: one less than the number of rounds
* `w`: the present state
* `s`: the goal

The result is the equation. -/
theorem best_echo : ∀ (k : ℕ) (w s : Bool), best echo (k + 1) w s = 1
  | 0, w, s => by
    refine le_antisymm (sup'_le _ _ fun a _ => ?_) (le_trans ?_ (le_sup' _ (mem_univ s)))
    · rw [Fintype.sum_bool]
      cases a <;> cases s <;> simp [echo, best]
    · rw [Fintype.sum_bool]
      cases s <;> simp [echo, best]
  | k + 1, w, s => by
    have h : ∀ a : Bool, ∑ w', echo w a w' * best echo (k + 1) w' s = 1 := fun a => by
      rw [Fintype.sum_bool, best_echo k true s, best_echo k false s]
      cases a <;> simp [echo]
    refine le_antisymm (sup'_le _ _ fun a _ => (h a).le) (le_trans (h true).ge ?_)
    exact le_sup' (fun a => ∑ w', echo w a w' * best echo (k + 1) w' s) (mem_univ true)

/-- The count of single states without a discount, if the next state tells the act.

* `n`: the number of rounds
* `w`: the present state

The result: there are `2 n + 1` goals, and each one is reached for sure. -/
theorem stateCount_echo (n : ℕ) (w : Bool) : stateCount 1 echo n w = 2 * n + 1 := by
  rw [stateCount, sum_range_succ']
  have h0 : ∑ s, best echo 0 w s = 1 := by
    rw [Fintype.sum_bool]
    cases w <;> simp [best]
  have h1 : ∀ k, ∑ s, best echo (k + 1) w s = 2 := fun k => by
    rw [Fintype.sum_bool, best_echo, best_echo]
    norm_num
  simp only [h0, h1, one_pow, one_mul, sum_const, card_range, nsmul_eq_mul]
  ring

/-- **With single states as goals the power can be below the capacity.** In each of `n` rounds one
of two sure acts is taken, and the next state tells which one.

* `n`, `hn`: the number of rounds, at least 3 (`n` implicit)
* `w`: the present state

The result: the capacity of all rounds together is `n` bits, and the power for the `2 n + 1` single
states is less, `log₂ (2 n + 1)`. -/
theorem states_too_few {n : ℕ} (hn : 3 ≤ n) (w : Bool) :
    roundsCapacity 1 0 1 (worldPlay echo n w).tree = n ∧
      Real.logb 2 (stateCount 1 echo n w) < roundsCapacity 1 0 1 (worldPlay echo n w).tree := by
  have h1 : roundsCapacity 1 0 1 (worldPlay echo n w).tree = n := by
    rw [roundsCapacity_one 1 0 (ok_worldPlay echo_law n w), regKlyubin_one, klyubin_echo]
  refine ⟨h1, ?_⟩
  rw [h1, stateCount_echo, Real.logb_lt_iff_lt_rpow one_lt_two (by positivity), Real.rpow_natCast]
  have h2 : ∀ m : ℕ, 2 * (m + 3) + 1 < 2 ^ (m + 3) := fun m => by
    induction m with
    | zero => norm_num
    | succ m ih => rw [show m + 1 + 3 = (m + 3) + 1 by ring, pow_succ]; omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h3 := h2 m
  rw [add_comm m 3] at h3
  exact_mod_cast h3

/-- **If only the goals are discounted, the power can be below the capacity**, after one round with
two sure acts.

* `γ`, `h0`: the discount factor for the goals, not negative (`γ` implicit)
* `w`: the present state

The result: the capacity is one bit, and the power for the single states is below one bit exactly
for `γ < 1/2`. -/
theorem waits_only_for_goals {γ : ℝ} (h0 : 0 ≤ γ) (w : Bool) :
    roundsCapacity 1 0 1 (worldPlay echo 1 w).tree = 1 ∧
      (Real.logb 2 (stateCount γ echo 1 w) < 1 ↔ γ < 1 / 2) := by
  constructor
  · rw [roundsCapacity_one 1 0 (ok_worldPlay echo_law 1 w), regKlyubin_one, klyubin_echo,
      Nat.cast_one]
  · have h2 : stateCount γ echo 1 w = 1 + 2 * γ := by
      rw [stateCount, sum_range_succ, sum_range_one, Fintype.sum_bool, Fintype.sum_bool,
        best_echo, best_echo]
      cases w <;> simp [best] <;> ring
    rw [h2, Real.logb_lt_iff_lt_rpow one_lt_two (by positivity), Real.rpow_one]
    constructor <;> intro h <;> linarith

/-- **The numbers of the example with 1024 plans** that hit with the chance `1/8`, for the metrics
between Klyubin's empowerment and the individual power of the note.

The result: for the orders `1/4`, `1/2` and `3/4` they are 2.65, 4.57 and 6.07 bits, up to 0.01. -/
theorem hitOrMiss_rounded : |betweenPower (1 / 4) 1 0 (hitOrMiss (1 / 8) 10) - 2.65| ≤ 0.01 ∧
    |betweenPower (1 / 2) 1 0 (hitOrMiss (1 / 8) 10) - 4.57| ≤ 0.01 ∧
    |betweenPower (3 / 4) 1 0 (hitOrMiss (1 / 8) 10) - 6.07| ≤ 0.01 := by
  have hb := hitOrMiss_numbers.2.2
  have low : ∀ {a x : ℝ}, 0 ≤ x → a ^ 4 ≤ x ^ 4 → a ≤ x := fun h h' =>
    le_of_pow_le_pow_left₀ four_ne_zero h h'
  refine ⟨?_, ?_, ?_⟩
  · rw [hb _ (by norm_num) (by norm_num)]
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1024 ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
    have h0 : 0 ≤ x := hx ▸ Real.rpow_nonneg (by norm_num) _
    have h4 : x ^ 4 = 1024 := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h1 : 5.65 ≤ x := low h0 (by rw [h4]; norm_num)
    have h2 : x ≤ 5.66 := low (by norm_num) (by rw [h4]; norm_num)
    rw [← hx]
    have b1 := (Remarks.logb_within (x := 1 / 8 * x + 7 / 8) (a := 1.58125) (b := 1.5825) (n := 50)
      (p := 33) (q := 34) (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)
      (by norm_num)).1
    have b2 := (Remarks.logb_within (x := 1 / 8 * x + 7 / 8) (a := 1.58125) (b := 1.5825) (n := 170)
      (p := 112) (q := 113) (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)
      (by norm_num)).2
    norm_num at b1 b2 ⊢
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [hb _ (by norm_num) (by norm_num)]
    have h1 : (1024 : ℝ) ^ (1 / 2 : ℝ) = 32 := by
      rw [show (1024 : ℝ) = 32 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h1]
    have b1 := (Remarks.logb_between (x := 4.875) (n := 25) (p := 57) (q := 58) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).1
    have b2 := (Remarks.logb_between (x := 4.875) (n := 100) (p := 228) (q := 229) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).2
    norm_num at b1 b2 ⊢
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [hb _ (by norm_num) (by norm_num)]
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1024 ^ (3 / 4 : ℝ) := ⟨_, rfl⟩
    have h0 : 0 ≤ x := hx ▸ Real.rpow_nonneg (by norm_num) _
    have h4 : x ^ 4 = 1024 ^ 3 := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h1 : 181 ≤ x := low h0 (by rw [h4]; norm_num)
    have h2 : x ≤ 181.1 := low (by norm_num) (by rw [h4]; norm_num)
    rw [← hx]
    have b1 := (Remarks.logb_within (x := 1 / 8 * x + 7 / 8) (a := 23.5) (b := 23.5125) (n := 20)
      (p := 91) (q := 92) (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)
      (by norm_num)).1
    have b2 := (Remarks.logb_within (x := 1 / 8 * x + 7 / 8) (a := 23.5) (b := 23.5125) (n := 25)
      (p := 113) (q := 114) (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)
      (by norm_num)).2
    norm_num at b1 b2 ⊢
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Any two weights of outcomes add up to at least 1, if they block each act in the example with
three acts and three outcomes.

* `b`, `hb`: the weights of the outcomes, with the laws of blocking weights (`b` implicit)
* `y`, `z`, `h`: two different outcomes (the first two implicit)

The result is the inequality. -/
theorem pair_threeWays {b : Fin 3 → ℝ} (hb : BlockWeights threeWays b) {y z : Fin 3}
    (h : y ≠ z) : 1 ≤ b y + b z := by
  have my : y ∈ ({y, z} : Finset (Fin 3)) := by simp
  have mz : z ∈ ({y, z} : Finset (Fin 3)) := by simp
  have ne : ∀ x i : Fin 3, x ≠ i → threeWays.menu.law i x ≠ 0 := fun x i e => by
    show (if x = i then (0 : ℝ) else 1 / 2) ≠ 0
    rw [ite_eq_right e]
    norm_num
  have h1 := hb.2 ({y, z} : Finset (Fin 3)) fun (i : Fin 3) => by
    by_cases e : y = i
    · exact ⟨z, mz, ne z i fun e' => h (e.trans e'.symm)⟩
    · exact ⟨y, my, ne y i e⟩
  exact h1.trans (sum_pair h).le

/-- **The least loss of blocking weights in the example with three acts and three outcomes**, which
gives the greatest power that the axioms allow.

* `ρ`, `h0`: the exponent, positive (`ρ` implicit)
* `s`: the rate of time, which plays no part here

The result: the loss is `3 (1/2)^(1+ρ)`. -/
theorem most_threeWays {ρ : ℝ} (h0 : 0 < ρ) (s : ℝ) :
    weightLoss BlockWeights ρ s threeWays = 3 * (1 / 2) ^ (1 + ρ) := by
  refine le_antisymm (block_threeWays ρ s) (blockWeights_rule.le_loss ok_threeWays fun b hb => ?_)
  have b0 : ∀ y : Fin 3, 0 ≤ b y := hb.1
  have h1 := pair_threeWays hb (show (0 : Fin 3) ≠ 1 by decide)
  have h2 := pair_threeWays hb (show (0 : Fin 3) ≠ 2 by decide)
  have h3 := pair_threeWays hb (show (1 : Fin 3) ≠ 2 by decide)
  have e : ∑ y : Fin 3, b y = b (0 : Fin 3) + b (1 : Fin 3) + b (2 : Fin 3) := Fin.sum_univ_three _
  refine le_trans ?_ (weightSum_threeWays ρ s b).ge
  have j := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ (fun _ : Fin 3 => (1 : ℝ) / 3) b
    (fun _ _ => by norm_num) (by simp) (fun y _ => b0 y) (by linarith : 1 ≤ 1 + ρ)
  have j1 : ∑ y : Fin 3, 1 / 3 * b y = 1 / 3 * ∑ y : Fin 3, b y := (Finset.mul_sum _ _ _).symm
  rw [j1, ← Finset.mul_sum] at j
  have k : (1 / 2 : ℝ) ^ (1 + ρ) ≤ (1 / 3 * ∑ y : Fin 3, b y) ^ (1 + ρ) :=
    Real.rpow_le_rpow (by norm_num) (by rw [e]; linarith) (by linarith)
  linarith

/-- **The least loss of weights that come from a lot over the acts, in the same example**, which
gives the least power that the axioms allow.

* `ρ`, `h0`: the exponent, positive (`ρ` implicit)
* `s`: the rate of time, which plays no part here

The result: the loss is `3 (2/3)^(1+ρ)`. -/
theorem least_threeWays {ρ : ℝ} (h0 : 0 < ρ) (s : ℝ) :
    weightLoss PlanWeights ρ s threeWays = 3 * (2 / 3) ^ (1 + ρ) := by
  refine le_antisymm ?_ (plan_threeWays h0 s)
  have h : PlanWeights threeWays fun _ => 2 / 3 := by
    refine ⟨fun _ => 1 / 3, ⟨fun _ => by norm_num, ?_⟩, fun y => le_of_eq ?_⟩
    · show ∑ _i : Fin 3, (1 / 3 : ℝ) = 1
      simp
    · have h : ∀ y : Fin 3, ∑ i : Fin 3, (if (if y = i then (0 : ℝ) else 1 / 2) = 0 then (0 : ℝ)
          else 1 / 3) = 2 / 3 := fun y => by
        fin_cases y <;> norm_num [Fin.sum_univ_three]
      exact h y
  refine (planWeights_rule.loss_le ok_threeWays h).trans
    (le_of_eq ((weightSum_threeWays ρ s _).trans ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- **The two bounds in bits**, for the order `−1`.

* `s`: the rate of time, which plays no part here

The result: the least power is `−log₂ (4/3) = −0.415` bits and the greatest one `log₂ (4/3) = 0.415`
bits, up to 0.0005. -/
theorem threeWays_numbers (s : ℝ) : |leastPossible (-1) s threeWays - -0.415| ≤ 0.0005 ∧
    |mostPossible (-1) s threeWays - 0.415| ≤ 0.0005 := by
  have h1 := (Remarks.logb_between (x := 4 / 3) (n := 200) (p := 83) (q := 84) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).1
  have h2 := (Remarks.logb_between (x := 4 / 3) (n := 65) (p := 26) (q := 27) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2
  have e1 : leastPossible (-1) s threeWays = -Real.logb 2 (4 / 3) := by
    rw [leastPossible, weightPower, neg_neg, least_threeWays one_pos]
    norm_num
  have e2 : mostPossible (-1) s threeWays = Real.logb 2 (4 / 3) := by
    rw [mostPossible, weightPower, neg_neg, most_threeWays one_pos,
      show (3 : ℝ) * (1 / 2) ^ (1 + 1 : ℝ) = (4 / 3)⁻¹ by norm_num, Real.logb_inv]
    norm_num
  rw [e1, e2]
  norm_num at h1 h2 ⊢
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

end SafeAgents.GoalFree

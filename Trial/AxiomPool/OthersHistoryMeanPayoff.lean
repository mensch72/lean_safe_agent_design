import Trial.AxiomPool.OthersEnergyGames

/-!
# Cesàro averages along history-dependent plays

This module treats a play as an arbitrary reward sequence.  In particular, no
memoryless or ultimately periodic assumption is needed for the basic estimates.
The periodic theorem is the positive counterpart to the switching example below.
-/

namespace SafeAgents.Others.HistoryMeanPayoff

open Filter Finset
open scoped BigOperators Topology

/-- Total reward in the first `n` moves of an arbitrary play. -/
noncomputable def rewardSum (r : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, r k

/-- The first-`n` Cesàro average.  The value at zero is immaterial. -/
noncomputable def cesaro (r : ℕ → ℝ) (n : ℕ) : ℝ :=
  rewardSum r n / n

/-- A sequence is periodic with period `p` when shifting by `p` leaves it unchanged. -/
def Periodic (r : ℕ → ℝ) (p : ℕ) : Prop :=
  ∀ k, r (k + p) = r k

@[simp] theorem rewardSum_zero (r : ℕ → ℝ) : rewardSum r 0 = 0 := by
  simp [rewardSum]

theorem rewardSum_succ (r : ℕ → ℝ) (n : ℕ) :
    rewardSum r (n + 1) = rewardSum r n + r n := by
  simp [rewardSum, Finset.sum_range_succ]

theorem rewardSum_add (r : ℕ → ℝ) (n m : ℕ) :
    rewardSum r (n + m) = rewardSum r n + ∑ k ∈ range m, r (n + k) := by
  unfold rewardSum
  rw [Finset.sum_range_add]

theorem rewardSum_nonneg {r : ℕ → ℝ} (hr : ∀ k, 0 ≤ r k) (n : ℕ) :
    0 ≤ rewardSum r n := by
  unfold rewardSum
  exact Finset.sum_nonneg fun k _ => hr k

theorem rewardSum_le_card {r : ℕ → ℝ} {B : ℝ} (hr : ∀ k, r k ≤ B) (n : ℕ) :
    rewardSum r n ≤ (n : ℝ) * B := by
  unfold rewardSum
  calc
    ∑ k ∈ range n, r k ≤ ∑ _k ∈ range n, B :=
      Finset.sum_le_sum fun k _ => hr k
    _ = (n : ℝ) * B := by simp [mul_comm]

theorem cesaro_nonneg {r : ℕ → ℝ} (hr : ∀ k, 0 ≤ r k) (n : ℕ) :
    0 ≤ cesaro r n := by
  cases n with
  | zero => simp [cesaro]
  | succ n =>
      exact div_nonneg (rewardSum_nonneg hr (n + 1)) (by positivity)

theorem cesaro_le {r : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hr : ∀ k, r k ≤ B) (n : ℕ) :
    cesaro r n ≤ B := by
  cases n with
  | zero => simp [cesaro, hB]
  | succ n =>
      rw [cesaro, div_le_iff₀ (by positivity : (0 : ℝ) < (n + 1 : ℕ))]
      simpa [Nat.cast_add, Nat.cast_one, add_mul, mul_add, mul_comm] using
        rewardSum_le_card hr (n + 1)

/-- The finite-orbit period decomposition, expressed for reward sequences. -/
theorem rewardSum_periodic_div {r : ℕ → ℝ} {p : ℕ} (hr : Periodic r p) (n : ℕ) :
    rewardSum r n = ((n / p : ℕ) : ℝ) * (∑ k ∈ range p, r k) +
      ∑ k ∈ range (n % p), r k := by
  exact SafeAgents.Others.EnergyGames.sum_range_periodic_div hr n

theorem abs_rewardSum_le {r : ℕ → ℝ} {B : ℝ} (hr : ∀ k, |r k| ≤ B) (n : ℕ) :
    |rewardSum r n| ≤ (n : ℝ) * B := by
  unfold rewardSum
  calc
    |∑ k ∈ range n, r k| ≤ ∑ k ∈ range n, |r k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ range n, B := Finset.sum_le_sum fun k _ => hr k
    _ = (n : ℝ) * B := by simp [mul_comm]

/-- The incomplete final period contributes nothing to the Cesàro limit. -/
theorem tendsto_periodic_remainder {r : ℕ → ℝ} {p : ℕ} {B : ℝ}
    (hp : 0 < p) (hr : ∀ k, |r k| ≤ B) :
    Tendsto (fun n : ℕ => (∑ k ∈ range (n % p), r k) / (n : ℝ)) atTop (𝓝 0) := by
  have hmod : Tendsto (fun n : ℕ => ((n % p : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_mod_div_atTop_nhds_zero_nat hp
  have hbound : Tendsto (fun n : ℕ => B * (((n % p : ℕ) : ℝ) / (n : ℝ)))
      atTop (𝓝 0) := by
    simpa using hmod.const_mul B
  apply squeeze_zero_norm' _ hbound
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hnpos]
  calc
    |∑ k ∈ range (n % p), r k| / (n : ℝ)
        ≤ ((n % p : ℕ) : ℝ) * B / (n : ℝ) :=
      (div_le_div_iff_of_pos_right hnpos).2 (abs_rewardSum_le hr (n % p))
    _ = B * (((n % p : ℕ) : ℝ) / (n : ℝ)) := by ring

/-- The proportion of steps lying in complete periods tends to one. -/
theorem tendsto_completePeriods_div {p : ℕ} (hp : 0 < p) :
    Tendsto (fun n : ℕ => (((n / p : ℕ) : ℝ) * (p : ℝ)) / (n : ℝ)) atTop (𝓝 1) := by
  have hmod : Tendsto (fun n : ℕ => ((n % p : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_mod_div_atTop_nhds_zero_nat hp
  have hbase : Tendsto (fun n : ℕ => 1 - ((n % p : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hmod
  apply hbase.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hnat := Nat.div_add_mod' n p
  have hcast : ((n / p : ℕ) : ℝ) * (p : ℝ) + ((n % p : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast hnat
  field_simp [ne_of_gt hnpos]
  linarith

/-- **Periodic plays have a Cesàro limit**, namely the mean over one period. -/
theorem tendsto_cesaro_periodic {r : ℕ → ℝ} {p : ℕ} {B : ℝ}
    (hp : 0 < p) (hper : Periodic r p) (hr : ∀ k, |r k| ≤ B) :
    Tendsto (cesaro r) atTop (𝓝 ((∑ k ∈ range p, r k) / (p : ℝ))) := by
  let C : ℝ := ∑ k ∈ range p, r k
  have hfull := tendsto_completePeriods_div hp
  have hrem := tendsto_periodic_remainder (r := r) (p := p) (B := B) hp hr
  have hmain := (hfull.const_mul (C / (p : ℝ))).add hrem
  have hmain' : Tendsto
      (fun n : ℕ => (C / (p : ℝ)) *
        ((((n / p : ℕ) : ℝ) * (p : ℝ)) / (n : ℝ)) +
        (∑ k ∈ range (n % p), r k) / (n : ℝ)) atTop (𝓝 (C / (p : ℝ))) := by
    simpa [C] using hmain
  apply hmain'.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  rw [cesaro, rewardSum_periodic_div hper]
  dsimp [C]
  field_simp [ne_of_gt hnpos, ne_of_gt hppos]

/-- The reward on block `k`: one on even blocks and zero on odd blocks. -/
noncomputable def blockReward (k : ℕ) : ℝ :=
  if k % 2 = 0 then 1 else 0

/-- A history-dependent play with alternating blocks of lengths `2^k`. -/
noncomputable def switchReward (n : ℕ) : ℝ :=
  blockReward (Nat.log 2 n)

theorem blockReward_even (m : ℕ) : blockReward (2 * m) = 1 := by
  simp [blockReward, Nat.mul_mod_right]

theorem blockReward_odd (m : ℕ) : blockReward (2 * m + 1) = 0 := by
  have h : (2 * m + 1) % 2 = 1 := by omega
  simp [blockReward, h]

theorem blockReward_nonneg (k : ℕ) : 0 ≤ blockReward k := by
  unfold blockReward
  split <;> norm_num

theorem blockReward_le_one (k : ℕ) : blockReward k ≤ 1 := by
  unfold blockReward
  split <;> norm_num

theorem switchReward_nonneg (n : ℕ) : 0 ≤ switchReward n :=
  blockReward_nonneg _

theorem switchReward_le_one (n : ℕ) : switchReward n ≤ 1 :=
  blockReward_le_one _

/-- On the `k`th dyadic block, the logarithmic block index is exactly `k`. -/
theorem switchReward_on_dyadic_block {k j : ℕ} (hj : j < 2 ^ k) :
    switchReward (2 ^ k + j) = blockReward k := by
  have hlower : 2 ^ k ≤ 2 ^ k + j := by omega
  have hupper : 2 ^ k + j < 2 ^ (k + 1) := by
    rw [pow_succ]
    have hpos : 0 < 2 ^ k := pow_pos (by omega) _
    omega
  have hlog : Nat.log 2 (2 ^ k + j) = k :=
    Nat.log_eq_of_pow_le_of_lt_pow hlower hupper
  simp [switchReward, hlog]

/-- Adding one dyadic block adds its length times its constant reward. -/
theorem rewardSum_switch_pow_succ (k : ℕ) :
    rewardSum switchReward (2 ^ (k + 1)) =
      rewardSum switchReward (2 ^ k) + (2 ^ k : ℝ) * blockReward k := by
  rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by rw [pow_succ]; ring,
    rewardSum_add]
  have hsum : (∑ j ∈ range (2 ^ k), switchReward (2 ^ k + j)) =
      ∑ _j ∈ range (2 ^ k), blockReward k := by
    apply Finset.sum_congr rfl
    intro j hj
    exact switchReward_on_dyadic_block (Finset.mem_range.mp hj)
  rw [hsum]
  simp

@[simp] theorem rewardSum_switch_one : rewardSum switchReward 1 = 1 := by
  rw [show 1 = 0 + 1 by omega, rewardSum_succ, rewardSum_zero]
  norm_num [switchReward, blockReward]

theorem rewardSum_switch_pair (k : ℕ) :
    rewardSum switchReward (2 ^ (k + 2)) =
      rewardSum switchReward (2 ^ k) + (2 ^ k : ℝ) * blockReward k +
        (2 ^ (k + 1) : ℝ) * blockReward (k + 1) := by
  rw [show k + 2 = (k + 1) + 1 by omega,
    rewardSum_switch_pow_succ (k + 1), rewardSum_switch_pow_succ k]

/-- Two-step recurrence after an even block. -/
theorem rewardSum_switch_even_pair (m : ℕ) :
    rewardSum switchReward (2 ^ (2 * m + 2)) =
      rewardSum switchReward (2 ^ (2 * m)) + (2 : ℝ) ^ (2 * m) := by
  have h := rewardSum_switch_pair (2 * m)
  rw [blockReward_even, blockReward_odd] at h
  simpa [pow_add, pow_mul] using h

/-- Two-step recurrence after an odd block. -/
theorem rewardSum_switch_odd_pair (m : ℕ) :
    rewardSum switchReward (2 ^ (2 * m + 3)) =
      rewardSum switchReward (2 ^ (2 * m + 1)) + (2 : ℝ) ^ (2 * m + 2) := by
  have h := rewardSum_switch_pair (2 * m + 1)
  have hzero : blockReward (2 * m + 1) = 0 := blockReward_odd m
  have hone : blockReward (2 * m + 1 + 1) = 1 := by
    convert blockReward_even (m + 1) using 1 <;> omega
  rw [hzero, hone] at h
  convert h using 1 <;> simp [pow_add, pow_mul] <;> ring

@[simp] theorem rewardSum_switch_two : rewardSum switchReward 2 = 2 := by
  have h := rewardSum_switch_pow_succ 0
  norm_num [blockReward] at h
  exact h

/-- Exact accumulated reward at an even dyadic endpoint. -/
theorem rewardSum_switch_even (m : ℕ) :
    rewardSum switchReward (2 ^ (2 * m)) = ((2 : ℝ) ^ (2 * m) + 2) / 3 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 by omega,
        rewardSum_switch_even_pair m, ih, pow_add]
      norm_num
      ring

/-- Exact accumulated reward at an odd dyadic endpoint. -/
theorem rewardSum_switch_odd (m : ℕ) :
    rewardSum switchReward (2 ^ (2 * m + 1)) = ((2 : ℝ) ^ (2 * m + 2) + 2) / 3 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega,
        show 2 * (m + 1) + 2 = 2 * m + 4 by omega,
        rewardSum_switch_odd_pair m, ih,
        show 2 * m + 4 = (2 * m + 2) + 2 by omega, pow_add]
      norm_num
      ring

theorem cesaro_switch_even_eq (m : ℕ) :
    cesaro switchReward (2 ^ (2 * m)) =
      (1 : ℝ) / 3 + (2 / 3) * (1 / 4 : ℝ) ^ m := by
  rw [cesaro, rewardSum_switch_even]
  have hcast : ((2 ^ (2 * m) : ℕ) : ℝ) = (2 : ℝ) ^ (2 * m) := by norm_num
  rw [hcast]
  have hpow : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by
    rw [pow_mul]
    norm_num
  rw [hpow, one_div_pow]
  have h4 : (4 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [h4]

/-- At even block endpoints the Cesàro averages tend to `1 / 3`. -/
theorem tendsto_cesaro_switch_even :
    Tendsto (fun m : ℕ => cesaro switchReward (2 ^ (2 * m))) atTop (𝓝 (1 / 3 : ℝ)) := by
  have hinv : Tendsto (fun m : ℕ => (1 / 4 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto (fun m : ℕ => (1 : ℝ) / 3 + (2 / 3) * (1 / 4 : ℝ) ^ m)
      atTop (𝓝 (1 / 3 : ℝ)) := by
    convert tendsto_const_nhds.add (hinv.const_mul (2 / 3 : ℝ)) using 1 <;> norm_num
  apply hlim.congr'
  exact Eventually.of_forall fun m => (cesaro_switch_even_eq m).symm

theorem cesaro_switch_odd_eq (m : ℕ) :
    cesaro switchReward (2 ^ (2 * m + 1)) =
      (2 : ℝ) / 3 + (1 / 3) * (1 / 4 : ℝ) ^ m := by
  rw [cesaro, rewardSum_switch_odd]
  have hcast : ((2 ^ (2 * m + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (2 * m + 1) := by norm_num
  rw [hcast]
  have hnum : (2 : ℝ) ^ (2 * m + 2) = 4 * (4 : ℝ) ^ m := by
    rw [pow_add, pow_mul]
    norm_num
    ring
  have hden : (2 : ℝ) ^ (2 * m + 1) = 2 * (4 : ℝ) ^ m := by
    rw [pow_add, pow_mul]
    norm_num
    ring
  rw [hnum, hden, one_div_pow]
  have h4 : (4 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [h4]
  ring

/-- At odd block endpoints the Cesàro averages tend to `2 / 3`. -/
theorem tendsto_cesaro_switch_odd :
    Tendsto (fun m : ℕ => cesaro switchReward (2 ^ (2 * m + 1))) atTop (𝓝 (2 / 3 : ℝ)) := by
  have hinv : Tendsto (fun m : ℕ => (1 / 4 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto (fun m : ℕ => (2 : ℝ) / 3 + (1 / 3) * (1 / 4 : ℝ) ^ m)
      atTop (𝓝 (2 / 3 : ℝ)) := by
    convert tendsto_const_nhds.add (hinv.const_mul (1 / 3 : ℝ)) using 1 <;> norm_num
  apply hlim.congr'
  exact Eventually.of_forall fun m => (cesaro_switch_odd_eq m).symm

theorem tendsto_evenEndpoint_atTop :
    Tendsto (fun m : ℕ => 2 ^ (2 * m)) atTop atTop := by
  apply Filter.tendsto_atTop_mono (fun m => ?_) tendsto_id
  dsimp
  calc
    m ≤ 2 ^ m := (Nat.lt_pow_self (by omega : 1 < 2)).le
    _ ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)

theorem tendsto_oddEndpoint_atTop :
    Tendsto (fun m : ℕ => 2 ^ (2 * m + 1)) atTop atTop := by
  apply Filter.tendsto_atTop_mono (fun m => ?_) tendsto_id
  dsimp
  calc
    m ≤ 2 ^ (2 * m) := by
      calc
        m ≤ 2 ^ m := (Nat.lt_pow_self (by omega : 1 < 2)).le
        _ ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by omega) (by omega)

/-- **The switching play has no Cesàro limit.**  Its even and odd dyadic
endpoint subsequences have different limits. -/
theorem not_tendsto_cesaro_switch (l : ℝ) :
    ¬ Tendsto (cesaro switchReward) atTop (𝓝 l) := by
  intro h
  have he : Tendsto (fun m : ℕ => cesaro switchReward (2 ^ (2 * m))) atTop (𝓝 l) := by
    simpa [Function.comp_def] using h.comp tendsto_evenEndpoint_atTop
  have ho : Tendsto (fun m : ℕ => cesaro switchReward (2 ^ (2 * m + 1))) atTop (𝓝 l) := by
    simpa [Function.comp_def] using h.comp tendsto_oddEndpoint_atTop
  have h₁ : (1 / 3 : ℝ) = l := tendsto_nhds_unique tendsto_cesaro_switch_even he
  have h₂ : (2 / 3 : ℝ) = l := tendsto_nhds_unique tendsto_cesaro_switch_odd ho
  linarith

/-! ## History-dependent plays in a finite arena -/

section HistoryArena

variable {S A : Type*}

/-- The state sequence generated by an arbitrary, possibly history-dependent,
action sequence. -/
def historyState (G : SafeAgents.Others.MeanPayoff.Arena S A)
    (a : ℕ → A) (s : S) : ℕ → S
  | 0 => s
  | n + 1 => G.step (historyState G a s n) (a n)

/-- Validity of every action along a history-dependent play. -/
def HistoryPlay (G : SafeAgents.Others.MeanPayoff.Arena S A)
    (a : ℕ → A) (s : S) : Prop :=
  ∀ n, G.valid (historyState G a s n) (a n)

/-- Reward at move `n` of a history-dependent play. -/
noncomputable def historyReward (G : SafeAgents.Others.MeanPayoff.Arena S A)
    (a : ℕ → A) (s : S) (n : ℕ) : ℝ :=
  G.reward (historyState G a s n) (a n)

/-- Total reward over the first `n` moves of a history-dependent play. -/
noncomputable def historyRewardSum (G : SafeAgents.Others.MeanPayoff.Arena S A)
    (a : ℕ → A) (s : S) (n : ℕ) : ℝ :=
  rewardSum (historyReward G a s) n

/-- Cesàro average of a history-dependent arena play. -/
noncomputable def historyCesaro (G : SafeAgents.Others.MeanPayoff.Arena S A)
    (a : ℕ → A) (s : S) (n : ℕ) : ℝ :=
  historyRewardSum G a s n / (n : ℝ)

/-- A one-state arena in which the action directly chooses reward zero or one. -/
def switchArena : SafeAgents.Others.MeanPayoff.Arena Unit Bool where
  owner _ := .max
  valid _ _ := True
  step _ _ := ()
  reward _ a := cond a 1 0
  exists_valid _ := ⟨false, trivial⟩

/-- The history-dependent action producing the dyadic switching reward sequence. -/
def switchAction (n : ℕ) : Bool :=
  decide (Nat.log 2 n % 2 = 0)

theorem historyPlay_switch : HistoryPlay switchArena switchAction () := by
  intro n
  trivial

theorem historyReward_switch (n : ℕ) :
    historyReward switchArena switchAction () n = switchReward n := by
  have hs : historyState switchArena switchAction () n = () := Subsingleton.elim _ _
  by_cases h : Nat.log 2 n % 2 = 0 <;>
    simp [historyReward, hs, switchArena, switchAction, switchReward, blockReward, h]

theorem historyRewardSum_switch (n : ℕ) :
    historyRewardSum switchArena switchAction () n = rewardSum switchReward n := by
  unfold historyRewardSum rewardSum
  apply Finset.sum_congr rfl
  intro k _
  exact historyReward_switch k

theorem historyCesaro_switch (n : ℕ) :
    historyCesaro switchArena switchAction () n = cesaro switchReward n := by
  unfold historyCesaro cesaro
  rw [historyRewardSum_switch]

/-- **A finite-arena history-dependent play with no mean-payoff limit.** -/
theorem not_tendsto_historyCesaro_switch (l : ℝ) :
    ¬ Tendsto (historyCesaro switchArena switchAction ()) atTop (𝓝 l) := by
  have heq : (historyCesaro switchArena switchAction ()) = cesaro switchReward := by
    funext n
    exact historyCesaro_switch n
  rw [heq]
  exact not_tendsto_cesaro_switch l

end HistoryArena

end SafeAgents.Others.HistoryMeanPayoff

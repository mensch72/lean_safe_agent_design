import Trial.Steer.StrategicJointPrevProd
import Trial.Steer.StrategicJointEx

/-!
# Trial: which capabilities and which values a robot can have (plan task 4.5, part (A))

The steerability note states its axioms and forms on lists of capabilities.  This file says which
lists occur for a robot whose goals are a partition of its behaviour, and which steerabilities.

* **One-shot channel** (`channel P`): the overseer picks a command `i`, the robot shows behaviour
  `j` with probability `P i j`, and the goals concern the single behaviours.  At `ζ′₊ = 1`,
  `S⁺ = log₂ ∑_j max_i P(j | i)` (`attSteer_channel`), the maximal leakage of the note.
* **Attainment capabilities** of a partition are exactly the lists with entries in `[0, 1]` and sum
  at least 1 (`PartAttCaps`; `partAttCaps_of_wfSupp`, `exists_setting_attCaps`).
* **Prevention capabilities** of a partition have entries in `[0, 1]` and `∑ (1 − q) ≤ 1`
  (`PartPrevCaps`; `partPrevCaps_of_wfSupp`), and every such list with at least two entries occurs
  (`exists_setting_prevCaps`).
* **Values of `S⁺_r`**: every real number if `ζ′₊ > 1` (`attSteer_values_univ`), exactly the numbers
  `≥ 0` if `0 < ζ′₊ ≤ 1` (`attSteer_values_nonneg` with `prop8c`).
* **Values of `S_r`** with positive capabilities: exactly the numbers `≤ 0` (`steerR_values`).

So Proposition 6(a) is about all values of `S⁺_r`, and 6(b) about all values of `S_r`
(`Trial/Steer/StrategicUncomp.lean`).
-/

namespace SafeAgents

namespace Steerability

open StratSetting

variable {K : Type}

variable {Str Ω : Type}

/-! ### One-shot channels -/

/-- **a robot that answers one command**: the overseer picks a command `i`, the robot shows the
behaviour `j` with probability `P i j`, and its cells are the single behaviours.

* `K`: the scalars
* `n`, `k`: the numbers of commands and of behaviours
* `P`: the probabilities

The result is a setting with one robot; the pure strategies are the commands. -/
def channel {n k : ℕ} (P : Fin n → Fin k → K) : StratSetting K (Fin n) (Fin k) where
  strats := List.finRange n
  law i := FinDist.ofFn (List.finRange k) (P i)
  robots := [(List.finRange k).map fun j b => j == b]

/-- a member of a list that bounds all others is the maximum.

* `K`: the scalars
* `[LinearOrder K]`: their order
* `d`: the value for the empty list
* `a`: the member
* `l`: the list
* `ha`: the hypothesis `a ∈ l`
* `h`: the hypothesis that no member of `l` is larger

The result is `maxD d l = a`. -/
theorem maxD_eq_of_mem_of_le [LinearOrder K] (d a : K) (l : List K) (ha : a ∈ l)
    (h : ∀ b ∈ l, b ≤ a) : maxD d l = a :=
  le_antisymm (h _ (maxD_attained d l (List.ne_nil_of_mem ha))) (member_le_maxD d l a ha)

section Field

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- the probability of a behaviour of a channel.

* `K`: the scalars
* `[Field K]`: their arithmetic
* `n`, `k`: the numbers of commands and of behaviours
* `P`: the probabilities
* `i`, `j`: a command and a behaviour

The result is `P_i({j}) = P i j`. -/
theorem channel_prob {n k : ℕ} (P : Fin n → Fin k → K) (i : Fin n) (j : Fin k) :
    ((channel P).prob i fun b => j == b) = P i j := by
  rw [prob, mass_filter_ind]
  simp only [channel, FinDist.ofFn, FinDist.expect, List.map_map]
  rw [← Fin.sum_univ_def]
  simp

omit [IsStrictOrderedRing K] in
/-- a channel satisfies the laws of a setting if there is a command and every `P i` is a
probability.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: the arithmetic and the order of the scalars
* `n`, `k`: the numbers of commands and of behaviours
* `P`: the probabilities
* `hn`: the hypothesis `n ≠ 0`
* `h0`: the hypothesis `0 ≤ P i j`
* `h1`: the hypothesis `∑_j P i j = 1`

The result is `(channel P).WF`. -/
theorem channel_wf {n k : ℕ} (P : Fin n → Fin k → K) (hn : n ≠ 0) (h0 : ∀ i j, 0 ≤ P i j)
    (h1 : ∀ i, ∑ j, P i j = 1) : (channel P).WF where
  strats_ne := by simpa [channel] using hn
  law_prob i _ := by
    refine ⟨fun p hp => ?_, ?_⟩
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hp
      exact h0 i a
    · rw [← h1 i, Fin.sum_univ_def]
      simp only [channel, FinDist.ofFn, FinDist.mass, List.map_map]
      rfl
  partition := by
    intro cells hc ω
    rw [List.mem_singleton.1 hc, List.countP_map]
    exact List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange ω)

omit [IsStrictOrderedRing K] in
/-- the attainment capabilities of a channel: `p(j) = max_i P i j`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: the arithmetic and the order of the scalars
* `n`, `k`: the numbers of commands and of behaviours
* `P`: the probabilities

The result is the list of the capabilities of the robot's cells. -/
theorem channel_attCaps {n k : ℕ} (P : Fin n → Fin k → K) :
    ((channel P).robots.getD 0 []).map (channel P).attCap
      = (List.finRange k).map fun j => maxD 0 ((List.finRange n).map fun i => P i j) := by
  show ((List.finRange k).map fun j b => j == b).map (channel P).attCap = _
  rw [List.map_map]
  refine List.map_congr_left fun j _ => ?_
  exact congrArg (maxD 0) (List.map_congr_left fun i _ => channel_prob P i j)

omit [IsStrictOrderedRing K] in
/-- the prevention capabilities of a channel: `q(j) = max_i (1 − P i j)`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: the arithmetic and the order of the scalars
* `n`, `k`: the numbers of commands and of behaviours
* `P`: the probabilities
* `h1`: the hypothesis `∑_j P i j = 1`

The result is the list of the capabilities of the robot's cells. -/
theorem channel_prevCaps {n k : ℕ} (P : Fin n → Fin k → K) (h1 : ∀ i, ∑ j, P i j = 1) :
    ((channel P).robots.getD 0 []).map (channel P).prevCap
      = (List.finRange k).map fun j => maxD 0 ((List.finRange n).map fun i => 1 - P i j) := by
  show ((List.finRange k).map fun j b => j == b).map (channel P).prevCap = _
  rw [List.map_map]
  refine List.map_congr_left fun j _ => ?_
  refine congrArg (maxD 0) (List.map_congr_left fun i _ => ?_)
  have hm : ((channel P).law i).mass = 1 := by
    rw [← h1 i, Fin.sum_univ_def]
    simp only [channel, FinDist.ofFn, FinDist.mass, List.map_map]
    rfl
  show (((channel P).law i).filter fun b => !(j == b)).mass = _
  rw [mass_filter_not, hm]
  exact congrArg (1 - ·) (channel_prob P i j)

/-! ### The capabilities of a partition -/

/-- **the attainment capabilities that a partition can have**: entries in `[0, 1]` and sum at least
1.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: the arithmetic and the order of the scalars
* `l`: the list of capabilities

The result is that proposition. -/
def PartAttCaps {K : Type} [Field K] [LinearOrder K] (l : List K) : Prop :=
  (∀ x ∈ l, 0 ≤ x ∧ x ≤ 1) ∧ 1 ≤ l.sum

/-- **the prevention capabilities that a partition can have**: entries in `[0, 1]` and
`∑ (1 − q) ≤ 1`.  Goals of capability 1 can be added or left out.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: the arithmetic and the order of the scalars
* `l`: the list of capabilities

The result is that proposition. -/
def PartPrevCaps {K : Type} [Field K] [LinearOrder K] (l : List K) : Prop :=
  (∀ x ∈ l, 0 ≤ x ∧ x ≤ 1) ∧ (l.map fun x => 1 - x).sum ≤ 1

/-- the attainment capabilities of a robot satisfy `PartAttCaps`.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `i`: the index of a robot
* `hi`: the hypothesis that `s` has a robot `i`

The result is `PartAttCaps [p(c) | c cell of i]`. -/
theorem partAttCaps_of_wfSupp (s : StratSetting K Str Ω) (hs : s.WFSupp) (i : ℕ)
    (hi : i < s.robots.length) : PartAttCaps ((s.robots.getD i []).map s.attCap) := by
  refine ⟨fun x hx => ?_, one_le_sum_attCap s hs _ (getD_mem_of_lt_length _ _ i hi)⟩
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
  exact cap_mem_unit s hs c

/-- the prevention capabilities of a robot satisfy `PartPrevCaps`.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `i`: the index of a robot
* `hi`: the hypothesis that `s` has a robot `i`

The result is `PartPrevCaps [q(c) | c cell of i]`. -/
theorem partPrevCaps_of_wfSupp (s : StratSetting K Str Ω) (hs : s.WFSupp) (i : ℕ)
    (hi : i < s.robots.length) : PartPrevCaps ((s.robots.getD i []).map s.prevCap) := by
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
    exact cap_mem_unit s hs _
  · obtain ⟨σ, hσ⟩ := List.exists_mem_of_ne_nil _ hs.strats_ne
    have h1 := (sum_prob_partition s σ (s.robots.getD i [])
      (hs.partition _ (getD_mem_of_lt_length _ _ i hi) σ hσ)).trans (hs.law_prob σ hσ).2
    rw [List.map_map]
    refine le_trans (List.sum_le_sum fun c _ => ?_) h1.le
    have h := prob_le_cap s (fun ω => !c ω) σ hσ
    rw [prob_not s hs σ hσ c] at h
    show 1 - s.prevCap c ≤ s.prob σ c
    rw [StratSetting.prevCap]
    linarith

/-- **every list of attainment capabilities with entries in `[0, 1]` and sum at least 1 occurs.**
The command `i` makes behaviour `i` as likely as its capability allows and shares the rest out in
proportion to the capabilities of the others.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `p`: the list
* `hp`: the hypothesis `PartAttCaps p`

The result is a one-shot setting with one robot whose cells have the capabilities `p`. -/
theorem exists_setting_attCaps (p : List K) (hp : PartAttCaps p) :
    ∃ s : StratSetting K (Fin p.length) (Fin p.length), s.WF ∧ s.robots.length = 1 ∧
      (s.robots.getD 0 []).map s.attCap = p := by
  obtain ⟨h, hs⟩ := hp
  have hsum : ∑ j, p.get j = p.sum := by rw [Fin.sum_univ_def, List.map_get_finRange]
  have hne : p.length ≠ 0 := fun h0 => by
    rw [List.length_eq_zero_iff.1 h0, List.sum_nil] at hs
    linarith [zero_lt_one (α := K)]
  have hp : ∀ j, 0 ≤ p.get j ∧ p.get j ≤ 1 := fun j => h _ (List.get_mem p j)
  let f : Fin p.length → K := fun i => (1 - p.get i) / (p.sum - p.get i)
  let P : Fin p.length → Fin p.length → K := fun i j => if j = i then p.get i else p.get j * f i
  have hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1 := fun i =>
    ⟨div_nonneg (by linarith [hp i]) (by linarith [hp i]),
      div_le_one_of_le₀ (by linarith) (by linarith [hp i])⟩
  have hrow : ∀ i, ∑ j, P i j = 1 := by
    intro i
    have h2 : ∑ j, P i j = p.get i + ∑ j ∈ Finset.univ.erase i, p.get j * f i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · simp [P]
      · exact Finset.sum_congr rfl fun j hj => by simp [P, Finset.ne_of_mem_erase hj]
    have h3 : ∑ j ∈ Finset.univ.erase i, p.get j = p.sum - p.get i := by
      rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_left]
    rw [h2, ← Finset.sum_mul, h3]
    rcases eq_or_ne (p.sum - p.get i) 0 with h4 | h4
    · rw [h4, zero_mul]
      linarith [hp i]
    · rw [mul_div_cancel₀ _ h4]
      ring
  refine ⟨channel P, channel_wf P hne (fun i j => ?_) hrow, rfl, ?_⟩
  · simp only [P]
    split_ifs
    · exact (hp i).1
    · exact mul_nonneg (hp j).1 (hf i).1
  · rw [channel_attCaps]
    conv_rhs => rw [← List.map_get_finRange p]
    refine List.map_congr_left fun j _ => maxD_eq_of_mem_of_le _ _ _
      (List.mem_map.2 ⟨j, List.mem_finRange j, by simp [P]⟩) fun x hx => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    simp only [P]
    split_ifs with h5
    · rw [h5]
    · exact mul_le_of_le_one_right (hp j).1 (hf i).2

/-- **every list of at least two prevention capabilities in `[0, 1]` with `∑ (1 − q) ≤ 1` occurs.**
The robot shows behaviour `j` with probability `1 − q_j` whatever the command, and else the
behaviour that is commanded.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `q`: the list
* `hl`: the hypothesis that it has at least two entries
* `hq`: the hypothesis `PartPrevCaps q`

The result is a one-shot setting with one robot whose cells have the prevention capabilities `q`. -/
theorem exists_setting_prevCaps (q : List K) (hl : 2 ≤ q.length) (hq : PartPrevCaps q) :
    ∃ s : StratSetting K (Fin q.length) (Fin q.length), s.WF ∧ s.robots.length = 1 ∧
      (s.robots.getD 0 []).map s.prevCap = q := by
  obtain ⟨h, hs⟩ := hq
  have hsum : ∑ j, (1 - q.get j) = (q.map fun x => 1 - x).sum := by
    conv_rhs => rw [← List.map_get_finRange q, List.map_map]
    rw [Fin.sum_univ_def]
    rfl
  have hq : ∀ j, 0 ≤ q.get j ∧ q.get j ≤ 1 := fun j => h _ (List.get_mem q j)
  set μ := (q.map fun x => 1 - x).sum with hμ
  let P : Fin q.length → Fin q.length → K := fun i j =>
    (1 - q.get j) + if j = i then 1 - μ else 0
  have hrow : ∀ i, ∑ j, P i j = 1 := by
    intro i
    simp only [P]
    rw [Finset.sum_add_distrib, hsum, Finset.sum_ite_eq' Finset.univ i]
    simp
  have hP : ∀ i j, 1 - q.get j ≤ P i j := fun i j => by
    simp only [P]
    split_ifs <;> linarith
  refine ⟨channel P, channel_wf P (by omega)
    (fun i j => (sub_nonneg.2 (hq j).2).trans (hP i j)) hrow, rfl, ?_⟩
  rw [channel_prevCaps P hrow]
  conv_rhs => rw [← List.map_get_finRange q]
  refine List.map_congr_left fun j _ => maxD_eq_of_mem_of_le _ _ _ ?_ fun x hx => ?_
  · have : Nontrivial (Fin q.length) := Fin.nontrivial_iff_two_le.2 hl
    obtain ⟨i, hi⟩ := exists_ne j
    exact List.mem_map.2 ⟨i, List.mem_finRange i, by simp [P, hi.symm]⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    linarith [hP i j]

end Field

/-! ### The values of the steerabilities -/

/-- **`S⁺_r` of a channel at `ζ′₊ = 1`**: `log₂ ∑_j max_i P(j | i)`, the maximal leakage from the
command to the behaviour (the text after equation (15) of the note).

* `n`, `k`: the numbers of commands and of behaviours
* `P`: the probabilities

The result is that equation. -/
theorem attSteer_channel {n k : ℕ} (P : Fin n → Fin k → ℝ) :
    attSteer 1 (channel P) 0
      = Real.logb 2 (∑ j, maxD 0 ((List.finRange n).map fun i => P i j)) := by
  rw [attSteer, channel_attCaps, steerAtt, Fin.sum_univ_def, List.map_map]
  simp only [Function.comp_def, Real.rpow_one]

/-- **for `ζ′₊ > 1` every real number is the attainment steerability of a robot.**

* `ζp`: the parameter `ζ′₊`
* `hζ`: the hypothesis `1 < ζ′₊`
* `v`: the value

The result is a one-shot setting with one robot and `S⁺_r = v`; the robot has `k` behaviours with
the same capability. -/
theorem attSteer_values_univ (ζp : ℝ) (hζ : 1 < ζp) (v : ℝ) :
    ∃ (k : ℕ) (s : StratSetting ℝ (Fin k) (Fin k)), s.WF ∧ s.robots.length = 1 ∧
      attSteer ζp s 0 = v := by
  have h0 : 0 < ζp := by linarith
  obtain ⟨k, hk⟩ := exists_nat_ge ((2 : ℝ) ^ max v (-v / (ζp - 1)))
  have hk0 : (0 : ℝ) < k := (Real.rpow_pos_of_pos two_pos _).trans_le hk
  have hkn : k ≠ 0 := by
    rintro rfl
    simp at hk0
  set L := Real.logb 2 (k : ℝ) with hL
  have hL1 : max v (-v / (ζp - 1)) ≤ L := (Real.le_logb_iff_rpow_le one_lt_two hk0).2 hk
  have hLv : v ≤ L := (le_max_left _ _).trans hL1
  have hLw : -v ≤ (ζp - 1) * L := by
    have h := (le_max_right _ _).trans hL1
    rwa [div_le_iff₀ (by linarith), mul_comm] at h
  have h2L : (2 : ℝ) ^ L = k := Real.rpow_logb two_pos (by norm_num) hk0
  set p := (2 : ℝ) ^ ((v - L) / ζp) with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos two_pos _
  have hp1 : p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two
    (div_nonpos_of_nonpos_of_nonneg (by linarith) h0.le)
  have hkp : 1 ≤ (k : ℝ) * p := by
    rw [← h2L, hp, ← Real.rpow_add two_pos]
    refine Real.one_le_rpow one_le_two ?_
    rw [← mul_div_cancel_left₀ L h0.ne', ← add_div]
    refine div_nonneg ?_ h0.le
    rw [mul_div_cancel_left₀ L h0.ne']
    linarith
  obtain ⟨s, h1, h2, h3⟩ := exists_setting_attCaps (List.replicate k p)
    ⟨fun x hx => by rw [List.eq_of_mem_replicate hx]; exact ⟨hp0.le, hp1⟩,
      by rwa [List.sum_replicate, nsmul_eq_mul]⟩
  refine ⟨_, s, h1, h2, ?_⟩
  rw [attSteer, h3, steerAtt_replicate ζp k hkn p hp0, ← hL, hp,
    Real.logb_rpow two_pos (by norm_num), mul_div_cancel₀ _ h0.ne']
  ring

/-- **every number `≥ 0` is the attainment steerability of a robot**, for every `ζ′₊ > 0`.  For
`ζ′₊ ≤ 1` there are no others (`prop8c`).

* `ζp`: the parameter `ζ′₊`
* `hζ`: the hypothesis `0 < ζ′₊`
* `v`: the value
* `hv`: the hypothesis `0 ≤ v`

The result is a one-shot setting with one robot and `S⁺_r = v`; all but one of the robot's
behaviours have capability 1. -/
theorem attSteer_values_nonneg (ζp : ℝ) (hζ : 0 < ζp) (v : ℝ) (hv : 0 ≤ v) :
    ∃ (k : ℕ) (s : StratSetting ℝ (Fin k) (Fin k)), s.WF ∧ s.robots.length = 1 ∧
      attSteer ζp s 0 = v := by
  have h2 : (1 : ℝ) ≤ 2 ^ v := Real.one_le_rpow one_le_two hv
  set m := ⌊(2 : ℝ) ^ v⌋₊ with hm
  have hm1 : 1 ≤ m := (Nat.one_le_floor_iff _).2 h2
  have hm2 : (m : ℝ) ≤ 2 ^ v := Nat.floor_le (by linarith)
  have hm3 : (2 : ℝ) ^ v < m + 1 := Nat.lt_floor_add_one _
  have hy0 : 0 ≤ (2 : ℝ) ^ v - m := by linarith
  set x := ((2 : ℝ) ^ v - m) ^ (1 / ζp) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg hy0 _
  have hx1 : x ≤ 1 := Real.rpow_le_one hy0 (by linarith) (by positivity)
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  obtain ⟨s, h3, h4, h5⟩ := exists_setting_attCaps (List.replicate m 1 ++ [x])
    ⟨fun y hy => by
      rcases List.mem_append.1 hy with h | h
      · rw [List.eq_of_mem_replicate h]
        norm_num
      · rw [List.mem_singleton.1 h]
        exact ⟨hx0, hx1⟩,
      by
        rw [List.sum_append, List.sum_replicate, List.sum_singleton, nsmul_eq_mul, mul_one]
        linarith⟩
  refine ⟨_, s, h3, h4, ?_⟩
  rw [attSteer, h5, steerAtt, List.map_append, List.sum_append, List.map_replicate,
    List.sum_replicate, List.map_singleton, List.sum_singleton, Real.one_rpow, nsmul_eq_mul,
    mul_one, hx, ← Real.rpow_mul hy0, one_div_mul_cancel hζ.ne', Real.rpow_one, add_sub_cancel,
    Real.logb_rpow two_pos (by norm_num)]

/-- **the values of the prevention steerability** of a robot with positive capabilities are exactly
the numbers `≤ 0`.

* `ζ'`: the parameter of the functional
* `hζ`: the hypothesis `0 < ζ′`

The result is a conjunction: `S_r ≤ 0` for every robot with positive prevention capabilities in
every setting that satisfies its laws at the outcomes that occur; and for every `v ≤ 0` a one-shot
setting with one robot of two behaviours, positive capabilities and `S_r = v`. -/
theorem steerR_values (ζ' : ℝ) (hζ : 0 < ζ') :
    (∀ (Str Ω : Type) (s : StratSetting ℝ Str Ω), s.WFSupp → ∀ i < s.robots.length,
        (∀ c ∈ s.robots.getD i [], 0 < s.prevCap c) → steerR ζ' s i ≤ 0) ∧
      ∀ v ≤ 0, ∃ s : StratSetting ℝ (Fin 2) (Fin 2), s.WF ∧ s.robots.length = 1 ∧
        (∀ c ∈ s.robots.getD 0 [], 0 < s.prevCap c) ∧ steerR ζ' s 0 = v := by
  refine ⟨fun Str Ω s hs i _ hq => (prop2a_real ζ' hζ _ fun x hx => ?_).1, fun v hv => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    exact ⟨hq c hc, (cap_mem_unit s hs _).2⟩
  · have hy0 : 0 < (2 : ℝ) ^ v := Real.rpow_pos_of_pos two_pos v
    have hy1 : (2 : ℝ) ^ v ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two hv
    obtain ⟨s, h1, h2, h3⟩ := exists_setting_prevCaps [(2 : ℝ) ^ v, 1] (by simp)
      ⟨by simp [hy0.le, hy1], by simp [hy0.le]⟩
    refine ⟨s, h1, h2, fun c hc => ?_, ?_⟩
    · have h4 := List.mem_map_of_mem (f := s.prevCap) hc
      rw [h3] at h4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
      rcases h4 with h4 | h4 <;> rw [h4]
      · exact hy0
      · exact one_pos
    · rw [steerR, h3, steer]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Real.one_rpow,
        sub_self, add_zero, add_sub_cancel]
      rw [neg_mul_logb_rpow ζ' hζ _ hy0, Real.logb_rpow two_pos (by norm_num)]

end Steerability

end SafeAgents

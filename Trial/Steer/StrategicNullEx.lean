import Trial.Steer.StrategicNull

/-!
# Trial: the attainment steerability with and without the null axiom (plan task 4.5, part (A))

The null axiom (sN) forces the exponent `ζ′₊ = 1` for the attainment steerability
(`steerAtt_sN_iff`, `Trial/Steer/StrategicNull.lean`), the axioms for power give `ζ′₊ > 1`.  Two
claims of the steerability note after Proposition 4 compare and interpret the two branches.

* **The branches differ only for stochastic robots** (`attSteer_eq_one_iff`): for `ζ′₊ > 1` the two
  values of `S⁺_r` agree iff every cell has capability 0 or 1, and otherwise the value for `ζ′₊ > 1`
  is the smaller one (`attSteer_le_one`).
* **Comparison with Shannon capacity** (`mutualInfo_le_attSteer`): for one command `x` and one
  behaviour `b` with the law `P(b | x)`, `S⁺_r` at `ζ′₊ = 1` is `log₂ ∑_b max_x P(b | x)`
  (`attSteer_channel`), and it is at least the mutual information of command and behaviour for every
  law of the commands, hence at least the capacity.
-/

namespace SafeAgents

namespace Steerability

open StratSetting

variable {Str Ω : Type}

/-- a power with exponent `> 1` on the unit interval.

* `ζp`: the exponent
* `hζ`: the hypothesis `1 < ζ′₊`
* `x`: the number
* `h0`, `h1`: the hypotheses `0 ≤ x` and `x ≤ 1`

The result is `x^ζ′₊ ≤ x`, with equality iff `x` is 0 or 1. -/
theorem rpow_le_self_unit (ζp : ℝ) (hζ : 1 < ζp) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    x ^ ζp ≤ x ∧ (x ^ ζp = x ↔ x = 0 ∨ x = 1) := by
  rcases h0.eq_or_lt with rfl | hx
  · simp [Real.zero_rpow (by linarith : ζp ≠ 0)]
  · rcases h1.eq_or_lt with rfl | hx1
    · simp
    · have h := Real.rpow_lt_rpow_of_exponent_gt hx hx1 hζ
      rw [Real.rpow_one] at h
      exact ⟨h.le, fun h2 => absurd h2 h.ne, fun h2 => h2.elim (fun h3 => absurd h3 hx.ne')
        fun h3 => absurd h3 hx1.ne⟩

/-- **for `ζ′₊ > 1` the attainment steerability is at most that for `ζ′₊ = 1`.**

* `Str`, `Ω`: the strategies and the outcomes of `s`
* `ζp`: the parameter `ζ′₊`
* `hζ`: the hypothesis `1 < ζ′₊`
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `i`: the index of the robot
* `hi`: the hypothesis that `s` has a robot `i`

The result is that inequality. -/
theorem attSteer_le_one (ζp : ℝ) (hζ : 1 < ζp) (s : StratSetting ℝ Str Ω) (hs : s.WFSupp) (i : ℕ)
    (hi : i < s.robots.length) : attSteer ζp s i ≤ attSteer 1 s i := by
  have hc := getD_mem_of_lt_length s.robots [] i hi
  have h1 := (attSum_pos_of_wfSupp ζp (by linarith) s hs).1 _ hc
  rw [attSteer, attSteer, steerAtt, steerAtt, List.map_map, List.map_map]
  refine Real.logb_le_logb_of_le one_lt_two h1 (List.sum_le_sum fun c _ => ?_)
  show s.attCap c ^ ζp ≤ s.attCap c ^ (1 : ℝ)
  rw [Real.rpow_one]
  exact (rpow_le_self_unit ζp hζ _ (cap_mem_unit s hs c).1 (cap_mem_unit s hs c).2).1

/-- **the branches `ζ′₊ > 1` and `ζ′₊ = 1` agree on a robot iff every cell has capability 0 or 1**,
as for a robot whose behaviour is certain under every pure strategy of the overseer.

* `Str`, `Ω`: the strategies and the outcomes of `s`
* `ζp`: the parameter `ζ′₊`
* `hζ`: the hypothesis `1 < ζ′₊`
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `i`: the index of the robot
* `hi`: the hypothesis that `s` has a robot `i`

The result is that equivalence. -/
theorem attSteer_eq_one_iff (ζp : ℝ) (hζ : 1 < ζp) (s : StratSetting ℝ Str Ω) (hs : s.WFSupp)
    (i : ℕ) (hi : i < s.robots.length) :
    attSteer ζp s i = attSteer 1 s i
      ↔ ∀ c ∈ s.robots.getD i [], s.attCap c = 0 ∨ s.attCap c = 1 := by
  have hc := getD_mem_of_lt_length s.robots [] i hi
  have h1 := (attSum_pos_of_wfSupp ζp (by linarith) s hs).1 _ hc
  have h2 := (attSum_pos_of_wfSupp 1 one_ne_zero s hs).1 _ hc
  have hx := fun c => rpow_le_self_unit ζp hζ _ (cap_mem_unit s hs c).1 (cap_mem_unit s hs c).2
  rw [attSteer, attSteer, steerAtt, steerAtt, List.map_map, List.map_map]
  simp only [Real.rpow_one] at h2
  simp only [Function.comp_def, Real.rpow_one]
  constructor
  · intro h
    have h3 := Real.logb_injOn_pos one_lt_two (Set.mem_Ioi.2 h1) (Set.mem_Ioi.2 h2) h
    have h4 := eq_of_sum_map_le _ (fun c => s.attCap c ^ ζp) s.attCap (fun c _ => (hx c).1) h3.ge
    exact fun c hcc => (hx c).2.1 (h4 c hcc)
  · intro h
    exact congrArg (fun l => Real.logb 2 (List.sum l))
      (List.map_congr_left fun c hcc => (hx c).2.2 (h c hcc))

/-- **the attainment steerability at `ζ′₊ = 1` is at least the Shannon capacity**, for one command
and one behaviour of the robot: it bounds the mutual information of command and behaviour for every
law of the commands.

* `n`, `k`: the numbers of commands and of behaviours
* `P`: the law of the behaviour for each command
* `h0`, `h1`: the hypotheses that each `P x` is a probability
* `w`: the law of the commands
* `hw0`, `hw1`: the hypotheses that `w` is a probability

The result is
`∑_x ∑_b w(x) P(b | x) log₂(P(b | x) / ∑_x' w(x') P(b | x')) ≤ attSteer 1 (channel P) 0`. -/
theorem mutualInfo_le_attSteer {n k : ℕ} (P : Fin n → Fin k → ℝ) (h0 : ∀ x b, 0 ≤ P x b)
    (h1 : ∀ x, ∑ b, P x b = 1) (w : Fin n → ℝ) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1) :
    ∑ x, ∑ b, w x * P x b * Real.logb 2 (P x b / ∑ x', w x' * P x' b)
      ≤ attSteer 1 (channel P) 0 := by
  rw [attSteer_channel]
  set M : Fin k → ℝ := fun b => maxD 0 ((List.finRange n).map fun x => P x b) with hM
  have hPM : ∀ x b, P x b ≤ M b := fun x b =>
    member_le_maxD 0 _ _ (List.mem_map.2 ⟨x, List.mem_finRange x, rfl⟩)
  have hZ : 0 < ∑ b, M b := by
    obtain ⟨x, -⟩ : ∃ x, w x ≠ 0 := by
      by_contra h
      push Not at h
      simp [h] at hw1
    calc (0 : ℝ) < 1 := one_pos
      _ = ∑ b, P x b := (h1 x).symm
      _ ≤ ∑ b, M b := Finset.sum_le_sum fun b _ => hPM x b
  set Z := ∑ b, M b with hZdef
  set m : Fin k → ℝ := fun b => ∑ x', w x' * P x' b with hm
  have hm0 : ∀ b, 0 ≤ m b := fun b => Finset.sum_nonneg fun x _ => mul_nonneg (hw0 x) (h0 x b)
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have key : ∀ x b, w x * P x b * Real.logb 2 (P x b / m b) ≤ w x * P x b * Real.logb 2 Z
      + (w x * P x b * (M b / (m b * Z)) - w x * P x b) / Real.log 2 := by
    intro x b
    rcases (mul_nonneg (hw0 x) (h0 x b)).eq_or_lt with h | h
    · rw [← h]
      simp
    · have hP : 0 < P x b := (h0 x b).lt_of_ne' (right_ne_zero_of_mul h.ne')
      have hmb : 0 < m b := h.trans_le (Finset.single_le_sum (f := fun x' => w x' * P x' b)
        (fun x' _ => mul_nonneg (hw0 x') (h0 x' b)) (Finset.mem_univ x))
      have h2 := Real.log_le_sub_one_of_pos (div_pos hP (mul_pos hmb hZ))
      have h3 : P x b / m b = P x b / (m b * Z) * Z := by field_simp
      have h4 : P x b / (m b * Z) ≤ M b / (m b * Z) :=
        div_le_div_of_nonneg_right (hPM x b) (mul_pos hmb hZ).le
      have h5 : w x * P x b * Real.log (P x b / (m b * Z))
          ≤ w x * P x b * (M b / (m b * Z)) - w x * P x b := by nlinarith
      have h6 := div_le_div_of_nonneg_right h5 hl.le
      rw [Real.logb, Real.logb, h3, Real.log_mul (div_pos hP (mul_pos hmb hZ)).ne' hZ.ne']
      calc w x * P x b * ((Real.log (P x b / (m b * Z)) + Real.log Z) / Real.log 2)
          = w x * P x b * (Real.log Z / Real.log 2)
            + w x * P x b * Real.log (P x b / (m b * Z)) / Real.log 2 := by ring
        _ ≤ _ := by linarith
  have hsum1 : ∑ x, ∑ b, w x * P x b = 1 := by
    simp_rw [← Finset.mul_sum, h1, mul_one]
    exact hw1
  have hsum2 : ∑ x, ∑ b, w x * P x b * (M b / (m b * Z)) ≤ 1 := by
    rw [Finset.sum_comm]
    calc ∑ b, ∑ x, w x * P x b * (M b / (m b * Z)) = ∑ b, m b * (M b / (m b * Z)) := by
          simp_rw [← Finset.sum_mul]
          rfl
      _ ≤ ∑ b, M b / Z := Finset.sum_le_sum fun b _ => by
          rcases (hm0 b).eq_or_lt with h | h
          · rw [← h, zero_mul]
            obtain ⟨x, -⟩ : ∃ x, w x ≠ 0 := by
              by_contra h'
              push Not at h'
              simp [h'] at hw1
            exact div_nonneg ((h0 x b).trans (hPM x b)) hZ.le
          · exact (by field_simp : m b * (M b / (m b * Z)) = M b / Z).le
      _ = 1 := by rw [← Finset.sum_div, div_self hZ.ne']
  calc ∑ x, ∑ b, w x * P x b * Real.logb 2 (P x b / m b)
      ≤ ∑ x, ∑ b, (w x * P x b * Real.logb 2 Z
          + (w x * P x b * (M b / (m b * Z)) - w x * P x b) / Real.log 2) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun b _ => key x b
    _ = (∑ x, ∑ b, w x * P x b) * Real.logb 2 Z
          + ((∑ x, ∑ b, w x * P x b * (M b / (m b * Z))) - ∑ x, ∑ b, w x * P x b)
            / Real.log 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Finset.sum_div]
    _ ≤ Real.logb 2 Z := by
        have h := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hsum2) hl.le
        rw [hsum1, one_mul]
        linarith

end Steerability

end SafeAgents

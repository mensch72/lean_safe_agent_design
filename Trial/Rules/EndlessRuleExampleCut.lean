import Trial.Rules.EndlessRuleExample
import Trial.Rules.EndlessRuleCut

/-!
# Which consistent policy the plays that are cut off lead to (trial)

In the example of `Trial/Rules/EndlessRuleExample.lean` three policies are consistent with the
note's rule; in the room they have `V_L = 15/8`, `3` and `15/2`. Now the plays are cut off after `n`
moves, and some positive number is assumed for `V_L` in the room at the cut (`OpenHier.CutRun`).

* `cut_low`: if this number is less than 3, then `V_L` tends to `15/8` as `n` grows. This is the
  consistent policy with the greatest long-term power; the robot stays with chance `64/65`.
* `cut_high`: if it is more than 3, then `V_L` tends to `15/2`. This is the consistent policy with
  the least long-term power; the robot stays with chance `4/5`.
* `cut_middle`: if it is exactly 3, then `V_L` is 3 for every `n`.
* `cut_exists`: for every positive number there are such plays.

So the limit of plays that are cut off depends on what is assumed at the cut, and the policy in the
middle is the limit for one assumption only.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents.OpenHier.EndlessExample

open Hierarchy Constrained Filter Topology

/-- **One more move**: the value of `V_L` in the room with one more move, if the robot follows the
rule for the value `w` that belongs to the rest.

* `w`: the value for the rest

The result is a number. -/
noncomputable def oneMore (w : ℝ) : ℝ :=
  225 / (225 + w ^ 2) * (3 / 16 + 13 / 16 * w) + w ^ 2 / (225 + w ^ 2) * (3 / 16 + 13 / 16 * 15)

/-- The step gives a positive value.

* `w`, `hw`: a positive value

The result is an inequality. -/
theorem oneMore_pos {w : ℝ} (hw : 0 < w) : 0 < oneMore w := by
  unfold oneMore
  positivity

/-- Each move is such a step.

* `V`, `W`, `h`: the numbers of the plays that are cut off
* `n`: the number of moves

The result is an equation. -/
theorem cut_step {V : ℕ → Unit → Sit Unit Room → ℝ} {W : ℕ → Sit Unit Room → ℝ}
    (h : data.CutRun places V W) (n : ℕ) : W (n + 1) home = oneMore (W n home) := by
  have hF : home ∈ places := Finset.mem_insert_self _ _
  obtain ⟨e1, e2⟩ := h.move n (⟨(), true⟩ : Σ i, Room i) [] hF moves_home
  have hV : ∀ k, V (n + 1) k home = 1 := fun k => (e1 k).trans (add_eq_left.2 Finset.sum_empty)
  have h2 : W n away = 15 := (h.edge n away
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (hand_none false) edge_away).2
  obtain ⟨r1, r2⟩ := rule_home (h.pos n home hF) h2
  refine e2.trans ((Fintype.sum_bool _).trans ?_)
  rw [lowAfter_home hV, lowAfter_home hV]
  show data.ruleOf (W n) home true * (3 / 16 + 13 / 16 * W n home) +
    data.ruleOf (W n) home false * (3 / 16 + 13 / 16 * W n away) = _
  rw [r1, r2, h2]
  rfl

/-- The step moves the value towards `15/8`, or away from it.

* `w`: the value

The result is an equation for the distance. -/
theorem oneMore_low (w : ℝ) : oneMore w - 15 / 8 =
    (1 - (15 - 2 * w) * (3 - w) / (2 * (225 + w ^ 2))) * (w - 15 / 8) := by
  have h : (225 + w ^ 2) ≠ 0 := by positivity
  unfold oneMore
  field_simp
  ring

/-- The step moves the value towards `15/2`, or away from it.

* `w`: the value

The result is an equation for the distance. -/
theorem oneMore_high (w : ℝ) : oneMore w - 15 / 2 =
    (1 - (w - 3) * (8 * w - 15) / (8 * (225 + w ^ 2))) * (w - 15 / 2) := by
  have h : (225 + w ^ 2) ≠ 0 := by positivity
  unfold oneMore
  field_simp
  ring

/-- A sequence tends to a number if each step shortens the distance by a factor less than 1.

* `x`: the sequence
* `a`: the number
* `q`, `h0`, `h1`: the factor
* `h`: the assumption

The result is the limit. -/
theorem tendsto_of_factor {x : ℕ → ℝ} {a q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1)
    (h : ∀ n, |x (n + 1) - a| ≤ q * |x n - a|) : Tendsto x atTop (𝓝 a) := by
  have hb : ∀ n, |x n - a| ≤ q ^ n * |x 0 - a| := fun n => by
    induction n with
    | zero => rw [pow_zero, one_mul]
    | succ n ih =>
      calc |x (n + 1) - a| ≤ q * |x n - a| := h n
        _ ≤ q * (q ^ n * |x 0 - a|) := mul_le_mul_of_nonneg_left ih h0
        _ = q ^ (n + 1) * |x 0 - a| := by ring
  have hl : Tendsto (fun n => q ^ n * |x 0 - a|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const |x 0 - a|
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => abs_nonneg _) hb hl)

/-- **A smaller value at the cut leads to the consistent policy with the greatest long-term power.**

* `V`, `W`, `h`: the numbers of the plays that are cut off
* `h0`: at the cut `V_L` is less than 3 in the room

The result is that `V_L` in the room tends to `15/8`. -/
theorem cut_low {V : ℕ → Unit → Sit Unit Room → ℝ} {W : ℕ → Sit Unit Room → ℝ}
    (h : data.CutRun places V W) (h0 : W 0 home < 3) :
    Tendsto (fun n => W n home) atTop (𝓝 (15 / 8)) := by
  have hF : home ∈ places := Finset.mem_insert_self _ _
  have hpos : ∀ n, 0 < W n home := fun n => h.pos n home hF
  -- a bound below 3 that the values never exceed
  set m := max (W 0 home) (15 / 8) with hm
  have hm3 : m < 3 := max_lt h0 (by norm_num)
  have hm1 : 15 / 8 ≤ m := le_max_right _ _
  have hfac : ∀ w, 0 < w → w ≤ m → 0 ≤ 1 - (15 - 2 * w) * (3 - w) / (2 * (225 + w ^ 2)) ∧
      1 - (15 - 2 * w) * (3 - w) / (2 * (225 + w ^ 2)) ≤ 1 - 9 * (3 - m) / 468 := by
    intro w hw hwm
    have h1 : 0 < 2 * (225 + w ^ 2) := by positivity
    have h2 : w < 3 := hwm.trans_lt hm3
    constructor
    · rw [sub_nonneg, div_le_one h1]
      nlinarith
    · refine sub_le_sub_left ?_ 1
      rw [div_le_div_iff₀ (by norm_num) h1]
      nlinarith [mul_nonneg (sub_nonneg.2 h2.le) hw.le, mul_nonneg (sub_nonneg.2 hwm) hw.le,
        mul_nonneg (sub_nonneg.2 hm3.le) hw.le,
        mul_nonneg (sub_nonneg.2 hm3.le) (sub_nonneg.2 h2.le)]
  have hle : ∀ n, W n home ≤ m := fun n => by
    induction n with
    | zero => exact le_max_left _ _
    | succ n ih =>
      obtain ⟨f1, f2⟩ := hfac _ (hpos n) ih
      have e := oneMore_low (W n home)
      rw [← cut_step h n] at e
      rcases le_total (W n home) (15 / 8) with h3 | h3
      · nlinarith
      · have : 9 * (3 - m) / 468 ≥ 0 := by
          have := sub_nonneg.2 hm3.le
          positivity
        nlinarith
  refine tendsto_of_factor (q := 1 - 9 * (3 - m) / 468) ?_ ?_ fun n => ?_
  · have : 9 * (3 - m) / 468 ≤ 1 := by
      rw [div_le_one (by norm_num)]
      linarith
    linarith
  · have : 0 < 9 * (3 - m) / 468 := div_pos (mul_pos (by norm_num) (sub_pos.2 hm3)) (by norm_num)
    linarith
  · obtain ⟨f1, f2⟩ := hfac _ (hpos n) (hle n)
    show |W (n + 1) home - 15 / 8| ≤ _
    rw [cut_step h n, oneMore_low, abs_mul, abs_of_nonneg f1]
    exact mul_le_mul_of_nonneg_right f2 (abs_nonneg _)

/-- **A greater value at the cut leads to the consistent policy with the least long-term power.**

* `V`, `W`, `h`: the numbers of the plays that are cut off
* `h0`: at the cut `V_L` is more than 3 in the room

The result is that `V_L` in the room tends to `15/2`. -/
theorem cut_high {V : ℕ → Unit → Sit Unit Room → ℝ} {W : ℕ → Sit Unit Room → ℝ}
    (h : data.CutRun places V W) (h0 : 3 < W 0 home) :
    Tendsto (fun n => W n home) atTop (𝓝 (15 / 2)) := by
  -- two bounds that the values never leave
  set m := min (W 0 home) (15 / 2) with hm
  set b := max (W 0 home) (15 / 2) with hb
  have hm3 : 3 < m := lt_min h0 (by norm_num)
  have hm1 : m ≤ 15 / 2 := min_le_right _ _
  have hb1 : 15 / 2 ≤ b := le_max_right _ _
  have hfac : ∀ w, m ≤ w → w ≤ b → 0 ≤ 1 - (w - 3) * (8 * w - 15) / (8 * (225 + w ^ 2)) ∧
      1 - (w - 3) * (8 * w - 15) / (8 * (225 + w ^ 2)) ≤
        1 - 9 * (m - 3) / (8 * (225 + b ^ 2)) := by
    intro w hw hwb
    have h1 : 0 < 8 * (225 + w ^ 2) := by positivity
    have h2 : 3 < w := hm3.trans_le hw
    constructor
    · rw [sub_nonneg, div_le_one h1]
      nlinarith
    · refine sub_le_sub_left (div_le_div₀ ?_ ?_ h1 ?_) 1
      · nlinarith
      · nlinarith
      · have : w ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by linarith) hwb 2
        linarith
  have hin : ∀ n, m ≤ W n home ∧ W n home ≤ b := fun n => by
    induction n with
    | zero => exact ⟨min_le_left _ _, le_max_left _ _⟩
    | succ n ih =>
      obtain ⟨f1, f2⟩ := hfac _ ih.1 ih.2
      have e := oneMore_high (W n home)
      rw [← cut_step h n] at e
      have f3 : 1 - (W n home - 3) * (8 * W n home - 15) / (8 * (225 + W n home ^ 2)) ≤ 1 := by
        refine sub_le_self _ (div_nonneg (mul_nonneg ?_ ?_) (by positivity)) <;> linarith [ih.1]
      rcases le_total (W n home) (15 / 2) with h3 | h3
      · constructor <;> nlinarith [ih.1, ih.2]
      · constructor <;> nlinarith [ih.1, ih.2]
  have hq : 0 < 9 * (m - 3) / (8 * (225 + b ^ 2)) :=
    div_pos (mul_pos (by norm_num) (sub_pos.2 hm3)) (by positivity)
  refine tendsto_of_factor (q := 1 - 9 * (m - 3) / (8 * (225 + b ^ 2))) ?_ (by linarith) fun n => ?_
  · obtain ⟨f1, f2⟩ := hfac _ (hin 0).1 (hin 0).2
    exact f1.trans f2
  · obtain ⟨f1, f2⟩ := hfac _ (hin n).1 (hin n).2
    show |W (n + 1) home - 15 / 2| ≤ _
    rw [cut_step h n, oneMore_high, abs_mul, abs_of_nonneg f1]
    exact mul_le_mul_of_nonneg_right f2 (abs_nonneg _)

/-- **The policy in the middle belongs to one assumption at the cut only.**

* `V`, `W`, `h`: the numbers of the plays that are cut off
* `h0`: at the cut `V_L` is 3 in the room
* `n`: the number of moves

The result is that `V_L` in the room is always 3. -/
theorem cut_middle {V : ℕ → Unit → Sit Unit Room → ℝ} {W : ℕ → Sit Unit Room → ℝ}
    (h : data.CutRun places V W) (h0 : W 0 home = 3) (n : ℕ) : W n home = 3 := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [cut_step h n, ih]
    norm_num [oneMore]

/-- **For every positive number that is assumed at the cut there are such plays.**

* `w`, `hw`: the number

The result is that there are numbers of plays that are cut off, with this number at the cut. -/
theorem cut_exists {w : ℝ} (hw : 0 < w) :
    ∃ V W, data.CutRun places V W ∧ W 0 home = w := by
  have hpos : ∀ n, 0 < oneMore^[n] w := fun n => by
    induction n with
    | zero => exact hw
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact oneMore_pos ih
  have no : ∀ {s : Sit Unit Room}, s ∈ places → ∀ μ, data.base.hand s ≠ some μ := by
    intro s hs μ hμ
    rcases Finset.mem_insert.1 hs with h | h
    · exact absurd ((hand_none true).symm.trans (h ▸ hμ)) (by simp)
    · exact absurd ((hand_none false).symm.trans ((Finset.mem_singleton.1 h) ▸ hμ)) (by simp)
  refine ⟨fun _ _ _ => 1, fun n => vals (oneMore^[n] w), ⟨fun _ _ _ _ => le_rfl, fun n s hs => ?_,
    fun n s hs μ hμ => absurd hμ (no hs μ), fun n s hs _ he => ?_, fun n ix up hs hm => ?_⟩, rfl⟩
  · rcases Finset.mem_insert.1 hs with h | h
    · exact h ▸ hpos n
    · exact (Finset.mem_singleton.1 h) ▸ (show (0 : ℝ) < 15 by norm_num)
  · rcases Finset.mem_insert.1 hs with h | h
    · rw [h] at he
      exact absurd (moves_home.2.symm.trans he) (by simp)
    · exact (Finset.mem_singleton.1 h) ▸ ⟨fun _ => rfl, rfl⟩
  · have e := eq_home hs hm
    cases e
    refine ⟨fun _ => (add_eq_left.2 Finset.sum_empty).symm, ?_⟩
    obtain ⟨r1, r2⟩ := rule_home (W := vals (oneMore^[n] w)) (hpos n) rfl
    refine Eq.trans ?_ (Fintype.sum_bool _).symm
    rw [lowAfter_home fun _ => rfl, lowAfter_home fun _ => rfl]
    show oneMore^[n + 1] w = data.ruleOf (vals (oneMore^[n] w)) home true *
        (3 / 16 + 13 / 16 * oneMore^[n] w) +
      data.ruleOf (vals (oneMore^[n] w)) home false * (3 / 16 + 13 / 16 * 15)
    rw [r1, r2, Function.iterate_succ_apply']
    rfl

end SafeAgents.OpenHier.EndlessExample

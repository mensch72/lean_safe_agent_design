import Trial.AxiomPool.Menus
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# The pool of axioms: volumes behind a channel (trial, for review)

In the published note the waypoints have volumes: a waypoint of volume `w` counts as `w` waypoints
of volume 1, as far as the exponent `ζ` allows. If the outcomes of a round pass a channel (they are
seen through a noisy instrument, or another agent acts on them), the volumes can pass it too: the
outcome `z` behind the channel `κ` gets the volume `∑_y w_y κ(z | y)`.

* `volume_jensen`: the count of one merged goal is at most the sum of the counts of its parts, for
  `ζ ≥ 1` (Jensen's inequality, since `(C, w) ↦ w (C/w)^ζ` is convex and homogeneous).
* `count_channel`, `power_channel`: **the note's metric never rises behind a channel** if `ζ ≥ 1`,
  the volumes go through the channel, and no outcome comes earlier behind it.
* `count_merge`, `not_power_channel`: for `0 < ζ < 1` this fails, already where two outcomes are
  merged of which one is out of reach.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `through`.
-/

namespace SafeAgents

namespace Pool

variable {Ω Ω' : Type}

/-- **the volumes behind a channel.**

* `[Fintype Ω]`: the outcomes before the channel are finitely many
* `Ω`, `Ω'`: the outcomes before and behind the channel (implicit)
* `κ`: the channel, `κ y z` being the probability of `z` after `y`
* `w`: the volumes before the channel
* `z`: an outcome behind it

The result is `∑_y w_y κ(z | y)`, a real. -/
noncomputable def through [Fintype Ω] (κ : Ω → Ω' → ℝ) (w : Ω → ℝ) (z : Ω') : ℝ :=
  ∑ y, w y * κ y z

/-- **merging goals does not raise the count** for `ζ ≥ 1`: with the shares `a_i` of goals of the
volumes `v_i` and the capabilities `c_i`, the merged goal of the volume `∑ a_i v_i` and the
capability `∑ a_i c_i` counts for at most `∑ a_i v_i^(1−ζ) c_i^ζ`.

* `s`: a finite set of indices
* `hζ`, `ha`, `hv`, `hc`: `1 ≤ ζ`; `∀ i ∈ s, 0 ≤ a i`; `∀ i ∈ s, 0 < v i`; `∀ i ∈ s, 0 ≤ c i`
* `ι`: the names of the goals (implicit), `s`: the finite set of them
* `ζ`: the exponent, with `hζ`: at least 1
* `a`: the shares, with `ha`: not negative
* `v`: the volumes, with `hv`: positive
* `c`: the capabilities, with `hc`: not negative

The result is the inequality. -/
theorem volume_jensen {ι : Type*} (s : Finset ι) {ζ : ℝ} (hζ : 1 ≤ ζ) {a v c : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hv : ∀ i ∈ s, 0 < v i) (hc : ∀ i ∈ s, 0 ≤ c i) :
    (∑ i ∈ s, a i * v i) ^ (1 - ζ) * (∑ i ∈ s, a i * c i) ^ ζ
      ≤ ∑ i ∈ s, a i * (v i ^ (1 - ζ) * c i ^ ζ) := by
  have hr : 0 ≤ ∑ i ∈ s, a i * (v i ^ (1 - ζ) * c i ^ ζ) := Finset.sum_nonneg fun i hi =>
    mul_nonneg (ha i hi)
      (mul_nonneg (Real.rpow_nonneg (hv i hi).le _) (Real.rpow_nonneg (hc i hi) _))
  rcases (Finset.sum_nonneg fun i hi => mul_nonneg (ha i hi) (hv i hi).le).eq_or_lt with h0 | h0
  · have h1 : ∀ i ∈ s, a i = 0 := fun i hi => by
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i hi =>
        mul_nonneg (ha i hi) (hv i hi).le).1 h0.symm i hi
      exact (mul_eq_zero.1 h2).resolve_right (hv i hi).ne'
    have h3 : ∑ i ∈ s, a i * c i = 0 := Finset.sum_eq_zero fun i hi => by rw [h1 i hi, zero_mul]
    rw [h3, Real.zero_rpow (by linarith), mul_zero]
    exact hr
  · set V := ∑ i ∈ s, a i * v i with hV
    have hj := Real.rpow_arith_mean_le_arith_mean_rpow s (fun i => a i * v i / V)
      (fun i => c i / v i)
      (fun i hi => div_nonneg (mul_nonneg (ha i hi) (hv i hi).le) h0.le)
      (by rw [← Finset.sum_div, ← hV, div_self h0.ne'])
      (fun i hi => div_nonneg (hc i hi) (hv i hi).le) hζ
    have e1 : ∑ i ∈ s, a i * v i / V * (c i / v i) = (∑ i ∈ s, a i * c i) / V := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i hi => by
        have := (hv i hi).ne'
        field_simp
    have e2 : ∑ i ∈ s, a i * v i / V * (c i / v i) ^ ζ
        = (∑ i ∈ s, a i * (v i ^ (1 - ζ) * c i ^ ζ)) / V := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i hi => by
        rw [Real.div_rpow (hc i hi) (hv i hi).le, Real.rpow_sub (hv i hi), Real.rpow_one]
        ring
    have hS : 0 ≤ ∑ i ∈ s, a i * c i := Finset.sum_nonneg fun i hi => mul_nonneg (ha i hi) (hc i hi)
    rw [e1, e2, Real.div_rpow hS h0.le] at hj
    have h4 := mul_le_mul_of_nonneg_left hj h0.le
    rw [mul_div_cancel₀ _ h0.ne'] at h4
    refine le_trans (le_of_eq ?_) h4
    rw [Real.rpow_sub h0, Real.rpow_one]
    ring

variable [Fintype Ω]

/-- volumes that go through a channel stay not negative.

* `Ω`, `Ω'`: the outcomes, finitely many; the new outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `h0`, `hw`: `∀ (y : Ω) (z : Ω'), 0 ≤ κ y z`; `∀ (y : Ω), 0 < w y`
* `κ`: the channel, with `h0`: not negative
* `w`: the volumes, with `hw`: positive
* `z`: an outcome behind the channel

The result is the inequality. -/
theorem through_nonneg {κ : Ω → Ω' → ℝ} (h0 : ∀ y z, 0 ≤ κ y z) {w : Ω → ℝ} (hw : ∀ y, 0 < w y)
    (z : Ω') : 0 ≤ through κ w z :=
  Finset.sum_nonneg fun y _ => mul_nonneg (hw y).le (h0 y z)

variable [Fintype Ω']

/-- **the note's count never rises behind a channel** if `ζ ≥ 1`, the volumes go through the channel
and no outcome comes earlier behind it.

* `Ω`, `Ω'`: the outcomes, the new outcomes (implicit)
* `[Fintype Ω]`, `[Fintype Ω']`: `Ω` is finite; `Ω'` is finite
* `hζ`, `h0`, `h1`, `hw`: `1 ≤ ζ`; `∀ (y : Ω) (z : Ω'), 0 ≤ κ y z`; `∀ (y : Ω), ∑ z, κ y z = 1`; `∀
  (y : Ω), 0 < w y`
* `ht`, `ht'`, `hl`, `hM`: `∀ (y : Ω), 0 ≤ t y`; `∀ (z : Ω'), 0 ≤ t' z`; `∀ (y : Ω) (z : Ω'), κ y z
  ≠ 0 → t' z ≤ t y`; `M.Ok`
* `ζ`: the exponent, with `hζ`: at least 1
* `κ`: the channel, with `h0`, `h1`: its rows are probability laws
* `w`: the volumes before the channel, with `hw`: positive
* `t`, `t'`: the discount factors before and behind it, with `ht`, `ht'`: not negative, and `hl`:
  where `z` can follow `y`, the factor of `z` is at most that of `y`
* `M`: the menu before the channel, with `hM`: its laws are probability laws

The result is the inequality between the counts. -/
theorem count_channel {ζ : ℝ} (hζ : 1 ≤ ζ) {κ : Ω → Ω' → ℝ} (h0 : ∀ y z, 0 ≤ κ y z)
    (h1 : ∀ y, ∑ z, κ y z = 1) {w t : Ω → ℝ} {t' : Ω' → ℝ} (hw : ∀ y, 0 < w y) (ht : ∀ y, 0 ≤ t y)
    (ht' : ∀ z, 0 ≤ t' z) (hl : ∀ y z, κ y z ≠ 0 → t' z ≤ t y) {M : Menu Ω} (hM : M.Ok) :
    goalCount ζ (stepGoals (through κ w) t') (M.garble κ) ≤ goalCount ζ (stepGoals w t) M := by
  have hz : 0 ≤ ζ := zero_le_one.trans hζ
  rw [goalCount_step ζ _ ht' (hM.garble h0 h1), goalCount_step ζ w ht hM]
  refine add_le_add le_rfl ?_
  have hc : ∀ y, 0 ≤ t y * M.reach y := fun y => mul_nonneg (ht y) (Menu.reach_nonneg hM y)
  have key : ∀ z, through κ w z ^ (1 - ζ) * (t' z * (M.garble κ).reach z) ^ ζ
      ≤ ∑ y, κ y z * (w y ^ (1 - ζ) * (t y * M.reach y) ^ ζ) := fun z => by
    have h2 : t' z * (M.garble κ).reach z ≤ ∑ y, κ y z * (t y * M.reach y) := by
      obtain ⟨i, hi⟩ := (M.garble κ).exists_reach z
      rw [hi]
      show t' z * ∑ y, M.law i y * κ y z ≤ _
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hk : κ y z = 0
      · rw [hk]; simp
      · have h3 := mul_le_mul (hl y z hk) (M.le_reach y i) ((hM i).1 y) (ht y)
        calc t' z * (M.law i y * κ y z) = κ y z * (t' z * M.law i y) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h3 (h0 y z)
    have h4 : 0 ≤ t' z * (M.garble κ).reach z :=
      mul_nonneg (ht' z) (Menu.reach_nonneg (hM.garble h0 h1) z)
    have h5 := volume_jensen Finset.univ hζ (a := fun y => κ y z) (v := w)
      (c := fun y => t y * M.reach y) (fun y _ => h0 y z) (fun y _ => hw y) fun y _ => hc y
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h4 h2 hz)
      (Real.rpow_nonneg (through_nonneg h0 hw z) _)).trans (le_trans (le_of_eq ?_) h5)
    rw [through]
    simp only [mul_comm]
  refine (Finset.sum_le_sum fun z _ => key z).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => by rw [← Finset.sum_mul, h1, one_mul]

omit [Fintype Ω'] in
/-- the note's count is at least 1 also where some volumes are zero.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hw`, `ht`, `hM`: `∀ (y : Ω), 0 ≤ w y`; `∀ (y : Ω), 0 ≤ t y`; `M.Ok`
* `ζ`: the exponent
* `w`: the volumes, with `hw`: not negative
* `t`: the discount factors, with `ht`: not negative
* `M`: the menu, with `hM`: its laws are probability laws

The result is the inequality. -/
theorem one_le_count_of_nonneg (ζ : ℝ) {w t : Ω → ℝ} (hw : ∀ y, 0 ≤ w y)
    (ht : ∀ y, 0 ≤ t y) {M : Menu Ω} (hM : M.Ok) : 1 ≤ goalCount ζ (stepGoals w t) M := by
  rw [goalCount_step ζ w ht hM]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun y _ => mul_nonneg (Real.rpow_nonneg (hw y) _)
    (Real.rpow_nonneg (mul_nonneg (ht y) (Menu.reach_nonneg hM y)) _))

/-- **the note's metric never rises behind a channel** if `ζ ≥ 1`, the volumes go through the
channel and no outcome comes earlier behind it.

* `Ω`, `Ω'`: the outcomes, the new outcomes (implicit)
* `[Fintype Ω]`, `[Fintype Ω']`: `Ω` is finite; `Ω'` is finite
* `hζ`, `h0`, `h1`, `hw`: `1 ≤ ζ`; `∀ (y : Ω) (z : Ω'), 0 ≤ κ y z`; `∀ (y : Ω), ∑ z, κ y z = 1`; `∀
  (y : Ω), 0 < w y`
* `ht`, `ht'`, `hl`, `hM`: `∀ (y : Ω), 0 ≤ t y`; `∀ (z : Ω'), 0 ≤ t' z`; `∀ (y : Ω) (z : Ω'), κ y z
  ≠ 0 → t' z ≤ t y`; `M.Ok`
* `ζ`: the exponent, with `hζ`: at least 1
* `κ`: the channel, with `h0`, `h1`: its rows are probability laws
* `w`: the volumes before the channel, with `hw`: positive
* `t`, `t'`: the discount factors before and behind it, with `ht`, `ht'`: not negative, and `hl`:
  where `z` can follow `y`, the factor of `z` is at most that of `y`
* `M`: the menu before the channel, with `hM`: its laws are probability laws

The result is the inequality between the powers. -/
theorem power_channel {ζ : ℝ} (hζ : 1 ≤ ζ) {κ : Ω → Ω' → ℝ} (h0 : ∀ y z, 0 ≤ κ y z)
    (h1 : ∀ y, ∑ z, κ y z = 1) {w t : Ω → ℝ} {t' : Ω' → ℝ} (hw : ∀ y, 0 < w y) (ht : ∀ y, 0 ≤ t y)
    (ht' : ∀ z, 0 ≤ t' z) (hl : ∀ y z, κ y z ≠ 0 → t' z ≤ t y) {M : Menu Ω} (hM : M.Ok) :
    noteMenu ζ (through κ w) t' (M.garble κ) ≤ noteMenu ζ w t M :=
  (goalPower_le_iff (zero_lt_one.trans_le hζ)
    (zero_lt_one.trans_le (one_le_count_of_nonneg ζ (through_nonneg h0 hw) ht' (hM.garble h0 h1)))
    (zero_lt_one.trans_le (one_le_goalCount_step ζ hw ht hM))).2
    (count_channel hζ h0 h1 hw ht ht' hl hM)

/-! ### Exponents below 1 -/

/-- the menu of the example: the one option leads to `true` for sure. -/
noncomputable def sureTrue : Menu Bool := Menu.single fun y => if y then 1 else 0

/-- the example is a menu.

The result is the property. -/
theorem sureTrue_ok : sureTrue.Ok :=
  Menu.ok_single (fun y => by split_ifs <;> norm_num) (by simp)

/-- the channel of the example: both outcomes are merged into one. -/
def merge : Bool → Unit → ℝ := fun _ _ => 1

/-- **the counts of the example**: 2 before the two outcomes of volume 1 are merged, and
`1 + 2^(1−ζ)` after.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result is the pair of equations. -/
theorem count_merge {ζ : ℝ} (hζ : 0 < ζ) :
    goalCount ζ (stepGoals (fun _ => 1) fun _ => 1) sureTrue = 2 ∧
      goalCount ζ (stepGoals (through merge fun _ => 1) fun _ => 1) (sureTrue.garble merge)
        = 1 + 2 ^ (1 - ζ) := by
  have hr : ∀ y, sureTrue.reach y = if y then 1 else 0 := fun y =>
    le_antisymm (Menu.reach_le fun _ => le_rfl) (sureTrue.le_reach y ())
  have hr' : (sureTrue.garble merge).reach () = 1 := by
    have h : ∀ i, (sureTrue.garble merge).law i () = 1 := fun i => by
      show ∑ y : Bool, (if y then (1 : ℝ) else 0) * 1 = 1
      simp
    exact le_antisymm (Menu.reach_le fun i => (h i).le) ((h ()).symm.le.trans
      ((sureTrue.garble merge).le_reach () ()))
  constructor
  · rw [goalCount_step ζ _ (fun _ => zero_le_one) sureTrue_ok]
    simp only [hr, Fintype.sum_bool, Real.one_rpow, one_mul]
    simp [Real.zero_rpow hζ.ne']
    norm_num
  · rw [goalCount_step ζ _ (fun _ => zero_le_one)
      (sureTrue_ok.garble (κ := merge) (fun _ _ => zero_le_one) fun _ => by simp [merge])]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    show 1 + through merge (fun _ => 1) () ^ (1 - ζ) *
      (1 * (sureTrue.garble merge).reach ()) ^ ζ = _
    rw [hr', one_mul, Real.one_rpow, mul_one]
    simp [through, merge]

/-- **for exponents below 1 the metric can rise behind a channel.**

* `h0`, `h1`: `0 < ζ`; `ζ < 1`
* `ζ`: the exponent, with `h0`, `h1`: between 0 and 1

The result is the strict inequality of the example. -/
theorem not_power_channel {ζ : ℝ} (h0 : 0 < ζ) (h1 : ζ < 1) :
    noteMenu ζ (fun _ => 1) (fun _ => 1) sureTrue
      < noteMenu ζ (through merge fun _ => 1) (fun _ => 1) (sureTrue.garble merge) := by
  obtain ⟨e1, e2⟩ := count_merge h0
  have h2 : (1 : ℝ) < 2 ^ (1 - ζ) := Real.one_lt_rpow one_lt_two (by linarith)
  refine not_le.1 fun h => ?_
  have h3 := (goalPower_le_iff h0 (by rw [e2]; positivity) (by rw [e1]; positivity)).1 h
  rw [e1, e2] at h3
  linarith

end Pool

end SafeAgents

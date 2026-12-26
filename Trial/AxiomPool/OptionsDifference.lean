import Trial.AxiomPool.OptionsWidths

/-!
# When the note's metric counts only what the choice changes (trial, for review)

`AxiomDifference` (`OptionsWidths.lean`) says that power reads only the widths, the greatest minus
the least chance of each outcome. Here is the exact condition for the metric of the published note
on one menu, for goals that read the landing only: it holds exactly if there are two outcomes, `ζ =
1`, and both outcomes are equally far in time (`note_difference_iff`). The volumes do not matter.

With three outcomes it fails, also for `ζ = 1`. Take three options, one per outcome. In the first
menu an option gives its own outcome the chance 2/3 and each other one 1/6; in the second it gives
its own outcome the chance 0 and each other one 1/2. All widths are 1/2 in both menus. But the
greatest chances add up to 2 in the first and to 3/2 in the second, so the first gives more power
(`tilt_width`, `tilt_reach`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definition for
review: `tilt`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births

namespace Pool

variable {Ω : Type}

/-- **Three options, each tilted towards or away from an outcome of its own.**

* `Ω`: the outcomes (implicit)
* `e`: the three outcomes
* `a`: how much more chance an option gives its own outcome; negative for less
* `b`: the chance that it gives each of the two others

The result is the menu; its options are laws if `a + 3 b = 1`, `b ≥ 0` and `a + b ≥ 0`. -/
noncomputable abbrev tilt (e : Fin 3 → Ω) (a b : ℝ) : Menu Ω where
  Opt := Fin 3
  law i y := a * sureOf (e i) y + b * ∑ k, sureOf (e k) y

/-- each of the three numbers differs from the next. The argument is the number `k`; the result is
the inequality.

* `k`: the outcome by its number -/
theorem next_ne (k : Fin 3) : k ≠ k + 1 := by revert k; decide

/-- the law of an option on the three outcomes.

* `Ω`: the outcomes, at least two (implicit)
* `he`: `Function.Injective e`
* `e`: the outcomes (implicit), with `he`: they differ
* `a`, `b`: as in `tilt`
* `i`, `k`: the option, and the outcome by its number

The result is the equation. -/
theorem tilt_law {e : Fin 3 → Ω} (he : Function.Injective e) (a b : ℝ) (i k : Fin 3) :
    (tilt e a b).law i (e k) = (if k = i then a else 0) + b := by
  have h : ∀ j, sureOf (e j) (e k) = if k = j then 1 else 0 := fun j => by
    by_cases hj : k = j
    · rw [hj, sureOf_self, ite_eq_left rfl]
    · rw [sureOf_ne fun h => hj (he h), ite_eq_right hj]
  show a * sureOf (e i) (e k) + b * ∑ j, sureOf (e j) (e k) = _
  simp only [h, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_one, mul_ite, mul_zero]

/-- every other outcome has the chance 0.

* `Ω`: the outcomes, at least two (implicit)
* `hy`: `y ∉ Set.range e`
* `e`: the outcomes (implicit)
* `a`, `b`: as in `tilt`
* `i`: the option
* `y`: an outcome (implicit), with `hy`: none of the three

The result is the equation. -/
theorem tilt_other {e : Fin 3 → Ω} (a b : ℝ) (i : Fin 3) {y : Ω} (hy : y ∉ Set.range e) :
    (tilt e a b).law i y = 0 := by
  have h : ∀ j, sureOf (e j) y = 0 := fun j => sureOf_ne fun h => hy ⟨j, h.symm⟩
  show a * sureOf (e i) y + b * ∑ j, sureOf (e j) y = _
  simp only [h, Finset.sum_const_zero, mul_zero, add_zero]

/-- the greatest chance of each of the three outcomes.

* `Ω`: the outcomes, at least two (implicit)
* `he`: `Function.Injective e`
* `e`: the outcomes (implicit), with `he`: they differ
* `a`, `b`: as in `tilt`
* `k`: the outcome by its number

The result is the equation. -/
theorem tilt_reach {e : Fin 3 → Ω} (he : Function.Injective e) (a b : ℝ) (k : Fin 3) :
    (tilt e a b).reach (e k) = max a 0 + b := by
  refine le_antisymm (Menu.reach_le fun i => ?_) ?_
  · rw [tilt_law he]
    split_ifs
    · exact add_le_add_left (le_max_left _ _) _
    · exact add_le_add_left (le_max_right _ _) _
  · have h1 := (tilt e a b).le_reach (e k) k
    have h2 := (tilt e a b).le_reach (e k) (k + 1)
    rw [tilt_law he, ite_eq_left rfl] at h1
    rw [tilt_law he, ite_eq_right (next_ne k), zero_add] at h2
    rcases le_total a 0 with h | h
    · rwa [max_eq_right h, zero_add]
    · rwa [max_eq_left h]

/-- the greatest chance of every other outcome is 0.

* `Ω`: the outcomes, at least two (implicit)
* `hy`: `y ∉ Set.range e`
* `e`: the outcomes (implicit)
* `a`, `b`: as in `tilt`
* `y`: an outcome (implicit), with `hy`: none of the three

The result is the equation. -/
theorem tilt_reach_other {e : Fin 3 → Ω} (a b : ℝ) {y : Ω} (hy : y ∉ Set.range e) :
    (tilt e a b).reach y = 0 := by
  obtain ⟨i, hi⟩ := (tilt e a b).exists_reach y
  rw [hi]
  exact tilt_other a b i hy

/-- **the width of each of the three outcomes is the size of the tilt**, whatever its direction, and
every other width is 0.

* `Ω`: the outcomes, at least two (implicit)
* `he`: `Function.Injective e`
* `e`: the outcomes (implicit), with `he`: they differ
* `a`, `b`: as in `tilt`

The result is the pair of the two statements. -/
theorem tilt_width {e : Fin 3 → Ω} (he : Function.Injective e) (a b : ℝ) :
    (∀ k, (tilt e a b).width (e k) = |a|) ∧ ∀ y ∉ Set.range e, (tilt e a b).width y = 0 := by
  have low : ∀ y, (∃ i, ∀ j, (tilt e a b).law i y ≤ (tilt e a b).law j y ∧
      (Finset.univ.inf' Finset.univ_nonempty fun j => (tilt e a b).law j y) =
        (tilt e a b).law i y) := fun y => by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty
      fun j => (tilt e a b).law j y
    exact ⟨i, fun j => ⟨hi ▸ Finset.inf'_le _ (Finset.mem_univ j), hi⟩⟩
  refine ⟨fun k => ?_, fun y hy => ?_⟩
  · obtain ⟨i, hi⟩ := low (e k)
    have h1 := (hi k).1
    have h2 := (hi (k + 1)).1
    have h0 : k ≠ k + 1 := next_ne k
    rw [Menu.width, tilt_reach he, (hi k).2]
    rw [tilt_law he, tilt_law he, ite_eq_left (rfl : k = k)] at h1
    rw [tilt_law he, tilt_law he, ite_eq_right h0] at h2
    rw [tilt_law he]
    split_ifs at h1 h2 ⊢ with h
    · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]
      ring
  · obtain ⟨i, hi⟩ := low y
    rw [Menu.width, tilt_reach_other a b hy, (hi i).2, tilt_other a b i hy, sub_zero]

variable [Fintype Ω]

/-- the options of such a menu are probability laws.

* `Ω`: the outcomes, at least two (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `h0`, `h1`, `h2`, `he`: `0 ≤ b`; `0 ≤ a + b`; `a + 3 * b = 1`; `Function.Injective e`
* `e`: the outcomes, with `he`: they differ
* `a`, `b`: as in `tilt` (implicit), with `h0`, `h1`: no chance is negative, and `h2`: the chances
  add up to 1

The result is the property. -/
theorem tilt_ok {e : Fin 3 → Ω} {a b : ℝ} (h0 : 0 ≤ b) (h1 : 0 ≤ a + b) (h2 : a + 3 * b = 1)
    (he : Function.Injective e) : (tilt e a b).Ok := fun i => by
  constructor
  · intro y
    by_cases hy : y ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hy
      rw [tilt_law he]
      split_ifs <;> linarith
    · exact (tilt_other a b i hy).ge
  · rw [← Fintype.sum_of_injective e he (fun k => (tilt e a b).law i (e k)) _
      (fun y hy => tilt_other a b i hy) fun _ => rfl]
    calc ∑ k, (tilt e a b).law i (e k) = ∑ k, ((if k = i then a else 0) + b) :=
          Finset.sum_congr rfl fun k _ => tilt_law he a b i k
      _ = 1 := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        linarith

/-- **with three or more outcomes the note's metric does not count only what the choice changes.**

* `[Fintype Ω]`: `Ω` is finite
* `h`, `hζ`, `hw`, `ht`: `2 < Fintype.card Ω`; `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 < t y ∧
  t y ≤ 1`
* `Ω`: the outcomes, with `h`: at least three
* `ζ`: the exponent, with `hζ`: positive
* `w`: the volumes, with `hw`: positive
* `t`: the discount factors, with `ht`: positive and at most 1

The result is the negation of the axiom. -/
theorem note_not_difference (h : 2 < Fintype.card Ω) {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ}
    (hw : ∀ y, 0 < w y) (ht : ∀ y, 0 < t y ∧ t y ≤ 1) : ¬ AxiomDifference (noteMenu ζ w t) := by
  intro H
  have : Nontrivial Ω := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨rfl, hτ⟩ := note_difference hζ hw ht H
  obtain ⟨e, he⟩ : ∃ e : Fin 3 → Ω, Function.Injective e := by
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 3) (β := Ω)
      (by rw [Fintype.card_fin]; exact h)
    exact ⟨f, f.injective⟩
  have ok1 : (tilt e (1 / 2) (1 / 6)).Ok :=
    tilt_ok (by norm_num) (by norm_num) (by norm_num) he
  have ok2 : (tilt e (-(1 / 2)) (1 / 2)).Ok :=
    tilt_ok (by norm_num) (by norm_num) (by norm_num) he
  have hW : ∀ y, (tilt e (1 / 2) (1 / 6)).width y ≤ (tilt e (-(1 / 2)) (1 / 2)).width y :=
    fun y => by
      by_cases hy : y ∈ Set.range e
      · obtain ⟨k, rfl⟩ := hy
        rw [(tilt_width he _ _).1, (tilt_width he _ _).1, abs_neg]
      · rw [(tilt_width he _ _).2 y hy, (tilt_width he _ _).2 y hy]
  have ht' : ∀ y, 0 ≤ t y ∧ t y ≤ 1 := fun y => ⟨(ht y).1.le, (ht y).2⟩
  have h1 := (options_le_iff one_pos (stepGoals_ok hw ht') (options_stays_step w t) ok1 ok2).1
    (H _ _ ok1 ok2 hW)
  have count : ∀ a b : ℝ, (tilt e a b).Ok →
      goalCount 1 (stepGoals w t) (tilt e a b) = 1 + t (e 0) * (3 * (max a 0 + b)) := by
    intro a b hok
    rw [goalCount_step 1 w (fun y => (ht y).1.le) hok]
    simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one]
    rw [Finset.sum_congr rfl fun y _ => by rw [hτ y (e 0)], ← Finset.mul_sum,
      ← Fintype.sum_of_injective e he (fun k => (tilt e a b).reach (e k)) _
        (fun y hy => tilt_reach_other a b hy) fun _ => rfl]
    simp only [tilt_reach he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rfl
  rw [count _ _ ok1, count _ _ ok2, max_eq_left (by norm_num), max_eq_right (by norm_num)] at h1
  have h3 := (ht (e 0)).1
  linarith

/-- **The note's metric counts only what the choice changes exactly for two outcomes, `ζ = 1` and
equal times.**

* `[Fintype Ω]`, `[Nontrivial Ω]`: `Ω` is finite; `Ω` has at least two elements
* `hζ`, `hw`, `ht`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 < t y ∧ t y ≤ 1`
* `Ω`: the outcomes, at least two
* `ζ`: the exponent, with `hζ`: positive
* `w`: the volumes, with `hw`: positive
* `t`: the discount factors, with `ht`: positive and at most 1

The result is the equivalence. -/
theorem note_difference_iff [Nontrivial Ω] {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y)
    (ht : ∀ y, 0 < t y ∧ t y ≤ 1) :
    AxiomDifference (noteMenu ζ w t) ↔ Fintype.card Ω = 2 ∧ ζ = 1 ∧ ∀ y z, t y = t z := by
  constructor
  · intro H
    refine ⟨?_, note_difference hζ hw ht H⟩
    by_contra h
    have h1 : 1 < Fintype.card Ω := Fintype.one_lt_card
    exact note_not_difference (by omega) hζ hw ht H
  · rintro ⟨h2, rfl, hτ⟩ M L hM hL h
    classical
    obtain ⟨y, z, hyz, hu⟩ := Finset.card_eq_two.1 h2
    have sum : ∀ f : Ω → ℝ, ∑ ω, f ω = f y + f z := fun f => by rw [hu, Finset.sum_pair hyz]
    have ht' : ∀ y, 0 ≤ t y ∧ t y ≤ 1 := fun y => ⟨(ht y).1.le, (ht y).2⟩
    have key : ∀ {K : Menu Ω}, K.Ok →
        goalCount 1 (stepGoals w t) K = 1 + t y * (1 + K.width y) := fun {K} hK => by
      have hs : ∀ i, K.law i z = 1 - K.law i y := fun i => by
        have h1 := (hK i).2
        rw [sum] at h1
        linarith
      have hf : (Finset.univ.inf' Finset.univ_nonempty fun i => K.law i y) = 1 - K.reach z := by
        refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ => ?_)
        · obtain ⟨i, hi⟩ := K.exists_reach z
          rw [hi, hs i, sub_sub_cancel]
          exact Finset.inf'_le (f := fun i => K.law i y) (Finset.mem_univ i)
        · linarith [K.le_reach z i, hs i]
      rw [goalCount_step 1 w (fun y => (ht y).1.le) hK, sum, Menu.width, hf, hτ z y]
      simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one]
      ring
    refine (options_le_iff one_pos (stepGoals_ok hw ht') (options_stays_step _ _) hM hL).2 ?_
    rw [key hM, key hL]
    have h3 := mul_le_mul_of_nonneg_left (h y) (ht y).1.le
    linarith

end Pool

end SafeAgents

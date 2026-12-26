import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Order.Monotone
import Trial.Power.RandNeeded

/-!
# Trial: lots over random times, and the values that random waits can give

For the rules for one move on random times (`RandTime`). The two facts serve the proof that with
random times two chance moves are one (`RandNeededCuts.lean`):

* **a finite lot over random times is a random time** (`exists_mixture`), and under (L7) and the
  clause of (L2) on chance before a wait, the value of a sure move whose random time is a lot is
  the value of the chance move that draws the values (`valueSure_mixture`);
* **the values of the sure moves to one later value fill an interval** (`exists_valueSure_eq`).
  Otherwise the value of a lot between two of them would jump, as a function of the probability; by
  the first fact it would then jump at every point of an interval. But a monotone function jumps at
  countably many points only.

**Status**: every theorem is proved in Lean, with the standard axioms only; no new definition.
-/

namespace SafeAgents

open MeasureTheory Set
open scoped ENNReal

namespace WholeLow

open RandTime

variable {R : MoveRule RandTime}

/-! ### Lots over random times -/

/-- two random times with the same chances are the same.

* `d`, `d'`: the random times (implicit)
* `h`: every measurable set of times has the same chance

The result is `d = d'`. -/
theorem randTime_ext {d d' : RandTime}
    (h : ∀ A, MeasurableSet A → (d.law A).toReal = (d'.law A).toReal) : d = d' :=
  RandTime.ext (Measure.ext fun A hA =>
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 (h A hA))

/-- **A finite lot over random times is a random time.**

* `hν`: `ν.IsProb`
* `ν`: the lot (implicit), with `hν`: it is a probability

The result is a random time whose chances are the means of the chances. -/
theorem exists_mixture {ν : Meas ℝ RandTime} (hν : ν.IsProb) : ∃ d : RandTime,
    ∀ A, MeasurableSet A → (d.law A).toReal = ν.expect fun e => (e.law A).toReal := by
  obtain ⟨m, hm⟩ : ∃ m : Measure ℝ, m = ∑ e ∈ ν.support, ENNReal.ofReal (ν e) • e.law := ⟨_, rfl⟩
  have key : ∀ A, m A = ENNReal.ofReal (ν.expect fun e => (e.law A).toReal) := fun A => by
    rw [hm, _root_.sum_apply, Meas.expect, Finsupp.sum, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [_root_.smul_apply, smul_eq_mul, smul_eq_mul, ENNReal.ofReal_mul (hν.1 e),
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · exact fun e _ => mul_nonneg (hν.1 e) ENNReal.toReal_nonneg
  refine ⟨⟨m, ?_, ?_⟩, fun A _ => ?_⟩
  · rw [key, show (fun e : RandTime => (e.law (Iio 0)).toReal) = fun _ => 0 from
      funext fun e => by rw [e.nonneg, ENNReal.toReal_zero], expect_const_prob hν,
      ENNReal.ofReal_zero]
  · rw [key, show (fun e : RandTime => (e.law univ).toReal) = fun _ => 1 from
      funext fun e => by rw [e.mass, ENNReal.toReal_one], expect_const_prob hν, ENNReal.ofReal_one]
  · have hn : 0 ≤ ν.expect fun e => (e.law A).toReal :=
      Finset.sum_nonneg fun e _ => mul_nonneg (hν.1 e) ENNReal.toReal_nonneg
    show (m A).toReal = _
    rw [key, ENNReal.toReal_ofReal hn]

/-- **The value of a lot over waits is the value of the chance move that draws the values**: a sure
move whose random time is a lot over random times.

* `h3`, `h7`, `hν`: `WholeLow.AxiomChanceBefore R`; `WholeLow.AxiomLawOnly R`; `ν.IsProb`
* `hd`: `∀ (A : Set ℝ), MeasurableSet A → (d.law A).toReal = ν.expect fun e ↦ (e.law A).toReal`
* `R`: the rule (implicit), with `h3`: chance may be resolved before a wait, `h7`: only the joint
  law counts
* `p`, `x`: the present power and the later value
* `ν`: the lot (implicit), with `hν`: it is a probability
* `d`: the random time of the lot (implicit), with `hd`

The result is the equation. -/
theorem valueSure_mixture (h3 : AxiomChanceBefore R) (h7 : AxiomLawOnly R) (p x : ℝ)
    {ν : Meas ℝ RandTime} (hν : ν.IsProb) {d : RandTime}
    (hd : ∀ A, MeasurableSet A → (d.law A).toReal = ν.expect fun e => (e.law A).toReal) :
    valueSure R p d x = valueChance R p (Meas.map (fun e => valueSure R p e x) ν) := by
  have m1 : IsMoveLaw (Meas.pure (d, x)) := isMoveLaw_pure (RandTime.zero_le d) x
  have m2 : IsMoveLaw (Meas.map (fun e : RandTime => (e, x)) ν) :=
    ⟨hν.map _, fun _ _ => RandTime.zero_le _⟩
  have e := (h7 p _ _ m1 m2 (Measure.ext fun B hB => ?_)).trans (h3 p _ m2)
  · rw [Meas.map_map] at e
    exact e
  · have hφ : ∀ x : ℝ, Measurable fun t : ℝ => (t, x) := fun x => by fun_prop
    have fin : ∀ l : Meas ℝ (RandTime × ℝ), timeLaw l B ≠ ∞ := fun l => by
      rw [timeLaw, Finsupp.sum, _root_.sum_apply]
      refine ENNReal.sum_ne_top.2 fun m _ => ?_
      rw [_root_.smul_apply, Measure.map_apply (hφ _) hB]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    have key : ∀ l : Meas ℝ (RandTime × ℝ), IsMoveLaw l → (timeLaw l B).toReal =
        l.expect fun m => (m.1.law ((fun t : ℝ => (t, m.2)) ⁻¹' B)).toReal := fun l hl => by
      have k := integral_timeLaw_kernel (K := B.indicator fun _ => (1 : ℝ))
        (measurable_const.indicator hB) (fun y => ⟨1, fun t _ => by
          rw [abs_le]
          by_cases ht : (t, y) ∈ B
          · rw [indicator_of_mem ht]
            constructor <;> norm_num
          · rw [indicator_of_notMem ht]
            constructor <;> norm_num⟩) hl.prob.1
      rw [integral_indicator_const _ hB, smul_eq_mul, mul_one] at k
      refine k.trans (Meas.expect_congr fun m _ => ?_)
      have k2 := integral_indicator_const (μ := m.1.law) (1 : ℝ) (hφ m.2 hB)
      rw [smul_eq_mul, mul_one] at k2
      exact k2
    refine (ENNReal.toReal_eq_toReal_iff' (fin _) (fin _)).1 ?_
    rw [key _ m1, key _ m2, Meas.expect_pure, Meas.expect_map]
    exact hd _ (hφ x hB)

/-! ### Chance moves are strictly increasing in every value -/

/-- raising one value of a chance move without a wait raises its value.

* `h5`, `hr`, `hu`: `WholeLow.AxiomMonoLater R`; `0 < r`; `u < u'`
* `R`: the rule (implicit), with `h5`: (L4) in the later values
* `ρ`: the rest of the law (implicit)
* `r`: the probability of the value (implicit), with `hr`: positive
* `u`, `u'`: the two values (implicit), with `hu`: `u < u'`
* `h`, `h'`: both laws are probabilities

The result is the strict inequality. -/
theorem valueChance_lt (h5 : AxiomMonoLater R) {ρ : Meas ℝ ℝ} {r : ℝ} (hr : 0 < r) {u u' : ℝ}
    (hu : u < u') (h : (ρ + r • Meas.pure u).IsProb) (h' : (ρ + r • Meas.pure u').IsProb) :
    valueChance R 0 (ρ + r • Meas.pure u) < valueChance R 0 (ρ + r • Meas.pure u') := by
  have e : ∀ z : ℝ, afterWait (0 : RandTime) (ρ + r • Meas.pure z) =
      afterWait 0 ρ + r • Meas.pure ((0 : RandTime), z) := fun z => by
    rw [afterWait, Meas.map, Finsupp.mapDomain_add, Finsupp.mapDomain_smul]
    congr 2
    exact map_pure _ z
  have k := h5 0 (afterWait 0 ρ) r 0 u u' hr hu
  rw [← e, ← e] at k
  exact k (isMoveLaw_afterWait le_rfl h) (isMoveLaw_afterWait le_rfl h')

/-! ### The values of a sure move fill an interval -/

/-- **The values of the sure moves to one later value fill an interval**, if the wait may be any
random time.

* `h3`, `h5`, `h7`, `hc1`: `WholeLow.AxiomChanceBefore R`; `WholeLow.AxiomMonoLater R`;
  `WholeLow.AxiomLawOnly R`; `WholeLow.valueSure R 0 D₁ y < c`
* `hc2`: `c < WholeLow.valueSure R 0 D₂ y`
* `R`: the rule (implicit), with `h3`: chance may be resolved before a wait, `h5`: (L4) in the later
  values, `h7`: only the joint law counts
* `h0`: a sure landing without a wait has its own value
* `y`: the later value (implicit)
* `D₁`, `D₂`: two random times (implicit)
* `c`: a number (implicit), with `hc1`, `hc2`: it lies between their two values

The result is a random time with the value `c`. -/
theorem exists_valueSure_eq (h3 : AxiomChanceBefore R) (h5 : AxiomMonoLater R)
    (h7 : AxiomLawOnly R) (h0 : ∀ x, valueSure R 0 0 x = x) {y : ℝ} {D₁ D₂ : RandTime} {c : ℝ}
    (hc1 : valueSure R 0 D₁ y < c) (hc2 : c < valueSure R 0 D₂ y) :
    ∃ D, valueSure R 0 D y = c := by
  -- the lot between two values, with the probability `q` of the first one
  obtain ⟨lot, hlot⟩ : ∃ lot : ℝ → ℝ → ℝ → Meas ℝ ℝ, ∀ q u w, lot q u w =
      q • Meas.pure u + (1 - q) • Meas.pure w := ⟨_, fun _ _ _ => rfl⟩
  have prob : ∀ {q : ℝ} (u w : ℝ), q ∈ Icc (0 : ℝ) 1 → (lot q u w).IsProb := fun u w hq => by
    rw [hlot]
    exact isProb_mixture (Meas.isProb_pure _) (Meas.isProb_pure _) hq
  have one_lt : ∀ {q u u' w : ℝ}, 0 < q → q ≤ 1 → u < u' →
      valueChance R 0 (lot q u w) < valueChance R 0 (lot q u' w) := fun {q u u' w} hq hq1 hu => by
    have k := valueChance_lt h5 (ρ := (1 - q) • Meas.pure w) hq hu
    simp only [add_comm ((1 - q) • Meas.pure w : Meas ℝ ℝ), ← hlot] at k
    exact k (prob u w ⟨hq.le, hq1⟩) (prob u' w ⟨hq.le, hq1⟩)
  obtain ⟨a, ha⟩ : ∃ a, a = valueSure R 0 D₁ y := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = valueSure R 0 D₂ y := ⟨_, rfl⟩
  rw [← ha] at hc1
  rw [← hb] at hc2
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, ∀ q, f q = valueChance R 0 (lot q a b) := ⟨_, fun _ => rfl⟩
  have hpure : ∀ x, valueChance R 0 (Meas.pure x) = x := fun x => by
    rw [valueChance, afterWait, map_pure]
    exact h0 x
  have f0 : f 0 = b := by rw [hf, hlot, zero_smul, sub_zero, one_smul, zero_add, hpure]
  have f1 : f 1 = a := by rw [hf, hlot, sub_self, zero_smul, one_smul, add_zero, hpure]
  -- it falls strictly in `q`
  have anti : ∀ {q q' : ℝ}, 0 ≤ q → q < q' → q' ≤ 1 → f q' < f q := fun {q q'} hq hqq hq' => by
    have e1 : lot q a b = q • Meas.pure a + (1 - q') • Meas.pure b + (q' - q) • Meas.pure b := by
      rw [hlot]
      module
    have e2 : lot q' a b = q • Meas.pure a + (1 - q') • Meas.pure b + (q' - q) • Meas.pure a := by
      rw [hlot]
      module
    rw [hf, hf, e1, e2]
    exact valueChance_lt h5 (sub_pos.2 hqq) (hc1.trans hc2)
      (e2 ▸ prob a b ⟨hq.trans hqq.le, hq'⟩) (e1 ▸ prob a b ⟨hq, hqq.le.trans hq'⟩)
  -- the random times of the lots, and the lot of two of them
  have mix : ∀ q : ℝ, ∃ M : RandTime, q ∈ Icc (0 : ℝ) 1 → valueSure R 0 M y = f q ∧
      ∀ A, MeasurableSet A →
        (M.law A).toReal = q * (D₁.law A).toReal + (1 - q) * (D₂.law A).toReal := fun q => by
    by_cases hq : q ∈ Icc (0 : ℝ) 1
    · have hν : Meas.IsProb (q • Meas.pure D₁ + (1 - q) • Meas.pure D₂) :=
        isProb_mixture (Meas.isProb_pure _) (Meas.isProb_pure _) hq
      obtain ⟨M, hM⟩ := exists_mixture hν
      refine ⟨M, fun _ => ⟨?_, fun A hA => by rw [hM A hA, expect_coin]⟩⟩
      rw [valueSure_mixture h3 h7 0 y hν hM, map_mixture, map_pure, map_pure, ← ha, ← hb, hf, hlot]
    · exact ⟨0, fun h => absurd h hq⟩
  choose M hM using mix
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have mid : ∀ {q s : ℝ}, q ∈ Icc (0 : ℝ) 1 → s ∈ Icc (0 : ℝ) 1 →
      f ((q + s) / 2) = valueChance R 0 (lot (1 / 2) (f q) (f s)) := fun {q s} hq hs => by
    have hν : Meas.IsProb ((1 / 2 : ℝ) • Meas.pure (M q) + (1 - 1 / 2 : ℝ) • Meas.pure (M s)) :=
      isProb_mixture (Meas.isProb_pure _) (Meas.isProb_pure _) hhalf
    obtain ⟨N, hN⟩ := exists_mixture hν
    have hqs : (q + s) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hq.1, hs.1], by linarith [hq.2, hs.2]⟩
    have e : N = M ((q + s) / 2) := randTime_ext fun A hA => by
      rw [hN A hA, expect_coin, (hM q hq).2 A hA, (hM s hs).2 A hA, (hM _ hqs).2 A hA]
      ring
    rw [← (hM _ hqs).1, ← e, valueSure_mixture h3 h7 0 y hν hN, map_mixture, map_pure, map_pure,
      (hM q hq).1, (hM s hs).1, hlot]
  -- suppose that `c` is not among the values
  by_contra hne
  have hc : ∀ q ∈ Icc (0 : ℝ) 1, f q ≠ c := fun q hq h => hne ⟨M q, (hM q hq).1.trans h⟩
  obtain ⟨T, hT⟩ : ∃ T : Set ℝ, T = {q | q ∈ Icc (0 : ℝ) 1 ∧ c < f q} := ⟨_, rfl⟩
  have T0 : (0 : ℝ) ∈ T := by
    rw [hT]
    exact ⟨⟨le_rfl, zero_le_one⟩, by rwa [f0]⟩
  have Tb : BddAbove T := ⟨1, fun q hq => by
    rw [hT] at hq
    exact hq.1.2⟩
  obtain ⟨t, ht⟩ : ∃ t, t = sSup T := ⟨_, rfl⟩
  have t01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht ▸ le_csSup Tb T0, ht ▸ csSup_le ⟨0, T0⟩ fun q hq => by
    rw [hT] at hq
    exact hq.1.2⟩
  have low : ∀ q ∈ Icc (0 : ℝ) 1, q < t → c < f q := fun q hq hqt => by
    obtain ⟨q', hq', h⟩ := exists_lt_of_lt_csSup ⟨0, T0⟩ (ht ▸ hqt)
    rw [hT] at hq'
    exact hq'.2.trans (anti hq.1 h hq'.1.2)
  have high : ∀ q ∈ Icc (0 : ℝ) 1, t < q → f q < c := fun q hq hqt => by
    refine lt_of_le_of_ne (not_lt.1 fun h => ?_) (hc q hq)
    exact absurd (ht ▸ le_csSup Tb (by rw [hT]; exact ⟨hq, h⟩)) (not_le.2 hqt)
  -- a point of continuity halfway between the jump and some other point
  have hanti : AntitoneOn f (Icc 0 1) := fun q hq q' hq' h => by
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (anti hq.1 h hq'.2).le
  obtain ⟨u, hu, hcont⟩ : ∃ u ∈ Ioo (t / 2) ((t + 1) / 2), ContinuousWithinAt f (Icc 0 1) u := by
    by_contra hcon
    push Not at hcon
    have sub : Ioo (t / 2) ((t + 1) / 2) ⊆
        {u | u ∈ Icc (0 : ℝ) 1 ∧ ¬ContinuousWithinAt f (Icc 0 1) u} := fun u hu =>
      ⟨⟨by linarith [hu.1, t01.1], by linarith [hu.2, t01.2]⟩, hcon u hu⟩
    have k := Cardinal.Real.Ioo_countable_iff.1 (hanti.countable_not_continuousWithinAt.mono sub)
    linarith
  obtain ⟨s, hs⟩ : ∃ s, s = 2 * u - t := ⟨_, rfl⟩
  have s01 : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have eu : u = (t + s) / 2 := by linarith
  -- the same lot with `c` in the place of the value at the jump
  obtain ⟨k, hk⟩ : ∃ k, k = valueChance R 0 (lot (1 / 2) c (f s)) := ⟨_, rfl⟩
  rcases lt_or_gt_of_ne (hc t t01) with h | h
  · -- the jump lies before `t`
    have k1 : f u < k := by
      rw [eu, mid t01 s01, hk]
      exact one_lt (by norm_num) (by norm_num) h
    have tpos : 0 < t := lt_of_le_of_ne t01.1 fun e => by
      rw [← e, f0] at h
      exact absurd (h.trans hc2) (lt_irrefl _)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1 hcont (k - f u) (sub_pos.2 k1)
    obtain ⟨q, q0, qt, qδ⟩ : ∃ q, 0 ≤ q ∧ q < t ∧ t - q < 2 * δ :=
      ⟨max 0 (t - δ), le_max_left _ _, max_lt tpos (by linarith), by
        linarith [le_max_right 0 (t - δ)]⟩
    have q01 : q ∈ Icc (0 : ℝ) 1 := ⟨q0, qt.le.trans t01.2⟩
    have k2 : k < f ((q + s) / 2) := by
      rw [mid q01 s01, hk]
      exact one_lt (by norm_num) (by norm_num) (low q q01 qt)
    have k3 := hδ' (x := (q + s) / 2) ⟨by linarith [q01.1, s01.1], by linarith [q01.2, s01.2]⟩ (by
      rw [Real.dist_eq, eu, abs_lt]
      constructor <;> linarith)
    rw [Real.dist_eq, abs_lt] at k3
    linarith [k3.2]
  · -- the jump lies after `t`
    have k1 : k < f u := by
      rw [eu, mid t01 s01, hk]
      exact one_lt (by norm_num) (by norm_num) h
    have tlt : t < 1 := lt_of_le_of_ne t01.2 fun e => by
      rw [e, f1] at h
      exact absurd (h.trans hc1) (lt_irrefl _)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1 hcont (f u - k) (sub_pos.2 k1)
    obtain ⟨q, q1, qt, qδ⟩ : ∃ q, q ≤ 1 ∧ t < q ∧ q - t < 2 * δ :=
      ⟨min 1 (t + δ), min_le_left _ _, lt_min tlt (by linarith), by
        linarith [min_le_right 1 (t + δ)]⟩
    have q01 : q ∈ Icc (0 : ℝ) 1 := ⟨t01.1.trans qt.le, q1⟩
    have k2 : f ((q + s) / 2) < k := by
      rw [mid q01 s01, hk]
      exact one_lt (by norm_num) (by norm_num) (high q q01 qt)
    have k3 := hδ' (x := (q + s) / 2) ⟨by linarith [q01.1, s01.1], by linarith [q01.2, s01.2]⟩ (by
      rw [Real.dist_eq, eu, abs_lt]
      constructor <;> linarith)
    rw [Real.dist_eq, abs_lt] at k3
    linarith [k3.1]

end WholeLow

end SafeAgents

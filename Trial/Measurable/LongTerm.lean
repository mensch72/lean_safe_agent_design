import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Trial.Power.WholeLowUnit

/-!
# Long-term power over real time, for `ρ = 1` (plan task 7.5)

A path on which power is constant between events: a list of stays `(d, p)`, the duration and the
power, and the power `pEnd` after the last event. `powerAt` is the power at the time `t`.

* `integral_path`: `∫_0^∞ e^(−ω t) 2^(−η P(t)) dt` is the sum over the stays of `2^(−η p)
  (1 − e^(−ω d))/ω`, each with the discount so far, and `2^(−η pEnd)/ω` with the discount of the
  whole (`staySum`). So it obeys the recursion of the weighted metric with the unit `κ = 1/ω`.

Not proved here: which axioms on a rule for such paths force this integral. By `lowRand_iff`
(`Trial/Power/RandLow.lean`) the axioms on the rule for one move force the recursion with a free
unit `κ > 0`; the integral is the case `κ = 1/ω`.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents.WholeLow

open MeasureTheory Set

/-- the power at the time `t` on a path. `pEnd`: the power after the last event; the list: the stays
`(d, p)`; `t`: the time

* `pEnd`: a number -/
noncomputable def powerAt (pEnd : ℝ) : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => pEnd
  | (d, p) :: l, t => if t ≤ d then p else powerAt pEnd l (t - d)

/-- the discounted sum over the stays. `η`: the exponent; `ω`: the rate; `pEnd`: the power after the
last event; the list: the stays `(d, p)`

* `η`, `ω`, `pEnd`: a number -/
noncomputable def staySum (η ω pEnd : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => lowOf η pEnd / ω
  | (d, p) :: l =>
    (1 - Real.exp (-(ω * d))) / ω * lowOf η p + Real.exp (-(ω * d)) * staySum η ω pEnd l

/-- **the integral over real time is the sum over the stays**. `hω`: the rate is positive; `hl`: the
durations are not negative. The integrand is integrable, and its integral is `staySum`.

* `η`, `pEnd`: a number
* `ω`: a number (implicit)
* `l`: a list of pairs of numbers
* `hω`, `hl`: `0 < ω`; `∀ q ∈ l, 0 ≤ q.1` -/
theorem integral_path (η : ℝ) {ω : ℝ} (hω : 0 < ω) (pEnd : ℝ) (l : List (ℝ × ℝ))
    (hl : ∀ q ∈ l, 0 ≤ q.1) :
    IntegrableOn (fun t => Real.exp (-(ω * t)) * lowOf η (powerAt pEnd l t)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Real.exp (-(ω * t)) * lowOf η (powerAt pEnd l t)
        = staySum η ω pEnd l := by
  have hi : ∀ a : ℝ, IntegrableOn (fun t => Real.exp (-(ω * t))) (Ioi a) := fun a => by
    simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.2 hω) a
  have hv : ∀ a : ℝ, ∫ t in Ioi a, Real.exp (-(ω * t)) = Real.exp (-(ω * a)) / ω := fun a => by
    have h := integral_exp_mul_Ioi (neg_lt_zero.2 hω) a
    simp only [neg_mul] at h
    rw [h, neg_div_neg_eq]
  induction l with
  | nil =>
    refine ⟨Integrable.mul_const (hi 0) (lowOf η pEnd), ?_⟩
    simp only [powerAt, staySum]
    rw [integral_mul_const, hv, mul_zero, neg_zero, Real.exp_zero]
    ring
  | cons q l ih =>
    obtain ⟨d, p⟩ := q
    have hd : 0 ≤ d := hl (d, p) List.mem_cons_self
    obtain ⟨i1, e1⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have hs : Ioi (0 : ℝ) = Ioc 0 d ∪ Ioi d := (Ioc_union_Ioi_eq_Ioi hd).symm
    have a1 : EqOn (fun t => Real.exp (-(ω * t)) * lowOf η (powerAt pEnd ((d, p) :: l) t))
        (fun t => Real.exp (-(ω * t)) * lowOf η p) (Ioc 0 d) := fun t ht => by
      simp only [powerAt, ht.2, ite_true]
    have a2 : EqOn (fun t => Real.exp (-(ω * t)) * lowOf η (powerAt pEnd ((d, p) :: l) t))
        (fun t => Real.exp (-(ω * d)) * (Real.exp (-(ω * (t - d)))
          * lowOf η (powerAt pEnd l (t - d)))) (Ioi d) := fun t ht => by
      simp only [powerAt, not_le.2 (mem_Ioi.1 ht), ite_false]
      rw [← mul_assoc, ← Real.exp_add]
      ring_nf
    have hpre : (fun t : ℝ => t - d) ⁻¹' Ioi 0 = Ioi d := by
      ext t
      simp
    have b2 : IntegrableOn (fun t => Real.exp (-(ω * (t - d))) * lowOf η (powerAt pEnd l (t - d)))
        (Ioi d) := by
      have := ((measurePreserving_sub_right volume d).integrableOn_comp_preimage
        (measurableEmbedding_subRight d)).2 i1
      rwa [hpre] at this
    have j1 : IntegrableOn (fun t => Real.exp (-(ω * t))
        * lowOf η (powerAt pEnd ((d, p) :: l) t)) (Ioc 0 d) :=
      IntegrableOn.congr_fun (Integrable.mul_const ((hi 0).mono_set Ioc_subset_Ioi_self) _)
        a1.symm measurableSet_Ioc
    have j2 := IntegrableOn.congr_fun (Integrable.const_mul b2 (Real.exp (-(ω * d)))) a2.symm
      measurableSet_Ioi
    refine ⟨hs ▸ j1.union j2, ?_⟩
    have c1 : ∫ t in Ioc 0 d, Real.exp (-(ω * t)) = (1 - Real.exp (-(ω * d))) / ω := by
      have h := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        ((hi 0).mono_set Ioc_subset_Ioi_self) (hi d)
      rw [← hs, hv, hv, mul_zero, neg_zero, Real.exp_zero] at h
      rw [sub_div]
      linarith
    have c2 := (measurePreserving_sub_right volume d).setIntegral_preimage_emb
      (measurableEmbedding_subRight d)
      (fun t => Real.exp (-(ω * t)) * lowOf η (powerAt pEnd l t)) (Ioi 0)
    rw [hpre] at c2
    rw [hs, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi j1 j2,
      setIntegral_congr_fun measurableSet_Ioc a1, setIntegral_congr_fun measurableSet_Ioi a2,
      integral_mul_const, integral_const_mul, c1, c2, e1, staySum]

end SafeAgents.WholeLow

import Trial.Power.RandCells

/-!
# Trial: the axioms on the count characterise it for any law of the time of arrival

**Theorem** (`timeCount_iff`): a function `Φ` of the waypoints meets the axioms `TimeCountAxioms` of
`RandCount.lean` if and only if there are `ζ > 0` and `ω ≥ 0` with
`Φ = 1 + ∑ v^(1−ζ) (∫ e^(−ω t) dμ(t))^ζ x` on all good data. The two numbers are determined
(`timeCount_unique`).

* *Sufficiency* (`timeCountAxioms_timeCount`): each axiom is computed.
* *Necessity*: on laws with finitely many values `Φ` meets the axioms of the finite theory
  (`TimeCountAxioms.base`), which gives the formula there (`TimeCountAxioms.exists_finite`). An
  arbitrary law is between two sequences of such laws (`RandCells.lean`), and `sooner` passes the
  formula to the limit.

**Status**: definitions for review in `RandCount.lean`; every theorem is proved in Lean, with the
standard axioms only.
-/

namespace SafeAgents

open MeasureTheory Set Filter WholeCount
open scoped ENNReal Topology

/-! ### The count of the note meets the axioms -/

section Meets

variable {ζ ω : ℝ}

/-- the count with one more waypoint.

* `ζ`, `ω`: the exponent and the discount rate
* `e`: the waypoint
* `m`: the others

The result is the term of `e` plus the count of the others. -/
theorem timeCount_cons (ζ ω : ℝ) (e : TimeDatum) (m : Multiset TimeDatum) :
    timeCount ζ ω (e ::ₘ m) =
      termReal ζ (e.act * e.vol) (laplace ω e.law) * e.later + timeCount ζ ω m := by
  rw [timeCount, timeCount, Multiset.map_cons, Multiset.sum_cons]
  ring

/-- with no waypoint the count is 1.

* `ζ`, `ω`: the exponent and the discount rate

The result is `timeCount ζ ω 0 = 1`. -/
theorem timeCount_zero (ζ ω : ℝ) : timeCount ζ ω 0 = 1 := by simp [timeCount]

/-- the term is a product over the parts of a path.

* `hw`, `hw'`, `hq`, `hq'`: `0 ≤ w`; `0 ≤ w'`; `0 ≤ q`; `0 ≤ q'`
* `ζ`: the exponent
* `w`, `w'`, `q`, `q'`: the volumes and the capabilities, not negative

The result is `term (w w′) (q q′) = term w q · term w′ q′`. -/
theorem termReal_mul (ζ : ℝ) {w w' q q' : ℝ} (hw : 0 ≤ w) (hw' : 0 ≤ w') (hq : 0 ≤ q)
    (hq' : 0 ≤ q') : termReal ζ (w * w') (q * q') = termReal ζ w q * termReal ζ w' q' := by
  rw [termReal, termReal, termReal, Real.mul_rpow hw hw', Real.mul_rpow hq hq']
  ring

/-- the discounted probability of a sure time with a factor.

* `ω`: the discount rate
* `p`: the factor (implicit)
* `hp`: it is not negative
* `d`: the time

The result is `p e^(−ω d)`. -/
theorem laplace_ofReal_dirac (ω : ℝ) {p : ℝ} (hp : 0 ≤ p) (d : ℝ) :
    laplace ω (ENNReal.ofReal p • Measure.dirac d) = p * expFactor ω d := by
  rw [laplace_smul_dirac, ENNReal.toReal_ofReal hp]

/-- the discounted probability of a sure time.

* `ω`: the discount rate
* `d`: the time

The result is `e^(−ω d)`. -/
theorem laplace_dirac (ω d : ℝ) : laplace ω (Measure.dirac d) = expFactor ω d := by
  have h := laplace_smul_dirac ω 1 d
  rwa [one_smul, ENNReal.toReal_one, one_mul] at h

/-- **The count of the note meets all axioms.**

* `ζ`: the exponent (implicit)
* `ω`: the discount rate (implicit)
* `hζ`: the exponent is positive
* `hω`: the discount rate is not negative

The result is `TimeCountAxioms (timeCount ζ ω)`. -/
theorem timeCountAxioms_timeCount (hζ : 0 < ζ) (hω : 0 ≤ ω) :
    TimeCountAxioms (timeCount ζ ω) := by
  have pos : ∀ {k : TimeDatum}, k.Good → 0 < k.act * k.vol := fun hk =>
    mul_pos hk.act_pos hk.vol_pos
  have cap : ∀ {μ : Measure ℝ}, IsTimeLaw μ → 0 ≤ laplace ω μ := fun h => (laplace_mem hω h).1
  have wpos : ∀ {k : TimeDatum}, k.Good → 0 < (k.act * k.vol) ^ (1 - ζ) := fun hk =>
    Real.rpow_pos_of_pos (pos hk) _
  refine ⟨timeCount_zero ζ ω, fun m _ => ?_, fun e m n _ _ _ => ?_, fun k m n hk hm _ _ => ?_,
    fun k μ n hk hμ _ hle => ?_, ?_, fun k μ ν n hk hμ h1 h2 _ e => ?_,
    fun k p p' n hp hlt _ hk _ => ?_, ?_, fun k v v' n hv hv' hk _ => ?_⟩
  · rw [timeCount, timeCount, Multiset.map_map]
    refine congrArg (fun s => 1 + Multiset.sum s) (Multiset.map_congr rfl fun e _ => ?_)
    simp [TimeDatum.joint]
  · rw [timeCount_cons, timeCount_cons]
    ring
  · have h := timeCount_cons ζ ω { k with later := timeCount ζ ω 0 } (m.map k.after + n)
    have e : ((m.map k.after).map fun e => termReal ζ (e.act * e.vol) (laplace ω e.law) *
        e.later).sum = termReal ζ (k.act * k.vol) (laplace ω k.law) *
          (m.map fun e => termReal ζ (e.act * e.vol) (laplace ω e.law) * e.later).sum := by
      rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun e he => ?_)
      have := hk.wait.finite
      have := (hm e he).wait.finite
      show termReal ζ (k.act * e.act * (k.vol * e.vol)) (laplace ω (k.law ∗ e.law)) * e.later = _
      rw [mul_mul_mul_comm, laplace_conv, termReal_mul ζ (pos hk).le (pos (hm e he)).le
        (cap hk.wait) (cap (hm e he).wait), mul_assoc]
    rw [timeCount_cons, h, timeCount_zero]
    show termReal ζ (k.act * k.vol) (laplace ω k.law) * timeCount ζ ω m + timeCount ζ ω n =
      termReal ζ (k.act * k.vol) (laplace ω k.law) * 1 + timeCount ζ ω (m.map k.after + n)
    rw [timeCount, timeCount, timeCount, Multiset.map_add, Multiset.sum_add, e]
    ring
  · rw [timeCount_cons, timeCount_cons]
    refine add_le_add_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
      (wpos hk).le) (zero_le_one.trans hk.one_le)) _
    exact Real.rpow_le_rpow (cap hk.wait) (laplace_mono hω hk.wait hμ hle) hζ.le
  · refine ⟨1, expFactor ω 1, one_pos, Real.exp_pos _, expFactor_le_one hω zero_le_one,
      fun k n _ _ => ?_⟩
    rw [timeCount_cons, timeCount_cons]
    show termReal ζ (k.act * k.vol) (laplace ω (ENNReal.ofReal (expFactor ω 1) •
      Measure.dirac 0)) * k.later + _ ≤ termReal ζ (k.act * k.vol)
        (laplace ω (Measure.dirac 1)) * k.later + _
    rw [laplace_ofReal_dirac ω (show 0 ≤ expFactor ω 1 from (Real.exp_pos _).le), laplace_dirac,
      expFactor_zero, mul_one]
  · rw [timeCount_cons, timeCount_cons] at e ⊢
    have h3 : laplace ω k.law = laplace ω μ := by
      have h4 := mul_right_cancel₀ (zero_lt_one.trans_le hk.one_le).ne' (add_right_cancel e)
      exact (Real.rpow_left_inj (cap hk.wait) (cap hμ) hζ.ne').1
        (mul_left_cancel₀ (wpos hk).ne' h4)
    have hν : IsTimeLaw ν := h1.mono (Measure.le_add_left le_rfl)
    show termReal ζ (k.act * k.vol) (laplace ω (k.law + ν)) * k.later + _ =
      termReal ζ (k.act * k.vol) (laplace ω (μ + ν)) * k.later + _
    rw [laplace_add hω hk.wait hν, laplace_add hω hμ hν, h3]
  · rw [timeCount_cons, timeCount_cons]
    refine add_lt_add_left (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ?_ (wpos hk))
      (zero_lt_one.trans_le hk.one_le)) _
    show laplace ω (ENNReal.ofReal p • Measure.dirac 0) ^ ζ <
      laplace ω (ENNReal.ofReal p' • Measure.dirac 0) ^ ζ
    rw [laplace_ofReal_dirac ω hp, laplace_ofReal_dirac ω (hp.trans hlt.le), expFactor_zero,
      mul_one, mul_one]
    exact Real.rpow_lt_rpow hp hlt hζ
  · rw [← Multiset.cons_zero, timeCount_cons, timeCount_zero]
    show termReal ζ (1 * 1) (laplace ω (Measure.dirac 0)) * 1 + 1 = 2 * 1
    rw [laplace_dirac, expFactor_zero, termReal, Real.one_rpow, mul_one (1 : ℝ), Real.one_rpow]
    norm_num
  · have hs : 0 < v + v' := add_pos hv hv'
    have term : ∀ u : ℝ, 0 < u → termReal ζ (k.act * u)
        (laplace ω (ENNReal.ofReal (u / (v + v')) • k.law)) =
          termReal ζ (k.act * (v + v')) (laplace ω k.law) * (u / (v + v')) := fun u hu => by
      rw [laplace_smul, ENNReal.toReal_ofReal (div_pos hu hs).le, mul_comm (u / (v + v')),
        ← termReal_split ζ (mul_pos hk.act_pos hs).le (cap hk.wait) (div_pos hu hs).le]
      congr 1
      field_simp
    rw [timeCount_cons, timeCount_cons, timeCount_cons]
    show termReal ζ (k.act * (v + v')) (laplace ω k.law) * k.later + _ =
      termReal ζ (k.act * v) (laplace ω (ENNReal.ofReal (v / (v + v')) • k.law)) * k.later +
        (termReal ζ (k.act * v') (laplace ω (ENNReal.ofReal (v' / (v + v')) • k.law)) * k.later +
          _)
    rw [term v hv, term v' hv']
    field_simp
    ring

end Meets

/-! ### Waypoints whose time has finitely many values -/

/-- **A waypoint of the finite theory as one with any law.**

* `e`: the waypoint, whose law is a finite combination of times

The result is the same waypoint with the law as a measure. -/
noncomputable def WayDatum.toTime (e : WayDatum) : TimeDatum :=
  ⟨e.act, e.vol, lawMeasure e.law, e.later⟩

/-- good data stay good.

* `e`: the waypoint (implicit)
* `h`: its data are good

The result is `e.toTime.Good`. -/
theorem WayDatum.Good.toTime {e : WayDatum} (h : e.Good) : e.toTime.Good :=
  ⟨h.act_pos, h.vol_pos, isTimeLaw_lawMeasure h.wait, h.one_le⟩

/-- a waypoint reached through another one.

* `k`, `e`: the two waypoints (implicit)
* `hk`, `he`: their laws are laws of waits

The result is that the two readings of `after` agree. -/
theorem WayDatum.toTime_after {k e : WayDatum} (hk : IsWaitLaw k.law) (he : IsWaitLaw e.law) :
    (k.after e).toTime = k.toTime.after e.toTime :=
  TimeDatum.ext rfl rfl (lawMeasure_conv hk he) rfl

/-- a probability `p` of a sure time.

* `p`, `d`: the probability and the time (implicit)
* `h`: `p δ_d` is the law of a wait

The result is `p ≤ 1`. -/
theorem le_one_of_isWaitLaw {p d : ℝ} (h : IsWaitLaw (p • Meas.pure d)) : p ≤ 1 := by
  have e := h.sub.2
  rwa [mass_smul, Meas.mass_pure, mul_one] at e

namespace TimeCountAxioms

variable {Φ : Multiset TimeDatum → ℝ}

/-- the function `Φ` on waypoints whose time has finitely many values.

* `Φ`: the function
* `m`: the waypoints

The result is `Φ` of the same waypoints. -/
noncomputable def onFinite (Φ : Multiset TimeDatum → ℝ) (m : Multiset WayDatum) : ℝ :=
  Φ (m.map WayDatum.toTime)

/-- the weights of actions: every positive number is one.

* `a`: a positive number

The result is that number. -/
def anyWeight (a : {x : ℝ // 0 < x}) : ℝ := a.1

/-- data that fit are good, all of them.

* `a`: data about the time
* `m`: the waypoints (implicit)
* `hm`: they fit

The result is that they are good as waypoints with any law. -/
theorem good_of_fits {m : Multiset WayDatum} (hm : ∀ a ∈ m, a.Fits anyWeight) :
    ∀ a ∈ m.map WayDatum.toTime, a.Good := fun a ha => by
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
  exact ((hm b hb).good fun a => a.2).toTime

/-- **On laws with finitely many values the axioms are those of the finite theory.**

* `Φ`: the function (implicit)
* `h`: it meets the axioms

The result is `BaseLaws` for the restriction. -/
theorem base (h : TimeCountAxioms Φ) :
    BaseLaws (onFinite Φ) (WayDatum.Fits anyWeight) := by
  have good : ∀ {e : WayDatum}, e.Fits anyWeight → e.toTime.Good := fun he =>
    (he.good fun a => a.2).toTime
  refine ⟨h.theEnd, fun e m n he hm hn => ?_, fun k m n h1 h2 hm ha hn => ?_,
    fun k p p' n hlt h1 h2 hn => ?_, fun _ => ?_, fun k v v' n h1 h2 h3 hn => ?_⟩
  · simp only [onFinite, Multiset.map_cons]
    exact h.separate _ _ _ (good he) (good_of_fits hm) (good_of_fits hn)
  · have e : (m.map k.after).map WayDatum.toTime =
        (m.map WayDatum.toTime).map k.toTime.after := by
      rw [Multiset.map_map, Multiset.map_map]
      exact Multiset.map_congr rfl fun a ha' => WayDatum.toTime_after h1.wait (hm a ha').wait
    simp only [onFinite, Multiset.map_cons, Multiset.map_add, e]
    exact h.flat { k with later := Φ 0 }.toTime _ _ (good h2) (good_of_fits hm)
      (good_of_fits hn) h1.one_le
  · have h3 := h.likelier _ p p' _ (nonneg_of_isWaitLaw h1.wait) hlt (le_one_of_isWaitLaw h2.wait)
      (good h1) (good_of_fits hn)
    rw [← lawMeasure_smul_pure, ← lawMeasure_smul_pure] at h3
    simp only [onFinite, Multiset.map_cons]
    exact h3
  · have h3 := h.unit
    rw [← lawMeasure_pure] at h3
    simp only [onFinite, Multiset.map_singleton, Multiset.map_zero]
    exact h3
  · have hv := h2.vol_pos
    have hv' := h3.vol_pos
    have hk : ∀ d, 0 ≤ k.law d := (Meas.nonNeg_iff _).1 h1.wait.sub.1
    have h4 := h.split { k with vol := v + v' }.toTime v v' _ hv hv' (good h1) (good_of_fits hn)
    simp only [onFinite, Multiset.map_cons]
    refine h4.trans ?_
    show Φ (⟨k.act, v, ENNReal.ofReal (v / (v + v')) • lawMeasure k.law, k.later⟩ ::ₘ
      ⟨k.act, v', ENNReal.ofReal (v' / (v + v')) • lawMeasure k.law, k.later⟩ ::ₘ _) = _
    rw [← lawMeasure_smul hk (div_pos hv (add_pos hv hv')).le,
      ← lawMeasure_smul hk (div_pos hv' (add_pos hv hv')).le]
    rfl

/-- **The formula on laws with finitely many values.**

* `Φ`: the function (implicit)
* `h`: it meets the axioms

The result is an exponent `ζ > 0` and a discount rate `ω ≥ 0` that give `Φ` of every good waypoint
whose time has finitely many values. -/
theorem exists_finite (h : TimeCountAxioms Φ) : ∃ ζ ω : ℝ, 0 < ζ ∧ 0 ≤ ω ∧
    ∀ e : WayDatum, e.Good → Φ {e.toTime} = timeCount ζ ω {e.toTime} := by
  have hb := h.base
  have good : ∀ {e : WayDatum}, e.Fits anyWeight → e.toTime.Good := fun he =>
    (he.good fun a => a.2).toTime
  obtain ⟨ζ, hζ0, hζ⟩ := hb.exists_exponent
  have h1 : CountAxiom.longer.OnData (onFinite Φ) (WayDatum.Fits anyWeight) := by
    intro k p d d' n hd w1 w2 hn
    simp only [onFinite, Multiset.map_cons]
    refine h.sooner { k with law := p • Meas.pure d' }.toTime (lawMeasure (p • Meas.pure d)) _
      (good w2) (isTimeLaw_lawMeasure w1.wait) (good_of_fits hn) fun t => ?_
    show lawMeasure (p • Meas.pure d') (Iic t) ≤ _
    rw [lawMeasure_smul_pure, lawMeasure_smul_pure, smul_apply, smul_apply,
      Measure.dirac_apply' _ measurableSet_Iic, Measure.dirac_apply' _ measurableSet_Iic]
    refine mul_le_mul_right ?_ _
    by_cases ht : d' ≤ t
    · rw [indicator_of_mem (show d ∈ Iic t from hd.trans ht), indicator_of_mem ht]
      exact le_rfl
    · rw [indicator_of_notMem ht]
      exact zero_le
  have h2 : CountAxiom.someWait.OnData (onFinite Φ) (WayDatum.Fits anyWeight) := by
    obtain ⟨d, p, hd, hp, hp1, hs⟩ := h.someWait
    refine ⟨d, p, hd, hp, hp1, fun k n w1 _ hn => ?_⟩
    have h3 := hs { k with law := Meas.pure d }.toTime _ (good w1) (good_of_fits hn)
    rw [← lawMeasure_smul_pure, ← lawMeasure_pure] at h3
    simp only [onFinite, Multiset.map_cons]
    exact h3
  obtain ⟨ω, hω0, hω⟩ := reading_subst (B := lawGain (onFinite Φ)) hζ0
    (BaseLaws.lawGain_now hζ) (hb.lawGain_conv hζ) (BaseLaws.lawGain_longer h1)
    (BaseLaws.lawGain_some hζ h2) fun μ μ' ν hμ hμ' hν hs hs' e => by
      have p := fun {κ : Meas ℝ ℝ} (hκ : IsWaitLaw κ) => (Meas.nonNeg_iff κ).1 hκ.sub.1
      have g : ∀ {κ : Meas ℝ ℝ}, IsWaitLaw κ → TimeDatum.Good ⟨1, 1, lawMeasure κ, 1⟩ :=
        fun hκ => ⟨one_pos, one_pos, isTimeLaw_lawMeasure hκ, le_rfl⟩
      have e1 : Φ {⟨1, 1, lawMeasure μ, 1⟩} = Φ {⟨1, 1, lawMeasure μ', 1⟩} := sub_left_injective e
      have w1 := (g hs).wait
      have w2 := (g hs').wait
      rw [show (⟨1, 1, lawMeasure (μ + ν), 1⟩ : TimeDatum).law = _ from
        lawMeasure_add (p hμ) (p hν)] at w1
      rw [show (⟨1, 1, lawMeasure (μ' + ν), 1⟩ : TimeDatum).law = _ from
        lawMeasure_add (p hμ') (p hν)] at w2
      have e2 := h.exchange ⟨1, 1, lawMeasure μ, 1⟩ (lawMeasure μ') (lawMeasure ν) 0 (g hμ)
        (g hμ').wait w1 w2 (fun a ha => absurd ha (Multiset.notMem_zero a)) e1
      show Φ {⟨1, 1, lawMeasure (μ + ν), 1⟩} - 1 = Φ {⟨1, 1, lawMeasure (μ' + ν), 1⟩} - 1
      rw [lawMeasure_add (p hμ) (p hν), lawMeasure_add (p hμ') (p hν)]
      exact congrArg (· - 1) e2
  refine ⟨ζ, ω, hζ0, hω0, fun e he => ?_⟩
  have e1 : Φ {e.toTime} = Φ {e.joint.toTime} := by
    have h3 := h.sameData {e.toTime} fun a ha => by
      rw [Multiset.mem_singleton.1 ha]; exact he.toTime
    rwa [Multiset.map_singleton] at h3
  have e2 := hb.gain_joint hζ he
  rw [hω _ he.wait] at e2
  have e3 : Φ {e.joint.toTime} = gain (onFinite Φ) e.joint + 1 := (sub_add_cancel _ _).symm
  rw [e1, e3, e2, ← Multiset.cons_zero, timeCount_cons, timeCount_zero]
  show _ = termReal ζ (e.act * e.vol) (laplace ω (lawMeasure e.law)) * e.later + 1
  rw [laplace_lawMeasure ω he.wait]
  rfl

/-- **The count is a sum** over the waypoints.

* `Φ`: the function (implicit)
* `h`: it meets the axioms
* `m`: the waypoints (implicit)
* `hm`: their data are good

The result is `Φ m = 1 + ∑ (Φ {e} − 1)`. -/
theorem sum (h : TimeCountAxioms Φ) {m : Multiset TimeDatum} (hm : ∀ e ∈ m, e.Good) :
    Φ m = 1 + (m.map fun e => Φ {e} - 1).sum := by
  induction m using Multiset.induction_on with
  | empty => simpa using h.theEnd
  | cons e m ih =>
    have h1 := h.separate e m 0 (hm e (Multiset.mem_cons_self e m))
      (fun a ha => hm a (Multiset.mem_cons_of_mem ha)) fun a ha =>
        absurd ha (Multiset.notMem_zero a)
    rw [Multiset.cons_zero, h.theEnd] at h1
    rw [Multiset.map_cons, Multiset.sum_cons, eq_add_of_sub_eq h1,
      ih fun a ha => hm a (Multiset.mem_cons_of_mem ha)]
    ring

/-- **The formula for one waypoint, with any law of its time.**

* `Φ`: the function (implicit)
* `h`: it meets the axioms

The result is an exponent `ζ > 0` and a discount rate `ω ≥ 0` that give `Φ` of every good
waypoint. -/
theorem exists_one (h : TimeCountAxioms Φ) : ∃ ζ ω : ℝ, 0 < ζ ∧ 0 ≤ ω ∧
    ∀ e : TimeDatum, e.Good → Φ {e} = timeCount ζ ω {e} := by
  obtain ⟨ζ, ω, hζ, hω, hf⟩ := h.exists_finite
  refine ⟨ζ, ω, hζ, hω, fun e he => ?_⟩
  have none : ∀ a ∈ (0 : Multiset TimeDatum), a.Good := fun a ha =>
    absurd ha (Multiset.notMem_zero a)
  have lim : ∀ s : ℕ → Meas ℝ ℝ, (∀ n, IsWaitLaw (s n)) →
      Tendsto (fun n => Meas.expect (s n) (expFactor ω)) atTop (𝓝 (laplace ω e.law)) →
        Tendsto (fun n => timeCount ζ ω {(⟨e.act, e.vol, s n, e.later⟩ : WayDatum).toTime}) atTop
          (𝓝 (timeCount ζ ω {e})) := fun s hs hl => by
    have h1 := (((hl.rpow_const (p := ζ) (Or.inr hζ.le)).const_mul
      ((e.act * e.vol) ^ (1 - ζ))).mul_const e.later).add_const 1
    rw [← Multiset.cons_zero, timeCount_cons, timeCount_zero]
    refine Tendsto.congr (fun n => ?_) h1
    rw [← Multiset.cons_zero, timeCount_cons, timeCount_zero]
    show _ = termReal ζ (e.act * e.vol) (laplace ω (lawMeasure (s n))) * e.later + 1
    rw [laplace_lawMeasure ω (hs n)]
    rfl
  refine le_antisymm (ge_of_tendsto' (lim _ (isWaitLaw_soonLaw he.wait)
    (tendsto_soonLaw he.wait hω)) fun n => ?_) (le_of_tendsto' (lim _ (isWaitLaw_lateLaw he.wait)
      (tendsto_lateLaw he.wait hω)) fun n => ?_)
  · have w := isWaitLaw_soonLaw he.wait n
    rw [← hf ⟨e.act, e.vol, soonLaw n e.law, e.later⟩ ⟨he.act_pos, he.vol_pos, w, he.one_le⟩]
    exact h.sooner e _ 0 he (isTimeLaw_lawMeasure w) none (le_soonLaw he.wait n)
  · have w := isWaitLaw_lateLaw he.wait n
    have g : WayDatum.Good ⟨e.act, e.vol, lateLaw n e.law, e.later⟩ :=
      ⟨he.act_pos, he.vol_pos, w, he.one_le⟩
    rw [← hf _ g]
    exact h.sooner _ e.law 0 g.toTime he.wait none (lateLaw_le he.wait n)

end TimeCountAxioms

/-! ### The characterisation -/

/-- a sure time is a law of a wait.

* `d`: the time (implicit)
* `hd`: it is not negative

The result is `IsTimeLaw δ_d`. -/
theorem isTimeLaw_dirac {d : ℝ} (hd : 0 ≤ d) : IsTimeLaw (Measure.dirac d) := by
  refine ⟨?_, by simp⟩
  rw [Measure.dirac_apply' _ measurableSet_Iio, indicator_of_notMem (not_lt.2 hd)]

/-- a law of a wait times a probability is one.

* `m`: the law (implicit)
* `h`: it is a law of a wait
* `c`: the probability (implicit)
* `hc`: it is at most 1

The result is `IsTimeLaw (c • m)`. -/
theorem IsTimeLaw.smul {m : Measure ℝ} (h : IsTimeLaw m) {c : ℝ≥0∞} (hc : c ≤ 1) :
    IsTimeLaw (c • m) := by
  refine ⟨?_, ?_⟩
  · rw [smul_apply, h.nonneg, smul_zero]
  · rw [smul_apply, smul_eq_mul]
    exact mul_le_one' hc h.le_one

/-- **The axioms speak about good data only.**

* `Φ`, `Ψ`: two functions (implicit)
* `h`: `Ψ` meets the axioms
* `e`: the functions agree on good data

The result is that `Φ` meets the axioms. -/
theorem TimeCountAxioms.congr {Φ Ψ : Multiset TimeDatum → ℝ} (h : TimeCountAxioms Ψ)
    (e : ∀ m : Multiset TimeDatum, (∀ a ∈ m, a.Good) → Φ m = Ψ m) : TimeCountAxioms Φ := by
  have c : ∀ {a : TimeDatum} {m : Multiset TimeDatum}, a.Good → (∀ b ∈ m, b.Good) →
      ∀ b ∈ a ::ₘ m, b.Good := fun ha hm b hb => by
    rcases Multiset.mem_cons.1 hb with rfl | hb
    · exact ha
    · exact hm b hb
  have z : ∀ b ∈ (0 : Multiset TimeDatum), b.Good := fun b hb => absurd hb (Multiset.notMem_zero b)
  have e0 : Φ 0 = Ψ 0 := e 0 z
  have l : ∀ {k : TimeDatum} {μ : Measure ℝ}, k.Good → IsTimeLaw μ →
      TimeDatum.Good { k with law := μ } := fun hk hμ => ⟨hk.act_pos, hk.vol_pos, hμ, hk.one_le⟩
  have p : ∀ {x : ℝ}, x ≤ 1 → ENNReal.ofReal x ≤ 1 := fun hx => by simpa using hx
  have d0 : ∀ {x : ℝ}, x ≤ 1 → IsTimeLaw (ENNReal.ofReal x • Measure.dirac 0) := fun hx =>
    (isTimeLaw_dirac le_rfl).smul (p hx)
  refine ⟨e0.trans h.theEnd, fun m hm => ?_, fun a m n ha hm hn => ?_,
    fun k m n hk hm hn h1 => ?_, fun k μ n hk hμ hn hle => ?_, ?_,
    fun k μ ν n hk hμ h1 h2 hn h3 => ?_, fun k q q' n hq hlt hq' hk hn => ?_, ?_,
    fun k v v' n hv hv' hk hn => ?_⟩
  · refine (e m hm).trans ((h.sameData m hm).trans (e _ fun a ha => ?_).symm)
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
    exact ⟨one_pos, mul_pos (hm b hb).act_pos (hm b hb).vol_pos, (hm b hb).wait, (hm b hb).one_le⟩
  · rw [e _ (c ha hm), e _ hm, e _ (c ha hn), e _ hn]
    exact h.separate a m n ha hm hn
  · have em := e m hm
    have ga : ∀ a ∈ m.map k.after + n, a.Good := fun a ha => by
      rcases Multiset.mem_add.1 ha with ha | ha
      · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
        exact ⟨mul_pos hk.act_pos (hm b hb).act_pos, mul_pos hk.vol_pos (hm b hb).vol_pos,
          hk.wait.conv (hm b hb).wait, (hm b hb).one_le⟩
      · exact hn a ha
    have g0 : TimeDatum.Good { k with later := Φ 0 } :=
      ⟨hk.act_pos, hk.vol_pos, hk.wait, (e0.trans h.theEnd).ge⟩
    rw [e _ (c (a := { k with later := Φ m }) ⟨hk.act_pos, hk.vol_pos, hk.wait, h1⟩ hn),
      e _ (c g0 ga), em, e0]
    exact h.flat k m n hk hm hn (em ▸ h1)
  · rw [e _ (c hk hn), e _ (c (l hk hμ) hn)]
    exact h.sooner k μ n hk hμ hn hle
  · obtain ⟨d, q, hd, hq, hq1, hs⟩ := h.someWait
    refine ⟨d, q, hd, hq, hq1, fun k n hk hn => ?_⟩
    rw [e _ (c (l hk (d0 hq1)) hn), e _ (c (l hk (isTimeLaw_dirac hd.le)) hn)]
    exact hs k n hk hn
  · rw [e _ (c hk hn), e _ (c (l hk hμ) hn)] at h3
    rw [e _ (c (l hk h1) hn), e _ (c (l hk h2) hn)]
    exact h.exchange k μ ν n hk hμ h1 h2 hn h3
  · rw [e _ (c (l hk (d0 (hlt.le.trans hq'))) hn), e _ (c (l hk (d0 hq')) hn)]
    exact h.likelier k q q' n hq hlt hq' hk hn
  · have g : TimeDatum.Good ⟨1, 1, Measure.dirac 0, Φ 0⟩ :=
      ⟨one_pos, one_pos, isTimeLaw_dirac le_rfl, (e0.trans h.theEnd).ge⟩
    rw [e _ fun a ha => by rw [Multiset.mem_singleton.1 ha]; exact g, e0]
    exact h.unit
  · have hs := add_pos hv hv'
    have g : ∀ {u : ℝ}, 0 < u → u ≤ v + v' → TimeDatum.Good
        { k with vol := u, law := ENNReal.ofReal (u / (v + v')) • k.law } := fun hu hle =>
      ⟨hk.act_pos, hu, hk.wait.smul (p ((div_le_one hs).2 hle)), hk.one_le⟩
    rw [e _ (c (a := { k with vol := v + v' }) ⟨hk.act_pos, hs, hk.wait, hk.one_le⟩ hn),
      e _ (c (g hv (by linarith)) (c (g hv' (by linarith)) hn))]
    exact h.split k v v' n hv hv' hk hn

/-- **The axioms on the count characterise the count of the note, for any law of the time of
arrival.**

* `Φ`: a function of the waypoints

The result is: `Φ` meets the axioms exactly if there are an exponent `ζ > 0` and a discount rate
`ω ≥ 0` with `Φ = 1 + ∑ v^(1−ζ) (∫ e^(−ω t) dμ(t))^ζ x` on all good data. -/
theorem timeCount_iff (Φ : Multiset TimeDatum → ℝ) : TimeCountAxioms Φ ↔
    ∃ ζ ω : ℝ, 0 < ζ ∧ 0 ≤ ω ∧
      ∀ m : Multiset TimeDatum, (∀ e ∈ m, e.Good) → Φ m = timeCount ζ ω m := by
  constructor
  · intro h
    obtain ⟨ζ, ω, hζ, hω, h1⟩ := h.exists_one
    refine ⟨ζ, ω, hζ, hω, fun m hm => ?_⟩
    rw [h.sum hm, (timeCountAxioms_timeCount hζ hω).sum hm]
    exact congrArg (fun s => 1 + Multiset.sum s)
      (Multiset.map_congr rfl fun e he => by rw [h1 e (hm e he)])
  · rintro ⟨ζ, ω, hζ, hω, h⟩
    exact (timeCountAxioms_timeCount hζ hω).congr h

/-- **The two numbers are determined by the count.**

* `ζ`, `ω`, `ζ'`, `ω'`: two exponents and two discount rates (implicit)
* `hζ'`: the second exponent is positive
* `h`: the two counts agree on good data

The result is `ζ = ζ' ∧ ω = ω'`. -/
theorem timeCount_unique {ζ ω ζ' ω' : ℝ} (hζ' : 0 < ζ')
    (h : ∀ m : Multiset TimeDatum, (∀ e ∈ m, e.Good) → timeCount ζ ω m = timeCount ζ' ω' m) :
    ζ = ζ' ∧ ω = ω' := by
  have one : ∀ (z w : ℝ) (μ : Measure ℝ), timeCount z w {⟨1, 1, μ, 1⟩} = laplace w μ ^ z + 1 :=
    fun z w μ => by
      rw [← Multiset.cons_zero, timeCount_cons, timeCount_zero]
      show termReal z (1 * 1) (laplace w μ) * 1 + 1 = _
      rw [termReal, mul_one, mul_one, Real.one_rpow, one_mul]
  have get : ∀ μ, IsTimeLaw μ → laplace ω μ ^ ζ = laplace ω' μ ^ ζ' := fun μ hμ => by
    have h1 := h {⟨1, 1, μ, 1⟩} fun e he => by
      rw [Multiset.mem_singleton.1 he]; exact ⟨one_pos, one_pos, hμ, le_rfl⟩
    rw [one, one] at h1
    exact add_right_cancel h1
  have e1 : ζ = ζ' := by
    have h1 := get (ENNReal.ofReal (1 / 2) • Measure.dirac 0)
      ((isTimeLaw_dirac le_rfl).smul (by simp))
    rw [laplace_ofReal_dirac _ (by norm_num), laplace_ofReal_dirac _ (by norm_num), expFactor_zero,
      expFactor_zero, mul_one] at h1
    exact (Real.rpow_right_inj (by norm_num) (by norm_num)).1 h1
  refine ⟨e1, ?_⟩
  have h2 := get (Measure.dirac 1) (isTimeLaw_dirac zero_le_one)
  rw [laplace_dirac, laplace_dirac, e1] at h2
  have h3 := (Real.rpow_left_inj (Real.exp_pos _).le (Real.exp_pos _).le hζ'.ne').1 h2
  have h4 := Real.exp_injective h3
  linarith

end SafeAgents

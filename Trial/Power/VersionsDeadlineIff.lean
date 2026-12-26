import Trial.Power.VersionsDeadline

/-!
# No deadline but the present: the counts without the axiom that some wait is not fatal

`VersionsDeadline.lean` leaves out the axiom that at least one wait is not fatal
(`TimeCountRest`) and shows a further count that then fits: only what comes at once counts
(`nowCount`). Here it is shown that nothing else is added.

**The theorem** (`timeCountRest_iff`): the other axioms hold exactly for the counts of the note,
with `ζ > 0` and a discount rate `ω ≥ 0`, and for `nowCount ζ` with `ζ > 0`, which is the case
`ω = ∞`. So there is no count with a later deadline: if arriving for sure after one time `d₀ > 0`
counts nothing, then arriving after any time `d > 0` counts nothing
(`TimeCountRest.no_later_deadline`).

**The reason.** What a sure wait leaves is multiplied when waits add up. If the wait `d₀` leaves
nothing, neither does its half, nor the half of that, and a longer wait leaves no more than a
shorter one. If every sure wait leaves something, some wait is not fatal, and the theorem of
`SafeAgents/Power/RandCountIff.lean` applies. A random time lies between two laws: its chance to be
there at once, and the law in which all times below `ε` are put to 0 and all others to `ε`.
-/

namespace SafeAgents

open MeasureTheory Set Filter WholeCount
open scoped ENNReal Topology

namespace TimeCountRest

open TimeCountAxioms (onFinite)

variable {Φ : Multiset TimeDatum → ℝ}

/-! ### One waypoint -/

/-- the gain of a landing at once, as it comes from the finite theory.

* `Φ`: the function
* `ζ`: the exponent

The result is that proposition. -/
def GainNow (Φ : Multiset TimeDatum → ℝ) (ζ : ℝ) : Prop := ∀ v c x, 0 < v → 0 ≤ c → c ≤ 1 →
  1 ≤ x → gain (onFinite Φ) (nowDatum v c x) = termReal ζ v c * x

/-- one waypoint whose time has finitely many values.

* `Φ`, `ζ`: the function and the exponent (implicit)
* `h`: the axioms, `hζ`: the gain of a landing at once
* `e`: the waypoint (implicit), with `he`: its data are good

The result is that its count is `1 + w^(1−ζ) B x` with what its time leaves, `B`. -/
theorem one_finite {ζ : ℝ} (h : TimeCountRest Φ) (hζ : GainNow Φ ζ) {e : WayDatum} (he : e.Good) :
    Φ {e.toTime} =
      1 + (e.act * e.vol) ^ (1 - ζ) * lawGain (onFinite Φ) e.law * e.later := by
  have e1 : Φ {e.toTime} = Φ {e.joint.toTime} := by
    have h3 := h.sameData {e.toTime} fun a ha => by
      rw [Multiset.mem_singleton.1 ha]; exact he.toTime
    rwa [Multiset.map_singleton] at h3
  rw [e1, ← h.base.gain_joint hζ he]
  exact (add_sub_cancel (1 : ℝ) (Φ {e.joint.toTime})).symm

/-- what two laws leave is compared through the function.

* `Φ`: the function (implicit), with `h`: the axioms
* `μ`, `ν`: the laws (implicit), with `hμ`, `hν`: laws of waits
* `hle`: by every time the second has come with at least the same chance

The result is the inequality of what they leave. -/
theorem lawGain_mono (h : TimeCountRest Φ) {μ ν : Meas ℝ ℝ} (hμ : IsWaitLaw μ) (hν : IsWaitLaw ν)
    (hle : ∀ t, lawMeasure μ (Iic t) ≤ lawMeasure ν (Iic t)) :
    lawGain (onFinite Φ) μ ≤ lawGain (onFinite Φ) ν :=
  sub_le_sub_right (h.sooner ⟨1, 1, lawMeasure μ, 1⟩ (lawMeasure ν) 0
    ⟨one_pos, one_pos, isTimeLaw_lawMeasure hμ, le_rfl⟩ (isTimeLaw_lawMeasure hν)
      (fun a ha => absurd ha (Multiset.notMem_zero a)) hle) 1

/-- what two laws leave stays equal if the same law is added to both.

* `Φ`: the function (implicit), with `h`: the axioms
* `μ`, `μ'`, `ν`: the laws (implicit), with `hμ`, `hμ'`, `hν`: laws of waits, and `hs`, `hs'`: so
  are the two sums
* `e`: the first two leave the same

The result is the equation for the sums. -/
theorem lawGain_exchange (h : TimeCountRest Φ) {μ μ' ν : Meas ℝ ℝ} (hμ : IsWaitLaw μ)
    (hμ' : IsWaitLaw μ') (hν : IsWaitLaw ν) (hs : IsWaitLaw (μ + ν)) (hs' : IsWaitLaw (μ' + ν))
    (e : lawGain (onFinite Φ) μ = lawGain (onFinite Φ) μ') :
    lawGain (onFinite Φ) (μ + ν) = lawGain (onFinite Φ) (μ' + ν) := by
  have p := fun {κ : Meas ℝ ℝ} (hκ : IsWaitLaw κ) => (Meas.nonNeg_iff κ).1 hκ.sub.1
  have g : ∀ {κ : Meas ℝ ℝ}, IsWaitLaw κ → TimeDatum.Good ⟨1, 1, lawMeasure κ, 1⟩ :=
    fun hκ => ⟨one_pos, one_pos, isTimeLaw_lawMeasure hκ, le_rfl⟩
  have e1 : Φ {⟨1, 1, lawMeasure μ, 1⟩} = Φ {⟨1, 1, lawMeasure μ', 1⟩} := sub_left_injective e
  have a1 := lawMeasure_add (p hμ) (p hν)
  have a2 := lawMeasure_add (p hμ') (p hν)
  have e2 := h.exchange ⟨1, 1, lawMeasure μ, 1⟩ (lawMeasure μ') (lawMeasure ν) 0 (g hμ)
    (g hμ').wait (a1 ▸ (g hs).wait) (a2 ▸ (g hs').wait)
    (fun a ha => absurd ha (Multiset.notMem_zero a)) e1
  show Φ {⟨1, 1, lawMeasure (μ + ν), 1⟩} - 1 = Φ {⟨1, 1, lawMeasure (μ' + ν), 1⟩} - 1
  rw [a1, a2]
  exact congrArg (· - 1) e2

/-! ### Every sure wait leaves something, or none does -/

/-- **If one sure wait leaves something, some wait is not fatal.**

* `Φ`, `ζ`: the function and the exponent (implicit)
* `h`: the axioms, `h0`: `ζ > 0`, `hζ`: the gain of a landing at once
* `d`: the wait (implicit), with `hd`: it is positive, `hc`: it leaves something

The result is the axiom that was left out. -/
theorem someWait_of {ζ : ℝ} (h : TimeCountRest Φ) (h0 : 0 < ζ) (hζ : GainNow Φ ζ) {d : ℝ}
    (hd : 0 < d) (hc : 0 < lawGain (onFinite Φ) (Meas.pure d)) :
    TimeCountClause.someWait.Holds Φ := by
  set c := lawGain (onFinite Φ) (Meas.pure d) with hcd
  have hw : ∀ {t : ℝ}, 0 ≤ t → IsWaitLaw (Meas.pure t) := fun ht => by
    simpa using isWaitLaw_sure ht zero_le_one le_rfl
  have c1 : c ≤ 1 := by
    have e1 := BaseLaws.lawGain_now hζ 1 zero_le_one le_rfl
    rw [one_smul, Real.one_rpow] at e1
    rw [← e1]
    refine h.lawGain_mono (hw hd.le) (hw le_rfl) fun t => ?_
    rw [lawMeasure_pure, lawMeasure_pure, Measure.dirac_apply' _ measurableSet_Iic,
      Measure.dirac_apply' _ measurableSet_Iic]
    by_cases ht : d ≤ t
    · rw [indicator_of_mem (show d ∈ Iic t from ht),
        indicator_of_mem (show (0 : ℝ) ∈ Iic t from hd.le.trans ht)]
      exact le_refl (1 : ℝ≥0∞)
    · rw [indicator_of_notMem (show d ∉ Iic t from ht)]
      exact zero_le
  have p0 : 0 < c ^ (1 / ζ) := Real.rpow_pos_of_pos hc _
  have p1 : c ^ (1 / ζ) ≤ 1 := Real.rpow_le_one hc.le c1 (one_div_pos.2 h0).le
  have pz : (c ^ (1 / ζ)) ^ ζ = c := by
    rw [← Real.rpow_mul hc.le, one_div_mul_cancel h0.ne', Real.rpow_one]
  refine ⟨d, c ^ (1 / ζ), hd, p0, p1, fun k n hk hn => le_of_eq ?_⟩
  have g1 : WayDatum.Good ⟨k.act, k.vol, c ^ (1 / ζ) • Meas.pure 0, k.later⟩ :=
    ⟨hk.act_pos, hk.vol_pos, isWaitLaw_sure le_rfl p0.le p1, hk.one_le⟩
  have g2 : WayDatum.Good ⟨k.act, k.vol, Meas.pure d, k.later⟩ :=
    ⟨hk.act_pos, hk.vol_pos, hw hd.le, hk.one_le⟩
  have e1 := h.one_finite hζ g1
  have e2 := h.one_finite hζ g2
  have t1 := g1.toTime
  have t2 := g2.toTime
  simp only [WayDatum.toTime, lawMeasure_smul_pure, lawMeasure_pure] at e1 e2 t1 t2
  rw [BaseLaws.lawGain_now hζ _ p0.le p1, pz] at e1
  have none : ∀ a ∈ (0 : Multiset TimeDatum), a.Good := fun a ha =>
    absurd ha (Multiset.notMem_zero a)
  have s1 := h.separate _ n 0 t1 hn none
  have s2 := h.separate _ n 0 t2 hn none
  rw [Multiset.cons_zero, e1] at s1
  rw [Multiset.cons_zero, e2] at s2
  exact sub_left_injective (s1.trans s2.symm)

/-- **If no sure wait leaves anything, only the chance to be there at once counts.**

* `Φ`, `ζ`: the function and the exponent (implicit)
* `h`: the axioms, `h0`: `ζ > 0`, `hζ`: the gain of a landing at once
* `hc`: no sure wait leaves anything
* `e`: the waypoint (implicit), with `he`: its data are good

The result is the formula for one waypoint. -/
theorem one_now {ζ : ℝ} (h : TimeCountRest Φ) (h0 : 0 < ζ) (hζ : GainNow Φ ζ)
    (hc : ∀ d, 0 < d → lawGain (onFinite Φ) (Meas.pure d) = 0) {e : TimeDatum} (he : e.Good) :
    Φ {e} = 1 + termReal ζ (e.act * e.vol) (nowRead e.law) * e.later := by
  have hfin := he.wait.finite
  have none : ∀ a ∈ (0 : Multiset TimeDatum), a.Good := fun a ha =>
    absurd ha (Multiset.notMem_zero a)
  have hw : 0 ≤ (e.act * e.vol) ^ (1 - ζ) :=
    Real.rpow_nonneg (mul_pos he.act_pos he.vol_pos).le _
  have hx : 0 ≤ e.later := zero_le_one.trans he.one_le
  have q1 : ∀ s, (e.law s).toReal ≤ 1 := fun s => by
    have := ENNReal.toReal_mono ENNReal.one_ne_top ((measure_mono (subset_univ s)).trans
      he.wait.le_one)
    rwa [ENNReal.toReal_one] at this
  -- a law on 0 and one later time
  have two : ∀ p q ε : ℝ, 0 ≤ p → 0 ≤ q → p + q ≤ 1 → 0 < ε →
      IsWaitLaw (q • Meas.pure ε + p • Meas.pure 0) ∧
        lawGain (onFinite Φ) (q • Meas.pure ε + p • Meas.pure 0) = p ^ ζ := by
    intro p q ε hp hq hpq hε
    have w1 : IsWaitLaw (q • Meas.pure ε : Meas ℝ ℝ) :=
      isWaitLaw_sure hε.le hq (by linarith)
    have w2 : IsWaitLaw (p • Meas.pure 0 : Meas ℝ ℝ) := isWaitLaw_sure le_rfl hp (by linarith)
    have w0 : IsWaitLaw ((0 : ℝ) • Meas.pure 0 : Meas ℝ ℝ) :=
      isWaitLaw_sure le_rfl le_rfl zero_le_one
    have w3 : IsWaitLaw (q • Meas.pure ε + p • Meas.pure 0 : Meas ℝ ℝ) := isWaitLaw_add w1 w2 (by
      rw [mass_smul, mass_smul, Meas.mass_pure, Meas.mass_pure, mul_one, mul_one]; linarith)
    have e0 : lawGain (onFinite Φ) ((0 : ℝ) • Meas.pure 0) = 0 := by
      rw [BaseLaws.lawGain_now hζ 0 le_rfl zero_le_one, Real.zero_rpow h0.ne']
    have e1 : lawGain (onFinite Φ) (q • Meas.pure ε) = 0 := by
      rw [← waitConv_now_left, h.base.lawGain_conv hζ _ _ (isWaitLaw_sure le_rfl hq (by linarith))
        (by simpa using isWaitLaw_sure hε.le zero_le_one le_rfl), hc ε hε, mul_zero]
    refine ⟨w3, (h.lawGain_exchange w1 w0 w2 w3 (by rw [zero_smul, zero_add]; exact w2)
      (e1.trans e0.symm)).trans ?_⟩
    rw [zero_smul, zero_add, BaseLaws.lawGain_now hζ p hp (by linarith)]
  refine le_antisymm ?_ ?_
  · -- all times below `ε` put to 0, all others to `ε`
    set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hεd
    have hε : ∀ n, 0 < ε n := fun n => Nat.one_div_pos_of_nat
    have up : ∀ n, Φ {e} ≤
        1 + (e.act * e.vol) ^ (1 - ζ) * (e.law (Iio (ε n))).toReal ^ ζ * e.later := by
      intro n
      set P := (e.law (Iio (ε n))).toReal with hP
      set Q := (e.law (Ici (ε n))).toReal with hQ
      have hsum : e.law (Iio (ε n)) + e.law (Ici (ε n)) = e.law univ := by
        rw [← Iio_union_Ici (a := ε n), measure_union (Iio_disjoint_Ici le_rfl) measurableSet_Ici]
      have hPQ : P + Q ≤ 1 := by
        rw [hP, hQ, ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hsum]
        exact q1 _
      obtain ⟨w, g⟩ := two P Q (ε n) ENNReal.toReal_nonneg ENNReal.toReal_nonneg hPQ (hε n)
      have k : WayDatum.Good ⟨e.act, e.vol, Q • Meas.pure (ε n) + P • Meas.pure 0, e.later⟩ :=
        ⟨he.act_pos, he.vol_pos, w, he.one_le⟩
      have e1 := h.one_finite hζ k
      rw [show lawGain (onFinite Φ) (WayDatum.law ⟨e.act, e.vol, Q • Meas.pure (ε n) +
        P • Meas.pure 0, e.later⟩) = _ from g] at e1
      refine (h.sooner e (lawMeasure (Q • Meas.pure (ε n) + P • Meas.pure 0)) 0 he k.toTime.wait
        none fun t => ?_).trans e1.le
      have nn : ∀ {r t : ℝ}, 0 ≤ r → ∀ d, 0 ≤ (r • Meas.pure t : Meas ℝ ℝ) d := fun hr d => by
        rw [smul_pure, Finsupp.single_apply]
        split_ifs
        exacts [hr, le_rfl]
      rw [lawMeasure_add (nn ENNReal.toReal_nonneg) (nn ENNReal.toReal_nonneg),
        lawMeasure_smul_pure, lawMeasure_smul_pure,
        ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _),
        add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ measurableSet_Iic,
        Measure.dirac_apply' _ measurableSet_Iic, smul_eq_mul, smul_eq_mul]
      rcases lt_or_ge t 0 with ht | ht
      · refine le_trans (le_of_eq ?_) zero_le
        exact measure_mono_null (fun s hs => lt_of_le_of_lt hs ht) he.wait.nonneg
      · rw [indicator_of_mem (show (0 : ℝ) ∈ Iic t from ht), Pi.one_apply, mul_one]
        rcases lt_or_ge t (ε n) with h2 | h2
        · exact (measure_mono fun s hs => lt_of_le_of_lt hs h2).trans le_add_self
        · rw [indicator_of_mem (show ε n ∈ Iic t from h2), Pi.one_apply, mul_one, add_comm, hsum]
          exact measure_mono (subset_univ _)
    have hI : ⋂ n, Iio (ε n) = Iic (0 : ℝ) := by
      ext s
      simp only [mem_iInter, mem_Iio, mem_Iic]
      refine ⟨fun hs => ?_, fun hs n => hs.trans_lt (hε n)⟩
      by_contra hc'
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (not_le.1 hc')
      exact lt_asymm (hs n) hn
    have anti : Antitone fun n => Iio (ε n) := fun n m hnm =>
      Iio_subset_Iio (Nat.one_div_le_one_div hnm)
    have lim := tendsto_measure_iInter_atTop (μ := e.law)
      (fun n => (measurableSet_Iio : MeasurableSet (Iio (ε n))).nullMeasurableSet) anti
        ⟨0, measure_ne_top _ _⟩
    have h00 : e.law (Iic 0) = e.law {0} := by
      rw [← Iio_union_right, measure_union (by simp) (measurableSet_singleton 0),
        he.wait.nonneg, zero_add]
    rw [hI, h00] at lim
    have lim2 := (((((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim).rpow_const (p := ζ)
      (Or.inr h0.le)).const_mul ((e.act * e.vol) ^ (1 - ζ))).mul_const e.later).const_add 1
    exact ge_of_tendsto' lim2 up
  · -- the chance to be there at once
    have hn0 : 0 ≤ nowRead e.law := ENNReal.toReal_nonneg
    have w := isWaitLaw_sure (le_refl (0 : ℝ)) hn0 (q1 {0})
    have k : WayDatum.Good ⟨e.act, e.vol, nowRead e.law • Meas.pure 0, e.later⟩ :=
      ⟨he.act_pos, he.vol_pos, w, he.one_le⟩
    have e1 := h.one_finite hζ k
    rw [show lawGain (onFinite Φ) (WayDatum.law ⟨e.act, e.vol, nowRead e.law • Meas.pure 0,
      e.later⟩) = _ from BaseLaws.lawGain_now hζ _ hn0 (q1 {0})] at e1
    refine e1.ge.trans (h.sooner _ e.law 0 k.toTime he.wait none fun t => ?_)
    show lawMeasure (nowRead e.law • Meas.pure 0) (Iic t) ≤ _
    rw [lawMeasure_smul_pure, nowRead, ENNReal.ofReal_toReal (measure_ne_top _ _), smul_apply,
      Measure.dirac_apply' _ measurableSet_Iic, smul_eq_mul]
    by_cases ht : (0 : ℝ) ∈ Iic t
    · rw [indicator_of_mem ht, Pi.one_apply, mul_one]
      exact measure_mono (singleton_subset_iff.2 ht)
    · rw [indicator_of_notMem ht, mul_zero]
      exact zero_le

/-- **What sure waits leave**: all of them something, or none of them anything.

* `Φ`, `ζ`: the function and the exponent (implicit)
* `h`: the axioms, `h0`: `ζ > 0`, `hζ`: the gain of a landing at once
* `d₀`: a wait (implicit), with `hd₀`: it is positive, `hz`: it leaves nothing
* `d`: any positive wait, with `hd`

The result is that it leaves nothing. -/
theorem lawGain_none {ζ : ℝ} (h : TimeCountRest Φ) (h0 : 0 < ζ) (hζ : GainNow Φ ζ) {d₀ : ℝ}
    (hd₀ : 0 < d₀) (hz : lawGain (onFinite Φ) (Meas.pure d₀) = 0) (d : ℝ) (hd : 0 < d) :
    lawGain (onFinite Φ) (Meas.pure d) = 0 := by
  have hw : ∀ {t : ℝ}, 0 ≤ t → IsWaitLaw (Meas.pure t) := fun ht => by
    simpa using isWaitLaw_sure ht zero_le_one le_rfl
  by_contra hne
  have hpos : 0 < lawGain (onFinite Φ) (Meas.pure d) := by
    refine lt_of_le_of_ne ?_ (Ne.symm hne)
    have e0 : lawGain (onFinite Φ) ((0 : ℝ) • Meas.pure 0) = 0 := by
      rw [BaseLaws.lawGain_now hζ 0 le_rfl zero_le_one, Real.zero_rpow h0.ne']
    rw [← e0]
    refine h.lawGain_mono (isWaitLaw_sure le_rfl le_rfl zero_le_one) (hw hd.le) fun t => ?_
    rw [lawMeasure_smul_pure, ENNReal.ofReal_zero, zero_smul]
    exact zero_le
  -- then every multiple of `d` leaves something, and one of them is later than `d₀`
  have mult : ∀ n : ℕ, 0 < lawGain (onFinite Φ) (Meas.pure ((n + 1 : ℕ) * d)) := by
    intro n
    induction n with
    | zero => simpa using hpos
    | succ n ih =>
      have e1 : ((n + 1 + 1 : ℕ) : ℝ) * d = ((n + 1 : ℕ) : ℝ) * d + d := by push_cast; ring
      rw [e1, ← waitConv_sure, h.base.lawGain_conv hζ _ _ (hw (by positivity)) (hw hd.le)]
      exact mul_pos ih hpos
  obtain ⟨n, hn⟩ := exists_nat_gt (d₀ / d)
  have h1 : d₀ ≤ ((n + 1 : ℕ) : ℝ) * d := by
    have := (div_lt_iff₀ hd).1 hn
    push_cast
    nlinarith
  refine absurd (h.lawGain_mono (hw (hd₀.le.trans h1)) (hw hd₀.le) fun t => ?_)
    (not_le.2 (hz ▸ mult n))
  rw [lawMeasure_pure, lawMeasure_pure, Measure.dirac_apply' _ measurableSet_Iic,
    Measure.dirac_apply' _ measurableSet_Iic]
  by_cases ht : ((n + 1 : ℕ) : ℝ) * d ≤ t
  · rw [indicator_of_mem (show _ ∈ Iic t from ht),
      indicator_of_mem (show d₀ ∈ Iic t from h1.trans ht)]
    exact le_refl (1 : ℝ≥0∞)
  · rw [indicator_of_notMem (show _ ∉ Iic t from ht)]
    exact zero_le

/-- **If one sure wait counts nothing, only what comes at once counts.**

* `Φ`: the function (implicit), with `h`: the axioms
* `d₀`: a wait (implicit), with `hd₀`: it is positive
* `hz`: one goal as good as staying, reached for sure after `d₀`, counts nothing

The result is an exponent `ζ > 0` with `Φ = nowCount ζ` on all good data. -/
theorem deadline (h : TimeCountRest Φ) {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hz : Φ {⟨1, 1, Measure.dirac d₀, 1⟩} = 1) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ m : Multiset TimeDatum, (∀ e ∈ m, e.Good) → Φ m = nowCount ζ m := by
  obtain ⟨ζ, h0, hζ⟩ := h.base.exists_exponent
  refine ⟨ζ, h0, fun m hm => ?_⟩
  have hz' : lawGain (onFinite Φ) (Meas.pure d₀) = 0 := by
    show Φ {⟨1, 1, lawMeasure (Meas.pure d₀), 1⟩} - 1 = 0
    rw [lawMeasure_pure, hz, sub_self]
  rw [h.sum hm, nowCount]
  refine congrArg (fun s => 1 + Multiset.sum s) (Multiset.map_congr rfl fun e he => ?_)
  rw [h.one_now h0 hζ (h.lawGain_none h0 hζ hd₀ hz') (hm e he), add_sub_cancel_left]

/-- **There is no later deadline**: if one goal as good as staying counts nothing after a sure wait
`d₀ > 0`, then after any wait `d > 0` every waypoint counts nothing.

* `Φ`: the function (implicit), with `h`: the axioms
* `d₀`: a wait (implicit), with `hd₀`: it is positive, `hz`: it counts nothing
* `k`, `n`: the waypoint (implicit) and the others (implicit), with `hk`, `hn`: their data are good
* `d`: the time of arrival (implicit), with `hd`: it is greater than 0

The result is that the waypoint adds nothing to the count. -/
theorem no_later_deadline (h : TimeCountRest Φ) {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hz : Φ {⟨1, 1, Measure.dirac d₀, 1⟩} = 1) {k : TimeDatum} {n : Multiset TimeDatum}
    (hk : k.Good) (hn : ∀ a ∈ n, a.Good) {d : ℝ} (hd : 0 < d) :
    Φ ({ k with law := Measure.dirac d } ::ₘ n) = Φ n := by
  obtain ⟨ζ, h0, h1⟩ := h.deadline hd₀ hz
  rw [h1 n hn, h1 _ fun a ha => ?_, nowCount_later h0 k n hd]
  rcases Multiset.mem_cons.1 ha with rfl | ha
  · exact ⟨hk.act_pos, hk.vol_pos, isTimeLaw_dirac hd.le, hk.one_le⟩
  · exact hn a ha

end TimeCountRest

/-! ### The theorem -/

/-- **Without the axiom that some wait is not fatal there is one further kind of count**: the one
in which only what comes at once counts.

* `Φ`: a function of the waypoints

The result is: `Φ` meets the other axioms exactly if there is an exponent `ζ > 0` such that on all
good data `Φ = 1 + ∑ v^(1−ζ) (∫ e^(−ω t) dμ(t))^ζ x` for some rate `ω ≥ 0`, or
`Φ = 1 + ∑ v^(1−ζ) μ({0})^ζ x`. -/
theorem timeCountRest_iff (Φ : Multiset TimeDatum → ℝ) : TimeCountRest Φ ↔ ∃ ζ : ℝ, 0 < ζ ∧
    ((∃ ω : ℝ, 0 ≤ ω ∧ ∀ m : Multiset TimeDatum, (∀ e ∈ m, e.Good) → Φ m = timeCount ζ ω m) ∨
      ∀ m : Multiset TimeDatum, (∀ e ∈ m, e.Good) → Φ m = nowCount ζ m) := by
  constructor
  · intro h
    by_cases hz : Φ {⟨1, 1, Measure.dirac 1, 1⟩} = 1
    · obtain ⟨ζ, h0, h1⟩ := h.deadline one_pos hz
      exact ⟨ζ, h0, Or.inr h1⟩
    · obtain ⟨ζ, h0, hζ⟩ := h.base.exists_exponent
      have hpos : 0 < WholeCount.lawGain (TimeCountAxioms.onFinite Φ) (Meas.pure 1) := by
        by_contra hc
        have e0 : WholeCount.lawGain (TimeCountAxioms.onFinite Φ) ((0 : ℝ) • Meas.pure 0) = 0 := by
          rw [BaseLaws.lawGain_now hζ 0 le_rfl zero_le_one, Real.zero_rpow h0.ne']
        have h2 : WholeCount.lawGain (TimeCountAxioms.onFinite Φ) (Meas.pure 1) = 0 := by
          refine le_antisymm (not_lt.1 hc) ?_
          rw [← e0]
          refine h.lawGain_mono (isWaitLaw_sure le_rfl le_rfl zero_le_one)
            (by simpa using isWaitLaw_sure (zero_le_one : (0 : ℝ) ≤ 1) zero_le_one le_rfl)
              fun t => ?_
          rw [lawMeasure_smul_pure, ENNReal.ofReal_zero, zero_smul]
          exact zero_le
        have h3 : Φ {⟨1, 1, lawMeasure (Meas.pure 1), 1⟩} - 1 = 0 := h2
        rw [lawMeasure_pure] at h3
        exact hz (sub_eq_zero.1 h3)
      obtain ⟨ζ', ω, h0', hω, h1⟩ := (timeCount_iff Φ).1
        ((timeCountAxioms_iff_rest Φ).2 ⟨h, h.someWait_of h0 hζ one_pos hpos⟩)
      exact ⟨ζ', h0', Or.inl ⟨ω, hω, h1⟩⟩
  · rintro ⟨ζ, h0, ⟨ω, hω, h⟩ | h⟩
    · exact ((timeCountAxioms_iff_rest _).1 (timeCountAxioms_timeCount h0 hω)).1.congr h
    · exact (timeCountRest_nowCount h0).congr h

end SafeAgents

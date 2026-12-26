import Trial.Power.RandNeededCountRead

/-!
# A count without the axiom that some wait is not fatal

One axiom on the count of one person says that at least one wait is not fatal: arriving for sure
after some time `d > 0` counts no less than arriving at once with some chance `p > 0`. This file
leaves it out (`TimeCountRest`) and shows a further count that then fits, for each `ζ > 0`:

`V = 1 + ∑ v^(1−ζ) μ({0})^ζ V(s′)` (`nowCount`),

in which `μ({0})` is the chance to be there at once. Whatever comes later, however soon, counts
nothing (`nowCount_later`). It meets all the other axioms (`timeCountRest_nowCount`) and not the one
left out (`not_someWait_nowCount`). `VersionsDeadlineIff.lean` shows that it is the only further
kind; so a time greater than 0 after which goals stop to count is not possible.

The axioms speak of data that a sound model can have; a function that agrees on these with one that
meets them meets them, too (`TimeCountRest.congr`).
-/

namespace SafeAgents

open MeasureTheory Set WholeCount
open scoped ENNReal

/-- **The axioms on the count without "some wait is not fatal"**: the fields are those of
`TimeCountAxioms` without `someWait`.

* `Φ`: the function of the waypoints

The result is a proposition, the conjunction of the fields. -/
structure TimeCountRest (Φ : Multiset TimeDatum → ℝ) : Prop where
  /-- (V0) with no waypoint the count is 1 -/
  theEnd : Φ 0 = 1
  /-- (V1) of the weight of the action and the volume only the product counts -/
  sameData : ∀ m : Multiset TimeDatum, (∀ e ∈ m, e.Good) → Φ m = Φ (m.map TimeDatum.joint)
  /-- (V2) the difference that a waypoint makes does not depend on the other waypoints -/
  separate : ∀ (e : TimeDatum) m n, e.Good → (∀ a ∈ m, a.Good) → (∀ a ∈ n, a.Good) →
    Φ (e ::ₘ m) - Φ m = Φ (e ::ₘ n) - Φ n
  /-- (V3) a goal is a path: the waypoints `m` after `k` may be listed as waypoints themselves -/
  flat : ∀ (k : TimeDatum) m n, k.Good → (∀ a ∈ m, a.Good) → (∀ a ∈ n, a.Good) → 1 ≤ Φ m →
    Φ ({ k with later := Φ m } ::ₘ n) = Φ ({ k with later := Φ 0 } ::ₘ (m.map k.after + n))
  /-- (V4) if by every time the arrival is at least as likely, the waypoint does not count less -/
  sooner : ∀ (k : TimeDatum) (μ : Measure ℝ) n, k.Good → IsTimeLaw μ → (∀ a ∈ n, a.Good) →
    (∀ t, k.law (Iic t) ≤ μ (Iic t)) → Φ (k ::ₘ n) ≤ Φ ({ k with law := μ } ::ₘ n)
  /-- (V4) laws that count alike may be exchanged -/
  exchange : ∀ (k : TimeDatum) (μ ν : Measure ℝ) n, k.Good → IsTimeLaw μ →
    IsTimeLaw (k.law + ν) → IsTimeLaw (μ + ν) → (∀ a ∈ n, a.Good) →
      Φ (k ::ₘ n) = Φ ({ k with law := μ } ::ₘ n) →
        Φ ({ k with law := k.law + ν } ::ₘ n) = Φ ({ k with law := μ + ν } ::ₘ n)
  /-- (V5) a larger probability counts more -/
  likelier : ∀ (k : TimeDatum) (p p' : ℝ) n, 0 ≤ p → p < p' → p' ≤ 1 → k.Good →
    (∀ a ∈ n, a.Good) → Φ ({ k with law := ENNReal.ofReal p • Measure.dirac 0 } ::ₘ n) <
      Φ ({ k with law := ENNReal.ofReal p' • Measure.dirac 0 } ::ₘ n)
  /-- (V5) one more goal as good as staying doubles the count -/
  unit : Φ {⟨1, 1, Measure.dirac 0, Φ 0⟩} = 2 * Φ 0
  /-- (V6) a state split in two counts the same -/
  split : ∀ (k : TimeDatum) (v v' : ℝ) n, 0 < v → 0 < v' → k.Good → (∀ a ∈ n, a.Good) →
    Φ ({ k with vol := v + v' } ::ₘ n) =
      Φ ({ k with vol := v, law := ENNReal.ofReal (v / (v + v')) • k.law } ::ₘ
        { k with vol := v', law := ENNReal.ofReal (v' / (v + v')) • k.law } ::ₘ n)

/-- the whole list is this one and the axiom that some wait is not fatal.

* `Φ`: the function of the waypoints

The result is the equivalence. -/
theorem timeCountAxioms_iff_rest (Φ : Multiset TimeDatum → ℝ) :
    TimeCountAxioms Φ ↔ TimeCountRest Φ ∧ TimeCountClause.someWait.Holds Φ :=
  ⟨fun h => ⟨⟨h.theEnd, h.sameData, h.separate, h.flat, h.sooner, h.exchange, h.likelier, h.unit,
    h.split⟩, h.someWait⟩, fun ⟨h, hs⟩ => ⟨h.theEnd, h.sameData, h.separate, h.flat, h.sooner, hs,
      h.exchange, h.likelier, h.unit, h.split⟩⟩

/-- **These axioms speak about good data only.**

* `Φ`, `Ψ`: two functions (implicit)
* `h`: `Ψ` meets the axioms
* `e`: the functions agree on good data

The result is that `Φ` meets the axioms. -/
theorem TimeCountRest.congr {Φ Ψ : Multiset TimeDatum → ℝ} (h : TimeCountRest Ψ)
    (e : ∀ m : Multiset TimeDatum, (∀ a ∈ m, a.Good) → Φ m = Ψ m) : TimeCountRest Φ := by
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
    fun k m n hk hm hn h1 => ?_, fun k μ n hk hμ hn hle => ?_,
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

/-! ### Only what comes at once counts -/

/-- **The count in which only what comes at once counts**: `1 + ∑ v^(1−ζ) μ({0})^ζ x`.

* `ζ`: the exponent
* `m`: the waypoints

The result is a real. -/
noncomputable def nowCount (ζ : ℝ) (m : Multiset TimeDatum) : ℝ :=
  1 + (m.map fun e => termReal ζ (e.act * e.vol) (nowRead e.law) * e.later).sum

/-- the chance to be there at once grows if by every time the arrival is at least as likely.

* `μ`, `ν`: the laws (implicit), with `hν`: the second is the law of a wait
* `h`: the comparison

The result is the inequality. -/
theorem nowRead_mono {μ ν : Measure ℝ} (hν : IsTimeLaw ν) (h : ∀ t, μ (Iic t) ≤ ν (Iic t)) :
    nowRead μ ≤ nowRead ν := by
  have := hν.finite
  refine ENNReal.toReal_mono (measure_ne_top ν _) ?_
  calc μ {0} ≤ μ (Iic 0) := measure_mono (singleton_subset_iff.2 (mem_Iic.2 le_rfl))
    _ ≤ ν (Iic 0) := h 0
    _ = ν (Iio 0 ∪ {0}) := by rw [Iio_union_right]
    _ ≤ ν (Iio 0) + ν {0} := measure_union_le _ _
    _ = ν {0} := by rw [hν.nonneg, zero_add]

/-- a sure later time is read as 0.

* `d`: the time (implicit), with `hd`: it is greater than 0

The result is `nowRead δ_d = 0`. -/
theorem nowRead_dirac {d : ℝ} (hd : 0 < d) : nowRead (Measure.dirac d) = 0 := by
  rw [nowRead, Measure.dirac_apply' _ (measurableSet_singleton 0),
    indicator_of_notMem (fun h => hd.ne' (mem_singleton_iff.1 h)), ENNReal.toReal_zero]

/-- the count with one more waypoint.

* `ζ`: the exponent
* `e`, `m`: the waypoint and the others

The result is the term of `e` plus the count of the others. -/
theorem nowCount_cons (ζ : ℝ) (e : TimeDatum) (m : Multiset TimeDatum) : nowCount ζ (e ::ₘ m) =
    termReal ζ (e.act * e.vol) (nowRead e.law) * e.later + nowCount ζ m := by
  rw [nowCount, nowCount, Multiset.map_cons, Multiset.sum_cons]
  ring

/-- **What comes later counts nothing, however soon it comes.**

* `ζ`: the exponent (implicit), with `hζ`: it is positive
* `k`: the waypoint, `m`: the others
* `d`: the time of arrival (implicit), with `hd`: it is greater than 0

The result is that the waypoint adds nothing. -/
theorem nowCount_later {ζ : ℝ} (hζ : 0 < ζ) (k : TimeDatum) (m : Multiset TimeDatum) {d : ℝ}
    (hd : 0 < d) : nowCount ζ ({ k with law := Measure.dirac d } ::ₘ m) = nowCount ζ m := by
  rw [nowCount_cons]
  show termReal ζ (k.act * k.vol) (nowRead (Measure.dirac d)) * k.later + _ = _
  rw [nowRead_dirac hd, termReal, Real.zero_rpow hζ.ne', mul_zero, zero_mul, zero_add]

/-- **The count in which only what comes at once counts meets all the other axioms.**

* `ζ`: the exponent (implicit), with `hζ`: it is positive

The result is `TimeCountRest (nowCount ζ)`. -/
theorem timeCountRest_nowCount {ζ : ℝ} (hζ : 0 < ζ) : TimeCountRest (nowCount ζ) := by
  have hB := linRead_nowRead
  set B : Measure ℝ → ℝ := fun μ => nowRead μ ^ ζ with hBd
  have hF : TimeFamBase id id B := ⟨fun _ _ _ h => h, fun _ h => one_pos.trans_le h,
    fun μ _ => Real.rpow_nonneg (hB.nonneg μ) ζ⟩
  have c : ∀ a : TimeCountClause, a ≠ .someWait → a.Holds (timeFam id id (1 - ζ) (1 - ζ) B) := by
    intro a ha
    refine timeFam_holds hF a ?_
    cases a with
    | theEnd => exact rfl
    | sameData => exact rfl
    | separate => exact ⟨0, fun y => (add_zero y).symm⟩
    | flat => exact ⟨fun y _ => (add_sub_cancel (1 : ℝ) y).symm, fun μ ν h1 h2 => by
        simp only [hBd]
        rw [hB.conv μ ν h1 h2, Real.mul_rpow (hB.nonneg μ) (hB.nonneg ν)]⟩
    | sooner => exact fun μ ν _ hν h => Real.rpow_le_rpow (hB.nonneg μ) (nowRead_mono hν h) hζ.le
    | someWait => exact absurd rfl ha
    | exchange =>
      intro μ μ' ν h1 h2 h3 _ e
      have h4 : IsTimeLaw ν := h3.mono (Measure.le_add_left le_rfl)
      have e' := (Real.rpow_left_inj (hB.nonneg μ) (hB.nonneg μ') hζ.ne').1 e
      simp only [hBd]
      rw [hB.add μ ν h1 h4, hB.add μ' ν h2 h4, e']
    | unit => exact ⟨by simp only [hBd]; rw [hB.now, Real.one_rpow], by
        show (1 : ℝ) + 1 = 2 * 1; norm_num⟩
    | split =>
      intro μ r _ hr _
      simp only [hBd]
      rw [hB.smul r μ hr.le, Real.mul_rpow hr.le (hB.nonneg μ), sub_sub_cancel]
  refine TimeCountRest.congr (Ψ := timeFam id id (1 - ζ) (1 - ζ) B) ⟨c .theEnd nofun,
    c .sameData nofun, c .separate nofun, c .flat nofun, c .sooner nofun, c .exchange nofun,
    fun k p p' n hp hlt _ hk _ => ?_, c .unit nofun, c .split nofun⟩ fun m hm => ?_
  · rw [timeFam_cons, timeFam_cons]
    refine add_lt_add_right (add_lt_add_left (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ?_
      (mul_pos (Real.rpow_pos_of_pos hk.act_pos _) (Real.rpow_pos_of_pos hk.vol_pos _)))
        (one_pos.trans_le hk.one_le)) _) _
    simp only [hBd]
    rw [hB.smul p _ hp, hB.smul p' _ (hp.trans hlt.le), hB.now, mul_one, mul_one]
    exact Real.rpow_lt_rpow hp hlt hζ
  · refine congrArg (fun s => 1 + Multiset.sum s) (Multiset.map_congr rfl fun e he => ?_)
    show termReal ζ (e.act * e.vol) (nowRead e.law) * e.later =
      e.act ^ (1 - ζ) * e.vol ^ (1 - ζ) * nowRead e.law ^ ζ * e.later
    rw [termReal, Real.mul_rpow (hm e he).act_pos.le (hm e he).vol_pos.le]

/-- **In this count every wait is fatal.**

* `ζ`: the exponent (implicit), with `hζ`: it is positive

The result is that the axiom left out fails. -/
theorem not_someWait_nowCount {ζ : ℝ} (hζ : 0 < ζ) :
    ¬ TimeCountClause.someWait.Holds (nowCount ζ) := by
  rintro ⟨d, p, hd, hp, -, h⟩
  have h1 := h ⟨1, 1, Measure.dirac 0, 1⟩ 0 ⟨one_pos, one_pos, isTimeLaw_dirac le_rfl, le_rfl⟩
    fun a ha => absurd ha (Multiset.notMem_zero a)
  rw [nowCount_later hζ _ 0 hd, nowCount_cons] at h1
  have h2 : 0 < termReal ζ (1 * 1) (nowRead (ENNReal.ofReal p • Measure.dirac 0)) * 1 := by
    rw [linRead_nowRead.smul p _ hp.le, linRead_nowRead.now, mul_one, mul_one, mul_one, termReal,
      Real.one_rpow, one_mul]
    exact Real.rpow_pos_of_pos hp ζ
  exact absurd h1 (not_le.2 (lt_add_of_pos_left _ h2))

/-! ### What these axioms give at once -/

namespace TimeCountRest

open TimeCountAxioms (onFinite anyWeight good_of_fits)

variable {Φ : Multiset TimeDatum → ℝ}

/-- on laws with finitely many values the axioms are those of the finite theory (as
`TimeCountAxioms.base`, which has one axiom more).

* `Φ`: the function (implicit)
* `h`: it meets the axioms

The result is `BaseLaws` for the restriction. -/
theorem base (h : TimeCountRest Φ) :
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

/-- the count is a sum over the waypoints (as `TimeCountAxioms.sum`, which has one axiom more).

* `Φ`: the function (implicit)
* `h`: it meets the axioms
* `m`: the waypoints (implicit)
* `hm`: their data are good

The result is `Φ m = 1 + ∑ (Φ {e} − 1)`. -/
theorem sum (h : TimeCountRest Φ) {m : Multiset TimeDatum} (hm : ∀ e ∈ m, e.Good) :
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

end TimeCountRest

end SafeAgents

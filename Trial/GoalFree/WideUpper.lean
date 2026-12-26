import Trial.GoalFree.WideWaits

/-!
# Power without goals: no more power than the metric (trial, for review)

Let `Y` meet the five axioms on a class of wide prospects to which all bounded ones belong, and let
`ζ` and `r` be the numbers that it shows on prospects with finitely many outcomes. Here
`Y S ≤ widePower ζ r S` is proved for every bounded prospect `S` (`FiveOn.le_widePower`).

The idea: `S` is compared with two unrelated steps. First the outcome comes by itself, now, with a
density a little above the one of the best plans of `S`. Then a random wait is chosen among all
that have a mean discount of at most `β` (`waits r β`). For every plan of `S`, thinned by a fixed
factor, there is a choice of waits that does at least as well (`plan_exists`, from `pace_law` in
`WideWaits.lean`). So the powers can be compared by the axiom on further plans (`FiveOn.compare`),
and taken apart by the one on two unrelated prospects. The thinning and the choice of waits cancel,
since on prospects with finitely many outcomes `Y` is the metric; what remains is the first step,
whose power is bounded in `WideNow.lean` (`FiveOn.le_simple`). At last the density comes down to
the one of the best plans.

* `waits r β`: one outcome, and as plans all laws of a wait whose mean discount is at most `β`.
* `FiveOn.compare`: the comparison.
* `FiveOn.le_simple`: the bound by a density with finitely many values that leaves a little room.
* `FiveOn.le_widePower`: the bound by the metric.

**Status**: no definition for review, only means of proof; no `sorry`.
-/

namespace SafeAgents

open MeasureTheory Set ProbabilityTheory Pool

open scoped ENNReal NNReal

namespace GoalFree

variable {D : WideProspect → Prop} {Y : WideProspect → EReal}

/-! ### Prospects with one outcome -/

/-- The law of a prospect with one outcome.

* `A`: the plans (implicit)
* `[Nonempty A]`: `A` is not empty
* `hQ`: `MeasurableSet Q`
* `law`, `vol`: the laws and the volume of the prospect
* `a`: the plan
* `Q`: the set of outcomes and times (implicit), with `hQ`: it is measurable

The result is the equation. -/
theorem wide_law_unit {A : Type} [Nonempty A] (law : A → Unit → Measure ℝ) (vol : Unit → ℝ)
    (a : A) {Q : Set (Unit × ℝ)} (hQ : MeasurableSet Q) :
    (⟨Unit, A, law, vol⟩ : Prospect).wide.law a Q = law a () (Prod.mk () ⁻¹' Q) := by
  refine (congrArg (fun μ : Measure (Unit × ℝ) => μ Q)
    (Fintype.sum_unique fun y : Unit => (law a y).map (Prod.mk y))).trans ?_
  exact Measure.map_apply measurable_prodMk_left hQ

/-- **The laws of a wait whose mean discount is at most `β`**: measures on the times, of a mass of
at most 1, with nothing before the time 0.

* `r`: the rate
* `β`: the bound of the mean discount

The result is a type. -/
def WaitPlan (r β : ℝ) : Type :=
  {μ : Measure ℝ // μ univ ≤ 1 ∧ μ (Iio 0) = 0 ∧ meanDisc r μ ≤ ENNReal.ofReal β}

/-- There is always such a law: nothing at all.

* `r`: the rate
* `β`: the bound of the mean discount

The result is that the type has an element. -/
instance (r β : ℝ) : Nonempty (WaitPlan r β) := ⟨⟨0, by simp, by simp, by simp [meanDisc]⟩⟩

/-- **A choice among waits**: one outcome of the volume 1, and as plans all laws of a wait whose
mean discount is at most `β`.

* `r`: the rate
* `β`: the bound of the mean discount

The result is a prospect with one outcome. -/
noncomputable def waits (r β : ℝ) : Prospect where
  Out := Unit
  Opt := WaitPlan r β
  ne := inferInstance
  law := fun μ _ => μ.1
  vol := fun _ => 1

/-- The laws of a prospect hold.

* `h0`, `h1`: `0 < β`; `β ≤ 1`
* `r`: the rate
* `β`: the mean discount (implicit), with `h0`, `h1`: it is positive and at most 1

The result is the laws of a prospect with finitely many outcomes. -/
theorem waits_ok (r : ℝ) {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1) : (waits r β).Ok where
  mass := fun μ => by
    change ∑ _y : Unit, μ.1 univ ≤ 1
    simpa using μ.2.1
  later := fun μ _ => μ.2.2.1
  vol := fun _ => one_pos
  some := by
    refine ⟨⟨ENNReal.ofReal β • Measure.dirac 0, ?_, ?_, ?_⟩, (), ?_⟩
    · simpa using h1
    · simp
    · rw [meanDisc_smul, meanDisc_dirac]
      simp
    · intro h
      have := congrArg (fun μ : Measure ℝ => μ univ) h
      simp [waits, h0.not_ge] at this

/-- **The value of a choice among waits** is `β ^ ζ`: some wait reaches the bound.

* `hζ`, `h0`, `h1`, `hr`: `0 < ζ`; `0 < β`; `β ≤ 1`; `0 ≤ r`
* `ζ`, `r`: the exponent and the rate, with `hζ`: the exponent is positive, and `hr`: the rate is
  not negative
* `β`: the mean discount (implicit), with `h0`, `h1`: it is positive and at most 1

The result is the equation. -/
theorem waits_value (ζ r : ℝ) {β : ℝ} (hζ : 0 < ζ) (h0 : 0 < β) (h1 : β ≤ 1) (hr : 0 ≤ r) :
    wideValue ζ r (waits r β).wide = ENNReal.ofReal β ^ ζ := by
  rw [(waits_ok r h0 h1).wideValue_wide hζ hr, ENNReal.ofReal_rpow_of_nonneg h0.le hζ.le]
  have hb : (⨆ μ : WaitPlan r β, meanDisc r μ.1) = ENNReal.ofReal β := by
    refine le_antisymm (iSup_le fun μ => μ.2.2.2) ?_
    refine le_trans (le_of_eq ?_) (le_iSup (fun μ : WaitPlan r β => meanDisc r μ.1)
      ⟨ENNReal.ofReal β • Measure.dirac 0, by simpa using h1, by simp, by
        rw [meanDisc_smul, meanDisc_dirac]; simp⟩)
    rw [meanDisc_smul, meanDisc_dirac]
    simp
  have h2 : (waits r β).best r () = β := by
    change (⨆ μ : WaitPlan r β, meanDisc r μ.1).toReal = β
    rw [hb, ENNReal.toReal_ofReal h0.le]
  congr 1
  change ∑ y : Unit, (1 : ℝ) ^ (1 - ζ) * (waits r β).best r y ^ ζ = _
  rw [Fintype.sum_unique, Real.one_rpow, one_mul]
  exact congrArg (· ^ ζ) h2

/-- The value of one outcome of the volume 1 that comes at once with the chance `p`.

* `hζ`, `h0`, `h1`, `hr`: `0 < ζ`; `0 < p`; `p ≤ 1`; `0 ≤ r`
* `ζ`, `r`: the exponent and the rate, with `hζ`: the exponent is positive, and `hr`: the rate is
  not negative
* `p`: the chance (implicit), with `h0`, `h1`: it is positive and at most 1

The result is the equation. -/
theorem point_value (ζ r : ℝ) {p : ℝ} (hζ : 0 < ζ) (h0 : 0 < p) (h1 : p ≤ 1) (hr : 0 ≤ r) :
    wideValue ζ r (Prospect.point p 1 0).wide = ENNReal.ofReal p ^ ζ := by
  rw [(Prospect.ok_point h0 h1 one_pos le_rfl).wideValue_wide hζ hr,
    ENNReal.ofReal_rpow_of_nonneg h0.le hζ.le]
  have h2 : (Prospect.point p 1 0).best r () = p := by
    change (⨆ _ : Unit, meanDisc r (ENNReal.ofReal p • Measure.dirac 0)).toReal = p
    rw [iSup_const, meanDisc_smul, meanDisc_dirac]
    simp [h0.le]
  congr 1
  change ∑ y : Unit, (1 : ℝ) ^ (1 - ζ) * (Prospect.point p 1 0).best r y ^ ζ = _
  rw [Fintype.sum_unique, Real.one_rpow, one_mul]
  exact congrArg (· ^ ζ) h2

/-! ### The comparison -/

section Compare

variable {S : WideProspect} {r K ε c : ℝ} {C : ℝ≥0} {d : S.Out → ℝ≥0∞}

/-- The wait of `WideWaits.lean`, as a plan of the choice among waits.

* `[MeasureTheory.IsFiniteMeasure μ]`: the measure is finite
* `S`: an element of `GoalFree.WideProspect`
* `hr`, `hK0`: `0 ≤ r`; `0 ≤ K`
* `r`, `K`: the rate and the latest time (implicit), with `hr`, `hK0`: they are not negative
* `μ`: the measure of the outcome and the time
* `v`: the volume
* `d`: the density of the other prospect
* `y`: the outcome

The result is a plan of `waits` for the mean discount of the latest time. -/
noncomputable def waitAfter (hr : 0 ≤ r) (hK0 : 0 ≤ K) (μ : Measure (S.Out × ℝ))
    [IsFiniteMeasure μ] (v : Measure S.Out) (d : S.Out → ℝ≥0∞) (y : S.Out) :
    WaitPlan r (Real.exp (-(r * K))) :=
  ⟨pace μ v r K d y, pace_univ hr hK0 d y, pace_later r K d y,
    (meanDisc_pace r K d y).trans_le (paceWeight_mul_le r K d y)⟩

/-- This plan is measurable in the outcome.

* `[MeasureTheory.IsFiniteMeasure μ]`: the measure is finite
* `S`: an element of `GoalFree.WideProspect`
* `hr`, `hK0`, `hd`: `0 ≤ r`; `0 ≤ K`; `Measurable d`
* `r`, `K`: the rate and the latest time (implicit), with `hr`, `hK0`: they are not negative
* `μ`: the measure of the outcome and the time
* `v`: the volume
* `d`: the density of the other prospect (implicit), with `hd`: it is measurable

The result is this fact. -/
theorem measurable_waitAfter (hr : 0 ≤ r) (hK0 : 0 ≤ K) (μ : Measure (S.Out × ℝ))
    [IsFiniteMeasure μ] (v : Measure S.Out) (hd : Measurable d) :
    Measurable fun y => (waits r (Real.exp (-(r * K)))).wide.law (waitAfter hr hK0 μ v d y) := by
  refine Measure.measurable_of_measurable_coe _ fun Q hQ => ?_
  have hQ' : MeasurableSet (Prod.mk () ⁻¹' Q : Set ℝ) := measurable_prodMk_left hQ
  have h1 : ∀ y, (waits r (Real.exp (-(r * K)))).wide.law (waitAfter hr hK0 μ v d y) Q =
      pace μ v r K d y (Prod.mk () ⁻¹' Q) := fun y => wide_law_unit _ _ _ hQ
  simp only [h1]
  exact (Measure.measurable_coe hQ').comp (measurable_pace r K hd)

/-- The set of what may follow is measurable.

* `Ω`: the outcomes, finitely many (implicit)
* `[MeasurableSpace Ω]`: the measurable sets of `Ω`
* `hE`: `MeasurableSet E`
* `p`: the first outcome and its time
* `E`: the set of pairs of outcomes (implicit), with `hE`: it is measurable
* `t`: the time at which both are to be over

The result is this fact. -/
theorem measurable_shift {Ω : Type} [MeasurableSpace Ω] (p : Ω × ℝ) {E : Set (Ω × Unit)}
    (hE : MeasurableSet E) (t : ℝ) :
    MeasurableSet {q : Unit × ℝ | ((p.1, q.1), p.2 + q.2) ∈ E ×ˢ Iic t} := by
  have hG : Measurable fun q : Unit × ℝ => ((p.1, q.1), p.2 + q.2) := by fun_prop
  exact hG (hE.prod measurableSet_Iic)

/-- **Thinning**: after `S` one outcome that comes at once with the chance `p`.

* `hS`, `hP`, `hE`: `S.Ok`; `(GoalFree.Prospect.point p 1 0).Ok`; `MeasurableSet E`
* `S`: the wide prospect (implicit), with `hS`: its laws
* `p`: the chance (implicit), with `hP`: the laws hold for it
* `a`: the plan
* `E`: the set of pairs of outcomes (implicit), with `hE`: it is measurable
* `t`: the time

The result is the equation. -/
theorem law_andThen_point (hS : S.Ok) {p : ℝ} (hP : (Prospect.point p 1 0).Ok)
    (a : (S.andThen (Prospect.point p 1 0).wide).Opt) {E : Set (S.Out × Unit)}
    (hE : MeasurableSet E) (t : ℝ) :
    (S.andThen (Prospect.point p 1 0).wide).law a (E ×ˢ Iic t) =
      ENNReal.ofReal p * S.law a.1 ({y : S.Out | (y, ()) ∈ E} ×ˢ Iic t) := by
  have hE' : MeasurableSet {y : S.Out | (y, ()) ∈ E} := measurable_prodMk_right hE
  refine (hS.law_andThen hP.wide a (hE.prod measurableSet_Iic)).trans ?_
  have h2 : ∀ q : S.Out × ℝ, (Prospect.point p 1 0).wide.law
      (a.2.1 q.1) {q' | ((q.1, q'.1), q.2 + q'.2) ∈ E ×ˢ Iic t} =
      ({y : S.Out | (y, ()) ∈ E} ×ˢ Iic t).indicator (fun _ => ENNReal.ofReal p) q := fun q => by
    refine (wide_law_unit _ _ _ (measurable_shift q hE t)).trans ?_
    change (ENNReal.ofReal p • Measure.dirac (0 : ℝ))
      (Prod.mk () ⁻¹' {q' | ((q.1, q'.1), q.2 + q'.2) ∈ E ×ˢ Iic t}) = _
    rw [_root_.smul_apply, Measure.dirac_apply' _ (measurable_prodMk_left
      (measurable_shift q hE t))]
    by_cases hq : q ∈ ({y : S.Out | (y, ()) ∈ E} ×ˢ Iic t)
    · rw [indicator_of_mem hq, indicator_of_mem]
      · simp
      · simpa using hq
    · rw [indicator_of_notMem hq, indicator_of_notMem]
      · simp
      · simpa using hq
  exact (lintegral_congr h2).trans (lintegral_indicator_const (hE'.prod measurableSet_Iic) _)

/-- **First an outcome by itself, then a wait that may depend on it.**

* `Ω`: the outcomes, finitely many (implicit)
* `[MeasurableSpace Ω]`: the measurable sets of `Ω`
* `hd`, `hN`, `hW`, `hf`: `Measurable d`; `(GoalFree.nowAlone v d).Ok`; `(GoalFree.waits r β).Ok`;
  `Measurable fun y ↦ (GoalFree.waits r β).wide.law (f y)`
* `hE`: `MeasurableSet E`
* `v`: the volume (implicit)
* `d`: the density (implicit), with `hd`: it is measurable, and `hN`: the laws hold for it
* `r`, `β`: the rate and the bound of the mean discount (implicit), with `hW`: the laws hold for the
  waits
* `f`: the wait after each outcome, with `hf`: it is measurable
* `E`: the set of pairs of outcomes (implicit), with `hE`: it is measurable
* `t`: the time

The result is the equation. -/
theorem law_nowAlone_waits {Ω : Type} [MeasurableSpace Ω] {v : Measure Ω} {d : Ω → ℝ≥0∞}
    {β : ℝ} (hd : Measurable d) (hN : (nowAlone v d).Ok) (hW : (waits r β).Ok)
    (f : Ω → WaitPlan r β) (hf : Measurable fun y => (waits r β).wide.law (f y))
    {E : Set (Ω × Unit)} (hE : MeasurableSet E) (t : ℝ) :
    ((nowAlone v d).andThen (waits r β).wide).law ((), ⟨f, hf⟩) (E ×ˢ Iic t) =
      ∫⁻ y in {y : Ω | (y, ()) ∈ E}, (f y).1 (Iic t) * d y ∂v := by
  classical
  have hE' : MeasurableSet {y : Ω | (y, ()) ∈ E} := measurable_prodMk_right hE
  refine (hN.law_andThen hW.wide ((), ⟨f, hf⟩) (hE.prod measurableSet_Iic)).trans ?_
  have hfin := hW.wide.finite_follow (S := nowAlone v d) ((), ⟨f, hf⟩)
  have hG : Measurable fun x : (Ω × ℝ) × Unit × ℝ => ((x.1.1, x.2.1), x.1.2 + x.2.2) := by
    fun_prop
  have hm : Measurable fun p : Ω × ℝ => (waits r β).wide.law (f p.1)
      {q | ((p.1, q.1), p.2 + q.2) ∈ E ×ˢ Iic t} :=
    Kernel.measurable_kernel_prodMk_left
      (κ := WideProspect.follow (nowAlone v d) (waits r β).wide ((), ⟨f, hf⟩))
      (hG (hE.prod measurableSet_Iic))
  have h0 : Measurable fun y : Ω => (y, (0 : ℝ)) := by fun_prop
  refine (lintegral_map hm h0).trans ?_
  refine (lintegral_withDensity_eq_lintegral_mul _ hd (hm.comp h0)).trans ?_
  refine Eq.trans (lintegral_congr fun y => ?_) (lintegral_indicator hE' _)
  have h2 : (waits r β).wide.law (f y) {q | ((y, q.1), (0 : ℝ) + q.2) ∈ E ×ˢ Iic t} =
      (f y).1 (Prod.mk () ⁻¹' {q | ((y, q.1), (0 : ℝ) + q.2) ∈ E ×ˢ Iic t}) :=
    wide_law_unit _ _ _ (measurable_shift (y, 0) hE t)
  change d y * (waits r β).wide.law (f y) {q | ((y, q.1), (0 : ℝ) + q.2) ∈ E ×ˢ Iic t} = _
  rw [h2, mul_comm]
  by_cases hy : (y, ()) ∈ E
  · rw [indicator_of_mem (show y ∈ {y : Ω | (y, ()) ∈ E} from hy)]
    congr 2
    ext s
    simp [hy]
  · rw [indicator_of_notMem (show y ∉ {y : Ω | (y, ()) ∈ E} from hy)]
    have : (Prod.mk () ⁻¹' {q : Unit × ℝ | ((y, q.1), (0 : ℝ) + q.2) ∈ E ×ˢ Iic t}) = ∅ := by
      ext s
      simp [hy]
    rw [this, measure_empty, zero_mul]

/-- **For each plan of `S`, thinned, there is a choice of waits that does at least as well.**

* `hS`, `hr`, `hK0`, `hε`: `S.Bounded`; `0 ≤ r`; `0 ≤ K`; `0 ≤ ε`
* `hd`, `hd0`, `hd1`, `hc`: `Measurable d`; `∀ (y : S.Out), d y ≠ 0`; `∀ (y : S.Out), d y ≠ ⊤`; `0 <
  c`
* `hK`: `∀ (s : ℝ), Real.exp (-(r * GoalFree.clamp K s)) ≤ Real.exp (-(r * s)) + ε`
* `hC`: `∀ (a : S.Opt) (B : Set S.Out), MeasurableSet B → (S.law a) (B ×ˢ Set.univ) ≤ ↑C * S.vol B`
* `hdC`: `∀ (a : S.Opt) (B : Set S.Out), MeasurableSet B → (S.disc r a) B + ENNReal.ofReal ε * (↑C *
  S.vol B) ≤ ∫⁻ (y : S.Out) in B, d y ∂S.vol`
* `S`: the wide prospect (implicit), with `hS`: it is bounded
* `r`, `K`, `ε`: the rate, the latest time and the change of the discount (implicit), with `hr`,
  `hK0`, `hε`: none is negative, and `hK`: cutting off changes the discount by no more than `ε`
* `C`: the bound of the densities (implicit), with `hC`: it is one
* `d`: the density with room (implicit), with `hd`: it is measurable, `hd0`, `hd1`: it is neither 0
  nor infinite, and `hdC`: on each set it is at least the discounted law of each plan and `ε C`
  times the volume
* `c`: the factor that makes the density a chance (implicit), with `hc`: it is positive
* `hN`, `hP`, `hW`: the laws hold for the outcome by itself, for the thinning and for the waits
* `a`: the plan of `S`, thinned

The result is such a plan. -/
theorem plan_exists (hS : S.Bounded) (hr : 0 ≤ r) (hK0 : 0 ≤ K) (hε : 0 ≤ ε)
    (hK : ∀ s, Real.exp (-(r * clamp K s)) ≤ Real.exp (-(r * s)) + ε)
    (hC : ∀ a B, MeasurableSet B → S.law a (B ×ˢ univ) ≤ C * S.vol B)
    (hd : Measurable d) (hd0 : ∀ y, d y ≠ 0) (hd1 : ∀ y, d y ≠ ∞)
    (hdC : ∀ a B, MeasurableSet B →
      S.disc r a B + ENNReal.ofReal ε * (C * S.vol B) ≤ ∫⁻ y in B, d y ∂S.vol)
    (hc : 0 < c) (hN : (nowAlone S.vol fun y => ENNReal.ofReal c * d y).Ok)
    (hP : (Prospect.point (c * Real.exp (-(r * K))) 1 0).Ok)
    (hW : (waits r (Real.exp (-(r * K)))).Ok)
    (a : (S.andThen (Prospect.point (c * Real.exp (-(r * K))) 1 0).wide).Opt) :
    ∃ b : ((nowAlone S.vol fun y => ENNReal.ofReal c * d y).andThen
        (waits r (Real.exp (-(r * K)))).wide).Opt,
      ∀ E : Set (S.Out × Unit), MeasurableSet E → ∀ t,
        (S.andThen (Prospect.point (c * Real.exp (-(r * K))) 1 0).wide).law a (E ×ˢ Iic t) ≤
          ((nowAlone S.vol fun y => ENNReal.ofReal c * d y).andThen
            (waits r (Real.exp (-(r * K)))).wide).law b (E ×ˢ Iic t) := by
  have h1 := hS.sigma
  have h2 := hS.toOk.finite a.1
  have hac : (S.law a.1).fst ≪ S.vol := Measure.AbsolutelyContinuous.mk fun B hB h => by
    rw [Measure.fst_apply hB, ← prod_univ]
    exact hS.null a.1 B hB h
  refine ⟨((), ⟨waitAfter (S := S) hr hK0 (S.law a.1) S.vol d,
    measurable_waitAfter (S := S) hr hK0 (S.law a.1) S.vol hd⟩), fun E hE t => ?_⟩
  have hE' : MeasurableSet {y : S.Out | (y, ()) ∈ E} := measurable_prodMk_right hE
  refine (law_andThen_point hS.toOk hP a hE t).trans_le (le_trans ?_
    (law_nowAlone_waits (hd.const_mul _) hN hW _ _ hE t).ge)
  have h3 := pace_law (μ := S.law a.1) (v := S.vol) (C := C) hac (hS.toOk.later a.1) hd0 hd1 hε hK
    (hC a.1) (hdC a.1) hE' t
  calc ENNReal.ofReal (c * Real.exp (-(r * K))) *
        S.law a.1 ({y : S.Out | (y, ()) ∈ E} ×ˢ Iic t)
      = ENNReal.ofReal c * (ENNReal.ofReal (Real.exp (-(r * K))) *
          S.law a.1 ({y : S.Out | (y, ()) ∈ E} ×ˢ Iic t)) := by
        rw [ENNReal.ofReal_mul hc.le, mul_assoc]
    _ ≤ ENNReal.ofReal c * ∫⁻ y in {y : S.Out | (y, ()) ∈ E},
          pace (S.law a.1) S.vol r K d y (Iic t) * d y ∂S.vol := by gcongr
    _ = _ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun y => ?_
        exact mul_left_comm _ _ _

/-- **The comparison**: a choice among waits, after an outcome that comes by itself now, gives at
least the power of `S`, thinned.

* `hY`, `hS`, `hr`, `hK0`: `GoalFree.FiveOn D Y`; `S.Bounded`; `0 ≤ r`; `0 ≤ K`
* `hε`, `hd`, `hd0`, `hd1`: `0 ≤ ε`; `Measurable d`; `∀ (y : S.Out), d y ≠ 0`; `∀ (y : S.Out), d y ≠
  ⊤`
* `hc`, `hc1`: `0 < c`; `c ≤ 1`
* `hK`: `∀ (s : ℝ), Real.exp (-(r * GoalFree.clamp K s)) ≤ Real.exp (-(r * s)) + ε`
* `hC`: `∀ (a : S.Opt) (B : Set S.Out), MeasurableSet B → (S.law a) (B ×ˢ Set.univ) ≤ ↑C * S.vol B`
* `hdC`: `∀ (a : S.Opt) (B : Set S.Out), MeasurableSet B → (S.disc r a) B + ENNReal.ofReal ε * (↑C *
  S.vol B) ≤ ∫⁻ (y : S.Out) in B, d y ∂S.vol`
* `D`, `Y`: the class of wide prospects and the metric (implicit), with `hY`: the five axioms
* `hD`: every bounded prospect belongs to the class
* `S`: the wide prospect (implicit), with `hS`: it is bounded
* `r`, `K`, `ε`: the rate, the latest time and the change of the discount (implicit), with `hr`,
  `hK0`, `hε`: none is negative, and `hK`: cutting off changes the discount by no more than `ε`
* `C`: the bound of the densities (implicit), with `hC`: it is one
* `d`: the density with room (implicit), with `hd`: it is measurable, `hd0`, `hd1`: it is neither 0
  nor infinite, and `hdC`: on each set it is at least the discounted law of each plan and `ε C`
  times the volume
* `c`: the factor that makes the density a chance (implicit), with `hc`, `hc1`: it is positive and
  at most 1
* `hN`: the outcome by itself is bounded

The result is the inequality. -/
theorem FiveOn.compare (hY : FiveOn D Y) (hD : ∀ S, S.Bounded → D S) (hS : S.Bounded) (hr : 0 ≤ r)
    (hK0 : 0 ≤ K) (hε : 0 ≤ ε)
    (hK : ∀ s, Real.exp (-(r * clamp K s)) ≤ Real.exp (-(r * s)) + ε)
    (hC : ∀ a B, MeasurableSet B → S.law a (B ×ˢ univ) ≤ C * S.vol B)
    (hd : Measurable d) (hd0 : ∀ y, d y ≠ 0) (hd1 : ∀ y, d y ≠ ∞)
    (hdC : ∀ a B, MeasurableSet B →
      S.disc r a B + ENNReal.ofReal ε * (C * S.vol B) ≤ ∫⁻ y in B, d y ∂S.vol)
    (hc : 0 < c) (hc1 : c ≤ 1) (hN : (nowAlone S.vol fun y => ENNReal.ofReal c * d y).Bounded) :
    Y (S.andThen (Prospect.point (c * Real.exp (-(r * K))) 1 0).wide) ≤
      Y ((nowAlone S.vol fun y => ENNReal.ofReal c * d y).andThen
        (waits r (Real.exp (-(r * K)))).wide) := by
  have hβ : 0 < Real.exp (-(r * K)) := Real.exp_pos _
  have hβ1 : Real.exp (-(r * K)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hr hK0])
  have hP := Prospect.ok_point (mul_pos hc hβ) ((mul_le_of_le_one_left hβ.le hc1).trans hβ1)
    one_pos le_rfl
  have hW := waits_ok r hβ hβ1
  exact hY.le_of_map hD (hN.andThen hW.wide_bounded) (hS.andThen hP.wide_bounded)
    (h := fun x => x) measurable_id Measure.map_id
    (plan_exists hS hr hK0 hε hK hC hd hd0 hd1 hdC hc hN.toOk hP hW)

end Compare

/-! ### The bound -/

/-- **The bound by a density with finitely many values** that leaves a little room above the best
plans of `S`.

* `ι`: the indices (implicit)
* `[Fintype ι]`, `[MeasurableSpace ι]`, `[DiscreteMeasurableSpace ι]`: `ι` is finite; the measurable
  sets of `ι`; every set in `ι` is measurable
* `hY`, `hζ`, `hr`, `hS`: `GoalFree.FiveOn D Y`; `0 < ζ`; `0 ≤ r`; `S.Bounded`
* `hε`, `hg`, `hx0`, `hx1`: `0 < ε`; `Measurable g`; `∀ (j : ι), x j ≠ 0`; `∀ (j : ι), x j ≠ ⊤`
* `hC`: `∀ (a : S.Opt) (B : Set S.Out), MeasurableSet B → (S.law a) (B ×ˢ Set.univ) ≤ ↑C * S.vol B`
* `hx`: `∀ (a : S.Opt) (B : Set S.Out), MeasurableSet B → (S.disc r a) B + ENNReal.ofReal ε * (↑C *
  S.vol B) ≤ ∫⁻ (y : S.Out) in B, x (g y) ∂S.vol`
* `D`, `Y`: the class of wide prospects and the metric (implicit), with `hY`: the five axioms
* `hD`: every bounded prospect belongs to the class
* `ζ`: the exponent (implicit), with `hζ`: it is positive
* `r`: the rate (implicit), with `hr`: it is not negative
* `h`: on prospects with finitely many outcomes `Y` is the metric with these numbers
* `S`: the wide prospect (implicit), with `hS`: it is bounded
* `C`: the bound of the densities (implicit), with `hC`: it is one
* `ε`: the change of the discount that is allowed (implicit), with `hε`: it is positive
* `g`: the level of each outcome (implicit), with `hg`: it is measurable
* `x`: the density on each level (implicit), with `hx0`, `hx1`: it is neither 0 nor infinite, and
  `hx`: on each set it is at least the discounted law of each plan and `ε C` times the volume

The result is the inequality. -/
theorem FiveOn.le_simple (hY : FiveOn D Y) (hD : ∀ S, S.Bounded → D S) {ζ r : ℝ} (hζ : 0 < ζ)
    (hr : 0 ≤ r) (h : ∀ S : Prospect, S.Ok → Y S.wide = widePower ζ r S.wide) {S : WideProspect}
    (hS : S.Bounded) {C : ℝ≥0} (hC : ∀ a B, MeasurableSet B → S.law a (B ×ˢ univ) ≤ C * S.vol B)
    {ε : ℝ} (hε : 0 < ε) {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {g : S.Out → ι} (hg : Measurable g) {x : ι → ℝ≥0∞} (hx0 : ∀ j, x j ≠ 0) (hx1 : ∀ j, x j ≠ ∞)
    (hx : ∀ a B, MeasurableSet B →
      S.disc r a B + ENNReal.ofReal ε * (C * S.vol B) ≤ ∫⁻ y in B, x (g y) ∂S.vol) :
    Y S ≤ bitsIso hζ (∫⁻ y, x (g y) ^ ζ ∂S.vol) := by
  have hv := hS.finite
  have : IsFiniteMeasure S.vol := ⟨hv.lt_top⟩
  have hd : Measurable fun y => x (g y) := (Measurable.of_discrete (f := x)).comp hg
  obtain ⟨K, hK0, hK⟩ := exists_clamp hr hε
  set β := Real.exp (-(r * K)) with hβd
  have hβ : 0 < β := Real.exp_pos _
  have hβ1 : β ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hr hK0])
  -- the total of the density
  have hx2 : ∀ j, x j ≤ ((∑ j, (x j).toNNReal : ℝ≥0) : ℝ≥0∞) := fun j => by
    rw [← ENNReal.coe_toNNReal (hx1 j)]
    exact_mod_cast Finset.single_le_sum (f := fun j => (x j).toNNReal) (fun _ _ => zero_le)
      (Finset.mem_univ j)
  have hI : ∫⁻ y, x (g y) ∂S.vol ≠ ∞ := by
    refine ((lintegral_mono fun y => hx2 (g y)).trans_lt ?_).ne
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hv.lt_top
  have hI0 : ∫⁻ y, x (g y) ∂S.vol ≠ 0 := fun h0 => by
    rw [lintegral_eq_zero_iff hd] at h0
    refine hS.toOk.vol_ne ?_
    have h1 : ∀ᵐ y ∂S.vol, False := h0.mono fun y hy => hx0 _ hy
    simpa using h1
  set I := (∫⁻ y, x (g y) ∂S.vol).toReal with hId
  have hI1 : 0 ≤ I := ENNReal.toReal_nonneg
  set c : ℝ := 1 / (1 + I) with hcd
  have hc : 0 < c := by positivity
  have hc1 : c ≤ 1 := by
    rw [hcd, div_le_one (by positivity)]
    linarith
  have hcI : ENNReal.ofReal c * ∫⁻ y, x (g y) ∂S.vol ≤ 1 := by
    rw [← ENNReal.ofReal_toReal hI, ← hId, ← ENNReal.ofReal_mul hc.le]
    refine ENNReal.ofReal_le_one.2 ?_
    rw [hcd, one_div_mul_eq_div, div_le_one (by positivity)]
    linarith
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  have hβ0 : ENNReal.ofReal β ≠ 0 := (ENNReal.ofReal_pos.2 hβ).ne'
  have h1 : ∫⁻ y, ENNReal.ofReal c * x (g y) ∂S.vol ≤ 1 := by
    rwa [lintegral_const_mul _ hd]
  have h0 : ∫⁻ y, ENNReal.ofReal c * x (g y) ∂S.vol ≠ 0 := by
    rw [lintegral_const_mul _ hd]
    exact mul_ne_zero hc0 hI0
  have hN : (nowAlone S.vol fun y => ENNReal.ofReal c * x (g y)).Bounded :=
    nowAlone_bounded hv h1 h0 (C := c.toNNReal * ∑ j, (x j).toNNReal) fun y => by
      rw [ENNReal.coe_mul]
      exact mul_le_mul' le_rfl (hx2 (g y))
  have hP := Prospect.ok_point (mul_pos hc hβ) ((mul_le_of_le_one_left hβ.le hc1).trans hβ1)
    one_pos le_rfl
  have hW := waits_ok r hβ hβ1
  -- the comparison
  have key := hY.compare hD hS hr hK0 hε.le hK hC hd (fun y => hx0 _) (fun y => hx1 _) hx hc hc1 hN
  rw [hY.oneAfterOther _ _ (hD _ hS) (hD _ hP.wide_bounded),
    hY.oneAfterOther _ _ (hD _ hN) (hD _ hW.wide_bounded), h _ hP, h _ hW,
    widePower_eq_bitsIso hζ, widePower_eq_bitsIso hζ,
    point_value ζ r hζ (mul_pos hc hβ) ((mul_le_of_le_one_left hβ.le hc1).trans hβ1) hr,
    waits_value ζ r hζ hβ hβ1 hr] at key
  have key2 := key.trans (add_le_add_left (hY.nowAlone_le hD hζ h
    (x := fun j => ENNReal.ofReal c * x j) hg hv h1 h0 fun j =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hx1 j)) _)
  obtain ⟨s, hs⟩ := (bitsIso hζ).surjective (Y S)
  have h2 : ∫⁻ y, (ENNReal.ofReal c * x (g y)) ^ ζ ∂S.vol =
      ENNReal.ofReal c ^ ζ * ∫⁻ y, x (g y) ^ ζ ∂S.vol := by
    rw [← lintegral_const_mul _ (hd.pow_const ζ)]
    exact lintegral_congr fun y => ENNReal.mul_rpow_of_nonneg _ _ hζ.le
  rw [← hs, ← bitsIso_mul, ← bitsIso_mul, (bitsIso hζ).le_iff_le, h2, ENNReal.ofReal_mul hc.le,
    ENNReal.mul_rpow_of_nonneg _ _ hζ.le] at key2
  rw [← hs, (bitsIso hζ).le_iff_le]
  have pos : ∀ {z : ℝ}, 0 < z → ENNReal.ofReal z ^ ζ ≠ 0 ∧ ENNReal.ofReal z ^ ζ ≠ ∞ := fun hz =>
    ⟨(ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hz) ENNReal.ofReal_ne_top).ne',
      ENNReal.rpow_ne_top_of_nonneg hζ.le ENNReal.ofReal_ne_top⟩
  refine (ENNReal.mul_le_mul_iff_right (mul_ne_zero (pos hc).1 (pos hβ).1)
    (ENNReal.mul_ne_top (pos hc).2 (pos hβ).2)).1 ?_
  calc _ = s * (ENNReal.ofReal c ^ ζ * ENNReal.ofReal β ^ ζ) := mul_comm _ _
    _ ≤ _ := key2
    _ = _ := by ring

/-! ### Room above a bounded density -/

/-- The number of the step of the height `ε` in which a value lies, at most `N`.

* `ε`: the height of a step
* `N`: the last step
* `z`: the value

The result is the number of the step. -/
noncomputable def stepOf (ε : ℝ) (N : ℕ) (z : ℝ≥0∞) : Fin (N + 1) :=
  ⟨min ⌊z.toReal / ε⌋₊ N, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- The step is measurable in the value.

* `ε`: the height of a step
* `N`: the last step

The result is this fact. -/
theorem measurable_stepOf (ε : ℝ) (N : ℕ) : Measurable (stepOf ε N) := by
  have h1 : Measurable fun n : ℕ => (⟨min n N, Nat.lt_succ_of_le (min_le_right _ _)⟩ :
      Fin (N + 1)) := Measurable.of_discrete
  have h2 : Measurable fun z : ℝ≥0∞ => ⌊z.toReal / ε⌋₊ :=
    Nat.measurable_floor.comp (ENNReal.measurable_toReal.div_const ε)
  exact h1.comp h2

/-- The value given to a step: a little above everything in it.

* `ε`: the height of a step
* `C`: the bound of the density
* `N`: the last step
* `j`: the step

The result is a positive number. -/
noncomputable def stepTop (ε : ℝ) (C : ℝ≥0) (N : ℕ) (j : Fin (N + 1)) : ℝ≥0∞ :=
  ENNReal.ofReal (ε * C + ε * (j.1 + 1))

/-- The value given to the step of `z` leaves the room `ε C` above `z`.

* `hε`, `hz`: `0 < ε`; `z ≤ ↑C`
* `ε`: the height of a step (implicit), with `hε`: it is positive
* `z`, `C`: the value and the bound (implicit), with `hz`: the value stays below the bound

The result is the inequality. -/
theorem stepTop_ge {ε : ℝ} (hε : 0 < ε) {C : ℝ≥0} {z : ℝ≥0∞} (hz : z ≤ C) :
    z + ENNReal.ofReal ε * C ≤ stepTop ε C ⌊(C : ℝ) / ε⌋₊ (stepOf ε ⌊(C : ℝ) / ε⌋₊ z) := by
  have hz' : z ≠ ∞ := (hz.trans_lt ENNReal.coe_lt_top).ne
  have h1 : z.toReal ≤ C := by
    have := ENNReal.toReal_mono ENNReal.coe_ne_top hz
    simpa using this
  have h2 : min ⌊z.toReal / ε⌋₊ ⌊(C : ℝ) / ε⌋₊ = ⌊z.toReal / ε⌋₊ :=
    min_eq_left (Nat.floor_le_floor (by gcongr))
  have h3 : z.toReal < ε * (⌊z.toReal / ε⌋₊ + 1) := by
    have := Nat.lt_floor_add_one (z.toReal / ε)
    rwa [div_lt_iff₀ hε, mul_comm] at this
  have h4 : ENNReal.ofReal ε * C = ENNReal.ofReal (ε * C) := by
    rw [ENNReal.ofReal_mul hε.le, ENNReal.ofReal_coe_nnreal]
  have h5 : (0 : ℝ) ≤ ε * C := mul_nonneg hε.le C.coe_nonneg
  conv_lhs => rw [← ENNReal.ofReal_toReal hz', h4, ← ENNReal.ofReal_add ENNReal.toReal_nonneg h5]
  refine ENNReal.ofReal_le_ofReal ?_
  change z.toReal + ε * C ≤ ε * C + ε * (((min ⌊z.toReal / ε⌋₊ ⌊(C : ℝ) / ε⌋₊ : ℕ) : ℝ) + 1)
  rw [h2]
  linarith

/-- It is above `z` by at most `ε (C + 1)`.

* `hε`, `hz`: `0 < ε`; `z ≤ ↑C`
* `ε`: the height of a step (implicit), with `hε`: it is positive
* `z`, `C`: the value and the bound (implicit), with `hz`: the value stays below the bound
* `N`: the last step

The result is the inequality. -/
theorem stepTop_le {ε : ℝ} (hε : 0 < ε) {C : ℝ≥0} {z : ℝ≥0∞} (hz : z ≤ C) (N : ℕ) :
    stepTop ε C N (stepOf ε N z) ≤ z + ENNReal.ofReal (ε * (C + 1)) := by
  have hz' : z ≠ ∞ := (hz.trans_lt ENNReal.coe_lt_top).ne
  have h3 : ε * (min ⌊z.toReal / ε⌋₊ N : ℕ) ≤ z.toReal := by
    have h4 : ((min ⌊z.toReal / ε⌋₊ N : ℕ) : ℝ) ≤ z.toReal / ε :=
      (Nat.cast_le.2 (min_le_left _ _)).trans
        (Nat.floor_le (div_nonneg ENNReal.toReal_nonneg hε.le))
    rwa [le_div_iff₀ hε, mul_comm] at h4
  have h5 : (0 : ℝ) ≤ ε * (C + 1) := by positivity
  conv_rhs => rw [← ENNReal.ofReal_toReal hz', ← ENNReal.ofReal_add ENNReal.toReal_nonneg h5]
  refine ENNReal.ofReal_le_ofReal ?_
  change ε * C + ε * (((min ⌊z.toReal / ε⌋₊ N : ℕ) : ℝ) + 1) ≤ _
  linarith

/-- It is neither 0 nor infinite.

* `hε`: `0 < ε`
* `ε`: the height of a step (implicit), with `hε`: it is positive
* `C`: the bound of the density
* `N`: the last step
* `j`: the step

The result is both facts. -/
theorem stepTop_ne {ε : ℝ} (hε : 0 < ε) (C : ℝ≥0) (N : ℕ) (j : Fin (N + 1)) :
    stepTop ε C N j ≠ 0 ∧ stepTop ε C N j ≠ ∞ :=
  ⟨(ENNReal.ofReal_pos.2 (by positivity)).ne', ENNReal.ofReal_ne_top⟩

namespace WideProspect

variable {S : WideProspect}

/-- Under a discount a set is reached with no more than its chance.

* `hS`, `hr`, `hB`: `S.Ok`; `0 ≤ r`; `MeasurableSet B`
* `S`: the wide prospect (implicit), with `hS`: its laws
* `r`: the rate (implicit), with `hr`: it is not negative
* `a`: the plan
* `B`: the set of outcomes (implicit), with `hB`: it is measurable

The result is the inequality. -/
theorem Ok.disc_le (hS : S.Ok) {r : ℝ} (hr : 0 ≤ r) (a : S.Opt) {B : Set S.Out}
    (hB : MeasurableSet B) : S.disc r a B ≤ S.law a (B ×ˢ univ) := by
  have h0 : ∀ᵐ p ∂S.law a, 0 ≤ p.2 := by
    rw [ae_iff]
    refine measure_mono_null (fun p hp => ?_) (hS.later a)
    exact ⟨mem_univ _, not_le.1 hp⟩
  refine (discLaw_apply r (S.law a) hB).trans_le ?_
  rw [← lintegral_indicator_one (hB.prod MeasurableSet.univ)]
  refine lintegral_mono_ae (h0.mono fun p hp => ?_)
  by_cases h : p.1 ∈ B
  · have : ENNReal.ofReal (Real.exp (-(r * p.2))) ≤ 1 :=
      ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hr hp]))
    simpa [h] using this
  · simp [h]

/-- **The density of the best plans stays below the bound of the prospect.**

* `hS`, `hr`: `S.Bounded`; `0 ≤ r`
* `S`: the wide prospect (implicit), with `hS`: it is bounded
* `r`: the rate (implicit), with `hr`: it is not negative

The result is a bound and a density that stays below it. -/
theorem Bounded.exists_density (hS : S.Bounded) {r : ℝ} (hr : 0 ≤ r) :
    ∃ (C : ℝ≥0) (m : S.Out → ℝ≥0∞), Measurable m ∧ (∀ y, m y ≤ C) ∧
      S.top r = S.vol.withDensity m ∧
      ∀ a B, MeasurableSet B → S.law a (B ×ˢ univ) ≤ C * S.vol B := by
  have := hS.sigma
  obtain ⟨C, hC⟩ := hS.dense
  obtain ⟨m, hm, ht⟩ := hS.toOk.exists_top hr
  have h1 : S.top r ≤ C • S.vol := iSup_le fun a => Measure.le_iff.2 fun B hB =>
    (hS.toOk.disc_le hr a hB).trans (hC a B hB)
  have h2 : m ≤ᵐ[S.vol] fun _ => (C : ℝ≥0∞) :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite hm fun B hB _ => by
      rw [← withDensity_apply _ hB, ← ht, setLIntegral_const]
      exact h1 B
  refine ⟨C, fun y => min (m y) C, hm.min measurable_const, fun y => min_le_right _ _, ?_, hC⟩
  rw [ht]
  exact withDensity_congr_ae (h2.mono fun y hy => (min_eq_left hy).symm)

end WideProspect

/-- **No more power than the metric.** Whatever meets the five axioms gives a bounded prospect at
most the value of the metric with the two numbers that it shows on prospects with finitely many
outcomes.

* `hY`, `hζ`, `hr`, `hS`: `GoalFree.FiveOn D Y`; `1 ≤ ζ`; `0 ≤ r`; `S.Bounded`
* `D`, `Y`: the class of wide prospects and the metric (implicit), with `hY`: the five axioms
* `hD`: every bounded prospect belongs to the class
* `ζ`: the exponent (implicit), with `hζ`: it is at least 1
* `r`: the rate (implicit), with `hr`: it is not negative
* `h`: on prospects with finitely many outcomes `Y` is the metric with these numbers
* `S`: the wide prospect (implicit), with `hS`: it is bounded

The result is the inequality. -/
theorem FiveOn.le_widePower (hY : FiveOn D Y) (hD : ∀ S, S.Bounded → D S) {ζ r : ℝ} (hζ : 1 ≤ ζ)
    (hr : 0 ≤ r) (h : ∀ S : Prospect, S.Ok → Y S.wide = widePower ζ r S.wide) {S : WideProspect}
    (hS : S.Bounded) : Y S ≤ widePower ζ r S := by
  have hζ0 : 0 < ζ := one_pos.trans_le hζ
  have hv := hS.finite
  obtain ⟨C, m, hm, hmC, ht, hC⟩ := hS.exists_density hr
  rw [widePower_eq_bitsIso hζ0, WideProspect.value_of_density hS.sigma hm ht ζ]
  obtain ⟨s, hs⟩ := (bitsIso hζ0).surjective (Y S)
  rw [← hs, (bitsIso hζ0).le_iff_le]
  set A := (∫⁻ y, m y ^ ζ ∂S.vol) ^ (1 / ζ) with hA
  set V := S.vol univ ^ (1 / ζ) with hV
  have hV1 : V ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hv
  -- one height of the steps
  have step : ∀ ε : ℝ, 0 < ε → s ^ (1 / ζ) ≤ A + ENNReal.ofReal (ε * (C + 1)) * V := by
    intro ε hε
    have h1 := hY.le_simple hD hζ0 hr h hS hC hε
      (g := fun y => stepOf ε ⌊(C : ℝ) / ε⌋₊ (m y)) ((measurable_stepOf _ _).comp hm)
      (x := stepTop ε C ⌊(C : ℝ) / ε⌋₊) (fun j => (stepTop_ne hε C _ j).1)
      (fun j => (stepTop_ne hε C _ j).2) fun a B hB => by
        calc S.disc r a B + ENNReal.ofReal ε * (C * S.vol B)
            ≤ S.top r B + ENNReal.ofReal ε * (C * S.vol B) := by
              gcongr
              exact le_iSup (fun a => S.disc r a) a
          _ = ∫⁻ y in B, (m y + ENNReal.ofReal ε * C) ∂S.vol := by
              rw [ht, withDensity_apply _ hB, lintegral_add_left hm, setLIntegral_const, mul_assoc]
          _ ≤ _ := lintegral_mono fun y => stepTop_ge hε (hmC y)
    rw [← hs, (bitsIso hζ0).le_iff_le] at h1
    have h2 : s ≤ ∫⁻ y, (m y + ENNReal.ofReal (ε * (C + 1))) ^ ζ ∂S.vol :=
      h1.trans (lintegral_mono fun y => ENNReal.rpow_le_rpow (stepTop_le hε (hmC y) _) hζ0.le)
    have h3 := ENNReal.lintegral_Lp_add_le (μ := S.vol) hm.aemeasurable
      (measurable_const (a := ENNReal.ofReal (ε * (C + 1)))).aemeasurable hζ
    refine (ENNReal.rpow_le_rpow h2 (by positivity)).trans (h3.trans (le_of_eq ?_))
    rw [lintegral_const, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hζ0.ne', ENNReal.rpow_one]
  have lim : s ^ (1 / ζ) ≤ A := by
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    have hq : (0 : ℝ) < (C + 1) * (V.toReal + 1) := by positivity
    refine (step (η / ((C + 1) * (V.toReal + 1))) (by positivity)).trans ?_
    gcongr
    have e : ENNReal.ofReal (η / ((C + 1) * (V.toReal + 1)) * (C + 1)) * V =
        ENNReal.ofReal (η / ((C + 1) * (V.toReal + 1)) * (C + 1) * V.toReal) := by
      rw [ENNReal.ofReal_mul (p := η / ((C + 1) * (V.toReal + 1)) * (C + 1)) (by positivity),
        ENNReal.ofReal_toReal hV1]
    rw [e, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hq]
    have : (0 : ℝ) ≤ V.toReal := ENNReal.toReal_nonneg
    have hC0 : (0 : ℝ) ≤ C := C.coe_nonneg
    have hη0 : (0 : ℝ) < η := hη
    nlinarith [mul_pos hη0 (add_pos_of_nonneg_of_pos hC0 one_pos)]
  have back := ENNReal.rpow_le_rpow lim hζ0.le
  rwa [hA, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hζ0.ne', ENNReal.rpow_one,
    ENNReal.rpow_one] at back

end GoalFree

end SafeAgents

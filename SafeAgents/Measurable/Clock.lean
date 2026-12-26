import SafeAgents.Measurable.Embed

/-!
# The exponential clock on the measurable layer (task 2.11)

Specification `notes/measurable-layer.md`, Sections 4.3, 4.4 and 6.4.

* `expWait`, its law of probability and its Laplace weight Λ/(Λ + ω), which is the weight of the
  piece `clock Λ` of the finite family (`discount_clock_eq`);
* `ClockExample`: one event whose time is the start time plus an exponential time, with the time
  in the state; its well-formedness, its measurable data, `Timed`, the law of its duration and
  its discounted GAC Λ/(Λ + ω);
* the race of a fixed wait against a clock on the age (S2): `restLaw`, `race`, `raceKernel`,
  `restLaw_dirac`, `raceKernel_fixed`.

No finite form with the time in the state has a move whose duration law is exponential.
-/

namespace SafeAgents

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-! ### The exponential wait -/

/-- the exponential law gives no mass to the negative half-line

* `Λ`: the rate

The result is `expMeasure Λ (Iio 0) = 0`. -/
theorem expMeasure_Iio_zero (Λ : ℝ) : expMeasure Λ (Set.Iio 0) = 0 := by
  rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio]
  exact lintegral_gammaPDF_of_nonpos le_rfl

/-- the exponential law is carried by `[0, ∞)`

* `Λ`: the rate

The result is that almost every `x` under `expMeasure Λ` is `≥ 0`. -/
theorem ae_nonneg_expMeasure (Λ : ℝ) : ∀ᵐ x ∂(expMeasure Λ), 0 ≤ x := by
  have h : {x : ℝ | ¬0 ≤ x} = Set.Iio 0 := by ext; simp
  rw [ae_iff, h]
  exact expMeasure_Iio_zero Λ

/-- the exponential law gives no mass to a point

* `Λ`: the rate
* `x`: the point

The result is `expMeasure Λ {x} = 0`. -/
theorem expMeasure_singleton (Λ x : ℝ) : expMeasure Λ {x} = 0 := by
  rw [expMeasure, gammaMeasure, withDensity_apply _ (measurableSet_singleton x)]
  exact setLIntegral_measure_zero _ _ Real.volume_singleton

/-- the probability that a clock rings by the time `t`.

* `hΛ`, `ht`: `0 < Λ`; `0 ≤ t`
* `Λ`: the rate (implicit), with `hΛ`: it is positive
* `t`: the time (implicit), with `ht`: `0 ≤ t`

The result is `P(T ≤ t) = 1 - e^(-Λ t)`. -/
theorem Discretise.expMeasure_real_Iic {Λ : ℝ} (hΛ : 0 < Λ) {t : ℝ} (ht : 0 ≤ t) :
    (expMeasure Λ).real (Set.Iic t) = 1 - Real.exp (-(Λ * t)) := by
  have := isProbabilityMeasure_expMeasure hΛ
  rw [← cdf_eq_real, cdf_expMeasure_eq hΛ]
  simp [ht]

/-- the exponential wait of rate `Λ`, Mathlib's law on ℝ carried to `[0, ∞)`: the density
`Λ e^(−Λ t)` on `t ≥ 0`

* `Λ`: the rate of the clock

The result is a measure on `ℝ≥0`, the image of `expMeasure Λ` under `Real.toNNReal`. -/
noncomputable def expWait (Λ : ℝ) : Measure ℝ≥0 := (expMeasure Λ).map Real.toNNReal

/-- the exponential wait is a probability, at a positive rate

* `Λ`: the rate
* `hΛ`: the rate is positive

The result is that `expWait Λ` is a probability measure. -/
theorem isProbabilityMeasure_expWait {Λ : ℝ} (hΛ : 0 < Λ) : IsProbabilityMeasure (expWait Λ) :=
  have := isProbabilityMeasure_expMeasure hΛ
  inferInstanceAs (IsProbabilityMeasure ((expMeasure Λ).map Real.toNNReal))

/-- the exponential wait as a law of the measure instance

* `Λ`: the rate
* `hΛ`: the rate is positive (so that the wait is a probability)

The result is `expWait Λ` as a probability measure on `ℝ≥0`. -/
noncomputable def expWaitLaw {Λ : ℝ} (hΛ : 0 < Λ) : ProbabilityMeasure ℝ≥0 :=
  ⟨expWait Λ, isProbabilityMeasure_expWait hΛ⟩

/-- the Laplace transform of the exponential law, `∫ e^(−ω t) Λ e^(−Λ t) dt = Λ/(Λ + ω)`

* `Λ`: the rate of the law
* `ω`: the discount rate
* `hΛ`: `Λ` is positive
* `hω`: `ω` is `≥ 0`

The result is the equation of the integral with `Λ / (Λ + ω)`. -/
theorem integral_exp_expMeasure {Λ ω : ℝ} (hΛ : 0 < Λ) (hω : 0 ≤ ω) :
    ∫ x, Real.exp (-(ω * (x.toNNReal : ℝ))) ∂(expMeasure Λ) = Λ / (Λ + ω) := by
  have hpdf : Measurable (gammaPDF 1 Λ) := (measurable_gammaPDFReal 1 Λ).ennreal_ofReal
  rw [expMeasure, gammaMeasure, integral_withDensity_eq_integral_toReal_smul hpdf
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have h : ∀ x : ℝ, (gammaPDF 1 Λ x).toReal • Real.exp (-(ω * (x.toNNReal : ℝ)))
      = Set.indicator (Set.Ici 0) (fun x => Λ * Real.exp (-(Λ + ω) * x)) x := by
    intro x
    have he : gammaPDF 1 Λ x = exponentialPDF Λ x := rfl
    by_cases hx : 0 ≤ x
    · rw [Set.indicator_of_mem (Set.mem_Ici.2 hx), he, exponentialPDF_of_nonneg hx,
        ENNReal.toReal_ofReal (mul_nonneg hΛ.le (Real.exp_pos _).le), Real.coe_toNNReal _ hx,
        smul_eq_mul, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    · rw [Set.indicator_of_notMem (fun h => hx (Set.mem_Ici.1 h)), he,
        exponentialPDF_of_neg (not_le.1 hx)]
      simp
  simp_rw [h]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_const_mul,
    integral_exp_mul_Ioi (by linarith) 0]
  have hpos : Λ + ω ≠ 0 := by linarith
  field_simp
  simp

/-- **the Laplace weight of the exponential wait** is Λ/(Λ + ω)

* `Λ`: the rate of the clock
* `ω`: the discount rate
* `hΛ`: `Λ` is positive
* `hω`: `ω` is `≥ 0`

The result is `laplaceWeight ω (expWaitLaw hΛ) = Λ / (Λ + ω)`. -/
theorem laplaceWeight_expWait {Λ ω : ℝ} (hΛ : 0 < Λ) (hω : 0 ≤ ω) :
    laplaceWeight ω (expWaitLaw hΛ) = Λ / (Λ + ω) := by
  have hf : Measurable fun t : ℝ≥0 => Real.exp (-(ω * t)) := by fun_prop
  show ∫ t, Real.exp (-(ω * t)) ∂(expWait Λ) = Λ / (Λ + ω)
  rw [expWait, integral_map measurable_real_toNNReal.aemeasurable hf.aestronglyMeasurable]
  exact integral_exp_expMeasure hΛ hω

/-- **the weight of the clock piece of the finite family** is the Laplace weight of the
exponential wait, for every factor `χ` of fixed durations

* `Λ`: the rate of the clock
* `ω`: the discount rate
* `hΛ`: `Λ` is positive
* `hω`: `ω` is `≥ 0`
* `χ`: the factor of a fixed duration (not read by a clock)

The result is `WaitPiece.discount ω χ (clock Λ) = laplaceWeight ω (expWaitLaw hΛ)`. -/
theorem discount_clock_eq {Λ ω : ℝ} (hΛ : 0 < Λ) (hω : 0 ≤ ω) (χ : ℝ → ℝ) :
    WaitPiece.discount ω χ (.clock Λ) = laplaceWeight ω (expWaitLaw hΛ) :=
  (laplaceWeight_expWait hΛ hω).symm

/-! ### Two general tools -/

namespace KernelForm

variable {S : GameSig} {X D : Type} [MeasurableSpace X] {G : KernelForm S X D}

/-- what holds at every move holds at almost every move

* `S`, `X`, `D`: the signature, the states and the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `P`: the property of moves
* `h`: `P` holds at every move

The result is `G.ForAEMove P`. -/
theorem ForAEMove.of_forall {P : Move S X → Prop} (h : ∀ m, P m) : G.ForAEMove P :=
  fun _ => ae_of_all _ fun _ _ _ => ae_of_all _ fun _ => h _

variable [Countable S.E] [Countable S.A]

variable (G) in
/-- **the law of the duration** of the next move, for the time `t` in the state: the image of the
law of one move under `m ↦ t(m.dst) − t(m.src)`

* `S`, `X`, `D`: the signature, the states and the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`, `[Countable S.A]`: countable event types and actions
* `t`: the time recorded in each state
* `σ`: the state policy
* `x`: the source state

The result is a measure on ℝ. -/
noncomputable def durationLaw (t : X → ℝ) (σ : StatePolicy S X ℝ) (x : X) : Measure ℝ :=
  (G.moveLaw σ x).map fun m => t m.dst - t m.src

end KernelForm

/-! ### The timed clock -/

namespace ClockExample

/-- one mover, of kind chance; one event type, one information state, one action (all `Unit`)

The result is a signature. -/
def sig : GameSig where
  M := Unit
  E := Unit
  B := Unit
  A := Unit
  kind _ := .chance
  owner _ := ()
  menu _ _ := [()]

/-- event types of the timed clock are countable (one)

The result is the instance `Countable sig.E`. -/
instance : Countable sig.E := inferInstanceAs (Countable Unit)

/-- actions of the timed clock are countable (one)

The result is the instance `Countable sig.A`. -/
instance : Countable sig.A := inferInstanceAs (Countable Unit)

/-- the event type

The result is the only event type, `()`. -/
def ev : sig.E := ()

/-- the action

The result is the only action, `()`. -/
def act : sig.A := ()

/-- the states: `(false, s)` waits since the time `s`, `(true, s)` is after the event at `s`

The result is the type `Bool × ℝ`. -/
abbrev St : Type := Bool × ℝ

/-- the waiting states form a measurable set

The result is the measurability of `{x | x.1 = false}`. -/
theorem measurableSet_waiting : MeasurableSet {x : St | x.1 = false} :=
  (measurableSet_singleton false).preimage measurable_fst

/-- the draw is measurable in the waiting state and the exponential time

The result is the measurability of `(x, T) ↦ (ev, (false, x.2 + T))`. -/
theorem measurable_draw : Measurable fun q : St × ℝ => (ev, ((false, q.1.2 + q.2) : St)) :=
  measurable_const.prodMk (measurable_const.prodMk
    ((measurable_snd.comp measurable_fst).add measurable_snd))

/-- the draw from the start time `s` is measurable in the exponential time

* `s`: the start time

The result is the measurability of `T ↦ (ev, (false, s + T))`. -/
theorem measurable_drawAt (s : ℝ) : Measurable fun T : ℝ => (ev, ((false, s + T) : St)) :=
  measurable_const.prodMk (measurable_const.prodMk (measurable_const.add measurable_id))

variable (Λ : ℝ)

/-- the draw from a waiting state: the event at the start time plus an exponential time,
`(false, s) ↦ law of (ev, (false, s + T))` with `T ∼ expMeasure Λ`

* `Λ`: the rate of the clock

The result is a kernel from the states to pairs of an event type and a pre-event state. -/
noncomputable def preWait : Kernel St (sig.E × St) :=
  (Kernel.deterministic id measurable_id ×ₖ Kernel.const St (expMeasure Λ)).map
    fun q => (ev, (false, q.1.2 + q.2))

/-- the pre-event kernel: the draw from a waiting state; none after the event

* `Λ`: the rate of the clock

The result is the kernel `preWait Λ` on the waiting states and 0 on the others. -/
noncomputable def pre : Kernel St (sig.E × St) :=
  Kernel.piecewise measurableSet_waiting (preWait Λ) 0

/-- the landing kernel: the state after the event, at the time of the event

Its argument, the event type (there is one), is unnamed and not read.

The result is the deterministic kernel `((b, s), a) ↦ (true, s)`. -/
noncomputable def land (_ : sig.E) : Kernel (St × sig.A) St :=
  Kernel.deterministic (fun p => (true, p.1.2)) (measurable_const.prodMk
    (measurable_snd.comp measurable_fst))

/-- **the timed clock**: every move has the point law of its duration; rank 1 while waiting, 0
after the event; every move is a waypoint

* `Λ`: the rate of the clock

The result is a measurable form over `sig` on the states `St`, with Mathlib's laws on `ℝ≥0`. -/
noncomputable def form : KernelForm sig St (ProbabilityMeasure ℝ≥0) where
  info _ _ := ()
  pre := pre Λ
  land := land
  hold m := ProbabilityMeasure.fixedWait (m.dst.2 - m.src.2).toNNReal
  wp _ _ := true
  rank x := if x.1 then 0 else 1

/-- the state policy that plays the action

The result is the state policy with the point mass at `act` everywhere. -/
noncomputable def play : StatePolicy sig St ℝ := fun _ _ => FinDist.pure act

/-- the pre-event kernel of the timed clock is s-finite

* `Λ`: the rate of the clock

The result is the instance `IsSFiniteKernel (form Λ).pre`. -/
instance : IsSFiniteKernel (form Λ).pre := by
  show IsSFiniteKernel (pre Λ)
  unfold pre preWait
  infer_instance

/-- the landing kernel of the timed clock is a Markov kernel

* `Λ`: the rate of the clock
* `e`: the event type

The result is the instance `IsMarkovKernel ((form Λ).land e)`. -/
instance (e : sig.E) : IsMarkovKernel ((form Λ).land e) := by
  show IsMarkovKernel (land e)
  unfold land
  infer_instance

/-- the landing kernel of the timed clock is s-finite

* `Λ`: the rate of the clock
* `e`: the event type

The result is the instance `IsSFiniteKernel ((form Λ).land e)`. -/
instance (e : sig.E) : IsSFiniteKernel ((form Λ).land e) := inferInstance

variable {Λ}

/-- the draw from a waiting state is the image of the exponential law

* `Λ`: the rate
* `hΛ`: the rate is positive
* `s`: the start time

The result is `(form Λ).pre (false, s) = (expMeasure Λ).map (T ↦ (ev, (false, s + T)))`. -/
theorem pre_waiting (hΛ : 0 < Λ) (s : ℝ) :
    (form Λ).pre (false, s) = (expMeasure Λ).map fun T => (ev, (false, s + T)) := by
  have := isProbabilityMeasure_expMeasure hΛ
  show pre Λ (false, s) = _
  rw [pre, Kernel.piecewise_apply]
  simp only [Set.mem_ofPred_eq, ↓reduceIte]
  rw [preWait, Kernel.map_apply _ measurable_draw, Kernel.prod_apply, Kernel.deterministic_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map measurable_draw measurable_prodMk_left]
  rfl

/-- no draw after the event

* `Λ`: the rate
* `s`: the time of the event

The result is `(form Λ).pre (true, s) = 0`. -/
theorem pre_after (s : ℝ) : (form Λ).pre (true, s) = 0 := by
  show pre Λ (true, s) = 0
  rw [pre, Kernel.piecewise_apply]
  simp

/-- almost every landing state is the state after the event at the pre-event time

* `Λ`: the rate
* `e`: the event type
* `y`: the pre-event state
* `a`: the action
* `P`: the property of landing states

The result is that `P` holds almost surely under the landing kernel iff `P (true, y.2)`. -/
theorem ae_land {e : sig.E} {y : St} {a : sig.A} {P : St → Prop} :
    (∀ᵐ x' ∂((form Λ).land e (y, a)), P x') ↔ P (true, y.2) := by
  show (∀ᵐ x' ∂(land e (y, a)), P x') ↔ _
  rw [land, Kernel.deterministic_apply, ae_dirac_eq, Filter.eventually_pure]

/-- a property of almost every draw, from the waiting states only

* `Λ`: the rate
* `x`: the state
* `P`: the property of draws
* `h`: if `x` is waiting, `P` holds at almost every draw from `x`

The result is that `P` holds at almost every draw from `x`. -/
theorem ae_pre {x : St} {P : sig.E × St → Prop} (h : x.1 = false → ∀ᵐ p ∂((form Λ).pre x), P p) :
    ∀ᵐ p ∂((form Λ).pre x), P p := by
  obtain ⟨b, s⟩ := x
  cases b
  · exact h rfl
  · rw [pre_after]; simp

/-- the timed clock is well-formed

* `Λ`: the rate
* `hΛ`: the rate is positive

The result is `(form Λ).WF`. -/
theorem wf (hΛ : 0 < Λ) : (form Λ).WF := by
  have := isProbabilityMeasure_expMeasure hΛ
  refine ⟨fun x => ?_, fun _ => ae_of_all _ fun _ => ⟨List.cons_ne_nil _ _,
    List.nodup_singleton _⟩, fun _ => ae_of_all _ fun _ _ => rfl,
    fun _ => ae_of_all _ fun _ _ _ => inferInstance, fun x => ?_,
    KernelForm.ForAEMove.of_forall fun _ => trivial⟩
  · obtain ⟨b, s⟩ := x
    cases b
    · rw [pre_waiting hΛ]
      infer_instance
    · rw [pre_after]; infer_instance
  · refine ae_pre fun hx => ae_of_all _ fun p a _ => ae_land.2 ?_
    simp [form, hx]

/-- the data of the timed clock are measurable

* `Λ`: the rate

The result is `(form Λ).MeasurableData`. -/
theorem measurableData : (form Λ).MeasurableData :=
  ⟨fun _ => measurable_const,
    measurable_fixedWait.comp (measurable_real_toNNReal.comp
      ((measurable_snd.comp Move.measurable_dst).sub (measurable_snd.comp Move.measurable_src))),
    fun _ => measurable_const,
    (Measurable.of_discrete (f := fun b : Bool => if b then 0 else 1)).comp measurable_fst⟩

/-- **the timed clock has the time in the state**, and its event times are the times of its
pre-event states

* `Λ`: the rate
* `hΛ`: the rate is positive

The result is `(form Λ).Timed` with the fixed waits `d ↦ fixedWait d`, the time `Prod.snd` and
the event times `Prod.snd`. -/
theorem timed (hΛ : 0 < Λ) :
    (form Λ).Timed (fun d => ProbabilityMeasure.fixedWait d.toNNReal) Prod.snd Prod.snd := by
  refine ⟨KernelForm.ForAEMove.of_forall fun m => ⟨fun _ => rfl, fun h => ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · simp [form] at h
  · exact fun _ => ae_of_all _ fun p a _ => ae_land.2 fun _ => rfl
  · exact KernelForm.ForAEMove.of_forall fun m h => by simp [form] at h
  · intro x
    refine ae_pre fun hx => ?_
    obtain ⟨b, s⟩ := x
    simp only at hx
    subst hx
    rw [pre_waiting hΛ]
    show ∀ᵐ p : sig.E × St ∂_, s ≤ p.2.2
    rw [ae_map_iff (p := fun p : sig.E × St => s ≤ p.2.2) (measurable_drawAt s).aemeasurable
      (measurableSet_le measurable_const (measurable_snd.comp measurable_snd))]
    filter_upwards [ae_nonneg_expMeasure Λ] with T hT
    simp [hT]

/-- the weights of `play` are measurable

The result is `play.MeasurableIn`. -/
theorem play_measurableIn : play.MeasurableIn := fun _ _ => measurable_const

/-- `play` charges only the menu action

* `Λ`: the rate

The result is `(form Λ).OnMenu play`. -/
theorem play_onMenu : (form Λ).OnMenu play := fun _ _ _ _ => List.mem_singleton.2 rfl

/-- the duration of a move is measurable

The result is the measurability of `m ↦ m.dst.2 − m.src.2`. -/
theorem measurable_duration :
    Measurable fun m : Move sig St => m.dst.2 - m.src.2 :=
  (measurable_snd.comp Move.measurable_dst).sub (measurable_snd.comp Move.measurable_src)

/-- **the law of the duration** of the event from a waiting state is the exponential law

* `Λ`: the rate
* `hΛ`: the rate is positive
* `s`: the start time

The result is `(form Λ).durationLaw Prod.snd play (false, s) = expMeasure Λ`. -/
theorem durationLaw_eq (hΛ : 0 < Λ) (s : ℝ) :
    (form Λ).durationLaw Prod.snd play (false, s) = expMeasure Λ := by
  have := isProbabilityMeasure_expMeasure hΛ
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have h1 : ∀ p : sig.E × St, ∫⁻ a, ∫⁻ x', f (x'.2 - s) ∂((form Λ).land p.1 (p.2, a))
      ∂(play.toKernel p) = f (p.2.2 - s) := by
    intro p
    rw [StatePolicy.toKernel_apply play_measurableIn]
    show ∫⁻ a, ∫⁻ x', f (x'.2 - s) ∂(land p.1 (p.2, a)) ∂(FinDist.pure act).toFinsupp.toMeasure = _
    rw [FinDist.toFinsupp_pure, Meas.lintegral_toMeasure_pure, land, Kernel.deterministic_apply,
      lintegral_dirac' (f := fun x' : St => f (x'.2 - s)) _ (hf.comp (measurable_snd.sub_const s))]
  rw [KernelForm.durationLaw, lintegral_map hf measurable_duration,
    KernelForm.lintegral_moveLaw _ play _ (f := fun m => f (m.dst.2 - m.src.2))
      (hf.comp measurable_duration)]
  refine (lintegral_congr fun p => h1 p).trans ?_
  rw [pre_waiting hΛ, lintegral_map (f := fun p : sig.E × St => f (p.2.2 - s))
    (hf.comp ((measurable_snd.comp measurable_snd).sub_const s)) (measurable_drawAt s)]
  simp

/-- **the discounted GAC of the timed clock** from a waiting state, for the goal "after the
event": the Laplace weight Λ/(Λ + ω) of the exponential law

* `Λ`: the rate of the clock
* `hΛ`: `Λ` is positive
* `ω`: the discount rate
* `hω`: `ω` is `≥ 0`
* `s`: the start time

The result is the equation of GAC at `(false, s)`, with the Laplace weight, continuation 0, with
`Λ / (Λ + ω)`. -/
theorem gac_eq (hΛ : 0 < Λ) {ω : ℝ} (hω : 0 ≤ ω) (s : ℝ) :
    (form Λ).gac ((form Λ).weight (laplaceWeight ω)) play (fun x => x.1) 0 (false, s)
      = Λ / (Λ + ω) := by
  have hhit : ∀ᵐ m ∂((form Λ).moveLaw play (false, s)), m.dst.1 = true :=
    (form Λ).ae_moveLaw play_onMenu (P := fun m => m.dst.1 = true)
      ((measurable_fst.comp Move.measurable_dst) (measurableSet_singleton true)) _
      (ae_of_all _ fun _ _ _ => ae_land.2 rfl)
  have hF : Measurable fun y : ℝ => Real.exp (-(ω * (y.toNNReal : ℝ))) := by fun_prop
  rw [KernelForm.gac]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [KernelForm.gacBelow_eq _ (wf hΛ).rank_lt play_onMenu measurableData.rank]
  simp only [Pi.zero_apply, ite_self, zero_add]
  rw [← integral_exp_expMeasure hΛ hω, ← durationLaw_eq hΛ s, KernelForm.durationLaw,
    integral_map measurable_duration.aemeasurable hF.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [hhit] with m hm
  simp [KernelForm.hit, KernelForm.weight, form, hm, laplaceWeight_fixedWait]

end ClockExample

/-! ### The race of a fixed wait against a clock, on the age (S2) -/

/-- the law of what remains of a wait that has lasted `a` (ruling 48 (b)): the law of T − a
given T ≥ a

* `μ`: the law of the wait `T`
* `a`: the age, the time the wait has lasted

The result is the image of `μ` conditioned on `[a, ∞)` under `u ↦ u − a`. -/
noncomputable def restLaw (μ : Measure ℝ≥0) (a : ℝ≥0) : Measure ℝ≥0 :=
  (μ[|Set.Ici a]).map fun u => u - a

/-- the winner (`false`: the first) and the time until it; ties go to the first

* `s`: the pair of the two waits

The result is `(false, s.1)` if `s.1 ≤ s.2`, else `(true, s.2)`. -/
noncomputable def raceOutcome (s : ℝ≥0 × ℝ≥0) : Bool × ℝ≥0 :=
  if s.1 ≤ s.2 then (false, s.1) else (true, s.2)

/-- the outcome of a race is measurable

The result is `Measurable raceOutcome`. -/
theorem measurable_raceOutcome : Measurable raceOutcome :=
  Measurable.ite (measurableSet_le measurable_fst measurable_snd)
    (measurable_const.prodMk measurable_fst) (measurable_const.prodMk measurable_snd)

/-- the race of two waits (ruling 55 makes a tie one joint event; here a tie has probability
0): the law of the winner and the time until it, for independent waits

* `μ₁`, `μ₂`: the laws of the first and the second wait

The result is the image of `μ₁ ⊗ μ₂` under `raceOutcome`, a measure on `Bool × ℝ≥0`. -/
noncomputable def race (μ₁ μ₂ : Measure ℝ≥0) : Measure (Bool × ℝ≥0) :=
  (μ₁.prod μ₂).map raceOutcome

/-- **the race of (S2) as a kernel on the age** of the fixed wait `d` against a clock of rate
`Λ`: at the age `a` the fixed wait has `d − a` left, the clock an exponential time

* `d`: the fixed duration
* `Λ`: the rate of the clock

The result is a kernel from the age to the outcomes of the race. -/
noncomputable def raceKernel (d : ℝ≥0) (Λ : ℝ) : Kernel ℝ≥0 (Bool × ℝ≥0) :=
  (Kernel.deterministic (fun a => d - a) (by fun_prop) ×ₖ Kernel.const ℝ≥0 (expWait Λ)).map
    raceOutcome

/-- the rest of a fixed wait

* `d`: the fixed duration
* `a`: the age
* `h`: `a ≤ d`

The result is `restLaw (dirac d) a = dirac (d − a)`. -/
theorem restLaw_dirac {d a : ℝ≥0} (h : a ≤ d) :
    restLaw (Measure.dirac d) a = Measure.dirac (d - a) := by
  have hm : Measurable fun u : ℝ≥0 => u - a := by fun_prop
  rw [restLaw, ProbabilityTheory.cond, Measure.dirac_apply_of_mem (Set.mem_Ici.2 h), inv_one,
    one_smul, restrict_dirac' measurableSet_Ici]
  simp only [Set.mem_Ici, h, ↓reduceIte]
  exact Measure.map_dirac' hm d

/-- **the fixed wait wins** with the probability e^(−Λ(d − a))

* `Λ`: the rate of the clock
* `hΛ`: `Λ` is positive
* `d`: the fixed duration
* `a`: the age

The result is the equation of the probability that the first wait wins with
`e^(−Λ (d − a))`. -/
theorem raceKernel_fixed {Λ : ℝ} (hΛ : 0 < Λ) (d a : ℝ≥0) :
    raceKernel d Λ a {p | p.1 = false}
      = ENNReal.ofReal (Real.exp (-(Λ * ((d - a : ℝ≥0) : ℝ)))) := by
  have := isProbabilityMeasure_expWait hΛ
  have := isProbabilityMeasure_expMeasure hΛ
  have hs : MeasurableSet {p : Bool × ℝ≥0 | p.1 = false} :=
    (measurableSet_singleton false).preimage measurable_fst
  rw [raceKernel, Kernel.map_apply _ measurable_raceOutcome, Kernel.prod_apply,
    Kernel.deterministic_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map measurable_raceOutcome measurable_prodMk_left,
    Measure.map_apply (measurable_raceOutcome.comp measurable_prodMk_left) hs]
  have hset : (raceOutcome ∘ Prod.mk (d - a)) ⁻¹' {p | p.1 = false} = Set.Ici (d - a) := by
    ext u
    simp only [Set.mem_preimage, Function.comp_apply, raceOutcome, Set.mem_ofPred_eq,
      Set.mem_Ici]
    split_ifs with h <;> simp [h]
  rw [hset, expWait, Measure.map_apply measurable_real_toNNReal measurableSet_Ici]
  set c := d - a
  rcases eq_zero_or_pos c with hc | hc
  · rw [hc]
    simp
  · have hpre : Real.toNNReal ⁻¹' Set.Ici c = Set.Ici (c : ℝ) := by
      ext x
      simp [Real.le_toNNReal_iff_coe_le' hc]
    rw [hpre, measure_congr (Ioi_ae_eq_Ici' (expMeasure_singleton Λ c)).symm, ← Set.compl_Iic,
      prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_cdf, cdf_expMeasure_eq hΛ]
    simp only [NNReal.coe_nonneg, ↓reduceIte]
    rw [← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith [c.2]))),
      sub_sub_cancel]

end SafeAgents

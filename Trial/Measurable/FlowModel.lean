import Trial.Measurable.Occupation

/-!
# Trial: Motion along a flow with random events at a bounded rate has all four named properties

`FlowModel`: between events the state follows a flow `φ`, `φ_(s+t) = φ_t ∘ φ_s`; at a state `x`
events come with the intensity `rate x ≤ Λ`; an event has a type drawn at the pre-event state; no
event is forced (no guards). With the intensity met until the time `t`,
`H(x, t) = ∫_0^t rate(φ_u x) du` (`hazard`), the wait `τ` has the survival function
`P(τ > t) = e^(−H(x, t))`: it is `τ = min {t | r ≤ H(x, t)}` for an exponential `r` of rate 1
(`ring`). The two kernels (`motion`) are

* `κ(x; ·)`: the law of `((e, φ_τ x), τ)`;
* `O(x; ds, dz) = M_s(x; dz) ds` with `M_s(x; ·) = e^(−H(x, s)) δ_(φ_s x)` (`alive`).

`WF.properties`: the motion has the four named properties of `Occupation.lean`. The intensity
need only be measurable and bounded. Outside the set `live` the play has ended, and both kernels
are 0.

The last section is the model with constant rates, `clocks`: the state does not change between
events. For finitely many states with positive rates it has the four properties
(`clocks_properties`), and its waits are the exponential laws of these rates (`clocks_wait`).

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open KernelForm (lebNN)

/-- **A flow with an intensity of events, without guards.** Parameters: `E`: the types of events;
`X`: the states.

* `E`, `X`: the types of events, the states
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X` -/
structure FlowModel (E X : Type) [MeasurableSpace E] [MeasurableSpace X] where
  /-- the flow: the state at the time `t` after `x`, if no event comes before -/
  flow : ℝ≥0 → X → X
  /-- the intensity of events at a state (not read outside `live`) -/
  rate : X → ℝ≥0
  /-- the law of the type of an event at its pre-event state -/
  mark : Kernel X E
  /-- the states at which the play goes on -/
  live : Set X

namespace FlowModel

variable {E X : Type} [MeasurableSpace E] [MeasurableSpace X] (F : FlowModel E X)

/-- the intensity met until the time `t` after `x`. The result is `H(x, t)`, a number in `ℝ≥0`.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events
* `x`: a state
* `t`: a number, not negative -/
noncomputable def hazard (x : X) (t : ℝ≥0) : ℝ≥0 :=
  (∫ u in (0 : ℝ)..t, (F.rate (F.flow u.toNNReal x) : ℝ)).toNNReal

/-- **Well-formedness** with the bound `Λ` on the intensity.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events
* `Λ`: a bound for the intensity of events -/
structure WF (Λ : ℝ≥0) : Prop where
  /-- at the time 0 nothing has moved -/
  flow_zero : ∀ x, F.flow 0 x = x
  /-- `φ_(s+t) = φ_t ∘ φ_s` -/
  flow_add : ∀ s t x, F.flow (s + t) x = F.flow t (F.flow s x)
  /-- the flow is jointly measurable -/
  flow_meas : Measurable fun q : X × ℝ≥0 => F.flow q.2 q.1
  /-- the intensity is measurable -/
  rate_meas : Measurable F.rate
  /-- the intensity is at most `Λ` -/
  rate_le : ∀ x, F.rate x ≤ Λ
  /-- every event has a type -/
  mark_prob : IsMarkovKernel F.mark
  /-- the states at which the play goes on form a measurable set -/
  live_meas : MeasurableSet F.live
  /-- the play ends at events only -/
  live_flow : ∀ s x, x ∈ F.live → F.flow s x ∈ F.live
  /-- an event comes almost surely -/
  exhaust : ∀ x, Tendsto (F.hazard x) atTop atTop

/-- the time at which the intensity met since `x` reaches `r`.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events
* `x`: a state
* `r`: a number, not negative -/
noncomputable def ring (x : X) (r : ℝ≥0) : ℝ≥0 := sInf {t | r ≤ F.hazard x t}

/-- the law of the wait after `x`: the image of the exponential law of rate 1 under `ring`.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events
* `x`: a state -/
noncomputable def waitLaw (x : X) : Measure ℝ≥0 := (expWait 1).map (F.ring x)

open Classical in
/-- `M_s(x; ·) = e^(−H(x, s)) δ_(φ_s x)`, and 0 where the play has ended. `s`: the time; `x`: the
state. The result is a measure on the states.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events
* `s`: a number, not negative
* `x`: a state -/
noncomputable def alive (s : ℝ≥0) (x : X) : Measure X :=
  if x ∈ F.live then ENNReal.ofReal (Real.exp (-(F.hazard x s : ℝ))) • Measure.dirac (F.flow s x)
  else 0

/-- the draw at the time `t` after `x`: type, pre-event state, time.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events
* `q`: an element of `X × NNReal` -/
noncomputable def draw (q : X × ℝ≥0) : Measure ((E × X) × ℝ≥0) :=
  (F.mark (F.flow q.2 q.1)).map fun e => ((e, F.flow q.2 q.1), q.2)

open Classical in
/-- **the two kernels of a flow model**. The result is a `Motion`.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events -/
noncomputable def motion : Motion E X where
  event x := if x ∈ F.live then (F.waitLaw x).bind fun t => F.draw (x, t) else 0
  occ x := lebNN.bind fun s => (F.alive s x).map (Prod.mk s)

variable {F} {Λ : ℝ≥0}

section hazard

variable (h : F.WF Λ)
include h

/-- the intensity along the flow is integrable on every interval. `h`: the model is well formed;
`x`: the start; `a`, `b`: the ends of the interval.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events (implicit)
* `Λ`: a bound for the intensity of events (implicit)
* `x`: a state
* `a`, `b`: a number
* `h`: `F.WF Λ` -/
theorem WF.intervalIntegrable (x : X) (a b : ℝ) :
    IntervalIntegrable (fun u : ℝ => (F.rate (F.flow u.toNNReal x) : ℝ)) volume a b := by
  have hm : Measurable fun u : ℝ => (F.rate (F.flow u.toNNReal x) : ℝ) :=
    (h.rate_meas.comp (h.flow_meas.comp
      (measurable_const.prodMk measurable_real_toNNReal))).coe_nnreal_real
  refine (intervalIntegrable_const (c := (Λ : ℝ))).mono_fun' hm.aestronglyMeasurable
    (Eventually.of_forall fun u => ?_)
  show ‖((F.rate (F.flow u.toNNReal x) : ℝ≥0) : ℝ)‖ ≤ (Λ : ℝ)
  rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
  exact_mod_cast h.rate_le _

omit h in
/-- the integrated intensity as a real integral. `F`: the model; `x`: the start; `t`: the time.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events (implicit)
* `x`: a state
* `t`: a number, not negative -/
theorem hazard_coe (x : X) (t : ℝ≥0) :
    (F.hazard x t : ℝ) = ∫ u in (0 : ℝ)..t, (F.rate (F.flow u.toNNReal x) : ℝ) :=
  Real.coe_toNNReal _ (intervalIntegral.integral_nonneg t.2 fun _ _ => NNReal.coe_nonneg _)

omit h in
/-- at the time 0 no intensity has been met. `F`: the model; `x`: the start.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events (implicit)
* `x`: a state -/
theorem hazard_zero (x : X) : F.hazard x 0 = 0 := by simp [hazard]

/-- the integrated intensity is continuous in time. `h`: the model is well formed; `x`: the start.
* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events (implicit)
* `Λ`: a bound for the intensity of events (implicit)
* `x`: a state
* `h`: `F.WF Λ` -/
theorem WF.hazard_continuous (x : X) : Continuous (F.hazard x) :=
  continuous_real_toNNReal.comp
    ((intervalIntegral.continuous_primitive (h.intervalIntegrable x) 0).comp NNReal.continuous_coe)

/-- the intensity met until `s + t` is that until `s` and that until `t` from the state then
reached

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events (implicit)
* `Λ`: a bound for the intensity of events (implicit)
* `x`: a state
* `s`, `t`: a number, not negative
* `h`: `F.WF Λ` -/
theorem WF.hazard_add (x : X) (s t : ℝ≥0) :
    F.hazard x (s + t) = F.hazard x s + F.hazard (F.flow s x) t := by
  apply NNReal.coe_injective
  rw [NNReal.coe_add, hazard_coe, hazard_coe, hazard_coe, NNReal.coe_add,
    ← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable x 0 s)
      (h.intervalIntegrable x s (s + t))]
  congr 1
  have h1 := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := t)
    (fun u : ℝ => (F.rate (F.flow u.toNNReal x) : ℝ)) (s : ℝ)
  rw [zero_add, add_comm (t : ℝ)] at h1
  rw [← h1]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le (NNReal.coe_nonneg t)] at hu
  show (F.rate (F.flow (u + s).toNNReal x) : ℝ) = (F.rate (F.flow u.toNNReal (F.flow s x)) : ℝ)
  rw [← h.flow_add, Real.toNNReal_add hu.1 (NNReal.coe_nonneg s), Real.toNNReal_coe, add_comm s]

/-- the integrated intensity grows with time. `h`: the model is well formed; `x`: the start.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events (implicit)
* `Λ`: a bound for the intensity of events (implicit)
* `x`: a state
* `h`: `F.WF Λ` -/
theorem WF.hazard_mono (x : X) : Monotone (F.hazard x) := fun s t hst => by
  rw [← add_tsub_cancel_of_le hst, h.hazard_add]
  exact le_self_add

/-- the integrated intensity until `t` is at most `Λ t`. `h`: the model is well formed with the
bound `Λ`; `x`: the start; `t`: the time.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events (implicit)
* `Λ`: a bound for the intensity of events (implicit)
* `x`: a state
* `t`: a number, not negative
* `h`: `F.WF Λ` -/
theorem WF.hazard_le (x : X) (t : ℝ≥0) : F.hazard x t ≤ Λ * t := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (t : ℝ))
    (C := (Λ : ℝ)) (f := fun u : ℝ => (F.rate (F.flow u.toNNReal x) : ℝ)) fun u _ => by
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact_mod_cast h.rate_le _
  rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg t), ← hazard_coe] at h1
  rw [← NNReal.coe_le_coe, NNReal.coe_mul]
  exact (le_abs_self _).trans h1

/-- the integrated intensity is jointly measurable in the start and the time. `h`: the model is well
formed.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events (implicit)
* `Λ`: a bound for the intensity of events (implicit)
* `h`: `F.WF Λ` -/
theorem WF.measurable_hazard : Measurable fun q : X × ℝ≥0 => F.hazard q.1 q.2 := by
  suffices hu : Measurable (Function.uncurry fun (t : ℝ≥0) (x : X) => F.hazard x t) by
    have he : (fun q : X × ℝ≥0 => F.hazard q.1 q.2)
      = (Function.uncurry fun (t : ℝ≥0) (x : X) => F.hazard x t) ∘ Prod.swap := rfl
    rw [he]
    exact hu.comp measurable_swap
  refine measurable_uncurry_of_continuous_of_measurable (u := fun (t : ℝ≥0) (x : X) => F.hazard x t)
    (fun x => h.hazard_continuous x) fun t => ?_
  have he : (fun x => F.hazard x t) = fun x => Real.toNNReal
      (∫ u in Ioc (0 : ℝ) t, (F.rate (F.flow u.toNNReal x) : ℝ)) := by
    funext x
    rw [hazard, intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
  rw [he]
  refine measurable_real_toNNReal.comp ?_
  have hm : Measurable fun q : X × ℝ => (F.rate (F.flow q.2.toNNReal q.1) : ℝ) :=
    (h.rate_meas.comp (h.flow_meas.comp (measurable_fst.prodMk
      (measurable_real_toNNReal.comp measurable_snd)))).coe_nnreal_real
  exact (hm.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc 0 (t : ℝ)))).measurable

/-! ### The wait -/

attribute [local irreducible] hazard

/-- the wait for the threshold `r` has ended by `s` exactly if the integrated intensity has reached
`r` by `s`. `h`: the model is well formed; `x`: the start; `r`: the threshold; `s`: the time.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events (implicit)
* `Λ`: a bound for the intensity of events (implicit)
* `x`: a state
* `r`, `s`: a number, not negative
* `h`: `F.WF Λ` -/
theorem WF.ring_le_iff (x : X) (r s : ℝ≥0) : F.ring x r ≤ s ↔ r ≤ F.hazard x s := by
  refine ⟨fun hs => ?_, fun hr => csInf_le' hr⟩
  have hc : IsClosed {t | r ≤ F.hazard x t} := isClosed_le continuous_const (h.hazard_continuous x)
  have hn : {t | r ≤ F.hazard x t}.Nonempty :=
    ((h.exhaust x).eventually_ge_atTop r).exists
  exact (show r ≤ F.hazard x (F.ring x r) from hc.csInf_mem hn (OrderBot.bddBelow _)).trans
    (h.hazard_mono x hs)

attribute [local irreducible] ring

/-- the wait is jointly measurable in the start and the threshold. `h`: the model is well formed.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events (implicit)
* `Λ`: a bound for the intensity of events (implicit)
* `h`: `F.WF Λ` -/
theorem WF.measurable_ring : Measurable fun q : X × ℝ≥0 => F.ring q.1 q.2 := by
  refine measurable_of_Iic fun s => ?_
  have : (fun q : X × ℝ≥0 => F.ring q.1 q.2) ⁻¹' Iic s = {q | q.2 ≤ F.hazard q.1 s} := by
    ext q
    exact h.ring_le_iff q.1 q.2 s
  rw [this]
  exact measurableSet_le measurable_snd
    (h.measurable_hazard.comp (measurable_fst.prodMk measurable_const))

/-- the wait from one start is measurable in the threshold. `h`: the model is well formed; `x`: the
start.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events (implicit)
* `Λ`: a bound for the intensity of events (implicit)
* `x`: a state
* `h`: `F.WF Λ` -/
theorem WF.ring_meas (x : X) : Measurable (F.ring x) := by
  have h1 := h.measurable_ring.comp (measurable_prodMk_left (x := x))
  exact h1

omit h in
/-- the law of the wait is a probability law. `F`: the model; `h`: it is well formed; `x`: the
start.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events (implicit)
* `x`: a state -/
theorem wait_prob (x : X) : IsProbabilityMeasure (F.waitLaw x) := by
  have := isProbabilityMeasure_expWait one_pos
  exact inferInstanceAs (IsProbabilityMeasure ((expWait 1).map (F.ring x)))

/-- the survival function, `P(τ > s) = e^(−H(x, s))`

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events (implicit)
* `Λ`: a bound for the intensity of events (implicit)
* `x`: a state
* `s`: a number, not negative
* `h`: `F.WF Λ` -/
theorem WF.wait_Ioi (x : X) (s : ℝ≥0) :
    F.waitLaw x (Ioi s) = ENNReal.ofReal (Real.exp (-(F.hazard x s : ℝ))) := by
  have h1 : F.ring x ⁻¹' Ioi s = Ioi (F.hazard x s) := by
    ext r
    simpa using not_congr (h.ring_le_iff x r s)
  have h2 : Real.toNNReal ⁻¹' Ioi (F.hazard x s) = (Iic (F.hazard x s : ℝ))ᶜ := by
    ext y
    simp [Real.lt_toNNReal_iff_coe_lt]
  have := isProbabilityMeasure_expMeasure one_pos
  rw [waitLaw, Measure.map_apply (h.ring_meas x) measurableSet_Ioi, h1, expWait,
    Measure.map_apply measurable_real_toNNReal measurableSet_Ioi, h2,
    prob_compl_eq_one_sub measurableSet_Iic, Truncate.expMeasure_Iic one_pos (NNReal.coe_nonneg _),
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by simp), one_mul, sub_sub_cancel]

/-- no event at a fixed time: `P(τ ≥ s) = e^(−H(x, s))` as well

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events (implicit)
* `Λ`: a bound for the intensity of events (implicit)
* `x`: a state
* `s`: a number, not negative
* `h`: `F.WF Λ` -/
theorem WF.wait_Ici (x : X) (s : ℝ≥0) :
    F.waitLaw x (Ici s) = ENNReal.ofReal (Real.exp (-(F.hazard x s : ℝ))) := by
  refine le_antisymm ?_ ((h.wait_Ioi x s).symm.trans_le (measure_mono Ioi_subset_Ici_self))
  rw [waitLaw, Measure.map_apply (h.ring_meas x) measurableSet_Ici]
  refine (measure_mono (t := Ici (F.hazard x s)) fun r hr => ?_).trans_eq
    ((expWait_Ici one_pos _).trans (by rw [one_mul]))
  by_contra hlt
  obtain ⟨t, ht, htr⟩ := intermediate_value_Icc zero_le (h.hazard_continuous x).continuousOn
    ⟨(hazard_zero x).trans_le zero_le, (not_le.1 hlt).le⟩
  have hts : t ≠ s := by
    rintro rfl
    exact hlt htr.le
  exact absurd (hr.trans ((h.ring_le_iff x r t).2 htr.ge)) (not_le.2 (lt_of_le_of_ne ht.2 hts))

/-- **the rest of a wait** at the age `s`, on the event that it lasts so long, is the wait of the
state then reached, with the weight `e^(−H(x, s))`

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events (implicit)
* `Λ`: a bound for the intensity of events (implicit)
* `x`: a state
* `s`: a number, not negative
* `h`: `F.WF Λ` -/
theorem WF.wait_shift (x : X) (s : ℝ≥0) : ((F.waitLaw x).restrict (Ici s)).map (fun t => t - s)
    = ENNReal.ofReal (Real.exp (-(F.hazard x s : ℝ))) • F.waitLaw (F.flow s x) := by
  have := wait_prob (F := F) x
  have hm : Measurable fun t : ℝ≥0 => t - s := measurable_id.sub_const s
  have : IsFiniteMeasure (((F.waitLaw x).restrict (Ici s)).map fun t => t - s) :=
    Measure.isFiniteMeasure_map _ _
  refine Measure.ext_of_Ici _ _ fun a => ?_
  have hs : (fun t : ℝ≥0 => t - s) ⁻¹' Ici a ∩ Ici s = Ici (s + a) := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_Ici]
    exact ⟨fun ht => by rw [add_comm]; exact (le_tsub_iff_right ht.2).1 ht.1,
      fun ht => ⟨le_tsub_of_add_le_left ht, le_self_add.trans ht⟩⟩
  rw [Measure.map_apply hm measurableSet_Ici, Measure.restrict_apply (hm measurableSet_Ici), hs,
    h.wait_Ici, smul_apply, h.wait_Ici, h.hazard_add, smul_eq_mul,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, NNReal.coe_add, neg_add]

/-! ### The two kernels -/

omit h in
/-- the law of the event for a given wait: its type is drawn at the pre-event state. `F`: the model;
`x`: the start; `t`: the wait; `A`: a set of triples (type, pre-event state, wait), `hA`:
measurable.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events (implicit)
* `x`: a state
* `t`: a number, not negative
* `A`: a set of triples of event, landing and time (implicit)
* `hA`: `MeasurableSet A` -/
theorem draw_apply (x : X) (t : ℝ≥0) {A : Set ((E × X) × ℝ≥0)} (hA : MeasurableSet A) :
    F.draw (x, t) A = F.mark (F.flow t x) {e | ((e, F.flow t x), t) ∈ A} :=
  Measure.map_apply (by fun_prop) hA

/-- this law depends measurably on the start and the wait. `h`: the model is well formed.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events (implicit)
* `Λ`: a bound for the intensity of events (implicit)
* `h`: `F.WF Λ` -/
theorem WF.measurable_draw : Measurable F.draw := by
  have := h.mark_prob
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have hg : Measurable fun p : (X × ℝ≥0) × E => ((p.2, F.flow p.1.2 p.1.1), p.1.2) :=
    (measurable_snd.prodMk (h.flow_meas.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)
  have h1 := Kernel.measurable_kernel_prodMk_left
    (κ := F.mark.comap (fun q : X × ℝ≥0 => F.flow q.2 q.1) h.flow_meas) (hg hA)
  have h2 : (fun q : X × ℝ≥0 => F.draw q A) = fun q =>
      F.mark.comap (fun q : X × ℝ≥0 => F.flow q.2 q.1) h.flow_meas q
        (Prod.mk q ⁻¹' ((fun p : (X × ℝ≥0) × E => ((p.2, F.flow p.1.2 p.1.1), p.1.2)) ⁻¹' A)) := by
    funext q
    exact draw_apply q.1 q.2 hA
  rw [h2]
  exact h1

/-- for one start it depends measurably on the wait. `h`: the model is well formed; `x`: the start.
* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events (implicit)
* `Λ`: a bound for the intensity of events (implicit)
* `x`: a state
* `h`: `F.WF Λ` -/
theorem WF.measurable_draw_at (x : X) : Measurable fun t => F.draw (x, t) :=
  h.measurable_draw.comp measurable_prodMk_left

/-- the pre-event kernel while play goes on: the wait is drawn, then the event. `h`: the model is
well formed; `x`: the start, `hx`: play goes on there; `A`: a set of events, `hA`: measurable.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events (implicit)
* `Λ`: a bound for the intensity of events (implicit)
* `x`: a state (implicit)
* `A`: a set of triples of event, landing and time (implicit)
* `h`, `hx`, `hA`: `F.WF Λ`; `x ∈ F.live`; `MeasurableSet A` -/
theorem WF.event_apply {x : X} (hx : x ∈ F.live) {A : Set ((E × X) × ℝ≥0)} (hA : MeasurableSet A) :
    F.motion.event x A = ∫⁻ t, F.draw (x, t) A ∂(F.waitLaw x) := by
  have h1 : F.motion.event x = (F.waitLaw x).bind fun t => F.draw (x, t) := ite_eq_left hx
  rw [h1, Measure.bind_apply hA (h.measurable_draw_at x).aemeasurable]

omit h in
/-- the pre-event kernel is zero where play has ended. `F`: the model; `x`: the state, `hx`: it is
not live.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events (implicit)
* `x`: a state (implicit)
* `hx`: `x ∉ F.live` -/
theorem event_dead {x : X} (hx : x ∉ F.live) : F.motion.event x = 0 := ite_eq_right hx

/-- the wait of the next event has the law `waitLaw`

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events (implicit)
* `Λ`: a bound for the intensity of events (implicit)
* `x`: a state (implicit)
* `B`: an element of `Set NNReal`
* `h`, `hx`, `hB`: `F.WF Λ`; `x ∈ F.live`; `MeasurableSet B` -/
theorem WF.event_snd {x : X} (hx : x ∈ F.live) {B : Set ℝ≥0} (hB : MeasurableSet B) :
    F.motion.event x {p | p.2 ∈ B} = F.waitLaw x B := by
  have := h.mark_prob
  rw [h.event_apply hx (A := {p | p.2 ∈ B}) (measurable_snd hB), ← lintegral_indicator_one hB]
  refine lintegral_congr fun t => ?_
  rw [draw_apply x t (A := {p | p.2 ∈ B}) (measurable_snd hB)]
  by_cases ht : t ∈ B <;> simp [ht]

/-- the pre-event kernel gives finite measures. `h`: the model is well formed; `x`: the start.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events (implicit)
* `Λ`: a bound for the intensity of events (implicit)
* `x`: a state
* `h`: `F.WF Λ` -/
theorem WF.event_finite (x : X) : IsFiniteMeasure (F.motion.event x) := by
  by_cases hx : x ∈ F.live
  · have := wait_prob (F := F) x
    exact ⟨by simpa using (h.event_snd hx MeasurableSet.univ).trans_lt (measure_lt_top _ _)⟩
  · rw [event_dead hx]
    infer_instance

/-- the pre-event kernel depends measurably on the start. `h`: the model is well formed.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events (implicit)
* `Λ`: a bound for the intensity of events (implicit)
* `h`: `F.WF Λ` -/
theorem WF.measurable_event : Measurable F.motion.event := by
  have := isProbabilityMeasure_expWait one_pos
  refine Measurable.ite h.live_meas ?_ measurable_const
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have h1 : ∀ x, ((F.waitLaw x).bind fun t => F.draw (x, t)) A
      = ∫⁻ r, F.draw (x, F.ring x r) A ∂(expWait 1) := fun x => by
    have hd : Measurable fun t => F.draw (x, t) A :=
      (Measure.measurable_coe hA).comp (h.measurable_draw_at x)
    rw [Measure.bind_apply hA (h.measurable_draw_at x).aemeasurable, waitLaw,
      lintegral_map hd (h.ring_meas x)]
  simp only [h1]
  exact Measurable.lintegral_prod_right' (f := fun q : X × ℝ≥0 => F.draw (q.1, F.ring q.1 q.2) A)
    ((Measure.measurable_coe hA).comp (h.measurable_draw.comp
      (measurable_fst.prodMk h.measurable_ring)))

omit h in
/-- the state at the time `s` while no event has come: a point mass at the flow with the survival
probability. `F`: the model; `x`: the start, `hx`: play goes on there; `s`: the time.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events (implicit)
* `x`: a state (implicit)
* `s`: a number, not negative
* `hx`: `x ∈ F.live` -/
theorem alive_live {x : X} (hx : x ∈ F.live) (s : ℝ≥0) :
    F.alive s x = ENNReal.ofReal (Real.exp (-(F.hazard x s : ℝ))) • Measure.dirac (F.flow s x) :=
  ite_eq_left hx

omit h in
/-- where play has ended this measure is zero. `F`: the model; `x`: the state, `hx`: it is not live;
`s`: the time.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events (implicit)
* `x`: a state (implicit)
* `s`: a number, not negative
* `hx`: `x ∉ F.live` -/
theorem alive_dead {x : X} (hx : x ∉ F.live) (s : ℝ≥0) : F.alive s x = 0 := ite_eq_right hx

/-- this measure depends measurably on the time and the start. `h`: the model is well formed.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events (implicit)
* `Λ`: a bound for the intensity of events (implicit)
* `h`: `F.WF Λ` -/
theorem WF.measurable_alive : Measurable fun q : ℝ≥0 × X => F.alive q.1 q.2 := by
  refine Measurable.ite (measurable_snd h.live_meas) ?_ measurable_const
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have h1 : Measurable fun q : ℝ≥0 × X => ENNReal.ofReal (Real.exp (-(F.hazard q.2 q.1 : ℝ))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (h.measurable_hazard.comp measurable_swap).coe_nnreal_real.neg)
  exact h1.mul ((Measure.measurable_coe hA).comp
    (Measure.measurable_dirac.comp (h.flow_meas.comp measurable_swap)))

omit h in
/-- its mass is at most 1. `F`: the model; `s`: the time; `x`: the start.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events (implicit)
* `s`: a number, not negative
* `x`: a state -/
theorem alive_le_one (s : ℝ≥0) (x : X) : F.alive s x univ ≤ 1 := by
  by_cases hx : x ∈ F.live
  · rw [alive_live hx, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (by simp))
  · simp [alive_dead hx]

/-- the same with the time kept as the first coordinate. `h`: the model is well formed.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events (implicit)
* `Λ`: a bound for the intensity of events (implicit)
* `h`: `F.WF Λ` -/
theorem WF.measurable_alive_pair :
    Measurable fun q : ℝ≥0 × X => (F.alive q.1 q.2).map (Prod.mk q.1) := by
  let κ : Kernel (ℝ≥0 × X) X := ⟨_, h.measurable_alive⟩
  have : IsFiniteKernel κ := ⟨1, ENNReal.one_lt_top, fun q => alive_le_one q.1 q.2⟩
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have hg : Measurable fun p : (ℝ≥0 × X) × X => (p.1.1, p.2) := by fun_prop
  have h1 := Kernel.measurable_kernel_prodMk_left (κ := κ) (hg hA)
  have h2 : (fun q : ℝ≥0 × X => (F.alive q.1 q.2).map (Prod.mk q.1) A) = fun q =>
      κ q (Prod.mk q ⁻¹' ((fun p : (ℝ≥0 × X) × X => (p.1.1, p.2)) ⁻¹' A)) := by
    funext q
    exact Measure.map_apply measurable_prodMk_left hA
  rw [h2]
  exact h1

omit h in
/-- Lebesgue measure on the times is a countable sum of finite measures. -/
instance : SFinite lebNN := by
  have h0 : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) := MeasurableEmbedding.subtype_coe measurableSet_Ici
  have h1 : lebNN = ((volume : Measure ℝ).restrict (Ici 0)).map Real.toNNReal := by
    ext A hA
    rw [Measure.map_apply measurable_real_toNNReal hA,
      Measure.restrict_apply (measurable_real_toNNReal hA), KernelForm.lebNN, h0.comap_apply]
    congr 1
    ext y
    refine ⟨?_, fun hy => ⟨y.toNNReal, hy.1, Real.coe_toNNReal y hy.2⟩⟩
    rintro ⟨r, hr, rfl⟩
    exact ⟨by simpa using hr, r.2⟩
  rw [h1]
  infer_instance

/-! ### The four properties -/

/-- property 1

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events (implicit)
* `Λ`: a bound for the intensity of events (implicit)
* `h`: `F.WF Λ` -/
theorem WF.meas : F.motion.Meas := by
  refine ⟨h.measurable_event, Measure.measurable_of_measurable_coe _ fun A hA => ?_⟩
  have h1 : ∀ x, F.motion.occ x A = ∫⁻ s, (F.alive s x).map (Prod.mk s) A ∂lebNN := fun x =>
    Measure.bind_apply hA (h.measurable_alive_pair.comp measurable_prodMk_right).aemeasurable
  simp only [h1]
  exact Measurable.lintegral_prod_right'
    (f := fun q : X × ℝ≥0 => (F.alive q.2 q.1).map (Prod.mk q.2) A)
    ((Measure.measurable_coe hA).comp (h.measurable_alive_pair.comp measurable_swap))

/-- property 2

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events (implicit)
* `Λ`: a bound for the intensity of events (implicit)
* `h`: `F.WF Λ` -/
theorem WF.agrees : F.motion.Agrees := by
  intro x
  ext A hA
  have h0 : F.motion.occ x (Prod.fst ⁻¹' A)
      = ∫⁻ s, (F.alive s x).map (Prod.mk s) (Prod.fst ⁻¹' A) ∂lebNN :=
    Measure.bind_apply (measurable_fst hA)
      (h.measurable_alive_pair.comp measurable_prodMk_right).aemeasurable
  rw [Measure.map_apply measurable_fst hA, withDensity_apply _ hA, h0, ← lintegral_indicator hA]
  refine lintegral_congr fun s => ?_
  rw [Measure.map_apply measurable_prodMk_left (measurable_fst hA)]
  by_cases hx : x ∈ F.live
  · have h1 := (h.event_snd hx (measurableSet_Ioi (a := s))).trans (h.wait_Ioi x s)
    by_cases hs : s ∈ A
    · rw [indicator_of_mem hs, alive_live hx]
      simpa [preimage, hs] using h1.symm
    · rw [indicator_of_notMem hs]
      simp [preimage, hs]
  · simp [alive_dead hx, event_dead hx]

/-- the cut of a wait

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events (implicit)
* `Λ`: a bound for the intensity of events (implicit)
* `s`: a number, not negative
* `x`: a state
* `A`: a set of triples of event, landing and time
* `h`, `hA`: `F.WF Λ`; `MeasurableSet A` -/
theorem WF.cut (s : ℝ≥0) (x : X) (A : Set ((E × X) × ℝ≥0)) (hA : MeasurableSet A) :
    F.motion.event x {p | s ≤ p.2 ∧ (p.1, p.2 - s) ∈ A}
      = ∫⁻ z, F.motion.event z A ∂(F.alive s x) := by
  by_cases hx : x ∈ F.live
  · have hB : MeasurableSet {p : (E × X) × ℝ≥0 | s ≤ p.2 ∧ (p.1, p.2 - s) ∈ A} :=
      (measurableSet_le measurable_const measurable_snd).inter
        ((measurable_fst.prodMk (measurable_snd.sub_const s)) hA)
    have hd : Measurable fun t => F.draw (F.flow s x, t) A :=
      (Measure.measurable_coe hA).comp (h.measurable_draw_at _)
    have he : Measurable fun z => F.motion.event z A :=
      (Measure.measurable_coe hA).comp h.measurable_event
    have hsub : Measurable fun t : ℝ≥0 => t - s := measurable_id.sub_const s
    rw [alive_live hx, lintegral_smul_measure, lintegral_dirac' _ he,
      h.event_apply (h.live_flow s x hx) hA, h.event_apply hx hB, ← lintegral_smul_measure,
      ← h.wait_shift, lintegral_map hd hsub,
      ← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun t => ?_
    rw [draw_apply x t hB]
    by_cases ht : s ≤ t
    · rw [indicator_of_mem (mem_Ici.2 ht), draw_apply _ _ hA, ← h.flow_add,
        add_tsub_cancel_of_le ht]
      simp [ht]
    · rw [indicator_of_notMem (by simpa using ht)]
      simp [ht]
  · simp [event_dead hx, alive_dead hx]

/-- property 3, with the family `alive`

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events (implicit)
* `Λ`: a bound for the intensity of events (implicit)
* `h`: `F.WF Λ` -/
theorem WF.isFamily : F.motion.IsFamily F.alive where
  meas := h.measurable_alive
  start x hx := by
    have hl : x ∈ F.live := by
      by_contra hn
      exact hx (event_dead hn)
    simp [alive_live hl, hazard_zero, h.flow_zero]
  occ_eq _ := rfl
  add s t x := by
    have hm : Measurable (F.alive t) := h.measurable_alive.comp measurable_prodMk_left
    by_cases hx : x ∈ F.live
    · ext A hA
      have hm' : Measurable fun z => F.alive t z A := (Measure.measurable_coe hA).comp hm
      rw [Measure.bind_apply hA hm.aemeasurable, alive_live hx s, lintegral_smul_measure,
        lintegral_dirac' _ hm', alive_live hx,
        alive_live (h.live_flow s x hx), h.hazard_add, h.flow_add, NNReal.coe_add, neg_add,
        Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _), mul_smul, smul_apply]
    · simp [alive_dead hx]
  cut s x A hA := h.cut s x A hA

/-- the wait has at most the rate `Λ`

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events (implicit)
* `Λ`: a bound for the intensity of events (implicit)
* `x`: a state
* `h`, `hΛ`: `F.WF Λ`; `0 < Λ` -/
theorem WF.rateLE (hΛ : 0 < Λ) (x : X) :
    Truncate.RateLE Λ ((F.motion.event x).map fun p => (p.2 : ℝ)) := by
  by_cases hx : x ∈ F.live
  · have := wait_prob (F := F) x
    refine Truncate.rateLE_of_hazard (H := fun t => (F.hazard x t.toNNReal : ℝ))
      (by exact_mod_cast hΛ) (fun t ht => ?_) (by simp [hazard_zero]) fun t ht => ?_
    · have h1 : (fun p : (E × X) × ℝ≥0 => (p.2 : ℝ)) ⁻¹' Iic t = {p | p.2 ∈ Iic t.toNNReal} := by
        ext p
        simp [Real.le_toNNReal_iff_coe_le ht]
      rw [Measure.map_apply (by fun_prop) measurableSet_Iic, h1, h.event_snd hx measurableSet_Iic,
        ← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi, h.wait_Ioi, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ (Real.exp_nonneg _)]
    · have h2 := NNReal.coe_le_coe.2 (h.hazard_le x t.toNNReal)
      rwa [NNReal.coe_mul, Real.coe_toNNReal t ht] at h2
  · rw [event_dead hx, Measure.map_zero]
    exact fun t => zero_le

/-- **A flow with a bounded intensity and without guards has the four named properties.** `h`: the
model is well formed with the bound `Λ`; `hΛ`: the bound is positive. The result: measurability,
agreement of the two kernels, time consistency, and no accumulation for every landing kernel.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `F`: the flow with events (implicit)
* `Λ`: a bound for the intensity of events (implicit)
* `h`, `hΛ`: `F.WF Λ`; `0 < Λ` -/
theorem WF.properties (hΛ : 0 < Λ) : F.motion.Meas ∧ F.motion.Agrees ∧ F.motion.TimeConsistent ∧
    ∀ (land : Kernel (E × X) X) [IsMarkovKernel land], F.motion.NoAccumulation land :=
  have := h.event_finite
  ⟨h.meas, h.agrees, ⟨_, h.isFamily⟩, fun land _ =>
    F.motion.noAccumulation_of_rateLE (by exact_mod_cast hΛ) (h.rateLE hΛ) land⟩

end hazard

/-! ### Constant rates: exponential clocks -/

/-- **the model with constant rates**: the state does not change between events. `q`: the rate of
the next event at a state; `mark`: the law of its type; `live`: where the play goes on.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `q`: a number for each state
* `mark`: the law of the event at each state
* `live`: a set of states -/
def clocks (q : X → ℝ≥0) (mark : Kernel X E) (live : Set X) : FlowModel E X where
  flow _ x := x
  rate := q
  mark := mark
  live := live

/-- with constant rates the integrated intensity is `q x · t`. `q`: the rates; `mark`: the law of
the types; `live`: the states at which play goes on; `x`: the state; `t`: the time.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `q`: a number for each state
* `mark`: the law of the event at each state
* `live`: a set of states
* `x`: a state
* `t`: a number, not negative -/
theorem clocks_hazard (q : X → ℝ≥0) (mark : Kernel X E) (live : Set X) (x : X) (t : ℝ≥0) :
    (clocks q mark live).hazard x t = q x * t := by
  apply NNReal.coe_injective
  rw [hazard_coe]
  simp [clocks, mul_comm]

/-- constant positive rates of at most `Λ` are a well-formed model

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`, `[ProbabilityTheory.IsMarkovKernel mark]`: the
  measurable sets of `E`; the measurable sets of `X`; the laws are probabilities
* `Λ`: a bound for the intensity of events (implicit)
* `q`: a number for each state (implicit)
* `mark`: the law of the event at each state
* `live`: a set of states (implicit)
* `hq`, `hm`, `hΛ`, `hl`: `∀ (x : X), 0 < q x`; `Measurable q`; `∀ (x : X), q x ≤ Λ`; `MeasurableSet
  live` -/
theorem clocks_wf {q : X → ℝ≥0} (hq : ∀ x, 0 < q x) (hm : Measurable q) (hΛ : ∀ x, q x ≤ Λ)
    (mark : Kernel X E) [IsMarkovKernel mark] {live : Set X} (hl : MeasurableSet live) :
    (clocks q mark live).WF Λ where
  flow_zero _ := rfl
  flow_add _ _ _ := rfl
  flow_meas := measurable_fst
  rate_meas := hm
  rate_le := hΛ
  mark_prob := ‹_›
  live_meas := hl
  live_flow _ _ hx := hx
  exhaust x := by
    rw [funext (clocks_hazard q mark live x)]
    exact Tendsto.const_mul_atTop (hq x) tendsto_id

/-- **the wait at a state is the exponential law of its rate**

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`, `[ProbabilityTheory.IsMarkovKernel mark]`: the
  measurable sets of `E`; the measurable sets of `X`; the laws are probabilities
* `Λ`: a bound for the intensity of events (implicit)
* `q`: a number for each state (implicit)
* `mark`: the law of the event at each state
* `live`: a set of states (implicit)
* `x`: a state
* `hq`, `hm`, `hΛ`, `hl`: `∀ (x : X), 0 < q x`; `Measurable q`; `∀ (x : X), q x ≤ Λ`; `MeasurableSet
  live` -/
theorem clocks_wait {q : X → ℝ≥0} (hq : ∀ x, 0 < q x) (hm : Measurable q) (hΛ : ∀ x, q x ≤ Λ)
    (mark : Kernel X E) [IsMarkovKernel mark] {live : Set X} (hl : MeasurableSet live) (x : X) :
    (clocks q mark live).waitLaw x = expWait (q x) := by
  have h := clocks_wf hq hm hΛ mark hl
  have := wait_prob (F := clocks q mark live) x
  refine Measure.ext_of_Ici _ _ fun s => ?_
  rw [h.wait_Ici, expWait_Ici (by exact_mod_cast hq x), clocks_hazard, NNReal.coe_mul]

/-- **Finitely many states with constant positive rates have the four named properties.** `q`, `hq`:
the rates, positive (outside `live` they are not read); `mark`: the laws of the types of events;
`live`: the states at which the play goes on.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`, `[Finite X]`, `[MeasurableSingletonClass X]`,
  `[ProbabilityTheory.IsMarkovKernel mark]`: the measurable sets of `E`; the measurable sets of `X`;
  `X` is finite; single points of `X` are measurable; the laws are probabilities
* `q`: a number for each state (implicit)
* `mark`: the law of the event at each state
* `live`: a set of states
* `hq`: `∀ (x : X), 0 < q x` -/
theorem clocks_properties [Finite X] [MeasurableSingletonClass X] {q : X → ℝ≥0}
    (hq : ∀ x, 0 < q x) (mark : Kernel X E) [IsMarkovKernel mark] (live : Set X) :
    (clocks q mark live).motion.Meas ∧ (clocks q mark live).motion.Agrees ∧
      (clocks q mark live).motion.TimeConsistent ∧
        ∀ (land : Kernel (E × X) X) [IsMarkovKernel land],
          (clocks q mark live).motion.NoAccumulation land := by
  obtain ⟨Λ, hΛ⟩ := (Set.finite_range q).bddAbove
  have hΛ' : ∀ x, q x ≤ max Λ 1 := fun x => (hΛ (mem_range_self x)).trans (le_max_left _ _)
  exact (clocks_wf hq (measurable_of_finite q) hΛ' mark
    (Set.toFinite live).measurableSet).properties (lt_max_of_lt_right one_pos)

end FlowModel

end SafeAgents

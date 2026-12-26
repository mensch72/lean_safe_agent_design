import Trial.Measurable.ProofsClock
import Trial.Measurable.TruncateHorizon

/-!
# The two kernels of a model of motion and their four named properties (plan task 7.1)

Between two events nobody chooses, so from a state `x` the motion is fixed up to chance. Ruling 34
lets the core read it through two kernels only (`Motion`):

* the *pre-event kernel* `κ(x; de, dy, dτ)`: the joint law of the type `e` of the next event, of the
  state `y` just before it and of the wait `τ` until it;
* the *occupation kernel* `O(x; ds, dz)`: the expected time that the state spends in `dz`, at times
  in `ds` after `x`, before the next event. It holds no discount rate.

At a state where the play has ended both are zero. The four named properties of
`notes/model-design.md`, Section 2.13, as propositions:

1. `Motion.Meas`: both depend measurably on `x`.
2. `Motion.Agrees`: the time spent before the event, near the time `s`, is the probability that no
   event has come by `s`. For the kernels of a measurable form this is `Occupation.Agrees`
   (`KernelForm.motion_agrees_iff`).
3. `Motion.TimeConsistent`: there is a family `M_s(x; dz)`, the law of the state at the time `s` on
   the event that no event has come before `s`, whose density in time is `O`, with
   `M_(s+t) = M_s M_t`, and such that cutting a wait at the time `s` and starting anew from the
   state reached gives the same law of the event (`Motion.IsFamily`).
4. `Motion.NoAccumulation`: for a landing kernel, the probability of at least `n` events within a
   time `T` tends to 0 as `n` grows, for every `T`.

*The form chosen for the family `M_s`.* It is not a third kernel of the model: property 3 asks that
such a family exists, with its laws at all times `s` and `t`. The occupation kernel fixes it for
almost every time only.

`Motion.noAccumulation_of_rateLE`: events of a rate of at most `Λ` do not accumulate, by the bound
`P(at least n events by T) ≤ P(Poisson(Λ T) ≥ n)` of `TruncateHorizon.lean`.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open KernelForm (lebNN)

/-- **A model of motion, as the core reads it.** Parameters: `E`: the types of events; `X`: the
states.

* `E`, `X`: the types of events, the states
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X` -/
structure Motion (E X : Type) [MeasurableSpace E] [MeasurableSpace X] where
  /-- the pre-event kernel `κ(x; de, dy, dτ)`: type, pre-event state and wait of the next event;
  0 at a state where the play has ended -/
  event : X → Measure ((E × X) × ℝ≥0)
  /-- the occupation kernel `O(x; ds, dz)`: the expected time spent before the next event -/
  occ : X → Measure (ℝ≥0 × X)

namespace Motion

variable {E X : Type} [MeasurableSpace E] [MeasurableSpace X] (M : Motion E X)

/-- **Property 1, measurability.** `M`: the motion. The result is the proposition that both kernels
depend measurably on the state.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `M`: the model of motion -/
def Meas : Prop := Measurable M.event ∧ Measurable M.occ

/-- **Property 2, the two kernels agree.** `M`: the motion. The result is the proposition
`O(x; ds × X) = κ(x; τ > s) ds` for every state `x`.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `M`: the model of motion -/
def Agrees : Prop :=
  ∀ x, (M.occ x).map Prod.fst = lebNN.withDensity fun s => M.event x {p | s < p.2}

/-- **A family `M_s` that belongs to a motion.** Parameters: `M`: the motion; `m`: the family,
`m s x` is the law of the state at the time `s` after `x` on the event that no event has come
before `s`.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `M`: the model of motion
* `m`: an element of `NNReal → X → MeasureTheory.Measure X` -/
structure IsFamily (m : ℝ≥0 → X → Measure X) : Prop where
  /-- it depends measurably on the time and on the state -/
  meas : Measurable fun q : ℝ≥0 × X => m q.1 q.2
  /-- at the time 0 the state is still `x`, unless the play has ended -/
  start : ∀ x, M.event x ≠ 0 → m 0 x = Measure.dirac x
  /-- it is the density in time of the occupation kernel, `O(x; ds, dz) = M_s(x; dz) ds` -/
  occ_eq : ∀ x, M.occ x = lebNN.bind fun s => (m s x).map (Prod.mk s)
  /-- `M_(s+t) = M_s M_t` -/
  add : ∀ s t x, m (s + t) x = (m s x).bind (m t)
  /-- the cut of a wait at the time `s`: type, pre-event state and *remaining* wait have the law
  `∫ M_s(x; dz) κ(z; ·)` -/
  cut : ∀ s x, ∀ A : Set ((E × X) × ℝ≥0), MeasurableSet A →
    M.event x {p | s ≤ p.2 ∧ (p.1, p.2 - s) ∈ A} = ∫⁻ z, M.event z A ∂(m s x)

/-- **Property 3, time consistency.** `M`: the motion. The result is the proposition that a family
`M_s` belongs to it.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `M`: the model of motion -/
def TimeConsistent : Prop := ∃ m, M.IsFamily m

/-- the law of the wait and of the state after the next event. `M`: the motion; `land`: the landing
kernel, from the type and the pre-event state to the state after the event; `x`: the state. The
result is a measure on `ℝ × X`.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `M`: the model of motion
* `land`: the law of the landing after an event
* `x`: a state -/
noncomputable def next (land : Kernel (E × X) X) (x : X) : Measure (ℝ × X) :=
  ((M.event x) ⊗ₘ (land.comap Prod.fst measurable_fst)).map fun q => ((q.1.2 : ℝ), q.2)

/-- **Property 4, no accumulation of events.** `M`: the motion; `land`: the landing kernel. The
result is the proposition that for every start `x` and every time `T` the probability of at least
`n` events within `T` tends to 0 as `n` grows.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`: the measurable sets of `E`; the measurable sets of
  `X`
* `M`: the model of motion
* `land`: the law of the landing after an event -/
def NoAccumulation (land : Kernel (E × X) X) : Prop :=
  ∀ (x : X) (T : ℝ), 0 ≤ T →
    Tendsto (fun n => Truncate.reach (Truncate.horizonStep (M.next land)) n (T, x)) atTop (𝓝 0)

/-- the wait of the next step is that of the event. `land`: the landing kernel; `x`: the state. The
result is the equality of the two laws on ℝ.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`, `[∀ (x : X), MeasureTheory.SFinite (M.event x)]`,
  `[ProbabilityTheory.IsMarkovKernel land]`: the measurable sets of `E`; the measurable sets of `X`;
  the measure is a sum of finite ones; the laws are probabilities
* `M`: the model of motion
* `land`: the law of the landing after an event
* `x`: a state -/
theorem next_fst [∀ x, SFinite (M.event x)] (land : Kernel (E × X) X) [IsMarkovKernel land]
    (x : X) :
    (M.next land x).map Prod.fst = (M.event x).map fun p => (p.2 : ℝ) := by
  have h1 : Measurable fun q : ((E × X) × ℝ≥0) × X => ((q.1.2 : ℝ), q.2) := by fun_prop
  have h2 : Measurable fun p : (E × X) × ℝ≥0 => (p.2 : ℝ) := by fun_prop
  rw [next, Measure.map_map measurable_fst h1]
  conv_rhs => rw [← Measure.fst_compProd (M.event x) (land.comap Prod.fst measurable_fst),
    Measure.fst, Measure.map_map h2 measurable_fst]
  rfl

/-- the Poisson tail vanishes. `a`, `ha`: the parameter, not negative. The result is
`P(Poisson(a) ≥ n) → 0`.

* `a`: a number (implicit)
* `ha`: `0 ≤ a` -/
theorem tendsto_poissonTail {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (Truncate.poissonTail a) atTop (𝓝 0) :=
  squeeze_zero (Truncate.poissonTail_nonneg ha) (Truncate.poissonTail_le ha)
    (FloorSemiring.tendsto_pow_div_factorial_atTop a)

/-- **A bounded rate excludes accumulation.** `Λ`, `hΛ`: the bound, positive; `h`: from every state
the wait has at most the rate `Λ` (`Truncate.RateLE`); `land`: the landing kernel. The result is
property 4.

* `E`, `X`: the types of events, the states (implicit)
* `[MeasurableSpace E]`, `[MeasurableSpace X]`, `[∀ (x : X), MeasureTheory.SFinite (M.event x)]`,
  `[ProbabilityTheory.IsMarkovKernel land]`: the measurable sets of `E`; the measurable sets of `X`;
  the measure is a sum of finite ones; the laws are probabilities
* `M`: the model of motion
* `Λ`: a bound for the intensity of events (implicit)
* `land`: the law of the landing after an event
* `hΛ`: `0 < Λ`
* `h`: `∀ (x : X), Truncate.RateLE Λ (MeasureTheory.Measure.map (fun p ↦ ↑p.2) (M.event x))` -/
theorem noAccumulation_of_rateLE [∀ x, SFinite (M.event x)] {Λ : ℝ} (hΛ : 0 < Λ)
    (h : ∀ x, Truncate.RateLE Λ ((M.event x).map fun p => (p.2 : ℝ)))
    (land : Kernel (E × X) X) [IsMarkovKernel land] : M.NoAccumulation land := by
  intro x T hT
  have : ∀ x, SFinite (M.next land x) := fun x => by unfold next; infer_instance
  have h0 : Tendsto (fun n => ENNReal.ofReal (Truncate.poissonTail (Λ * T) n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_poissonTail (mul_nonneg hΛ.le hT))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
    fun n => Truncate.reach_horizon_le hΛ (fun x => by rw [next_fst]; exact h x) n T x hT

end Motion

/-! ### The two kernels of a measurable form -/

namespace KernelForm

variable {S : GameSig} {X D : Type} [MeasurableSpace X] (G : KernelForm S X D)

/-- **the motion of a measurable form** whose waits depend on the draw only. `G`: the form; `h`: the
law of the wait of every draw; `O`: the occupation kernel. The result is a motion.

* `X`, `D`: the states, the laws of waiting times (implicit)
* `[MeasurableSpace X]`: the measurable sets of `X`
* `S`: the signature: who moves at an event, and with which actions (implicit)
* `G`: the game form in measurable form
* `h`: an element of `X × S.E × X → MeasureTheory.ProbabilityMeasure NNReal`
* `O`: the time that is spent in each state until the next event -/
noncomputable def motion (h : X × (S.E × X) → ProbabilityMeasure ℝ≥0) (O : Occupation X) :
    Motion S.E X := ⟨G.kappa h, O.occ⟩

/-- the two kernels of a form are kernels, so property 1 holds. `h`, `O`: as in `motion`.

* `X`, `D`: the states, the laws of waiting times (implicit)
* `[MeasurableSpace X]`: the measurable sets of `X`
* `S`: the signature: who moves at an event, and with which actions (implicit)
* `G`: the game form in measurable form
* `h`: an element of `X × S.E × X → MeasureTheory.ProbabilityMeasure NNReal`
* `O`: the time that is spent in each state until the next event -/
theorem motion_meas (h : X × (S.E × X) → ProbabilityMeasure ℝ≥0) (O : Occupation X) :
    (G.motion h O).Meas := ⟨(G.kappa h).measurable, O.occ.measurable⟩

/-- property 2 of the motion of a form is `Occupation.Agrees`. `h`, `O`: as in `motion`.

* `X`, `D`: the states, the laws of waiting times (implicit)
* `[MeasurableSpace X]`: the measurable sets of `X`
* `S`: the signature: who moves at an event, and with which actions (implicit)
* `G`: the game form in measurable form
* `h`: an element of `X × S.E × X → MeasureTheory.ProbabilityMeasure NNReal`
* `O`: the time that is spent in each state until the next event -/
theorem motion_agrees_iff (h : X × (S.E × X) → ProbabilityMeasure ℝ≥0) (O : Occupation X) :
    (G.motion h O).Agrees ↔ Occupation.Agrees G O h := Iff.rfl

end KernelForm

end SafeAgents

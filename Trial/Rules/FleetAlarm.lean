import Trial.Rules.FleetWhole

/-!
# An alarm, or little harm

This draft formalizes task 14 of `notes/fleet-failure-modes.md`.  A course is a finite history
at which observation stops: either at the first alarm or at the final horizon.  Thus `p` and
`q k` below are the actual laws of these stopped courses, and an alarm course represents the
event that an alarm has occurred at some time.  This is the finite-course form of the sequential
false-alarm theorem `WholeFleet.Delivered.chance_le_of_evidence`; it does not replace that
whole-play theorem.

Concretely, if `τ` stops original courses and `p₀`, `q₀` are their original laws, instantiate
`p = Meas.map τ p₀` and `q k = Meas.map τ (q₀ k)`.  Then `chance_map` rewrites the chance
statements to the corresponding lifted events under the original laws.
`false_alarm_le_of_stop` and `chance_no_alarm_le_of_stop` package this transport explicitly;
`protocolHarm_le_of_stop` states the off bound directly on original courses.

The evidence is `∑ k, w k * q k x / p x`.  If `p x = 0` and the mixture has positive mass,
the evidence is defined to be `1 / α`, so such a course alarms immediately.  This convention
makes the singularity explicit and needs no absolute-continuity assumption.

The main results are `false_alarm_le_of_stop`, `chance_no_alarm_le_of_stop`,
`no_alarm_bound_sharp`, `alarm_step_harm_counterexample`, and `protocolHarm_le_of_stop`.  The last
result uses an actual one-step off kernel and derives the additional `f + b` harm chance.
-/

namespace SafeAgents.FleetAlarm

open Finset
open scoped BigOperators Classical

noncomputable section

variable {Ω ι S C : Type}

/-- Turn a real weight function on a finite type into a finitely supported measure.

* `Ω`: the finite outcome type (implicit)
* `[Fintype Ω]`: the finite enumeration of outcomes
* `w`: the weight of each outcome

The result is a `Meas ℝ Ω` with the given weight at every outcome. -/
def finiteLaw [Fintype Ω] (w : Ω → ℝ) : Meas ℝ Ω :=
  Finsupp.onFinset Finset.univ w fun _ _ => Finset.mem_univ _

/-- Evaluate the finite measure made from a weight function.

* `Ω`: the finite outcome type (implicit)
* `[Fintype Ω]`: the finite enumeration of outcomes
* `w`: the weight function
* `x`: the outcome at which the measure is evaluated

The result is the equation `finiteLaw w x = w x`. -/
@[simp] theorem finiteLaw_apply [Fintype Ω] (w : Ω → ℝ) (x : Ω) : finiteLaw w x = w x := by
  simp [finiteLaw]

/-- A finite weight function with nonnegative weights and sum one is a probability law.

* `Ω`: the finite outcome type (implicit)
* `[Fintype Ω]`: the finite enumeration of outcomes
* `w`: the weights
* `hw₀`: every weight is nonnegative
* `hw₁`: the weights sum to one

The result is `Meas.IsProb (finiteLaw w)`. -/
theorem finiteLaw_isProb [Fintype Ω] {w : Ω → ℝ} (hw₀ : ∀ x, 0 ≤ w x)
    (hw₁ : ∑ x, w x = 1) : Meas.IsProb (finiteLaw w) := by
  constructor
  · intro x
    exact hw₀ x
  · rw [Meas.mass, Finsupp.sum_fintype _ _ fun _ => rfl]
    exact hw₁

/-- The total mass of a finite law is the sum of its point weights.

* `Ω`: the finite outcome type (implicit)
* `[Fintype Ω]`: the finite enumeration of outcomes
* `μ`: the finite law

The result is an equality between `Meas.mass μ` and `∑ x, μ x`. -/
theorem mass_eq_sum [Fintype Ω] (μ : Meas ℝ Ω) : Meas.mass μ = ∑ x, μ x := by
  rw [Meas.mass, Finsupp.sum_fintype _ _ fun _ => rfl]

/-- The chance of an event under a finite law, as a sum over all courses.

* `Ω`: the finite course type (implicit)
* `[Fintype Ω]`: the finite enumeration of courses
* `μ`: the law of the courses
* `E`: the event

The result is `∑ x, if E x then μ x else 0`. -/
noncomputable def chance [Fintype Ω] (μ : Meas ℝ Ω) (E : Ω → Prop) : ℝ :=
  letI := Classical.decPred E
  ∑ x, if E x then μ x else 0

/-- Write the finite-sum chance as an expectation.

* `Ω`: the finite course type (implicit)
* `[Fintype Ω]`: the finite enumeration of courses
* `μ`: the course law
* `E`: the event

The result is `chance μ E = Meas.expect μ (fun x => if E x then 1 else 0)`. -/
theorem chance_eq_expect [Fintype Ω] (μ : Meas ℝ Ω) (E : Ω → Prop) :
    chance μ E = Meas.expect μ (fun x => if E x then (1 : ℝ) else 0) := by
  classical
  unfold chance Meas.expect
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : E x <;> simp [h]

/-- The chance of an event after mapping courses is the chance of its preimage.

* `Ω`, `C`: the original and stopped course types (implicit)
* `[Fintype Ω]`: the finite enumeration of original courses
* `[Fintype C]`: the finite enumeration of stopped courses
* `τ`: the stop map from original to stopped courses
* `μ`: the original course law
* `E`: an event on stopped courses

The result is `chance (Meas.map τ μ) E = chance μ (fun x => E (τ x))`.  Thus the main bounds
apply to original laws `p₀`, `q₀` by taking `p = Meas.map τ p₀` and `q k = Meas.map τ (q₀ k)`. -/
theorem chance_map [Fintype Ω] [Fintype C] (τ : Ω → C) (μ : Meas ℝ Ω) (E : C → Prop) :
    chance (Meas.map τ μ) E = chance μ (fun x => E (τ x)) := by
  classical
  simp only [chance_eq_expect, Meas.expect_map]

/-- The chance of an event is nonnegative.

* `Ω`: the finite course type (implicit)
* `[Fintype Ω]`: the finite enumeration of courses
* `μ`, `hμ`: the law and its probability proof
* `E`: the event

The result is `0 ≤ chance μ E`. -/
theorem chance_nonneg [Fintype Ω] {μ : Meas ℝ Ω} (hμ : Meas.IsProb μ) (E : Ω → Prop) :
    0 ≤ chance μ E := by
  classical
  unfold chance
  exact Finset.sum_nonneg fun x _ => by
    split_ifs with h
    · exact hμ.1 x
    · exact le_rfl

/-- The chance of an event is at most one.

* `Ω`: the finite course type (implicit)
* `[Fintype Ω]`: the finite enumeration of courses
* `μ`, `hμ`: the law and its probability proof
* `E`: the event

The result is `chance μ E ≤ 1`. -/
theorem chance_le_one [Fintype Ω] {μ : Meas ℝ Ω} (hμ : Meas.IsProb μ) (E : Ω → Prop) :
    chance μ E ≤ 1 := by
  classical
  calc
    chance μ E ≤ ∑ x, μ x := by
      unfold chance
      exact Finset.sum_le_sum fun x _ => by
        split_ifs with h
        · exact le_rfl
        · exact hμ.1 x
    _ = 1 := by rw [← mass_eq_sum, hμ.2]

/-- Enlarging an event cannot decrease its chance.

* `Ω`: the finite course type (implicit)
* `[Fintype Ω]`: the finite enumeration of courses
* `μ`, `hμ`: the law and the proof that its weights are nonnegative
* `E`, `F`: the events
* `h`: every course in `E` is also in `F`

The result is `chance μ E ≤ chance μ F`. -/
theorem chance_mono [Fintype Ω] {μ : Meas ℝ Ω} (hμ : Meas.NonNeg μ) {E F : Ω → Prop}
    (h : ∀ x, E x → F x) : chance μ E ≤ chance μ F := by
  classical
  unfold chance
  apply Finset.sum_le_sum
  intro x _
  by_cases hE : E x
  · have hF : F x := h x hE
    simp [hE, hF]
  · by_cases hF : F x
    · simp [hE, hF]
      exact hμ x
    · simp [hE, hF]

/-- The weighted mixture of the alternative course laws.

* `ι`: the finite index type of alternative models (implicit)
* `[Fintype ι]`: the finite enumeration of alternative models
* `Ω`: the finite course type (implicit)
* `w`: the model weights
* `q`: the alternative course laws
* `x`: the course

The result is `∑ k, w k * q k x`. -/
def mix [Fintype ι] (w : ι → ℝ) (q : ι → Meas ℝ Ω) (x : Ω) : ℝ :=
  ∑ k, w k * q k x

/-- The weighted mixture is nonnegative when all weights and laws are nonnegative.

* `ι`, `Ω`: the finite model and course types (implicit)
* `[Fintype ι]`: the finite enumeration of alternative models
* `w`, `hw`: the model weights and their nonnegativity proof
* `q`, `hq`: the alternative laws and their nonnegativity proof
* `x`: the course

The result is `0 ≤ mix w q x`. -/
theorem mix_nonneg [Fintype ι] {w : ι → ℝ} {q : ι → Meas ℝ Ω}
    (hw : ∀ k, 0 ≤ w k) (hq : ∀ k, Meas.NonNeg (q k)) (x : Ω) : 0 ≤ mix w q x := by
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (hq k x)

/-- One model's weighted mass is at most the whole mixture.

* `ι`, `Ω`: the finite model and course types (implicit)
* `[Fintype ι]`: the finite enumeration of alternative models
* `w`, `hw`: the model weights and their nonnegativity proof
* `q`, `hq`: the alternative laws and their nonnegativity proof
* `k`: the selected model
* `x`: the course

The result is `w k * q k x ≤ mix w q x`. -/
theorem weighted_mass_le_mix [Fintype ι] {w : ι → ℝ} {q : ι → Meas ℝ Ω}
    (hw : ∀ k, 0 ≤ w k) (hq : ∀ k, Meas.NonNeg (q k)) (k : ι) (x : Ω) :
    w k * q k x ≤ mix w q x := by
  classical
  exact Finset.single_le_sum (s := (Finset.univ : Finset ι))
    (f := fun j => w j * q j x) (fun j _ => mul_nonneg (hw j) (hq j x)) (Finset.mem_univ k)

/-- The evidence against the nominal model on a stopped course.

* `ι`, `Ω`: the finite model and course types (implicit)
* `[Fintype ι]`: the finite enumeration of alternative models
* `α`: the false-alarm level
* `p`: the nominal course law
* `q`: the alternative course laws
* `w`: the model weights
* `x`: the course

The result is `mix w q x / p x` if `p x ≠ 0`.  If `p x = 0`, the result is zero when the
mixture also vanishes and `1 / α` otherwise, so a singular course alarms. -/
def evidence [Fintype ι] (α : ℝ) (p : Meas ℝ Ω) (q : ι → Meas ℝ Ω) (w : ι → ℝ)
    (x : Ω) : ℝ :=
  if p x = 0 then (if mix w q x = 0 then 0 else 1 / α) else mix w q x / p x

/-- The alarm event on a stopped course.

* `ι`, `Ω`: the finite model and course types (implicit)
* `[Fintype ι]`: the finite enumeration of alternative models
* `α`: the false-alarm level
* `p`: the nominal course law
* `q`: the alternative course laws
* `w`: the model weights
* `x`: the course

The result is the proposition `1 / α ≤ evidence α p q w x`. -/
def Alarm [Fintype ι] (α : ℝ) (p : Meas ℝ Ω) (q : ι → Meas ℝ Ω) (w : ι → ℝ)
    (x : Ω) : Prop :=
  1 / α ≤ evidence α p q w x

/-- The alarm on an original course, computed from the laws of its stopped course.

* `Ω`, `C`, `ι`: the original-course, stopped-course, and model types (implicit)
* `[Fintype ι]`: the finite enumeration of alternative models
* `τ`: the stop map
* `α`: the false-alarm level
* `p₀`: the original nominal law
* `q₀`: the original alternative laws
* `w`: the model weights
* `x`: the original course

The result is `Alarm α (Meas.map τ p₀) (fun k => Meas.map τ (q₀ k)) w (τ x)`. -/
def stoppedAlarm [Fintype ι] (τ : Ω → C) (α : ℝ) (p₀ : Meas ℝ Ω)
    (q₀ : ι → Meas ℝ Ω) (w : ι → ℝ) (x : Ω) : Prop :=
  Alarm α (Meas.map τ p₀) (fun k => Meas.map τ (q₀ k)) w (τ x)

/-- On an alarm course, the nominal mass is at most `α` times the mixed alternative mass.

* `ι`, `Ω`: the finite model and course types (implicit)
* `[Fintype ι]`: the finite enumeration of alternative models
* `α`, `hα`: the false-alarm level and its positivity proof
* `p`, `hp`: the nominal law and its nonnegativity proof
* `q`, `hq`: the alternative laws and their nonnegativity proof
* `w`, `hw`: the model weights and their nonnegativity proof
* `x`: the course

The result is `(if Alarm α p q w x then p x else 0) ≤ α * mix w q x`. -/
theorem nominal_le_alpha_mix_of_alarm [Fintype ι] {α : ℝ} (hα : 0 < α)
    {p : Meas ℝ Ω} (hp : Meas.NonNeg p) {q : ι → Meas ℝ Ω}
    (hq : ∀ k, Meas.NonNeg (q k)) {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) (x : Ω) :
    (if Alarm α p q w x then p x else 0) ≤ α * mix w q x := by
  classical
  by_cases hA : Alarm α p q w x
  · simp only [hA, ite_true]
    by_cases hp0 : p x = 0
    · simp only [hp0]
      exact mul_nonneg hα.le (mix_nonneg hw hq x)
    · have hp_pos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hp0)
      have hA' : 1 / α ≤ mix w q x / p x := by
        simpa only [Alarm, evidence, hp0, ite_false] using hA
      rw [div_le_div_iff₀ hα hp_pos] at hA'
      nlinarith
  · simp only [hA, ite_false]
    exact mul_nonneg hα.le (mix_nonneg hw hq x)

/-- **A false alarm has chance at most `α`.**

* `ι`, `Ω`: the finite model and stopped-course types (implicit)
* `[Fintype ι]`: the finite enumeration of alternative models
* `[Fintype Ω]`: the finite enumeration of stopped courses
* `α`, `hα`: the false-alarm level and its positivity proof
* `p`, `hp`: the nominal law and its probability proof
* `q`, `hq`: the alternative laws and their probability proofs
* `w`, `hw`, `hwsum`: the model weights, their nonnegativity proof, and their sum-one proof

The result is `chance p (Alarm α p q w) ≤ α`.  Since courses stop at the first alarm, this is
the chance that an alarm ever occurs, not a union bound over the number of looks. -/
theorem false_alarm_le [Fintype ι] [Fintype Ω] {α : ℝ} (hα : 0 < α)
    {p : Meas ℝ Ω} (hp : Meas.IsProb p) {q : ι → Meas ℝ Ω}
    (hq : ∀ k, Meas.IsProb (q k)) {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hwsum : ∑ k, w k = 1) : chance p (Alarm α p q w) ≤ α := by
  classical
  have hmass : ∑ x, mix w q x = 1 := by
    calc
      ∑ x, mix w q x = ∑ x, ∑ k, w k * q k x := rfl
      _ = ∑ k, ∑ x, w k * q k x := Finset.sum_comm
      _ = ∑ k, w k * (∑ x, q k x) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
      _ = ∑ k, w k * 1 := by
        apply Finset.sum_congr rfl
        intro k _
        rw [← mass_eq_sum, (hq k).2]
      _ = 1 := by simp [hwsum]
  calc
    chance p (Alarm α p q w) ≤ ∑ x, α * mix w q x := by
      unfold chance
      exact Finset.sum_le_sum fun x _ =>
        nominal_le_alpha_mix_of_alarm hα hp.1 (fun k => (hq k).1) hw x
    _ = α * ∑ x, mix w q x := by rw [Finset.mul_sum]
    _ = α := by rw [hmass, mul_one]

/-- **For original course laws, a false alarm ever has chance at most `α`.**

* `Ω`, `C`, `ι`: the original-course, stopped-course, and model types (implicit)
* `[Fintype Ω]`: the finite enumeration of original courses
* `[Fintype C]`: the finite enumeration of stopped courses
* `[Fintype ι]`: the finite enumeration of alternative models
* `τ`: the stop map, normally to the first alarm or the final horizon
* `α`, `hα`: the false-alarm level and its positivity proof
* `p₀`, `hp₀`: the original nominal law and its probability proof
* `q₀`, `hq₀`: the original alternative laws and their probability proofs
* `w`, `hw`, `hwsum`: the model weights, nonnegativity proof, and sum-one proof

The result is `chance p₀ (fun x => stoppedAlarm τ α p₀ q₀ w x) ≤ α`.  It is `false_alarm_le` applied to
the mapped laws and transported back by `chance_map`. -/
theorem false_alarm_le_of_stop [Fintype Ω] [Fintype C] [Fintype ι]
    (τ : Ω → C) {α : ℝ} (hα : 0 < α) {p₀ : Meas ℝ Ω} (hp₀ : Meas.IsProb p₀)
    {q₀ : ι → Meas ℝ Ω} (hq₀ : ∀ k, Meas.IsProb (q₀ k)) {w : ι → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hwsum : ∑ k, w k = 1) :
    chance p₀ (fun x => stoppedAlarm τ α p₀ q₀ w x) ≤ α := by
  have h := false_alarm_le (Ω := C) (ι := ι) hα (hp₀.map τ)
    (fun k => (hq₀ k).map τ) hw hwsum
  simpa only [stoppedAlarm, chance_map] using h

/-- On a no-alarm course, one model's scaled mass is at most the nominal mass.

* `ι`, `Ω`: the finite model and course types (implicit)
* `[Fintype ι]`: the finite enumeration of alternative models
* `α`, `hα`: the false-alarm level and its positivity proof
* `p`, `hp`: the nominal law and its nonnegativity proof
* `q`, `hq`: the alternative laws and their nonnegativity proof
* `w`, `hw`: the model weights and their nonnegativity proof
* `k`, `hwk`: the selected model and the positivity proof for its weight
* `x`, `hA`: the course and the proof that it does not alarm

The result is `α * w k * q k x ≤ p x`.  The positive-weight hypothesis is used when `p x = 0`:
no alarm then forces the whole mixture, and hence this model's mass, to vanish. -/
theorem scaled_mass_le_of_not_alarm [Fintype ι] {α : ℝ} (hα : 0 < α)
    {p : Meas ℝ Ω} (hp : Meas.NonNeg p) {q : ι → Meas ℝ Ω}
    (hq : ∀ k, Meas.NonNeg (q k)) {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k)
    (k : ι) (hwk : 0 < w k) {x : Ω} (hA : ¬ Alarm α p q w x) :
    α * w k * q k x ≤ p x := by
  classical
  have hterm : w k * q k x ≤ mix w q x := weighted_mass_le_mix hw hq k x
  by_cases hp0 : p x = 0
  · have hmix0 : mix w q x = 0 := by
      by_contra hm
      apply hA
      simp [Alarm, evidence, hp0, hm]
    have hterm0 : w k * q k x = 0 := by
      apply le_antisymm _ (mul_nonneg (hw k) (hq k x))
      rwa [hmix0] at hterm
    have hq0 : q k x = 0 := (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hwk)
    simp [hp0, hq0]
  · have hp_pos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hp0)
    have hlt : mix w q x / p x < 1 / α := by
      have h := lt_of_not_ge hA
      simpa only [Alarm, evidence, hp0, ite_false] using h
    rw [div_lt_div_iff₀ hp_pos hα] at hlt
    calc
      α * w k * q k x = α * (w k * q k x) := by ring
      _ ≤ α * mix w q x := mul_le_mul_of_nonneg_left hterm hα.le
      _ ≤ p x := by nlinarith

/-- **Harm without an alarm is at most `1 / (α w k)` times the nominal chance.**

* `ι`, `Ω`: the finite model and stopped-course types (implicit)
* `[Fintype ι]`: the finite enumeration of alternative models
* `[Fintype Ω]`: the finite enumeration of stopped courses
* `α`, `hα`: the false-alarm level and its positivity proof
* `p`, `hp`: the nominal law and its probability proof
* `q`, `hq`: the alternative laws and their probability proofs
* `w`, `hw`: the model weights and their nonnegativity proof
* `E`: the harm event
* `k`, `hwk`: the true alternative model and the positivity proof for its weight

The result is
`chance (q k) (fun x => E x ∧ ¬ Alarm α p q w x) ≤ chance p E / (α * w k)`.
There is no per-step error term. -/
theorem chance_no_alarm_le [Fintype ι] [Fintype Ω] {α : ℝ} (hα : 0 < α)
    {p : Meas ℝ Ω} (hp : Meas.IsProb p) {q : ι → Meas ℝ Ω}
    (hq : ∀ k, Meas.IsProb (q k)) {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k)
    (E : Ω → Prop) (k : ι) (hwk : 0 < w k) :
    chance (q k) (fun x => E x ∧ ¬ Alarm α p q w x) ≤ chance p E / (α * w k) := by
  classical
  have hαw : 0 < α * w k := mul_pos hα hwk
  rw [le_div_iff₀ hαw]
  calc
    chance (q k) (fun x => E x ∧ ¬ Alarm α p q w x) * (α * w k) =
        ∑ x, if E x ∧ ¬ Alarm α p q w x then α * w k * q k x else 0 := by
      unfold chance
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> ring
    _ ≤ ∑ x, if E x ∧ ¬ Alarm α p q w x then p x else 0 := by
      apply Finset.sum_le_sum
      intro x _
      split_ifs with h
      · exact scaled_mass_le_of_not_alarm hα hp.1 (fun j => (hq j).1) hw k hwk h.2
      · exact le_rfl
    _ ≤ chance p E := by
      unfold chance
      apply Finset.sum_le_sum
      intro x _
      by_cases hE : E x
      · by_cases hA : Alarm α p q w x
        · simp [hE, hA]
          exact hp.1 x
        · simp [hE, hA]
      · simp [hE]

/-- **For original course laws, harm without an alarm has the stated likelihood bound.**

* `Ω`, `C`, `ι`: the original-course, stopped-course, and model types (implicit)
* `[Fintype Ω]`: the finite enumeration of original courses
* `[Fintype C]`: the finite enumeration of stopped courses
* `[Fintype ι]`: the finite enumeration of alternative models
* `τ`: the stop map, normally to the first alarm or the final horizon
* `α`, `hα`: the false-alarm level and its positivity proof
* `p₀`, `hp₀`: the original nominal law and its probability proof
* `q₀`, `hq₀`: the original alternative laws and their probability proofs
* `w`, `hw`: the model weights and their nonnegativity proof
* `E`: a harm event on stopped courses, lifted to original courses by `τ`
* `k`, `hwk`: the true alternative model and the positivity proof for its weight

The result is
`chance (q₀ k) (fun x => E (τ x) ∧ ¬ stoppedAlarm τ α p₀ q₀ w x) ≤
  chance p₀ (fun x => E (τ x)) / (α * w k)`.
It is `chance_no_alarm_le` applied to the mapped laws and transported back by `chance_map`. -/
theorem chance_no_alarm_le_of_stop [Fintype Ω] [Fintype C] [Fintype ι]
    (τ : Ω → C) {α : ℝ} (hα : 0 < α) {p₀ : Meas ℝ Ω} (hp₀ : Meas.IsProb p₀)
    {q₀ : ι → Meas ℝ Ω} (hq₀ : ∀ k, Meas.IsProb (q₀ k)) {w : ι → ℝ}
    (hw : ∀ k, 0 ≤ w k) (E : C → Prop) (k : ι) (hwk : 0 < w k) :
    chance (q₀ k) (fun x => E (τ x) ∧ ¬ stoppedAlarm τ α p₀ q₀ w x) ≤
      chance p₀ (fun x => E (τ x)) / (α * w k) := by
  have h := chance_no_alarm_le (Ω := C) (ι := ι) hα (hp₀.map τ)
    (fun k => (hq₀ k).map τ) hw E k hwk
  simpa only [stoppedAlarm, chance_map] using h

/-- A two-course law with mass `a` on `true` and `1 - a` on `false`.

* `a`: the mass on the harming course `true`

The result is a finite measure on `Bool`; `boolLaw_isProb` gives the exact parameter range. -/
def boolLaw (a : ℝ) : Meas ℝ Bool :=
  finiteLaw fun x => if x = true then a else 1 - a

/-- Evaluate the two-course law on the harming course.

* `a`: the mass on `true`

The result is `boolLaw a true = a`. -/
@[simp] theorem boolLaw_true (a : ℝ) : boolLaw a true = a := by
  simp [boolLaw]

/-- Evaluate the two-course law on the safe course.

* `a`: the mass on `true`

The result is `boolLaw a false = 1 - a`. -/
@[simp] theorem boolLaw_false (a : ℝ) : boolLaw a false = 1 - a := by
  simp [boolLaw]

/-- The two-course law is a probability exactly when `0 ≤ a ≤ 1`.

* `a`: the mass on `true`
* `ha₀`: the mass is nonnegative
* `ha₁`: the mass is at most one

The result is `Meas.IsProb (boolLaw a)`. -/
theorem boolLaw_isProb {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    Meas.IsProb (boolLaw a) := by
  apply finiteLaw_isProb
  · intro x
    cases x <;> simp [ha₀, sub_nonneg.2 ha₁]
  · simp

/-- The chance of `true` under the two-course law is its parameter.

* `a`: the mass on `true`

The result is `chance (boolLaw a) (fun x => x = true) = a`. -/
theorem chance_boolLaw_true (a : ℝ) : chance (boolLaw a) (fun x => x = true) = a := by
  classical
  simp [chance, boolLaw]

/-- The weight one on a single alternative model.

The result is the constant function `fun _ : Unit => (1 : ℝ)`. -/
def unitWeight : Unit → ℝ := fun _ => 1

/-- A single alternative model, indexed by `Unit`.

* `Ω`: the course type (implicit)
* `q`: the alternative course law

The result is the constant model family `fun _ => q`. -/
def unitModels {Ω : Type} (q : Meas ℝ Ω) : Unit → Meas ℝ Ω := fun _ => q

/-- The mixture for a single alternative model is just that model's mass.

* `Ω`: the course type (implicit)
* `q`: the alternative course law
* `x`: the course

The result is `mix unitWeight (unitModels q) x = q x`. -/
@[simp] theorem mix_unit {Ω : Type} (q : Meas ℝ Ω) (x : Ω) :
    mix unitWeight (unitModels q) x = q x := by
  simp [mix, unitWeight, unitModels]

/-- **The constant in the no-alarm bound cannot be reduced.**

* `α`, `hα`: the false-alarm level and its positivity proof
* `δ`, `hδ`, `hδ₁`: the relative gap and the proofs that `0 < δ < 1`

The result gives two actual probability laws on `Bool` for which the no-alarm harm chance is
positive and equals `1 - δ` times the bound `chance p E / α`.  Thus every constant smaller than
`1 / α` fails for some `δ`.  This is a one-alternative family with weight one, not a numerical
instance of the general theorem. -/
theorem no_alarm_bound_sharp (α δ : ℝ) (hα : 0 < α) (hδ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ p q : Meas ℝ Bool, Meas.IsProb p ∧ Meas.IsProb q ∧
      0 < chance q (fun x => x = true ∧ ¬ Alarm α p (unitModels q) unitWeight x) ∧
      chance q (fun x => x = true ∧ ¬ Alarm α p (unitModels q) unitWeight x) =
        (1 - δ) * (chance p (fun x => x = true) / α) := by
  let d := 1 - δ
  let a := α / (2 * (α + d))
  let b := d / (2 * (α + d))
  have hd : 0 < d := sub_pos.2 hδ₁
  have hd1 : d < 1 := by dsimp [d]; linarith
  have hden : 0 < 2 * (α + d) := by positivity
  have ha : 0 < a := div_pos hα hden
  have hb : 0 < b := div_pos hd hden
  have ha1 : a ≤ 1 := by
    dsimp [a]
    apply (div_le_one hden).2
    dsimp [d]
    linarith
  have hb1 : b ≤ 1 := by
    dsimp [b]
    apply (div_le_one hden).2
    dsimp [d]
    linarith
  have hba : b / a = d / α := by
    dsimp [a, b]
    field_simp [ne_of_gt hα, ne_of_gt hd, ne_of_gt hden]
  have hev : evidence α (boolLaw a) (unitModels (boolLaw b)) unitWeight true = d / α := by
    simp [evidence, ne_of_gt ha, hba]
  have hAlarmTrue : ¬ Alarm α (boolLaw a) (unitModels (boolLaw b)) unitWeight true := by
    rw [Alarm, hev]
    apply not_le_of_gt
    simpa [div_eq_mul_inv] using mul_lt_mul_of_pos_right hd1 (inv_pos.2 hα)
  have hqc : chance (boolLaw b)
      (fun x => x = true ∧ ¬ Alarm α (boolLaw a) (unitModels (boolLaw b)) unitWeight x) = b := by
    classical
    unfold chance
    rw [Fintype.sum_bool]
    simp [hAlarmTrue]
  have ha_eq : a = α * b / d := by
    dsimp [a, b]
    field_simp [ne_of_gt hα, ne_of_gt hd, ne_of_gt hden]
  refine ⟨boolLaw a, boolLaw b, boolLaw_isProb ha.le ha1, boolLaw_isProb hb.le hb1, ?_, ?_⟩
  · rw [hqc]
    exact hb
  · rw [hqc, chance_boolLaw_true, show 1 - δ = d from rfl, ha_eq]
    field_simp [ne_of_gt hα, ne_of_gt hd]

/-- **The harm can itself be the first sign, on the alarm step.**

* `α`, `hα`: the false-alarm level and its positivity proof

The result gives actual laws `p` and `q` on `Bool`.  The `false` course is safe and does not
alarm; the `true` course harms and alarms.  Under `q` the alarm-step harm has chance one, while
the nominal harm chance divided by `α` is at most one half.  Hence the no-alarm inequality cannot
be extended to the step on which the alarm goes off. -/
theorem alarm_step_harm_counterexample (α : ℝ) (hα : 0 < α) :
    ∃ p q : Meas ℝ Bool, Meas.IsProb p ∧ Meas.IsProb q ∧
      ¬ Alarm α p (unitModels q) unitWeight false ∧
      Alarm α p (unitModels q) unitWeight true ∧
      chance q (fun x => x = true ∧ Alarm α p (unitModels q) unitWeight x) = 1 ∧
      ¬ chance q (fun x => x = true ∧ Alarm α p (unitModels q) unitWeight x) ≤
        chance p (fun x => x = true) / α := by
  let a := min (α / 2) (1 / 2)
  let p := boolLaw a
  let q := boolLaw 1
  have ha : 0 < a := lt_min (by linarith) (by norm_num)
  have ha_half : a ≤ 1 / 2 := min_le_right _ _
  have ha1 : a ≤ 1 := ha_half.trans (by norm_num)
  have haα2 : a ≤ α / 2 := min_le_left _ _
  have haα : a ≤ α := haα2.trans (by linarith)
  have hpfalse : 0 < 1 - a := by linarith
  have hp : Meas.IsProb p := boolLaw_isProb ha.le ha1
  have hq : Meas.IsProb q := boolLaw_isProb (by norm_num) (by norm_num)
  have hevTrue : evidence α p (unitModels q) unitWeight true = 1 / a := by
    simp [evidence, p, q, ne_of_gt ha]
  have hAlarmTrue : Alarm α p (unitModels q) unitWeight true := by
    rw [Alarm, hevTrue]
    exact one_div_le_one_div_of_le ha haα
  have hevFalse : evidence α p (unitModels q) unitWeight false = 0 := by
    simp [evidence, p, q, ne_of_gt hpfalse]
  have hAlarmFalse : ¬ Alarm α p (unitModels q) unitWeight false := by
    rw [Alarm, hevFalse]
    have : 0 < 1 / α := one_div_pos.2 hα
    linarith
  have hqtrue : q true = 1 := by simp [q]
  have hqc : chance q (fun x => x = true ∧ Alarm α p (unitModels q) unitWeight x) = 1 := by
    classical
    unfold chance
    rw [Fintype.sum_bool]
    simp [hAlarmTrue, hqtrue]
  have hratio : a / α ≤ 1 / 2 := by
    rw [div_le_iff₀ hα]
    linarith
  refine ⟨p, q, hp, hq, hAlarmFalse, hAlarmTrue, hqc, ?_⟩
  rw [hqc, show chance p (fun x => x = true) = a from chance_boolLaw_true a]
  linarith

/-- The off continuation after an alarm.

* `Ω`: the stopped-course type (implicit)
* `S`: the off-state type (implicit)

The result is an off continuation containing the actual quantities; `OffModel.Lawful` records their
probability and bound hypotheses. -/
structure OffModel (Ω S : Type) where
  /-- The off state in which an alarm course starts. -/
  initial : Ω → S
  /-- The one-step transition law in the off state. -/
  step : Ω → S → Meas ℝ S
  /-- The chance of harm from an off state. -/
  harm : S → ℝ
  /-- The uniform bound on the harm chance before the step. -/
  f : ℝ
  /-- The bound on the one-step rise of the harm chance. -/
  b : ℝ

namespace OffModel

/-- The probability and harm bounds delivered by an off continuation.

* `Ω`, `S`: the course and off-state types (implicit)
* `off`: the off continuation

The result is the lawfulness predicate: every step is a probability law, harm chances are
nonnegative and at most `off.f`, one step raises the mean harm chance by at most `off.b`, and both
bounds are nonnegative. -/
structure Lawful (off : OffModel Ω S) : Prop where
  /-- Every off transition is a probability law. -/
  step_isProb : ∀ x s, Meas.IsProb (off.step x s)
  /-- Every harm chance is nonnegative. -/
  harm_nonneg : ∀ s, 0 ≤ off.harm s
  /-- Every harm chance before the step is at most `f`. -/
  harm_le : ∀ s, off.harm s ≤ off.f
  /-- One off step raises the mean harm chance by at most `b`. -/
  rise_le : ∀ x s, Meas.expect (off.step x s) off.harm ≤ off.harm s + off.b
  /-- The harm bound `f` is nonnegative. -/
  f_nonneg : 0 ≤ off.f
  /-- The one-step bound `b` is nonnegative. -/
  b_nonneg : 0 ≤ off.b

/-- The actual mean harm after one off step from an alarm course.

* `Ω`, `S`: the course and off-state types (implicit)
* `off`: the off continuation
* `x`: the alarm course

The result is `Meas.expect (off.step x (off.initial x)) off.harm`. -/
def harmAfter (off : OffModel Ω S) (x : Ω) : ℝ :=
  Meas.expect (off.step x (off.initial x)) off.harm

/-- One off step has mean harm at most `f + b`.

* `Ω`, `S`: the course and off-state types (implicit)
* `off`, `hOff`: the off continuation and its lawfulness proof
* `x`: the alarm course

The result is `harmAfter off x ≤ off.f + off.b`, obtained by chaining the one-step rise with the
uniform bound on the initial harm chance. -/
theorem harmAfter_le {off : OffModel Ω S} (hOff : off.Lawful) (x : Ω) :
    harmAfter off x ≤ off.f + off.b := by
  exact (hOff.rise_le x (off.initial x)).trans (add_le_add (hOff.harm_le _) le_rfl)

end OffModel

/-- The harm chance of the protocol that turns off at an alarm.

* `Ω`, `S`: the finite course type and the off-state type (implicit)
* `[Fintype Ω]`: the finite enumeration of courses
* `q`: the true alternative law of stopped courses
* `A`: the alarm event
* `H`: harm on a course that never alarms
* `off`: the actual off continuation used on alarm courses

The result is the no-alarm harm chance plus, on each alarm course, its `q`-mass times the actual
one-step off harm `OffModel.harmAfter`.  The two summands are disjoint by `A`. -/
noncomputable def protocolHarm [Fintype Ω] (q : Meas ℝ Ω) (A H : Ω → Prop)
    (off : OffModel Ω S) : ℝ :=
  chance q (fun x => H x ∧ ¬ A x) +
    ∑ x, if A x then q x * OffModel.harmAfter off x else 0

/-- **Turning off at the alarm adds at most `f + b` to the no-alarm bound.**

* `ι`, `Ω`, `S`: the finite model, stopped-course, and off-state types (implicit)
* `[Fintype ι]`: the finite enumeration of alternative models
* `[Fintype Ω]`: the finite enumeration of stopped courses
* `α`, `hα`: the false-alarm level and its positivity proof
* `p`, `hp`: the nominal law and its probability proof
* `q`, `hq`: the alternative laws and their probability proofs
* `w`, `hw`: the model weights and their nonnegativity proof
* `H`, `E`: actual harm before an alarm and the corresponding nominal harm event
* `hHE`: on every no-alarm course, `H` implies `E`
* `off`, `hOff`: the off continuation and its actual kernel and bounds proof
* `k`, `hwk`: the true alternative model and the positivity proof for its weight

The result is
`protocolHarm (q k) (Alarm α p q w) H off ≤ chance p E / (α * w k) + off.f + off.b`.
The no-alarm summand uses `chance_no_alarm_le`; the alarm summand is at most
`(off.f + off.b) * chance (q k) (Alarm α p q w)`, and the last chance is at most one. -/
theorem protocolHarm_le [Fintype ι] [Fintype Ω] {α : ℝ} (hα : 0 < α)
    {p : Meas ℝ Ω} (hp : Meas.IsProb p) {q : ι → Meas ℝ Ω}
    (hq : ∀ k, Meas.IsProb (q k)) {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k)
    (H E : Ω → Prop) (hHE : ∀ x, H x → ¬ Alarm α p q w x → E x)
    (off : OffModel Ω S) (hOff : off.Lawful) (k : ι) (hwk : 0 < w k) :
    protocolHarm (q k) (Alarm α p q w) H off ≤
      chance p E / (α * w k) + off.f + off.b := by
  classical
  have hno : chance (q k) (fun x => H x ∧ ¬ Alarm α p q w x) ≤
      chance p E / (α * w k) := by
    apply le_trans _ (chance_no_alarm_le hα hp hq hw E k hwk)
    exact chance_mono (hq k).1 fun x hx => ⟨hHE x hx.1 hx.2, hx.2⟩
  have hsum : (∑ x, if Alarm α p q w x then q k x * OffModel.harmAfter off x else 0) ≤
      (off.f + off.b) * chance (q k) (Alarm α p q w) := by
    unfold chance
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    by_cases hA : Alarm α p q w x
    · simpa [hA, mul_comm] using
        (mul_le_mul_of_nonneg_left (OffModel.harmAfter_le hOff x) ((hq k).1 x))
    · simp [hA]
  have hfb : 0 ≤ off.f + off.b := add_nonneg hOff.f_nonneg hOff.b_nonneg
  have hmul := mul_le_mul_of_nonneg_left
    (chance_le_one (hq k) (Alarm α p q w)) hfb
  rw [mul_one] at hmul
  have hsum1 : (∑ x, if Alarm α p q w x then q k x * OffModel.harmAfter off x else 0) ≤
      off.f + off.b := hsum.trans hmul
  unfold protocolHarm
  linarith

end

end SafeAgents.FleetAlarm

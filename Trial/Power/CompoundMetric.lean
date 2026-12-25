import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Trial.Power.CompoundAct
import Trial.Power.CompoundLevels
import Trial.Power.CompoundSound

/-!
# Trial: the candidate metric on a hierarchy, in bits

The levels I, P and L, the value `Q_r` and the robot's soft rule of the public note "A candidate
power metric for a hierarchy of models" (21 December 2026), for a hierarchy with real weights and
real durations. Nothing here is adopted (ruling 109).

* **The parameters** (`MetricPar`): `ζ`, `ξ`, `η`, `β_r`, the yardstick `p₀`, the discount rates
  `ω_H`, `ω_r`. The weights `Ψ`, `Ψ_h` and the numbers `ω_h` are data of the hierarchy.
* **The levels**, each with the prefactor that fixes its scale:
  `V_h` (`metricV`), `I_h = (1/ζ) log₂ V_h` (`metricI`),
  `P = −(1/ξ) log₂ ∑_h ω_h 2^(−ξ I_h)` (`metricP`), `V_L` (`metricVL`),
  `L = −(1/η) log₂ V_L` (`metricL`).
* **The rule**, in two forms side by side (ruling 118; none is chosen). That of the note,
  `Q_r(s, a) = −(1/η) log₂ E[∑_s′ R(s′ | s, x′) V_L(s′) | a]` (`metricQ`, `metricPi`), reads
  only what comes after the choice, so it is computed backwards. How long an action takes is
  counted in the state after the choice; in a coarse model whose moves have durations that depend
  on the action, the running action must be a state of its own. `metricQMove`, `metricPiMove` count
  the move itself and take the value of the action in the recursion of `V_L`
  (`Hierarchy.lowCount_mix`); there `P(s)` depends on the rule at `s`, so the rule is an equation.
* **Without logarithms** (`metricP_eq`, `metricVL_eq`, `metricPi_eq`): for sound data `V_L` solves
  the linear system with the weights `(∑_h ω_h V_h^(−ξ/ζ))^(η/ξ)`, and `π_r ∝ W^(−β_r/η)`.
* **The checks of the note**: `I_h ≥ 0` (`metricI_nonneg`); the weight of a stay is the integral
  of the discount over it (`stayExp_eq_integral`); constant power `P = c` along the play and beyond
  the edge gives `L = c − (1/η) log₂ (1/ω_r)` (`metricL_const`).

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-- **The parameters of the candidate metric**, the normative ones of the note's list; the scale
factors `1/ζ`, `1/ξ`, `1/η` are part of the levels. The result is the type of such records. -/
structure MetricPar where
  /-- the exponent `ζ` of level I, above 1 in the note -/
  ζ : ℝ
  /-- the exponent `ξ` of level P, positive in the note -/
  ξ : ℝ
  /-- the exponent `η` of level L, positive in the note -/
  η : ℝ
  /-- how decided the robot's rule is, `β_r` -/
  β : ℝ
  /-- the yardstick `p₀`, the weight of volume 1 -/
  p₀ : ℝ
  /-- the humans' discount rate `ω_H` -/
  ωH : ℝ
  /-- the robot's discount rate `ω_r` -/
  ωr : ℝ

/-- **The discount of a duration**: `e^(−ω d)`.

* `ω`: the discount rate
* `d`: the duration

The result is a real. -/
noncomputable def discExp (ω d : ℝ) : ℝ := Real.exp (-(ω * d))

/-- **The weight of a stay**: `(1 − e^(−ω d))/ω`, the discounted length of a stay of duration `d`
(`stayExp_eq_integral`).

* `ω`: the discount rate
* `d`: the duration

The result is a real (0 for `ω = 0`, where the formula has no meaning). -/
noncomputable def stayExp (ω d : ℝ) : ℝ := (1 - discExp ω d) / ω

/-- the weight of a stay is the integral of the discount over the stay.

* `ω`: the discount rate (implicit)
* `hω`: `ω` is not 0
* `d`: the duration

The result is `stayExp ω d = ∫ t in 0..d, discExp ω t`. -/
theorem stayExp_eq_integral {ω : ℝ} (hω : ω ≠ 0) (d : ℝ) :
    stayExp ω d = ∫ t in (0 : ℝ)..d, discExp ω t := by
  have hder : ∀ t ∈ Set.uIcc (0 : ℝ) d,
      HasDerivAt (fun t => -(Real.exp (-(ω * t)) / ω)) (discExp ω t) t := fun t _ => by
    have h1 : HasDerivAt (fun t : ℝ => -(ω * t)) (-(ω * 1)) t := ((hasDerivAt_id t).const_mul ω).neg
    have h2 := (h1.exp.div_const ω).neg
    refine h2.congr_deriv ?_
    unfold discExp
    field_simp
  have hint : IntervalIntegrable (fun t => discExp ω t) MeasureTheory.volume 0 d := by
    apply Continuous.intervalIntegrable
    unfold discExp
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
  simp only [stayExp, discExp, mul_zero, neg_zero, Real.exp_zero]
  ring

namespace Hierarchy

variable {H A Ar ι : Type} {St : ι → Type} (Hy : Hierarchy ℝ ℝ H A Ar ι St) (m : MetricPar)

/-- **The count** `V_h` of the note on the situations: `Hierarchy.count` with the term
`w^(1−ζ) q^ζ`, the yardstick `p₀` and the discount `e^(−ω_H d)`.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy
* `m`: the parameters of the metric
* `Vbar`: the continuation counts `V̄_h` at the edge
* `h`: the human

The result is a function on the situations. -/
noncomputable def metricV (Vbar : H → Sit ι St → ℝ) (h : H) : Sit ι St → ℝ :=
  Hy.count (termReal m.ζ) m.p₀ (discExp m.ωH) Vbar h

/-- **Level I**: `I_h(s) = (1/ζ) log₂ V_h(s)`.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy
* `m`: the parameters of the metric
* `Vbar`: the continuation counts at the edge
* `h`: the human
* `s`: the situation

The result is the individual power in bits. -/
noncomputable def metricI (Vbar : H → Sit ι St → ℝ) (h : H) (s : Sit ι St) : ℝ :=
  levelI m.ζ (Hy.metricV m Vbar h s)

/-- **Level P**: `P(s) = −(1/ξ) log₂ ∑_h ω_h 2^(−ξ I_h(s))`, over all players of the hierarchy, with
the numbers `ω_h = Hy.humans h` of humans that they stand for.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy
* `m`: the parameters of the metric
* `[Fintype H]`: finitely many players
* `Vbar`: the continuation counts at the edge
* `s`: the situation

The result is the aggregate power in bits. -/
noncomputable def metricP [Fintype H] (Vbar : H → Sit ι St → ℝ) (s : Sit ι St) : ℝ :=
  levelP m.ξ Hy.humans fun h => Hy.metricI m Vbar h s

/-- the powerlessness of a moment, `2^(−η P(s))`.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy
* `m`: the parameters of the metric
* `[Fintype H]`: finitely many players
* `Vbar`: the continuation counts at the edge
* `s`: the situation

The result is a real, large when power is low. -/
noncomputable def metricLow [Fintype H] (Vbar : H → Sit ι St → ℝ) (s : Sit ι St) : ℝ :=
  (2 : ℝ) ^ (-(m.η * Hy.metricP m Vbar s))

/-- **The powerlessness count** `V_L` of the note: `Hierarchy.lowCount` with the powerlessness
`2^(−η P(s))`, the weight `(1 − e^(−ω_r d))/ω_r` of a stay and the discount `e^(−ω_r d)`.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy
* `m`: the parameters of the metric
* `[Fintype H]`: finitely many players
* `Vbar`: the continuation counts at the edge
* `VLbar`: the continuation powerlessness `V̄_L` at the edge

The result is a function on the situations. -/
noncomputable def metricVL [Fintype H] (Vbar : H → Sit ι St → ℝ) (VLbar : Sit ι St → ℝ) :
    Sit ι St → ℝ :=
  Hy.lowCount (Hy.metricLow m Vbar) (stayExp m.ωr) (discExp m.ωr) VLbar

/-- **Level L**: `L(s) = −(1/η) log₂ V_L(s)`, the case `ρ = 1` of the note's general form.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy
* `m`: the parameters of the metric
* `[Fintype H]`: finitely many players
* `Vbar`, `VLbar`: the continuation data at the edge
* `s`: the situation

The result is the power over time in bits. -/
noncomputable def metricL [Fintype H] (Vbar : H → Sit ι St → ℝ) (VLbar : Sit ι St → ℝ)
    (s : Sit ι St) : ℝ :=
  levelL m.η (Hy.metricVL m Vbar VLbar s)

/-- **The value of an action as the note writes it**:
`Q_r(s, a) = −(1/η) log₂ E[∑_s′ R(s′ | s, x′) V_L(s′) | a]`. It reads only the states after the
choice (ruling 118): neither the powerlessness nor the discount of the move from `s` enters (compare
`metricQMove`), so the time that an action takes has to pass in the state that it leads to.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy
* `m`: the parameters of the metric
* `[Fintype H]`: finitely many players
* `Vbar`, `VLbar`: the continuation data at the edge
* `s`: the situation
* `a`: the action of the robot

The result is the value in bits. -/
noncomputable def metricQ [Fintype H] (Vbar : H → Sit ι St → ℝ) (VLbar : Sit ι St → ℝ)
    (s : Sit ι St) (a : Ar) : ℝ :=
  levelL m.η (Hy.afterLow (Hy.metricVL m Vbar VLbar) a s)

/-- **The value of an action with its move**, the variant beside `metricQ`:
`−(1/η) log₂ E[2^(−η P(s)) (1 − e^(−ω_r D))/ω_r + e^(−ω_r D) ∑_s′ R(s′ | s, x′) V_L(s′) | a]`.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy
* `m`: the parameters of the metric
* `[Fintype H]`: finitely many players
* `Vbar`, `VLbar`: the continuation data at the edge
* `s`: the situation
* `a`: the action of the robot

The result is the value in bits. -/
noncomputable def metricQMove [Fintype H] (Vbar : H → Sit ι St → ℝ) (VLbar : Sit ι St → ℝ)
    (s : Sit ι St) (a : Ar) : ℝ :=
  levelL m.η (Hy.actLow (Hy.metricLow m Vbar) (stayExp m.ωr) (discExp m.ωr)
    (Hy.metricVL m Vbar VLbar) a s)

/-- the robot's menu at a situation: that of the finest model at its state.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy
* the last argument: the situation

The result is a finite set of actions (empty for the empty list, which is no situation). -/
def menuAt : Sit ι St → Finset Ar
  | [] => ∅
  | ix :: _ => (Hy.model ix.1).robotMenu ix.2

/-- **The robot's soft rule as the note writes it**: `π_r(a | s) ∝ 2^(β_r Q_r(s, a))` over the menu
of the finest model, with `Q_r = metricQ`.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy
* `m`: the parameters of the metric
* `[Fintype H]`: finitely many players
* `Vbar`, `VLbar`: the continuation data at the edge
* `s`: the situation
* `a`: the action of the robot

The result is the probability of `a`. -/
noncomputable def metricPi [Fintype H] (Vbar : H → Sit ι St → ℝ) (VLbar : Sit ι St → ℝ)
    (s : Sit ι St) (a : Ar) : ℝ :=
  softRule (Hy.menuAt s) m.β (Hy.metricQ m Vbar VLbar s) a

/-- **The soft rule with the duration of the move**, the variant beside `metricPi`:
`π_r(a | s) ∝ 2^(β_r Q(s, a))` with `Q = metricQMove`.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy
* `m`: the parameters of the metric
* `[Fintype H]`: finitely many players
* `Vbar`, `VLbar`: the continuation data at the edge
* `s`: the situation
* `a`: the action of the robot

The result is the probability of `a`. -/
noncomputable def metricPiMove [Fintype H] (Vbar : H → Sit ι St → ℝ) (VLbar : Sit ι St → ℝ)
    (s : Sit ι St) (a : Ar) : ℝ :=
  softRule (Hy.menuAt s) m.β (Hy.metricQMove m Vbar VLbar s) a

variable {Hy m}

/-- the count of the metric is at least 1, for sound data.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`, `m`: the hierarchy and the parameters (implicit)
* `hl`, `hs`: the rank laws and the sound data
* `hp`: the yardstick is not negative
* `Vbar`: the continuation counts (implicit)
* `hV`: the values of `Vbar` are at least 1
* `h`: the human
* `s`: the situation

The result is `1 ≤ Hy.metricV m Vbar h s`. -/
theorem one_le_metricV (hl : Hy.Lawful) (hs : Hy.Sound) (hp : 0 ≤ m.p₀) {Vbar : H → Sit ι St → ℝ}
    (hV : ∀ h s, 1 ≤ Vbar h s) (h : H) (s : Sit ι St) : 1 ≤ Hy.metricV m Vbar h s :=
  one_le_count hl hs (fun _ _ hw hq => mul_nonneg (Real.rpow_nonneg hw _) (Real.rpow_nonneg hq _))
    hp (fun _ => (Real.exp_pos _).le) hV h s

/-- **Level I is not negative**, for sound data and `ζ > 0`.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`, `m`: the hierarchy and the parameters (implicit)
* `hl`, `hs`: the rank laws and the sound data
* `hp`: the yardstick is not negative
* `hζ`: the exponent `ζ` is positive
* `Vbar`: the continuation counts (implicit)
* `hV`: the values of `Vbar` are at least 1
* `h`: the human
* `s`: the situation

The result is `0 ≤ Hy.metricI m Vbar h s`. -/
theorem metricI_nonneg (hl : Hy.Lawful) (hs : Hy.Sound) (hp : 0 ≤ m.p₀) (hζ : 0 < m.ζ)
    {Vbar : H → Sit ι St → ℝ} (hV : ∀ h s, 1 ≤ Vbar h s) (h : H) (s : Sit ι St) :
    0 ≤ Hy.metricI m Vbar h s :=
  mul_nonneg (one_div_pos.2 hζ).le
    (Real.logb_nonneg one_lt_two (one_le_metricV hl hs hp hV h s))

/-- the aggregate of the counts without a logarithm is positive, for sound data and at least one
player.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`, `m`: the hierarchy and the parameters (implicit)
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `hl`, `hs`: the rank laws and the sound data
* `hp`: the yardstick is not negative
* `Vbar`: the continuation counts (implicit)
* `hV`: the values of `Vbar` are at least 1
* `s`: the situation

The result is `0 < lowAgg m.ζ m.ξ Hy.humans fun h => Hy.metricV m Vbar h s`. -/
theorem lowAgg_metricV_pos [Fintype H] [Nonempty H] (hl : Hy.Lawful) (hs : Hy.Sound)
    (hp : 0 ≤ m.p₀) {Vbar : H → Sit ι St → ℝ} (hV : ∀ h s, 1 ≤ Vbar h s) (s : Sit ι St) :
    0 < lowAgg m.ζ m.ξ Hy.humans fun h => Hy.metricV m Vbar h s :=
  Finset.sum_pos (fun h _ => mul_pos (hs.humans_pos h)
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le (one_le_metricV hl hs hp hV h s)) _))
    Finset.univ_nonempty

/-- **Level P without the inner logarithms**: `P(s) = −(1/ξ) log₂ ∑_h ω_h V_h(s)^(−ξ/ζ)`.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`, `m`: the hierarchy and the parameters (implicit)
* `[Fintype H]`: finitely many players
* `hl`, `hs`: the rank laws and the sound data
* `hp`: the yardstick is not negative
* `Vbar`: the continuation counts (implicit)
* `hV`: the values of `Vbar` are at least 1
* `s`: the situation

The result is that equation. -/
theorem metricP_eq [Fintype H] (hl : Hy.Lawful) (hs : Hy.Sound) (hp : 0 ≤ m.p₀)
    {Vbar : H → Sit ι St → ℝ} (hV : ∀ h s, 1 ≤ Vbar h s) (s : Sit ι St) :
    Hy.metricP m Vbar s = -(1 / m.ξ) * Real.logb 2
      (lowAgg m.ζ m.ξ Hy.humans fun h => Hy.metricV m Vbar h s) :=
  levelP_levelI m.ζ m.ξ Hy.humans (fun h => Hy.metricV m Vbar h s) fun h =>
    zero_lt_one.trans_le (one_le_metricV hl hs hp hV h s)

/-- **`V_L` without logarithms**: the powerlessness count is the solution of its linear system with
the weights `(∑_h ω_h V_h(s)^(−ξ/ζ))^(η/ξ)`.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`, `m`: the hierarchy and the parameters (implicit)
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `hl`, `hs`: the rank laws and the sound data
* `hp`: the yardstick is not negative
* `Vbar`: the continuation counts (implicit)
* `hV`: the values of `Vbar` are at least 1
* `VLbar`: the continuation powerlessness

The result is `Hy.metricVL m Vbar VLbar = Hy.lowCount (fun s => lowWeight … ) …`. -/
theorem metricVL_eq [Fintype H] [Nonempty H] (hl : Hy.Lawful) (hs : Hy.Sound) (hp : 0 ≤ m.p₀)
    {Vbar : H → Sit ι St → ℝ} (hV : ∀ h s, 1 ≤ Vbar h s) (VLbar : Sit ι St → ℝ) :
    Hy.metricVL m Vbar VLbar = Hy.lowCount
      (fun s => lowWeight m.ζ m.ξ m.η Hy.humans fun h => Hy.metricV m Vbar h s)
      (stayExp m.ωr) (discExp m.ωr) VLbar := by
  have e : Hy.metricLow m Vbar =
      fun s => lowWeight m.ζ m.ξ m.η Hy.humans fun h => Hy.metricV m Vbar h s :=
    funext fun s => two_rpow_neg_levelP m.ζ m.ξ m.η Hy.humans (fun h => Hy.metricV m Vbar h s)
      (fun h => zero_lt_one.trans_le (one_le_metricV hl hs hp hV h s))
      (lowAgg_metricV_pos hl hs hp hV s)
  unfold metricVL
  rw [e]

/-- **The soft rule without logarithms**: at an action of the menu
`π_r(a | s) = W(a)^(−β_r/η) / ∑_a′ W(a′)^(−β_r/η)`, `W(a) = E[∑_s′ R(s′ | s, x′) V_L(s′) | a]`.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`, `m`: the hierarchy and the parameters (implicit)
* `[Fintype H]`: finitely many players
* `Vbar`, `VLbar`: the continuation data at the edge (implicit)
* `s`: the situation (implicit)
* `hW`: the powerlessness expected after each action of the menu is positive
* `a`: the action (implicit)
* `ha`: `a` is on the menu

The result is that equation. -/
theorem metricPi_eq [Fintype H] {Vbar : H → Sit ι St → ℝ} {VLbar : Sit ι St → ℝ} {s : Sit ι St}
    (hW : ∀ a ∈ Hy.menuAt s, 0 < Hy.afterLow (Hy.metricVL m Vbar VLbar) a s) {a : Ar}
    (ha : a ∈ Hy.menuAt s) :
    Hy.metricPi m Vbar VLbar s a =
      Hy.afterLow (Hy.metricVL m Vbar VLbar) a s ^ (-(m.β / m.η)) /
        ∑ a' ∈ Hy.menuAt s, Hy.afterLow (Hy.metricVL m Vbar VLbar) a' s ^ (-(m.β / m.η)) :=
  softRule_levelL m.β m.η hW ha

/-- **The scale of level L** (the check of the note): if the aggregate power is `c` at every
situation and the play goes on like that beyond the edge, `V̄_L = 2^(−η c)/ω_r`, then
`L = c − (1/η) log₂ (1/ω_r)`, the power minus a constant set by the discount rate.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`, `m`: the hierarchy and the parameters (implicit)
* `[Fintype H]`: finitely many players
* `hl`, `hs`: the rank laws and the sound data
* `hf`: moves under `π⁰_H` lower the rank
* `hη`: the exponent `η` is not 0
* `hω`: the robot's discount rate is positive
* `Vbar`: the continuation counts (implicit)
* `c`: the constant power (implicit)
* `hP`: `P(s) = c` at every situation
* `s`: the situation

The result is `L(s) = c - 1/η * logb 2 (1/ω_r)`. -/
theorem metricL_const [Fintype H] (hl : Hy.Lawful) (hs : Hy.Sound) (hf : Hy.FlowLaw)
    (hη : m.η ≠ 0) (hω : 0 < m.ωr) {Vbar : H → Sit ι St → ℝ} {c : ℝ}
    (hP : ∀ s, Hy.metricP m Vbar s = c) (s : Sit ι St) :
    Hy.metricL m Vbar (fun _ => (2 : ℝ) ^ (-(m.η * c)) / m.ωr) s =
      c - 1 / m.η * Real.logb 2 (1 / m.ωr) := by
  have e : Hy.metricLow m Vbar = fun _ => (2 : ℝ) ^ (-(m.η * c)) :=
    funext fun s => by rw [metricLow, hP s]
  have hV : Hy.metricVL m Vbar (fun _ => (2 : ℝ) ^ (-(m.η * c)) / m.ωr) s =
      (2 : ℝ) ^ (-(m.η * c)) / m.ωr := by
    unfold metricVL
    rw [e]
    exact Hy.lowCount_const hl.hand hf (fun s μ hμ => (hs.hand_prob hμ).2)
      (fun i x hx => ((hs.model i).move_prob x hx).2) (discExp m.ωr) _ hω.ne' s
  have hp : (0 : ℝ) < (2 : ℝ) ^ (-(m.η * c)) := Real.rpow_pos_of_pos two_pos _
  rw [metricL, hV, levelL, div_eq_mul_one_div ((2 : ℝ) ^ (-(m.η * c))) m.ωr,
    Real.logb_mul hp.ne' (one_div_pos.2 hω).ne',
    Real.logb_rpow two_pos (by norm_num)]
  field_simp
  ring

end Hierarchy

end SafeAgents

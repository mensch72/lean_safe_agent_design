import Trial.Power.RoughNumbers
import Trial.Power.WideGridLow

/-!
# How near the metric on a grid is to that on a continuum

`WideGridLimit.lean` and `WideGridLow.lean` show that the metric on ever finer grids tends to the
one on a continuum of landings. Here is how far off a given grid is, in bits. The robot's behaviour
is given.

On a grid each landing is replaced by the point of its cell. So after some moves the grid is at
another state than the continuum, though at a *near* one. In a hierarchy of models the place at a
coarse level can stay the same while a finer model runs, and then so does the difference. Hence
what counts is how much the data vary within a cell and between near states
(`WideModel.Varies`, with any relation of nearness that is kept by the moves):

* the density of what people can reach by at most `a` bits with the landing and by at most `s` bits
  with the start,
* the volumes by at most `v` bits with the start,
* the density of the robot's actions and their outcomes by at most `b` bits with the start, and
* the durations by at most `t` bits with the landing and as many with the start.

Two numbers differ by at most `e` bits if neither is more than `2 ^ e` times the other
(`Rough.Upto`). If at most `n` moves are left, and if the values at the end differ by at most `e`
bits of power between near states,

* each person's power and the power of all are off by at most `e + n (a + s + v/ζ)` bits
  (`gridI_error`, `gridP_error`),
* long-term power by at most `e + n (a + s + v/ζ + (b + v + 2t)/η)` bits (`gridL_error`), and
* each probability of the soft rule for these values by a factor of at most `2β` times as many bits
  (`gridPi_upto`).

So the errors of the single moves add up, and nothing depends on the number of cells or of persons,
on `p₀` or `ξ`. If the logarithms of the data have bounded slopes, and if no landing is further than
`δ` from the point of its cell, the variation is proportional to `δ` (`varies_of_dist`): half as
large cells halve the bound. `WideSteerError.lean` has an example with numbers.

Two conditions are part of this. A cell lies either wholly among the landings with which the model
ends or wholly outside of them. And a density that is 0 at one point of a cell is 0 in the whole
cell: else the grid puts chance where there is none, and no bound of this kind holds
(`notes/weighted-metric.md`, Section 7.4).
-/

namespace SafeAgents

open MeasureTheory Filter Set WideGrid Rough

namespace Rough

/-- Integrals of functions that agree up to a factor agree up to this factor.

* `S`, `[MeasurableSpace S]`: the space
* `μ`: the measure (implicit)
* `e`: the error in bits (implicit)
* `f`, `g`: the functions (implicit)
* `hf`, `hg`: they are integrable
* `h`: they agree up to `2 ^ e` almost everywhere

The result is an equality up to a factor. -/
theorem upto_integral {S : Type*} [MeasurableSpace S] {μ : Measure S} {e : ℝ} {f g : S → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (h : ∀ᵐ z ∂μ, Upto e (f z) (g z)) :
    Upto e (∫ z, f z ∂μ) (∫ z, g z ∂μ) := by
  constructor
  · rw [← integral_const_mul]
    exact integral_mono_ae hf (hg.const_mul _) (h.mono fun z hz => hz.1)
  · rw [← integral_const_mul]
    exact integral_mono_ae hg (hf.const_mul _) (h.mono fun z hz => hz.2)

/-- Greatest values of functions that agree up to a factor agree up to this factor.

* `J`: the index (implicit)
* `e`: the error in bits (implicit)
* `f`, `g`: the families (implicit)
* `hf`, `hg`: they are not negative
* `h`: they agree up to `2 ^ e`

The result is an equality up to a factor. -/
theorem upto_iSup {J : Type*} {e : ℝ} {f g : J → ℝ} (hf : ∀ j, 0 ≤ f j) (hg : ∀ j, 0 ≤ g j)
    (h : ∀ j, Upto e (f j) (g j)) : Upto e (⨆ j, f j) (⨆ j, g j) := by
  have h2 : (0 : ℝ) ≤ 2 ^ e := Real.rpow_nonneg zero_le_two e
  have key : ∀ {f g : J → ℝ}, (∀ j, 0 ≤ f j) → (∀ j, 0 ≤ g j) → (∀ j, Upto e (f j) (g j)) →
      ⨆ j, f j ≤ 2 ^ e * ⨆ j, g j := fun {f g} hf hg h => by
    by_cases hb : BddAbove (range g)
    · exact Real.iSup_le (fun j => (h j).1.trans (mul_le_mul_of_nonneg_left (le_ciSup hb j) h2))
        (mul_nonneg h2 (Real.iSup_nonneg hg))
    · have hb' : ¬BddAbove (range f) := fun ⟨M, hM⟩ => hb ⟨2 ^ e * M, by
        rintro _ ⟨j, rfl⟩
        exact (h j).2.trans (mul_le_mul_of_nonneg_left (hM ⟨j, rfl⟩) h2)⟩
      rw [Real.iSup_of_not_bddAbove hb', Real.iSup_of_not_bddAbove hb, mul_zero]
  exact ⟨key hf hg h, key hg hf fun j => (h j).symm⟩

/-- Zeros agree up to every factor.

* `e`: the error in bits

The result is an equality up to a factor. -/
theorem upto_zero_zero (e : ℝ) : Upto e 0 0 := ⟨(mul_zero _).ge, (mul_zero _).ge⟩

/-- **Two volumes that are nearly the same**, up to `v` bits: neither of the two measures is
anywhere more than `2 ^ v` times the other one.

* `Y`, `[MeasurableSpace Y]`: the space
* `v`: the error in bits
* `μ`, `ν`: the two measures

The result is a proposition. -/
def NearVol {Y : Type*} [MeasurableSpace Y] (v : ℝ) (μ ν : Measure Y) : Prop :=
  μ ≤ ENNReal.ofReal (2 ^ v) • ν ∧ ν ≤ ENNReal.ofReal (2 ^ v) • μ

section Volumes

variable {Y : Type*} [MeasurableSpace Y] {v w : ℝ} {μ ν : Measure Y}

/-- A volume that is nearly another one is so up to more bits.

* `Y`, `[MeasurableSpace Y]`, `v`, `μ`, `ν`: as in `NearVol`
* `w`, `hvw`: the error in bits, and a bound of it
* `h`: the two measures; they are nearly the same

The result is that the volumes are nearly the same. -/
theorem NearVol.mono (h : NearVol v μ ν) (hvw : v ≤ w) : NearVol w μ ν := by
  have h2 : ENNReal.ofReal (2 ^ v) ≤ ENNReal.ofReal (2 ^ w) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two hvw)
  exact ⟨h.1.trans (Measure.le_iff.2 fun s _ => mul_le_mul_left h2 _),
    h.2.trans (Measure.le_iff.2 fun s _ => mul_le_mul_left h2 _)⟩

/-- A volume is nearly itself.

* `Y`, `[MeasurableSpace Y]`, `v`, `μ`: as in `NearVol`
* `hv`: the error in bits; it is not negative

The result is that the volumes are nearly the same. -/
theorem nearVol_self (hv : 0 ≤ v) (μ : Measure Y) : NearVol v μ μ := by
  have h : NearVol 0 μ μ := by
    constructor <;> rw [Real.rpow_zero, ENNReal.ofReal_one, one_smul]
  exact h.mono hv

/-- Volumes that are shares of one measure are nearly the same if the shares are.

* `Y`, `[MeasurableSpace Y]`: the space
* `v`: the error in bits (implicit)
* `f`, `g`, `hf`, `hg`: the two densities; they are measurable
* `Ψ`: the measure
* `h`, `h'`: they agree up to `2 ^ v`

The result is that the volumes are nearly the same. -/
theorem nearVol_withDensity {f g : Y → ENNReal} (Ψ : Measure Y)
    (h : ∀ y, f y ≤ ENNReal.ofReal (2 ^ v) * g y) (h' : ∀ y, g y ≤ ENNReal.ofReal (2 ^ v) * f y)
    (hf : Measurable f) (hg : Measurable g) :
    NearVol v (Ψ.withDensity f) (Ψ.withDensity g) := by
  refine ⟨?_, ?_⟩
  · rw [← withDensity_smul _ hg]
    exact withDensity_mono (Eventually.of_forall h)
  · rw [← withDensity_smul _ hf]
    exact withDensity_mono (Eventually.of_forall h')

/-- **Integrals over volumes that are nearly the same**, of functions that agree up to a factor.

* `Y`, `[MeasurableSpace Y]`: the space
* `v`, `μ`, `ν`: the two measures; they agree up to `v` bits (implicit)
* `e`, `hfg`: the functions agree up to `e` bits almost everywhere
* `h`: they agree up to `2 ^ e` almost everywhere
* `f`, `g`, `hf`, `hg`, `h0`: the two functions; both are integrable, and the second one is not
  negative

The result is an equality up to a factor. -/
theorem upto_integral_vol {e : ℝ} (h : NearVol v μ ν) {f g : Y → ℝ} (hf : Integrable f μ)
    (hg : Integrable g ν) (h0 : ∀ z, 0 ≤ g z) (hfg : ∀ᵐ z ∂μ, Upto e (f z) (g z)) :
    Upto (e + v) (∫ z, f z ∂μ) (∫ z, g z ∂ν) := by
  have key : ∀ {μ ν : Measure Y}, μ ≤ ENNReal.ofReal (2 ^ v) • ν → Integrable g ν →
      Integrable g μ ∧ ∫ z, g z ∂μ ≤ 2 ^ v * ∫ z, g z ∂ν := fun {μ ν} h hg => by
    have hs := hg.smul_measure (ENNReal.ofReal_ne_top (r := 2 ^ v))
    refine ⟨hs.mono_measure h, ?_⟩
    have h2 := integral_mono_measure h (Eventually.of_forall h0) hs
    rwa [integral_smul_measure, ENNReal.toReal_ofReal (Real.rpow_nonneg zero_le_two v),
      smul_eq_mul] at h2
  obtain ⟨h1, h2⟩ := key h.1 hg
  exact (upto_integral hf h1 hfg).trans ⟨h2, (key h.2 h1).2⟩

end Volumes

/-- **Two durations that are nearly the same**, up to `t` bits, both as lengths and in the discount
at the rate `ω`: `d` and `d'` differ by a factor of at most `2 ^ t`, and `ω |d − d'| ≤ t ln 2`.

* `ω`: the discount rate
* `t`: the error of the durations in bits
* `d`, `d'`: the two durations

The result is a proposition. -/
def NearDur (ω t d d' : ℝ) : Prop := Upto t d d' ∧ ω * |d - d'| ≤ t * Real.log 2

/-- A duration that is nearly a second one is nearly a third one if the second one is.

* `ω`, `t`, `d`, `d'`: as in `NearDur`
* `t'`: the two errors in bits (implicit)
* `d''`: the three durations (implicit)
* `hω`: the discount rate is not negative
* `h`, `h'`: the first two and the last two are nearly the same

The result is that the first and the last duration are nearly the same. -/
theorem NearDur.trans {ω t t' d d' d'' : ℝ} (hω : 0 ≤ ω) (h : NearDur ω t d d')
    (h' : NearDur ω t' d' d'') : NearDur ω (t + t') d d'' := by
  refine ⟨h.1.trans h'.1, ?_⟩
  have h2 := mul_le_mul_of_nonneg_left (abs_sub_le d d' d'') hω
  rw [mul_add] at h2
  rw [add_mul]
  linarith [h.2, h'.2]

/-- The discounted length of a stay is not negative.

* `ω`: the discount rate (implicit)
* `d`, `hd`: the duration; it is not negative
* `hω`: the discount rate is positive

The result is an inequality. -/
theorem stayExp_nonneg {ω d : ℝ} (hω : 0 < ω) (hd : 0 ≤ d) : 0 ≤ stayExp ω d :=
  div_nonneg (sub_nonneg.2 (expFactor_le_one hω.le hd)) hω.le

/-- A duration that is longer by a factor `2 ^ t` has a discounted length that is longer by at most
this factor.

* `ω`: the discount rate (implicit)
* `t`: the error of the durations in bits (implicit)
* `d`, `d'`: the two durations (implicit)
* `hω`: the discount rate is positive
* `ht`: it is not negative
* `h`: the first one is longer by at most this factor

The result is an inequality. -/
theorem stayExp_le_mul {ω t d d' : ℝ} (hω : 0 < ω) (ht : 0 ≤ t) (h : d ≤ 2 ^ t * d') :
    stayExp ω d ≤ 2 ^ t * stayExp ω d' := by
  have h1 : (1 : ℝ) ≤ 2 ^ t := Real.one_le_rpow one_le_two ht
  have h2 : expFactor ω (2 ^ t * d') ≤ expFactor ω d :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h hω.le))
  have h3 : expFactor ω (2 ^ t * d') = expFactor ω d' ^ (2 ^ t : ℝ) := by
    rw [expFactor, expFactor, ← Real.exp_mul]
    congr 1
    ring
  have h4 := one_add_mul_self_le_rpow_one_add (s := expFactor ω d' - 1)
    (by linarith [expFactor_pos ω d']) h1
  rw [add_sub_cancel, ← h3] at h4
  rw [stayExp, stayExp, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) hω.le

/-- **What nearly the same durations do**: a stay and the time after it count nearly the same.

* `ω`, `t`, `d`, `d'`, `hω`: as in `stayExp_le_mul`
* `x`, `y`, `hx`, `hy`: what counts during the move and after it; both are not negative
* `h`: they are nearly the same

The result is an equality up to a factor. -/
theorem NearDur.stay {ω t d d' x y : ℝ} (h : NearDur ω t d d') (hω : 0 < ω) (hx : 0 ≤ x)
    (hy : 0 ≤ y) :
    Upto t (stayExp ω d * x + expFactor ω d * y) (stayExp ω d' * x + expFactor ω d' * y) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ht : 0 ≤ t := nonneg_of_mul_nonneg_left
    ((mul_nonneg hω.le (abs_nonneg _)).trans h.2) hl
  have he : ∀ {d d' : ℝ}, ω * |d - d'| ≤ t * Real.log 2 →
      expFactor ω d ≤ 2 ^ t * expFactor ω d' := fun {d d'} h => by
    rw [expFactor, expFactor, Real.rpow_def_of_pos two_pos, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le (d - d')) hω.le]
  have h2 := h.2
  rw [abs_sub_comm] at h2
  have h3 : Upto t (stayExp ω d) (stayExp ω d') :=
    ⟨stayExp_le_mul hω ht h.1.1, stayExp_le_mul hω ht h.1.2⟩
  have h4 : Upto t (expFactor ω d) (expFactor ω d') := ⟨he h.2, he h2⟩
  have h5 := (h3.const_mul hx).add (h4.const_mul hy)
  simpa only [mul_comm x, mul_comm y] using h5

/-- Durations that differ by at most `κ` and are at least `d₀` are nearly the same: up to
`κ (ω + 1/d₀)/ln 2` bits.

* `ω`: the discount rate (implicit)
* `κ`, `h`: a bound of their difference
* `d₀`, `h₀`, `hd`, `hd'`: a positive lower bound of both
* `d`, `d'`: the two durations (implicit)
* `hω`: the discount rate is not negative

The result is that the durations are nearly the same. -/
theorem nearDur_of_abs {ω κ d₀ d d' : ℝ} (hω : 0 ≤ ω) (h₀ : 0 < d₀) (hd : d₀ ≤ d) (hd' : d₀ ≤ d')
    (h : |d - d'| ≤ κ) : NearDur ω (κ * (ω + 1 / d₀) / Real.log 2) d d' := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hκ : 0 ≤ κ := (abs_nonneg _).trans h
  have he : (2 : ℝ) ^ (κ * (ω + 1 / d₀) / Real.log 2) = Real.exp (κ * (ω + 1 / d₀)) := by
    rw [Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ hl.ne']
  have hone : ∀ {d d' : ℝ}, d₀ ≤ d' → d - d' ≤ κ → d ≤ Real.exp (κ * (ω + 1 / d₀)) * d' :=
    fun {d d'} hd' h => by
    have h1 : 1 + κ * (1 / d₀) ≤ Real.exp (κ * (ω + 1 / d₀)) :=
      (by linarith [Real.add_one_le_exp (κ * (1 / d₀))] : _ ≤ Real.exp (κ * (1 / d₀))).trans
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hω) hκ))
    have h2 : κ ≤ κ * (1 / d₀) * d' := by
      rw [mul_assoc, one_div_mul_eq_div]
      exact le_mul_of_one_le_right hκ ((one_le_div h₀).2 hd')
    nlinarith [mul_le_mul_of_nonneg_right h1 (h₀.le.trans hd')]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [he]
    exact hone hd' ((le_abs_self _).trans h)
  · rw [he]
    exact hone hd ((le_abs_self _).trans (by rwa [abs_sub_comm]))
  · rw [div_mul_cancel₀ _ hl.ne', mul_comm κ]
    exact mul_le_mul (le_add_of_nonneg_right (one_div_pos.2 h₀).le) h (abs_nonneg _)
      (add_nonneg hω (one_div_pos.2 h₀).le)

/-- A number whose logarithm to base 2 changes by at most `K` per unit of distance is nearly the
same at two points that are at most `δ` apart.

* `S`: the space (implicit)
* `[PseudoMetricSpace S]`: the space, with its distances
* `K`, `hK`: the change of the logarithm per unit of distance; it is not negative
* `δ`: a bound of the distance (implicit)
* `x`, `x'`, `hd`: the two points; they are at most `δ` apart
* `f`, `h0`: the number at each point; it is not negative
* `h`, `h'`: the logarithm changes by at most `K` per unit of distance

The result is an equality up to a factor. -/
theorem upto_of_dist {S : Type*} [PseudoMetricSpace S] {K δ : ℝ} (hK : 0 ≤ K) {x x' : S}
    (hd : dist x x' ≤ δ) {f : S → ℝ} (h0 : ∀ x, 0 ≤ f x) (h : f x ≤ 2 ^ (K * dist x x') * f x')
    (h' : f x' ≤ 2 ^ (K * dist x' x) * f x) : Upto (K * δ) (f x) (f x') :=
  ⟨h.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two
    (mul_le_mul_of_nonneg_left hd hK)) (h0 x')), h'.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left
        (by rwa [dist_comm]) hK)) (h0 x))⟩

end Rough

namespace WideModel

variable {H A Ar J S Y : Type} [MeasurableSpace Y] {W : WideModel H A Ar J S Y} [Fintype Ar]

/-- **How much the data vary within the cells of a grid and between near states**, in bits. In
`near x' x` the state `x'` is the one on the grid and `x` the one on the continuum.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideModel` (all but the instance
  implicit)
* `W`: the model
* `r`: the grid: each landing is replaced by the point of its cell
* `near`: which states of the grid are near to which states of the continuum
* `ω`: the discount rate for which the durations are compared
* `a`, `s`, `v`, `b`, `t`: how many bits the data vary by: the densities for people with the landing
  and with the start, the volumes and the densities for the robot with the start, and the durations

The result is a proposition, the conjunction of the fields. -/
structure Varies (W : WideModel H A Ar J S Y) (r : SimpleFunc Y Y) (near : S → S → Prop)
    (ω a s v b t : ℝ) : Prop where
  /-- the bounds are not negative -/
  land_nonneg : 0 ≤ a
  /-- the bounds are not negative -/
  start_nonneg : 0 ≤ s
  /-- the bounds are not negative -/
  vol_nonneg : 0 ≤ v
  /-- the bounds are not negative -/
  act_nonneg : 0 ≤ b
  /-- the bounds are not negative -/
  dur_nonneg : 0 ≤ t
  /-- each state is near itself -/
  refl : ∀ x, near x x
  /-- near states lead to near states if the grid lands at the point of the cell -/
  step : ∀ {x' x}, near x' x → ∀ z, near (W.next x' (r z)) (W.next x z)
  /-- near states have the same rank -/
  rank_eq : ∀ {x' x}, near x' x → W.rank x' = W.rank x
  /-- the model ends at both of two near states or at none -/
  end_iff : ∀ {x' x}, near x' x → (x' ∈ W.terminal ↔ x ∈ W.terminal)
  /-- the density of what people can reach varies by at most `a` bits with the landing -/
  land : ∀ h o j x z z', r z = r z' → W.aim h o j x z ≤ 2 ^ a * W.aim h o j x z'
  /-- and by at most `s` bits with the start -/
  start : ∀ {x' x}, near x' x → x ∉ W.terminal → ∀ h o j y,
    Upto s (W.aim h o j x' y) (W.aim h o j x y)
  /-- the volumes vary by at most `v` bits with the start -/
  vol : ∀ {x' x}, near x' x → x ∉ W.terminal → NearVol v (W.vol x') (W.vol x)
  /-- the density of the robot's actions and of where they lead varies by at most `b` bits with the
  start -/
  act : ∀ {x' x}, near x' x → x ∉ W.terminal → ∀ c y,
    Upto b (W.robot x' c * W.move c x' y) (W.robot x c * W.move c x y)
  /-- the durations vary by at most `t` bits with the landing -/
  dur_land : ∀ c x y, NearDur ω t (W.dur c x (r y)) (W.dur c x y)
  /-- the durations vary by at most `t` bits with the start -/
  dur_start : ∀ {x' x}, near x' x → ∀ c y, NearDur ω t (W.dur c x' y) (W.dur c x y)

variable {r : SimpleFunc Y Y} {near : S → S → Prop} {ω a s v b t : ℝ} {m : MetricPar} {x' x : S}

omit [Fintype Ar] in
/-- The grid keeps the rank.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `r`, `near`, `ω`, `a`, `s`, `v`, `b`,
  `t`: as in `Varies`
* `hv`: how much the data vary

The result is that the grid keeps the rank. -/
theorem Varies.keeps (hv : W.Varies r near ω a s v b t) : W.Keeps r :=
  fun x z => hv.rank_eq (hv.step (hv.refl x) z)

omit [Fintype Ar] in
/-- The rank after a landing is the same from near states.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideModel` (all but the instance
  implicit)
* `W`: the model (implicit)
* `r`: the grid (implicit)
* `near`: which states are near to each other (implicit)
* `ω`, `a`, `s`, `v`, `b`, `t`, `hv`: the data vary by at most as many bits as in `Varies`
* `x'`, `hn`: the state of the grid; it is near to `x`
* `x`: the state (implicit)
* `z`: the landing

The result is an equality. -/
theorem Varies.rank_next (hv : W.Varies r near ω a s v b t) (hn : near x' x) (z : Y) :
    W.rank (W.next x' (r z)) = W.rank (W.next x z) := hv.rank_eq (hv.step hn z)

/-- The chance of a cell divided by its volume is the greatest density at each of its points, up to
the variation within the cell.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideModel` (all but the instance
  implicit)
* `W`: the model (implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `r`: the grid (implicit)
* `a`: the data vary by at most as many bits as in `Varies` (implicit)
* `[MeasurableSingletonClass Y]`: single landings are measurable
* `hW`: the conditions at each state
* `hl`: the density for people varies by at most `a` bits with the landing
* `h`: the player
* `o`: the own action, or none
* `x`: the state
* `z`, `hz`: the landing; its cell has a volume

The result is an equality up to a factor. -/
theorem cellChance_upto [MeasurableSingletonClass Y] (hW : W.Fits)
    (hl : ∀ h o j x z z', r z = r z' → W.aim h o j x z ≤ 2 ^ a * W.aim h o j x z') (h : H)
    (o : Option A) (x : S) {z : Y} (hz : (W.vol x).real (r ⁻¹' {r z}) ≠ 0) :
    Upto a (W.cellChance r h o x (r z) / (W.vol x).real (r ⁻¹' {r z})) (W.reach h o x z) := by
  have := hW.vol_fin x
  set c := (W.vol x).real (r ⁻¹' {r z}) with hc
  have hc0 : 0 < c := lt_of_le_of_ne measureReal_nonneg (Ne.symm hz)
  have hm : MeasurableSet (r ⁻¹' {r z}) := r.measurableSet_fiber (r z)
  have h1 : ∀ j, Upto a (∫ z' in r ⁻¹' {r z}, W.aim h o j x z' ∂W.vol x)
      (W.aim h o j x z * c) := fun j => by
    have e : W.aim h o j x z * c = ∫ _ in r ⁻¹' {r z}, W.aim h o j x z ∂W.vol x := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [e]
    refine upto_integral (hW.aim_int h o j x).integrableOn (integrable_const _) ?_
    filter_upwards [ae_restrict_mem hm] with z' hz'
    have hz'' : r z' = r z := hz'
    exact ⟨hl h o j x z' z hz'', hl h o j x z z' hz''.symm⟩
  have h2 := upto_iSup (fun j => setIntegral_nonneg hm fun z' _ => hW.aim_nonneg h o j x z')
    (fun j => mul_nonneg (hW.aim_nonneg h o j x z) hc0.le) h1
  rw [← Real.iSup_mul_of_nonneg hc0.le] at h2
  have h3 := h2.const_mul (inv_nonneg.2 hc0.le)
  have e2 : c⁻¹ * ((⨆ j, W.aim h o j x z) * c) = W.reach h o x z := by
    rw [mul_comm, mul_assoc, mul_inv_cancel₀ hz, mul_one]
    rfl
  rw [e2] at h3
  rwa [div_eq_inv_mul]

variable [Fintype A]

/-- What a cell adds to a count per volume is what its points add, up to a factor.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `[Fintype Ar]`, `r`, `a`,
  `[MeasurableSingletonClass Y]`, `hW`, `hl`, `h`, `x`, `z`, `hz`: as in `cellChance_upto`
* `m`: the parameters of the metric (implicit)
* `[Fintype A]`: finitely many own actions
* `hζ`: `ζ` is positive
* `hp`: the reference chance `p₀` is positive

The result is an equality up to a factor. -/
theorem gridDens_upto [MeasurableSingletonClass Y] (hW : W.Fits)
    (hl : ∀ h o j x z z', r z = r z' → W.aim h o j x z ≤ 2 ^ a * W.aim h o j x z')
    (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (h : H) (x : S) {z : Y}
    (hz : (W.vol x).real (r ⁻¹' {r z}) ≠ 0) :
    Upto (m.ζ * a) (W.gridDens m r h x z) (W.countDens m h x z) :=
  upto_sum _ fun o _ => ((cellChance_upto hW hl h o x hz).rpow
    (div_nonneg (cellChance_nonneg hW r h o x _) measureReal_nonneg) (reach_nonneg hW h o x z)
      hζ.le).const_mul (weight_nonneg hW hp h o)

/-- What a landing adds per volume varies between near states by at most `ζ s` bits.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideModel` (all but the instance
  implicit)
* `W`: the model (implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `r`: the grid (implicit)
* `near`: which states are near to each other (implicit)
* `ω`, `a`, `s`, `v`, `b`, `t`, `hv`: the data vary by at most as many bits as in `Varies`
* `m`: the parameters of the metric (implicit)
* `x'`, `hn`: the state of the grid; it is near to `x`
* `x`: the state (implicit)
* `[Fintype A]`: finitely many own actions
* `hW`: the conditions at each state
* `hζ`: `ζ` is positive
* `hp`: the reference chance `p₀` is positive
* `h`: the player
* `hx`: the model goes on there
* `y`: the landing

The result is an equality up to a factor. -/
theorem countDens_start (hW : W.Fits) (hv : W.Varies r near ω a s v b t) (hζ : 0 < m.ζ)
    (hp : 0 < m.p₀) (h : H) (hn : near x' x) (hx : x ∉ W.terminal) (y : Y) :
    Upto (m.ζ * s) (W.countDens m h x' y) (W.countDens m h x y) :=
  upto_sum _ fun o _ => ((upto_iSup (fun j => hW.aim_nonneg h o j x' y)
    (fun j => hW.aim_nonneg h o j x y) fun j => hv.start hn hx h o j y).rpow
      (reach_nonneg hW h o x' y) (reach_nonneg hW h o x y) hζ.le).const_mul
        (weight_nonneg hW hp h o)

section Counts

variable [TopologicalSpace J] [CompactSpace J] [Nonempty J] [TopologicalSpace S] [CompactSpace S]
  [FirstCountableTopology S] [MeasurableSpace S] [OpensMeasurableSpace S] [PseudoMetricSpace Y]
  [CompactSpace Y] [BorelSpace Y] [MeasurableSingletonClass Y] {Vbar : H → S → ℝ} {e : ℝ}

/-- The counts on the continuum are tame.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `[Fintype Ar]`, `m`, `[Fintype A]`,
  `hζ`, `hp`, `h`: as in `countDens_start`
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[FirstCountableTopology S]`: the states form a
  compact space, and each state has a countable basis of neighbourhoods
* `[MeasurableSpace S]`, `[OpensMeasurableSpace S]`: open sets of states are measurable
* `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`: the ways to aim form a compact space
  with at least one point
* `[BorelSpace Y]`, `[MeasurableSingletonClass Y]`: the measurable sets of landings are the Borel
  sets, and single landings are measurable
* `Vbar`: the counts where the model ends (implicit)
* `hW`: the conditions on the data
* `hV`: the counts where the model ends are continuous

The result is a tame function. -/
theorem tame_wideV (hW : W.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hV : ∀ h, Continuous (Vbar h))
    (h : H) : Tame (frontier W.terminal) (W.wideV m Vbar h) := by
  obtain ⟨r⟩ := nonempty_simpleFunc Y
  exact (tendsto_gridV (l := (⊥ : Filter Unit)) (r := fun _ => r) hW hζ hp
    (fun _ _ => eventually_bot) eventually_bot hV h).1

/-- What the landings add to a count is integrable.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `[Fintype Ar]`, `m`, `[Fintype A]`,
  `hζ`, `hp`, `h`, `x`: as in `countDens_start`
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[FirstCountableTopology S]`: the states form a
  compact space, and each state has a countable basis of neighbourhoods
* `[MeasurableSpace S]`, `[OpensMeasurableSpace S]`: open sets of states are measurable
* `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`: the ways to aim form a compact space
  with at least one point
* `[BorelSpace Y]`, `[MeasurableSingletonClass Y]`: the measurable sets of landings are the Borel
  sets, and single landings are measurable
* `Vbar`: the counts where the model ends (implicit)
* `hW`: the conditions on the data
* `hV`: the counts where the model ends are continuous

The result is an integrability. -/
theorem integrable_count (hW : W.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hV : ∀ h, Continuous (Vbar h)) (h : H) (x : S) :
    Integrable (fun z => W.countDens m h x z * W.wideV m Vbar h (W.next x z)) (W.vol x) := by
  have := hW.fits.vol_fin x
  have ht := tame_wideV hW hζ hp hV h
  obtain ⟨M, hM⟩ := ht.bdd
  obtain ⟨B, hB⟩ := exists_countDens_le (m := m) hW hζ h
  refine Integrable.of_bound (((continuous_countDens hW hζ h).comp (f := fun y => (x, y))
    (continuous_const.prodMk continuous_id)).measurable.mul (ht.meas.comp
      (hW.lands.next_meas x))).aestronglyMeasurable (|B| * |M|) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul ((hB x z).trans (le_abs_self B)) ((hM _).trans (le_abs_self M)) (abs_nonneg _)
    (abs_nonneg _)

/-- **The error of the counts on a grid**: for near states at most `ζ e` bits, and `ζ (a + s) + v`
bits for each move that is left.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideModel` (all but the instance
  implicit)
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[FirstCountableTopology S]`: the states form a
  compact space, and each state has a countable basis of neighbourhoods
* `[MeasurableSpace S]`, `[OpensMeasurableSpace S]`: open sets of states are measurable
* `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`: the ways to aim form a compact space
  with at least one point
* `[BorelSpace Y]`, `[MeasurableSingletonClass Y]`: the measurable sets of landings are the Borel
  sets, and single landings are measurable
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `W`: the model (implicit)
* `r`: the grid (implicit)
* `near`: which states are near to each other (implicit)
* `ω`, `a`, `s`, `v`, `b`, `t`, `hv`: the data vary by at most as many bits as in `Varies`
* `m`: the parameters of the metric (implicit)
* `x'`, `hn`: the state of the grid; it is near to `x`
* `x`: the state (implicit)
* `[Fintype A]`: finitely many own actions
* `Vbar`: the counts where the model ends (implicit)
* `e`, `he`, `hVb`: where the model ends, the powers at near states differ by at most `e` bits
* `hW`: the conditions on the data
* `hζ`: `ζ` is positive
* `hp`: the reference chance `p₀` is positive
* `hV`: the counts where the model ends are continuous
* `h1`: the counts where the model ends are at least 1
* `h`: the player

The result is an equality up to a factor. -/
theorem gridV_upto (hW : W.Ok) (hv : W.Varies r near ω a s v b t) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (he : 0 ≤ e)
    (hVb : ∀ h x' x, near x' x → x ∈ W.terminal → Upto (m.ζ * e) (Vbar h x') (Vbar h x))
    [Nonempty Ar] (h : H) (hn : near x' x) :
    Upto (m.ζ * (e + W.rank x * (a + s + v / m.ζ))) (W.gridV m r Vbar h x')
      (W.wideV m Vbar h x) := by
  have hD : 0 ≤ a + s + v / m.ζ := add_nonneg (add_nonneg hv.land_nonneg hv.start_nonneg)
    (div_nonneg hv.vol_nonneg hζ.le)
  have hD2 : m.ζ * (a + s + v / m.ζ) = m.ζ * a + m.ζ * s + v := by
    rw [mul_add, mul_add, mul_div_cancel₀ _ hζ.ne']
  set D := a + s + v / m.ζ
  induction hk : W.rank x using Nat.strong_induction_on generalizing x' x with
  | _ n ih =>
    have hnD : 0 ≤ (n : ℝ) * D := mul_nonneg (Nat.cast_nonneg n) hD
    by_cases hx : x ∈ W.terminal
    · rw [wideV_end hW.fits hζ _ _ hx, gridV_end W m r Vbar h ((hv.end_iff hn).2 hx)]
      exact (hVb h x' x hn hx).mono (zero_le_one.trans (h1 h _)) (zero_le_one.trans (h1 h _))
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hnD) hζ.le)
    · have hx' : x' ∉ W.terminal := fun h' => hx ((hv.end_iff hn).1 h')
      have := hW.fits.vol_fin x'
      rw [wideV_move hW.fits hζ _ _ hx, gridV_move hW.fits hζ hp hv.keeps Vbar h hx']
      refine (upto_self (mul_nonneg hζ.le (add_nonneg he hnD)) zero_le_one).add ?_
      have hwV := fun z => zero_le_one.trans (one_le_wideV hW.fits hζ hp h1 h z)
      have hd0 := countDens_nonneg (m := m) hW.fits hp h x
      rw [← sub_add_cancel (m.ζ * (e + n * D)) v]
      refine upto_integral_vol (hv.vol hn hx) ?_ (integrable_count hW hζ hp hV h x)
        (fun z => mul_nonneg (hd0 z) (hwV _)) ?_
      · exact integrable_cell r fun y => (∑ o : Option A,
          (o.elim 1 (W.actW h) / m.p₀) ^ (1 - m.ζ) *
            (W.cellChance r h o x' y / (W.vol x').real (r ⁻¹' {y})) ^ m.ζ) *
              W.gridV m r Vbar h (W.next x' y)
      · filter_upwards [ae_cell_ne_zero (W.vol x') r] with z hz
        rcases lt_or_ge (W.rank (W.next x z)) (W.rank x) with hzx | hzx
        · have h2 := (gridDens_upto (m := m) hW.fits hv.land hζ hp h x' hz).trans
            (countDens_start hW.fits hv hζ hp h hn hx z)
          have h3 := ih (W.rank (W.next x z)) (by rw [← hk]; exact hzx) (hv.step hn z) rfl
          have hg0 : 0 ≤ W.gridDens m r h x' z := Finset.sum_nonneg fun o _ =>
            mul_nonneg (weight_nonneg hW.fits hp h o) (Real.rpow_nonneg
              (div_nonneg (cellChance_nonneg hW.fits r h o x' _) measureReal_nonneg) _)
          have hgV := zero_le_one.trans (one_le_gridV (m := m) hW.fits hp r h1 h (W.next x' (r z)))
          refine (h2.mul h3 hg0 (hd0 z) hgV (hwV _)).mono (mul_nonneg hg0 hgV)
            (mul_nonneg (hd0 z) (hwV _)) ?_
          have h4 : ((W.rank (W.next x z) : ℕ) : ℝ) + 1 ≤ n := by
            rw [← hk]
            exact_mod_cast hzx
          have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hD) hζ.le
          rw [add_mul, one_mul, mul_add, hD2] at h5
          rw [mul_add, mul_add]
          linarith
        · rw [countDens_eq_zero hW.fits hζ h hx hzx, gridDens_eq_zero hW.fits hζ hv.keeps h hx'
            ((hv.rank_eq hn).trans_le (hzx.trans_eq (hv.rank_next hn z).symm)), zero_mul, zero_mul]
          exact upto_zero_zero _

/-! ## The powers -/

/-- **The error of each person's power on a grid**: at most `e` bits, and `a + s + v/ζ` bits for
each move that is left. The two states are near; in particular they can be the same.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `r`, `near`, `ω`, `a`, `s`, `v`, `b`,
  `t`, `m`, `x'`, `x`, `[Fintype A]`, `Vbar`, `e`, `hW`, `hv`, `hζ`, `hp`, `hV`, `h1`, `he`, `hVb`,
  `h`, `hn`: as in `gridV_upto`
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[FirstCountableTopology S]`: the states form a
  compact space, and each state has a countable basis of neighbourhoods
* `[MeasurableSpace S]`, `[OpensMeasurableSpace S]`: open sets of states are measurable
* `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`: the ways to aim form a compact space
  with at least one point
* `[BorelSpace Y]`, `[MeasurableSingletonClass Y]`: the measurable sets of landings are the Borel
  sets, and single landings are measurable
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `[Fintype H]`: finitely many players

The result is a bound. -/
theorem gridI_error [Fintype H] (hW : W.Ok) (hv : W.Varies r near ω a s v b t) (hζ : 0 < m.ζ)
    (hp : 0 < m.p₀) (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (he : 0 ≤ e)
    (hVb : ∀ h x' x, near x' x → x ∈ W.terminal → Upto (m.ζ * e) (Vbar h x') (Vbar h x))
    [Nonempty Ar] (h : H) (hn : near x' x) :
    |(W.gridHier r).metricI m (gridBar Vbar) h (gridAt x') - W.wideI m Vbar h x|
      ≤ e + W.rank x * (a + s + v / m.ζ) :=
  (levelI_upto hζ (one_pos.trans_le (one_le_gridV hW.fits hp r h1 h x'))
    (one_pos.trans_le (one_le_wideV hW.fits hζ hp h1 h x))).2
      (gridV_upto hW hv hζ hp hV h1 he hVb h hn)

/-- **The error of the power of all on a grid**: at most `e` bits, and `a + s + v/ζ` bits for each
move that is left.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `r`, `near`, `ω`, `a`, `s`, `v`, `b`,
  `t`, `m`, `x'`, `x`, `[Fintype A]`, `Vbar`, `e`, `hW`, `hv`, `hζ`, `hp`, `hV`, `h1`, `he`, `hVb`,
  `hn`: as in `gridV_upto`
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[FirstCountableTopology S]`: the states form a
  compact space, and each state has a countable basis of neighbourhoods
* `[MeasurableSpace S]`, `[OpensMeasurableSpace S]`: open sets of states are measurable
* `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`: the ways to aim form a compact space
  with at least one point
* `[BorelSpace Y]`, `[MeasurableSingletonClass Y]`: the measurable sets of landings are the Borel
  sets, and single landings are measurable
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `hξ`: `ξ` is positive

The result is a bound. -/
theorem gridP_error [Fintype H] [Nonempty H] (hW : W.Ok) (hv : W.Varies r near ω a s v b t)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hp : 0 < m.p₀) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (he : 0 ≤ e)
    (hVb : ∀ h x' x, near x' x → x ∈ W.terminal → Upto (m.ζ * e) (Vbar h x') (Vbar h x))
    [Nonempty Ar] (hn : near x' x) :
    |(W.gridHier r).metricP m (gridBar Vbar) (gridAt x') - W.wideP m Vbar x|
      ≤ e + W.rank x * (a + s + v / m.ζ) := by
  have h2 := levelP_upto (d := 0) hξ hW.humans_pos hW.humans_pos
    (fun h => gridI_error hW hv hζ hp hV h1 he hVb h hn)
    fun h => upto_self (mul_zero _).ge (hW.humans_pos h).le
  rw [zero_add] at h2
  exact h2

/-- The lack of power on a grid.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `r`, `near`, `ω`, `a`, `s`, `v`, `b`,
  `t`, `m`, `x'`, `x`, `[Fintype A]`, `Vbar`, `e`, `hW`, `hv`, `hζ`, `hp`, `hV`, `h1`, `he`, `hVb`,
  `hn`: as in `gridV_upto`
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[FirstCountableTopology S]`: the states form a
  compact space, and each state has a countable basis of neighbourhoods
* `[MeasurableSpace S]`, `[OpensMeasurableSpace S]`: open sets of states are measurable
* `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`: the ways to aim form a compact space
  with at least one point
* `[BorelSpace Y]`, `[MeasurableSingletonClass Y]`: the measurable sets of landings are the Borel
  sets, and single landings are measurable
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `hξ`: `ξ` is positive
* `hη`: `η` is positive

The result is an equality up to a factor. -/
theorem gridLow_upto [Fintype H] [Nonempty H] (hW : W.Ok) (hv : W.Varies r near ω a s v b t)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : 0 < m.p₀) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (he : 0 ≤ e)
    (hVb : ∀ h x' x, near x' x → x ∈ W.terminal → Upto (m.ζ * e) (Vbar h x') (Vbar h x))
    [Nonempty Ar] (hn : near x' x) :
    Upto (m.η * (e + W.rank x * (a + s + v / m.ζ))) (W.gridLow m r Vbar x')
      (W.wideLow m Vbar x) := by
  refine upto_two_rpow ?_
  rw [← neg_sub_neg, neg_neg, neg_neg, ← mul_sub, abs_mul, abs_of_pos hη, abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (gridP_error hW hv hζ hξ hp hV h1 he hVb hn) hη.le

/-! ## Long-term power -/

omit [Fintype A] [CompactSpace J] [Nonempty J] [FirstCountableTopology S] [OpensMeasurableSpace S]
  [MeasurableSingletonClass Y] in
/-- What a stay and the time after it add to the count of powerlessness is integrable.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`,
  `[MeasurableSpace S]`, `[BorelSpace Y]`, `hW`, `m`, `x`: as in `gridV_upto`
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`: the states form a compact space
* `c`: the robot's action
* `low`: the present powerlessness
* `p`, `hp`: the point at which the duration is read; it is measurable
* `w`, `hw`, `M`, `hM`: the later powerlessness; it is measurable and bounded

The result is an integrability. -/
theorem integrable_stay (hW : W.Ok) (m : MetricPar) (c : Ar) (x : S) (low : ℝ) {p : Y → Y}
    (hp : Measurable p) {w : Y → ℝ} (hw : Measurable w) {M : ℝ} (hM : ∀ z, |w z| ≤ M) :
    Integrable (fun z => W.move c x z * (stayExp m.ωr (W.dur c x (p z)) * low +
      expFactor m.ωr (W.dur c x (p z)) * w z)) (W.vol x) := by
  have hd : Measurable fun z => W.dur c x (p z) := ((hW.dur_cont c).comp (f := fun y => (x, y))
    (continuous_const.prodMk continuous_id)).measurable.comp hp
  obtain ⟨B, hB⟩ := exists_dur_le hW c (continuous_stayExp m.ωr)
  obtain ⟨B', hB'⟩ := exists_dur_le hW c (continuous_expFactor m.ωr)
  refine integrable_move_mul hW c x (M := |B| * |low| + |B'| * |M|)
    ((((continuous_stayExp m.ωr).measurable.comp hd).mul_const low).add
      (((continuous_expFactor m.ωr).measurable.comp hd).mul hw)) fun z => ?_
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((hB x (p z)).trans (le_abs_self B)) (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul ((hB' x (p z)).trans (le_abs_self B')) ((hM z).trans (le_abs_self M))
      (abs_nonneg _) (abs_nonneg _)

omit [Fintype A] [CompactSpace J] [Nonempty J] [CompactSpace S] [FirstCountableTopology S]
  [OpensMeasurableSpace S] [CompactSpace Y] [BorelSpace Y] [MeasurableSingletonClass Y] in
/-- From a state where the model goes on some landing has a lower rank.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `[Fintype Ar]`, `x`,
  `[TopologicalSpace J]`, `[TopologicalSpace S]`, `[MeasurableSpace S]`, `[PseudoMetricSpace Y]`,
  `hW`: as in `gridV_upto`
* `c`: the robot's action
* `hx`: the model goes on there

The result is the existence of such a state. -/
theorem exists_lower (hW : W.Ok) (c : Ar) (hx : x ∉ W.terminal) :
    ∃ z, W.rank (W.next x z) < W.rank x := by
  by_contra h
  push Not at h
  have h1 := hW.move_prob c x hx
  rw [integral_congr_ae (g := fun _ => (0 : ℝ))
    (Eventually.of_forall fun z => hW.move_rank c x hx z (h z)), integral_zero] at h1
  exact zero_ne_one h1

variable [Fintype H] [Nonempty H] {VLbar : S → ℝ}

/-- The counts of powerlessness on the continuum are tame and stay away from 0.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `m`, `[Fintype A]`, `Vbar`, `hW`, `hζ`,
  `hp`, `hV`, `h1`: as in `gridV_upto`
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[FirstCountableTopology S]`: the states form a
  compact space, and each state has a countable basis of neighbourhoods
* `[MeasurableSpace S]`, `[OpensMeasurableSpace S]`: open sets of states are measurable
* `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`: the ways to aim form a compact space
  with at least one point
* `[BorelSpace Y]`, `[MeasurableSingletonClass Y]`: the measurable sets of landings are the Borel
  sets, and single landings are measurable
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `hωr`: the robot's discount rate is positive
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: the numbers of long-term power where the model ends are positive

The result is a tame function with a positive lower bound. -/
theorem tame_wideVL (hW : W.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar)
    (h0 : ∀ x, 0 < VLbar x) [Nonempty Ar] : Tame (frontier W.terminal) (W.wideVL m Vbar VLbar) ∧
      ∃ c, 0 < c ∧ ∀ x, c ≤ W.wideVL m Vbar VLbar x := by
  obtain ⟨r⟩ := nonempty_simpleFunc Y
  refine ⟨(tendsto_gridVL (l := (⊥ : Filter Unit)) (r := fun _ => r) hW hζ hp
    (fun _ _ => eventually_bot) eventually_bot hV h1 hVL).1, ?_⟩
  obtain ⟨c, hc, -, h2, -⟩ := exists_le_VL (l := (⊥ : Filter Unit)) (r := fun _ => r) hW hζ hp hωr
    (fun _ _ => eventually_bot) eventually_bot hV h1 hVL h0
  exact ⟨c, hc, h2⟩

/-- **The error of the counts of powerlessness on a grid**: for near states at most `η e` bits, and
`η (a + s + v/ζ) + b + v + 2t` bits for each move that is left.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideModel` (all but the instance
  implicit)
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[FirstCountableTopology S]`: the states form a
  compact space, and each state has a countable basis of neighbourhoods
* `[MeasurableSpace S]`, `[OpensMeasurableSpace S]`: open sets of states are measurable
* `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`: the ways to aim form a compact space
  with at least one point
* `[BorelSpace Y]`, `[MeasurableSingletonClass Y]`: the measurable sets of landings are the Borel
  sets, and single landings are measurable
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `W`: the model (implicit)
* `r`: the grid (implicit)
* `near`: which states are near to each other (implicit)
* `a`, `s`, `v`, `b`, `t`, `hv`: the data vary by at most as many bits as in `Varies`
* `m`: the parameters of the metric (implicit)
* `x'`, `hn`: the state of the grid; it is near to `x`
* `x`: the state (implicit)
* `[Fintype A]`: finitely many own actions
* `Vbar`: the counts where the model ends (implicit)
* `e`, `he`, `hVb`: where the model ends, the powers at near states differ by at most `e` bits
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `hW`: the conditions on the data
* `hζ`: `ζ` is positive
* `hξ`: `ξ` is positive
* `hη`: `η` is positive
* `hp`: the reference chance `p₀` is positive
* `hωr`: the robot's discount rate is positive
* `hV`: the counts where the model ends are continuous
* `h1`: the counts where the model ends are at least 1
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: the numbers of long-term power where the model ends are positive
* `hVLb`: so do the numbers of long-term power

The result is an equality up to a factor. -/
theorem gridVL_upto (hW : W.Ok) (hv : W.Varies r near m.ωr a s v b t) (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp : 0 < m.p₀) (hωr : 0 < m.ωr) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (he : 0 ≤ e)
    (hVb : ∀ h x' x, near x' x → x ∈ W.terminal → Upto (m.ζ * e) (Vbar h x') (Vbar h x))
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hVLb : ∀ x' x, near x' x → x ∈ W.terminal → Upto (m.η * e) (VLbar x') (VLbar x))
    [Nonempty Ar] (hn : near x' x) :
    Upto (m.η * e + W.rank x * (m.η * (a + s + v / m.ζ) + (b + v + 2 * t)))
      (W.gridVL m r Vbar VLbar x') (W.wideVL m Vbar VLbar x) := by
  obtain ⟨ht, c, hc, hcV⟩ := tame_wideVL hW hζ hp hωr hV h1 hVL h0
  obtain ⟨M, hM⟩ := ht.bdd
  have hD : 0 ≤ a + s + v / m.ζ := add_nonneg (add_nonneg hv.land_nonneg hv.start_nonneg)
    (div_nonneg hv.vol_nonneg hζ.le)
  have hB : 0 ≤ b + v + 2 * t := add_nonneg (add_nonneg hv.act_nonneg hv.vol_nonneg)
    (mul_nonneg zero_le_two hv.dur_nonneg)
  have hlow := fun {x' x : S} (hn : near x' x) => gridLow_upto hW hv hζ hξ hη hp hV h1 he hVb hn
  set D := a + s + v / m.ζ
  have hC : 0 ≤ m.η * D + (b + v + 2 * t) := add_nonneg (mul_nonneg hη.le hD) hB
  have hgl : ∀ x, 0 ≤ W.gridLow m r Vbar x := fun x => Real.rpow_nonneg zero_le_two _
  have hl : ∀ x, 0 ≤ W.wideLow m Vbar x := fun x => Real.rpow_nonneg zero_le_two _
  have hg0 : ∀ x, 0 ≤ W.gridVL m r Vbar VLbar x := le_gridVL hW hωr hv.keeps
    (fun x => by rw [mul_zero]; exact hgl x) fun x => (h0 x).le
  induction hk : W.rank x using Nat.strong_induction_on generalizing x' x with
  | _ n ih =>
    by_cases hx : x ∈ W.terminal
    · rw [wideVL_end hW.fits _ _ hx, gridVL_end W m r Vbar VLbar ((hv.end_iff hn).2 hx)]
      exact (hVLb x' x hn hx).mono (h0 _).le (h0 _).le
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hC))
    · have hx' : x' ∉ W.terminal := fun h' => hx ((hv.end_iff hn).1 h')
      rw [wideVL_move hW.fits _ _ hx, gridVL_move hW.fits m hv.keeps Vbar VLbar hx']
      refine upto_sum _ fun o _ => ?_
      obtain ⟨M', hM'⟩ := (r.map fun y =>
        W.gridVL m r Vbar VLbar (W.next x' y)).exists_forall_norm_le
      have hin : ∀ z, 0 ≤ W.robot x o * (W.move o x z * (stayExp m.ωr (W.dur o x z) *
          W.wideLow m Vbar x + expFactor m.ωr (W.dur o x z) *
            W.wideVL m Vbar VLbar (W.next x z))) := fun z =>
        mul_nonneg (hW.robot_nonneg x o) (mul_nonneg (hW.move_nonneg o x z) (add_nonneg
          (mul_nonneg (stayExp_nonneg hωr (hW.dur_nonneg o x z)) (hl x))
            (mul_nonneg (expFactor_pos _ _).le (hc.le.trans (hcV _)))))
      unfold gridStay withStay
      rw [← integral_const_mul, ← integral_const_mul,
        ← sub_add_cancel (m.η * e + n * (m.η * D + (b + v + 2 * t))) v]
      refine upto_integral_vol (hv.vol hn hx) ((integrable_stay hW m o x' _ r.measurable
        (r.map fun y => W.gridVL m r Vbar VLbar (W.next x' y)).measurable hM').const_mul _)
          ((integrable_stay hW m o x _ measurable_id (ht.meas.comp (hW.lands.next_meas x))
            fun z => hM _).const_mul _) hin (Eventually.of_forall fun z => ?_)
      show Upto _ (W.robot x' o * (W.move o x' z * (stayExp m.ωr (W.dur o x' (r z)) * _ +
        expFactor m.ωr (W.dur o x' (r z)) * W.gridVL m r Vbar VLbar (W.next x' (r z)))))
          (W.robot x o * (W.move o x z * (stayExp m.ωr (W.dur o x z) * _ +
            expFactor m.ωr (W.dur o x z) * W.wideVL m Vbar VLbar (W.next x z))))
      rcases lt_or_ge (W.rank (W.next x z)) (W.rank x) with hzx | hzx
      · have h3 := ih (W.rank (W.next x z)) (by rw [← hk]; exact hzx) (hv.step hn z) rfl
        have h2 := hlow hn
        rw [hk] at h2
        have h4 : ((W.rank (W.next x z) : ℕ) : ℝ) + 1 ≤ n := by
          rw [← hk]
          exact_mod_cast hzx
        have h6 : (1 : ℝ) ≤ n :=
          le_trans (by linarith [Nat.cast_nonneg (α := ℝ) (W.rank (W.next x z))]) h4
        have h7 := mul_le_mul_of_nonneg_right h6 hB
        have h8 := mul_le_mul_of_nonneg_right h4 hC
        have h9 := mul_nonneg hη.le hD
        rw [← mul_assoc, ← mul_assoc]
        have h5 := ((hv.dur_land o x' z).trans hωr.le (hv.dur_start hn o z)).stay hωr (hgl x')
          (hg0 (W.next x' (r z)))
        have hst := stayExp_nonneg hωr (hW.dur_nonneg o x z)
        have hex := (expFactor_pos m.ωr (W.dur o x z)).le
        have hst' := stayExp_nonneg hωr (hW.dur_nonneg o x' (r z))
        have hex' := (expFactor_pos m.ωr (W.dur o x' (r z))).le
        have hV0 := hc.le.trans (hcV (W.next x z))
        have h10 := (hv.act hn hx o z).mul (h5.trans
          (((h2.mono (d := m.η * e + n * (m.η * D + (b + v + 2 * t)) - (b + v + 2 * t))
            (hgl x') (hl x) (by nlinarith)).const_mul hst).add ((h3.mono (hg0 _) hV0
              (by nlinarith)).const_mul hex)))
          (mul_nonneg (hW.robot_nonneg x' o) (hW.move_nonneg o x' z))
          (mul_nonneg (hW.robot_nonneg x o) (hW.move_nonneg o x z))
          (add_nonneg (mul_nonneg hst' (hgl x')) (mul_nonneg hex' (hg0 _)))
          (add_nonneg (mul_nonneg hst (hl x)) (mul_nonneg hex hV0))
        convert h10 using 1
        ring
      · have h2 : W.rank x' ≤ W.rank (W.next x' z) := by
          rw [hv.rank_eq hn, ← hv.keeps x' z, hv.rank_next hn z]
          exact hzx
        rw [hW.move_rank o x hx z hzx, hW.move_rank o x' hx' z h2, zero_mul, zero_mul, mul_zero,
          mul_zero]
        exact upto_zero_zero _

/-- **The error of long-term power on a grid**: at most `e` bits, and `a + s + v/ζ + (b + v + 2t)/η`
bits for each move that is left.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `r`, `near`, `a`, `s`, `v`, `b`, `t`,
  `m`, `x'`, `x`, `[Fintype A]`, `Vbar`, `e`, `VLbar`, `hW`, `hv`, `hζ`, `hξ`, `hη`, `hp`, `hωr`,
  `hV`, `h1`, `he`, `hVb`, `hVL`, `h0`, `hVLb`, `hn`: as in `gridVL_upto`
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[FirstCountableTopology S]`: the states form a
  compact space, and each state has a countable basis of neighbourhoods
* `[MeasurableSpace S]`, `[OpensMeasurableSpace S]`: open sets of states are measurable
* `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`: the ways to aim form a compact space
  with at least one point
* `[BorelSpace Y]`, `[MeasurableSingletonClass Y]`: the measurable sets of landings are the Borel
  sets, and single landings are measurable
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one

The result is a bound. -/
theorem gridL_error (hW : W.Ok) (hv : W.Varies r near m.ωr a s v b t) (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp : 0 < m.p₀) (hωr : 0 < m.ωr) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (he : 0 ≤ e)
    (hVb : ∀ h x' x, near x' x → x ∈ W.terminal → Upto (m.ζ * e) (Vbar h x') (Vbar h x))
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hVLb : ∀ x' x, near x' x → x ∈ W.terminal → Upto (m.η * e) (VLbar x') (VLbar x))
    [Nonempty Ar] (hn : near x' x) :
    |(W.gridHier r).metricL m (gridBar Vbar) (gridBarL VLbar) (gridAt x') - W.wideL m Vbar VLbar x|
      ≤ e + W.rank x * (a + s + v / m.ζ + (b + v + 2 * t) / m.η) := by
  obtain ⟨-, c, hc, hcV⟩ := tame_wideVL hW hζ hp hωr hV h1 hVL h0
  have h2 := gridVL_upto hW hv hζ hξ hη hp hωr hV h1 he hVb hVL h0 hVLb hn
  have h3 := hc.trans_le (hcV x)
  have h4 : 0 < W.gridVL m r Vbar VLbar x' :=
    pos_of_mul_pos_right (h3.trans_le h2.2) (Real.rpow_nonneg zero_le_two _)
  refine (levelL_upto hη h4 h3).2 ?_
  have e2 : m.η * (e + W.rank x * (a + s + v / m.ζ + (b + v + 2 * t) / m.η)) =
      m.η * e + W.rank x * (m.η * (a + s + v / m.ζ) + (b + v + 2 * t)) := by
    rw [mul_add, mul_left_comm, mul_add m.η (a + s + v / m.ζ), mul_div_cancel₀ _ hη.ne']
  rwa [e2]

/-- **The error of the robot's soft rule on a grid**: a factor of at most `2β` times as many bits as
long-term power is off by.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideModel` (all but the instance
  implicit)
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[FirstCountableTopology S]`: the states form a
  compact space, and each state has a countable basis of neighbourhoods
* `[MeasurableSpace S]`, `[OpensMeasurableSpace S]`: open sets of states are measurable
* `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`: the ways to aim form a compact space
  with at least one point
* `[BorelSpace Y]`, `[MeasurableSingletonClass Y]`: the measurable sets of landings are the Borel
  sets, and single landings are measurable
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `W`: the model (implicit)
* `r`: the grid (implicit)
* `near`: which states are near to each other (implicit)
* `a`, `s`, `v`, `b`, `t`, `hv`: the data vary by at most as many bits as in `Varies`
* `m`: the parameters of the metric (implicit)
* `x`: the state (implicit)
* `[Fintype A]`: finitely many own actions
* `Vbar`: the counts where the model ends (implicit)
* `e`, `he`, `hVb`: where the model ends, the powers at near states differ by at most `e` bits
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `hW`: the conditions on the data
* `hζ`: `ζ` is positive
* `hξ`: `ξ` is positive
* `hη`: `η` is positive
* `hβ`: `β` is not negative
* `hp`: the reference chance `p₀` is positive
* `hωr`: the robot's discount rate is positive
* `hV`: the counts where the model ends are continuous
* `h1`: the counts where the model ends are at least 1
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: the numbers of long-term power where the model ends are positive
* `hVLb`: so do the numbers of long-term power
* `hx`: the model goes on there
* `c`: the robot's action

The result is an equality up to a factor. -/
theorem gridPi_upto (hW : W.Ok) (hv : W.Varies r near m.ωr a s v b t) (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hβ : 0 ≤ m.β) (hp : 0 < m.p₀) (hωr : 0 < m.ωr) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (he : 0 ≤ e)
    (hVb : ∀ h x' x, near x' x → x ∈ W.terminal → Upto (m.ζ * e) (Vbar h x') (Vbar h x))
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hVLb : ∀ x' x, near x' x → x ∈ W.terminal → Upto (m.η * e) (VLbar x') (VLbar x))
    [Nonempty Ar] (hx : x ∉ W.terminal) (c : Ar) :
    Upto (2 * (m.β * (e + W.rank x * (a + s + v / m.ζ + (b + v + 2 * t) / m.η))))
      ((W.gridHier r).metricPi m (gridBar Vbar) (gridBarL VLbar) (gridAt x) c)
        (W.widePi m Vbar VLbar x c) := by
  obtain ⟨ht, d, hd, hdV⟩ := tame_wideVL hW hζ hp hωr hV h1 hVL h0
  obtain ⟨M, hM⟩ := ht.bdd
  have hD : 0 ≤ a + s + v / m.ζ := add_nonneg (add_nonneg hv.land_nonneg hv.start_nonneg)
    (div_nonneg hv.vol_nonneg hζ.le)
  have hB : 0 ≤ b + v + 2 * t := add_nonneg (add_nonneg hv.act_nonneg hv.vol_nonneg)
    (mul_nonneg zero_le_two hv.dur_nonneg)
  have hC : 0 ≤ m.η * (a + s + v / m.ζ) + (b + v + 2 * t) := add_nonneg (mul_nonneg hη.le hD) hB
  have hg0 : ∀ x, 0 ≤ W.gridVL m r Vbar VLbar x := le_gridVL hW hωr hv.keeps
    (fun x => by rw [mul_zero]; exact Real.rpow_nonneg zero_le_two _) fun x => (h0 x).le
  obtain ⟨M', hM'⟩ := (r.map fun y =>
    W.gridVL m r Vbar VLbar (W.next x y)).exists_forall_norm_le
  refine softRule_upto hβ (Q := fun c => levelL m.η ((W.gridHier r).afterLow
    ((W.gridHier r).metricVL m (gridBar Vbar) (gridBarL VLbar)) c (gridAt x)))
      (Q' := W.wideQ m Vbar VLbar x) (fun o _ => ?_) (Finset.mem_univ c)
  have h2 : Upto (m.η * e + W.rank x * (m.η * (a + s + v / m.ζ) + (b + v + 2 * t)))
      (∫ z, W.move o x z * W.gridVL m r Vbar VLbar (W.next x (r z)) ∂W.vol x)
        (∫ z, W.move o x z * W.wideVL m Vbar VLbar (W.next x z) ∂W.vol x) := by
    refine upto_integral (integrable_move_mul hW o x
      (r.map fun y => W.gridVL m r Vbar VLbar (W.next x y)).measurable hM')
        (integrable_move_mul hW o x (ht.meas.comp (hW.lands.next_meas x)) fun z => hM _)
          (Eventually.of_forall fun z => ?_)
    rcases lt_or_ge (W.rank (W.next x z)) (W.rank x) with hzx | hzx
    · refine Upto.const_mul ?_ (hW.move_nonneg o x z)
      refine (gridVL_upto hW hv hζ hξ hη hp hωr hV h1 he hVb hVL h0 hVLb
        (hv.step (hv.refl x) z)).mono (hg0 _) (hd.le.trans (hdV _)) ?_
      have h4 : ((W.rank (W.next x z) : ℕ) : ℝ) ≤ W.rank x := by exact_mod_cast hzx.le
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h4 hC)
    · rw [hW.move_rank o x hx z hzx, zero_mul, zero_mul]
      exact upto_zero_zero _
  have h3 : 0 < ∫ z, W.move o x z * W.wideVL m Vbar VLbar (W.next x z) ∂W.vol x :=
    hd.trans_le (le_mean_move hW o hx (ht.meas.comp (hW.lands.next_meas x)) (fun z => hM _)
      fun z _ => hdV _)
  have h4 : 0 < ∫ z, W.move o x z * W.gridVL m r Vbar VLbar (W.next x (r z)) ∂W.vol x :=
    pos_of_mul_pos_right (h3.trans_le h2.2) (Real.rpow_nonneg zero_le_two _)
  simp only [gridAfter_eq hW.fits m hv.keeps]
  refine (levelL_upto hη h4 h3).2 ?_
  have e2 : m.η * (e + W.rank x * (a + s + v / m.ζ + (b + v + 2 * t) / m.η)) =
      m.η * e + W.rank x * (m.η * (a + s + v / m.ζ) + (b + v + 2 * t)) := by
    rw [mul_add, mul_left_comm, mul_add m.η (a + s + v / m.ζ), mul_div_cancel₀ _ hη.ne']
  rwa [e2]

end Counts

/-! ## The size of the cells -/

/-- Two states at a distance of at most `δ`, with the same rank, of which both end the model or
none.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `[PseudoMetricSpace S]`, `δ`, `x'`, `x`: as
  in `upto_of_dist`
* `W`: the model

The result is a proposition. -/
def Near [PseudoMetricSpace S] (W : WideModel H A Ar J S Y) (δ : ℝ) (x' x : S) : Prop :=
  dist x' x ≤ δ ∧ W.rank x' = W.rank x ∧ (x' ∈ W.terminal ↔ x ∈ W.terminal)

omit [Fintype Ar] [Fintype A] in
/-- **The variation within small cells.** Let every landing be at most `δ` away from the point of
its cell, and let states at a distance of at most `δ` lead to such states. If the logarithms to base
2 of the densities change by at most `K` per unit of distance with the landing, the densities and
the volumes by at most `K'`, `K''` and `k` with the start, and the durations by at most `T` bits per
unit of distance, then the data vary by at most `2Kδ`, `K'δ`, `kδ`, `K''δ` and `Tδ` bits.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideModel` (all but the instance
  implicit)
* `W`: the model (implicit)
* `r`: the grid (implicit)
* `ω`: the discount rate for which the durations are compared (implicit)
* `[PseudoMetricSpace S]`: the distances between states
* `[PseudoMetricSpace Y]`: the distances between landings
* `δ`, `hδ`, `hδ0`: a bound of the distance between a landing and the point of its cell
* `K`, `K'`, `K''`, `T`, `hK`, `hK'`, `hK''`, `hT`: how much the logarithms of the data change per
  unit of distance; none is negative
* `k`, `hk`: the same for the volumes
* `hstep`: near states and the two landings lead to near states
* `hpos`, `hact`: the densities are not negative
* `hland`: the change of the density for people with the landing
* `hstart`, `hstart'`: the change of the densities for people and for the robot with the start
* `hvol`: the change of the volumes with the start
* `hd`, `hd'`: the change of the durations with the landing and with the start

The result is a bound of how much the data vary. -/
theorem varies_of_dist [PseudoMetricSpace S] [PseudoMetricSpace Y] {δ K K' K'' k T : ℝ}
    (hδ : ∀ z, dist (r z) z ≤ δ) (hK : 0 ≤ K) (hK' : 0 ≤ K') (hK'' : 0 ≤ K'') (hk : 0 ≤ k)
    (hT : 0 ≤ T) (hδ0 : 0 ≤ δ)
    (hstep : ∀ {x' x}, W.Near δ x' x → ∀ z, W.Near δ (W.next x' (r z)) (W.next x z))
    (hpos : ∀ h o j x y, 0 ≤ W.aim h o j x y) (hact : ∀ x c y, 0 ≤ W.robot x c * W.move c x y)
    (hland : ∀ h o j x z z', W.rank (W.next x z) = W.rank (W.next x z') →
      W.aim h o j x z ≤ 2 ^ (K * dist z z') * W.aim h o j x z')
    (hstart : ∀ h o j x x' y, W.rank x = W.rank x' →
      W.aim h o j x y ≤ 2 ^ (K' * dist x x') * W.aim h o j x' y)
    (hvol : ∀ x' x, W.rank x' = W.rank x → NearVol (k * dist x' x) (W.vol x') (W.vol x))
    (hstart' : ∀ c x x' y, W.rank x = W.rank x' → W.robot x c * W.move c x y ≤
      2 ^ (K'' * dist x x') * (W.robot x' c * W.move c x' y))
    (hd : ∀ c x y, NearDur ω (T * δ) (W.dur c x (r y)) (W.dur c x y))
    (hd' : ∀ {x' x}, W.Near δ x' x → ∀ c y, NearDur ω (T * δ) (W.dur c x' y) (W.dur c x y)) :
    W.Varies r (W.Near δ) ω (2 * K * δ) (K' * δ) (k * δ) (K'' * δ) (T * δ) where
  land_nonneg := mul_nonneg (mul_nonneg zero_le_two hK) hδ0
  start_nonneg := mul_nonneg hK' hδ0
  vol_nonneg := mul_nonneg hk hδ0
  act_nonneg := mul_nonneg hK'' hδ0
  dur_nonneg := mul_nonneg hT hδ0
  refl x := ⟨by rwa [dist_self], rfl, Iff.rfl⟩
  step := hstep
  rank_eq hn := hn.2.1
  end_iff hn := hn.2.2
  land h o j x z z' hz := by
    have h1 : dist z z' ≤ 2 * δ := (dist_triangle z (r z) z').trans ((add_le_add
      (by rw [dist_comm]; exact hδ z) (by rw [hz]; exact hδ z')).trans_eq (two_mul δ).symm)
    have hx : W.Near δ x x := ⟨by rwa [dist_self], rfl, Iff.rfl⟩
    have h2 : W.rank (W.next x z) = W.rank (W.next x z') := by
      rw [← (hstep hx z).2.1, hz, (hstep hx z').2.1]
    have h3 := (upto_of_dist hK h1 (hpos h o j x) (hland h o j x z z' h2)
      (hland h o j x z' z h2.symm)).1
    rwa [mul_left_comm, ← mul_assoc] at h3
  start {x' x} hn _ h o j y := upto_of_dist hK' hn.1 (fun x => hpos h o j x y)
    (hstart h o j x' x y hn.2.1) (hstart h o j x x' y hn.2.1.symm)
  vol {x' x} hn _ := (hvol x' x hn.2.1).mono (mul_le_mul_of_nonneg_left hn.1 hk)
  act {x' x} hn _ c y := upto_of_dist hK'' hn.1 (fun x => hact x c y) (hstart' c x' x y hn.2.1)
    (hstart' c x x' y hn.2.1.symm)
  dur_land := hd
  dur_start hn := hd' hn

end WideModel
end SafeAgents

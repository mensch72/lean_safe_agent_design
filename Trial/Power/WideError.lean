import Trial.Power.RoughNumbers
import Trial.Power.WideGridLow

/-!
# How near the metric on a grid is to that on a continuum

`WideGridLimit.lean` and `WideGridLow.lean` show that the metric on ever finer grids tends to the
one on a continuum of states. Here is how far off a given grid is, in bits. The robot's behaviour is
given.

What counts is how much the data vary within a cell (`WideModel.Varies`): the density of what people
can reach by at most `a` bits with the landing and by at most `s` bits with the start, the density
of the robot's actions and their outcomes by at most `b` bits with the start, and the durations by
at most `t` bits. Two numbers differ by at most `e` bits if neither is more than `2 ^ e` times the
other (`Rough.Upto`). If at most `n` moves are left,

* each person's power and the power of all are off by at most `n (a + s)` bits (`gridI_error`,
  `gridP_error`),
* long-term power by at most `n (a + s + (b + 2t)/η)` bits (`gridL_error`), and
* each probability of the soft rule for these values by a factor of at most `2β` times as many bits
  (`gridPi_upto`).

So the errors of the single moves add up, and nothing depends on the number of cells or of persons,
on `p₀`, `ζ` or `ξ`. If the logarithms of the data have bounded slopes, and if no state is further
than `δ` from the point of its cell, the variation is proportional to `δ` (`varies_of_dist`): half
as large cells halve the bound. `WideSteerError.lean` has an example with numbers.

Two conditions are part of this. A cell lies either wholly among the states where the model ends or
wholly outside of them. And a density that is 0 at one point of a cell is 0 in the whole cell: else
the grid puts chance where there is none, and no bound of this kind holds
(`notes/weighted-metric.md`, Section 7.4).
-/

namespace SafeAgents

open MeasureTheory Filter Set WideGrid Rough

namespace Rough

/-- Integrals of functions that agree up to a factor agree up to this factor.

* `S`: the space (implicit)
* `[MeasurableSpace S]`: the sets that have a measure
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

/-- **Two durations that are nearly the same**, up to `t` bits, both as lengths and in the discount
at the rate `ω`: `d` and `d'` differ by a factor of at most `2 ^ t`, and `ω |d − d'| ≤ t ln 2`.

* `ω`: the discount rate
* `t`: the error of the durations in bits
* `d`, `d'`: the two durations

The result is a proposition. -/
def NearDur (ω t d d' : ℝ) : Prop := Upto t d d' ∧ ω * |d - d'| ≤ t * Real.log 2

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

* `S`, `[PseudoMetricSpace S]`: the space, with its distances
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

variable {H A Ar J S : Type} [MeasurableSpace S] {W : WideModel H A Ar J S} [Fintype Ar]

/-- **How much the data vary within the cells of a grid**, in bits.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideModel` (all but the instance implicit)
* `W`: the model
* `r`: the grid: each state is replaced by the point of its cell
* `ω`: the discount rate for which the durations are compared
* `a`, `s`, `b`, `t`: how many bits the data vary by: the densities for people with the landing and
  with the start, those for the robot with the start, and the durations

The result is a proposition, the conjunction of the fields. -/
structure Varies (W : WideModel H A Ar J S) (r : SimpleFunc S S) (ω a s b t : ℝ) : Prop where
  /-- the bounds are not negative -/
  land_nonneg : 0 ≤ a
  /-- the bounds are not negative -/
  start_nonneg : 0 ≤ s
  /-- the bounds are not negative -/
  act_nonneg : 0 ≤ b
  /-- the bounds are not negative -/
  dur_nonneg : 0 ≤ t
  /-- the point of a cell has the rank of the cell's states -/
  rank_eq : ∀ z, W.rank (r z) = W.rank z
  /-- the model ends at the point of a cell exactly if it ends at the cell's states -/
  end_iff : ∀ z, r z ∈ W.terminal ↔ z ∈ W.terminal
  /-- the density of what people can reach varies by at most `a` bits with the landing -/
  land : ∀ h o j x z z', r z = r z' → W.aim h o j x z ≤ 2 ^ a * W.aim h o j x z'
  /-- and by at most `s` bits with the start -/
  start : ∀ h o j, ∀ x ∉ W.terminal, ∀ y, Upto s (W.aim h o j (r x) y) (W.aim h o j x y)
  /-- the density of the robot's actions and of where they lead varies by at most `b` bits with the
  start -/
  act : ∀ x ∉ W.terminal, ∀ c y,
    Upto b (W.robot (r x) c * W.move c (r x) y) (W.robot x c * W.move c x y)
  /-- the durations vary by at most `t` bits with the landing -/
  dur_land : ∀ c x y, NearDur ω t (W.dur c x (r y)) (W.dur c x y)
  /-- the durations vary by at most `t` bits with the start -/
  dur_start : ∀ c x y, NearDur ω t (W.dur c (r x) y) (W.dur c x y)

variable {r : SimpleFunc S S} {ω a s b t : ℝ} {m : MetricPar}

/-- The chance of a cell divided by its volume is the greatest density at each of its points, up to
the variation within the cell.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideModel` (all but the instance implicit)
* `W`: the model (implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `r`: the grid (implicit)
* `a`: the data vary within the cells by at most as many bits as in `Varies` (implicit)
* `[MeasurableSingletonClass S]`: single states are measurable
* `hW`: the conditions at each state
* `hl`: the density for people varies by at most `a` bits with the landing
* `h`: the player
* `o`: the own action, or none
* `x`: the state
* `z`: the landing (implicit)
* `hz`: its cell has a volume

The result is an equality up to a factor. -/
theorem cellChance_upto [MeasurableSingletonClass S] (hW : W.Fits)
    (hl : ∀ h o j x z z', r z = r z' → W.aim h o j x z ≤ 2 ^ a * W.aim h o j x z') (h : H)
    (o : Option A) (x : S) {z : S} (hz : W.vol.real (r ⁻¹' {r z}) ≠ 0) :
    Upto a (W.cellChance r h o x (r z) / W.vol.real (r ⁻¹' {r z})) (W.reach h o x z) := by
  have := hW.vol_fin
  set c := W.vol.real (r ⁻¹' {r z}) with hc
  have hc0 : 0 < c := lt_of_le_of_ne measureReal_nonneg (Ne.symm hz)
  have hm : MeasurableSet (r ⁻¹' {r z}) := r.measurableSet_fiber (r z)
  have h1 : ∀ j, Upto a (∫ z' in r ⁻¹' {r z}, W.aim h o j x z' ∂W.vol)
      (W.aim h o j x z * c) := fun j => by
    have e : W.aim h o j x z * c = ∫ _ in r ⁻¹' {r z}, W.aim h o j x z ∂W.vol := by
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

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `r`, `a`,
  `[MeasurableSingletonClass S]`, `hW`, `hl`, `h`, `x`, `z`, `hz`: as in `cellChance_upto`
* `m`: the parameters of the metric (implicit)
* `[Fintype A]`: finitely many own actions
* `hζ`: `ζ` is positive
* `hp`: the reference chance `p₀` is positive

The result is an equality up to a factor. -/
theorem gridDens_upto [MeasurableSingletonClass S] (hW : W.Fits)
    (hl : ∀ h o j x z z', r z = r z' → W.aim h o j x z ≤ 2 ^ a * W.aim h o j x z')
    (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (h : H) (x : S) {z : S}
    (hz : W.vol.real (r ⁻¹' {r z}) ≠ 0) :
    Upto (m.ζ * a) (W.gridDens m r h x z) (W.countDens m h x z) :=
  upto_sum _ fun o _ => ((cellChance_upto hW hl h o x hz).rpow
    (div_nonneg (cellChance_nonneg hW r h o x _) measureReal_nonneg) (reach_nonneg hW h o x z)
      hζ.le).const_mul (weight_nonneg hW hp h o)

/-- What a landing adds per volume varies with the start by at most `ζ s` bits.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `r`, `ω`, `a`, `s`, `b`, `t`: as in `Varies`
* `[Fintype Ar]`: finitely many actions of the robot
* `m`: the parameters of the metric (implicit)
* `[Fintype A]`: finitely many own actions
* `hW`: the conditions at each state
* `hv`: the data vary within the cells by at most as many bits as in `Varies`
* `hζ`: `ζ` is positive
* `hp`: the reference chance `p₀` is positive
* `h`: the player
* `x`: the state (implicit)
* `hx`: the model goes on there
* `y`: the landing

The result is an equality up to a factor. -/
theorem countDens_start (hW : W.Fits) (hv : W.Varies r ω a s b t) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (h : H) {x : S} (hx : x ∉ W.terminal) (y : S) :
    Upto (m.ζ * s) (W.countDens m h (r x) y) (W.countDens m h x y) :=
  upto_sum _ fun o _ => ((upto_iSup (fun j => hW.aim_nonneg h o j (r x) y)
    (fun j => hW.aim_nonneg h o j x y) fun j => hv.start h o j x hx y).rpow
      (reach_nonneg hW h o (r x) y) (reach_nonneg hW h o x y) hζ.le).const_mul
        (weight_nonneg hW hp h o)

section Counts

variable [TopologicalSpace J] [CompactSpace J] [Nonempty J] [PseudoMetricSpace S] [CompactSpace S]
  [BorelSpace S] [MeasurableSingletonClass S] {Vbar : H → S → ℝ}

/-- The counts on the continuum are tame.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`,
  `[MeasurableSingletonClass S]`, `h`: as in `cellChance_upto`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `m`: the parameters of the metric (implicit)
* `[Fintype A]`: finitely many own actions
* `[TopologicalSpace J]`: nearness of ways to aim
* `[CompactSpace J]`: the ways to aim form a compact space
* `[Nonempty J]`: there is a way to aim
* `[BorelSpace S]`: the measurable sets are the Borel sets
* `Vbar`: the counts where the model ends (implicit)
* `hW`: the conditions on the data
* `hζ`: `ζ` is positive
* `hp`: the reference chance `p₀` is positive
* `hV`: the counts where the model ends are continuous

The result is a tame function. -/
theorem tame_wideV (hW : W.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hV : ∀ h, Continuous (Vbar h))
    (h : H) : Tame (frontier W.terminal) (W.wideV m Vbar h) := by
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨⟨0, fun x => hS.elim x⟩, measurable_of_empty _, fun x => hS.elim x⟩
  · exact (tendsto_gridV (l := (⊥ : Filter Unit))
      (r := fun _ => SimpleFunc.const S (Classical.arbitrary S)) hW hζ hp
        (fun _ _ => eventually_bot) hV h).1

/-- What the landings add to a count is integrable.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`,
  `[MeasurableSingletonClass S]`, `h`, `x`: as in `cellChance_upto`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `m`: the parameters of the metric (implicit)
* `[Fintype A]`: finitely many own actions
* `[TopologicalSpace J]`: nearness of ways to aim
* `[CompactSpace J]`: the ways to aim form a compact space
* `[Nonempty J]`: there is a way to aim
* `[BorelSpace S]`: the measurable sets are the Borel sets
* `Vbar`: the counts where the model ends (implicit)
* `hW`: the conditions on the data
* `hζ`: `ζ` is positive
* `hp`: the reference chance `p₀` is positive
* `hV`: the counts where the model ends are continuous

The result is an integrability. -/
theorem integrable_count (hW : W.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hV : ∀ h, Continuous (Vbar h)) (h : H) (x : S) :
    Integrable (fun z => W.countDens m h x z * W.wideV m Vbar h z) W.vol := by
  have := hW.vol_fin
  have ht := tame_wideV hW hζ hp hV h
  obtain ⟨M, hM⟩ := ht.bdd
  obtain ⟨B, hB⟩ := exists_countDens_le (m := m) hW hζ h
  refine Integrable.of_bound (((continuous_countDens hW hζ h).comp (f := fun y => (x, y))
    (continuous_const.prodMk continuous_id)).measurable.mul ht.meas).aestronglyMeasurable
      (|B| * |M|) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul ((hB x z).trans (le_abs_self B)) ((hM z).trans (le_abs_self M)) (abs_nonneg _)
    (abs_nonneg _)

omit [TopologicalSpace J] [CompactSpace J] [Nonempty J] [PseudoMetricSpace S] [CompactSpace S]
  [BorelSpace S] [MeasurableSingletonClass S] [Fintype A] [Fintype Ar] in
/-- A function of the point of the cell is integrable.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideModel` (all but the instance implicit)
* `W`: the model (implicit)
* `hv`: the measure of the states is finite
* `r`: the grid
* `F`: a function of the points of the grid

The result is an integrability. -/
theorem integrable_cell (hv : IsFiniteMeasure W.vol) (r : SimpleFunc S S) (F : S → ℝ) :
    Integrable (fun z => F (r z)) W.vol :=
  (r.map F).integrable_of_isFiniteMeasure

/-- **How much the counts vary within a cell**: by at most `ζ s` bits.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `r`, `ω`, `a`, `s`, `b`, `t`: as in `Varies`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `[Fintype Ar]`: finitely many actions of the robot
* `m`: the parameters of the metric (implicit)
* `[Fintype A]`: finitely many own actions
* `[TopologicalSpace J]`: nearness of ways to aim
* `[CompactSpace J]`: the ways to aim form a compact space
* `[Nonempty J]`: there is a way to aim
* `[BorelSpace S]`: the measurable sets are the Borel sets
* `[MeasurableSingletonClass S]`: single states are measurable
* `Vbar`: the counts where the model ends (implicit)
* `hW`: the conditions on the data
* `hv`: the data vary within the cells by at most as many bits as in `Varies`
* `hζ`: `ζ` is positive
* `hp`: the reference chance `p₀` is positive
* `hV`: the counts where the model ends are continuous
* `h1`: the counts where the model ends are at least 1
* `hVb`: the counts where the model ends vary within the cells by at most `ζ s` bits
* `h`: the player
* `x`: the state

The result is an equality up to a factor. -/
theorem wideV_start (hW : W.Ok) (hv : W.Varies r ω a s b t) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVb : ∀ h, ∀ x ∈ W.terminal, Upto (m.ζ * s) (Vbar h (r x)) (Vbar h x)) (h : H) (x : S) :
    Upto (m.ζ * s) (W.wideV m Vbar h (r x)) (W.wideV m Vbar h x) := by
  by_cases hx : x ∈ W.terminal
  · rw [wideV_end hW.fits hζ _ _ hx, wideV_end hW.fits hζ _ _ ((hv.end_iff x).2 hx)]
    exact hVb h x hx
  · rw [wideV_move hW.fits hζ _ _ hx, wideV_move hW.fits hζ _ _ fun h' => hx ((hv.end_iff x).1 h')]
    refine (upto_self (mul_nonneg hζ.le hv.start_nonneg) zero_le_one).add (upto_integral
      (integrable_count hW hζ hp hV h _) (integrable_count hW hζ hp hV h _)
        (Eventually.of_forall fun y => ?_))
    have h2 := (countDens_start (m := m) hW.fits hv hζ hp h hx y).const_mul
      (zero_le_one.trans (one_le_wideV hW.fits hζ hp h1 h y))
    simpa only [mul_comm (W.wideV m Vbar h y)] using h2

/-- **The error of the counts on a grid**: at most `ζ (a + s)` bits for each move that is left.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideModel` (all but the instance implicit)
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `W`: the model (implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `r`: the grid (implicit)
* `ω`, `a`, `s`, `b`, `t`, `hv`: the data vary within the cells by at most as many bits as in
  `Varies`
* `m`: the parameters of the metric (implicit)
* `[Fintype A]`: finitely many own actions
* `[TopologicalSpace J]`: nearness of ways to aim
* `[CompactSpace J]`: the ways to aim form a compact space
* `[Nonempty J]`: there is a way to aim
* `[BorelSpace S]`: the measurable sets are the Borel sets
* `[MeasurableSingletonClass S]`: single states are measurable
* `Vbar`: the counts where the model ends (implicit)
* `hW`: the conditions on the data
* `hζ`: `ζ` is positive
* `hp`: the reference chance `p₀` is positive
* `hV`: the counts where the model ends are continuous
* `h1`: the counts where the model ends are at least 1
* `hVb`: the counts where the model ends vary within the cells by at most `ζ s` bits
* `[Nonempty Ar]`: the robot has an action
* `h`: the player
* `x`: the state

The result is an equality up to a factor. -/
theorem gridV_upto (hW : W.Ok) (hv : W.Varies r ω a s b t) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVb : ∀ h, ∀ x ∈ W.terminal, Upto (m.ζ * s) (Vbar h (r x)) (Vbar h x)) [Nonempty Ar] (h : H)
    (x : S) : Upto (m.ζ * (W.rank x * (a + s))) (W.gridV m r Vbar h x) (W.wideV m Vbar h x) := by
  have has : 0 ≤ a + s := add_nonneg hv.land_nonneg hv.start_nonneg
  have hvol := hW.vol_fin
  induction hn : W.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    have hn0 : 0 ≤ m.ζ * ((n : ℝ) * (a + s)) :=
      mul_nonneg hζ.le (mul_nonneg (Nat.cast_nonneg n) has)
    by_cases hx : x ∈ W.terminal
    · rw [wideV_end hW.fits hζ _ _ hx, gridV_eq hW.fits hζ hp hv.rank_eq, gridStep, ite_eq_left hx]
      exact upto_self hn0 (zero_le_one.trans (h1 h x))
    · rw [wideV_move hW.fits hζ _ _ hx, gridV_move hW.fits hζ hp hv.rank_eq Vbar h hx]
      refine (upto_self hn0 zero_le_one).add (upto_integral ?_
        (integrable_count hW hζ hp hV h _) ?_)
      · exact integrable_cell (W := W) hvol r fun y => (∑ o : Option A,
          (o.elim 1 (W.actW h) / m.p₀) ^ (1 - m.ζ) *
            (W.cellChance r h o x y / W.vol.real (r ⁻¹' {y})) ^ m.ζ) * W.gridV m r Vbar h y
      · filter_upwards [ae_cell_ne_zero W.vol r] with z hz
        rcases lt_or_ge (W.rank z) (W.rank x) with hzx | hzx
        · have h2 := gridDens_upto (m := m) hW.fits hv.land hζ hp h x hz
          have h3 := (ih (W.rank (r z)) (by rw [hv.rank_eq, ← hn]; exact hzx) (r z) rfl).trans
            (wideV_start hW hv hζ hp hV h1 hVb h z)
          have hg0 : 0 ≤ W.gridDens m r h x z := Finset.sum_nonneg fun o _ =>
            mul_nonneg (weight_nonneg hW.fits hp h o) (Real.rpow_nonneg
              (div_nonneg (cellChance_nonneg hW.fits r h o x _) measureReal_nonneg) _)
          have hgV := zero_le_one.trans (one_le_gridV (m := m) hW.fits hp r h1 h (r z))
          have hwV := zero_le_one.trans (one_le_wideV hW.fits hζ hp h1 h z)
          have hd0 := countDens_nonneg (m := m) hW.fits hp h x z
          refine (h2.mul h3 hg0 hd0 hgV hwV).mono (mul_nonneg hg0 hgV) (mul_nonneg hd0 hwV) ?_
          rw [hv.rank_eq]
          have h4 : ((W.rank z : ℕ) : ℝ) + 1 ≤ n := by
            rw [← hn]
            exact_mod_cast hzx
          have h5 : m.ζ * a + (m.ζ * ((W.rank z : ℝ) * (a + s)) + m.ζ * s) =
              m.ζ * (((W.rank z : ℝ) + 1) * (a + s)) := by ring
          rw [h5]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 has) hζ.le
        · rw [countDens_eq_zero hW.fits hζ h hx hzx, gridDens_eq_zero hW.fits hζ hv.rank_eq h hx
            (hzx.trans_eq (hv.rank_eq z).symm), zero_mul, zero_mul]
          exact upto_zero_zero _

/-! ## The powers -/

/-- **The error of each person's power on a grid**: at most `a + s` bits for each move that is left.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `r`, `ω`, `a`, `s`, `b`,
  `t`, `m`, `[Fintype A]`, `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`,
  `[BorelSpace S]`, `[MeasurableSingletonClass S]`, `Vbar`, `hW`, `hv`, `hζ`, `hp`, `hV`, `h1`,
  `hVb`, `[Nonempty Ar]`, `h`, `x`: as in `gridV_upto`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `[Fintype H]`: finitely many players

The result is a bound. -/
theorem gridI_error [Fintype H] (hW : W.Ok) (hv : W.Varies r ω a s b t) (hζ : 0 < m.ζ)
    (hp : 0 < m.p₀) (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVb : ∀ h, ∀ x ∈ W.terminal, Upto (m.ζ * s) (Vbar h (r x)) (Vbar h x)) [Nonempty Ar] (h : H)
    (x : S) : |(W.gridHier r).metricI m (Hierarchy.singleBar Vbar) h [⟨(), x⟩] - W.wideI m Vbar h x|
      ≤ W.rank x * (a + s) :=
  (levelI_upto hζ (one_pos.trans_le (one_le_gridV hW.fits hp r h1 h x))
    (one_pos.trans_le (one_le_wideV hW.fits hζ hp h1 h x))).2 (gridV_upto hW hv hζ hp hV h1 hVb h x)

/-- **The error of the power of all on a grid**: at most `a + s` bits for each move that is left.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `r`, `ω`, `a`, `s`, `b`,
  `t`, `m`, `[Fintype A]`, `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`,
  `[BorelSpace S]`, `[MeasurableSingletonClass S]`, `Vbar`, `hW`, `hv`, `hζ`, `hp`, `hV`, `h1`,
  `hVb`, `[Nonempty Ar]`, `x`: as in `gridV_upto`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `[Fintype H]`: finitely many players
* `[Nonempty H]`: there is a player
* `hξ`: `ξ` is positive

The result is a bound. -/
theorem gridP_error [Fintype H] [Nonempty H] (hW : W.Ok) (hv : W.Varies r ω a s b t) (hζ : 0 < m.ζ)
    (hξ : 0 < m.ξ) (hp : 0 < m.p₀) (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVb : ∀ h, ∀ x ∈ W.terminal, Upto (m.ζ * s) (Vbar h (r x)) (Vbar h x)) [Nonempty Ar] (x : S) :
    |(W.gridHier r).metricP m (Hierarchy.singleBar Vbar) [⟨(), x⟩] - W.wideP m Vbar x|
      ≤ W.rank x * (a + s) := by
  have h2 := levelP_upto (d := 0) hξ hW.humans_pos hW.humans_pos
    (fun h => gridI_error hW hv hζ hp hV h1 hVb h x)
    fun h => upto_self (mul_zero _).ge (hW.humans_pos h).le
  rw [zero_add] at h2
  exact h2

/-- The lack of power on a grid.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `r`, `ω`, `a`, `s`, `b`,
  `t`, `m`, `[Fintype A]`, `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`,
  `[BorelSpace S]`, `[MeasurableSingletonClass S]`, `Vbar`, `hW`, `hv`, `hζ`, `hp`, `hV`, `h1`,
  `hVb`, `[Nonempty Ar]`, `x`: as in `gridV_upto`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `[Fintype H]`: finitely many players
* `[Nonempty H]`: there is a player
* `hξ`: `ξ` is positive
* `hη`: `η` is positive

The result is an equality up to a factor. -/
theorem gridLow_upto [Fintype H] [Nonempty H] (hW : W.Ok) (hv : W.Varies r ω a s b t) (hζ : 0 < m.ζ)
    (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : 0 < m.p₀) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVb : ∀ h, ∀ x ∈ W.terminal, Upto (m.ζ * s) (Vbar h (r x)) (Vbar h x)) [Nonempty Ar] (x : S) :
    Upto (m.η * (W.rank x * (a + s))) (W.gridLow m r Vbar x) (W.wideLow m Vbar x) := by
  refine upto_two_rpow ?_
  rw [← neg_sub_neg, neg_neg, neg_neg, ← mul_sub, abs_mul, abs_of_pos hη, abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (gridP_error hW hv hζ hξ hp hV h1 hVb x) hη.le

/-- The lack of power varies within a cell by at most `η s` bits.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `r`, `ω`, `a`, `s`, `b`,
  `t`, `m`, `[Fintype A]`, `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`,
  `[BorelSpace S]`, `[MeasurableSingletonClass S]`, `Vbar`, `hW`, `hv`, `hζ`, `hp`, `hV`, `h1`,
  `hVb`, `x`: as in `gridV_upto`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `[Fintype H]`: finitely many players
* `[Nonempty H]`: there is a player
* `hξ`: `ξ` is positive
* `hη`: `η` is positive

The result is an equality up to a factor. -/
theorem wideLow_start [Fintype H] [Nonempty H] (hW : W.Ok) (hv : W.Varies r ω a s b t)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : 0 < m.p₀) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVb : ∀ h, ∀ x ∈ W.terminal, Upto (m.ζ * s) (Vbar h (r x)) (Vbar h x)) (x : S) :
    Upto (m.η * s) (W.wideLow m Vbar (r x)) (W.wideLow m Vbar x) := by
  have h2 := levelP_upto (d := 0) hξ hW.humans_pos hW.humans_pos
    (fun h => (levelI_upto hζ (one_pos.trans_le (one_le_wideV hW.fits hζ hp h1 h (r x)))
      (one_pos.trans_le (one_le_wideV hW.fits hζ hp h1 h x))).2
        (wideV_start hW hv hζ hp hV h1 hVb h x))
    fun h => upto_self (mul_zero _).ge (hW.humans_pos h).le
  rw [zero_add] at h2
  refine upto_two_rpow ?_
  rw [← neg_sub_neg, neg_neg, neg_neg, ← mul_sub, abs_mul, abs_of_pos hη, abs_sub_comm]
  exact mul_le_mul_of_nonneg_left h2 hη.le

/-! ## Long-term power -/

omit [Fintype A] [CompactSpace J] [Nonempty J] [MeasurableSingletonClass S] in
/-- What a stay and the time after it add to the count of powerlessness is integrable.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`,
  `[BorelSpace S]`, `hW`, `m`, `x`: as in `gridV_upto`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `c`: the robot's action
* `low`: the present powerlessness
* `p`, `hp`: the point at which the duration is read; it is measurable
* `w`, `hw`, `M`, `hM`: the later powerlessness; it is measurable and bounded

The result is an integrability. -/
theorem integrable_stay (hW : W.Ok) (m : MetricPar) (c : Ar) (x : S) (low : ℝ) {p : S → S}
    (hp : Measurable p) {w : S → ℝ} (hw : Measurable w) {M : ℝ} (hM : ∀ z, |w z| ≤ M) :
    Integrable (fun z => W.move c x z * (stayExp m.ωr (W.dur c x (p z)) * low +
      expFactor m.ωr (W.dur c x (p z)) * w z)) W.vol := by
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

omit [Fintype A] [CompactSpace J] [Nonempty J] [CompactSpace S] [BorelSpace S]
  [MeasurableSingletonClass S] in
/-- From a state where the model goes on some landing has a lower rank.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`,
  `[PseudoMetricSpace S]`, `hW`, `x`: as in `gridV_upto`
* `c`: the robot's action
* `hx`: the model goes on there

The result is the existence of such a state. -/
theorem exists_lower (hW : W.Ok) (c : Ar) {x : S} (hx : x ∉ W.terminal) :
    ∃ z, W.rank z < W.rank x := by
  by_contra h
  push Not at h
  have h1 := hW.move_prob c x hx
  rw [integral_congr_ae (g := fun _ => (0 : ℝ))
    (Eventually.of_forall fun z => hW.move_rank c x hx z (h z)), integral_zero] at h1
  exact zero_ne_one h1

variable [Fintype H] [Nonempty H] {VLbar : S → ℝ}

/-- The counts of powerlessness on the continuum are tame and stay away from 0.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `m`, `[Fintype A]`,
  `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`, `[BorelSpace S]`,
  `[MeasurableSingletonClass S]`, `Vbar`, `hW`, `hζ`, `hp`, `hV`, `h1`, `[Nonempty Ar]`: as in
  `gridV_upto`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `[Fintype H]`: finitely many players
* `[Nonempty H]`: there is a player
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `hωr`: the robot's discount rate is positive
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: the numbers of long-term power where the model ends are positive

The result is a tame function with a positive lower bound. -/
theorem tame_wideVL (hW : W.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar)
    (h0 : ∀ x, 0 < VLbar x) [Nonempty Ar] : Tame (frontier W.terminal) (W.wideVL m Vbar VLbar) ∧
      ∃ c, 0 < c ∧ ∀ x, c ≤ W.wideVL m Vbar VLbar x := by
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨⟨⟨0, fun x => hS.elim x⟩, measurable_of_empty _, fun x => hS.elim x⟩, 1, one_pos,
      fun x => hS.elim x⟩
  · refine ⟨(tendsto_gridVL (l := (⊥ : Filter Unit))
      (r := fun _ => SimpleFunc.const S (Classical.arbitrary S)) hW hζ hp
        (fun _ _ => eventually_bot) hV h1 hVL).1, ?_⟩
    obtain ⟨c, hc, -, h2, -⟩ := exists_le_VL (l := (⊥ : Filter Unit))
      (r := fun _ => SimpleFunc.const S (Classical.arbitrary S)) hW hζ hp hωr
        (fun _ _ => eventually_bot) hV h1 hVL h0
    exact ⟨c, hc, h2⟩

/-- **How much the counts of powerlessness vary within a cell**: by at most `η s + b + t` bits.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `r`, `a`, `s`, `b`, `t`,
  `m`, `[Fintype A]`, `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`, `[BorelSpace S]`,
  `[MeasurableSingletonClass S]`, `Vbar`, `hW`, `hζ`, `hp`, `hV`, `h1`, `hVb`, `[Nonempty Ar]`, `x`:
  as in `gridV_upto`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `[Fintype H]`: finitely many players
* `[Nonempty H]`: there is a player
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `hv`: the data vary within the cells by at most as many bits as in `Varies`
* `hξ`: `ξ` is positive
* `hη`: `η` is positive
* `hωr`: the robot's discount rate is positive
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: the numbers of long-term power where the model ends are positive
* `hVLb`: the numbers of long-term power where the model ends vary within the cells by at most
  `η s + b + t` bits

The result is an equality up to a factor. -/
theorem wideVL_start (hW : W.Ok) (hv : W.Varies r m.ωr a s b t) (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp : 0 < m.p₀) (hωr : 0 < m.ωr) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVb : ∀ h, ∀ x ∈ W.terminal, Upto (m.ζ * s) (Vbar h (r x)) (Vbar h x))
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hVLb : ∀ x ∈ W.terminal, Upto (m.η * s + b + t) (VLbar (r x)) (VLbar x)) [Nonempty Ar]
    (x : S) :
    Upto (m.η * s + b + t) (W.wideVL m Vbar VLbar (r x)) (W.wideVL m Vbar VLbar x) := by
  obtain ⟨ht, c, hc, hcV⟩ := tame_wideVL hW hζ hp hωr hV h1 hVL h0
  obtain ⟨M, hM⟩ := ht.bdd
  have hs : 0 ≤ m.η * s := mul_nonneg hη.le hv.start_nonneg
  by_cases hx : x ∈ W.terminal
  · rw [wideVL_end hW.fits _ _ hx, wideVL_end hW.fits _ _ ((hv.end_iff x).2 hx)]
    exact hVLb x hx
  · rw [wideVL_move hW.fits _ _ hx, wideVL_move hW.fits _ _ fun h' => hx ((hv.end_iff x).1 h')]
    refine upto_sum _ fun o _ => ?_
    unfold withStay
    rw [← integral_const_mul, ← integral_const_mul]
    refine upto_integral ((integrable_stay hW m o _ _ measurable_id ht.meas hM).const_mul _)
      ((integrable_stay hW m o _ _ measurable_id ht.meas hM).const_mul _)
        (Eventually.of_forall fun y => ?_)
    show Upto _ (W.robot (r x) o * (W.move o (r x) y * (stayExp m.ωr (W.dur o (r x) y) * _ +
      expFactor m.ωr (W.dur o (r x) y) * _))) (W.robot x o * (W.move o x y *
        (stayExp m.ωr (W.dur o x y) * _ + expFactor m.ωr (W.dur o x y) * _)))
    rw [← mul_assoc, ← mul_assoc, add_comm (m.η * s), add_assoc, add_comm (m.η * s)]
    have hst := fun x => stayExp_nonneg hωr (hW.dur_nonneg o x y)
    have hex := fun x => (expFactor_pos m.ωr (W.dur o x y)).le
    have hVy := hc.le.trans (hcV y)
    have hl : ∀ x, 0 ≤ W.wideLow m Vbar x := fun x => Real.rpow_nonneg zero_le_two _
    have hrm : ∀ x, 0 ≤ W.robot x o * W.move o x y := fun x =>
      mul_nonneg (hW.robot_nonneg x o) (hW.move_nonneg o x y)
    have h2 := (wideLow_start hW hv hζ hξ hη hp hV h1 hVb x).const_mul (hst x)
    have h3 := h2.add (upto_self hs (mul_nonneg (hex x) hVy))
    exact (hv.act x hx o y).mul (((hv.dur_start o x y).stay hωr (hl _) hVy).trans h3) (hrm _)
      (hrm _) (add_nonneg (mul_nonneg (hst _) (hl _)) (mul_nonneg (hex _) hVy))
        (add_nonneg (mul_nonneg (hst _) (hl _)) (mul_nonneg (hex _) hVy))

/-- **The error of the counts of powerlessness on a grid**: at most `η (a + s) + b + 2t` bits for
each move that is left.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideModel` (all but the instance implicit)
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `W`: the model (implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `r`: the grid (implicit)
* `a`, `s`, `b`, `t`, `hv`: the data vary within the cells by at most as many bits as in `Varies`
* `m`: the parameters of the metric (implicit)
* `[Fintype A]`: finitely many own actions
* `[TopologicalSpace J]`: nearness of ways to aim
* `[CompactSpace J]`: the ways to aim form a compact space
* `[Nonempty J]`: there is a way to aim
* `[BorelSpace S]`: the measurable sets are the Borel sets
* `[MeasurableSingletonClass S]`: single states are measurable
* `Vbar`: the counts where the model ends (implicit)
* `[Fintype H]`: finitely many players
* `[Nonempty H]`: there is a player
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `hW`: the conditions on the data
* `hζ`: `ζ` is positive
* `hξ`: `ξ` is positive
* `hη`: `η` is positive
* `hp`: the reference chance `p₀` is positive
* `hωr`: the robot's discount rate is positive
* `hV`: the counts where the model ends are continuous
* `h1`: the counts where the model ends are at least 1
* `hVb`: the counts where the model ends vary within the cells by at most `ζ s` bits
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: the numbers of long-term power where the model ends are positive
* `hVLb`: the numbers of long-term power where the model ends vary within the cells by at most
  `η s + b + t` bits
* `[Nonempty Ar]`: the robot has an action
* `x`: the state

The result is an equality up to a factor. -/
theorem gridVL_upto (hW : W.Ok) (hv : W.Varies r m.ωr a s b t) (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp : 0 < m.p₀) (hωr : 0 < m.ωr) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVb : ∀ h, ∀ x ∈ W.terminal, Upto (m.ζ * s) (Vbar h (r x)) (Vbar h x))
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hVLb : ∀ x ∈ W.terminal, Upto (m.η * s + b + t) (VLbar (r x)) (VLbar x)) [Nonempty Ar]
    (x : S) :
    Upto (W.rank x * (m.η * (a + s) + (b + 2 * t))) (W.gridVL m r Vbar VLbar x)
      (W.wideVL m Vbar VLbar x) := by
  obtain ⟨ht, c, hc, hcV⟩ := tame_wideVL hW hζ hp hωr hV h1 hVL h0
  obtain ⟨M, hM⟩ := ht.bdd
  have has : 0 ≤ a + s := add_nonneg hv.land_nonneg hv.start_nonneg
  have hbt : 0 ≤ b + 2 * t := add_nonneg hv.act_nonneg (mul_nonneg zero_le_two hv.dur_nonneg)
  have hC : 0 ≤ m.η * (a + s) + (b + 2 * t) := add_nonneg (mul_nonneg hη.le has) hbt
  have hgl : ∀ x, 0 ≤ W.gridLow m r Vbar x := fun x => Real.rpow_nonneg zero_le_two _
  have hl : ∀ x, 0 ≤ W.wideLow m Vbar x := fun x => Real.rpow_nonneg zero_le_two _
  have hg0 : ∀ x, 0 ≤ W.gridVL m r Vbar VLbar x := le_gridVL hW hωr hv.rank_eq
    (fun x => by rw [mul_zero]; exact hgl x) fun x => (h0 x).le
  obtain ⟨M', hM'⟩ := (r.map (W.gridVL m r Vbar VLbar)).exists_forall_norm_le
  induction hn : W.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    have hn0 : 0 ≤ (n : ℝ) * (m.η * (a + s) + (b + 2 * t)) := mul_nonneg (Nat.cast_nonneg n) hC
    by_cases hx : x ∈ W.terminal
    · rw [wideVL_end hW.fits _ _ hx, gridVL_eq hW.fits hv.rank_eq, gridLowStep, ite_eq_left hx]
      exact upto_self hn0 (h0 x).le
    · rw [wideVL_move hW.fits _ _ hx, gridVL_move hW.fits m hv.rank_eq Vbar VLbar hx]
      refine upto_sum _ fun o _ => Upto.const_mul ?_ (hW.robot_nonneg x o)
      unfold gridStay withStay
      refine upto_integral (integrable_stay hW m o x _ r.measurable
        (r.map (W.gridVL m r Vbar VLbar)).measurable hM') (integrable_stay hW m o x _ measurable_id
          ht.meas hM) (Eventually.of_forall fun z => ?_)
      show Upto _ (W.move o x z * (stayExp m.ωr (W.dur o x (r z)) * _ +
        expFactor m.ωr (W.dur o x (r z)) * W.gridVL m r Vbar VLbar (r z))) (W.move o x z *
          (stayExp m.ωr (W.dur o x z) * _ + expFactor m.ωr (W.dur o x z) * _))
      rcases lt_or_ge (W.rank z) (W.rank x) with hzx | hzx
      · have hst := stayExp_nonneg hωr (hW.dur_nonneg o x z)
        have hex := (expFactor_pos m.ωr (W.dur o x z)).le
        have h2 := gridLow_upto hW hv hζ hξ hη hp hV h1 hVb x
        have h3 := (ih (W.rank (r z)) (by rw [hv.rank_eq, ← hn]; exact hzx) (r z) rfl).trans
          (wideVL_start hW hv hζ hξ hη hp hωr hV h1 hVb hVL h0 hVLb z)
        rw [hv.rank_eq] at h3
        have h4 : ((W.rank z : ℕ) : ℝ) + 1 ≤ n := by
          rw [← hn]
          exact_mod_cast hzx
        have h5 := ((hv.dur_land o x z).stay hωr (hgl x) (hg0 (r z))).trans
          (((h2.mono (d := n * (m.η * (a + s) + (b + 2 * t)) - t) (hgl x) (hl x) ?_).const_mul
            hst).add ((h3.mono (hg0 _) (hc.le.trans (hcV z)) ?_).const_mul hex))
        · rw [add_sub_cancel] at h5
          exact h5.const_mul (hW.move_nonneg o x z)
        · rw [hn]
          have h6 : (1 : ℝ) ≤ n := le_trans (by linarith [Nat.cast_nonneg (α := ℝ) (W.rank z)]) h4
          nlinarith [mul_le_mul_of_nonneg_right h6 hbt, hv.act_nonneg, hv.dur_nonneg]
        · nlinarith [mul_le_mul_of_nonneg_right h4 hC, mul_nonneg hη.le hv.land_nonneg]
      · rw [hW.move_rank o x hx z hzx, zero_mul, zero_mul]
        exact upto_zero_zero _

/-- **The error of long-term power on a grid**: at most `a + s + (b + 2t)/η` bits for each move that
is left.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `r`, `a`, `s`, `b`, `t`,
  `m`, `[Fintype A]`, `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`, `[BorelSpace S]`,
  `[MeasurableSingletonClass S]`, `Vbar`, `[Fintype H]`, `[Nonempty H]`, `VLbar`, `hW`, `hv`, `hζ`,
  `hξ`, `hη`, `hp`, `hωr`, `hV`, `h1`, `hVb`, `hVL`, `h0`, `hVLb`, `[Nonempty Ar]`, `x`: as in
  `gridVL_upto`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space

The result is a bound. -/
theorem gridL_error (hW : W.Ok) (hv : W.Varies r m.ωr a s b t) (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp : 0 < m.p₀) (hωr : 0 < m.ωr) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVb : ∀ h, ∀ x ∈ W.terminal, Upto (m.ζ * s) (Vbar h (r x)) (Vbar h x))
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hVLb : ∀ x ∈ W.terminal, Upto (m.η * s + b + t) (VLbar (r x)) (VLbar x)) [Nonempty Ar]
    (x : S) :
    |(W.gridHier r).metricL m (Hierarchy.singleBar Vbar)
      (Hierarchy.singleBar (fun _ : Unit => VLbar) ()) [⟨(), x⟩] - W.wideL m Vbar VLbar x|
        ≤ W.rank x * (a + s + (b + 2 * t) / m.η) := by
  obtain ⟨-, c, hc, hcV⟩ := tame_wideVL hW hζ hp hωr hV h1 hVL h0
  have h2 := gridVL_upto hW hv hζ hξ hη hp hωr hV h1 hVb hVL h0 hVLb x
  have h3 := hc.trans_le (hcV x)
  have h4 : 0 < W.gridVL m r Vbar VLbar x :=
    pos_of_mul_pos_right (h3.trans_le h2.2) (Real.rpow_nonneg zero_le_two _)
  refine (levelL_upto hη h4 h3).2 ?_
  have e : m.η * (W.rank x * (a + s + (b + 2 * t) / m.η)) =
      W.rank x * (m.η * (a + s) + (b + 2 * t)) := by
    field_simp
  rwa [e]

/-- **The error of the robot's soft rule on a grid**: a factor of at most `2β (a + s + (b + 2t)/η)`
bits for each move that is left.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `r`, `a`, `s`, `b`, `t`,
  `m`, `[Fintype A]`, `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`, `[BorelSpace S]`,
  `[MeasurableSingletonClass S]`, `Vbar`, `[Fintype H]`, `[Nonempty H]`, `VLbar`, `hW`, `hv`, `hζ`,
  `hξ`, `hη`, `hp`, `hωr`, `hV`, `h1`, `hVb`, `hVL`, `h0`, `hVLb`, `[Nonempty Ar]`, `x`: as in
  `gridVL_upto`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `hβ`: `β` is not negative
* `hx`: the model goes on there
* `c`: the robot's action

The result is an equality up to a factor. -/
theorem gridPi_upto (hW : W.Ok) (hv : W.Varies r m.ωr a s b t) (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hβ : 0 ≤ m.β) (hp : 0 < m.p₀) (hωr : 0 < m.ωr) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVb : ∀ h, ∀ x ∈ W.terminal, Upto (m.ζ * s) (Vbar h (r x)) (Vbar h x))
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hVLb : ∀ x ∈ W.terminal, Upto (m.η * s + b + t) (VLbar (r x)) (VLbar x)) [Nonempty Ar]
    {x : S}
    (hx : x ∉ W.terminal) (c : Ar) :
    Upto (2 * (m.β * (W.rank x * (a + s + (b + 2 * t) / m.η))))
      ((W.gridHier r).metricPi m (Hierarchy.singleBar Vbar)
        (Hierarchy.singleBar (fun _ : Unit => VLbar) ()) [⟨(), x⟩] c)
          (W.widePi m Vbar VLbar x c) := by
  obtain ⟨ht, d, hd, hdV⟩ := tame_wideVL hW hζ hp hωr hV h1 hVL h0
  obtain ⟨M, hM⟩ := ht.bdd
  have has : 0 ≤ a + s := add_nonneg hv.land_nonneg hv.start_nonneg
  have hbt : 0 ≤ b + 2 * t := add_nonneg hv.act_nonneg (mul_nonneg zero_le_two hv.dur_nonneg)
  have hC : 0 ≤ m.η * (a + s) + (b + 2 * t) := add_nonneg (mul_nonneg hη.le has) hbt
  have hg0 : ∀ x, 0 ≤ W.gridVL m r Vbar VLbar x := le_gridVL hW hωr hv.rank_eq
    (fun x => by rw [mul_zero]; exact Real.rpow_nonneg zero_le_two _) fun x => (h0 x).le
  obtain ⟨M', hM'⟩ := (r.map (W.gridVL m r Vbar VLbar)).exists_forall_norm_le
  refine softRule_upto hβ (Q := fun c => levelL m.η ((W.gridHier r).afterLow
    ((W.gridHier r).metricVL m (Hierarchy.singleBar Vbar)
      (Hierarchy.singleBar (fun _ : Unit => VLbar) ())) c [⟨(), x⟩]))
        (Q' := W.wideQ m Vbar VLbar x) (fun o _ => ?_) (Finset.mem_univ c)
  have h2 : Upto (W.rank x * (m.η * (a + s) + (b + 2 * t)))
      (∫ z, W.move o x z * W.gridVL m r Vbar VLbar (r z) ∂W.vol)
        (∫ z, W.move o x z * W.wideVL m Vbar VLbar z ∂W.vol) := by
    refine upto_integral (integrable_move_mul hW o x
      (r.map (W.gridVL m r Vbar VLbar)).measurable hM') (integrable_move_mul hW o x ht.meas hM)
        (Eventually.of_forall fun z => ?_)
    rcases lt_or_ge (W.rank z) (W.rank x) with hzx | hzx
    · refine Upto.const_mul ?_ (hW.move_nonneg o x z)
      have h3 := (gridVL_upto hW hv hζ hξ hη hp hωr hV h1 hVb hVL h0 hVLb (r z)).trans
        (wideVL_start hW hv hζ hξ hη hp hωr hV h1 hVb hVL h0 hVLb z)
      rw [hv.rank_eq] at h3
      have h4 : ((W.rank z : ℕ) : ℝ) + 1 ≤ W.rank x := by exact_mod_cast hzx
      refine h3.mono (hg0 _) (hd.le.trans (hdV z)) ?_
      nlinarith [mul_le_mul_of_nonneg_right h4 hC, mul_nonneg hη.le hv.land_nonneg, hv.dur_nonneg]
    · rw [hW.move_rank o x hx z hzx, zero_mul, zero_mul]
      exact upto_zero_zero _
  have h3 : 0 < ∫ z, W.move o x z * W.wideVL m Vbar VLbar z ∂W.vol :=
    hd.trans_le (le_mean_move hW o hx ht.meas hM fun z _ => hdV z)
  have h4 : 0 < ∫ z, W.move o x z * W.gridVL m r Vbar VLbar (r z) ∂W.vol :=
    pos_of_mul_pos_right (h3.trans_le h2.2) (Real.rpow_nonneg zero_le_two _)
  simp only [gridAfter_eq hW.fits]
  refine (levelL_upto hη h4 h3).2 ?_
  have e : m.η * (W.rank x * (a + s + (b + 2 * t) / m.η)) =
      W.rank x * (m.η * (a + s) + (b + 2 * t)) := by
    field_simp
  rwa [e]

end Counts

/-! ## The size of the cells -/

omit [Fintype Ar] [Fintype A] in
/-- **The variation within small cells.** If every state is at most `δ` away from the point of its
cell, the logarithms to base 2 of the densities change by at most `K` per unit of distance with the
landing and by at most `K'` and `K''` with the start, and the durations by at most `T` bits per unit
of distance, then the data vary by at most `2Kδ`, `K'δ`, `K''δ` and `Tδ` bits within the cells.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideModel` (all but the instance implicit)
* `W`: the model (implicit)
* `r`: the grid (implicit)
* `ω`: the data vary within the cells by at most as many bits as in `Varies` (implicit)
* `[PseudoMetricSpace S]`: the distances between states
* `δ`, `hδ`, `hδ0`: a bound of the distance between a state and the point of its cell
* `K`, `K'`, `K''`, `T`, `hK`, `hK'`, `hK''`, `hT`: how much the logarithms of the data change per
  unit of distance; none is negative
* `hr`, `ht`: the point of a cell has the rank of its states, and the model ends there exactly if it
  ends at them
* `hpos`, `hact`: the densities are not negative
* `hland`: the change of the density for people with the landing
* `hstart`, `hstart'`: the change of the densities for people and for the robot with the start
* `hd`, `hd'`: the change of the durations with the landing and with the start

The result is a bound of the variation within the cells. -/
theorem varies_of_dist [PseudoMetricSpace S] {δ K K' K'' T : ℝ} (hδ : ∀ z, dist (r z) z ≤ δ)
    (hK : 0 ≤ K) (hK' : 0 ≤ K') (hK'' : 0 ≤ K'') (hT : 0 ≤ T) (hδ0 : 0 ≤ δ)
    (hr : ∀ z, W.rank (r z) = W.rank z) (ht : ∀ z, r z ∈ W.terminal ↔ z ∈ W.terminal)
    (hpos : ∀ h o j x y, 0 ≤ W.aim h o j x y) (hact : ∀ x c y, 0 ≤ W.robot x c * W.move c x y)
    (hland : ∀ h o j x z z', W.rank z = W.rank z' →
      W.aim h o j x z ≤ 2 ^ (K * dist z z') * W.aim h o j x z')
    (hstart : ∀ h o j x x' y, W.rank x = W.rank x' →
      W.aim h o j x y ≤ 2 ^ (K' * dist x x') * W.aim h o j x' y)
    (hstart' : ∀ c x x' y, W.rank x = W.rank x' → W.robot x c * W.move c x y ≤
      2 ^ (K'' * dist x x') * (W.robot x' c * W.move c x' y))
    (hd : ∀ c x y, NearDur ω (T * δ) (W.dur c x (r y)) (W.dur c x y))
    (hd' : ∀ c x y, NearDur ω (T * δ) (W.dur c (r x) y) (W.dur c x y)) :
    W.Varies r ω (2 * K * δ) (K' * δ) (K'' * δ) (T * δ) where
  land_nonneg := mul_nonneg (mul_nonneg zero_le_two hK) hδ0
  start_nonneg := mul_nonneg hK' hδ0
  act_nonneg := mul_nonneg hK'' hδ0
  dur_nonneg := mul_nonneg hT hδ0
  rank_eq := hr
  end_iff := ht
  land h o j x z z' hz := by
    have h1 : dist z z' ≤ 2 * δ := (dist_triangle z (r z) z').trans ((add_le_add
      (by rw [dist_comm]; exact hδ z) (by rw [hz]; exact hδ z')).trans_eq (two_mul δ).symm)
    have h2 : W.rank z = W.rank z' := by rw [← hr z, hz, hr]
    have h3 := (upto_of_dist hK h1 (hpos h o j x) (hland h o j x z z' h2)
      (hland h o j x z' z h2.symm)).1
    rwa [mul_left_comm, ← mul_assoc] at h3
  start h o j x _ y := upto_of_dist hK' (hδ x) (fun x => hpos h o j x y)
    (hstart h o j (r x) x y (hr x)) (hstart h o j x (r x) y (hr x).symm)
  act x _ c y := upto_of_dist hK'' (hδ x) (fun x => hact x c y) (hstart' c (r x) x y (hr x))
    (hstart' c x (r x) y (hr x).symm)
  dur_land := hd
  dur_start := hd'

end WideModel
end SafeAgents

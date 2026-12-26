import SafeAgents.Power.Axioms.LemmaMD
import Trial.GoalFree.PeopleMetrics
import Trial.GoalFree.ProspectsFixed

/-!
# The count behind a metric on prospects: names, merging, seen lots

A metric `X` that meets the five axioms on prospects is the note's metric on situations, with two
numbers `ζ` and `r` (`ProspectAxioms.exists_numbers`; here `HasNumbers`). This file has the tools
that carry the rules of its count `2^(ζ X)` over to all prospects:

* names do not count, and outcomes may be merged (`ProspectShared.le_of_map`,
  `ProspectShared.eq_of_equiv`); this needs the first two axioms only;
* what follows after every result of a seen lot may as well follow after the lot
  (`ProspectShared.lot_andThen`);
* **the count after a seen lot is the mean of the counts** (`HasNumbers.lot`): the scale of the
  axiom is an affine function of the count (`HasNumbers.scale`), and a prospect of a negative power
  is dealt with by putting a situation of a great power after it.

Choices, and plans that may come to nothing, are the subject of `ProspectsLoss.lean`.

**Status**: trial, all proved, no `sorry`. New definitions: `Prospect.point`, `Prospect.thin`,
`Prospect.targets` (examples) and `HasNumbers` (a device of the proof).
-/

namespace SafeAgents

open Pool MeasureTheory Set

open scoped ENNReal

namespace GoalFree

variable {X : Prospect → ℝ}

/-! ### Other names, and merging -/

open Classical in
/-- **Merging.** Let a map take the outcomes of the second prospect onto those of the first, such
that volumes add up, and let each plan of the first be no sooner and no surer than what the map
makes of a plan of the second. Then the first has at most the power of the second.

* `hX`, `hS`, `hT`, `hf`: `GoalFree.ProspectShared X`; `S.Ok`; `T.Ok`; `Function.Surjective f`
* `hv`: `∀ (y : S.Out), (∑ z, if f z = y then T.vol z else 0) = S.vol y`
* `X`: the metric (implicit), with `hX`: the axioms
* `S`, `T`: the two prospects (implicit), with `hS`, `hT`: their laws
* `f`: the map of the outcomes, with `hf`: each outcome is hit, `hv`: volumes add up
* `h`: to each plan of the first a plan of the second

The result is the inequality. -/
theorem ProspectShared.le_of_map (hX : ProspectShared X) {S T : Prospect} (hS : S.Ok) (hT : T.Ok)
    (f : T.Out → S.Out) (hf : Function.Surjective f)
    (hv : ∀ y, (∑ z, if f z = y then T.vol z else 0) = S.vol y)
    (h : ∀ a, ∃ b, ∀ y t,
      S.law a y (Iic t) ≤ ∑ z, if f z = y then T.law b z (Iic t) else 0) : X S ≤ X T := by
  set κ : T.Out → S.Out → ℝ := fun z y => if f z = y then 1 else 0 with hκ
  have hc : IsChannel κ := ⟨fun z y => by simp only [hκ]; split_ifs <;> norm_num,
    fun z => by simp [hκ]⟩
  have hz : ∀ y, ∃ z, κ z y ≠ 0 := fun y => by
    obtain ⟨z, hz⟩ := hf y
    exact ⟨z, by simp [hκ, hz]⟩
  have ev : through κ T.vol = S.vol := funext fun y => by
    rw [← hv y]
    exact Finset.sum_congr rfl fun z _ => by simp [hκ]
  refine le_trans ?_ (hX.unsteered T S.Out κ hT hc hz)
  have key : ∀ v, v = S.vol → (⟨S.Out, T.Opt, (T.noise κ).law, v⟩ : Prospect).Ok →
      X S ≤ X ⟨S.Out, T.Opt, (T.noise κ).law, v⟩ := by
    rintro v rfl hO
    refine hX.morePlans.pure hS hO fun a => ?_
    obtain ⟨b, hb⟩ := h a
    refine ⟨b, fun y t => (hb y t).trans (le_of_eq ?_)⟩
    change _ = (∑ z, ENNReal.ofReal (κ z y) • T.law b z) (Iic t)
    rw [_root_.sum_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [_root_.smul_apply, smul_eq_mul]
    simp only [hκ]
    split_ifs <;> simp
  exact key _ ev (hT.noise hc hz)

/-- **Names do not count, and what is no sooner and no surer adds nothing.**

* `hX`, `hS`, `hT`, `hv`: `GoalFree.ProspectShared X`; `S.Ok`; `T.Ok`; `∀ (y : S.Out), T.vol (e y) =
  S.vol y`
* `X`: the metric (implicit), with `hX`: the axioms
* `S`, `T`: the two prospects (implicit), with `hS`, `hT`: their laws
* `e`: a correspondence of the outcomes, with `hv`: the volumes agree
* `h`: to each plan of the first a plan of the second under which each outcome comes no later and no
  less surely

The result is the inequality. -/
theorem ProspectShared.le_of_equiv (hX : ProspectShared X) {S T : Prospect} (hS : S.Ok) (hT : T.Ok)
    (e : S.Out ≃ T.Out) (hv : ∀ y, T.vol (e y) = S.vol y)
    (h : ∀ a, ∃ b, ∀ y t, S.law a y (Iic t) ≤ T.law b (e y) (Iic t)) : X S ≤ X T := by
  classical
  have s : ∀ {M : Type} [AddCommMonoid M] (g : T.Out → M) (y : S.Out),
      (∑ z, if e.symm z = y then g z else 0) = g (e y) := fun {M} _ g y => by
    rw [Finset.sum_eq_single (e y) (fun z _ hz => ite_eq_right fun h' => hz (by rw [← h',
      Equiv.apply_symm_apply])) (fun h' => absurd (Finset.mem_univ _) h')]
    simp
  refine hX.le_of_map hS hT e.symm e.symm.surjective (fun y => (s _ y).trans (hv y)) fun a => ?_
  obtain ⟨b, hb⟩ := h a
  exact ⟨b, fun y t => (hb y t).trans (s (fun z => T.law b z (Iic t)) y).ge⟩

/-- **Two prospects that differ in names only have the same power.**

* `hX`, `hS`, `hT`, `hv`: `GoalFree.ProspectShared X`; `S.Ok`; `T.Ok`; `∀ (y : S.Out), T.vol (e y) =
  S.vol y`
* `X`: the metric (implicit), with `hX`: the axioms
* `S`, `T`: the two prospects (implicit), with `hS`, `hT`: their laws
* `e`: a correspondence of the outcomes, with `hv`: the volumes agree
* `h`, `h'`: to each plan of the one a plan of the other with the same laws

The result is the equation. -/
theorem ProspectShared.eq_of_equiv (hX : ProspectShared X) {S T : Prospect} (hS : S.Ok) (hT : T.Ok)
    (e : S.Out ≃ T.Out) (hv : ∀ y, T.vol (e y) = S.vol y)
    (h : ∀ a, ∃ b, ∀ y, S.law a y = T.law b (e y))
    (h' : ∀ b, ∃ a, ∀ y, S.law a y = T.law b (e y)) : X S = X T := by
  refine le_antisymm (hX.le_of_equiv hS hT e hv fun a => ?_)
    (hX.le_of_equiv hT hS e.symm (fun z => by rw [← hv, Equiv.apply_symm_apply]) fun b => ?_)
  · obtain ⟨b, hb⟩ := h a
    exact ⟨b, fun y t => by rw [hb y]⟩
  · obtain ⟨a, ha⟩ := h' b
    exact ⟨a, fun z t => by rw [ha, Equiv.apply_symm_apply]⟩

/-- a prospect that follows after every result of a seen lot may as well follow after the lot.

* `[Fintype C]`: `C` is finite
* `hX`, `h0`, `h1`, `hS`: `GoalFree.ProspectShared X`; `∀ (c : C), 0 < γ c`; `∑ c, γ c = 1`; `∀ (c :
  C), (S c).Ok`
* `hK`: `K.Ok`
* `X`: the metric (implicit), with `hX`: the four shared axioms
* `C`: the results of the lot (implicit)
* `γ`: their chances (implicit), with `h0`: positive, `h1`: they add up to 1
* `S`: the prospect after each result (implicit), with `hS`: their laws
* `K`: the prospect that follows (implicit), with `hK`: its laws

The result is the equation. -/
theorem ProspectShared.lot_andThen (hX : ProspectShared X) {C : Type} [Fintype C] {γ : C → ℝ}
    {S : C → Prospect} (h0 : ∀ c, 0 < γ c) (h1 : ∑ c, γ c = 1) (hS : ∀ c, (S c).Ok) {K : Prospect}
    (hK : K.Ok) : X (Prospect.lot γ fun c => (S c).andThen K) = X (Prospect.lot γ S) + X K := by
  rw [← hX.oneAfterOther _ _ (Prospect.ok_lot h0 h1 hS) hK]
  refine hX.eq_of_equiv (Prospect.ok_lot h0 h1 fun c => (hS c).andThen hK)
    ((Prospect.ok_lot h0 h1 hS).andThen hK)
    ⟨fun z => (⟨z.1, z.2.1⟩, z.2.2), fun z => ⟨z.1.1, (z.1.2, z.2)⟩, fun _ => rfl, fun _ => rfl⟩
    (fun z => mul_assoc _ _ _) (fun f => ⟨(fun c => (f c).1, fun z => (f z.1).2 z.2), fun z => ?_⟩)
    fun f => ⟨fun c => (f.1 c, fun y => f.2 ⟨c, y⟩), fun z => ?_⟩
  · have := hK.finite ((f z.1).2 z.2.1) z.2.2
    exact (Measure.conv_smul_left _ _ _).symm
  · have := hK.finite (f.2 ⟨z.1, z.2.1⟩) z.2.2
    exact (Measure.conv_smul_left _ _ _).symm

/-! ### Single outcomes, and plans that may come to nothing -/

namespace Prospect

/-- **One outcome, which may fail to come**: no choice, and one outcome that comes with the chance
`p` after the time `δ`.

* `p`: the chance that it comes
* `a`: its volume
* `δ`: the time after which it comes

The result is a prospect. -/
noncomputable def point (p a δ : ℝ) : Prospect where
  Out := Unit
  Opt := Unit
  law := fun _ _ => ENNReal.ofReal p • Measure.dirac δ
  vol := fun _ => a

/-- **Every plan comes to nothing with the same chance `1 − p`**, whatever else happens.

* `S`: the prospect
* `p`: the chance that the plan is carried out

The result is a prospect with the same outcomes, plans and volumes. -/
noncomputable def thin (S : Prospect) (p : ℝ) : Prospect where
  Out := S.Out
  Opt := S.Opt
  law := fun a y => ENNReal.ofReal p • S.law a y
  vol := S.vol

open Classical in
/-- **A choice among outcomes that may fail to come**: under the plan `i` the outcome `i` comes with
the chance `p i` after the time `t i`, and nothing comes otherwise.

* `[Fintype ι]`, `[Nonempty ι]`: `ι` is finite; `ι` is not empty
* `ι`: the outcomes, which are also the plans, finitely many and at least one (implicit)
* `v`: the volume of each outcome
* `t`: the time after which it comes
* `p`: the chance that it comes, if it is aimed at

The result is a prospect. -/
noncomputable def targets {ι : Type} [Fintype ι] [Nonempty ι] (v t p : ι → ℝ) : Prospect where
  Out := ι
  Opt := ι
  law := fun i j => if i = j then ENNReal.ofReal (p j) • Measure.dirac (t j) else 0
  vol := v

/-- the laws of `Prospect.point`.

* `hp`, `hp'`, `ha`, `hδ`: `0 < p`; `p ≤ 1`; `0 < a`; `0 ≤ δ`
* `p`, `a`, `δ`: chance, volume and time (implicit), with `hp`, `hp'`: `0 < p ≤ 1`, `ha`: `0 < a`,
  `hδ`: `0 ≤ δ`

The result is `Prospect.Ok`. -/
theorem ok_point {p a δ : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (ha : 0 < a) (hδ : 0 ≤ δ) :
    (point p a δ).Ok where
  mass := fun _ => by
    change ∑ _y : Unit, (ENNReal.ofReal p • Measure.dirac δ) univ ≤ 1
    simpa using hp'
  later := fun _ _ => by
    change (ENNReal.ofReal p • Measure.dirac δ) (Iio 0) = 0
    rw [_root_.smul_apply, Measure.dirac_apply' _ measurableSet_Iio,
      indicator_of_notMem (by simpa using hδ), smul_zero]
  vol := fun _ => ha
  some := ⟨(), (), fun h => by
    have h' : (ENNReal.ofReal p • Measure.dirac δ : Measure ℝ) univ = 0 := by
      have h3 : (ENNReal.ofReal p • Measure.dirac δ : Measure ℝ) = 0 := h
      rw [h3]
      rfl
    rw [_root_.smul_apply, measure_univ, smul_eq_mul, mul_one, ENNReal.ofReal_eq_zero] at h'
    linarith⟩

/-- the laws of `Prospect.thin`.

* `hS`, `hp`, `hp'`: `S.Ok`; `0 < p`; `p ≤ 1`
* `S`: the prospect (implicit), with `hS`: its laws
* `p`: the chance (implicit), with `hp`, `hp'`: `0 < p ≤ 1`

The result is `Prospect.Ok`. -/
theorem Ok.thin {S : Prospect} (hS : S.Ok) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) : (S.thin p).Ok where
  mass := fun a => by
    change ∑ y, (ENNReal.ofReal p • S.law a y) univ ≤ 1
    simp only [_root_.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact mul_le_one' (ENNReal.ofReal_le_one.2 hp') (hS.mass a)
  later := fun a y => by
    change (ENNReal.ofReal p • S.law a y) (Iio 0) = 0
    rw [_root_.smul_apply]
    exact (congrArg (ENNReal.ofReal p • ·) (hS.later a y)).trans (smul_zero _)
  vol := hS.vol
  some := by
    obtain ⟨a, y, h⟩ := hS.some
    refine ⟨a, y, fun h0 => h ?_⟩
    have h2 : ENNReal.ofReal p • S.law a y = 0 := h0
    have h3 : (ENNReal.ofReal p • S.law a y) univ = 0 := by rw [h2]; rfl
    rw [_root_.smul_apply, smul_eq_mul, mul_eq_zero, ENNReal.ofReal_eq_zero] at h3
    exact Measure.measure_univ_eq_zero.1 (h3.resolve_left (not_le.2 hp))

/-- the laws of `Prospect.targets`.

* `[Fintype ι]`, `[Nonempty ι]`: `ι` is finite; `ι` is not empty
* `hv`, `ht`, `hp`, `hp'`: `∀ (i : ι), 0 < v i`; `∀ (i : ι), 0 ≤ t i`; `∀ (i : ι), 0 < p i`; `∀ (i :
  ι), p i ≤ 1`
* `ι`: the outcomes (implicit)
* `v`, `t`, `p`: volumes, times and chances (implicit), with `hv`: `0 < v`, `ht`: `0 ≤ t`, `hp`,
  `hp'`: `0 < p ≤ 1`

The result is `Prospect.Ok`. -/
theorem ok_targets {ι : Type} [Fintype ι] [Nonempty ι] {v t p : ι → ℝ} (hv : ∀ i, 0 < v i)
    (ht : ∀ i, 0 ≤ t i) (hp : ∀ i, 0 < p i) (hp' : ∀ i, p i ≤ 1) : (targets v t p).Ok where
  mass := fun (i : ι) => by
    classical
    change ∑ j : ι,
      (if i = j then ENNReal.ofReal (p j) • Measure.dirac (t j) else 0 : Measure ℝ) univ ≤ 1
    rw [Finset.sum_eq_single i (fun j _ h => by rw [ite_eq_right h.symm]; rfl)
      (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
    simpa using hp' i
  later := fun i j => by
    classical
    change (if i = j then ENNReal.ofReal (p j) • Measure.dirac (t j) else 0 : Measure ℝ) (Iio 0) = 0
    split_ifs
    · exact (ok_point (hp j) (hp' j) one_pos (ht j)).later () ()
    · rfl
  vol := hv
  some := by
    classical
    obtain ⟨i⟩ := ‹Nonempty ι›
    refine ⟨i, i, ?_⟩
    change (if i = i then ENNReal.ofReal (p i) • Measure.dirac (t i) else 0 : Measure ℝ) ≠ 0
    rw [ite_eq_left rfl]
    obtain ⟨_, _, h⟩ := (ok_point (hp i) (hp' i) one_pos (ht i)).some
    exact h

end Prospect

open Prospect

/-- a sure outcome, read as a prospect.

* `a`, `δ`: its volume and its delay

The result is the equation. -/
theorem toProspect_sure (a δ : ℝ) : (sure a δ).toProspect = point 1 a δ := rfl

/-! ### The numbers of a metric -/

/-- **A metric with its two numbers**: it meets the five axioms on prospects, and on situations it
is the note's metric with these numbers.

* `X`: the metric
* `ζ`, `r`: the exponent and the rate

The result is a proposition, the conjunction of the fields. -/
structure HasNumbers (X : Prospect → ℝ) (ζ r : ℝ) : Prop where
  /-- the five axioms -/
  ax : ProspectAxioms X
  /-- the exponent is at least 1 -/
  exponent : 1 ≤ ζ
  /-- the rate is not negative -/
  rate : 0 ≤ r
  /-- on situations the metric is that of the note -/
  fixed : ∀ S : Situation, S.Ok → X S.toProspect = power ζ r S

variable {ζ r : ℝ}

/-- the exponent is positive.

* `h`: `GoalFree.HasNumbers X ζ r`
* `X`, `ζ`, `r`: the metric and its numbers (implicit), with `h`

The result is the inequality. -/
theorem HasNumbers.pos (h : HasNumbers X ζ r) : 0 < ζ := one_pos.trans_le h.exponent

/-- the count of a sure outcome.

* `h`, `ha`, `hδ`: `GoalFree.HasNumbers X ζ r`; `0 < a`; `0 ≤ δ`
* `X`, `ζ`, `r`: the metric and its numbers (implicit), with `h`
* `a`, `δ`: volume and delay (implicit), with `ha`: `0 < a`, `hδ`: `0 ≤ δ`

The result is the equation. -/
theorem HasNumbers.sure (h : HasNumbers X ζ r) {a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) :
    (2 : ℝ) ^ (ζ * X (point 1 a δ)) = a ^ (1 - ζ) * Real.exp (-(r * δ)) ^ ζ := by
  rw [← toProspect_sure, h.fixed _ (ok_sure ha hδ), two_rpow_power h.pos r (ok_sure ha hδ),
    value_sure]

/-- the scale of a seen lot is an affine function of the count, on every bounded set of powers that
are not negative.

* `h`, `hU`, `h0`, `hx`: `GoalFree.HasNumbers X ζ r`; `0 < U`; `0 ≤ x`; `x ≤ U`
* `hφ`: `∀ (C : Type) [inst : Fintype C] (γ : C → ℝ) (S : C → GoalFree.Prospect), (∀ (c : C), 0 < γ
  c) → ∑ c, γ c = 1 → (∀ (c : C), (S c).Ok) → φ (X (GoalFree.Prospect.lot γ S)) = ∑ c, γ c * φ (X (S
  c))`
* `X`, `ζ`, `r`: the metric and its numbers (implicit), with `h`
* `φ`: the scale (implicit), with `hφ`: the equation for seen lots
* `U`: the greatest power looked at (implicit), with `hU`: `0 < U`
* `x`: a power (implicit), with `h0`, `hx`: `0 ≤ x ≤ U`

The result is the equation. -/
theorem HasNumbers.scale (h : HasNumbers X ζ r) {φ : ℝ → ℝ}
    (hφ : ∀ (C : Type) [Fintype C] (γ : C → ℝ) (S : C → Prospect), (∀ c, 0 < γ c) →
      ∑ c, γ c = 1 → (∀ c, (S c).Ok) → φ (X (Prospect.lot γ S)) = ∑ c, γ c * φ (X (S c)))
    {U : ℝ} (hU : 0 < U) {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ U) :
    φ x = φ 0 + ((2 : ℝ) ^ (ζ * x) - 1) * ((φ U - φ 0) / ((2 : ℝ) ^ (ζ * U) - 1)) := by
  have hz := h.pos
  have one_lt : ∀ {x : ℝ}, 0 < x → (1 : ℝ) < 2 ^ (ζ * x) := fun hx =>
    Real.one_lt_rpow one_lt_two (mul_pos hz hx)
  have hU' : (0 : ℝ) < 2 ^ (ζ * U) - 1 := sub_pos.2 (one_lt hU)
  rcases h0.eq_or_lt with rfl | h0
  · simp
  rcases hx.eq_or_lt with rfl | hx
  · rw [mul_div_cancel₀ _ hU'.ne']
    ring
  obtain ⟨A, hA, eA⟩ := h.ax.fixed.exists_value le_rfl
  obtain ⟨B, hB, eB⟩ := h.ax.fixed.exists_value hU.le
  set l : ℝ := ((2 : ℝ) ^ (ζ * x) - 1) / ((2 : ℝ) ^ (ζ * U) - 1) with hl
  have l0 : 0 < l := div_pos (sub_pos.2 (one_lt h0)) hU'
  have l1 : l < 1 := (div_lt_one hU').2 (sub_lt_sub_right
    (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (mul_lt_mul_of_pos_left hx hz)) 1)
  have g0 : ∀ b : Bool, 0 < cond b (1 - l) l := by rintro (_ | _) <;> simp [l0, l1]
  have g1 : ∑ b : Bool, cond b (1 - l) l = 1 := by simp
  have hO : ∀ b : Bool, (cond b A B).Ok := by rintro (_ | _) <;> simp [hA, hB]
  have e1 : X (GoalFree.lot (fun b : Bool => cond b (1 - l) l) fun b => cond b A B).toProspect =
      x := by
    have hL := ok_lot g0 g1 hO
    have e2 := two_rpow_power hz r hL
    rw [value_lot ζ r g0 hO, Fintype.sum_bool] at e2
    simp only [Bool.cond_true, Bool.cond_false] at e2
    rw [← two_rpow_power hz r hA, ← two_rpow_power hz r hB, ← h.fixed A hA, ← h.fixed B hB, eA,
      eB, ← h.fixed _ hL, mul_zero, Real.rpow_zero] at e2
    have e3 : (1 - l) * 1 + l * (2 : ℝ) ^ (ζ * U) = 2 ^ (ζ * x) := by
      have : l * ((2 : ℝ) ^ (ζ * U) - 1) = 2 ^ (ζ * x) - 1 := div_mul_cancel₀ _ hU'.ne'
      linarith
    rw [e3] at e2
    exact mul_left_cancel₀ hz.ne' ((Real.strictMono_rpow_of_base_gt_one one_lt_two).injective e2)
  have e4 := hφ Bool (fun b => cond b (1 - l) l) (fun b => (cond b A B).toProspect) g0 g1
    fun b => (hO b).toProspect
  rw [← toProspect_lot fun b => (g0 b).le, e1, Fintype.sum_bool] at e4
  simp only [Bool.cond_true, Bool.cond_false, eA, eB] at e4
  rw [e4, hl]
  field_simp
  ring

/-- the count after a seen lot over prospects of a power that is not negative.

* `[Fintype C]`: `C` is finite
* `h`, `h0`, `h1`, `hS`: `GoalFree.HasNumbers X ζ r`; `∀ (c : C), 0 < γ c`; `∑ c, γ c = 1`; `∀ (c :
  C), (S c).Ok`
* `hx`: `∀ (c : C), 0 ≤ X (S c)`
* `X`, `ζ`, `r`: the metric and its numbers (implicit), with `h`
* `C`: the results of the lot (implicit)
* `γ`: their chances (implicit), with `h0`: positive, `h1`: they add up to 1
* `S`: the prospect after each result (implicit), with `hS`: their laws, `hx`: `0 ≤ X (S c)`

The result is the equation. -/
theorem HasNumbers.lot_of_nonneg (h : HasNumbers X ζ r) {C : Type} [Fintype C] {γ : C → ℝ}
    {S : C → Prospect} (h0 : ∀ c, 0 < γ c) (h1 : ∑ c, γ c = 1) (hS : ∀ c, (S c).Ok)
    (hx : ∀ c, 0 ≤ X (S c)) :
    (2 : ℝ) ^ (ζ * X (Prospect.lot γ S)) = ∑ c, γ c * (2 : ℝ) ^ (ζ * X (S c)) := by
  have hz := h.pos
  obtain ⟨φ, hm, hφ⟩ := h.ax.seenLot
  set U : ℝ := 1 + ∑ c, X (S c) with hU
  have hU0 : 0 < U := by have := Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => hx c; linarith
  have hUx : ∀ c, X (S c) ≤ U := fun c => by
    have := Finset.single_le_sum (fun c _ => hx c) (Finset.mem_univ c)
    linarith
  set K : ℝ := (φ U - φ 0) / ((2 : ℝ) ^ (ζ * U) - 1) with hK
  have hK0 : 0 < K := div_pos (sub_pos.2 (hm hU0))
    (sub_pos.2 (Real.one_lt_rpow one_lt_two (mul_pos hz hU0)))
  set m : ℝ := ∑ c, γ c * (2 : ℝ) ^ (ζ * X (S c)) with hm'
  have m1 : 1 ≤ m := by
    rw [← h1]
    refine Finset.sum_le_sum fun c _ => le_mul_of_one_le_right (h0 c).le ?_
    exact Real.one_le_rpow one_lt_two.le (mul_nonneg hz.le (hx c))
  have mU : m ≤ 2 ^ (ζ * U) := by
    calc m ≤ ∑ c, γ c * (2 : ℝ) ^ (ζ * U) := Finset.sum_le_sum fun c _ =>
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_lt_two.le
            (mul_le_mul_of_nonneg_left (hUx c) hz.le)) (h0 c).le
      _ = 2 ^ (ζ * U) := by rw [← Finset.sum_mul, h1, one_mul]
  set x : ℝ := 1 / ζ * Real.logb 2 m with hxd
  have ex : (2 : ℝ) ^ (ζ * x) = m := by
    rw [hxd, ← mul_assoc, mul_one_div_cancel hz.ne', one_mul]
    exact Real.rpow_logb two_pos (by norm_num) (one_pos.trans_le m1)
  have x0 : 0 ≤ x := mul_nonneg (one_div_nonneg.2 hz.le) (Real.logb_nonneg one_lt_two m1)
  have xU : x ≤ U := by
    have h2 : (2 : ℝ) ^ (ζ * x) ≤ 2 ^ (ζ * U) := ex.trans_le mU
    exact le_of_mul_le_mul_left ((Real.rpow_le_rpow_left_iff one_lt_two).1 h2) hz
  have e : φ (X (Prospect.lot γ S)) = φ x := by
    rw [hφ C γ S h0 h1 hS, h.scale hφ hU0 x0 xU, ex]
    have e2 : ∀ c, φ (X (S c)) = φ 0 + ((2 : ℝ) ^ (ζ * X (S c)) - 1) * K := fun c =>
      h.scale hφ hU0 (hx c) (hUx c)
    calc ∑ c, γ c * φ (X (S c))
        = ∑ c, (γ c * φ 0 + (γ c * (2 : ℝ) ^ (ζ * X (S c)) - γ c) * K) :=
          Finset.sum_congr rfl fun c _ => by rw [e2 c]; ring
      _ = φ 0 + (m - 1) * K := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, h1, one_mul, ← Finset.sum_mul,
            Finset.sum_sub_distrib, h1]
  rw [hm.injective e, ex]

/-- **After a seen lot the count is the mean of the counts**, for all prospects.

* `[Fintype C]`: `C` is finite
* `h`, `h0`, `h1`, `hS`: `GoalFree.HasNumbers X ζ r`; `∀ (c : C), 0 < γ c`; `∑ c, γ c = 1`; `∀ (c :
  C), (S c).Ok`
* `X`, `ζ`, `r`: the metric and its numbers (implicit), with `h`
* `C`: the results of the lot (implicit)
* `γ`: their chances (implicit), with `h0`: positive, `h1`: they add up to 1
* `S`: the prospect after each result (implicit), with `hS`: their laws

The result is the equation. -/
theorem HasNumbers.lot (h : HasNumbers X ζ r) {C : Type} [Fintype C] {γ : C → ℝ}
    {S : C → Prospect} (h0 : ∀ c, 0 < γ c) (h1 : ∑ c, γ c = 1) (hS : ∀ c, (S c).Ok) :
    (2 : ℝ) ^ (ζ * X (Prospect.lot γ S)) = ∑ c, γ c * (2 : ℝ) ^ (ζ * X (S c)) := by
  set τ : ℝ := ∑ c, |X (S c)| with hτ
  have hτ0 : 0 ≤ τ := Finset.sum_nonneg fun c _ => abs_nonneg _
  have hc : ∀ c, 0 ≤ X (S c) + τ := fun c => by
    have h2 := Finset.single_le_sum (fun c _ => abs_nonneg (X (S c))) (Finset.mem_univ c)
    have h3 := neg_abs_le (X (S c))
    linarith
  obtain ⟨T, hT, eT⟩ := h.ax.fixed.exists_value hτ0
  have hT' := hT.toProspect
  have eT' : X T.toProspect = τ := eT
  have ha : ∀ c, X ((S c).andThen T.toProspect) = X (S c) + τ := fun c => by
    rw [h.ax.oneAfterOther _ _ (hS c) hT', eT']
  have hO : ∀ c, ((S c).andThen T.toProspect).Ok := fun c => (hS c).andThen hT'
  have e := h.lot_of_nonneg h0 h1 hO fun c => by rw [ha c]; exact hc c
  rw [h.ax.lot_andThen h0 h1 hS hT', eT', mul_add, Real.rpow_add two_pos] at e
  simp only [ha, mul_add, Real.rpow_add two_pos, ← mul_assoc] at e
  rw [← Finset.sum_mul] at e
  exact mul_right_cancel₀ (Real.rpow_pos_of_pos two_pos _).ne' e

end GoalFree

end SafeAgents

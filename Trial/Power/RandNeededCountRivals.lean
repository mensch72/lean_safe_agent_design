import Trial.Power.RandNeededCountRead

/-!
# Trial: for each axiom on the count and on one player's power, an example that meets the others

The examples for eleven of the 25 conditions of `TimeMetricClause` (`RandNeededCount.lean`): the
nine axioms on the count that are left, and the two on the power of one player. All of them read a
law of the time of arrival by a number: `q` is the probability of arrival, `κ` is `E[e^(−D)]` on the
event of arrival.

| Left out | The count |
|---|---|
| `theEnd` | `V = 2 + ∑ q V(s′)`: another unit |
| `sameData` | `V = 1 + ∑ v^(−1) q² V(s′)`: the weight of the action plays no role |
| `separate` | `1 + (V − 1)²` for the count `V` with `ζ = 1` and no discount |
| `flat` | `V = 1 + ∑ q √V(s′)` |
| `sooner` | `V = 1 + ∑ a V(s′)`, `a = ∑ₜ μ({t})`: only the chances of single points of time count |
| `someWait` | `V = 1 + ∑ μ({0}) V(s′)`: only what comes at once counts |
| `exchange` | `V = 1 + ∑ v^(−1) q κ V(s′)` |
| `unit` | `V = 1 + ∑ q (V(s′) + 1)` |
| `split` | `V = 1 + ∑ v q V(s′)`: how much a volume matters is free |
| no waypoint, no power | the note's metric with one bit more for everybody |
| bits | twice the note's power of one player |

Most of them are the examples for sure waits (`WholeCountExcept.lean`, `WholeMetricRival.lean`),
with the laws read in this way. Two do not carry over:

* `longer` there is the note's count with a negative discount rate. For a random time the mean of
  `e^D` may be infinite, and no other reading helps (`LinRead.longer`, `RandNeededCountSure.lean`).
  In its place is the example `sooner`: at the hour 1 for sure counts like now, some time between 0
  and 1 with a uniform law does not count at all.
* `likelier` there is `ζ = −1`: a smaller chance counts more. Here it breaks `sooner`, which
  compares laws of different masses too (`timeCount_neg_not_sooner`). No other example is needed:
  the axiom follows from the others (`likelier_of_rest`).

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open MeasureTheory Set WholeMetric
open scoped ENNReal

namespace WholeCount

/-- **An example in the family** for the axiom `a`: it meets the conditions of all axioms but `a`,
fails `a`, and reads a chance `c` as `c^ζ`.

* `a`: the axiom
* `f`, `g`, `β`, `α`, `B`: as in `timeFam`
* `ζ`: the exponent of a chance

The result is a proposition, the conjunction of the fields. -/
structure TimeFamExcept (a : TimeCountClause) (f g : ℝ → ℝ) (β α : ℝ) (B : Measure ℝ → ℝ) (ζ : ℝ) :
    Prop where
  /-- what is asked of every member of the family -/
  base : TimeFamBase f g B
  /-- the conditions of the other axioms hold -/
  cond : ∀ b, b ≠ a → TimeFamCond f g β α B b
  /-- the axiom fails -/
  fails : ¬ a.Holds (timeFam f g β α B)
  /-- the exponent is not 0 -/
  exp_ne : ζ ≠ 0
  /-- a chance `c` to be there at once is read as `c^ζ` -/
  gate : ∀ c : ℝ, 0 < c → c ≤ 1 → B (ENNReal.ofReal c • Measure.dirac 0) = c ^ ζ

/-- a waypoint that is reached at once for sure, with weight 1, volume `v` and the count 1 after
it, is good.

* `hv`, `h`: `0 < v`; `IsTimeLaw μ`
* `v`: the volume (implicit), with `hv`: it is positive
* `μ`: the law (implicit), with `h`: it is a law of a wait

The result is `Good`. -/
theorem good_one {v : ℝ} (hv : 0 < v) {μ : Measure ℝ} (h : IsTimeLaw μ) :
    TimeDatum.Good ⟨1, v, μ, 1⟩ := ⟨one_pos, hv, h, le_rfl⟩

/-- the empty list has no waypoint.

* `e`: data about the time
* `P`: a property (implicit)

The result is that every waypoint of the empty list has it. -/
theorem forall_mem_none {P : TimeDatum → Prop} : ∀ e ∈ (0 : Multiset TimeDatum), P e :=
  fun e he => absurd he (Multiset.notMem_zero e)

/-- **The probability of arrival with another scale**: the conditions of the axioms.

* `f`, `g`: as in `timeFam` (implicit)
* `b`: the axiom (implicit)
* `h1`, `h2`, `h3`, `h4`: the conditions on `f` and `g`, each for the axiom that needs it

The result is `TimeFamCond` for `b`. -/
theorem timeFamCond_scale {f g : ℝ → ℝ} {b : TimeCountClause} (h1 : b = .theEnd → f 1 = 1)
    (h2 : b = .separate → ∃ c, ∀ y, f y = y + c)
    (h3 : b = .flat → ∀ y, 1 ≤ y → g (f y) = g (f 1) + (y - 1))
    (h4 : b = .unit → f (1 + g (f 1)) = 2 * f 1) : TimeFamCond f g 0 0 (laplace 0) b := by
  have h := linRead_laplace (le_refl (0 : ℝ))
  have h0 := laplace_waits (le_refl (0 : ℝ))
  cases b with
  | theEnd => exact h1 rfl
  | sameData => exact rfl
  | separate => exact h2 rfl
  | flat => exact ⟨h3 rfl, h.conv⟩
  | sooner => exact h0.1
  | someWait => exact h0.2
  | exchange => exact h.cond (a := .exchange) nofun nofun
  | unit => exact ⟨h.now, h4 rfl⟩
  | split => exact h.cond (a := .split) nofun nofun

/-- the readings `f = g = id` are allowed in the family.

* `h`: `∀ (μ : MeasureTheory.Measure ℝ), IsTimeLaw μ → 0 ≤ B μ`
* `B`: how a law is read (implicit), with `h`: it is not negative on laws of waits

The result is `TimeFamBase`. -/
theorem timeFamBase_id {B : Measure ℝ → ℝ} (h : ∀ μ, IsTimeLaw μ → 0 ≤ B μ) :
    TimeFamBase id id B := ⟨fun _ _ _ h => h, fun _ h => one_pos.trans_le h, h⟩

/-! ### The examples with another scale -/

/-- `theEnd`: `V = 2 + ∑ q V(s′)`. The result is `TimeFamExcept`. -/
theorem timeExcept_theEnd :
    TimeFamExcept .theEnd (fun y => y + 1) id 0 0 (laplace 0) 1 where
  base := ⟨fun x y _ h => by simpa using h, fun _ h => one_pos.trans_le h, fun μ _ =>
    (linRead_laplace le_rfl).nonneg μ⟩
  cond b hb := timeFamCond_scale (fun h => absurd h hb) (fun _ => ⟨1, fun _ => rfl⟩)
    (fun _ y _ => by simp only [id]; ring) fun _ => by simp only [id]; norm_num
  fails h := by
    have h' : timeFam (fun y => y + 1) id 0 0 (laplace 0) 0 = 1 := h
    rw [timeFam_zero] at h'
    norm_num at h'
  exp_ne := one_ne_zero
  gate := (linRead_laplace le_rfl).gate_one

/-- `separate`: `1 + (V − 1)²`. The result is `TimeFamExcept`. -/
theorem timeExcept_separate : TimeFamExcept .separate (fun y => 1 + (y - 1) ^ 2)
    (fun x => 1 + √(x - 1)) 0 0 (laplace 0) 1 := by
  have hg : ∀ y : ℝ, 1 ≤ y → 1 + √(1 + (y - 1) ^ 2 - 1) = y := fun y hy => by
    rw [add_sub_cancel_left, Real.sqrt_sq (by linarith), add_sub_cancel]
  refine ⟨⟨fun x y hx h => by
      show 1 + (x - 1) ^ 2 < 1 + (y - 1) ^ 2
      nlinarith, fun x _ => by
        show 0 < 1 + √(x - 1)
        positivity, fun μ _ => (linRead_laplace le_rfl).nonneg μ⟩, fun b hb =>
      timeFamCond_scale (fun _ => by norm_num) (fun h => absurd h hb)
        (fun _ y hy => by simp only [hg y hy, hg 1 le_rfl]; ring) fun _ => by
          simp only [hg 1 le_rfl]; norm_num, fun h => ?_, one_ne_zero,
      (linRead_laplace le_rfl).gate_one⟩
  have hu := good_one one_pos (isTimeLaw_dirac le_rfl)
  have h' := h ⟨1, 1, Measure.dirac 0, 1⟩ {⟨1, 1, Measure.dirac 0, 1⟩} 0 hu (by simpa using hu)
    forall_mem_none
  simp only [timeFam, Multiset.map_cons, Multiset.map_singleton, Multiset.map_zero,
    Multiset.sum_cons, Multiset.sum_singleton, Multiset.sum_zero,
    (linRead_laplace le_rfl).now, Real.one_rpow, sub_self, Real.sqrt_zero] at h'
  norm_num at h'

/-- `flat`: `V = 1 + ∑ q √V(s′)`. The result is `TimeFamExcept`. -/
theorem timeExcept_flat : TimeFamExcept .flat id Real.sqrt 0 0 (laplace 0) 1 := by
  have hB := linRead_laplace (le_refl (0 : ℝ))
  refine ⟨⟨fun _ _ _ h => h, fun x hx => Real.sqrt_pos.2 (by linarith), fun μ _ => hB.nonneg μ⟩,
    fun b hb => timeFamCond_scale (fun _ => rfl) (fun _ => ⟨0, fun y => (add_zero y).symm⟩)
      (fun h => absurd h hb) fun _ => by simp only [id, Real.sqrt_one]; norm_num,
    fun h => ?_, one_ne_zero, hB.gate_one⟩
  have hl := isTimeLaw_dirac (le_refl (0 : ℝ))
  have hu := good_one one_pos hl
  have e0 : timeFam id Real.sqrt 0 0 (laplace 0) 0 = 1 := timeFam_zero
  have e1 : timeFam id Real.sqrt 0 0 (laplace 0) {⟨1, 1, Measure.dirac 0, 1⟩} = 2 := by
    simp only [timeFam, Multiset.map_singleton, Multiset.sum_singleton, hB.now, Real.one_rpow, id,
      Real.sqrt_one]
    norm_num
  have h' := h ⟨1, 1, Measure.dirac 0, 1⟩ {⟨1, 1, Measure.dirac 0, 1⟩} 0 hu (by simpa using hu)
    forall_mem_none (by rw [e1]; exact one_le_two)
  rw [e0, e1] at h'
  simp only [timeFam, TimeDatum.after, Multiset.map_cons, Multiset.map_singleton,
    Multiset.map_zero, Multiset.sum_cons, Multiset.sum_singleton, Multiset.sum_zero,
    hB.conv _ _ hl hl, hB.now, Real.one_rpow, id, Real.sqrt_one, one_mul, add_zero] at h'
  have h2 : √2 = 2 := by linarith
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [h2] at h3
  norm_num at h3

/-- `unit`: `V = 1 + ∑ q (V(s′) + 1)`. The result is `TimeFamExcept`. -/
theorem timeExcept_unit : TimeFamExcept .unit id (fun x => x + 1) 0 0 (laplace 0) 1 := by
  have hB := linRead_laplace (le_refl (0 : ℝ))
  refine ⟨⟨fun _ _ _ h => h, fun x hx => by linarith, fun μ _ => hB.nonneg μ⟩,
    fun b hb => timeFamCond_scale (fun _ => rfl) (fun _ => ⟨0, fun y => (add_zero y).symm⟩)
      (fun _ y _ => by simp only [id]; ring) fun h => absurd h hb, fun h => ?_, one_ne_zero,
    hB.gate_one⟩
  have h' : timeFam id (fun x => x + 1) 0 0 (laplace 0)
    {⟨1, 1, Measure.dirac 0, timeFam id (fun x => x + 1) 0 0 (laplace 0) 0⟩} =
      2 * timeFam id (fun x => x + 1) 0 0 (laplace 0) 0 := h
  rw [timeFam_zero] at h'
  simp only [timeFam, Multiset.map_singleton, Multiset.sum_singleton, hB.now, Real.one_rpow,
    id] at h'
  norm_num at h'

/-! ### The examples with another reading of the law -/

/-- `sameData`: `V = 1 + ∑ v^(−1) q² V(s′)`, without the weight of the action. The result is
`TimeFamExcept`, and a waypoint whose weight and volume cannot be exchanged. -/
theorem timeExcept_sameData :
    TimeFamExcept .sameData id id 0 (-1) (fun μ => laplace 0 μ * laplace 0 μ) 2 ∧
      ∃ e : TimeDatum, e.Good ∧ timeFam id id 0 (-1) (fun μ => laplace 0 μ * laplace 0 μ) {e} ≠
        timeFam id id 0 (-1) (fun μ => laplace 0 μ * laplace 0 μ) {e.joint} := by
  have hB := linRead_laplace (le_refl (0 : ℝ))
  have hl := isTimeLaw_dirac (le_refl (0 : ℝ))
  have hg : TimeDatum.Good ⟨2, 1, Measure.dirac 0, 1⟩ := ⟨two_pos, one_pos, hl, le_rfl⟩
  have hne : timeFam id id 0 (-1) (fun μ => laplace 0 μ * laplace 0 μ)
      {⟨2, 1, Measure.dirac 0, 1⟩} ≠ timeFam id id 0 (-1) (fun μ => laplace 0 μ * laplace 0 μ)
        {TimeDatum.joint ⟨2, 1, Measure.dirac 0, 1⟩} := by
    simp only [timeFam, TimeDatum.joint, Multiset.map_singleton, Multiset.sum_singleton, hB.now,
      Real.rpow_zero, Real.rpow_neg_one, id]
    norm_num
  refine ⟨⟨timeFamBase_id fun μ _ => mul_self_nonneg _, fun b hb => ?_, fun h => hne ?_,
    two_ne_zero, hB.gate_two hB⟩, _, hg, hne⟩
  · by_cases h1 : b = .sooner
    · subst h1
      exact fun μ ν hμ hν h => mul_self_le_mul_self (hB.nonneg μ) (laplace_mono le_rfl hμ hν h)
    by_cases h2 : b = .someWait
    · subst h2
      refine ⟨1, 1, one_pos, one_pos, le_rfl, ?_⟩
      show laplace 0 _ * laplace 0 _ ≤ laplace 0 _ * laplace 0 _
      rw [hB.gate zero_le_one, laplace_dirac, expFactor, zero_mul, neg_zero, Real.exp_zero]
    by_cases h3 : b = .exchange
    · subst h3
      intro μ μ' ν h1 h2 h3 _ e
      have h4 : IsTimeLaw ν := h3.mono (Measure.le_add_left le_rfl)
      have e' : laplace 0 μ = laplace 0 μ' :=
        (mul_self_inj (hB.nonneg μ) (hB.nonneg μ')).1 e
      show laplace 0 (μ + ν) * laplace 0 (μ + ν) = laplace 0 (μ' + ν) * laplace 0 (μ' + ν)
      rw [hB.add μ ν h1 h4, hB.add μ' ν h2 h4, e']
    exact hB.mul_cond hB 0 h1 h2 h3 hb
  · have h' := h {⟨2, 1, Measure.dirac 0, 1⟩} fun e he => by
      rw [Multiset.mem_singleton.1 he]; exact hg
    rwa [Multiset.map_singleton] at h'

/-- `someWait`: `V = 1 + ∑ μ({0}) V(s′)`. The result is `TimeFamExcept`. -/
theorem timeExcept_someWait : TimeFamExcept .someWait id id 0 0 nowRead 1 := by
  have hB := linRead_nowRead
  refine ⟨timeFamBase_id fun μ _ => hB.nonneg μ, fun b hb => ?_, fun h => ?_, one_ne_zero,
    hB.gate_one⟩
  · by_cases h1 : b = .sooner
    · subst h1
      intro μ ν hμ hν h
      have := hν.finite
      refine ENNReal.toReal_mono (measure_ne_top ν _) ?_
      calc μ {0} ≤ μ (Iic 0) := measure_mono (singleton_subset_iff.2 (mem_Iic.2 le_rfl))
        _ ≤ ν (Iic 0) := h 0
        _ = ν (Iio 0 ∪ {0}) := by rw [Iio_union_right]
        _ ≤ ν (Iio 0) + ν {0} := measure_union_le _ _
        _ = ν {0} := by rw [hν.nonneg, zero_add]
    exact hB.cond h1 hb
  · obtain ⟨d, p, hd, hp0, _, h⟩ := h
    have h' := h ⟨1, 1, Measure.dirac 0, 1⟩ 0 (good_one one_pos (isTimeLaw_dirac le_rfl))
      forall_mem_none
    have h2 : nowRead (Measure.dirac d) = 0 := by
      rw [nowRead, Measure.dirac_apply' _ (measurableSet_singleton 0),
        indicator_of_notMem (fun h => hd.ne' (mem_singleton_iff.1 h)), ENNReal.toReal_zero]
    simp only [timeFam, Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons,
      Multiset.sum_zero, hB.gate hp0.le, h2, Real.one_rpow, id, one_mul, mul_one, add_zero] at h'
    linarith

/-- `sooner`: `V = 1 + ∑ₜ μ({t}) V(s′)`: only the chances of single points of time count. The result
is `TimeFamExcept`. -/
theorem timeExcept_sooner : TimeFamExcept .sooner id id 0 0 atomRead 1 := by
  have hB := linRead_atomRead
  refine ⟨timeFamBase_id fun μ _ => hB.nonneg μ, fun b hb => ?_, fun h => ?_, one_ne_zero,
    hB.gate_one⟩
  · by_cases h1 : b = .someWait
    · subst h1
      refine ⟨1, 1, one_pos, one_pos, le_rfl, ?_⟩
      rw [hB.gate zero_le_one, atomRead_dirac]
    exact hB.cond hb h1
  · -- the hour 1 for sure, and a uniform law between 0 and 1
    have hU : IsTimeLaw (volume.restrict (Icc (0 : ℝ) 1)) := by
      refine ⟨?_, by simp⟩
      rw [Measure.restrict_apply measurableSet_Iio]
      refine measure_mono_null (fun t ht => ?_) measure_empty
      exact absurd ht.1 (not_lt.2 ht.2.1)
    have h' := h ⟨1, 1, Measure.dirac 1, 1⟩ (volume.restrict (Icc (0 : ℝ) 1)) 0
      (good_one one_pos (isTimeLaw_dirac zero_le_one)) hU forall_mem_none fun t => by
        show Measure.dirac (1 : ℝ) (Iic t) ≤ _
        rw [Measure.dirac_apply' _ measurableSet_Iic]
        by_cases ht : (1 : ℝ) ≤ t
        · rw [indicator_of_mem (mem_Iic.2 ht), Measure.restrict_apply measurableSet_Iic,
            inter_eq_right.2 fun x (hx : x ∈ Icc (0 : ℝ) 1) => mem_Iic.2 (hx.2.trans ht),
            Real.volume_Icc]
          simp
        · rw [indicator_of_notMem fun h => ht (mem_Iic.1 h)]
          exact zero_le
    have h2 : atomRead (volume.restrict (Icc (0 : ℝ) 1)) = 0 := atomRead_noAtoms fun t =>
      measure_singleton t
    simp only [timeFam, Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons,
      Multiset.sum_zero, atomRead_dirac, h2, Real.one_rpow, id, one_mul, mul_one, add_zero] at h'
    norm_num at h'

/-- `exchange`: `V = 1 + ∑ v^(−1) q κ V(s′)`. The result is `TimeFamExcept`. -/
theorem timeExcept_exchange :
    TimeFamExcept .exchange id id (-1) (-1) (fun μ => laplace 0 μ * laplace 1 μ) 2 := by
  have hB := linRead_laplace (le_refl (0 : ℝ))
  have hB' := linRead_laplace (zero_le_one (α := ℝ))
  refine ⟨timeFamBase_id fun μ _ => mul_nonneg (hB.nonneg μ) (hB'.nonneg μ), fun b hb => ?_,
    fun h => ?_, two_ne_zero, hB.gate_two hB'⟩
  · by_cases h1 : b = .sooner
    · subst h1
      exact fun μ ν hμ hν h => mul_le_mul (laplace_mono le_rfl hμ hν h)
        (laplace_mono zero_le_one hμ hν h) (hB'.nonneg μ) (hB.nonneg ν)
    by_cases h2 : b = .someWait
    · subst h2
      have hc : 0 < expFactor 1 1 := Real.exp_pos _
      refine ⟨1, expFactor 1 1, one_pos, hc, expFactor_le_one zero_le_one zero_le_one, ?_⟩
      show laplace 0 _ * laplace 1 _ ≤ laplace 0 _ * laplace 1 _
      rw [hB.gate hc.le, hB'.gate hc.le, laplace_dirac, laplace_dirac]
      refine mul_le_mul_of_nonneg_right ?_ hc.le
      rw [show expFactor 0 1 = 1 by simp [expFactor]]
      exact expFactor_le_one zero_le_one zero_le_one
    by_cases h3 : b = .sameData
    · subst h3
      exact rfl
    exact hB.mul_cond hB' (-1) h1 h2 hb h3
  · -- `δ_{log 4}/2` and `δ₀/4` count alike, but not together with `δ₀/2`
    have h4 : expFactor 1 (Real.log 4) = 1 / 4 := by
      rw [expFactor, one_mul, Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    have h0 : ∀ d, expFactor 0 d = 1 := fun d => by simp [expFactor]
    have w1 : IsTimeLaw (ENNReal.ofReal (1 / 2) • Measure.dirac (Real.log 4)) :=
      (isTimeLaw_dirac (Real.log_nonneg (by norm_num))).smul (by
        rw [ENNReal.ofReal_le_one]; norm_num)
    have w2 : IsTimeLaw (ENNReal.ofReal (1 / 4) • Measure.dirac (0 : ℝ)) :=
      isTimeLaw_now (by norm_num)
    have w3 : IsTimeLaw (ENNReal.ofReal (1 / 2) • Measure.dirac (0 : ℝ)) :=
      isTimeLaw_now (by norm_num)
    have w4 : IsTimeLaw (ENNReal.ofReal (1 / 2) • Measure.dirac (Real.log 4) +
        ENNReal.ofReal (1 / 2) • Measure.dirac 0) := by
      refine ⟨by rw [_root_.add_apply, w1.nonneg, w3.nonneg, add_zero], ?_⟩
      rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, measure_univ, measure_univ,
        smul_eq_mul, mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ENNReal.ofReal_le_one]
      norm_num
    have w5 : IsTimeLaw (ENNReal.ofReal (1 / 4) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (1 / 2) • Measure.dirac 0) := by
      rw [ofReal_smul_dirac_add (by norm_num) (by norm_num)]
      exact isTimeLaw_now (by norm_num)
    have v1 : ∀ ω, laplace ω (ENNReal.ofReal (1 / 2) • Measure.dirac (Real.log 4)) =
        1 / 2 * expFactor ω (Real.log 4) := fun ω => laplace_ofReal_dirac ω (by norm_num) _
    have h' := h ⟨1, 1, ENNReal.ofReal (1 / 2) • Measure.dirac (Real.log 4), 1⟩
      (ENNReal.ofReal (1 / 4) • Measure.dirac 0) (ENNReal.ofReal (1 / 2) • Measure.dirac 0) 0
      (good_one one_pos w1) w2 w4 w5 forall_mem_none (by
        simp only [timeFam, Multiset.map_cons, Multiset.map_zero, v1, h0, h4,
          hB.gate (show (0 : ℝ) ≤ 1 / 4 by norm_num), hB'.gate (show (0 : ℝ) ≤ 1 / 4 by norm_num)]
        norm_num)
    simp only [timeFam, Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons,
      Multiset.sum_zero, hB.add _ _ w1 w3, hB'.add _ _ w1 w3, hB.add _ _ w2 w3, hB'.add _ _ w2 w3,
      v1, h0, h4, hB.gate (show (0 : ℝ) ≤ 1 / 4 by norm_num),
      hB'.gate (show (0 : ℝ) ≤ 1 / 4 by norm_num), hB.gate (show (0 : ℝ) ≤ 1 / 2 by norm_num),
      hB'.gate (show (0 : ℝ) ≤ 1 / 2 by norm_num), Real.one_rpow, id] at h'
    norm_num at h'

/-- `split`: `V = 1 + ∑ v q V(s′)`, with `ζ = 1`. The result is `TimeFamExcept`. -/
theorem timeExcept_split : TimeFamExcept .split id id 1 1 (laplace 0) 1 := by
  have hB := linRead_laplace (le_refl (0 : ℝ))
  have h0 := laplace_waits (le_refl (0 : ℝ))
  refine ⟨timeFamBase_id fun μ _ => hB.nonneg μ, fun b hb => ?_, fun h => ?_, one_ne_zero,
    hB.gate_one⟩
  · cases b with
    | theEnd => exact rfl
    | sameData => exact rfl
    | separate => exact ⟨0, fun y => (add_zero y).symm⟩
    | flat => exact hB.cond (a := .flat) nofun nofun
    | sooner => exact h0.1
    | someWait => exact h0.2
    | exchange => exact hB.cond (a := .exchange) nofun nofun
    | unit => exact hB.cond (a := .unit) nofun nofun
    | split => exact absurd rfl hb
  · have h' := h ⟨1, 1, Measure.dirac 0, 1⟩ 1 1 0 one_pos one_pos
      (good_one one_pos (isTimeLaw_dirac le_rfl)) forall_mem_none
    have hh : (0 : ℝ) ≤ 1 / (1 + 1) := by norm_num
    simp only [timeFam, Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons,
      Multiset.sum_zero, hB.now, hB.gate hh, Real.rpow_one, id] at h'
    norm_num at h'

end WholeCount

end SafeAgents

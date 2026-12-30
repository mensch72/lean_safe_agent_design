import SafeAgents.Power.RandTime
import Mathlib.Analysis.Convex.Integral

/-!
# Two rates: waits of all laws

`notes/two-rates.md`, Section 3 and Section 10 (2): with random stays the factor of a person is
`a = (E e^(−ω_H D))^ζ = (disc ω_H D)^ζ` and the factor of the robot is `g = E e^(−ω_r D)`.

* **`expFactor_pow_eq`**: `e^(−ω t) ^ ζ = e^(−ζ ω t)`.
* **`disc_rpow_le`**: for `ζ ≥ 1` and `ω_H ≥ 0`, Jensen's inequality gives
  `(disc ω_H d)^ζ ≤ disc (ζ ω_H) d`.
* **`disc_le_disc`**, **`disc_lt_disc`**: the discount falls with the rate, and strictly so on a
  stay that is not sure zero.
* **`disc_rpow_lt_disc`**: for `ζ ≥ 1`, `ω_H ≥ 0`, `ω_r ≥ 0` and `ω_r < ζ ω_H`,
  `(disc ω_H d)^ζ < disc ω_r d` for every stay that is not sure zero — the factor `a < g` of
  "Axiom A holds for stays of all laws if `ζ ω_H > ω_r` and `ζ ≥ 1`".
* **`not_disc_rpow_lt_disc_sure`**: if `ζ ω_H ≤ ω_r`, every sure stay of positive length has
  `¬ (disc ω_H d)^ζ < disc ω_r d`.
* **`twoPoint`**, **`disc_twoPoint`**, **`disc_twoPoint_half`**: the stay that is short with
  probability `p` and long otherwise, with discount `p e^(−ω ε) + (1 − p) e^(−ω T)`; for
  `p = 1/2` and `ε = 0` it is `(1 + e^(−ω T))/2`.
* **`exists_twoPoint_not_lt`**, **`twoPoint_pos`**: if `ζ < 1`, a long enough two-point stay has
  `(disc ω_H d)^ζ ≥ disc ω_r d`, so Axiom A fails for stays of all laws.
* **`disc_rpow_lt_disc_all_iff`**: for `ζ > 0` and positive rates, `(disc ω_H d)^ζ < disc ω_r d`
  for every stay that is not sure zero exactly if `ζ ≥ 1` and `ω_r < ζ ω_H`.
* **`disc_rpow_lt_disc_all_iff_equal_rates`**: if `ω_H = ω_r`, this is `1 < ζ`.
-/

namespace SafeAgents

namespace TwoRates

open MeasureTheory Filter
open scoped ENNReal

/-- `e^(−ω t)` raised to `ζ` is `e^(−ζ ω t)`. -/
theorem expFactor_pow_eq (ω ζ t : ℝ) : expFactor ω t ^ ζ = expFactor (ζ * ω) t := by
  rw [expFactor, expFactor, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1
  ring

/-- **Jensen's inequality for the discount of a random stay**: for `ζ ≥ 1` and `ω_H ≥ 0`,
`(disc ω_H d)^ζ ≤ disc (ζ ω_H) d`. -/
theorem disc_rpow_le {ζ ωH : ℝ} (hζ : 1 ≤ ζ) (hω : 0 ≤ ωH) (d : RandTime) :
    RandTime.disc ωH d ^ ζ ≤ RandTime.disc (ζ * ωH) d := by
  have hζ0 : 0 < ζ := zero_lt_one.trans_le hζ
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ ζ) := convexOn_rpow hζ
  have hcont : ContinuousOn (fun x : ℝ => x ^ ζ) (Set.Ici (0 : ℝ)) :=
    (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ ζ)).continuousOn
  have hfs : ∀ᵐ t ∂d.law, expFactor ωH t ∈ Set.Ici (0 : ℝ) := by
    filter_upwards with t
    exact (Real.exp_pos _).le
  have hfi : Integrable (expFactor ωH) d.law := d.isTimeLaw.integrable hω
  have hω' : 0 ≤ ζ * ωH := mul_nonneg hζ0.le hω
  have hgi : Integrable ((fun x : ℝ => x ^ ζ) ∘ expFactor ωH) d.law := by
    have h := d.isTimeLaw.integrable hω'
    refine h.congr (Eventually.of_forall fun t => ?_)
    exact (expFactor_pow_eq ωH ζ t).symm
  have hJ := hconv.map_integral_le hcont isClosed_Ici hfs hfi hgi
  have hint : ∫ t, expFactor ωH t ^ ζ ∂d.law = ∫ t, expFactor (ζ * ωH) t ∂d.law :=
    integral_congr_ae (Eventually.of_forall fun t => expFactor_pow_eq ωH ζ t)
  show (∫ t, expFactor ωH t ∂d.law) ^ ζ ≤ ∫ t, expFactor (ζ * ωH) t ∂d.law
  rw [← hint]
  simpa using hJ


/-- **The discount falls with the rate**: for `0 ≤ ω ≤ ω'`, `disc ω' d ≤ disc ω d`. -/
theorem disc_le_disc {ω ω' : ℝ} (hω : 0 ≤ ω) (hlt : ω ≤ ω') (d : RandTime) :
    RandTime.disc ω' d ≤ RandTime.disc ω d := by
  have hle : ∀ᵐ t ∂d.law, expFactor ω' t ≤ expFactor ω t := by
    filter_upwards [d.isTimeLaw.ae_nonneg] with t ht
    exact Real.exp_le_exp.2 (by nlinarith)
  exact integral_mono_ae (d.isTimeLaw.integrable (hω.trans hlt))
    (d.isTimeLaw.integrable hω) hle

/-- **The discount falls strictly with the rate** on a stay that is not sure zero: for
`0 ≤ ω < ω'` and `0 < d`, `disc ω' d < disc ω d`. -/
theorem disc_lt_disc {ω ω' : ℝ} (hω : 0 ≤ ω) (hlt : ω < ω') {d : RandTime} (hd : 0 < d) :
    RandTime.disc ω' d < RandTime.disc ω d := by
  have hω' : 0 ≤ ω' := hω.trans hlt.le
  refine lt_of_le_of_ne (disc_le_disc hω hlt.le d) ?_
  intro heq
  have hi' := d.isTimeLaw.integrable hω'
  have hi := d.isTimeLaw.integrable hω
  have hdiff : ∫ t, (expFactor ω t - expFactor ω' t) ∂d.law = 0 := by
    rw [integral_sub hi hi']
    have e : ∫ t, expFactor ω' t ∂d.law = ∫ t, expFactor ω t ∂d.law := heq
    rw [e, sub_self]
  have hnn : ∀ᵐ t ∂d.law, 0 ≤ expFactor ω t - expFactor ω' t := by
    filter_upwards [d.isTimeLaw.ae_nonneg] with t ht
    exact sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith))
  have h2 := (integral_eq_zero_iff_of_nonneg_ae hnn (hi.sub hi')).1 hdiff
  have h3 : ∀ᵐ t ∂d.law, t = 0 := by
    filter_upwards [h2] with t ht
    have e : Real.exp (-(ω * t)) = Real.exp (-(ω' * t)) := by
      have : expFactor ω t - expFactor ω' t = 0 := ht
      have e2 : expFactor ω t = expFactor ω' t := sub_eq_zero.1 this
      exact e2
    have e3 : -(ω * t) = -(ω' * t) := Real.exp_eq_exp.1 e
    have hne : ω' - ω ≠ 0 := sub_ne_zero.2 hlt.ne'
    have : -(ω * t) + ω' * t = 0 := by linarith
    have h4 : (ω' - ω) * t = 0 := by ring_nf; linarith
    exact (mul_eq_zero.1 h4).resolve_left hne
  have h0 : d = 0 := by
    refine RandTime.ext ?_
    have e4 : d.law.map (fun t => t) = d.law.map (fun _ => (0 : ℝ)) := Measure.map_congr h3
    rw [show (fun t : ℝ => t) = id from rfl, Measure.map_id, Measure.map_const, d.mass,
      one_smul] at e4
    rw [RandTime.law_zero, e4]
  exact hd.ne' h0

/-- **Axiom A for waits of all laws, the factor**: for `ζ ≥ 1`, `ω_H ≥ 0`, `ω_r ≥ 0` and
`ω_r < ζ ω_H`, every stay that is not sure zero has `(disc ω_H d)^ζ < disc ω_r d`, that is
`a < g` for every law. -/
theorem disc_rpow_lt_disc {ζ ωH ωr : ℝ} (hζ : 1 ≤ ζ) (hωH : 0 ≤ ωH) (hωr : 0 ≤ ωr)
    (hrate : ωr < ζ * ωH) {d : RandTime} (hd : 0 < d) :
    RandTime.disc ωH d ^ ζ < RandTime.disc ωr d :=
  (disc_rpow_le hζ hωH d).trans_lt (disc_lt_disc hωr hrate hd)


/-- **The converse on sure stays**: if `ζ ω_H ≤ ω_r` (`ζ > 0`), a sure stay of positive length has
`¬ (disc ω_H d)^ζ < disc ω_r d`, so Axiom A fails for this law. -/
theorem not_disc_rpow_lt_disc_sure {ζ ωH ωr : ℝ} (hrate : ζ * ωH ≤ ωr) {t : ℝ} (ht : 0 < t) :
    ¬ RandTime.disc ωH (RandTime.sure t) ^ ζ < RandTime.disc ωr (RandTime.sure t) := by
  rw [RandTime.disc_sure ωH ht.le, RandTime.disc_sure ωr ht.le, expFactor_pow_eq]
  intro h
  rw [expFactor, expFactor, Real.exp_lt_exp] at h
  nlinarith


/-! ### Two-point laws -/

/-- **A stay that is short with probability `p` and long otherwise**: the law
`p • δ_ε + (1 − p) • δ_T` on `[0, ∞)`. -/
noncomputable def twoPoint (p : ℝ≥0∞) (ε T : ℝ) (hε : 0 ≤ ε) (hT : 0 ≤ T) (hp : p ≤ 1) :
    RandTime where
  law := p • Measure.dirac ε + (1 - p) • Measure.dirac T
  nonneg := by
    have h1 : ε ∉ Set.Iio (0 : ℝ) := by simpa using hε
    have h2 : T ∉ Set.Iio (0 : ℝ) := by simpa using hT
    rw [add_apply, smul_apply, smul_apply]
    rw [Measure.dirac_apply' _ measurableSet_Iio, Measure.dirac_apply' _ measurableSet_Iio]
    simp [h1, h2]
  mass := by
    rw [add_apply, smul_apply, smul_apply]
    simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    exact add_tsub_cancel_of_le hp

/-- the two parts of a two-point law are laws of a wait. -/
theorem twoPoint_part (p : ℝ≥0∞) (ε : ℝ) (hε : 0 ≤ ε) (hp : p ≤ 1) :
    IsTimeLaw (p • Measure.dirac ε) where
  nonneg := by
    have h1 : ε ∉ Set.Iio (0 : ℝ) := by simpa using hε
    rw [smul_apply, Measure.dirac_apply' _ measurableSet_Iio]
    simp [h1]
  le_one := by
    rw [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    exact hp

/-- **The discount of a two-point stay** is the weighted sum of the two discounts. -/
theorem disc_twoPoint (ω : ℝ) (hω : 0 ≤ ω) (p : ℝ≥0∞) (ε T : ℝ) (hε : 0 ≤ ε) (hT : 0 ≤ T)
    (hp : p ≤ 1) :
    RandTime.disc ω (twoPoint p ε T hε hT hp) =
      p.toReal * expFactor ω ε + (1 - p).toReal * expFactor ω T := by
  unfold RandTime.disc
  show laplace ω (p • Measure.dirac ε + (1 - p) • Measure.dirac T) = _
  rw [laplace_add hω (twoPoint_part p ε hε hp) (twoPoint_part (1 - p) T hT (tsub_le_self))]
  rw [laplace_smul_dirac, laplace_smul_dirac]


/-- **The discount of the stay `0` with probability `1/2` and `T` otherwise**:
`(1 + e^(−ω T)) / 2`. -/
theorem disc_twoPoint_half (ω T : ℝ) (hω : 0 ≤ ω) (hT : 0 ≤ T) :
    RandTime.disc ω (twoPoint (1 / 2) 0 T le_rfl hT (by norm_num)) =
      (1 + expFactor ω T) / 2 := by
  rw [disc_twoPoint ω hω]
  have h1 : ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by norm_num
  have h2 : ((1 - 1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by norm_num
  rw [h1, h2]
  simp [expFactor]
  ring


/-- **Axiom A fails for stays of all laws when `ζ < 1`**: there is a two-point stay with
`(disc ω_H d)^ζ ≥ disc ω_r d` (take the short stay `0` with probability `1/2` and a long stay
`T` with probability `1/2`). -/
theorem exists_twoPoint_not_lt {ζ ωH ωr : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hωH : 0 ≤ ωH)
    (hωr : 0 < ωr) :
    ∃ T : ℝ, ∃ hT : 0 ≤ T, 0 < T ∧
      ¬ RandTime.disc ωH (twoPoint (1 / 2) 0 T le_rfl hT (by norm_num)) ^ ζ <
        RandTime.disc ωr (twoPoint (1 / 2) 0 T le_rfl hT (by norm_num)) := by
  set δ : ℝ := (1 / 2 : ℝ) ^ ζ - 1 / 2 with hδdef
  have hδpos : 0 < δ := by
    have h : (1 / 2 : ℝ) < (1 / 2 : ℝ) ^ ζ := by
      simpa using Real.rpow_lt_rpow_of_exponent_gt (x := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num) hζ1
    linarith
  have hδle : δ ≤ 1 := by
    have h1 : (1 / 2 : ℝ) ^ ζ ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hζ0.le
    linarith
  set T : ℝ := Real.log (1 / δ) / ωr with hTdef
  have hT : 0 ≤ T := by
    apply div_nonneg _ hωr.le
    apply Real.log_nonneg
    rw [le_div_iff₀ hδpos]
    linarith
  have hTpos : 0 < T := by
    rw [hTdef]
    apply div_pos _ hωr
    apply Real.log_pos
    rw [lt_div_iff₀ hδpos]
    have h1 : (1 / 2 : ℝ) ^ ζ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hζ0
    linarith
  refine ⟨T, hT, hTpos, ?_⟩
  have hexp : expFactor ωr T = δ := by
    rw [expFactor, hTdef]
    have harg : -(ωr * (Real.log (1 / δ) / ωr)) = -Real.log (1 / δ) := by
      field_simp [hωr.ne']
    rw [harg, Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < 1 / δ)]
    field_simp [hδpos.ne']
  have hωr0 : 0 ≤ ωr := hωr.le
  rw [disc_twoPoint_half ωr T hωr0 hT, disc_twoPoint_half ωH T hωH hT, hexp]
  have hx0 : 0 ≤ expFactor ωH T := (Real.exp_pos _).le
  have hge : (1 / 2 : ℝ) ^ ζ ≤ ((1 + expFactor ωH T) / 2) ^ ζ := by
    apply Real.rpow_le_rpow (by norm_num) _ hζ0.le
    linarith
  have hδ' : (1 / 2 : ℝ) ^ ζ = 1 / 2 + δ := by rw [hδdef]; ring
  rw [hδ'] at hge
  intro hlt
  linarith


/-- **A two-point stay with `0 < p < 1` and `0 < T` is not sure zero.** -/
theorem twoPoint_pos {p : ℝ≥0∞} {ε T : ℝ} (hε : 0 ≤ ε) (hT : 0 ≤ T) (hp : p ≤ 1)
    (hp1 : p < 1) (hTpos : 0 < T) :
    0 < twoPoint p ε T hε hT hp := by
  rw [lt_iff_le_not_ge]
  refine ⟨RandTime.zero_le _, fun hle => ?_⟩
  have h0 : ((0 : RandTime).law) (Set.Ici (T / 2)) = 0 := by
    rw [RandTime.law_zero, Measure.dirac_apply' _ measurableSet_Ici]
    have hpos : (0 : ℝ) < T / 2 := by linarith
    simp [hpos.not_ge]
  have hle' := hle (T / 2)
  rw [h0] at hle'
  have hge : 1 - p ≤ (twoPoint p ε T hε hT hp).law (Set.Ici (T / 2)) := by
    show 1 - p ≤ (p • Measure.dirac ε + (1 - p) • Measure.dirac T) (Set.Ici (T / 2))
    rw [add_apply, smul_apply, smul_apply]
    have hTm : T ∈ Set.Ici (T / 2) := by simp; linarith
    rw [Measure.dirac_apply_of_mem hTm]
    simp only [smul_eq_mul, mul_one]
    calc 1 - p = 0 + (1 - p) := by rw [zero_add]
      _ ≤ p * Measure.dirac ε (Set.Ici (T / 2)) + (1 - p) := by
            gcongr
            exact zero_le
  have hpos : 0 < 1 - p := tsub_pos_iff_lt.2 hp1
  exact not_lt_of_ge hle' (lt_of_lt_of_le hpos hge)

/-- **Axiom A for waits of all laws, the factor condition**: for `ζ > 0` and positive rates,
`(disc ω_H d)^ζ < disc ω_r d` for every stay that is not sure zero exactly if `ζ ≥ 1` and
`ω_r < ζ ω_H`. -/
theorem disc_rpow_lt_disc_all_iff {ζ ωH ωr : ℝ} (hζ0 : 0 < ζ) (hωH : 0 < ωH) (hωr : 0 < ωr) :
    (∀ d : RandTime, 0 < d → RandTime.disc ωH d ^ ζ < RandTime.disc ωr d) ↔
      1 ≤ ζ ∧ ωr < ζ * ωH := by
  constructor
  · intro h
    constructor
    · by_contra hζ1
      have hlt : ζ < 1 := lt_of_not_ge hζ1
      obtain ⟨T, hT, hTpos, hnot⟩ := exists_twoPoint_not_lt hζ0 hlt hωH.le hωr
      have hp : (1 / 2 : ℝ≥0∞) ≤ 1 := by norm_num
      have hpos := twoPoint_pos (p := (1 / 2 : ℝ≥0∞)) (ε := 0) (T := T) le_rfl hT hp
        (by norm_num) hTpos
      exact hnot (h _ hpos)
    · by_contra hle
      have hrate : ζ * ωH ≤ ωr := le_of_not_gt hle
      have hnot := not_disc_rpow_lt_disc_sure hrate (t := 1) one_pos
      exact hnot (h _ (RandTime.sure_pos one_pos))
  · rintro ⟨hζ1, hrate⟩ d hd
    exact disc_rpow_lt_disc hζ1 hωH.le hωr.le hrate hd


/-- **Equal rates: Axiom A for stays of all laws says `ζ > 1`** (the "one hazard" of Section 3).
If both rates only say how likely everything ends, `ω_H = ω_r`, and the factor condition for
stays of all laws holds exactly if `1 < ζ`. -/
theorem disc_rpow_lt_disc_all_iff_equal_rates {ζ ωr : ℝ} (hζ0 : 0 < ζ) (hωr : 0 < ωr) :
    (∀ d : RandTime, 0 < d → RandTime.disc ωr d ^ ζ < RandTime.disc ωr d) ↔ 1 < ζ := by
  have h := disc_rpow_lt_disc_all_iff (ωH := ωr) hζ0 hωr hωr
  rw [h]
  constructor
  · rintro ⟨h1, h2⟩
    nlinarith
  · intro h
    constructor
    · linarith
    · nlinarith

end TwoRates

end SafeAgents

import Mathlib.MeasureTheory.Measure.Continuity
import Trial.Power.RandTime
import Trial.Power.WholeLowSat

/-!
# Trial: every discount of random durations is a Laplace transform

A discount of random durations (`RandTime.lean`) is *affine* if the discount of a mixture is the
mean of the discounts: if `d` is `d₁` with the probability `w` and `d₂` otherwise, then
`a(d) = w a(d₁) + (1 − w) a(d₂)` (`RandTime.IsAffine`). This says that a random duration may be
described as a whole or in two stages.

**The main theorem** (`RandTime.eq_disc`): a function `a` of random durations that is multiplicative
for durations one after the other, affine, positive, and below 1 for a duration that is not 0
(`IsDisc a`, `IsAffine a`) is `E[e^(−ω D)]` for some `ω > 0`. No continuity and no order is assumed.
Conversely every such expectation has these properties (`RandTime.isDisc_disc`, `isAffine_disc`).

The positivity matters: `E[e^(−ω D); D is an atom of its law]` is multiplicative and affine, and 0
for a duration with a density.

**The proof.** On sure durations `a` is an exponential (`isDisc_real`). A duration `d ≤ ε` has a
discount near 1: with an exponential duration `E` of rate 1, the law of `d + E` is at least
`e^(−ε)` times that of `ε + E` (`expo_shift_le`), so `a(d) a(E) ≥ e^(−ε) a(ε) a(E)`. An arbitrary
law is cut into pieces of the length `ε`, on each of which `a` and the Laplace transform differ by
little, and a tail.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open MeasureTheory Set Filter ProbabilityTheory WholeLow
open scoped ENNReal Topology

namespace RandTime

/-! ### Mixtures -/

/-- **A mixture of two random durations**: `d` is `d₁` with the probability `w` and `d₂` otherwise.

* `w`: the probability
* `d`: the mixture
* `d₁`, `d₂`: the two parts

The result is a proposition on the laws. -/
def IsMix (w : ℝ) (d d₁ d₂ : RandTime) : Prop :=
  d.law = ENNReal.ofReal w • d₁.law + ENNReal.ofReal (1 - w) • d₂.law

/-- **Affine**: the value at a mixture is the mean of the values at its parts, so a random duration
may be described as a whole or in two stages.

* `a`: the function of random durations

The result is a proposition. -/
def IsAffine (a : RandTime → ℝ) : Prop := ∀ (w : ℝ) (d d₁ d₂ : RandTime), 0 < w → w < 1 →
  IsMix w d d₁ d₂ → a d = w * a d₁ + (1 - w) * a d₂

/-- a law that is a sum of two measures, neither of which is 0, is a mixture.

* `d`: the random duration
* `m₁`, `m₂`: the two measures (implicit)
* `h`: the law of `d` is their sum
* `h1`, `h2`: neither has the mass 0

The result is the two parts and the probability of the first, with the two measures as multiples. -/
theorem exists_mix (d : RandTime) {m₁ m₂ : Measure ℝ} (h : d.law = m₁ + m₂) (h1 : m₁ univ ≠ 0)
    (h2 : m₂ univ ≠ 0) : ∃ (w : ℝ) (d₁ d₂ : RandTime), 0 < w ∧ w < 1 ∧
      m₁ = ENNReal.ofReal w • d₁.law ∧ m₂ = ENNReal.ofReal (1 - w) • d₂.law := by
  have hs : m₁ univ + m₂ univ = 1 := by rw [← add_apply, ← h, d.mass]
  have hz : m₁ (Iio 0) + m₂ (Iio 0) = 0 := by rw [← add_apply, ← h, d.nonneg]
  have f1 : m₁ univ ≠ ∞ := ((le_self_add.trans hs.le).trans_lt ENNReal.one_lt_top).ne
  have f2 : m₂ univ ≠ ∞ := ((le_add_self.trans hs.le).trans_lt ENNReal.one_lt_top).ne
  have z1 : m₁ (Iio 0) = 0 := (add_eq_zero.1 hz).1
  have z2 : m₂ (Iio 0) = 0 := (add_eq_zero.1 hz).2
  have hw2 : 1 - (m₁ univ).toReal = (m₂ univ).toReal := by
    have := congrArg ENNReal.toReal hs
    rw [ENNReal.toReal_add f1 f2, ENNReal.toReal_one] at this
    linarith
  have p1 : 0 < (m₁ univ).toReal := ENNReal.toReal_pos h1 f1
  have p2 : 0 < (m₂ univ).toReal := ENNReal.toReal_pos h2 f2
  let mk : ∀ m : Measure ℝ, m (Iio 0) = 0 → m univ ≠ 0 → m univ ≠ ∞ → RandTime := fun m a b c =>
    { law := (m univ)⁻¹ • m
      nonneg := by rw [smul_apply, a, smul_zero]
      mass := by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel b c] }
  have key : ∀ (m : Measure ℝ) (a : m (Iio 0) = 0) (b : m univ ≠ 0) (c : m univ ≠ ∞),
      m = ENNReal.ofReal (m univ).toReal • (mk m a b c).law := fun m a b c => by
    show m = _ • (m univ)⁻¹ • m
    rw [ENNReal.ofReal_toReal c, smul_smul, ENNReal.mul_inv_cancel b c, one_smul]
  refine ⟨(m₁ univ).toReal, mk m₁ z1 h1 f1, mk m₂ z2 h2 f2, p1, by linarith, key m₁ z1 h1 f1, ?_⟩
  rw [hw2]
  exact key m₂ z2 h2 f2

/-- the discount of a duration whose law is at least a multiple of another law.

* `a`: a function with values that are not negative (implicit)
* `hA`: it is affine
* `h0`: its values are not negative
* `c`: the factor (implicit)
* `hc`: it is positive
* `d`, `d₁`: the two durations (implicit)
* `h`: the law of `d` is at least `c` times that of `d₁`

The result is `c * a d₁ ≤ a d`. -/
theorem mul_le_of_le {a : RandTime → ℝ} (hA : IsAffine a) (h0 : ∀ d, 0 ≤ a d) {c : ℝ} (hc : 0 < c)
    {d d₁ : RandTime} (h : ENNReal.ofReal c • d₁.law ≤ d.law) : c * a d₁ ≤ a d := by
  have hle : ENNReal.ofReal c ≤ 1 := by
    have e := h univ
    rwa [smul_apply, d₁.mass, d.mass, smul_eq_mul, mul_one] at e
  have hc1 : c ≤ 1 := by rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff one_pos.le] at hle
  have : IsFiniteMeasure (ENNReal.ofReal c • d₁.law) := ⟨(h univ).trans_lt (by
    rw [d.mass]; exact ENNReal.one_lt_top)⟩
  have e : d.law = ENNReal.ofReal c • d₁.law + (d.law - ENNReal.ofReal c • d₁.law) := by
    rw [add_comm, Measure.sub_add_cancel_of_le h]
  rcases hc1.lt_or_eq with hlt | rfl
  · have h2 : (d.law - ENNReal.ofReal c • d₁.law) univ ≠ 0 := fun h2 => by
      have e1 := congrArg (fun m : Measure ℝ => m univ) e
      simp only [add_apply, smul_apply, d.mass, d₁.mass, h2, smul_eq_mul, mul_one,
        add_zero] at e1
      rw [eq_comm, ENNReal.ofReal_eq_one] at e1
      exact hlt.ne e1
    have h1 : (ENNReal.ofReal c • d₁.law) univ ≠ 0 := by
      rw [smul_apply, d₁.mass, smul_eq_mul, mul_one]
      exact (ENNReal.ofReal_pos.2 hc).ne'
    obtain ⟨w, e₁, e₂, hw0, hw1, k1, k2⟩ := exists_mix d e h1 h2
    have hwc : w = c := by
      have e1 := congrArg (fun m : Measure ℝ => m univ) k1
      simp only [smul_apply, d₁.mass, e₁.mass, smul_eq_mul, mul_one] at e1
      exact ((ENNReal.ofReal_eq_ofReal_iff hc.le hw0.le).1 e1).symm
    subst hwc
    have hd : e₁ = d₁ := RandTime.ext (by
      have hne : ENNReal.ofReal w ≠ 0 := (ENNReal.ofReal_pos.2 hw0).ne'
      have k3 := congrArg (fun m : Measure ℝ => (ENNReal.ofReal w)⁻¹ • m) k1
      simp only [smul_smul, ENNReal.inv_mul_cancel hne ENNReal.ofReal_ne_top, one_smul] at k3
      exact k3.symm)
    subst hd
    rw [hA w d e₁ e₂ hw0 hw1 (by rw [IsMix, ← k1, ← k2]; exact e)]
    linarith [mul_nonneg (sub_nonneg.2 hc1) (h0 e₂)]
  · rw [ENNReal.ofReal_one, one_smul] at h
    have hd : d₁ = d := RandTime.ext (Measure.eq_of_le_of_measure_univ_eq h (by
      rw [d.mass, d₁.mass]))
    rw [hd, one_mul]

/-! ### The Laplace transform is an affine discount -/

/-- the Laplace transform is affine.

* `ω`: the discount rate (implicit)
* `hω`: `0 ≤ ω`

The result is `IsAffine (disc ω)`. -/
theorem isAffine_disc {ω : ℝ} (hω : 0 ≤ ω) : IsAffine (disc ω) := fun w d d₁ d₂ h0 h1 h => by
  have i1 := (d₁.isTimeLaw.integrable hω).smul_measure (c := ENNReal.ofReal w) ENNReal.ofReal_ne_top
  have i2 := (d₂.isTimeLaw.integrable hω).smul_measure (c := ENNReal.ofReal (1 - w))
    ENNReal.ofReal_ne_top
  rw [disc, laplace, h, integral_add_measure i1 i2, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal h0.le, ENNReal.toReal_ofReal (sub_nonneg.2 h1.le)]
  rfl

/-- **The Laplace transform is a discount.**

* `ω`: the discount rate (implicit)
* `hω`: `0 < ω`

The result is `IsDisc (disc ω)`. -/
theorem isDisc_disc {ω : ℝ} (hω : 0 < ω) : IsDisc (disc ω) where
  zero := by
    show disc ω (sure 0) = 1
    rw [disc_sure ω le_rfl, expFactor, mul_zero, neg_zero, Real.exp_zero]
  add d d' _ _ := disc_add ω d d'
  pos d _ := (disc_mem hω.le d).1
  lt_one _ hd := disc_lt_one hω hd

/-! ### Short durations -/

/-- the exponential random duration with the rate 1, a device for the proof. -/
noncomputable def expo : RandTime where
  law := expMeasure 1
  nonneg := by
    rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio]
    exact lintegral_gammaPDF_of_nonpos le_rfl
  mass := (isProbabilityMeasure_expMeasure one_pos).measure_univ

/-- an integral against the shifted exponential law.

* `hf`: `Measurable f`
* `s`: the shift
* `f`: the function, measurable

The result is `∫⁻ y, f (s + y) dE(y) = ∫⁻ x, e(x − s) f x dx` with the density `e`. -/
theorem lintegral_expo_shift (s : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f (s + y) ∂expo.law = ∫⁻ x, exponentialPDF 1 (x - s) * f x := by
  have hm : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  show ∫⁻ y, f (s + y) ∂(volume.withDensity (exponentialPDF 1)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hm (by fun_prop),
    ← lintegral_add_left_eq_self (fun x => exponentialPDF 1 (x - s) * f x) s]
  refine lintegral_congr fun y => ?_
  rw [add_sub_cancel_left]
  rfl

/-- the density of the exponential law, for two shifts.

* `s`, `ε`: the shifts (implicit)
* `hs`, `hs'`: `0 ≤ s ≤ ε`
* `x`: the point

The result is `e^(−ε) e(x − ε) ≤ e(x − s)`. -/
theorem exponentialPDF_shift {s ε : ℝ} (hs : 0 ≤ s) (hs' : s ≤ ε) (x : ℝ) :
    ENNReal.ofReal (Real.exp (-ε)) * exponentialPDF 1 (x - ε) ≤ exponentialPDF 1 (x - s) := by
  rcases lt_or_ge x ε with hx | hx
  · rw [exponentialPDF_of_neg (sub_neg.2 hx), mul_zero]
    exact zero_le
  · rw [exponentialPDF_of_nonneg (sub_nonneg.2 hx), exponentialPDF_of_nonneg (by linarith),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [one_mul, one_mul, one_mul, one_mul, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)

/-- **A short duration changes the exponential law by little**: for `d ≤ ε` the law of `d + E` is at
least `e^(−ε)` times that of `ε + E`.

* `d`: the duration (implicit)
* `ε`: the bound (implicit)
* `hε`: it is not negative
* `hd`: `d` is at most `ε`

The result is that comparison of laws. -/
theorem expo_shift_le {d : RandTime} {ε : ℝ} (hε : 0 ≤ ε) (hd : d.law (Ioi ε) = 0) :
    ENNReal.ofReal (Real.exp (-ε)) • (sure ε + expo).law ≤ (d + expo).law := by
  refine Measure.le_iff.2 fun B hB => ?_
  have hf : Measurable (B.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hB
  have hae : ∀ᵐ s ∂d.law, 0 ≤ s ∧ s ≤ ε := by
    have h1 : ∀ᵐ s ∂d.law, s ≤ ε := by
      rw [ae_iff]
      simp only [not_le]
      exact hd
    filter_upwards [d.isTimeLaw.ae_nonneg, h1] with s h1 h2 using ⟨h1, h2⟩
  have key : ∀ e : RandTime, (e + expo).law B
      = ∫⁻ s, ∫⁻ x, exponentialPDF 1 (x - s) * B.indicator 1 x ∂volume ∂e.law := fun e => by
    rw [law_add, ← lintegral_indicator_one hB, Measure.lintegral_conv hf]
    exact lintegral_congr fun s => lintegral_expo_shift s hf
  rw [smul_apply, key, key, law_sure hε, lintegral_dirac, smul_eq_mul,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h2 : ∀ᵐ s ∂d.law, ∫⁻ x, ENNReal.ofReal (Real.exp (-ε)) *
      (exponentialPDF 1 (x - ε) * B.indicator 1 x) ≤
        ∫⁻ x, exponentialPDF 1 (x - s) * B.indicator 1 x := by
    filter_upwards [hae] with s hs
    refine lintegral_mono fun x => ?_
    rw [← mul_assoc]
    gcongr
    exact exponentialPDF_shift hs.1 hs.2 x
  calc _ = ∫⁻ _, ∫⁻ x, ENNReal.ofReal (Real.exp (-ε)) *
        (exponentialPDF 1 (x - ε) * B.indicator 1 x) ∂volume ∂d.law := by
          rw [lintegral_const, d.mass, mul_one]
    _ ≤ _ := lintegral_mono_ae h2

/-! ### The theorem -/

section Main

variable {a : RandTime → ℝ}

/-- a discount is positive at every random duration.

* `a`: the discount (implicit)
* `h`: it is one
* `d`: the duration

The result is `0 < a d`. -/
theorem _root_.SafeAgents.WholeLow.IsDisc.pos_rand (h : IsDisc a) (d : RandTime) : 0 < a d :=
  h.pos' (RandTime.zero_le d)

/-- a discount is at most 1 at every random duration.

* `a`: the discount (implicit)
* `h`: it is one
* `d`: the duration

The result is `a d ≤ 1`. -/
theorem _root_.SafeAgents.WholeLow.IsDisc.le_one_rand (h : IsDisc a) (d : RandTime) : a d ≤ 1 :=
  h.le_one (RandTime.zero_le d)

/-- **A short duration has a discount near 1.**

* `a`: the discount (implicit)
* `h`: it is one
* `hA`: it is affine
* `d`: the duration (implicit)
* `ε`: the bound (implicit)
* `hε`: it is not negative
* `hd`: `d` is at most `ε`

The result is `e^(−ε) a(ε) ≤ a(d)`. -/
theorem le_disc_short (h : IsDisc a) (hA : IsAffine a) {d : RandTime} {ε : ℝ} (hε : 0 ≤ ε)
    (hd : d.law (Ioi ε) = 0) : Real.exp (-ε) * a (sure ε) ≤ a d := by
  have h1 := mul_le_of_le hA (fun e => (h.pos_rand e).le) (Real.exp_pos (-ε)) (expo_shift_le hε hd)
  rw [h.add _ _ (RandTime.zero_le _) (RandTime.zero_le _),
    h.add _ _ (RandTime.zero_le _) (RandTime.zero_le _), ← mul_assoc] at h1
  exact le_of_mul_le_mul_right h1 (h.pos_rand expo)

/-- a duration of at least `ε` is `ε` and a rest.

* `d`: the duration (implicit)
* `ε`: the bound (implicit)
* `hε`: it is not negative
* `hd`: `d` is at least `ε`

The result is the rest, with its law. -/
theorem exists_rest {d : RandTime} {ε : ℝ} (hε : 0 ≤ ε) (hd : d.law (Iio ε) = 0) :
    ∃ d' : RandTime, d = sure ε + d' ∧ ∀ t, d'.law (Ici t) = d.law (Ici (ε + t)) := by
  have hm : Measurable fun x : ℝ => -ε + x := by fun_prop
  refine ⟨⟨d.law.map fun x => -ε + x, ?_, ?_⟩, RandTime.ext ?_, fun t => ?_⟩
  · rw [Measure.map_apply hm measurableSet_Iio]
    convert hd using 2
    ext x
    simp
  · rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, d.mass]
  · rw [law_add, law_sure hε, Measure.dirac_conv, Measure.map_map (by fun_prop) hm]
    have e : ((fun x => ε + x) ∘ fun x : ℝ => -ε + x) = id := by
      funext x
      simp
    rw [e, Measure.map_id]
  · show d.law.map (fun x => -ε + x) (Ici t) = _
    rw [Measure.map_apply hm measurableSet_Ici]
    congr 1
    ext x
    simp only [mem_preimage, mem_Ici]
    constructor <;> intro hx <;> linarith

/-- **Two discounts that agree on sure durations are close**: cut the time into pieces of the length
`ε`; the first pieces give the error `1 − e^(−ε) a(ε)`, the rest at most its probability.

* `a`, `b`: the two discounts (implicit)
* `h`, `h'`: they are discounts
* `hA`, `hB`: they are affine
* `ε`: the length (implicit)
* `hε`: it is not negative
* `e`: they agree at the sure duration `ε`
* `n`: the number of pieces
* `d`: the duration

The result is the bound. -/
theorem abs_sub_le_of_sure {b : RandTime → ℝ} (h : IsDisc a) (hA : IsAffine a) (h' : IsDisc b)
    (hB : IsAffine b) {ε : ℝ} (hε : 0 ≤ ε) (e : a (sure ε) = b (sure ε)) (n : ℕ) :
    ∀ d : RandTime,
      |a d - b d| ≤ 1 - Real.exp (-ε) * a (sure ε) + (d.law (Ici (n * ε))).toReal := by
  have hδ : 0 ≤ 1 - Real.exp (-ε) * a (sure ε) := by
    have h1 : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 := mul_le_mul h1 (h.le_one_rand (sure ε)) (h.pos_rand _).le zero_le_one
    linarith
  -- the bound for a duration that is at most `ε`
  have short : ∀ d : RandTime, d.law (Ioi ε) = 0 → |a d - b d| ≤ 1 - Real.exp (-ε) * a (sure ε) :=
    fun d hd => by
      have h1 := le_disc_short h hA hε hd
      have h2 := le_disc_short h' hB hε hd
      rw [← e] at h2
      have h3 := h.le_one_rand d
      have h4 := h'.le_one_rand d
      exact abs_le.2 ⟨by linarith, by linarith⟩
  induction n with
  | zero =>
    intro d
    have h1 : d.law (Ici ((0 : ℕ) * ε)) = 1 := by
      rw [Nat.cast_zero, zero_mul]
      refine (prob_compl_eq_zero_iff measurableSet_Ici).1 ?_
      rw [compl_Ici]
      exact d.nonneg
    rw [h1, ENNReal.toReal_one]
    have h2 := h.pos_rand d
    have h3 := h'.pos_rand d
    have h4 := h.le_one_rand d
    have h5 := h'.le_one_rand d
    exact abs_le.2 ⟨by linarith, by linarith⟩
  | succ n ih =>
    -- the bound for a duration that is at least `ε`
    have long : ∀ d : RandTime, d.law (Iio ε) = 0 → |a d - b d| ≤
        1 - Real.exp (-ε) * a (sure ε) + (d.law (Ici ((n + 1 : ℕ) * ε))).toReal := fun d hd => by
      obtain ⟨d', hd', ht⟩ := exists_rest hε hd
      have h1 := ih d'
      rw [ht, show ε + n * ε = (n + 1 : ℕ) * ε by push_cast; ring] at h1
      refine le_trans ?_ h1
      rw [hd', h.add _ _ (RandTime.zero_le _) (RandTime.zero_le _),
        h'.add _ _ (RandTime.zero_le _) (RandTime.zero_le _), ← e, ← mul_sub, abs_mul,
        abs_of_pos (h.pos_rand _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (h.le_one_rand _)
    intro d
    have hsplit : d.law = d.law.restrict (Iio ε) + d.law.restrict (Ici ε) := by
      rw [← compl_Iio, Measure.restrict_add_restrict_compl measurableSet_Iio]
    by_cases h1 : d.law (Iio ε) = 0
    · exact long d h1
    by_cases h2 : d.law (Ici ε) = 0
    · exact (short d (measure_mono_null Ioi_subset_Ici_self h2)).trans
        (le_add_of_nonneg_right ENNReal.toReal_nonneg)
    obtain ⟨w, d₁, d₂, hw0, hw1, k1, k2⟩ := exists_mix d hsplit
      (by rwa [Measure.restrict_apply_univ]) (by rwa [Measure.restrict_apply_univ])
    have hmix : IsMix w d d₁ d₂ := by rw [IsMix, ← k1, ← k2]; exact hsplit
    have zero_of : ∀ (c : ℝ) (m : Measure ℝ) (B : Set ℝ), 0 < c → (ENNReal.ofReal c • m) B = 0 →
        m B = 0 := fun c m B hc hB => by
      rw [smul_apply, smul_eq_mul, mul_eq_zero] at hB
      exact hB.resolve_left (ENNReal.ofReal_pos.2 hc).ne'
    have s1 : d₁.law (Ioi ε) = 0 := zero_of w _ _ hw0 (by
      rw [← k1, Measure.restrict_apply measurableSet_Ioi]
      convert measure_empty (μ := d.law) using 2
      ext x
      simp only [mem_inter_iff, mem_Ioi, mem_Iio, mem_empty_iff_false, iff_false, not_and, not_lt]
      exact fun hx => hx.le)
    have s2 : d₂.law (Iio ε) = 0 := zero_of (1 - w) _ _ (sub_pos.2 hw1) (by
      rw [← k2, Measure.restrict_apply measurableSet_Iio]
      convert measure_empty (μ := d.law) using 2
      ext x
      simp only [mem_inter_iff, mem_Iio, mem_Ici, mem_empty_iff_false, iff_false, not_and, not_le]
      exact fun hx => hx)
    have t2 : (1 - w) * (d₂.law (Ici ((n + 1 : ℕ) * ε))).toReal
        ≤ (d.law (Ici ((n + 1 : ℕ) * ε))).toReal := by
      have e1 : (ENNReal.ofReal (1 - w) • d₂.law) (Ici ((n + 1 : ℕ) * ε))
          ≤ d.law (Ici ((n + 1 : ℕ) * ε)) := by
        rw [← k2]
        exact Measure.restrict_apply_le _ _
      rw [smul_apply, smul_eq_mul] at e1
      have e2 := ENNReal.toReal_mono (measure_ne_top _ _) e1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.2 hw1.le)] at e2
    have b1 := mul_le_mul_of_nonneg_left (short d₁ s1) hw0.le
    have b2 := mul_le_mul_of_nonneg_left (long d₂ s2) (sub_nonneg.2 hw1.le)
    rw [hA w d d₁ d₂ hw0 hw1 hmix, hB w d d₁ d₂ hw0 hw1 hmix,
      show w * a d₁ + (1 - w) * a d₂ - (w * b d₁ + (1 - w) * b d₂)
        = w * (a d₁ - b d₁) + (1 - w) * (a d₂ - b d₂) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hw0, abs_of_pos (sub_pos.2 hw1)]
    linarith

/-- the probability of a long duration tends to 0.

* `d`: the duration
* `ε`: a length (implicit)
* `hε`: it is positive

The result is the limit of `P(d ≥ n ε)`. -/
theorem tendsto_tail (d : RandTime) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (d.law (Ici (n * ε))).toReal) atTop (𝓝 0) := by
  have h1 : Tendsto (d.law ∘ fun n : ℕ => Ici (n * ε)) atTop (𝓝 (d.law (⋂ n : ℕ, Ici (n * ε)))) :=
    tendsto_measure_iInter_atTop (fun _ => measurableSet_Ici.nullMeasurableSet)
      (fun i j hij => Ici_subset_Ici.2 (by gcongr)) ⟨0, measure_ne_top _ _⟩
  have h2 : (⋂ n : ℕ, Ici ((n : ℝ) * ε)) = ∅ := by
    ext x
    simp only [mem_iInter, mem_Ici, mem_empty_iff_false, iff_false, not_forall, not_le]
    obtain ⟨n, hn⟩ := exists_nat_gt (x / ε)
    exact ⟨n, (div_lt_iff₀ hε).1 hn⟩
  rw [h2, measure_empty] at h1
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  rwa [ENNReal.toReal_zero] at h3

/-- **Two affine discounts that agree on sure durations are equal.**

* `a`, `b`: the two discounts (implicit)
* `h`, `h'`: they are discounts
* `hA`, `hB`: they are affine
* `ω`: the rate on sure durations (implicit)
* `e`, `e'`: on sure durations both are `e^(−ω d)`

The result is `a = b`. -/
theorem eq_of_sure {b : RandTime → ℝ} (h : IsDisc a) (hA : IsAffine a) (h' : IsDisc b)
    (hB : IsAffine b) {ω : ℝ} (e : ∀ d, 0 ≤ d → a (sure d) = expFactor ω d)
    (e' : ∀ d, 0 ≤ d → b (sure d) = expFactor ω d) : a = b := by
  funext d
  have h1 : ∀ ε : ℝ, 0 < ε → |a d - b d| ≤ 1 - Real.exp (-ε) * expFactor ω ε := fun ε hε => by
    have h2 := (tendsto_tail d hε).const_add (1 - Real.exp (-ε) * a (sure ε))
    rw [add_zero] at h2
    rw [← e ε hε.le]
    exact ge_of_tendsto' h2 fun n =>
      abs_sub_le_of_sure h hA h' hB hε.le ((e ε hε.le).trans (e' ε hε.le).symm) n d
  have h3 : Tendsto (fun ε : ℝ => 1 - Real.exp (-ε) * expFactor ω ε) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun ε : ℝ => 1 - Real.exp (-ε) * expFactor ω ε := by
      unfold expFactor
      fun_prop
    have h4 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [expFactor] using h4
  have h5 : |a d - b d| ≤ 0 :=
    ge_of_tendsto h3 (eventually_nhdsWithin_of_forall fun ε hε => h1 ε hε)
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h5 (abs_nonneg _)))

/-- **Every affine discount of random durations is a Laplace transform** (main theorem).

* `a`: the function of random durations (implicit)
* `h`: it is multiplicative, positive, and below 1 for a duration that is not 0
* `hA`: it is affine

The result is a rate `ω > 0` with `a(d) = E[e^(−ω D)]` for every random duration. -/
theorem eq_disc (h : IsDisc a) (hA : IsAffine a) : ∃ ω : ℝ, 0 < ω ∧ a = disc ω := by
  have hs : IsDisc fun d : ℝ => a (sure d) := by
    refine ⟨h.zero, fun d d' hd hd' => ?_, fun d hd => h.pos _ (sure_pos hd),
      fun d hd => h.lt_one _ (sure_pos hd)⟩
    show a (sure (d + d')) = _
    rw [sure_add hd hd', h.add _ _ (RandTime.zero_le _) (RandTime.zero_le _)]
  obtain ⟨γ, h0, h1, hγ⟩ := isDisc_real hs
  have hω : 0 < -Real.log γ := neg_pos.2 (Real.log_neg h0 h1)
  refine ⟨-Real.log γ, hω, eq_of_sure h hA (isDisc_disc hω) (isAffine_disc hω.le)
    (fun d hd => ?_) fun d hd => disc_sure _ hd⟩
  rw [hγ d hd, Real.rpow_def_of_pos h0, expFactor]
  congr 1
  ring

/-- **The characterisation**: the affine discounts of random durations are the Laplace transforms.

* `a`: the function of random durations

The result is the equivalence. -/
theorem isDisc_affine_iff (a : RandTime → ℝ) :
    (IsDisc a ∧ IsAffine a) ↔ ∃ ω : ℝ, 0 < ω ∧ a = disc ω := by
  constructor
  · rintro ⟨h, hA⟩
    exact eq_disc h hA
  · rintro ⟨ω, hω, rfl⟩
    exact ⟨isDisc_disc hω, isAffine_disc hω.le⟩

end Main

end RandTime

end SafeAgents

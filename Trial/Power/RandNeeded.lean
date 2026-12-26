import Trial.Power.RandLow
import Trial.Power.WholeLowRivalsB

/-!
# Trial: Axioms on a move with random time: cutting a wait and monotony do not follow from others

The list on one move, `LowAxiomsUnit` with `AxiomLawOnly` (`RandLow.lean`), says that only the joint
law of the time and of the later value counts. `WholeLowIndep.lean` has examples for moves with
sure times, but most of them read the description of the move in branches. This file,
`RandNeededRules.lean` and `RandNeededChance.lean` give examples that read the joint law only. So
each of them meets all clauses of the list but the one that is named, `AxiomLawOnly` included.
Two conditions of the list follow from the others: see `RandNeededSteady.lean` and
`RandNeededCuts.lean`.

* `integral_timeLaw_kernel`, `lawOnly_of_kernel`: an average over the branches of the mean of a
  function of the time and of the later value is an average over the joint law. This gives
  `AxiomLawOnly`.
* `exists_isMix`: any two random times have a mixture.
* `lowRule_common`: the rule of the note with any weights `0 ≤ a(D) ≤ 1` of the later value.

With the rule `−log₂ E[(1 − a(D)) 2^(−P) + a(D) 2^(−L′)]` there are three examples:

| Left out | The weight `a(D)` | Theorem |
|---|---|---|
| (L2) a wait may be cut in two | `(E e^(−D) + E e^(−2 D)) / 2` | `rand_cutWait_needed` |
| (L4) in each later value | `P(D = 0)`: only what comes at once counts | `rand_monoLater_needed` |
| (L4) in the present power | 1: only the end counts | `rand_monoPower_needed` |

**Status**: every theorem is proved in Lean, with the standard axioms only; no new definition.
-/

namespace SafeAgents

open MeasureTheory Set
open scoped ENNReal

namespace WholeLow

open RandTime

/-! ### Averages over the joint law -/

/-- **An average over the branches is an integral against the joint law**, for any function of the
time and of the later value.

* `hK`, `hb`, `h`: `Measurable K`; `∀ (x : ℝ), ∃ C, ∀ (t : ℝ), 0 ≤ t → |K (t, x)| ≤ C`; `∀ (m :
  RandTime × ℝ), 0 ≤ lam m`
* `K`: the function (implicit), with `hK`: measurable, `hb`: for each later value it is bounded on
  the times from 0 on
* `lam`: the law of the move (implicit), with `h`: its weights are not negative

The result is `∫ K(t, ℓ) = E[∫ K(t, ℓ) dD(t)]`. -/
theorem integral_timeLaw_kernel {K : ℝ × ℝ → ℝ} (hK : Measurable K)
    (hb : ∀ x, ∃ C, ∀ t, 0 ≤ t → |K (t, x)| ≤ C) {lam : Meas ℝ (RandTime × ℝ)}
    (h : ∀ m, 0 ≤ lam m) :
    ∫ z, K z ∂timeLaw lam = Meas.expect lam fun m => ∫ t, K (t, m.2) ∂m.1.law := by
  have hφ : ∀ ℓ : ℝ, Measurable fun t : ℝ => (t, ℓ) := fun ℓ => by fun_prop
  have hi : ∀ m ∈ lam.support, Integrable K
      (ENNReal.ofReal (lam m) • m.1.law.map fun t => (t, m.2)) := fun m _ => by
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    refine (integrable_map_measure hK.aestronglyMeasurable (hφ m.2).aemeasurable).2 ?_
    obtain ⟨C, hC⟩ := hb m.2
    refine Integrable.of_bound (C := C) (hK.comp (hφ m.2)).aestronglyMeasurable ?_
    filter_upwards [m.1.isTimeLaw.ae_nonneg] with t ht using hC t ht
  rw [timeLaw, Finsupp.sum, integral_finsetSum_measure hi]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (h m),
    integral_map (hφ m.2).aemeasurable hK.aestronglyMeasurable]

/-- the mean of a bounded function of a random time is integrable.

* `hk`, `hb`: `Measurable k`; `∀ (t : ℝ), 0 ≤ t → 0 ≤ k t ∧ k t ≤ 1`
* `k`: the function (implicit), with `hk`: measurable, `hb`: from 0 on it has values in `[0, 1]`
* `d`: the random time

The result is integrability against the law of `d`. -/
theorem integrable_kernel {k : ℝ → ℝ} (hk : Measurable k) (hb : ∀ t, 0 ≤ t → 0 ≤ k t ∧ k t ≤ 1)
    (d : RandTime) : Integrable k d.law := by
  refine Integrable.of_bound (C := 1) hk.aestronglyMeasurable ?_
  filter_upwards [d.isTimeLaw.ae_nonneg] with t ht
  rw [Real.norm_of_nonneg (hb t ht).1]
  exact (hb t ht).2

/-- **A rule that averages a generator meets (L7)**, if the weight of the later value is the mean of
a function of the time.

* `h`, `hk`, `hb`: `WholeLow.IsGenRule g a R`; `Measurable k`; `∀ (t : ℝ), 0 ≤ t → 0 ≤ k t ∧ k t ≤
  1`
* `g`, `a`, `R`: the generator, the weights and the rule (implicit), with `h`: `R` averages `g` with
  the weights `a`
* `k`: the function of the time (implicit), with `hk`: measurable, `hb`: from 0 on it has values in
  `[0, 1]`
* `ha`: the weight of a random time is the mean of `k`

The result is `AxiomLawOnly R`. -/
theorem lawOnly_of_kernel {g : ℝ → ℝ → ℝ} {a : RandTime → ℝ} {R : MoveRule RandTime}
    (h : IsGenRule g a R) {k : ℝ → ℝ} (hk : Measurable k)
    (hb : ∀ t, 0 ≤ t → 0 ≤ k t ∧ k t ≤ 1) (ha : ∀ d, a d = ∫ t, k t ∂d.law) : AxiomLawOnly R :=
  fun p lam lam' hl hl' e => (h.mono p).injective (by
    have hg : Measurable (g p) := (h.mono p).monotone.measurable
    have key : ∀ l : Meas ℝ (RandTime × ℝ), IsMoveLaw l →
        (Meas.expect l fun m => (1 - a m.1) * g p p + a m.1 * g p m.2) =
          ∫ z, ((1 - k z.1) * g p p + k z.1 * g p z.2) ∂timeLaw l := fun l hl => by
      rw [integral_timeLaw_kernel (K := fun z => (1 - k z.1) * g p p + k z.1 * g p z.2)
        (by fun_prop) (fun x => ⟨|g p p| + |g p x|, fun t ht => ?_⟩) hl.prob.1]
      · refine Meas.expect_congr fun m _ => ?_
        have i1 := integrable_kernel hk hb m.1
        have i2 : Integrable (fun t => 1 - k t) m.1.law := (integrable_const 1).sub i1
        show _ = ∫ t, ((1 - k t) * g p p + k t * g p m.2) ∂m.1.law
        rw [integral_add (i2.mul_const _) (i1.mul_const _), integral_mul_const, integral_mul_const,
          integral_sub (integrable_const _) i1, integral_const, smul_eq_mul, mul_one,
          probReal_univ, ← ha]
      · obtain ⟨b0, b1⟩ := hb t ht
        show |(1 - k t) * g p p + k t * g p x| ≤ _
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (sub_nonneg.2 b1)]
          exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
        · rw [abs_mul, abs_of_nonneg b0]
          exact mul_le_of_le_one_left (abs_nonneg _) b1
    rw [h.eq p lam hl, h.eq p lam' hl', key lam hl, key lam' hl', e])

/-- the discount as a function of the time, measurable and between 0 and 1 from 0 on.

* `hω`: `0 ≤ ω`
* `ω`: the rate (implicit), with `hω`: `0 ≤ ω`

The result is the conjunction of the two facts. -/
theorem expFactor_kernel {ω : ℝ} (hω : 0 ≤ ω) :
    Measurable (expFactor ω) ∧ ∀ t, 0 ≤ t → 0 ≤ expFactor ω t ∧ expFactor ω t ≤ 1 :=
  ⟨by unfold expFactor; fun_prop, fun _ ht =>
    ⟨(Real.exp_pos _).le, expFactor_le_one hω ht⟩⟩

/-! ### Mixtures -/

/-- **Any two random times have a mixture.**

* `h0`, `h1`: `0 ≤ w`; `w ≤ 1`
* `w`: the probability of the first one (implicit), with `h0`, `h1`: `0 ≤ w ≤ 1`
* `d₁`, `d₂`: the two random times

The result is a random time that is `d₁` with the probability `w`, and `d₂` otherwise. -/
theorem exists_isMix {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) (d₁ d₂ : RandTime) :
    ∃ d : RandTime, IsMix w d d₁ d₂ := by
  refine ⟨⟨ENNReal.ofReal w • d₁.law + ENNReal.ofReal (1 - w) • d₂.law, ?_, ?_⟩, rfl⟩
  · rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, d₁.nonneg, d₂.nonneg, smul_zero,
      smul_zero, add_zero]
  · rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, d₁.mass, d₂.mass, smul_eq_mul,
      smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add h0 (sub_nonneg.2 h1), add_sub_cancel,
      ENNReal.ofReal_one]

/-! ### The rule of the note with any weights from 0 to 1 -/

/-- **The rule of the note with any weights from 0 to 1** averages the generator `−2^(−x)`, has the
common shift, and has no compensation if some positive wait has a positive weight.

* `h0`, `h1`: `∀ (d : RandTime), 0 ≤ a d`; `∀ (d : RandTime), a d ≤ 1`
* `a`: the weights (implicit), with `h0`, `h1`: `0 ≤ a d ≤ 1`

The result is the conjunction of the three facts, the last one as an implication. -/
theorem lowRule_common {a : RandTime → ℝ} (h0 : ∀ d, 0 ≤ a d) (h1 : ∀ d, a d ≤ 1) :
    IsGenRule (fun _ x => -lowOf 1 x) a (lowRule 1 a) ∧ AxiomShift (lowRule 1 a) ∧
      ((∃ d, 0 < d ∧ 0 < a d) → AxiomNoComp (lowRule 1 a)) := by
  have pos : ∀ (d : RandTime) (p x : ℝ), 0 < (1 - a d) * lowOf 1 p + a d * lowOf 1 x :=
    fun d p x => by
      rcases (h0 d).eq_or_lt with h | h
      · rw [← h, sub_zero, one_mul, zero_mul, add_zero]
        exact lowOf_pos 1 p
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (h1 d)) (lowOf_pos 1 p).le)
          (mul_pos h (lowOf_pos 1 x))
  have hg : IsGenRule (fun _ x => -lowOf 1 x) a (lowRule 1 a) := by
    refine ⟨fun _ _ _ hxy => neg_lt_neg ((lowOf_lt_iff one_pos).2 hxy), fun p lam hlam => ?_⟩
    show -lowOf 1 (levelL 1 (lowMean 1 a p lam)) = _
    rw [lowMean, lowOf_levelL one_ne_zero (expect_pos_on hlam.prob fun m _ => pos m.1 p m.2),
      ← neg_one_mul, ← smul_eq_mul, ← Meas.expect_smul_fun]
    refine Meas.expect_congr fun m _ => ?_
    rw [smul_eq_mul]
    ring
  refine ⟨hg, fun p c lam hlam => ?_, fun ⟨d, hd, had⟩ => ⟨d, hd, 0, levelL 1 (a d), fun p => ?_⟩⟩
  · have h' : IsMoveLaw (Meas.map (fun m : RandTime × ℝ => (m.1, m.2 + c)) lam) :=
      hlam.map_value fun m => m.2 + c
    refine (hg.mono 0).injective ?_
    have e : -lowOf 1 (lowRule 1 a p lam) = _ := hg.eq p lam hlam
    have e1 : -lowOf 1 (lowRule 1 a p lam + c) = lowOf 1 c * -lowOf 1 (lowRule 1 a p lam) := by
      rw [lowOf_add]
      ring
    refine (hg.eq _ _ h').trans (Eq.trans ?_ e1.symm)
    rw [e, Meas.expect_map, ← smul_eq_mul, ← Meas.expect_smul_fun]
    refine Meas.expect_congr fun m _ => ?_
    simp only [lowOf_add, smul_eq_mul]
    ring
  · refine not_lt.1 fun hlt => ?_
    have e := (lowOf_lt_iff one_pos).2 hlt
    have e1 : -lowOf 1 (valueSure (lowRule 1 a) p d 0) = (1 - a d) * -lowOf 1 p +
        a d * -lowOf 1 0 := hg.sure p hd.le 0
    rw [lowOf_levelL one_ne_zero had] at e
    rw [lowOf_zero] at e1
    linarith [mul_nonneg (sub_nonneg.2 (h1 d)) (lowOf_pos 1 p).le]

/-- the powerlessness 2 belongs to the power −1.

The result is the equation. -/
theorem lowOf_one_neg_one : lowOf 1 (-1) = 2 := by
  rw [lowOf]
  norm_num

/-- **That a wait may be cut in two does not follow from the others**, for random times. The example
is the rule of the note with the mean of two discounts, `a(D) = (E e^(−D) + E e^(−2 D)) / 2`.

The result is a rule that fails exactly that clause and meets (L7). -/
theorem rand_cutWait_needed : ∃ R : MoveRule RandTime, OnlyFails R .cutWait ∧ AxiomLawOnly R := by
  obtain ⟨a, ha⟩ : ∃ a : RandTime → ℝ, ∀ d, a d = (disc 1 d + disc 2 d) / 2 := ⟨_, fun _ => rfl⟩
  have m1 := fun d => disc_mem (zero_le_one (α := ℝ)) d
  have m2 := fun d => disc_mem (zero_le_two (α := ℝ)) d
  have h0 : ∀ d, 0 < a d := fun d => by
    rw [ha]
    linarith [(m1 d).1, (m2 d).1]
  have h1 : ∀ d, a d ≤ 1 := fun d => by
    rw [ha]
    linarith [(m1 d).2, (m2 d).2]
  have hz : a 0 = 1 := by
    rw [ha, (isDisc_disc one_pos).zero, (isDisc_disc two_pos).zero]
    norm_num
  obtain ⟨hg, hs, hn⟩ := lowRule_common (fun d => (h0 d).le) h1
  refine ⟨lowRule 1 a, onlyFails_of (fun hc => ?_) fun c hc => ?_, ?_⟩
  · -- waits of 1 and 1 against a wait of 2, at the present power 0 and the later value −1
    have l : (0 : RandTime) ≤ sure 1 := RandTime.zero_le _
    have e : -lowOf 1 _ = -lowOf 1 _ :=
      congrArg (fun x => -lowOf 1 x) (hc 0 (sure 1) (sure 1) (-1) l l)
    have e1 := hg.sure 0 (RandTime.zero_le (sure 1 + sure 1)) (-1)
    have e2 := hg.sure 0 l (valueSure (lowRule 1 a) 0 (sure 1) (-1))
    have e3 := hg.sure 0 l (-1)
    simp only [lowOf_zero, lowOf_one_neg_one] at e1 e2 e3
    rw [e1, e2, e3] at e
    have k : a (sure 1 + sure 1) = a (sure 1) * a (sure 1) := by linarith
    obtain ⟨q, hq⟩ : ∃ q, q = disc 1 (sure 1) := ⟨_, rfl⟩
    have q2 : disc 2 (sure 1) = q * q := by
      rw [hq, disc_sure _ zero_le_one, disc_sure _ zero_le_one, expFactor, expFactor,
        ← Real.exp_add]
      norm_num
    rw [ha, ha, disc_add, disc_add, q2, ← hq] at k
    have q0 : 0 < q := hq ▸ (m1 _).1
    have q1 : q < 1 := hq ▸ disc_lt_one one_pos (sure_pos one_pos)
    have : (q * (1 - q)) * (q * (1 - q)) = 0 := by linear_combination 4 * k
    exact (mul_pos q0 (sub_pos.2 q1)).ne' (mul_self_eq_zero.1 this)
  · cases c
    exacts [hg.noTime (fun _ _ => rfl) hz, hg.twoChances hz, absurd rfl hc, hg.chanceBefore hz,
      hg.chanceAfter hz, hs, hg.monoLater fun d _ => h0 d,
      hg.monoPower (fun _ _ => rfl) fun d hd => by
        rw [ha]
        linarith [disc_lt_one one_pos hd, (m2 d).2],
      hg.steady, hn ⟨sure 1, sure_pos one_pos, h0 _⟩]
  · obtain ⟨k1, b1⟩ := expFactor_kernel (zero_le_one (α := ℝ))
    obtain ⟨k2, b2⟩ := expFactor_kernel (zero_le_two (α := ℝ))
    refine lawOnly_of_kernel hg (k := fun t => (expFactor 1 t + expFactor 2 t) / 2) (by fun_prop)
      (fun t ht => ?_) fun d => ?_
    · have u := b1 t ht
      have v := b2 t ht
      exact ⟨by linarith, by linarith⟩
    · rw [ha, integral_div, integral_add (integrable_kernel k1 b1 d) (integrable_kernel k2 b2 d)]
      rfl

/-- **(L4) in the present power does not follow from the others**, for random times. The example is
the rule of the note with the weight 1 for the later value: only the end counts.

The result is a rule that fails exactly that clause and meets (L7). -/
theorem rand_monoPower_needed :
    ∃ R : MoveRule RandTime, OnlyFails R .monoPower ∧ AxiomLawOnly R := by
  obtain ⟨hg, hs, hn⟩ := lowRule_common (a := fun _ => 1) (fun _ => zero_le_one) fun _ => le_rfl
  refine ⟨lowRule 1 fun _ => 1, onlyFails_of (fun hc => ?_) fun c hc => ?_, ?_⟩
  · have e := hc 0 1 (sure 1) 0 one_pos (sure_pos one_pos)
    refine absurd ((hg.mono 0).injective ?_) e.ne
    simp only [hg.sure 0 (RandTime.zero_le _), hg.sure 1 (RandTime.zero_le _), sub_self, zero_mul]
  · cases c
    exacts [hg.noTime (fun _ _ => rfl) rfl, hg.twoChances rfl,
      hg.cutWait fun _ _ _ _ => (mul_one 1).symm, hg.chanceBefore rfl, hg.chanceAfter rfl, hs,
      hg.monoLater fun _ _ => one_pos, absurd rfl hc, hg.steady,
      hn ⟨sure 1, sure_pos one_pos, one_pos⟩]
  · refine lawOnly_of_kernel hg (k := fun _ => 1) measurable_const
      (fun _ _ => ⟨zero_le_one, le_rfl⟩) fun d => ?_
    rw [integral_const, smul_eq_mul, mul_one, probReal_univ]

/-! ### Only what comes at once counts -/

/-- a random time that is 0 almost surely is no wait.

* `h`: `d.law {0} = 1`
* `d`: the random time (implicit), with `h`: its law gives the time 0 the mass 1

The result is `d = 0`. -/
theorem eq_zero_of_atom {d : RandTime} (h : d.law {0} = 1) : d = 0 := by
  have h1 : ∀ᵐ t ∂d.law, t = 0 := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff (measurableSet_singleton 0)).2 h
  refine RandTime.ext ?_
  have e : d.law.map (fun t => t) = d.law.map (fun _ => (0 : ℝ)) := Measure.map_congr h1
  rw [show (fun t : ℝ => t) = id from rfl, Measure.map_id, Measure.map_const, d.mass,
    one_smul] at e
  rw [law_zero, e]

/-- the chances that nothing is to be waited for multiply for two independent times.

* `d`, `d'`: the random times

The result is `P(D + D′ = 0) = P(D = 0) P(D′ = 0)`. -/
theorem atom_add (d d' : RandTime) : (d + d').law {0} = d.law {0} * d'.law {0} := by
  rw [law_add, Measure.conv, Measure.map_apply (by fun_prop) (measurableSet_singleton 0),
    ← Measure.prod_prod]
  refine measure_congr ?_
  have n : (d.law.prod d'.law) ((Iio 0 ×ˢ univ) ∪ (univ ×ˢ Iio 0)) = 0 := measure_union_null
    (by rw [Measure.prod_prod, d.nonneg, zero_mul])
    (by rw [Measure.prod_prod, d'.nonneg, mul_zero])
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 n] with x hx
  simp only [mem_union, mem_prod, mem_Iio, mem_univ, and_true, true_and, not_or, not_lt] at hx
  change x.1 + x.2 = 0 ↔ x.1 = 0 ∧ x.2 = 0
  constructor
  · intro h
    exact ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
  · rintro ⟨h, h'⟩
    rw [h, h', add_zero]

/-- **(L4) in each later value does not follow from the others**, for random times. The example is
the rule of the note with the weight `P(D = 0)` for the later value: what comes after a wait does
not count at all. It is the limit of the note's rules for a rate that grows without a bound.

The result is a rule that fails exactly that clause and meets (L7). -/
theorem rand_monoLater_needed :
    ∃ R : MoveRule RandTime, OnlyFails R .monoLater ∧ AxiomLawOnly R := by
  obtain ⟨a, ha⟩ : ∃ a : RandTime → ℝ, ∀ d, a d = (d.law {0}).toReal := ⟨_, fun _ => rfl⟩
  have h0 : ∀ d, 0 ≤ a d := fun d => by
    rw [ha]
    exact ENNReal.toReal_nonneg
  have h1 : ∀ d, a d ≤ 1 := fun d => by
    rw [ha, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  have hz : a 0 = 1 := by
    rw [ha, law_zero, Measure.dirac_apply_of_mem (mem_singleton _), ENNReal.toReal_one]
  have hs1 : a (sure 1) = 0 := by
    rw [ha, law_sure zero_le_one, Measure.dirac_apply' _ (measurableSet_singleton 0),
      indicator_of_notMem (by simp), ENNReal.toReal_zero]
  have lt : ∀ d, 0 < d → a d < 1 := fun d hd => by
    refine lt_of_le_of_ne (h1 d) fun e => hd.ne' (eq_zero_of_atom ?_)
    rw [ha] at e
    rw [← ENNReal.ofReal_toReal (measure_ne_top d.law {0}), e, ENNReal.ofReal_one]
  -- half of the time there is no wait, else a wait of 1
  obtain ⟨d, hd⟩ := exists_isMix (w := 1 / 2) (by norm_num) (by norm_num) 0 (sure 1)
  have hd1 : a d = 1 / 2 := by
    rw [ha, hd, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, law_zero,
      law_sure zero_le_one, Measure.dirac_apply_of_mem (mem_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton 0), indicator_of_notMem (by simp), smul_zero,
      add_zero, smul_eq_mul, mul_one, ENNReal.toReal_ofReal (by norm_num)]
  have hd0 : 0 < d := lt_of_le_of_ne (RandTime.zero_le d) fun e => by
    rw [← e, hz] at hd1
    norm_num at hd1
  obtain ⟨hg, hs, hn⟩ := lowRule_common h0 h1
  refine ⟨lowRule 1 a, onlyFails_of (fun hc => ?_) fun c hc => ?_, ?_⟩
  · have l : (0 : RandTime) ≤ sure 1 := RandTime.zero_le _
    have e := hc 0 0 1 (sure 1) 0 1 one_pos one_pos
    rw [zero_add, zero_add, one_smul, one_smul] at e
    refine absurd ((hg.mono 0).injective ?_) (e (isMoveLaw_pure l 0) (isMoveLaw_pure l 1)).ne
    exact (hg.sure 0 l 0).trans (Eq.trans (by rw [hs1, zero_mul, zero_mul]) (hg.sure 0 l 1).symm)
  · cases c
    exacts [hg.noTime (fun _ _ => rfl) hz, hg.twoChances hz,
      hg.cutWait fun d d' _ _ => by rw [ha, ha, ha, atom_add, ENNReal.toReal_mul],
      hg.chanceBefore hz, hg.chanceAfter hz, hs, absurd rfl hc,
      hg.monoPower (fun _ _ => rfl) lt, hg.steady,
      hn ⟨d, hd0, by rw [hd1]; norm_num⟩]
  · refine lawOnly_of_kernel hg (k := indicator {0} fun _ => 1)
      (measurable_const.indicator (measurableSet_singleton 0)) (fun t _ => ?_) fun d => ?_
    · by_cases ht : t ∈ ({0} : Set ℝ)
      · rw [indicator_of_mem ht]
        exact ⟨zero_le_one, le_rfl⟩
      · rw [indicator_of_notMem ht]
        exact ⟨le_rfl, zero_le_one⟩
    · rw [ha, integral_indicator_const _ (measurableSet_singleton 0), smul_eq_mul, mul_one]
      rfl

end WholeLow

end SafeAgents

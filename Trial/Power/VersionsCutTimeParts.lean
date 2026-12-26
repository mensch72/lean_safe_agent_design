import Trial.Power.EndlessLow

/-!
# What counts before and after a cut at a time `T`

A play is cut at a time `T`, and the time that has passed so far is random, with the law `m`. This
file collects the four numbers that a discounted value needs there, and how they change if a further
wait is added.

* `nearPart ω T m` and `farPart ω T m`: the discount factor at the earlier, and at the later, of the
  present time and `T`. A stay counts before `T` by as much as the first of them falls. Together
  they are the discount factor now plus that at `T` (`near_add_far`), and both fall with every
  further wait (`parts_later`).
* `duePart ω T m`: the discounted chance to be in time (`due_bounds`).
* `byChance T m`: the chance that no more than `T` has passed (`byChance_later`).
-/

namespace SafeAgents

open MeasureTheory WholeMetric Endless

/-! ### Waits one after the other -/

/-- **a further wait lowers the mean of what falls with time.**

* `m`: the law of a time (implicit)
* `hm`: no time is negative, and the mass is at most 1
* `d`: a further wait
* `f`: a function of the time (implicit)
* `hf`: it is measurable
* `hb`: it is bounded by `B` on the times from 0 on
* `ha`: it does not grow there
* `B`: the bound (implicit)

The result is the inequality between the mean after the further wait and the mean before it. -/
theorem integral_later_le {m : Measure ℝ} (hm : IsTimeLaw m) (d : RandTime) {f : ℝ → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ t, 0 ≤ t → |f t| ≤ B)
    (ha : ∀ t u, 0 ≤ t → 0 ≤ u → f (t + u) ≤ f t) : ∫ t, f t ∂(m ∗ d.law) ≤ ∫ t, f t ∂m := by
  have := hm.finite
  have hd := d.isTimeLaw.ae_nonneg
  have i1 : Integrable f m := Integrable.of_bound hf.aestronglyMeasurable B
    (hm.ae_nonneg.mono fun t ht => hb t ht)
  have i2 : ∀ t, 0 ≤ t → Integrable (fun u => f (t + u)) d.law := fun t ht =>
    Integrable.of_bound (hf.comp (measurable_const_add t)).aestronglyMeasurable B
      (hd.mono fun u hu => hb _ (add_nonneg ht hu))
  have i3 : Integrable (fun p : ℝ × ℝ => f (p.1 + p.2)) (m.prod d.law) := by
    refine Integrable.of_bound (hf.comp measurable_add).aestronglyMeasurable B ?_
    refine (Measure.ae_prod_iff_ae_ae ?_).2 (hm.ae_nonneg.mono fun t ht =>
      hd.mono fun u hu => hb _ (add_nonneg ht hu))
    exact measurableSet_le (hf.comp measurable_add).norm measurable_const
  rw [Measure.conv, integral_map (by fun_prop) hf.aestronglyMeasurable, integral_prod _ i3]
  refine integral_mono_ae i3.integral_prod_left i1 (hm.ae_nonneg.mono fun t ht => ?_)
  calc ∫ u, f (t + u) ∂d.law ≤ ∫ _, f t ∂d.law :=
        integral_mono_ae (i2 t ht) (integrable_const _) (hd.mono fun u hu => ha t u ht hu)
    _ = f t := by simp

/-- **the discounted length of a play up to the time `T`**, as a function of the time that has
passed: before `T` this is the discount factor now, later that at `T`.

* `ω`: the discount rate
* `T`: the time of the cut
* `m`: the law of the time that has passed

The result is the mean of `e^(−ω min(t, T))`. -/
noncomputable def nearPart (ω T : ℝ) (m : Measure ℝ) : ℝ := ∫ t, expFactor ω (min t T) ∂m

/-- **what is still to come after `T`**: the discount factor at `T`, or now if `T` has passed.

* `ω`: the discount rate
* `T`: the time of the cut
* `m`: the law of the time that has passed

The result is the mean of `e^(−ω max(t, T))`. -/
noncomputable def farPart (ω T : ℝ) (m : Measure ℝ) : ℝ := ∫ t, expFactor ω (max t T) ∂m

/-- the discounted chance to be in time, as a real number.

* `ω`: the discount rate
* `T`: the time of the cut
* `m`: the law of the time that has passed

The result is the mean of `e^(−ω t)` over the times up to `T`. -/
noncomputable def duePart (ω T : ℝ) (m : Measure ℝ) : ℝ := ∫ t in Set.Iic T, expFactor ω t ∂m

/-- **the chance that no more than `T` has passed.**

* `T`: the time of the cut
* `m`: the law of the time that has passed

The result is the mass of the times up to `T`. -/
noncomputable def byChance (T : ℝ) (m : Measure ℝ) : ℝ := m.real (Set.Iic T)

section Parts

variable {ω T : ℝ} (hω : 0 ≤ ω) (hT : 0 ≤ T) {m : Measure ℝ} (hm : IsTimeLaw m)

include hω in
/-- a discount factor of a time that is not negative lies between 0 and 1.

* `ω`: the discount rate (implicit)
* `hω`: it is not negative
* `t`: a time (implicit)
* `ht`: it is not negative

The result is the bound of its absolute value. -/
theorem abs_expFactor_le {t : ℝ} (ht : 0 ≤ t) : |expFactor ω t| ≤ 1 := by
  rw [abs_of_nonneg (expFactor_pos ω t).le]
  exact expFactor_le_one hω ht

include hω in
/-- the discount factor falls with time.

* `ω`: the discount rate (implicit)
* `hω`: it is not negative
* `t`, `u`: two times (implicit)
* `h`: `t ≤ u`

The result is the inequality. -/
theorem expFactor_falls {t u : ℝ} (h : t ≤ u) : expFactor ω u ≤ expFactor ω t := by
  unfold expFactor
  exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h hω))

include hω hT hm in
/-- the functions of this section have a mean.

* `ω`, `T`: the discount rate and the time of the cut (implicit)
* `hω`, `hT`: they are not negative
* `m`: the law of a time (implicit)
* `hm`: no time is negative, and the mass is at most 1

The result says that both functions can be integrated. -/
theorem parts_integrable : Integrable (fun t => expFactor ω (min t T)) m ∧
    Integrable (fun t => expFactor ω (max t T)) m := by
  have := hm.finite
  constructor
  · exact Integrable.of_bound (by unfold expFactor; fun_prop) 1
      (hm.ae_nonneg.mono fun t ht => abs_expFactor_le hω (le_min ht hT))
  · exact Integrable.of_bound (by unfold expFactor; fun_prop) 1
      (hm.ae_nonneg.mono fun t _ => abs_expFactor_le hω (le_max_of_le_right hT))

include hω hT hm in
/-- **what is discounted now is what comes before `T` and what comes after it.**

* `ω`, `T`: the discount rate and the time of the cut (implicit)
* `hω`, `hT`: they are not negative
* `m`: the law of the time that has passed (implicit)
* `hm`: no time is negative, and the mass is at most 1

The result is the equation; `laplace 0 m` is the mass. -/
theorem near_add_far :
    nearPart ω T m + farPart ω T m = laplace ω m + expFactor ω T * laplace 0 m := by
  obtain ⟨h1, h2⟩ := parts_integrable hω hT hm
  unfold nearPart farPart laplace
  rw [← integral_add h1 h2, ← integral_const_mul,
    ← integral_add (hm.integrable hω) ((hm.integrable le_rfl).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  have h3 : expFactor 0 t = 1 := by simp [expFactor]
  rcases le_total t T with h | h
  · simp only [min_eq_left h, max_eq_right h, h3, mul_one]
  · simp only [min_eq_right h, max_eq_left h, h3, mul_one]
    ring

include hω hT hm in
/-- with a further wait less is to come before `T`, and less after it.

* `ω`, `T`: the discount rate and the time of the cut (implicit)
* `hω`, `hT`: they are not negative
* `m`: the law of the time that has passed (implicit)
* `hm`: no time is negative, and the mass is at most 1
* `d`: the further wait

The result is the pair of inequalities. -/
theorem parts_later (d : RandTime) :
    nearPart ω T (m ∗ d.law) ≤ nearPart ω T m ∧ farPart ω T (m ∗ d.law) ≤ farPart ω T m := by
  constructor
  · exact integral_later_le hm d (by unfold expFactor; fun_prop) (B := 1)
      (fun t ht => abs_expFactor_le hω (le_min ht hT)) fun t u _ hu =>
        expFactor_falls hω (min_le_min_right T (le_add_of_nonneg_right hu))
  · exact integral_later_le hm d (by unfold expFactor; fun_prop) (B := 1)
      (fun t _ => abs_expFactor_le hω (le_max_of_le_right hT)) fun t u _ hu =>
        expFactor_falls hω (max_le_max_right T (le_add_of_nonneg_right hu))

include hω hT hm in
/-- the discounted chance to be in time is at most that without a limit, and it lacks no more than
what comes after `T`.

* `ω`, `T`: the discount rate and the time of the cut (implicit)
* `hω`, `hT`: they are not negative
* `m`: the law of the time that has passed (implicit)
* `hm`: no time is negative, and the mass is at most 1

The result is the pair of inequalities. -/
theorem due_bounds : duePart ω T m ≤ laplace ω m ∧ laplace ω m ≤ duePart ω T m + farPart ω T m := by
  have h1 := hm.integrable hω
  obtain ⟨-, h2⟩ := parts_integrable hω hT hm
  have h0 : ∀ t, 0 ≤ expFactor ω t := fun t => (Real.exp_pos _).le
  have h3 : laplace ω m = duePart ω T m + ∫ t in (Set.Iic T)ᶜ, expFactor ω t ∂m :=
    (integral_add_compl measurableSet_Iic h1).symm
  have h4 : ∫ t in (Set.Iic T)ᶜ, expFactor ω t ∂m ≤ farPart ω T m := by
    calc _ = ∫ t in (Set.Iic T)ᶜ, expFactor ω (max t T) ∂m :=
          setIntegral_congr_fun measurableSet_Iic.compl fun t ht => by
            show expFactor ω t = expFactor ω (max t T)
            rw [max_eq_left (not_le.1 ht).le]
      _ ≤ _ := setIntegral_le_integral h2 (ae_of_all _ fun t => h0 _)
  have h5 : 0 ≤ ∫ t in (Set.Iic T)ᶜ, expFactor ω t ∂m := integral_nonneg fun t => h0 t
  constructor <;> linarith

include hm in
/-- with a further wait the chance that no more than `T` has passed does not grow.

* `T`: the time of the cut (implicit)
* `m`: the law of the time that has passed (implicit)
* `hm`: no time is negative, and the mass is at most 1
* `d`: the further wait

The result is the inequality. -/
theorem byChance_later (d : RandTime) : byChance T (m ∗ d.law) ≤ byChance T m := by
  have e : ∀ m : Measure ℝ, byChance T m = ∫ t, (Set.Iic T).indicator (fun _ => (1 : ℝ)) t ∂m :=
    fun m => by
      rw [integral_indicator measurableSet_Iic, integral_const, smul_eq_mul, mul_one]
      exact (measureReal_restrict_apply_univ _).symm
  rw [e, e]
  refine integral_later_le hm d (measurable_const.indicator measurableSet_Iic) (B := 1)
    (fun t _ => ?_) fun t u _ hu => ?_
  · unfold Set.indicator
    split_ifs <;> simp
  · unfold Set.indicator
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ((le_add_of_nonneg_right hu).trans (Set.mem_Iic.1 h1)) h2
    · exact zero_le_one
    · exact le_rfl

end Parts

/-- **at the start** no time has passed.

* `ω`: the discount rate
* `T`: the time of the cut (implicit)
* `hT`: it is not negative

The result is the four numbers of this section for a time that is surely 0. -/
theorem parts_start (ω : ℝ) {T : ℝ} (hT : 0 ≤ T) : laplace ω (Measure.dirac 0) = 1 ∧
    farPart ω T (Measure.dirac 0) = expFactor ω T ∧ byChance T (Measure.dirac 0) = 1 ∧
    duePart ω T (Measure.dirac 0) = 1 := by
  have h0 : expFactor ω 0 = 1 := expFactor_zero ω
  refine ⟨by simp [laplace, h0], by simp [farPart, max_eq_right hT], ?_, ?_⟩
  · simp [byChance, Measure.real, hT]
  · classical
    unfold duePart
    rw [setIntegral_dirac, ite_eq_left (Set.mem_Iic.2 hT), h0]

/-- a further wait of a random duration does not change the mass.

* `m`: the law of a time (implicit)
* `hm`: no time is negative, and the mass is at most 1
* `d`: the further wait

The result is the equation. -/
theorem laplace_zero_later {m : Measure ℝ} (hm : IsTimeLaw m) (d : RandTime) :
    laplace 0 (m ∗ d.law) = laplace 0 m := by
  have := hm.finite
  have h : laplace 0 d.law = 1 := by simp [laplace, expFactor]
  rw [laplace_conv, h, mul_one]

/-- a further wait multiplies the Laplace transform by its discount factor.

* `ω`: the discount rate (implicit)
* `m`: the law of a time (implicit)
* `hm`: no time is negative, and the mass is at most 1
* `d`: the further wait

The result is the equation. -/
theorem laplace_later {ω : ℝ} {m : Measure ℝ} (hm : IsTimeLaw m) (d : RandTime) :
    laplace ω (m ∗ d.law) = laplace ω m * RandTime.disc ω d := by
  have := hm.finite
  exact laplace_conv ω m d.law

end SafeAgents

import SafeAgents.Power.EndlessRec

/-!
# A play that is cut when a time has passed

For plays that need not end, the metric is the limit over plays that are cut after ever more steps
(`EndlessMetric.LimitOfCuts`). This file cuts at a time `T` instead. A goal is a path of waypoints.
In a play that is cut at `T` it counts with the discounted chance that the whole path is completed
no later than `T`. All else is as before: the weights of the waypoints, the exponent `ζ`, and the
counts that are given at the edge.

* `Hierarchy.timedCount`: the count of the paths of at most `n` steps, with a given way `c` to read
  a chance from the law of the time that a path has taken. `capIn ω T` reads the discounted chance
  to be in time, `capAll ω` the discounted chance without a limit.
* `Hierarchy.timeCut`: the count of a play that is cut at `T`: paths of any number of steps.
* **`tendsto_timeCut`**: The count grows with `T` (`timeCut_mono`), and its limit is the limit of
  the cuts after `n` steps. So for the count, and with it for the individual power and the power of
  all (`tendsto_timeCut_powers`), it does not matter which way the play is cut.

The reason (`tendsto_timedCount`): for each `n` the chance that a path of `n` steps takes longer
than `T` goes to 0 when `T` grows. All terms grow with `T` and with `n`, so the order of the two
limits does not matter. What long-term power needs is in
`Trial/Power/VersionsCutTimeLong.lean`.
-/

namespace SafeAgents

open MeasureTheory Filter WholeMetric Endless
open scoped ENNReal Topology

/-! ### The discounted chance to be in time -/

/-- **the discounted chance that something has happened by the time `T`.**

* `ω`: the discount rate
* `T`: the time
* `m`: the law of the time at which it happens; its mass is the chance that it happens at all

The result is the integral of `e^(−ω t)` over the times up to `T`. -/
noncomputable def capIn (ω T : ℝ) (m : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Iic T, ENNReal.ofReal (expFactor ω t) ∂m

/-- the discounted chance that something happens at all.

* `ω`: the discount rate
* `m`: the law of the time at which it happens; its mass is the chance that it happens at all

The result is the integral of `e^(−ω t)` over all times. -/
noncomputable def capAll (ω : ℝ) (m : Measure ℝ) : ℝ≥0∞ := ∫⁻ t, ENNReal.ofReal (expFactor ω t) ∂m

/-- for a later limit the discounted chance is no less.

* `ω`: the discount rate
* `m`: the law of the time

The result says that the chance to be in time grows with the limit. -/
theorem capIn_mono (ω : ℝ) (m : Measure ℝ) : Monotone fun T => capIn ω T m := fun _ _ h =>
  lintegral_mono_set (Set.Iic_subset_Iic.2 h)

/-- **the chance to be too late goes to 0** when the limit grows.

* `ω`: the discount rate
* `m`: the law of the time

The result is that the discounted chance to be in time goes to the discounted chance without a
limit. -/
theorem tendsto_capIn (ω : ℝ) (m : Measure ℝ) :
    Tendsto (fun T => capIn ω T m) atTop (𝓝 (capAll ω m)) := by
  have h := tendsto_measure_Iic_atTop (m.withDensity fun t => ENNReal.ofReal (expFactor ω t))
  have e : ∀ T, m.withDensity (fun t => ENNReal.ofReal (expFactor ω t)) (Set.Iic T) = capIn ω T m :=
    fun T => withDensity_apply _ measurableSet_Iic
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  exact h.congr e

/-- without a limit the discounted chance is the Laplace transform.

* `ω`: the discount rate (implicit)
* `hω`: it is not negative
* `m`: the law of the time (implicit)
* `h`: no time is negative, and the mass is at most 1

The result is the equation. -/
theorem capAll_eq {ω : ℝ} (hω : 0 ≤ ω) {m : Measure ℝ} (h : IsTimeLaw m) :
    capAll ω m = ENNReal.ofReal (laplace ω m) :=
  (ofReal_integral_eq_lintegral_ofReal (h.integrable hω)
    (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm

/-- for two independent waits one after the other the discounted chances are multiplied.

* `ω`: the discount rate (implicit)
* `hω`: it is not negative
* `m`, `m'`: the laws of the two waits (implicit)
* `h`, `h'`: in both no time is negative, and the mass is at most 1

The result is the equation. -/
theorem capAll_conv {ω : ℝ} (hω : 0 ≤ ω) {m m' : Measure ℝ} (h : IsTimeLaw m) (h' : IsTimeLaw m') :
    capAll ω (m ∗ m') = capAll ω m * capAll ω m' := by
  have := h.finite
  have := h'.finite
  rw [capAll_eq hω (h.conv h'), capAll_eq hω h, capAll_eq hω h', laplace_conv,
    ENNReal.ofReal_mul (laplace_mem hω h).1]

/-- **now is in time**: if no time has passed, the discounted chance is 1.

* `ω`: the discount rate
* `T`: the limit (implicit)
* `hT`: it is not negative

The result is the pair of equations with and without the limit. -/
theorem cap_dirac (ω : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    capIn ω T (Measure.dirac 0) = 1 ∧ capAll ω (Measure.dirac 0) = 1 := by
  have h : ENNReal.ofReal (expFactor ω 0) = 1 := by simp [expFactor]
  constructor
  · classical
    unfold capIn
    rw [setLIntegral_dirac, ite_eq_left (Set.mem_Iic.2 hT), h]
  · unfold capAll
    rw [lintegral_dirac, h]

/-! ### The count, with a limit for the time -/

variable {H A Ar ι : Type} {St : ι → Type}

/-- **the count of the paths of at most `n` steps**, for a given way to read a chance from the law
of the time that a path has taken so far. Each path contributes the weights of its waypoints times
the chance to the power `ζ`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `Hy`: the hierarchy
* `ζ`: the exponent
* `p₀`: the yardstick of volumes
* `c`: the number that is read from the law of the time that has passed
* `Vbar`: the count of the player at the edge
* `h`: the player
* the last three arguments: the number `n` of steps, the law of the time that has passed so far, and
  the present situation

The result is a number from 0 to ∞. -/
noncomputable def Hierarchy.timedCount (Hy : Hierarchy ℝ RandTime H A Ar ι St) (ζ p₀ : ℝ)
    (c : Measure ℝ → ℝ≥0∞) (Vbar : Sit ι St → ℝ) (h : H) : ℕ → Measure ℝ → Sit ι St → ℝ≥0∞
  | 0, m, _ => c m ^ ζ
  | n + 1, m, s => match Hy.hand s, s with
    | some μ, _ => expectTop μ (timedCount Hy ζ p₀ c Vbar h n m)
    | none, [] => c m ^ ζ * ENNReal.ofReal (Vbar [])
    | none, ix :: up => if (Hy.model ix.1).terminal ix.2 then
        c m ^ ζ * ENNReal.ofReal (Vbar (ix :: up)) else
        c m ^ ζ + ∑ y ∈ (Hy.model ix.1).ways h ix.2,
          ENNReal.ofReal (((Hy.model ix.1).wayW h y / p₀) ^ (1 - ζ)) *
            timedCount Hy ζ p₀ c Vbar h n (m ∗ mixLaw ((Hy.model ix.1).aimLaw h ix.2 y))
              ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)

variable {Hy : Hierarchy ℝ RandTime H A Ar ι St} {ζ p₀ : ℝ} {c : Measure ℝ → ℝ≥0∞}
  {Vbar : Sit ι St → ℝ} {h : H}

/-- where a hand-over is due the count is the mean over the situations that it may lead to.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `ζ`, `p₀`, `c`, `Vbar`, `h`: as in `Hierarchy.timedCount`
  (implicit)
* `s`, `μ`: the situation, and the law of the hand-over (implicit)
* `hμ`: it is due there
* `n`, `m`: the number of steps left after it, and the law of the time that has passed

The result is the equation. -/
theorem timedCount_hand {s : Sit ι St} {μ : Meas ℝ (Sit ι St)} (hμ : Hy.hand s = some μ) (n : ℕ)
    (m : Measure ℝ) : Hy.timedCount ζ p₀ c Vbar h (n + 1) m s
      = expectTop μ (Hy.timedCount ζ p₀ c Vbar h n m) := by
  unfold Hierarchy.timedCount
  rw [hμ]

/-- at the edge the count is the one that is given there, if the edge is reached in time.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `ζ`, `p₀`, `c`, `Vbar`, `h`: as in `Hierarchy.timedCount`
  (implicit)
* `s`: the situation (implicit)
* `hs`: it is at the edge
* `n`, `m`: a number of steps, and the law of the time that has passed

The result is the equation. -/
theorem timedCount_edge {s : Sit ι St} (hs : Hy.IsEdge s) (n : ℕ) (m : Measure ℝ) :
    Hy.timedCount ζ p₀ c Vbar h (n + 1) m s = c m ^ ζ * ENNReal.ofReal (Vbar s) := by
  unfold Hierarchy.timedCount
  rw [hs.1]
  cases s with
  | nil => rfl
  | cons ix up => exact ite_eq_left hs.2

/-- in a move the count is that of the empty path, and for each waypoint its weight times the count
from there, with the time of the move added.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `ζ`, `p₀`, `c`, `Vbar`, `h`: as in `Hierarchy.timedCount`
  (implicit)
* `ix`, `up`: the finest model with its state, and the chain above it (implicit)
* `hh`, `ht`: no hand-over is due, and the state is not terminal
* `n`, `m`: the number of steps left after the move, and the law of the time that has passed

The result is the equation. -/
theorem timedCount_move {ix : Σ i, St i} {up : Sit ι St} (hh : Hy.hand (ix :: up) = none)
    (ht : (Hy.model ix.1).terminal ix.2 = false) (n : ℕ) (m : Measure ℝ) :
    Hy.timedCount ζ p₀ c Vbar h (n + 1) m (ix :: up)
      = c m ^ ζ + ∑ y ∈ (Hy.model ix.1).ways h ix.2,
          ENNReal.ofReal (((Hy.model ix.1).wayW h y / p₀) ^ (1 - ζ)) *
            Hy.timedCount ζ p₀ c Vbar h n (m ∗ mixLaw ((Hy.model ix.1).aimLaw h ix.2 y))
              ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) := by
  have h1 : ¬ (Hy.model ix.1).terminal ix.2 = true := by rw [ht]; exact Bool.false_ne_true
  rw [Hierarchy.timedCount.eq_4 Hy ζ p₀ c Vbar h m n ix up hh]
  exact ite_eq_right h1

/-- the count grows with the chances that are read.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `ζ`, `p₀`, `c`, `Vbar`, `h`: as in `Hierarchy.timedCount`
  (implicit)
* `hζ`: `ζ` is not negative
* `c'`: another way to read a chance (implicit)
* `hc`: it never gives less
* `n`, `m`, `s`: the number of steps that are looked at, the law of the time so far, and the
  situation

The result is the inequality of the two counts. -/
theorem timedCount_mono (hζ : 0 ≤ ζ) {c' : Measure ℝ → ℝ≥0∞} (hc : ∀ m, c m ≤ c' m) :
    ∀ n m s, Hy.timedCount ζ p₀ c Vbar h n m s ≤ Hy.timedCount ζ p₀ c' Vbar h n m s
  | 0, m, _ => ENNReal.rpow_le_rpow (hc m) hζ
  | n + 1, m, s => by
    by_cases he : Hy.IsEdge s
    · rw [timedCount_edge he, timedCount_edge he]
      exact mul_le_mul_left (ENNReal.rpow_le_rpow (hc m) hζ) _
    · rcases Hierarchy.hand_or_move he with ⟨μ, hμ⟩ | ⟨ix, up, rfl, hh, ht⟩
      · rw [timedCount_hand hμ, timedCount_hand hμ]
        exact expectTop_mono _ fun s' => timedCount_mono hζ hc n m s'
      · rw [timedCount_move hh ht, timedCount_move hh ht]
        exact add_le_add (ENNReal.rpow_le_rpow (hc m) hζ) (Finset.sum_le_sum fun y _ =>
          mul_le_mul_right (timedCount_mono hζ hc n _ _) _)

/-- **for a fixed number of steps the limit in time does not matter in the end**: when `T` grows,
the count of the paths that are completed by `T` goes to the count of all these paths.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `ζ`, `p₀`, `Vbar`, `h`: as in `Hierarchy.timedCount` (implicit)
* `ω`: the discount rate
* `n`, `m`, `s`: the number of steps that are looked at, the law of the time so far, and the
  situation

The result is the limit, for each number of steps, each law of the time that has passed and each
situation. -/
theorem tendsto_timedCount (ω : ℝ) : ∀ n m s,
    Tendsto (fun T => Hy.timedCount ζ p₀ (capIn ω T) Vbar h n m s) atTop
      (𝓝 (Hy.timedCount ζ p₀ (capAll ω) Vbar h n m s)) := by
  have h0 : ∀ m, Tendsto (fun T => capIn ω T m ^ ζ) atTop (𝓝 (capAll ω m ^ ζ)) := fun m =>
    (ENNReal.continuous_rpow_const.tendsto _).comp (tendsto_capIn ω m)
  intro n
  induction n with
  | zero => exact fun m _ => h0 m
  | succ n ih =>
    intro m s
    by_cases he : Hy.IsEdge s
    · simp only [timedCount_edge he]
      exact ENNReal.Tendsto.mul_const (h0 m) (Or.inr ENNReal.ofReal_ne_top)
    · rcases Hierarchy.hand_or_move he with ⟨μ, hμ⟩ | ⟨ix, up, rfl, hh, ht⟩
      · simp only [timedCount_hand hμ]
        exact tendsto_finsetSum _ fun s' _ =>
          ENNReal.Tendsto.const_mul (ih m s') (Or.inr ENNReal.ofReal_ne_top)
      · simp only [timedCount_move hh ht]
        exact (h0 m).add (tendsto_finsetSum _ fun y _ =>
          ENNReal.Tendsto.const_mul (ih _ _) (Or.inr ENNReal.ofReal_ne_top))

/-- **without a limit in time this is the count that is cut after `n` steps**, times the discounted
chance of what has happened so far to the power `ζ`.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `ζ`, `p₀`, `Vbar`, `h`: as in `Hierarchy.timedCount` (implicit)
* `hs`: the data of the hierarchy are sound
* `hζ`, `hp`: `ζ` is positive, and `p₀` is not negative
* `ω`: the discount rate (implicit)
* `hω`: it is not negative
* `hV`: the counts at the edge are at least 1
* `n`, `m`, `s`: the number of steps that are looked at, the law of the time so far, and the
  situation

The result is the equation, for each number of steps, each law of a time and each situation. -/
theorem timedCount_all (hs : Hy.Sound) (hζ : 0 < ζ) (hp : 0 ≤ p₀) {ω : ℝ} (hω : 0 ≤ ω)
    (hV : ∀ s, 1 ≤ Vbar s) : ∀ n m s, IsTimeLaw m →
      Hy.timedCount ζ p₀ (capAll ω) Vbar h n m s
        = capAll ω m ^ ζ * ENNReal.ofReal
            (Hy.cutCount (termReal ζ) p₀ (RandTime.disc ω) Vbar h n s) := by
  have h1 := hs.one_le_cutCount (termReal_nonneg' ζ) hp
    (fun d => (RandTime.disc_mem hω d).1.le) hV h
  have h0 := fun n s => zero_le_one.trans (h1 n s)
  intro n
  induction n with
  | zero =>
    intro m s _
    show capAll ω m ^ ζ = capAll ω m ^ ζ * ENNReal.ofReal 1
    rw [ENNReal.ofReal_one, mul_one]
  | succ n ih =>
    intro m s hm
    by_cases he : Hy.IsEdge s
    · rw [timedCount_edge he]
      exact congrArg (fun x => capAll ω m ^ ζ * ENNReal.ofReal x)
        (Hy.countStep_edge _ _ _ _ _ _ he.1 he.2).symm
    · rcases Hierarchy.hand_or_move he with ⟨μ, hμ⟩ | ⟨ix, up, rfl, hh, ht⟩
      · rw [timedCount_hand hμ]
        have e : Hy.cutCount (termReal ζ) p₀ (RandTime.disc ω) Vbar h (n + 1) s
            = Meas.expect μ (Hy.cutCount (termReal ζ) p₀ (RandTime.disc ω) Vbar h n) :=
          Hy.countStep_hand _ _ _ _ _ _ hμ
        rw [e, ofReal_expect (hs.hand_prob hμ).1 (h0 n)]
        unfold expectTop
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [ih m s' hm, mul_left_comm]
      · rw [timedCount_move hh ht]
        refine Eq.trans ?_ (congrArg (capAll ω m ^ ζ * ·)
          (hs.countStep_ofReal ζ hp hω Vbar h (h0 n) hh ht).symm)
        rw [mul_add, mul_one, Finset.mul_sum]
        refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
        have hl := (hs.model ix.1).aim_sub h ix.2 y
        have hl' := isTimeLaw_mixLaw hl
        have hq : capAll ω (mixLaw ((Hy.model ix.1).aimLaw h ix.2 y))
            = ENNReal.ofReal ((Hy.model ix.1).aimQ (RandTime.disc ω) h ix.2 y) := by
          rw [capAll_eq hω hl', laplace_mixLaw hω ((Meas.nonNeg_iff _).1 hl.1)]
          rfl
        have hq0 : 0 ≤ (Hy.model ix.1).aimQ (RandTime.disc ω) h ix.2 y :=
          Meas.expect_nonneg hl.1 fun d _ => (RandTime.disc_mem hω d).1.le
        have hw : 0 ≤ (Hy.model ix.1).wayW h y / p₀ :=
          div_nonneg (WayModel.wayW_pos (hs.model ix.1) h y).le hp
        have e : ENNReal.ofReal
            ((Hy.model ix.1).wayTerm (termReal ζ) p₀ (RandTime.disc ω) h ix.2 y)
              = ENNReal.ofReal (((Hy.model ix.1).wayW h y / p₀) ^ (1 - ζ))
                * capAll ω (mixLaw ((Hy.model ix.1).aimLaw h ix.2 y)) ^ ζ := by
          rw [hq, ENNReal.ofReal_rpow_of_nonneg hq0 hζ.le,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hw _)]
          rfl
        rw [ih _ _ (hm.conv hl'), capAll_conv hω hm hl', ENNReal.mul_rpow_of_nonneg _ _ hζ.le, e]
        ring

/-! ### The play that is cut at a time -/

/-- **the count of a play that is cut when the time `T` has passed**: all paths, whatever their
number of steps, each with the discounted chance that it is completed by `T`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `Hy`: the hierarchy
* `ζ`: the exponent
* `p₀`: the yardstick of volumes
* `ω`: the discount rate of the players
* `Vbar`: the count of the player at the edge
* `h`: the player
* `T`: the time of the cut
* `s`: the present situation

The result is a number from 0 to ∞. -/
noncomputable def Hierarchy.timeCut (Hy : Hierarchy ℝ RandTime H A Ar ι St) (ζ p₀ ω : ℝ)
    (Vbar : Sit ι St → ℝ) (h : H) (T : ℝ) (s : Sit ι St) : ℝ≥0∞ :=
  ⨆ n, Hy.timedCount ζ p₀ (capIn ω T) Vbar h n (Measure.dirac 0) s

/-- **the count grows with the time of the cut.**

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `ζ`, `p₀`, `Vbar`, `h`: as in `Hierarchy.timeCut` (implicit)
* `hζ`: `ζ` is not negative
* `ω`: the discount rate
* `s`: the situation

The result is the property. -/
theorem timeCut_mono (hζ : 0 ≤ ζ) (ω : ℝ) (s : Sit ι St) :
    Monotone fun T => Hy.timeCut ζ p₀ ω Vbar h T s := fun _ _ hT =>
  iSup_mono fun n => timedCount_mono hζ (fun m => capIn_mono ω m hT) n _ s

/-- a play that is cut later than now has at least the count 1, that of the empty path.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `ζ`, `p₀`, `Vbar`, `h`: as in `Hierarchy.timeCut` (implicit)
* `ω`: the discount rate
* `T`: the time of the cut (implicit)
* `hT`: it is not negative
* `s`: the situation

The result is the inequality. -/
theorem one_le_timeCut (ω : ℝ) {T : ℝ} (hT : 0 ≤ T) (s : Sit ι St) :
    1 ≤ Hy.timeCut ζ p₀ ω Vbar h T s := by
  refine le_trans ?_ (le_iSup _ 0)
  show 1 ≤ capIn ω T (Measure.dirac 0) ^ ζ
  rw [(cap_dirac ω hT).1, ENNReal.one_rpow]

/-- **cuts after ever longer times have the same limit as cuts after ever more steps.**

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `ζ`, `p₀`, `Vbar`, `h`: as in `Hierarchy.timeCut` (implicit)
* `hs`: the data of the hierarchy are sound
* `hζ`, `hp`: `ζ` is positive, and `p₀` is not negative
* `ω`: the discount rate (implicit)
* `hω`: it is not negative
* `hV`: the counts at the edge are at least 1
* `s`: the situation

The result is the limit; `Hierarchy.endCount` is the limit of the counts that are cut after `n`
steps. It can be ∞. -/
theorem tendsto_timeCut (hs : Hy.Sound) (hζ : 0 < ζ) (hp : 0 ≤ p₀) {ω : ℝ} (hω : 0 ≤ ω)
    (hV : ∀ s, 1 ≤ Vbar s) (s : Sit ι St) :
    Tendsto (fun T => Hy.timeCut ζ p₀ ω Vbar h T s) atTop (𝓝 (Hy.endCount ζ p₀ ω Vbar h s)) := by
  have e : ∀ n, ⨆ T : ℝ, Hy.timedCount ζ p₀ (capIn ω T) Vbar h n (Measure.dirac 0) s
      = ENNReal.ofReal (Hy.cutCount (termReal ζ) p₀ (RandTime.disc ω) Vbar h n s) := fun n => by
    have h1 : Monotone fun T => Hy.timedCount ζ p₀ (capIn ω T) Vbar h n (Measure.dirac 0) s :=
      fun _ _ hT => timedCount_mono hζ.le (fun m => capIn_mono ω m hT) n _ s
    refine (tendsto_nhds_unique (tendsto_atTop_iSup h1) (tendsto_timedCount ω n _ s)).trans ?_
    rw [timedCount_all hs hζ hp hω hV n _ s (isTimeLaw_dirac le_rfl), (cap_dirac ω le_rfl).2,
      ENNReal.one_rpow, one_mul]
  have e' : Hy.endCount ζ p₀ ω Vbar h s = ⨆ T : ℝ, Hy.timeCut ζ p₀ ω Vbar h T s := by
    unfold Hierarchy.timeCut
    rw [iSup_comm]
    exact (iSup_congr e).symm
  rw [e']
  exact tendsto_atTop_iSup (timeCut_mono hζ.le ω s)

/-- **individual power and the power of all have the same limits, too.**

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`: as in `Hierarchy.timeCut` (implicit)
* `[Fintype H]`: finitely many players
* `hs`: the data of the hierarchy are sound
* `Vbar`: the count of each player at the edge (implicit)
* `hV`: it is at least 1
* `n`: the numbers of the metric (implicit)
* `hn`: they are in their ranges
* `p₀`: the yardstick of volumes (implicit)
* `hp`: it is not negative
* `s`: the situation

The result is the pair of the limits: for each player, and for all players together. The limits are
those of the metric for plays that need not end. -/
theorem tendsto_timeCut_powers [Fintype H] (hs : Hy.Sound) {Vbar : H → Sit ι St → ℝ}
    (hV : ∀ h s, 1 ≤ Vbar h s) {n : Numbers} (hn : n.Ok) (hp : 0 ≤ p₀) (s : Sit ι St) :
    (∀ h, Tendsto (fun T => bits (1 / n.ζ) (Hy.timeCut n.ζ p₀ n.ωH (Vbar h) h T s)) atTop
      (𝓝 ((endlessMetric n p₀).I H ι St Hy Vbar h s))) ∧
    Tendsto (fun T => powerAll n.ξ Hy.humans fun h =>
        bits (1 / n.ζ) (Hy.timeCut n.ζ p₀ n.ωH (Vbar h) h T s)) atTop
      (𝓝 ((endlessMetric n p₀).P H ι St Hy Vbar s)) := by
  have h1 : ∀ h, Tendsto (fun T => bits (1 / n.ζ) (Hy.timeCut n.ζ p₀ n.ωH (Vbar h) h T s)) atTop
      (𝓝 ((endlessMetric n p₀).I H ι St Hy Vbar h s)) := fun h =>
    ((continuous_bits _).tendsto _).comp
      (tendsto_timeCut hs hn.ζ_pos hp hn.ωH_nonneg (hV h) s)
  refine ⟨h1, ((continuous_bits _).tendsto _).comp (tendsto_finsetSum _ fun h _ => ?_)⟩
  exact ENNReal.Tendsto.const_mul (((continuous_lack n.ξ).tendsto _).comp (h1 h))
    (Or.inr ENNReal.ofReal_ne_top)

end SafeAgents

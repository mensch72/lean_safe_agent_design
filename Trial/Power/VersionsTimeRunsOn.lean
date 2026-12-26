import Trial.Power.VersionsCutTimeLong

/-!
# Time runs on exactly if any given time holds only finitely many steps

The theorem on plays that need not end speaks of long-term power only where time runs on
(`Hierarchy.RunsOn`): for every positive discount rate, the discounted weight of what is left after
`n` steps goes to 0 when `n` grows. This file says the same without a discount rate.

* `Hierarchy.lateChance T n`: the chance that the play still goes on after `n` steps although no
  more than the time `T` has passed.
* **`runsOn_iff_late`**: Time runs on if and only if, for every `T` and every situation, this chance
  goes to 0 when `n` grows. In other words: with certainty a play makes only finitely many steps in
  any given time.
* `late_bounds`: The discounted weight of what is left lies between `e^(−ω T)` times this chance and
  this chance plus `e^(−ω T)`.
-/

namespace SafeAgents

open MeasureTheory Filter WholeLow WholeMetric Endless
open scoped ENNReal Topology

variable {H A Ar ι : Type} {St : ι → Type}

/-- **the chance that a play still goes on after `n` steps although no more than `T` has passed.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `Hy`: the hierarchy
* `T`: the time
* the last three arguments: the number `n` of steps, the law of the time that has passed so far, and
  the present situation

The result is a real. -/
noncomputable def Hierarchy.lateChance (Hy : Hierarchy ℝ RandTime H A Ar ι St) (T : ℝ) :
    ℕ → Measure ℝ → Sit ι St → ℝ
  | 0, m, _ => byChance T m
  | n + 1, m, s => match Hy.hand s, s with
    | some μ, _ => Meas.expect μ (lateChance Hy T n m)
    | none, [] => 0
    | none, ix :: up => if (Hy.model ix.1).terminal ix.2 then 0 else
        Meas.expect ((Hy.model ix.1).moveLaw ix.2) fun x =>
          lateChance Hy T n (m ∗ x.1.law) ((⟨ix.1, x.2⟩ : Σ i, St i) :: up)

variable {Hy : Hierarchy ℝ RandTime H A Ar ι St} {T : ℝ}

/-- where a hand-over is due the chance is the mean over the situations that it may lead to.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `T`: as in `Hierarchy.lateChance` (implicit)
* `s`, `μ`: the situation, and the law of the hand-over (implicit)
* `hμ`: it is due there
* `n`, `m`: the number of steps left after it, and the law of the time that has passed

The result is the equation. -/
theorem lateChance_hand {s : Sit ι St} {μ : Meas ℝ (Sit ι St)} (hμ : Hy.hand s = some μ) (n : ℕ)
    (m : Measure ℝ) : Hy.lateChance T (n + 1) m s = Meas.expect μ (Hy.lateChance T n m) := by
  unfold Hierarchy.lateChance
  rw [hμ]

/-- at the edge the play has ended.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `T`: as in `Hierarchy.lateChance` (implicit)
* `s`: the situation (implicit)
* `hs`: it is at the edge
* `n`, `m`: a number of steps, and the law of the time that has passed

The result is that the chance is 0. -/
theorem lateChance_edge {s : Sit ι St} (hs : Hy.IsEdge s) (n : ℕ) (m : Measure ℝ) :
    Hy.lateChance T (n + 1) m s = 0 := by
  unfold Hierarchy.lateChance
  rw [hs.1]
  cases s with
  | nil => rfl
  | cons ix up => exact ite_eq_left hs.2

/-- in a move the chance is the mean over the outcomes, with the time of the move added.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `T`: as in `Hierarchy.lateChance` (implicit)
* `ix`, `up`: the finest model with its state, and the chain above it (implicit)
* `hh`, `ht`: no hand-over is due, and the state is not terminal
* `n`, `m`: the number of steps left after the move, and the law of the time that has passed

The result is the equation. -/
theorem lateChance_move {ix : Σ i, St i} {up : Sit ι St} (hh : Hy.hand (ix :: up) = none)
    (ht : (Hy.model ix.1).terminal ix.2 = false) (n : ℕ) (m : Measure ℝ) :
    Hy.lateChance T (n + 1) m (ix :: up) = Meas.expect ((Hy.model ix.1).moveLaw ix.2) fun x =>
      Hy.lateChance T n (m ∗ x.1.law) ((⟨ix.1, x.2⟩ : Σ i, St i) :: up) := by
  have h1 : ¬ (Hy.model ix.1).terminal ix.2 = true := by rw [ht]; exact Bool.false_ne_true
  rw [Hierarchy.lateChance.eq_4 Hy T m n ix up hh]
  exact ite_eq_right h1

/-- the discounted chance that something happens lies between `e^(−ω T)` times the chance that it
happens by `T`, and this chance plus `e^(−ω T)` times the chance that it happens at all.

* `ω`: the discount rate (implicit)
* `hω`: it is not negative
* `T`: a time
* `m`: the law of the time at which it happens (implicit)
* `hm`: no time is negative, and the mass is at most 1

The result is the pair of inequalities; `laplace 0 m` is the mass. -/
theorem laplace_bounds {ω : ℝ} (hω : 0 ≤ ω) (T : ℝ) {m : Measure ℝ} (hm : IsTimeLaw m) :
    expFactor ω T * byChance T m ≤ laplace ω m ∧
      laplace ω m ≤ byChance T m + expFactor ω T * laplace 0 m := by
  have := hm.finite
  have e : byChance T m = ∫ t, (Set.Iic T).indicator (fun _ => (1 : ℝ)) t ∂m := by
    rw [integral_indicator measurableSet_Iic, integral_const, smul_eq_mul, mul_one]
    exact (measureReal_restrict_apply_univ _).symm
  have i1 : Integrable ((Set.Iic T).indicator fun _ => (1 : ℝ)) m :=
    (integrable_const _).indicator measurableSet_Iic
  have i2 := hm.integrable hω
  have i3 := hm.integrable (le_refl (0 : ℝ))
  have h0 : ∀ t, expFactor 0 t = 1 := fun t => by simp [expFactor]
  constructor
  · rw [e, ← integral_const_mul]
    refine integral_mono (i1.const_mul _) i2 fun t => ?_
    show expFactor ω T * (Set.Iic T).indicator (fun _ => (1 : ℝ)) t ≤ expFactor ω t
    unfold Set.indicator
    split_ifs with h
    · rw [mul_one]
      exact expFactor_falls hω h
    · rw [mul_zero]
      exact (expFactor_pos ω t).le
  · unfold laplace
    rw [e, ← integral_const_mul, ← integral_add i1 (i3.const_mul _)]
    refine integral_mono_ae i2 (i1.add (i3.const_mul _)) (hm.ae_nonneg.mono fun t ht => ?_)
    show expFactor ω t ≤ (Set.Iic T).indicator (fun _ => (1 : ℝ)) t + expFactor ω T * expFactor 0 t
    rw [h0, mul_one]
    unfold Set.indicator
    split_ifs with h
    · linarith [expFactor_le_one hω ht, (expFactor_pos ω T).le]
    · rw [zero_add]
      exact expFactor_falls hω (not_le.1 h).le

/-- **the discounted weight of what is left after `n` steps** lies between `e^(−ω T)` times the
chance that the play still goes on although no more than `T` has passed, and this chance plus
`e^(−ω T)`.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`: as in `Hierarchy.lateChance` (implicit)
* `hs`: the data of the hierarchy are sound
* `ω`: the discount rate (implicit)
* `hω`: it is not negative
* `T`: a time
* `n`, `m`, `s`: the number of steps that are looked at, the law of the time so far, and the
  situation

The result is the pair of inequalities, for each number of steps, each law of the time that has
passed and each situation; `laplace 0 m` is the mass of the law. -/
theorem late_bounds (hs : Hy.Sound) {ω : ℝ} (hω : 0 ≤ ω) (T : ℝ) : ∀ n m s, IsTimeLaw m →
    expFactor ω T * Hy.lateChance T n m s
      ≤ laplace ω m * Hy.cutLow (fun _ _ => 0) (fun _ => 0) (RandTime.disc ω) (fun _ => 0) 1 n s ∧
    laplace ω m * Hy.cutLow (fun _ _ => 0) (fun _ => 0) (RandTime.disc ω) (fun _ => 0) 1 n s
      ≤ Hy.lateChance T n m s + expFactor ω T * laplace 0 m := by
  intro n
  induction n with
  | zero =>
    intro m s hm
    show expFactor ω T * byChance T m ≤ laplace ω m * 1 ∧
      laplace ω m * 1 ≤ byChance T m + expFactor ω T * laplace 0 m
    rw [mul_one]
    exact laplace_bounds hω T hm
  | succ n ih =>
    intro m s hm
    by_cases hc : Hy.IsEdge s
    · have e : Hy.cutLow (fun _ _ => 0) (fun _ => 0) (RandTime.disc ω) (fun _ => 0) 1 (n + 1) s
          = 0 := Hy.lowStep_edge _ _ _ _ _ hc.1 hc.2
      rw [lateChance_edge hc, e, mul_zero, mul_zero, zero_add]
      exact ⟨le_rfl, mul_nonneg (expFactor_pos ω T).le (laplace_mem le_rfl hm).1⟩
    · rcases Hierarchy.hand_or_move hc with ⟨μ, hμ⟩ | ⟨ix, up, rfl, hh, ht⟩
      · have hp := hs.hand_prob hμ
        have e : Hy.cutLow (fun _ _ => 0) (fun _ => 0) (RandTime.disc ω) (fun _ => 0) 1 (n + 1) s
            = Meas.expect μ (Hy.cutLow (fun _ _ => 0) (fun _ => 0) (RandTime.disc ω) (fun _ => 0)
              1 n) := Hy.lowStep_hand _ _ _ _ _ hμ
        rw [lateChance_hand hμ, e, ← expect_mul_left, ← expect_mul_left]
        refine ⟨Meas.expect_mono hp.1 fun s' _ => (ih m s' hm).1, ?_⟩
        refine (Meas.expect_mono hp.1 fun s' _ => (ih m s' hm).2).trans ?_
        rw [Meas.expect_add_fun, expect_const, hp.2, one_mul]
      · have hp := (hs.model ix.1).move_prob ix.2 ht
        have e : Hy.cutLow (fun _ _ => 0) (fun _ => 0) (RandTime.disc ω) (fun _ => 0) 1 (n + 1)
            (ix :: up) = _ := Hy.lowStep_move _ _ _ _ _ hh ht
        have key := fun x : RandTime × St ix.1 =>
          ih _ ((⟨ix.1, x.2⟩ : Σ i, St i) :: up) (hm.conv x.1.isTimeLaw)
        rw [lateChance_move hh ht, e, ← expect_mul_left, ← expect_mul_left]
        have e1 : ∀ x : RandTime × St ix.1, ∀ v : ℝ,
            laplace ω m * (0 * 0 + RandTime.disc ω x.1 * v) = laplace ω (m ∗ x.1.law) * v :=
          fun x v => by rw [laplace_later hm]; ring
        simp only [e1]
        refine ⟨Meas.expect_mono hp.1 fun x _ => (key x).1, ?_⟩
        refine (Meas.expect_mono hp.1 fun x _ => (key x).2).trans ?_
        simp only [laplace_zero_later hm]
        rw [Meas.expect_add_fun, expect_const, hp.2, one_mul]

/-- if nothing counts, the value is 0.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`: as in `Hierarchy.lateChance` (implicit)
* `hs`: the data of the hierarchy are sound
* `ω`: the discount rate (implicit)
* `hω`: it is not negative
* `n`, `s`: the number of steps, and the situation

The result is the equation. -/
theorem cutLow_zero (hs : Hy.Sound) {ω : ℝ} (hω : 0 ≤ ω) (n : ℕ) (s : Sit ι St) :
    Hy.cutLow (fun _ _ => 0) (fun _ => 0) (RandTime.disc ω) (fun _ => 0) 0 n s = 0 := by
  have hm := fun d => RandTime.disc_mem hω d
  have h := hs.cutLow_mem (disc := RandTime.disc ω) (κ := 0) (C := 0) (b := 0) (low := fun _ _ => 0)
    (VLbar := fun _ => 0) (fun d => (hm d).1.le) (fun d => (hm d).2) le_rfl (fun _ _ => le_rfl)
    (fun _ _ => (mul_zero _).le) (fun _ => le_rfl) (fun _ => le_rfl) le_rfl le_rfl n s
  simp only [zero_mul] at h
  exact le_antisymm h.2 h.1

/-- **time runs on if and only if in any given time a play makes only finitely many steps.**

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`: as in `Hierarchy.lateChance` (implicit)
* `hs`: the data of the hierarchy are sound

The result is the equivalence: for every positive discount rate the discounted weight of what is
left after `n` steps goes to 0, exactly if for every time `T` the chance that the play still goes on
after `n` steps although no more than `T` has passed goes to 0. -/
theorem runsOn_iff_late (hs : Hy.Sound) : Hy.RunsOn ↔ ∀ T s,
    Tendsto (fun n => Hy.lateChance T n (Measure.dirac 0) s) atTop (𝓝 0) := by
  have h1 : ∀ ω : ℝ, laplace ω (Measure.dirac 0) = 1 := fun ω => by simp [laplace, expFactor]
  have h0 : IsTimeLaw (Measure.dirac (0 : ℝ)) := isTimeLaw_dirac le_rfl
  have key := fun ω (hω : 0 < ω) T n s => late_bounds hs hω.le T n _ s h0
  simp only [h1, one_mul, mul_one] at key
  have hp : ∀ T n s, 0 ≤ Hy.lateChance T n (Measure.dirac 0) s := by
    have : ∀ T n m s, 0 ≤ Hy.lateChance T n m s := fun T n => by
      induction n with
      | zero => exact fun m _ => measureReal_nonneg
      | succ n ih =>
        intro m s
        by_cases hc : Hy.IsEdge s
        · exact (lateChance_edge hc n m).symm.le
        · rcases Hierarchy.hand_or_move hc with ⟨μ, hμ⟩ | ⟨ix, up, rfl, hh, ht⟩
          · rw [lateChance_hand hμ]
            exact Meas.expect_nonneg (hs.hand_prob hμ).1 fun s' _ => ih m s'
          · rw [lateChance_move hh ht]
            exact Meas.expect_nonneg ((hs.model ix.1).move_prob ix.2 ht).1 fun x _ => ih _ _
    exact fun T n s => this T n _ s
  rw [Hy.runsOn_iff (fun _ _ => 0) (fun _ => 0) (fun _ => 0)]
  constructor
  · intro h T s
    have h2 := (h 1 one_pos s).const_mul (expFactor 1 T)⁻¹
    rw [mul_zero] at h2
    refine squeeze_zero (fun n => hp T n s) (fun n => ?_) h2
    rw [cutLow_zero hs zero_le_one, sub_zero, ← div_eq_inv_mul, le_div_iff₀' (expFactor_pos 1 T)]
    exact (key 1 one_pos T n s).1
  · intro h ω hω s
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    have h2 := (Metric.tendsto_atTop.1 (tendsto_mul_expFactor hω 1)) (ε / 2) (half_pos hε)
    obtain ⟨T, hT⟩ := h2
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (h T s)) (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    have h3 := hN n hn
    have h4 := hT T le_rfl
    have h5 := key ω hω T n s
    rw [Real.dist_eq, sub_zero] at h3 h4 ⊢
    rw [cutLow_zero hs hω.le, sub_zero, abs_of_nonneg ((mul_nonneg (expFactor_pos ω T).le
      (hp T n s)).trans h5.1)]
    rw [one_mul] at h4
    linarith [(abs_lt.1 h3).2, (abs_lt.1 h4).2, h5.2]

end SafeAgents

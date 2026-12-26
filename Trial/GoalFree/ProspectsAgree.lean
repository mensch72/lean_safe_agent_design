import Trial.GoalFree.ProspectsSlots

/-!
# Metrics that agree on situations agree for random times (trial, for review)

Let two metrics on prospects meet the list `ProspectOptionAxioms`, and let them agree on all
situations, where each outcome comes after one fixed delay and each plan brings an outcome. Then
they agree on all prospects whose outcomes come within some time.

**Why.** Take the prospect `n + 1` times, one after the other. Then split its outcomes by slots of
time (`ProspectsSlots.lean`), take finitely many plans, and show a failure (`ProspectsNet.lean`).
What comes out is a situation. All this changes the power by a constant and by what a failure costs
that lets the plan be carried out with a chance of the order `1/n`, which is of the order `log n`.
The power itself is multiplied by `n + 1`. So the difference vanishes in the limit.

**Main result.** `ProspectOptionAxioms.eq_of_bounded`.

**Status**: proved with the standard axioms only; no `sorry`. No new definition.
-/

namespace SafeAgents

open Pool MeasureTheory Set Filter

open scoped ENNReal Topology

namespace GoalFree

open Prospect

variable {X Y : Prospect → ℝ}

/-! ### What a failure costs -/

/-- a plan that is carried out more surely has no less power.

* `hX`, `hp`, `h`, `hp'`: `GoalFree.ProspectShared X`; `0 < p`; `p ≤ p'`; `p' ≤ 1`
* `X`: the metric (implicit), with `hX`: the four shared axioms
* `p`, `p'`: the two chances (implicit), with `hp`: positive, `h`: the comparison, `hp'`: at most 1

The result is the inequality. -/
theorem ProspectShared.point_mono (hX : ProspectShared X) {p p' : ℝ} (hp : 0 < p) (h : p ≤ p')
    (hp' : p' ≤ 1) : X (point p 1 0) ≤ X (point p' 1 0) := by
  refine hX.le_of_equiv (ok_point hp (h.trans hp') one_pos le_rfl)
    (ok_point (hp.trans_le h) hp' one_pos le_rfl) (Equiv.refl _) (fun _ => rfl)
    fun a => ⟨a, fun y t => ?_⟩
  show (ENNReal.ofReal p • Measure.dirac 0 : Measure ℝ) (Iic t)
    ≤ (ENNReal.ofReal p' • Measure.dirac 0 : Measure ℝ) (Iic t)
  simp only [_root_.smul_apply, smul_eq_mul]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _

/-- a failure costs nothing or something, but it does not help.

* `hX`: `GoalFree.ProspectShared X`
* `X`: the metric (implicit), with `hX`: the four shared axioms

The result is the inequality for the chance 1/2. -/
theorem ProspectShared.half_nonpos (hX : ProspectShared X) : X (point (1 / 2) 1 0) ≤ 0 := by
  have h := hX.point_mono (p := 1 / 2) (p' := 1) (by norm_num) (by norm_num) le_rfl
  rwa [hX.point_one] at h

/-- **What a failure costs grows at most like a logarithm**: if the plan is carried out with the
chance `1/(M + 1)`, the loss is at most `log₂ (2 (M + 1))` times the loss for the chance 1/2.

* `hX`: `GoalFree.ProspectShared X`
* `X`: the metric (implicit), with `hX`: the four shared axioms
* `M`: the number

The result is the inequality for the numbers of options. -/
theorem ProspectShared.loss_le (hX : ProspectShared X) (M : ℕ) :
    (2 : ℝ) ^ (-X (point (1 / (M + 1)) 1 0))
      ≤ (2 * ((M : ℝ) + 1)) ^ (-X (point (1 / 2) 1 0)) := by
  have hm : (1 : ℝ) ≤ (M : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg M)
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near hm one_lt_two
  have hh : 0 ≤ -X (point (1 / 2) 1 0) := neg_nonneg.2 hX.half_nonpos
  have h3 : X (point ((1 / 2 : ℝ) ^ (n + 1)) 1 0) ≤ X (point (1 / (M + 1)) 1 0) := by
    refine hX.point_mono (by positivity) ?_ ?_
    · rw [one_div_pow]
      exact one_div_le_one_div_of_le (by positivity) h2.le
    · rw [div_le_one (by positivity)]
      exact hm
  rw [hX.loss_pow (by norm_num) (by norm_num)] at h3
  calc (2 : ℝ) ^ (-X (point (1 / (M + 1)) 1 0))
      ≤ 2 ^ (((n + 1 : ℕ) : ℝ) * -X (point (1 / 2) 1 0)) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    _ = ((2 : ℝ) ^ (n + 1)) ^ (-X (point (1 / 2) 1 0)) := by
        rw [Real.rpow_mul zero_le_two, Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by rw [pow_succ']; linarith) hh

/-- **The choice between two doors is worth one bit**, for each metric that meets the list.

* `hX`: `GoalFree.ProspectOptionAxioms X`
* `X`: the metric (implicit), with `hX`: the list of axioms

The result is the equation. -/
theorem ProspectOptionAxioms.twoDoors_eq (hX : ProspectOptionAxioms X) : X twoDoors = 1 := by
  have h1 : (point 1 1 0).Ok := ok_point one_pos le_rfl one_pos le_rfl
  have e : (2 : ℝ) ^ X twoDoors = 2 := by
    refine (hX.optionsAdd _ _ h1 h1).trans ?_
    rw [hX.point_one, Real.rpow_zero]
    norm_num
  have h := Real.logb_rpow (b := 2) two_pos (by norm_num) (x := X twoDoors)
  rw [← h, e, Real.logb_self_eq_one one_lt_two]

/-! ### Prospects with bounded times -/

/-- **A metric that is at most another one on situations is so on bounded times**, first for a
prospect whose power is not negative.

* `hX`, `hY`, `hS`, `hN`: `GoalFree.ProspectOptionAxioms X`; `GoalFree.ProspectOptionAxioms Y`;
  `S.Ok`; `∀ (a : S.Opt) (y : S.Out), (S.law a y) (Set.Ioi ↑N) = 0`
* `X`, `Y`: the metrics (implicit), with `hX`, `hY`: the list of axioms
* `h`: on situations the first one is at most the second one
* `S`: the prospect (implicit), with `hS`: its laws
* `N`: the last time (implicit), with `hN`: nothing comes after it
* `hp`: the second metric is not negative at `S`

The result is the inequality. -/
theorem ProspectOptionAxioms.le_of_bounded_pos (hX : ProspectOptionAxioms X)
    (hY : ProspectOptionAxioms Y) (h : ∀ T : Situation, T.Ok → X T.toProspect ≤ Y T.toProspect)
    {S : Prospect} (hS : S.Ok) {N : ℕ} (hN : ∀ a y, S.law a y (Ioi (N : ℝ)) = 0)
    (hp : 0 ≤ Y S) : X S ≤ Y S := by
  obtain ⟨H, hH⟩ : ∃ H, H = -Y (point (1 / 2) 1 0) := ⟨_, rfl⟩
  have H0 : 0 ≤ H := hH ▸ neg_nonneg.2 hY.half_nonpos
  obtain ⟨c, hc⟩ : ∃ c, c = (2 : ℝ) ^ (H - X (point (1 / 2) 1 0)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (2 : ℝ) ^ (-Y (point 1 1 1)) := ⟨_, rfl⟩
  have c0 : 0 < c := hc ▸ Real.rpow_pos_of_pos two_pos _
  have b0 : 0 < b := hb ▸ Real.rpow_pos_of_pos two_pos _
  have y1 : 1 ≤ (2 : ℝ) ^ Y S := Real.one_le_rpow one_le_two hp
  have key : ∀ n : ℕ, ((2 : ℝ) ^ X S) ^ (n + 1)
      ≤ c * (b * 2 ^ H + 1) * ((n + 1) * (N : ℝ) + 1) ^ H * ((2 : ℝ) ^ Y S) ^ (n + 1) := fun n => by
    obtain ⟨M, hM⟩ : ∃ M, M = (n + 1) * N := ⟨_, rfl⟩
    have hP := hS.again n
    have hb' : ∀ a y, (S.again n).law a y (Ioi (M : ℝ)) = 0 := hM ▸ again_Ioi hS hN n
    have hT := hP.slots hb' le_rfl
    have h1 := hX.le_slots hP hb'
    have h2 := hX.timed_le hY h (q := (S.again n).slot M)
      (v := fun p => (S.again n).vol p.1 / (M + 1)) (d := fun p => ((p.2 : ℕ) : ℝ) + 0)
      (fun _ _ => ENNReal.toReal_nonneg) (hP.sum_slot_le M)
      (fun p => div_pos (hP.vol p.1) (by positivity))
      (fun p => add_nonneg (Nat.cast_nonneg _) le_rfl) (hP.exists_slot hb')
    have h2' : X ((S.again n).slots M 0) + X (point (1 / 2) 1 0) + Y (point (1 / 2) 1 0)
      ≤ Y (((S.again n).slots M 0).choice (point 1 1 0)) := h2
    have h3 := hY.optionsAdd _ _ hT (ok_point one_pos le_rfl one_pos le_rfl)
    rw [hY.point_one, Real.rpow_zero] at h3
    have h4 := hY.slots_le hP hb'
    have h5 := hY.loss_le M
    rw [← hH] at h5
    have eX := hX.again hS n
    have eY := hY.again hS n
    have pw : ∀ x : ℝ, ((2 : ℝ) ^ x) ^ (n + 1) = 2 ^ (((n : ℝ) + 1) * x) := fun x => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm]
      push_cast
      rfl
    have m1 : (1 : ℝ) ≤ (M : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg M)
    have eM : ((n + 1) * (N : ℝ) + 1) = (M : ℝ) + 1 := by rw [hM]; push_cast; rfl
    have g1 : 1 ≤ ((M : ℝ) + 1) ^ H := Real.one_le_rpow m1 H0
    have g2 : 1 ≤ ((2 : ℝ) ^ Y S) ^ (n + 1) := one_le_pow₀ y1
    have h6 : (2 : ℝ) ^ Y ((S.again n).slots M 0)
        ≤ b * 2 ^ H * ((M : ℝ) + 1) ^ H * ((2 : ℝ) ^ Y S) ^ (n + 1) := by
      calc (2 : ℝ) ^ Y ((S.again n).slots M 0)
          ≤ 2 ^ (Y (S.again n) + -Y (point 1 1 1) + -Y (point (1 / (M + 1)) 1 0)) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        _ = ((2 : ℝ) ^ Y S) ^ (n + 1) * b * 2 ^ (-Y (point (1 / (M + 1)) 1 0)) := by
            rw [Real.rpow_add two_pos, Real.rpow_add two_pos, eY, pw, hb]
        _ ≤ ((2 : ℝ) ^ Y S) ^ (n + 1) * b * (2 * ((M : ℝ) + 1)) ^ H :=
            mul_le_mul_of_nonneg_left h5 (mul_nonneg (pow_nonneg (zero_le_one.trans y1) _) b0.le)
        _ = _ := by
            rw [Real.mul_rpow zero_le_two (zero_le_one.trans m1)]
            ring
    rw [eM]
    calc ((2 : ℝ) ^ X S) ^ (n + 1) = 2 ^ X (S.again n) := by rw [pw, eX]
      _ ≤ 2 ^ (H - X (point (1 / 2) 1 0) + Y (((S.again n).slots M 0).choice (point 1 1 0))) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = c * (2 ^ Y ((S.again n).slots M 0) + 1) := by rw [Real.rpow_add two_pos, h3, hc]
      _ ≤ c * (b * 2 ^ H * ((M : ℝ) + 1) ^ H * ((2 : ℝ) ^ Y S) ^ (n + 1)
          + ((M : ℝ) + 1) ^ H * ((2 : ℝ) ^ Y S) ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left (add_le_add h6 (one_le_mul_of_one_le_of_one_le g1 g2)) c0.le
      _ = _ := by ring
  have hK : 0 ≤ c * (b * 2 ^ H + 1) :=
    mul_nonneg c0.le (add_nonneg (mul_nonneg b0.le (Real.rpow_nonneg zero_le_two _)) zero_le_one)
  exact (Real.rpow_le_rpow_left_iff one_lt_two).1
    (le_of_pow_growth (Real.rpow_pos_of_pos two_pos _) hK (Nat.cast_nonneg N) H0 key)

/-- **A metric that is at most another one on situations is so on all prospects whose outcomes come
within some time.**

* `hX`, `hY`, `hS`, `hN`: `GoalFree.ProspectOptionAxioms X`; `GoalFree.ProspectOptionAxioms Y`;
  `S.Ok`; `∀ (a : S.Opt) (y : S.Out), (S.law a y) (Set.Ioi ↑N) = 0`
* `X`, `Y`: the metrics (implicit), with `hX`, `hY`: the list of axioms
* `h`: on situations the first one is at most the second one
* `S`: the prospect (implicit), with `hS`: its laws
* `N`: the last time (implicit), with `hN`: nothing comes after it

The result is the inequality. -/
theorem ProspectOptionAxioms.le_of_bounded (hX : ProspectOptionAxioms X)
    (hY : ProspectOptionAxioms Y) (h : ∀ T : Situation, T.Ok → X T.toProspect ≤ Y T.toProspect)
    {S : Prospect} (hS : S.Ok) {N : ℕ} (hN : ∀ a y, S.law a y (Ioi (N : ℝ)) = 0) :
    X S ≤ Y S := by
  obtain ⟨k, hk⟩ := exists_nat_ge (-Y S)
  have hD := ok_twoDoors.again k
  have two : ∀ {Z : Prospect → ℝ}, ProspectOptionAxioms Z → Z (twoDoors.again k) = k + 1 :=
    fun hZ => by rw [hZ.again ok_twoDoors k, hZ.twoDoors_eq, mul_one]
  have z0 : ∀ a y, twoDoors.law a y (Ioi ((0 : ℕ) : ℝ)) = 0 := fun a y => by
    have e1 : (ENNReal.ofReal 1 • Measure.dirac 0 : Measure ℝ) (Ioi ((0 : ℕ) : ℝ)) = 0 := by
      rw [_root_.smul_apply, Measure.dirac_apply' _ measurableSet_Ioi,
        indicator_of_notMem (by simp), smul_zero]
    rcases a with a | a <;> rcases y with y | y
    exacts [e1, rfl, rfl, e1]
  have hB : ∀ a y, (S.andThen (twoDoors.again k)).law a y (Ioi (N : ℝ)) = 0 := fun a y => by
    have := hS.finite a.1 y.1
    have := hD.finite (a.2 y.1) y.2
    have h1 := again_Ioi ok_twoDoors z0 k (a.2 y.1) y.2
    have h2 := conv_Ioi (hN a.1 y.1) h1
    rwa [mul_zero, Nat.cast_zero, add_zero] at h2
  have h1 := hX.le_of_bounded_pos hY h (hS.andThen hD) hB (by
    rw [hY.oneAfterOther _ _ hS hD, two hY]
    linarith)
  rw [hX.oneAfterOther _ _ hS hD, hY.oneAfterOther _ _ hS hD, two hX, two hY] at h1
  linarith

/-- **Metrics that agree on situations agree on all prospects whose outcomes come within some
time.**

* `hX`, `hY`, `hS`, `hN`: `GoalFree.ProspectOptionAxioms X`; `GoalFree.ProspectOptionAxioms Y`;
  `S.Ok`; `∀ (a : S.Opt) (y : S.Out), (S.law a y) (Set.Ioi ↑N) = 0`
* `X`, `Y`: the metrics (implicit), with `hX`, `hY`: the list of axioms
* `h`: they agree on situations
* `S`: the prospect (implicit), with `hS`: its laws
* `N`: the last time (implicit), with `hN`: nothing comes after it

The result is the equation. -/
theorem ProspectOptionAxioms.eq_of_bounded (hX : ProspectOptionAxioms X)
    (hY : ProspectOptionAxioms Y) (h : ∀ T : Situation, T.Ok → X T.toProspect = Y T.toProspect)
    {S : Prospect} (hS : S.Ok) {N : ℕ} (hN : ∀ a y, S.law a y (Ioi (N : ℝ)) = 0) : X S = Y S :=
  le_antisymm (hX.le_of_bounded hY (fun T hT => (h T hT).le) hS hN)
    (hY.le_of_bounded hX (fun T hT => (h T hT).ge) hS hN)

end GoalFree

end SafeAgents

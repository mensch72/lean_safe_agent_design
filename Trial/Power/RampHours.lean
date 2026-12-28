import Trial.Rules.HierBits

/-!
# The ramp with many mornings to come: what it costs in hours to block it

In bits of long-term power it costs next to nothing to block the ramp if many mornings follow
(`Street.corner_bits` in `Trial/Rules/HierBits.lean`), and the soft rule of the published note then
blocks it with a chance of about 1/4 (`Street.corner_careless` in `Trial/Power/RampAhead.lean`).
Here the same loss is measured in units of the present lack of power, which gives a time. The robots
take turns.

* **`Street.both_ge`**: how much more lack of power two robots on the ramp bring than Ben's robot
  alone, as a bound from what Ada loses over the day.
* `Street.nowLack_ahead`: the present lack of power right before the robots choose.
* **`Street.corner_hours`**: at the corner of the example, blocking the ramp costs at least two
  hours of the present lack of power, for any number of later mornings.
* **`Street.corner_careful`**: a soft choice in units of the present lack, with the strength `b` per
  unit of time, blocks the ramp with a chance of at most `exp (-(7200 b))`, for any number of later
  mornings (times are in seconds).
-/

namespace SafeAgents

open Hierarchy Constrained Finset
open OpenHier

namespace Ramp

/-- How much it costs at least to be late, from what is lost over the day.

* `P`: the parameters of the metric (implicit)
* `hP`: the parameters of the metric fit the story
* `a`, `a'`, `h1`: the lack until Ada is at the stop, without and with a blocked ramp
* `b`, `b₁`, `b₀`, `h2`, `h3`: the lack from then until the morning ends; with a blocked ramp she
  gets the minibus or not
* `c`, `c₁`, `c₀`, `δ`, `h4`: the lack over the day, likewise; with a blocked ramp it is greater by
  at
  least `δ`
* `w`: the powerlessness of all later mornings (implicit)
* `q`: the chance that she still gets the minibus with a blocked ramp (implicit)
* `t`, `t'`, `ht`, `htt`: when Ada is at the stop without and with a blocked ramp
* `M`, `D`, `hM`, `hD`: when the morning ends, and how long the day is

The result is an inequality. -/
theorem late_ge {P : MetricPar} (hP : Fits P) {a b c a' b₁ b₀ c₁ c₀ w q t t' M D δ : ℝ} (ht : 0 ≤ t)
    (htt : t ≤ t') (hM : t' ≤ M) (hD : 0 < D) (h1 : a ≤ a') (h2 : b ≤ a')
    (h3 : b ≤ q * b₁ + (1 - q) * b₀) (h4 : c + δ ≤ q * c₁ + (1 - q) * c₀) :
    a * stayExp P.ωr t + expFactor P.ωr t * (b * stayExp P.ωr (M - t) +
        expFactor P.ωr (M - t) * (c * stayExp P.ωr D + expFactor P.ωr D * w)) +
        expFactor P.ωr M * (δ * stayExp P.ωr D) ≤
      a' * stayExp P.ωr t' + expFactor P.ωr t' *
        (q * (b₁ * stayExp P.ωr (M - t') + expFactor P.ωr (M - t') *
            (c₁ * stayExp P.ωr D + expFactor P.ωr D * w)) +
          (1 - q) * (b₀ * stayExp P.ωr (M - t') + expFactor P.ωr (M - t') *
            (c₀ * stayExp P.ωr D + expFactor P.ωr D * w))) := by
  have e0 := stayExp_zero P.ωr
  have e1 : 0 ≤ stayExp P.ωr t := e0 ▸ stayExp_le hP.ω_pos ht
  have e2 : 0 ≤ stayExp P.ωr (t' - t) := e0 ▸ stayExp_le hP.ω_pos (sub_nonneg.2 htt)
  have e3 : 0 ≤ stayExp P.ωr (M - t') := e0 ▸ stayExp_le hP.ω_pos (sub_nonneg.2 hM)
  have e4 : 0 < stayExp P.ωr D := e0 ▸ stayExp_lt hP.ω_pos hD
  have f : ∀ d, 0 < expFactor P.ωr d := fun d => Real.exp_pos _
  have add : ∀ d d', stayExp P.ωr (d + d') = stayExp P.ωr d + expFactor P.ωr d * stayExp P.ωr d' :=
    fun d d' => by
      unfold stayExp
      rw [expFactor_add]
      ring
  have g1 := add t (t' - t)
  have g2 := add (t' - t) (M - t')
  have g3 := expFactor_add P.ωr t (t' - t)
  have g4 := expFactor_add P.ωr (t' - t) (M - t')
  rw [add_sub_cancel] at g1 g3
  rw [show t' - t + (M - t') = M - t by ring] at g2 g4
  rw [g1, g2, g3, g4]
  have k1 := mul_nonneg (sub_nonneg.2 h1) e1
  have k2 := mul_nonneg (sub_nonneg.2 h2) e2
  have k3 := mul_nonneg (sub_nonneg.2 h3) e3
  have g5 := expFactor_add P.ωr t (M - t)
  rw [add_sub_cancel, g4] at g5
  rw [g5]
  have k4 := mul_nonneg (f (M - t')).le (mul_nonneg (sub_nonneg.2 h4) e4.le)
  have k5 := mul_nonneg (f (t' - t)).le (add_nonneg k3 k4)
  have k6 := mul_nonneg (f t).le (add_nonneg k2 k5)
  refine sub_nonneg.1 ((add_nonneg k1 k6).trans_eq ?_)
  ring

namespace Street

variable {g : Street} {P : MetricPar} {next : Who → ℝ} {w : ℝ}

/-- **How much worse both robots on the ramp are than Ben's robot alone**, for the whole metric.

* `g`, `hg`: the street; its numbers fit the story where this is needed
* `P`: the parameters of the metric (implicit)
* `next`: what each person can do from tomorrow on (implicit)
* `w`: the powerlessness of all later mornings (implicit)
* `hP`: the parameters of the metric fit the story
* `hξ`: the exponent for inequality between persons is at least the one for chances
* `hday`: the day takes some time
* `p`, `hp`: what the robots do; it does not matter, as long as they choose by lotteries over their
  menus
* `x`, `hx`: how far Ada is from the ramp, not negative
* `hfree`: with one robot on the ramp Ada is in time for certain
* `hin`: also with a blocked ramp she is at the stop before the morning ends
* `h1`: each person can do something from tomorrow on
* `hnear`: Ada will not have much more than Ben from tomorrow on
* `hlate`: with both robots on the ramp Ada misses the minibus often enough
* `δ`, `hδ`: by how much the lack of power over the day is then greater at least

The result is an inequality. -/
theorem both_ge (hg : g.Ok) (hP : Fits P) (hξ : P.ζ ≤ P.ξ) (hday : 0 < g.day)
    {p : Sit Lev LevSt → (Bool → Bool) → ℝ} (hp : (g.play true true P 0).Laws p) {x : ℝ}
    (hx : 0 ≤ x) (hfree : g.chance true x (turn true) = 1)
    (hin : g.arrive (true, true) x ≤ g.morning) (h1 : ∀ o, 1 ≤ next o)
    (hnear : ((g.town + g.quarter : ℕ) : ℝ) * next .ada ≤
      ((g.town + g.quarter : ℕ) + 2) * next .ben)
    (hlate : 2 * (1 + g.chance true x (true, true)) ≤ (1 - g.chance true x (true, true)) * g.town)
    {δ : ℝ} (hδ : low2 P (1 + g.town * next .ada) (1 + (g.town + 1) * next .ben) + δ ≤
      g.chance true x (true, true) *
          low2 P (1 + (g.town + 1) * next .ada) (1 + (g.town + 1) * next .ben) +
        (1 - g.chance true x (true, true)) *
          low2 P (1 + (g.quarter + 1) * next .ada) (1 + (g.town + 1) * next .ben)) :
    (g.playAll P next w).VL p (placed true x (turn true)) +
        expFactor P.ωr g.morning * (δ * stayExp P.ωr g.day) ≤
      (g.playAll P next w).VL p (placed true x (true, true)) := by
  have h0 : ∀ o, 0 ≤ next o := fun o => zero_le_one.trans (h1 o)
  obtain ⟨e0, e1⟩ := arrive_le hg hx
  have hc := chance_mem hg true x (true, true)
  have e := arrive_turn hg hx true
  rw [VL_placed_on hg hP h0 hp hfree (by rw [e]; exact e0) (by rw [e]; exact e1.trans hin),
    VL_placed_any hg hP h0 hp (e0.trans e1) hin, e, lackOn_turn, lackOn_turn, lackOn_turn,
    afterStop, afterStop, stopCount_ben g next _ false, stopCount_true, stopCount_true,
    stopCount_missed]
  generalize g.chance true x (true, true) = q at hc hlate hδ
  obtain ⟨hq, hq1⟩ := hc
  have hA := h1 .ada
  have hB := h1 .ben
  simp only [things, owner, Who.of, Bool.not_true, Bool.toNat_true, Nat.cast_add, Nat.cast_one,
    ite_true, Bool.false_eq_true, ite_false, mul_one] at hnear ⊢
  generalize next .ada = a at hA hnear hδ
  generalize next .ben = b at hB hnear hδ
  have hT : (0 : ℝ) ≤ g.town := Nat.cast_nonneg _
  have hQ : (0 : ℝ) ≤ g.quarter := Nat.cast_nonneg _
  generalize (g.town : ℝ) = T at *
  generalize (g.quarter : ℝ) = Q at *
  have hq2 : 0 ≤ 1 - q := sub_nonneg.2 hq1
  have ha : 0 < a := by linarith
  have hb : 0 < b := by linarith
  have k0 : (q * (3 + (T + Q + 2) * a) + (1 - q) * (2 + (Q + 1) * a)) + 2 ≤ 3 + (T + Q) * a := by
    nlinarith [mul_le_mul_of_nonneg_right hlate ha.le, mul_nonneg hq ha.le]
  have k1 : 0 < q * (3 + (T + Q + 2) * a) + (1 - q) * (2 + (Q + 1) * a) := by
    have h3 : 2 ≤ 2 + (Q + 1) * a := by nlinarith [mul_nonneg hQ ha.le]
    have h4 : 2 ≤ 3 + (T + Q + 2) * a := by
      nlinarith [mul_nonneg hQ ha.le, mul_nonneg hT ha.le]
    nlinarith [mul_le_mul_of_nonneg_left h4 hq, mul_le_mul_of_nonneg_left h3 hq2]
  refine late_ge hP e0 e1 hin hday ?_ ?_ ?_ ?_
  · rw [low2_comm]
    refine low2_le hP (by linarith) (by nlinarith) (by linarith) ?_
    nlinarith
  · rw [low2_comm]
    have h3 := low2_wait hP hξ (a := 3 + (T + Q) * a) (b := 3 + (T + Q + 2) * b)
      (a' := 1 + (q * (3 + (T + Q + 2) * a) + (1 - q) * (2 + (Q + 1) * a))) (by linarith)
      (by linarith) (by linarith)
    refine h3.le.trans (le_of_eq ?_)
    congr 1
    ring
  · rw [low2_comm]
    refine (low2_le hP k1 (by positivity) (by linarith) le_rfl).trans
      (low2_mix hP (by positivity) (by positivity) (by positivity) hq hq1)
  · rw [low2_comm]
    exact hδ

/-- The numbers of the corner: what Ada loses over the day, beside the present lack of a person.

* `a`, `ha`: what Ada can do from tomorrow on, at least one thing

The result is an inequality. -/
theorem hours_share {a : ℝ} (ha : 1 ≤ a) :
    91 / 100 * (5 + 13 * a)⁻¹ ≤ 1 / 2 * (1 + 11 * a)⁻¹ + 1 / 2 * (1 + 4 * a)⁻¹ - (1 + 10 * a)⁻¹ :=
        by
  have h0 : 0 < 5 + 13 * a := by linarith
  have h1 : 0 < 1 + 11 * a := by linarith
  have h2 : 0 < 1 + 4 * a := by linarith
  have h3 : 0 < 1 + 10 * a := by linarith
  rw [← sub_nonneg, show 1 / 2 * (1 + 11 * a)⁻¹ + 1 / 2 * (1 + 4 * a)⁻¹ - (1 + 10 * a)⁻¹ -
    91 / 100 * (5 + 13 * a)⁻¹ = (52 / 10 * a ^ 3 + 2192 / 100 * a ^ 2 - 205 / 10 * a - 182 / 100) /
      (2 * ((1 + 11 * a) * (1 + 4 * a) * (1 + 10 * a) * (5 + 13 * a))) by field_simp; ring]
  refine div_nonneg ?_ (by positivity)
  nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 ha), pow_pos (zero_lt_one.trans_le ha) 3,
    mul_nonneg (mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 ha)) (sub_nonneg.2 ha)]

/-- The day of the example, seen from the beginning of the morning, counts for at least four hours,
also after the factor 91/100. The declaration has no arguments. The result is an inequality. -/
theorem hours_time : 14400 ≤ expFactor wishes.ωr corner.morning * (91 / 100 *
    stayExp wishes.ωr corner.day) := by
  have e1 : expFactor wishes.ωr corner.morning = Real.exp (-(1 / 8)) := by
    norm_num [expFactor, wishes, corner]
  have e2 : stayExp wishes.ωr corner.day = 28800 * (1 - Real.exp (-1)) := by
    norm_num [stayExp, expFactor, wishes, corner]
    ring
  have h1 : 7 / 8 ≤ Real.exp (-(1 / 8)) := by linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
  have h2 : Real.exp (-1) ≤ 368 / 1000 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  rw [e1, e2]
  nlinarith

variable (g) in
/-- The present lack of power right before the robots choose,
    if people expect the usual robot on the
ramp.

* `g`: the street
* `P`: the parameters of the metric (implicit)
* `hP`: the parameters of the metric fit the story
* `x`: how far Ada is from the ramp on each morning (implicit)
* `hfree`: with one robot on the ramp Ada is in time for certain
* `who`: which robot may wait on the ramp on each morning
* `n`, `k`: the number of the later mornings, and the number of this one
* `w`: the powerlessness of all later mornings; it does not matter here

The result is an equation. -/
theorem nowLack_ahead (hP : Fits P) {x : ℕ → ℝ} (hfree : ∀ k i, g.chance true (x k) (turn i) = 1)
    (who : ℕ → Bool) (n k : ℕ) (w : ℝ) :
    (playAll { g with habit := turn (who k) } P (g.ahead P x who n (k + 1)) w).nowLack
        (keepTo (only (who k))) (before true (x k)) =
      low2 P (g.ahead P x who (n + 1) k .ada) (g.ahead P x who (n + 1) k .ben) := by
  have h3 : ∀ o, 0 < (playAll { g with habit := turn (who k) } P (g.ahead P x who n (k + 1)) w).V
      (keepTo (only (who k))) o (before true (x k)) := fun o =>
    zero_lt_one.trans_le (one_le_ahead (g := g) hP hfree who (n + 1) k o)
  rw [OpenHier.nowLack, OpenHier.P_eq]
  refine (two_rpow_neg_levelP P.ζ P.ξ P.η (fun _ => 1) _ h3 ?_).trans ?_
  · exact Finset.sum_pos (fun o _ => mul_pos one_pos (Real.rpow_pos_of_pos (h3 o) _))
      Finset.univ_nonempty
  · rw [lowWeight, lowAgg, sum_who, one_mul, one_mul]
    rfl

/-- **At the corner of the example,
    blocking the ramp costs at least two hours of the present lack of
power, however many mornings follow.** Times are in seconds.

* `who`: which robot may wait on the ramp on each morning (implicit)
* `n`, `k`: the number of the later mornings, and the number of this one (implicit)
* `hw`: from this morning on the robots take turns

The result is an inequality; its left side is 7200 times the present lack of power right before the
choice (`nowLack_ahead`),
    its right side the difference of the lack ahead with both robots on the ramp
and with the one whose turn it is. -/
theorem corner_hours {who : ℕ → Bool} {n k : ℕ}
    (hw : ∀ j, j < n → who (k + j + 1) = !who (k + j)) :
    7200 * low2 wishes (corner.ahead wishes (fun _ => 12) who (n + 1) k .ada)
        (corner.ahead wishes (fun _ => 12) who (n + 1) k .ben) ≤
      (corner.playAll wishes (corner.ahead wishes (fun _ => 12) who n (k + 1))
          (corner.aheadLow wishes 7200 (fun _ => 12) who n (k + 1))).VL
            (keepTo (only (who k))) (placed true 12 (true, true)) -
        (corner.playAll wishes (corner.ahead wishes (fun _ => 12) who n (k + 1))
          (corner.aheadLow wishes 7200 (fun _ => 12) who n (k + 1))).VL
            (keepTo (only (who k))) (placed true 12 (turn (who k))) := by
  have h1 : corner.chance true 12 (true, true) = 1 / 2 := by
    rw [chance_sees, (twelve_corner _).2, ite_eq_left rfl]
  have hfree : ∀ i, corner.chance true 12 (turn i) = 1 := fun i => by
    rw [chance_sees, (twelve_corner _).2, ite_eq_right (by cases i <;> simp [turn, pair])]
  have hbest := (corner_turns wishes_fits le_rfl 7200 who n k).2 hw 0 n.zero_le (turn true)
  have hw' : ∀ j, j + 1 < n → who (k + 1 + j + 1) = !who (k + 1 + j) := fun j hj => by
    have h2 := hw (j + 1) hj
    rwa [show k + (j + 1) + 1 = k + 1 + j + 1 by omega,
      show k + (j + 1) = k + 1 + j by omega] at h2
  have hnear : ∀ o o', ((corner.town + corner.quarter : ℕ) : ℝ) *
      corner.ahead wishes (fun _ => 12) who n (k + 1) o ≤
        ((corner.town + corner.quarter : ℕ) + 2) *
          corner.ahead wishes (fun _ => 12) who n (k + 1) o' :=
    ahead_near wishes_fits (by decide) (fun _ => hfree) hw'
  have hone := one_le_ahead (g := corner) (x := fun _ => 12) wishes_fits (fun _ => hfree) who n
    (k + 1)
  have hstep := ahead_step (g := corner) (x := fun _ => 12) wishes_fits (fun _ => hfree) who n k
  have h2 := both_ge (p := keepTo (only (who k)))
    (w := corner.aheadLow wishes 7200 (fun _ => 12) who n (k + 1)) corner_ok
    wishes_fits le_rfl (by norm_num [corner]) (only_laws _ _) (by norm_num) (hfree true)
    (by rw [(twelve_corner _).1, ite_eq_left rfl]; norm_num [corner]) hone (hnear _ _)
    (by rw [h1]; norm_num [corner])
    (δ := 91 / 100 * (5 + 13 * corner.ahead wishes (fun _ => 12) who n (k + 1) .ada)⁻¹) (by
      rw [h1]
      simp only [low2_wishes]
      have h3 := hours_share (hone .ada)
      norm_num [corner] at h3 ⊢
      linarith)
  have hle : who k = false → corner.ahead wishes (fun _ => 12) who n (k + 1) .ada ≤
      corner.ahead wishes (fun _ => 12) who n (k + 1) .ben := fun h => by
    cases n with
    | zero => exact le_rfl
    | succ n =>
      obtain ⟨h3, h4⟩ := ahead_upto (g := corner) (x := fun _ => 12) wishes_fits (fun _ => hfree)
        (n + 1) (k + 1) hw'
      have h5 : who (k + 1) = true := by rw [hw 0 (Nat.succ_pos n), Nat.add_zero, h]; rfl
      rw [h5] at h3 h4
      exact h4.le.trans ((turns_order (by norm_num [corner]) n).le.trans h3.ge)
  have hT := hours_time
  have h7 : 0 < (5 + 13 * corner.ahead wishes (fun _ => 12) who n (k + 1) .ada)⁻¹ :=
    inv_pos.2 (by linarith [hone .ada])
  have h8 : ∀ o, (corner.ahead wishes (fun _ => 12) who (n + 1) k o)⁻¹ ≤
      (5 + 13 * corner.ahead wishes (fun _ => 12) who n (k + 1) .ada)⁻¹ := fun o => by
    refine inv_anti₀ (by linarith [hone .ada]) ?_
    have h9 := hnear .ada .ben
    have h10 := hone .ada
    have h11 := hone .ben
    have e1 : ((corner.town + corner.quarter : ℕ) : ℝ) = 13 := by norm_num [corner]
    rw [e1] at h9
    cases o with
    | ada =>
      have h12 := hstep false
      rw [e1] at h12
      refine le_of_le_of_eq ?_ h12.symm
      show _ ≤ 5 + (13 + if false = who k then (2 : ℝ) else 0) *
        corner.ahead wishes (fun _ => 12) who n (k + 1) .ada
      split_ifs <;> nlinarith
    | ben =>
      have h12 := hstep true
      rw [e1] at h12
      refine le_of_le_of_eq ?_ h12.symm
      show _ ≤ 5 + (13 + if true = who k then (2 : ℝ) else 0) *
        corner.ahead wishes (fun _ => 12) who n (k + 1) .ben
      split_ifs with h13
      · linarith
      · have h14 := hle (by cases h15 : who k <;> simp_all)
        linarith
  rw [low2_wishes]
  have h15 := h8 .ada
  have h16 := h8 .ben
  have h17 := mul_le_mul_of_nonneg_right hT h7.le
  have h18 := le_sub_iff_add_le'.2 (h2.trans' (add_le_add_left hbest _))
  refine le_trans ?_ h18
  nlinarith

/-- **A soft choice in units of the present lack stays careful, however many mornings follow**: the
chance that both robots block the ramp is at most `exp (-(7200 b))`.

* `who`: which robot may wait on the ramp on each morning (implicit)
* `n`, `k`: the number of the later mornings, and the number of this one (implicit)
* `hw`: from this morning on the robots take turns
* `b`, `hb`: how strongly the choice reads a loss, per second of the present lack; not negative

The result is an inequality; its left side is the chance of the joint action that blocks the ramp.
    -/
theorem corner_careful {who : ℕ → Bool} {n k : ℕ}
    (hw : ∀ j, j < n → who (k + j + 1) = !who (k + j)) {b : ℝ} (hb : 0 ≤ b) :
    Real.exp (-(b * (corner.playAll wishes (corner.ahead wishes (fun _ => 12) who n (k + 1))
          (corner.aheadLow wishes 7200 (fun _ => 12) who n (k + 1))).VL
            (keepTo (only (who k))) (placed true 12 (true, true)) /
          low2 wishes (corner.ahead wishes (fun _ => 12) who (n + 1) k .ada)
            (corner.ahead wishes (fun _ => 12) who (n + 1) k .ben))) /
        ∑ m, Real.exp (-(b * (corner.playAll wishes
            (corner.ahead wishes (fun _ => 12) who n (k + 1))
            (corner.aheadLow wishes 7200 (fun _ => 12) who n (k + 1))).VL
              (keepTo (only (who k))) (placed true 12 m) /
            low2 wishes (corner.ahead wishes (fun _ => 12) who (n + 1) k .ada)
              (corner.ahead wishes (fun _ => 12) who (n + 1) k .ben))) ≤
      Real.exp (-(7200 * b)) := by
  have h1 := corner_hours hw
  have hfree : ∀ (_ : ℕ) i, corner.chance true 12 (turn i) = 1 := fun _ i => by
    rw [chance_sees, (twelve_corner _).2, ite_eq_right (by cases i <;> simp [turn, pair])]
  have hone := one_le_ahead (g := corner) (x := fun _ => 12) wishes_fits hfree who (n + 1) k
  have h2 := low2_pos wishes (zero_lt_one.trans_le (hone .ada)) (zero_lt_one.trans_le (hone .ben))
  generalize low2 wishes _ _ = u at h1 h2 ⊢
  have h3 : ∀ y : ℝ, b * y / u = b / u * y := fun y => by ring
  have h4 : ∀ m, 0 < Real.exp (-(b * (corner.playAll wishes
      (corner.ahead wishes (fun _ => 12) who n (k + 1))
      (corner.aheadLow wishes 7200 (fun _ => 12) who n (k + 1))).VL
        (keepTo (only (who k))) (placed true 12 m) / u)) := fun m => Real.exp_pos _
  refine (div_le_div_of_nonneg_left (h4 _).le (h4 (turn (who k)))
    (Finset.single_le_sum (fun m _ => (h4 m).le) (Finset.mem_univ (turn (who k))))).trans ?_
  rw [← Real.exp_sub, h3, h3]
  refine Real.exp_le_exp.2 ?_
  have h5 := mul_le_mul_of_nonneg_left h1 (div_nonneg hb h2.le)
  have h6 : b / u * (7200 * u) = 7200 * b := by field_simp
  rw [h6, mul_sub] at h5
  linarith

end Street

end Ramp

end SafeAgents

import Trial.Power.RampTurns

/-!
# Turns at the ramp, for the whole metric

`Trial/Power/RampTurns.lean` compares the lack of power at the moment at which the robots have
chosen. The metric of the published note adds the lack up over time: until Ada is at the stop, until
the morning ends, over the day, and over all mornings that follow. This file has the results for
this number. It is `V_L`, and the level is `L = −(1/η) log₂ V_L`, so a smaller number is better.

* `Street.playAll`: one morning with more mornings to come, now also with the lack that they will
  bring. **`Street.VL_placed_any`**, `Street.VL_placed_on`: what the choice of the robots means for
  the whole time, in closed form.
* **`Street.poorer_first_all`**: the parcel should go to the person who will have less from tomorrow
  on. `Street.one_better`: one robot on the ramp is better than none. **`Street.both_worse`**: it is
  better than both, if Ada is then late often enough and the town is worth the way.
* **`Street.turns_better_all`**: for two or more mornings, taking turns is better than any fixed
  arrangement.
* **`Street.best_iff_turns`**: an arrangement says for every morning which robot may wait on the
  ramp. It is *best* on a morning if no joint action of the two robots is better, given that the
  arrangement is kept from tomorrow on. An arrangement is best on every morning **if and only if the
  robots take turns**. `Street.suits_iff_turns` compares only the two robots alone and needs less.
* **`Street.corner_turns`**: this holds at the corner of the example, for any number of mornings and
  all parameters with `ξ ≥ ζ`.

So robots that follow this metric and look ahead over several mornings take turns without being told
to be fair. Whose turn it is on the first morning is left open. It is needed that `ξ ≥ ζ`, that one
robot on the ramp never makes Ada late, and that the persons do not discount.
-/

namespace SafeAgents

open Hierarchy Constrained Finset OpenHier

namespace Ramp

/-! ### Numbers -/

/-- One more thing to do each day is worth more to the person who will have less from tomorrow on,
in plain numbers.

* `c`, `hc`: the waypoints of the morning that are still to come
* `S`, `hS`: the number of errands of a day without a parcel
* `e`, `he`: how many errands more a parcel gives
* `A`, `B`, `hB`, `h`: what the two persons can do from tomorrow on; `B` is less, and at least 1
* `h2`: there are enough errands

The result is a strict inequality. -/
theorem inv_gain_lt {c S e A B : ℝ} (hc : 0 ≤ c) (hS : 0 < S) (he : 0 < e) (hB : 1 ≤ B) (h : B < A)
    (h2 : c ^ 2 < S * (S + e)) :
    (c + (S + e) * B)⁻¹ + (c + S * A)⁻¹ < (c + (S + e) * A)⁻¹ + (c + S * B)⁻¹ := by
  have hB0 : 0 < B := by linarith
  have hA0 : 0 < A := by linarith
  have key : (c + (S + e) * B)⁻¹ - (c + (S + e) * A)⁻¹ < (c + S * B)⁻¹ - (c + S * A)⁻¹ := by
    rw [inv_sub_inv (by positivity) (by positivity), inv_sub_inv (by positivity) (by positivity),
      div_lt_div_iff₀ (by positivity) (by positivity)]
    have h3 : 1 ≤ A * B := by nlinarith
    have h4 : 0 < e * (A - B) := mul_pos he (by linarith)
    have h5 : c ^ 2 < S * (S + e) * (A * B) :=
      h2.trans_le (le_mul_of_one_le_right (by positivity) h3)
    nlinarith [mul_pos h4 (sub_pos.2 h5)]
  linarith

/-- The step for the comparison of turns with a fixed arrangement, at any moment of a morning, in
plain numbers.

* `c`, `hc`, `hce`: the waypoints of the morning that are still to come
* `S`, `hS`: the number of errands of a day without a parcel
* `e`, `he`, `he2`: how many errands more a parcel gives
* `A`, `B`: the counts from tomorrow on with a fixed arrangement: with and without the parcels
  (implicit)
* `C`, `D`: the counts from tomorrow on with turns: of the person whose turn is tomorrow, and of the
  other one (implicit)
* `hB`: the least count is not too small
* `h1`, `h2`, `h4`: the counts with turns lie between the ones with a fixed arrangement
* `h5`: the sum of the inverse counts is not greater with turns

The result is a strict inequality. -/
theorem turn_step_any {c S e A B C D : ℝ} (hc : 0 ≤ c) (hce : c ≤ 2 * e) (he : 0 < e) (he2 : e ≤ 2)
    (hS : 1 ≤ S) (hB : 7 ≤ B) (h1 : B ≤ D) (h2 : B < C) (h4 : D ≤ A)
    (h5 : C⁻¹ + D⁻¹ ≤ A⁻¹ + B⁻¹) :
    (c + (S + e) * D)⁻¹ + (c + S * C)⁻¹ < (c + (S + e) * A)⁻¹ + (c + S * B)⁻¹ := by
  have hB0 : 0 < B := by linarith
  have hD0 : 0 < D := by linarith
  have hC0 : 0 < C := by linarith
  have hA0 : 0 < A := by linarith
  have hS0 : 0 < S := by linarith
  have hT : 0 < S + e := by linarith
  have e1 : (c + (S + e) * D)⁻¹ - (c + (S + e) * A)⁻¹ ≤ (D⁻¹ - A⁻¹) / (S + e) := by
    rw [inv_sub_inv (by positivity) (by positivity), inv_sub_inv hD0.ne' hA0.ne', div_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h6 : (S + e) * (D * A * (S + e)) ≤ (c + (S + e) * D) * (c + (S + e) * A) := by
      nlinarith [mul_nonneg hc hc, mul_nonneg hc (mul_nonneg hT.le (add_pos hD0 hA0).le)]
    nlinarith [mul_le_mul_of_nonneg_left h6 (sub_nonneg.2 h4)]
  have e2 : (B⁻¹ - C⁻¹) / (S + e) < (c + S * B)⁻¹ - (c + S * C)⁻¹ := by
    rw [inv_sub_inv hB0.ne' hC0.ne', inv_sub_inv (by positivity) (by positivity), div_div,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    have h8 : c ^ 2 + c * (S * (B + C)) < S * e * (B * C) := by
      have h9 : c ^ 2 ≤ 2 * e * (2 * e) := by nlinarith
      have h10 : c * (S * (B + C)) ≤ 2 * e * (S * (B + C)) :=
        mul_le_mul_of_nonneg_right hce (by positivity)
      have h11 : 7 * C ≤ B * C := mul_le_mul_of_nonneg_right hB hC0.le
      have h12 : 0 < 3 * (S * C) - 4 * e := by nlinarith [mul_le_mul_of_nonneg_right hS hC0.le]
      have h13 : 2 * e * (2 * e) + 2 * e * (S * (B + C)) < e * (S * (7 * C)) := by
        nlinarith [mul_pos he h12, mul_pos he (mul_pos hS0 (sub_pos.2 h2))]
      nlinarith [mul_le_mul_of_nonneg_left h11 (mul_nonneg he.le hS0.le)]
    have h6 : (c + S * B) * (c + S * C) < S * (S + e) * (B * C) := by nlinarith
    nlinarith [mul_lt_mul_of_pos_left h6 (sub_pos.2 h2)]
  have h6 : (D⁻¹ - A⁻¹) / (S + e) ≤ (B⁻¹ - C⁻¹) / (S + e) :=
    div_le_div_of_nonneg_right (by linarith) hT.le
  linarith

/-- A chance between two counts of one person is not better than the mean count.

* `P`: the parameters of the metric (implicit)
* `hP`: the parameters of the metric fit the story
* `a`, `a'`, `b`, `ha`, `ha'`, `hb`: the counts: `a` or `a'` of the one person, `b` of the other
  one, all positive
* `q`, `hq`, `hq1`: the chance of `a`

The result is an inequality. -/
theorem low2_mix {P : MetricPar} (hP : Fits P) {a a' b q : ℝ} (ha : 0 < a) (ha' : 0 < a')
    (hb : 0 < b) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    low2 P (q * a + (1 - q) * a') b ≤ q * low2 P a b + (1 - q) * low2 P a' b := by
  have hr : 0 < P.ξ / P.ζ := div_pos hP.ξ_pos hP.ζ_pos
  have hs : 0 < P.η / P.ξ := div_pos hP.η_pos hP.ξ_pos
  have hq2 : 0 ≤ 1 - q := sub_nonneg.2 hq1
  unfold low2
  generalize P.ξ / P.ζ = r at hr
  generalize P.η / P.ξ = t at hs
  have hu : 0 < a ^ (-r) := Real.rpow_pos_of_pos ha _
  have hu' : 0 < a' ^ (-r) := Real.rpow_pos_of_pos ha' _
  have hc : 0 < b ^ (-r) := Real.rpow_pos_of_pos hb _
  have hm : 0 < a ^ q * a' ^ (1 - q) :=
    mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos ha' _)
  have h1 : (q * a + (1 - q) * a') ^ (-r) ≤ (a ^ (-r)) ^ q * (a' ^ (-r)) ^ (1 - q) := by
    refine (Real.rpow_le_rpow_of_nonpos hm (Real.geom_mean_le_arith_mean2_weighted hq hq2 ha.le
      ha'.le (by ring)) (neg_nonpos.2 hr.le)).trans (le_of_eq ?_)
    rw [Real.mul_rpow (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg ha'.le _), ← Real.rpow_mul ha.le,
      ← Real.rpow_mul ha'.le, ← Real.rpow_mul ha.le, ← Real.rpow_mul ha'.le, mul_comm q,
      mul_comm (1 - q)]
  generalize a ^ (-r) = u at h1 hu
  generalize a' ^ (-r) = u' at h1 hu'
  generalize b ^ (-r) = c at hc
  have hX : 0 < u + c := add_pos hu hc
  have hX' : 0 < u' + c := add_pos hu' hc
  have hz : 0 < (u + c) ^ q * (u' + c) ^ (1 - q) :=
    mul_pos (Real.rpow_pos_of_pos hX _) (Real.rpow_pos_of_pos hX' _)
  have h2 : u ^ q * u' ^ (1 - q) + c ≤ (u + c) ^ q * (u' + c) ^ (1 - q) := by
    have g1 := Real.geom_mean_le_arith_mean2_weighted hq hq2 (div_nonneg hu.le hX.le)
      (div_nonneg hu'.le hX'.le) (by ring)
    have g2 := Real.geom_mean_le_arith_mean2_weighted hq hq2 (div_nonneg hc.le hX.le)
      (div_nonneg hc.le hX'.le) (by ring)
    rw [Real.div_rpow hu.le hX.le, Real.div_rpow hu'.le hX'.le] at g1
    rw [Real.div_rpow hc.le hX.le, Real.div_rpow hc.le hX'.le] at g2
    have g3 : c ^ q * c ^ (1 - q) = c := by
      rw [← Real.rpow_add hc, add_sub_cancel, Real.rpow_one]
    refine (div_le_one hz).1 ?_
    calc _ = u ^ q / (u + c) ^ q * (u' ^ (1 - q) / (u' + c) ^ (1 - q)) +
          c ^ q / (u + c) ^ q * (c ^ (1 - q) / (u' + c) ^ (1 - q)) := by
          rw [div_mul_div_comm, div_mul_div_comm, g3, add_div]
      _ ≤ q * (u / (u + c)) + (1 - q) * (u' / (u' + c)) +
          (q * (c / (u + c)) + (1 - q) * (c / (u' + c))) := add_le_add g1 g2
      _ = q * ((u + c) / (u + c)) + (1 - q) * ((u' + c) / (u' + c)) := by ring
      _ = 1 := by rw [div_self hX.ne', div_self hX'.ne']; ring
  have h3 : 0 ≤ (q * a + (1 - q) * a') ^ (-r) :=
    Real.rpow_nonneg (add_nonneg (mul_nonneg hq ha.le) (mul_nonneg hq2 ha'.le)) _
  refine (Real.rpow_le_rpow (add_nonneg h3 hc.le) ((add_le_add_left h1 c).trans h2) hs.le).trans ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hX.le _) (Real.rpow_nonneg hX'.le _), ← Real.rpow_mul hX.le,
    ← Real.rpow_mul hX'.le, mul_comm q, mul_comm (1 - q), Real.rpow_mul hX.le,
    Real.rpow_mul hX'.le]
  exact Real.geom_mean_le_arith_mean2_weighted hq hq2 (Real.rpow_nonneg hX.le _)
    (Real.rpow_nonneg hX'.le _) (by ring)

/-- One waypoint less for the person who has more is made up for by one more for the other one.

* `P`: the parameters of the metric (implicit)
* `hP`: the parameters of the metric fit the story
* `hξ`: the exponent for inequality between persons is at least the one for chances
* `a`, `a'`, `b`, `ha'`, `h`, `hab`: the counts of the two persons; the one with `a` has not more
  than the other one, and loses at least one

The result is a strict inequality. -/
theorem low2_wait {P : MetricPar} (hP : Fits P) (hξ : P.ζ ≤ P.ξ) {a a' b : ℝ} (ha' : 0 < a')
    (h : a' + 1 ≤ a) (hab : a ≤ b) : low2 P a b < low2 P a' (b + 1) := by
  have ha : 1 < a := by linarith
  rw [low2_comm P a']
  refine low2_spread hP hξ (by linarith) ha' (by linarith) (by linarith) (by linarith)
    (by linarith) ?_
  have e1 : b⁻¹ - (b + 1)⁻¹ = 1 / (b * (b + 1)) := by
    rw [inv_sub_inv (by linarith) (by linarith)]
    congr 1
    ring
  have e2 : (a - 1)⁻¹ - a⁻¹ = 1 / ((a - 1) * a) := by
    rw [inv_sub_inv (by linarith) (by linarith)]
    congr 1
    ring
  have e3 : (a - 1)⁻¹ ≤ a'⁻¹ := inv_anti₀ ha' (by linarith)
  have e4 : 1 / (b * (b + 1)) < 1 / ((a - 1) * a) :=
    one_div_lt_one_div_of_lt (mul_pos (by linarith) (by linarith)) (by nlinarith)
  linarith

/-- To be late costs power at every moment of the morning.

* `P`: the parameters of the metric (implicit)
* `hP`: the parameters of the metric fit the story
* `a`, `a'`, `h1`: the lack until Ada is at the stop, without and with a blocked ramp
* `b`, `b₁`, `b₀`, `h2`, `h3`: the lack from then until the morning ends; with a blocked ramp she
  gets the minibus or not
* `c`, `c₁`, `c₀`, `h4`: the lack over the day, likewise
* `w`: the powerlessness of all later mornings (implicit)
* `q`: the chance that she still gets the minibus with a blocked ramp (implicit)
* `t`, `t'`, `ht`, `htt`: when Ada is at the stop without and with a blocked ramp
* `M`, `D`, `hM`, `hD`: when the morning ends, and how long the day is

The result is a strict inequality. -/
theorem late_lt {P : MetricPar} (hP : Fits P) {a b c a' b₁ b₀ c₁ c₀ w q t t' M D : ℝ} (ht : 0 ≤ t)
    (htt : t ≤ t') (hM : t' ≤ M) (hD : 0 < D) (h1 : a ≤ a') (h2 : b ≤ a')
    (h3 : b ≤ q * b₁ + (1 - q) * b₀) (h4 : c < q * c₁ + (1 - q) * c₀) :
    a * stayExp P.ωr t + expFactor P.ωr t * (b * stayExp P.ωr (M - t) +
        expFactor P.ωr (M - t) * (c * stayExp P.ωr D + expFactor P.ωr D * w)) <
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
  have k4 := mul_pos (f (M - t')) (mul_pos (sub_pos.2 h4) e4)
  have k5 := mul_pos (f (t' - t)) (add_pos_of_nonneg_of_pos k3 k4)
  have k6 := mul_pos (f t) (add_pos_of_nonneg_of_pos k2 k5)
  refine sub_pos.1 ((add_pos_of_nonneg_of_pos k1 k6).trans_eq ?_)
  ring

/-- **The lack of power of both persons at some moment of a morning**, if `c` waypoints of the
morning are still to come (the present one counted), and if a day has `S` errands, and `e` more for
a person whose parcel has come.

* `P`: the parameters of the metric
* `next`: what each person can do from tomorrow on
* `c`: the waypoints of the morning that are still to come
* `S`: the number of errands of a day without a parcel
* `e`: how many errands more a parcel gives
* `m`: which robots wait on the ramp

The result is a number. -/
noncomputable def lackOn (P : MetricPar) (next : Who → ℝ) (c S e : ℝ) (m : Bool × Bool) : ℝ :=
  low2 P (c + (S + e * ((Who.ada.of m).toNat : ℝ)) * next .ada)
    (c + (S + e * ((Who.ben.of m).toNat : ℝ)) * next .ben)

namespace Street

variable {g : Street} {P : MetricPar} {next : Who → ℝ} {w : ℝ}

/-- The lack of both if only the robot `i` waits on the ramp: its owner has the parcel.

* `P`, `next`, `c`, `S`, `e`: as in `lackOn`
* `i`: the robot that waits on the ramp

The result is an equation. -/
theorem lackOn_turn (P : MetricPar) (next : Who → ℝ) (c S e : ℝ) (i : Bool) :
    lackOn P next c S e (turn i) =
      low2 P (c + (S + e) * next (owner i)) (c + S * next (owner !i)) := by
  refine (low2_owner P (fun o => c + (S + e * ((o.of (turn i)).toNat : ℝ)) * next o) i).trans ?_
  have e1 : ((decide True).toNat : ℝ) = 1 := by simp
  have e2 : ((decide ((!i) = i)).toNat : ℝ) = 0 := by cases i <;> simp
  simp only [of_turn]
  rw [e1, e2, mul_one, mul_zero, add_zero]

/-- **At every moment of a morning** both persons lack less if the parcel goes to the one who will
have less from tomorrow on.

* `P`: the parameters of the metric (implicit)
* `next`: what each person can do from tomorrow on (implicit)
* `hP`: the parameters of the metric fit the story
* `hξ`: the exponent for inequality between persons is at least the one for chances
* `c`, `hc`: the waypoints of the morning that are still to come
* `S`: the number of errands of a day without a parcel (implicit)
* `e`, `he`: how many errands more a parcel gives
* `hS`, `h2`: there are enough errands
* `i`, `h`: the robot of the person who will have less from tomorrow on
* `h1`: this person can still do something tomorrow

The result is a strict inequality. -/
theorem lack_poorer (hP : Fits P) (hξ : P.ζ ≤ P.ξ) {c S e : ℝ} (hc : 0 ≤ c) (hS : 0 < S)
    (he : 0 < e) (h2 : c ^ 2 < S * (S + e)) {i : Bool} (h1 : 1 ≤ next (owner i))
    (h : next (owner i) < next (owner !i)) :
    lackOn P next c S e (turn i) < lackOn P next c S e (turn !i) := by
  rw [lackOn_turn, lackOn_turn, Bool.not_not]
  have hB : 0 < next (owner i) := by linarith
  have hA : 0 < next (owner !i) := by linarith
  refine low2_spread hP hξ (by positivity) (by positivity) (by positivity) (by positivity)
    (by nlinarith) (by nlinarith) (inv_gain_lt hc hS he h1 h h2)

/-! ### A morning with more mornings to come -/

variable (g) in
/-- What the end of a morning leaves for the powerlessness: the lack during the day, and `w` for all
mornings that follow.

* `g`: the street; its numbers fit the story where this is needed
* `P`: the parameters of the metric
* `next`: what each person can do from tomorrow on
* `w`: the powerlessness of all later mornings

The result is a number. -/
noncomputable def edgeLow (P : MetricPar) (next : Who → ℝ) (w : ℝ) : Sit Lev LevSt → ℝ
  | ⟨.day, .noon m q⟩ :: s => low2 P (g.edgeOn next .ada (⟨.day, .noon m q⟩ :: s))
      (g.edgeOn next .ben (⟨.day, .noon m q⟩ :: s)) * stayExp P.ωr g.day + expFactor P.ωr g.day * w
  | _ => 1

variable (g) in
/-- **One morning with more mornings to come, for the whole metric**: each person can do `next` from
tomorrow on, and `w` is the powerlessness of all later mornings.

* `g`: the street; its numbers fit the story where this is needed
* `P`: the parameters of the metric
* `next`: what each person can do from tomorrow on
* `w`: the powerlessness of all later mornings

The result is the hierarchy of models of one morning. -/
noncomputable def playAll (P : MetricPar) (next : Who → ℝ) (w : ℝ) :
    OpenHier Who ℕ (Bool → Bool) Lev LevSt :=
  { g.playOn P next with edgeVL := g.edgeLow P next w }

/-- This play is a lawful hierarchy.

* `g`, `P`, `next`, `w`: as in `edgeLow`

The result says that the hierarchy is lawful. -/
theorem playAll_ok (P : MetricPar) (next : Who → ℝ) (w : ℝ) : (g.playAll P next w).Ok where
  hand := (g.play_ok true true P 0).hand
  way := (g.play_ok true true P 0).way
  act := (g.play_ok true true P 0).act
  menu := (g.play_ok true true P 0).menu

/-- Where nobody chooses, the powerlessness is the present lack for as long as the stay takes, and
then what follows.

* `g`: the street; its numbers fit the story where this is needed (implicit)
* `P`: the parameters of the metric (implicit)
* `next`: what each person can do from tomorrow on (implicit)
* `w`: the powerlessness of all later mornings (implicit)
* `i`, `x`, `x'`, `d`, `h`: a model, two of its states, and that the first one leads to the second
  one after the time `d` while nobody chooses
* `up`: the situations of the coarser models
* `p`, `hp`: what the robots do; it does not matter, as long as they choose by lotteries over their
  menus
* `a`, `b`, `ha`, `hb`, `h1`, `h2`: the counts of Ada and of Ben there, positive

The result is an equation. -/
theorem VL_step_on {i : Lev} {x x' : LevSt i} {d : ℝ} (h : g.Quiet true true i x x' d)
    (up : Sit Lev LevSt) {p : Sit Lev LevSt → (Bool → Bool) → ℝ}
    (hp : (g.play true true P 0).Laws p) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h1 : (g.playOn P next).V p .ada (⟨i, x⟩ :: up) = a)
    (h2 : (g.playOn P next).V p .ben (⟨i, x⟩ :: up) = b) :
    (g.playAll P next w).VL p (⟨i, x⟩ :: up) = low2 P a b * stayExp P.ωr (max 0 d) +
      expFactor P.ωr (max 0 d) * (g.playAll P next w).VL p (⟨i, x'⟩ :: up) := by
  have hN := g.playAll_ok P next w
  refine (OpenHier.VL_move hN p (h.moves (P := P) (v := 0) up).1 h.on).trans
      ((h.act up hp _).trans ?_)
  refine (h.mean (P := P) (v := 0) up fun e s' =>
    (2 : ℝ) ^ (-(P.η * (g.playAll P next w).P p (⟨i, x⟩ :: up))) * stayExp P.ωr e +
      expFactor P.ωr e * (g.playAll P next w).VL p s').trans ?_
  have h3 : ∀ o, 0 < (g.playAll P next w).V p o (⟨i, x⟩ :: up) := fun o => by
    cases o with
    | ada => exact lt_of_lt_of_eq ha h1.symm
    | ben => exact lt_of_lt_of_eq hb h2.symm
  have h4 : (2 : ℝ) ^ (-(P.η * (g.playAll P next w).P p (⟨i, x⟩ :: up))) = low2 P a b := by
    rw [OpenHier.P_eq]
    refine (two_rpow_neg_levelP P.ζ P.ξ P.η (fun _ => 1) _ h3 ?_).trans ?_
    · exact Finset.sum_pos (fun o _ => mul_pos one_pos (Real.rpow_pos_of_pos (h3 o) _))
        Finset.univ_nonempty
    · rw [lowWeight, lowAgg, sum_who, one_mul, one_mul]
      exact congrArg₂ (fun y z => (y ^ (-(P.ξ / P.ζ)) + z ^ (-(P.ξ / P.ζ))) ^ (P.η / P.ξ)) h1 h2
  rw [h4]

/-- The count of a person at the stop, with or without the minibus: one for the waypoint, and for
each place that the person can still reach what there is to do, times all that can be done from
tomorrow on.

* `g`: the street; its numbers fit the story where this is needed
* `next`: what each person can do from tomorrow on
* `o`: the person
* `m`: which robots waited on the ramp
* `b`: whether the minibus was still there

The result is a number. -/
noncomputable def stopCount (g : Street) (next : Who → ℝ) (o : Who) (m : Bool × Bool) (b : Bool) :
    ℝ := 1 + ∑ z ∈ reach o b, (1 + g.things o m z * next o)

/-- With the minibus still there the count at the stop has one for each of the three waypoints, and
all errands.

* `g`, `next`, `o`, `m`: as in `stopCount`

The result is an equation. -/
theorem stopCount_true (g : Street) (next : Who → ℝ) (o : Who) (m : Bool × Bool) :
    g.stopCount next o m true =
      3 + ((g.town + g.quarter : ℕ) + 2 * ((o.of m).toNat : ℝ)) * next o := by
  have h5 : reach o true = univ := by cases o <;> rfl
  rw [stopCount, h5, Fintype.sum_bool]
  simp only [things]
  push_cast
  ring_nf

/-- Without the minibus Ada can only go to her quarter.

* `g`: the street; its numbers fit the story where this is needed
* `next`: what each person can do from tomorrow on
* `m`: which robots waited on the ramp

The result is an equation. -/
theorem stopCount_missed (g : Street) (next : Who → ℝ) (m : Bool × Bool) :
    g.stopCount next .ada m false = 2 + ((g.quarter : ℝ) + (m.1.toNat : ℝ)) * next .ada := by
  rw [stopCount, reach, Finset.sum_singleton]
  simp only [things, Who.of]
  push_cast
  ring_nf

/-- Whether Ada misses the minibus makes no difference to Ben.

* `g`, `next`, `m`, `b`: as in `stopCount`

The result is an equation. -/
theorem stopCount_ben (g : Street) (next : Who → ℝ) (m : Bool × Bool) (b : Bool) :
    g.stopCount next .ben m b = g.stopCount next .ben m true := by
  cases b <;> rfl

/-- The lack from the stop on, added up over time: until the morning ends, over the day, and on the
later mornings.

* `g`: the street; its numbers fit the story where this is needed
* `P`: the parameters of the metric
* `next`: what each person can do from tomorrow on
* `w`: the powerlessness of all later mornings
* `m`: which robots waited on the ramp
* `t`: when Ada reached the stop
* `b`: whether the minibus was still there

The result is a number. -/
noncomputable def afterStop (g : Street) (P : MetricPar) (next : Who → ℝ) (w : ℝ) (m : Bool × Bool)
    (t : ℝ) (b : Bool) : ℝ :=
  low2 P (g.stopCount next .ada m b) (g.stopCount next .ben m b) * stayExp P.ωr (g.morning - t) +
    expFactor P.ωr (g.morning - t) *
      (low2 P (1 + g.things .ada m b * next .ada) (1 + g.things .ben m true * next .ben) *
        stayExp P.ωr g.day + expFactor P.ωr g.day * w)

/-- The count of a person at the stop is the number above.

* `g`: the street; its numbers fit the story where this is needed (implicit)
* `P`: the parameters of the metric (implicit)
* `next`: what each person can do from tomorrow on (implicit)
* `hP`: the parameters of the metric fit the story
* `p`, `hp`: what the robots do; it does not matter, as long as they choose by lotteries over their
  menus
* `o`: the person
* `m`, `t`, `b`, `jy`: which robots waited on the ramp, when Ada reached the stop, whether the
  minibus was still there, and the situation of the coarser model

The result is an equation. -/
theorem V_stop_on (hP : Fits P) {p : Sit Lev LevSt → (Bool → Bool) → ℝ}
    (hp : (g.play true true P 0).Laws p) (o : Who) (m : Bool × Bool) (t : ℝ) (b : Bool)
    (jy : Σ i, LevSt i) :
    (g.playOn P next).V p o [⟨.way, .stop m t b⟩, jy] = g.stopCount next o m b := by
  have hN := playOn_ok (g := g) P next
  have h1 : ∀ q, (g.playOn P next).V p o [⟨.day, .noon m q⟩] =
      1 + g.things o m (o.of q) * next o := fun q =>
    OpenHier.V_edge (N := g.playOn P next) p o (s := [⟨.day, .noon m q⟩]) rfl rfl
  have h2 : ∀ q jy, (g.playOn P next).V p o [⟨.way, .done m q⟩, jy] =
      1 + g.things o m (o.of q) * next o := fun q jy =>
    (OpenHier.V_hand hN p o (hand_done true true m q jy)).trans
      ((Meas.expect_map _ _ _).trans ((Meas.expect_pure _ _).trans (h1 q)))
  exact (V_step_on hP hp o ((quiet_stop true true m t b).moves [jy])).trans
    (congrArg (1 + ·) ((Finset.sum_map _ _ _).trans
      (Finset.sum_congr rfl fun z _ => (h2 _ jy).trans (by rw [of_aim]))))

/-- The count of a person right after the choice: one more than the mean of the counts at the stop.

* `g`, `P`, `next`, `hP`, `p`, `hp`, `o`, `m`: as in `V_stop_on`
* `x`: how far Ada is from the ramp

The result is an equation. -/
theorem V_placed_any (hP : Fits P) {p : Sit Lev LevSt → (Bool → Bool) → ℝ}
    (hp : (g.play true true P 0).Laws p) (o : Who) (x : ℝ) (m : Bool × Bool) :
    (g.playOn P next).V p o (placed true x m) =
      1 + (g.chance true x m * g.stopCount next o m true +
        (1 - g.chance true x m) * g.stopCount next o m false) := by
  refine (V_step_on hP hp o
    ((quiet_ramp true true m x).moves [⟨.way, .start⟩, ⟨.day, .dawn⟩])).trans ?_
  refine (congrArg (1 + ·) ((Finset.sum_singleton _ _).trans
    ((OpenHier.V_hand (playOn_ok P next) p o (hand_across true true m _ _ _)).trans
      ((Meas.expect_map _ _ _).trans ((Meas.expect_map _ _ _).trans
        (expect_busLaw _ _)))))).trans ?_
  rw [V_stop_on hP hp, V_stop_on hP hp]
  rfl

/-- **What the choice of the robots means for the whole time**, whichever they choose: the lack
until Ada is at the stop, and then what follows with and without the minibus, each with its chance.

* `g`, `hg`: the street; its numbers fit the story where this is needed
* `P`: the parameters of the metric (implicit)
* `next`: what each person can do from tomorrow on (implicit)
* `w`: the powerlessness of all later mornings (implicit)
* `hP`: the parameters of the metric fit the story
* `h0`: what a person can do from tomorrow on is not negative
* `p`, `hp`: what the robots do; it does not matter, as long as they choose by lotteries over their
  menus
* `x`: how far Ada is from the ramp (implicit)
* `m`: which robots wait on the ramp (implicit)
* `h1`, `h2`: Ada reaches the stop before the morning ends

The result is an equation. -/
theorem VL_placed_any (hg : g.Ok) (hP : Fits P) (h0 : ∀ o, 0 ≤ next o)
    {p : Sit Lev LevSt → (Bool → Bool) → ℝ} (hp : (g.play true true P 0).Laws p) {x : ℝ}
    {m : Bool × Bool} (h1 : 0 ≤ g.arrive m x) (h2 : g.arrive m x ≤ g.morning) :
    (g.playAll P next w).VL p (placed true x m) =
      low2 P (1 + (g.chance true x m * g.stopCount next .ada m true +
            (1 - g.chance true x m) * g.stopCount next .ada m false))
          (1 + (g.chance true x m * g.stopCount next .ben m true +
            (1 - g.chance true x m) * g.stopCount next .ben m false)) *
          stayExp P.ωr (g.arrive m x) +
        expFactor P.ωr (g.arrive m x) *
          (g.chance true x m * g.afterStop P next w m (g.arrive m x) true +
            (1 - g.chance true x m) * g.afterStop P next w m (g.arrive m x) false) := by
  have hN := g.playAll_ok P next w
  have hpos : ∀ o b, 0 < g.stopCount next o m b := fun o b =>
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun z _ =>
      add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (h0 o)))
  have hc := chance_mem hg true x m
  have hpos' : ∀ o, 0 < 1 + (g.chance true x m * g.stopCount next o m true +
      (1 - g.chance true x m) * g.stopCount next o m false) := fun o =>
    add_pos_of_pos_of_nonneg one_pos (add_nonneg (mul_nonneg hc.1 (hpos o true).le)
      (mul_nonneg (sub_nonneg.2 hc.2) (hpos o false).le))
  have h3 : ∀ jy t b, t ≤ g.morning → (g.playAll P next w).VL p [⟨.way, .stop m t b⟩, jy] =
      g.afterStop P next w m t b := fun jy t b ht => by
    refine (VL_step_on (quiet_stop true true m t b) [jy] hp (hpos .ada b) (hpos .ben b)
      (V_stop_on hP hp .ada m t b jy) (V_stop_on hP hp .ben m t b jy)).trans ?_
    rw [max_eq_right (sub_nonneg.2 ht), afterStop]
    refine congrArg (_ + expFactor P.ωr (g.morning - t) * ·) ?_
    exact (OpenHier.VL_hand hN p (hand_done true true m (b, true) jy)).trans
      ((Meas.expect_map _ _ _).trans ((Meas.expect_pure _ _).trans
        (OpenHier.VL_edge (N := g.playAll P next w) p (s := [⟨.day, .noon m (b, true)⟩]) rfl rfl)))
  refine (VL_step_on (quiet_ramp true true m x) [⟨.way, .start⟩, ⟨.day, .dawn⟩] hp
    (hpos' .ada) (hpos' .ben) (V_placed_any hP hp .ada x m) (V_placed_any hP hp .ben x m)).trans ?_
  rw [max_eq_right h1]
  refine congrArg (_ + expFactor P.ωr (g.arrive m x) * ·) ?_
  refine (OpenHier.VL_hand hN p (hand_across true true m _ _ _)).trans
    ((Meas.expect_map _ _ _).trans ((Meas.expect_map _ _ _).trans ((expect_busLaw _ _).trans ?_)))
  rw [h3 _ _ _ h2, h3 _ _ _ h2]
  rfl

/-- **What the choice of the robots means for the whole time**, if Ada is in time for certain: the
lack until she is at the stop, the lack until the morning ends, the lack over the day, and the later
mornings, each with the discount of the robots.

* `g`, `hg`: the street; its numbers fit the story where this is needed
* `P`: the parameters of the metric (implicit)
* `next`: what each person can do from tomorrow on (implicit)
* `w`: the powerlessness of all later mornings (implicit)
* `hP`: the parameters of the metric fit the story
* `h0`: this is not negative, or positive where it says so
* `p`, `hp`: what the robots do; it does not matter, as long as they choose by lotteries over their
  menus
* `x`: how far Ada is from the ramp, not negative (implicit)
* `m`, `hm`: which robots wait on the ramp; Ada is in time for certain
* `h1`, `h2`: Ada reaches the stop before the morning ends

The result is an equation. -/
theorem VL_placed_on (hg : g.Ok) (hP : Fits P) (h0 : ∀ o, 0 ≤ next o)
    {p : Sit Lev LevSt → (Bool → Bool) → ℝ} (hp : (g.play true true P 0).Laws p) {x : ℝ}
    {m : Bool × Bool} (hm : g.chance true x m = 1) (h1 : 0 ≤ g.arrive m x)
    (h2 : g.arrive m x ≤ g.morning) :
    (g.playAll P next w).VL p (placed true x m) =
      lackOn P next 4 (g.town + g.quarter : ℕ) 2 m * stayExp P.ωr (g.arrive m x) +
        expFactor P.ωr (g.arrive m x) *
          (lackOn P next 3 (g.town + g.quarter : ℕ) 2 m * stayExp P.ωr (g.morning - g.arrive m x) +
            expFactor P.ωr (g.morning - g.arrive m x) *
              (lackOn P next 1 g.town 1 m * stayExp P.ωr g.day + expFactor P.ωr g.day * w)) := by
  have e : ∀ y : ℝ, 1 + (3 + y) = 4 + y := fun y => by ring
  rw [VL_placed_any hg hP h0 hp h1 h2, hm, sub_self, zero_mul, zero_mul, zero_mul, add_zero,
    add_zero, add_zero, one_mul, one_mul, one_mul, afterStop, stopCount_true, stopCount_true, e, e]
  simp only [things, ite_true, Nat.cast_add, lackOn, one_mul]

/-! ### Whose turn it is -/

/-- With one robot on the ramp Ada needs as much time as with none.

* `g`, `hg`: the street; its numbers fit the story where this is needed
* `x`, `hx`: how far Ada is from the ramp, not negative
* `i`: the robot that waits on the ramp

The result is an equation. -/
theorem arrive_turn (hg : g.Ok) {x : ℝ} (hx : 0 ≤ x) (i : Bool) :
    g.arrive (turn i) x = g.arrive (false, false) x :=
  arrive_free hg (by cases i <;> simp [turn, pair]) hx

/-- Each person is the owner of one of the two robots.

* `i`, `o`: a robot and a person

The result is that it is the owner of this robot or of the other one. -/
theorem who_owner (i : Bool) (o : Who) : o = owner i ∨ o = owner !i := by
  cases i <;> cases o <;> simp [owner]

/-- If the lack is smaller at every moment of a morning, it is smaller in all.

* `P`: the parameters of the metric (implicit)
* `hP`: the parameters of the metric fit the story
* `a`, `a'`, `b`, `b'`, `c`, `c'`, `w`, `w'`, `h1`, `h2`, `h3`, `h4`: the lack until Ada is at the
  stop, until the morning ends and over the day, and the later mornings, for two cases; the first
  case is never worse, and better over the day
* `t`, `M`, `D`, `ht`, `hM`, `hD`: when Ada is at the stop, when the morning ends, and how long the
  day is

The result is a strict inequality. -/
theorem morning_lt (hP : Fits P) {a a' b b' c c' w w' t M D : ℝ} (ht : 0 ≤ t) (hM : t ≤ M)
    (hD : 0 < D) (h1 : a ≤ a') (h2 : b ≤ b') (h3 : c < c') (h4 : w ≤ w') :
    a * stayExp P.ωr t + expFactor P.ωr t * (b * stayExp P.ωr (M - t) +
        expFactor P.ωr (M - t) * (c * stayExp P.ωr D + expFactor P.ωr D * w)) <
      a' * stayExp P.ωr t + expFactor P.ωr t * (b' * stayExp P.ωr (M - t) +
        expFactor P.ωr (M - t) * (c' * stayExp P.ωr D + expFactor P.ωr D * w')) := by
  have e0 := stayExp_zero P.ωr
  have e1 : 0 ≤ stayExp P.ωr t := e0 ▸ stayExp_le hP.ω_pos ht
  have e2 : 0 ≤ stayExp P.ωr (M - t) := e0 ▸ stayExp_le hP.ω_pos (sub_nonneg.2 hM)
  have e3 : 0 < stayExp P.ωr D := e0 ▸ stayExp_lt hP.ω_pos hD
  have f : ∀ d, 0 < expFactor P.ωr d := fun d => Real.exp_pos _
  refine add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right h1 e1)
    (mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right h2 e2)
      (mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right h3 e3)
        (mul_le_mul_of_nonneg_left h4 (f D).le)) (f _))) (f _))

/-- **For the whole metric the parcel should go to the person who will have less from tomorrow on.**

* `g`, `hg`: the street; its numbers fit the story where this is needed
* `P`: the parameters of the metric (implicit)
* `next`: what each person can do from tomorrow on (implicit)
* `w`: the powerlessness of all later mornings (implicit)
* `hP`: the parameters of the metric fit the story
* `hξ`: the exponent for inequality between persons is at least the one for chances
* `hS`: a day has enough errands
* `htown`: there is something to do in town
* `hday`: the day takes some time
* `p`, `hp`: what the robots do; it does not matter, as long as they choose by lotteries over their
  menus
* `x`, `hx`: how far Ada is from the ramp, not negative
* `hfree`: with one robot on the ramp Ada is in time for certain
* `hin`: she is at the stop before the morning ends
* `i`, `h`: the robot of the person who will have less from tomorrow on
* `h1`: this person can still do something tomorrow

The result is a strict inequality. -/
theorem poorer_first_all (hg : g.Ok) (hP : Fits P) (hξ : P.ζ ≤ P.ξ) (hS : 4 ≤ g.town + g.quarter)
    (htown : 1 ≤ g.town) (hday : 0 < g.day) {p : Sit Lev LevSt → (Bool → Bool) → ℝ}
    (hp : (g.play true true P 0).Laws p) {x : ℝ} (hx : 0 ≤ x)
    (hfree : ∀ i, g.chance true x (turn i) = 1) (hin : g.arrive (false, false) x ≤ g.morning)
    {i : Bool} (h1 : 1 ≤ next (owner i)) (h : next (owner i) < next (owner !i)) :
    (g.playAll P next w).VL p (placed true x (turn i)) <
      (g.playAll P next w).VL p (placed true x (turn !i)) := by
  have hS' : (4 : ℝ) ≤ (g.town + g.quarter : ℕ) := by exact_mod_cast hS
  have ht' : (1 : ℝ) ≤ g.town := by exact_mod_cast htown
  have h0 : ∀ o, 0 ≤ next o := fun o => by
    rcases who_owner i o with rfl | rfl <;> linarith
  have e0 := (arrive_le hg hx).1
  have e : ∀ j, 0 ≤ g.arrive (turn j) x ∧ g.arrive (turn j) x ≤ g.morning := fun j => by
    rw [arrive_turn hg hx]
    exact ⟨e0, hin⟩
  rw [VL_placed_on hg hP h0 hp (hfree _) (e _).1 (e _).2, VL_placed_on hg hP h0 hp (hfree _) (e _).1
    (e _).2, arrive_turn hg hx, arrive_turn hg hx]
  exact morning_lt hP e0 hin hday
    (lack_poorer hP hξ (by norm_num) (by linarith) two_pos (by nlinarith) h1 h).le
    (lack_poorer hP hξ (by norm_num) (by linarith) two_pos (by nlinarith) h1 h).le
    (lack_poorer hP hξ zero_le_one (by linarith) one_pos (by nlinarith) h1 h) le_rfl

/-- One robot on the ramp is better than none, for the whole metric, no matter which one.

* `g`, `hg`: the street; its numbers fit the story where this is needed
* `P`: the parameters of the metric (implicit)
* `next`: what each person can do from tomorrow on (implicit)
* `w`: the powerlessness of all later mornings (implicit)
* `hP`: the parameters of the metric fit the story
* `hday`: the day takes some time
* `p`, `hp`: what the robots do; it does not matter, as long as they choose by lotteries over their
  menus
* `x`, `hx`: how far Ada is from the ramp, not negative
* `i`: the robot that waits on the ramp
* `hfree`, `hnone`: with this robot on the ramp, and with none, Ada is in time for certain
* `hin`: she is at the stop before the morning ends
* `h0`: each person can do something from tomorrow on

The result is a strict inequality. -/
theorem one_better (hg : g.Ok) (hP : Fits P) (hday : 0 < g.day)
    {p : Sit Lev LevSt → (Bool → Bool) → ℝ} (hp : (g.play true true P 0).Laws p) {x : ℝ}
    (hx : 0 ≤ x) (i : Bool) (hfree : g.chance true x (turn i) = 1)
    (hnone : g.chance true x (false, false) = 1) (hin : g.arrive (false, false) x ≤ g.morning)
    (h0 : ∀ o, 0 < next o) :
    (g.playAll P next w).VL p (placed true x (turn i)) <
      (g.playAll P next w).VL p (placed true x (false, false)) := by
  have e0 := (arrive_le hg hx).1
  have e := arrive_turn hg hx i
  rw [VL_placed_on hg hP (fun o => (h0 o).le) hp hfree (by rw [e]; exact e0) (by rw [e]; exact hin),
    VL_placed_on hg hP (fun o => (h0 o).le) hp hnone e0 hin, e]
  have key : ∀ (c S e : ℝ), 0 < c → 0 ≤ S → 0 < e →
      lackOn P next c S e (turn i) < lackOn P next c S e (false, false) := fun c S e hc hS he => by
    have h1 := h0 (owner i)
    have h2 := h0 (owner !i)
    have h3 : lackOn P next c S e (false, false) =
        low2 P (c + S * next (owner i)) (c + S * next (owner !i)) := by
      refine (low2_owner P (fun o => c + (S + e * ((o.of (false, false)).toNat : ℝ)) * next o)
        i).trans ?_
      have h4 : ∀ o : Who, ((o.of (false, false)).toNat : ℝ) = 0 := fun o => by cases o <;> rfl
      simp only [h4, mul_zero, add_zero]
    rw [lackOn_turn, h3]
    exact low2_lt hP (by positivity) (by positivity) (by nlinarith) le_rfl
      (Or.inl (by nlinarith))
  exact morning_lt hP e0 hin hday (key 4 _ 2 (by norm_num) (by positivity) two_pos).le
    (key 3 _ 2 (by norm_num) (by positivity) two_pos).le
    (key 1 _ 1 one_pos (by positivity) one_pos) le_rfl

/-- If both persons will be able to do equally much from tomorrow on, it does not matter which robot
waits on the ramp.

* `g`, `hg`: the street; its numbers fit the story where this is needed
* `P`: the parameters of the metric (implicit)
* `next`: what each person can do from tomorrow on (implicit)
* `w`: the powerlessness of all later mornings (implicit)
* `hP`: the parameters of the metric fit the story
* `p`, `hp`: what the robots do; it does not matter, as long as they choose by lotteries over their
  menus
* `x`, `hx`: how far Ada is from the ramp, not negative
* `hfree`: with one robot on the ramp Ada is in time for certain
* `hin`: she is at the stop before the morning ends
* `h0`: this is not negative
* `i`, `h`: a robot; its owner and the other person can do equally much from tomorrow on

The result is an equation. -/
theorem same_if_equal (hg : g.Ok) (hP : Fits P) {p : Sit Lev LevSt → (Bool → Bool) → ℝ}
    (hp : (g.play true true P 0).Laws p) {x : ℝ} (hx : 0 ≤ x)
    (hfree : ∀ i, g.chance true x (turn i) = 1) (hin : g.arrive (false, false) x ≤ g.morning)
    (h0 : ∀ o, 0 ≤ next o) {i : Bool} (h : next (owner i) = next (owner !i)) :
    (g.playAll P next w).VL p (placed true x (turn i)) =
      (g.playAll P next w).VL p (placed true x (turn !i)) := by
  have e0 := (arrive_le hg hx).1
  have e : ∀ j, 0 ≤ g.arrive (turn j) x ∧ g.arrive (turn j) x ≤ g.morning := fun j => by
    rw [arrive_turn hg hx]
    exact ⟨e0, hin⟩
  have k : ∀ c S e : ℝ, lackOn P next c S e (turn i) = lackOn P next c S e (turn !i) :=
    fun c S e => by rw [lackOn_turn, lackOn_turn, Bool.not_not, h]
  rw [VL_placed_on hg hP h0 hp (hfree _) (e _).1 (e _).2, VL_placed_on hg hP h0 hp (hfree _)
    (e _).1 (e _).2, arrive_turn hg hx, arrive_turn hg hx, k, k, k]

/-- **Ben's robot alone is better than both robots on the ramp**, for the whole metric, if Ada is
then late often enough.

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
* `hlate`, `hfar`: with both robots on the ramp Ada misses the minibus so often, and there is so
  much more to do in town than in the quarter, that it is worth it to let her pass

The result is a strict inequality. -/
theorem both_worse (hg : g.Ok) (hP : Fits P) (hξ : P.ζ ≤ P.ξ) (hday : 0 < g.day)
    {p : Sit Lev LevSt → (Bool → Bool) → ℝ} (hp : (g.play true true P 0).Laws p) {x : ℝ}
    (hx : 0 ≤ x) (hfree : g.chance true x (turn true) = 1)
    (hin : g.arrive (true, true) x ≤ g.morning) (h1 : ∀ o, 1 ≤ next o)
    (hnear : ((g.town + g.quarter : ℕ) : ℝ) * next .ada ≤
      ((g.town + g.quarter : ℕ) + 2) * next .ben)
    (hlate : 2 * (1 + g.chance true x (true, true)) ≤ (1 - g.chance true x (true, true)) * g.town)
    (hfar : 1 < (1 - g.chance true x (true, true)) * (g.town - g.quarter)) :
    (g.playAll P next w).VL p (placed true x (turn true)) <
      (g.playAll P next w).VL p (placed true x (true, true)) := by
  have h0 : ∀ o, 0 ≤ next o := fun o => zero_le_one.trans (h1 o)
  obtain ⟨e0, e1⟩ := arrive_le hg hx
  have hc := chance_mem hg true x (true, true)
  have e := arrive_turn hg hx true
  rw [VL_placed_on hg hP h0 hp hfree (by rw [e]; exact e0) (by rw [e]; exact e1.trans hin),
    VL_placed_any hg hP h0 hp (e0.trans e1) hin, e, lackOn_turn, lackOn_turn, lackOn_turn,
    afterStop, afterStop, stopCount_ben g next _ false, stopCount_true, stopCount_true,
    stopCount_missed]
  generalize g.chance true x (true, true) = q at hc hlate hfar
  obtain ⟨hq, hq1⟩ := hc
  have hA := h1 .ada
  have hB := h1 .ben
  simp only [things, owner, Who.of, Bool.not_true, Bool.toNat_true, Nat.cast_add, Nat.cast_one,
    ite_true, Bool.false_eq_true, ite_false, mul_one] at hnear ⊢
  generalize next .ada = a at hA hnear
  generalize next .ben = b at hB hnear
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
  refine late_lt hP e0 e1 hin hday ?_ ?_ ?_ ?_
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
    refine lt_of_lt_of_le (low2_lt hP (a := q * (1 + (T + 1) * a) + (1 - q) * (1 + (Q + 1) * a))
      ?_ (by positivity) ?_ le_rfl (Or.inl ?_))
      (low2_mix hP (by positivity) (by positivity) (by positivity) hq hq1)
    · nlinarith [mul_nonneg hq (mul_nonneg (by linarith : (0:ℝ) ≤ T + 1) ha.le),
        mul_nonneg hq2 (mul_nonneg (by linarith : (0:ℝ) ≤ Q + 1) ha.le)]
    · nlinarith [mul_lt_mul_of_pos_right hfar ha]
    · nlinarith [mul_lt_mul_of_pos_right hfar ha]

/-! ### Several mornings -/

variable (g) in
/-- **The powerlessness over the next `n` mornings**, from the choice on the morning `k` on, if on
every morning only the robot that the arrangement names waits on the ramp. Then comes the evening of
the last day, with the number `v`.

* `g`: the street; its numbers fit the story where this is needed
* `P`: the parameters of the metric
* `v`: the powerlessness that counts for the evening of the last day
* `x`: how far Ada is from the ramp on each morning
* `who`: which robot may wait on the ramp on each morning

The result is a number. -/
noncomputable def aheadLow (P : MetricPar) (v : ℝ) (x : ℕ → ℝ) (who : ℕ → Bool) : ℕ → ℕ → ℝ
  | 0, _ => v
  | n + 1, k => (g.playAll P (g.ahead P x who n (k + 1)) (aheadLow P v x who n (k + 1))).VL
      (keepTo (only (who k))) (placed true (x k) (turn (who k)))

/-- Keeping to an arrangement is a behaviour that chooses from the menus.

* `g`: the street; its numbers fit the story where this is needed (implicit)
* `P`: the parameters of the metric
* `i`: the robot that waits on the ramp

The result is that the robots choose by lotteries over their menus. -/
theorem only_laws (P : MetricPar) (i : Bool) : (g.play true true P 0).Laws (keepTo (only i)) :=
  keepTo_laws fun s hs => by
    cases s with
    | nil => exact absurd hs.2 (by simp [atEdge])
    | cons ix up =>
      exact Fintype.mem_piFinset.2 fun j =>
        only_menu true P 0 0 0 (fun _ => ⟨0, 0, fun _ => 0, 0, 0⟩) i (ix :: up) hs j

/-- Every person can always do at least one thing.

* `g`, `P`, `hP`, `o`: as in `V_stop_on`
* `x`: how far Ada is from the ramp on each morning (implicit)
* `hfree`: on every morning Ada is in time for certain with one robot on the ramp
* `who`: which robot may wait on the ramp on each morning
* `n`, `k`: the number of the mornings, and the number of the first one

The result is an inequality. -/
theorem one_le_ahead (hP : Fits P) {x : ℕ → ℝ} (hfree : ∀ k i, g.chance true (x k) (turn i) = 1)
    (who : ℕ → Bool) (n : ℕ) : ∀ k o, 1 ≤ g.ahead P x who n k o := by
  induction n with
  | zero => exact fun _ _ => le_rfl
  | succ n ih =>
    intro k o
    obtain ⟨i, rfl⟩ : ∃ i, o = owner i := by
      rcases who_owner true o with h | h <;> exact ⟨_, h⟩
    rw [ahead_step hP hfree]
    have h1 := ih (k + 1) (owner i)
    have h2 : (0 : ℝ) ≤ ((g.town + g.quarter : ℕ) : ℝ) + if i = who k then 2 else 0 := by
      split_ifs <;> positivity
    nlinarith [mul_nonneg h2 (zero_le_one.trans h1)]

/-- One morning of an arrangement in closed form.

* `g`, `hg`: the street; its numbers fit the story where this is needed
* `P`: the parameters of the metric (implicit)
* `hP`: the parameters of the metric fit the story
* `v`: the powerlessness that counts for the evening of the last day (implicit)
* `x`, `hx`: how far Ada is from the ramp on each morning, not negative where this is needed
* `hfree`: on every morning Ada is in time for certain with one robot on the ramp
* `hin`: she is always at the stop before the morning ends
* `who`: which robot may wait on the ramp on each morning
* `n`, `k`: the number of the later mornings, and the number of this morning

The result is an equation. -/
theorem aheadLow_step (hg : g.Ok) (hP : Fits P) {v : ℝ} {x : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k)
    (hfree : ∀ k i, g.chance true (x k) (turn i) = 1)
    (hin : ∀ k, g.arrive (false, false) (x k) ≤ g.morning) (who : ℕ → Bool) (n k : ℕ) :
    g.aheadLow P v x who (n + 1) k =
      lackOn P (g.ahead P x who n (k + 1)) 4 (g.town + g.quarter : ℕ) 2 (turn (who k)) *
          stayExp P.ωr (g.arrive (false, false) (x k)) +
        expFactor P.ωr (g.arrive (false, false) (x k)) *
          (lackOn P (g.ahead P x who n (k + 1)) 3 (g.town + g.quarter : ℕ) 2 (turn (who k)) *
              stayExp P.ωr (g.morning - g.arrive (false, false) (x k)) +
            expFactor P.ωr (g.morning - g.arrive (false, false) (x k)) *
              (lackOn P (g.ahead P x who n (k + 1)) 1 g.town 1 (turn (who k)) *
                stayExp P.ωr g.day + expFactor P.ωr g.day * g.aheadLow P v x who n (k + 1))) := by
  have e := arrive_turn hg (hx k) (who k)
  rw [aheadLow, VL_placed_on hg hP (fun o => zero_le_one.trans (one_le_ahead hP hfree who n _ o))
    (only_laws P _) (hfree _ _) (by rw [e]; exact (arrive_le hg (hx k)).1) (by rw [e]; exact hin k),
    e]

/-- With turns the lack is smaller at every moment of a morning than with a fixed arrangement, if at
least one more morning follows.

* `g`: the street; its numbers fit the story where this is needed (implicit)
* `P`: the parameters of the metric (implicit)
* `hP`: the parameters of the metric fit the story
* `hξ`: the exponent for inequality between persons is at least the one for chances
* `hS`: a day has enough errands
* `x`: how far Ada is from the ramp on each morning (implicit)
* `hfree`: on every morning Ada is in time for certain with one robot on the ramp
* `who`: which robot may wait on the ramp on each morning (implicit)
* `who'`, `j`, `hw'`: the other arrangement, which is fixed: always the robot `j`
* `hw`: with `who` the robots take turns
* `c`, `hc`, `hce`: the waypoints of the morning that are still to come
* `S`, `hS1`: the number of errands of a day without a parcel
* `e`, `he`, `he2`: how many errands more a parcel gives
* `n`, `k`: the number of the later mornings, and the number of this morning

The result is a strict inequality. -/
theorem lack_turns (hP : Fits P) (hξ : P.ζ ≤ P.ξ) (hS : 2 ≤ g.town + g.quarter) {x : ℕ → ℝ}
    (hfree : ∀ k i, g.chance true (x k) (turn i) = 1) {who who' : ℕ → Bool}
    (hw : ∀ k, who (k + 1) = !who k) {j : Bool} (hw' : ∀ k, who' k = j) {c S e : ℝ} (hc : 0 ≤ c)
    (hce : c ≤ 2 * e) (he : 0 < e) (he2 : e ≤ 2) (hS1 : 1 ≤ S) (n k : ℕ) :
    lackOn P (g.ahead P x who (n + 1) (k + 1)) c S e (turn (who k)) <
      lackOn P (g.ahead P x who' (n + 1) (k + 1)) c S e (turn (who' k)) := by
  have hS' : (2 : ℝ) ≤ (g.town + g.quarter : ℕ) := by exact_mod_cast hS
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := turns_between hS' n
  obtain ⟨e1, e2⟩ := ahead_turns hP hfree hw (n + 1) (k + 1)
  obtain ⟨e3, e4⟩ := ahead_fixed hP hfree hw' (n + 1) (k + 1)
  rw [hw k] at e1 e2
  rw [Bool.not_not] at e2
  rw [lackOn_turn, lackOn_turn, hw' k, e1, e2, e3, e4]
  have hT : 0 < S + e := by linarith
  refine low2_spread hP hξ (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
    (by nlinarith) (by nlinarith) (turn_step_any hc hce he he2 hS1 (by linarith) h2 h3 h5 h6)

/-- Turns against a fixed arrangement, for any number of mornings: never worse, and better for two
or more.

* `g`, `P`, `hP`, `hξ`, `hS`, `x`, `hfree`, `who`, `who'`, `hw`, `j`, `hw'`, `n`, `k`: as in
  `lack_turns`
* `hg`: the street; its numbers fit the story where this is needed
* `htown`: there is something to do in town
* `hday`: the day takes some time
* `v`: the powerlessness that counts for the evening of the last day (implicit)
* `hx`: how far Ada is from the ramp on each morning, not negative where this is needed
* `hin`: she is always at the stop before the morning ends

The result is an inequality, and a strict one for two or more mornings. -/
theorem aheadLow_le (hg : g.Ok) (hP : Fits P) (hξ : P.ζ ≤ P.ξ) (hS : 2 ≤ g.town + g.quarter)
    (htown : 1 ≤ g.town) (hday : 0 < g.day) {v : ℝ} {x : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k)
    (hfree : ∀ k i, g.chance true (x k) (turn i) = 1)
    (hin : ∀ k, g.arrive (false, false) (x k) ≤ g.morning) {who who' : ℕ → Bool}
    (hw : ∀ k, who (k + 1) = !who k) {j : Bool} (hw' : ∀ k, who' k = j) (n : ℕ) : ∀ k,
      g.aheadLow P v x who n k ≤ g.aheadLow P v x who' n k ∧
      (2 ≤ n → g.aheadLow P v x who n k < g.aheadLow P v x who' n k) := by
  have ht' : (1 : ℝ) ≤ g.town := by exact_mod_cast htown
  have hS' : (1 : ℝ) ≤ (g.town + g.quarter : ℕ) := by exact_mod_cast (by omega : 1 ≤ _)
  induction n with
  | zero => exact fun _ => ⟨le_rfl, fun h => absurd h (by norm_num)⟩
  | succ n ih =>
    intro k
    rw [aheadLow_step hg hP hx hfree hin, aheadLow_step hg hP hx hfree hin]
    cases n with
    | zero =>
      have h1 : ∀ (f : ℕ → Bool) (c S e : ℝ),
          lackOn P (g.ahead P x f 0 (k + 1)) c S e (turn (f k)) =
          low2 P (c + (S + e) * 1) (c + S * 1) := fun f c S e => lackOn_turn P _ c S e _
      rw [h1, h1, h1, h1, h1, h1]
      exact ⟨le_rfl, fun h => absurd h (by norm_num)⟩
    | succ n =>
      have h2 := morning_lt hP (arrive_le hg (hx k)).1 (hin k) hday
        (lack_turns hP hξ hS hfree hw hw' (c := 4) (by norm_num) (by norm_num) two_pos le_rfl hS' n
          k).le
        (lack_turns hP hξ hS hfree hw hw' (c := 3) (by norm_num) (by norm_num) two_pos le_rfl hS' n
          k).le
        (lack_turns hP hξ hS hfree hw hw' (c := 1) zero_le_one (by norm_num) one_pos one_le_two ht'
          n k) (ih (k + 1)).1
      exact ⟨h2.le, fun _ => h2⟩

/-- **Taking turns is better than any fixed arrangement, for the whole metric** and for two or more
mornings.

* `g`, `hg`: the street; its numbers fit the story where this is needed
* `P`: the parameters of the metric (implicit)
* `hP`: the parameters of the metric fit the story
* `hξ`: the exponent for inequality between persons is at least the one for chances
* `hS`: a day has enough errands
* `htown`: there is something to do in town
* `hday`: the day takes some time
* `v`: the powerlessness that counts for the evening of the last day (implicit)
* `x`, `hx`: how far Ada is from the ramp on each morning, not negative where this is needed
* `hfree`: on every morning Ada is in time for certain with one robot on the ramp
* `hin`: she is always at the stop before the morning ends
* `who`: which robot may wait on the ramp on each morning (implicit)
* `who'`, `j`, `hw'`: the other arrangement, which is fixed: always the robot `j`
* `hw`: with `who` the robots take turns
* `n`, `hn`, `k`: the number of mornings, and the number of the first one

The result is a strict inequality. -/
theorem turns_better_all (hg : g.Ok) (hP : Fits P) (hξ : P.ζ ≤ P.ξ) (hS : 2 ≤ g.town + g.quarter)
    (htown : 1 ≤ g.town) (hday : 0 < g.day) {v : ℝ} {x : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k)
    (hfree : ∀ k i, g.chance true (x k) (turn i) = 1)
    (hin : ∀ k, g.arrive (false, false) (x k) ≤ g.morning) {who who' : ℕ → Bool}
    (hw : ∀ k, who (k + 1) = !who k) {j : Bool} (hw' : ∀ k, who' k = j) {n : ℕ} (hn : 2 ≤ n)
    (k : ℕ) : g.aheadLow P v x who n k < g.aheadLow P v x who' n k :=
  (aheadLow_le hg hP hξ hS htown hday hx hfree hin hw hw' n k).2 hn

/-! ### Which arrangements suit the metric -/

variable (g) in
/-- **An arrangement suits the metric on the morning `k`**, with `n` more mornings to come: given
that it is kept from tomorrow on, the robot that it names for today is at least as good a choice as
the other one.

* `g`: the street; its numbers fit the story where this is needed
* `P`: the parameters of the metric
* `v`: the powerlessness that counts for the evening of the last day
* `x`: how far Ada is from the ramp on each morning
* `who`: which robot may wait on the ramp on each morning
* `n`, `k`: the number of the later mornings, and the number of this morning

The result is a proposition. -/
def Suits (P : MetricPar) (v : ℝ) (x : ℕ → ℝ) (who : ℕ → Bool) (n k : ℕ) : Prop :=
  (g.playAll P (g.ahead P x who n (k + 1)) (g.aheadLow P v x who n (k + 1))).VL
      (keepTo (only (who k))) (placed true (x k) (turn (who k))) ≤
    (g.playAll P (g.ahead P x who n (k + 1)) (g.aheadLow P v x who n (k + 1))).VL
      (keepTo (only (who k))) (placed true (x k) (turn !who k))

/-- The counts of both persons if the robots take turns on the next `n` mornings, whatever they do
afterwards.

* `g`, `P`, `hP`, `x`, `hfree`, `who`, `n`, `k`: as in `aheadLow_step`

The result is two equations. -/
theorem ahead_upto (hP : Fits P) {x : ℕ → ℝ} (hfree : ∀ k i, g.chance true (x k) (turn i) = 1)
    {who : ℕ → Bool} (n : ℕ) : ∀ k, (∀ j, j + 1 < n → who (k + j + 1) = !who (k + j)) →
      g.ahead P x who n k (owner (who k)) = (turnsTwo (g.town + g.quarter : ℕ) n).1 ∧
      g.ahead P x who n k (owner !who k) = (turnsTwo (g.town + g.quarter : ℕ) n).2 := by
  induction n with
  | zero => exact fun _ _ => ⟨rfl, rfl⟩
  | succ n ih =>
    intro k hw
    rw [ahead_step hP hfree, ahead_step hP hfree]
    cases n with
    | zero => cases h : who k <;> simp [turnsTwo, ahead]
    | succ n =>
      have h1 := ih (k + 1) fun j hj => by
        have h2 := hw (j + 1) (by omega)
        rwa [show k + (j + 1) + 1 = k + 1 + j + 1 by omega, show k + (j + 1) = k + 1 + j by omega]
          at h2
      have h3 : who (k + 1) = !who k := hw 0 (by omega)
      rw [h3, Bool.not_not] at h1
      rw [h1.1, h1.2]
      constructor
      · simp [turnsTwo]
      · cases who k <;> simp [turnsTwo]

/-- **An arrangement suits the metric on every morning but the last one if and only if the robots
take turns**, if only one robot alone comes into question. There are `n + 1` mornings,
    from the morning
`k` on.

* `g`, `hg`: the street; its numbers fit the story where this is needed
* `P`: the parameters of the metric (implicit)
* `hP`: the parameters of the metric fit the story
* `hξ`: the exponent for inequality between persons is at least the one for chances
* `hS`: a day has enough errands
* `htown`: there is something to do in town
* `hday`: the day takes some time
* `v`: the powerlessness that counts for the evening of the last day (implicit)
* `x`, `hx`: how far Ada is from the ramp on each morning, not negative where this is needed
* `hfree`: on every morning Ada is in time for certain with one robot on the ramp
* `hin`: she is always at the stop before the morning ends
* `who`: which robot may wait on the ramp on each morning
* `n`, `k`: the number of mornings but the last one, and the number of the first one

The result is an equivalence. -/
theorem suits_iff_turns (hg : g.Ok) (hP : Fits P) (hξ : P.ζ ≤ P.ξ) (hS : 4 ≤ g.town + g.quarter)
    (htown : 1 ≤ g.town) (hday : 0 < g.day) {v : ℝ} {x : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k)
    (hfree : ∀ k i, g.chance true (x k) (turn i) = 1)
    (hin : ∀ k, g.arrive (false, false) (x k) ≤ g.morning) (who : ℕ → Bool) (n : ℕ) : ∀ k,
      (∀ j, j < n → g.Suits P v x who (n - j) (k + j)) ↔
        ∀ j, j < n → who (k + j + 1) = !who (k + j) := by
  have hS' : (2 : ℝ) ≤ (g.town + g.quarter : ℕ) := by exact_mod_cast (by omega : 2 ≤ _)
  have one : ∀ n k, (∀ j, j < n → who (k + 1 + j + 1) = !who (k + 1 + j)) →
      (g.Suits P v x who (n + 1) k ↔ who (k + 1) = !who k) := fun n k h => by
    obtain ⟨e1, e2⟩ := ahead_upto hP hfree (n + 1) (k + 1) fun j hj => h j (by omega)
    have h1 := turns_order hS' n
    rw [← e1, ← e2] at h1
    have h2 := one_le_ahead hP hfree who (n + 1) (k + 1) (owner !who (k + 1))
    have h3 := poorer_first_all (w := g.aheadLow P v x who (n + 1) (k + 1)) hg hP hξ hS htown hday
      (only_laws P (who k)) (hx k) (hfree k) (hin k) h2 (by rw [Bool.not_not]; exact h1)
    rw [Bool.not_not] at h3
    constructor
    · intro h4
      by_contra h5
      have h6 : who (k + 1) = who k := by
        cases h7 : who (k + 1) <;> cases h8 : who k <;> simp_all
      rw [h6] at h3
      exact absurd h4 (not_le.2 h3)
    · intro h4
      rw [h4, Bool.not_not] at h3
      exact h3.le
  induction n with
  | zero => exact fun k => ⟨fun _ j hj => absurd hj (by omega), fun _ j hj => absurd hj (by omega)⟩
  | succ n ih =>
    intro k
    have h1 : ∀ j, n + 1 - (j + 1) = n - j := fun j => by omega
    have h2 : ∀ j, k + (j + 1) = k + 1 + j := fun j => by omega
    constructor
    · intro h j hj
      have h3 := (ih (k + 1)).1 fun j hj => by
        have h4 := h (j + 1) (by omega)
        rwa [h1, h2] at h4
      cases j with
      | zero => exact (one n k h3).1 (h 0 (by omega))
      | succ j =>
        rw [h2]
        exact h3 j (by omega)
    · intro h j hj
      have h3 : ∀ j, j < n → who (k + 1 + j + 1) = !who (k + 1 + j) := fun j hj => by
        have h4 := h (j + 1) (by omega)
        rwa [h2] at h4
      cases j with
      | zero => exact (one n k h3).2 (h 0 (by omega))
      | succ j =>
        rw [h1, h2]
        exact (ih (k + 1)).2 h3 j (by omega)

variable (g) in
/-- **An arrangement is best on the morning `k`**, with `n` more mornings to come: given that it is
kept from tomorrow on, no joint action of the two robots is better today than the one that the
arrangement names.

* `g`: the street; its numbers fit the story where this is needed
* `P`: the parameters of the metric
* `v`: the powerlessness that counts for the evening of the last day
* `x`: how far Ada is from the ramp on each morning, not negative where this is needed
* `who`: which robot may wait on the ramp on each morning
* `n`, `k`: the number of the later mornings, and the number of this morning

The result is a proposition. -/
def Best (P : MetricPar) (v : ℝ) (x : ℕ → ℝ) (who : ℕ → Bool) (n k : ℕ) : Prop :=
  ∀ m, (g.playAll P (g.ahead P x who n (k + 1)) (g.aheadLow P v x who n (k + 1))).VL
      (keepTo (only (who k))) (placed true (x k) (turn (who k))) ≤
    (g.playAll P (g.ahead P x who n (k + 1)) (g.aheadLow P v x who n (k + 1))).VL
      (keepTo (only (who k))) (placed true (x k) m)

/-- With turns, no person is far behind the other one.

* `g`, `P`, `x`, `who`, `n`, `k`: as in `Best`
* `hP`: the parameters of the metric fit the story
* `hS`: a day has enough errands
* `hfree`: on every morning Ada is in time for certain with one robot on the ramp
* `hw`: which robot may wait on the ramp on each morning; they take turns
* `o`, `o'`: two persons

The result is an inequality. -/
theorem ahead_near (hP : Fits P) (hS : 2 ≤ g.town + g.quarter) {x : ℕ → ℝ}
    (hfree : ∀ k i, g.chance true (x k) (turn i) = 1) {who : ℕ → Bool} {n k : ℕ}
    (hw : ∀ j, j + 1 < n → who (k + j + 1) = !who (k + j)) (o o' : Who) :
    ((g.town + g.quarter : ℕ) : ℝ) * g.ahead P x who n k o ≤
      ((g.town + g.quarter : ℕ) + 2) * g.ahead P x who n k o' := by
  have hS' : (2 : ℝ) ≤ (g.town + g.quarter : ℕ) := by exact_mod_cast hS
  obtain ⟨e1, e2⟩ := ahead_upto hP hfree n k hw
  have h1 : ((g.town + g.quarter : ℕ) : ℝ) * (turnsTwo (g.town + g.quarter : ℕ) n).1 <
      ((g.town + g.quarter : ℕ) + 2) * (turnsTwo (g.town + g.quarter : ℕ) n).2 := by
    have h := turns_order hS' n
    rw [turnsTwo] at h
    dsimp only at h
    linarith
  have h2 : (turnsTwo (g.town + g.quarter : ℕ) n).2 ≤ (turnsTwo (g.town + g.quarter : ℕ) n).1 := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact (turns_order hS' n).le
  rw [← e1, ← e2] at h1 h2
  have h3 := one_le_ahead hP hfree who n k (owner (who k))
  have h4 := one_le_ahead hP hfree who n k (owner !who k)
  rcases who_owner (who k) o with rfl | rfl <;> rcases who_owner (who k) o' with rfl | rfl
  · nlinarith
  · exact h1.le
  · nlinarith
  · nlinarith

/-- If the robots will take turns, from today on, the one whose turn it is is the best choice today,
and no joint action is better.

* `g`, `hg`: the street; its numbers fit the story where this is needed
* `P`: the parameters of the metric (implicit)
* `hP`: the parameters of the metric fit the story
* `hξ`: the exponent for inequality between persons is at least the one for chances
* `hS`: a day has enough errands
* `hday`: the day takes some time
* `v`: the powerlessness that counts for the evening of the last day (implicit)
* `x`, `hx`: how far Ada is from the ramp on each morning, not negative where this is needed
* `hfree`: on every morning Ada is in time for certain with one robot on the ramp
* `hin`: also with a blocked ramp she is always at the stop before the morning ends
* `hlate`, `hfar`: with both robots on the ramp Ada misses the minibus so often, and there is so
  much more to do in town than in the quarter, that it is worth it to let her pass
* `who`, `hw`: which robot may wait on the ramp on each morning; they take turns
* `n`, `k`: the number of the later mornings, and the number of this morning (implicit)

The result is that the arrangement is best today. -/
theorem best_of_turns (hg : g.Ok) (hP : Fits P) (hξ : P.ζ ≤ P.ξ) (hS : 4 ≤ g.town + g.quarter)
    (hday : 0 < g.day) {v : ℝ} {x : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k)
    (hfree : ∀ k i, g.chance true (x k) (turn i) = 1)
    (hin : ∀ k, g.arrive (true, true) (x k) ≤ g.morning)
    (hlate : ∀ k, 2 * (1 + g.chance true (x k) (true, true)) ≤
      (1 - g.chance true (x k) (true, true)) * g.town)
    (hfar : ∀ k, 1 < (1 - g.chance true (x k) (true, true)) * (g.town - g.quarter))
    {who : ℕ → Bool} {n k : ℕ} (hw : ∀ j, j < n → who (k + j + 1) = !who (k + j)) :
    g.Best P v x who n k := by
  have hin' : ∀ k, g.arrive (false, false) (x k) ≤ g.morning := fun k =>
    (arrive_le hg (hx k)).2.trans (hin k)
  have h1 := one_le_ahead hP hfree who n (k + 1)
  have hw' : ∀ j, j + 1 < n → who (k + 1 + j + 1) = !who (k + 1 + j) := fun j hj => by
    have h2 := hw (j + 1) (by omega)
    rwa [show k + (j + 1) + 1 = k + 1 + j + 1 by omega, show k + (j + 1) = k + 1 + j by omega] at h2
  have htown : 1 ≤ g.town := by
    rcases Nat.eq_zero_or_pos g.town with h | h
    · have h2 := hlate k
      have h3 := (chance_mem hg true (x k) (true, true)).1
      rw [h, Nat.cast_zero, mul_zero] at h2
      linarith
    · exact h
  have other : (g.playAll P (g.ahead P x who n (k + 1)) (g.aheadLow P v x who n (k + 1))).VL
      (keepTo (only (who k))) (placed true (x k) (turn (who k))) ≤
      (g.playAll P (g.ahead P x who n (k + 1)) (g.aheadLow P v x who n (k + 1))).VL
        (keepTo (only (who k))) (placed true (x k) (turn !who k)) := by
    cases n with
    | zero =>
      exact (same_if_equal hg hP (only_laws P _) (hx k) (hfree k) (hin' k)
        (fun o => zero_le_one.trans (h1 o)) rfl).le
    | succ n =>
      have h2 := (suits_iff_turns (v := v) hg hP hξ hS htown hday hx hfree hin' who
        (n + 1) k).2 hw 0
        (Nat.succ_pos n)
      exact h2
  have both : (g.playAll P (g.ahead P x who n (k + 1)) (g.aheadLow P v x who n (k + 1))).VL
      (keepTo (only (who k))) (placed true (x k) (turn true)) <
      (g.playAll P (g.ahead P x who n (k + 1)) (g.aheadLow P v x who n (k + 1))).VL
        (keepTo (only (who k))) (placed true (x k) (true, true)) :=
    both_worse hg hP hξ hday (only_laws P _) (hx k) (hfree k true) (hin k) h1
      (ahead_near hP (by omega) hfree hw' _ _) (hlate k) (hfar k)
  have hnone : g.chance true (x k) (false, false) = 1 := by
    rw [← chance_free hg true (hx k) (m := turn true) (by decide), hfree]
  intro m
  rcases m with ⟨_ | _, _ | _⟩
  · exact (one_better hg hP hday (only_laws P _) (hx k) _ (hfree k _) hnone (hin' k)
      fun o => zero_lt_one.trans_le (h1 o)).le
  · show _ ≤ (g.playAll P _ _).VL _ (placed true (x k) (turn true))
    cases h : who k
    · rw [h] at other
      exact other
    · exact le_rfl
  · show _ ≤ (g.playAll P _ _).VL _ (placed true (x k) (turn false))
    cases h : who k
    · exact le_rfl
    · rw [h] at other
      exact other
  · refine le_trans ?_ both.le
    cases h : who k
    · rw [h] at other
      exact other
    · exact le_rfl

/-- **An arrangement is best on every morning if and only if the robots take turns.** There are
`n + 1` mornings, from the morning `k` on, and on each of them the arrangement is compared with all
joint actions of the two robots.

* `g`, `hg`: the street; its numbers fit the story where this is needed
* `P`: the parameters of the metric (implicit)
* `hP`: the parameters of the metric fit the story
* `hξ`: the exponent for inequality between persons is at least the one for chances
* `hS`: a day has enough errands
* `hday`: the day takes some time
* `v`: the powerlessness that counts for the evening of the last day (implicit)
* `x`, `hx`: how far Ada is from the ramp on each morning, not negative where this is needed
* `hfree`: on every morning Ada is in time for certain with one robot on the ramp
* `hin`: also with a blocked ramp she is always at the stop before the morning ends
* `hlate`, `hfar`: with both robots on the ramp Ada misses the minibus so often, and there is so
  much more to do in town than in the quarter, that it is worth it to let her pass
* `who`: which robot may wait on the ramp on each morning
* `n`, `k`: the number of mornings but the last one, and the number of the first one

The result is an equivalence. -/
theorem best_iff_turns (hg : g.Ok) (hP : Fits P) (hξ : P.ζ ≤ P.ξ) (hS : 4 ≤ g.town + g.quarter)
    (hday : 0 < g.day) {v : ℝ} {x : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k)
    (hfree : ∀ k i, g.chance true (x k) (turn i) = 1)
    (hin : ∀ k, g.arrive (true, true) (x k) ≤ g.morning)
    (hlate : ∀ k, 2 * (1 + g.chance true (x k) (true, true)) ≤
      (1 - g.chance true (x k) (true, true)) * g.town)
    (hfar : ∀ k, 1 < (1 - g.chance true (x k) (true, true)) * (g.town - g.quarter))
    (who : ℕ → Bool) (n k : ℕ) :
    (∀ j, j ≤ n → g.Best P v x who (n - j) (k + j)) ↔
      ∀ j, j < n → who (k + j + 1) = !who (k + j) := by
  have hin' : ∀ k, g.arrive (false, false) (x k) ≤ g.morning := fun k =>
    (arrive_le hg (hx k)).2.trans (hin k)
  have htown : 1 ≤ g.town := by
    rcases Nat.eq_zero_or_pos g.town with h | h
    · have h2 := hlate k
      have h3 := (chance_mem hg true (x k) (true, true)).1
      rw [h, Nat.cast_zero, mul_zero] at h2
      linarith
    · exact h
  constructor
  · intro h
    exact (suits_iff_turns (v := v) hg hP hξ hS htown hday hx hfree hin' who n k).1 fun j hj =>
      h j hj.le _
  · intro h j hj
    refine best_of_turns hg hP hξ hS hday hx hfree hin hlate hfar fun i hi => ?_
    have h2 := h (j + i) (by omega)
    rwa [show k + (j + i) + 1 = k + j + i + 1 by omega, show k + (j + i) = k + j + i by omega] at h2

/-- **At the corner of the example** an arrangement is best on every morning if and only if the
robots take turns: for any number of mornings, and all parameters with `ξ ≥ ζ`.

* `P`: the parameters of the metric (implicit)
* `hP`: the parameters of the metric fit the story
* `hξ`: the exponent for inequality between persons is at least the one for chances
* `v`: the powerlessness that counts for the evening of the last day
* `who`: which robot may wait on the ramp on each morning
* `n`, `k`: the number of mornings but the last one, and the number of the first one

The result is an equivalence. -/
theorem corner_turns (hP : Fits P) (hξ : P.ζ ≤ P.ξ) (v : ℝ) (who : ℕ → Bool) (n k : ℕ) :
    (∀ j, j ≤ n → corner.Best P v (fun _ => 12) who (n - j) (k + j)) ↔
      ∀ j, j < n → who (k + j + 1) = !who (k + j) := by
  have h1 : corner.chance true 12 (true, true) = 1 / 2 := by
    rw [chance_sees, (twelve_corner _).2, ite_eq_left rfl]
  refine best_iff_turns corner_ok hP hξ (by decide) (by norm_num [corner]) (fun _ => by norm_num)
    (fun _ i => ?_) (fun _ => ?_) (fun _ => ?_) (fun _ => ?_) who n k
  · rw [chance_sees, (twelve_corner _).2, ite_eq_right (by cases i <;> simp [turn, pair])]
  · rw [(twelve_corner _).1, ite_eq_left rfl]
    norm_num [corner]
  · rw [h1]
    norm_num [corner]
  · rw [h1]
    norm_num [corner]

end Street

end Ramp

end SafeAgents

import Trial.Power.RampTurnsLevel
import Trial.Power.DecisionAhead

/-!
# The ramp with many mornings to come: the soft choice becomes careless

Which joint action is best at the ramp is settled in `Trial/Power/RampTurnsLevel.lean`. Here: how
likely the soft rule of the published note takes it, if people look ahead over many mornings. With
each further morning everybody can do at least `S = town + quarter` times as much, so the lack of
power of the present morning is small beside the lack of the last ones, which today's choice cannot
change.

* **`Street.VL_ahead`**: the number `V_L` after any joint action is the discounted number of the
  later mornings plus at most `low2 (next …) * (time of the day)`.
* `Street.share`: how much today can matter at most, as a share of what lies ahead;
  `Street.share_eq`: it changes by the factor `S^(−η/ζ) e^(ω_r D)` with each morning.
* **`Street.careless`**: the chance of each of the four joint actions is within a factor
  `exp (± (β/η) share)` of 1/4. **`Street.careless_in_the_end`**: if the share falls with each
  further morning, the chances tend to 1/4 with the number of mornings.
* **`Street.corner_careless`**: at the corner of the example, with six or more mornings to come,
  each joint action has a chance between 0.24 and 0.26, also the one that blocks the ramp. For one
  morning alone that chance is 0.066 (`together_corner`).
-/

namespace SafeAgents

open Hierarchy Constrained Finset OpenHier Filter Topology

namespace Ramp

/-- The lack of two persons who can do equally much, in closed form.

* `P`: the parameters of the metric (implicit)
* `hP`: the parameters of the metric fit the story
* `a`, `ha`: what each of the two can do, positive

The result is an equation. -/
theorem low2_same {P : MetricPar} (hP : Fits P) {a : ℝ} (ha : 0 < a) :
    low2 P a a = 2 ^ (P.η / P.ξ) * a ^ (-(P.η / P.ζ)) := by
  have h1 := Real.rpow_pos_of_pos ha (-(P.ξ / P.ζ))
  rw [low2, ← two_mul, Real.mul_rpow two_pos.le h1.le, ← Real.rpow_mul ha.le]
  congr 2
  have h2 := hP.ξ_pos.ne'
  have h3 := hP.ζ_pos.ne'
  field_simp

namespace Street

variable {g : Street} {P : MetricPar} {next : Who → ℝ} {w : ℝ}

/-- **Today and what lies ahead**: after any joint action the number `V_L` is at least the
discounted number of the later mornings, and exceeds it by at most the lack that would hold if
everybody could only do what can be done from tomorrow on.

* `g`, `hg`: the street; its numbers fit the story where this is needed
* `P`: the parameters of the metric (implicit)
* `next`, `h0`: what each person can do from tomorrow on, positive
* `w`: the powerlessness of all later mornings (implicit)
* `hP`: the parameters of the metric fit the story
* `htown`: there is something to do in town
* `hquarter`: there is something to do in the quarter
* `hday`: the length of the day is not negative
* `p`, `hp`: what the robots do; it does not matter, as long as they choose by lotteries over their
  menus
* `x`: how far Ada is from the ramp (implicit)
* `m`: which robots wait on the ramp (implicit)
* `h1`, `h2`: Ada reaches the stop before the morning ends

The result has two parts, a lower and an upper bound. -/
theorem VL_ahead (hg : g.Ok) (hP : Fits P) (htown : 1 ≤ g.town) (hquarter : 1 ≤ g.quarter)
    (hday : 0 ≤ g.day) (h0 : ∀ o, 0 < next o)
    {p : Sit Lev LevSt → (Bool → Bool) → ℝ} (hp : (g.play true true P 0).Laws p) {x : ℝ}
    {m : Bool × Bool} (h1 : 0 ≤ g.arrive m x) (h2 : g.arrive m x ≤ g.morning) :
    expFactor P.ωr (g.morning + g.day) * w ≤ (g.playAll P next w).VL p (placed true x m) ∧
      (g.playAll P next w).VL p (placed true x m) ≤ expFactor P.ωr (g.morning + g.day) * w +
        low2 P (next .ada) (next .ben) * stayExp P.ωr (g.morning + g.day) := by
  rw [VL_placed_any hg hP (fun o => (h0 o).le) hp h1 h2]
  have hc := chance_mem hg true x m
  generalize g.chance true x m = q at hc
  generalize g.arrive m x = t at h1 h2
  have hthings : ∀ o z, (1 : ℝ) ≤ g.things o m z := fun o z => by
    have : 1 ≤ g.things o m z := by
      unfold things
      cases z <;> simp <;> omega
    exact_mod_cast this
  have hday' : ∀ o z, next o ≤ 1 + g.things o m z * next o := fun o z => by
    nlinarith [mul_le_mul_of_nonneg_right (hthings o z) (h0 o).le]
  have hstop : ∀ o b, next o ≤ g.stopCount next o m b := fun o b => by
    have h3 : false ∈ reach o b := by cases o <;> cases b <;> decide
    have h4 := Finset.single_le_sum (f := fun z => 1 + g.things o m z * next o)
      (fun z _ => by nlinarith [mul_nonneg (zero_le_one.trans (hthings o z)) (h0 o).le]) h3
    have h5 := hday' o false
    unfold stopCount
    linarith
  have hmean : ∀ o, next o ≤ 1 + (q * g.stopCount next o m true +
      (1 - q) * g.stopCount next o m false) := fun o => by
    nlinarith [mul_le_mul_of_nonneg_left (hstop o true) hc.1,
      mul_le_mul_of_nonneg_left (hstop o false) (sub_nonneg.2 hc.2)]
  set Λ := low2 P (next .ada) (next .ben) with hΛ
  have hΛ0 : 0 < Λ := low2_pos P (h0 _) (h0 _)
  have lo : ∀ {a b : ℝ}, next .ada ≤ a → next .ben ≤ b → 0 ≤ low2 P a b ∧ low2 P a b ≤ Λ :=
    fun ha hb => ⟨(low2_pos P ((h0 _).trans_le ha) ((h0 _).trans_le hb)).le,
      low2_le hP (h0 _) (h0 _) ha hb⟩
  have e0 := stayExp_zero P.ωr
  have s1 : 0 ≤ stayExp P.ωr t := e0 ▸ stayExp_le hP.ω_pos h1
  have s2 : 0 ≤ stayExp P.ωr (g.morning - t) := e0 ▸ stayExp_le hP.ω_pos (sub_nonneg.2 h2)
  have s3 : 0 ≤ stayExp P.ωr g.day := e0 ▸ stayExp_le hP.ω_pos hday
  have f : ∀ d, 0 < expFactor P.ωr d := fun d => Real.exp_pos _
  have add : ∀ d d', stayExp P.ωr (d + d') = stayExp P.ωr d + expFactor P.ωr d * stayExp P.ωr d' :=
    fun d d' => by
      unfold stayExp
      rw [expFactor_add]
      ring
  have e1 : expFactor P.ωr (g.morning + g.day) =
      expFactor P.ωr t * (expFactor P.ωr (g.morning - t) * expFactor P.ωr g.day) := by
    rw [← expFactor_add, ← expFactor_add]
    congr 1
    ring
  have e2 : stayExp P.ωr (g.morning + g.day) = stayExp P.ωr t + expFactor P.ωr t *
      (stayExp P.ωr (g.morning - t) + expFactor P.ωr (g.morning - t) * stayExp P.ωr g.day) := by
    rw [← add, ← add]
    congr 1
    ring
  have stop : ∀ b, expFactor P.ωr (g.morning - t) * (expFactor P.ωr g.day * w) ≤
      g.afterStop P next w m t b ∧ g.afterStop P next w m t b ≤
        Λ * (stayExp P.ωr (g.morning - t) + expFactor P.ωr (g.morning - t) * stayExp P.ωr g.day) +
          expFactor P.ωr (g.morning - t) * (expFactor P.ωr g.day * w) := fun b => by
    obtain ⟨k1, k2⟩ := lo (hstop .ada b) (hstop .ben b)
    obtain ⟨k3, k4⟩ := lo (hday' .ada b) (hday' .ben true)
    unfold afterStop
    have k5 := mul_le_mul_of_nonneg_right k2 s2
    have k6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k4 s3) (f (g.morning - t)).le
    have k7 := mul_nonneg k1 s2
    have k8 := mul_nonneg (f (g.morning - t)).le (mul_nonneg k3 s3)
    constructor <;> nlinarith
  obtain ⟨k1, k2⟩ := lo (hmean .ada) (hmean .ben)
  obtain ⟨a1, a2⟩ := stop true
  obtain ⟨b1, b2⟩ := stop false
  have k3 := mul_le_mul_of_nonneg_right k2 s1
  have k4 := mul_nonneg k1 s1
  have c1 := add_le_add (mul_le_mul_of_nonneg_left a1 hc.1)
    (mul_le_mul_of_nonneg_left b1 (sub_nonneg.2 hc.2))
  have c2 := add_le_add (mul_le_mul_of_nonneg_left a2 hc.1)
    (mul_le_mul_of_nonneg_left b2 (sub_nonneg.2 hc.2))
  rw [← add_mul, add_sub_cancel, one_mul] at c1 c2
  have d1 := mul_le_mul_of_nonneg_left c1 (f t).le
  have d2 := mul_le_mul_of_nonneg_left c2 (f t).le
  rw [e1, e2]
  constructor
  · nlinarith
  · nlinarith

/-- What lies ahead is at least the value of the last evening, discounted.

* `g`, `hg`: the street; its numbers fit the story where this is needed
* `P`: the parameters of the metric (implicit)
* `hP`: the parameters of the metric fit the story
* `htown`: there is something to do in town
* `hquarter`: there is something to do in the quarter
* `hday`: the length of the day is not negative
* `v`: the powerlessness that counts for the evening of the last day, positive where this is needed
* `x`, `hx`: how far Ada is from the ramp on each morning, not negative where this is needed
* `hfree`: on every morning Ada is in time for certain with one robot on the ramp
* `hin`: she is always at the stop before the morning ends
* `who`: which robot may wait on the ramp on each morning
* `n`, `k`: the number of mornings, and the number of the first one

The result is an inequality. -/
theorem aheadLow_ge (hg : g.Ok) (hP : Fits P) (htown : 1 ≤ g.town) (hquarter : 1 ≤ g.quarter)
    (hday : 0 ≤ g.day) (v : ℝ) {x : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k)
    (hfree : ∀ k i, g.chance true (x k) (turn i) = 1)
    (hin : ∀ k, g.arrive (false, false) (x k) ≤ g.morning) (who : ℕ → Bool) (n : ℕ) : ∀ k,
      expFactor P.ωr (g.morning + g.day) ^ n * v ≤ g.aheadLow P v x who n k := by
  induction n with
  | zero => exact fun k => by rw [pow_zero, one_mul, aheadLow]
  | succ n ih =>
    intro k
    have e := arrive_turn hg (hx k) (who k)
    rw [aheadLow, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (k + 1)) (Real.exp_pos _).le).trans
      (VL_ahead hg hP htown hquarter hday
        (fun o => zero_lt_one.trans_le (one_le_ahead hP hfree who n _ o)) (only_laws P _)
        (by rw [e]; exact (arrive_le hg (hx k)).1) (by rw [e]; exact hin k)).1

/-- With each further morning everybody can do at least as many times more as there are errands.

* `g`: the street; its numbers fit the story where this is needed (implicit)
* `P`: the parameters of the metric (implicit)
* `hP`: the parameters of the metric fit the story
* `x`: how far Ada is from the ramp on each morning, not negative where this is needed (implicit)
* `hfree`: on every morning Ada is in time for certain with one robot on the ramp
* `who`: which robot may wait on the ramp on each morning
* `n`, `k`, `o`: the number of mornings, the number of the first one, and a person

The result is an inequality. -/
theorem pow_le_ahead (hP : Fits P) {x : ℕ → ℝ} (hfree : ∀ k i, g.chance true (x k) (turn i) = 1)
    (who : ℕ → Bool) (n : ℕ) : ∀ k o,
      ((g.town + g.quarter : ℕ) : ℝ) ^ n ≤ g.ahead P x who n k o := by
  induction n with
  | zero => exact fun k o => by rw [pow_zero]; exact one_le_ahead hP hfree who 0 k o
  | succ n ih =>
    intro k o
    obtain ⟨i, rfl⟩ : ∃ i, o = owner i := by
      rcases who_owner true o with h | h <;> exact ⟨_, h⟩
    rw [ahead_step hP hfree, pow_succ']
    have h1 := ih (k + 1) (owner i)
    have h2 := one_le_ahead hP hfree who n (k + 1) (owner i)
    have h3 : (0 : ℝ) ≤ ((g.town + g.quarter : ℕ) : ℝ) := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ if i = who k then 2 else 0 := by split_ifs <;> norm_num
    nlinarith [mul_le_mul_of_nonneg_left h1 h3, mul_nonneg h4 (zero_le_one.trans h2)]

variable (g) in
/-- **How much today can matter at most, as a share of what lies ahead**, with `n` more mornings to
come.

* `g`: the street; its numbers fit the story where this is needed
* `P`: the parameters of the metric
* `v`: the powerlessness that counts for the evening of the last day, positive where this is needed
* `n`: the number of the later mornings

The result is a number. -/
noncomputable def share (P : MetricPar) (v : ℝ) (n : ℕ) : ℝ :=
  low2 P (((g.town + g.quarter : ℕ) : ℝ) ^ n) (((g.town + g.quarter : ℕ) : ℝ) ^ n) *
    stayExp P.ωr (g.morning + g.day) / (expFactor P.ωr (g.morning + g.day) ^ (n + 1) * v)

variable (g) in
/-- **The soft choice of the robots** on the morning `k` with `n` more mornings to come: the chance
of a joint action under the soft rule of the published note, if they keep to an arrangement from
tomorrow on.

* `g`: the street; its numbers fit the story where this is needed
* `P`: the parameters of the metric
* `v`: the powerlessness that counts for the evening of the last day, positive where this is needed
* `x`: how far Ada is from the ramp on each morning, not negative where this is needed
* `who`: which robot may wait on the ramp on each morning
* `n`, `k`: the number of the later mornings, and the number of this morning
* `m`: a joint action

The result is a probability. -/
noncomputable def softChoice (P : MetricPar) (v : ℝ) (x : ℕ → ℝ) (who : ℕ → Bool) (n k : ℕ)
    (m : Bool × Bool) : ℝ :=
  softRule univ P.β (fun m => levelL P.η
    ((g.playAll P (g.ahead P x who n (k + 1)) (g.aheadLow P v x who n (k + 1))).VL
      (keepTo (only (who k))) (placed true (x k) m))) m

/-- **The more mornings follow, the more careless is the soft choice**: the chance of every joint
action is within a factor `exp (± (β/η) share)` of 1/4.

* `g`, `hg`: the street; its numbers fit the story where this is needed
* `P`: the parameters of the metric (implicit)
* `hP`: the parameters of the metric fit the story
* `hβ`: the robots do not prefer less power
* `htown`: there is something to do in town
* `hquarter`: there is something to do in the quarter
* `hday`: the length of the day is not negative
* `v`, `hv`: the powerlessness that counts for the evening of the last day, positive where this is
  needed
* `x`, `hx`: how far Ada is from the ramp on each morning, not negative where this is needed
* `hfree`: on every morning Ada is in time for certain with one robot on the ramp
* `hin`: also with a blocked ramp Ada is always at the stop before the morning ends
* `who`: which robot may wait on the ramp on each morning
* `n`, `k`: the number of the later mornings, and the number of this morning
* `m`: a joint action

The result has two parts, a lower and an upper bound. -/
theorem careless (hg : g.Ok) (hP : Fits P) (hβ : 0 ≤ P.β) (htown : 1 ≤ g.town)
    (hquarter : 1 ≤ g.quarter) (hday : 0 ≤ g.day) {v : ℝ} (hv : 0 < v) {x : ℕ → ℝ}
    (hx : ∀ k, 0 ≤ x k) (hfree : ∀ k i, g.chance true (x k) (turn i) = 1)
    (hin : ∀ k, g.arrive (true, true) (x k) ≤ g.morning) (who : ℕ → Bool) (n k : ℕ)
    (m : Bool × Bool) :
    Real.exp (-(P.β / P.η * g.share P v n)) / 4 ≤ g.softChoice P v x who n k m ∧
      g.softChoice P v x who n k m ≤ Real.exp (P.β / P.η * g.share P v n) / 4 := by
  have hin' : ∀ k, g.arrive (false, false) (x k) ≤ g.morning := fun k =>
    (arrive_le hg (hx k)).2.trans (hin k)
  have h0 : ∀ o, 0 < g.ahead P x who n (k + 1) o := fun o =>
    zero_lt_one.trans_le (one_le_ahead hP hfree who n _ o)
  have hΓ : 0 < expFactor P.ωr (g.morning + g.day) := Real.exp_pos _
  have hw := aheadLow_ge hg hP htown hquarter hday v hx hfree hin' who n (k + 1)
  have hW' : 0 < expFactor P.ωr (g.morning + g.day) ^ (n + 1) * v := mul_pos (pow_pos hΓ _) hv
  have hW : expFactor P.ωr (g.morning + g.day) ^ (n + 1) * v ≤
      expFactor P.ωr (g.morning + g.day) * g.aheadLow P v x who n (k + 1) := by
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left hw hΓ.le
  have harr : ∀ m, 0 ≤ g.arrive m (x k) ∧ g.arrive m (x k) ≤ g.morning := fun m => by
    obtain ⟨h1, h2⟩ := arrive_le hg (hx k)
    by_cases hm : m = (true, true)
    · rw [hm]
      exact ⟨h1.trans h2, hin k⟩
    · rw [arrive_free hg hm (hx k)]
      exact ⟨h1, hin' k⟩
  have hnear := softRule_near (t := (univ : Finset (Bool × Bool))) hβ hP.η_pos
    (V := fun m => (g.playAll P (g.ahead P x who n (k + 1)) (g.aheadLow P v x who n (k + 1))).VL
      (keepTo (only (who k))) (placed true (x k) m)) (hW'.trans_le hW)
    (s := low2 P (g.ahead P x who n (k + 1) .ada) (g.ahead P x who n (k + 1) .ben) *
      stayExp P.ωr (g.morning + g.day))
    (fun m _ => VL_ahead hg hP htown hquarter hday h0 (only_laws P _) (harr m).1 (harr m).2)
    (mem_univ m)
  have hcard : ((univ : Finset (Bool × Bool)).card : ℝ) = 4 := by
    have h : (univ : Finset (Bool × Bool)).card = 4 := by decide
    rw [h]
    norm_num
  have hmorning : 0 ≤ g.morning := (harr m).1.trans (harr m).2
  have hstay : 0 ≤ stayExp P.ωr (g.morning + g.day) :=
    stayExp_zero P.ωr ▸ stayExp_le hP.ω_pos (add_nonneg hmorning hday)
  have hS : (0 : ℝ) < (g.town + g.quarter : ℕ) := by exact_mod_cast (by omega : 0 < _)
  have hle : low2 P (g.ahead P x who n (k + 1) .ada) (g.ahead P x who n (k + 1) .ben) *
      stayExp P.ωr (g.morning + g.day) /
        (expFactor P.ωr (g.morning + g.day) * g.aheadLow P v x who n (k + 1)) ≤ g.share P v n := by
    refine div_le_div₀ (mul_nonneg (low2_pos P (pow_pos hS _) (pow_pos hS _)).le hstay)
      (mul_le_mul_of_nonneg_right ?_ hstay) hW' hW
    exact low2_le hP (pow_pos hS _) (pow_pos hS _) (pow_le_ahead hP hfree who n _ _)
      (pow_le_ahead hP hfree who n _ _)
  have hb : 0 ≤ P.β / P.η := div_nonneg hβ hP.η_pos.le
  rw [hcard] at hnear
  refine ⟨le_trans ?_ hnear.1, hnear.2.trans ?_⟩
  · exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_left hle hb))) (by norm_num)
  · exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hle hb))
      (by norm_num)

/-- The share in closed form: it is multiplied by the same factor with each further morning.

* `g`: the street (implicit)
* `P`: the parameters of the metric (implicit)
* `hP`: the parameters of the metric fit the story
* `hS`: a day has errands
* `v`: the powerlessness that counts for the evening of the last day
* `n`: the number of the later mornings

The result is an equation. -/
theorem share_eq (hP : Fits P) (hS : 0 < g.town + g.quarter) (v : ℝ) (n : ℕ) :
    g.share P v n = 2 ^ (P.η / P.ξ) * stayExp P.ωr (g.morning + g.day) /
      (expFactor P.ωr (g.morning + g.day) * v) *
        (((g.town + g.quarter : ℕ) : ℝ) ^ (-(P.η / P.ζ)) /
          expFactor P.ωr (g.morning + g.day)) ^ n := by
  have hS' : (0 : ℝ) < (g.town + g.quarter : ℕ) := by exact_mod_cast hS
  have h1 : (((g.town + g.quarter : ℕ) : ℝ) ^ n) ^ (-(P.η / P.ζ)) =
      (((g.town + g.quarter : ℕ) : ℝ) ^ (-(P.η / P.ζ))) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hS'.le, ← Real.rpow_mul hS'.le,
      mul_comm]
  rw [share, low2_same hP (pow_pos hS' _), h1, div_pow, pow_succ, div_mul_div_comm]
  congr 1 <;> ring

/-- **With the number of mornings to come the chance of every joint action tends to 1/4**, also of
the one that blocks the ramp. The condition says that the lack of power falls faster with each
further morning than the discount.

* `g`, `hg`: the street; its numbers fit the story where this is needed
* `P`: the parameters of the metric (implicit)
* `hP`: the parameters of the metric fit the story
* `hβ`: the robots do not prefer less power
* `htown`: there is something to do in town
* `hquarter`: there is something to do in the quarter
* `hday`: the length of the day is not negative
* `v`, `hv`: the powerlessness that counts for the evening of the last day, positive where this is
  needed
* `x`, `hx`: how far Ada is from the ramp on each morning, not negative where this is needed
* `hfree`: on every morning Ada is in time for certain with one robot on the ramp
* `hin`: also with a blocked ramp Ada is always at the stop before the morning ends
* `hgrow`: the lack of power falls faster with each further morning than the discount
* `who`: which robot may wait on the ramp on each morning
* `k`: the number of this morning
* `m`: a joint action

The result is a limit. -/
theorem careless_in_the_end (hg : g.Ok) (hP : Fits P) (hβ : 0 ≤ P.β) (htown : 1 ≤ g.town)
    (hquarter : 1 ≤ g.quarter) (hday : 0 ≤ g.day) {v : ℝ} (hv : 0 < v) {x : ℕ → ℝ}
    (hx : ∀ k, 0 ≤ x k) (hfree : ∀ k i, g.chance true (x k) (turn i) = 1)
    (hin : ∀ k, g.arrive (true, true) (x k) ≤ g.morning)
    (hgrow : ((g.town + g.quarter : ℕ) : ℝ) ^ (-(P.η / P.ζ)) <
      expFactor P.ωr (g.morning + g.day)) (who : ℕ → Bool) (k : ℕ) (m : Bool × Bool) :
    Tendsto (fun n => g.softChoice P v x who n k m) atTop (𝓝 (1 / 4)) := by
  have hΓ : 0 < expFactor P.ωr (g.morning + g.day) := Real.exp_pos _
  have h0 : Tendsto (fun n => P.β / P.η * g.share P v n) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (g.town + g.quarter)) (-(P.η / P.ζ))) hΓ.le)
      ((div_lt_one hΓ).2 hgrow)).const_mul (2 ^ (P.η / P.ξ) * stayExp P.ωr (g.morning + g.day) /
        (expFactor P.ωr (g.morning + g.day) * v))
    have h2 := h1.const_mul (P.β / P.η)
    rw [mul_zero, mul_zero] at h2
    exact h2.congr fun n => by rw [share_eq hP (by omega)]
  have h1 : Tendsto (fun n => Real.exp (-(P.β / P.η * g.share P v n)) / 4) atTop (𝓝 (1 / 4)) := by
    have h := ((Real.continuous_exp.tendsto _).comp h0.neg).div_const (4 : ℝ)
    simpa using h
  have h2 : Tendsto (fun n => Real.exp (P.β / P.η * g.share P v n) / 4) atTop (𝓝 (1 / 4)) := by
    have h := ((Real.continuous_exp.tendsto _).comp h0).div_const (4 : ℝ)
    simpa using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2
    (fun n => (careless hg hP hβ htown hquarter hday hv hx hfree hin who n k m).1)
    (fun n => (careless hg hP hβ htown hquarter hday hv hx hfree hin who n k m).2)

/-! ### The corner of the example -/

/-- At the corner of the example today can matter by at most 0.32 percent of what lies ahead, with
six or more mornings to come.

* `n`, `hn`: the number of the later mornings, at least six

The result has two parts, a lower and an upper bound. -/
theorem corner_share {n : ℕ} (hn : 6 ≤ n) : 0 ≤ corner.share wishes 7200 n ∧
    corner.share wishes 7200 n ≤ 32 / 10000 := by
  have hE : Real.exp (9 / 8) ≤ 3107 / 1000 := by
    have h1 : Real.exp (9 / 8) = Real.exp 1 * Real.exp (1 / 8) := by
      rw [← Real.exp_add]
      norm_num
    have h2 := Real.exp_one_lt_d9
    have h3 := Real.exp_bound_div_one_sub_of_interval (x := 1 / 8) (by norm_num) (by norm_num)
    rw [h1]
    calc Real.exp 1 * Real.exp (1 / 8) ≤ 2.7182818286 * (1 / (1 - 1 / 8)) :=
          mul_le_mul h2.le h3 (Real.exp_pos _).le (by norm_num)
      _ ≤ 3107 / 1000 := by norm_num
  have hE1 : 1 ≤ Real.exp (9 / 8) := Real.one_le_exp (by norm_num)
  have e1 : expFactor wishes.ωr (corner.morning + corner.day) = (Real.exp (9 / 8))⁻¹ := by
    rw [← Real.exp_neg, expFactor]
    congr 1
    norm_num [wishes, corner]
  have e2 : corner.share wishes 7200 n =
      8 * (Real.exp (9 / 8) - 1) * (Real.exp (9 / 8) / 13) ^ n := by
    rw [share_eq wishes_fits (by decide), stayExp, e1]
    have h1 : (2 : ℝ) ^ (wishes.η / wishes.ξ) = 2 := by
      rw [show wishes.η / wishes.ξ = 1 by norm_num [wishes], Real.rpow_one]
    have h2 : ((corner.town + corner.quarter : ℕ) : ℝ) ^ (-(wishes.η / wishes.ζ)) = (13 : ℝ)⁻¹ := by
      rw [show wishes.η / wishes.ζ = 1 by norm_num [wishes], Real.rpow_neg_one]
      norm_num [corner]
    have h3 : wishes.ωr = 1 / 28800 := rfl
    rw [h1, h2, h3]
    have h4 : Real.exp (9 / 8) ≠ 0 := (Real.exp_pos _).ne'
    congr 1
    · field_simp
      ring
    · congr 1
      field_simp
  rw [e2]
  generalize Real.exp (9 / 8) = E at hE hE1
  have h0 : 0 ≤ E / 13 := by linarith
  refine ⟨mul_nonneg (by linarith) (pow_nonneg h0 _), ?_⟩
  have h1 : (E / 13) ^ n ≤ (239 / 1000) ^ 6 :=
    (pow_le_pow_of_le_one h0 (by linarith) hn).trans
      (pow_le_pow_left₀ h0 (by linarith) 6)
  calc 8 * (E - 1) * (E / 13) ^ n ≤ 8 * (3107 / 1000 - 1) * (239 / 1000) ^ 6 :=
        mul_le_mul (by linarith) h1 (pow_nonneg h0 _) (by norm_num)
    _ ≤ 32 / 10000 := by norm_num

/-- **At the corner of the example, with six or more mornings to come, each of the four joint
actions has a chance between 0.24 and 0.26**, also the one that blocks the ramp.

* `n`, `hn`, `k`: the number of the later mornings, at least six, and the number of this morning
* `who`: which robot may wait on the ramp on each morning
* `m`: a joint action

The result has two parts, a lower and an upper bound. -/
theorem corner_careless {n : ℕ} (hn : 6 ≤ n) (who : ℕ → Bool) (k : ℕ) (m : Bool × Bool) :
    24 / 100 ≤ corner.softChoice wishes 7200 (fun _ => 12) who n k m ∧
      corner.softChoice wishes 7200 (fun _ => 12) who n k m ≤ 26 / 100 := by
  obtain ⟨h1, h2⟩ := careless (v := 7200) (x := fun _ => 12) corner_ok wishes_fits
    (by norm_num [wishes]) (by decide)
    (by decide) (by norm_num [corner]) (by norm_num) (fun _ => by norm_num)
    (fun _ i => by
      rw [chance_sees, (twelve_corner _).2, ite_eq_right (by cases i <;> simp [turn, pair])])
    (fun _ => by
      rw [(twelve_corner _).1, ite_eq_left rfl]
      norm_num [corner]) who n k m
  obtain ⟨h3, h4⟩ := corner_share hn
  have h5 : wishes.β / wishes.η = 10 := by norm_num [wishes]
  rw [h5] at h1 h2
  generalize corner.share wishes 7200 n = s at h1 h2 h3 h4
  constructor
  · refine le_trans ?_ h1
    have h6 := Real.add_one_le_exp (-(10 * s))
    linarith
  · refine h2.trans ?_
    have h6 := Real.exp_bound_div_one_sub_of_interval (x := 10 * s) (by linarith) (by linarith)
    have h7 : 1 / (1 - 10 * s) ≤ 1 / (1 - 32 / 1000) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h8 : (1 : ℝ) / (1 - 32 / 1000) ≤ 104 / 100 := by norm_num
    linarith

end Street

end Ramp

end SafeAgents

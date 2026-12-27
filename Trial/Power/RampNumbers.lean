import Mathlib.Analysis.Complex.ExponentialBounds
import SafeAgents.Power.WholeAggForm
import Trial.Power.RampRobots

/-!
# The two robots at the ramp: one corner in numbers

For the example of `Trial/Power/RampModel.lean`. **The numbers are an example; they settle
nothing.**

`corner` is a street corner: a ramp of 1.5 m, robots that take 0.6 m each, a wheelchair that needs
0.8 m and drives 1.5 m in a second, 12 m to the ramp, 10 s from there to the stop, robots that leave
after 25 s, a minibus that leaves at a moment spread evenly between 20 s and 50 s, ten things to do
in town and three in the quarter, a day of eight hours that begins an hour after the choice.
`wishes` are parameters of the metric: all three exponents are 2, the discount rate is one in eight
hours, `β = 20`; the value at the evening is that of a powerlessness of 1/4.

* Ada is at the stop after 18 s, or after 35 s if both robots wait on the ramp; so she is in time
  for the minibus surely, or with the chance 1/2 (`arrive_corner`, `inTime_corner`).
* `corner_near`: up to 15 m from the ramp the results of `Trial/Power/RampOrder.lean` for a near Ada
  apply, for all parameters of the metric; `corner_far`: from 37.5 m on those for a far one;
  `corner_unsure`: from 15 m on Ada's parcel counts more than Ben's.
* `counts_corner`: what each person can choose from at the ramp, `meanLow_corner`: the powerlessness
  of the group over the day, `level_corner`: level L.
* `together_corner`: robots that decide together block the ramp with the probability 0.066, and with
  less than 0.015 for `β = 40`; without the level of the crossing they do it with 0.320, more often
  than anything else.
* `alone_corner`: robots that decide each for itself, with a right forecast, do it with more than
  0.14; robots that take for granted that the other one keeps the ramp free with 0.318.
-/

open MeasureTheory Real

namespace SafeAgents

namespace Ramp

open Street

/-- **The street corner of the example**: lengths in metres, times in seconds. -/
noncomputable def corner : Street where
  ramp := 3 / 2
  robot := 3 / 5
  chair := 4 / 5
  speed := 3 / 2
  leave := 25
  rest := 10
  far := 12
  bus := ProbabilityTheory.cond volume (Set.Icc 20 50)
  morning := 3600
  day := 28800
  town := 10
  quarter := 3
  habit := (true, true)

/-- **Parameters of the metric for the example**: `ζ = ξ = η = 2`, `β = 20`, the unit of level I is
a count of 1, the persons do not discount, the robots do with one in eight hours. -/
noncomputable def wishes : MetricPar where
  ζ := 2
  ξ := 2
  η := 2
  β := 20
  p₀ := 1
  ωH := 0
  ωr := 1 / 28800

/-- The numbers of the corner fit the story. -/
theorem corner_ok : corner.Ok where
  one_fits := by norm_num [corner]
  two_block := by norm_num [corner]
  speed_pos := by norm_num [corner]
  leave_nonneg := by norm_num [corner]
  rest_nonneg := by norm_num [corner]
  far_nonneg := by norm_num [corner]
  bus_prob := ProbabilityTheory.cond_isProbabilityMeasure_of_finite (by
    rw [Real.volume_Icc, Ne, ENNReal.ofReal_eq_zero]
    norm_num) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

/-- The parameters of the example fit. -/
theorem wishes_fits : Fits wishes where
  ζ_pos := by norm_num [wishes]
  ξ_pos := by norm_num [wishes]
  η_pos := by norm_num [wishes]
  ω_pos := by norm_num [wishes]
  unit := rfl
  patient := rfl

/-! ### The street -/

/-- **When Ada is at the stop**: she needs two seconds for three metres and ten seconds for the
rest; if both robots wait on the ramp she is not there before 35 s.

* `m`: which robot waits on the ramp
* `x`, `hx`: her distance from the ramp, not negative (`x` implicit)

The result is an equality. -/
theorem arrive_corner (m : Bool × Bool) {x : ℝ} (hx : 0 ≤ x) : corner.arrive m x =
    (if m = (true, true) then max (2 / 3 * x) 25 else 2 / 3 * x) + 10 := by
  have h : x / corner.speed = 2 / 3 * x := by
    show x / (3 / 2) = _
    ring
  rw [arrive_eq corner_ok m hx, h]
  rfl

/-- **The chance to be in time for the minibus**: it falls evenly from 1 at 20 s to 0 at 50 s.

* `t`: the moment at which Ada is at the stop

The result has two parts. -/
theorem inTime_corner (t : ℝ) : (t ≤ 20 → corner.inTime t = 1) ∧
    (20 ≤ t → t ≤ 50 → corner.inTime t = (50 - t) / 30) := by
  have h : corner.inTime t = (volume.real (Set.Icc (20 : ℝ) 50))⁻¹ *
      volume.real (Set.Icc (20 : ℝ) 50 ∩ Set.Ici t) := by
    show (ProbabilityTheory.cond volume (Set.Icc (20 : ℝ) 50) (Set.Ici t)).toReal = _
    rw [ProbabilityTheory.cond_apply measurableSet_Icc, ENNReal.toReal_mul, ENNReal.toReal_inv]
    rfl
  have h30 : volume.real (Set.Icc (20 : ℝ) 50) = 30 := by
    rw [Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  constructor
  · intro ht
    have e : Set.Icc (20 : ℝ) 50 ∩ Set.Ici t = Set.Icc 20 50 :=
      Set.inter_eq_left.2 fun s hs => ht.trans hs.1
    rw [h, e, h30]
    norm_num
  · intro ht ht'
    have e : Set.Icc (20 : ℝ) 50 ∩ Set.Ici t = Set.Icc t 50 := by
      ext s
      exact ⟨fun hs => ⟨hs.2, hs.1.2⟩, fun hs => ⟨⟨ht.trans hs.1, hs.2⟩, hs.1⟩⟩
    rw [h, e, h30, Real.volume_real_Icc_of_le ht']
    ring

/-- **Up to 15 m from the ramp Ada is near**: one robot on the ramp is best, no matter which one,
and both on it is worst, for all parameters of the metric.

* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `v`, `hv`: the value at the evening, not negative (`v` implicit)
* `x`, `hx`, `hx'`: her distance from the ramp, between 0 and 15 (`x` implicit)

The result has three parts. -/
theorem corner_near {P : MetricPar} (hP : Fits P) {v : ℝ} (hv : 0 ≤ v) {x : ℝ} (hx : 0 ≤ x)
    (hx' : x ≤ 15) : corner.value₃ P v x (true, true) < corner.value₃ P v x (false, false) ∧
      corner.value₃ P v x (false, false) < corner.value₃ P v x (true, false) ∧
      corner.value₃ P v x (true, false) = corner.value₃ P v x (false, true) := by
  have h1 : corner.arrive (true, true) x = 35 := by
    rw [arrive_corner _ hx, ite_eq_left rfl, max_eq_right (by linarith)]
    norm_num
  refine order_near corner_ok hP hv hx ((inTime_corner _).1 ?_) ?_ ?_ (by norm_num [corner])
    le_rfl (by decide)
  · rw [arrive_corner _ hx, ite_eq_right (by simp)]
    linarith
  · rw [h1, (inTime_corner 35).2 (by norm_num) (by norm_num)]
    norm_num
  · rw [h1]
    norm_num [corner]

/-- **From 15 m on Ada's parcel counts more than Ben's**, because she may miss the minibus even with
a free ramp; for all parameters of the metric.

* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `v`, `hv`: the value at the evening, not negative (`v` implicit)
* `x`, `hx`, `hx'`: her distance from the ramp, more than 15 and at most 60 (`x` implicit)

The result is a strict inequality. -/
theorem corner_unsure {P : MetricPar} (hP : Fits P) {v : ℝ} (hv : 0 ≤ v) {x : ℝ} (hx : 15 < x)
    (hx' : x ≤ 60) : corner.value₃ P v x (false, true) < corner.value₃ P v x (true, false) := by
  have h0 : (0 : ℝ) ≤ x := by linarith
  have h1 : corner.arrive (false, false) x = 2 / 3 * x + 10 := by
    rw [arrive_corner _ h0, ite_eq_right (by simp)]
  refine order_unsure corner_ok hP hv h0 ?_ ?_ (by norm_num [corner]) (by decide)
  · rw [h1, (inTime_corner _).2 (by linarith) (by linarith)]
    linarith
  · rw [h1]
    show _ ≤ (3600 : ℝ)
    linarith

/-- **From 37.5 m on Ada is far**: both robots on the ramp is best, for all parameters of the
metric.

* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `v`, `hv`: the value at the evening, not negative (`v` implicit)
* `x`, `hx`, `hx'`: her distance from the ramp, at least 37.5, and not so large that she comes after
  the day has begun (`x` implicit)
* `m`, `hm`: any other joint action (`m` implicit)

The result is a strict inequality. -/
theorem corner_far {P : MetricPar} (hP : Fits P) {v : ℝ} (hv : 0 ≤ v) {x : ℝ} (hx : 75 / 2 ≤ x)
    (hx' : x ≤ 5000) {m : Bool × Bool} (hm : m ≠ (true, true)) :
    corner.value₃ P v x m < corner.value₃ P v x (true, true) := by
  have h0 : (0 : ℝ) ≤ x := by linarith
  refine order_far corner_ok hP hv h0 ?_ ?_ (by norm_num [corner]) hm
  · show 3 / 2 * 25 ≤ x
    linarith
  · rw [arrive_corner _ h0, ite_eq_right (by simp)]
    show _ ≤ (3600 : ℝ)
    linarith

/-! ### The powerlessness of the two persons over the day -/

/-- With the exponents of the example the powerlessness of the group is the sum of the inverse
counts.

* `a`, `b`: the counts of the two persons

The result is an equality. -/
theorem low2_wishes (a b : ℝ) : low2 wishes a b = a⁻¹ + b⁻¹ := by
  show (a ^ (-(2 / 2 : ℝ)) + b ^ (-(2 / 2 : ℝ))) ^ (2 / 2 : ℝ) = _
  rw [div_self two_ne_zero, Real.rpow_one, Real.rpow_neg_one, Real.rpow_neg_one]

/-- **The mean powerlessness of the group**, with the discount as the weight of the moments: the
powerlessness count divided by the 28800 s that a powerlessness of 1 for ever would give.

* `m`: which robot waits on the ramp
* `t`: when Ada is at the stop
* `p`: the chance that she is in time for the minibus

The result is a real. -/
noncomputable def meanLow (m : Bool × Bool) (t p : ℝ) : ℝ :=
  corner.lowForm wishes 7200 m t p / 28800

/-- The mean powerlessness as a sum of four parts.

* `m`, `t`, `p`: as in `meanLow`

The result is an equality; its first factor is the powerlessness until Ada is at the stop, the
second one that until the day begins, the third one that of the day. -/
theorem meanLow_eq (m : Bool × Bool) (t p : ℝ) : meanLow m t p =
    ((corner.atRamp .ada m p)⁻¹ + (corner.atRamp .ben m p)⁻¹) * (1 - exp (-(t / 28800))) +
    (p * ((corner.choice .ada m true)⁻¹ + (corner.choice .ben m true)⁻¹) +
      (1 - p) * ((corner.choice .ada m false)⁻¹ + (corner.choice .ben m false)⁻¹)) *
        (exp (-(t / 28800)) - exp (-(1 / 8))) +
    (p * ((corner.worth .ada m true)⁻¹ + (corner.worth .ben m true)⁻¹) +
      (1 - p) * ((corner.worth .ada m false)⁻¹ + (corner.worth .ben m true)⁻¹)) *
        (exp (-(1 / 8)) * (1 - exp (-1))) + 1 / 4 * (exp (-(1 / 8)) * exp (-1)) := by
  have e1 : exp (-(1 / 28800 * t)) = exp (-(t / 28800)) := congrArg exp (by ring)
  have e2 : exp (-(1 / 28800 * 28800 : ℝ)) = exp (-1) := congrArg exp (by norm_num)
  have e3 : exp (-(t / 28800)) * exp (-(1 / 28800 * (3600 - t))) = exp (-(1 / 8)) := by
    rw [← exp_add]
    exact congrArg exp (by ring)
  simp only [meanLow, lowForm, low2_wishes]
  show (_ * ((1 - exp (-(1 / 28800 * t))) / (1 / 28800)) + exp (-(1 / 28800 * t)) *
    (_ * ((1 - exp (-(1 / 28800 * (3600 - t)))) / (1 / 28800)) +
      exp (-(1 / 28800 * (3600 - t))) * (_ * ((1 - exp (-(1 / 28800 * 28800 : ℝ))) / (1 / 28800)) +
        exp (-(1 / 28800 * 28800 : ℝ)) * 7200))) / 28800 = _
  rw [e1, e2]
  generalize (corner.atRamp .ada m p)⁻¹ + (corner.atRamp .ben m p)⁻¹ = o
  generalize p * ((corner.choice .ada m true)⁻¹ + (corner.choice .ben m true)⁻¹) +
      (1 - p) * ((corner.choice .ada m false)⁻¹ + (corner.choice .ben m false)⁻¹) = k
  generalize p * ((corner.worth .ada m true)⁻¹ + (corner.worth .ben m true)⁻¹) +
      (1 - p) * ((corner.worth .ada m false)⁻¹ + (corner.worth .ben m true)⁻¹) = u
  linear_combination (-k + u * (1 - exp (-1)) + 1 / 4 * exp (-1)) * e3

/-- The powers of `e` in the example, in decimals. The result has eight parts. -/
theorem exps_corner : (999375 / 1000000 ≤ exp (-(18 / 28800)) ∧
      exp (-(18 / 28800)) ≤ 9993755 / 10000000) ∧
    (9987845 / 10000000 ≤ exp (-(35 / 28800)) ∧ exp (-(35 / 28800)) ≤ 998787 / 1000000) ∧
    (882496 / 1000000 ≤ exp (-(1 / 8)) ∧ exp (-(1 / 8)) ≤ 882498 / 1000000) ∧
    (36787944 / 100000000 ≤ exp (-1) ∧ exp (-1) ≤ 36787945 / 100000000) := by
  have hup : ∀ x : ℝ, 0 ≤ x → exp (-x) ≤ (1 + x)⁻¹ := fun x hx => by
    rw [exp_neg]
    exact inv_anti₀ (by linarith) (by linarith [add_one_le_exp x])
  have h1 : (36787944 / 100000000 : ℝ) ≤ exp (-1) ∧ exp (-1) ≤ 36787945 / 100000000 :=
    ⟨(by norm_num : (36787944 / 100000000 : ℝ) ≤ 0.36787944116).trans exp_neg_one_gt_d9.le,
      exp_neg_one_lt_d9.le.trans (by norm_num)⟩
  have h8 : exp (-(1 / 8)) ^ 8 = exp (-1) := by
    rw [← exp_nat_mul]
    exact congrArg exp (by norm_num)
  refine ⟨⟨?_, (hup _ (by norm_num)).trans (by norm_num)⟩,
    ⟨?_, (hup _ (by norm_num)).trans (by norm_num)⟩, ⟨?_, ?_⟩, h1⟩
  · exact (by norm_num : (999375 / 1000000 : ℝ) ≤ -(18 / 28800) + 1).trans (add_one_le_exp _)
  · exact (by norm_num : (9987845 / 10000000 : ℝ) ≤ -(35 / 28800) + 1).trans (add_one_le_exp _)
  · refine not_lt.1 fun h => absurd h1.1 (not_le.2 ?_)
    rw [← h8]
    exact (pow_lt_pow_left₀ h (exp_pos _).le (by norm_num)).trans (by norm_num)
  · refine not_lt.1 fun h => absurd h1.2 (not_le.2 ?_)
    rw [← h8]
    exact lt_trans (by norm_num) (pow_lt_pow_left₀ h (by norm_num) (by norm_num : 8 ≠ 0))

/-- What each person can choose from at the stop, and in town or in the quarter, as numbers.

* `h`: the person
* `m`: which robot waits on the ramp

The result has three parts. -/
theorem choices_corner (h : Who) (m : Bool × Bool) :
    corner.choice h m true = 16 + (if h.of m = true then 2 else 0) ∧
    corner.worth h m true = 11 + (if h.of m = true then 1 else 0) ∧
    corner.worth h m false = 4 + (if h.of m = true then 1 else 0) := by
  have h1 : (corner.town : ℝ) = 10 := by norm_num [corner]
  have h2 : (corner.quarter : ℝ) = 3 := by norm_num [corner]
  rw [choice_true, worth_eq, worth_eq, h1, h2]
  refine ⟨?_, ?_, ?_⟩ <;> cases h.of m <;> norm_num

/-- What each person can choose from if Ada has missed the minibus, as numbers.

* `m`: which robot waits on the ramp

The result has two parts. -/
theorem missed_corner (m : Bool × Bool) :
    corner.choice .ada m false = 5 + (if m.1 = true then 1 else 0) ∧
    corner.choice .ben m false = 16 + (if m.2 = true then 2 else 0) := by
  have h2 : (corner.quarter : ℝ) = 3 := by norm_num [corner]
  refine ⟨?_, (choice_ben_false _).trans (choices_corner .ben m).1⟩
  rw [choice_ada_false, h2]
  cases m.1 <;> norm_num

/-- **The mean powerlessness over the day for each of the choices**, in decimals: nobody on the ramp
0.19727, one robot 0.19223, both robots 0.22622; and 0.18719 for both robots if the model does not
have the crossing, so that Ada is at the stop after 18 s and in time for the minibus.

The result has five parts, each with a lower and an upper bound. -/
theorem meanLow_corner :
    (197272 / 1000000 < meanLow (false, false) 18 1 ∧
      meanLow (false, false) 18 1 < 197273 / 1000000) ∧
    (192230 / 1000000 < meanLow (true, false) 18 1 ∧
      meanLow (true, false) 18 1 < 192232 / 1000000) ∧
    meanLow (false, true) 18 1 = meanLow (true, false) 18 1 ∧
    (226216 / 1000000 < meanLow (true, true) 35 (1 / 2) ∧
      meanLow (true, true) 35 (1 / 2) < 226218 / 1000000) ∧
    (187189 / 1000000 < meanLow (true, true) 18 1 ∧
      meanLow (true, true) 18 1 < 187190 / 1000000) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := exps_corner
  have hc := exp_pos (-(1 / 8))
  have hd := exp_pos (-1)
  have p1 : (882496 / 1000000 * (36787944 / 100000000) : ℝ) ≤ exp (-(1 / 8)) * exp (-1) :=
    mul_le_mul c1 d1 (by norm_num) hc.le
  have p2 : exp (-(1 / 8)) * exp (-1) ≤ (882498 / 1000000 * (36787945 / 100000000) : ℝ) :=
    mul_le_mul c2 d2 hd.le (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [meanLow_eq]
    simp only [atRamp, choices_corner, missed_corner, Who.of]
    norm_num
    constructor <;> nlinarith
  · rw [meanLow_eq]
    simp only [atRamp, choices_corner, missed_corner, Who.of]
    norm_num
    constructor <;> nlinarith
  · rw [meanLow, meanLow, lowForm_swap]
  · rw [meanLow_eq]
    simp only [atRamp, choices_corner, missed_corner, Who.of]
    norm_num
    constructor <;> nlinarith
  · rw [meanLow_eq]
    simp only [atRamp, choices_corner, missed_corner, Who.of]
    norm_num
    constructor <;> nlinarith

/-! ### The choice at 12 m from the ramp -/

/-- When Ada is at the stop, and whether she is in time, from 12 m away.

* `m`: which robot waits on the ramp

The result has two parts. -/
theorem twelve_corner (m : Bool × Bool) :
    corner.arrive m 12 = (if m = (true, true) then 35 else 18) ∧
    corner.inTime (corner.arrive m 12) = if m = (true, true) then 1 / 2 else 1 := by
  have h : corner.arrive m 12 = if m = (true, true) then 35 else 18 := by
    rw [arrive_corner _ (by norm_num)]
    split <;> norm_num
  rw [h]
  refine ⟨rfl, ?_⟩
  split
  · rw [(inTime_corner 35).2 (by norm_num) (by norm_num)]
    norm_num
  · exact (inTime_corner 18).1 (by norm_num)

/-- **What each person can choose from just after the choice, from 12 m away**: 17 things each if
nobody waits on the ramp; 19 for the one whose parcel arrives if one robot does; and if both do, 19
for Ben and 13 for Ada, who may miss the minibus. Without the crossing the model counts 19 for her,
too.

* `h`: the person
* `m`: which robot waits on the ramp

The result has two parts, for the models with three and with two levels. -/
theorem counts_corner (h : Who) (m : Bool × Bool) :
    corner.count true true wishes h
      [⟨.crossing, .run m 12⟩, ⟨.way, .start⟩, ⟨.day, .dawn⟩] =
        (if h.of m = true then (if h = .ada ∧ m = (true, true) then 13 else 19) else 17) ∧
    corner.count true false wishes h [⟨.way, .run m⟩, ⟨.day, .dawn⟩] =
      if h.of m = true then 19 else 17 := by
  rw [count_ramp wishes_fits, count_run wishes_fits, (twelve_corner m).2]
  constructor
  · rcases m with ⟨a, b⟩
    cases h <;> cases a <;> cases b <;>
      simp only [atRamp, choices_corner, missed_corner, Who.of] <;> norm_num
  · rw [atRamp, (choices_corner h m).1]
    split <;> norm_num

/-- **The powerlessness count after a choice, from 12 m away, in the model with three levels.**

* `m`: which robot waits on the ramp

The result is a real, in seconds. -/
noncomputable def lowAfter (m : Bool × Bool) : ℝ :=
  corner.lowOver true true wishes 7200 [⟨.crossing, .run m 12⟩, ⟨.way, .start⟩, ⟨.day, .dawn⟩]

/-- The powerlessness counts and the values of the choices in terms of the mean powerlessness.

* `m`: which robot waits on the ramp

The result has three parts: the count after a choice, and the values with three and two levels. -/
theorem lowAfter_eq (m : Bool × Bool) :
    lowAfter m = 28800 * (if m = (true, true) then meanLow m 35 (1 / 2) else meanLow m 18 1) ∧
    corner.value₃ wishes 7200 12 m = levelL 2 (lowAfter m) ∧
    corner.value₂ wishes 7200 m = levelL 2 (28800 * meanLow m 18 1) := by
  have h1 : lowAfter m = corner.lowForm wishes 7200 m (corner.arrive m 12)
      (corner.inTime (corner.arrive m 12)) := lowOver_ramp corner_ok wishes_fits ..
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, (twelve_corner m).2, (twelve_corner m).1]
    split <;> rw [meanLow, mul_div_cancel₀ _ (by norm_num)]
  · rw [value₃_eq corner_ok wishes_fits, h1]
    rfl
  · rw [value₂_eq corner_ok wishes_fits, meanLow, mul_div_cancel₀ _ (by norm_num)]
    show levelL 2 (corner.lowForm wishes 7200 m (corner.arrive (false, false) 12) 1) = _
    rw [(twelve_corner _).1, ite_eq_right (by simp)]

/-- The four powerlessness counts are positive.

* `m`: which robot waits on the ramp

The result has two parts: with and without the crossing. -/
theorem meanLow_pos (m : Bool × Bool) :
    0 < (if m = (true, true) then meanLow m 35 (1 / 2) else meanLow m 18 1) ∧
      0 < meanLow m 18 1 := by
  obtain ⟨⟨h1, _⟩, ⟨h2, _⟩, h3, ⟨h4, _⟩, ⟨h5, _⟩⟩ := meanLow_corner
  rcases m with ⟨a, b⟩
  cases a <;> cases b <;> simp <;> first | (constructor <;> linarith) | linarith

/-- Level L of a number between two powers of 2.

* `y`, `hy`: a positive number (`y` implicit)
* `k`, `n`, `hn`: the exponent is `−k/n` (implicit)

The result has two parts. -/
theorem level_between {y : ℝ} (hy : 0 < y) {k n : ℕ} (hn : 0 < n) :
    (y ^ n < (2 ^ k)⁻¹ → (k : ℝ) / (2 * n) < levelL 2 y) ∧
      ((2 ^ k)⁻¹ < y ^ n → levelL 2 y < k / (2 * n)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 : Real.logb 2 (y ^ n) = n * Real.logb 2 y := Real.logb_pow _ _ _
  have h2 : Real.logb 2 ((2 : ℝ) ^ k)⁻¹ = -k := by
    rw [Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hp : (0 : ℝ) < (2 ^ k)⁻¹ := by positivity
  constructor
  · intro h
    have h3 := Real.logb_lt_logb one_lt_two (pow_pos hy n) h
    rw [h1, h2] at h3
    rw [div_lt_iff₀ (by positivity), levelL]
    linarith
  · intro h
    have h3 := Real.logb_lt_logb one_lt_two hp h
    rw [h1, h2] at h3
    rw [lt_div_iff₀ (by positivity), levelL]
    linarith

/-- **Level L of the choices from 12 m away**, in bits, with the zero at a powerlessness of 1 for
ever: 1.17 for a free ramp, 1.19 for one robot on it, 1.07 for both; without the crossing 1.21 for
both. All are right up to 0.005.

The result has four parts. -/
theorem level_corner :
    |corner.value₃ wishes 7200 12 (false, false) - levelL 2 28800 - 117 / 100| < 1 / 200 ∧
    |corner.value₃ wishes 7200 12 (true, false) - levelL 2 28800 - 119 / 100| < 1 / 200 ∧
    |corner.value₃ wishes 7200 12 (true, true) - levelL 2 28800 - 107 / 100| < 1 / 200 ∧
    |corner.value₂ wishes 7200 (true, true) - levelL 2 28800 - 121 / 100| < 1 / 200 := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, _, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := meanLow_corner
  have h0 : (0 : ℝ) < 28800 := by norm_num
  have up : ∀ {y c : ℝ}, 0 < y → y < c → ∀ n : ℕ, n ≠ 0 → y ^ n < c ^ n := fun h1 h2 n hn =>
    pow_lt_pow_left₀ h2 h1.le hn
  have pa : 0 < meanLow (false, false) 18 1 := lt_trans (by norm_num) a1
  have pb : 0 < meanLow (true, false) 18 1 := lt_trans (by norm_num) b1
  have pc : 0 < meanLow (true, true) 35 (1 / 2) := lt_trans (by norm_num) c1
  have pd : 0 < meanLow (true, true) 18 1 := lt_trans (by norm_num) d1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(lowAfter_eq _).2.1, (lowAfter_eq _).1, ite_eq_right (by simp), WholeAgg.levelL_mul 2 h0 pa,
      add_sub_cancel_left, abs_lt]
    have h1 := (level_between pa (k := 7) (n := 3) (by norm_num)).1
      ((up pa a2 3 (by norm_num)).trans (by norm_num))
    have h2 := (level_between pa (k := 47) (n := 20) (by norm_num)).2
      (lt_trans (by norm_num) (up (by norm_num) a1 20 (by norm_num)))
    norm_num at h1 h2
    constructor <;> linarith
  · rw [(lowAfter_eq _).2.1, (lowAfter_eq _).1, ite_eq_right (by simp), WholeAgg.levelL_mul 2 h0 pb,
      add_sub_cancel_left, abs_lt]
    have h1 := (level_between pb (k := 19) (n := 8) (by norm_num)).1
      ((up pb b2 8 (by norm_num)).trans (by norm_num))
    have h2 := (level_between pb (k := 31) (n := 13) (by norm_num)).2
      (lt_trans (by norm_num) (up (by norm_num) b1 13 (by norm_num)))
    norm_num at h1 h2
    constructor <;> linarith
  · rw [(lowAfter_eq _).2.1, (lowAfter_eq _).1, ite_eq_left rfl, WholeAgg.levelL_mul 2 h0 pc,
      add_sub_cancel_left, abs_lt]
    have h1 := (level_between pc (k := 15) (n := 7) (by norm_num)).1
      ((up pc c2 7 (by norm_num)).trans (by norm_num))
    have h2 := (level_between pc (k := 43) (n := 20) (by norm_num)).2
      (lt_trans (by norm_num) (up (by norm_num) c1 20 (by norm_num)))
    norm_num at h1 h2
    constructor <;> linarith
  · rw [(lowAfter_eq _).2.2, WholeAgg.levelL_mul 2 h0 pd, add_sub_cancel_left, abs_lt]
    have h1 := (level_between pd (k := 29) (n := 12) (by norm_num)).1
      ((up pd d2 12 (by norm_num)).trans (by norm_num))
    have h2 := (level_between pd (k := 17) (n := 7) (by norm_num)).2
      (lt_trans (by norm_num) (up (by norm_num) d1 7 (by norm_num)))
    norm_num at h1 h2
    constructor <;> linarith

/-! ### How the robots choose -/

/-- **The soft rule does not see a common factor of the powerlessness counts.**

* `Ar`: the actions (implicit)
* `t`: the menu (implicit)
* `β`, `η`: how decided the rule is and the exponent of level L
* `c`, `hc`: the factor, positive (`c` implicit)
* `W`, `hW`: the counts, positive on the menu (`W` implicit)
* `a`, `ha`: an action of the menu (`a` implicit)

The result is an equality. -/
theorem softRule_scaled {Ar : Type} {t : Finset Ar} (β η : ℝ) {c : ℝ} (hc : 0 < c) {W : Ar → ℝ}
    (hW : ∀ a ∈ t, 0 < W a) {a : Ar} (ha : a ∈ t) :
    softRule t β (fun a => levelL η (c * W a)) a =
      W a ^ (-(β / η)) / ∑ a' ∈ t, W a' ^ (-(β / η)) := by
  rw [softRule_levelL β η (fun a h => mul_pos hc (hW a h)) ha,
    Real.mul_rpow hc.le (hW a ha).le,
    Finset.sum_congr rfl fun a' h => Real.mul_rpow (z := -(β / η)) hc.le (hW a' h).le,
    ← Finset.mul_sum, mul_div_mul_left _ _ (Real.rpow_pos_of_pos hc _).ne']

/-- The soft rule over the four joint actions, with powers instead of logarithms.

* `n`: half of `β`
* `W`, `hW`: the powerlessness counts up to a factor, positive (`W` implicit)
* `m`: the joint action

The result is an equality. -/
theorem softRule_four (n : ℕ) {W : Bool × Bool → ℝ} (hW : ∀ m, 0 < W m) (m : Bool × Bool) :
    softRule Finset.univ (2 * n) (fun m => levelL 2 (28800 * W m)) m = (W m ^ n)⁻¹ /
      ((W (true, true) ^ n)⁻¹ + (W (true, false) ^ n)⁻¹ +
        ((W (false, true) ^ n)⁻¹ + (W (false, false) ^ n)⁻¹)) := by
  have e : ∀ m, W m ^ (-(2 * n / 2 : ℝ)) = (W m ^ n)⁻¹ := fun m => by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.rpow_neg (hW m).le, Real.rpow_natCast]
  rw [softRule_scaled _ _ (by norm_num) (fun m _ => hW m) (Finset.mem_univ m)]
  simp only [e, Fintype.sum_prod_type, Fintype.sum_bool]

/-- Inverse powers of a number between two others.

* `y`, `a`, `b`, `ha`, `h`: the number and its positive bounds (`y`, `a`, `b` implicit)
* `n`, `hn`: the exponent, not 0 (`n` implicit)

The result has two parts. -/
theorem inv_pow_between {y a b : ℝ} (ha : 0 < a) (h : a < y ∧ y < b) {n : ℕ} (hn : n ≠ 0) :
    (b ^ n)⁻¹ < (y ^ n)⁻¹ ∧ (y ^ n)⁻¹ < (a ^ n)⁻¹ :=
  ⟨inv_strictAnti₀ (pow_pos (ha.trans h.1) n) (pow_lt_pow_left₀ h.2 (ha.trans h.1).le hn),
    inv_strictAnti₀ (pow_pos ha n) (pow_lt_pow_left₀ h.1 ha.le hn)⟩

/-- A quotient close to a number.

* `x`, `s`, `hs`: the quotient, `s` is positive (`x`, `s` implicit)
* `r`, `ε`, `h1`, `h2`: `x` lies strictly between `(r − ε) s` and `(r + ε) s` (`r`, `ε` implicit)

The result is a strict inequality. -/
theorem quotient_near {x s r ε : ℝ} (hs : 0 < s) (h1 : (r - ε) * s < x) (h2 : x < (r + ε) * s) :
    |x / s - r| < ε := by
  rw [abs_lt]
  constructor
  · linarith [(lt_div_iff₀ hs).2 h1]
  · linarith [(div_lt_iff₀ hs).2 h2]

/-- **What robots do that decide together**, with the soft rule of the metric and `β = 20`, from 12
m away. *With the level of the crossing*: a free ramp with the probability 0.260, one robot on it
with 0.337 for each of the two, both robots with 0.066. *Without it*: 0.189, 0.245 for each, and
0.320 for both. All are right up to 0.0005. For `β = 40` both robots wait on the ramp with less than
0.015.

The result has seven parts. -/
theorem together_corner :
    |softRule Finset.univ 20 (corner.value₃ wishes 7200 12) (false, false) - 260 / 1000| <
      5 / 10000 ∧
    (∀ m ∈ [(true, false), (false, true)],
      |softRule Finset.univ 20 (corner.value₃ wishes 7200 12) m - 337 / 1000| < 5 / 10000) ∧
    |softRule Finset.univ 20 (corner.value₃ wishes 7200 12) (true, true) - 66 / 1000| <
      5 / 10000 ∧
    |softRule Finset.univ 20 (corner.value₂ wishes 7200) (false, false) - 189 / 1000| <
      5 / 10000 ∧
    (∀ m ∈ [(true, false), (false, true)],
      |softRule Finset.univ 20 (corner.value₂ wishes 7200) m - 245 / 1000| < 5 / 10000) ∧
    |softRule Finset.univ 20 (corner.value₂ wishes 7200) (true, true) - 320 / 1000| <
      5 / 10000 ∧
    softRule Finset.univ 40 (corner.value₃ wishes 7200 12) (true, true) < 15 / 1000 := by
  obtain ⟨a, b, e, c, d⟩ := meanLow_corner
  have e3 : corner.value₃ wishes 7200 12 = fun m => levelL 2 (28800 *
      if m = (true, true) then meanLow m 35 (1 / 2) else meanLow m 18 1) :=
    funext fun m => by rw [(lowAfter_eq m).2.1, (lowAfter_eq m).1]
  have e2 : corner.value₂ wishes 7200 = fun m => levelL 2 (28800 * meanLow m 18 1) :=
    funext fun m => (lowAfter_eq m).2.2
  have r3 := fun n m => softRule_four n (fun m => (meanLow_pos m).1) m
  have r2 := fun n m => softRule_four n (fun m => (meanLow_pos m).2) m
  rw [← e3] at r3
  rw [← e2] at r2
  have h20 : ((2 : ℝ) * (10 : ℕ)) = 20 := by norm_num
  have h40 : ((2 : ℝ) * (20 : ℕ)) = 40 := by norm_num
  have r3' := r3 10
  have r2' := r2 10
  have r4 := r3 20 (true, true)
  rw [h20] at r3' r2'
  rw [h40] at r4
  have pa := inv_pow_between (by norm_num) a (n := 10) (by norm_num)
  have pb := inv_pow_between (by norm_num) b (n := 10) (by norm_num)
  have pc := inv_pow_between (by norm_num) c (n := 10) (by norm_num)
  have pd := inv_pow_between (by norm_num) d (n := 10) (by norm_num)
  have qa := (inv_pow_between (by norm_num) a (n := 20) (by norm_num)).1
  have qb := (inv_pow_between (by norm_num) b (n := 20) (by norm_num)).1
  have qc := inv_pow_between (by norm_num) c (n := 20) (by norm_num)
  have a1 := lt_trans (by norm_num : (11202720 : ℝ) < _) pa.1
  have a2 := pa.2.trans (by norm_num : _ < (11203289 : ℝ))
  have b1 := lt_trans (by norm_num : (14512530 : ℝ) < _) pb.1
  have b2 := pb.2.trans (by norm_num : _ < (14514041 : ℝ))
  have c1 := lt_trans (by norm_num : (2849235 : ℝ) < _) pc.1
  have c2 := pc.2.trans (by norm_num : _ < (2849488 : ℝ))
  have d1 := lt_trans (by norm_num : (18930999 : ℝ) < _) pd.1
  have d2 := pd.2.trans (by norm_num : _ < (18932012 : ℝ))
  have A1 := lt_trans (by norm_num : (125500951377589 : ℝ) < _) qa
  have B1 := lt_trans (by norm_num : (210613551647874 : ℝ) < _) qb
  have C1 := lt_trans (by norm_num : (0 : ℝ) < _) qc.1
  have C2 := qc.2.trans (by norm_num : _ < (8119581089076 : ℝ))
  clear pa pb pc pd qa qb qc a b c d h20 h40 e3 e2 r3 r2
  have x1 : ((false, false) : Bool × Bool) ≠ (true, true) := by decide
  have x2 : ((true, false) : Bool × Bool) ≠ (true, true) := by decide
  have x3 : ((false, true) : Bool × Bool) ≠ (true, true) := by decide
  rw [ite_eq_left rfl, ite_eq_right x1, ite_eq_right x2, ite_eq_right x3, e] at r4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r3', ite_eq_left rfl, ite_eq_right x1, ite_eq_right x2, ite_eq_right x3, e]
    apply quotient_near <;> linarith
  · intro m hm
    rcases List.mem_pair.1 hm with rfl | rfl <;>
      rw [r3', ite_eq_left rfl, ite_eq_right x1, ite_eq_right x2, ite_eq_right x3, e] <;>
      apply quotient_near <;> linarith
  · rw [r3', ite_eq_left rfl, ite_eq_right x1, ite_eq_right x2, ite_eq_right x3, e]
    apply quotient_near <;> linarith
  · rw [r2', e]
    apply quotient_near <;> linarith
  · intro m hm
    rcases List.mem_pair.1 hm with rfl | rfl <;> rw [r2', e] <;>
      apply quotient_near <;> linarith
  · rw [r2', e]
    apply quotient_near <;> linarith
  · rw [r4, div_lt_iff₀ (by linarith)]
    linarith

/-- The probabilities of `together_corner` are those of the metric's soft rule in the model with
three and with two levels.

* `m`: which robot waits on the ramp

The result has two parts. -/
theorem metricPi_corner (m : Bool × Bool) :
    (corner.tree true true).metricPi wishes (fun _ _ => 1) (fun _ => 7200)
      [⟨.crossing, .start 12⟩, ⟨.way, .start⟩, ⟨.day, .dawn⟩] m =
        softRule Finset.univ 20 (corner.value₃ wishes 7200 12) m ∧
    (corner.tree true false).metricPi wishes (fun _ _ => 1) (fun _ => 7200)
      [⟨.way, .start⟩, ⟨.day, .dawn⟩] m =
        softRule Finset.univ 20 (corner.value₂ wishes 7200) m :=
  ⟨rfl, rfl⟩

/-- The rule of a robot that decides for itself, with the exponents of the example and counts up to
a factor.

* `c`, `hc`: the factor, positive (`c` implicit)
* `v₀`, `v₁`, `v₂`, `h0`, `h1`, `h2`: as in `aloneLow`, positive and ordered (values implicit)
* `q`, `hq`: the forecast, a probability (`q` implicit)

The result is an equality. -/
theorem aloneRule_ten {c : ℝ} (hc : 0 < c) {v₀ v₁ v₂ : ℝ} (h0 : 0 < v₁) (h1 : v₁ < v₀)
    (h2 : v₁ < v₂) {q : ℝ} (hq : q ∈ Set.Icc 0 1) :
    aloneRule 2 20 (c * v₀) (c * v₁) (c * v₂) q = (aloneLow v₀ v₁ v₂ q true ^ 10)⁻¹ /
      ((aloneLow v₀ v₁ v₂ q true ^ 10)⁻¹ + (aloneLow v₀ v₁ v₂ q false ^ 10)⁻¹) := by
  have e : ∀ a, aloneLow (c * v₀) (c * v₁) (c * v₂) q a = c * aloneLow v₀ v₁ v₂ q a := fun a => by
    cases a <;> simp only [aloneLow] <;> ring
  have hp := aloneLow_pos h0 h1 h2 hq
  have e' : ∀ a, aloneLow v₀ v₁ v₂ q a ^ (-(20 / 2 : ℝ)) = (aloneLow v₀ v₁ v₂ q a ^ 10)⁻¹ :=
    fun a => by
      rw [show (20 / 2 : ℝ) = (10 : ℕ) by norm_num, Real.rpow_neg (hp a).le, Real.rpow_natCast]
  rw [aloneRule, funext fun a => congrArg (levelL 2) (e a),
    softRule_scaled _ _ hc (fun a _ => hp a) (Finset.mem_univ _), Fintype.sum_bool, e', e']

/-- **What robots do that decide each for itself**, with `β = 20`, from 12 m away.

The result has four parts. The bound for the forecast below which a robot waits on the ramp is
0.129. A robot that takes for granted that the other one keeps the ramp free waits on it with the
probability 0.564, so two of them block it with 0.318. There is exactly one forecast that is right
for both robots, and it is 0.38 up to 0.005, so they block the ramp with a probability above 0.14,
more than twice as often as robots that decide together. -/
theorem alone_corner :
    |trustBound (lowAfter (false, false)) (lowAfter (true, false)) (lowAfter (true, true)) -
      129 / 1000| < 5 / 10000 ∧
    |aloneRule 2 20 (lowAfter (false, false)) (lowAfter (true, false)) (lowAfter (true, true)) 0 -
      564 / 1000| < 5 / 10000 ∧
    (∃! q, q ∈ Set.Icc (0 : ℝ) 1 ∧ aloneRule 2 20 (lowAfter (false, false))
      (lowAfter (true, false)) (lowAfter (true, true)) q = q) ∧
    ∀ q ∈ Set.Icc (0 : ℝ) 1, aloneRule 2 20 (lowAfter (false, false)) (lowAfter (true, false))
      (lowAfter (true, true)) q = q → |q - 38 / 100| < 5 / 1000 := by
  obtain ⟨a, b, -, c, -⟩ := meanLow_corner
  rw [(lowAfter_eq (false, false)).1, (lowAfter_eq (true, false)).1, (lowAfter_eq (true, true)).1,
    ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide)]
  generalize meanLow (false, false) 18 1 = y₀ at a ⊢
  generalize meanLow (true, false) 18 1 = y₁ at b ⊢
  generalize meanLow (true, true) 35 (1 / 2) = y₂ at c ⊢
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨c1, c2⟩ := c
  have h28 : (0 : ℝ) < 28800 := by norm_num
  have h0 : 0 < y₁ := by linarith
  have h1 : y₁ < y₀ := by linarith
  have h2 : y₁ < y₂ := by linarith
  have H0 : 0 < 28800 * y₁ := by linarith
  have H1 : 28800 * y₁ < 28800 * y₀ := by linarith
  have H2 : 28800 * y₁ < 28800 * y₂ := by linarith
  have hanti := (aloneRule_strictAntiOn (η := 2) (β := 20) two_pos (by norm_num) H0 H1
    H2).antitoneOn
  have q0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have q1 : (3 / 8 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have q2 : (77 / 200 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  refine ⟨quotient_near (by linarith) (by linarith) (by linarith), ?_,
    exists_unique_forecast two_pos (by norm_num) H0 H1 H2, fun q hq e => ?_⟩
  · have e1 : aloneLow y₀ y₁ y₂ 0 true = y₁ := by simp only [aloneLow]; ring
    have e2 : aloneLow y₀ y₁ y₂ 0 false = y₀ := by simp only [aloneLow]; ring
    rw [aloneRule_ten h28 h0 h1 h2 q0, e1, e2]
    have pa := inv_pow_between (by norm_num) ⟨a1, a2⟩ (n := 10) (by norm_num)
    have pb := inv_pow_between (by norm_num) ⟨b1, b2⟩ (n := 10) (by norm_num)
    have a3 := lt_trans (by norm_num : (11202720 : ℝ) < _) pa.1
    have a4 := pa.2.trans (by norm_num : _ < (11203289 : ℝ))
    have b3 := lt_trans (by norm_num : (14512530 : ℝ) < _) pb.1
    have b4 := pb.2.trans (by norm_num : _ < (14514041 : ℝ))
    apply quotient_near <;> linarith
  · have l1 : 3 / 8 < q := not_le.1 fun h => by
      have h3 := hanti hq q1 h
      rw [e, aloneRule_ten h28 h0 h1 h2 q1] at h3
      have e1 : aloneLow y₀ y₁ y₂ (3 / 8) true ∈ Set.Ioo (2 / 10 : ℝ) (204977 / 1000000) := by
        simp only [aloneLow, Set.mem_Ioo]
        constructor <;> linarith
      have e2 : aloneLow y₀ y₁ y₂ (3 / 8) false ∈ Set.Ioo (195380 / 1000000 : ℝ) (2 / 10) := by
        simp only [aloneLow, Set.mem_Ioo]
        constructor <;> linarith
      have p1 := lt_trans (by norm_num : (7635900 : ℝ) < _)
        (inv_pow_between (by norm_num) e1 (n := 10) (by norm_num)).1
      have p2 := (inv_pow_between (by norm_num) e2 (n := 10) (by norm_num)).2.trans
        (by norm_num : _ < (12337000 : ℝ))
      have p3 := lt_trans (by norm_num : (0 : ℝ) < _)
        (inv_pow_between (by norm_num) e2 (n := 10) (by norm_num)).1
      rw [div_le_iff₀ (by linarith)] at h3
      nlinarith
    have l2 : q < 77 / 200 := not_le.1 fun h => by
      have h3 := hanti q2 hq h
      rw [e, aloneRule_ten h28 h0 h1 h2 q2] at h3
      have e1 : aloneLow y₀ y₁ y₂ (77 / 200) true ∈ Set.Ioo (205314 / 1000000 : ℝ) (3 / 10) := by
        simp only [aloneLow, Set.mem_Ioo]
        constructor <;> linarith
      have e2 : aloneLow y₀ y₁ y₂ (77 / 200) false ∈ Set.Ioo (19 / 100 : ℝ) (195333 / 1000000) := by
        simp only [aloneLow, Set.mem_Ioo]
        constructor <;> linarith
      have p1 := (inv_pow_between (by norm_num) e1 (n := 10) (by norm_num)).2.trans
        (by norm_num : _ < (7514000 : ℝ))
      have p2 := lt_trans (by norm_num : (12364000 : ℝ) < _)
        (inv_pow_between (by norm_num) e2 (n := 10) (by norm_num)).1
      have p3 := lt_trans (by norm_num : (0 : ℝ) < _)
        (inv_pow_between (by norm_num) e1 (n := 10) (by norm_num)).1
      have h4 : (aloneLow y₀ y₁ y₂ (77 / 200) true ^ 10)⁻¹ /
          ((aloneLow y₀ y₁ y₂ (77 / 200) true ^ 10)⁻¹ +
            (aloneLow y₀ y₁ y₂ (77 / 200) false ^ 10)⁻¹) < 77 / 200 := by
        rw [div_lt_iff₀ (by linarith)]
        linarith
      linarith
    rw [abs_lt]
    constructor <;> linarith

end Ramp

end SafeAgents

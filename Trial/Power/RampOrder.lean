import Trial.Power.RampCount

/-!
# The two robots at the ramp: what one, two and three levels say

For the example of `Trial/Power/RampModel.lean`. All statements hold for **all** exponents
`ζ, ξ, η > 0`, all discount rates of the robots and all values at the evening: the example does not
hang on the normative parameters.

* **Without the crossing** (`order_one`, `order_two`): the more robots wait on the ramp, the better,
  because each of them brings a parcel today. Both on the ramp is the best of the four joint
  actions.
* **With the crossing** (`order_near`): if Ada is so near that she would be in time for the minibus
  with a free ramp, and in time with a chance of at most one half if she has to wait, then both on
  the ramp is the *worst* of the four. Best is one robot on the ramp, no matter which. It is assumed
  that there are at least ten things to do in town, and at least four more than in the quarter.
* **One robot on the ramp is better than none** (`order_some`), wherever Ada is.
* **If Ada is far away** (`order_far`), the robots are gone when she comes, and both on the ramp is
  the best again. So the same action is judged by the metres and seconds of the finest level.
* **If Ada may miss the minibus even with a free ramp** (`order_unsure`), it does matter which robot
  waits on the ramp: her parcel counts more than Ben's, because she is the one who has less.
* **Where the levels agree** (`value₃_eq_value₂`): unless both robots wait on the ramp, the model
  without the crossing gives the same value as the one with it.
* **The robots' rule** (`softRule_lt`): the soft rule of the metric puts the four actions into the
  same order, for every `β > 0`.

The proof compares the powerlessness phase by phase (`phases_lt`). In each phase Ada and Ben are
worse off with a blocked ramp than with a free ramp and no parcel, by an inequality between the
arithmetic and the geometric mean (`low2_lt_of_mul`, `low2_lt_mix`).
-/

namespace SafeAgents

namespace Ramp

variable {P : MetricPar}

/-! ### Inequalities for all exponents -/

/-- The powerlessness of a moment does not depend on who has which count.

* `P`: the parameters of the metric
* `a`, `b`: the counts

The result is an equality. -/
theorem low2_comm (P : MetricPar) (a b : ℝ) : low2 P a b = low2 P b a := by
  rw [low2, low2, add_comm]

/-- The powerlessness of a moment is positive.

* `P`: the parameters of the metric
* `a`, `b`, `ha`, `hb`: the counts, positive (`a`, `b` implicit)

The result is a strict inequality. -/
theorem low2_pos (P : MetricPar) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < low2 P a b :=
  Real.rpow_pos_of_pos (add_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _)) _

/-- Larger counts mean less powerlessness.

* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `a`, `b`, `a'`, `b'`: the counts (implicit)
* `ha`, `hb`: the smaller ones are positive
* `h1`, `h2`: `a'`, `b'` are at least as large

The result is an inequality. -/
theorem low2_le (hP : Fits P) {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : a ≤ a')
    (h2 : b ≤ b') : low2 P a' b' ≤ low2 P a b := by
  have hr : -(P.ξ / P.ζ) ≤ 0 := neg_nonpos.2 (div_pos hP.ξ_pos hP.ζ_pos).le
  exact Real.rpow_le_rpow
    (add_nonneg (Real.rpow_nonneg (ha.le.trans h1) _) (Real.rpow_nonneg (hb.le.trans h2) _))
    (add_le_add (Real.rpow_le_rpow_of_nonpos ha h1 hr) (Real.rpow_le_rpow_of_nonpos hb h2 hr))
    (div_pos hP.η_pos hP.ξ_pos).le

/-- A larger count of one person, and no smaller one of the other, means strictly less
powerlessness.

* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `a`, `b`, `a'`, `b'`: the counts (implicit)
* `ha`, `hb`: the smaller ones are positive
* `h1`, `h2`: `a'`, `b'` are at least as large
* `h`: one of them is larger

The result is a strict inequality. -/
theorem low2_lt (hP : Fits P) {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : a ≤ a')
    (h2 : b ≤ b') (h : a < a' ∨ b < b') : low2 P a' b' < low2 P a b := by
  have hr : -(P.ξ / P.ζ) < 0 := neg_lt_zero.2 (div_pos hP.ξ_pos hP.ζ_pos)
  refine Real.rpow_lt_rpow
    (add_nonneg (Real.rpow_nonneg (ha.le.trans h1) _) (Real.rpow_nonneg (hb.le.trans h2) _)) ?_
    (div_pos hP.η_pos hP.ξ_pos)
  rcases h with h | h
  · exact add_lt_add_of_lt_of_le (Real.rpow_lt_rpow_of_neg ha h hr)
      (Real.rpow_le_rpow_of_nonpos hb h2 hr.le)
  · exact add_lt_add_of_le_of_lt (Real.rpow_le_rpow_of_nonpos ha h1 hr.le)
      (Real.rpow_lt_rpow_of_neg hb h hr)

/-- **Two counts with a smaller product mean more powerlessness than two equal ones**, for all
exponents.

* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `a`, `b`, `c`, `ha`, `hb`, `hc`: the counts, positive (`a`, `b`, `c` implicit)
* `h`: the product `a b` is smaller than `c²`

The result is a strict inequality. -/
theorem low2_lt_of_mul (hP : Fits P) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a * b < c * c) : low2 P c c < low2 P a b := by
  have hr : -(P.ξ / P.ζ) < 0 := neg_lt_zero.2 (div_pos hP.ξ_pos hP.ζ_pos)
  refine Real.rpow_lt_rpow (add_nonneg (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg hc.le _)) ?_
    (div_pos hP.η_pos hP.ξ_pos)
  have hA := Real.rpow_pos_of_pos ha (-(P.ξ / P.ζ))
  have hB := Real.rpow_pos_of_pos hb (-(P.ξ / P.ζ))
  have h1 : c ^ (-(P.ξ / P.ζ)) * c ^ (-(P.ξ / P.ζ)) < a ^ (-(P.ξ / P.ζ)) * b ^ (-(P.ξ / P.ζ)) := by
    rw [← Real.mul_rpow hc.le hc.le, ← Real.mul_rpow ha.le hb.le]
    exact Real.rpow_lt_rpow_of_neg (mul_pos ha hb) h hr
  refine lt_of_pow_lt_pow_left₀ 2 (add_pos hA hB).le ?_
  nlinarith [sq_nonneg (a ^ (-(P.ξ / P.ζ)) - b ^ (-(P.ξ / P.ζ)))]

/-- **The more even pair of counts means less powerlessness**, for all exponents, if its smaller
count is no smaller and its product is larger.

* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `a`, `b`, `ha`, `hb`: the less even pair, positive, `a` its smaller count (`a`, `b` implicit)
* `a'`, `b'`, `h1`, `h2`: the other one, both at least `a` (`a'`, `b'` implicit)
* `h`: the product `a' b'` is larger

The result is a strict inequality. -/
theorem low2_lt_of_even (hP : Fits P) {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : a ≤ a')
    (h2 : a ≤ b') (h : a * b < a' * b') : low2 P a' b' < low2 P a b := by
  have ha' := ha.trans_le h1
  have hb' := ha.trans_le h2
  have hr : -(P.ξ / P.ζ) < 0 := neg_lt_zero.2 (div_pos hP.ξ_pos hP.ζ_pos)
  have h3 := Real.rpow_le_rpow_of_nonpos ha h1 hr.le
  have h4 := Real.rpow_le_rpow_of_nonpos ha h2 hr.le
  have h5 : a' ^ (-(P.ξ / P.ζ)) * b' ^ (-(P.ξ / P.ζ)) <
      a ^ (-(P.ξ / P.ζ)) * b ^ (-(P.ξ / P.ζ)) := by
    rw [← Real.mul_rpow ha'.le hb'.le, ← Real.mul_rpow ha.le hb.le]
    exact Real.rpow_lt_rpow_of_neg (mul_pos ha hb) h hr
  have hA := Real.rpow_pos_of_pos ha (-(P.ξ / P.ζ))
  refine Real.rpow_lt_rpow (add_pos (Real.rpow_pos_of_pos ha' _) (Real.rpow_pos_of_pos hb' _)).le
    ?_ (div_pos hP.η_pos hP.ξ_pos)
  generalize a ^ (-(P.ξ / P.ζ)) = A at *
  generalize b ^ (-(P.ξ / P.ζ)) = B at *
  generalize a' ^ (-(P.ξ / P.ζ)) = A' at *
  generalize b' ^ (-(P.ξ / P.ζ)) = B' at *
  by_contra h6
  nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h4),
    mul_nonneg hA.le (sub_nonneg.2 (not_lt.1 h6))]

/-- **The same for a lottery**: two pairs of counts, the better one with a probability of at most
one half, mean more powerlessness in the mean than two equal counts `c`, if the product of all four
is smaller than `c⁴`; for all exponents.

* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `a₁`, `b₁`: the better pair (implicit)
* `a₂`, `b₂`, `ha₂`, `hb₂`: the worse one, positive (`a₂`, `b₂` implicit)
* `c`, `hc`: the count to compare with, positive (`c` implicit)
* `h1`, `h2`: the first pair is at least as good for both
* `p`, `hp`: its probability, at most one half (`p` implicit)
* `h`: the condition on the products

The result is a strict inequality. -/
theorem low2_lt_mix (hP : Fits P) {a₁ b₁ a₂ b₂ c p : ℝ} (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (hc : 0 < c) (h1 : a₂ ≤ a₁) (h2 : b₂ ≤ b₁) (hp : p ≤ 1 / 2)
    (h : a₁ * b₁ * (a₂ * b₂) < c * c * (c * c)) :
    low2 P c c < p * low2 P a₁ b₁ + (1 - p) * low2 P a₂ b₂ := by
  have ha₁ := ha₂.trans_le h1
  have hb₁ := hb₂.trans_le h2
  have hr : -(P.ξ / P.ζ) < 0 := neg_lt_zero.2 (div_pos hP.ξ_pos hP.ζ_pos)
  have hs : 0 < P.η / P.ξ := div_pos hP.η_pos hP.ξ_pos
  have hXY : low2 P a₁ b₁ ≤ low2 P a₂ b₂ := low2_le hP ha₂ hb₂ h1 h2
  have key : low2 P c c * low2 P c c < low2 P a₁ b₁ * low2 P a₂ b₂ := by
    unfold low2
    generalize -(P.ξ / P.ζ) = r at *
    have hA := Real.rpow_pos_of_pos ha₁ r
    have hB := Real.rpow_pos_of_pos hb₁ r
    have hA' := Real.rpow_pos_of_pos ha₂ r
    have hB' := Real.rpow_pos_of_pos hb₂ r
    have hC := Real.rpow_pos_of_pos hc r
    have h3 : c ^ r * c ^ r * (c ^ r * c ^ r) < a₁ ^ r * b₁ ^ r * (a₂ ^ r * b₂ ^ r) := by
      rw [← Real.mul_rpow hc.le hc.le, ← Real.mul_rpow ha₁.le hb₁.le,
        ← Real.mul_rpow ha₂.le hb₂.le, ← Real.mul_rpow (mul_pos hc hc).le (mul_pos hc hc).le,
        ← Real.mul_rpow (mul_pos ha₁ hb₁).le (mul_pos ha₂ hb₂).le]
      exact Real.rpow_lt_rpow_of_neg (mul_pos (mul_pos ha₁ hb₁) (mul_pos ha₂ hb₂)) h hr
    rw [← Real.mul_rpow (add_pos hC hC).le (add_pos hC hC).le,
      ← Real.mul_rpow (add_pos hA hB).le (add_pos hA' hB').le]
    refine Real.rpow_lt_rpow (mul_pos (add_pos hC hC) (add_pos hC hC)).le ?_ hs
    generalize a₁ ^ r = A at *
    generalize b₁ ^ r = B at *
    generalize a₂ ^ r = A' at *
    generalize b₂ ^ r = B' at *
    generalize c ^ r = C at *
    refine lt_of_pow_lt_pow_left₀ 2 (mul_pos (add_pos hA hB) (add_pos hA' hB')).le ?_
    have h4 : 4 * (A * B) ≤ (A + B) ^ 2 := by nlinarith [sq_nonneg (A - B)]
    have h5 : 4 * (A' * B') ≤ (A' + B') ^ 2 := by nlinarith [sq_nonneg (A' - B')]
    calc ((C + C) * (C + C)) ^ 2 = 16 * (C * C * (C * C)) := by ring
      _ < 16 * (A * B * (A' * B')) := by linarith
      _ = 4 * (A * B) * (4 * (A' * B')) := by ring
      _ ≤ (A + B) ^ 2 * (A' + B') ^ 2 :=
          mul_le_mul h4 h5 (by positivity) (by positivity)
      _ = ((A + B) * (A' + B')) ^ 2 := by ring
  have hX := low2_pos P ha₁ hb₁
  have hY := low2_pos P ha₂ hb₂
  have hZ := low2_pos P hc hc
  generalize low2 P a₁ b₁ = X at *
  generalize low2 P a₂ b₂ = Y at *
  generalize low2 P c c = Z at *
  have h6 : 2 * Z < X + Y := by
    refine lt_of_pow_lt_pow_left₀ 2 (add_pos hX hY).le ?_
    nlinarith [sq_nonneg (X - Y)]
  nlinarith

/-! ### Three phases -/

/-- The three phases as times on one clock.

* `ω`, `T`, `T'`, `v`, `t`, `o`, `k`, `u`: as in `phases`

The result is an equality. -/
theorem phases_eq (ω T T' v t o k u : ℝ) : phases ω T T' v t o k u =
    o * stayExp ω t + k * (stayExp ω T - stayExp ω t) +
      expFactor ω T * (u * stayExp ω T' + expFactor ω T' * v) := by
  have h1 : expFactor ω t * expFactor ω (T - t) = expFactor ω T := by
    rw [expFactor, expFactor, expFactor, ← Real.exp_add]
    congr 1
    ring
  have h2 : expFactor ω t * stayExp ω (T - t) = stayExp ω T - stayExp ω t := by
    rw [stayExp, stayExp, stayExp, mul_div_assoc', mul_sub, mul_one, h1]
    ring
  calc phases ω T T' v t o k u = o * stayExp ω t + k * (expFactor ω t * stayExp ω (T - t)) +
        expFactor ω t * expFactor ω (T - t) * (u * stayExp ω T' + expFactor ω T' * v) := by
          rw [phases]; ring
    _ = _ := by rw [h1, h2]

/-- The discounted length of a stay grows with the stay.

* `ω`, `hω`: the discount rate, positive (`ω` implicit)
* `d`, `d'`, `h`: a stay and a longer one (`d`, `d'` implicit)

The result is a strict inequality. -/
theorem stayExp_lt {ω d d' : ℝ} (hω : 0 < ω) (h : d < d') : stayExp ω d < stayExp ω d' := by
  refine div_lt_div_of_pos_right (sub_lt_sub_left (Real.exp_lt_exp.2 ?_) _) hω
  nlinarith

/-- The discounted length of a stay does not fall with the stay.

* `ω`, `hω`: the discount rate, positive (`ω` implicit)
* `d`, `d'`, `h`: a stay and one that is no shorter (`d`, `d'` implicit)

The result is an inequality. -/
theorem stayExp_le {ω d d' : ℝ} (hω : 0 < ω) (h : d ≤ d') : stayExp ω d ≤ stayExp ω d' :=
  h.eq_or_lt.elim (fun e => e ▸ le_rfl) fun h => (stayExp_lt hω h).le

/-- No stay has the discounted length 0.

* `ω`: the discount rate

The result is an equality. -/
theorem stayExp_zero (ω : ℝ) : stayExp ω 0 = 0 := by simp [stayExp, expFactor]

/-- **Comparison phase by phase**: a longer first phase and more powerlessness in every phase give
more powerlessness in total. Where the first phase of the one overlaps the second phase of the
other, these two are compared (`hok`).

* `ω`, `hω`: the discount rate, positive (`ω` implicit)
* `T`, `T'`, `v`: as in `phases` (implicit)
* `t`, `t'`, `ht`, `htt`, `hT`: the ends of the first phases, `0 ≤ t ≤ t' ≤ T` (`t`, `t'` implicit)
* `hT'`: the third phase takes time
* `o`, `o'`, `k`, `k'`, `u`, `u'`: the powerlessness in the three phases (implicit)
* `ho`, `hk`, `hu`: it is ordered in each phase, strictly in the third
* `hok`: in the overlap, too

The result is a strict inequality. -/
theorem phases_lt {ω T T' v t t' o o' k k' u u' : ℝ} (hω : 0 < ω) (ht : 0 ≤ t) (htt : t ≤ t')
    (hT : t' ≤ T) (hT' : 0 < T') (ho : o ≤ o') (hk : k ≤ k') (hok : t < t' → k ≤ o')
    (hu : u < u') : phases ω T T' v t o k u < phases ω T T' v t' o' k' u' := by
  rw [phases_eq, phases_eq]
  have h0 : 0 ≤ stayExp ω t := (stayExp_zero ω).symm.le.trans (stayExp_le hω ht)
  have h1 := stayExp_le hω htt
  have h2 := stayExp_le hω hT
  have h3 : 0 < stayExp ω T' := (stayExp_zero ω).symm.le.trans_lt (stayExp_lt hω hT')
  have h4 : 0 < expFactor ω T := Real.exp_pos _
  have h5 : 0 ≤ (o' - k) * (stayExp ω t' - stayExp ω t) := by
    rcases htt.eq_or_lt with rfl | h
    · simp
    · exact mul_nonneg (sub_nonneg.2 (hok h)) (sub_nonneg.2 h1)
  have h6 := mul_nonneg (sub_nonneg.2 ho) h0
  have h7 := mul_nonneg (sub_nonneg.2 hk) (sub_nonneg.2 h2)
  have h8 := mul_pos h4 (mul_pos (sub_pos.2 hu) h3)
  nlinarith

/-- A powerlessness count with three phases is positive.

* `ω`, `hω`: the discount rate, positive (`ω` implicit)
* `T`, `T'`, `v`, `t`: as in `phases` (implicit)
* `ht`, `hT`, `hT'`: `0 ≤ t ≤ T`, and the third phase takes time
* `o`, `k`, `u`, `ho`, `hk`, `hu`: the powerlessness in the three phases, not negative, in the third
  positive (`o`, `k`, `u` implicit)
* `hv`: the value at the end is not negative

The result is a strict inequality. -/
theorem phases_pos {ω T T' v t o k u : ℝ} (hω : 0 < ω) (ht : 0 ≤ t) (hT : t ≤ T) (hT' : 0 < T')
    (ho : 0 ≤ o) (hk : 0 ≤ k) (hu : 0 < u) (hv : 0 ≤ v) : 0 < phases ω T T' v t o k u := by
  rw [phases_eq]
  have h0 : 0 ≤ stayExp ω t := (stayExp_zero ω).symm.le.trans (stayExp_le hω ht)
  have h2 := sub_nonneg.2 (stayExp_le hω hT)
  have h3 : 0 < stayExp ω T' := (stayExp_zero ω).symm.le.trans_lt (stayExp_lt hω hT')
  have h4 : 0 < expFactor ω T := Real.exp_pos _
  have h5 : 0 < expFactor ω T' := Real.exp_pos _
  exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg ho h0) (mul_nonneg hk h2))
    (mul_pos h4 (add_pos_of_pos_of_nonneg (mul_pos hu h3) (mul_nonneg h5.le hv)))

/-- Less powerlessness over time is a higher level L.

* `η`, `hη`: the exponent, positive (`η` implicit)
* `a`, `b`, `ha`, `h`: two counts, positive, the first one smaller (`a`, `b` implicit)

The result is a strict inequality. -/
theorem levelL_lt {η a b : ℝ} (hη : 0 < η) (ha : 0 < a) (h : a < b) :
    levelL η b < levelL η a := by
  have h1 := Real.logb_lt_logb one_lt_two ha h
  have h2 : 0 < 1 / η := one_div_pos.2 hη
  rw [levelL, levelL]
  nlinarith

/-- **The soft rule keeps the order of the values**, for every `β > 0`.

* `Ar`: the actions (implicit)
* `t`: the menu (implicit)
* `β`, `hβ`: how decided the rule is, positive (`β` implicit)
* `Q`: the values (implicit)
* `a`, `b`, `ha`, `hb`: two actions of the menu (`a`, `b` implicit)
* `h`: the first one has the smaller value

The result is a strict inequality between the probabilities. -/
theorem softRule_lt {Ar : Type} {t : Finset Ar} {β : ℝ} (hβ : 0 < β) {Q : Ar → ℝ} {a b : Ar}
    (ha : a ∈ t) (hb : b ∈ t) (h : Q a < Q b) : softRule t β Q a < softRule t β Q b := by
  have h1 : 0 < ∑ a' ∈ t, (2 : ℝ) ^ (β * Q a') :=
    Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos two_pos _) ⟨a, ha⟩
  rw [softRule, softRule, ite_eq_left ha, ite_eq_left hb]
  exact div_lt_div_of_pos_right
    (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (mul_lt_mul_of_pos_left h hβ)) h1

namespace Street

variable {g : Street}

/-! ### The counts in numbers -/

/-- The count of a person when the day begins, in numbers.

* `g`: the street (implicit)
* `h`, `m`, `z`: as in `worth`

The result is an equality. -/
theorem worth_eq (h : Who) (m : Bool × Bool) (z : Bool) : g.worth h m z =
    1 + (if z then (g.town : ℝ) else g.quarter) + if h.of m then 1 else 0 := by
  rw [worth, things]
  cases z <;> cases h.of m <;> simp [add_assoc]

/-- The count at the stop if the minibus is still there, in numbers.

* `g`: the street (implicit)
* `h`, `m`: as in `choice`

The result is an equality. -/
theorem choice_true (h : Who) (m : Bool × Bool) : g.choice h m true =
    3 + g.town + g.quarter + 2 * if h.of m then 1 else 0 := by
  have : reach h true = Finset.univ := by cases h <;> rfl
  rw [choice, this, Fintype.sum_bool, worth_eq, worth_eq]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  ring

/-- The count of Ben at the stop does not depend on whether the minibus waits for Ada.

* `g`: the street (implicit)
* `m`: as in `choice`

The result is an equality. -/
theorem choice_ben_false (m : Bool × Bool) : g.choice .ben m false = g.choice .ben m true := rfl

/-- Ada's count at the stop if the minibus has left, in numbers.

* `g`: the street (implicit)
* `m`: as in `choice`

The result is an equality. -/
theorem choice_ada_false (m : Bool × Bool) : g.choice .ada m false =
    2 + g.quarter + if m.1 then 1 else 0 := by
  rw [choice, reach, Finset.sum_singleton, worth_eq]
  show 1 + (1 + (g.quarter : ℝ) + if m.1 = true then 1 else 0) = _
  ring

/-- A parcel is one thing more, and nothing less.

* `g`: the street (implicit)
* `h`, `z`: as in `worth`
* `m`, `m'`, `hm`: whose parcel arrives, and more parcels (`m`, `m'` implicit)

The result has two parts: the counts, and that they differ if that parcel makes the difference. -/
theorem worth_le (h : Who) (z : Bool) {m m' : Bool × Bool} (hm : h.of m ≤ h.of m') :
    g.worth h m z ≤ g.worth h m' z ∧ (h.of m ≠ h.of m' → g.worth h m z < g.worth h m' z) := by
  rw [worth_eq, worth_eq]
  revert hm
  cases h.of m <;> cases h.of m' <;> simp

/-- The counts are positive.

* `g`: the street (implicit)
* `h`, `m`, `z`: as in `worth`

The result is a strict inequality. -/
theorem worth_pos (h : Who) (m : Bool × Bool) (z : Bool) : 0 < g.worth h m z :=
  add_pos_of_pos_of_nonneg one_pos (Nat.cast_nonneg _)

/-- The counts at the stop are positive.

* `g`: the street (implicit)
* `h`, `m`, `b`: as in `choice`

The result is a strict inequality. -/
theorem choice_pos (h : Who) (m : Bool × Bool) (b : Bool) : 0 < g.choice h m b :=
  add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun z _ => (worth_pos h m z).le)

/-- The counts at the stop do not fall with more parcels.

* `g`: the street (implicit)
* `h`, `b`: as in `choice`
* `m`, `m'`, `hm`: whose parcel arrives, and more parcels (`m`, `m'` implicit)

The result is an inequality. -/
theorem choice_le (h : Who) (b : Bool) {m m' : Bool × Bool} (hm : h.of m ≤ h.of m') :
    g.choice h m b ≤ g.choice h m' b :=
  add_le_add le_rfl (Finset.sum_le_sum fun z _ => (worth_le h z hm).1)

/-- The counts at the ramp are positive.

* `g`: the street (implicit)
* `h`, `m`, `p`, `h0`, `h1`: as in `atRamp`, with a probability (`p` implicit)

The result is a strict inequality. -/
theorem atRamp_pos (h : Who) (m : Bool × Bool) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    0 < g.atRamp h m p :=
  add_pos_of_pos_of_nonneg one_pos (add_nonneg (mul_nonneg h0 (choice_pos h m true).le)
    (mul_nonneg (sub_nonneg.2 h1) (choice_pos h m false).le))

/-- The counts at the ramp do not fall with more parcels.

* `g`: the street (implicit)
* `h`, `p`, `h0`, `h1`: as in `atRamp`, with a probability (`p` implicit)
* `m`, `m'`, `hm`: whose parcel arrives, and more parcels (`m`, `m'` implicit)

The result is an inequality. -/
theorem atRamp_le (h : Who) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {m m' : Bool × Bool}
    (hm : h.of m ≤ h.of m') : g.atRamp h m p ≤ g.atRamp h m' p :=
  add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left (choice_le h true hm) h0)
    (mul_le_mul_of_nonneg_left (choice_le h false hm) (sub_nonneg.2 h1)))

/-! ### More parcels at the same time and chance -/

/-- **If Ada comes to the stop at the same time and with the same chance, more parcels mean less
powerlessness**, for all parameters.

* `g`: the street (implicit)
* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `v`: the value at the evening
* `m`, `m'`, `h1`, `h2`, `hne`: whose parcel arrives, and more parcels (`m`, `m'` implicit)
* `t`, `p`: the time and the probability, as in `lowForm` (implicit)
* `ht`, `hT`, `hday`: she comes before the day begins, and the day takes time
* `h0`, `h1'`: `p` is a probability

The result is a strict inequality. -/
theorem lowForm_lt (hP : Fits P) (v : ℝ) {m m' : Bool × Bool} (h1 : m.1 ≤ m'.1)
    (h2 : m.2 ≤ m'.2) (hne : m ≠ m') {t p : ℝ} (ht : 0 ≤ t) (hT : t ≤ g.morning)
    (hday : 0 < g.day) (h0 : 0 ≤ p) (h1' : p ≤ 1) :
    g.lowForm P v m' t p < g.lowForm P v m t p := by
  have hq := sub_nonneg.2 h1'
  have hw : ∀ z, low2 P (g.worth .ada m' z) (g.worth .ben m' true) <
      low2 P (g.worth .ada m z) (g.worth .ben m true) := fun z => by
    refine low2_lt hP (worth_pos _ _ _) (worth_pos _ _ _) (worth_le .ada z h1).1
      (worth_le .ben true h2).1 ?_
    by_cases h3 : m.1 = m'.1
    · exact Or.inr ((worth_le .ben true h2).2 fun h4 => hne (Prod.ext h3 h4))
    · exact Or.inl ((worth_le .ada z h1).2 h3)
  refine phases_lt hP.ω_pos ht le_rfl hT hday
    (low2_le hP (atRamp_pos _ _ h0 h1') (atRamp_pos _ _ h0 h1') (atRamp_le .ada h0 h1' h1)
      (atRamp_le .ben h0 h1' h2))
    (add_le_add (mul_le_mul_of_nonneg_left (low2_le hP (choice_pos _ _ _) (choice_pos _ _ _)
        (choice_le .ada true h1) (choice_le .ben true h2)) h0)
      (mul_le_mul_of_nonneg_left (low2_le hP (choice_pos _ _ _) (choice_pos _ _ _)
        (choice_le .ada false h1) (choice_le .ben false h2)) hq))
    (fun h => absurd h (lt_irrefl _)) ?_
  rcases h0.eq_or_lt with rfl | h3
  · simpa using hw false
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hw true) h3)
      (mul_le_mul_of_nonneg_left (hw false).le hq)

/-- The powerlessness count after the robots' choice is positive.

* `g`: the street (implicit)
* `P`: the parameters of the metric, which fit (`P` implicit)
* `hP`: they fit
* `v`, `hv`: the value at the evening, not negative (`v` implicit)
* `m`: which robot waits on the ramp
* `t`, `p`: the time and the probability, as in `lowForm` (implicit)
* `ht`, `hT`, `hday`: Ada comes before the day begins, and the day takes time
* `h0`, `h1`: `p` is a probability

The result is a strict inequality. -/
theorem lowForm_pos (hP : Fits P) {v : ℝ} (hv : 0 ≤ v) (m : Bool × Bool) {t p : ℝ} (ht : 0 ≤ t)
    (hT : t ≤ g.morning) (hday : 0 < g.day) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    0 < g.lowForm P v m t p := by
  have hq := sub_nonneg.2 h1
  have hw : ∀ z, 0 < low2 P (g.worth .ada m z) (g.worth .ben m true) := fun z =>
    low2_pos P (worth_pos _ _ _) (worth_pos _ _ _)
  refine phases_pos hP.ω_pos ht hT hday
    (low2_pos P (atRamp_pos _ _ h0 h1) (atRamp_pos _ _ h0 h1)).le
    (add_nonneg (mul_nonneg h0 (low2_pos P (choice_pos _ _ _) (choice_pos _ _ _)).le)
      (mul_nonneg hq (low2_pos P (choice_pos _ _ _) (choice_pos _ _ _)).le)) ?_ hv
  rcases h0.eq_or_lt with rfl | h3
  · simpa using hw false
  · exact add_pos_of_pos_of_nonneg (mul_pos h3 (hw true)) (mul_nonneg hq (hw false).le)

/-- If one robot waits on the ramp, the count at the stop depends only on whether the own parcel
arrives.

* `g`: the street (implicit)
* `h`, `h'`, `hh`: the two persons (`h`, `h'` implicit)

The result is an equality. -/
theorem choice_swap {h h' : Who} (hh : h ≠ h') :
    g.choice h (true, false) true = g.choice h' (false, true) true := by
  rw [choice_true, choice_true]
  cases h <;> cases h' <;> first | exact absurd rfl hh | rfl

/-- If one robot waits on the ramp, the count of the day depends only on whether the own parcel
arrives.

* `g`: the street (implicit)
* `h`, `h'`, `hh`: the two persons (`h`, `h'` implicit)

The result is an equality. -/
theorem worth_swap {h h' : Who} (hh : h ≠ h') :
    g.worth h (true, false) true = g.worth h' (false, true) true := by
  rw [worth_eq, worth_eq]
  cases h <;> cases h' <;> first | exact absurd rfl hh | rfl

/-- **With one robot on the ramp it does not matter which**, if Ada is in time for the minibus.

* `g`: the street (implicit)
* `P`: the parameters of the metric (implicit)
* `v`, `t`: the value at the evening and the time, as in `lowForm`

The result is an equality. -/
theorem lowForm_swap (v t : ℝ) :
    g.lowForm P v (true, false) t 1 = g.lowForm P v (false, true) t 1 := by
  have hab : Who.ada ≠ Who.ben := by decide
  simp only [lowForm, atRamp, one_mul, sub_self, zero_mul, add_zero]
  rw [choice_swap hab, choice_swap hab.symm, worth_swap hab, worth_swap hab.symm,
    low2_comm P (1 + _) (1 + _), low2_comm P (g.choice .ben _ _) _,
    low2_comm P (g.worth .ben _ _) _]

/-- **If Ada may miss the minibus, it is better that her parcel arrives today than Ben's**: the
metric cares more for the person who has less. For all parameters.

* `g`: the street (implicit)
* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `v`: the value at the evening
* `t`, `p`: the time and the probability, as in `lowForm` (implicit)
* `ht`, `hT`, `hday`: she comes before the day begins, and the day takes time
* `h0`, `h1`: she is not sure to be in time
* `hM`: there is more to do in town than in the quarter, by at least two things

The result is a strict inequality. -/
theorem lowForm_unsure (hP : Fits P) (v : ℝ) {t p : ℝ} (ht : 0 ≤ t) (hT : t ≤ g.morning)
    (hday : 0 < g.day) (h0 : 0 ≤ p) (h1 : p < 1) (hM : g.quarter + 2 < g.town) :
    g.lowForm P v (true, false) t p < g.lowForm P v (false, true) t p := by
  have hM' : (g.quarter : ℝ) + 2 < g.town := by exact_mod_cast hM
  have hM0 : (0 : ℝ) ≤ g.quarter := Nat.cast_nonneg _
  have hq := sub_pos.2 h1
  have hab : Who.ada ≠ Who.ben := by decide
  have c1 : g.choice .ada (true, false) true = 5 + g.town + g.quarter := by
    rw [choice_true]; simp [Who.of]; ring
  have c2 : g.choice .ben (true, false) true = 3 + g.town + g.quarter := by
    rw [choice_true]; simp [Who.of]
  have c3 : g.choice .ada (true, false) false = 3 + g.quarter := by
    rw [choice_ada_false]; simp; ring
  have c4 : g.choice .ada (false, true) false = 2 + g.quarter := by
    rw [choice_ada_false]; simp
  have w1 : g.worth .ada (true, false) false = 2 + g.quarter := by
    rw [worth_eq]; simp [Who.of]; ring
  have w2 : g.worth .ben (true, false) true = 1 + g.town := by rw [worth_eq]; simp [Who.of]
  have w3 : g.worth .ada (false, true) false = 1 + g.quarter := by rw [worth_eq]; simp [Who.of]
  have w4 : g.worth .ben (false, true) true = 2 + g.town := by
    rw [worth_eq]; simp [Who.of]; ring
  have w5 : g.worth .ada (true, false) true = 2 + g.town := by
    rw [worth_eq]; simp [Who.of]; ring
  have w6 : g.worth .ada (false, true) true = 1 + g.town := by rw [worth_eq]; simp [Who.of]
  have d1 : g.choice .ada (false, true) true = 3 + g.town + g.quarter :=
    (choice_swap hab.symm).symm.trans c2
  have d2 : g.choice .ben (false, true) true = 5 + g.town + g.quarter :=
    (choice_swap hab).symm.trans c1
  refine phases_lt hP.ω_pos ht le_rfl hT hday (le_of_lt ?_) ?_ (fun h => absurd h (lt_irrefl _)) ?_
  · rw [atRamp, atRamp, atRamp, atRamp, choice_ben_false, choice_ben_false, c1, c2, c3, c4, d1, d2]
    refine low2_lt_of_even hP (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) ?_
    nlinarith [mul_pos hq (sub_pos.2 hM')]
  · rw [choice_ben_false, choice_ben_false, c1, c2, c3, c4, d1, d2, low2_comm P (5 + _ + _)]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (low2_lt_of_even hP (by linarith)
      (by linarith) (by linarith) (by linarith) (by nlinarith)).le hq.le)
  · rw [w1, w2, w3, w4, w5, w6, low2_comm P (2 + (g.town : ℝ)) (1 + g.town)]
    refine (add_lt_add_iff_left _).2 (mul_lt_mul_of_pos_left (low2_lt_of_even hP (by linarith)
      (by linarith) (by linarith) (by linarith) (by nlinarith)) hq)

/-- **A blocked ramp is worse than no parcel**: if both robots wait on the ramp, and Ada is
therefore later at the stop and in time for the minibus with a chance of at most one half, there is
more powerlessness than without any robot on the ramp; for all parameters.

* `g`: the street (implicit)
* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `v`: the value at the evening
* `t`, `t'`, `ht`, `htt`, `hT`: when Ada is at the stop with a free and with a blocked ramp, both
  before the day begins (`t`, `t'` implicit)
* `hday`: the day takes time
* `p`, `h0`, `hp`: the chance to be in time with a blocked ramp, at most one half (`p` implicit)
* `hN`, `hM`: there are at least ten things to do in town, and four more than in the quarter

The result is a strict inequality. -/
theorem lowForm_blocked (hP : Fits P) (v : ℝ) {t t' p : ℝ} (ht : 0 ≤ t) (htt : t ≤ t')
    (hT : t' ≤ g.morning) (hday : 0 < g.day) (h0 : 0 ≤ p) (hp : p ≤ 1 / 2) (hN : 10 ≤ g.town)
    (hM : g.quarter + 4 ≤ g.town) :
    g.lowForm P v (false, false) t 1 < g.lowForm P v (true, true) t' p := by
  have hN' : (10 : ℝ) ≤ g.town := by exact_mod_cast hN
  have hM' : (g.quarter : ℝ) + 4 ≤ g.town := by exact_mod_cast hM
  have hM0 : (0 : ℝ) ≤ g.quarter := Nat.cast_nonneg _
  have c1 : ∀ h, g.choice h (false, false) true = 3 + g.town + g.quarter := fun h => by
    rw [choice_true]; cases h <;> simp [Who.of]
  have c2 : ∀ h, g.choice h (true, true) true = 5 + g.town + g.quarter := fun h => by
    rw [choice_true]; cases h <;> simp [Who.of] <;> ring
  have c3 : g.choice .ada (true, true) false = 3 + g.quarter := by
    rw [choice_ada_false]; simp; ring
  have w1 : ∀ h, g.worth h (false, false) true = 1 + g.town := fun h => by
    rw [worth_eq]; cases h <;> simp [Who.of]
  have w2 : ∀ h, g.worth h (true, true) true = 2 + g.town := fun h => by
    rw [worth_eq]; cases h <;> simp [Who.of] <;> ring
  have w3 : g.worth .ada (true, true) false = 2 + g.quarter := by
    rw [worth_eq]; simp [Who.of]; ring
  have a1 : ∀ h, g.atRamp h (false, false) 1 = 4 + g.town + g.quarter := fun h => by
    rw [atRamp, c1]; ring
  have a4 : g.atRamp .ben (true, true) p = 6 + g.town + g.quarter := by
    rw [atRamp, choice_ben_false, c2]; ring
  have hA0 := atRamp_pos (g := g) .ada (true, true) h0 (hp.trans (by norm_num))
  have hA : g.atRamp .ada (true, true) p ≤ 5 + g.quarter + g.town / 2 := by
    rw [atRamp, c2, c3]
    nlinarith
  have hN0 : (0 : ℝ) ≤ g.town := Nat.cast_nonneg _
  have key : g.atRamp .ada (true, true) p * (6 + g.town + g.quarter) <
      (3 + g.town + g.quarter) * (3 + g.town + g.quarter) :=
    (mul_le_mul_of_nonneg_right hA (by positivity)).trans_lt (by
      nlinarith [mul_nonneg (sub_nonneg.2 hN') hM0, mul_nonneg (sub_nonneg.2 hN') hN0])
  have hL : (0 : ℝ) < 3 + g.town + g.quarter := by positivity
  have hok : 1 * low2 P (g.choice .ada (false, false) true) (g.choice .ben (false, false) true) +
      (1 - 1) * low2 P (g.choice .ada (false, false) false) (g.choice .ben (false, false) false) <
      low2 P (g.atRamp .ada (true, true) p) (g.atRamp .ben (true, true) p) := by
    rw [one_mul, sub_self, zero_mul, add_zero, c1, c1, a4]
    exact low2_lt_of_mul hP hA0 (by positivity) hL key
  refine phases_lt hP.ω_pos ht htt hT hday ?_ ?_ (fun _ => hok.le) ?_
  · rw [a1, a1, a4]
    exact (low2_lt_of_mul hP hA0 (by positivity) (by positivity)
      (key.trans (by nlinarith))).le
  · rw [one_mul, sub_self, zero_mul, add_zero, c1, c1, c2, c2, c3, choice_ben_false, c2]
    refine (low2_lt_mix hP (by positivity) (by positivity) hL (by linarith) le_rfl hp ?_).le
    have h1 : (3 + g.quarter : ℝ) ≤ (2 + g.town + g.quarter) / 2 := by linarith
    calc (5 + g.town + g.quarter : ℝ) * (5 + g.town + g.quarter) *
          ((3 + g.quarter) * (5 + g.town + g.quarter)) =
          (5 + g.town + g.quarter) ^ 3 * (3 + g.quarter) := by ring
      _ ≤ (5 + g.town + g.quarter) ^ 3 * ((2 + g.town + g.quarter) / 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ < _ := by
          obtain ⟨L, hL'⟩ : ∃ L : ℝ, L = 3 + g.town + g.quarter := ⟨_, rfl⟩
          have h2 : (13 : ℝ) ≤ L := by linarith
          have e1 : (5 + g.town + g.quarter : ℝ) = L + 2 := by linarith
          have e2 : (2 + g.town + g.quarter : ℝ) = L - 1 := by linarith
          rw [e1, e2, ← hL']
          have h3 : 0 < L ^ 2 * ((L - 6) * (L + 1)) :=
            mul_pos (by positivity) (mul_pos (by linarith) (by linarith))
          nlinarith
  · rw [one_mul, sub_self, zero_mul, add_zero, w1, w1, w2, w2, w3]
    refine low2_lt_mix hP (by positivity) (by positivity) (by positivity) (by linarith) le_rfl hp ?_
    have h1 : (2 + g.quarter : ℝ) ≤ g.town - 2 := by linarith
    calc (2 + g.town : ℝ) * (2 + g.town) * ((2 + g.quarter) * (2 + g.town)) =
          (2 + g.town) ^ 3 * (2 + g.quarter) := by ring
      _ ≤ (2 + g.town) ^ 3 * (g.town - 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ < _ := by nlinarith [mul_nonneg hN0 hN0]

/-! ### What one, two and three levels say -/

/-- When Ada is at the stop is the same for all joint actions but one.

* `g`, `hg`: the street, with numbers that fit the story (`g` implicit)
* `m`, `hm`: which robot waits on the ramp, not both (`m` implicit)
* `x`, `hx`: Ada's distance from the ramp, not negative (`x` implicit)

The result is an equality. -/
theorem arrive_free (hg : g.Ok) {m : Bool × Bool} (hm : m ≠ (true, true)) {x : ℝ} (hx : 0 ≤ x) :
    g.arrive m x = g.arrive (false, false) x := by
  rw [arrive_eq hg m hx, arrive_eq hg _ hx, ite_eq_right hm, ite_eq_right (by simp)]

/-- Ada is not at the stop before the robots choose, and with a blocked ramp not earlier than with a
free one.

* `g`, `hg`: the street, with numbers that fit the story (`g` implicit)
* `x`, `hx`: Ada's distance from the ramp, not negative (`x` implicit)

The result has two parts. -/
theorem arrive_le (hg : g.Ok) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ g.arrive (false, false) x ∧
    g.arrive (false, false) x ≤ g.arrive (true, true) x := by
  rw [arrive_eq hg _ hx, arrive_eq hg _ hx, ite_eq_right (by simp), ite_eq_left rfl]
  exact ⟨add_nonneg (div_nonneg hx hg.speed_pos.le) hg.rest_nonneg,
    add_le_add (le_max_left _ _) le_rfl⟩

/-- **The day alone: the more robots on the ramp, the better**, for all parameters.

* `g`, `hg`: the street, with numbers that fit the story (`g` implicit)
* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `v`, `hv`: the value at the evening, not negative (`v` implicit)
* `hmorning`, `hday`: the morning takes time or none, the day takes time

The result: nobody on the ramp is worst, one robot better, no matter which, and both are best. -/
theorem order_one (hg : g.Ok) (hP : Fits P) {v : ℝ} (hv : 0 ≤ v) (hmorning : 0 ≤ g.morning)
    (hday : 0 < g.day) : g.value₁ P v (false, false) < g.value₁ P v (true, false) ∧
      g.value₁ P v (true, false) = g.value₁ P v (false, true) ∧
      g.value₁ P v (true, false) < g.value₁ P v (true, true) := by
  have e : ∀ m, g.value₁ P v m = levelL P.η (phases P.ωr g.morning g.day v g.morning
      (low2 P (g.choice .ada m true) (g.choice .ben m true)) 0
      (low2 P (g.worth .ada m true) (g.worth .ben m true))) := fun m => by
    rw [value₁_eq hg hP, phases, sub_self, stayExp_zero]
    simp [later, expFactor]
  have hlt : ∀ {m m' : Bool × Bool}, m.1 ≤ m'.1 → m.2 ≤ m'.2 → m ≠ m' →
      g.value₁ P v m < g.value₁ P v m' := fun {m m'} h1 h2 hne => by
    rw [e, e]
    refine levelL_lt hP.η_pos (phases_pos hP.ω_pos hmorning le_rfl hday
      (low2_pos P (choice_pos _ _ _) (choice_pos _ _ _)).le le_rfl
      (low2_pos P (worth_pos _ _ _) (worth_pos _ _ _)) hv) ?_
    refine phases_lt hP.ω_pos hmorning le_rfl le_rfl hday (low2_le hP (choice_pos _ _ _)
      (choice_pos _ _ _) (choice_le .ada true h1) (choice_le .ben true h2)) le_rfl
      (fun h => absurd h (lt_irrefl _)) ?_
    refine low2_lt hP (worth_pos _ _ _) (worth_pos _ _ _) (worth_le .ada true h1).1
      (worth_le .ben true h2).1 ?_
    by_cases h3 : m.1 = m'.1
    · exact Or.inr ((worth_le .ben true h2).2 fun h4 => hne (Prod.ext h3 h4))
    · exact Or.inl ((worth_le .ada true h1).2 h3)
  refine ⟨hlt (by decide) (by decide) (by decide), ?_, hlt (by decide) (by decide) (by decide)⟩
  have hab : Who.ada ≠ Who.ben := by decide
  rw [e, e, choice_swap hab, choice_swap hab.symm, worth_swap hab, worth_swap hab.symm,
    low2_comm P (g.choice .ben _ _) _, low2_comm P (g.worth .ben _ _) _]

/-- **The day and the way: still, the more robots on the ramp, the better**, for all parameters. The
way does not see the ramp.

* `g`, `hg`: the street, with numbers that fit the story (`g` implicit)
* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `v`, `hv`: the value at the evening, not negative (`v` implicit)
* `hmorning`, `hday`: the day begins when Ada can be at the stop or later, and it takes time

The result: nobody on the ramp is worst, one robot better, no matter which, and both are best. -/
theorem order_two (hg : g.Ok) (hP : Fits P) {v : ℝ} (hv : 0 ≤ v)
    (hmorning : g.arrive (false, false) g.far ≤ g.morning) (hday : 0 < g.day) :
    g.value₂ P v (false, false) < g.value₂ P v (true, false) ∧
      g.value₂ P v (true, false) = g.value₂ P v (false, true) ∧
      g.value₂ P v (true, false) < g.value₂ P v (true, true) := by
  have h0 := (arrive_le hg hg.far_nonneg).1
  have hlt : ∀ {m m' : Bool × Bool}, m.1 ≤ m'.1 → m.2 ≤ m'.2 → m ≠ m' →
      g.value₂ P v m < g.value₂ P v m' := fun h1 h2 hne => by
    rw [value₂_eq hg hP, value₂_eq hg hP]
    exact levelL_lt hP.η_pos (lowForm_pos hP hv _ h0 hmorning hday zero_le_one le_rfl)
      (lowForm_lt hP v h1 h2 hne h0 hmorning hday zero_le_one le_rfl)
  refine ⟨hlt (by decide) (by decide) (by decide), ?_, hlt (by decide) (by decide) (by decide)⟩
  rw [value₂_eq hg hP, value₂_eq hg hP, lowForm_swap]

/-- **All three levels: one robot on the ramp is better than none**, wherever Ada is and for all
parameters, because one robot does not hold her up.

* `g`, `hg`: the street, with numbers that fit the story (`g` implicit)
* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `v`, `hv`: the value at the evening, not negative (`v` implicit)
* `x`, `hx`: Ada's distance from the ramp, not negative (`x` implicit)
* `hmorning`, `hday`: she is at the stop before the day begins, and the day takes time
* `m`, `h1`, `h2`: a joint action with exactly one robot on the ramp (`m` implicit)

The result is a strict inequality. -/
theorem order_some (hg : g.Ok) (hP : Fits P) {v : ℝ} (hv : 0 ≤ v) {x : ℝ} (hx : 0 ≤ x)
    (hmorning : g.arrive (false, false) x ≤ g.morning) (hday : 0 < g.day) {m : Bool × Bool}
    (h1 : m ≠ (false, false)) (h2 : m ≠ (true, true)) :
    g.value₃ P v x (false, false) < g.value₃ P v x m := by
  have h0 := (arrive_le hg hx).1
  have h3 := inTime_mem hg (g.arrive (false, false) x)
  rw [value₃_eq hg hP, value₃_eq hg hP, arrive_free hg h2 hx]
  exact levelL_lt hP.η_pos (lowForm_pos hP hv _ h0 hmorning hday h3.1 h3.2)
    (lowForm_lt hP v (Bool.false_le _) (Bool.false_le _) h1.symm h0 hmorning hday h3.1 h3.2)

/-- **All three levels, Ada near the ramp: both robots on the ramp is the worst of the four joint
actions, one of them on the ramp is best, no matter which**, for all parameters.

* `g`, `hg`: the street, with numbers that fit the story (`g` implicit)
* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `v`, `hv`: the value at the evening, not negative (`v` implicit)
* `x`, `hx`: Ada's distance from the ramp, not negative (`x` implicit)
* `hfree`: with a free ramp she is in time for the minibus
* `hblock`: with a blocked one the chance for it is at most one half
* `hmorning`, `hday`: she is at the stop before the day begins, and the day takes time
* `hN`, `hM`: there are at least ten things to do in town, and four more than in the quarter

The result has three parts. -/
theorem order_near (hg : g.Ok) (hP : Fits P) {v : ℝ} (hv : 0 ≤ v) {x : ℝ} (hx : 0 ≤ x)
    (hfree : g.inTime (g.arrive (false, false) x) = 1)
    (hblock : g.inTime (g.arrive (true, true) x) ≤ 1 / 2)
    (hmorning : g.arrive (true, true) x ≤ g.morning) (hday : 0 < g.day) (hN : 10 ≤ g.town)
    (hM : g.quarter + 4 ≤ g.town) :
    g.value₃ P v x (true, true) < g.value₃ P v x (false, false) ∧
      g.value₃ P v x (false, false) < g.value₃ P v x (true, false) ∧
      g.value₃ P v x (true, false) = g.value₃ P v x (false, true) := by
  obtain ⟨h0, h1⟩ := arrive_le hg hx
  have e : ∀ {m : Bool × Bool}, m ≠ (true, true) → g.value₃ P v x m =
      levelL P.η (g.lowForm P v m (g.arrive (false, false) x) 1) := fun hm => by
    rw [value₃_eq hg hP, arrive_free hg hm hx, hfree]
  refine ⟨?_, ?_, ?_⟩
  · rw [e (m := (false, false)) (by decide), value₃_eq hg hP]
    exact levelL_lt hP.η_pos (lowForm_pos hP hv _ h0 (h1.trans hmorning) hday zero_le_one le_rfl)
      (lowForm_blocked hP v h0 h1 hmorning hday (inTime_mem hg _).1 hblock hN hM)
  · rw [e (m := (false, false)) (by decide), e (m := (true, false)) (by decide)]
    exact levelL_lt hP.η_pos (lowForm_pos hP hv _ h0 (h1.trans hmorning) hday zero_le_one le_rfl)
      (lowForm_lt hP v (by decide) (by decide) (by decide) h0 (h1.trans hmorning) hday zero_le_one
        le_rfl)
  · rw [e (m := (true, false)) (by decide), e (m := (false, true)) (by decide), lowForm_swap]

/-- **All three levels, Ada far from the ramp**: the robots are gone when she comes, and both robots
on the ramp is the best of the four joint actions again, for all parameters and whatever the chance
to be in time for the minibus is.

* `g`, `hg`: the street, with numbers that fit the story (`g` implicit)
* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `v`, `hv`: the value at the evening, not negative (`v` implicit)
* `x`, `hx`: Ada's distance from the ramp, not negative (`x` implicit)
* `hfar`: she needs at least as long to the ramp as the robots wait
* `hmorning`, `hday`: she is at the stop before the day begins, and the day takes time
* `m`, `hm`: any other joint action (`m` implicit)

The result is a strict inequality. -/
theorem order_far (hg : g.Ok) (hP : Fits P) {v : ℝ} (hv : 0 ≤ v) {x : ℝ} (hx : 0 ≤ x)
    (hfar : g.speed * g.leave ≤ x) (hmorning : g.arrive (false, false) x ≤ g.morning)
    (hday : 0 < g.day) {m : Bool × Bool} (hm : m ≠ (true, true)) :
    g.value₃ P v x m < g.value₃ P v x (true, true) := by
  have h1 : g.arrive (true, true) x = g.arrive (false, false) x := by
    rw [arrive_eq hg _ hx, arrive_eq hg _ hx, ite_eq_left rfl, ite_eq_right (by simp),
      max_eq_left ((le_div_iff₀' hg.speed_pos).2 hfar)]
  obtain ⟨h2, h3⟩ := inTime_mem hg (g.arrive (false, false) x)
  have h0 := (arrive_le hg hx).1
  rw [value₃_eq hg hP, value₃_eq hg hP, arrive_free hg hm hx, h1]
  exact levelL_lt hP.η_pos (lowForm_pos hP hv _ h0 hmorning hday h2 h3)
    (lowForm_lt hP v (Bool.le_true _) (Bool.le_true _) hm h0 hmorning hday h2 h3)

/-- **All three levels, Ada unsure to be in time even with a free ramp**: if one robot waits on the
ramp, it is better that it is the one with her parcel than the one with Ben's, for all parameters.

* `g`, `hg`: the street, with numbers that fit the story (`g` implicit)
* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `v`, `hv`: the value at the evening, not negative (`v` implicit)
* `x`, `hx`: Ada's distance from the ramp, not negative (`x` implicit)
* `hlate`: the chance to be in time is smaller than 1
* `hmorning`, `hday`: she is at the stop before the day begins, and the day takes time
* `hM`: there is more to do in town than in the quarter, by more than two things

The result is a strict inequality. -/
theorem order_unsure (hg : g.Ok) (hP : Fits P) {v : ℝ} (hv : 0 ≤ v) {x : ℝ} (hx : 0 ≤ x)
    (hlate : g.inTime (g.arrive (false, false) x) < 1)
    (hmorning : g.arrive (false, false) x ≤ g.morning) (hday : 0 < g.day)
    (hM : g.quarter + 2 < g.town) :
    g.value₃ P v x (false, true) < g.value₃ P v x (true, false) := by
  have h0 := (arrive_le hg hx).1
  have h2 := inTime_mem hg (g.arrive (false, false) x)
  rw [value₃_eq hg hP, value₃_eq hg hP, arrive_free hg (m := (false, true)) (by decide) hx,
    arrive_free hg (m := (true, false)) (by decide) hx]
  exact levelL_lt hP.η_pos (lowForm_pos hP hv _ h0 hmorning hday h2.1 h2.2)
    (lowForm_unsure hP v h0 hmorning hday h2.1 hlate hM)

/-- **Where the levels agree**: unless both robots wait on the ramp, the model without the crossing
says what the one with the crossing says, for Ada at the distance that the way assumes.

* `g`, `hg`: the street, with numbers that fit the story (`g` implicit)
* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `v`: the value at the evening
* `hfree`: with a free ramp Ada is in time for the minibus
* `m`, `hm`: a joint action, not both on the ramp (`m` implicit)

The result is an equality. -/
theorem value₃_eq_value₂ (hg : g.Ok) (hP : Fits P) (v : ℝ)
    (hfree : g.inTime (g.arrive (false, false) g.far) = 1) {m : Bool × Bool}
    (hm : m ≠ (true, true)) : g.value₃ P v g.far m = g.value₂ P v m := by
  rw [value₃_eq hg hP, value₂_eq hg hP, arrive_free hg hm hg.far_nonneg, hfree]

end Street

end Ramp

end SafeAgents

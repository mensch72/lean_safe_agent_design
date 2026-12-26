import SafeAgents.Power.Metrics

/-!
# Trial: the distance of two finite laws, and one step of an error bound (plan task 8.2)

The tools of `Trial/Analyst/Misspec.lean`.

* `FinDist.Near ε d d'`: no integrand with values in `[0, R]` has expectations under `d` and `d'`
  that differ by more than `ε R`; `FinDist.tv`: the total variation distance, which gives `Near`
  (`FinDist.near_of_tv`).
* `near_step`: the one-step inequality.  If the integrands of two models differ by at most `c`
  along a map and lie in `[0, q]`, their expectations differ by at most `c + ε (q - c)`.  The
  factor `q - c` in place of `q` is what makes the bound of the next file sharp.
* `errBound q ε n`: the number that this inequality gives after `n` events, with its closed forms:
  the geometric sum `q ε ∑_{i<n} (q (1 - ε))^i`, `1 - (1 - ε)^n` without discounting, and the upper
  bounds `n q ε` (horizon) and `q ε / (1 - q)` (discounting).

`K` always names the scalars, a linearly ordered field.
-/

namespace SafeAgents

variable {K α β : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **two finite laws are near**: for every bound `R ≥ 0` and every integrand with values in
`[0, R]` the two expectations differ by at most `ε R`.  For laws of equal mass this says that the
total variation distance is at most `ε`.

* `[Field K]`, `[LinearOrder K]`: `K` is a field; `K` is linearly ordered
* `K`, `α`: the scalars and the points
* `ε`: the tolerance
* `d`, `d'`: the two laws

The result is a proposition. -/
def FinDist.Near (ε : K) (d d' : FinDist K α) : Prop :=
  ∀ (R : K) (f : α → K), 0 ≤ R → (∀ a, 0 ≤ f a ∧ f a ≤ R) → |d.expect f - d'.expect f| ≤ ε * R

/-- **the total variation distance** of two finite laws: half the sum, over the points of the
two lists, of the differences of the weights.

* `[Field K]`, `[LinearOrder K]`, `[DecidableEq α]`: `K` is a field; `K` is linearly ordered;
  equality in `α` can be decided
* `K`, `α`: the scalars and the points; `[DecidableEq α]`: points are compared
* `d`, `d'`: the two laws

The result is a scalar, computed from the lists. -/
def FinDist.tv [DecidableEq α] (d d' : FinDist K α) : K :=
  (∑ a ∈ (d.points ++ d'.points).toFinset, |d.weight a - d'.weight a|) / 2

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- an expectation as a sum over any finite set that contains the points of the list

* `[Field K]`, `[DecidableEq α]`: `K` is a field; equality in `α` can be decided
* `hs`: `∀ a ∈ d.points, a ∈ s`
* `K`, `α`: the scalars and the points; `[DecidableEq α]`: points are compared
* `d`: the law
* `s`: the finite set, with `hs`: it contains the points of `d`
* `f`: the integrand

The result is `d.expect f = ∑ a ∈ s, d.weight a * f a`. -/
theorem FinDist.expect_eq_sum_weight [DecidableEq α] (d : FinDist K α) (s : Finset α)
    (hs : ∀ a ∈ d.points, a ∈ s) (f : α → K) : d.expect f = ∑ a ∈ s, d.weight a * f a := by
  rw [← FinDist.expect_toFinsupp]
  unfold Meas.expect
  rw [Finsupp.sum_of_support_subset d.toFinsupp (s := s) (fun a ha => ?_) _ (by simp)]
  · simp only [FinDist.toFinsupp_apply, smul_eq_mul]
  · by_contra h
    exact Finsupp.mem_support_iff.1 ha (by
      rw [FinDist.toFinsupp_apply, d.weight_eq_zero_of_not_mem_points a fun h' => h (hs a h')])

/-- **the total variation distance bounds every integrand**: laws of equal mass whose total
variation distance is at most `ε` are `ε`-near.

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq α]`: `K` is a field; `K`
  is linearly ordered; sums and products in `K` respect the order strictly; equality in `α` can be
  decided
* `hm`, `h`: `d.mass = d'.mass`; `d.tv d' ≤ ε`
* `K`, `α`: the scalars and the points; `[DecidableEq α]`: points are compared
* `d`, `d'`: the two laws, with `hm`: they have the same mass
* `ε`: the tolerance, with `h`: `d.tv d' ≤ ε`

The result is `FinDist.Near ε d d'`. -/
theorem FinDist.near_of_tv [DecidableEq α] {d d' : FinDist K α} (hm : d.mass = d'.mass) {ε : K}
    (h : d.tv d' ≤ ε) : FinDist.Near ε d d' := by
  intro R f hR hf
  have h1 := d.expect_eq_sum_weight (d.points ++ d'.points).toFinset fun a ha => by simp [ha]
  have h2 := d'.expect_eq_sum_weight (d.points ++ d'.points).toFinset fun a ha => by simp [ha]
  have hmass : ∑ a ∈ (d.points ++ d'.points).toFinset, (d.weight a - d'.weight a) = 0 := by
    rw [FinDist.mass_eq_expect, FinDist.mass_eq_expect, h1, h2] at hm
    simpa [Finset.sum_sub_distrib, sub_eq_zero] using hm
  have e : d.expect f - d'.expect f
      = ∑ a ∈ (d.points ++ d'.points).toFinset, (d.weight a - d'.weight a) * (f a - R / 2) := by
    have h3 : ∑ a ∈ (d.points ++ d'.points).toFinset, (d.weight a - d'.weight a) * (f a - R / 2)
        = ∑ a ∈ (d.points ++ d'.points).toFinset, (d.weight a * f a - d'.weight a * f a)
          - (∑ a ∈ (d.points ++ d'.points).toFinset, (d.weight a - d'.weight a)) * (R / 2) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [h3, hmass, h1, h2, Finset.sum_sub_distrib]
    ring
  rw [e]
  calc _ ≤ ∑ a ∈ (d.points ++ d'.points).toFinset,
        |(d.weight a - d'.weight a) * (f a - R / 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ (d.points ++ d'.points).toFinset, |d.weight a - d'.weight a| * (R / 2) :=
        Finset.sum_le_sum fun a _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (abs_le.2 ⟨by linarith [(hf a).1], by linarith [(hf a).2]⟩) (abs_nonneg _)
    _ = d.tv d' * R := by
        rw [← Finset.sum_mul]
        unfold FinDist.tv
        ring
    _ ≤ ε * R := mul_le_mul_of_nonneg_right h hR

/-- the expectation is monotone in the integrand on the charged points

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a field; `K` is linearly
  ordered; sums and products in `K` respect the order strictly
* `hd`, `h`: `d.NonNeg`; `∀ (a : α), d.Charges a → f a ≤ g a`
* `K`, `α`: the scalars and the points
* `d`: the law, with `hd`: its weights are non-negative
* `f`, `g`: the integrands, with `h`: `f a ≤ g a` at every charged point

The result is `d.expect f ≤ d.expect g`. -/
theorem FinDist.expect_mono_charges {d : FinDist K α} (hd : d.NonNeg) {f g : α → K}
    (h : ∀ a, d.Charges a → f a ≤ g a) : d.expect f ≤ d.expect g := by
  rw [← FinDist.expect_toFinsupp, ← FinDist.expect_toFinsupp]
  exact Meas.expect_mono hd.toFinsupp fun a ha => h a (FinDist.charges_of_mem_support ha)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- a constant comes out of the expectation under a law of mass one

* `[Field K]`: `K` is a field
* `hd`: `d.mass = 1`
* `K`, `α`: the scalars and the points
* `d`: the law, with `hd`: its mass is one
* `f`: the integrand
* `c`: the constant

The result is `d.expect (fun a => f a + c) = d.expect f + c`. -/
theorem FinDist.expect_add_const {d : FinDist K α} (hd : d.mass = 1) (f : α → K) (c : K) :
    d.expect (fun a => f a + c) = d.expect f + c := by
  have h : d.expect (fun _ => c) = c := by
    have := expect_mul_left d.toFinsupp c fun _ => (1 : K)
    simp only [mul_one, FinDist.expect_toFinsupp] at this
    rw [this, ← FinDist.mass_eq_expect, hd, mul_one]
  rw [FinDist.expect_add_fun, h]

/-- **one step of the error bound**: `d` is a law of reality, `d'` the law of the model, near the
image of `d`; the two integrands lie in `[0, q]` and differ by at most `c` along the map.  Then
the expectations differ by at most `c + ε (q - c)`: an error `c` that is there already leaves
only the range `q - c` to the new error `ε`.

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a field; `K` is linearly
  ordered; sums and products in `K` respect the order strictly
* `hd`, `hd'`, `hcq`, `hu`: `d.IsProb`; `d'.IsProb`; `c ≤ q`; `∀ (a : α), d.Charges a → 0 ≤ u a ∧ u
  a ≤ q`
* `hu'`, `huu`: `∀ (b : β), d'.Charges b → 0 ≤ u' b ∧ u' b ≤ q`; `∀ (a : α), d.Charges a → |u' (p a)
  - u a| ≤ c`
* `K`, `α`, `β`: the scalars, the points of reality and those of the model
* `d`, `d'`: the two laws, with `hd`, `hd'`: both are probability laws
* `p`: the map from the points of reality to those of the model
* `ε`, `hnear`: the tolerance, and that the image of `d` is `ε`-near `d'`
* `q`: the bound on both integrands
* `c`: the bound on their difference, with `hcq`: `c ≤ q`
* `u`, `u'`: the integrands, with `hu`, `hu'`: they lie in `[0, q]` at the charged points, and
  `huu`: they differ by at most `c` along `p`

The result is `|d'.expect u' - d.expect u| ≤ c + ε * (q - c)`. -/
theorem near_step {d : FinDist K α} {d' : FinDist K β} (p : α → β) (hd : d.IsProb)
    (hd' : d'.IsProb) {ε q c : K} (hnear : FinDist.Near ε (d.map p) d') (hcq : c ≤ q)
    {u : α → K} {u' : β → K} (hu : ∀ a, d.Charges a → 0 ≤ u a ∧ u a ≤ q)
    (hu' : ∀ b, d'.Charges b → 0 ≤ u' b ∧ u' b ≤ q)
    (huu : ∀ a, d.Charges a → |u' (p a) - u a| ≤ c) :
    |d'.expect u' - d.expect u| ≤ c + ε * (q - c) := by
  have hR : 0 ≤ q - c := sub_nonneg.2 hcq
  rw [abs_le]
  constructor
  · have h0 : ∀ b, 0 ≤ max 0 (min (u' b) (q - c)) ∧ max 0 (min (u' b) (q - c)) ≤ q - c :=
      fun b => ⟨le_max_left _ _, max_le hR (min_le_right _ _)⟩
    have h1 : d.expect u ≤ d.expect (fun a => max 0 (min (u' (p a)) (q - c))) + c := by
      rw [← FinDist.expect_add_const hd.2]
      refine FinDist.expect_mono_charges hd.1 fun a ha => ?_
      have h2 := abs_le.1 (huu a ha)
      have h3 := hu a ha
      rcases le_total (u' (p a)) (q - c) with h | h
      · rw [min_eq_left h]
        linarith [le_max_right 0 (u' (p a))]
      · rw [min_eq_right h]
        linarith [le_max_right 0 (q - c)]
    have h2 : d'.expect (fun b => max 0 (min (u' b) (q - c))) ≤ d'.expect u' :=
      FinDist.expect_mono_charges hd'.1 fun b hb => max_le (hu' b hb).1 (min_le_left _ _)
    have h3 := (abs_le.1 (hnear _ _ hR h0)).2
    rw [FinDist.expect_map] at h3
    linarith
  · have h0 : ∀ b, 0 ≤ max 0 (min (u' b) q - c) ∧ max 0 (min (u' b) q - c) ≤ q - c :=
      fun b => ⟨le_max_left _ _, max_le hR (by linarith [min_le_right (u' b) q])⟩
    have h1 : d.expect (fun a => max 0 (min (u' (p a)) q - c)) ≤ d.expect u :=
      FinDist.expect_mono_charges hd.1 fun a ha => max_le (hu a ha).1 (by
        linarith [(abs_le.1 (huu a ha)).2, min_le_left (u' (p a)) q])
    have h2 : d'.expect u' ≤ d'.expect (fun b => max 0 (min (u' b) q - c)) + c := by
      rw [← FinDist.expect_add_const hd'.2]
      refine FinDist.expect_mono_charges hd'.1 fun b hb => ?_
      rw [min_eq_left (hu' b hb).2]
      linarith [le_max_right 0 (u' b - c)]
    have h3 := (abs_le.1 (hnear _ _ hR h0)).1
    rw [FinDist.expect_map] at h3
    linarith

/-! ### The bound after `n` events -/

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **the error bound after `n` events**: `b₀ = 0`, `b_{n+1} = q (ε + (1 - ε) b_n)`.  It is the
probability-like number "a discounted deviation has happened within `n` events", if at every event
a deviation happens with probability `ε` and every event is discounted by `q`.

* `[Field K]`: `K` is a field
* `K`: the scalars
* `q`: the bound on the weight of a move (the discount factor of one event; 1 without)
* `ε`: the misspecification per event

The result is a function of the number `n` of events. -/
def errBound (q ε : K) : ℕ → K
  | 0 => 0
  | n + 1 => q * (ε + (1 - ε) * errBound q ε n)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- the bound as a geometric sum

* `[Field K]`: `K` is a field
* `K`: the scalars
* `q`, `ε`: the discount factor and the misspecification per event
* `n`: the number of events

The result is `errBound q ε n = q * ε * ∑ i ∈ range n, (q * (1 - ε)) ^ i`. -/
theorem errBound_eq_sum (q ε : K) (n : ℕ) :
    errBound q ε n = q * ε * ∑ i ∈ Finset.range n, (q * (1 - ε)) ^ i := by
  induction n with
  | zero => simp [errBound]
  | succ n ih =>
    rw [errBound, ih, Finset.sum_range_succ']
    simp only [pow_succ, ← Finset.sum_mul]
    ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- without discounting the bound is the probability of at least one deviation in `n` events

* `[Field K]`: `K` is a field
* `K`: the scalars
* `ε`: the misspecification per event
* `n`: the number of events

The result is `errBound 1 ε n = 1 - (1 - ε) ^ n`. -/
theorem errBound_one (ε : K) (n : ℕ) : errBound 1 ε n = 1 - (1 - ε) ^ n := by
  induction n with
  | zero => simp [errBound]
  | succ n ih =>
    rw [errBound, ih, pow_succ]
    ring

/-- the bound lies in `[0, 1]`

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a field; `K` is linearly
  ordered; sums and products in `K` respect the order strictly
* `hq0`, `hq1`, `hε0`, `hε1`: `0 ≤ q`; `q ≤ 1`; `0 ≤ ε`; `ε ≤ 1`
* `K`: the scalars
* `q`, `ε`: the discount factor and the misspecification per event, with `hq0`, `hq1`, `hε0`,
  `hε1`: both lie in `[0, 1]`
* `n`: the number of events

The result is `0 ≤ errBound q ε n ∧ errBound q ε n ≤ 1`. -/
theorem errBound_mem {q ε : K} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (n : ℕ) :
    0 ≤ errBound q ε n ∧ errBound q ε n ≤ 1 := by
  induction n with
  | zero => simp [errBound]
  | succ n ih =>
    have h1 : (1 - ε) * errBound q ε n ≤ 1 - ε :=
      mul_le_of_le_one_right (sub_nonneg.2 hε1) ih.2
    have h0 : 0 ≤ (1 - ε) * errBound q ε n := mul_nonneg (sub_nonneg.2 hε1) ih.1
    exact ⟨mul_nonneg hq0 (by linarith),
      (mul_le_of_le_one_left (by linarith) hq1).trans (by linarith)⟩

/-- **the bound with a horizon**: at most `n q ε`

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a field; `K` is linearly
  ordered; sums and products in `K` respect the order strictly
* `hq0`, `hq1`, `hε0`, `hε1`: `0 ≤ q`; `q ≤ 1`; `0 ≤ ε`; `ε ≤ 1`
* `K`: the scalars
* `q`, `ε`: the discount factor and the misspecification per event, with `hq0`, `hq1`, `hε0`,
  `hε1`: both lie in `[0, 1]`
* `n`: the number of events

The result is `errBound q ε n ≤ n * (q * ε)`. -/
theorem errBound_le_mul {q ε : K} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (n : ℕ) : errBound q ε n ≤ n * (q * ε) := by
  induction n with
  | zero => simp [errBound]
  | succ n ih =>
    have hb := (errBound_mem hq0 hq1 hε0 hε1 n).1
    have h1 : (1 - ε) * errBound q ε n ≤ errBound q ε n :=
      mul_le_of_le_one_left hb (by linarith)
    have h2 : q * ((1 - ε) * errBound q ε n) ≤ errBound q ε n :=
      (mul_le_of_le_one_left (mul_nonneg (sub_nonneg.2 hε1) hb) hq1).trans h1
    rw [errBound, Nat.cast_succ]
    linarith

/-- **the bound with discounting**: at most `q ε / (1 - q)`, whatever the number of events

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a field; `K` is linearly
  ordered; sums and products in `K` respect the order strictly
* `hq0`, `hq1`, `hε0`, `hε1`: `0 ≤ q`; `q < 1`; `0 ≤ ε`; `ε ≤ 1`
* `K`: the scalars
* `q`, `ε`: the discount factor and the misspecification per event, with `hq0`, `hq1`: `q` lies
  in `[0, 1)`, and `hε0`, `hε1`: `ε` lies in `[0, 1]`
* `n`: the number of events

The result is `errBound q ε n ≤ q * ε / (1 - q)`. -/
theorem errBound_le_disc {q ε : K} (hq0 : 0 ≤ q) (hq1 : q < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (n : ℕ) : errBound q ε n ≤ q * ε / (1 - q) := by
  have hq : 0 < 1 - q := sub_pos.2 hq1
  induction n with
  | zero => exact div_nonneg (mul_nonneg hq0 hε0) hq.le
  | succ n ih =>
    have hb := (errBound_mem hq0 hq1.le hε0 hε1 n).1
    rw [le_div_iff₀ hq] at ih ⊢
    have h1 : (1 - ε) * errBound q ε n ≤ errBound q ε n :=
      mul_le_of_le_one_left hb (by linarith)
    have h2 : q * ((1 - ε) * errBound q ε n * (1 - q)) ≤ q * (q * ε) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h1 hq.le).trans ih) hq0
    rw [errBound]
    linarith

/-- powers of two numbers of `[0, 1]` that differ by at most `c` differ by at most `1 - (1 - c)^ζ`

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a field; `K` is linearly
  ordered; sums and products in `K` respect the order strictly
* `hb`, `hab`, `ha`, `h`: `0 ≤ b`; `b ≤ a`; `a ≤ 1`; `a - b ≤ c`
* `hc`: `c ≤ 1`
* `K`: the scalars
* `a`, `b`: the two numbers, with `hb`, `hab`, `ha`: `0 ≤ b ≤ a ≤ 1`
* `c`: the bound on the difference, with `h`: `a - b ≤ c`, and `hc`: `c ≤ 1`
* `ζ`: the exponent

The result is `a ^ ζ - b ^ ζ ≤ 1 - (1 - c) ^ ζ`. -/
theorem pow_sub_pow_le_errBound {a b c : K} (hb : 0 ≤ b) (hab : b ≤ a) (ha : a ≤ 1)
    (h : a - b ≤ c) (hc : c ≤ 1) (ζ : ℕ) : a ^ ζ - b ^ ζ ≤ 1 - (1 - c) ^ ζ := by
  induction ζ with
  | zero => simp
  | succ n ih =>
    have h1 : 0 ≤ (a - b) * (1 - a ^ n) :=
      mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 (pow_le_one₀ (hb.trans hab) ha))
    have h2 : 0 ≤ (1 - a) * (a ^ n - b ^ n) :=
      mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 (pow_le_pow_left₀ hb hab n))
    have h3 : 0 ≤ (1 - (a - b)) * (1 - (1 - c) ^ n - (a ^ n - b ^ n)) :=
      mul_nonneg (by linarith) (sub_nonneg.2 ih)
    have h4 : 0 ≤ (c - (a - b)) * (1 - c) ^ n :=
      mul_nonneg (sub_nonneg.2 h) (pow_nonneg (sub_nonneg.2 hc) n)
    rw [pow_succ, pow_succ, pow_succ]
    linear_combination h1 + h2 + h3 + h4

end SafeAgents

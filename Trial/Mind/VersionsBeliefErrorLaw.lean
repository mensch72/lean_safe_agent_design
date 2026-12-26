import SafeAgents.Mind.InferenceRealInfo

/-!
# How much an entropy changes when a law changes a little

Two laws are `apart` by the sum, over all points, of the difference of their weights: 0 if they are
the same, 2 if nothing is possible under both.  This file has the facts about it that the bounds on
wrong beliefs use.

* A mean of a function that is at most `C` changes by at most `C` times the distance
  (`expect_sub_le`).
* What is perceived differs by at most as much as the beliefs about the state (`apart_bind_le`).
* For an entropy there is no such bound with a constant, but there is one with the function
  `slack`, which is a constant times the distance `t` minus `t * log t` (`entropy_sub_le`).  This
  function grows (`slack_mono`), tends to 0 at 0, and its mean is at most its value at the mean
  (`slack_mean`).
-/

namespace SafeAgents

namespace Mind

namespace BeliefError

variable {Y Ω : Type}

/-- How far two laws are apart: the sum over all points of the difference of their weights.

* `Y`: the points
* `p`, `q`: the two laws

The result is a number; for probabilities it is between 0 and 2. -/
noncomputable def apart (p q : Meas ℝ Y) : ℝ := (p - q : Y →₀ ℝ).sum fun _ w => |w|

/-- The distance as a sum over all points, if they are finitely many.

* `Y`: the points
* `[Fintype Y]`: there are finitely many points
* `p`, `q`: the two laws

The result is the equation. -/
theorem apart_eq_sum [Fintype Y] (p q : Meas ℝ Y) : apart p q = ∑ y, |p y - q y| := by
  rw [apart, Finsupp.sum_fintype _ _ fun _ => abs_zero]; rfl

/-- The distance is not negative.

* `Y`: the points
* `p`, `q`: the two laws

The result is the inequality. -/
theorem apart_nonneg (p q : Meas ℝ Y) : 0 ≤ apart p q :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The distance of two probabilities is at most 2.

* `Y`: the points
* `p`, `q`: the two laws
* `hp`, `hq`: the hypotheses that they are probabilities

The result is the inequality. -/
theorem apart_le_two {p q : Meas ℝ Y} (hp : Meas.IsProb p) (hq : Meas.IsProb q) :
    apart p q ≤ 2 := by
  classical
  have h : apart p q ≤ ∑ y ∈ p.support ∪ q.support, (p y + q y) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg Finsupp.support_sub
      fun _ _ _ => abs_nonneg _) (Finset.sum_le_sum fun y _ => ?_)
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hp.1 y), abs_of_nonneg (hq.1 y)])
  refine h.trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib,
    ← Finset.sum_subset Finset.subset_union_left fun y _ hy => Finsupp.notMem_support_iff.1 hy,
    ← Finset.sum_subset Finset.subset_union_right fun y _ hy => Finsupp.notMem_support_iff.1 hy]
  have h1 : ∑ y ∈ p.support, p y = 1 := hp.2
  have h2 : ∑ y ∈ q.support, q y = 1 := hq.2
  rw [h1, h2]; norm_num

/-- The difference of two means as one sum over the differences of the weights.

* `Y`: the points
* `p`, `q`: the two laws
* `f`: the function

The result is the equation. -/
theorem expect_sub (p q : Meas ℝ Y) (f : Y → ℝ) :
    Meas.expect p f - Meas.expect q f = (p - q : Y →₀ ℝ).sum fun y w => w * f y :=
  (Finsupp.sum_sub_index fun y a b => sub_mul a b (f y)).symm

/-- **A mean changes by at most a constant times the distance.**

* `Y`: the points
* `p`, `q`: the two laws
* `f`: the function
* `C`, `hC`: the constant, and the hypothesis that the function is at most `C` in absolute value at
  every point that one of the laws charges

The result is the inequality. -/
theorem expect_sub_le (p q : Meas ℝ Y) (f : Y → ℝ) {C : ℝ}
    (hC : ∀ y, p y ≠ 0 ∨ q y ≠ 0 → |f y| ≤ C) :
    |Meas.expect p f - Meas.expect q f| ≤ C * apart p q := by
  rw [expect_sub, apart, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy => ?_)
  rw [abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right (hC y ?_) (abs_nonneg _)
  by_contra h
  push Not at h
  exact Finsupp.mem_support_iff.1 hy (by rw [Finsupp.sub_apply, h.1, h.2, sub_zero])

/-- **What is perceived differs by at most as much as the beliefs about the state.**

* `Y`, `Ω`: the points and what is perceived
* `[Fintype Ω]`: only finitely many things can be perceived
* `p`, `q`: the two beliefs
* `κ`: the law of what is perceived, in each state
* `hκ`: the hypothesis that it is a probability in every state that one of the beliefs charges

The result is the inequality between the distances. -/
theorem apart_bind_le [Fintype Ω] (p q : Meas ℝ Y) (κ : Y → Meas ℝ Ω)
    (hκ : ∀ y, p y ≠ 0 ∨ q y ≠ 0 → Meas.IsProb (κ y)) :
    apart (p.bind κ) (q.bind κ) ≤ apart p q := by
  have hb : ∀ (r : Meas ℝ Y) ω, (r.bind κ) ω = Meas.expect r fun y => κ y ω := fun r ω => by
    rw [Meas.bind_apply]
  have h : ∀ ω, |(p.bind κ) ω - (q.bind κ) ω|
      ≤ ∑ y ∈ (p - q : Y →₀ ℝ).support, |(p - q : Y →₀ ℝ) y| * κ y ω := fun ω => by
    rw [hb, hb, expect_sub]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy => le_of_eq ?_)
    rw [abs_mul, abs_of_nonneg ((hκ y ?_).1 ω)]
    by_contra h
    push Not at h
    exact Finsupp.mem_support_iff.1 hy (by rw [Finsupp.sub_apply, h.1, h.2, sub_zero])
  rw [apart_eq_sum]
  refine (Finset.sum_le_sum fun ω _ => h ω).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [← Finset.mul_sum]
  have h1 : ∑ ω, κ y ω = 1 := by
    refine Eq.trans ?_ (hκ y ?_).2
    · exact (Finsupp.sum_fintype (κ y) (fun _ w => w) fun _ => rfl).symm
    · by_contra h
      push Not at h
      exact Finsupp.mem_support_iff.1 hy (by rw [Finsupp.sub_apply, h.1, h.2, sub_zero])
  rw [h1, mul_one]

/-! ### The function `-t * log t` -/

/-- The function `-t * log t` lies below each of its tangents.

* `t`, `ht`: a point that is not negative
* `s`, `hs`: the positive point at which the tangent is taken

The result is the inequality. -/
theorem negMulLog_le_tangent {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s) :
    Real.negMulLog t ≤ s - t - t * Real.log s := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [hs.le]
  · have h := Real.log_le_sub_one_of_pos (div_pos hs ht)
    rw [Real.log_div hs.ne' ht.ne'] at h
    have h2 := mul_le_mul_of_nonneg_left h ht.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ ht.ne'] at h2
    rw [Real.negMulLog]
    linarith

/-- The function `-t * log t` rises by at most its value at the difference.

* `s`, `t`, `hs`, `h`: two points, 0 ≤ s ≤ t

The result is the inequality. -/
theorem negMulLog_rise {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) :
    Real.negMulLog t - Real.negMulLog s ≤ Real.negMulLog (t - s) := by
  have key : ∀ r, 0 ≤ r → r ≤ t → r * Real.log r ≤ r * Real.log t := fun r hr hrt => by
    rcases hr.eq_or_lt with rfl | hr
    · simp
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log hr hrt) hr.le
  have h1 := key s hs h
  have h2 := key (t - s) (sub_nonneg.2 h) (by linarith)
  simp only [Real.negMulLog]
  nlinarith

/-- The function `-t * log t` falls by at most the difference, up to 1.

* `s`, `t`, `hs`, `h`, `ht`: two points, 0 ≤ s ≤ t ≤ 1

The result is the inequality. -/
theorem negMulLog_fall {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) (ht : t ≤ 1) :
    Real.negMulLog s - Real.negMulLog t ≤ t - s := by
  rcases (hs.trans h).eq_or_lt with h0 | h0
  · have : s = 0 := le_antisymm (h.trans h0.symm.le) hs
    subst this; subst h0; simp
  · have h1 := negMulLog_le_tangent hs h0
    have h2 : Real.log t ≤ 0 := Real.log_nonpos h0.le ht
    have h3 : t * Real.log t ≤ s * Real.log t := mul_le_mul_of_nonpos_right h h2
    simp only [Real.negMulLog] at h1 ⊢
    linarith

/-- The function `-t * log t` at two points between 0 and 1.

* `s`, `t`: the points (implicit)
* `hs`, `hs1`: `s` lies between 0 and 1
* `ht`, `ht1`: `t` lies between 0 and 1

The result bounds the difference of the values by the distance `r` of the points plus
`-r * log r`. -/
theorem abs_negMulLog_sub_le {s t : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    |Real.negMulLog s - Real.negMulLog t| ≤ Real.negMulLog |s - t| + |s - t| := by
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      |Real.negMulLog b - Real.negMulLog a| ≤ Real.negMulLog (b - a) + (b - a) := by
    intro a b ha hab hb
    have h0 : 0 ≤ Real.negMulLog (b - a) :=
      Real.negMulLog_nonneg (sub_nonneg.2 hab) (by linarith)
    have h1 := negMulLog_rise ha hab
    have h2 := negMulLog_fall ha hab hb
    rw [abs_le]
    constructor <;> linarith
  rcases le_total s t with h | h
  · rw [abs_sub_comm, abs_sub_comm s t, abs_of_nonneg (sub_nonneg.2 h)]
    exact key s t hs h ht1
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact key t s ht h hs1

/-- A sum of values of `-t * log t` at the points of a finite set.

* `Ω`: what is perceived
* `[Fintype Ω]`: only finitely many things can be perceived
* `r`, `hr`: the numbers at the points, not negative

The result bounds it by the sum `s` of the numbers: `s * log m - s * log s`, with `m` points. -/
theorem sum_negMulLog_le [Fintype Ω] (r : Ω → ℝ) (hr : ∀ ω, 0 ≤ r ω) :
    ∑ ω, Real.negMulLog (r ω)
      ≤ (∑ ω, r ω) * Real.log (Fintype.card Ω) + Real.negMulLog (∑ ω, r ω) := by
  rcases (Finset.sum_nonneg fun ω (_ : ω ∈ Finset.univ) => hr ω).eq_or_lt with h | h
  · have h0 : ∀ ω, r ω = 0 := fun ω =>
      (Finset.sum_eq_zero_iff_of_nonneg fun ω _ => hr ω).1 h.symm ω (Finset.mem_univ ω)
    simp [h0]
  · set s := ∑ ω, r ω with hs
    have hm : 0 < (Fintype.card Ω : ℝ) := by
      rcases isEmpty_or_nonempty Ω with he | he
      · rw [Finset.sum_of_isEmpty] at hs; exact absurd hs h.ne'
      · exact Nat.cast_pos.2 Fintype.card_pos
    refine (Finset.sum_le_sum fun ω _ => negMulLog_le_tangent (hr ω) (div_pos h hm)).trans
      (le_of_eq ?_)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hs, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hm.ne', Real.log_div h.ne' hm.ne',
      Real.negMulLog]
    ring

/-- The entropy as a sum over all points, if they are finitely many.

* `Ω`: what is perceived
* `[Fintype Ω]`: only finitely many things can be perceived
* `p`: the law

The result is the equation. -/
theorem entropy_eq_sum [Fintype Ω] (p : Meas ℝ Ω) :
    entWith Real.log p = ∑ ω, Real.negMulLog (p ω) := by
  rw [entWith, Finsupp.sum_fintype _ _ fun _ => zero_mul _, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun ω _ => (neg_mul _ _).symm

/-- A probability on finitely many points has no weight above 1, and its weights sum to 1.

* `Ω`: what is perceived
* `[Fintype Ω]`: only finitely many things can be perceived
* `p`, `hp`: the law, and the hypothesis that it is a probability

The result is both facts. -/
theorem weights_of_isProb [Fintype Ω] {p : Meas ℝ Ω} (hp : Meas.IsProb p) :
    (∀ ω, p ω ≤ 1) ∧ ∑ ω, p ω = 1 := by
  have h : ∑ ω, p ω = 1 := by
    refine Eq.trans ?_ hp.2
    exact (Finsupp.sum_fintype p (fun _ w => w) fun _ => rfl).symm
  exact ⟨fun ω => h ▸ Finset.single_le_sum (f := fun ω => p ω) (fun ω _ => hp.1 ω)
    (Finset.mem_univ ω), h⟩

/-- An entropy is between 0 and the logarithm of the number of points.

* `Ω`: what is perceived
* `[Fintype Ω]`: only finitely many things can be perceived
* `p`, `hp`: the law, and the hypothesis that it is a probability

The result is the two inequalities. -/
theorem entropy_bounds [Fintype Ω] {p : Meas ℝ Ω} (hp : Meas.IsProb p) :
    0 ≤ entWith Real.log p ∧ entWith Real.log p ≤ Real.log (Fintype.card Ω) := by
  obtain ⟨h1, h2⟩ := weights_of_isProb hp
  rw [entropy_eq_sum]
  refine ⟨Finset.sum_nonneg fun ω _ => Real.negMulLog_nonneg (hp.1 ω) (h1 ω), ?_⟩
  have h := sum_negMulLog_le (fun ω => p ω) fun ω => hp.1 ω
  rwa [h2, one_mul, Real.negMulLog_one, add_zero] at h

/-- **The slack for entropies**: by how much an entropy can differ at most between two laws.

* `m`: the number of points
* `t`: the distance of the laws

The result is `t * (2 + log m) - t * log t`; it is 0 at 0, but steeper there than any line. -/
noncomputable def slack (m : ℕ) (t : ℝ) : ℝ := t * (2 + Real.log m) + Real.negMulLog t

/-- **Two laws that are close have entropies that are close.**

* `Ω`: what is perceived
* `[Fintype Ω]`: only finitely many things can be perceived
* `p`, `q`, `hp`, `hq`: the laws, and the hypotheses that they are probabilities

The result bounds the difference of the entropies by the slack at the distance. -/
theorem entropy_sub_le [Fintype Ω] {p q : Meas ℝ Ω} (hp : Meas.IsProb p) (hq : Meas.IsProb q) :
    |entWith Real.log p - entWith Real.log q| ≤ slack (Fintype.card Ω) (apart p q) := by
  have h1 := (weights_of_isProb hp).1
  have h2 := (weights_of_isProb hq).1
  rw [entropy_eq_sum, entropy_eq_sum, ← Finset.sum_sub_distrib]
  have h := sum_negMulLog_le (fun ω => |p ω - q ω|) fun ω => abs_nonneg _
  have h0 := apart_nonneg p q
  rw [apart_eq_sum] at h0 ⊢
  calc |∑ ω, (Real.negMulLog (p ω) - Real.negMulLog (q ω))|
      ≤ ∑ ω, (Real.negMulLog |p ω - q ω| + |p ω - q ω|) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω _ =>
          abs_negMulLog_sub_le (hp.1 ω) (h1 ω) (hq.1 ω) (h2 ω))
    _ ≤ slack (Fintype.card Ω) (∑ ω, |p ω - q ω|) := by
        rw [Finset.sum_add_distrib, slack]
        linarith

/-- The slack grows with the distance, up to the distance 2.

* `m`: the number of points
* `s`, `t`, `hs`, `h`, `ht`: two distances, 0 ≤ s ≤ t ≤ 2

The result is the inequality. -/
theorem slack_mono (m : ℕ) {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) (ht : t ≤ 2) :
    slack m s ≤ slack m t := by
  rcases (hs.trans h).eq_or_lt with h0 | h0
  · have : s = 0 := le_antisymm (h.trans h0.symm.le) hs
    rw [this, ← h0]
  · have h1 := negMulLog_le_tangent hs h0
    have h2 : Real.log t ≤ 1 := (Real.log_le_sub_one_of_pos h0).trans (by linarith)
    have h3 : 0 ≤ Real.log m := Real.log_natCast_nonneg m
    have h4 : 0 ≤ (t - s) * (1 + Real.log m - Real.log t) :=
      mul_nonneg (sub_nonneg.2 h) (by linarith)
    simp only [slack, Real.negMulLog] at h1 ⊢
    nlinarith

/-- **The mean slack is at most the slack at the mean distance.**

* `Y`: the points
* `m`: the number of points
* `d`, `hd`, `h1`: a law without negative weights and with a sum of at most 1
* `δ`, `hδ`: a distance at each point, not negative

The result is the inequality. -/
theorem slack_mean (m : ℕ) (d : FinDist ℝ Y) (hd : d.NonNeg) (h1 : d.mass ≤ 1) (δ : Y → ℝ)
    (hδ : ∀ y, 0 ≤ δ y) : (d.expect fun y => slack m (δ y)) ≤ slack m (d.expect δ) := by
  have hD : 0 ≤ d.expect δ := by
    rw [← FinDist.expect_toFinsupp]
    exact Meas.expect_nonneg hd.toFinsupp fun y _ => hδ y
  have hlin : ∀ c : ℝ, (d.expect fun y => δ y * c) = d.expect δ * c := fun c => by
    simp only [FinDist.expect, smul_eq_mul, ← mul_assoc]
    exact List.sum_map_mul_right (l := d.entries) (f := fun q => q.2 * δ q.1) (r := c)
  have key : (d.expect fun y => Real.negMulLog (δ y)) ≤ Real.negMulLog (d.expect δ) := by
    rcases hD.eq_or_lt with h0 | h0
    · rw [← h0, Real.negMulLog_zero]
      refine le_of_eq ?_
      rw [← FinDist.expect_toFinsupp] at h0 ⊢
      refine Finset.sum_eq_zero fun y hy => ?_
      have h := (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
        smul_nonneg (hd.toFinsupp y) (hδ y)).1 h0.symm y hy
      rcases smul_eq_zero.1 h with h | h
      · exact absurd h (Finsupp.mem_support_iff.1 hy)
      · simp [h]
    · set D := d.expect δ with hDdef
      have h2 : (d.expect fun y => Real.negMulLog (δ y))
          ≤ d.expect fun y => D + δ y * (-1 - Real.log D) := by
        rw [← FinDist.expect_toFinsupp, ← FinDist.expect_toFinsupp]
        exact Meas.expect_mono hd.toFinsupp fun y _ =>
          (negMulLog_le_tangent (hδ y) h0).trans (le_of_eq (by ring))
      refine h2.trans ?_
      have h3 : (d.expect fun _ => D) = d.mass * D := by
        rw [FinDist.mass, FinDist.expect]
        simp only [smul_eq_mul]
        exact List.sum_map_mul_right (l := d.entries) (f := Prod.snd) (r := D)
      rw [FinDist.expect_add_fun, h3, hlin, Real.negMulLog]
      nlinarith [mul_le_mul_of_nonneg_right h1 h0.le]
  simp only [slack]
  rw [FinDist.expect_add_fun, hlin]
  linarith

end BeliefError

end Mind

end SafeAgents

import Trial.Rules.RoughCapThreeVariational

/-!
# How fast errors can grow in one step if the robot has few actions: the exact constant

If the model is only roughly right, an error in the counts of the actions passes into the tilted
mean over the robot's menu (`tiltedMean`), and for an exponent `s > 1` it can grow there. The least
factor that works for all menus of at most `K` actions is `sharpMenuConstant K s`
(`Trial/Rules/RoughCapThreeSharpBudget.lean`). This file computes it for every `K ≥ 2` and every
real `s > 1`.

* **`sharpMenuConstant_eq`**: it is `1 + 2 · excess (K − 1) s t` for some `t` between 0 and 1 at
  which `excess (K − 1) s` is greatest, with

  `excess N s t = (s − 1) N t^(s−1)/(1 + N t^(s−1)) − s N t^s/(1 + N t^s)`.
* `sharpMenuConstant_eq_sSup`: the same with the least upper bound over `0 < t < 1`.
* `sharpMenuConstant_le_iff` and `menuMeanBound_iff`: a factor `c` works if and only if
  `1 + 2 · excess (K − 1) s t ≤ c` for all these `t`. So each numerical bound is an inequality in
  one variable.
* `le_coeffSum_worstMenu`: the worst menu has one action with the count 1 and `K − 1` equal ones
  with the count `1/t`.
* `tendsto_sharpMenuConstant`: with many actions the factor tends to `2 s − 1`. How large it is for
  few actions: `Trial/Rules/RoughFewActionsLog.lean`.

**The proof.** The factor is the greatest sum `∑ |c_a|` of the coefficients
`c_a = s d_a − (s − 1) n_a`, where `d` and `n` are the weights of the menu with the exponents `−s`
and `1 − s` (`sharpMenuConstant_eq_sSup_canonicalCoeffValues`). The coefficients add up to 1, so
the sum is `1 + 2 ((s − 1) n(A) − s d(A))`, where `A` are the actions with a negative coefficient.
These are at most `K − 1`. For a given ratio of the sums of `q^(1−s)` inside and outside `A`, the
weight `d(A)` is least if the actions in `A` are equal (power means) and there is only one action
outside.
-/

namespace SafeAgents.Rough.FewActions

open scoped Real
open Finset
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget SafeAgents.Rough.Cap3.VariationalM10

/-- **Half of what one action beside `N` equal ones adds to the factor 1.** The single action has
the count 1, each of the others the count `1/t`.

* `N`: the number of the equal actions, as a real number
* `s`: the exponent, the ratio `β/η` of the robot's rule
* `t`: the count of the single action divided by the count of one of the others -/
noncomputable def excess (N s t : ℝ) : ℝ :=
  (s - 1) * (N * t ^ (s - 1) / (1 + N * t ^ (s - 1))) - s * (N * t ^ s / (1 + N * t ^ s))

section Inequalities

variable {A : Type}

/-- **A sum of powers is at most the power of the sum**, for an exponent of at least 1.

* `A`: the type of the indices (implicit)
* `B`: the finite set over which is summed (implicit)
* `hB`: it is not empty
* `f`: the numbers (implicit)
* `hf`: they are positive on `B`
* `p`: the exponent (implicit)
* `hp`: it is at least 1

The sum of the `p`-th powers of `f` over `B` is at most the `p`-th power of the sum of `f`. -/
lemma sum_rpow_le_rpow_sum {B : Finset A} (hB : B.Nonempty) {f : A → ℝ}
    (hf : ∀ a ∈ B, 0 < f a) {p : ℝ} (hp : 1 ≤ p) :
    ∑ a ∈ B, f a ^ p ≤ (∑ a ∈ B, f a) ^ p := by
  have hS : 0 < ∑ a ∈ B, f a := sum_pos hf hB
  have split : ∀ x : ℝ, 0 < x → x ^ p = x * x ^ (p - 1) := fun x hx => by
    have h := Real.rpow_add hx 1 (p - 1)
    rw [Real.rpow_one] at h
    rw [← h]
    congr 1
    ring
  calc ∑ a ∈ B, f a ^ p
      ≤ ∑ a ∈ B, f a * (∑ b ∈ B, f b) ^ (p - 1) := by
        refine sum_le_sum fun a ha => ?_
        rw [split (f a) (hf a ha)]
        refine mul_le_mul_of_nonneg_left ?_ (hf a ha).le
        exact Real.rpow_le_rpow (hf a ha).le
          (single_le_sum (f := f) (fun b hb => (hf b hb).le) ha) (by linarith)
    _ = (∑ a ∈ B, f a) ^ p := by rw [← sum_mul, split _ hS]

/-- `x/(1 + x)` at `x = u/v` is `u/(u + v)`.

* `u`, `v`: two numbers (implicit)
* `hv`: the second is positive
* `hu`: the first is not negative

The two ways to write the share of `u` in `u + v` agree. -/
lemma share_div {u v : ℝ} (hv : 0 < v) (hu : 0 ≤ u) : u / v / (1 + u / v) = u / (u + v) := by
  have h1 : 1 + u / v = (v + u) / v := by field_simp
  rw [h1, div_div_div_cancel_right₀ hv.ne', add_comm]

/-- **The share grows with the ratio.**

* `y`: a number (implicit)
* `hy`: it is not negative
* `u`, `v`: two numbers (implicit)
* `hu`, `hv`: they are positive
* `h`: `u` is at least `y` times `v`

Then `y/(1 + y)` is at most the share `u/(u + v)`. -/
lemma share_le {y u v : ℝ} (hy : 0 ≤ y) (hu : 0 < u) (hv : 0 < v) (h : y * v ≤ u) :
    y / (1 + y) ≤ u / (u + v) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **Two groups of actions are at most as bad as one action beside `N` equal ones.**

* `A`: the type of the actions (implicit)
* `P`, `Q`: two finite sets of actions (implicit)
* `hP`, `hQ`: they are not empty
* `q`: the counts of the actions (implicit)
* `hp`, `hq`: they are positive on both sets
* `N`: a natural number (implicit)
* `hN`: `P` has at most `N` actions
* `s`: the exponent (implicit)
* `hs`: it is greater than 1

There is a `t > 0` with this property: `s − 1` times the share of `P` in the sum of `q^(1−s)`, minus
`s` times its share in the sum of `q^(−s)`, is at most `excess N s t`. -/
lemma exists_shares_le_excess {P Q : Finset A} (hP : P.Nonempty) (hQ : Q.Nonempty)
    {q : A → ℝ} (hp : ∀ a ∈ P, 0 < q a) (hq : ∀ a ∈ Q, 0 < q a) {N : ℕ} (hN : P.card ≤ N)
    {s : ℝ} (hs : 1 < s) :
    ∃ t : ℝ, 0 < t ∧
      (s - 1) * ((∑ a ∈ P, q a ^ (1 - s)) / (∑ a ∈ P, q a ^ (1 - s) + ∑ a ∈ Q, q a ^ (1 - s)))
        - s * ((∑ a ∈ P, q a ^ (-s)) / (∑ a ∈ P, q a ^ (-s) + ∑ a ∈ Q, q a ^ (-s)))
        ≤ excess N s t := by
  have hs1 : 0 < s - 1 := by linarith
  have hN0 : 0 < N := (card_pos.2 hP).trans_le hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  -- the sums
  set uP := ∑ a ∈ P, q a ^ (1 - s) with huP
  set uQ := ∑ a ∈ Q, q a ^ (1 - s) with huQ
  set vP := ∑ a ∈ P, q a ^ (-s) with hvP
  set vQ := ∑ a ∈ Q, q a ^ (-s) with hvQ
  have uP0 : 0 < uP := sum_pos (fun a ha => Real.rpow_pos_of_pos (hp a ha) _) hP
  have uQ0 : 0 < uQ := sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) hQ
  have vP0 : 0 < vP := sum_pos (fun a ha => Real.rpow_pos_of_pos (hp a ha) _) hP
  have vQ0 : 0 < vQ := sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) hQ
  -- the exponent that turns one sum into the other
  set p := s / (s - 1) with hpdef
  have hp1 : 1 ≤ p := by rw [hpdef, le_div_iff₀ hs1]; linarith
  have turn : ∀ x : ℝ, 0 < x → (x ^ (1 - s)) ^ p = x ^ (-s) := fun x hx => by
    rw [← Real.rpow_mul hx.le]
    congr 1
    rw [hpdef]
    field_simp
    ring
  -- the two inequalities between the sums
  have meanP : uP ^ p ≤ (N : ℝ) ^ (p - 1) * vP := by
    have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := P)
      (f := fun a => q a ^ (1 - s)) hp1 (fun a ha => (Real.rpow_pos_of_pos (hp a ha) _).le)
    have h2 : ∑ a ∈ P, (q a ^ (1 - s)) ^ p = vP :=
      sum_congr rfl fun a ha => turn _ (hp a ha)
    rw [h2] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ vP0.le)
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hN) (by linarith)
  have powQ : vQ ≤ uQ ^ p := by
    have h := sum_rpow_le_rpow_sum hQ (f := fun a => q a ^ (1 - s))
      (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) hp1
    have h2 : ∑ a ∈ Q, (q a ^ (1 - s)) ^ p = vQ :=
      sum_congr rfl fun a ha => turn _ (hq a ha)
    rwa [h2] at h
  -- the point `t`
  set x := uP / uQ with hx
  have x0 : 0 < x := div_pos uP0 uQ0
  have xN0 : 0 < x / N := div_pos x0 hNr
  refine ⟨(x / N) ^ (1 / (s - 1)), Real.rpow_pos_of_pos xN0 _, ?_⟩
  have e1 : (N : ℝ) * ((x / N) ^ (1 / (s - 1))) ^ (s - 1) = x := by
    rw [← Real.rpow_mul xN0.le, one_div_mul_cancel hs1.ne', Real.rpow_one]
    field_simp
  have e2 : ((x / N) ^ (1 / (s - 1))) ^ s = (x / N) ^ p := by
    rw [← Real.rpow_mul xN0.le]
    congr 1
    rw [hpdef]
    ring
  have hy : (N : ℝ) * (x / N) ^ p * vQ ≤ vP := by
    have h1 : (N : ℝ) * (x / N) ^ p * uQ ^ p = (N : ℝ) * (uP ^ p / (N : ℝ) ^ p) := by
      have hxN : x / N = uP / N / uQ := by rw [hx]; field_simp
      rw [hxN, Real.div_rpow (by positivity) uQ0.le, Real.div_rpow uP0.le hNr.le]
      have := (Real.rpow_pos_of_pos uQ0 p).ne'
      field_simp
    have h2 : (N : ℝ) ^ p = N * (N : ℝ) ^ (p - 1) := by
      have h := Real.rpow_add hNr 1 (p - 1)
      rw [Real.rpow_one] at h
      rw [← h]
      congr 1
      ring
    have h3 : (N : ℝ) * (uP ^ p / (N : ℝ) ^ p) ≤ vP := by
      have hpos : 0 < (N : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos hNr _
      have h4 : (N : ℝ) * (uP ^ p / (N : ℝ) ^ p) = uP ^ p / (N : ℝ) ^ (p - 1) := by
        rw [h2]
        field_simp
      rw [h4, div_le_iff₀' hpos]
      exact meanP
    calc (N : ℝ) * (x / N) ^ p * vQ ≤ (N : ℝ) * (x / N) ^ p * uQ ^ p :=
          mul_le_mul_of_nonneg_left powQ
            (mul_nonneg hNr.le (Real.rpow_nonneg xN0.le _))
      _ = (N : ℝ) * (uP ^ p / (N : ℝ) ^ p) := h1
      _ ≤ vP := h3
  unfold excess
  rw [e1, e2, hx, share_div uQ0 uP0.le]
  have h := share_le (mul_nonneg hNr.le (Real.rpow_nonneg xN0.le p)) vP0 vQ0 hy
  have h' := mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ s)
  rw [hx] at h'
  linarith

end Inequalities

section Maximum

/-- **From `t = 1` on there is nothing to gain.**

* `N`: the number of the equal actions (implicit)
* `hN`: it is positive
* `s`: the exponent (implicit)
* `hs`: it is greater than 1
* `t`: the ratio of the counts (implicit)
* `ht`: it is at least 1

Then `excess N s t` is at most 0. -/
lemma excess_nonpos {N : ℝ} (hN : 0 < N) {s : ℝ} (hs : 1 < s) {t : ℝ} (ht : 1 ≤ t) :
    excess N s t ≤ 0 := by
  have t0 : 0 < t := by linarith
  have x0 : 0 < N * t ^ (s - 1) := mul_pos hN (Real.rpow_pos_of_pos t0 _)
  have y0 : 0 < N * t ^ s := mul_pos hN (Real.rpow_pos_of_pos t0 _)
  have hxy : N * t ^ (s - 1) ≤ N * t ^ s :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht (by linarith)) hN.le
  have h1 : N * t ^ (s - 1) / (1 + N * t ^ (s - 1)) ≤ N * t ^ s / (1 + N * t ^ s) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have h2 : 0 < N * t ^ (s - 1) / (1 + N * t ^ (s - 1)) := div_pos x0 (by linarith)
  unfold excess
  nlinarith

/-- **For a small `t` there is something to gain.**

* `N`: the number of the equal actions (implicit)
* `hN`: it is positive
* `s`: the exponent (implicit)
* `hs`: it is greater than 1

For some `t` between 0 and 1, `excess N s t` is positive. -/
lemma exists_excess_pos {N : ℝ} (hN : 0 < N) {s : ℝ} (hs : 1 < s) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, 0 < excess N s t := by
  have hs1 : 0 < s - 1 := by linarith
  have hd : 0 < 2 * s * (1 + N) := by positivity
  set t := (s - 1) / (2 * s * (1 + N)) with ht
  have t0 : 0 < t := div_pos hs1 hd
  have t1 : t < 1 := by rw [ht, div_lt_one hd]; nlinarith
  refine ⟨t, ⟨t0, t1⟩, ?_⟩
  set w := t ^ (s - 1) with hw
  have w0 : 0 < w := Real.rpow_pos_of_pos t0 _
  have w1 : w ≤ 1 := Real.rpow_le_one t0.le t1.le hs1.le
  have hts : t ^ s = t * w := by
    have h := Real.rpow_add t0 1 (s - 1)
    rw [Real.rpow_one] at h
    rw [hw, ← h]
    congr 1
    ring
  have a1 : N * w / (1 + N) ≤ N * w / (1 + N * w) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have a2 : N * (t * w) / (1 + N * (t * w)) ≤ N * (t * w) :=
    div_le_self (by positivity) (by nlinarith [mul_pos hN (mul_pos t0 w0)])
  have a3 : (s - 1) * (N * w / (1 + N)) - s * (N * (t * w)) =
      N * w * ((s - 1) / (2 * (1 + N))) := by
    rw [ht]
    field_simp
    ring
  have a4 : 0 < N * w * ((s - 1) / (2 * (1 + N))) := by positivity
  unfold excess
  rw [← hw, hts]
  have b1 := mul_le_mul_of_nonneg_left a1 hs1.le
  have b2 := mul_le_mul_of_nonneg_left a2 (by linarith : (0 : ℝ) ≤ s)
  linarith

/-- **The greatest excess is attained between 0 and 1.**

* `N`: the number of the equal actions (implicit)
* `hN`: it is positive
* `s`: the exponent (implicit)
* `hs`: it is greater than 1

Some `t` between 0 and 1 gives a positive `excess N s t` that is not exceeded for any `u > 0`. -/
lemma exists_greatest_excess {N : ℝ} (hN : 0 < N) {s : ℝ} (hs : 1 < s) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, 0 < excess N s t ∧ ∀ u : ℝ, 0 < u → excess N s u ≤ excess N s t := by
  have hs1 : 0 < s - 1 := by linarith
  have cont : ContinuousOn (excess N s) (Set.Icc 0 1) := by
    have c1 : Continuous fun t : ℝ => N * t ^ (s - 1) :=
      continuous_const.mul (Real.continuous_rpow_const hs1.le)
    have c2 : Continuous fun t : ℝ => N * t ^ s :=
      continuous_const.mul (Real.continuous_rpow_const (by linarith))
    refine ContinuousOn.sub
      (continuousOn_const.mul (c1.continuousOn.div (continuousOn_const.add c1.continuousOn) ?_))
      (continuousOn_const.mul (c2.continuousOn.div (continuousOn_const.add c2.continuousOn) ?_))
    · intro t ht
      have := mul_nonneg hN.le (Real.rpow_nonneg ht.1 (s - 1))
      exact (by linarith : (0 : ℝ) < 1 + N * t ^ (s - 1)).ne'
    · intro t ht
      have := mul_nonneg hN.le (Real.rpow_nonneg ht.1 s)
      exact (by linarith : (0 : ℝ) < 1 + N * t ^ s).ne'
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 zero_le_one) cont
  obtain ⟨v, hv, hvpos⟩ := exists_excess_pos hN hs
  have tpos : 0 < excess N s t := hvpos.trans_le (hmax (Set.Ioo_subset_Icc_self hv))
  have t0 : t ≠ 0 := by
    rintro rfl
    have h0 : excess N s 0 = 0 := by
      simp [excess, Real.zero_rpow hs1.ne', Real.zero_rpow (by linarith : s ≠ 0)]
    linarith
  have t1 : t ≠ 1 := by
    rintro rfl
    linarith [excess_nonpos hN hs le_rfl]
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm t0), lt_of_le_of_ne ht.2 t1⟩, tpos, fun u hu => ?_⟩
  rcases le_or_gt u 1 with h | h
  · exact hmax ⟨hu.le, h⟩
  · exact (excess_nonpos hN hs h.le).trans tpos.le

end Maximum

section Menus

variable {A : Type} [DecidableEq A]

/-- **What a group of actions adds to the sum of the coefficients, with the other sign.**

* `A`: the type of the actions (implicit)
* `t`: the menu (implicit)
* `P`: a part of it (implicit)
* `hP`: it is a part
* `s`: the exponent
* `q`: the counts of the actions

Minus the sum of the coefficients over `P` is `s − 1` times the share of `P` in the sum of
`q^(1−s)`, minus `s` times its share in the sum of `q^(−s)`. -/
lemma neg_sum_menuCoeff {t P : Finset A} (hP : P ⊆ t) (s : ℝ) (q : A → ℝ) :
    -∑ a ∈ P, menuCoeff t s q a =
      (s - 1) * ((∑ a ∈ P, q a ^ (1 - s)) /
          (∑ a ∈ P, q a ^ (1 - s) + ∑ a ∈ t \ P, q a ^ (1 - s)))
        - s * ((∑ a ∈ P, q a ^ (-s)) / (∑ a ∈ P, q a ^ (-s) + ∑ a ∈ t \ P, q a ^ (-s))) := by
  have h1 : ∀ f : A → ℝ, ∑ a ∈ P, f a + ∑ a ∈ t \ P, f a = ∑ a ∈ t, f a := fun f => by
    rw [add_comm]
    exact sum_sdiff hP
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  rw [h1, h1, sum_sub_distrib, ← mul_sum, ← mul_sum, ← sum_div, ← sum_div]
  ring

/-- **Each part of a menu bounds the sum of the absolute coefficients from below.**

* `A`: the type of the actions (implicit)
* `t`: the menu (implicit)
* `ht`: it is not empty
* `P`: a part of it (implicit)
* `hP`: it is a part
* `s`: the exponent (implicit)
* `q`: the counts of the actions (implicit)
* `hq`: they are positive

The sum is at least 1 minus twice the sum of the coefficients over `P`. -/
lemma le_coeffSum {t P : Finset A} (ht : t.Nonempty) (hP : P ⊆ t) {s : ℝ} {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) : 1 + 2 * -∑ a ∈ P, menuCoeff t s q a ≤ coeffSum t s q := by
  have h := sum_menuCoeff ht (s := s) hq
  unfold coeffSum
  rw [← sum_sdiff hP] at h ⊢
  have h1 : -∑ a ∈ P, menuCoeff t s q a ≤ ∑ a ∈ P, |menuCoeff t s q a| := by
    rw [← sum_neg_distrib]
    exact sum_le_sum fun a _ => neg_le_abs _
  have h2 : ∑ a ∈ t \ P, menuCoeff t s q a ≤ ∑ a ∈ t \ P, |menuCoeff t s q a| :=
    sum_le_sum fun a _ => le_abs_self _
  linarith

/-- **The sum of the absolute coefficients is given by the negative ones.**

* `A`: the type of the actions (implicit)
* `t`: the menu (implicit)
* `ht`: it is not empty
* `s`: the exponent (implicit)
* `q`: the counts of the actions (implicit)
* `hq`: they are positive

The sum is 1 minus twice the sum of the negative coefficients. -/
lemma coeffSum_eq {t : Finset A} (ht : t.Nonempty) {s : ℝ} {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) :
    coeffSum t s q =
      1 + 2 * -∑ a ∈ t.filter (fun a => menuCoeff t s q a < 0), menuCoeff t s q a := by
  have h := sum_menuCoeff ht (s := s) hq
  unfold coeffSum
  rw [← sum_filter_add_sum_filter_not t (fun a => menuCoeff t s q a < 0)] at h ⊢
  have h1 : ∑ a ∈ t.filter (fun a => menuCoeff t s q a < 0), |menuCoeff t s q a| =
      -∑ a ∈ t.filter (fun a => menuCoeff t s q a < 0), menuCoeff t s q a := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun a ha => abs_of_neg (mem_filter.1 ha).2
  have h2 : ∑ a ∈ t.filter (fun a => ¬menuCoeff t s q a < 0), |menuCoeff t s q a| =
      ∑ a ∈ t.filter (fun a => ¬menuCoeff t s q a < 0), menuCoeff t s q a :=
    sum_congr rfl fun a ha => abs_of_nonneg (not_lt.1 (mem_filter.1 ha).2)
  rw [h1, h2]
  linarith

/-- **No menu of at most `K` actions is worse than one action beside `K − 1` equal ones.**

* `A`: the type of the actions (implicit)
* `K`: the greatest number of actions (implicit)
* `hK`: it is at least 2
* `s`: the exponent (implicit)
* `hs`: it is greater than 1
* `m`: a number (implicit)
* `m0`: it is not negative
* `hm`: no `excess (K − 1) s u` with `u > 0` exceeds it
* `t`: the menu (implicit)
* `ht`: it is not empty
* `hcard`: it has at most `K` actions
* `q`: the counts of the actions (implicit)
* `hq`: they are positive

The sum of the absolute coefficients is at most `1 + 2 m`. -/
lemma coeffSum_le {K : ℕ} (hK : 2 ≤ K) {s : ℝ} (hs : 1 < s) {m : ℝ} (m0 : 0 ≤ m)
    (hm : ∀ u : ℝ, 0 < u → excess (K - 1) s u ≤ m) {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ K) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) : coeffSum t s q ≤ 1 + 2 * m := by
  rw [coeffSum_eq ht hq]
  set P := t.filter (fun a => menuCoeff t s q a < 0) 
  have hPt : P ⊆ t := filter_subset _ _
  rcases P.eq_empty_or_nonempty with hP | hP
  · rw [hP]
    simp only [sum_empty, neg_zero, mul_zero, add_zero]
    linarith
  have hQ : (t \ P).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    have htP : t = P := (sdiff_eq_empty_iff_subset.1 h).antisymm hPt
    have h1 := sum_menuCoeff ht (s := s) hq
    have h2 : ∑ a ∈ P, menuCoeff t s q a < 0 :=
      sum_neg (fun a ha => (mem_filter.1 ha).2) hP
    rw [← htP] at h2
    linarith
  have hN : P.card ≤ K - 1 := by
    have h1 := card_sdiff_add_card_eq_card hPt
    have h2 := card_pos.2 hQ
    omega
  obtain ⟨u, hu, h⟩ := exists_shares_le_excess hP hQ (fun a ha => hq a (hPt ha))
    (fun a ha => hq a (mem_sdiff.1 ha).1) hN hs
  rw [← neg_sum_menuCoeff hPt] at h
  have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast] at h
  linarith [hm u hu]

/-- **The worst menu:** one action with the count 1, and all others with the count `1/t`.

* `K`: the number of actions (implicit)
* `hK`: it is positive
* `t`: the count of the first action divided by the count of one of the others
* the last argument is the action -/
noncomputable def worstMenu {K : ℕ} (hK : 0 < K) (t : ℝ) (a : Fin K) : ℝ :=
  if a = ⟨0, hK⟩ then 1 else t⁻¹

/-- **The worst menu reaches the bound.**

* `K`: the number of actions (implicit)
* `hK`: it is positive
* `s`: the exponent (implicit)
* `t`: the count of the first action divided by the count of one of the others (implicit)
* `ht`: it is positive

The sum of the absolute coefficients of `worstMenu` is at least `1 + 2 · excess (K − 1) s t`. -/
lemma le_coeffSum_worstMenu {K : ℕ} (hK : 0 < K) {s t : ℝ} (ht : 0 < t) :
    1 + 2 * excess (K - 1) s t ≤ coeffSum univ s (worstMenu hK t) := by
  have hpos : ∀ a ∈ (univ : Finset (Fin K)), 0 < worstMenu hK t a := fun a _ => by
    unfold worstMenu
    split_ifs
    · exact one_pos
    · exact inv_pos.2 ht
  have hne : (univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, mem_univ _⟩
  have h := le_coeffSum hne (erase_subset (⟨0, hK⟩ : Fin K) univ) (s := s) hpos
  have hpow : ∀ e : ℝ, ∑ a ∈ univ.erase (⟨0, hK⟩ : Fin K), worstMenu hK t a ^ e =
      ((K : ℝ) - 1) * t ^ (-e) := fun e => by
    have h1 : ∀ a ∈ univ.erase (⟨0, hK⟩ : Fin K), worstMenu hK t a ^ e = t ^ (-e) :=
      fun a ha => by
        rw [worstMenu, ite_eq_right (ne_of_mem_erase ha), Real.inv_rpow ht.le, Real.rpow_neg ht.le]
    rw [sum_congr rfl h1, sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub hK, Nat.cast_one]
  have hone : ∀ e : ℝ,
      ∑ a ∈ univ \ univ.erase (⟨0, hK⟩ : Fin K), worstMenu hK t a ^ e = 1 := fun e => by
    rw [sdiff_erase_self (mem_univ _), sum_singleton, worstMenu, ite_eq_left rfl, Real.one_rpow]
  rw [neg_sum_menuCoeff (erase_subset _ _), hpow, hpow, hone, hone, neg_sub, neg_neg] at h
  unfold excess
  rwa [add_comm (1 : ℝ) (((K : ℝ) - 1) * t ^ (s - 1)), add_comm (1 : ℝ) (((K : ℝ) - 1) * t ^ s)]

end Menus

section Constant

/-- **The exact constant for a robot with at most `K` actions.**

* `K`: the greatest number of actions (implicit)
* `hK`: it is at least 2
* `s`: the exponent (implicit)
* `hs`: it is greater than 1

There is a `t` between 0 and 1 at which `excess (K − 1) s` is positive and at least as great as at
every other `u > 0`, and the least factor `sharpMenuConstant K s` is
`1 + 2 · excess (K − 1) s t`. -/
theorem sharpMenuConstant_eq {K : ℕ} (hK : 2 ≤ K) {s : ℝ} (hs : 1 < s) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, 0 < excess (K - 1) s t ∧
      (∀ u : ℝ, 0 < u → excess (K - 1) s u ≤ excess (K - 1) s t) ∧
      sharpMenuConstant K s = 1 + 2 * excess (K - 1) s t := by
  have hN : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hK0 : 0 < K := by omega
  obtain ⟨t, ht, tpos, hmax⟩ := exists_greatest_excess hN hs
  refine ⟨t, ht, tpos, hmax, le_antisymm ?_ ?_⟩
  · rw [sharpMenuConstant_eq_sSup_canonicalCoeffValues hK0 hs.le]
    apply csSup_le (nonempty_canonicalCoeffValues hK0 s)
    rintro c ⟨M, q, hM, hcard, hq, rfl⟩
    exact coeffSum_le hK hs tpos.le hmax hM hcard hq
  · refine (le_coeffSum_worstMenu hK0 ht.1).trans ?_
    refine coeffSum_le_sharpMenuConstant_canonical hK0 hs.le ⟨⟨0, hK0⟩, mem_univ _⟩ fun a _ => ?_
    unfold worstMenu
    split_ifs
    · exact one_pos
    · exact inv_pos.2 ht.1

/-- **The exact constant as a least upper bound in one variable.**

* `K`: the greatest number of actions (implicit)
* `hK`: it is at least 2
* `s`: the exponent (implicit)
* `hs`: it is greater than 1

The least factor is 1 plus twice the least upper bound of `excess (K − 1) s t` over `0 < t < 1`. -/
theorem sharpMenuConstant_eq_sSup {K : ℕ} (hK : 2 ≤ K) {s : ℝ} (hs : 1 < s) :
    sharpMenuConstant K s = 1 + 2 * sSup (excess (K - 1) s '' Set.Ioo 0 1) := by
  obtain ⟨t, ht, _, hmax, h⟩ := sharpMenuConstant_eq hK hs
  have hg : IsGreatest (excess ((K : ℝ) - 1) s '' Set.Ioo 0 1) (excess (K - 1) s t) :=
    ⟨⟨t, ht, rfl⟩, by rintro _ ⟨u, hu, rfl⟩; exact hmax u hu.1⟩
  rw [h, hg.csSup_eq]

/-- **Each numerical bound is an inequality in one variable.**

* `K`: the greatest number of actions (implicit)
* `hK`: it is at least 2
* `s`: the exponent (implicit)
* `c`: a factor (implicit)
* `hs`: the exponent is greater than 1

The least factor is at most `c` if and only if `1 + 2 · excess (K − 1) s t ≤ c` for all `t` between
0 and 1. -/
theorem sharpMenuConstant_le_iff {K : ℕ} (hK : 2 ≤ K) {s c : ℝ} (hs : 1 < s) :
    sharpMenuConstant K s ≤ c ↔ ∀ t ∈ Set.Ioo (0 : ℝ) 1, 1 + 2 * excess (K - 1) s t ≤ c := by
  obtain ⟨t, ht, _, hmax, h⟩ := sharpMenuConstant_eq hK hs
  rw [h]
  exact ⟨fun hc u hu => by linarith [hmax u hu.1], fun hc => hc t ht⟩

/-- **When a factor works for all menus of at most `K` actions.**

* `K`: the greatest number of actions (implicit)
* `hK`: it is at least 2
* `s`: the exponent (implicit)
* `c`: a factor (implicit)
* `hs`: the exponent is greater than 1

If the counts of the actions are wrong by at most `b` bits, the tilted mean over each menu of at
most `K` actions is wrong by at most `c b` bits, for all `b` (`MenuMeanBound`), if and only if
`1 + 2 · excess (K − 1) s t ≤ c` for all `t` between 0 and 1. -/
theorem menuMeanBound_iff {K : ℕ} (hK : 2 ≤ K) {s c : ℝ} (hs : 1 < s) :
    MenuMeanBound (Fin K) K s c ↔ ∀ t ∈ Set.Ioo (0 : ℝ) 1, 1 + 2 * excess (K - 1) s t ≤ c :=
  (menuMeanBound_fin_iff_sharpMenuConstant_le (by omega) hs.le).trans
    (sharpMenuConstant_le_iff hK hs)

/-- **With many actions the constant tends to `2 s − 1`.**

* `s`: the exponent (implicit)
* `hs`: it is greater than 1

The least factor for menus of at most `K` actions tends to `2 s − 1` as `K` grows. -/
theorem tendsto_sharpMenuConstant {s : ℝ} (hs : 1 < s) :
    Filter.Tendsto (fun K : ℕ => sharpMenuConstant K s) Filter.atTop (nhds (2 * s - 1)) := by
  have hs1 : 0 < s - 1 := by linarith
  have hr : 0 < 2 * s - 1 := by linarith
  set δ := 1 / (2 * s - 1) with hδ
  have δ0 : 0 < δ := one_div_pos.2 hr
  -- the excess at `t = N^(−2δ)`, as a function of `z = N^(−δ)`
  have val : ∀ N : ℝ, 0 < N → excess N s (N ^ (-(2 * δ))) =
      (s - 1) * (1 / (1 + N ^ (-δ))) - s * (N ^ (-δ) / (1 + N ^ (-δ))) := fun N hN => by
    have hpow : ∀ e : ℝ, N * (N ^ (-(2 * δ))) ^ e = N ^ (1 - 2 * δ * e) := fun e => by
      rw [← Real.rpow_mul hN.le, sub_eq_add_neg, Real.rpow_add hN, Real.rpow_one]
      congr 2
      ring
    have e1 : 1 - 2 * δ * (s - 1) = δ := by rw [hδ]; field_simp; ring
    have e2 : 1 - 2 * δ * s = -δ := by rw [hδ]; field_simp; ring
    have hz : 0 < N ^ δ := Real.rpow_pos_of_pos hN _
    unfold excess
    rw [hpow, hpow, e1, e2, Real.rpow_neg hN.le]
    congr 2
    field_simp
    ring
  have toTop : Filter.Tendsto (fun K : ℕ => (K : ℝ) - 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have toZero : Filter.Tendsto (fun K : ℕ => ((K : ℝ) - 1) ^ (-δ)) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop δ0).comp toTop
  have low : Filter.Tendsto (fun K : ℕ => 1 + 2 * ((s - 1) * (1 / (1 + ((K : ℝ) - 1) ^ (-δ))) -
      s * (((K : ℝ) - 1) ^ (-δ) / (1 + ((K : ℝ) - 1) ^ (-δ))))) Filter.atTop
      (nhds (2 * s - 1)) := by
    have h1 : Filter.Tendsto (fun K : ℕ => 1 + ((K : ℝ) - 1) ^ (-δ)) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add toZero
    have h2 := ((((tendsto_const_nhds (x := (1 : ℝ))).div h1 (by norm_num)).const_mul (s - 1)).sub
      ((toZero.div h1 (by norm_num)).const_mul s)).const_mul 2 |>.const_add 1
    convert h2 using 2
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with K hK
    have hN : (0 : ℝ) < (K : ℝ) - 1 := by
      have : (2 : ℝ) ≤ K := by exact_mod_cast hK
      linarith
    obtain ⟨t, _, _, hmax, h⟩ := sharpMenuConstant_eq hK hs
    rw [h, ← val _ hN]
    linarith [hmax _ (Real.rpow_pos_of_pos hN (-(2 * δ)))]
  · filter_upwards [Filter.eventually_ge_atTop 1] with K hK
    refine (sharpMenuConstant_le_cardFactor hK hs.le).trans ?_
    unfold cardFactor
    have : 0 ≤ 2 * (s - 1) / (K : ℝ) := by positivity
    linarith

end Constant

end SafeAgents.Rough.FewActions

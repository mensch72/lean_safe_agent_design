import Trial.GoalFree.ProspectsCount

/-!
# What a plan that may come to nothing costs, and choices among such plans

For a metric that meets the five axioms on prospects, with its two numbers `ζ` and `r`
(`HasNumbers`, `ProspectsCount.lean`):

* the count of a choice is the sum of the counts (`HasNumbers.choice`);
* **if every plan comes to nothing with the chance `1 − p`, exactly `log₂ (1/p)` bits are lost**
  (`HasNumbers.thin`). No axiom says so. At least so many are lost: a choice between two outcomes,
  each of which then comes with the chance `1/2` only, is no more than a fair coin without a choice.
  And no more: two outcomes that come with the chance `1/4` each can be told in two ways, as a fair
  coin after which the plan fails with the chance `1/2`, or as an uneven lot after one result of
  which nothing fails, and only this price makes the two agree (`HasNumbers.loss`);
* the count of a choice among outcomes, each with its volume, its time and its chance to come, is
  that of the note's metric (`HasNumbers.targets`).

**Status**: trial, all proved, no `sorry`. No new definitions.
-/

namespace SafeAgents

open Pool MeasureTheory Set

open scoped ENNReal

namespace GoalFree

open Prospect

variable {X : Prospect → ℝ} {ζ r : ℝ}

/-- **In a choice the counts add up**, for all prospects.

* `h`, `hS`, `hT`: `GoalFree.HasNumbers X ζ r`; `S.Ok`; `T.Ok`
* `X`, `ζ`, `r`: the metric and its numbers (implicit), with `h`
* `S`, `T`: the two prospects (implicit), with `hS`, `hT`: their laws

The result is the equation. -/
theorem HasNumbers.choice (h : HasNumbers X ζ r) {S T : Prospect} (hS : S.Ok) (hT : T.Ok) :
    (2 : ℝ) ^ (ζ * X (S.choice T)) = 2 ^ (ζ * X S) + 2 ^ (ζ * X T) := by
  have h2 : (point 1 2 0).Ok := ok_point one_pos le_rfl two_pos le_rfl
  have hO : ∀ b : Bool, ((cond b S T).andThen (point 1 2 0)).Ok := by
    rintro (_ | _)
    exacts [hT.andThen h2, hS.andThen h2]
  have g0 : ∀ _ : Bool, (0 : ℝ) < 1 / 2 := fun _ => by norm_num
  have g1 : ∑ _b : Bool, (1 / 2 : ℝ) = 1 := by simp
  have k : ∀ μ : Measure ℝ, SFinite μ → μ ∗ (ENNReal.ofReal 1 • Measure.dirac 0) = μ :=
    fun μ _ => by rw [ENNReal.ofReal_one, one_smul, Measure.conv_dirac_zero]
  have e1 : X (S.coin T) = X (Prospect.lot (fun _ : Bool => 1 / 2)
      fun b => (cond b S T).andThen (point 1 2 0)) := by
    refine h.ax.eq_of_equiv (hS.coin hT) (Prospect.ok_lot g0 g1 hO)
      ⟨Sum.elim (fun y => ⟨true, (y, ())⟩) fun z => ⟨false, (z, ())⟩,
        fun z => match z with
          | ⟨true, z⟩ => Sum.inl z.1
          | ⟨false, z⟩ => Sum.inr z.1, ?_, ?_⟩ ?_ ?_ ?_
    · rintro (y | z) <;> rfl
    · rintro ⟨_ | _, z⟩ <;> rfl
    · rintro (y | z)
      · change 1 / 2 * (S.vol y * 2) = S.vol y
        ring
      · change 1 / 2 * (T.vol z * 2) = T.vol z
        ring
    · intro a
      refine ⟨fun b => match b with
        | true => (a.1, fun _ => ())
        | false => (a.2, fun _ => ()), ?_⟩
      rintro (y | z)
      · have := hS.finite a.1 y
        exact congrArg (ENNReal.ofReal (1 / 2) • ·) (k (S.law a.1 y) inferInstance).symm
      · have := hT.finite a.2 z
        exact congrArg (ENNReal.ofReal (1 / 2) • ·) (k (T.law a.2 z) inferInstance).symm
    · intro f
      refine ⟨((f true).1, (f false).1), ?_⟩
      rintro (y | z)
      · have := hS.finite (f true).1 y
        exact congrArg (ENNReal.ofReal (1 / 2) • ·) (k (S.law (f true).1 y) inferInstance).symm
      · have := hT.finite (f false).1 z
        exact congrArg (ENNReal.ofReal (1 / 2) • ·) (k (T.law (f false).1 z) inferInstance).symm
  have e2 := h.lot g0 g1 hO
  have e3 : (2 : ℝ) ^ (ζ * X (point 1 2 0)) = 2 ^ (1 - ζ) := by
    rw [h.sure two_pos le_rfl]
    simp
  rw [← e1, h.ax.lotForChoice S T hS hT, Fintype.sum_bool, Bool.cond_true, Bool.cond_false,
    h.ax.oneAfterOther _ _ hS h2, h.ax.oneAfterOther _ _ hT h2, mul_sub, mul_one, mul_add, mul_add,
    Real.rpow_sub two_pos, Real.rpow_add two_pos, Real.rpow_add two_pos, e3,
    Real.rpow_sub two_pos, Real.rpow_one] at e2
  have h3 : (0 : ℝ) < 2 ^ ζ := Real.rpow_pos_of_pos two_pos _
  field_simp at e2
  linarith

/-- the power of a prospect all of whose plans may fail, in terms of the power of one outcome that
may fail.

* `hX`, `hS`, `hp`, `hp'`: `GoalFree.ProspectShared X`; `S.Ok`; `0 < p`; `p ≤ 1`
* `X`: the metric (implicit), with `hX`: the four shared axioms
* `S`: the prospect (implicit), with `hS`: its laws
* `p`: the chance that the plan is carried out (implicit), with `hp`, `hp'`: `0 < p ≤ 1`

The result is the equation. -/
theorem ProspectShared.thin_eq (hX : ProspectShared X) {S : Prospect} (hS : S.Ok) {p : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1) : X (S.thin p) = X S + X (point p 1 0) := by
  have h2 : (point p 1 0).Ok := ok_point hp hp' one_pos le_rfl
  rw [← hX.oneAfterOther _ _ hS h2]
  have k : ∀ a y, ENNReal.ofReal p • S.law a y =
      S.law a y ∗ (ENNReal.ofReal p • Measure.dirac 0) := fun a y => by
    have := hS.finite a y
    rw [Measure.conv_smul_right, Measure.conv_dirac_zero]
  exact hX.eq_of_equiv (hS.thin hp hp') (hS.andThen h2)
    ⟨fun y => (y, ()), Prod.fst, fun _ => rfl, fun _ => rfl⟩ (fun y => mul_one _)
    (fun a => ⟨(a, fun _ => ()), fun y => k a y⟩) fun b => ⟨b.1, fun y => k b.1 y⟩

/-- one outcome that may fail, as a sure one that is thinned.

* `hq`: `0 ≤ q`
* `p`, `q`: the two chances, with `hq`: `0 ≤ q`
* `a`, `δ`: volume and time

The result is the equation. -/
theorem thin_point {q : ℝ} (hq : 0 ≤ q) (p a δ : ℝ) :
    (point p a δ).thin q = point (q * p) a δ := by
  unfold Prospect.thin point
  congr 1
  funext _ _
  rw [ENNReal.ofReal_mul hq, smul_smul]

/-- **What a chance of failure costs**: an outcome that comes with the chance `p` only has the power
`log₂ p`, if a sure one has the power 0.

* `h`, `hp`, `hp'`: `GoalFree.HasNumbers X ζ r`; `0 < p`; `p ≤ 1`
* `X`, `ζ`, `r`: the metric and its numbers (implicit), with `h`
* `p`: the chance (implicit), with `hp`, `hp'`: `0 < p ≤ 1`

The result is the equation. -/
theorem HasNumbers.loss (h : HasNumbers X ζ r) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    X (point p 1 0) = Real.logb 2 p := by
  have hz := h.pos
  have tp : ∀ x : ℝ, 0 < (2 : ℝ) ^ (-x) := fun x => Real.rpow_pos_of_pos two_pos _
  have tl : ∀ {x : ℝ}, 0 ≤ x → (2 : ℝ) ^ (-x) ≤ 1 := fun hx =>
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 hx)
  -- the loss is linear in the logarithm
  have lin := additive_monotoneOn_linear (G := fun x => -X (point ((2 : ℝ) ^ (-x)) 1 0))
    (fun x hx y hy hxy => by
      refine neg_le_neg (h.ax.le_of_equiv (ok_point (tp y) (tl hy) one_pos le_rfl)
        (ok_point (tp x) (tl hx) one_pos le_rfl) (Equiv.refl _) (fun _ => rfl)
        fun _ => ⟨(), fun _ t => ?_⟩)
      change (ENNReal.ofReal _ • Measure.dirac 0) (Iic t) ≤
        (ENNReal.ofReal _ • Measure.dirac 0) (Iic t)
      rw [_root_.smul_apply, _root_.smul_apply]
      gcongr
      · exact one_le_two)
    (fun x hx y hy => by
      have e := h.ax.thin_eq (ok_point (tp x) (tl hx) one_pos le_rfl) (tp y) (tl hy)
      rw [thin_point (tp y).le, ← Real.rpow_add two_pos] at e
      change -X (point ((2 : ℝ) ^ (-(x + y))) 1 0) = -X _ + -X _
      rw [show -(x + y) = -y + -x by ring, e]
      ring)
  set c : ℝ := -X (point ((2 : ℝ) ^ (-(1 : ℝ))) 1 0) with hc
  have lin' : ∀ x : ℝ, 0 ≤ x → X (point ((2 : ℝ) ^ (-x)) 1 0) = -(c * x) := fun x hx => by
    have e : -X (point ((2 : ℝ) ^ (-x)) 1 0) = c * x := lin x hx
    linarith
  have half : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  have hhalf : X (point (1 / 2) 1 0) = -c := by rw [← half, lin' 1 zero_le_one, mul_one]
  have g0 : ∀ _ : Bool, (0 : ℝ) < 1 / 2 := fun _ => by norm_num
  have g1 : ∑ _b : Bool, (1 / 2 : ℝ) = 1 := by simp
  -- at least so much is lost
  have c1 : 1 ≤ c := by
    have o1 : (point 1 1 0).Ok := ok_point one_pos le_rfl one_pos le_rfl
    have o2 : (point 1 2 0).Ok := ok_point one_pos le_rfl two_pos le_rfl
    have a1 : (2 : ℝ) ^ (ζ * X ((point 1 1 0).choice (point 1 1 0))) = 2 := by
      rw [h.choice o1 o1, h.sure one_pos le_rfl]
      norm_num
    have a2 : (2 : ℝ) ^ (ζ * X (Prospect.lot (fun _ : Bool => 1 / 2) fun _ => point 1 2 0)) =
        2 ^ (1 - ζ) := by
      rw [h.lot g0 g1 fun _ => o2, ← Finset.sum_mul, g1, h.sure two_pos le_rfl]
      simp
    have le : X (((point 1 1 0).choice (point 1 1 0)).thin (1 / 2)) ≤
        X (Prospect.lot (fun _ : Bool => 1 / 2) fun _ => point 1 2 0) := by
      refine h.ax.le_of_equiv ((o1.choice o1).thin (by norm_num) (by norm_num))
        (Prospect.ok_lot g0 g1 fun _ => o2)
        ⟨Sum.elim (fun _ => ⟨true, ()⟩) fun _ => ⟨false, ()⟩,
          fun z => cond z.1 (Sum.inl ()) (Sum.inr ()), ?_, ?_⟩ ?_ fun a => ⟨fun _ => (), ?_⟩
      · rintro (_ | _) <;> rfl
      · rintro ⟨_ | _, _⟩ <;> rfl
      · rintro (_ | _) <;> exact (by norm_num : (1 / 2 : ℝ) * 2 = 1)
      · have d : ∀ (a y : Unit ⊕ Unit) (t : ℝ),
            ((point 1 1 0).choice (point 1 1 0)).law a y (Iic t) ≤
              (ENNReal.ofReal 1 • Measure.dirac (0 : ℝ)) (Iic t) := by
          rintro (_ | _) (_ | _) t
          · exact le_of_eq rfl
          · exact zero_le
          · exact zero_le
          · exact le_of_eq rfl
        have d' : ∀ (y : Unit ⊕ Unit) (t : ℝ),
            (ENNReal.ofReal (1 / 2) • ((point 1 1 0).choice (point 1 1 0)).law a y) (Iic t) ≤
              (ENNReal.ofReal (1 / 2) • ENNReal.ofReal 1 • Measure.dirac (0 : ℝ)) (Iic t) :=
          fun y t => by
            have h1 := d a y t
            change ENNReal.ofReal (1 / 2) * ((point 1 1 0).choice (point 1 1 0)).law a y (Iic t) ≤
              ENNReal.ofReal (1 / 2) * (ENNReal.ofReal 1 • Measure.dirac (0 : ℝ)) (Iic t)
            gcongr
        rintro (_ | _) t
        · exact d' _ t
        · exact d' _ t
    rw [h.ax.thin_eq (o1.choice o1) (by norm_num) (by norm_num), hhalf] at le
    have l2 : (2 : ℝ) ^ (ζ * (X ((point 1 1 0).choice (point 1 1 0)) + -c)) ≤ 2 ^ (1 - ζ) := by
      rw [← a2]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left le hz.le)
    rw [mul_add, Real.rpow_add two_pos, a1] at l2
    have l3 : (2 : ℝ) ^ (1 + ζ * -c) ≤ 2 ^ (1 - ζ) := by
      rwa [Real.rpow_add two_pos, Real.rpow_one]
    have l4 := (Real.rpow_le_rpow_left_iff one_lt_two).1 l3
    have l5 : ζ * 1 ≤ ζ * c := by linarith
    exact le_of_mul_le_mul_left l5 hz
  -- and no more
  have c2 : c ≤ 1 := by
    have third : X (point (1 / 3) 1 0) = -(c * Real.logb 2 3) := by
      have e : (2 : ℝ) ^ (-Real.logb 2 3) = 1 / 3 := by
        rw [Real.rpow_neg two_pos.le, Real.rpow_logb two_pos (by norm_num) (by norm_num), one_div]
      rw [← e, lin' _ (Real.logb_nonneg one_lt_two (by norm_num))]
    have o3 : ∀ b : Bool, (point (cond b 1 (1 / 3)) (cond b 2 (2 / 3)) 0).Ok := by
      rintro (_ | _) <;> exact ok_point (by norm_num) (by norm_num) (by norm_num) le_rfl
    have o4 : (point (1 / 2) 1 0).Ok := ok_point (by norm_num) (by norm_num) one_pos le_rfl
    have q0 : ∀ b : Bool, (0 : ℝ) < cond b (1 / 4) (3 / 4) := by rintro (_ | _) <;> norm_num
    have q1 : ∑ b : Bool, cond b (1 / 4 : ℝ) (3 / 4) = 1 := by rw [Fintype.sum_bool]; norm_num
    have b1 : X (Prospect.lot (fun _ : Bool => 1 / 2) fun _ => point (1 / 2) 1 0) =
        X (Prospect.lot (fun b : Bool => cond b (1 / 4) (3 / 4))
          fun b => point (cond b 1 (1 / 3)) (cond b 2 (2 / 3)) 0) := by
      have k : ∀ b : Bool, ENNReal.ofReal (1 / 2) • ENNReal.ofReal (1 / 2) • Measure.dirac (0 : ℝ) =
          ENNReal.ofReal (cond b (1 / 4) (3 / 4)) • ENNReal.ofReal (cond b 1 (1 / 3)) •
            Measure.dirac 0 := fun b => by
        rw [smul_smul, smul_smul, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (q0 b).le]
        rcases b with _ | _ <;> norm_num
      refine h.ax.eq_of_equiv (Prospect.ok_lot g0 g1 fun _ => o4) (Prospect.ok_lot q0 q1 o3)
        (Equiv.refl (Σ _ : Bool, Unit)) ?_ (fun _ => ⟨fun _ => (), fun z => k z.1⟩)
        fun _ => ⟨fun _ => (), fun z => k z.1⟩
      rintro ⟨_ | _, _⟩
      · exact (by norm_num : (3 / 4 : ℝ) * (2 / 3) = 1 / 2 * 1)
      · exact (by norm_num : (1 / 4 : ℝ) * 2 = 1 / 2 * 1)
    have b2 := h.lot g0 g1 fun _ => o4
    have b3 := h.lot q0 q1 o3
    have b4 : X (point (1 / 3) (2 / 3) 0) = X (point 1 (2 / 3) 0) + X (point (1 / 3) 1 0) := by
      rw [← h.ax.thin_eq (ok_point one_pos le_rfl (by norm_num) le_rfl) (by norm_num) (by norm_num),
        thin_point (by norm_num), mul_one]
    rw [← Finset.sum_mul, g1, one_mul, hhalf] at b2
    rw [← b1, b2, Fintype.sum_bool] at b3
    simp only [Bool.cond_true, Bool.cond_false] at b3
    rw [b4, mul_add, Real.rpow_add two_pos, h.sure two_pos le_rfl,
      h.sure (by norm_num : (0 : ℝ) < 2 / 3) le_rfl, third] at b3
    simp only [mul_zero, neg_zero, Real.exp_zero, Real.one_rpow, mul_one] at b3
    -- the equation in `t = ζ (c − 1)`
    set t : ℝ := ζ * (c - 1) with ht
    have i1 : (2 : ℝ) ^ (ζ * -c) = 2 ^ (-ζ) * 2 ^ (-t) := by
      rw [← Real.rpow_add two_pos]
      congr 1
      rw [ht]
      ring
    have i2 : (2 : ℝ) ^ (ζ * -(c * Real.logb 2 3)) = 3 ^ (-ζ) * 3 ^ (-t) := by
      rw [← Real.rpow_add (by norm_num), show ζ * -(c * Real.logb 2 3) =
        Real.logb 2 3 * (-ζ + -t) by rw [ht]; ring, Real.rpow_mul two_pos.le,
        Real.rpow_logb two_pos (by norm_num) (by norm_num)]
    have i3 : ((2 : ℝ) / 3) ^ (1 - ζ) * 3 ^ (-ζ) = 2 / 3 * 2 ^ (-ζ) := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one, mul_assoc,
        ← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    have i4 : (2 : ℝ) ^ (1 - ζ) = 2 * 2 ^ (-ζ) := by
      rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one]
    have i5 : 2 * (2 : ℝ) ^ (-t) = 1 + 3 ^ (-t) := by
      have h0 : (0 : ℝ) < 2 ^ (-ζ) := Real.rpow_pos_of_pos two_pos _
      rw [i1, i2, i4, ← mul_assoc ((2 / 3 : ℝ) ^ (1 - ζ)), i3] at b3
      have b5 : (2 : ℝ) ^ (-ζ) * (2 * 2 ^ (-t)) = 2 ^ (-ζ) * (1 + 3 ^ (-t)) := by linarith
      exact mul_left_cancel₀ h0.ne' b5
    by_contra hn
    have t0 : 0 < t := mul_pos hz (sub_pos.2 (not_le.1 hn))
    have s0 : 0 < √(3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
    have s2 : √(3 : ℝ) < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
    have j1 : (2 : ℝ) ^ (-t) < √3 ^ (-t) := Real.rpow_lt_rpow_of_neg s0 s2 (neg_lt_zero.2 t0)
    have j2 : √(3 : ℝ) ^ (-t) * √3 ^ (-t) = 3 ^ (-t) := by
      rw [← Real.mul_rpow s0.le s0.le, Real.mul_self_sqrt (by norm_num)]
    nlinarith [sq_nonneg (√(3 : ℝ) ^ (-t) - 1)]
  have c0 : c = 1 := le_antisymm c2 c1
  have ep : (2 : ℝ) ^ (-(-Real.logb 2 p)) = p := by
    rw [neg_neg, Real.rpow_logb two_pos (by norm_num) hp]
  have := lin' (-Real.logb 2 p) (neg_nonneg.2 (Real.logb_nonpos one_lt_two hp.le hp'))
  rw [ep, c0, one_mul, neg_neg] at this
  exact this

/-- **If every plan comes to nothing with the chance `1 − p`, then `log₂ (1/p)` bits are lost.**

* `h`, `hS`, `hp`, `hp'`: `GoalFree.HasNumbers X ζ r`; `S.Ok`; `0 < p`; `p ≤ 1`
* `X`, `ζ`, `r`: the metric and its numbers (implicit), with `h`
* `S`: the prospect (implicit), with `hS`: its laws
* `p`: the chance that the plan is carried out (implicit), with `hp`, `hp'`: `0 < p ≤ 1`

The result is the equation. -/
theorem HasNumbers.thin (h : HasNumbers X ζ r) {S : Prospect} (hS : S.Ok) {p : ℝ} (hp : 0 < p)
    (hp' : p ≤ 1) : X (S.thin p) = X S + Real.logb 2 p := by
  rw [h.ax.thin_eq hS hp hp', h.loss hp hp']

/-- the same for the count.

* `h`, `hS`, `hp`, `hp'`: `GoalFree.HasNumbers X ζ r`; `S.Ok`; `0 < p`; `p ≤ 1`
* `X`, `ζ`, `r`: the metric and its numbers (implicit), with `h`
* `S`: the prospect (implicit), with `hS`: its laws
* `p`: the chance that the plan is carried out (implicit), with `hp`, `hp'`: `0 < p ≤ 1`

The result is the equation. -/
theorem HasNumbers.count_thin (h : HasNumbers X ζ r) {S : Prospect} (hS : S.Ok) {p : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1) :
    (2 : ℝ) ^ (ζ * X (S.thin p)) = p ^ ζ * 2 ^ (ζ * X S) := by
  rw [h.thin hS hp hp', mul_add, Real.rpow_add two_pos, mul_comm]
  congr 1
  rw [mul_comm, Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) hp]

/-- the count of one outcome with its chance, its volume and its time.

* `h`, `hp`, `hp'`, `ha`: `GoalFree.HasNumbers X ζ r`; `0 < p`; `p ≤ 1`; `0 < a`
* `hδ`: `0 ≤ δ`
* `X`, `ζ`, `r`: the metric and its numbers (implicit), with `h`
* `p`, `a`, `δ`: chance, volume and time (implicit), with `hp`, `hp'`: `0 < p ≤ 1`, `ha`: `0 < a`,
  `hδ`: `0 ≤ δ`

The result is the equation. -/
theorem HasNumbers.point (h : HasNumbers X ζ r) {p a δ : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (ha : 0 < a) (hδ : 0 ≤ δ) :
    (2 : ℝ) ^ (ζ * X (Prospect.point p a δ)) = a ^ (1 - ζ) * (p * Real.exp (-(r * δ))) ^ ζ := by
  have e := h.count_thin (ok_point one_pos le_rfl ha hδ) hp hp'
  rw [thin_point hp.le, mul_one, h.sure ha hδ] at e
  rw [e, Real.mul_rpow hp.le (Real.exp_pos _).le]
  ring

end GoalFree

end SafeAgents

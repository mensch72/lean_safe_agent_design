import Trial.Power.RandNeededCount
import Trial.Power.WholeMetricRival

/-!
# Trial: a family of counts for durations with any law, and which conditions each member meets

The counterpart of `WholeCountFamily.lean` for data whose times of arrival may have any law. The
members are `f (1 + ∑ α_y^β v_y^α B(μ_y) g(x_y))` over the waypoints `y`, with the weight `α_y` of
the action, the volume `v_y`, the law `μ_y` of the time of arrival and the count `x_y` after it
(`timeFam`).

* `TimeFamCond` has a condition on `(f, g, β, α, B)` for each of the nine axioms on the count that
  are left (`TimeCountClause`); `timeFam_holds`: under this condition the member meets the axiom.
* `timeFam_power`: if a chance `c` to be there at once is read as `c^ζ` with `ζ ≠ 0`, the power
  `(1/ζ) log₂ (g(V)/g(f(1)))` (`famPower`) meets both axioms on the power of one player.

`RandNeededCountRivals.lean` takes the examples from this family.

**Status**: every theorem is proved in Lean, with the standard axioms only. Definitions for the
proofs: `timeFam`, `TimeFamBase`, `TimeFamCond`.
-/

namespace SafeAgents

open MeasureTheory Set WholeMetric
open scoped ENNReal

namespace WholeCount

/-- **The family of counts**, as functions of the data with any law of the time of arrival.

* `f`: the scale of the count
* `g`: how the count after a waypoint is read
* `β`: the exponent of the weight of the action
* `α`: the exponent of the volume of the state
* `B`: how the law of the time of arrival is read
* `m`: the waypoints

The result is `f (1 + ∑ act^β vol^α B(law) g(later))`. -/
noncomputable def timeFam (f g : ℝ → ℝ) (β α : ℝ) (B : Measure ℝ → ℝ) (m : Multiset TimeDatum) :
    ℝ := f (1 + (m.map fun e => e.act ^ β * e.vol ^ α * B e.law * g e.later).sum)

/-- **What is asked of every member of the family.**

* `f`, `g`, `B`: as in `timeFam`

The result is a proposition, the conjunction of the fields. -/
structure TimeFamBase (f g : ℝ → ℝ) (B : Measure ℝ → ℝ) : Prop where
  /-- the scale is strictly increasing on `[1, ∞)` -/
  f_lt : ∀ x y, 1 ≤ x → x < y → f x < f y
  /-- the count after a waypoint is read as a positive number -/
  g_pos : ∀ x, 1 ≤ x → 0 < g x
  /-- the law of a time of arrival is read as a number that is not negative -/
  B_nonneg : ∀ μ, IsTimeLaw μ → 0 ≤ B μ

/-- **The condition for each axiom.**

* `f`, `g`, `β`, `α`, `B`: as in `timeFam`
* the last argument: the name of the axiom

The result is a proposition. -/
def TimeFamCond (f g : ℝ → ℝ) (β α : ℝ) (B : Measure ℝ → ℝ) : TimeCountClause → Prop
  | .theEnd => f 1 = 1
  | .sameData => β = α
  | .separate => ∃ c, ∀ y, f y = y + c
  | .flat => (∀ y, 1 ≤ y → g (f y) = g (f 1) + (y - 1)) ∧
      ∀ μ ν, IsTimeLaw μ → IsTimeLaw ν → B (μ ∗ ν) = B μ * B ν
  | .sooner => ∀ μ ν, IsTimeLaw μ → IsTimeLaw ν → (∀ t, μ (Iic t) ≤ ν (Iic t)) → B μ ≤ B ν
  | .someWait => ∃ d p : ℝ, 0 < d ∧ 0 < p ∧ p ≤ 1 ∧
      B (ENNReal.ofReal p • Measure.dirac 0) ≤ B (Measure.dirac d)
  | .exchange => ∀ μ μ' ν, IsTimeLaw μ → IsTimeLaw μ' → IsTimeLaw (μ + ν) → IsTimeLaw (μ' + ν) →
      B μ = B μ' → B (μ + ν) = B (μ' + ν)
  | .unit => B (Measure.dirac 0) = 1 ∧ f (1 + g (f 1)) = 2 * f 1
  | .split => ∀ μ (r : ℝ), IsTimeLaw μ → 0 < r → r ≤ 1 →
      B (ENNReal.ofReal r • μ) = r ^ (1 - α) * B μ

section Family

variable {f g : ℝ → ℝ} {β α : ℝ} {B : Measure ℝ → ℝ}

/-- a member of the family, with one waypoint in front.

* `f`, `g`, `β`, `α`, `B`: as in `timeFam` (implicit)
* `e`, `m`: the waypoint and the others

The result is the sum with the term of `e` taken out. -/
theorem timeFam_cons (e : TimeDatum) (m : Multiset TimeDatum) : timeFam f g β α B (e ::ₘ m) =
    f (1 + (e.act ^ β * e.vol ^ α * B e.law * g e.later +
      (m.map fun e => e.act ^ β * e.vol ^ α * B e.law * g e.later).sum)) := by
  rw [timeFam, Multiset.map_cons, Multiset.sum_cons]

/-- without a waypoint a member of the family is `f 1`.

* `f`, `g`, `β`, `α`, `B`: as in `timeFam` (implicit)

The result is that equation. -/
theorem timeFam_zero : timeFam f g β α B 0 = f 1 := by simp [timeFam]

/-- the sum in a member of the family is not negative on good data.

* `hm`: `∀ e ∈ m, e.Good`
* `f`, `g`, `β`, `α`, `B`: as in `timeFam` (implicit)
* `hF`: what is asked of a member
* `m`: the waypoints (implicit), with `hm`: their data are good

The result is that inequality. -/
theorem timeFam_sum_nonneg (hF : TimeFamBase f g B) {m : Multiset TimeDatum}
    (hm : ∀ e ∈ m, e.Good) :
    0 ≤ (m.map fun e => e.act ^ β * e.vol ^ α * B e.law * g e.later).sum := by
  refine Multiset.sum_nonneg fun x hx => ?_
  obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 hx
  have h := hm e he
  exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg h.act_pos.le _)
    (Real.rpow_nonneg h.vol_pos.le _)) (hF.B_nonneg _ h.wait)) (hF.g_pos _ h.one_le).le

/-- the scale takes each value once on `[1, ∞)`.

* `hF`: what is asked of a member
* `hx`, `hy`: `1 ≤ x`; `1 ≤ y`
* `f`, `g`, `B`: as in `timeFam` (implicit), with `hF`: what is asked of a member
* `x`, `y`: two numbers (implicit), with `hx`, `hy`: they are at least 1
* `e`: they have the same value

The result is `x = y`. -/
theorem TimeFamBase.inj (hF : TimeFamBase f g B) {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (e : f x = f y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · exact absurd e (hF.f_lt x y hx h).ne
  · exact h
  · exact absurd e (hF.f_lt y x hy h).ne'

/-- **Each axiom follows from its condition**, for the members of the family.

* `f`, `g`, `β`, `α`, `B`: as in `timeFam` (implicit)
* `hF`: what is asked of a member
* `a`: the axiom
* `ha`: its condition

The result is `a.Holds` for the member. -/
theorem timeFam_holds (hF : TimeFamBase f g B) (a : TimeCountClause)
    (ha : TimeFamCond f g β α B a) : a.Holds (timeFam f g β α B) := by
  have mono : ∀ x y, 1 ≤ x → x ≤ y → f x ≤ f y := fun x y hx hxy => by
    rcases hxy.eq_or_lt with h | h
    · rw [h]
    · exact (hF.f_lt x y hx h).le
  have pos : ∀ {e : TimeDatum}, e.Good → 0 < e.act ^ β * e.vol ^ α := fun h =>
    mul_pos (Real.rpow_pos_of_pos h.act_pos _) (Real.rpow_pos_of_pos h.vol_pos _)
  -- a law that is read as no more gives no more
  have law : ∀ (k : TimeDatum) (μ ν : Measure ℝ) (n : Multiset TimeDatum), k.Good →
      IsTimeLaw μ → B μ ≤ B ν → (∀ a ∈ n, a.Good) →
      timeFam f g β α B ({ k with law := μ } ::ₘ n) ≤
        timeFam f g β α B ({ k with law := ν } ::ₘ n) := fun k μ ν n hk hμ h hn => by
    rw [timeFam_cons, timeFam_cons]
    have hS := timeFam_sum_nonneg (β := β) (α := α) hF hn
    have hg := (hF.g_pos _ hk.one_le).le
    have h0 : 0 ≤ k.act ^ β * k.vol ^ α * B μ * g k.later :=
      mul_nonneg (mul_nonneg (pos hk).le (hF.B_nonneg _ hμ)) hg
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (pos hk).le) hg
    refine mono _ _ ?_ ?_
    · show 1 ≤ 1 + (k.act ^ β * k.vol ^ α * B μ * g k.later + _)
      linarith
    · show 1 + (k.act ^ β * k.vol ^ α * B μ * g k.later + _) ≤
        1 + (k.act ^ β * k.vol ^ α * B ν * g k.later + _)
      linarith
  cases a with
  | theEnd => exact timeFam_zero.trans ha
  | sameData =>
    intro m hm
    obtain rfl : β = α := ha
    rw [timeFam, timeFam, Multiset.map_map]
    refine congrArg (fun x => f (1 + Multiset.sum x)) (Multiset.map_congr rfl fun e he => ?_)
    have h := hm e he
    simp only [Function.comp_apply, TimeDatum.joint, Real.one_rpow, one_mul,
      Real.mul_rpow h.act_pos.le h.vol_pos.le]
  | separate =>
    intro e m n _ _ _
    obtain ⟨c, hc⟩ := ha
    rw [timeFam_cons, timeFam_cons, timeFam, timeFam, hc, hc, hc, hc]
    ring
  | flat =>
    intro k m n hk hm _ _
    have hS := timeFam_sum_nonneg (β := β) (α := α) hF hm
    have hafter : ((m.map k.after).map fun e => e.act ^ β * e.vol ^ α * B e.law * g e.later).sum =
        k.act ^ β * k.vol ^ α * B k.law *
          (m.map fun e => e.act ^ β * e.vol ^ α * B e.law * g e.later).sum := by
      rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun e he => ?_)
      have h := hm e he
      show (k.act * e.act) ^ β * (k.vol * e.vol) ^ α * B (k.law ∗ e.law) * g e.later = _
      rw [ha.2 _ _ hk.wait h.wait, Real.mul_rpow hk.act_pos.le h.act_pos.le,
        Real.mul_rpow hk.vol_pos.le h.vol_pos.le]
      ring
    rw [timeFam_cons, timeFam_cons, Multiset.map_add, Multiset.sum_add, hafter, timeFam_zero]
    refine congrArg (fun x => f (1 + x)) ?_
    show k.act ^ β * k.vol ^ α * B k.law * g (timeFam f g β α B m) + _ =
      k.act ^ β * k.vol ^ α * B k.law * g (f 1) + _
    rw [timeFam, ha.1 _ (by linarith)]
    ring
  | sooner =>
    exact fun k μ n hk hμ hn h => law k k.law μ n hk hk.wait (ha _ _ hk.wait hμ h) hn
  | someWait =>
    obtain ⟨d, p, hd, hp0, hp1, hB⟩ := ha
    exact ⟨d, p, hd, hp0, hp1, fun k n hk hn => law k _ _ n hk (isTimeLaw_now hp1) hB hn⟩
  | exchange =>
    intro k μ ν n hk hμ h1 h2 hn e
    rw [timeFam_cons, timeFam_cons] at e
    have hS := timeFam_sum_nonneg (β := β) (α := α) hF hn
    have hg := hF.g_pos _ hk.one_le
    have t : ∀ μ, IsTimeLaw μ → 0 ≤ k.act ^ β * k.vol ^ α * B μ * g k.later := fun μ h =>
      mul_nonneg (mul_nonneg (pos hk).le (hF.B_nonneg _ h)) hg.le
    have e1 := hF.inj (by linarith [t _ hk.wait]) (by
      show 1 ≤ 1 + (k.act ^ β * k.vol ^ α * B μ * g k.later + _)
      linarith [t _ hμ]) e
    have e2 : k.act ^ β * k.vol ^ α * B k.law * g k.later =
        k.act ^ β * k.vol ^ α * B μ * g k.later := add_right_cancel (add_left_cancel e1)
    have e3 := mul_left_cancel₀ (pos hk).ne' (mul_right_cancel₀ hg.ne' e2)
    rw [timeFam_cons, timeFam_cons]
    show f (1 + (k.act ^ β * k.vol ^ α * B (k.law + ν) * g k.later + _)) =
      f (1 + (k.act ^ β * k.vol ^ α * B (μ + ν) * g k.later + _))
    rw [ha k.law μ ν hk.wait hμ h1 h2 e3]
  | unit =>
    show timeFam f g β α B {⟨1, 1, Measure.dirac 0, timeFam f g β α B 0⟩} =
      2 * timeFam f g β α B 0
    have e : timeFam f g β α B {⟨1, 1, Measure.dirac 0, timeFam f g β α B 0⟩} =
        f (1 + g (f 1)) := by
      rw [← Multiset.cons_zero, timeFam_cons, timeFam_zero]
      simp [ha.1]
    rw [e, timeFam_zero, ha.2]
  | split =>
    intro k v v' n hv hv' hk _
    have hs : 0 < v + v' := add_pos hv hv'
    have part : ∀ u, 0 < u → u ≤ v + v' → u ^ α * B (ENNReal.ofReal (u / (v + v')) • k.law) =
        (v + v') ^ α * (u / (v + v')) * B k.law := fun u hu hu' => by
      have hr : 0 < u / (v + v') := div_pos hu hs
      rw [ha k.law _ hk.wait hr ((div_le_one hs).2 hu'), ← mul_assoc]
      congr 1
      conv_lhs => rw [show u = (v + v') * (u / (v + v')) from (mul_div_cancel₀ u hs.ne').symm]
      rw [mul_div_cancel_left₀ _ hs.ne', Real.mul_rpow hs.le hr.le, mul_assoc,
        ← Real.rpow_add hr, add_sub_cancel, Real.rpow_one]
    rw [timeFam_cons, timeFam_cons, Multiset.map_cons, Multiset.sum_cons]
    refine congrArg (fun x => f (1 + x)) ?_
    show k.act ^ β * (v + v') ^ α * B k.law * g k.later + _ =
      k.act ^ β * v ^ α * B (ENNReal.ofReal (v / (v + v')) • k.law) * g k.later +
        (k.act ^ β * v' ^ α * B (ENNReal.ofReal (v' / (v + v')) • k.law) * g k.later + _)
    rw [mul_assoc (k.act ^ β) (v ^ α), part v hv (by linarith), mul_assoc (k.act ^ β) (v' ^ α),
      part v' hv' (by linarith)]
    field_simp
    ring

/-- **The power of one player that goes with a member of the family** meets both axioms on it.

* `hζ`: `ζ ≠ 0`
* `f`, `g`, `β`, `α`, `B`: as in `timeFam` (implicit)
* `hF`: what is asked of a member
* `ζ`: the exponent of a chance (implicit), with `hζ`: it is not 0
* `hB`: a chance `c` to be there at once is read as `c^ζ`

The result is `PowerAxioms` for the member and `famPower f g ζ`. -/
theorem timeFam_power (hF : TimeFamBase f g B) {ζ : ℝ} (hζ : ζ ≠ 0)
    (hB : ∀ c : ℝ, 0 < c → c ≤ 1 → B (ENNReal.ofReal c • Measure.dirac 0) = c ^ ζ) :
    PowerAxioms (timeFam f g β α B) (famPower f g ζ) := by
  refine ⟨by rw [timeFam_zero, famPower, sub_self, mul_zero],
    fun k n c x x' hc hc1 hx hx' hk hn e => famPower_gate hζ hc (hF.g_pos x hx) ?_⟩
  have h1 : B (Measure.dirac 0) = 1 := by
    have := hB 1 one_pos le_rfl
    rwa [ENNReal.ofReal_one, one_smul, Real.one_rpow] at this
  have hS := timeFam_sum_nonneg (β := β) (α := α) hF hn
  have hw : 0 < k.act ^ β * k.vol ^ α :=
    mul_pos (Real.rpow_pos_of_pos hk.act_pos _) (Real.rpow_pos_of_pos hk.vol_pos _)
  rw [timeFam_cons, timeFam_cons] at e
  have t1 : 0 ≤ k.act ^ β * k.vol ^ α * B (ENNReal.ofReal c • Measure.dirac 0) * g x :=
    mul_nonneg (mul_nonneg hw.le (hF.B_nonneg _ (isTimeLaw_now hc1))) (hF.g_pos x hx).le
  have t2 : 0 ≤ k.act ^ β * k.vol ^ α * B (Measure.dirac 0) * g x' :=
    mul_nonneg (mul_nonneg hw.le (hF.B_nonneg _ (isTimeLaw_dirac le_rfl))) (hF.g_pos x' hx').le
  have e1 := hF.inj (by
    show 1 ≤ 1 + (k.act ^ β * k.vol ^ α * B (ENNReal.ofReal c • Measure.dirac 0) * g x + _)
    linarith) (by
    show 1 ≤ 1 + (k.act ^ β * k.vol ^ α * B (Measure.dirac 0) * g x' + _)
    linarith) e
  have e2 : k.act ^ β * k.vol ^ α * B (ENNReal.ofReal c • Measure.dirac 0) * g x =
      k.act ^ β * k.vol ^ α * B (Measure.dirac 0) * g x' := add_right_cancel (add_left_cancel e1)
  rw [hB c hc hc1, h1, mul_one, mul_assoc] at e2
  exact (mul_left_cancel₀ hw.ne' e2).symm

end Family

end WholeCount

end SafeAgents

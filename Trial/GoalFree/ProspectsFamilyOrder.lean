import Trial.GoalFree.Guess
import Trial.GoalFree.ProspectsFamilyLimits

/-!
# How the family of metrics on prospects depends on its order (trial, for review)

`prospectFamily β ζ r` with `0 < β ≤ 1` are the metrics that meet the list `ProspectOptionAxioms` on
prospects with random times, where plans may come to nothing. For fixed `ζ ≥ 1` and `r ≥ 0`:

* **`prospectFamily_mono`**: the metric does not fall if the order `β` grows. In general, if of two
  metrics that meet the list one is at most the other one on situations, then this holds for all
  prospects (`ProspectOptionAxioms.le_of_limit`).
* **`tendsto_prospectFamily_one`**: for `β → 1` it tends to `ζ` times the individual power,
  `ζ * prospectPower ζ r`.

At the other end, `β → 0`, the metric on situations tends to the regularised version of Klyubin's
empowerment (`betweenPower_zero`). On prospects no metric with these axioms has the order 0
(`not_regProspect`).

**Status**: proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents

open Pool MeasureTheory Set Filter

open scoped ENNReal Topology

namespace GoalFree

open Prospect

variable {β β' ζ r : ℝ}

/-- on situations the family does not fall if the order grows, with the end `β = 1`.

* `β`, `β'`: a number (implicit)
* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `h0`, `h`, `h1`, `hζ`: `0 < β`; `β ≤ β'`; `β' ≤ 1`; `1 ≤ ζ`
* `hT`: `T.Ok`
* `β`, `β'` (implicit), with `h0`: the first order is positive, `h`: it is at most the second one,
  `h1`: this is at most 1
* `ζ` (implicit), with `hζ`: at least 1
* `r`: the rate
* `T`: the situation (implicit), with `hT`: its laws

The result is the inequality. -/
theorem familyPower_mono (h0 : 0 < β) (h : β ≤ β') (h1 : β' ≤ 1) (hζ : 1 ≤ ζ) (r : ℝ)
    {T : Situation} (hT : T.Ok) : familyPower β ζ r T ≤ familyPower β' ζ r T := by
  rcases h1.eq_or_lt with rfl | h1
  · rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · rw [familyPower_one, familyPower_between h0 h]
      exact betweenPower_le_power h0 h hζ r hT
  · rw [familyPower_between h0 (h.trans_lt h1), familyPower_between (h0.trans_le h) h1]
    exact betweenPower_mono h0 h h1 hζ r hT

/-- **The metrics of the family do not fall if the order `β` grows**, on all prospects.

* `β`, `β'`: a number (implicit)
* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `r`: the rate (implicit)
* `h0`, `h`, `h1`, `hζ`: `0 < β`; `β ≤ β'`; `β' ≤ 1`; `1 ≤ ζ`
* `hr`, `hS`: `0 ≤ r`; `S.Ok`
* `β`, `β'` (implicit), with `h0`: the first order is positive, `h`: it is at most the second one,
  `h1`: this is at most 1
* `ζ` (implicit), with `hζ`: at least 1
* `r` (implicit), with `hr`: at least 0
* `S`: the prospect (implicit), with `hS`: its laws

The result is the inequality. -/
theorem prospectFamily_mono (h0 : 0 < β) (h : β ≤ β') (h1 : β' ≤ 1) (hζ : 1 ≤ ζ) (hr : 0 ≤ r)
    {S : Prospect} (hS : S.Ok) : prospectFamily β ζ r S ≤ prospectFamily β' ζ r S := by
  have h0' := h0.trans_le h
  obtain ⟨V, hV, hl⟩ := exists_family_limits h0' h1 hζ hr
  refine (prospectFamily_axioms h0 (h.trans h1) hζ hr).1.le_of_limit
    (prospectFamily_axioms h0' h1 hζ hr).1 (fun T hT => ?_) h0' hV hS (hl S hS).2
  rw [prospectFamily_toProspect h0 (h.trans h1) hζ hr hT, prospectFamily_toProspect h0' h1 hζ hr hT]
  exact familyPower_mono h0 h h1 hζ r hT

/-- at a smaller rate the discounted chance is not smaller.

* `hS`, `hs`, `h`: `S.Ok`; `0 ≤ s`; `s ≤ r`
* `S`: the prospect (implicit), with `hS`: its laws
* `s`, `r`: the rates (implicit), with `hs`: not negative, `h`: the first one is at most the second
* `a`, `y`: a plan and an outcome

The result is the inequality. -/
theorem Prospect.Ok.disc_anti {S : Prospect} (hS : S.Ok) {s : ℝ} (hs : 0 ≤ s) (h : s ≤ r)
    (a : S.Opt) (y : S.Out) : S.disc r a y ≤ S.disc s a y := by
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (hS.meanDisc_le_one hs a y))
    (lintegral_mono_ae ?_)
  have h0 : ∀ᵐ d ∂S.law a y, 0 ≤ d := by
    rw [ae_iff]
    have e : {d : ℝ | ¬0 ≤ d} = Iio 0 := by
      ext d
      simp
    rw [e]
    exact hS.later a y
  filter_upwards [h0] with d hd
  exact ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h hd)))

/-- some plan comes near the best discounted chance of an outcome.

* `r`: the rate (implicit)
* `hS`, `hr`, `hε`: `S.Ok`; `0 ≤ r`; `0 < ε`
* `S`: the prospect (implicit), with `hS`: its laws
* `r` (implicit), with `hr`: at least 0
* `y`: the outcome
* `ε`: the margin (implicit), with `hε`: positive

The result is the plan. -/
theorem Prospect.Ok.exists_near_best {S : Prospect} (hS : S.Ok) (hr : 0 ≤ r) (y : S.Out) {ε : ℝ}
    (hε : 0 < ε) : ∃ a, max (S.best r y - ε) 0 ≤ S.disc r a y := by
  rcases le_or_gt (S.best r y - ε) 0 with h | h
  · obtain ⟨a, _⟩ := hS.some
    exact ⟨a, (max_eq_right h).trans_le (S.disc_nonneg r a y)⟩
  · have h1 : ENNReal.ofReal (S.best r y - ε) < ⨆ a, meanDisc r (S.law a y) := by
      rw [← hS.ofReal_best hr y]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h.le).2 (sub_lt_self _ hε)
    obtain ⟨a, ha⟩ := lt_iSup_iff.1 h1
    exact ⟨a, (max_eq_left h.le).trans_le ((ENNReal.ofReal_le_iff_le_toReal
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hS.meanDisc_le_one hr a y))).1 ha.le)⟩

/-- the values `2^(β X_β)` for an order below 1.

* `β`: a number (implicit)
* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `r`: the rate (implicit)
* `h0`, `h1`, `hζ`, `hr`: `0 < β`; `β < 1`; `1 ≤ ζ`; `0 ≤ r`
* `hS`: `S.Ok`
* `β` (implicit), with `h0`, `h1`: between 0 and 1
* `ζ` (implicit), with `hζ`: at least 1
* `r` (implicit), with `hr`: at least 0
* `S`: the prospect (implicit), with `hS`: its laws

The result is the equation with the greatest sum. -/
theorem two_rpow_prospectFamily (h0 : 0 < β) (h1 : β < 1) (hζ : 1 ≤ ζ) (hr : 0 ≤ r) {S : Prospect}
    (hS : S.Ok) : (2 : ℝ) ^ (β * prospectFamily β ζ r S) = S.bestSum
      ((1 + (ζ - 1) * β) / (1 - β)) (1 + (ζ - 1) * β) (ζ * r * β / (1 + (ζ - 1) * β)) := by
  have hz : (0 : ℝ) < 1 + (ζ - 1) * β := one_pos.trans_le (one_le_betweenExp h0.le hζ)
  rw [prospectFamily, ite_eq_right h1.ne, prospectBetween, ← mul_assoc, mul_one_div_cancel h0.ne',
    one_mul, Real.rpow_logb two_pos (by norm_num) (hS.bestSum_pos (div_nonneg (mul_nonneg
      (mul_nonneg (zero_le_one.trans hζ) hr) h0.le) hz.le) (one_pos.trans
        (one_lt_betweenOrder h0 h1 hζ)) hz.le)]

/-- a lower bound for `2^(β X_β)`: draw evenly among plans that are good for one outcome each.

* `β`: a number (implicit)
* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `r`: the rate (implicit)
* `h0`, `h1`, `hζ`, `hr`: `0 < β`; `β < 1`; `1 ≤ ζ`; `0 ≤ r`
* `hS`, `m0`, `hm`: `S.Ok`; `∀ (y : S.Out), 0 ≤ m y`; `∀ (y : S.Out), m y ≤ S.disc r (h y) y`
* `β` (implicit), with `h0`, `h1`: between 0 and 1
* `ζ` (implicit), with `hζ`: at least 1
* `r` (implicit), with `hr`: at least 0
* `S`: the prospect (implicit), with `hS`: its laws
* `h`: a plan for each outcome
* `m`: numbers that are not negative (implicit), with `m0`, and `hm`: the plan for the outcome `y`
  gives this outcome at least the discounted chance `m y`

The result is the inequality. -/
theorem sum_le_two_rpow_prospectFamily (h0 : 0 < β) (h1 : β < 1) (hζ : 1 ≤ ζ) (hr : 0 ≤ r)
    {S : Prospect} (hS : S.Ok) {h : S.Out → S.Opt} {m : S.Out → ℝ} (m0 : ∀ y, 0 ≤ m y)
    (hm : ∀ y, m y ≤ S.disc r (h y) y) :
    ∑ y, S.vol y ^ (1 - (1 + (ζ - 1) * β)) * ((1 / (Fintype.card S.Out : ℝ))
      ^ ((1 - β) / (1 + (ζ - 1) * β)) * m y) ^ (1 + (ζ - 1) * β)
      ≤ 2 ^ (β * prospectFamily β ζ r S) := by
  have z0 : 0 ≤ ζ := zero_le_one.trans hζ
  have hz : (0 : ℝ) < 1 + (ζ - 1) * β := one_pos.trans_le (one_le_betweenExp h0.le hζ)
  have ho : 0 < (1 + (ζ - 1) * β) / (1 - β) := one_pos.trans (one_lt_betweenOrder h0 h1 hζ)
  have hs : 0 ≤ ζ * r * β / (1 + (ζ - 1) * β) :=
    div_nonneg (mul_nonneg (mul_nonneg z0 hr) h0.le) hz.le
  have hsr : ζ * r * β / (1 + (ζ - 1) * β) ≤ r := by
    rw [div_le_iff₀ hz]
    nlinarith [mul_nonneg hr (sub_nonneg.2 h1.le)]
  obtain ⟨_, y0, _⟩ := hS.some
  have : Nonempty S.Out := ⟨y0⟩
  have hw := evenLaw S.Out
  rw [two_rpow_prospectFamily h0 h1 hζ hr hS]
  refine le_trans (Finset.sum_le_sum fun y _ => ?_) (hS.rowSum_le hs ho hz.le h hw)
  have w0 := hw.1 y
  have d0 := fun j => S.disc_nonneg (ζ * r * β / (1 + (ζ - 1) * β)) (h j) y
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg w0 _) (m0 y))
    ?_ hz.le) (Real.rpow_nonneg (hS.vol y).le _)
  have e1 : (1 - β) / (1 + (ζ - 1) * β) = 1 / ((1 + (ζ - 1) * β) / (1 - β)) :=
    (one_div_div _ _).symm
  rw [e1]
  calc _ ≤ (1 / (Fintype.card S.Out : ℝ)) ^ (1 / ((1 + (ζ - 1) * β) / (1 - β)))
        * S.disc (ζ * r * β / (1 + (ζ - 1) * β)) (h y) y :=
        mul_le_mul_of_nonneg_left ((hm y).trans (hS.disc_anti hs hsr (h y) y))
          (Real.rpow_nonneg w0 _)
    _ = (1 / (Fintype.card S.Out : ℝ) * S.disc (ζ * r * β / (1 + (ζ - 1) * β)) (h y) y
        ^ ((1 + (ζ - 1) * β) / (1 - β))) ^ (1 / ((1 + (ζ - 1) * β) / (1 - β))) := by
        rw [Real.mul_rpow w0 (Real.rpow_nonneg (d0 y) _), ← Real.rpow_mul (d0 y),
          mul_one_div_cancel ho.ne', Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (mul_nonneg w0 (Real.rpow_nonneg (d0 y) _))
        (Finset.single_le_sum (f := fun j => 1 / (Fintype.card S.Out : ℝ)
          * S.disc (ζ * r * β / (1 + (ζ - 1) * β)) (h j) y ^ ((1 + (ζ - 1) * β) / (1 - β)))
          (fun j _ => mul_nonneg w0 (Real.rpow_nonneg (d0 j) _)) (Finset.mem_univ y))
        (one_div_pos.2 ho).le

/-- **For `β → 1` the metrics of the family tend to `ζ` times the individual power**, on all
prospects.

* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `r`: the rate (implicit)
* `hζ`, `hr`, `hS`: `1 ≤ ζ`; `0 ≤ r`; `S.Ok`
* `ζ` (implicit), with `hζ`: at least 1
* `r` (implicit), with `hr`: at least 0
* `S`: the prospect (implicit), with `hS`: its laws

The result is the limit from below. -/
theorem tendsto_prospectFamily_one (hζ : 1 ≤ ζ) (hr : 0 ≤ r) {S : Prospect} (hS : S.Ok) :
    Tendsto (fun β => prospectFamily β ζ r S) (𝓝[<] 1) (𝓝 (ζ * prospectPower ζ r S)) := by
  have z0 : 0 < ζ := one_pos.trans_le hζ
  have near : ∀ᶠ β in 𝓝[<] (1 : ℝ), β ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have e1 : prospectFamily 1 ζ r S = ζ * prospectPower ζ r S := by
    rw [prospectFamily, ite_eq_left rfl]
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => near.mono fun β hβ =>
    (prospectFamily_mono hβ.1 hβ.2.le le_rfl hζ hr hS).trans_lt (e1.trans_lt ha)⟩
  have h1 : (2 : ℝ) ^ a < ∑ y, S.vol y ^ (1 - ζ) * S.best r y ^ ζ :=
    (Real.rpow_lt_rpow_of_exponent_lt one_lt_two ha).trans_eq (two_rpow_prospectPower z0 hr hS)
  have l : Tendsto (fun ε : ℝ => ∑ y, S.vol y ^ (1 - ζ) * (max (S.best r y - ε) 0) ^ ζ) (𝓝[>] 0)
      (𝓝 (∑ y, S.vol y ^ (1 - ζ) * S.best r y ^ ζ)) := by
    have c : Continuous fun ε : ℝ =>
        ∑ y, S.vol y ^ (1 - ζ) * (max (S.best r y - ε) 0) ^ ζ :=
      continuous_finsetSum _ fun y _ => continuous_const.mul
        (((continuous_const.sub continuous_id).max continuous_const).rpow_const
          fun _ => Or.inr z0.le)
    refine ((c.tendsto 0).mono_left nhdsWithin_le_nhds).trans_eq (congrArg 𝓝 ?_)
    exact Finset.sum_congr rfl fun y _ => by rw [sub_zero, max_eq_left (S.best_nonneg r y)]
  obtain ⟨ε, hε, ε0⟩ := ((l.eventually (lt_mem_nhds h1)).and self_mem_nhdsWithin).exists
  choose h hh using fun y => hS.exists_near_best hr y ε0
  obtain ⟨_, y0, _⟩ := hS.some
  have n0 : (0 : ℝ) < 1 / (Fintype.card S.Out : ℝ) :=
    one_div_pos.2 (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨y0⟩))
  have cz : ContinuousAt (fun β : ℝ => 1 + (ζ - 1) * β) 1 := by fun_prop
  have ez : 1 + (ζ - 1) * (1 : ℝ) = ζ := by ring
  have G : Tendsto (fun β : ℝ => ∑ y, S.vol y ^ (1 - (1 + (ζ - 1) * β))
      * ((1 / (Fintype.card S.Out : ℝ)) ^ ((1 - β) / (1 + (ζ - 1) * β))
        * max (S.best r y - ε) 0) ^ (1 + (ζ - 1) * β)) (𝓝 1)
      (𝓝 (∑ y, S.vol y ^ (1 - ζ) * (max (S.best r y - ε) 0) ^ ζ)) := by
    refine tendsto_finsetSum _ fun y _ => ?_
    have c1 : ContinuousAt (fun β : ℝ => S.vol y ^ (1 - (1 + (ζ - 1) * β))) 1 :=
      (Real.continuousAt_const_rpow (hS.vol y).ne').comp (continuousAt_const.sub cz)
    have c2 : ContinuousAt (fun β : ℝ => (1 / (Fintype.card S.Out : ℝ))
        ^ ((1 - β) / (1 + (ζ - 1) * β))) 1 :=
      (Real.continuousAt_const_rpow n0.ne').comp ((continuousAt_const.sub continuousAt_id).div cz
        (ez.trans_ne z0.ne'))
    have c3 := c1.mul ((c2.mul (continuousAt_const (y := max (S.best r y - ε) 0))).rpow cz
      (Or.inr (z0.trans_eq ez.symm)))
    have e5 : S.vol y ^ (1 - (1 + (ζ - 1) * (1 : ℝ))) * ((1 / (Fintype.card S.Out : ℝ))
        ^ ((1 - (1 : ℝ)) / (1 + (ζ - 1) * (1 : ℝ))) * max (S.best r y - ε) 0)
          ^ (1 + (ζ - 1) * (1 : ℝ)) = S.vol y ^ (1 - ζ) * max (S.best r y - ε) 0 ^ ζ := by
      rw [ez, sub_self, zero_div, Real.rpow_zero, one_mul]
    rw [← e5]
    exact c3
  have R : Tendsto (fun β : ℝ => (2 : ℝ) ^ (β * a)) (𝓝 1) (𝓝 (2 ^ a)) := by
    have c : Continuous fun β : ℝ => (2 : ℝ) ^ (β * a) :=
      (Real.continuous_const_rpow two_ne_zero).comp (continuous_id.mul continuous_const)
    simpa only [one_mul] using c.tendsto 1
  have ev := (R.eventually_lt G hε).filter_mono (nhdsWithin_le_nhds (s := Iio 1))
  filter_upwards [ev, near] with β h2 hβ
  have h3 := h2.trans_le (sum_le_two_rpow_prospectFamily hβ.1 hβ.2 hζ hr hS
    (fun y => le_max_right _ _) hh)
  exact lt_of_mul_lt_mul_left ((Real.rpow_lt_rpow_left_iff one_lt_two).1 h3) hβ.1.le

end GoalFree

end SafeAgents

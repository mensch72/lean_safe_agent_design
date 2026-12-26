import Trial.GoalFree.Between

/-!
# The metrics between Klyubin's empowerment and power grow with their order (trial, for review)

`betweenPower β ζ r` is the metric that takes the mean of order `β` of the numbers of options after
a lot that is seen (`Between.lean`).

* `betweenPower_mono`: for `0 < β ≤ β' < 1` the metric of order `β` is at most that of order `β'`.
* `betweenPower_le_power`: each is at most `ζ` times the individual power.
* `betweenPower_sure`: for a sure outcome all have the same value, `−(ζ − 1) log₂ a − ζ r δ log₂ e`,
  so the order matters only where there is a choice or chance.

The proofs use Hölder's inequality in the form `∑ f^t g^(1−t) ≤ (∑ f)^t (∑ g)^(1−t)`
(`sum_rpow_mul_rpow_le`), first over the plans, then over the outcomes. The limits at the two ends
are in `Trial/GoalFree/BetweenEnds.lean`.

**Status**: proved with the standard axioms only; no `sorry`; no new definition.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {β ζ r : ℝ}

/-! ### A form of Hölder's inequality -/

/-- `∑ f^t g^(1−t) ≤ (∑ f)^t (∑ g)^(1−t)`.

* `s`: a finite set of indices
* `hf`, `hg`, `t0`, `t1`: `∀ (i : ι), 0 ≤ f i`; `∀ (i : ι), 0 ≤ g i`; `0 < t`; `t < 1`
* `ι`: the index (implicit), with `s`: the finitely many places that are added up
* `f`, `g`: two families of numbers (implicit), with `hf`, `hg`: none is negative
* `t`: the exponent (implicit), with `t0`, `t1`: between 0 and 1

The result is the inequality. -/
theorem sum_rpow_mul_rpow_le {ι : Type} (s : Finset ι) {f g : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hg : ∀ i, 0 ≤ g i) {t : ℝ} (t0 : 0 < t) (t1 : t < 1) :
    ∑ i ∈ s, f i ^ t * g i ^ (1 - t) ≤ (∑ i ∈ s, f i) ^ t * (∑ i ∈ s, g i) ^ (1 - t) := by
  have h2 : 0 < 1 - t := sub_pos.2 t1
  have hpq : (1 / t).HolderConjugate (1 / (1 - t)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [lt_div_iff₀ t0, one_mul]; exact t1, ?_⟩
    rw [one_div, inv_inv, one_div, inv_inv]
    ring
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg s (f := fun i => f i ^ t)
    (g := fun i => g i ^ (1 - t)) hpq (fun i _ => Real.rpow_nonneg (hf i) _)
    fun i _ => Real.rpow_nonneg (hg i) _
  have e1 : ∀ i, (f i ^ t) ^ (1 / t) = f i := fun i => by
    rw [← Real.rpow_mul (hf i), mul_one_div_cancel t0.ne', Real.rpow_one]
  have e2 : ∀ i, (g i ^ (1 - t)) ^ (1 / (1 - t)) = g i := fun i => by
    rw [← Real.rpow_mul (hg i), mul_one_div_cancel h2.ne', Real.rpow_one]
  simpa only [e1, e2, one_div_one_div] using h

/-! ### The metric grows with its order -/

/-- one term of the sum for a smaller order, bounded by the term for a greater order and the chance
of the outcome.

* `[Fintype ι]`: `ι` is finite
* `h0`, `h`, `h1`, `hζ`: `0 < β`; `β < β'`; `β' < 1`; `1 ≤ ζ`
* `hu`, `hp`, `hW`: `0 < u`; `∀ (i : ι), 0 ≤ p i`; `∀ (i : ι), 0 ≤ W i`
* `β`, `β'`: the two orders (implicit), with `h0`, `h`, `h1`: `0 < β < β' < 1`
* `ζ`: the exponent of the chances (implicit), with `hζ`: at least 1
* `u`: the weight of the outcome (implicit), with `hu`: positive
* `ι`: the plans, finitely many (implicit)
* `p`: the chances of the plans (implicit), with `hp`: none is negative
* `W`: the chance of the outcome under each plan (implicit), with `hW`: none is negative

The result is the inequality. -/
theorem betweenTerm_le {β' : ℝ} (h0 : 0 < β) (h : β < β') (h1 : β' < 1) (hζ : 1 ≤ ζ) {u : ℝ}
    (hu : 0 < u) {ι : Type} [Fintype ι] {p W : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hW : ∀ i, 0 ≤ W i) :
    u ^ β * (∑ i, p i * W i ^ ((1 + (ζ - 1) * β) / (1 - β))) ^ (1 - β)
      ≤ (u ^ β' * (∑ i, p i * W i ^ ((1 + (ζ - 1) * β') / (1 - β'))) ^ (1 - β')) ^ (β / β')
        * (∑ i, p i * W i) ^ (1 - β / β') := by
  have h0' : 0 < β' := h0.trans h
  have hb : 0 < 1 - β := sub_pos.2 (h.trans h1)
  have hb' : 0 < 1 - β' := sub_pos.2 h1
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = β * (1 - β') / ((1 - β) * β') := ⟨_, rfl⟩
  have τ0 : 0 < τ := hτ ▸ div_pos (mul_pos h0 hb') (mul_pos hb h0')
  have τ1 : τ < 1 := by
    rw [hτ, div_lt_one (mul_pos hb h0')]
    nlinarith
  have e0 : 0 < (1 + (ζ - 1) * β) / (1 - β) :=
    one_pos.trans (one_lt_betweenOrder h0 (h.trans h1) hζ)
  have e0' : 0 < (1 + (ζ - 1) * β') / (1 - β') := one_pos.trans (one_lt_betweenOrder h0' h1 hζ)
  have t1 : β / β' < 1 := (div_lt_one h0').2 h
  have hA : 0 ≤ ∑ i, p i * W i ^ ((1 + (ζ - 1) * β') / (1 - β')) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (Real.rpow_nonneg (hW i) _)
  have hq : 0 ≤ ∑ i, p i * W i := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hW i)
  have key : ∑ i, p i * W i ^ ((1 + (ζ - 1) * β) / (1 - β))
      ≤ (∑ i, p i * W i ^ ((1 + (ζ - 1) * β') / (1 - β'))) ^ τ * (∑ i, p i * W i) ^ (1 - τ) := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (sum_rpow_mul_rpow_le
      Finset.univ (fun i => mul_nonneg (hp i) (Real.rpow_nonneg (hW i) _))
      (fun i => mul_nonneg (hp i) (hW i)) τ0 τ1)
    rcases (hp i).eq_or_lt with hp0 | hp0
    · rw [← hp0, zero_mul, zero_mul, Real.zero_rpow τ0.ne', zero_mul]
    rcases (hW i).eq_or_lt with hW0 | hW0
    · rw [← hW0, Real.zero_rpow e0.ne', Real.zero_rpow e0'.ne', mul_zero, Real.zero_rpow τ0.ne',
        zero_mul]
    · rw [Real.mul_rpow hp0.le (Real.rpow_nonneg hW0.le _), Real.mul_rpow hp0.le hW0.le,
        mul_mul_mul_comm, ← Real.rpow_add hp0, add_sub_cancel, Real.rpow_one,
        ← Real.rpow_mul hW0.le, ← Real.rpow_add hW0]
      congr 2
      rw [hτ]
      field_simp
      ring
  have e1 : τ * (1 - β) = (1 - β') * (β / β') := by
    rw [hτ]
    field_simp
  have e2 : (1 - τ) * (1 - β) = 1 - β / β' := by
    rw [sub_mul, e1]
    field_simp
    ring
  calc _ ≤ u ^ β * ((∑ i, p i * W i ^ ((1 + (ζ - 1) * β') / (1 - β'))) ^ τ
        * (∑ i, p i * W i) ^ (1 - τ)) ^ (1 - β) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ =>
        mul_nonneg (hp i) (Real.rpow_nonneg (hW i) _)) key hb.le) (Real.rpow_nonneg hu.le _)
    _ = _ := by
      rw [Real.mul_rpow (Real.rpow_nonneg hA _) (Real.rpow_nonneg hq _), ← Real.rpow_mul hA,
        ← Real.rpow_mul hq, e1, e2, Real.mul_rpow (Real.rpow_nonneg hu.le _)
          (Real.rpow_nonneg hA _), ← Real.rpow_mul hu.le, ← Real.rpow_mul hA,
        mul_div_cancel₀ _ h0'.ne', mul_assoc]

/-- **the metric grows with its order.**

* `h0`, `h`, `h1`, `hζ`: `0 < β`; `β ≤ β'`; `β' < 1`; `1 ≤ ζ`
* `hS`: `S.Ok`
* `β`, `β'`: the two orders (implicit), with `h0`, `h`, `h1`: `0 < β ≤ β' < 1`
* `ζ`: the exponent of the chances (implicit), with `hζ`: at least 1
* `r`: the rate of time
* `S`: the situation (implicit), with `hS`: its laws hold

The result is the inequality. -/
theorem betweenPower_mono {β' : ℝ} (h0 : 0 < β) (h : β ≤ β') (h1 : β' < 1) (hζ : 1 ≤ ζ) (r : ℝ)
    {S : Situation} (hS : S.Ok) : betweenPower β ζ r S ≤ betweenPower β' ζ r S := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  have h0' : 0 < β' := h0.trans h
  have hv := betweenValue_pos h0' h1 hζ r hS
  have key : betweenValue β ζ r S ≤ betweenValue β' ζ r S ^ (β / β') := by
    have : Nonempty {p : S.menu.Opt → ℝ // IsLaw p} := exists_law S.menu
    refine ciSup_le fun p => ?_
    have hq := play_law hS.menu p.2
    have a0 : ∀ y, 0 ≤ outWeight ζ r S y ^ β' * (∑ i, p.1 i
        * S.menu.law i y ^ ((1 + (ζ - 1) * β') / (1 - β'))) ^ (1 - β') := fun y =>
      mul_nonneg (Real.rpow_nonneg (outWeight_pos ζ r hS y).le _) (Real.rpow_nonneg
        (Finset.sum_nonneg fun i _ => mul_nonneg (p.2.1 i)
          (Real.rpow_nonneg (law_nonneg hS y i) _)) _)
    have s0 : 0 ≤ betweenSum β' ζ r S p.1 := Finset.sum_nonneg fun y _ => a0 y
    refine (Finset.sum_le_sum fun y _ => betweenTerm_le h0 h h1 hζ (outWeight_pos ζ r hS y) p.2.1
      fun i => law_nonneg hS y i).trans ?_
    refine (sum_rpow_mul_rpow_le Finset.univ a0 hq.1 (div_pos h0 h0')
      ((div_lt_one h0').2 h)).trans ?_
    rw [show ∑ y, play S.menu p.1 y = 1 from hq.2, Real.one_rpow, mul_one]
    refine Real.rpow_le_rpow s0 ?_ (div_pos h0 h0').le
    show betweenSum β' ζ r S p.1 ≤ _
    rw [betweenSum_eq_orderSum h0' h1 hζ r hS p.2.1, betweenValue_eq_orderValue h0' h1 hζ r hS]
    exact orderSum_le (one_pos.trans (one_lt_betweenOrder h0' h1 hζ))
      (zero_le_one.trans (one_le_betweenExp h0'.le hζ)) _ p.2
  have hl := Real.logb_le_logb_of_le one_lt_two (betweenValue_pos h0 (h.trans h1) hζ r hS) key
  rw [Real.logb_rpow_eq_mul_logb_of_pos hv] at hl
  calc _ ≤ 1 / β * (β / β' * Real.logb 2 (betweenValue β' ζ r S)) :=
        mul_le_mul_of_nonneg_left hl (one_div_pos.2 h0).le
    _ = _ := by
      rw [betweenPower]
      field_simp

/-! ### The bound by individual power -/

/-- **each metric of the family is at most `ζ` times the individual power.**

* `β`: a number (implicit)
* `h0`, `h1`, `hζ`, `hS`: `0 < β`; `β < 1`; `1 ≤ ζ`; `S.Ok`
* `β` (implicit), with `h0`, `h1`: between 0 and 1
* `ζ`: the exponent of the chances (implicit), with `hζ`: at least 1
* `r`: the rate of time
* `S`: the situation (implicit), with `hS`: its laws hold

The result is the inequality. -/
theorem betweenPower_le_power (h0 : 0 < β) (h1 : β < 1) (hζ : 1 ≤ ζ) (r : ℝ) {S : Situation}
    (hS : S.Ok) : betweenPower β ζ r S ≤ ζ * power ζ r S := by
  have hb : 0 < 1 - β := sub_pos.2 h1
  have z0 : 0 < ζ := one_pos.trans_le hζ
  have m0 : ∀ y, 0 ≤ S.menu.reach y := Menu.reach_nonneg hS.menu
  have hV := value_pos ζ r hS
  have e : value ζ r S = ∑ y, outWeight ζ r S y * S.menu.reach y ^ ζ :=
    Finset.sum_congr rfl fun y _ => by
      rw [outWeight, Real.mul_rpow (Real.exp_pos _).le (m0 y), mul_assoc]
  have key : betweenValue β ζ r S ≤ value ζ r S ^ β := by
    have : Nonempty {p : S.menu.Opt → ℝ // IsLaw p} := exists_law S.menu
    refine ciSup_le fun p => ?_
    have hq := play_law hS.menu p.2
    have term : ∀ y, outWeight ζ r S y ^ β * (∑ i, p.1 i
        * S.menu.law i y ^ ((1 + (ζ - 1) * β) / (1 - β))) ^ (1 - β)
        ≤ (outWeight ζ r S y * S.menu.reach y ^ ζ) ^ β * play S.menu p.1 y ^ (1 - β) := fun y => by
      have hu := outWeight_pos ζ r hS y
      have s1 : ∑ i, p.1 i * S.menu.law i y ^ ((1 + (ζ - 1) * β) / (1 - β))
          ≤ S.menu.reach y ^ (ζ * β / (1 - β)) * play S.menu p.1 y := by
        rw [play, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have w0 := law_nonneg hS y i
        rcases w0.eq_or_lt with hw | hw
        · rw [← hw, Real.zero_rpow (one_pos.trans (one_lt_betweenOrder h0 h1 hζ)).ne']
          simp
        · have : S.menu.law i y ^ ((1 + (ζ - 1) * β) / (1 - β))
              = S.menu.law i y ^ (ζ * β / (1 - β)) * S.menu.law i y := by
            nth_rewrite 3 [← Real.rpow_one (S.menu.law i y)]
            rw [← Real.rpow_add hw]
            congr 1
            field_simp
            ring
          rw [this, mul_left_comm]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow w0 (S.menu.le_reach y i)
            (div_pos (mul_pos z0 h0) hb).le) (mul_nonneg (p.2.1 i) w0)
      calc _ ≤ outWeight ζ r S y ^ β
            * (S.menu.reach y ^ (ζ * β / (1 - β)) * play S.menu p.1 y) ^ (1 - β) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ =>
            mul_nonneg (p.2.1 i) (Real.rpow_nonneg (law_nonneg hS y i) _)) s1 hb.le)
            (Real.rpow_nonneg hu.le _)
        _ = _ := by
          rw [Real.mul_rpow (Real.rpow_nonneg (m0 y) _) (hq.1 y), ← Real.rpow_mul (m0 y),
            div_mul_cancel₀ _ hb.ne', Real.mul_rpow hu.le (Real.rpow_nonneg (m0 y) _),
            ← Real.rpow_mul (m0 y), mul_assoc]
    refine (Finset.sum_le_sum fun y _ => term y).trans ?_
    refine (sum_rpow_mul_rpow_le Finset.univ (fun y => mul_nonneg (outWeight_pos ζ r hS y).le
      (Real.rpow_nonneg (m0 y) _)) hq.1 h0 h1).trans (le_of_eq ?_)
    rw [show ∑ y, play S.menu p.1 y = 1 from hq.2, Real.one_rpow, mul_one, e]
  have hl := Real.logb_le_logb_of_le one_lt_two (betweenValue_pos h0 h1 hζ r hS) key
  rw [Real.logb_rpow_eq_mul_logb_of_pos hV] at hl
  calc _ ≤ 1 / β * (β * Real.logb 2 (value ζ r S)) :=
        mul_le_mul_of_nonneg_left hl (one_div_pos.2 h0).le
    _ = _ := by
      rw [power]
      field_simp

/-! ### Sure outcomes -/

/-- **a sure outcome has the same value under all metrics of the family.**

* `β`: a number (implicit)
* `h0`, `ha`: `β ≠ 0`; `0 < a`
* `β` (implicit), with `h0`: not 0
* `ζ`, `r`: the exponent of the chances and the rate of time
* `a`: the volume of the outcome (implicit), with `ha`: positive
* `δ`: its delay

The result is the equation. -/
theorem betweenPower_sure (h0 : β ≠ 0) (ζ r : ℝ) {a : ℝ} (ha : 0 < a) (δ : ℝ) :
    betweenPower β ζ r (sure a δ) = -((ζ - 1) * Real.logb 2 a) - ζ * r / Real.log 2 * δ := by
  have hu : 0 < a ^ (1 - ζ) * Real.exp (-(r * δ)) ^ ζ :=
    mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos (Real.exp_pos _) _)
  have e : ∀ p : (sure a δ).menu.Opt → ℝ, IsLaw p → betweenSum β ζ r (sure a δ) p
      = (a ^ (1 - ζ) * Real.exp (-(r * δ)) ^ ζ) ^ β := fun p hp => by
    have h1 : ∑ i : (sure a δ).menu.Opt, p i * (1 : ℝ) ^ ((1 + (ζ - 1) * β) / (1 - β)) = 1 := by
      simp only [Real.one_rpow, mul_one]
      exact hp.2
    show ∑ _y : Unit, (a ^ (1 - ζ) * Real.exp (-(r * δ)) ^ ζ) ^ β
      * (∑ i : (sure a δ).menu.Opt, p i * (1 : ℝ) ^ ((1 + (ζ - 1) * β) / (1 - β))) ^ (1 - β) = _
    rw [h1, Real.one_rpow, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul]
  have : Nonempty {p : (sure a δ).menu.Opt → ℝ // IsLaw p} := exists_law (sure a δ).menu
  have ev : betweenValue β ζ r (sure a δ) = (a ^ (1 - ζ) * Real.exp (-(r * δ)) ^ ζ) ^ β := by
    have gen : ∀ {κ : Type} [Nonempty κ] (f : κ → ℝ) (c : ℝ), (∀ i, f i = c) → ⨆ i, f i = c :=
      fun f c h => by rw [iSup_congr h, ciSup_const]
    exact gen _ _ fun p => e p.1 p.2
  have h2 : Real.logb 2 (Real.exp (-(r * δ))) = -(r * δ) / Real.log 2 := by
    rw [Real.logb, Real.log_exp]
  rw [betweenPower, ev, Real.logb_rpow_eq_mul_logb_of_pos hu, ← mul_assoc, one_div_mul_cancel h0,
    one_mul, Real.logb_mul (Real.rpow_pos_of_pos ha _).ne'
      (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne', Real.logb_rpow_eq_mul_logb_of_pos ha,
    Real.logb_rpow_eq_mul_logb_of_pos (Real.exp_pos _), h2]
  ring

end GoalFree

end SafeAgents

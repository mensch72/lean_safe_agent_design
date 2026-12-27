import Trial.GoalFree.LowPowerAbove
import Trial.GoalFree.LowPowerBelow
import Trial.GoalFree.OrderLoss

/-!
# A mean of negative order after a seen lot leaves only `lowPower`; no order is above 1

* `SureForm.eq_lowPower`: let `X` meet the axioms on options, and let it take the mean of the order
  `β < 0` of the numbers of options after a seen lot. If `1 + b β > 0`, with the exponent `b` of the
  volumes, then `X` is `lowPower β ζ r` with `ζ = 1 + b`. (`1 + b β` is never negative, by
  `SureForm.mul_order_le_one`; for 0 see `EveryOrder.lean`.)
* `SureForm.order_le_one`: no metric that meets the axioms has an order above 1.

**The proof of the second.** With the chance `1/n` the human has a free choice among `n` things,
otherwise one further outcome is sure. This situation can be made from another one: a seen lot draws
one of the `n` things, and the human only decides whether this thing is to occur or the further
outcome. After each result of this lot there are two outcomes, so at most one bit. But with the
order `β > 1` the first situation has at least `n^(1 − 1/β)` options, which is unbounded.
-/

namespace SafeAgents

open Pool Filter Topology

namespace GoalFree

variable {X : Situation → ℝ} {b s ρ β ζ r : ℝ}

/-- **the loss is the least sum over the outcomes.**

* `h`, `h0`, `hr`, `hq`, `hS`: `GoalFree.SureForm X b s`; `0 < ρ`; `GoalFree.AxiomSeenLotMean (-ρ)
  X`; `b * ρ < 1`; `S.Ok`
* `X`: the metric (implicit), with `h`: it meets the shared axioms, and sure outcomes have the right
  number of options, `hr`: after a seen lot it takes the mean of order `−ρ`
* `b`, `s`: the exponent of the volumes and the rate of the delays (implicit), with `hq`: `b ρ < 1`
* `ρ`: the number that fixes the order `−ρ` (implicit), with `h0`: positive
* `S`: the situation (implicit), with `hS`: its laws

The result is the equation; the infimum is over the laws on the plans. -/
theorem SureForm.loss_eq (h : SureForm X b s) (h0 : 0 < ρ) (hr : AxiomSeenLotMean (-ρ) X)
    (hq : b * ρ < 1) {S : Situation} (hS : S.Ok) :
    (2 : ℝ) ^ (-ρ * X S) = ⨅ p : {p : S.menu.Opt → ℝ // IsLaw p},
      betweenSum (-ρ) (1 + b) (s * Real.log 2 / (1 + b)) S p.1 := by
  obtain ⟨p, hp, le⟩ := h.exists_sum_le_loss h0 hr hq hS
  have ge : ∀ p : {p : S.menu.Opt → ℝ // IsLaw p}, (2 : ℝ) ^ (-ρ * X S)
      ≤ betweenSum (-ρ) (1 + b) (s * Real.log 2 / (1 + b)) S p.1 := fun p => by
    rw [betweenSum_low h.vol]
    exact h.loss_le_sum h0 hr hq hS p.2
  have : Nonempty {p : S.menu.Opt → ℝ // IsLaw p} := ⟨⟨p, hp⟩⟩
  exact le_antisymm (le_ciInf ge)
    ((ciInf_le ⟨_, Set.forall_mem_range.2 ge⟩ (⟨p, hp⟩ : {p // IsLaw p})).trans le)

/-- **With a mean of negative order after a seen lot the metric is `lowPower`.**

* `h`, `hm`, `h0`, `hz`, `hS`: `GoalFree.SureForm X b s`; `GoalFree.AxiomSeenLotMean β X`; `β < 0`;
  `0 < 1 + b * β`; `S.Ok`
* `X`: the metric (implicit), with `h`: it meets the shared axioms, and sure outcomes have the right
  number of options, `hm`: after a seen lot it takes the mean of order `β`
* `b`, `s`: the exponent of the volumes and the rate of the delays (implicit)
* `β`: the order (implicit), with `h0`: negative, `hz`: not at the boundary
* `S`: the situation (implicit), with `hS`: its laws

The result is the equation, with `ζ = 1 + b` and `r = s log 2/(1 + b)`. -/
theorem SureForm.eq_lowPower (h : SureForm X b s) (hm : AxiomSeenLotMean β X) (h0 : β < 0)
    (hz : 0 < 1 + b * β) {S : Situation} (hS : S.Ok) :
    X S = lowPower β (1 + b) (s * Real.log 2 / (1 + b)) S := by
  obtain ⟨ρ, rfl⟩ : ∃ ρ, β = -ρ := ⟨-β, (neg_neg β).symm⟩
  have hρ : 0 < ρ := by linarith
  unfold lowPower
  rw [← h.loss_eq hρ hm (by linarith) hS, Real.logb_rpow two_pos (by norm_num), ← mul_assoc,
    one_div_mul_cancel h0.ne, one_mul]

/-- **The order of the mean after a seen lot is at most 1.**

* `h`, `hm`: `GoalFree.SureForm X b s`; `GoalFree.AxiomSeenLotMean β X`
* `X`: the metric (implicit), with `h`: it meets the shared axioms, and sure outcomes have the right
  number of options, `hm`: after a seen lot it takes the mean of order `β`
* `b`, `s`: the exponent of the volumes and the rate of the delays (implicit)
* `β`: the order (implicit)

The result is the inequality. -/
theorem SureForm.order_le_one (h : SureForm X b s) (hm : AxiomSeenLotMean β X) : β ≤ 1 := by
  by_contra hl
  push Not at hl
  have key : ∀ n : ℕ, 2 ≤ n → (n : ℝ) ^ (β - 1) ≤ 2 ^ β := fun n hn => by
    have n0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have n1 : (1 : ℝ) < n := by exact_mod_cast hn
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have c0 : (0 : ℝ) < 1 / n := one_div_pos.2 n0
    have c1 : (1 : ℝ) / n < 1 := (div_lt_one n0).2 n1
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 / (1 - 1 / n) := ⟨_, rfl⟩
    have a0 : 0 < a := ha ▸ one_div_pos.2 (sub_pos.2 c1)
    have ea : (1 - 1 / (n : ℝ)) * a = 1 := by rw [ha, mul_one_div_cancel (sub_pos.2 c1).ne']
    have ok1 : (GoalFree.sure a 0).Ok := ok_sure a0 le_rfl
    have okL := ok_either (ok_freeChoice (Fin n)) ok1 c0 c1
    have g1 : ∑ _ : Fin n, (1 : ℝ) / n = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div_cancel n0.ne']
    have le : X ((freeChoice (Fin n)).either (1 / n) (GoalFree.sure a 0)) ≤ 1 := by
      have okB : ∀ c : Fin n, (bare ⟨Fin n × Unit, fun i (t : Bool) =>
          if (decide (c = i.1)) = t then (1 : ℝ) else 0⟩ : Situation).Ok := fun c =>
        ok_bare fun i => ⟨fun t => by positivity, by simp⟩
      refine (le_of_simulated h.shared
        (T := (freeChoice (Fin n)).either (1 / n) (GoalFree.sure a 0))
        (ok_lot (fun _ => c0) g1 okB) okL
        (mergeBy fun w : Σ _ : Fin n, Bool => (cond w.2 (Sum.inl w.1) (Sum.inr ()) : Fin n ⊕ Unit))
        (mergeBy_channel _) ?_ ?_ ?_).trans
          (lot_le_of h.shared (fun _ => c0) g1 okB
            fun c => (h.le_logb (okB c)).trans (le_of_eq ?_))
      · show ∀ z : Fin n ⊕ Unit,
          Sum.elim (fun _ => 1 / (n : ℝ) * 1) (fun _ => (1 - 1 / (n : ℝ)) * a) z
          = ∑ w : Σ _ : Fin n, Bool, 1 / (n : ℝ) * 1
            * mergeBy (fun w : Σ _ : Fin n, Bool =>
              (cond w.2 (Sum.inl w.1) (Sum.inr ()) : Fin n ⊕ Unit)) w z
        rintro (c | u)
        · rw [Fintype.sum_sigma]
          simp [mergeBy]
        · rw [Fintype.sum_sigma]
          simp only [Fintype.sum_bool, mergeBy, Sum.elim_inr, ea]
          simp [n0.ne']
      · show ∀ (w : Σ _ : Fin n, Bool) (z : Fin n ⊕ Unit), _ → (0 : ℝ)
          ≤ Sum.elim (fun _ => 0) (fun _ => 0) z
        rintro w (c | u) _ <;> exact le_rfl
      · intro (i : Fin n × Unit)
        refine ⟨fun _ => i, law_of_means fun (F : Fin n ⊕ Unit → ℝ) => ?_⟩
        have e1 : ∑ z : Fin n ⊕ Unit, Sum.elim (fun y => 1 / (n : ℝ) * (pickOne (Fin n)).law i.1 y)
            (fun _ => (1 - 1 / (n : ℝ)) * 1) z * F z
              = 1 / n * F (Sum.inl i.1) + (1 - 1 / n) * F (Sum.inr ()) := by
          rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
          simp only [Sum.elim_inl, Sum.elim_inr, mul_assoc, ← Finset.mul_sum, sum_pickOne, one_mul]
        have e2 : ∀ c : Fin n, 1 / (n : ℝ) * ∑ t : Bool, (if decide (c = i.1) = t then (1 : ℝ)
            else 0) * F (cond t (Sum.inl c) (Sum.inr ())) = 1 / n * F (Sum.inr ())
              + if c = i.1 then 1 / n * (F (Sum.inl i.1) - F (Sum.inr ())) else 0 := fun c => by
          rw [Fintype.sum_bool]
          by_cases h : c = i.1
          · simp [h]
            ring
          · simp [h]
        have e3 : 1 / n * F (Sum.inl i.1) + (1 - 1 / n) * F (Sum.inr ())
            = ∑ c : Fin n, 1 / (n : ℝ) * ∑ t : Bool, (if decide (c = i.1) = t then (1 : ℝ)
              else 0) * F (cond t (Sum.inl c) (Sum.inr ())) := by
          rw [Finset.sum_congr rfl fun c _ => e2 c, Finset.sum_add_distrib, Finset.sum_ite_eq',
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          simp only [Finset.mem_univ, ite_true]
          field_simp
          ring
        exact e1.trans (e3.trans (sum_lot (fun _ : Fin n => 1 / (n : ℝ)) (fun c => (bare
          ⟨Fin n × Unit, fun i (t : Bool) => if (decide (c = i.1)) = t then (1 : ℝ) else 0⟩ :
            Situation)) (fun _ => i) fun w => F (cond w.2 (Sum.inl w.1) (Sum.inr ()))).symm)
      · show Real.logb 2 (∑ _ : Bool, sureCount b s 1 0) = 1
        rw [Fintype.sum_bool]
        have e : sureCount b s 1 0 = 1 := by simp [sureCount]
        rw [e]
        norm_num
    have e := either_mean h.shared hm (ok_freeChoice (Fin n)) ok1 c0 c1
    rw [h.freeChoice_eq, Fintype.card_fin, two_rpow_mul_logb n0] at e
    have h1 : (2 : ℝ) ^ (β * X ((freeChoice (Fin n)).either (1 / n) (GoalFree.sure a 0))) ≤ 2 ^ β :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
    rw [e] at h1
    have h2 : 1 / (n : ℝ) * (n : ℝ) ^ β = (n : ℝ) ^ (β - 1) := by
      rw [Real.rpow_sub_one n0.ne']
      ring
    rw [h2] at h1
    have h3 : 0 ≤ (1 - 1 / (n : ℝ)) * 2 ^ (β * X (GoalFree.sure a 0)) :=
      mul_nonneg (sub_pos.2 c1).le (Real.rpow_nonneg two_pos.le _)
    linarith
  have lim := (tendsto_rpow_atTop (sub_pos.2 hl)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, h1, h2⟩ := ((lim.eventually_gt_atTop ((2 : ℝ) ^ β)).and
    (Filter.eventually_ge_atTop 2)).exists
  exact (key n h2).not_gt h1

end GoalFree

end SafeAgents

import Trial.GoalFree.AllOrdersBasics
import SafeAgents.GoalFree.MeanLots

/-!
# A mean of negative order after a seen lot, with volumes and delays: outcomes that need no reading

In the files `LowPower*.lean`, `X` is a metric that meets the axioms on options, and after a lot
that is seen it takes the mean of the order `−ρ < 0` of the numbers of options `2^X`. A sure outcome
with the volume `a` and the delay `δ` has `a^(−b) 2^(−s δ)` options (`SureForm X b s`). It is
convenient to speak of the loss `2^(−ρ X)`: less power is more loss, and after a seen lot the loss
is the mean of the losses.

* `SureForm.mul_order_le_one`: always `b ρ ≤ 1`.
* `SureForm.loss_le_of_partial`: for `b ρ < 1`, let the outcomes of a situation `S` be read as
  outcomes of a situation `T`, where some outcomes of `S` may have no reading at all. If each plan
  of `T` can be had in this way from a plan of `S` that leads only to outcomes with a reading, then
  the loss of `S` is at most that of `T`.

Definition: `PartialReads`, this property of a metric. It also holds, for each `b ρ`, if outcomes
that no plan can reach count for nothing (`OnlyPossibleBelow.lean`).
-/

namespace SafeAgents

open Pool Filter Topology

namespace GoalFree

variable {X : Situation → ℝ} {b s ρ : ℝ}

/-- the loss as a power of the number of options.

* `ρ`: the number that fixes the order
* `x`: the power, in bits

The result is the equation. -/
theorem two_rpow_neg_mul (ρ x : ℝ) : (2 : ℝ) ^ (-ρ * x) = (2 ^ x) ^ (-ρ) := by
  rw [mul_comm, Real.rpow_mul two_pos.le]

/-- less loss is more power.

* `h0`: `0 < ρ`
* `ρ`: the number that fixes the order (implicit), with `h0`: positive
* `x`, `x'`: two powers, in bits (implicit)

The result is the equivalence. -/
theorem loss_le_iff (h0 : 0 < ρ) {x x' : ℝ} : (2 : ℝ) ^ (-ρ * x) ≤ 2 ^ (-ρ * x') ↔ x' ≤ x := by
  rw [Real.rpow_le_rpow_left_iff one_lt_two, neg_mul, neg_mul, neg_le_neg_iff,
    mul_le_mul_iff_right₀ h0]

/-- the loss of a sure outcome.

* `ha`: `0 < a`
* `b`, `s`, `ρ`: the exponent of the volumes, the rate of the delays, and the number that fixes the
  order (implicit)
* `a`: the volume (implicit), with `ha`: positive
* `δ`: the delay

The result is the equation: the volume to the power `b ρ`, times a factor for the delay. -/
theorem sureCount_rpow {a : ℝ} (ha : 0 < a) (δ : ℝ) :
    sureCount b s a δ ^ (-ρ) = a ^ (b * ρ) * 2 ^ (ρ * (s * δ)) := by
  unfold sureCount
  rw [Real.mul_rpow (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg two_pos.le _),
    ← Real.rpow_mul ha.le, ← Real.rpow_mul two_pos.le, neg_mul_neg, neg_mul_neg, mul_comm ρ]

/-- **the exponent of the volumes is at most `1/ρ`** when after a seen lot power is the mean of the
order `−ρ < 0`.

* `h`, `hr`, `h0`: `GoalFree.SureForm X b s`; `GoalFree.AxiomSeenLotMean (-ρ) X`; `0 < ρ`
* `X`: the metric (implicit), with `h`: it meets the shared axioms, and sure outcomes have the right
  number of options, `hr`: after a seen lot it takes the mean of order `−ρ`
* `b`, `s`: the exponent of the volumes and the rate of the delays (implicit)
* `ρ`: the number that fixes the order (implicit), with `h0`: positive

The result is the inequality. -/
theorem SureForm.mul_order_le_one (h : SureForm X b s) (hr : AxiomSeenLotMean (-ρ) X)
    (h0 : 0 < ρ) : b * ρ ≤ 1 := by
  by_contra hc
  push Not at hc
  have d0 : 0 < b * ρ - 1 := sub_pos.2 hc
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 2 ^ (-((b * ρ + 1) / (b * ρ - 1))) := ⟨_, rfl⟩
  have t0 : 0 < (b * ρ + 1) / (b * ρ - 1) := div_pos (by linarith) d0
  have ε0 : 0 < ε := hε ▸ Real.rpow_pos_of_pos two_pos _
  have ε1 : ε < 1 := hε ▸ Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos t0)
  have a0 : 0 < 1 / (2 * ε) := by positivity
  have a1 : 0 < 1 / (2 * (1 - ε)) := one_div_pos.2 (by linarith)
  have okA : (GoalFree.sure (1 / (2 * ε)) 0).Ok := ok_sure a0 le_rfl
  have okB : (GoalFree.sure (1 / (2 * (1 - ε))) 0).Ok := ok_sure a1 le_rfl
  have okE := ok_either okA okB ε0 ε1
  have ok1 : (GoalFree.sure 1 0).Ok := ok_sure one_pos le_rfl
  have le : X (GoalFree.sure 1 0)
      ≤ X ((GoalFree.sure (1 / (2 * ε)) 0).either ε (GoalFree.sure (1 / (2 * (1 - ε))) 0)) := by
    refine le_of_simulated h.shared okE ok1 (fun _ _ => 1) ⟨fun _ _ => zero_le_one, fun _ => ?_⟩
      (fun _ => ?_) (fun y _ _ => ?_) fun _ => ⟨((), ()), fun _ => ?_⟩
    · show ∑ _ : Unit, (1 : ℝ) = 1
      simp
    · show (1 : ℝ) = ∑ y : Unit ⊕ Unit, Sum.elim (fun _ => ε * (1 / (2 * ε)))
        (fun _ => (1 - ε) * (1 / (2 * (1 - ε)))) y * 1
      have e1 : 1 - ε ≠ 0 := by linarith
      rw [Fintype.sum_sum_type]
      simp only [Finset.univ_unique, Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr, mul_one]
      field_simp
      norm_num
    · rcases y with y | y <;> exact le_rfl
    · show (1 : ℝ) = ∑ y : Unit ⊕ Unit, Sum.elim (fun _ => ε * 1) (fun _ => (1 - ε) * 1) y * 1
      rw [Fintype.sum_sum_type]
      simp
  have l := (loss_le_iff h0).2 le
  rw [either_mean h.shared hr okA okB ε0 ε1, sureWorld_of h.shared, mul_zero, Real.rpow_zero,
    two_rpow_neg_mul, h.two_rpow_sure a0 le_rfl, sureCount_rpow a0, mul_zero, mul_zero,
    Real.rpow_zero, mul_one] at l
  have p0 : 0 ≤ (1 - ε) * 2 ^ (-ρ * X (GoalFree.sure (1 / (2 * (1 - ε))) 0)) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg two_pos.le _)
  have e : ε * (1 / (2 * ε)) ^ (b * ρ) = 2 := by
    have e1 : 1 / (2 * ε) = 2 ^ ((b * ρ + 1) / (b * ρ - 1) - 1) := by
      rw [hε, Real.rpow_sub two_pos, Real.rpow_neg two_pos.le, Real.rpow_one]
      field_simp
    rw [e1, hε, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
    have e2 : -((b * ρ + 1) / (b * ρ - 1)) + ((b * ρ + 1) / (b * ρ - 1) - 1) * (b * ρ) = 1 := by
      field_simp
      ring
    rw [e2, Real.rpow_one]
  linarith

open Classical in
/-- **what can be made from a situation has at least its loss**, also if some outcomes have no
reading.

* `h`, `h0`, `hr`, `hq`, `hS`, `hT`: `GoalFree.SureForm X b s`; `0 < ρ`; `GoalFree.AxiomSeenLotMean
  (-ρ) X`; `b * ρ < 1`; `S.Ok`; `T.Ok`
* `hv`: `∀ (F : T.Out → ℝ), ∑ z, T.vol z * F z = ∑ y, S.vol y * (g y).elim 0 F`
* `hd`: `∀ (y : S.Out) (z : T.Out), g y = some z → S.delay y ≤ T.delay z`
* `hl`: `∀ i, ∃ j, ∀ F, ∑ z, T.menu.law i z * F z = ∑ y, S.menu.law j y * (g y).elim 0 F`
* `X`: the metric (implicit), with `h`: it meets the shared axioms, and sure outcomes have the right
  number of options, `hr`: after a seen lot it takes the mean of order `−ρ`
* `b`, `s`: the exponent of the volumes and the rate of the delays (implicit), with `hq`: `b ρ < 1`
* `ρ`: the number that fixes the order `−ρ` (implicit), with `h0`: positive
* `S`, `T`: the situation and what is made from it (implicit), with `hS`, `hT`: their laws
* `g`: how the outcomes of `S` are read, or `none`; with `hv`: the volume of an outcome of `T` is
  that of the outcomes that are read as it, together, `hd`: nothing comes sooner, `hl`: each plan of
  `T` comes from a plan of `S`

The result is the inequality for the losses `2^(−ρ X)`. -/
theorem SureForm.loss_le_of_partial (h : SureForm X b s) (h0 : 0 < ρ)
    (hr : AxiomSeenLotMean (-ρ) X) (hq : b * ρ < 1) {S T : Situation} (hS : S.Ok) (hT : T.Ok)
    (g : S.Out → Option T.Out)
    (hv : ∀ F : T.Out → ℝ, ∑ z, T.vol z * F z = ∑ y, S.vol y * (g y).elim 0 F)
    (hd : ∀ y z, g y = some z → S.delay y ≤ T.delay z)
    (hl : ∀ i, ∃ j, ∀ F : T.Out → ℝ,
      ∑ z, T.menu.law i z * F z = ∑ y, S.menu.law j y * (g y).elim 0 F) :
    (2 : ℝ) ^ (-ρ * X S) ≤ 2 ^ (-ρ * X T) := by
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ y, S.delay y := ⟨_, rfl⟩
  have dD : ∀ y, S.delay y ≤ D := fun y =>
    hD ▸ Finset.single_le_sum (fun y _ => hS.delay y) (Finset.mem_univ y)
  have D0 : 0 ≤ D := hD ▸ Finset.sum_nonneg fun y _ => hS.delay y
  obtain ⟨V, hV⟩ : ∃ V, V = ∑ y, S.vol y := ⟨_, rfl⟩
  obtain ⟨y₀⟩ := nonempty_out hS.menu
  have V0 : 0 < V := hV ▸ Finset.sum_pos (fun y _ => hS.vol y) ⟨y₀, Finset.mem_univ _⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = V ^ (b * ρ) * 2 ^ (ρ * (s * D)) := ⟨_, rfl⟩
  have ind : ∀ (y : S.Out) (z : T.Out),
      (g y).elim 0 (fun w => if w = z then (1 : ℝ) else 0) = if g y = some z then 1 else 0 :=
    fun y z => by
      rcases g y with _ | w
      · simp
      · simp
  have pv : ∀ z, T.vol z = ∑ y, S.vol y * if g y = some z then 1 else 0 := fun z => by
    have e := hv fun w => if w = z then 1 else 0
    simp only [ind] at e
    rw [← e]
    simp
  have main : ∀ η : ℝ, 0 < η → η < 1 →
      (2 : ℝ) ^ (-ρ * X S) ≤ 2 ^ (-ρ * X T) + η ^ (1 - b * ρ) * K := fun η η0 η1 => by
    obtain ⟨A, hA⟩ : ∃ A : ℝ, η * A = ∑ y, S.vol y * if (g y).isSome then η else 1 :=
      ⟨_, mul_div_cancel₀ _ η0.ne'⟩
    have w1 : ∀ y, (if (g y).isSome then η else 1 : ℝ) ≤ 1 ∧
        0 < (if (g y).isSome then η else 1 : ℝ) := fun y => by
      split_ifs
      · exact ⟨η1.le, η0⟩
      · exact ⟨le_rfl, one_pos⟩
    have A0 : 0 < A := by
      refine (mul_pos_iff_of_pos_left η0).1 ?_
      rw [hA]
      exact Finset.sum_pos (fun y _ => mul_pos (hS.vol y) (w1 y).2) ⟨y₀, Finset.mem_univ _⟩
    have AV : η * A ≤ V := by
      rw [hA, hV]
      exact Finset.sum_le_sum fun y _ => mul_le_of_le_one_right (hS.vol y).le (w1 y).1
    have g0 : 0 < 1 - η := by linarith
    have g1 : 1 - η < 1 := by linarith
    have okF : (GoalFree.sure A D).Ok := ok_sure A0 D0
    have okE := ok_either hT okF g0 g1
    have le : X (T.either (1 - η) (GoalFree.sure A D)) ≤ X S := by
      refine le_of_simulated h.shared hS okE (fun y => Sum.elim
        (fun z => if g y = some z then 1 - η else 0) fun _ => if (g y).isSome then η else 1)
        ⟨fun y w => ?_, fun y => ?_⟩ (fun w => ?_) (fun y w hw => ?_) fun i => ?_
      · rcases w with z | u
        · show 0 ≤ if g y = some z then 1 - η else 0
          split_ifs
          exacts [g0.le, le_rfl]
        · exact (w1 y).2.le
      · show ∑ w : T.Out ⊕ Unit, Sum.elim (fun z => if g y = some z then 1 - η else 0)
          (fun _ => if (g y).isSome then η else 1) w = 1
        rw [Fintype.sum_sum_type]
        rcases g y with _ | w
        · simp
        · simp
      · rcases w with z | u
        · show (1 - η) * T.vol z = ∑ y, S.vol y * if g y = some z then 1 - η else 0
          rw [pv, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          split_ifs <;> ring
        · show (1 - (1 - η)) * A = _
          rw [sub_sub_cancel, hA]
          rfl
      · rcases w with z | u
        · refine hd y z ?_
          by_contra hc
          exact hw (by simp [hc])
        · exact dD y
      · obtain ⟨j, hj⟩ := hl i.1
        have pl : ∀ z, T.menu.law i.1 z = ∑ y, S.menu.law j y * if g y = some z then 1 else 0 :=
          fun z => by
            have e := hj fun w => if w = z then 1 else 0
            simp only [ind] at e
            rw [← e]
            simp
        refine ⟨j, fun w => ?_⟩
        rcases w with z | u
        · show (1 - η) * T.menu.law i.1 z = ∑ y, S.menu.law j y * if g y = some z then 1 - η else 0
          rw [pl, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          split_ifs <;> ring
        · show (1 - (1 - η)) * 1 = ∑ y, S.menu.law j y * if (g y).isSome then η else 1
          have e := hj fun _ => 1
          simp only [mul_one, (hT.menu i.1).2] at e
          have e1 : ∀ y, S.menu.law j y * (if (g y).isSome then η else 1)
              = S.menu.law j y - (1 - η) * (S.menu.law j y * (g y).elim 0 fun _ => 1) :=
            fun y => by
              rcases g y with _ | w
              · simp
              · simp only [Option.isSome_some, ite_true, Option.elim_some]
                ring
          simp only [e1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← e, (hS.menu j).2]
          ring
    refine ((loss_le_iff h0).2 le).trans ?_
    rw [either_mean h.shared hr hT okF g0 g1, sub_sub_cancel,
      two_rpow_neg_mul ρ (X (GoalFree.sure A D)), h.two_rpow_sure A0 D0, sureCount_rpow A0]
    refine add_le_add (mul_le_of_le_one_left (Real.rpow_nonneg two_pos.le _) g1.le) ?_
    have q0 : 0 ≤ b * ρ := mul_nonneg h.vol h0.le
    have e : η * A ^ (b * ρ) = η ^ (1 - b * ρ) * (η * A) ^ (b * ρ) := by
      rw [Real.mul_rpow η0.le A0.le, ← mul_assoc, ← Real.rpow_add η0, sub_add_cancel,
        Real.rpow_one]
    rw [← mul_assoc, e, hK, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (mul_pos η0 A0).le AV q0) (Real.rpow_nonneg two_pos.le _))
      (Real.rpow_nonneg η0.le _)
  have q1 : 0 < 1 - b * ρ := sub_pos.2 hq
  have lim : Tendsto (fun η : ℝ => (2 : ℝ) ^ (-ρ * X T) + η ^ (1 - b * ρ) * K) (𝓝[>] 0)
      (𝓝 (2 ^ (-ρ * X T) + 0 ^ (1 - b * ρ) * K)) :=
    (((Real.continuousAt_rpow_const 0 _ (Or.inr q1.le)).tendsto.mono_left
      nhdsWithin_le_nhds).mul_const K).const_add _
  rw [Real.zero_rpow q1.ne', zero_mul, add_zero] at lim
  refine ge_of_tendsto lim ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with η hη
  exact main η hη.1 hη.2

/-- **What can be made from a situation has at most its power, also if some outcomes have no
reading.** Each outcome of `S` is read as an outcome of `T`, or it has no reading; the volumes of
the outcomes that are read as `z` add up to that of `z`; nothing comes sooner; and each plan of `T`
comes from a plan of `S` that leads only to outcomes with a reading.

* `X`: the metric

The result is a proposition. -/
def PartialReads (X : Situation → ℝ) : Prop :=
  ∀ {S T : Situation}, S.Ok → T.Ok → ∀ g : S.Out → Option T.Out,
    (∀ F : T.Out → ℝ, ∑ z, T.vol z * F z = ∑ y, S.vol y * (g y).elim 0 F) →
      (∀ y z, g y = some z → S.delay y ≤ T.delay z) →
        (∀ i, ∃ j, ∀ F : T.Out → ℝ,
          ∑ z, T.menu.law i z * F z = ∑ y, S.menu.law j y * (g y).elim 0 F) → X T ≤ X S

/-- it holds for `b ρ < 1`.

* `h`, `h0`, `hr`, `hq`: `GoalFree.SureForm X b s`; `0 < ρ`; `GoalFree.AxiomSeenLotMean (-ρ) X`;
  `b * ρ < 1`
* `X`: the metric (implicit), with `h`: it meets the shared axioms, and sure outcomes have the right
  number of options, `hr`: after a seen lot it takes the mean of order `−ρ`
* `b`, `s`: the exponent of the volumes and the rate of the delays (implicit), with `hq`: `b ρ < 1`
* `ρ`: the number that fixes the order `−ρ` (implicit), with `h0`: positive

The result is the property. -/
theorem SureForm.partialReads (h : SureForm X b s) (h0 : 0 < ρ) (hr : AxiomSeenLotMean (-ρ) X)
    (hq : b * ρ < 1) : PartialReads X := fun hS hT g hv hd hl =>
  (loss_le_iff h0).1 (h.loss_le_of_partial h0 hr hq hS hT g hv hd hl)

end GoalFree

end SafeAgents

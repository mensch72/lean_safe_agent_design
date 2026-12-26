import Trial.GoalFree.UniqueBelow

/-!
# Power without goals: five axioms, and one family of metrics (trial, for review)

The main theorems on the axioms of `Situations.lean`, none of which mentions a goal.

| Theorem | Statement |
|---|---|
| `goalFree_iff` | The five axioms hold exactly for `power ζ r` with `ζ ≥ 1` and `r ≥ 0`. |
| `goalFree_existsUnique` | For exactly one pair of numbers. |
| `goalFree_strict_iff` | With two more axioms: exactly for `ζ > 1` and `r > 0`. |
| `lotLoss_iff` | Without a unit: exactly for the positive multiples of these metrics. |
| `not_lotLoss_of_bits` | With axioms 1 to 4 and bits averaged after a seen lot, the last fails. |
| `goalFree_menuOnly_iff` | If power may read the menu only: exactly for `ζ = 1` and `r = 0`. |
| `power_menuOnly_iff` | Among all `ζ > 0` and real `r` it reads the menu only for these numbers. |
| `outOfReach_of` | What no plan can bring about does not matter; this need not be an axiom. |
| `oneBitTold_of` | To be told which of two cases occurred adds at most one bit; nor need this. |
| `best_chance` | Only the best chance of each outcome matters. |

Here `power ζ r` is `(1/ζ) log₂ ∑_y v_y^(1−ζ) (e^(−r d_y) m_y)^ζ` with the best chance `m_y` of the
outcome `y`; `Rounds.lean` shows that this is the individual power metric of the published note,
also for several rounds. "Exactly" is meant for situations with their laws (`Situation.Ok`): the
axioms say nothing about others.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. No new definitions.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X Y : Situation → ℝ}

/-- **the list forces the metric of the note.**

* `hX`: `GoalFree.GoalFreeAxioms X`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list

The result is the existence of the two numbers `ζ ≥ 1` and `r ≥ 0`. -/
theorem goalFree_unique (hX : GoalFreeAxioms X) : ∃ ζ r : ℝ, 1 ≤ ζ ∧ 0 ≤ r ∧
    ∀ S : Situation, S.Ok → X S = power ζ r S := by
  obtain ⟨ζ, r, h⟩ := exists_hasCount hX
  refine ⟨ζ, r, h.exponent, h.rate, fun S hS => ?_⟩
  have z0 : ζ ≠ 0 := (zero_lt_one.trans_le h.exponent).ne'
  have e : (2 : ℝ) ^ (ζ * X S) = value ζ r S :=
    le_antisymm (above h hX.toAxiomsShared hS) (below h hX.toAxiomsShared hS)
  rw [power, ← e, Real.logb_rpow two_pos (by norm_num)]
  field_simp

/-! ### Metrics that agree on situations with their laws, and other units -/

/-- the shared axioms speak of situations with their laws only.

* `hY`: `GoalFree.AxiomsShared Y`
* `X`, `Y`: two metrics (implicit), with `hY`: the second meets the shared axioms
* `h`: they agree on all situations with their laws

The result: the first meets them too. -/
theorem AxiomsShared.congr (hY : AxiomsShared Y) (h : ∀ S : Situation, S.Ok → X S = Y S) :
    AxiomsShared X where
  unsteered S Ω _ κ d hS hκ hr hd := by
    rw [h _ hS, h _ (hS.noise hκ hr hd)]
    exact hY.unsteered S Ω κ d hS hκ hr hd
  morePlans Ω _ v d M L hv hd hM hL hML := by
    rw [h _ ⟨hM, hv, hd⟩, h _ ⟨hL, hv, hd⟩]
    exact hY.morePlans Ω v d M L hv hd hM hL hML
  oneAfterOther S T hS hT := by
    rw [h _ hS, h _ hT, h _ (hS.andThen hT)]
    exact hY.oneAfterOther S T hS hT
  seenLot := by
    obtain ⟨φ, hφ, H⟩ := hY.seenLot
    refine ⟨φ, hφ, fun C _ γ S h0 h1 hS => ?_⟩
    rw [h _ (ok_lot h0 h1 hS), H C γ S h0 h1 hS]
    exact Finset.sum_congr rfl fun c _ => by rw [h _ (hS c)]

/-- the list speaks of situations with their laws only.

* `hY`: `GoalFree.GoalFreeAxioms Y`
* `X`, `Y`: two metrics (implicit), with `hY`: the second meets the axioms of the list
* `h`: they agree on all situations with their laws

The result: the first meets them too. -/
theorem GoalFreeAxioms.congr (hY : GoalFreeAxioms Y) (h : ∀ S : Situation, S.Ok → X S = Y S) :
    GoalFreeAxioms X where
  toAxiomsShared := hY.toAxiomsShared.congr h
  lotForChoice S T hS hT := by
    rw [h _ (hS.coin hT), h _ (hS.choice hT)]
    exact hY.lotForChoice S T hS hT

/-- the shared axioms do not depend on the unit.

* `hX`, `hc`: `GoalFree.AxiomsShared X`; `0 < c`
* `X`: the metric (implicit), with `hX`: it meets the shared axioms
* `c`: a factor (implicit), with `hc`: positive

The result: the metric times this factor meets them too. -/
theorem AxiomsShared.scale (hX : AxiomsShared X) {c : ℝ} (hc : 0 < c) :
    AxiomsShared fun S => c * X S where
  unsteered S Ω _ κ d hS hκ hr hd :=
    mul_le_mul_of_nonneg_left (hX.unsteered S Ω κ d hS hκ hr hd) hc.le
  morePlans Ω _ v d M L hv hd hM hL hML :=
    mul_le_mul_of_nonneg_left (hX.morePlans Ω v d M L hv hd hM hL hML) hc.le
  oneAfterOther S T hS hT := by
    show c * X (S.andThen T) = c * X S + c * X T
    rw [hX.oneAfterOther S T hS hT, mul_add]
  seenLot := by
    obtain ⟨φ, hφ, H⟩ := hX.seenLot
    refine ⟨fun x => φ (c⁻¹ * x), fun x y hxy => hφ (mul_lt_mul_of_pos_left hxy (inv_pos.2 hc)),
      fun C _ γ S h0 h1 hS => ?_⟩
    simp only [inv_mul_cancel_left₀ hc.ne']
    exact H C γ S h0 h1 hS

/-- **the characterisation: the five axioms hold exactly for the metrics `power ζ r` with `ζ ≥ 1`,
`r ≥ 0`.**

* `X`: the metric

The result is the equivalence. -/
theorem goalFree_iff (X : Situation → ℝ) : GoalFreeAxioms X ↔ ∃ ζ r : ℝ, 1 ≤ ζ ∧ 0 ≤ r ∧
    ∀ S : Situation, S.Ok → X S = power ζ r S :=
  ⟨goalFree_unique, fun ⟨_, _, hζ, hr, h⟩ => (power_axioms hζ hr).congr h⟩

/-- the two numbers are determined by the metric.

* `hζ`, `hζ'`: `0 < ζ`; `0 < ζ'`
* `ζ`, `r`, `ζ'`, `r'`: two pairs of numbers (implicit), with `hζ`, `hζ'`: positive exponents
* `h`: both give the same metric on situations with their laws

The result: the pairs are equal. -/
theorem numbers_unique {ζ r ζ' r' : ℝ} (hζ : 0 < ζ) (hζ' : 0 < ζ')
    (h : ∀ S : Situation, S.Ok → power ζ r S = power ζ' r' S) : ζ = ζ' ∧ r = r' := by
  have a := h _ (ok_sure two_pos (le_refl 0))
  have b := h _ (ok_sure one_pos (zero_le_one (α := ℝ)))
  rw [power_sure hζ r two_pos, power_sure hζ' r' two_pos] at a
  rw [power_sure hζ r one_pos, power_sure hζ' r' one_pos] at b
  have l2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  simp only [Real.logb_self_eq_one one_lt_two, Real.logb_one, mul_zero, zero_div, sub_zero,
    mul_one, zero_sub, neg_inj] at a b
  constructor
  · rw [div_eq_div_iff hζ.ne' hζ'.ne'] at a
    linarith
  · exact (div_left_inj₀ l2).1 b

/-- **the characterisation, for exactly one pair of numbers.**

* `X`: the metric

The result is the equivalence. -/
theorem goalFree_existsUnique (X : Situation → ℝ) : GoalFreeAxioms X ↔
    ∃! p : ℝ × ℝ, 1 ≤ p.1 ∧ 0 ≤ p.2 ∧ ∀ S : Situation, S.Ok → X S = power p.1 p.2 S := by
  constructor
  · intro hX
    obtain ⟨ζ, r, hζ, hr, h⟩ := goalFree_unique hX
    refine ⟨(ζ, r), ⟨hζ, hr, h⟩, ?_⟩
    rintro ⟨ζ', r'⟩ ⟨hζ', hr', h'⟩
    obtain ⟨e1, e2⟩ := numbers_unique (zero_lt_one.trans_le hζ') (zero_lt_one.trans_le hζ)
      fun S hS => (h' S hS).symm.trans (h S hS)
    exact Prod.ext e1 e2
  · rintro ⟨p, ⟨hζ, hr, h⟩, _⟩
    exact (power_axioms hζ hr).congr h

/-- **the strict version**: with `AxiomSmallTarget` and `AxiomSooner` exactly for `ζ > 1` and `r >
0`.

* `X`: the metric

The result is the equivalence. -/
theorem goalFree_strict_iff (X : Situation → ℝ) :
    (GoalFreeAxioms X ∧ AxiomSmallTarget X ∧ AxiomSooner X) ↔
      ∃ ζ r : ℝ, 1 < ζ ∧ 0 < r ∧ ∀ S : Situation, S.Ok → X S = power ζ r S := by
  constructor
  · rintro ⟨hX, h1, h2⟩
    obtain ⟨ζ, r, hζ, hr, h⟩ := goalFree_unique hX
    have z0 := zero_lt_one.trans_le hζ
    refine ⟨ζ, r, (smallTarget_iff z0 r).1 fun a b δ ha hab hδ => ?_,
      (sooner_iff z0 r).1 fun a δ δ' ha hδ hd => ?_, h⟩
    · rw [← h _ (ok_sure ha hδ), ← h _ (ok_sure (ha.trans hab) hδ)]
      exact h1 a b δ ha hab hδ
    · rw [← h _ (ok_sure ha hδ), ← h _ (ok_sure ha (hδ.trans hd.le))]
      exact h2 a δ δ' ha hδ hd
  · rintro ⟨ζ, r, hζ, hr, h⟩
    have z0 : 0 < ζ := zero_lt_one.trans hζ
    refine ⟨(power_axioms hζ.le hr.le).congr h, fun a b δ ha hab hδ => ?_,
      fun a δ δ' ha hδ hd => ?_⟩
    · rw [h _ (ok_sure ha hδ), h _ (ok_sure (ha.trans hab) hδ)]
      exact (smallTarget_iff z0 r).2 hζ a b δ ha hab hδ
    · rw [h _ (ok_sure ha hδ), h _ (ok_sure ha (hδ.trans hd.le))]
      exact (sooner_iff z0 r).2 hr a δ δ' ha hδ hd

/-- **the metric reads nothing but the menu exactly for `ζ = 1` and `r = 0`.**

* `hζ`: `0 < ζ`
* `ζ`, `r`: the exponent and the rate (implicit), with `hζ`: `0 < ζ`

The result is the equivalence. -/
theorem power_menuOnly_iff {ζ r : ℝ} (hζ : 0 < ζ) :
    AxiomMenuOnly (power ζ r) ↔ ζ = 1 ∧ r = 0 := by
  constructor
  · intro hm
    have l2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have o := ok_sure one_pos (le_refl 0)
    have a : power ζ r (sure 2 0) = power ζ r (sure 1 0) := hm Unit _ _ _ _ _ o.menu
      (fun _ => two_pos) (fun _ => le_rfl) (fun _ => one_pos) fun _ => le_rfl
    have b : power ζ r (sure 1 1) = power ζ r (sure 1 0) := hm Unit _ _ _ _ _ o.menu
      (fun _ => one_pos) (fun _ => zero_le_one) (fun _ => one_pos) fun _ => le_rfl
    rw [power_sure hζ r two_pos, power_sure hζ r one_pos] at a
    rw [power_sure hζ r one_pos, power_sure hζ r one_pos] at b
    simp only [Real.logb_self_eq_one one_lt_two, Real.logb_one, mul_zero, zero_div, sub_zero,
      mul_one, zero_sub, neg_eq_zero, div_eq_zero_iff, hζ.ne', l2, or_false] at a b
    exact ⟨by linarith, b⟩
  · rintro ⟨rfl, rfl⟩ Ω _ M v d v' d' _ _ _ _ _
    simp [power, value]

/-- **Metrics that read the menu only**, neither volumes nor delays, as Klyubin's empowerment does:
the five axioms leave exactly one, `log₂ ∑_y max_a W_a(y)`, where `W_a(y)` is the chance of the
outcome `y` under the plan `a`.

* `X`: the metric

The result is the equivalence. -/
theorem goalFree_menuOnly_iff (X : Situation → ℝ) : (GoalFreeAxioms X ∧ AxiomMenuOnly X) ↔
    ∀ S : Situation, S.Ok → X S = Real.logb 2 (∑ y, S.menu.reach y) := by
  have form : ∀ S : Situation, power 1 0 S = Real.logb 2 (∑ y, S.menu.reach y) := fun S => by
    simp [power, value]
  constructor
  · rintro ⟨hX, hm⟩ S hS
    obtain ⟨ζ, r, hζ, hr, h⟩ := goalFree_unique hX
    have z0 := zero_lt_one.trans_le hζ
    have l2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have o := ok_sure one_pos (le_refl 0)
    have a : X (sure 2 0) = X (sure 1 0) := hm Unit _ _ _ _ _ o.menu
      (fun _ => two_pos) (fun _ => le_rfl) (fun _ => one_pos) fun _ => le_rfl
    have b : X (sure 1 1) = X (sure 1 0) := hm Unit _ _ _ _ _ o.menu
      (fun _ => one_pos) (fun _ => zero_le_one) (fun _ => one_pos) fun _ => le_rfl
    rw [h _ (ok_sure two_pos le_rfl), h _ o, power_sure z0 r two_pos, power_sure z0 r one_pos] at a
    rw [h _ (ok_sure one_pos zero_le_one), h _ o, power_sure z0 r one_pos,
      power_sure z0 r one_pos] at b
    simp only [Real.logb_self_eq_one one_lt_two, Real.logb_one, mul_zero, zero_div, sub_zero,
      mul_one, zero_sub, neg_eq_zero, div_eq_zero_iff, z0.ne', l2, or_false] at a b
    have e1 : ζ = 1 := by linarith
    rw [h S hS, e1, b, form]
  · intro h
    refine ⟨(power_axioms le_rfl le_rfl).congr fun S hS => (h S hS).trans (form S).symm,
      fun Ω _ M v d v' d' hM hv hd hv' hd' => ?_⟩
    rw [h _ ⟨hM, hv, hd⟩, h _ ⟨hM, hv', hd'⟩]

/-- **the characterisation without a unit**: if the loss through a lot in the place of a choice is
only asked to be the same for all pairs of situations and positive, exactly the positive multiples
of these metrics are left.

* `X`: the metric

The result is the equivalence; the factor `c` is the loss. -/
theorem lotLoss_iff (X : Situation → ℝ) : (AxiomsShared X ∧ AxiomLotLoss X) ↔
    ∃ c ζ r : ℝ, 0 < c ∧ 1 ≤ ζ ∧ 0 ≤ r ∧ ∀ S : Situation, S.Ok → X S = c * power ζ r S := by
  constructor
  · rintro ⟨hX, c, hc, hl⟩
    have hY : GoalFreeAxioms fun S => c⁻¹ * X S :=
      ⟨hX.scale (inv_pos.2 hc), fun S T hS hT => by
        rw [hl S T hS hT, mul_sub, inv_mul_cancel₀ hc.ne']⟩
    obtain ⟨ζ, r, hζ, hr, h⟩ := goalFree_unique hY
    exact ⟨c, ζ, r, hc, hζ, hr, fun S hS => by rw [← h S hS, mul_inv_cancel_left₀ hc.ne']⟩
  · rintro ⟨c, ζ, r, hc, hζ, hr, h⟩
    have hY := power_axioms hζ hr
    refine ⟨(hY.toAxiomsShared.scale hc).congr h, c, hc, fun S T hS hT => ?_⟩
    rw [h _ (hS.coin hT), h _ (hS.choice hT), hY.lotForChoice S T hS hT]
    ring

/-- **to average bits after a seen lot, and to lose the same through every lot in the place of a
choice, exclude each other.**

* `hX`: `GoalFree.AxiomsShared X`
* `X`: the metric (implicit), with `hX`: it meets the shared axioms
* `lin`: the power after a seen lot is the mean of the powers

The result: the metric does not meet `AxiomLotLoss`. -/
theorem not_lotLoss_of_bits (hX : AxiomsShared X)
    (lin : ∀ (C : Type) [Fintype C] (γ : C → ℝ) (S : C → Situation), (∀ c, 0 < γ c) →
      ∑ c, γ c = 1 → (∀ c, (S c).Ok) → X (lot γ S) = ∑ c, γ c * X (S c)) : ¬ AxiomLotLoss X := by
  rintro ⟨c, hc, hl⟩
  refine not_linear (X := fun S => c⁻¹ * X S) ⟨hX.scale (inv_pos.2 hc), fun S T hS hT => by
    rw [hl S T hS hT, mul_sub, inv_mul_cancel₀ hc.ne']⟩ fun C _ γ S h0 h1 hS => ?_
  rw [lin C γ S h0 h1 hS, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => mul_left_comm _ _ _

/-! ### What follows from the list -/

/-- **what no plan can bring about does not matter**: this follows from the list.

* `hX`: `GoalFree.GoalFreeAxioms X`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list

The result is the axiom `AxiomOutOfReach`. -/
theorem outOfReach_of (hX : GoalFreeAxioms X) : AxiomOutOfReach X := by
  obtain ⟨ζ, r, hζ, _, h⟩ := goalFree_unique hX
  intro S Ω _ v d hS hv hd
  rw [h _ (hS.idle hv hd), h _ hS]
  exact power_outOfReach (zero_lt_one.trans_le hζ) r S Ω v d hS hv hd

/-- **to be told in addition which of two cases occurred adds at most one bit**: this follows from
the list.

* `hX`: `GoalFree.GoalFreeAxioms X`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list

The result is the axiom `AxiomOneBitTold`. -/
theorem oneBitTold_of (hX : GoalFreeAxioms X) : AxiomOneBitTold X := by
  obtain ⟨ζ, r, hζ, hr, h⟩ := goalFree_unique hX
  intro Ω _ v d M hv hd hM
  have h1 : Situation.Ok ⟨Ω × Bool, M, fun z => v z.1 / 2, fun z => d z.1⟩ :=
    ⟨hM, fun z => half_pos (hv z.1), fun z => hd z.1⟩
  have h2 : Situation.Ok ⟨Ω, forget M, v, d⟩ := ⟨ok_forget hM, hv, hd⟩
  rw [h _ h1, h _ h2]
  exact power_oneBitTold (zero_lt_one.trans_le hζ) r Ω v d M hv hd hM

/-- **only the best chance of each outcome matters.**

* `[Fintype Ω]`: `Ω` is finite
* `hX`, `hv`, `hd`, `hM`: `GoalFree.GoalFreeAxioms X`; `∀ (y : Ω), 0 < v y`; `∀ (y : Ω), 0 ≤ d y`;
  `M.Ok`
* `hL`: `L.Ok`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `Ω`: the outcomes, finitely many (implicit)
* `v`, `d`: their volumes and delays (implicit), with `hv`: positive, `hd`: not negative
* `M`, `L`: two menus on them (implicit), with `hM`, `hL`: their options are probability laws
* `h`: each outcome has the same best chance in both

The result: both situations have the same power. -/
theorem best_chance (hX : GoalFreeAxioms X) {Ω : Type} [Fintype Ω] {v d : Ω → ℝ} {M L : Menu Ω}
    (hv : ∀ y, 0 < v y) (hd : ∀ y, 0 ≤ d y) (hM : M.Ok) (hL : L.Ok)
    (h : ∀ y, M.reach y = L.reach y) : X ⟨Ω, M, v, d⟩ = X ⟨Ω, L, v, d⟩ := by
  obtain ⟨ζ, r, _, _, H⟩ := goalFree_unique hX
  rw [H _ ⟨hM, hv, hd⟩, H _ ⟨hL, hv, hd⟩]
  simp only [power, value, h]

end GoalFree

end SafeAgents

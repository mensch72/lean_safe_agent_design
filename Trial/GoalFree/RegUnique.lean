import Trial.GoalFree.RegAbove
import Trial.GoalFree.RegBelow
import Trial.GoalFree.Unique

/-!
# Power without goals: five axioms, and the regularised versions (trial, for review)

The main theorems on `regKlyubin ζ r`, the entropy-regularised version of Klyubin's empowerment
(`Regularised.lean`), and on the list `RegAxioms` of `Options.lean`: a change of the outcome that
nobody steers gives nothing; further plans do not lower power, and mixtures add nothing; one after
the other power adds up; after a seen lot power is the mean, in bits; and over a choice the numbers
of options `2^X` add up. No axiom mentions a goal, an entropy, or an information.

| Theorem | Statement |
|---|---|
| `regKlyubin_unique` | A metric on the list is `regKlyubin ζ r` for some `ζ ≥ 1`, `r ≥ 0`. |
| `regAxioms_iff` | The list holds for these metrics, and for no others. |
| `existsUnique_regKlyubin` | The metric fixes the two numbers. |
| `regOptionsAdd_needed` | The mean of two such metrics meets all but the last axiom. |

"Is" is meant for situations with their laws (`Situation.Ok`): the axioms say nothing about others.

**The proof.** `ζ − 1` and `ζ r / log 2` are read off sure outcomes (`RegBasics.lean`).
`RegAbove.lean` and `RegBelow.lean` bound the metric from both sides by the two forms of the
capacity with a worth for each plan (`PlanCapacity.lean`): from above by the greatest divergence
from one law, if this is not negative; from below by information and mean worth for each way to draw
the plan, if the information is positive. Both conditions are met after some free bits: a free
choice among `K` sure outcomes afterwards adds `log₂ K` to both metrics (`RegForm.le_regKlyubin`,
`RegForm.ge_regKlyubin`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. No new definitions.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X Y : Situation → ℝ} {ζ r : ℝ} {S : Situation}

/-! ### The worth of a plan -/

/-- the worth of a plan in the form of the two bounds.

* `ζ`, `r`: the exponent and the rate
* `S`: the situation
* `i`: the plan

The result is the equation. -/
theorem planWorth_eq (ζ r : ℝ) (S : Situation) (i : S.menu.Opt) :
    planWorth ζ r S i = (ζ - 1) * relEnt (S.menu.law i) S.vol
      - ζ * r / Real.log 2 * ∑ y, S.menu.law i y * S.delay y := by
  have e : ∑ y, S.menu.law i y * (-(ζ * r / Real.log 2) * S.delay y)
      = -(ζ * r / Real.log 2 * ∑ y, S.menu.law i y * S.delay y) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [planWorth, e]
  ring

/-- no worth in a free choice among sure outcomes of volume 1 at once.

* `[Fintype B]`, `[Nonempty B]`: `B` is finite; `B` is not empty
* `i`: an element of `(GoalFree.freeChoice B).menu.Opt`
* `ζ`, `r`: the exponent and the rate
* `B`: the outcomes, finitely many and at least one

The result is the equation for each plan. -/
theorem planWorth_freeChoice (ζ r : ℝ) (B : Type) [Fintype B] [Nonempty B] :
    ∀ i, planWorth ζ r (freeChoice B) i = 0 := by
  intro (i : B)
  have e : relEnt ((freeChoice B).menu.law i) (freeChoice B).vol = 0 := by
    refine Finset.sum_eq_zero fun (y : B) _ => ?_
    show (pickOne B).law i y * Real.logb 2 ((pickOne B).law i y / 1) = 0
    by_cases h : y = i
    · rw [h, pickOne_law_self, div_one, Real.logb_one, mul_zero]
    · rw [pickOne_law_ne h, zero_mul]
  have d : ∑ y, (freeChoice B).menu.law i y * (freeChoice B).delay y = 0 :=
    Finset.sum_eq_zero fun y _ => mul_zero _
  exact (planWorth_eq ζ r (freeChoice B) i).trans (by rw [e, d, mul_zero, mul_zero, sub_zero])

/-! ### The two inequalities -/

/-- the numbers of a metric on the list, given as exponent and rate.

* `h`: `GoalFree.RegForm X (ζ - 1) (ζ * r / Real.log 2)`
* `X`: the metric (implicit), with `h`: it is on the list, and its numbers are `ζ − 1` and
  `ζ r / log 2`
* `ζ`, `r`: the exponent and the rate (implicit)

The result: the exponent is at least 1, the rate is not negative. -/
theorem RegForm.numbers (h : RegForm X (ζ - 1) (ζ * r / Real.log 2)) : 1 ≤ ζ ∧ 0 ≤ r := by
  have hζ : 1 ≤ ζ := sub_nonneg.1 h.vol
  refine ⟨hζ, ?_⟩
  have h1 := mul_nonneg h.rate log_two_pos.le
  rw [div_mul_cancel₀ _ log_two_pos.ne'] at h1
  exact nonneg_of_mul_nonneg_right h1 (by linarith)

/-- **a metric on the list is at most the regularised version.**

* `h`, `hS`: `GoalFree.RegForm X (ζ - 1) (ζ * r / Real.log 2)`; `S.Ok`
* `X`: the metric (implicit), with `h`: it is on the list, and its numbers are `ζ − 1` and
  `ζ r / log 2`
* `ζ`, `r`: the exponent and the rate (implicit)
* `S`: the situation (implicit), with `hS`: its laws

The result is the inequality. -/
theorem RegForm.le_regKlyubin (h : RegForm X (ζ - 1) (ζ * r / Real.log 2)) (hS : S.Ok) :
    X S ≤ regKlyubin ζ r S := by
  have hY := regAxioms_regKlyubin h.numbers.1 h.numbers.2
  have key : ∀ {T : Situation}, T.Ok → 0 ≤ regKlyubin ζ r T → X T ≤ regKlyubin ζ r T :=
    fun {T} hT h0 => by
      obtain ⟨q, hq, hc, hm⟩ := exists_planCenter hT.menu (planWorth ζ r T)
      exact h.le_of_center hT hq hc h0 fun i => by
        rw [← planWorth_eq]
        exact hm i
  -- enough free bits, so that the value is not negative
  obtain ⟨K, hK⟩ := exists_nat_ge ((2 : ℝ) ^ (-(regKlyubin ζ r S)))
  have okF := ok_freeChoice (Fin (K + 1))
  have l : -(regKlyubin ζ r S) ≤ Real.logb 2 (Fintype.card (Fin (K + 1))) := by
    rw [Fintype.card_fin, Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
    push_cast
    linarith
  have e1 := h.onList.oneAfterOther S _ hS okF
  have e2 := hY.oneAfterOther S _ hS okF
  rw [h.onList.freeChoice_eq] at e1
  rw [hY.freeChoice_eq] at e2
  have := key (hS.andThen okF) (by rw [e2]; linarith)
  linarith

/-- **a metric on the list is at least the regularised version.**

* `h`, `hS`: `GoalFree.RegForm X (ζ - 1) (ζ * r / Real.log 2)`; `S.Ok`
* `X`: the metric (implicit), with `h`: it is on the list, and its numbers are `ζ − 1` and
  `ζ r / log 2`
* `ζ`, `r`: the exponent and the rate (implicit)
* `S`: the situation (implicit), with `hS`: its laws

The result is the inequality. -/
theorem RegForm.ge_regKlyubin (h : RegForm X (ζ - 1) (ζ * r / Real.log 2)) (hS : S.Ok) :
    regKlyubin ζ r S ≤ X S := by
  have hY := regAxioms_regKlyubin h.numbers.1 h.numbers.2
  have okF := ok_freeChoice Bool
  have hT := hS.andThen okF
  have bit : Real.logb 2 (Fintype.card Bool) = 1 := by
    rw [Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two]
  have e1 := h.onList.oneAfterOther S _ hS okF
  have e2 := hY.oneAfterOther S _ hS okF
  rw [h.onList.freeChoice_eq, bit] at e1
  rw [hY.freeChoice_eq, bit] at e2
  obtain ⟨p, hp, hE⟩ := exists_planCapacity hT.menu (planWorth ζ r (S.andThen (freeChoice Bool)))
  have hE' : regKlyubin ζ r (S.andThen (freeChoice Bool)) = _ := hE
  -- the free bit adds no worth, so a best way to draw the plan shares information
  have w : ∀ i, planWorth ζ r (S.andThen (freeChoice Bool)) i ≤ regKlyubin ζ r S := by
    intro (i : S.menu.Opt × (S.Out → (freeChoice Bool).menu.Opt))
    have e := planWorth_andThen ζ r hS okF i.1 i.2
    simp only [planWorth_freeChoice, mul_zero, Finset.sum_const_zero, add_zero] at e
    obtain ⟨q, hq, hc, hm⟩ := exists_planCenter hS.menu (planWorth ζ r S)
    have n := relEnt_nonneg (hS.menu i.1) hq (hc i.1)
    have m : relEnt (S.menu.law i.1) q + planWorth ζ r S i.1 ≤ regKlyubin ζ r S := hm i.1
    exact e.le.trans (by linarith)
  have mean : ∑ i, p i * planWorth ζ r (S.andThen (freeChoice Bool)) i ≤ regKlyubin ζ r S := by
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (w i) (hp.1 i)).trans
      (le_of_eq ?_)
    rw [← Finset.sum_mul, hp.2, one_mul]
  have le := h.le_of_info hT hp (by linarith)
  rw [Finset.sum_congr rfl fun i _ => congrArg (p i * ·) (planWorth_eq ζ r _ i).symm] at le
  linarith

/-! ### The main theorem -/

/-- **a metric on the list is the regularised version for some exponent and rate.**

* `hX`: `GoalFree.RegAxioms X`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list

The result is the existence of the two numbers. -/
theorem regKlyubin_unique (hX : RegAxioms X) :
    ∃ ζ r : ℝ, 1 ≤ ζ ∧ 0 ≤ r ∧ ∀ S : Situation, S.Ok → X S = regKlyubin ζ r S := by
  obtain ⟨b, ρ, h⟩ := exists_regForm hX
  have b1 : 0 < 1 + b := by linarith [h.vol]
  have e1 : 1 + b - 1 = b := by ring
  have e2 : (1 + b) * (ρ * Real.log 2 / (1 + b)) / Real.log 2 = ρ := by
    rw [mul_div_cancel₀ _ b1.ne', mul_div_cancel_right₀ _ log_two_pos.ne']
  have h' : RegForm X (1 + b - 1) ((1 + b) * (ρ * Real.log 2 / (1 + b)) / Real.log 2) := by
    rw [e1, e2]
    exact h
  exact ⟨1 + b, ρ * Real.log 2 / (1 + b), h'.numbers.1, h'.numbers.2, fun S hS =>
    le_antisymm (h'.le_regKlyubin hS) (h'.ge_regKlyubin hS)⟩

/-- the list speaks of situations with their laws only.

* `hY`: `GoalFree.RegAxioms Y`
* `X`, `Y`: two metrics (implicit), with `hY`: the second meets the axioms of the list
* `h`: they agree on all situations with their laws

The result: the first meets them too. -/
theorem RegAxioms.congr (hY : RegAxioms Y) (h : ∀ S : Situation, S.Ok → X S = Y S) :
    RegAxioms X where
  unsteered := (hY.shared.congr h).unsteered
  morePlans := (hY.shared.congr h).morePlans
  oneAfterOther := (hY.shared.congr h).oneAfterOther
  seenLotBits C _ γ S h0 h1 hS := by
    rw [h _ (ok_lot h0 h1 hS), hY.seenLotBits C γ S h0 h1 hS]
    exact Finset.sum_congr rfl fun c _ => by rw [h _ (hS c)]
  optionsAdd S T hS hT := by
    rw [h _ (hS.choice hT), h _ hS, h _ hT]
    exact hY.optionsAdd S T hS hT

/-- **the list holds exactly for the regularised versions** with `ζ ≥ 1` and `r ≥ 0`.

* `X`: the metric

The result is the equivalence. -/
theorem regAxioms_iff (X : Situation → ℝ) : RegAxioms X ↔
    ∃ ζ r : ℝ, 1 ≤ ζ ∧ 0 ≤ r ∧ ∀ S : Situation, S.Ok → X S = regKlyubin ζ r S :=
  ⟨regKlyubin_unique, fun ⟨_, _, h1, h2, h⟩ => (regAxioms_regKlyubin h1 h2).congr h⟩

/-- **the values of sure outcomes fix exponent and rate.**

* `h0`: `ζ ≠ 0`
* `ζ`, `r`, `ζ'`, `r'`: two exponents and two rates (implicit), with `h0`: the first exponent is not
  0
* `h`: the two metrics agree on sure outcomes

The result: the exponents and the rates are the same. -/
theorem regKlyubin_numbers {ζ r ζ' r' : ℝ} (h0 : ζ ≠ 0) (h : ∀ a δ : ℝ, 0 < a → 0 ≤ δ →
    regKlyubin ζ r (sure a δ) = regKlyubin ζ' r' (sure a δ)) : ζ = ζ' ∧ r = r' := by
  have h1 := h 2 0 two_pos le_rfl
  have h2 := h 1 1 one_pos zero_le_one
  rw [regKlyubin_sure, regKlyubin_sure, Real.logb_self_eq_one one_lt_two] at h1
  rw [regKlyubin_sure, regKlyubin_sure, Real.logb_one] at h2
  have e : ζ = ζ' := by linarith
  refine ⟨e, ?_⟩
  have h3 : ζ * r / Real.log 2 = ζ' * r' / Real.log 2 := by linarith
  rw [div_left_inj₀ log_two_pos.ne', ← e] at h3
  exact mul_left_cancel₀ h0 h3

/-- **a metric on the list fixes its exponent and its rate.**

* `hX`: `GoalFree.RegAxioms X`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list

The result: there is exactly one pair of numbers. -/
theorem existsUnique_regKlyubin (hX : RegAxioms X) : ∃! n : ℝ × ℝ,
    1 ≤ n.1 ∧ 0 ≤ n.2 ∧ ∀ S : Situation, S.Ok → X S = regKlyubin n.1 n.2 S := by
  obtain ⟨ζ, r, h1, h2, h⟩ := regKlyubin_unique hX
  refine ⟨(ζ, r), ⟨h1, h2, h⟩, ?_⟩
  rintro ⟨ζ', r'⟩ ⟨h1', -, h'⟩
  have e := regKlyubin_numbers (ne_of_gt (one_pos.trans_le h1')) fun a δ ha hδ =>
    (h' _ (ok_sure ha hδ)).symm.trans (h _ (ok_sure ha hδ))
  exact Prod.ext e.1 e.2

/-! ### Without the last axiom -/

/-- **the axiom on the numbers of options cannot be left out**: the mean of two regularised versions
with different numbers meets the other axioms, and it gives one bit to a free choice between two
sure outcomes, but it does not meet this one.

* `h1`, `h2`, `h1'`, `h2'`: `1 ≤ ζ`; `0 ≤ r`; `1 ≤ ζ'`; `0 ≤ r'`
* `h`: `¬(ζ = ζ' ∧ r = r')`
* `ζ`, `r`, `ζ'`, `r'`: the exponents and rates (implicit), with `h1`, `h1'`: the exponents are at
  least 1, `h2`, `h2'`: the rates are not negative, `h`: the two pairs differ

The result is the conjunction. -/
theorem regOptionsAdd_needed {ζ r ζ' r' : ℝ} (h1 : 1 ≤ ζ) (h2 : 0 ≤ r) (h1' : 1 ≤ ζ')
    (h2' : 0 ≤ r') (h : ¬ (ζ = ζ' ∧ r = r')) :
    (AxiomUnsteered fun S => (regKlyubin ζ r S + regKlyubin ζ' r' S) / 2) ∧
      (AxiomMorePlans fun S => (regKlyubin ζ r S + regKlyubin ζ' r' S) / 2) ∧
        (AxiomOneAfterOther fun S => (regKlyubin ζ r S + regKlyubin ζ' r' S) / 2) ∧
          (AxiomSeenLotBits fun S => (regKlyubin ζ r S + regKlyubin ζ' r' S) / 2) ∧
            (regKlyubin ζ r (freeChoice Bool) + regKlyubin ζ' r' (freeChoice Bool)) / 2 = 1 ∧
              ¬ AxiomOptionsAdd fun S => (regKlyubin ζ r S + regKlyubin ζ' r' S) / 2 := by
  have hX := regAxioms_regKlyubin h1 h2
  have hY := regAxioms_regKlyubin h1' h2'
  refine ⟨fun S Ω _ κ d hS hκ hr hd => ?_, fun Ω _ v d M L hv hd hM hL hML => ?_,
    fun S T hS hT => ?_, fun C _ γ S g0 g1 hS => ?_, ?_, fun H => h ?_⟩
  · linarith [hX.unsteered S Ω κ d hS hκ hr hd, hY.unsteered S Ω κ d hS hκ hr hd]
  · linarith [hX.morePlans Ω v d M L hv hd hM hL hML, hY.morePlans Ω v d M L hv hd hM hL hML]
  · linarith [hX.oneAfterOther S T hS hT, hY.oneAfterOther S T hS hT]
  · show (regKlyubin ζ r (lot γ S) + regKlyubin ζ' r' (lot γ S)) / 2 = _
    rw [hX.seenLotBits C γ S g0 g1 hS, hY.seenLotBits C γ S g0 g1 hS, ← Finset.sum_add_distrib,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun c _ => by ring
  · rw [hX.freeChoice_eq, hY.freeChoice_eq, Fintype.card_bool, Nat.cast_ofNat,
      Real.logb_self_eq_one one_lt_two]
    norm_num
  · refine regKlyubin_numbers (ne_of_gt (one_pos.trans_le h1)) fun a δ ha hδ => ?_
    have okS := ok_sure ha hδ
    have okU : (sure 1 0).Ok := ok_sure one_pos le_rfl
    have half : ∀ x : ℝ, (2 : ℝ) ^ (x / 2) * 2 ^ (x / 2) = 2 ^ x := fun x => by
      rw [← Real.rpow_add two_pos, add_halves]
    have mid : ∀ x y : ℝ, (2 : ℝ) ^ ((x + y) / 2) = 2 ^ (x / 2) * 2 ^ (y / 2) := fun x y => by
      rw [add_div, Real.rpow_add two_pos]
    have s1 : regKlyubin ζ r (sure 1 0) = 0 := sureWorld_of hX.shared
    have s2 : regKlyubin ζ' r' (sure 1 0) = 0 := sureWorld_of hY.shared
    have c0 := H _ _ okS okU
    have c1 := hX.optionsAdd _ _ okS okU
    have c2 := hY.optionsAdd _ _ okS okU
    simp only [mid, s1, s2, zero_div, Real.rpow_zero, mul_one] at c0 c1 c2
    rw [← half (regKlyubin ζ r (sure a δ)), ← half] at c1
    rw [← half (regKlyubin ζ' r' (sure a δ)), ← half] at c2
    obtain ⟨u, hu⟩ : ∃ u : ℝ, (2 : ℝ) ^ (regKlyubin ζ r (sure a δ) / 2) = u := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v : ℝ, (2 : ℝ) ^ (regKlyubin ζ' r' (sure a δ) / 2) = v := ⟨_, rfl⟩
    obtain ⟨p, hp⟩ : ∃ p : ℝ,
        (2 : ℝ) ^ (regKlyubin ζ r ((sure a δ).choice (sure 1 0)) / 2) = p := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q : ℝ,
        (2 : ℝ) ^ (regKlyubin ζ' r' ((sure a δ).choice (sure 1 0)) / 2) = q := ⟨_, rfl⟩
    rw [hu, hv, hp, hq] at c0
    rw [hu, hp] at c1
    rw [hv, hq] at c2
    have s : (u - v) * (u - v) = 0 := by
      have t : p * p * (q * q) = (u * v + 1) * (u * v + 1) := by rw [← c0]; ring
      rw [c1, c2] at t
      linarith
    have e : u = v := sub_eq_zero.1 (mul_self_eq_zero.1 s)
    rw [← hu, ← hv] at e
    have l := congrArg (Real.logb 2) e
    rw [Real.logb_rpow two_pos (by norm_num), Real.logb_rpow two_pos (by norm_num)] at l
    linarith

end GoalFree

end SafeAgents

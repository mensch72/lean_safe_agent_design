import Trial.GoalFree.BitsNeeded
import Trial.GoalFree.RegularisedMore

/-!
# Power without goals, in bits: the axiom on changes that nobody steers is needed (trial)

`BitsNeeded.lean` shows for four of the six axioms of the list `BitsAxioms` that they cannot be left
out. This file does it for `AxiomUnsteered`: some metric meets the other five and not this one.

**The metric.** `entropyMean S` is the mean of two entropy-regularised versions of Klyubin's
empowerment, `E^0` and `E^2`, both read with volumes 1 (`regKlyubinEmpowerment`). With `H` for the
entropy, `E^0` is the greatest entropy of the outcome over all ways to draw the plan. `E^2` charges
once for the uncertainty about the outcome that is left when the plan is known.

* **The other five axioms.** On further plans, on two situations one after the other and on the free
  choice between two sure outcomes each of the two versions meets the axiom, and so does their mean.
  After a lot that is seen each version is the mean of its values in bits, up to the entropy of the
  lot. It enters `E^0` with the sign plus and `E^2` with the sign minus, and cancels.
* **Changes that nobody steers.** A person chooses between two sure outcomes and has one bit. Let
  the second outcome now be spread evenly over two new ones. Then `E^0 = log₂ 3` and
  `E^2 = log₂ (3/2)`, and their mean is `(1/2) log₂ (9/2) > 1`.

**Main result.** `bits_unsteered_needed`.

**Status**: proved with the standard axioms only; no `sorry`. Definition for review: `entropyMean`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

/-! ### Volumes that every plan reads alike -/

/-- a number that is added to the worth of every plan is added to the capacity.

* `[Fintype Ω]`: `Ω` is finite
* `hM`: `M.Ok`
* `Ω`: the outcomes, finitely many (implicit)
* `M`: the menu (implicit), with `hM`: probability laws
* `c`: the worth of each plan
* `k`: the number

The result is the equation. -/
theorem planCapacity_add {Ω : Type} [Fintype Ω] {M : Menu Ω} (hM : M.Ok) (c : M.Opt → ℝ) (k : ℝ) :
    planCapacity M (fun i => c i + k) = planCapacity M c + k := by
  have le : ∀ (c : M.Opt → ℝ) (k : ℝ),
      planCapacity M (fun i => c i + k) ≤ planCapacity M c + k := fun c k => by
    obtain ⟨p, hp, e⟩ := exists_planCapacity hM fun i => c i + k
    have h := le_planCapacity hM c hp
    have e2 : ∑ i, p i * (c i + k) = ∑ i, p i * c i + k := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp.2, one_mul]
    rw [e, e2]
    linarith
  refine le_antisymm (le c k) ?_
  have h := le (fun i => c i + k) (-k)
  simp only [add_neg_cancel_right] at h
  linarith

/-- **with volumes whose mean logarithm is the same under every plan, the version for situations is
the one for menus up to a constant.**

* `hS`, `hd`: `S.Ok`; `∀ (y : S.Out), S.delay y = 0`
* `hk`: `∀ (i : S.menu.Opt), ∑ y, S.menu.law i y * Real.logb 2 (S.vol y) = k`
* `ζ`: the number of the metric
* `S`: the situation (implicit), with `hS`: its laws, `hd`: all delays are 0
* `k`: the common mean of `log₂` of the volume (implicit), with `hk`: the equations

The result is the equation. -/
theorem regKlyubin_volumes (ζ : ℝ) {S : Situation} (hS : S.Ok) (hd : ∀ y, S.delay y = 0) {k : ℝ}
    (hk : ∀ i, ∑ y, S.menu.law i y * Real.logb 2 (S.vol y) = k) :
    regKlyubin ζ 0 S = regKlyubinEmpowerment ζ S.menu - (ζ - 1) * k := by
  have h : planWorth ζ 0 S = fun i => planWorth ζ 0 ⟨S.Out, S.menu, fun _ => 1, fun _ => 0⟩ i
      + -((ζ - 1) * k) := funext fun i => by
    have e : relEnt (S.menu.law i) S.vol = relEnt (S.menu.law i) (fun _ => 1) - k := by
      rw [← hk i, relEnt, relEnt, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rcases eq_or_ne (S.menu.law i y) 0 with h0 | h0
      · simp only [h0, zero_mul, sub_zero]
      · rw [Real.logb_div h0 (hS.vol y).ne', div_one, mul_sub]
    simp only [planWorth, e, hd, mul_zero, Finset.sum_const_zero, add_zero]
    ring
  rw [regKlyubin, h, planCapacity_add hS.menu, regKlyubinEmpowerment_eq, regKlyubin]
  exact (sub_eq_add_neg _ _).symm

/-! ### The version for menus and the axioms -/

/-- the version for menus adds up over two situations, one after the other.

* `hS`, `hT`: `S.Ok`; `T.Ok`
* `ζ`: the number of the metric
* `S`, `T`: the situations (implicit), with `hS`, `hT`: their laws

The result is the equation. -/
theorem menuVersion_andThen (ζ : ℝ) {S T : Situation} (hS : S.Ok) (hT : T.Ok) :
    regKlyubinEmpowerment ζ (S.andThen T).menu
      = regKlyubinEmpowerment ζ S.menu + regKlyubinEmpowerment ζ T.menu := by
  have h := regKlyubin_andThen ζ 0 (bare S.menu) (bare T.menu) (ok_bare hS.menu) (ok_bare hT.menu)
  rw [regKlyubin_unit ζ 0 (S := (bare S.menu).andThen (bare T.menu)) (fun _ => one_mul 1)
    fun _ => add_zero 0, regKlyubin_unit ζ 0 (S := bare S.menu) (fun _ => rfl) fun _ => rfl,
    regKlyubin_unit ζ 0 (S := bare T.menu) (fun _ => rfl) fun _ => rfl] at h
  exact h

/-- **after a lot that is seen the version for menus is the mean of its values, minus `ζ − 1` times
the entropy of the lot.**

* `[Fintype C]`: `C` is finite
* `h0`, `h1`, `hS`: `∀ (c : C), 0 < γ c`; `∑ c, γ c = 1`; `∀ (c : C), (S c).Ok`
* `ζ`: the number of the metric
* `C`: the results of the lot, finitely many (implicit)
* `γ`: their chances (implicit), with `h0`: positive, `h1`: of sum 1
* `S`: the situation after each result (implicit), with `hS`: their laws

The result is the equation. -/
theorem menuVersion_lot (ζ : ℝ) {C : Type} [Fintype C] {γ : C → ℝ} {S : C → Situation}
    (h0 : ∀ c, 0 < γ c) (h1 : ∑ c, γ c = 1) (hS : ∀ c, (S c).Ok) :
    regKlyubinEmpowerment ζ (lot γ S).menu
      = ∑ c, γ c * regKlyubinEmpowerment ζ (S c).menu - (ζ - 1) * bitsEntropy γ := by
  have ok : ∀ c, (bare (S c).menu).Ok := fun c => ok_bare (hS c).menu
  have h := regKlyubin_lot ζ 0 C γ (fun c => bare (S c).menu) h0 h1 ok
  have hk : ∀ f, ∑ z, (lot γ fun c => bare (S c).menu).menu.law f z
      * Real.logb 2 ((lot γ fun c => bare (S c).menu).vol z) = -bitsEntropy γ := fun f => by
    refine (Fintype.sum_sigma _).trans ?_
    rw [bitsEntropy, neg_neg]
    refine Finset.sum_congr rfl fun c _ => ?_
    show ∑ y, γ c * (S c).menu.law (f c) y * Real.logb 2 (γ c * 1) = _
    rw [← Finset.sum_mul, ← Finset.mul_sum, ((hS c).menu (f c)).2, mul_one]
  rw [regKlyubin_volumes ζ (ok_lot h0 h1 ok) (fun _ => rfl) hk] at h
  have e : ∀ c, regKlyubin ζ 0 (bare (S c).menu) = regKlyubinEmpowerment ζ (S c).menu := fun c =>
    regKlyubin_unit ζ 0 (S := bare (S c).menu) (fun _ => rfl) fun _ => rfl
  simp only [e] at h
  have h' : regKlyubinEmpowerment ζ (lot γ S).menu - (ζ - 1) * -bitsEntropy γ
      = ∑ c, γ c * regKlyubinEmpowerment ζ (S c).menu := h
  linarith

/-! ### The metric -/

/-- **The mean of the two entropy-regularised versions `E^0` and `E^2` of Klyubin's empowerment**,
both read with volumes 1. `E^0` is the greatest entropy of the outcome over all ways to draw the
plan. `E^2` is the greatest difference between the information about the plan and the uncertainty
about the outcome that is left when the plan is known.

* `S`: the situation

The result is a real, in bits. -/
noncomputable def entropyMean (S : Situation) : ℝ :=
  (regKlyubinEmpowerment 0 S.menu + regKlyubinEmpowerment 2 S.menu) / 2

/-- a sure outcome, or else an even lot over two others: the choice that shows that noise can raise
`entropyMean`.

* `ζ`: the number of the version

The result is the number of options `2^(E^ζ)` of the choice. -/
theorem menuVersion_sureOrLot (ζ : ℝ) : (2 : ℝ) ^ regKlyubinEmpowerment ζ
    ((sure 1 0).choice (bare (Menu.single fun _ : Bool => (1 : ℝ) / 2))).menu
      = 1 + 2 ^ (-(ζ - 1)) := by
  have hL : (Menu.single fun _ : Bool => (1 : ℝ) / 2).Ok :=
    Menu.ok_single (fun _ => by norm_num) (by rw [Fintype.sum_bool]; norm_num)
  have h := regKlyubin_choice ζ 0 _ _ (ok_sure (a := 1) one_pos (le_refl (0 : ℝ))) (ok_bare hL)
  rw [regKlyubin_unit ζ 0 (S := (sure 1 0).choice (bare (Menu.single fun _ : Bool => (1 : ℝ) / 2)))
    (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl), regKlyubin_sureWorld ζ 0,
    regKlyubin_unit ζ 0 (S := bare (Menu.single fun _ : Bool => (1 : ℝ) / 2)) (fun _ => rfl)
    fun _ => rfl, Real.rpow_zero] at h
  have e : bitsEntropy (fun _ : Bool => (1 : ℝ) / 2) = 1 := by
    rw [bitsEntropy, Fintype.sum_bool, one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
    norm_num
  rw [h, regKlyubinEmpowerment_of_entropy ζ hL (h := 1) fun _ => e,
    klyubin_const hL fun _ _ => rfl, mul_one, zero_sub]

/-- **`AxiomUnsteered` cannot be left out**: the mean of `E^0` and `E^2` meets the other five axioms
and not this one.

The result is the negation of the axiom and the conjunction of the other five. -/
theorem bits_unsteered_needed : ¬ AxiomUnsteered entropyMean ∧ AxiomMorePlans entropyMean ∧
    AxiomOneAfterOther entropyMean ∧ AxiomSeenLotBits entropyMean ∧ AxiomMenuOnly entropyMean ∧
      AxiomOneBit entropyMean := by
  have o1 := ok_sure (a := 1) one_pos (le_refl (0 : ℝ))
  have two : ∀ ζ : ℝ, 0 ≤ ζ → regKlyubinEmpowerment ζ (pickOne Bool) = 1 := fun ζ hζ => by
    rw [regKlyubinEmpowerment_pickOne hζ]
    simp
  have one : AxiomOneBit entropyMean := by
    show (regKlyubinEmpowerment 0 (pickOne Bool) + regKlyubinEmpowerment 2 (pickOne Bool)) / 2 = 1
    rw [two 0 le_rfl, two 2 two_pos.le]
    norm_num
  refine ⟨fun H => ?_, fun Ω _ v d M L _ _ hM hL h => ?_, fun S T hS hT => ?_,
    fun C _ γ S h0 h1 hS => ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl, one⟩
  · -- the second of two sure outcomes is spread evenly over two new ones
    obtain ⟨κ, hκ⟩ : ∃ κ : Bool → Unit ⊕ Bool → ℝ, κ = fun b =>
      cond b (Sum.elim (fun _ => 1) fun _ => 0) (Sum.elim (fun _ => 0) fun _ => 1 / 2) := ⟨_, rfl⟩
    have ch : IsChannel κ := by
      subst hκ
      refine ⟨?_, ?_⟩
      · rintro (_ | _) (_ | _) <;> simp
      · rintro (_ | _) <;> simp [Fintype.sum_sum_type]
    have h := H (freeChoice Bool) (Unit ⊕ Bool) κ (fun _ => 0) (ok_freeChoice Bool) ch
      (by
        subst hκ
        rintro (_ | _)
        · exact ⟨true, by simp⟩
        · exact ⟨false, by simp⟩) fun _ _ _ => le_rfl
    rw [show entropyMean (freeChoice Bool) = 1 from one] at h
    -- the plans of the example are plans of the choice after this change
    have hL : (Menu.single fun _ : Bool => (1 : ℝ) / 2).Ok :=
      Menu.ok_single (fun _ => by norm_num) (by rw [Fintype.sum_bool]; norm_num)
    have law : ∀ (b : Bool) z, ((pickOne Bool).garble κ).law b z = κ b z := fun b z => by
      show ∑ y, (pickOne Bool).law b y * κ y z = κ b z
      rw [Fintype.sum_eq_single b fun y hy => by rw [pickOne_law_ne hy, zero_mul],
        pickOne_law_self, one_mul]
    have sub : ((sure 1 0).choice (bare (Menu.single fun _ : Bool => (1 : ℝ) / 2))).menu.Sub
        ((pickOne Bool).garble κ) := by
      subst hκ
      rintro (_ | _)
      · exact ⟨true, funext fun z => (law true z).trans (by rcases z with _ | _ <;> rfl)⟩
      · exact ⟨false, funext fun z => (law false z).trans (by rcases z with _ | _ <;> rfl)⟩
    have le : ∀ ζ : ℝ, 0 ≤ ζ → regKlyubinEmpowerment ζ
        ((sure 1 0).choice (bare (Menu.single fun _ : Bool => (1 : ℝ) / 2))).menu
          ≤ regKlyubinEmpowerment ζ ((pickOne Bool).garble κ) := fun ζ hζ => by
      have k := regKlyubin_morePlans hζ 0 (Unit ⊕ Bool) (fun _ => 1) (fun _ => 0) _ _
        (fun _ => one_pos) (fun _ => le_rfl) (o1.choice (ok_bare hL)).menu
        ((pickOne_ok Bool).1.garble ch.1 ch.2) sub.within
      exact (regKlyubinEmpowerment_eq ζ _).trans_le
        (k.trans_eq (regKlyubinEmpowerment_eq ζ _).symm)
    have sum : regKlyubinEmpowerment 0
          ((sure 1 0).choice (bare (Menu.single fun _ : Bool => (1 : ℝ) / 2))).menu
        + regKlyubinEmpowerment 2
          ((sure 1 0).choice (bare (Menu.single fun _ : Bool => (1 : ℝ) / 2))).menu ≤ 2 := by
      have h' : (regKlyubinEmpowerment 0 ((pickOne Bool).garble κ)
        + regKlyubinEmpowerment 2 ((pickOne Bool).garble κ)) / 2 ≤ 1 := h
      linarith [le 0 le_rfl, le 2 two_pos.le]
    have big := Real.rpow_le_rpow_of_exponent_le one_le_two sum
    rw [Real.rpow_add two_pos, menuVersion_sureOrLot, menuVersion_sureOrLot] at big
    norm_num at big
  · have h0 := regKlyubin_morePlans (le_refl (0 : ℝ)) 0 Ω (fun _ => 1) (fun _ => 0) M L
      (fun _ => one_pos) (fun _ => le_rfl) hM hL h
    have h2 := regKlyubin_morePlans two_pos.le 0 Ω (fun _ => 1) (fun _ => 0) M L
      (fun _ => one_pos) (fun _ => le_rfl) hM hL h
    rw [← regKlyubinEmpowerment_eq, ← regKlyubinEmpowerment_eq] at h0 h2
    show (regKlyubinEmpowerment 0 M + regKlyubinEmpowerment 2 M) / 2
      ≤ (regKlyubinEmpowerment 0 L + regKlyubinEmpowerment 2 L) / 2
    linarith
  · simp only [entropyMean, menuVersion_andThen _ hS hT]
    ring
  · simp only [entropyMean, menuVersion_lot _ h0 h1 hS, mul_div_assoc', mul_add, ← Finset.sum_div,
      Finset.sum_add_distrib]
    ring

end GoalFree

end SafeAgents

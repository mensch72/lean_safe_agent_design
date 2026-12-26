import Trial.GoalFree.PeopleForm

/-!
# Trial: the power of all for the three lists on one human

`PeopleForm.lean`, applied to the three lists of axioms on one human that single out a metric.

* **`people_iff`**: with the list `GoalFreeAxioms` the value of a group is the power of all of the
  published note, `−(1/ξ) log₂ ∑ w 2^(−ξ I(S))` with `I = power ζ r`. No axiom names a goal, and
  none names a separate metric for one human.
* `people_reg_iff`: with the list `RegAxioms`, `regKlyubin ζ r` stands in the place of `I`.
* `people_family_iff`: with the list of `family_iff`, a metric of the family between the two.
* `people_numbers`, `people_family_numbers`: the values determine all numbers.

**Status**: proved with the standard axioms only; no `sorry`; no new definition.
-/

namespace SafeAgents

namespace GoalFree

open WholeAgg WholeLow

variable {X : Situation → ℝ}

/-! ### Every number from 0 on is reached -/

/-- with the list for the family every number from 0 on is the power of some situation.

* `hX`, `hs`, `hg`, `hx`: `GoalFree.OptionAxioms X`; `GoalFree.AxiomSeenLot X`;
  `GoalFree.AxiomLotNoGain X`; `0 ≤ x`
* `X`: the metric (implicit), with `hX`: the option axioms, `hs`: a scale after a lot that is seen,
  `hg`: no gain on average by drawing a lot
* `x`: the number (implicit), with `hx`: not negative

The result is a situation with this power. -/
theorem OptionAxioms.exists_value (hX : OptionAxioms X) (hs : AxiomSeenLot X)
    (hg : AxiomLotNoGain X) {x : ℝ} (hx : 0 ≤ x) : ∃ T : Situation, T.Ok ∧ X T = x := by
  have h1 : X (freeChoice Bool) = 1 := freeChoice_bool (hX.shared hs) hX.optionsAdd
  refine GoalFree.exists_value (hX.shared hs) ?_ (ok_freeChoice Bool) (h1 ▸ one_pos) hx
  exact (bits_or_mean hX hs hg).imp_right fun ⟨β, h0, _, hm⟩ => ⟨β, h0, hm⟩

/-- with the list for the published note every number from 0 on is the power of some situation.

* `hX`, `hx`: `GoalFree.GoalFreeAxioms X`; `0 ≤ x`
* `X`: the metric (implicit), with `hX`: the list
* `x`: the number (implicit), with `hx`: not negative

The result is a situation with this power. -/
theorem GoalFreeAxioms.exists_value (hX : GoalFreeAxioms X) {x : ℝ} (hx : 0 ≤ x) :
    ∃ T : Situation, T.Ok ∧ X T = x := by
  obtain ⟨ζ, r, hζ, hr, e⟩ := (goalFree_iff X).1 hX
  have z0 : 0 < ζ := one_pos.trans_le hζ
  obtain ⟨h1, h2, h3⟩ := familyPower_axioms zero_le_one le_rfl hζ hr
  obtain ⟨T, hT, v⟩ := h1.exists_value h2 h3 (mul_nonneg z0.le hx)
  refine ⟨T, hT, ?_⟩
  rw [familyPower_one] at v
  rw [e T hT]
  exact mul_left_cancel₀ z0.ne' v

/-! ### The three characterisations -/

/-- **The power of all of the published note, characterised without goals.**

* `Φ`: the value of a group

The result is the equivalence: `Φ` meets the axioms on several persons and "no compensation", and
for one human alone the list `GoalFreeAxioms`, exactly if `Φ` is the power of all of the note with
some numbers `ξ > 0`, `ζ ≥ 1` and `r ≥ 0`. -/
theorem people_iff (Φ : Multiset (ℝ × Situation) → ℝ) :
    (PeopleAxioms Φ ∧ AxiomPeopleNoComp Φ ∧ GoalFreeAxioms (alone Φ)) ↔
      ∃ ξ ζ r : ℝ, 0 < ξ ∧ 1 ≤ ζ ∧ 0 ≤ r ∧
        ∀ m, IsPeople m → Φ m = peoplePower ξ (power ζ r) m := by
  refine (people_iff_of (fun X hX => hX.oneAfterOther) (fun X hX x hx => hX.exists_value hx)
    (fun X Y h hY => ?_) Φ).trans ⟨?_, ?_⟩
  · obtain ⟨ζ, r, hζ, hr, e⟩ := (goalFree_iff Y).1 hY
    exact (goalFree_iff X).2 ⟨ζ, r, hζ, hr, fun S hS => (h S hS).trans (e S hS)⟩
  · rintro ⟨ξ, X, hξ, hX, e⟩
    obtain ⟨ζ, r, hζ, hr, e'⟩ := (goalFree_iff X).1 hX
    exact ⟨ξ, ζ, r, hξ, hζ, hr, fun m hm =>
      (e m hm).trans (peoplePower_congr fun q hq => e' _ (hm.member q hq).2)⟩
  · rintro ⟨ξ, ζ, r, hξ, hζ, hr, e⟩
    exact ⟨ξ, power ζ r, hξ, power_axioms hζ hr, e⟩

/-- **The same with `regKlyubin ζ r` for one human.**

* `Φ`: the value of a group

The result is the equivalence, with the list `RegAxioms` for one human alone. -/
theorem people_reg_iff (Φ : Multiset (ℝ × Situation) → ℝ) :
    (PeopleAxioms Φ ∧ AxiomPeopleNoComp Φ ∧ RegAxioms (alone Φ)) ↔
      ∃ ξ ζ r : ℝ, 0 < ξ ∧ 1 ≤ ζ ∧ 0 ≤ r ∧
        ∀ m, IsPeople m → Φ m = peoplePower ξ (regKlyubin ζ r) m := by
  refine (people_iff_of (fun X hX => hX.oneAfterOther) (fun X hX x hx => ?_)
    (fun X Y h hY => ?_) Φ).trans ⟨?_, ?_⟩
  · have h1 : X (freeChoice Bool) = 1 := freeChoice_bool hX.shared hX.optionsAdd
    exact exists_value hX.shared (Or.inl hX.seenLotBits) (ok_freeChoice Bool) (h1 ▸ one_pos) hx
  · obtain ⟨ζ, r, hζ, hr, e⟩ := (regAxioms_iff Y).1 hY
    exact (regAxioms_iff X).2 ⟨ζ, r, hζ, hr, fun S hS => (h S hS).trans (e S hS)⟩
  · rintro ⟨ξ, X, hξ, hX, e⟩
    obtain ⟨ζ, r, hζ, hr, e'⟩ := (regAxioms_iff X).1 hX
    exact ⟨ξ, ζ, r, hξ, hζ, hr, fun m hm =>
      (e m hm).trans (peoplePower_congr fun q hq => e' _ (hm.member q hq).2)⟩
  · rintro ⟨ξ, ζ, r, hξ, hζ, hr, e⟩
    exact ⟨ξ, regKlyubin ζ r, hξ, regAxioms_regKlyubin hζ hr, e⟩

/-- **The same with the family between the two metrics for one human.**

* `Φ`: the value of a group

The result is the equivalence, with the list of `family_iff` for one human alone. -/
theorem people_family_iff (Φ : Multiset (ℝ × Situation) → ℝ) :
    (PeopleAxioms Φ ∧ AxiomPeopleNoComp Φ ∧
        (OptionAxioms (alone Φ) ∧ AxiomSeenLot (alone Φ) ∧ AxiomLotNoGain (alone Φ))) ↔
      ∃ ξ β ζ r : ℝ, 0 < ξ ∧ 0 ≤ β ∧ β ≤ 1 ∧ 1 ≤ ζ ∧ 0 ≤ r ∧
        ∀ m, IsPeople m → Φ m = peoplePower ξ (familyPower β ζ r) m := by
  refine (people_iff_of (A := fun X => OptionAxioms X ∧ AxiomSeenLot X ∧ AxiomLotNoGain X)
    (fun X hX => hX.1.oneAfterOther) (fun X hX x hx => hX.1.exists_value hX.2.1 hX.2.2 hx)
    (fun X Y h hY => ?_) Φ).trans ⟨?_, ?_⟩
  · obtain ⟨β, ζ, r, h0, h1, hζ, hr, e⟩ := (family_iff Y).1 hY
    exact (family_iff X).2 ⟨β, ζ, r, h0, h1, hζ, hr, fun S hS => (h S hS).trans (e S hS)⟩
  · rintro ⟨ξ, X, hξ, hX, e⟩
    obtain ⟨β, ζ, r, h0, h1, hζ, hr, e'⟩ := (family_iff X).1 hX
    exact ⟨ξ, β, ζ, r, hξ, h0, h1, hζ, hr, fun m hm =>
      (e m hm).trans (peoplePower_congr fun q hq => e' _ (hm.member q hq).2)⟩
  · rintro ⟨ξ, β, ζ, r, hξ, h0, h1, hζ, hr, e⟩
    exact ⟨ξ, familyPower β ζ r, hξ, familyPower_axioms h0 h1 hζ hr, e⟩

/-! ### The numbers -/

/-- the exponent can be read off two humans who have one sure outcome each.

* `hξ`, `hξ'`, `hX`, `hY`: `ξ ≠ 0`; `ξ' ≠ 0`; `X (GoalFree.sure 1 0) = 0`; `Y (GoalFree.sure 1 0) =
  0`
* `ξ`, `ξ'`: the exponents (implicit), with `hξ`, `hξ'`: not 0
* `X`, `Y`: the metrics for one human (implicit), with `hX`, `hY`: that situation has the power 0
* `h`: the two forms agree on all groups

The result is `ξ = ξ'`. -/
theorem peoplePower_exponent {ξ ξ' : ℝ} (hξ : ξ ≠ 0) (hξ' : ξ' ≠ 0) {Y : Situation → ℝ}
    (hX : X (sure 1 0) = 0) (hY : Y (sure 1 0) = 0)
    (h : ∀ m, IsPeople m → peoplePower ξ X m = peoplePower ξ' Y m) : ξ = ξ' := by
  have e := h _ (isPeople_one two_pos (ok_sure (a := 1) one_pos (le_refl (0 : ℝ))))
  have l : ∀ {η : ℝ} {Z : Situation → ℝ}, Z (sure 1 0) = 0 →
      peoplePower η Z {(2, sure 1 0)} = -(1 / η) := fun {η Z} hZ => by
    rw [peoplePower, Multiset.map_singleton, aggOf, aggLow_singleton, hZ, lowOf_zero, mul_one,
      levelL, Real.logb_self_eq_one one_lt_two, mul_one]
  rw [l hX, l hY, neg_inj] at e
  field_simp at e
  exact e.symm

/-- **The values of all groups determine the three numbers** of the note's power of all.

* `hξ`, `hζ`, `hr`, `hξ'`: `0 < ξ`; `1 ≤ ζ`; `0 ≤ r`; `0 < ξ'`
* `hζ'`, `hr'`: `1 ≤ ζ'`; `0 ≤ r'`
* `ξ`, `ζ`, `r` and `ξ'`, `ζ'`, `r'`: the numbers (implicit), each with its condition
* `h`: the two forms agree on all groups

The result is the equality of the numbers. -/
theorem people_numbers {ξ ζ r ξ' ζ' r' : ℝ} (hξ : 0 < ξ) (hζ : 1 ≤ ζ) (hr : 0 ≤ r) (hξ' : 0 < ξ')
    (hζ' : 1 ≤ ζ') (hr' : 0 ≤ r')
    (h : ∀ m, IsPeople m → peoplePower ξ (power ζ r) m = peoplePower ξ' (power ζ' r') m) :
    ξ = ξ' ∧ ζ = ζ' ∧ r = r' := by
  have hone : ∀ S : Situation, S.Ok → power ζ r S = power ζ' r' S := fun S hS => by
    have e : alone (peoplePower ξ (power ζ r)) S = alone (peoplePower ξ' (power ζ' r')) S :=
      h _ (isPeople_one one_pos hS)
    rwa [alone_peoplePower hξ.ne', alone_peoplePower hξ'.ne'] at e
  have s := sureWorld_of (power_axioms hζ hr).toAxiomsShared
  have s' := sureWorld_of (power_axioms hζ' hr').toAxiomsShared
  refine ⟨peoplePower_exponent hξ.ne' hξ'.ne' s s' h, ?_⟩
  obtain ⟨p, -, u⟩ := (goalFree_existsUnique (power ζ r)).1 (power_axioms hζ hr)
  have a := u (ζ, r) ⟨hζ, hr, fun S _ => rfl⟩
  have b := u (ζ', r') ⟨hζ', hr', hone⟩
  exact Prod.mk.inj (a.trans b.symm)

/-- **The same for the family**: the values of all groups determine the four numbers.

* `hξ`, `h0`, `h1`, `hζ`: `0 < ξ`; `0 ≤ β`; `β ≤ 1`; `1 ≤ ζ`
* `hr`, `hξ'`, `h0'`, `h1'`: `0 ≤ r`; `0 < ξ'`; `0 ≤ β'`; `β' ≤ 1`
* `hζ'`, `hr'`: `1 ≤ ζ'`; `0 ≤ r'`
* `ξ`, `β`, `ζ`, `r` and `ξ'`, `β'`, `ζ'`, `r'`: the numbers (implicit), each with its condition
* `h`: the two forms agree on all groups

The result is the equality of the numbers. -/
theorem people_family_numbers {ξ β ζ r ξ' β' ζ' r' : ℝ} (hξ : 0 < ξ) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hζ : 1 ≤ ζ) (hr : 0 ≤ r) (hξ' : 0 < ξ') (h0' : 0 ≤ β') (h1' : β' ≤ 1) (hζ' : 1 ≤ ζ')
    (hr' : 0 ≤ r') (h : ∀ m, IsPeople m →
      peoplePower ξ (familyPower β ζ r) m = peoplePower ξ' (familyPower β' ζ' r') m) :
    ξ = ξ' ∧ β = β' ∧ ζ = ζ' ∧ r = r' := by
  have hone : ∀ S : Situation, S.Ok → familyPower β ζ r S = familyPower β' ζ' r' S :=
    fun S hS => by
      have e : alone (peoplePower ξ (familyPower β ζ r)) S =
          alone (peoplePower ξ' (familyPower β' ζ' r')) S := h _ (isPeople_one one_pos hS)
      rwa [alone_peoplePower hξ.ne', alone_peoplePower hξ'.ne'] at e
  obtain ⟨a1, a2, -⟩ := familyPower_axioms h0 h1 hζ hr
  obtain ⟨b1, b2, -⟩ := familyPower_axioms h0' h1' hζ' hr'
  exact ⟨peoplePower_exponent hξ.ne' hξ'.ne' (sureWorld_of (a1.shared a2))
    (sureWorld_of (b1.shared b2)) h, family_numbers h0 h1 hζ hr h0' h1' hζ' hr' hone⟩

end GoalFree

end SafeAgents

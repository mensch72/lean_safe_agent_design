import Trial.Levels.FamilyPosed

/-!
# Trial: families whose links lead back (plan task 6.1): the examples

The examples of `notes/model-families.md`, Section 7.3, exactly.

* `FamilyCycle.family wA wB`: two models `A` and `B`, each with a start and an exit; every exit is
  handed over to the start of the other. One passage through `A` has the weight `wA` and collects 1,
  one through `B` has the weight `wB` and collects nothing. The family is well posed exactly if
  `wA * wB ≠ 1` (`FamilyCycle.wellPosed_iff_weights`). If no time passes, both weights are 1: a play
  goes round for ever, and the joined system has no solution at all (`FamilyCycle.no_value`).
  With the weights 9/10 and 1 the values are 10 and 10, with 1/2 and 1/2 they are 4/3 and 2/3.
* `FamilyCycle.halves`: one model whose two exits, each reached with the weight 1/2, lead back to
  its start. Each of the two circles loses weight, and yet the joined system has no solution
  (`FamilyCycle.halves_no_value`): "every circle loses weight" is not enough.
-/

namespace SafeAgents.FamilyCycle

/-! ## Two models that hand over to each other -/

section TwoModels

variable {K : Type} [Field K]

/-- **Two models that lead into each other.** The index `false` is the model `A`, `true` is `B`; in
each model the state `false` is the start and `true` the exit.

* `K`, `[Field K]`: the scalars, a field (implicit)
* `wA`, `wB`: the weight of one passage through `A` and through `B` (1 if no time passes)

The result is a family of two models; the passage through `A` collects 1, that through `B` 0. -/
noncomputable def family (wA wB : K) : ModelFamily K K Bool (fun _ => Bool) where
  model i :=
    { exit := fun x => x
      pay := fun _ => if i then 0 else 1
      kern := fun _ => Finsupp.single true (if i then wB else wA) }
  link i j :=
    { same := fun x y => i ≠ j ∧ x = true ∧ y = false
      hand := fun x => if x then some (Meas.pure false) else none }

/-- the rule of the example: every exit is handed over to the other model.

The result is `some (!i)` at the exit of the model `i` and `none` at a start. -/
def rule : PassRule Bool (fun _ => Bool) := fun p => if p.2 then some (!p.1) else none

/-- one step of the joined system from the exit of a model leads to the start of the other.

* `K`, `[Field K]`, `wA`, `wB`: as in `family`
* `i`: the model
* `v`: a function on the places

The result is the expectation of `v` under the joined kernel at the exit of `i`. -/
theorem expect_exit (wA wB : K) (i : Bool) (v : Place Bool (fun _ => Bool) → K) :
    Meas.expect ((family wA wB).joinKern rule ⟨i, true⟩) v = v ⟨!i, false⟩ := by
  have h : (family wA wB).handAt rule ⟨i, true⟩ =
      some (Meas.map (Sigma.mk (!i)) (Meas.pure false)) :=
    (family wA wB).handAt_eq (j := !i) (by simp [rule]) (by simp [family])
  rw [ModelFamily.joinKern_hand _ h, Meas.expect_map, Meas.expect_pure]

/-- one step of the joined system from the start of a model leads to its exit, with the weight of
the passage.

* `K`, `[Field K]`, `wA`, `wB`: as in `family`
* `i`: the model
* `v`: a function on the places

The result is the expectation of `v` under the joined kernel at the start of `i`. -/
theorem expect_start (wA wB : K) (i : Bool) (v : Place Bool (fun _ => Bool) → K) :
    Meas.expect ((family wA wB).joinKern rule ⟨i, false⟩) v =
      (if i then wB else wA) * v ⟨i, true⟩ := by
  have h : (family wA wB).handAt rule ⟨i, false⟩ = none :=
    (family wA wB).handAt_none (by simp [rule])
  rw [ModelFamily.joinKern_move _ h (by simp [family]), Meas.expect_map]
  simp [family, Meas.expect]

/-- **The family is well posed exactly if the weight of a round is not 1.**

* `K`, `[Field K]`, `wA`, `wB`: as in `family`

The result is the equivalence with `wA * wB ≠ 1`; the determinant of the system is `1 - wA wB`. -/
theorem wellPosed_iff_weights (wA wB : K) :
    WellPosed K ((family wA wB).joinKern rule) ↔ wA * wB ≠ 1 := by
  constructor
  · intro h e
    obtain ⟨v, hv, -⟩ := h fun p => if p = ⟨false, false⟩ then 1 else 0
    have h1 := hv ⟨false, false⟩
    have h2 := hv ⟨false, true⟩
    have h3 := hv ⟨true, false⟩
    have h4 := hv ⟨true, true⟩
    rw [expect_start] at h1 h3
    rw [expect_exit] at h2 h4
    simp at h1 h2 h3 h4
    rw [h2, h3, h4, ← mul_assoc, e, one_mul] at h1
    exact one_ne_zero (left_eq_add.1 (h1.trans (add_comm _ _)))
  · intro h c
    have hd : 1 - wA * wB ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    obtain ⟨x, hx⟩ : ∃ x, x * (1 - wA * wB) = c ⟨false, false⟩ +
        wA * (c ⟨false, true⟩ + c ⟨true, false⟩ + wB * c ⟨true, true⟩) :=
      ⟨_ / (1 - wA * wB), div_mul_cancel₀ _ hd⟩
    refine ⟨fun p => if p.1 then (if p.2 then c ⟨true, true⟩ + x
        else c ⟨true, false⟩ + wB * (c ⟨true, true⟩ + x))
      else (if p.2 then c ⟨false, true⟩ + (c ⟨true, false⟩ + wB * (c ⟨true, true⟩ + x)) else x),
      ?_, ?_⟩
    · rintro ⟨_ | _, _ | _⟩
      · rw [expect_start]
        simp only [Bool.false_eq_true, ite_false, ite_true]
        linear_combination hx
      · rw [expect_exit]; simp
      · rw [expect_start]; simp
      · rw [expect_exit]; simp
    · intro v hv
      have h1 := hv ⟨false, false⟩
      have h2 := hv ⟨false, true⟩
      have h3 := hv ⟨true, false⟩
      have h4 := hv ⟨true, true⟩
      rw [expect_start] at h1 h3
      rw [expect_exit] at h2 h4
      simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true]
        at h1 h2 h3 h4
      have e : v ⟨false, false⟩ = x := by
        apply mul_right_cancel₀ hd
        rw [hx]
        linear_combination h1 + wA * h2 + wA * h3 + wA * wB * h4
      funext p
      obtain ⟨_ | _, _ | _⟩ := p
      · simpa using e
      · simp [h2, h3, h4, e]
      · simp [h3, h4, e]
      · simp [h4, e]

/-- **The values**: where the family is well posed, the start of `A` has the value `1 / (1 - wA wB)`
and the start of `B` the value `wB / (1 - wA wB)`, for all inputs, since no exit is left without a
link.

* `K`, `[Field K]`, `wA`, `wB`: as in `family`
* `h`: the weight of a round is not 1
* `b`: the inputs

The result is the two equations. -/
theorem value_eq {wA wB : K} (h : wA * wB ≠ 1) (b : Place Bool (fun _ => Bool) → K) :
    (family wA wB).value rule b ⟨false, false⟩ = 1 / (1 - wA * wB) ∧
      (family wA wB).value rule b ⟨true, false⟩ = wB / (1 - wA * wB) := by
  have hd : 1 - wA * wB ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have hv := ((family wA wB).isValue_iff rule b _).1
    (ModelFamily.value_isValue ((wellPosed_iff_weights wA wB).2 h) b)
  generalize (family wA wB).value rule b = v at hv ⊢
  have h1 := hv ⟨false, false⟩
  have h2 := hv ⟨false, true⟩
  have h3 := hv ⟨true, false⟩
  have h4 := hv ⟨true, true⟩
  rw [expect_start] at h1 h3
  rw [expect_exit] at h2 h4
  rw [ModelFamily.joinPay_move _ _ ((family wA wB).handAt_none (by simp [rule]))
    (by simp [family])] at h1 h3
  rw [ModelFamily.joinPay_hand _ _ ((family wA wB).handAt_eq (j := !false) (by simp [rule])
    (by simp [family]; rfl))] at h2
  rw [ModelFamily.joinPay_hand _ _ ((family wA wB).handAt_eq (j := !true) (by simp [rule])
    (by simp [family]; rfl))] at h4
  simp [family] at h1 h2 h3 h4
  constructor
  · rw [eq_div_iff hd]
    linear_combination h1 + wA * h2 + wA * h3 + wA * wB * h4
  · rw [eq_div_iff hd]
    linear_combination wB * h1 + wA * wB * h2 + h3 + wB * h4

/-- **No value where a round loses no weight**: with `wA * wB = 1`, in particular if no time passes,
the joined system has no solution, whatever the inputs.

* `K`, `[Field K]`, `wA`, `wB`: as in `family`
* `h`: the weight of a round is 1
* `b`: the inputs

The result is that no function on the places solves the joined system. -/
theorem no_value {wA wB : K} (h : wA * wB = 1) (b : Place Bool (fun _ => Bool) → K) :
    ¬ ∃ v, (family wA wB).IsValue rule b v := by
  rintro ⟨v, hv⟩
  have hv := ((family wA wB).isValue_iff rule b v).1 hv
  have h1 := hv ⟨false, false⟩
  have h2 := hv ⟨false, true⟩
  have h3 := hv ⟨true, false⟩
  have h4 := hv ⟨true, true⟩
  rw [expect_start] at h1 h3
  rw [expect_exit] at h2 h4
  rw [ModelFamily.joinPay_move _ _ ((family wA wB).handAt_none (by simp [rule]))
    (by simp [family])] at h1 h3
  rw [ModelFamily.joinPay_hand _ _ ((family wA wB).handAt_eq (j := !false) (by simp [rule])
    (by simp [family]; rfl))] at h2
  rw [ModelFamily.joinPay_hand _ _ ((family wA wB).handAt_eq (j := !true) (by simp [rule])
    (by simp [family]; rfl))] at h4
  simp [family] at h1 h2 h3 h4
  rw [h2, h3, h4, ← mul_assoc, h, one_mul] at h1
  exact one_ne_zero (left_eq_add.1 (h1.trans (add_comm _ _)))

end TwoModels

/-- the weights 9/10 and 1 give the values 10 and 10 (the note's example).

* `b`: the inputs (no exit is left without a link, so they are not read)

The result is the two values over the rationals. -/
theorem value_nine_tenths (b : Place Bool (fun _ => Bool) → ℚ) :
    (family (9 / 10 : ℚ) 1).value rule b ⟨false, false⟩ = 10 ∧
      (family (9 / 10 : ℚ) 1).value rule b ⟨true, false⟩ = 10 := by
  obtain ⟨h1, h2⟩ := value_eq (wA := (9 / 10 : ℚ)) (wB := 1) (by norm_num) b
  rw [h1, h2]
  norm_num

/-- the weights 1/2 and 1/2 give the values 4/3 and 2/3 (the note's example).

* `b`: the inputs (not read)

The result is the two values over the rationals. -/
theorem value_halves (b : Place Bool (fun _ => Bool) → ℚ) :
    (family (1 / 2 : ℚ) (1 / 2)).value rule b ⟨false, false⟩ = 4 / 3 ∧
      (family (1 / 2 : ℚ) (1 / 2)).value rule b ⟨true, false⟩ = 2 / 3 := by
  obtain ⟨h1, h2⟩ := value_eq (wA := (1 / 2 : ℚ)) (wB := 1 / 2) (by norm_num) b
  rw [h1, h2]
  norm_num

/-! ## Two circles that each lose weight -/

/-- **One model whose two exits lead back to its start**, each reached with the weight 1/2. The
state `none` is the start, `some c` the two exits; a move from the start collects 1.

The result is a family of one model, linked to itself. -/
noncomputable def halves : ModelFamily ℚ ℚ Unit (fun _ => Option Bool) where
  model _ :=
    { exit := Option.isSome
      pay := fun _ => 1
      kern := fun _ => Finsupp.single (some false) (1 / 2) + Finsupp.single (some true) (1 / 2) }
  link _ _ :=
    { same := fun x y => x.isSome ∧ y = none
      hand := fun x => if x.isSome then some (Meas.pure none) else none }

/-- the rule of `halves`: every exit is handed over.

The result is the only model at an exit and `none` at the start. -/
def halvesRule : PassRule Unit (fun _ => Option Bool) := fun p =>
  if p.2.isSome then some () else none

/-- **"Every circle loses weight" is not enough**: each of the two circles of `halves` has the
weight 1/2, and yet the joined system has no solution, whatever the inputs.

* `b`: the inputs

The result: each exit is reached from the start with the weight 1/2 and leads back to it for sure,
and no function on the places solves the joined system. -/
theorem halves_no_value (b : Place Unit (fun _ => Option Bool) → ℚ) :
    (∀ c, halves.joinKern halvesRule ⟨(), none⟩ ⟨(), some c⟩ = 1 / 2 ∧
      halves.joinKern halvesRule ⟨(), some c⟩ = Meas.pure ⟨(), none⟩) ∧
      ¬ ∃ v, halves.IsValue halvesRule b v := by
  have hs : halves.joinKern halvesRule ⟨(), none⟩ = Meas.map (Sigma.mk ())
      (Finsupp.single (some false) (1 / 2) + Finsupp.single (some true) (1 / 2)) :=
    ModelFamily.joinKern_move _ (halves.handAt_none (by simp [halvesRule])) (by simp [halves])
  have hh : ∀ c, halves.handAt halvesRule ⟨(), some c⟩ = some (Meas.pure ⟨(), none⟩) := fun c => by
    rw [halves.handAt_eq (j := ()) (ε := Meas.pure none) (by simp [halvesRule]) (by simp [halves])]
    simp [Meas.map, Meas.pure, Finsupp.mapDomain_single]
  refine ⟨fun c => ⟨?_, ModelFamily.joinKern_hand _ (hh c)⟩, ?_⟩
  · rw [hs]
    cases c <;> simp [Meas.map, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
  · rintro ⟨v, hv⟩
    have h1 : v ⟨(), none⟩ = 1 + (1 / 2 * v ⟨(), some false⟩ + 1 / 2 * v ⟨(), some true⟩) := by
      have e := (halves.isValue_iff halvesRule b v).1 hv ⟨(), none⟩
      rw [hs, Meas.expect_map, Meas.expect_add, ModelFamily.joinPay_move _ _
        (halves.handAt_none (by simp [halvesRule])) (by simp [halves])] at e
      simpa [halves, Meas.expect] using e
    have h2 : ∀ c, v ⟨(), some c⟩ = v ⟨(), none⟩ := fun c => by
      rw [hv.hand _ _ (hh c), Meas.expect_pure]
    rw [h2, h2] at h1
    linarith

end SafeAgents.FamilyCycle

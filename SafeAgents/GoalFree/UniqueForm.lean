import SafeAgents.GoalFree.UniqueCount

/-!
# Power without goals: the count behind a metric

Third part of the proof that the axioms of `Situations.lean` force the metric of the published note.
`exists_hasCount`: behind every metric `X` on the list there is a count `2^(ζ X)` with `ζ ≥ 1` that

* is `a^(1−ζ) e^(−ζ r δ)` for a sure outcome of volume `a` that comes after the time `δ`, with one
  rate `r ≥ 0`;
* is the mean of the counts after a seen lot;
* is the sum of the counts for a free choice among several sure outcomes.

`not_linear`: the mean of a seen lot is not a mean of the powers themselves. If it were, a choice
among three situations would depend on the brackets.

New definitions: `HasCount`, `pick`,
devices of the proof.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ}

/-! ### A free choice among several sure outcomes -/

/-- **a free choice among several sure outcomes.**

* `[Fintype ι]`, `[Nonempty ι]`: `ι` is finite; `ι` is not empty
* `ι`: the outcomes, finitely many and at least one
* `a`: the volume of each
* `δ`: the delay of each

The result is a situation. -/
noncomputable def pick (ι : Type) [Fintype ι] [Nonempty ι] (a δ : ι → ℝ) : Situation where
  Out := ι
  menu := pickOne ι
  vol := a
  delay := δ

/-- it is a situation with its laws.

* `[Fintype ι]`, `[Nonempty ι]`: `ι` is finite; `ι` is not empty
* `ha`, `hδ`: `∀ (i : ι), 0 < a i`; `∀ (i : ι), 0 ≤ δ i`
* `ι`: the outcomes, finitely many and at least one (implicit)
* `a`: the volumes (implicit), with `ha`: positive
* `δ`: the delays (implicit), with `hδ`: not negative

The result is the property. -/
theorem ok_pick {ι : Type} [Fintype ι] [Nonempty ι] {a δ : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hδ : ∀ i, 0 ≤ δ i) : (pick ι a δ).Ok := ⟨(pickOne_ok ι).1, ha, hδ⟩

/-- who chooses `b` gets `b` for sure.

* `[Fintype B]`, `[Nonempty B]`: `B` is finite; `B` is not empty
* `B`: the outcomes, finitely many and at least one (implicit)
* `b`: the chosen one

The result is the equation. -/
theorem pickOne_law_self {B : Type} [Fintype B] [Nonempty B] (b : B) : (pickOne B).law b b = 1 :=
  ite_eq_left rfl

/-- who chooses `b` never gets another outcome.

* `[Fintype B]`, `[Nonempty B]`: `B` is finite; `B` is not empty
* `h`: `y ≠ b`
* `B`: the outcomes, finitely many and at least one (implicit)
* `b`, `y`: the chosen and the other one (implicit), with `h`: they differ

The result is the equation. -/
theorem pickOne_law_ne {B : Type} [Fintype B] [Nonempty B] {b y : B} (h : y ≠ b) :
    (pickOne B).law b y = 0 := ite_eq_right h

/-- a renaming that keeps outcomes apart keeps the laws of a free choice.

* `[Fintype B]`, `[Nonempty B]`, `[Fintype C]`, `[Nonempty C]`: `B` is finite; `B` is not empty; `C`
  is finite; `C` is not empty
* `hf`: `Function.Injective f`
* `B`, `C`: the old and the new names, finitely many and at least one (implicit)
* `f`: the renaming, with `hf`: it keeps outcomes apart
* `b`: the chosen outcome
* `y`: the outcome looked at

The result is the equation. -/
theorem pickOne_law_map {B C : Type} [Fintype B] [Nonempty B] [Fintype C] [Nonempty C] (f : B → C)
    (hf : Function.Injective f) (b y : B) : (pickOne C).law (f b) (f y) = (pickOne B).law b y := by
  by_cases h : y = b
  · rw [h, pickOne_law_self, pickOne_law_self]
  · rw [pickOne_law_ne h, pickOne_law_ne fun e => h (hf e)]

/-- other names of the outcomes do not change the power of a free choice.

* `[Fintype ι]`, `[Nonempty ι]`, `[Fintype κ]`, `[Nonempty κ]`: `ι` is finite; `ι` is not empty; `κ`
  is finite; `κ` is not empty
* `hX`, `ha`, `hδ`: `GoalFree.AxiomsShared X`; `∀ (i : κ), 0 < a i`; `∀ (i : κ), 0 ≤ δ i`
* `X`: the metric (implicit), with `hX`: it meets the shared axioms
* `ι`, `κ`: the new and the old names, finitely many and at least one (implicit)
* `e`: the renaming
* `a`: the volumes (implicit), with `ha`: positive
* `δ`: the delays (implicit), with `hδ`: not negative

The result is the equation. -/
theorem pick_equiv (hX : AxiomsShared X) {ι κ : Type} [Fintype ι] [Nonempty ι] [Fintype κ]
    [Nonempty κ] (e : ι ≃ κ) {a δ : κ → ℝ} (ha : ∀ i, 0 < a i) (hδ : ∀ i, 0 ≤ δ i) :
    X (pick κ a δ) = X (pick ι (fun i => a (e i)) fun i => δ (e i)) := by
  refine eq_of_relabel hX (ok_pick (fun i => ha (e i)) fun i => hδ (e i)) (ok_pick ha hδ) e
    (fun _ => rfl) (fun _ => rfl) (fun (k : κ) => ⟨e.symm k, fun (i : ι) => ?_⟩)
    fun (j : ι) => ⟨e j, fun (i : ι) => ?_⟩
  · show (pickOne κ).law k (e i) = (pickOne ι).law (e.symm k) i
    rw [← pickOne_law_map e e.injective, e.apply_symm_apply]
  · exact (pickOne_law_map e e.injective j i).symm

/-- **where the counts add up over every choice, the count of a free choice among sure outcomes is
the sum over the outcomes.**

* `[Finite ι]`, `[Fintype ι]`, `[Nonempty ι]`: `ι` is finite; `ι` is finite; `ι` is not empty
* `hX`: `GoalFree.AxiomsShared X`
* `one`: `∀ {a δ : ℝ}, 0 < a → 0 ≤ δ → 2 ^ (ζ * X (GoalFree.sure a δ)) = a ^ (1 - ζ) * Real.exp
  (-(r * δ)) ^ ζ`
* `ch`: `∀ {S T : Situation}, S.Ok → T.Ok → 2 ^ (ζ * X (S.choice T)) = 2 ^ (ζ * X S) + 2 ^ (ζ * X
  T)`
* `ζ`, `r`: the exponent and the rate (implicit)
* `X`: the metric (implicit), with `hX`: it meets the shared axioms, `one`: the counts of sure
  outcomes, `ch`: over a choice between two separate situations the counts add up
* `ι`: the outcomes, finitely many and at least one
* `a`: the volumes, positive
* `δ`: the delays, not negative

The result is the equation. -/
theorem count_pick_of {ζ r : ℝ} (hX : AxiomsShared X)
    (one : ∀ {a δ : ℝ}, 0 < a → 0 ≤ δ →
      (2 : ℝ) ^ (ζ * X (sure a δ)) = a ^ (1 - ζ) * Real.exp (-(r * δ)) ^ ζ)
    (ch : ∀ {S T : Situation}, S.Ok → T.Ok →
      (2 : ℝ) ^ (ζ * X (S.choice T)) = 2 ^ (ζ * X S) + 2 ^ (ζ * X T)) (ι : Type)
    [Finite ι] : ∀ [Fintype ι] [Nonempty ι] (a δ : ι → ℝ), (∀ i, 0 < a i) → (∀ i, 0 ≤ δ i) →
      (2 : ℝ) ^ (ζ * X (pick ι a δ)) = ∑ i, a i ^ (1 - ζ) * Real.exp (-(r * δ i)) ^ ζ := by
  refine Finite.induction_empty_option (P := fun ι => ∀ [Fintype ι] [Nonempty ι] (a δ : ι → ℝ),
    (∀ i, 0 < a i) → (∀ i, 0 ≤ δ i) →
      (2 : ℝ) ^ (ζ * X (pick ι a δ))
        = ∑ i, a i ^ (1 - ζ) * Real.exp (-(r * δ i)) ^ ζ) ?_ ?_ ?_ ι
  · intro α β e ih _ _ a δ ha hδ
    let _ := Fintype.ofEquiv β e.symm
    have : Nonempty α := e.nonempty
    rw [pick_equiv hX e ha hδ, ih _ _ (fun i => ha (e i)) fun i => hδ (e i)]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  · intro _ hn
    exact (not_nonempty_pempty hn).elim
  · intro α _ ih _ _ a δ ha hδ
    rcases isEmpty_or_nonempty α with hα | hα
    · have e : Unit ≃ Option α := ⟨fun _ => none, fun _ => (), fun _ => rfl, fun x => by
        rcases x with _ | x
        exacts [rfl, hα.elim x]⟩
      have s : X (pick (Option α) a δ) = X (sure (a (e ())) (δ (e ()))) := by
        rw [pick_equiv hX e ha hδ]
        exact eq_of_relabel hX (ok_sure (ha _) (hδ _))
          (ok_pick (fun i => ha (e i)) fun i => hδ (e i)) (Equiv.refl Unit) (fun _ => rfl)
          (fun _ => rfl) (fun _ => ⟨(), fun _ => pickOne_law_self ()⟩)
          fun _ => ⟨(), fun _ => (pickOne_law_self ()).symm⟩
      rw [s, one (ha _) (hδ _), ← Fintype.sum_equiv e (fun u => a (e u) ^ (1 - ζ)
        * Real.exp (-(r * δ (e u))) ^ ζ) _ fun _ => rfl, Fintype.sum_unique]
    · have hp : (pick α (fun i => a (some i)) fun i => δ (some i)).Ok :=
        ok_pick (fun i => ha _) fun i => hδ _
      have hs : (sure (a none) (δ none)).Ok := ok_sure (ha _) (hδ _)
      have hn : ∀ y : α, some y ≠ (none : Option α) := fun _ => Option.some_ne_none _
      have s : X (pick (Option α) a δ)
          = X ((pick α (fun i => a (some i)) fun i => δ (some i)).choice
            (sure (a none) (δ none))) := by
        refine eq_of_relabel hX (hp.choice hs) (ok_pick ha hδ)
          (Equiv.optionEquivSumPUnit α).symm ?_ ?_ ?_ ?_
        · rintro (y | y) <;> rfl
        · rintro (y | y) <;> rfl
        · intro (i : Option α)
          refine ⟨Equiv.optionEquivSumPUnit α i, ?_⟩
          rcases i with _ | i <;> rintro (y | y)
          · exact pickOne_law_ne (B := Option α) (hn y)
          · exact pickOne_law_self (B := Option α) _
          · exact pickOne_law_map some (Option.some_injective α) i y
          · exact pickOne_law_ne (B := Option α) (hn i).symm
        · intro (i : α ⊕ Unit)
          refine ⟨(Equiv.optionEquivSumPUnit α).symm i, ?_⟩
          rcases i with i | i <;> rintro (y | y)
          · exact (pickOne_law_map some (Option.some_injective α) i y).symm
          · exact (pickOne_law_ne (B := Option α) (hn i).symm).symm
          · exact (pickOne_law_ne (B := Option α) (hn y)).symm
          · exact (pickOne_law_self (B := Option α) _).symm
      rw [s, ch hp hs, one (ha _) (hδ _), ih _ _ (fun i => ha _) fun i => hδ _]
      rw [Fintype.sum_equiv (Equiv.optionEquivSumPUnit α) _ (fun z : α ⊕ Unit =>
        (Sum.elim (fun i => a (some i)) (fun _ => a none) z) ^ (1 - ζ)
          * Real.exp (-(r * Sum.elim (fun i => δ (some i)) (fun _ => δ none) z)) ^ ζ) fun x => ?_,
        Fintype.sum_sum_type]
      · simp
      · rcases x with _ | x <;> rfl

/-! ### The count -/

/-- **The count behind a metric.**

* `X`: the metric
* `ζ`: the exponent
* `r`: the rate of discounting

The result is a proposition, the conjunction of the fields; the count is `2^(ζ X)`. -/
structure HasCount (X : Situation → ℝ) (ζ r : ℝ) : Prop where
  /-- the exponent is at least 1 -/
  exponent : 1 ≤ ζ
  /-- the rate is not negative -/
  rate : 0 ≤ r
  /-- the count of a sure outcome of volume `a` after the delay `δ` -/
  sure : ∀ {a δ : ℝ}, 0 < a → 0 ≤ δ →
    (2 : ℝ) ^ (ζ * X (sure a δ)) = a ^ (1 - ζ) * Real.exp (-(r * δ)) ^ ζ
  /-- after a seen lot the count is the mean of the counts -/
  lot : ∀ (C : Type) [Fintype C] (γ : C → ℝ) (S : C → Situation), (∀ c, 0 < γ c) →
    ∑ c, γ c = 1 → (∀ c, (S c).Ok) →
      (2 : ℝ) ^ (ζ * X (lot γ S)) = ∑ c, γ c * 2 ^ (ζ * X (S c))
  /-- the count of a free choice among several sure outcomes is the sum of their counts -/
  several : ∀ (ι : Type) [Fintype ι] [Nonempty ι] (a δ : ι → ℝ), (∀ i, 0 < a i) →
    (∀ i, 0 ≤ δ i) →
      (2 : ℝ) ^ (ζ * X (pick ι a δ)) = ∑ i, a i ^ (1 - ζ) * Real.exp (-(r * δ i)) ^ ζ

/-- the power of a choice in terms of a seen lot over the two situations.

* `hX`, `hS`, `hT`: `GoalFree.GoalFreeAxioms X`; `S.Ok`; `T.Ok`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `S`, `T`: the two situations (implicit), with `hS`, `hT`: their laws

The result is the equation. -/
theorem choice_eq (hX : GoalFreeAxioms X) {S T : Situation} (hS : S.Ok) (hT : T.Ok) :
    X (S.choice T) = X (lot (fun _ : Bool => 1 / 2) fun b => (cond b S T).andThen (sure 2 0))
      + 1 := by
  rw [← coin_eq_lot hX.toAxiomsShared hS hT, hX.lotForChoice S T hS hT]
  ring

/-- **the power after a seen lot is not the mean of the powers.**

* `hX`: `GoalFree.GoalFreeAxioms X`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `lin`: the assumption that it is the mean, for all lots

The result is a contradiction. -/
theorem not_linear (hX : GoalFreeAxioms X)
    (lin : ∀ (C : Type) [Fintype C] (γ : C → ℝ) (S : C → Situation), (∀ c, 0 < γ c) →
      ∑ c, γ c = 1 → (∀ c, (S c).Ok) → X (lot γ S) = ∑ c, γ c * X (S c)) : False := by
  have hY := hX.toAxiomsShared
  have h2 : (sure 2 0).Ok := ok_sure two_pos le_rfl
  have h1 : (sure 1 0).Ok := ok_sure one_pos le_rfl
  have z : X (sure 1 0) = 0 := sureWorld_of hY
  obtain ⟨U, hU, u1⟩ := exists_one hX
  have ch : ∀ {S T : Situation}, S.Ok → T.Ok →
      X (S.choice T) = 1 + X (sure 2 0) + (X S + X T) / 2 := by
    intro S T hS hT
    rw [choice_eq hX hS hT, lin _ _ _ half_pos_lot half_sum_lot
      fun b => (ok_cond hS hT b).andThen h2, Fintype.sum_bool]
    show 1 / 2 * X (S.andThen (sure 2 0)) + 1 / 2 * X (T.andThen (sure 2 0)) + 1 = _
    rw [hX.oneAfterOther _ _ hS h2, hX.oneAfterOther _ _ hT h2]
    ring
  have a := choice_assoc hY h1 h1 hU
  rw [ch h1 (h1.choice hU), ch h1 hU, ch (h1.choice h1) hU, ch h1 h1, z, u1] at a
  linarith

/-- **behind every metric on the list there is a count.**

* `hX`: `GoalFree.GoalFreeAxioms X`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list

The result is the existence of the exponent `ζ` and of the rate `r`. -/
theorem exists_hasCount (hX : GoalFreeAxioms X) : ∃ ζ r : ℝ, HasCount X ζ r := by
  have hY := hX.toAxiomsShared
  have h2 : (sure 2 0).Ok := ok_sure two_pos le_rfl
  have h1 : (sure 1 0).Ok := ok_sure one_pos le_rfl
  have z : X (sure 1 0) = 0 := sureWorld_of hY
  obtain ⟨U, hU, u1⟩ := exists_one hX
  rcases seenLot_form hY ⟨U, hU, u1⟩ with lin | ⟨l, l0, ex⟩
  · exact (not_linear hX fun C _ γ S => lin C γ S).elim
  set q := X (sure 2 0) with hq
  have ch : ∀ {S T : Situation}, S.Ok → T.Ok → (2 : ℝ) ^ (l * X (S.choice T))
      = 2 ^ l * 2 ^ (l * q) / 2 * (2 ^ (l * X S) + 2 ^ (l * X T)) := by
    intro S T hS hT
    rw [choice_eq hX hS hT, mul_add, mul_one, Real.rpow_add two_pos,
      ex _ _ _ half_pos_lot half_sum_lot fun b => (ok_cond hS hT b).andThen h2, Fintype.sum_bool]
    show (1 / 2 * (2 : ℝ) ^ (l * X (S.andThen (sure 2 0)))
      + 1 / 2 * 2 ^ (l * X (T.andThen (sure 2 0)))) * 2 ^ l = _
    rw [hX.oneAfterOther _ _ hS h2, hX.oneAfterOther _ _ hT h2, mul_add, mul_add,
      Real.rpow_add two_pos, Real.rpow_add two_pos]
    ring
  have w0 : (0 : ℝ) < 2 ^ l := Real.rpow_pos_of_pos two_pos l
  have v0 : (0 : ℝ) < 2 ^ (l * q) := Real.rpow_pos_of_pos two_pos _
  have w1 : (2 : ℝ) ^ l ≠ 1 := by
    intro h
    have := congrArg (Real.logb 2) h
    rw [Real.logb_rpow two_pos (by norm_num), Real.logb_one] at this
    exact l0 this
  -- the factor of a choice is one
  have fac : (2 : ℝ) ^ l * 2 ^ (l * q) / 2 = 1 := by
    have a : (2 : ℝ) ^ (l * X ((sure 1 0).choice ((sure 1 0).choice U)))
        = 2 ^ (l * X (((sure 1 0).choice (sure 1 0)).choice U)) := by
      rw [choice_assoc hY h1 h1 hU]
    rw [ch h1 (h1.choice hU), ch h1 hU, ch (h1.choice h1) hU, ch h1 h1, z, u1, mul_zero,
      Real.rpow_zero, mul_one] at a
    set c := (2 : ℝ) ^ l * 2 ^ (l * q) / 2 with hc
    have c0 : 0 < c := by positivity
    have a2 := mul_left_cancel₀ c0.ne' a
    have a3 : (c - 1) * (1 - 2 ^ l) = 0 := by linear_combination (-1 : ℝ) * a2
    rcases mul_eq_zero.1 a3 with h | h
    · linarith
    · exact absurd (by linarith) w1
  have uw : (2 : ℝ) ^ l * 2 ^ (l * q) = 2 := by linarith
  have ch' : ∀ {S T : Situation}, S.Ok → T.Ok → (2 : ℝ) ^ (l * X (S.choice T))
      = 2 ^ (l * X S) + 2 ^ (l * X T) := by
    intro S T hS hT
    rw [ch hS hT, fac, one_mul]
  -- one lot over two sure outcomes
  have hhalf : X (sure (1 / 2) 0) = -q := by
    have := sure_andThen hY (a := 1 / 2) (by norm_num) two_pos le_rfl (le_refl 0)
    rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num, add_zero, z] at this
    linarith
  have g0 : ∀ b : Bool, (0 : ℝ) < cond b (1 / 3) (2 / 3) := by rintro (_ | _) <;> norm_num
  have g1 : ∑ b : Bool, cond b (1 / 3 : ℝ) (2 / 3) = 1 := by
    rw [Fintype.sum_bool]; norm_num
  have ga : ∀ b : Bool, (0 : ℝ) < cond b 2 (1 / 2) := by rintro (_ | _) <;> norm_num
  have m := sure_mean_le hY g0 g1 ga (b := 1) (by rw [Fintype.sum_bool]; norm_num)
  have e := ex _ _ _ g0 g1 fun b => ok_sure (ga b) le_rfl
  rw [Fintype.sum_bool] at e
  have e' : (2 : ℝ) ^ (l * X (lot (fun b : Bool => cond b (1 / 3 : ℝ) (2 / 3))
      fun b => sure (cond b 2 (1 / 2)) 0)) = 1 / 3 * 2 ^ (l * q) + 2 / 3 * (2 ^ (l * q))⁻¹ := by
    rw [e]
    show 1 / 3 * (2 : ℝ) ^ (l * X (sure 2 0)) + 2 / 3 * 2 ^ (l * X (sure (1 / 2) 0)) = _
    rw [hhalf, mul_neg, Real.rpow_neg two_pos.le]
  rw [z] at m
  have lpos : 0 < l := by
    by_contra hn
    have ln : l < 0 := lt_of_le_of_ne (not_lt.1 hn) l0
    have a : (2 : ℝ) ^ (l * X (lot (fun b : Bool => cond b (1 / 3 : ℝ) (2 / 3))
        fun b => sure (cond b 2 (1 / 2)) 0)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (mul_nonpos_of_nonpos_of_nonneg ln.le m)
    have b : (2 : ℝ) ^ l < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two ln
    rw [e'] at a
    have c : 2 < (2 : ℝ) ^ (l * q) := by nlinarith
    have d : (2 : ℝ) ^ (l * q) * (2 ^ (l * q))⁻¹ = 1 := mul_inv_cancel₀ v0.ne'
    nlinarith
  have u1' : (2 : ℝ) ^ (l * q) ≤ 1 := by
    have a : 1 ≤ (2 : ℝ) ^ (l * X (lot (fun b : Bool => cond b (1 / 3 : ℝ) (2 / 3))
        fun b => sure (cond b 2 (1 / 2)) 0)) :=
      Real.one_le_rpow one_le_two (mul_nonneg lpos.le m)
    have b : 1 < (2 : ℝ) ^ l := Real.one_lt_rpow one_lt_two lpos
    rw [e'] at a
    have c : (2 : ℝ) ^ (l * q) < 2 := by nlinarith
    have d : (2 : ℝ) ^ (l * q) * (2 ^ (l * q))⁻¹ = 1 := mul_inv_cancel₀ v0.ne'
    by_contra hn
    push Not at hn
    nlinarith [mul_pos (sub_pos.2 hn) (sub_pos.2 c)]
  have l1 : 1 ≤ l := by
    have : (2 : ℝ) ^ (1 : ℝ) ≤ 2 ^ l := by rw [Real.rpow_one]; nlinarith
    exact (Real.rpow_le_rpow_left_iff one_lt_two).1 this
  have q0 : q ≤ 0 := by
    by_contra hn
    push Not at hn
    have := Real.one_lt_rpow one_lt_two (mul_pos lpos hn)
    linarith
  have lq : l * q = 1 - l := by
    have : (2 : ℝ) ^ (l + l * q) = 2 ^ (1 : ℝ) := by
      rw [Real.rpow_add two_pos, uw, Real.rpow_one]
    have := congrArg (Real.logb 2) this
    rw [Real.logb_rpow two_pos (by norm_num), Real.logb_rpow two_pos (by norm_num)] at this
    linarith
  obtain ⟨ρ, hρ, hd⟩ := sure_delay hY
  have ln2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have one : ∀ {a δ : ℝ}, 0 < a → 0 ≤ δ → (2 : ℝ) ^ (l * X (sure a δ))
      = a ^ (1 - l) * Real.exp (-(ρ * Real.log 2 * δ)) ^ l := fun {a δ} ha hδ => by
    have s := sure_andThen hY ha one_pos (le_refl 0) hδ
    rw [mul_one, zero_add, sure_volume hY q0 ha, hd δ hδ, ← hq] at s
    rw [s, mul_add, Real.rpow_add two_pos, ← mul_assoc, lq, mul_comm (1 - l),
      Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) ha, ← Real.exp_mul,
      Real.rpow_def_of_pos two_pos (l * _)]
    congr 2
    ring
  exact ⟨l, ρ * Real.log 2, l1, by positivity, one, fun C _ γ S => ex C γ S,
    fun ι _ _ => count_pick_of hY one ch' ι⟩

/-- **the count of a free choice among sure outcomes is the sum over the outcomes.**

* `[Finite ι]`, `[Fintype ι]`, `[Nonempty ι]`: `ι` is finite; `ι` is finite; `ι` is not empty
* `h`: `GoalFree.HasCount X ζ r`
* `ζ`, `r`: the exponent and the rate (implicit)
* `X`: the metric (implicit), with `h`: `2^(ζ X)` is its count
* `ι`: the outcomes, finitely many and at least one
* `a`: the volumes, positive
* `δ`: the delays, not negative

The result is the equation. -/
theorem count_pick {ζ r : ℝ} (h : HasCount X ζ r) (ι : Type)
    [Finite ι] : ∀ [Fintype ι] [Nonempty ι] (a δ : ι → ℝ), (∀ i, 0 < a i) → (∀ i, 0 ≤ δ i) →
      (2 : ℝ) ^ (ζ * X (pick ι a δ)) = ∑ i, a i ^ (1 - ζ) * Real.exp (-(r * δ i)) ^ ζ :=
  fun a δ ha hδ => h.several ι a δ ha hδ

end GoalFree

end SafeAgents

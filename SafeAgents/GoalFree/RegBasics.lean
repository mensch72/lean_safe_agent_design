import SafeAgents.GoalFree.BitsChoice
import SafeAgents.GoalFree.BitsRatio
import SafeAgents.GoalFree.RegularisedLots

/-!
# The list of the regularised version: sure outcomes and free choices

First part of the proof that the axioms `RegAxioms` hold for no metric but `regKlyubin ζ r`
(`RegUnique.lean`). For a metric `X` that meets them:

* `exists_regForm`: a sure outcome of volume `a` after the delay `δ` has the power
  `−b log₂ a − ρ δ`, with two numbers `b, ρ ≥ 0` that belong to the metric (`RegForm X b ρ`).
* `RegForm.two_rpow_pick`: a free choice among sure outcomes has as many options `2^X` as they have
  together; `sureCount b ρ a δ = a^(−b) 2^(−ρ δ)` is the number of options of one of them.
  `RegAxioms.freeChoice_eq`: among `n` sure outcomes of volume 1 at once there are `log₂ n` bits.
* `RegForm.le_logb`: no menu on given outcomes has more options than the free choice among these
  outcomes. `RegForm.le_of_delay`: a lower bound of the power, for all menus on given outcomes.

None of these uses the mean after a seen lot, so they are proved for each metric with the shared
axioms whose free choices among sure outcomes have as many options as these outcomes have together
(`SureForm X b ρ`). That is so where the options of every choice add up (`two_rpow_pick_of`,
`exists_sureForm`). The metrics of `Between.lean` need them in this form (`MeanUnique.lean`).

New definitions: `RegForm`,
`SureForm`, `sureCount`, `Situation.withMenu`, devices of the proof.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ} {b ρ : ℝ}

/-! ### Sure outcomes -/

/-- **A metric on the list `RegAxioms`, with the two numbers that fix its values of sure outcomes.**

* `X`: the metric
* `b`: how much power falls if the volume of a sure outcome doubles
* `ρ`: how much power falls for each unit of time that a sure outcome comes later

The result is a proposition, the conjunction of the fields. -/
structure RegForm (X : Situation → ℝ) (b ρ : ℝ) : Prop where
  /-- the metric meets the axioms -/
  onList : RegAxioms X
  /-- more volume does not raise the power of a sure outcome -/
  vol : 0 ≤ b
  /-- a longer delay does not raise it -/
  rate : 0 ≤ ρ
  /-- the power of a sure outcome of volume `a` after the delay `δ` -/
  sure : ∀ {a δ : ℝ}, 0 < a → 0 ≤ δ → X (sure a δ) = -(b * Real.logb 2 a) - ρ * δ

/-- **The number of options of one sure outcome**: `a^(−b) 2^(−ρ δ)`.

* `b`, `ρ`: the two numbers of the metric, as in `RegForm`
* `a`: the volume of the outcome
* `δ`: its delay

The result is a real; it is `2^X` for the sure outcome (`RegForm.two_rpow_sure`). -/
noncomputable def sureCount (b ρ a δ : ℝ) : ℝ := a ^ (-b) * 2 ^ (-(ρ * δ))

/-- it is positive.

* `ha`: `0 < a`
* `b`, `ρ`: the two numbers of the metric (implicit)
* `a`: the volume (implicit), with `ha`: positive
* `δ`: the delay

The result is the inequality. -/
theorem sureCount_pos {a : ℝ} (ha : 0 < a) (δ : ℝ) : 0 < sureCount b ρ a δ :=
  mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos two_pos _)

/-- its logarithm.

* `ha`: `0 < a`
* `b`, `ρ`: the two numbers of the metric (implicit)
* `a`: the volume (implicit), with `ha`: positive
* `δ`: the delay

The result is the equation. -/
theorem logb_sureCount {a : ℝ} (ha : 0 < a) (δ : ℝ) :
    Real.logb 2 (sureCount b ρ a δ) = -(b * Real.logb 2 a) - ρ * δ := by
  rw [sureCount, Real.logb_mul (Real.rpow_pos_of_pos ha _).ne'
    (Real.rpow_pos_of_pos two_pos _).ne', Real.logb_rpow_eq_mul_logb_of_pos ha,
    Real.logb_rpow two_pos (by norm_num)]
  ring

/-- **A metric with the shared axioms, and the two numbers that fix its values of sure outcomes and
of free choices among them.** This is what `RegForm` keeps if nothing is said about the mean after a
seen lot. Where the options of every choice add up, the field on several outcomes follows from the
others (`exists_sureForm`). It also serves the metrics of `Between.lean`, and metrics of which only
the free choices among sure outcomes are known.

* `X`: the metric
* `b`: how much power falls if the volume of a sure outcome doubles
* `ρ`: how much power falls for each unit of time that a sure outcome comes later

The result is a proposition, the conjunction of the fields. -/
structure SureForm (X : Situation → ℝ) (b ρ : ℝ) : Prop where
  /-- the metric meets the four shared axioms -/
  shared : AxiomsShared X
  /-- a free choice among several sure outcomes has as many options as they have together -/
  several : ∀ (ι : Type) [Fintype ι] [Nonempty ι] (a δ : ι → ℝ), (∀ i, 0 < a i) →
    (∀ i, 0 ≤ δ i) → (2 : ℝ) ^ X (pick ι a δ) = ∑ i, sureCount b ρ (a i) (δ i)
  /-- more volume does not raise the power of a sure outcome -/
  vol : 0 ≤ b
  /-- a longer delay does not raise it -/
  rate : 0 ≤ ρ
  /-- the power of a sure outcome of volume `a` after the delay `δ` -/
  sure : ∀ {a δ : ℝ}, 0 < a → 0 ≤ δ → X (sure a δ) = -(b * Real.logb 2 a) - ρ * δ

/-- **where the options of every choice add up, a free choice among sure outcomes has as many
options as they have together.**

* `[Finite ι]`, `[Fintype ι]`, `[Nonempty ι]`: `ι` is finite; `ι` is finite; `ι` is not empty
* `hX`, `ho`: `GoalFree.AxiomsShared X`; `GoalFree.AxiomOptionsAdd X`
* `hs`: `∀ {a δ : ℝ}, 0 < a → 0 ≤ δ → X (GoalFree.sure a δ) = -(b * Real.logb 2 a) - ρ * δ`
* `X`: the metric (implicit), with `hX`: it meets the shared axioms, `ho`: over a choice the options
  add up
* `b`, `ρ`: the two numbers of its sure outcomes (implicit), with `hs`: their power
* `ι`: the outcomes, finitely many and at least one
* `a`: the volumes, positive
* `δ`: the delays, not negative

The result is the equation. -/
theorem two_rpow_pick_of (hX : AxiomsShared X) (ho : AxiomOptionsAdd X)
    (hs : ∀ {a δ : ℝ}, 0 < a → 0 ≤ δ → X (sure a δ) = -(b * Real.logb 2 a) - ρ * δ) (ι : Type)
    [Finite ι] :
    ∀ [Fintype ι] [Nonempty ι] (a δ : ι → ℝ), (∀ i, 0 < a i) → (∀ i, 0 ≤ δ i) →
      (2 : ℝ) ^ X (pick ι a δ) = ∑ i, sureCount b ρ (a i) (δ i) := by
  refine Finite.induction_empty_option (P := fun ι => ∀ [Fintype ι] [Nonempty ι] (a δ : ι → ℝ),
    (∀ i, 0 < a i) → (∀ i, 0 ≤ δ i) →
      (2 : ℝ) ^ X (pick ι a δ) = ∑ i, sureCount b ρ (a i) (δ i)) ?_ ?_ ?_ ι
  · intro α β e ih _ _ a δ ha hδ
    let _ := Fintype.ofEquiv β e.symm
    have : Nonempty α := e.nonempty
    rw [pick_equiv hX e ha hδ, ih _ _ (fun i => ha (e i)) fun i => hδ (e i)]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  · intro _ hn
    exact (not_nonempty_pempty hn).elim
  · intro α _ ih _ _ a δ ha hδ
    have one : ∀ {a δ : ℝ}, 0 < a → 0 ≤ δ → (2 : ℝ) ^ X (sure a δ) = sureCount b ρ a δ :=
      fun {a δ} ha hδ => by
        rw [hs ha hδ, ← logb_sureCount ha,
          Real.rpow_logb two_pos (by norm_num) (sureCount_pos ha δ)]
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
      rw [s, one (ha _) (hδ _),
        ← Fintype.sum_equiv e (fun u => sureCount b ρ (a (e u)) (δ (e u))) _ fun _ => rfl,
        Fintype.sum_unique]
    · have hp : (pick α (fun i => a (some i)) fun i => δ (some i)).Ok :=
        ok_pick (fun i => ha _) fun i => hδ _
      have hs' : (sure (a none) (δ none)).Ok := ok_sure (ha _) (hδ _)
      have hn : ∀ y : α, some y ≠ (none : Option α) := fun _ => Option.some_ne_none _
      have s : X (pick (Option α) a δ)
          = X ((pick α (fun i => a (some i)) fun i => δ (some i)).choice
            (sure (a none) (δ none))) := by
        refine eq_of_relabel hX (hp.choice hs') (ok_pick ha hδ)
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
      rw [s, ho _ _ hp hs', one (ha _) (hδ _),
        ih _ _ (fun i => ha _) fun i => hδ _]
      rw [Fintype.sum_equiv (Equiv.optionEquivSumPUnit α) _ (fun z : α ⊕ Unit =>
        sureCount b ρ (Sum.elim (fun i => a (some i)) (fun _ => a none) z)
          (Sum.elim (fun i => δ (some i)) (fun _ => δ none) z)) fun x => ?_,
        Fintype.sum_sum_type]
      · simp
      · rcases x with _ | x <;> rfl

/-- a metric on the list has this form.

* `h`: `GoalFree.RegForm X b ρ`
* `X`, `b`, `ρ`: the metric and its two numbers (implicit), with `h`: it is on the list

The result is the property. -/
theorem RegForm.sureForm (h : RegForm X b ρ) : SureForm X b ρ :=
  ⟨h.onList.shared, fun ι _ _ => two_rpow_pick_of h.onList.shared h.onList.optionsAdd h.sure ι,
    h.vol, h.rate, h.sure⟩

/-- a sure outcome of volume 2 has a power of at most 0: a seen lot between the volumes 2 (chance
1/3) and 1/2 (chance 2/3) can be merged into one sure outcome of volume 1.

* `hX`: `GoalFree.RegAxioms X`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list

The result is the inequality. -/
theorem sure_two_nonpos (hX : RegAxioms X) : X (sure 2 0) ≤ 0 := by
  have h := hX.shared
  have s0 : X (sure 1 0) = 0 := sureWorld_of h
  have g0 : ∀ c : Bool, (0 : ℝ) < cond c (1 / 3) (2 / 3) := by
    rintro (_ | _) <;> norm_num
  have g1 : ∑ c : Bool, (cond c (1 / 3) (2 / 3) : ℝ) = 1 := by
    rw [Fintype.sum_bool]
    norm_num
  have a0 : ∀ c : Bool, (0 : ℝ) < cond c 2 (1 / 2) := by
    rintro (_ | _) <;> norm_num
  have le := sure_mean_le h g0 g1 a0 (b := 1) (by
    rw [Fintype.sum_bool]
    norm_num)
  rw [s0, hX.seenLotBits Bool _ _ g0 g1 fun c => ok_sure (a0 c) le_rfl, Fintype.sum_bool] at le
  have le' : (0 : ℝ) ≤ 1 / 3 * X (sure 2 0) + 2 / 3 * X (sure (1 / 2) 0) := le
  have e := sure_andThen h two_pos (one_half_pos (α := ℝ)) le_rfl (le_refl (0 : ℝ))
  rw [mul_one_div_cancel two_ne_zero, add_zero, s0] at e
  linarith

/-- **the power of sure outcomes** under a metric with the shared axioms, over whose choices the
options add up.

* `h`, `ho`, `h2`: `GoalFree.AxiomsShared X`; `GoalFree.AxiomOptionsAdd X`; `X (GoalFree.sure 2 0) ≤
  0`
* `X`: the metric (implicit), with `h`: it meets the shared axioms, `ho`: over a choice the options
  add up, `h2`: a sure outcome of volume 2 has a power of at most 0

The result is the existence of the two numbers. -/
theorem exists_sureForm (h : AxiomsShared X) (ho : AxiomOptionsAdd X) (h2 : X (sure 2 0) ≤ 0) :
    ∃ b ρ : ℝ, SureForm X b ρ := by
  obtain ⟨ρ, r0, hρ⟩ := sure_delay h
  have hs : ∀ {a δ : ℝ}, 0 < a → 0 ≤ δ →
      X (sure a δ) = -(-X (sure 2 0) * Real.logb 2 a) - ρ * δ := fun {a δ} ha hδ => by
    have e := sure_andThen h ha one_pos (le_refl 0) hδ
    rw [mul_one, zero_add, sure_volume h h2 ha, hρ δ hδ] at e
    rw [e]
    ring
  exact ⟨-X (sure 2 0), ρ, h, fun ι _ _ => two_rpow_pick_of h ho hs ι, neg_nonneg.2 h2, r0, hs⟩

/-- **the power of sure outcomes, under every metric on the list.**

* `hX`: `GoalFree.RegAxioms X`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list

The result is the existence of the two numbers. -/
theorem exists_regForm (hX : RegAxioms X) : ∃ b ρ : ℝ, RegForm X b ρ :=
  let ⟨b, ρ, h⟩ := exists_sureForm hX.shared hX.optionsAdd (sure_two_nonpos hX)
  ⟨b, ρ, hX, h.vol, h.rate, h.sure⟩

/-! ### The number of options -/

/-- **`2^X` of a sure outcome.**

* `h`, `ha`, `hδ`: `GoalFree.SureForm X b ρ`; `0 < a`; `0 ≤ δ`
* `X`, `b`, `ρ`: the metric and its two numbers (implicit), with `h`: their form
* `a`: the volume (implicit), with `ha`: positive
* `δ`: the delay (implicit), with `hδ`: not negative

The result is the equation. -/
theorem SureForm.two_rpow_sure (h : SureForm X b ρ) {a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) :
    (2 : ℝ) ^ X (GoalFree.sure a δ) = sureCount b ρ a δ := by
  rw [h.sure ha hδ, ← logb_sureCount ha, Real.rpow_logb two_pos (by norm_num) (sureCount_pos ha δ)]

/-- the numbers of options of two sure outcomes, one after the other, multiply.

* `ha`, `ha'`: `0 < a`; `0 < a'`
* `b`, `ρ`: the two numbers of the metric (implicit)
* `a`, `a'`: the volumes (implicit), with `ha`, `ha'`: positive
* `δ`, `δ'`: the delays

The result is the equation. -/
theorem sureCount_mul {a a' : ℝ} (ha : 0 < a) (ha' : 0 < a') (δ δ' : ℝ) :
    sureCount b ρ (a * a') (δ + δ') = sureCount b ρ a δ * sureCount b ρ a' δ' := by
  rw [sureCount, sureCount, sureCount, Real.mul_rpow ha.le ha'.le,
    show -(ρ * (δ + δ')) = -(ρ * δ) + -(ρ * δ') by ring, Real.rpow_add two_pos]
  ring

/-- `m` sure outcomes that share a volume.

* `ha`, `hm`: `0 < a`; `0 < m`
* `b`, `ρ`: the two numbers of the metric (implicit)
* `a`: the volume that is shared (implicit), with `ha`: positive
* `m`: their number, or any number (implicit), with `hm`: positive
* `δ`: the delay

The result is the equation. -/
theorem sureCount_div {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (δ : ℝ) :
    m * sureCount b ρ (a / m) δ = m ^ (1 + b) * sureCount b ρ a δ := by
  have p := Real.rpow_pos_of_pos hm b
  rw [sureCount, sureCount, Real.div_rpow ha.le hm.le, Real.rpow_neg hm.le, Real.rpow_add hm,
    Real.rpow_one]
  field_simp

/-- a multiple of the volume.

* `ha`, `hc`: `0 < a`; `0 < c`
* `b`, `ρ`: the two numbers of the metric (implicit)
* `a`: the volume (implicit), with `ha`: positive
* `c`: the factor (implicit), with `hc`: positive
* `δ`: the delay

The result is the equation. -/
theorem sureCount_smul {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (δ : ℝ) :
    sureCount b ρ (c * a) δ = c ^ (-b) * sureCount b ρ a δ := by
  rw [sureCount, sureCount, Real.mul_rpow hc.le ha.le, mul_assoc]

/-! ### Free choices among sure outcomes -/

/-- **a free choice among sure outcomes has as many options as they have together.**

* `[Finite ι]`, `[Fintype ι]`, `[Nonempty ι]`: `ι` is finite; `ι` is finite; `ι` is not empty
* `h`: `GoalFree.SureForm X b ρ`
* `X`, `b`, `ρ`: the metric and its two numbers (implicit), with `h`: their form
* `ι`: the outcomes, finitely many and at least one
* `a`: the volumes, positive
* `δ`: the delays, not negative

The result is the equation. -/
theorem SureForm.two_rpow_pick (h : SureForm X b ρ) (ι : Type) [Finite ι] :
    ∀ [Fintype ι] [Nonempty ι] (a δ : ι → ℝ), (∀ i, 0 < a i) → (∀ i, 0 ≤ δ i) →
      (2 : ℝ) ^ X (pick ι a δ) = ∑ i, sureCount b ρ (a i) (δ i) := fun a δ ha hδ =>
  h.several ι a δ ha hδ

/-- **the free choice among `n` sure outcomes of volume 1 at once gives `log₂ n` bits.**

* `[Fintype B]`, `[Nonempty B]`: `B` is finite; `B` is not empty
* `h`: `GoalFree.SureForm X b ρ`
* `X`, `b`, `ρ`: the metric and its two numbers (implicit), with `h`: their form
* `B`: the outcomes, finitely many and at least one

The result is the equation. -/
theorem SureForm.freeChoice_eq (h : SureForm X b ρ) (B : Type) [Fintype B] [Nonempty B] :
    X (freeChoice B) = Real.logb 2 (Fintype.card B) := by
  have e : (2 : ℝ) ^ X (freeChoice B) = _ :=
    h.two_rpow_pick B (fun _ => 1) (fun _ => 0) (fun _ => one_pos) fun _ => le_rfl
  simp only [sureCount, Real.one_rpow, mul_zero, neg_zero, Real.rpow_zero, mul_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e
  rw [← e, Real.logb_rpow two_pos (by norm_num)]

/-- the same under every metric on the list.

* `[Fintype B]`, `[Nonempty B]`: `B` is finite; `B` is not empty
* `hX`: `GoalFree.RegAxioms X`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `B`: the outcomes, finitely many and at least one

The result is the equation. -/
theorem RegAxioms.freeChoice_eq (hX : RegAxioms X) (B : Type) [Fintype B] [Nonempty B] :
    X (freeChoice B) = Real.logb 2 (Fintype.card B) :=
  let ⟨_, _, h⟩ := exists_regForm hX
  h.sureForm.freeChoice_eq B

/-- the free choice between two sure outcomes of volume 1/2 has `1 + b` bits.

* `h`: `GoalFree.SureForm X b ρ`
* `X`, `b`, `ρ`: the metric and its two numbers (implicit), with `h`: their form

The result is the equation. -/
theorem SureForm.twoHalves_eq (h : SureForm X b ρ) : X twoHalves = 1 + b := by
  have e : (2 : ℝ) ^ X twoHalves = _ := h.two_rpow_pick Bool (fun _ => 1 / 2) (fun _ => 0)
    (fun _ => half_pos one_pos) fun _ => le_rfl
  have e2 : ∑ _ : Bool, sureCount b ρ (1 / 2) 0 = 2 ^ (1 + b) := by
    rw [Fintype.sum_bool, sureCount, mul_zero, neg_zero, Real.rpow_zero, mul_one, one_div,
      Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le, inv_inv, Real.rpow_add two_pos,
      Real.rpow_one]
    ring
  have l := congrArg (Real.logb 2) (e.trans e2)
  rwa [Real.logb_rpow two_pos (by norm_num), Real.logb_rpow two_pos (by norm_num)] at l

/-! ### Bounds for all menus on given outcomes -/

/-- **a situation with other plans**: the outcomes, their volumes and delays stay.

* `S`: the situation
* `M`: the new menu

The result is a situation. -/
abbrev Situation.withMenu (S : Situation) (M : Menu S.Out) : Situation :=
  ⟨S.Out, M, S.vol, S.delay⟩

/-- it is a situation with its laws.

* `hS`, `hM`: `S.Ok`; `M.Ok`
* `S`: the situation (implicit), with `hS`: its laws
* `M`: the new menu (implicit), with `hM`: probability laws

The result is the property. -/
theorem Situation.Ok.withMenu {S : Situation} (hS : S.Ok) {M : Menu S.Out} (hM : M.Ok) :
    (S.withMenu M).Ok := ⟨hM, hS.vol, hS.delay⟩

/-- **no menu on given outcomes has more options than the free choice among these outcomes**: each
law is a mixture of sure outcomes.

* `h`, `hS`: `GoalFree.SureForm X b ρ`; `S.Ok`
* `X`, `b`, `ρ`: the metric and its two numbers (implicit), with `h`: their form
* `S`: the situation (implicit), with `hS`: its laws

The result is the inequality; the right side does not depend on the menu. -/
theorem SureForm.le_logb (h : SureForm X b ρ) {S : Situation} (hS : S.Ok) :
    X S ≤ Real.logb 2 (∑ y, sureCount b ρ (S.vol y) (S.delay y)) := by
  have := nonempty_out hS.menu
  rw [← h.two_rpow_pick S.Out S.vol S.delay hS.vol hS.delay, Real.logb_rpow two_pos (by norm_num)]
  exact h.shared.morePlans S.Out S.vol S.delay S.menu (pickOne S.Out) hS.vol hS.delay hS.menu
    (pickOne_ok _).1 fun i => ⟨S.menu.law i, (hS.menu i).1, (hS.menu i).2, fun y =>
      (mix_pickOne (S.menu.law i) y).symm⟩

/-- **a lower bound of power for all menus on given outcomes**: merge all outcomes into one.

* `h`, `hS`, `hD`: `GoalFree.SureForm X b ρ`; `S.Ok`; `∀ (y : S.Out), S.delay y ≤ D`
* `X`, `b`, `ρ`: the metric and its two numbers (implicit), with `h`: their form
* `S`: the situation (implicit), with `hS`: its laws
* `D`: a time (implicit), with `hD`: no outcome comes later

The result is the inequality; the left side does not depend on the menu. -/
theorem SureForm.le_of_delay (h : SureForm X b ρ) {S : Situation} (hS : S.Ok) {D : ℝ}
    (hD : ∀ y, S.delay y ≤ D) : -(b * Real.logb 2 (∑ y, S.vol y)) - ρ * D ≤ X S := by
  obtain ⟨i⟩ := S.menu.ne
  have := nonempty_out hS.menu
  obtain ⟨y⟩ := nonempty_out hS.menu
  have v0 : 0 < ∑ y, S.vol y := Finset.sum_pos (fun y _ => hS.vol y) Finset.univ_nonempty
  have d0 : 0 ≤ D := (hS.delay y).trans (hD y)
  rw [← h.sure v0 d0]
  refine le_of_merge h.shared hS (ok_sure v0 d0) (fun _ => ())
    (fun z => (sum_mergeBy_unit S.vol z).symm) hD fun _ => ⟨i, fun z => ?_⟩
  exact ((sum_mergeBy_unit (S.menu.law i) z).trans (hS.menu i).2).symm

/-! ### The same for a metric on the list -/

/-- `2^X` of a sure outcome (`SureForm.two_rpow_sure`).

* `h`, `ha`, `hδ`: `GoalFree.RegForm X b ρ`; `0 < a`; `0 ≤ δ`
* `X`, `b`, `ρ`: the metric and its two numbers (implicit), with `h`: it is on the list
* `a`: the volume (implicit), with `ha`: positive
* `δ`: the delay (implicit), with `hδ`: not negative

The result is the equation. -/
theorem RegForm.two_rpow_sure (h : RegForm X b ρ) {a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) :
    (2 : ℝ) ^ X (GoalFree.sure a δ) = sureCount b ρ a δ := h.sureForm.two_rpow_sure ha hδ

/-- the options of a free choice among sure outcomes (`SureForm.two_rpow_pick`).

* `[Finite ι]`, `[Fintype ι]`, `[Nonempty ι]`: `ι` is finite; `ι` is finite; `ι` is not empty
* `h`, `ha`, `hδ`: `GoalFree.RegForm X b ρ`; `∀ (i : ι), 0 < a i`; `∀ (i : ι), 0 ≤ δ i`
* `X`, `b`, `ρ`: the metric and its two numbers (implicit), with `h`: it is on the list
* `ι`: the outcomes, finitely many and at least one
* `a`: the volumes, with `ha`: positive
* `δ`: the delays, with `hδ`: not negative

The result is the equation. -/
theorem RegForm.two_rpow_pick (h : RegForm X b ρ) (ι : Type) [Finite ι] [Fintype ι] [Nonempty ι]
    (a δ : ι → ℝ) (ha : ∀ i, 0 < a i) (hδ : ∀ i, 0 ≤ δ i) :
    (2 : ℝ) ^ X (pick ι a δ) = ∑ i, sureCount b ρ (a i) (δ i) :=
  h.sureForm.two_rpow_pick ι a δ ha hδ

/-- the free choice between two sure outcomes of volume 1/2 (`SureForm.twoHalves_eq`).

* `h`: `GoalFree.RegForm X b ρ`
* `X`, `b`, `ρ`: the metric and its two numbers (implicit), with `h`: it is on the list

The result is the equation. -/
theorem RegForm.twoHalves_eq (h : RegForm X b ρ) : X twoHalves = 1 + b := h.sureForm.twoHalves_eq

/-- the upper bound for all menus on given outcomes (`SureForm.le_logb`).

* `h`, `hS`: `GoalFree.RegForm X b ρ`; `S.Ok`
* `X`, `b`, `ρ`: the metric and its two numbers (implicit), with `h`: it is on the list
* `S`: the situation (implicit), with `hS`: its laws

The result is the inequality. -/
theorem RegForm.le_logb (h : RegForm X b ρ) {S : Situation} (hS : S.Ok) :
    X S ≤ Real.logb 2 (∑ y, sureCount b ρ (S.vol y) (S.delay y)) := h.sureForm.le_logb hS

/-- the lower bound for all menus on given outcomes (`SureForm.le_of_delay`).

* `h`, `hS`, `hD`: `GoalFree.RegForm X b ρ`; `S.Ok`; `∀ (y : S.Out), S.delay y ≤ D`
* `X`, `b`, `ρ`: the metric and its two numbers (implicit), with `h`: it is on the list
* `S`: the situation (implicit), with `hS`: its laws
* `D`: a time (implicit), with `hD`: no outcome comes later

The result is the inequality. -/
theorem RegForm.le_of_delay (h : RegForm X b ρ) {S : Situation} (hS : S.Ok) {D : ℝ}
    (hD : ∀ y, S.delay y ≤ D) : -(b * Real.logb 2 (∑ y, S.vol y)) - ρ * D ≤ X S :=
  h.sureForm.le_of_delay hS hD

end GoalFree

end SafeAgents

import Trial.GoalFree.VersionsBetterOne

/-!
# The better of two situations: sure outcomes

A metric takes a seen lot as the mean, in bits, and the better one of two separate situations. This
file says what it does with single outcomes.

* `SureValues`: one sure outcome of volume `a` and delay `δ` is worth `-(b log₂ a) - ρ δ`, with two
  numbers `b, ρ ≥ 0`; `exists_sureValues` finds them.
* `le_of_outcomes`: a situation is worth at most its best outcome, taken as a sure one.
* `SureValues.rescale`: a factor on all volumes changes power by a fixed number.
-/

namespace SafeAgents.GoalFree

open Pool

variable {X : Situation → ℝ} {b ρ : ℝ}

/-! ### Sure outcomes -/

/-- **the axioms on lots, and the worth of sure outcomes.**

* `X`: the metric
* `b`, `ρ`: what a volume and a delay cost

The result is a proposition, the conjunction of the fields. -/
structure SureValues (X : Situation → ℝ) (b ρ : ℝ) : Prop where
  /-- the axioms that all lists share -/
  shared : AxiomsShared X
  /-- after a lot that is seen power is the mean, in bits -/
  bits : AxiomSeenLotBits X
  /-- a greater volume does not raise power -/
  vol : 0 ≤ b
  /-- a delay does not raise power -/
  rate : 0 ≤ ρ
  /-- the worth of one sure outcome -/
  sure : ∀ {a δ : ℝ}, 0 < a → 0 ≤ δ → X (GoalFree.sure a δ) = -(b * Real.logb 2 a) - ρ * δ

/-- the list contains the axioms that all lists share.

* `X`: the metric (implicit)
* `hX`: it meets the list with the better of two situations

The result is `AxiomsShared`. -/
theorem BetterOneAxioms.shared (hX : BetterOneAxioms X) : AxiomsShared X :=
  ⟨hX.unsteered, hX.morePlans, hX.oneAfterOther, id, strictMono_id, hX.seenLotBits⟩

/-- **the two numbers exist.**

* `X`: the metric (implicit)
* `h`, `hb`: the shared axioms; a seen lot is the mean in bits

The result is that `SureValues` holds with some `b` and `ρ`. -/
theorem exists_sureValues (h : AxiomsShared X) (hb : AxiomSeenLotBits X) :
    ∃ b ρ : ℝ, SureValues X b ρ := by
  have s0 : X (sure 1 0) = 0 := sureWorld_of h
  have h2 : X (sure 2 0) ≤ 0 := by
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
    rw [s0, hb Bool _ _ g0 g1 fun c => ok_sure (a0 c) le_rfl, Fintype.sum_bool] at le
    have le' : (0 : ℝ) ≤ 1 / 3 * X (sure 2 0) + 2 / 3 * X (sure (1 / 2) 0) := le
    have e := sure_andThen h two_pos (one_half_pos (α := ℝ)) le_rfl (le_refl (0 : ℝ))
    rw [mul_one_div_cancel two_ne_zero, add_zero, s0] at e
    linarith
  obtain ⟨ρ, r0, hρ⟩ := sure_delay h
  refine ⟨-X (sure 2 0), ρ, h, hb, neg_nonneg.2 h2, r0, fun {a δ} ha hδ => ?_⟩
  have e := sure_andThen h ha one_pos (le_refl 0) hδ
  rw [mul_one, zero_add, sure_volume h h2 ha, hρ δ hδ] at e
  rw [e]
  ring

/-- a seen lot between two situations is worth the mean.

* `X`, `b`, `ρ`: the metric and its numbers (implicit)
* `h`: `SureValues` holds for them
* `S`, `T`: the situations (implicit)
* `hS`, `hT`: their laws hold
* `c`: the chance of the first one (implicit)
* `c0`, `c1`: it lies strictly between 0 and 1

The result is the equation. -/
theorem SureValues.either_eq (h : SureValues X b ρ) {S T : Situation} (hS : S.Ok) (hT : T.Ok)
    {c : ℝ} (c0 : 0 < c) (c1 : c < 1) : X (S.either c T) = c * X S + (1 - c) * X T := by
  obtain ⟨g0, g1, e⟩ := either_lot h.shared hS hT c0 c1
  rw [e, h.bits Bool _ _ g0 g1 (ok_cond hS hT), Fintype.sum_bool]
  rfl

/-- **a free choice among sure outcomes is worth at most the best of them.**

* `X`: the metric (implicit)
* `h`, `hb`: the shared axioms; the better of two situations counts
* `m`: a number (implicit)
* `ι`, `[Finite ι]`: the names of the outcomes, finitely many
* `[Fintype ι]`, `[Nonempty ι]`: their list, for the sums, and that there is at least one
* `a`, `δ`: the volume and the delay of each outcome

The result says: if each sure outcome is worth at most `m`, then the choice among them, too. -/
theorem pick_le (h : AxiomsShared X) (hb : AxiomBetterOne X) {m : ℝ} (ι : Type) [Finite ι] :
    ∀ [Fintype ι] [Nonempty ι] (a δ : ι → ℝ), (∀ i, 0 < a i) → (∀ i, 0 ≤ δ i) →
      (∀ i, X (sure (a i) (δ i)) ≤ m) → X (pick ι a δ) ≤ m := by
  refine Finite.induction_empty_option (P := fun ι => ∀ [Fintype ι] [Nonempty ι] (a δ : ι → ℝ),
    (∀ i, 0 < a i) → (∀ i, 0 ≤ δ i) → (∀ i, X (sure (a i) (δ i)) ≤ m) →
      X (pick ι a δ) ≤ m) ?_ ?_ ?_ ι
  · intro α β e ih _ _ a δ ha hδ hm
    let _ := Fintype.ofEquiv β e.symm
    have : Nonempty α := e.nonempty
    rw [pick_equiv h e ha hδ]
    exact ih _ _ (fun i => ha (e i)) (fun i => hδ (e i)) fun i => hm (e i)
  · intro _ hn
    exact (not_nonempty_pempty hn).elim
  · intro α _ ih _ _ a δ ha hδ hm
    rcases isEmpty_or_nonempty α with hα | hα
    · have e : Unit ≃ Option α := ⟨fun _ => none, fun _ => (), fun _ => rfl, fun x => by
        rcases x with _ | x
        exacts [rfl, hα.elim x]⟩
      refine le_trans (le_of_eq ?_) (hm (e ()))
      rw [pick_equiv h e ha hδ]
      exact eq_of_relabel h (ok_sure (ha _) (hδ _))
        (ok_pick (fun i => ha (e i)) fun i => hδ (e i)) (Equiv.refl Unit) (fun _ => rfl)
        (fun _ => rfl) (fun _ => ⟨(), fun _ => pickOne_law_self ()⟩)
        fun _ => ⟨(), fun _ => (pickOne_law_self ()).symm⟩
    · have hp : (pick α (fun i => a (some i)) fun i => δ (some i)).Ok :=
        ok_pick (fun i => ha _) fun i => hδ _
      have hs : (GoalFree.sure (a none) (δ none)).Ok := ok_sure (ha _) (hδ _)
      have hn : ∀ y : α, some y ≠ (none : Option α) := fun _ => Option.some_ne_none _
      have s : X (pick (Option α) a δ)
          = X ((pick α (fun i => a (some i)) fun i => δ (some i)).choice
            (GoalFree.sure (a none) (δ none))) := by
        refine eq_of_relabel h (hp.choice hs) (ok_pick ha hδ)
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
      rw [s, hb _ _ hp hs]
      exact max_le (ih _ _ (fun i => ha _) (fun i => hδ _) fun i => hm _) (hm none)

/-- **a situation is worth at most its best outcome, taken as a sure one.**

* `X`: the metric (implicit)
* `h`, `hb`: the shared axioms; the better of two situations counts
* `S`: the situation (implicit)
* `hS`: its laws hold
* `m`: a number (implicit)
* `hm`: each outcome, taken as a sure one, is worth at most `m`

The result is the inequality. -/
theorem le_of_outcomes (h : AxiomsShared X) (hb : AxiomBetterOne X) {S : Situation} (hS : S.Ok)
    {m : ℝ} (hm : ∀ y, X (sure (S.vol y) (S.delay y)) ≤ m) : X S ≤ m := by
  have := nonempty_out hS.menu
  refine le_trans ?_ (pick_le h hb S.Out S.vol S.delay hS.vol hS.delay hm)
  exact h.morePlans S.Out S.vol S.delay S.menu (pickOne S.Out) hS.vol hS.delay hS.menu
    (pickOne_ok _).1 fun i => ⟨S.menu.law i, (hS.menu i).1, (hS.menu i).2, fun y =>
      (mix_pickOne (S.menu.law i) y).symm⟩

/-- **a factor on all volumes** changes power by a fixed number.

* `X`, `b`, `ρ`: the metric and its numbers (implicit)
* `h`: `SureValues` holds for them
* `S`: the situation (implicit)
* `hS`: its laws hold
* `c`: the factor (implicit)
* `hc`: it is positive

The result is the equation. -/
theorem SureValues.rescale (h : SureValues X b ρ) {S : Situation} (hS : S.Ok) {c : ℝ}
    (hc : 0 < c) :
    X ⟨S.Out, S.menu, fun y => c * S.vol y, S.delay⟩ = X S - b * Real.logb 2 c := by
  have ok := ok_sure hc (le_refl 0)
  have e : X ⟨S.Out, S.menu, fun y => c * S.vol y, S.delay⟩ = X (S.andThen (GoalFree.sure c 0)) :=
    eq_of_relabel h.shared (hS.andThen ok) ⟨hS.menu, fun y => mul_pos hc (hS.vol y), hS.delay⟩
      (Equiv.prodPUnit S.Out) (fun y => mul_comm _ _) (fun _ => (add_zero _).symm)
      (fun i => ⟨(i, fun _ => ()), fun _ => (mul_one _).symm⟩) fun j => ⟨j.1, fun _ => mul_one _⟩
  rw [e, h.shared.oneAfterOther _ _ hS ok, h.sure hc le_rfl]
  ring

end SafeAgents.GoalFree

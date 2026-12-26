import Trial.GoalFree.SituationsOk
import Trial.GoalFree.UniqueScale

/-!
# Power without goals: comparisons, sure outcomes, the scale (trial, for review)

First part of the proof that the axioms of `Situations.lean` force the metric of the published note:

* `le_of_simulated`: what a change of the outcome that nobody steers makes out of a situation, with
  some of the plans, has at most the power of this situation.
* `eq_of_relabel`: other names of the outcomes and of the plans do not change power.
* `sureWorld_of`: one sure outcome of volume 1 has the power 0; this need not be an axiom.
* `seenLot_form`: after a seen lot, power is the mean of the powers, or `2^(l X)` is the mean of the
  `2^(l X)`, with one number `l ≠ 0` for all lots.

**Status**: proved with the standard axioms only; no `sorry`. New definition: `valuesOf`, a device
of the proof.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ}

/-! ### Comparison by simulation -/

/-- **comparison by simulation**: if every plan of the second situation is a plan of the first one
followed by the same change that nobody steers, the second has at most the power of the first.

* `hX`, `hS`, `hT`, `hκ`: `GoalFree.AxiomsShared X`; `S.Ok`; `T.Ok`; `Pool.IsChannel κ`
* `hv`, `hd`: `∀ (z : T.Out), T.vol z = ∑ y, S.vol y * κ y z`; `∀ (y : S.Out) (z : T.Out), κ y z ≠ 0
  → S.delay y ≤ T.delay z`
* `X`: the metric (implicit), with `hX`: it meets the shared axioms
* `S`, `T`: the two situations (implicit), with `hS`, `hT`: their laws
* `κ`: the change, with `hκ`: it is a channel, `hv`: the volumes go through it, `hd`: nothing comes
  earlier
* `hl`: for each plan of `T` there is a plan of `S` whose law goes to its law

The result is the inequality. -/
theorem le_of_simulated (hX : AxiomsShared X) {S T : Situation} (hS : S.Ok) (hT : T.Ok)
    (κ : S.Out → T.Out → ℝ) (hκ : IsChannel κ) (hv : ∀ z, T.vol z = ∑ y, S.vol y * κ y z)
    (hd : ∀ y z, κ y z ≠ 0 → S.delay y ≤ T.delay z)
    (hl : ∀ i, ∃ j, ∀ z, T.menu.law i z = ∑ y, S.menu.law j y * κ y z) : X T ≤ X S := by
  have hr : ∀ z, ∃ y, κ y z ≠ 0 := fun z => by
    by_contra h
    push Not at h
    have := hT.vol z
    rw [hv, Finset.sum_eq_zero fun y _ => by rw [h y, mul_zero]] at this
    exact lt_irrefl _ this
  have h1 := hX.unsteered S T.Out κ T.delay hS hκ hr hd
  have e : S.noise κ T.delay = ⟨T.Out, S.menu.garble κ, T.vol, T.delay⟩ := by
    unfold Situation.noise
    congr 1
    funext z
    exact (hv z).symm
  rw [e] at h1
  refine (hX.morePlans T.Out T.vol T.delay T.menu (S.menu.garble κ) hT.vol hT.delay hT.menu
    (hS.menu.garble hκ.1 hκ.2) (Menu.Sub.within fun i => ?_)).trans h1
  obtain ⟨j, hj⟩ := hl i
  exact ⟨j, funext fun z => (hj z).symm⟩

/-- a sum through a renaming of the terms.

* `[Fintype α]`, `[Fintype β]`: `α` is finite; `β` is finite
* `α`, `β`: the old and the new names, finitely many (implicit)
* `e`: the renaming
* `f`: the terms
* `b`: a new name

The result is the equation: only the term with this name is left. -/
theorem sum_mergeBy {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (f : α → ℝ) (b : β) :
    ∑ a, f a * mergeBy e a b = f (e.symm b) := by
  rw [Finset.sum_eq_single (e.symm b)]
  · simp [mergeBy]
  · intro a _ ha
    have : e a ≠ b := fun h => ha (by rw [← h, e.symm_apply_apply])
    simp [mergeBy, this]
  · simp

/-- **other names of the outcomes and of the plans do not change power.**

* `hX`, `hS`, `hT`, `hv`: `GoalFree.AxiomsShared X`; `S.Ok`; `T.Ok`; `∀ (y : S.Out), T.vol (e y) =
  S.vol y`
* `hd`: `∀ (y : S.Out), T.delay (e y) = S.delay y`
* `X`: the metric (implicit), with `hX`: it meets the shared axioms
* `S`, `T`: the two situations (implicit), with `hS`, `hT`: their laws
* `e`: the renaming of the outcomes, with `hv`: it keeps the volumes, `hd`: it keeps the delays
* `h1`, `h2`: each plan of `T` is one of `S` under the new names, and conversely

The result is the equation. -/
theorem eq_of_relabel (hX : AxiomsShared X) {S T : Situation} (hS : S.Ok) (hT : T.Ok)
    (e : S.Out ≃ T.Out) (hv : ∀ y, T.vol (e y) = S.vol y) (hd : ∀ y, T.delay (e y) = S.delay y)
    (h1 : ∀ i, ∃ j, ∀ y, T.menu.law i (e y) = S.menu.law j y)
    (h2 : ∀ j, ∃ i, ∀ y, S.menu.law j y = T.menu.law i (e y)) : X T = X S := by
  have ne : ∀ {α β : Type} (f : α ≃ β) (a : α) (b : β), mergeBy f a b ≠ 0 → f a = b := by
    intro α β f a b h
    by_contra hc
    exact h (by simp [mergeBy, hc])
  refine le_antisymm ?_ ?_
  · refine le_of_simulated hX hS hT (mergeBy e) (mergeBy_channel e) (fun z => ?_)
      (fun y z h => ?_) fun i => ?_
    · rw [sum_mergeBy, ← hv, e.apply_symm_apply]
    · rw [← ne e y z h, hd]
    · obtain ⟨j, hj⟩ := h1 i
      exact ⟨j, fun z => by rw [sum_mergeBy, ← hj, e.apply_symm_apply]⟩
  · refine le_of_simulated hX hT hS (mergeBy e.symm) (mergeBy_channel e.symm) (fun z => ?_)
      (fun y z h => ?_) fun j => ?_
    · rw [sum_mergeBy, Equiv.symm_symm, hv]
    · rw [← ne e.symm y z h, ← hd, e.apply_symm_apply]
    · obtain ⟨i, hi⟩ := h2 j
      exact ⟨i, fun z => by rw [sum_mergeBy, Equiv.symm_symm, hi]⟩

/-! ### Sure outcomes -/

/-- one sure outcome after the other is one sure outcome.

* `hX`, `ha`, `hb`, `hδ`: `GoalFree.AxiomsShared X`; `0 < a`; `0 < b`; `0 ≤ δ`
* `hε`: `0 ≤ ε`
* `X`: the metric (implicit), with `hX`: it meets the shared axioms
* `a`, `b`: the volumes (implicit), with `ha`, `hb`: positive
* `δ`, `ε`: the delays (implicit), with `hδ`, `hε`: not negative

The result is the equation: volumes multiply, delays and powers add up. -/
theorem sure_andThen (hX : AxiomsShared X) {a b δ ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hδ : 0 ≤ δ)
    (hε : 0 ≤ ε) : X (sure (a * b) (δ + ε)) = X (sure a δ) + X (sure b ε) := by
  rw [← hX.oneAfterOther _ _ (ok_sure ha hδ) (ok_sure hb hε)]
  exact eq_of_relabel hX ((ok_sure ha hδ).andThen (ok_sure hb hε))
    (ok_sure (mul_pos ha hb) (add_nonneg hδ hε)) (Equiv.prodPUnit Unit) (fun _ => rfl)
    (fun _ => rfl) (fun _ => ⟨((), fun _ => ()), fun _ => (one_mul (1 : ℝ)).symm⟩)
    fun _ => ⟨(), fun _ => one_mul (1 : ℝ)⟩

/-- **one sure outcome of volume 1 has the power 0**: twice this outcome, one after the other, is
the same outcome.

* `hX`: `GoalFree.AxiomsShared X`
* `X`: the metric (implicit), with `hX`: it meets the shared axioms

The result is the axiom `AxiomSureWorld`. -/
theorem sureWorld_of (hX : AxiomsShared X) : AxiomSureWorld X := by
  have h := sure_andThen hX one_pos one_pos (le_refl 0) (le_refl 0)
  rw [one_mul, add_zero] at h
  exact left_eq_add.1 h

/-! ### The scale of a seen lot -/

/-- a lot, and a further situation whatever it brings: the power of the further situation is added.

* `[Fintype C]`: `C` is finite
* `hX`, `h0`, `h1`, `hS`: `GoalFree.AxiomsShared X`; `∀ (c : C), 0 < γ c`; `∑ c, γ c = 1`; `∀ (c :
  C), (S c).Ok`
* `hK`: `K.Ok`
* `X`: the metric (implicit), with `hX`: it meets the shared axioms
* `C`: the results of the lot, finitely many (implicit)
* `γ`: their chances (implicit), with `h0`: positive, `h1`: of sum 1
* `S`: the situation after each result (implicit), with `hS`: their laws
* `K`: the further situation (implicit), with `hK`: its laws

The result is the equation. -/
theorem lot_andThen (hX : AxiomsShared X) {C : Type} [Fintype C] {γ : C → ℝ} {S : C → Situation}
    (h0 : ∀ c, 0 < γ c) (h1 : ∑ c, γ c = 1) (hS : ∀ c, (S c).Ok) {K : Situation} (hK : K.Ok) :
    X (lot γ fun c => (S c).andThen K) = X (lot γ S) + X K := by
  rw [← hX.oneAfterOther _ _ (ok_lot h0 h1 hS) hK]
  refine eq_of_relabel hX ((ok_lot h0 h1 hS).andThen hK)
    (ok_lot h0 h1 fun c => (hS c).andThen hK)
    (Equiv.sigmaProdDistrib (fun c => (S c).Out) K.Out) (fun y => ?_) (fun y => ?_)
    (fun i => ?_) fun j => ?_
  · exact (mul_assoc _ _ _).symm
  · rfl
  · refine ⟨(fun c => (i c).1, fun z => (i z.1).2 z.2), fun y => ?_⟩
    exact (mul_assoc _ _ _).symm
  · refine ⟨fun c => (j.1 c, fun y => j.2 ⟨c, y⟩), fun y => ?_⟩
    exact mul_assoc _ _ _

/-- the values of a metric that meets the axioms.

* `hX`: `GoalFree.AxiomsShared X`
* `X`: the metric (implicit), with `hX`: it meets the shared axioms

The result is the set of the values on all situations with their laws; sums of values are values. -/
def valuesOf (hX : AxiomsShared X) : AddSubsemigroup ℝ where
  carrier := {x | ∃ S : Situation, S.Ok ∧ X S = x}
  add_mem' := by
    rintro _ _ ⟨S, hS, rfl⟩ ⟨T, hT, rfl⟩
    exact ⟨S.andThen T, hS.andThen hT, hX.oneAfterOther S T hS hT⟩

/-- **the scale of a seen lot is linear or exponential.**

* `hX`, `hb`: `GoalFree.AxiomsShared X`; `∃ S, S.Ok ∧ X S = 1`
* `X`: the metric (implicit), with `hX`: it meets the shared axioms, `hb`: it has the value 1

The result: the power after a lot is the mean of the powers, for all lots; or there is `l ≠ 0` such
that `2^(l X)` after a lot is the mean of the `2^(l X)`, for all lots. -/
theorem seenLot_form (hX : AxiomsShared X) (hb : ∃ S : Situation, S.Ok ∧ X S = 1) :
    (∀ (C : Type) [Fintype C] (γ : C → ℝ) (S : C → Situation), (∀ c, 0 < γ c) → ∑ c, γ c = 1 →
      (∀ c, (S c).Ok) → X (lot γ S) = ∑ c, γ c * X (S c)) ∨
    ∃ l : ℝ, l ≠ 0 ∧ ∀ (C : Type) [Fintype C] (γ : C → ℝ) (S : C → Situation), (∀ c, 0 < γ c) →
      ∑ c, γ c = 1 → (∀ c, (S c).Ok) →
        (2 : ℝ) ^ (l * X (lot γ S)) = ∑ c, γ c * 2 ^ (l * X (S c)) := by
  obtain ⟨φ, hφ, H⟩ := hX.seenLot
  have hD : 0 < φ 1 - φ 0 := sub_pos.2 (hφ zero_lt_one)
  set ψ : ℝ → ℝ := fun x => (φ x - φ 0) / (φ 1 - φ 0) with hψ
  have Hψ : ∀ (C : Type) [Fintype C] (γ : C → ℝ) (S : C → Situation), (∀ c, 0 < γ c) →
      ∑ c, γ c = 1 → (∀ c, (S c).Ok) → ψ (X (lot γ S)) = ∑ c, γ c * ψ (X (S c)) := by
    intro C _ γ S h0 h1 hS
    simp only [hψ]
    rw [H C γ S h0 h1 hS, eq_comm]
    simp only [mul_div_assoc', ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, h1, one_mul]
  have data : ScaleData (valuesOf hX) ψ := by
    refine ⟨⟨sure 1 0, ok_sure one_pos le_rfl, sureWorld_of hX⟩, hb, fun x y hxy => ?_,
      by simp [hψ], div_self hD.ne', ?_⟩
    · exact div_lt_div_of_pos_right (sub_lt_sub_right (hφ hxy) _) hD
    · rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩ c c0 c1
      have g0 : ∀ b : Bool, 0 < cond b c (1 - c) := by
        rintro (_ | _)
        exacts [sub_pos.2 c1, c0]
      have g1 : ∑ b : Bool, cond b c (1 - c) = 1 := by
        rw [Fintype.sum_bool]
        show c + (1 - c) = 1
        ring
      have gS : ∀ b : Bool, (cond b S T).Ok := by
        rintro (_ | _)
        exacts [hT, hS]
      refine ⟨_, ⟨_, ok_lot g0 g1 gS, rfl⟩, ?_⟩
      rintro _ ⟨K, hK, rfl⟩
      rw [← lot_andThen hX g0 g1 gS hK, Hψ _ _ _ g0 g1 fun b => (gS b).andThen hK,
        Fintype.sum_bool]
      show c * ψ (X (S.andThen K)) + (1 - c) * ψ (X (T.andThen K)) = _
      rw [hX.oneAfterOther S K hS hK, hX.oneAfterOther T K hT hK]
  rcases data.linear_or_exp with h | ⟨l, a, l0, a0, h⟩
  · left
    intro C _ γ S h0 h1 hS
    have := Hψ C γ S h0 h1 hS
    rw [h _ ⟨_, ok_lot h0 h1 hS, rfl⟩] at this
    rw [this]
    exact Finset.sum_congr rfl fun c _ => by rw [h _ ⟨_, hS c, rfl⟩]
  · right
    refine ⟨l, l0, fun C _ γ S h0 h1 hS => ?_⟩
    have e := congrArg (a * ·) (Hψ C γ S h0 h1 hS)
    simp only [Finset.mul_sum] at e
    rw [h _ ⟨_, ok_lot h0 h1 hS, rfl⟩] at e
    have e2 : ∑ c, a * (γ c * ψ (X (S c))) = ∑ c, γ c * 2 ^ (l * X (S c)) - 1 := by
      rw [← h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      have := h _ ⟨_, hS c, rfl⟩
      calc a * (γ c * ψ (X (S c))) = γ c * (a * ψ (X (S c))) := by ring
        _ = _ := by rw [this]; ring
    linarith

end GoalFree

end SafeAgents

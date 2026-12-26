import Trial.AxiomPool.OptionsGoals
import Trial.AxiomPool.OptionsWidths
import Trial.AxiomPool.ChannelsLoss

/-!
# To attain and to prevent, with volumes and times (trial, for review)

`OptionsWidths.lean` compares the power to attain outcomes and the power to prevent them for
outcomes of volume 1 that take no time (`AxiomPrevention`): with two outcomes both rank menus alike,
with more they do not. Here the outcomes have volumes and times. To prevent an outcome has the
volume of this outcome, and it counts at the time of what comes instead (`preventGoals`).

* **`prevention_two_iff`**: with two outcomes the note's metric ranks menus as the power to prevent
  does exactly if `ζ = 1` or both outcomes have the same volume, whatever their times. The reason:
  to prevent one is to attain the other, so that the volumes change places (`power_prevent`).
* `not_prevention_three`: with three or more outcomes it never does, whatever `ζ`, the volumes and
  the times. Who can choose between the two outcomes that come soonest can prevent every outcome as
  well as one who can choose among all.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definition for
review: `preventGoals`.
-/

namespace SafeAgents.Pool

open Classical in
/-- **the goals to prevent each outcome**, and to stay. To prevent `y` has the volume of `y`; any
other outcome attains it, discounted for the time of this other outcome.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, finitely many (implicit)
* `w`: their volumes
* `t`: their discount factors

The result is the family of goals. -/
noncomputable def preventGoals {Ω : Type} [Fintype Ω] (w t : Ω → ℝ) : Goals Ω where
  Goal := Option Ω
  vol := fun g => g.elim 1 w
  util := fun g ω => g.elim 1 fun y => if ω = y then 0 else t ω

/-- **with two outcomes, to prevent one is to attain the other**: the power to prevent is the note's
metric with the two volumes exchanged.

* `ζ`: the exponent
* `w`, `t`: the volumes and the discount factors of the two outcomes
* `M`: the menu

The result is the equation. -/
theorem power_prevent (ζ : ℝ) (w t : Bool → ℝ) (M : Menu Bool) :
    goalPower ζ (preventGoals w t) M = noteMenu ζ (fun y => w (!y)) t M := by
  have e : ∀ y : Bool, (preventGoals w t).util (some y) =
      (stepGoals (fun y => w (!y)) t).util (some !y) := fun y => by
    funext ω
    cases y <;> cases ω <;> simp [preventGoals, stepGoals]
  have h : goalCount ζ (preventGoals w t) M = goalCount ζ (stepGoals (fun y => w (!y)) t) M := by
    show ∑ g : Option Bool, _ = ∑ g : Option Bool, _
    rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_bool, Fintype.sum_bool, e, e]
    show _ + (_ + _) = _ + (_ + _)
    rw [add_comm (_ * _ ^ ζ) (_ * _ ^ ζ)]
    rfl
  rw [noteMenu, goalPower, goalPower, h]

/-- **with two outcomes, to attain and to prevent rank menus alike exactly if `ζ = 1` or the volumes
agree.**

* `hζ`, `hw`, `ht`: `0 < ζ`; `∀ (y : Bool), 0 < w y`; `∀ (y : Bool), 0 < t y ∧ t y ≤ 1`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `w`: the volumes (implicit), with `hw`: positive
* `t`: the discount factors (implicit), with `ht`: positive and at most 1

The result is the equivalence. -/
theorem prevention_two_iff {ζ : ℝ} (hζ : 0 < ζ) {w t : Bool → ℝ} (hw : ∀ y, 0 < w y)
    (ht : ∀ y, 0 < t y ∧ t y ≤ 1) :
    AxiomPrevention (noteMenu ζ w t) (goalPower ζ (preventGoals w t)) ↔
      ζ = 1 ∨ w true = w false := by
  rw [show goalPower ζ (preventGoals w t) = noteMenu ζ (fun y => w (!y)) t from
    funext (power_prevent ζ w t)]
  constructor
  · intro H
    by_cases h1 : ζ = 1
    · exact Or.inl h1
    · obtain ⟨c, hc, h⟩ := (note_reveals_iff hζ ht).2 h1 w (fun y => w (!y)) hw (fun y => hw _) H
      have e1 : w false = c * w true := h true
      have e2 : w true = c * w false := h false
      refine Or.inr ?_
      have e3 : c * c = 1 := by
        have : (c * c) * w true = 1 * w true := by rw [one_mul, mul_assoc, ← e1, ← e2]
        exact mul_right_cancel₀ (hw true).ne' this
      have e4 : c = 1 := by nlinarith
      rw [e1, e4, one_mul]
  · rintro (rfl | h) M L hM hL
    · have ht' : ∀ y, 0 ≤ t y ∧ t y ≤ 1 := fun y => ⟨(ht y).1.le, (ht y).2⟩
      have e : ∀ {v : Bool → ℝ}, (∀ y, 0 < v y) → (noteMenu 1 v t M ≤ noteMenu 1 v t L ↔
          goalCount 1 (stepGoals v t) M ≤ goalCount 1 (stepGoals v t) L) := fun hv =>
        options_le_iff one_pos (stepGoals_ok hv ht') (options_stays_step _ t) hM hL
      have h0 : ∀ y, 0 ≤ t y := fun y => (ht y).1.le
      rw [e hw, e fun y => hw _, count_exponent_one _ h0 hM, count_exponent_one _ h0 hL,
        count_exponent_one _ h0 hM, count_exponent_one _ h0 hL]
    · rw [show (fun y => w (!y)) = w from funext fun y => by cases y <;> simp [h]]

/-- **with three or more outcomes, to attain and to prevent never rank menus alike**, whatever the
exponent, the volumes and the times. Who can choose between the two outcomes that come soonest can
prevent every outcome as well as somebody who can choose among all; but there are more outcomes to
attain for the latter.

* `[Fintype Ω]`: `Ω` is finite
* `h`, `hζ`, `hw`, `ht`: `2 < Fintype.card Ω`; `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 < t y ∧
  t y ≤ 1`
* `Ω`: the outcomes (implicit), with `h`: at least three
* `ζ`: the exponent (implicit), with `hζ`: positive
* `w`: the volumes (implicit), with `hw`: positive
* `t`: the discount factors (implicit), with `ht`: positive and at most 1

The result is the negation. -/
theorem not_prevention_three {Ω : Type} [Fintype Ω] (h : 2 < Fintype.card Ω) {ζ : ℝ} (hζ : 0 < ζ)
    {w t : Ω → ℝ} (hw : ∀ y, 0 < w y) (ht : ∀ y, 0 < t y ∧ t y ≤ 1) :
    ¬ AxiomPrevention (noteMenu ζ w t) (goalPower ζ (preventGoals w t)) := by
  classical
  intro H
  have : Nonempty Ω := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ t Finset.univ_nonempty
  obtain ⟨b, hb, hb'⟩ := Finset.exists_max_image (Finset.univ.erase a) t (by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
    omega)
  obtain ⟨z, -, hz⟩ : ∃ z ∈ (Finset.univ : Finset Ω), z ∉ ({a, b} : Finset Ω) :=
    Finset.exists_mem_notMem_of_card_lt_card (Finset.card_le_two.trans_lt
      (by rw [Finset.card_univ]; exact h))
  have za : z ≠ a := fun e => hz (by simp [e])
  have zb : z ≠ b := fun e => hz (by simp [e])
  have ba : b ≠ a := Finset.ne_of_mem_erase hb
  -- the choice between the two outcomes that come soonest, and the choice among all
  let L : Menu Ω := (Menu.single (sureOf a)).add (sureOf b)
  have hL : L.Ok := ok_add (ok_sureOf a) (ok_sureOf b)
  have hK := (pickOne_ok Ω).1
  have v : ∀ (c : Ω) (u : Ω → ℝ), ∑ ω, sureOf c ω * u ω = u c := fun c u => by
    simp [sureOf, Finset.sum_ite_eq']
  have La : ∀ u : Ω → ℝ, u a ≤ L.best u := fun u =>
    (v a u).symm.le.trans (Menu.le_best L u (some ()))
  have Lb : ∀ u : Ω → ℝ, u b ≤ L.best u := fun u =>
    (v b u).symm.le.trans (Menu.le_best L u none)
  have Kc : ∀ (c : Ω) (u : Ω → ℝ), u c ≤ (pickOne Ω).best u := fun c u =>
    (v c u).symm.le.trans (Menu.le_best (pickOne Ω) u c)
  have t0 : ∀ y, 0 ≤ t y := fun y => (ht y).1.le
  have e : ∀ y, (pickOne Ω).best (fun ω => if ω = y then 0 else t ω) =
      L.best fun ω => if ω = y then 0 else t ω := fun y => by
    refine le_antisymm (Menu.best_le fun (c : Ω) => ?_) (Menu.best_le fun i => ?_)
    · refine (v c _).le.trans ?_
      by_cases hc : c = y
      · rw [ite_eq_left hc]
        exact Menu.best_nonneg hL fun ω => by split_ifs <;> simp [t0]
      · rw [ite_eq_right hc]
        by_cases hy : y = a
        · have hc' : c ∈ Finset.univ.erase a :=
            Finset.mem_erase.2 ⟨fun e => hc (e.trans hy.symm), Finset.mem_univ c⟩
          refine (hb' c hc').trans (le_trans (le_of_eq ?_) (Lb _))
          exact (ite_eq_right fun e => ba (e.trans hy)).symm
        · refine (ha c (Finset.mem_univ c)).trans (le_trans (le_of_eq ?_) (La _))
          exact (ite_eq_right fun e => hy e.symm).symm
    · match i with
      | some () => exact (v a _).le.trans (Kc a _)
      | none => exact (v b _).le.trans (Kc b _)
  have same : goalPower ζ (preventGoals w t) (pickOne Ω) = goalPower ζ (preventGoals w t) L := by
    refine congrArg (fun x => 1 / ζ * Real.logb 2 x) ?_
    show ∑ g : Option Ω, _ = ∑ g : Option Ω, _
    rw [Fintype.sum_option, Fintype.sum_option]
    refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun y _ => ?_)
    · show (1 : ℝ) ^ (1 - ζ) * (pickOne Ω).best (fun _ => 1) ^ ζ =
        1 ^ (1 - ζ) * L.best (fun _ => 1) ^ ζ
      rw [Menu.best_const hK, Menu.best_const hL]
    · show w y ^ (1 - ζ) * (pickOne Ω).best (fun ω => if ω = y then 0 else t ω) ^ ζ =
        w y ^ (1 - ζ) * L.best (fun ω => if ω = y then 0 else t ω) ^ ζ
      rw [e]
  have key := (H _ _ hK hL).2 same.le
  have ht' : ∀ y, 0 ≤ t y ∧ t y ≤ 1 := fun y => ⟨(ht y).1.le, (ht y).2⟩
  have k2 := (options_le_iff hζ (stepGoals_ok hw ht') (options_stays_step w t) hK hL).1 key
  rw [goalCount_step ζ w t0 hK, goalCount_step ζ w t0 hL, add_le_add_iff_left] at k2
  refine absurd k2 (not_le.2 (Finset.sum_lt_sum (fun y _ => ?_) ⟨z, Finset.mem_univ z, ?_⟩))
  · refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg (t0 y) (L.reach_nonneg hL y))
      (mul_le_mul_of_nonneg_left ?_ (t0 y)) hζ.le) (Real.rpow_nonneg (hw y).le _)
    rw [(pickOne_ok Ω).2 y]
    exact L.reach_le_one hL y
  · have r : L.reach z = 0 := by
      rw [reach_add, reach_single, sureOf_ne za, sureOf_ne zb, max_self]
    rw [r, mul_zero, Real.zero_rpow hζ.ne', mul_zero, (pickOne_ok Ω).2 z, mul_one]
    exact mul_pos (Real.rpow_pos_of_pos (hw z) _) (Real.rpow_pos_of_pos (ht z).1 _)

end SafeAgents.Pool

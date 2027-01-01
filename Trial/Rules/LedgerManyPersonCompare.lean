import Trial.Rules.LedgerManyPersonValue
import Trial.Rules.LedgerTwoPersonHalf

/-!
# Comparing the two-person and many-person finite-horizon values

This file proves a strict separation between the two-person game and the
three-person game at horizon two.  For three persons the value at the origin
with two choices remaining is at least `3 G / 4`, while the two-person value is
bounded above by `(G / 2) * sqrt 2`.  Consequently the least constant for three
persons is strictly larger than the two-person constant.
-/

namespace SafeAgents.Ledger.ManyPersonCompare

open Finset SafeAgents.Ledger SafeAgents.Ledger.ManyPersonValue
open SafeAgents.Ledger.TwoPersonOffers (shiftMean)

/-- An explicit first offer for three persons.  With probability `3/4` it gives
nothing to persons `0, 1` and `G` to person `2`; with probability `1/4` it gives
`G` to persons `0, 1` and nothing to person `2`. -/
noncomputable def firstOffer (G : ℝ) : Offer Bool (Fin 3) where
  lot a := if a then (1 / 4 : ℝ) else 3 / 4
  gain a j := if a then (if j = 2 then 0 else G) else (if j = 2 then G else 0)

theorem firstOffer_within {G : ℝ} (hG : 0 ≤ G) : (firstOffer G).Within G := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro a
    cases a <;> simp [firstOffer] <;> norm_num
  · simp [firstOffer]
    norm_num
  · intro a j
    cases a <;> by_cases hj : j = 2 <;> simp [firstOffer, hj, hG]
  · intro a j
    cases a <;> by_cases hj : j = 2 <;> simp [firstOffer, hj, hG]

/-- A state with shortfalls `G/4`, `G/4`, `-G/4`. -/
noncomputable def stateA (G : ℝ) : Fin 3 → ℝ :=
  fun j => if j = 2 then -G / 4 else G / 4

/-- A state with shortfalls `-3G/4`, `-3G/4`, `3G/4`. -/
noncomputable def stateB (G : ℝ) : Fin 3 → ℝ :=
  fun j => if j = 2 then 3 * G / 4 else -3 * G / 4

theorem firstOffer_move_false (G : ℝ) :
    move (fun _ : Fin 3 => (0 : ℝ)) (firstOffer G) false = stateA G := by
  funext j
  fin_cases j <;> simp [move, shiftMean, Offer.mean, firstOffer, stateA, Fintype.sum_bool] <;> ring

theorem firstOffer_move_true (G : ℝ) :
    move (fun _ : Fin 3 => (0 : ℝ)) (firstOffer G) true = stateB G := by
  funext j
  fin_cases j <;> simp [move, shiftMean, Offer.mean, firstOffer, stateB, Fintype.sum_bool] <;> ring

/-- A second offer that makes both actions leave a shortfall of at least
`3 G / 4` from `stateA`. -/
noncomputable def secondOffer (G : ℝ) : Offer Bool (Fin 3) where
  lot _ := 1 / 2
  gain a j :=
    if j = 2 then 0
    else if a = true ∧ j = 1 then G else if a = false ∧ j = 0 then G else 0

theorem secondOffer_within {G : ℝ} (hG : 0 ≤ G) : (secondOffer G).Within G := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro a
    simp [secondOffer]
  · simp [secondOffer]
  · intro a j
    cases a <;> fin_cases j <;> simp [secondOffer, hG]
  · intro a j
    cases a <;> fin_cases j <;> simp [secondOffer, hG]

theorem secondOffer_move_false (G : ℝ) :
    move (stateA G) (secondOffer G) false =
      (fun j : Fin 3 => if j = 1 then 3 * G / 4 else -G / 4) := by
  funext j
  fin_cases j <;> simp [move, shiftMean, Offer.mean, secondOffer, stateA, Fintype.sum_bool] <;> ring

theorem secondOffer_move_true (G : ℝ) :
    move (stateA G) (secondOffer G) true =
      (fun j : Fin 3 => if j = 0 then 3 * G / 4 else -G / 4) := by
  funext j
  fin_cases j <;> simp [move, shiftMean, Offer.mean, secondOffer, stateA, Fintype.sum_bool] <;> ring

/-- The terminal value of a three-person state with top coordinate `3 G / 4`. -/
theorem terminal_second_false {G : ℝ} (hG : 0 ≤ G) :
    terminal (fun j : Fin 3 => if j = 1 then 3 * G / 4 else -G / 4) =
      (3 / 4 : ℝ) * G := by
  apply le_antisymm
  · apply terminal_le
    intro j
    fin_cases j <;> simp <;> linarith
  · have h := le_terminal (D := (fun j : Fin 3 => if j = 1 then 3 * G / 4 else -G / 4))
      (1 : Fin 3)
    simp at h
    linarith [h]

theorem terminal_second_true {G : ℝ} (hG : 0 ≤ G) :
    terminal (fun j : Fin 3 => if j = 0 then 3 * G / 4 else -G / 4) =
      (3 / 4 : ℝ) * G := by
  apply le_antisymm
  · apply terminal_le
    intro j
    fin_cases j <;> simp <;> linarith
  · have h := le_terminal (D := (fun j : Fin 3 => if j = 0 then 3 * G / 4 else -G / 4))
      (0 : Fin 3)
    simp at h
    linarith [h]

theorem terminal_stateB {G : ℝ} (hG : 0 ≤ G) : terminal (stateB G) = (3 / 4 : ℝ) * G := by
  apply le_antisymm
  · apply terminal_le
    intro j
    fin_cases j <;> simp [stateB] <;> linarith
  · have h := le_terminal (D := stateB G) (2 : Fin 3)
    have h2 : stateB G 2 = (3 / 4 : ℝ) * G := by simp [stateB]; ring
    linarith

theorem value_zero_eq_terminal (G : ℝ) (D : Fin 3 → ℝ) :
    value G 0 D = terminal D := rfl

/-- The one-step value from `stateA` is at least `3 G / 4`. -/
theorem value_one_stateA {G : ℝ} (hG : 0 ≤ G) :
    (3 / 4 : ℝ) * G ≤ value G 1 (stateA G) := by
  have hbound := nextValues_bddAbove (P := Fin 3) hG 0 (stateA G)
  have hmem : (3 / 4 : ℝ) * G ∈ nextValues G (value G 0) (stateA G) := by
    refine ⟨secondOffer G, secondOffer_within hG, ?_⟩
    rw [secondOffer_move_false, secondOffer_move_true]
    rw [value_zero_eq_terminal, value_zero_eq_terminal,
      terminal_second_false hG, terminal_second_true hG, min_self]
  exact le_csSup hbound hmem

/-- The one-step value from `stateB` is at least `3 G / 4`. -/
theorem value_one_stateB {G : ℝ} (hG : 0 ≤ G) :
    (3 / 4 : ℝ) * G ≤ value G 1 (stateB G) := by
  have h := terminal_le_value (P := Fin 3) hG 1 (stateB G)
  rwa [terminal_stateB hG] at h

/-- **Three persons at horizon two beat the two-person square-root bound.**
For `G > 0`, the three-person value at the origin with two choices remaining
is at least `3 G / 4`. -/
theorem three_person_value_two_lower {G : ℝ} (hG : 0 < G) :
    (3 / 4 : ℝ) * G ≤ value (P := Fin 3) G 2 (fun _ => (0 : ℝ)) := by
  have hbound := nextValues_bddAbove (P := Fin 3) hG.le 1 (fun _ : Fin 3 => (0 : ℝ))
  have hmin : (3 / 4 : ℝ) * G ≤
      min (value G 1 (stateA G)) (value G 1 (stateB G)) :=
    le_min (value_one_stateA hG.le) (value_one_stateB hG.le)
  have hmem : min (value G 1 (stateA G)) (value G 1 (stateB G)) ∈
      nextValues G (value G 1) (fun _ : Fin 3 => (0 : ℝ)) := by
    refine ⟨firstOffer G, firstOffer_within hG.le, ?_⟩
    rw [firstOffer_move_false, firstOffer_move_true]
  exact hmin.trans (le_csSup hbound hmem)


theorem sqrt_two_div_two_lt_three_quarters :
    Real.sqrt 2 / 2 < (3 / 4 : ℝ) := by
  have h : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3 / 2)]
    norm_num
  linarith [show (2 : ℝ) > 0 by norm_num]

/-- The three-person two-step value is strictly above the two-person square-root
upper bound. -/
theorem three_person_value_two_gt_half_sqrt_two {G : ℝ} (hG : 0 < G) :
    (G / 2) * Real.sqrt 2 < value (P := Fin 3) G 2 (fun _ => (0 : ℝ)) := by
  have hcoef : Real.sqrt 2 / 2 < (3 / 4 : ℝ) := sqrt_two_div_two_lt_three_quarters
  calc
    (G / 2) * Real.sqrt 2 = G * (Real.sqrt 2 / 2) := by ring
    _ < G * (3 / 4) := mul_lt_mul_of_pos_left hcoef hG
    _ = (3 / 4 : ℝ) * G := by ring
    _ ≤ value (P := Fin 3) G 2 (fun _ => (0 : ℝ)) := three_person_value_two_lower hG

/-- At horizon two, the two-person value is strictly below the three-person
value. -/
theorem two_person_value_two_lt_three_person {G : ℝ} (hG : 0 < G) :
    TwoPersonValue.value G 2 (0, 0) < value (P := Fin 3) G 2 (fun _ => (0 : ℝ)) := by
  have h2 := TwoPersonValue.SqrtHalf.value_sqrt_half hG.le 2
  have h2' : TwoPersonValue.value G 2 (0, 0) ≤ (G / 2) * Real.sqrt 2 := by
    simpa using h2
  exact h2'.trans_lt (three_person_value_two_gt_half_sqrt_two hG)

theorem value_bool_two_person (G : ℝ) (n : ℕ) :
    value (P := Bool) G n (fun _ : Bool => (0 : ℝ)) =
      TwoPersonValue.value G n (0, 0) := by
  have hvec : TwoPersonValue.vec (0, 0) = (fun _ : Bool => (0 : ℝ)) := by
    funext j
    cases j <;> rfl
  rw [← hvec]
  exact value_eq_twoPerson G n (0, 0)

/-- A constant `c` bounds the two-person value at the origin in the normalized
form `value ≤ c G sqrt n`. -/
def IsTwoPersonConstant (c : ℝ) : Prop :=
  ∀ G : ℝ, 0 ≤ G → ∀ n : ℕ,
    TwoPersonValue.value G n (0, 0) ≤ c * G * Real.sqrt n

/-- A constant `c` bounds the three-person value at the origin in the same form. -/
def IsThreePersonConstant (c : ℝ) : Prop :=
  ∀ G : ℝ, 0 ≤ G → ∀ n : ℕ,
    value (P := Fin 3) G n (fun _ => (0 : ℝ)) ≤ c * G * Real.sqrt n

/-- `1 / 2` is a valid two-person constant (`value_sqrt_half`). -/
theorem half_isTwoPersonConstant : IsTwoPersonConstant (1 / 2) := by
  intro G hG n
  have h := TwoPersonValue.SqrtHalf.value_sqrt_half hG n
  calc
    TwoPersonValue.value G n (0, 0) ≤ (G / 2) * Real.sqrt n := h
    _ = (1 / 2 : ℝ) * G * Real.sqrt n := by ring

/-- Every valid three-person constant is at least `3 / (4 sqrt 2)`. -/
theorem threePersonConstant_lower {c : ℝ} (hc : IsThreePersonConstant c) :
    (3 / (4 * Real.sqrt 2) : ℝ) ≤ c := by
  have h := hc 1 zero_le_one 2
  have hval := three_person_value_two_lower (G := 1) one_pos
  norm_num at h hval
  have hval' : (3 / 4 : ℝ) ≤
      value (P := Fin 3) 1 2 (fun _ => (0 : ℝ)) := by linarith
  have hbound : (3 / 4 : ℝ) ≤ c * Real.sqrt 2 := hval'.trans h
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  calc
    (3 / (4 * Real.sqrt 2) : ℝ) = (3 / 4) / Real.sqrt 2 := by ring
    _ ≤ c := (div_le_iff₀ hs).2 hbound

theorem half_lt_threePersonConstant_lower :
    (1 / 2 : ℝ) < 3 / (4 * Real.sqrt 2) := by
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3 / 2)]
    norm_num
  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * Real.sqrt 2)]
  nlinarith

/-- **Strict separation of the least constants.**  Every constant that bounds
the three-person value is strictly larger than `1 / 2`; in particular the least
constant for three persons is strictly larger than the two-person upper
constant `1 / 2` (and hence strictly larger than the least constant for two
persons). -/
theorem threePersonConstant_gt_half {c : ℝ} (hc : IsThreePersonConstant c) :
    (1 / 2 : ℝ) < c :=
  half_lt_threePersonConstant_lower.trans_le (threePersonConstant_lower hc)

end SafeAgents.Ledger.ManyPersonCompare

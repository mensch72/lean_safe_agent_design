import Trial.Steer.VersionsHardest

/-!
# One robot: delay shifts steerability by an amount that may depend on the number of goals

One of the axioms for the steerability `S` of one robot (`SafeAgents/Steer/StrategicForm.lean`) says
that delay keeps the order: if all capabilities of two lists of the same length are discounted by
the same factor, the order of the two stays the same. This file asks more: the discount shifts `S`
by one and the same amount for all lists of the same length (`DelayShift`).

* **`delayForm_iff`: with this axiom in the place of the other one, only `S = κ ∑ log₂ x_i` is
  left**, with `κ > 0`, and `κ = 1` if a goal of capability 1/2 gives −1 (`delayForm_unit`). The
  forms `−ζ log₂(1 + ∑ (x_i^(−1/ζ) − 1))` drop out: as soon as there are two goals, their shift
  reads the list (`steer_no_delayShift`).
* The shift is then `κ n log₂ γ` for `n` goals: each goal adds its own delay (`delay_amount`). An
  amount that is the same for every number of goals contradicts the other axioms
  (`DelayAxioms.not_same`).
* That what two lists share does not matter is still needed: the version in which the hardest goal
  counts once more meets all axioms of the list but this one (`steerHardest_delayShift` and
  `steerHardest_verdicts`).

Definitions: `DelayShift`, `DelayAxioms`.
-/

namespace SafeAgents

namespace Steerability

open Set

variable {S : List ℝ → ℝ}

/-- **Delay shifts `S` by an amount that reads the discount and the number of goals only.**

* `S`: the steerability of a list of capabilities

The result is a proposition. -/
def DelayShift (S : List ℝ → ℝ) : Prop := ∀ (l l' : List ℝ) (γ : ℝ), 0 < γ → γ < 1 →
  l.length = l'.length → ValuesIn (Ioc 0 1) l → ValuesIn (Ioc 0 1) l' →
    S (l.map (γ * ·)) - S l = S (l'.map (γ * ·)) - S l'

/-- **The axioms for one robot with a shift for delay**: those of `PrevAxioms`, with `DelayShift` in
the place of "delay keeps the order".

* `S`: the steerability of a list of capabilities

The result is a proposition. -/
structure DelayAxioms (S : List ℝ → ℝ) : Prop where
  /-- the order of the goals does not matter -/
  sI1 : AxiomSP1a (Ioc 0 1) S
  /-- `S` rises with each capability and is continuous -/
  sI2 : AxiomSP2a (Ioc 0 1) S
  /-- what two lists share does not matter -/
  sI3 : AxiomSP3a (Ioc 0 1) S
  /-- a goal that is certain adds nothing

  * `l`: the list of capabilities, not empty -/
  sI4' : ∀ l : List ℝ, l ≠ [] → ValuesIn (Ioc 0 1) l → S (l ++ [1]) = S l
  /-- delay shifts `S` by an amount that reads the discount and the number of goals only -/
  shift : DelayShift S
  /-- a single goal: `S` adds up over independent parts

  * `x`, `y`: the capabilities of the two parts -/
  sI7' : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Ioc (0 : ℝ) 1, S [x * y] = S [x] + S [y]

/-- a shift that reads the length only keeps the order of lists of the same length; so the axioms of
`PrevAxioms` hold.

* `S`: the steerability (implicit)
* `h`: the axioms with a shift

The result is `PrevAxioms S`. -/
theorem DelayAxioms.prev (h : DelayAxioms S) : PrevAxioms S where
  sI1 := h.sI1
  sI2 := h.sI2
  sI3 := h.sI3
  sI4' := h.sI4'
  sI6 l l' γ h0 h1 hlen hl hl' hS := by
    have := h.shift l l' γ h0 h1 hlen hl hl'
    linarith
  sI7' := h.sI7'

/-- a list of capabilities stays one when it is discounted.

* `γ`, `h0`, `h1`: the discount factor (implicit), between 0 and 1
* `l`, `hl`: the list (implicit)

The result is `ValuesIn`. -/
theorem valuesIn_discount {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) {l : List ℝ}
    (hl : ValuesIn (Ioc 0 1) l) : ValuesIn (Ioc 0 1) (l.map (γ * ·)) := fun x hx => by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact ⟨mul_pos h0 (hl y hy).1, (mul_le_of_le_one_left (hl y hy).1.le h1.le).trans (hl y hy).2⟩

/-- **The shift of the forms with a finite `ζ` reads the list**: with the discount 1/2 it is
different for the lists `(1, 1)` and `(1, 1/2)`.

* `S`: the steerability (implicit)
* `κ`, `ζ'`, `hκ`, `hζ`: the numbers of the form (the first two implicit), positive
* `h`: `S` has the form on lists with at least one goal

The result is that the axiom fails. -/
theorem steer_no_delayShift {κ ζ' : ℝ} (hκ : 0 < κ) (hζ : 0 < ζ')
    (h : ∀ l : List ℝ, l ≠ [] → ValuesIn (Ioc 0 1) l → S l = κ * steer ζ' l) :
    ¬ DelayShift S := fun hS => by
  have m1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  have mh : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have v2 : ∀ a c : ℝ, a ∈ Ioc (0 : ℝ) 1 → c ∈ Ioc (0 : ℝ) 1 → ValuesIn (Ioc 0 1) [a, c] :=
    fun a c ha hc y hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ha
      · rw [List.mem_singleton.1 hy]; exact hc
  have hd := fun (l : List ℝ) (hl : ValuesIn (Ioc 0 1) l) =>
    valuesIn_discount (γ := 1 / 2) (by norm_num) (by norm_num) hl
  have key := hS [1, 1] [1, 1 / 2] (1 / 2) (by norm_num) (by norm_num) rfl (v2 _ _ m1 m1)
    (v2 _ _ m1 mh)
  rw [h _ (by simp) (hd _ (v2 _ _ m1 m1)), h _ (by simp) (v2 _ _ m1 m1),
    h _ (by simp) (hd _ (v2 _ _ m1 mh)), h _ (by simp) (v2 _ _ m1 mh)] at key
  -- `g = (1/2)^(−1/ζ) > 1`
  set g : ℝ := (1 / 2 : ℝ) ^ (-1 / ζ') with hg
  have hg1 : 1 < g := Real.one_lt_rpow_of_pos_of_lt_one_of_neg (by norm_num) (by norm_num)
    (div_neg_of_neg_of_pos (by norm_num) hζ)
  have hgg : (1 / 2 * (1 / 2) : ℝ) ^ (-1 / ζ') = g * g :=
    Real.mul_rpow (by norm_num) (by norm_num)
  simp only [steer, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mul_one,
    Real.one_rpow, hgg, ← hg] at key
  have e0 : Real.logb 2 (1 + (1 - 1 + (1 - 1 + 0))) = 0 := by norm_num
  have e1 : (1 : ℝ) + (g - 1 + (g - 1 + 0)) = 2 * g - 1 := by ring
  have e2 : (1 : ℝ) + (g - 1 + (g * g - 1 + 0)) = g * g + g - 1 := by ring
  have e3 : (1 : ℝ) + (1 - 1 + (g - 1 + 0)) = g := by ring
  rw [e0, e1, e2, e3] at key
  have k1 : κ * ζ' * Real.logb 2 (2 * g - 1) =
      κ * ζ' * (Real.logb 2 (g * g + g - 1) - Real.logb 2 g) := by linear_combination -key
  have k2 := mul_left_cancel₀ (mul_pos hκ hζ).ne' k1
  have k3 : Real.logb 2 ((2 * g - 1) * g) = Real.logb 2 (g * g + g - 1) := by
    rw [Real.logb_mul (by linarith) (by linarith), k2]
    ring
  have k4 : (2 * g - 1) * g = g * g + g - 1 := Real.logb_injOn_pos one_lt_two
    (show 0 < (2 * g - 1) * g by nlinarith) (show 0 < g * g + g - 1 by nlinarith) k3
  nlinarith [mul_pos (sub_pos.2 hg1) (sub_pos.2 hg1)]

/-- **The axioms with a shift for delay hold exactly for `κ ∑ log₂ x_i` with a `κ > 0`.**

* `S`: the steerability (implicit)

The result is the equivalence; the form is asked on lists with at least one goal. -/
theorem delayForm_iff : (∃ κ : ℝ, 0 < κ ∧ ∀ l : List ℝ, l ≠ [] → ValuesIn (Ioc 0 1) l →
    S l = κ * steerInf l) ↔ DelayAxioms S := by
  refine ⟨fun ⟨κ, hκ, h⟩ => ?_, fun h => ?_⟩
  · have hP := prevForm_iff.1 (Or.inr ⟨κ, hκ, h⟩)
    refine ⟨hP.sI1, hP.sI2, hP.sI3, hP.sI4', fun l l' γ h0 h1 hlen hl hl' => ?_, hP.sI7'⟩
    rcases eq_or_ne l [] with rfl | hne
    · rw [List.length_eq_zero_iff.1 hlen.symm]
    · have hne' : l' ≠ [] := by
        rintro rfl
        exact hne (List.length_eq_zero_iff.1 hlen)
      rw [h _ (by simpa using hne) (valuesIn_discount h0 h1 hl), h l hne hl,
        h _ (by simpa using hne') (valuesIn_discount h0 h1 hl'), h l' hne' hl',
        steerInf_map_mul h0 l fun x hx => (hl x hx).1,
        steerInf_map_mul h0 l' fun x hx => (hl' x hx).1, hlen]
      ring
  · rcases prevForm_iff.2 h.prev with ⟨κ, ζ', hκ, hζ, hS⟩ | hS
    · exact absurd h.shift (steer_no_delayShift hκ hζ hS)
    · exact hS

/-- **With the unit, the axioms with a shift for delay hold exactly for `∑ log₂ x_i`.**

* `S`: the steerability (implicit)

The result is the equivalence; the form is asked on lists with at least one goal. -/
theorem delayForm_unit : (∀ l : List ℝ, l ≠ [] → ValuesIn (Ioc 0 1) l → S l = steerInf l) ↔
    DelayAxioms S ∧ S [1 / 2] = -1 := by
  have hh : ValuesIn (Ioc 0 1) [1 / 2] := fun x hx => by
    rw [List.mem_singleton.1 hx]; constructor <;> norm_num
  have e : steerInf [1 / 2] = -1 := by
    simp only [steerInf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
  refine ⟨fun h => ⟨delayForm_iff.1 ⟨1, one_pos, fun l hne hl => by rw [h l hne hl, one_mul]⟩, ?_⟩,
    fun ⟨h, hu⟩ => ?_⟩
  · rw [h _ (by simp) hh, e]
  · obtain ⟨κ, -, hS⟩ := delayForm_iff.2 h
    have : κ = 1 := by
      have h1 := hS _ (by simp) hh
      rw [hu, e] at h1
      linarith
    intro l hne hl
    rw [hS l hne hl, this, one_mul]

/-- **The amount of the shift**: every goal adds its own delay.

* `S`: the steerability (implicit)
* `κ`, `h`: the factor (implicit) of the form
* `γ`, `h0`, `h1`: the discount factor (implicit), between 0 and 1
* `l`, `hne`, `hl`: a list of capabilities (implicit) that is not empty

The result is the equation. -/
theorem delay_amount {κ : ℝ}
    (h : ∀ l : List ℝ, l ≠ [] → ValuesIn (Ioc 0 1) l → S l = κ * steerInf l) {γ : ℝ} (h0 : 0 < γ)
    (h1 : γ < 1) {l : List ℝ} (hne : l ≠ []) (hl : ValuesIn (Ioc 0 1) l) :
    S (l.map (γ * ·)) = S l + κ * (l.length * Real.logb 2 γ) := by
  rw [h _ (by simpa using hne) (valuesIn_discount h0 h1 hl), h l hne hl,
    steerInf_map_mul h0 l fun x hx => (hl x hx).1]
  ring

/-- **The amount cannot be the same for every number of goals**, under these axioms.

* `S`: the steerability (implicit)
* `h`: the axioms with a shift

The result is a negation. -/
theorem DelayAxioms.not_same (h : DelayAxioms S) : ¬ ∀ (l l' : List ℝ) (γ : ℝ), 0 < γ → γ < 1 →
    l ≠ [] → l' ≠ [] → ValuesIn (Ioc 0 1) l → ValuesIn (Ioc 0 1) l' →
      S (l.map (γ * ·)) - S l = S (l'.map (γ * ·)) - S l' := fun hs =>
  h.prev.not_sI6_sizes fun l l' γ h0 h1 hne hne' hl hl' hS => by
    have := hs l l' γ h0 h1 hne hne' hl hl'
    linarith

/-- the version in which the hardest goal counts once more shifts with delay by an amount that reads
the number of goals only.

* `w`: the weight of the hardest goal

The result is `DelayShift (steerHardest w)`. -/
theorem steerHardest_delayShift (w : ℝ) : DelayShift (steerHardest w) :=
  fun l l' γ h0 _ hlen hl hl' => by
    rcases eq_or_ne l [] with rfl | hne
    · rw [List.length_eq_zero_iff.1 hlen.symm]
    · have hne' : l' ≠ [] := by
        rintro rfl
        exact hne (List.length_eq_zero_iff.1 hlen)
      rw [steerHardest_shift w h0 hne hl, steerHardest_shift w h0 hne' hl', hlen]
      ring

end Steerability

end SafeAgents

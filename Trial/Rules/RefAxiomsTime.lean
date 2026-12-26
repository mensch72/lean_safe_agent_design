import Trial.Rules.RefAxiomsVerdicts

/-!
# References that are carried over time, and the start value (trial)

At one choice point the start value is a level that was set earlier (`startRef_state` of
`Trial/Rules/ReferenceStartExist.lean`), so the axioms of `Trial/Rules/RefAxioms.lean` do not
separate the two. What separates them is how the reference moves on along the way. This file
describes a reference that is carried: it begins as the present level, and at every step a map `g`
gives the new reference from the old one `r` and the new present level `x`.

| code | name | reading |
|---|---|---|
| (T1) | `StepShift` | if old reference and present level shift by a number, the new one does |
| (T2) | `StepUnit` | the unit in which levels are measured does not matter |
| (T3) | `StepBetween` | the new reference lies between the old one and the present level |
| (T4) | `StepNoFall` | the reference never falls |
| (T5) | `StepNoRise` | the reference never rises |
| (T6) | `StepAbove` | the new reference is at least the present level |
| (T7) | `StepBelow` | the new reference is at most the present level |

* **`step_iff`**: (T1), (T2) and (T3) hold exactly for the two-number family `stepBy u d`, with `u`
  and `d` in [0, 1] and unique: the reference makes up the share `u` of the way up and the share `d`
  of the way down. `step_independent`: none of the three follows from the other two.
* `stepBy_iff`: in that family (T4) says `d = 0`, (T5) `u = 0`, (T6) `u = 1`, (T7) `d = 1`.
* **`start_iff`**, `present_iff`, `highest_iff`, `lowest_iff`: any map `g` with (T3) meets (T4) and
  (T5) exactly if the carried reference is **the start value**; (T6) and (T7): the present level;
  (T4) and (T6): the highest level so far; (T5) and (T7): the lowest level so far.
* **`carried_start_iff`**: in a model with any relation of possible steps, a reference that is the
  long-term power at the start state, never falls and never rises, is the start value at every state
  that can be reached, and only that one is.
* `true_noFall_iff`: a reference that is the present level at every state never falls exactly if the
  present level never does; so (R19) at every state and (T4) exclude each other where a decline is
  possible.

**Status**: proved with the standard axioms only; no `sorry`. New definitions: the maps and the
seven axioms; `carried`, `stepBy`.
-/

namespace SafeAgents.Constrained

/-- **(T1) Shift**: if the old reference and the present level shift by a number, so does the new
reference.

* `g`: old reference, present level ↦ new reference

The result is a proposition; so in the next six definitions. -/
def StepShift (g : ℝ → ℝ → ℝ) : Prop := ∀ δ r x, g (r + δ) (x + δ) = g r x + δ

/-- **(T2) No unit**: the unit in which levels are measured does not matter.

* `g`: as in `StepShift` -/
def StepUnit (g : ℝ → ℝ → ℝ) : Prop := ∀ t, 0 < t → ∀ r x, g (t * r) (t * x) = t * g r x

/-- **(T3) Between**: the new reference lies between the old one and the present level.

* `g`: as in `StepShift` -/
def StepBetween (g : ℝ → ℝ → ℝ) : Prop := ∀ r x, min r x ≤ g r x ∧ g r x ≤ max r x

/-- **(T4) No fall**: the reference never falls.

* `g`: as in `StepShift` -/
def StepNoFall (g : ℝ → ℝ → ℝ) : Prop := ∀ r x, r ≤ g r x

/-- **(T5) No rise**: the reference never rises.

* `g`: as in `StepShift` -/
def StepNoRise (g : ℝ → ℝ → ℝ) : Prop := ∀ r x, g r x ≤ r

/-- **(T6) Above**: the new reference is at least the present level.

* `g`: as in `StepShift` -/
def StepAbove (g : ℝ → ℝ → ℝ) : Prop := ∀ r x, x ≤ g r x

/-- **(T7) Below**: the new reference is at most the present level.

* `g`: as in `StepShift` -/
def StepBelow (g : ℝ → ℝ → ℝ) : Prop := ∀ r x, g r x ≤ x

/-- **The two-number family**: the reference makes up a share of the way up, and a share of the way
down.

* `u`: the share of the way up
* `d`: the share of the way down
* `r`: the old reference
* `x`: the present level

The result is the new reference. -/
def stepBy (u d r x : ℝ) : ℝ := r + u * max 0 (x - r) - d * max 0 (r - x)

/-- **The carried reference** after some steps.

* `g`: old reference, present level ↦ new reference
* `x₀`: the present level at the start, where the reference is this level
* `l`: the present levels since, the first one first

The result is the reference now. -/
def carried (g : ℝ → ℝ → ℝ) (x₀ : ℝ) (l : List ℝ) : ℝ := l.foldl g x₀

/-! ### The family -/

/-- Upwards the family makes up the share `u`.

* `u`, `d`, `r`, `x`: as in `stepBy` (implicit)
* `h`: the present level is at least the old reference

The result is the value. -/
theorem stepBy_up {u d r x : ℝ} (h : r ≤ x) : stepBy u d r x = r + u * (x - r) := by
  rw [stepBy, max_eq_right (sub_nonneg.2 h), max_eq_left (sub_nonpos.2 h), mul_zero, sub_zero]

/-- Downwards the family makes up the share `d`.

* `u`, `d`, `r`, `x`: as in `stepBy` (implicit)
* `h`: the present level is at most the old reference

The result is the value. -/
theorem stepBy_down {u d r x : ℝ} (h : x ≤ r) : stepBy u d r x = r - d * (r - x) := by
  rw [stepBy, max_eq_left (sub_nonpos.2 h), max_eq_right (sub_nonneg.2 h), mul_zero, add_zero]

/-- **Theorem (carried references without a unit).** A map from the old reference and the present
level to the new reference shifts with them, reads no unit and stays between them exactly if it is
`stepBy u d` for two numbers in [0, 1]; these are unique.

* `g`: the map

The result is the equivalence. -/
theorem step_iff (g : ℝ → ℝ → ℝ) :
    (StepShift g ∧ StepUnit g ∧ StepBetween g) ↔
      ∃! q : ℝ × ℝ, (q.1 ∈ Set.Icc 0 1 ∧ q.2 ∈ Set.Icc 0 1) ∧
        ∀ r x, g r x = stepBy q.1 q.2 r x := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have e : ∀ r x, g r x = r + g 0 (x - r) := fun r x => by
      have h := h1 r 0 (x - r)
      rw [zero_add, sub_add_cancel] at h
      rw [h, add_comm]
    have e0 : g 0 0 = 0 := by
      have h := h3 0 0
      rw [min_self, max_self] at h
      exact le_antisymm h.2 h.1
    have hu := h3 0 1
    have hd := h3 0 (-1)
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hu
    rw [min_eq_right (by norm_num), max_eq_left (by norm_num)] at hd
    refine ⟨(g 0 1, -g 0 (-1)), ⟨⟨⟨hu.1, hu.2⟩, ⟨by linarith [hd.2], by linarith [hd.1]⟩⟩,
      fun r x => ?_⟩, ?_⟩
    · rcases lt_trichotomy r x with h | h | h
      · have k := h2 (x - r) (sub_pos.2 h) 0 1
        rw [mul_zero, mul_one] at k
        rw [stepBy_up h.le, e, k]
        ring
      · rw [h, stepBy_up le_rfl, e, sub_self, e0, mul_zero]
      · have k := h2 (r - x) (sub_pos.2 h) 0 (-1)
        rw [mul_zero, mul_neg_one, neg_sub] at k
        rw [stepBy_down h.le, e, k]
        ring
    · rintro ⟨u, d⟩ ⟨-, h⟩
      have a1 := h 0 1
      have a2 := h 0 (-1)
      rw [stepBy_up zero_le_one] at a1
      rw [stepBy_down (by norm_num)] at a2
      refine Prod.ext ?_ ?_
      · show u = g 0 1
        rw [a1]
        ring
      · show d = -g 0 (-1)
        rw [a2]
        ring
  · rintro ⟨⟨u, d⟩, ⟨⟨hu, hd⟩, h⟩, -⟩
    refine ⟨fun δ r x => ?_, fun t ht r x => ?_, fun r x => ?_⟩
    · rw [h, h, stepBy, stepBy, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
      ring
    · rw [h, h]
      rcases le_total r x with k | k
      · rw [stepBy_up k, stepBy_up (mul_le_mul_of_nonneg_left k ht.le)]
        ring
      · rw [stepBy_down k, stepBy_down (mul_le_mul_of_nonneg_left k ht.le)]
        ring
    · rw [h]
      rcases le_total r x with k | k
      · rw [stepBy_up k, min_eq_left k, max_eq_right k]
        have k1 := mul_nonneg hu.1 (sub_nonneg.2 k)
        have k2 := mul_le_mul_of_nonneg_right hu.2 (sub_nonneg.2 k)
        constructor <;> linarith
      · rw [stepBy_down k, min_eq_right k, max_eq_left k]
        have k1 := mul_nonneg hd.1 (sub_nonneg.2 k)
        have k2 := mul_le_mul_of_nonneg_right hd.2 (sub_nonneg.2 k)
        constructor <;> linarith

/-- **None of (T1), (T2), (T3) follows from the other two.** The examples: a reference that stays
where it is not negative and moves to the present level else; one that moves only where the
difference is more than 1; one that overshoots.

The result is, for each axiom, a map that meets the other two and not this one. -/
theorem step_independent :
    (∃ g, StepUnit g ∧ StepBetween g ∧ ¬ StepShift g) ∧
    (∃ g, StepShift g ∧ StepBetween g ∧ ¬ StepUnit g) ∧
    ∃ g, StepShift g ∧ StepUnit g ∧ ¬ StepBetween g := by
  classical
  refine ⟨⟨fun r x => if 0 ≤ r then r else x, fun t ht r x => ?_, fun r x => ?_, fun h => ?_⟩,
    ⟨fun r x => if |x - r| ≤ 1 then r else x, fun δ r x => ?_, fun r x => ?_, fun h => ?_⟩,
    ⟨fun r x => 2 * x - r, fun δ r x => ?_, fun t _ r x => ?_, fun h => ?_⟩⟩
  · show (if 0 ≤ t * r then t * r else t * x) = t * if 0 ≤ r then r else x
    by_cases k : 0 ≤ r
    · rw [ite_eq_left (mul_nonneg ht.le k), ite_eq_left k]
    · rw [ite_eq_right (not_le.2 (mul_neg_of_pos_of_neg ht (not_le.1 k))), ite_eq_right k]
  · show min r x ≤ (if 0 ≤ r then r else x) ∧ (if 0 ≤ r then r else x) ≤ max r x
    split_ifs
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
  · have e := h (-1) 0 1
    norm_num at e
  · show (if |x + δ - (r + δ)| ≤ 1 then r + δ else x + δ) = (if |x - r| ≤ 1 then r else x) + δ
    rw [add_sub_add_right_eq_sub]
    split_ifs <;> rfl
  · show min r x ≤ (if |x - r| ≤ 1 then r else x) ∧ (if |x - r| ≤ 1 then r else x) ≤ max r x
    split_ifs
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
  · have e := h 2 two_pos 0 1
    norm_num at e
  · show 2 * (x + δ) - (r + δ) = 2 * x - r + δ
    ring
  · show 2 * (t * x) - t * r = t * (2 * x - r)
    ring
  · have e := (h 0 1).2
    norm_num at e

/-- **The four one-sided axioms in the family.**

* `u`, `d`: the two shares
* `hu`, `hd`: they lie in [0, 1]

The result is what each of (T4) to (T7) says about them. -/
theorem stepBy_iff (u d : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    (StepNoFall (stepBy u d) ↔ d = 0) ∧ (StepNoRise (stepBy u d) ↔ u = 0) ∧
      (StepAbove (stepBy u d) ↔ u = 1) ∧ (StepBelow (stepBy u d) ↔ d = 1) := by
  refine ⟨⟨fun h => ?_, fun h r x => ?_⟩, ⟨fun h => ?_, fun h r x => ?_⟩, ⟨fun h => ?_,
    fun h r x => ?_⟩, ⟨fun h => ?_, fun h r x => ?_⟩⟩
  · have e := h 1 0
    rw [stepBy_down zero_le_one] at e
    linarith [hd.1]
  · rw [stepBy, h, zero_mul, sub_zero]
    exact le_add_of_nonneg_right (mul_nonneg hu.1 (le_max_left _ _))
  · have e := h 0 1
    rw [stepBy_up zero_le_one] at e
    linarith [hu.1]
  · rw [stepBy, h, zero_mul, add_zero]
    exact sub_le_self _ (mul_nonneg hd.1 (le_max_left _ _))
  · have e := h 0 1
    rw [stepBy_up zero_le_one] at e
    linarith [hu.2]
  · rcases le_total r x with k | k
    · rw [stepBy_up k, h]
      linarith
    · rw [stepBy_down k]
      have := mul_le_mul_of_nonneg_right hd.2 (sub_nonneg.2 k)
      linarith
  · have e := h 1 0
    rw [stepBy_down zero_le_one] at e
    linarith [hd.2]
  · rcases le_total r x with k | k
    · rw [stepBy_up k]
      have := mul_le_mul_of_nonneg_right hu.2 (sub_nonneg.2 k)
      linarith
    · rw [stepBy_down k, h]
      linarith

/-! ### The four extreme cases -/

/-- **The start value**: a carried reference never falls and never rises exactly if it is, after any
steps, the present level at the start.

* `g`: old reference, present level ↦ new reference

The result is the equivalence. -/
theorem start_iff (g : ℝ → ℝ → ℝ) :
    (StepNoFall g ∧ StepNoRise g) ↔ ∀ x₀ l, carried g x₀ l = x₀ := by
  refine ⟨fun h x₀ l => ?_, fun h => ⟨fun r x => (h r [x]).ge, fun r x => (h r [x]).le⟩⟩
  induction l with
  | nil => rfl
  | cons x l ih =>
    have e : g x₀ x = x₀ := le_antisymm (h.2 _ _) (h.1 _ _)
    show carried g (g x₀ x) l = x₀
    rw [e, ih]

/-- **The present level**: a carried reference is never below and never above the present level
exactly if it is, after any steps, the last level.

* `g`: old reference, present level ↦ new reference

The result is the equivalence. -/
theorem present_iff (g : ℝ → ℝ → ℝ) :
    (StepAbove g ∧ StepBelow g) ↔ ∀ x₀ l x, carried g x₀ (l ++ [x]) = x := by
  refine ⟨fun h x₀ l x => ?_, fun h => ⟨fun r x => (h r [] x).ge, fun r x => (h r [] x).le⟩⟩
  rw [carried, List.foldl_append]
  exact le_antisymm (h.2 _ _) (h.1 _ _)

/-- **The highest level so far**: for a carried reference between the old one and the present level,
(T4) and (T6) hold exactly if it is, after any steps, the highest level so far.

* `g`: old reference, present level ↦ new reference
* `h3`: (T3)

The result is the equivalence. -/
theorem highest_iff {g : ℝ → ℝ → ℝ} (h3 : StepBetween g) :
    (StepNoFall g ∧ StepAbove g) ↔ ∀ x₀ l, carried g x₀ l = l.foldl max x₀ := by
  refine ⟨fun h x₀ l => ?_, fun h => ⟨fun r x => ?_, fun r x => ?_⟩⟩
  · have e : g = max := by
      funext r x
      exact le_antisymm (h3 r x).2 (max_le (h.1 r x) (h.2 r x))
    rw [carried, e]
  · exact (le_max_left r x).trans_eq (h r [x]).symm
  · exact (le_max_right r x).trans_eq (h r [x]).symm

/-- **The lowest level so far**: for a carried reference between the old one and the present level,
(T5) and (T7) hold exactly if it is, after any steps, the lowest level so far.

* `g`: old reference, present level ↦ new reference
* `h3`: (T3)

The result is the equivalence. -/
theorem lowest_iff {g : ℝ → ℝ → ℝ} (h3 : StepBetween g) :
    (StepNoRise g ∧ StepBelow g) ↔ ∀ x₀ l, carried g x₀ l = l.foldl min x₀ := by
  refine ⟨fun h x₀ l => ?_, fun h => ⟨fun r x => ?_, fun r x => ?_⟩⟩
  · have e : g = min := by
      funext r x
      exact le_antisymm (le_min (h.1 r x) (h.2 r x)) (h3 r x).1
    rw [carried, e]
  · exact (h r [x]).trans_le (min_le_left r x)
  · exact (h r [x]).trans_le (min_le_right r x)

/-! ### In a model -/

section Model

variable {St : Type} (step : St → St → Prop) (s₀ : St) (L ρ : St → ℝ)

/-- **Theorem (the start value in a model).** A reference on the states is the long-term power at
the start state, never falls and never rises along the way exactly if it is the start value at every
state that can be reached.

* `St`: the states
* `step`: which state can follow which
* `s₀`: the start state
* `L`: the long-term power at each state, under the policy considered
* `ρ`: the reference at each state

The result is the equivalence. -/
theorem carried_start_iff :
    (ρ s₀ = L s₀ ∧
      (∀ s s', Relation.ReflTransGen step s₀ s → step s s' → ρ s ≤ ρ s') ∧
      ∀ s s', Relation.ReflTransGen step s₀ s → step s s' → ρ s' ≤ ρ s) ↔
    ∀ s, Relation.ReflTransGen step s₀ s → ρ s = L s₀ := by
  constructor
  · rintro ⟨h0, h1, h2⟩ s hs
    induction hs with
    | refl => exact h0
    | tail hs hstep ih => exact (le_antisymm (h2 _ _ hs hstep) (h1 _ _ hs hstep)).trans ih
  · intro h
    refine ⟨h _ .refl, fun s s' hs hstep => ?_, fun s s' hs hstep => ?_⟩
    · rw [h s hs, h s' (hs.tail hstep)]
    · rw [h s hs, h s' (hs.tail hstep)]

/-- **A true reference and one that never falls.** A reference that is the present level at every
state that can be reached never falls along the way exactly if the present level does not. So where
some step loses long-term power, no reference is both.

* `St`, `step`, `s₀`, `L`, `ρ`: as in `carried_start_iff`
* `h`: the reference is the present level at every state that can be reached

The result is the equivalence. -/
theorem true_noFall_iff (h : ∀ s, Relation.ReflTransGen step s₀ s → ρ s = L s) :
    (∀ s s', Relation.ReflTransGen step s₀ s → step s s' → ρ s ≤ ρ s') ↔
      ∀ s s', Relation.ReflTransGen step s₀ s → step s s' → L s ≤ L s' := by
  constructor
  · intro k s s' hs hstep
    rw [← h s hs, ← h s' (hs.tail hstep)]
    exact k s s' hs hstep
  · intro k s s' hs hstep
    rw [h s hs, h s' (hs.tail hstep)]
    exact k s s' hs hstep

end Model

end SafeAgents.Constrained

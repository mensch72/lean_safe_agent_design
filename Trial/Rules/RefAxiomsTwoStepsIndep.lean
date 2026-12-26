import Trial.Rules.RefAxiomsTwoSteps
import Trial.Rules.RefAxiomsSoftMean

/-!
# The two-step axioms are independent of each other: four examples (trial)

The characterisation `refTwoSteps_iff` (`Trial/Rules/RefAxiomsTwoSteps.lean`) uses six axioms. For
each of them there is a reference that meets the other five and not this one; the theorem that says
so is `refTwoSteps_independent` in `Trial/Rules/RefAxiomsWild.lean`. Here are four of the examples:

| fails | the reference |
|---|---|
| (R4), levels only | the level that was set earlier: `stateLevel_twoSteps` |
| (R2), names | the level after the first action on the list, `firstRef`: `firstRef_twoSteps` |
| (R3), a common shift | the plain sum of the levels, `sumRef`: `sumRef_twoSteps` |
| (R6), a group counts as one action | the plain mean of the levels: `expMeanAt_zero_twoSteps` |

**Status**: proved with the standard axioms only; no `sorry`. New definitions: `firstRef`, `sumRef`,
examples.
-/

namespace SafeAgents.Constrained

variable {A : Type}

/-! ### The examples -/

/-- The level after the first action on the list: an example.

* `A`: the actions

The result is the reference. -/
def firstRef : Ref A := fun c r => ∃ a m, c.menu = a :: m ∧ r = c.after a

/-- The plain sum of the levels: an example.

* `A`: the actions

The result is the reference. -/
def sumRef : Ref A := fun c r => r = (c.menu.map c.after).sum

/-- A menu of two actions meets `ChoicePoint.Ok`.

* `A`: the actions
* `a`, `b`: the two actions (implicit)
* `hab`: they differ
* `ℓ`: the levels

The result is `(plainPoint [a, b] ℓ).Ok`. -/
theorem plainPair_ok {a b : A} (hab : a ≠ b) (ℓ : A → ℝ) : (plainPoint [a, b] ℓ).Ok :=
  plainPoint_ok (List.cons_ne_nil _ _) (by simp [hab]) ℓ

/-! ### (R4) and (R2) -/

/-- **The level that was set earlier** meets all of the six axioms but (R4).

* `A`: the actions
* `a`: an action
* `P`: the numbers of the rule, which it does not read

The result is the conjunction. -/
theorem stateLevel_twoSteps (a : A) (P : Par) :
    RefOne (stateLevel (A := A) P) ∧ ¬ RefLevels (stateLevel (A := A) P) ∧
      RefNames (stateLevel (A := A) P) ∧ RefShift (stateLevel (A := A) P) ∧
      RefMono (stateLevel (A := A) P) ∧ RefTwoSteps (stateLevel (A := A) P) := by
  refine ⟨fun c _ => ⟨_, rfl, fun _ h => h⟩, fun h4 => ?_, fun _ _ _ _ _ _ h => h,
    fun c _ δ r h => congrArg (· + δ) h, fun c _ ℓ _ r r' h h' => ?_,
    fun c l m z ℓ _ _ _ _ _ r r' h h' => ?_⟩
  · have hc := plainPoint_ok (List.cons_ne_nil a []) (by simp) fun _ => (0 : ℝ)
    have hc' : (⟨[a], fun _ => 0, fun _ => 0, fun _ => 0, 1⟩ : ChoicePoint A).Ok :=
      ⟨List.cons_ne_nil _ _, by simp, continuousOn_const⟩
    have e : (0 : ℝ) = 1 := h4 _ _ hc hc' rfl (fun _ _ => rfl) 0 rfl
    exact zero_ne_one e
  · exact le_of_eq (Eq.trans h (Eq.symm h'))
  · exact Eq.trans h' (Eq.symm h)

/-- **The level after the first action on the list** meets all of the six axioms but (R2).

* `A`: the actions
* `a`, `b`: two actions (implicit)
* `hab`: they differ

The result is the conjunction. -/
theorem firstRef_twoSteps {a b : A} (hab : a ≠ b) :
    RefOne (firstRef (A := A)) ∧ RefLevels (firstRef (A := A)) ∧ ¬ RefNames (firstRef (A := A)) ∧
      RefShift (firstRef (A := A)) ∧ RefMono (firstRef (A := A)) ∧
      RefTwoSteps (firstRef (A := A)) := by
  classical
  have hu : ∀ {a a' : A} {m m' : List A}, a :: m = a' :: m' → a = a' := fun h => by
    injection h
  refine ⟨fun c hc => ?_, ?_, fun h2 => ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, m, h⟩ := List.exists_cons_of_ne_nil hc.ne_nil
    refine ⟨c.after a, ⟨a, m, h, rfl⟩, ?_⟩
    rintro r ⟨a', m', h', rfl⟩
    rw [hu (h'.symm.trans h)]
  · rintro c c' _ _ hm ha r ⟨a, m, h, rfl⟩
    exact ⟨a, m, hm.trans h, (ha a (h ▸ List.mem_cons_self)).symm⟩
  · obtain ⟨ℓ, ha, hb⟩ : ∃ ℓ : A → ℝ, ℓ a = 0 ∧ ℓ b = 1 :=
      ⟨fun t => if t = a then 0 else 1, ite_eq_left rfl, ite_eq_right hab.symm⟩
    obtain ⟨a', m', h, h'⟩ := h2 _ (plainPair_ok hab ℓ) (Equiv.refl A) [b, a]
      (by simpa [plainPoint] using List.Perm.swap a b []) (ℓ a) ⟨a, [b], rfl, rfl⟩
    have h1 : ℓ a = ℓ a' := h'
    rw [← hu h, ha, hb] at h1
    exact zero_ne_one h1
  · rintro c _ δ r ⟨a, m, h, rfl⟩
    exact ⟨a, m, h, rfl⟩
  · rintro c _ ℓ hle r r' ⟨a, m, h, rfl⟩ ⟨a', m', h', rfl⟩
    have e : a' = a := hu (h'.symm.trans h)
    rw [e]
    exact hle a (h ▸ List.mem_cons_self)
  · rintro c l m z ℓ hl _ _ ⟨a, k, h0, h1⟩ _ r r' ⟨a₁, m₁, h₁, rfl⟩ ⟨a₂, m₂, h₂, rfl⟩
    have h0 : l = a :: k := h0
    have h₁ : l ++ m = a₁ :: m₁ := h₁
    have h₂ : z :: m = a₂ :: m₂ := h₂
    rw [h0, List.cons_append] at h₁
    show ℓ a₂ = c.after a₁
    rw [← hu h₂, ← hu h₁]
    exact h1

/-! ### (R3) and (R6) -/

/-- **The plain sum of the levels** meets all of the six axioms but (R3).

* `A`: the actions
* `a`, `b`: two actions (implicit)
* `hab`: they differ

The result is the conjunction. -/
theorem sumRef_twoSteps {a b : A} (hab : a ≠ b) :
    RefOne (sumRef (A := A)) ∧ RefLevels (sumRef (A := A)) ∧ RefNames (sumRef (A := A)) ∧
      ¬ RefShift (sumRef (A := A)) ∧ RefMono (sumRef (A := A)) ∧
      RefTwoSteps (sumRef (A := A)) := by
  refine ⟨fun c _ => ⟨_, rfl, fun _ h => h⟩, ?_, ?_, fun h3 => ?_, ?_, ?_⟩
  · intro c c' _ _ hm ha r hr
    have h : r = (c.menu.map c.after).sum := hr
    show r = (c'.menu.map c'.after).sum
    rw [h, hm, List.map_congr_left fun a h => (ha a h).symm]
  · intro c _ σ l hl r hr
    have h : r = (c.menu.map c.after).sum := hr
    show r = (l.map fun a => c.after (σ.symm a)).sum
    rw [h, (hl.map _).sum_eq, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun a _ => by simp)
  · have e : (0 : ℝ) + 1 = ([a, b].map fun _ => (0 : ℝ) + 1).sum :=
      h3 _ (plainPair_ok hab fun _ => 0) 1 0 (by simp [sumRef, plainPoint])
    norm_num at e
  · intro c _ ℓ hle r r' hr hr'
    have h : r = (c.menu.map c.after).sum := hr
    have h' : r' = (c.menu.map ℓ).sum := hr'
    rw [h, h']
    exact List.sum_le_sum hle
  · intro c l m z ℓ _ _ _ h0 hm r r' hr hr'
    have h0 : ℓ z = (l.map c.after).sum := h0
    have h : r = ((l ++ m).map c.after).sum := hr
    have h' : r' = ((z :: m).map ℓ).sum := hr'
    rw [h, h', List.map_cons, List.sum_cons, h0, List.map_append, List.sum_append,
      List.map_congr_left hm]

/-- The plain mean of the levels, with `expMeanAt 0`.

* `A`: the actions
* `l`: the menu
* `ℓ`: the levels

The result is `expMean 0 l ℓ = (Σ ℓ)/n`. -/
theorem expMean_zero (l : List A) (ℓ : A → ℝ) : expMean 0 l ℓ = (l.map ℓ).sum / l.length :=
  ite_eq_left rfl

/-- (R5′) gives (R5) for a reference with (R1) and (R4).

* `A`: the actions
* `R`: the reference (implicit)
* `h1`, `h4`, `h5`: (R1), (R4) and (R5′)

The result is (R5). -/
theorem refMono_of_strict {R : Ref A} (h1 : RefOne R) (h4 : RefLevels R) (h5 : RefStrict R) :
    RefMono R := fun c hc ℓ hle r r' hr hr' => by
  by_cases hlt : ∃ a ∈ c.menu, c.after a < ℓ a
  · exact (h5 c hc ℓ hle hlt r r' hr hr').le
  · push Not at hlt
    have hc' := hc.withData ℓ c.assist
    exact le_of_eq ((h1 _ hc').unique
      (h4 c _ hc hc' rfl (fun a ha => le_antisymm (hlt a ha) (hle a ha)) r hr) hr')

/-- **The plain mean of the levels** meets all of the six axioms but (R6).

* `A`: the actions
* `a`, `b`, `z`: three actions (implicit)
* `hab`, `haz`, `hbz`: they are different

The result is the conjunction. -/
theorem expMeanAt_zero_twoSteps {a b z : A} (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z) :
    RefOne (expMeanAt (A := A) 0) ∧ RefLevels (expMeanAt (A := A) 0) ∧
      RefNames (expMeanAt (A := A) 0) ∧ RefShift (expMeanAt (A := A) 0) ∧
      RefMono (expMeanAt (A := A) 0) ∧ ¬ RefTwoSteps (expMeanAt (A := A) 0) := by
  classical
  obtain ⟨h1, h4, h2, h3, h5, -⟩ := expMeanAt_axioms (A := A) 0
  refine ⟨h1, h4, h2, h3, refMono_of_strict h1 h4 h5, fun h6 => ?_⟩
  obtain ⟨ℓ, ha, hb, hz⟩ : ∃ ℓ : A → ℝ, ℓ a = 0 ∧ ℓ b = 0 ∧ ℓ z = 1 :=
    ⟨fun t => if t = z then 1 else 0, ite_eq_right haz, ite_eq_right hbz, ite_eq_left rfl⟩
  have hn : ([a, b] ++ [z]).Nodup := by simp [hab, haz, hbz]
  have e := h6 (plainPoint [a, b] ℓ) [a, b] [z] a ℓ (plainPair_ok hab ℓ)
    (plainPoint_ok (by simp) hn ℓ) (plainPair_ok haz ℓ)
    (by
      show ℓ a = expMean 0 [a, b] ℓ
      rw [expMean_zero]
      simp [ha, hb])
    (fun _ _ => rfl) _ _ rfl rfl
  have e' : expMean 0 [a, z] ℓ = expMean 0 ([a, b] ++ [z]) ℓ := e
  rw [expMean_zero, expMean_zero] at e'
  simp [ha, hb, hz] at e'

end SafeAgents.Constrained
